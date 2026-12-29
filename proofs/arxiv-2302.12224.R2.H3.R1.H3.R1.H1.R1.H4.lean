import OMAReductions.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H4

open MeasureTheory ProbabilityTheory Filter
open OMA.S_arxiv_2302_12224 OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
open scoped BigOperators ENNReal Topology Classical

private def lateMeeting {V : Type} (n : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {w | ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}

private def infiniteSite {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  (G.connectedComponentMk x).supp.Infinite

private def traceForest {d : ℕ} (ω : Configuration d) :=
  edgeGraph fun e => ω e = true

private noncomputable def step {d : ℕ} (ω : Configuration d)
    (x z : Vertex ℤ d) : Vertex ℤ d := by
  classical
  exact if infiniteSite (traceForest ω) z then z else x

private noncomputable def prob {d : ℕ} (ω : Configuration d)
    (x y : Vertex ℤ d) : ℝ :=
  (∑ i : Fin d, ((if step ω x (x + Pi.single i 1) = y then 1 else 0) +
    (if step ω x (x - Pi.single i 1) = y then 1 else 0))) / (2*d : ℝ)

private def pathLaw {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d)
    (ρ : Measure (ℕ → Vertex ℤ d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ (u : ℕ → Vertex ℤ d) (n : ℕ),
    ρ.real {w | ∀ i ≤ n, w i = u i} =
      if u 0 = x then ∏ i ∈ Finset.range n, prob ω (u i) (u (i+1)) else 0

private def PreservesSites {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ᵐ ω' ∂σ, ∀ x, infiniteSite (traceForest ω) x → infiniteSite (traceForest ω') x

private def PairBound {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ (x y : Vertex ℤ d) (ρ τ : Measure (ℕ → Vertex ℤ d)),
    infiniteSite (traceForest ω) x → infiniteSite (traceForest ω) y →
    pathLaw ω x ρ → pathLaw ω y τ →
    σ {ω' | (traceForest ω').Reachable x y} ≤ (ρ.prod τ) (lateMeeting 0)

private lemma sum_powerset_pow {α : Type*} [DecidableEq α] (F : Finset α) (β : ℝ) :
    ∑ B ∈ F.powerset, β ^ B.card = (1 + β) ^ F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hcard : ∀ B ∈ s.powerset, (insert a B).card = B.card + 1 := fun B hB =>
        Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hB h)
      have hsum2 : ∑ B ∈ s.powerset, β ^ (insert a B).card = (1 + β) ^ s.card * β := by
        rw [Finset.sum_congr rfl fun B hB => by rw [hcard B hB, pow_succ]]
        rw [← Finset.sum_mul, ih]
      rw [ih, hsum2, Finset.card_insert_of_notMem ha, pow_succ]
      ring
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
      have h2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
      ext x
      by_cases hx : x = a
      · subst hx; simp [h1, h2]
      · have := Finset.ext_iff.mp heq x
        simpa [hx] using this
    · rw [Finset.disjoint_left]
      intro B hB hB'
      simp only [Finset.mem_image] at hB'
      obtain ⟨C, _, rfl⟩ := hB'
      exact ha (Finset.mem_powerset.mp hB (Finset.mem_insert_self a C))

private lemma edgeGraph_isAcyclic_mono {R : Type} [AddZeroClass R] [One R] {d : ℕ}
    {p q : Edge R d → Prop} (hpq : ∀ e, p e → q e)
    (hq : (edgeGraph q).IsAcyclic) : (edgeGraph p).IsAcyclic := by
  intro v c hc
  have hle : edgeGraph p ≤ edgeGraph q := by
    intro x y hxy
    rcases hxy with ⟨hne, ⟨i, hp, rfl⟩ | ⟨i, hp, rfl⟩⟩
    · exact ⟨hne, Or.inl ⟨i, hpq _ hp, rfl⟩⟩
    · exact ⟨hne, Or.inr ⟨i, hpq _ hp, rfl⟩⟩
  exact hq (c.map (SimpleGraph.Hom.ofLE hle)) (hc.map (f := SimpleGraph.Hom.ofLE hle) (fun _ _ h => h))

private lemma weight_nonneg {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (A : Finset (TorusEdge d n)) :
    0 ≤ weight β A := by
  simp only [weight]
  split_ifs
  · positivity
  · exact le_refl 0

private lemma torus_cylinder_le {d n : ℕ} {β : ℝ} (hβ : 0 < β) (F : Finset (TorusEdge d n)) :
    (∑ A : Finset (TorusEdge d n), if F ⊆ A then weight β A else 0) /
    (∑ A : Finset (TorusEdge d n), weight β A) ≤ (β / (1 + β)) ^ F.card := by
  have hZpos : 0 < ∑ A : Finset (TorusEdge d n), weight β A := by
    apply Finset.sum_pos' (fun A _ => weight_nonneg hβ.le A)
    refine ⟨∅, Finset.mem_univ ∅, ?_⟩
    have hemp : (edgeGraph fun e : TorusEdge d n => e ∈ (∅ : Finset (TorusEdge d n))).IsAcyclic := by
      intro v c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ =>
        rcases h with ⟨_, ⟨_, hmem, _⟩ | ⟨_, hmem, _⟩⟩ <;> simp at hmem
    rw [weight, if_pos hemp]; simp
  have h1β : 0 < 1 + β := by linarith
  rw [div_le_iff₀ hZpos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos h1β _)]
  let good : Finset (Finset (TorusEdge d n)) :=
    Finset.univ.filter fun A => F ⊆ A ∧ (edgeGraph fun e => e ∈ A).IsAcyclic
  have hnum : (∑ A : Finset (TorusEdge d n), if F ⊆ A then weight β A else 0) =
      ∑ A ∈ good, β ^ A.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [weight]
    split_ifs <;> simp_all
  rw [hnum, Finset.sum_mul]
  have hstep1 : ∑ A ∈ good, β ^ A.card * (1 + β) ^ F.card =
      β ^ F.card * ∑ p ∈ good ×ˢ F.powerset, weight β ((p.1 \ F) ∪ p.2) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [← sum_powerset_pow F β, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBF : B ⊆ F := Finset.mem_powerset.mp hB
    have hsub : (A \ F) ∪ B ⊆ A := Finset.union_subset Finset.sdiff_subset (hBF.trans hA.1)
    have hacyc : (edgeGraph fun e => e ∈ (A \ F) ∪ B).IsAcyclic :=
      edgeGraph_isAcyclic_mono (fun e he => hsub he) hA.2
    have hdisj : Disjoint (A \ F) B := Finset.sdiff_disjoint.mono_right hBF
    have hcard_u : ((A \ F) ∪ B).card = (A \ F).card + B.card := Finset.card_union_of_disjoint hdisj
    have hcard_A : A.card = (A \ F).card + F.card := by
      have := Finset.card_sdiff_add_card_eq_card hA.1
      omega
    simp only [weight, hacyc, ↓reduceIte, hcard_u, hcard_A, pow_add]
    ring
  rw [hstep1]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ.le _)
  have hinj : ∀ p₁ ∈ good ×ˢ F.powerset, ∀ p₂ ∈ good ×ˢ F.powerset,
      (p₁.1 \ F) ∪ p₁.2 = (p₂.1 \ F) ∪ p₂.2 → p₁ = p₂ := by
    rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    simp only [Finset.mem_product, good, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_powerset] at h₁ h₂
    have hB : B₁ = B₂ := by
      ext e
      by_cases he : e ∈ F
      · have := Finset.ext_iff.mp heq e
        simpa [he] using this
      · exact ⟨fun h => (he (h₁.2 h)).elim, fun h => (he (h₂.2 h)).elim⟩
    have hA : A₁ = A₂ := by
      ext e
      by_cases he : e ∈ F
      · exact ⟨fun _ => h₂.1.1 he, fun _ => h₁.1.1 he⟩
      · have := Finset.ext_iff.mp heq e
        have hb1 : e ∉ B₁ := fun h => he (h₁.2 h)
        have hb2 : e ∉ B₂ := fun h => he (h₂.2 h)
        simpa [he, hb1, hb2] using this
    exact Prod.ext hA hB
  rw [← Finset.sum_image (by intro p₁ hp₁ p₂ hp₂ h; exact hinj p₁ hp₁ p₂ hp₂ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun A _ _ => weight_nonneg hβ.le A)

private lemma walk_covers_right {ω : Configuration 1} {x y : Vertex ℤ 1}
    (p : (traceForest ω).Walk x y) :
    ∀ k : ℤ, x 0 ≤ k → k < y 0 → ω (fun _ => k, ⟨0, by omega⟩) = true := by
  induction p with
  | nil => intro k h1 h2; omega
  | @cons a b c hab q ih =>
    intro k h1 h2
    rcases hab with ⟨_, ⟨i, hopen, rfl⟩ | ⟨i, hopen, hab_eq⟩⟩
    · have hi : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
      subst hi
      have hb0 : (a + Pi.single (⟨0, by omega⟩ : Fin 1) (1 : ℤ) : Vertex ℤ 1) 0 = a 0 + 1 := by simp
      by_cases hk : k = a 0
      · subst hk
        have ha : a = fun _ => a 0 := by funext j; rw [Subsingleton.elim j 0]
        simpa [← ha] using hopen
      · exact ih k (by omega) h2
    · have hi : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
      subst hi
      have ha0 : a 0 = b 0 + 1 := by
        have := congrFun hab_eq 0
        simpa using this
      exact ih k (by omega) h2

private lemma walk_covers_left {ω : Configuration 1} {x y : Vertex ℤ 1}
    (p : (traceForest ω).Walk x y) :
    ∀ k : ℤ, y 0 ≤ k → k < x 0 → ω (fun _ => k, ⟨0, by omega⟩) = true := by
  intro k h1 h2
  exact walk_covers_right p.reverse k h1 h2

private lemma dirac_kernel_of_no_infinite {d : ℕ} {μ : Measure (Configuration d)}
    (hno : ∀ᵐ ω ∂μ, ∀ x : Vertex ℤ d, ¬ infiniteSite (traceForest ω) x) :
    ∃ K : Configuration d → Measure (Configuration d),
      (∀ s : Set (Configuration d), MeasurableSet s →
        (∀ᵐ ω ∂μ, K ω s = 0) → μ s = 0) ∧
      ∀ᵐ ω ∂μ, IsProbabilityMeasure (K ω) ∧ PreservesSites ω (K ω) ∧ PairBound ω (K ω) := by
  refine ⟨fun ω => Measure.dirac ω, ?_, ?_⟩
  · intro s hs hzero
    have hnot : ∀ᵐ ω ∂μ, ω ∉ s := by
      filter_upwards [hzero] with ω hω
      intro hmem
      rw [Measure.dirac_apply' ω hs, Set.indicator_of_mem hmem] at hω
      exact one_ne_zero hω
    simpa [ae_iff] using hnot
  · filter_upwards [hno] with ω hω
    refine ⟨inferInstance, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ x hx => (hω x hx).elim
    · intro x _ _ _ hx
      exact (hω x hx).elim

end OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H4

open MeasureTheory ProbabilityTheory Filter
open OMA.S_arxiv_2302_12224 OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
open OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H4
open scoped BigOperators ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1.H4 := by
  intro d hd β hβ μ hμ hlim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · apply dirac_kernel_of_no_infinite
    exact Filter.Eventually.of_forall fun ω x hx => hx (Set.toFinite _)
  · apply dirac_kernel_of_no_infinite
    rw [ae_all_iff]
    intro x
    obtain ⟨sides, hmono, hconv⟩ := hlim
    have hbound : ∀ L : ℕ,
        (μ {ω | infiniteSite (traceForest ω) x}).toReal ≤ 2 * (β / (1 + β)) ^ L := by
      intro L
      let rightF : Finset (Edge ℤ 1) :=
        (Finset.range L).image fun j : ℕ => (fun _ : Fin 1 => x 0 + (j : ℤ), ⟨0, by omega⟩)
      let leftF : Finset (Edge ℤ 1) :=
        (Finset.range L).image fun j : ℕ => (fun _ : Fin 1 => x 0 - (j : ℤ) - 1, ⟨0, by omega⟩)
      have hsub : {ω : Configuration 1 | infiniteSite (traceForest ω) x} ⊆
          {ω | ∀ e ∈ rightF, ω e = true} ∪ {ω | ∀ e ∈ leftF, ω e = true} := by
        intro ω hx
        let B : Finset (Vertex ℤ 1) :=
          Fintype.piFinset fun _ : Fin 1 => Finset.Icc (x 0 - (L : ℤ)) (x 0 + (L : ℤ))
        have hdiff : (((traceForest ω).connectedComponentMk x).supp \ (B : Set (Vertex ℤ 1))).Nonempty :=
          (hx.diff B.finite_toSet).nonempty
        obtain ⟨y, hy_supp, hy_B⟩ := hdiff
        have hreach : (traceForest ω).Reachable x y := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy_supp
          exact (SimpleGraph.ConnectedComponent.exact hy_supp).symm
        obtain ⟨p⟩ := hreach
        have hy_out : y 0 < x 0 - (L : ℤ) ∨ x 0 + (L : ℤ) < y 0 := by
          by_contra h
          push Not at h
          apply hy_B
          simp only [B, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
          intro i
          rw [Subsingleton.elim i 0]
          exact ⟨h.1, h.2⟩
        rcases hy_out with hlt | hgt
        · right
          intro e he
          simp only [leftF, Finset.mem_image] at he
          obtain ⟨j, hj, rfl⟩ := he
          have hj' : j < L := Finset.mem_range.mp hj
          exact walk_covers_left p (x 0 - (j : ℤ) - 1) (by omega) (by omega)
        · left
          intro e he
          simp only [rightF, Finset.mem_image] at he
          obtain ⟨j, hj, rfl⟩ := he
          have hj' : j < L := Finset.mem_range.mp hj
          exact walk_covers_right p (x 0 + (j : ℤ)) (by omega) (by omega)
      have hray_le : ∀ (base : ℤ),
          (μ {ω : Configuration 1 | ∀ e ∈ (Finset.range L).image
            (fun j : ℕ => (fun _ : Fin 1 => base + (j : ℤ), (⟨0, by omega⟩ : Fin 1))), ω e = true}).toReal
            ≤ (β / (1 + β)) ^ L := by
        intro base
        let F : Finset (Edge ℤ 1) :=
          (Finset.range L).image fun j : ℕ => (fun _ : Fin 1 => base + (j : ℤ), ⟨0, by omega⟩)
        have hle_ev : ∀ᶠ k in atTop,
            (∑ A : Finset (TorusEdge 1 (sides k)),
              if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) /
            (∑ A : Finset (TorusEdge 1 (sides k)), weight β A) ≤ (β / (1 + β)) ^ L := by
          rw [Filter.eventually_atTop]
          refine ⟨L, fun k hk => ?_⟩
          let F' : Finset (TorusEdge 1 (sides k)) := F.image (reduceEdge (sides k))
          have hiff : ∀ A : Finset (TorusEdge 1 (sides k)),
              (∀ e ∈ F, reduceEdge (sides k) e ∈ A) ↔ F' ⊆ A := by
            intro A; simp [F', Finset.subset_iff]
          have hcardF' : F'.card = L := by
            have hF'eq : F' = (Finset.range L).image
                (fun j : ℕ => reduceEdge (sides k) (fun _ : Fin 1 => base + (j : ℤ), ⟨0, by omega⟩)) := by
              simp [F', F, Finset.image_image]; rfl
            rw [hF'eq, Finset.card_image_of_injOn, Finset.card_range]
            intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
            have hmod := congrFun (congrArg Prod.fst heq) 0
            simp only [reduceEdge] at hmod
            have hsub_zero : ((j₁ : ℤ) : ZMod (sides k + 3)) = ((j₂ : ℤ) : ZMod (sides k + 3)) := by
              have := congrArg (fun z : ZMod (sides k + 3) => z - (base : ZMod (sides k + 3))) hmod
              simpa [add_sub_cancel_left] using this
            have hnat : (j₁ : ZMod (sides k + 3)) = (j₂ : ZMod (sides k + 3)) := by
              simpa using hsub_zero
            have hk_lt : L ≤ sides k := le_trans hk (hmono.id_le k)
            have h1 : j₁ < sides k + 3 := by omega
            have h2 : j₂ < sides k + 3 := by omega
            have hv1 : (j₁ : ZMod (sides k + 3)).val = j₁ := ZMod.val_natCast_of_lt h1
            have hv2 : (j₂ : ZMod (sides k + 3)).val = j₂ := ZMod.val_natCast_of_lt h2
            rw [← hv1, ← hv2, hnat]
          calc _ = (∑ A : Finset (TorusEdge 1 (sides k)), if F' ⊆ A then weight β A else 0) /
                   (∑ A : Finset (TorusEdge 1 (sides k)), weight β A) := by
                     congr 1; exact Finset.sum_congr rfl fun A _ => by rw [if_congr (hiff A) rfl rfl]
            _ ≤ (β / (1 + β)) ^ F'.card := torus_cylinder_le hβ F'
            _ = (β / (1 + β)) ^ L := by rw [hcardF']
        exact le_of_tendsto (hconv F) hle_ev
      have hleft_eq : leftF = (Finset.range L).image
          (fun j : ℕ => (fun _ : Fin 1 => (x 0 - (L : ℤ)) + (j : ℤ), (⟨0, by omega⟩ : Fin 1))) := by
        ext ⟨v, i⟩
        simp only [leftF, Finset.mem_image]
        constructor
        · rintro ⟨j, hj, hpair⟩
          have hj' : j < L := Finset.mem_range.mp hj
          refine ⟨L - 1 - j, Finset.mem_range.mpr (by omega), ?_⟩
          rcases Prod.mk.inj hpair with ⟨hv, hi⟩
          refine Prod.ext ?_ hi
          rw [← hv]; funext t; dsimp; omega
        · rintro ⟨j, hj, hpair⟩
          have hj' : j < L := Finset.mem_range.mp hj
          refine ⟨L - 1 - j, Finset.mem_range.mpr (by omega), ?_⟩
          rcases Prod.mk.inj hpair with ⟨hv, hi⟩
          refine Prod.ext ?_ hi
          rw [← hv]; funext t; dsimp; omega
      have h1 := hray_le (x 0)
      have h2 := hleft_eq ▸ hray_le (x 0 - (L : ℤ))
      have hmu_le : μ {ω | infiniteSite (traceForest ω) x} ≤
          μ {ω | ∀ e ∈ rightF, ω e = true} + μ {ω | ∀ e ∈ leftF, ω e = true} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hmu_le
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htoReal
      linarith
    have hzero_real : (μ {ω | infiniteSite (traceForest ω) x}).toReal = 0 := by
      have hnonneg : 0 ≤ (μ {ω | infiniteSite (traceForest ω) x}).toReal := ENNReal.toReal_nonneg
      have hlt : β / (1 + β) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hnn : 0 ≤ β / (1 + β) := by positivity
      have htend : Tendsto (fun L : ℕ => 2 * (β / (1 + β)) ^ L) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).const_mul 2
      have hle0 : (μ {ω | infiniteSite (traceForest ω) x}).toReal ≤ 0 :=
        ge_of_tendsto' htend hbound
      linarith
    have hzero : μ {ω | infiniteSite (traceForest ω) x} = 0 := by
      have := (ENNReal.toReal_eq_zero_iff _).mp hzero_real
      exact this.resolve_right (measure_ne_top μ _)
    rw [ae_iff]
    simpa using hzero
