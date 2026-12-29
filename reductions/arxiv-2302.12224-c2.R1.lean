import OMAStatements.S_arxiv_2302_12224_c2

/-!
# High-dimensional arboreal gas: acyclicity, subcritical phase, and supercritical core

Splits `arxiv-2302.12224-c2` (Halberstam and Hutchcroft 2023) into three clean layers:
* `H1`: every periodic torus limit `μ` in dimensions `d >= 5` with `β > 0` is supported
  `μ`-almost surely on acyclic configurations (forests);
* `H2`: in the subcritical regime `0 < β < 1 / (2 * d)`, every periodic torus limit has
  no infinite trees `μ`-almost surely (via the forest-deletion cylinder bound
  `μ {ω | ∀ e ∈ F, ω e = true} <= β ^ F.card` and the `(2 * d) ^ L` walk bound);
* `H3`: in the remaining regime `1 <= 2 * d * β`, on acyclic configurations, having an
  infinite tree implies having infinitely many infinite trees `μ`-almost surely.

This file also proves the reusable torus-limit bounds `weight_nonneg`, `sum_weight_pos`,
`edgeGraph_mono`, `isAcyclic_of_subset`, `reduceEdge_injOn_finset`, and
`torusLimit_cylinder_le_pow` unconditionally.
-/

namespace OMA.R_arxiv_2302_12224_c2_R1

open Filter MeasureTheory OMA.S_arxiv_2302_12224_c2
open scoped BigOperators Topology

lemma weight_nonneg {d n : ℕ} {β : ℝ} (hβ : 0 < β) (A : Finset (TorusEdge d n)) :
    0 ≤ weight β A := by
  classical
  unfold weight
  split_ifs
  · exact pow_nonneg hβ.le A.card
  · exact le_rfl

lemma empty_isAcyclic {d n : ℕ} :
    (edgeGraph (fun _ : TorusEdge d n => False)).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hvw _ =>
    rcases hvw.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h

lemma one_le_sum_weight {d n : ℕ} {β : ℝ} (hβ : 0 < β) :
    1 ≤ ∑ A : Finset (TorusEdge d n), weight β A := by
  classical
  have hmem : (∅ : Finset (TorusEdge d n)) ∈ Finset.univ := Finset.mem_univ _
  have hle := Finset.single_le_sum (f := weight (d := d) (n := n) β)
    (fun A _ => weight_nonneg hβ A) hmem
  have hempty : weight (d := d) (n := n) β ∅ = 1 := by
    unfold weight
    simp [empty_isAcyclic (d := d) (n := n)]
  linarith

lemma edgeGraph_mono {R : Type} [AddZeroClass R] [One R] {d : ℕ}
    {p q : Edge R d → Prop} (hpq : ∀ e, p e → q e) :
    edgeGraph p ≤ edgeGraph q := by
  intro x y hxy
  rcases hxy with ⟨hne, hrel⟩
  refine ⟨hne, ?_⟩
  rcases hrel with ⟨i, hp, hy⟩ | ⟨i, hp, hx⟩
  · exact Or.inl ⟨i, hpq _ hp, hy⟩
  · exact Or.inr ⟨i, hpq _ hp, hx⟩

lemma isAcyclic_of_le {V : Type} {H G : SimpleGraph V} (hle : H ≤ G) (hG : G.IsAcyclic) :
    H.IsAcyclic := by
  intro v c hc
  exact hG (c.mapLe hle) (hc.mapLe hle)

lemma isAcyclic_of_subset {d n : ℕ} {B A : Finset (TorusEdge d n)}
    (hBA : B ⊆ A) (hA : (edgeGraph fun e => e ∈ A).IsAcyclic) :
    (edgeGraph fun e => e ∈ B).IsAcyclic :=
  isAcyclic_of_le (edgeGraph_mono fun _ h => hBA h) hA

/-- For sufficiently large torus side `n + 3`, `reduceEdge n` is injective on any finite set `F`. -/
lemma exists_reduceEdge_injOn {d : ℕ} (F : Finset (Edge ℤ d)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Set.InjOn (reduceEdge n) (F : Set (Edge ℤ d)) := by
  let M : ℕ := F.sup fun e => Finset.univ.sup fun i : Fin d => (e.1 i).natAbs
  refine ⟨2 * M, fun n hn e₁ he₁ e₂ he₂ heq => ?_⟩
  have hb₁ : ∀ i : Fin d, (e₁.1 i).natAbs ≤ M := fun i =>
    (Finset.le_sup (f := fun j : Fin d => (e₁.1 j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun e : Edge ℤ d => Finset.univ.sup fun j : Fin d => (e.1 j).natAbs) he₁)
  have hb₂ : ∀ i : Fin d, (e₂.1 i).natAbs ≤ M := fun i =>
    (Finset.le_sup (f := fun j : Fin d => (e₂.1 j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun e : Edge ℤ d => Finset.univ.sup fun j : Fin d => (e.1 j).natAbs) he₂)
  simp only [reduceEdge, Prod.mk.injEq] at heq
  obtain ⟨hmod_fun, h2⟩ := heq
  have h1 : e₁.1 = e₂.1 := by
    funext i
    have hmod : (e₁.1 i : ZMod (n + 3)) = (e₂.1 i : ZMod (n + 3)) := congrFun hmod_fun i
    have hdvd : ((n + 3 : ℕ) : ℤ) ∣ e₁.1 i - e₂.1 i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (e₂.1 i) (e₁.1 i) (n + 3)).mp hmod.symm
    have hsub : (e₁.1 i - e₂.1 i).natAbs < n + 3 := by
      have h1i := hb₁ i
      have h2i := hb₂ i
      omega
    have hdvd_nat : (n + 3) ∣ (e₁.1 i - e₂.1 i).natAbs := by
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd
    have hzero : (e₁.1 i - e₂.1 i).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_nat hsub
    have hdiff0 : e₁.1 i - e₂.1 i = 0 := Int.natAbs_eq_zero.mp hzero
    omega
  exact Prod.ext h1 h2

/-- Forest-deletion cylinder bound: in any periodic torus limit with `β > 0`, the probability
that every edge in a finite set `F` is open is at most `β ^ F.card`. -/
lemma torusLimit_cylinder_le_pow {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {μ : Measure (Configuration d)} (hlim : IsTorusLimit β μ)
    (F : Finset (Edge ℤ d)) :
    (μ {ω | ∀ e ∈ F, ω e = true}).toReal ≤ β ^ F.card := by
  classical
  obtain ⟨sides, hmono, htend⟩ := hlim
  obtain ⟨N, hN⟩ := exists_reduceEdge_injOn F
  have hle_ev : ∀ᶠ k in atTop,
      (∑ A : Finset (TorusEdge d (sides k)),
        if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) /
      (∑ A : Finset (TorusEdge d (sides k)), weight β A) ≤ β ^ F.card := by
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hsk : N ≤ sides k := hk.trans (hmono.id_le k)
    have hinj : Set.InjOn (reduceEdge (sides k)) (F : Set (Edge ℤ d)) := hN (sides k) hsk
    let S : Finset (TorusEdge d (sides k)) := F.image (reduceEdge (sides k))
    have hScard : S.card = F.card := Finset.card_image_of_injOn hinj
    have hden_pos : 0 < ∑ A : Finset (TorusEdge d (sides k)), weight β A := by
      linarith [one_le_sum_weight (d := d) (n := sides k) hβ]
    have hnum_le :
        (∑ A : Finset (TorusEdge d (sides k)),
          if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) ≤
        β ^ F.card * ∑ B : Finset (TorusEdge d (sides k)), weight β B := by
      rw [← hScard]
      have hrewrite :
          (∑ A : Finset (TorusEdge d (sides k)),
            if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (TorusEdge d (sides k)) => S ⊆ A),
            weight β A := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hiff : (∀ e ∈ F, reduceEdge (sides k) e ∈ A) ↔ S ⊆ A :=
          ⟨fun h x hx => by
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
            exact h e he,
           fun h e he => h (Finset.mem_image_of_mem _ he)⟩
        exact if_congr hiff rfl rfl
      rw [hrewrite, Finset.mul_sum]
      calc
        ∑ A ∈ Finset.univ.filter (fun A : Finset (TorusEdge d (sides k)) => S ⊆ A), weight β A
            ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset (TorusEdge d (sides k)) => S ⊆ A),
                β ^ S.card * weight β (A \ S) := by
              refine Finset.sum_le_sum fun A hA => ?_
              have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
              unfold weight
              by_cases hAac : (edgeGraph fun e => e ∈ A).IsAcyclic
              · have hBac : (edgeGraph fun e => e ∈ A \ S).IsAcyclic :=
                  isAcyclic_of_subset Finset.sdiff_subset hAac
                have hcard : (A \ S).card + S.card = A.card :=
                  Finset.card_sdiff_add_card_eq_card hSA
                rw [if_pos hAac, if_pos hBac, ← pow_add, add_comm, hcard]
              · rw [if_neg hAac]
                exact mul_nonneg (pow_nonneg hβ.le _) (by split_ifs; exact pow_nonneg hβ.le _; exact le_rfl)
        _ = ∑ B ∈ Finset.univ.filter (fun B : Finset (TorusEdge d (sides k)) => Disjoint B S),
              β ^ S.card * weight β B := by
              refine Finset.sum_bij (fun A _ => A \ S) ?_ ?_ ?_ ?_
              · intro A _
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩
              · intro A₁ hA₁ A₂ hA₂ heq
                have h1 : S ⊆ A₁ := (Finset.mem_filter.mp hA₁).2
                have h2 : S ⊆ A₂ := (Finset.mem_filter.mp hA₂).2
                rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
              · intro B hB
                have hdisj : Disjoint B S := (Finset.mem_filter.mp hB).2
                refine ⟨B ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
                exact Finset.union_sdiff_cancel_right hdisj
              · intro A _; rfl
        _ ≤ ∑ B : Finset (TorusEdge d (sides k)), β ^ S.card * weight β B := by
              refine Finset.sum_le_univ_sum_of_nonneg fun B => ?_
              exact mul_nonneg (pow_nonneg hβ.le _) (weight_nonneg hβ B)
    exact (div_le_iff₀ hden_pos).mpr hnum_le
  exact le_of_tendsto (htend F) hle_ev

/-- `H1`: every periodic torus limit in dimension `d >= 5` with `β > 0` is supported
almost surely on acyclic configurations. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ β : ℝ, 0 < β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ → ∀ᵐ ω ∂μ, (edgeGraph fun e => ω e = true).IsAcyclic

/-- `H2`: in the subcritical regime `0 < β < 1 / (2 * d)`, every periodic torus limit
has no infinite tree almost surely. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ β : ℝ, 0 < β → 2 * (d : ℝ) * β < 1 →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ →
        ∀ᵐ ω ∂μ, ¬ ∃ C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite

/-- `H3`: remaining regime `1 <= 2 * d * β`, assuming almost-sure acyclicity. -/
def H3 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ β : ℝ, 1 ≤ 2 * (d : ℝ) * β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ →
        ∀ᵐ ω ∂μ, (edgeGraph fun e => ω e = true).IsAcyclic →
          (∃ C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite) →
            Set.Infinite {C : (edgeGraph fun e => ω e = true).ConnectedComponent | C.supp.Infinite}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2302_12224_c2.main := by
  intro h1 h2 h3 d hd β hβ μ _ hlim
  have hac := h1 d hd β hβ μ hlim
  by_cases hsub : 2 * (d : ℝ) * β < 1
  · have hno := h2 d hd β hβ hsub μ hlim
    filter_upwards [hno] with ω hω hex
    exact False.elim (hω hex)
  · have hsup : 1 ≤ 2 * (d : ℝ) * β := le_of_not_gt hsub
    have hcore := h3 d hd β hsup μ hlim
    filter_upwards [hac, hcore] with ω hωa hωc hex
    exact ⟨hωa, hωc hωa hex⟩

end OMA.R_arxiv_2302_12224_c2_R1
