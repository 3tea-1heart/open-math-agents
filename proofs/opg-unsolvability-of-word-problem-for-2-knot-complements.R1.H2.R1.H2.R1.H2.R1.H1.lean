import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1

private abbrev fwdProd {X ι G : Type*} [TopologicalSpace X] [Group G] (g : ι → ι → X → G) (i₀ : ι)
    {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) : G :=
  g i₀ (α 0) x₀ *
    ((List.finRange m).map (fun k : Fin m =>
      g (α k.castSucc) (α k.succ) (γ (t k.succ.castSucc)))).prod *
    g (α (Fin.last m)) i₀ x₀

private abbrev IsCechCocycle {X ι G : Type*} [TopologicalSpace X] [Group G]
    (U : ι → Set X) (g : ι → ι → X → G) : Prop :=
  (∀ i, IsOpen (U i)) ∧
  (∀ x : X, ∃ i, x ∈ U i) ∧
  (∀ i j x, x ∈ U i → x ∈ U j →
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ U i → y ∈ U j → g i j y = g i j x) ∧
  (∀ i x, x ∈ U i → g i i x = 1) ∧
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x)

private abbrev IsCoveredSubdivision {X ι : Type*} [TopologicalSpace X]
    (U : ι → Set X) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) : Prop :=
  t 0 = 0 ∧ t (Fin.last (m + 1)) = 1 ∧
  (∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) ∧
  (∀ k : Fin (m + 1), ∀ s : unitInterval, t k.castSucc ≤ s → s ≤ t k.succ → γ s ∈ U (α k))

section CechCover

variable {X ι G : Type} [TopologicalSpace X] [Group G]
variable (U : ι → Set X) (g : ι → ι → X → G)

private abbrev PreE (U : ι → Set X) (G : Type) := Σ i : ι, ↥(U i) × G

private def cechRel (a b : PreE U G) : Prop :=
  a.2.1.1 = b.2.1.1 ∧ b.2.2 = a.2.2 * g a.1 b.1 a.2.1.1

private lemma cechRel_equivalence (hcoc : IsCechCocycle U g) : Equivalence (cechRel U g) where
  refl a := ⟨rfl, by rw [hcoc.2.2.2.1 a.1 a.2.1.1 a.2.1.2, mul_one]⟩
  symm := by
    rintro ⟨i, ⟨x, hxi⟩, h₁⟩ ⟨j, ⟨y, hyj⟩, h₂⟩ ⟨hxy, hh⟩
    dsimp only [cechRel] at hxy hh ⊢
    subst hxy
    refine ⟨rfl, ?_⟩
    have hinv : g i j x * g j i x = 1 := by
      rw [hcoc.2.2.2.2 i j i x hxi hyj hxi, hcoc.2.2.2.1 i x hxi]
    rw [hh, mul_assoc, hinv, mul_one]
  trans := by
    rintro ⟨i, ⟨x, hxi⟩, h₁⟩ ⟨j, ⟨y, hyj⟩, h₂⟩ ⟨k, ⟨z, hzk⟩, h₃⟩ ⟨hxy, hh₁⟩ ⟨hyz, hh₂⟩
    dsimp only [cechRel] at hxy hyz hh₁ hh₂ ⊢
    subst hxy
    subst hyz
    refine ⟨rfl, ?_⟩
    rw [hh₂, hh₁, mul_assoc, hcoc.2.2.2.2 i j k x hxi hyj hzk]

private def cechSetoid (hcoc : IsCechCocycle U g) : Setoid (PreE U G) :=
  ⟨cechRel U g, cechRel_equivalence U g hcoc⟩

private def E (hcoc : IsCechCocycle U g) : Type :=
  Quotient (cechSetoid U g hcoc)

private def mkE (hcoc : IsCechCocycle U g) (i : ι) (x : ↥(U i)) (h : G) : E U g hcoc :=
  Quotient.mk (cechSetoid U g hcoc) ⟨i, x, h⟩

private lemma mkE_eq_iff (hcoc : IsCechCocycle U g)
    {i j : ι} {x : ↥(U i)} {y : ↥(U j)} {h₁ h₂ : G} :
    mkE U g hcoc i x h₁ = mkE U g hcoc j y h₂ ↔ x.1 = y.1 ∧ h₂ = h₁ * g i j x.1 :=
  Quotient.eq (r := cechSetoid U g hcoc)

private def proj (hcoc : IsCechCocycle U g) : E U g hcoc → X :=
  Quotient.lift (fun a => a.2.1.1) (fun _ _ h => h.1)

private lemma proj_mkE (hcoc : IsCechCocycle U g) (i : ι) (x : ↥(U i)) (h : G) :
    proj U g hcoc (mkE U g hcoc i x h) = x.1 := rfl

private def smulE (hcoc : IsCechCocycle U g) (a : G) : E U g hcoc → E U g hcoc :=
  Quotient.lift (fun p => mkE U g hcoc p.1 p.2.1 (a * p.2.2)) (by
    intro p₁ p₂ h
    exact (mkE_eq_iff U g hcoc).mpr ⟨h.1, by rw [h.2, mul_assoc]⟩)

private def mulActionE (hcoc : IsCechCocycle U g) : MulAction G (E U g hcoc) where
  smul := smulE U g hcoc
  one_smul e := by
    refine Quotient.inductionOn e fun p => ?_
    change mkE U g hcoc p.1 p.2.1 (1 * p.2.2) = mkE U g hcoc p.1 p.2.1 p.2.2
    rw [one_mul]
  mul_smul a b e := by
    refine Quotient.inductionOn e fun p => ?_
    change mkE U g hcoc p.1 p.2.1 (a * b * p.2.2) = mkE U g hcoc p.1 p.2.1 (a * (b * p.2.2))
    rw [mul_assoc]

private lemma proj_isQuotientCoveringMap (hcoc : IsCechCocycle U g) :
    letI : TopologicalSpace G := ⊥
    letI : TopologicalSpace (E U g hcoc) := instTopologicalSpaceQuotient
    letI : MulAction G (E U g hcoc) := mulActionE U g hcoc
    IsQuotientCoveringMap (proj U g hcoc) G := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  letI : TopologicalSpace (E U g hcoc) := instTopologicalSpaceQuotient
  letI : MulAction G (E U g hcoc) := mulActionE U g hcoc
  have hproj_cont : Continuous (proj U g hcoc) := by
    apply continuous_quot_lift
    exact continuous_sigma fun i => continuous_subtype_val.comp continuous_fst
  have hproj_surj : Function.Surjective (proj U g hcoc) := by
    intro x
    obtain ⟨i, hxi⟩ := hcoc.2.1 x
    exact ⟨mkE U g hcoc i ⟨x, hxi⟩ 1, rfl⟩
  have hqmap : Topology.IsQuotientMap (proj U g hcoc) := by
    refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s =>
      ⟨fun hs => hs.preimage hproj_cont, fun hs => ?_⟩⟩, hproj_surj⟩
    change IsOpen (proj U g hcoc ⁻¹' s) at hs
    rw [isOpen_iff_forall_mem_open]
    intro x hxs
    obtain ⟨i, hxi⟩ := hcoc.2.1 x
    let sec : ↥(U i) → E U g hcoc := fun u => mkE U g hcoc i u 1
    have hsec_cont : Continuous sec :=
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))
    have hsub_open : IsOpen (sec ⁻¹' (proj U g hcoc ⁻¹' s)) := hs.preimage hsec_cont
    have hval_eq : Subtype.val '' (sec ⁻¹' (proj U g hcoc ⁻¹' s)) = s ∩ U i := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
      constructor
      · rintro ⟨z, hzi, hzs, rfl⟩
        exact ⟨hzs, hzi⟩
      · rintro ⟨hys, hyi⟩
        exact ⟨y, hyi, hys, rfl⟩
    have hinter_open : IsOpen (s ∩ U i) := by
      rw [← hval_eq]
      exact (hcoc.1 i).isOpenMap_subtype_val _ hsub_open
    exact ⟨s ∩ U i, Set.inter_subset_left, hinter_open, ⟨hxs, hxi⟩⟩
  have hsmul_cont : ContinuousConstSMul G (E U g hcoc) := by
    constructor
    intro a
    apply continuous_quot_lift
    exact continuous_sigma fun i =>
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        (continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd)))
  refine
    { toIsQuotientMap := hqmap
      toContinuousConstSMul := hsmul_cont
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    refine Quotient.inductionOn₂ e₁ e₂ fun p₁ p₂ => ?_
    rcases p₁ with ⟨i, ⟨x, hxi⟩, h₁⟩
    rcases p₂ with ⟨j, ⟨y, hyj⟩, h₂⟩
    constructor
    · intro hxy
      change x = y at hxy
      subst hxy
      refine ⟨h₁ * (h₂ * g j i x)⁻¹, ?_⟩
      change mkE U g hcoc j ⟨x, hyj⟩ (h₁ * (h₂ * g j i x)⁻¹ * h₂) = mkE U g hcoc i ⟨x, hxi⟩ h₁
      rw [mkE_eq_iff]
      refine ⟨rfl, ?_⟩
      rw [mul_assoc, inv_mul_cancel_right]
    · rintro ⟨a, ha⟩
      have h := congrArg (proj U g hcoc) ha
      exact h.symm
  · intro e
    refine Quotient.inductionOn e fun p => ?_
    rcases p with ⟨i, ⟨x, hxi⟩, h⟩
    let S : Set (E U g hcoc) := {e' | ∃ u : ↥(U i), e' = mkE U g hcoc i u h}
    have hS_open : IsOpen S := by
      change IsOpen (Quotient.mk (cechSetoid U g hcoc) ⁻¹' S)
      rw [isOpen_sigma_iff]
      intro j
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨⟨y, hyj⟩, h'⟩ hmem
      rcases hmem with ⟨⟨z, hzi⟩, heq⟩
      have hrel := (mkE_eq_iff U g hcoc).mp heq.symm
      dsimp only at hrel
      rcases hrel with ⟨hzy, hh'⟩
      subst hzy
      obtain ⟨V, hVopen, hyV, hVconst⟩ := hcoc.2.2.1 i j z hzi hyj
      let W : Set (↥(U j) × G) :=
        (Subtype.val ⁻¹' (V ∩ U i)) ×ˢ {h'}
      refine ⟨W, ?_, ?_, ?_⟩
      · rintro ⟨⟨w, hwj⟩, hw'⟩ ⟨⟨hwV, hwi⟩, hw'eq⟩
        simp only [Set.mem_singleton_iff] at hw'eq
        refine ⟨⟨w, hwi⟩, ?_⟩
        symm
        change mkE U g hcoc i ⟨w, hwi⟩ h = mkE U g hcoc j ⟨w, hwj⟩ hw'
        rw [mkE_eq_iff]
        exact ⟨rfl, by rw [hw'eq, hh', hVconst w hwV hwi hwj]⟩
      · exact ((hVopen.inter (hcoc.1 i)).preimage continuous_subtype_val).prod (isOpen_discrete _)
      · exact ⟨⟨hyV, hzi⟩, rfl⟩
    refine ⟨S, hS_open.mem_nhds ⟨⟨x, hxi⟩, rfl⟩, ?_⟩
    rintro a ⟨e', ⟨e₁, ⟨u₁, rfl⟩, rfl⟩, ⟨u₂, heq⟩⟩
    have hrel := (mkE_eq_iff U g hcoc).mp heq
    dsimp only at hrel
    rcases hrel with ⟨hu, hh⟩
    rw [hcoc.2.2.2.1 i u₁.1 u₁.2, mul_one] at hh
    have h1 : a * h = 1 * h := by rw [one_mul, ← hh]
    exact mul_right_cancel h1

private def pref (g : ι → ι → X → G) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) :
    (k : ℕ) → k ≤ m → G
  | 0, _ => g i₀ (α 0) x₀
  | k + 1, hk =>
      pref g i₀ γ t α k (Nat.le_of_succ_le hk) *
        g (α ⟨k, by omega⟩) (α ⟨k + 1, by omega⟩) (γ (t ⟨k + 1, by omega⟩))

private lemma pref_eq_list_prod (g : ι → ι → X → G) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) (k : ℕ) (hk : k ≤ m) :
    pref g i₀ γ t α k hk =
      g i₀ (α 0) x₀ *
        ((List.finRange k).map (fun j : Fin k =>
          g (α ⟨j.val, by omega⟩) (α ⟨j.val + 1, by omega⟩) (γ (t ⟨j.val + 1, by omega⟩)))).prod := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    rw [pref, ih (Nat.le_of_succ_le hk), mul_assoc]
    congr 1
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_map]
    rfl

private lemma pref_last_mul (g : ι → ι → X → G) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) :
    pref g i₀ γ t α m le_rfl * g (α (Fin.last m)) i₀ x₀ = fwdProd g i₀ γ t α := by
  rw [pref_eq_list_prod, fwdProd]
  rfl

private lemma exists_interval {m : ℕ} (t : Fin (m + 2) → unitInterval)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1)
    (hmono : ∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) (s : unitInterval) :
    ∃ k : Fin (m + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ := by
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨0, by rw [Fin.castSucc_zero, ht0], ?_⟩
    have h := hmono 0
    rw [Fin.castSucc_zero, ht0] at h
    exact h
  · have haux' : ∀ n : ℕ, (hn : n ≤ m + 1) → s ≤ t ⟨n, by omega⟩ →
        ∃ k : Fin (m + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ := by
      intro n
      induction n with
      | zero =>
        intro _ hs
        exfalso
        apply hs0
        exact le_antisymm (by simpa [ht0] using hs) s.2.1
      | succ n ih =>
        intro hn hs
        by_cases hle : t ⟨n, by omega⟩ ≤ s
        · exact ⟨⟨n, by omega⟩, hle, hs⟩
        · exact ih (by omega) (le_of_lt (not_le.mp hle))
    have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
    exact haux' (m + 1) le_rfl (by rw [hlast, ht1]; exact s.2.2)

private lemma mono_fin {m : ℕ} (t : Fin (m + 2) → unitInterval)
    (hmono : ∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) :
    Monotone t := by
  intro a b hab
  have haux : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < m + 2) →
      t ⟨i, by omega⟩ ≤ t ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact le_rfl
    | succ d ih =>
      intro i hi
      exact le_trans (ih i (by omega)) (hmono ⟨i + d, by omega⟩)
  have hd : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h := haux (b.val - a.val) a.val (by omega)
  have hfb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 2)) = b := Fin.ext hd
  rw [hfb] at h
  exact h

private lemma mkE_step_agree (hcoc : IsCechCocycle U g) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀)
    {m : ℕ} (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι)
    (hcov : IsCoveredSubdivision U γ t α)
    (k₁ k₂ : Fin (m + 1)) (s : unitInterval)
    (h1a : t k₁.castSucc ≤ s) (h1b : s ≤ t k₁.succ)
    (h2a : t k₂.castSucc ≤ s) (h2b : s ≤ t k₂.succ) :
    mkE U g hcoc (α k₁) ⟨γ s, hcov.2.2.2 k₁ s h1a h1b⟩ (pref g i₀ γ t α k₁.val (Nat.le_of_lt_succ k₁.isLt)) =
    mkE U g hcoc (α k₂) ⟨γ s, hcov.2.2.2 k₂ s h2a h2b⟩ (pref g i₀ γ t α k₂.val (Nat.le_of_lt_succ k₂.isLt)) := by
  have hmono := mono_fin t hcov.2.2.1
  suffices hle : ∀ (a b : Fin (m + 1)), a ≤ b →
      ∀ (ha1 : t a.castSucc ≤ s) (ha2 : s ≤ t a.succ) (hb1 : t b.castSucc ≤ s) (hb2 : s ≤ t b.succ),
      mkE U g hcoc (α a) ⟨γ s, hcov.2.2.2 a s ha1 ha2⟩ (pref g i₀ γ t α a.val (Nat.le_of_lt_succ a.isLt)) =
      mkE U g hcoc (α b) ⟨γ s, hcov.2.2.2 b s hb1 hb2⟩ (pref g i₀ γ t α b.val (Nat.le_of_lt_succ b.isLt)) by
    rcases le_total k₁ k₂ with h | h
    · exact hle k₁ k₂ h h1a h1b h2a h2b
    · exact (hle k₂ k₁ h h2a h2b h1a h1b).symm
  intro a b hab ha1 ha2 hb1 hb2
  have hstep : ∀ d : ℕ, (hd : a.val + d ≤ b.val) →
      mkE U g hcoc (α a) ⟨γ s, hcov.2.2.2 a s ha1 ha2⟩ (pref g i₀ γ t α a.val (Nat.le_of_lt_succ a.isLt)) =
      mkE U g hcoc (α ⟨a.val + d, by omega⟩)
        ⟨γ s, hcov.2.2.2 ⟨a.val + d, by omega⟩ s
          (le_trans (hmono (show (⟨a.val + d, by omega⟩ : Fin (m + 2)) ≤ b.castSucc from hd)) hb1)
          (le_trans ha2 (hmono (show a.succ ≤ (⟨a.val + d + 1, by omega⟩ : Fin (m + 2)) from by
            change a.val + 1 ≤ a.val + d + 1; omega)))⟩
        (pref g i₀ γ t α (a.val + d) (by omega)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rfl
    | succ d ih =>
      intro hd
      rw [ih (by omega)]
      have hts : t ⟨a.val + d + 1, by omega⟩ = s := by
        apply le_antisymm
        · exact le_trans (hmono (show (⟨a.val + d + 1, by omega⟩ : Fin (m + 2)) ≤ b.castSucc from hd)) hb1
        · exact le_trans ha2 (hmono (show a.succ ≤ (⟨a.val + d + 1, by omega⟩ : Fin (m + 2)) from by
            change a.val + 1 ≤ a.val + d + 1; omega))
      rw [mkE_eq_iff]
      refine ⟨rfl, ?_⟩
      change pref g i₀ γ t α (a.val + d + 1) (by omega) =
        pref g i₀ γ t α (a.val + d) (by omega) *
          g (α ⟨a.val + d, by omega⟩) (α ⟨a.val + d + 1, by omega⟩) (γ s)
      rw [pref, hts]
  have h := hstep (b.val - a.val) (by omega)
  have hadd : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hfb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := Fin.ext hadd
  have hpref : pref g i₀ γ t α (a.val + (b.val - a.val)) (by omega) =
      pref g i₀ γ t α b.val (Nat.le_of_lt_succ b.isLt) := by
    have haux : ∀ k₁ k₂ (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m), k₁ = k₂ →
        pref g i₀ γ t α k₁ hk₁ = pref g i₀ γ t α k₂ hk₂ := by
      rintro k₁ _ hk₁ hk₂ rfl; rfl
    exact haux _ _ _ _ hadd
  rw [h, mkE_eq_iff]
  refine ⟨rfl, ?_⟩
  rw [hpref]
  have hdiag_b : g (α ⟨a.val + (b.val - a.val), by omega⟩) (α b) (γ s) = 1 := by
    rw [hfb]
    exact hcoc.2.2.2.1 (α b) (γ s) (hcov.2.2.2 b s hb1 hb2)
  rw [hdiag_b, mul_one]

end CechCover

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1.H1 := by
  open OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1 in
  open OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H1 in
  intro X ι G _ _ x₀ U i₀ g hx₀ hcoc
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  letI : TopologicalSpace (E U g hcoc) := instTopologicalSpaceQuotient
  letI : MulAction G (E U g hcoc) := mulActionE U g hcoc
  have hp : IsQuotientCoveringMap (proj U g hcoc) G := proj_isQuotientCoveringMap U g hcoc
  let e₀ : proj U g hcoc ⁻¹' {x₀} := ⟨mkE U g hcoc i₀ ⟨x₀, hx₀⟩ 1, rfl⟩
  let invOp : Gᵐᵒᵖ →* G :=
    { toFun := fun a => (MulOpposite.unop a)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_inv_rev] }
  let ρ : FundamentalGroup X x₀ →* G := invOp.comp (hp.fundamentalGroupToMulOpposite e₀)
  refine ⟨ρ, ?_⟩
  intro γ m t α hcov
  change (MulOpposite.unop (hp.fundamentalGroupToMulOpposite e₀
    (FundamentalGroup.fromPath (Quotient.mk (Path.Homotopic.setoid x₀ x₀) γ))))⁻¹ =
    (fwdProd g i₀ γ t α)⁻¹
  congr 1
  rw [← MulOpposite.op_inj, MulOpposite.op_unop]
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  -- Build the continuous lifted path Γ : Path e₀.1 ((fwdProd g i₀ γ t α) • e₀.1)
  have hex : ∀ s : unitInterval, ∃ k : Fin (m + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ :=
    fun s => exists_interval t hcov.1 hcov.2.1 hcov.2.2.1 s
  let Γfun : unitInterval → E U g hcoc := fun s =>
    let k := (hex s).choose
    let hk := (hex s).choose_spec
    mkE U g hcoc (α k) ⟨γ s, hcov.2.2.2 k s hk.1 hk.2⟩
      (pref g i₀ γ t α k.val (Nat.le_of_lt_succ k.isLt))
  have hΓ_on : ∀ (k : Fin (m + 1)) (s : unitInterval) (h1 : t k.castSucc ≤ s) (h2 : s ≤ t k.succ),
      Γfun s = mkE U g hcoc (α k) ⟨γ s, hcov.2.2.2 k s h1 h2⟩
        (pref g i₀ γ t α k.val (Nat.le_of_lt_succ k.isLt)) := by
    intro k s h1 h2
    exact mkE_step_agree U g hcoc i₀ γ t α hcov (hex s).choose k s
      (hex s).choose_spec.1 (hex s).choose_spec.2 h1 h2
  have hΓ_cont : Continuous Γfun := by
    rw [continuous_iff_isClosed]
    intro F hF
    let piece : Fin (m + 1) → Set unitInterval :=
      fun k => Set.Icc (t k.castSucc) (t k.succ)
    have hcover : (Set.univ : Set unitInterval) = ⋃ k : Fin (m + 1), piece k := by
      ext s
      simp only [Set.mem_univ, Set.mem_iUnion, piece, Set.mem_Icc, true_iff]
      exact hex s
    have hpre : Γfun ⁻¹' F = ⋃ k : Fin (m + 1), (piece k ∩ Γfun ⁻¹' F) := by
      rw [← Set.iUnion_inter, ← hcover, Set.univ_inter]
    rw [hpre]
    apply isClosed_iUnion_of_finite
    intro k
    let loc : ↥(piece k) → E U g hcoc := fun s =>
      mkE U g hcoc (α k) ⟨γ s.1, hcov.2.2.2 k s.1 s.2.1 s.2.2⟩
        (pref g i₀ γ t α k.val (Nat.le_of_lt_succ k.isLt))
    have hloc_cont : Continuous loc := by
      have hsub : Continuous (fun s : ↥(piece k) =>
          (⟨γ s.1, hcov.2.2.2 k s.1 s.2.1 s.2.2⟩ : ↥(U (α k)))) :=
        (γ.continuous.comp continuous_subtype_val).subtype_mk _
      exact continuous_quot_mk.comp (continuous_sigmaMk.comp (hsub.prodMk continuous_const))
    have hpiece_closed : IsClosed (piece k) := isClosed_Icc
    have himg : piece k ∩ Γfun ⁻¹' F = Subtype.val '' (loc ⁻¹' F) := by
      ext s
      constructor
      · rintro ⟨hs, hFs⟩
        refine ⟨⟨s, hs⟩, ?_, rfl⟩
        change loc ⟨s, hs⟩ ∈ F
        dsimp only [loc]
        rw [← hΓ_on k s hs.1 hs.2]
        exact hFs
      · rintro ⟨⟨s', hs'⟩, hFs', rfl⟩
        refine ⟨hs', ?_⟩
        change Γfun s' ∈ F
        rw [hΓ_on k s' hs'.1 hs'.2]
        exact hFs'
    rw [himg]
    exact hpiece_closed.isClosedMap_subtype_val _ (hF.preimage hloc_cont)
  have hΓ0 : Γfun 0 = e₀.1 := by
    have h0a : t (0 : Fin (m + 1)).castSucc ≤ 0 := by rw [Fin.castSucc_zero, hcov.1]
    have h0b : 0 ≤ t (0 : Fin (m + 1)).succ := by
      have h := hcov.2.2.1 0
      rw [Fin.castSucc_zero, hcov.1] at h
      exact h
    rw [hΓ_on 0 0 h0a h0b]
    change mkE U g hcoc (α 0) ⟨γ 0, _⟩ (g i₀ (α 0) x₀) = mkE U g hcoc i₀ ⟨x₀, hx₀⟩ 1
    symm
    rw [mkE_eq_iff]
    exact ⟨γ.source.symm, by rw [one_mul]⟩
  have hΓ1 : Γfun 1 = (fwdProd g i₀ γ t α) • e₀.1 := by
    have h1a : t (Fin.last m).castSucc ≤ 1 := (t _).2.2
    have h1b : 1 ≤ t (Fin.last m).succ := by
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast, hcov.2.1]
    rw [hΓ_on (Fin.last m) 1 h1a h1b]
    change mkE U g hcoc (α (Fin.last m)) ⟨γ 1, _⟩ (pref g i₀ γ t α m le_rfl) =
      mkE U g hcoc i₀ ⟨x₀, hx₀⟩ (fwdProd g i₀ γ t α * 1)
    rw [mkE_eq_iff]
    refine ⟨γ.target, ?_⟩
    have hγ1 : γ 1 = x₀ := γ.target
    dsimp only
    rw [mul_one, hγ1, pref_last_mul]
  let Γ : Path e₀.1 ((fwdProd g i₀ γ t α) • e₀.1) :=
    ⟨⟨Γfun, hΓ_cont⟩, hΓ0, hΓ1⟩
  let e₁ : proj U g hcoc ⁻¹' {x₀} :=
    ⟨(fwdProd g i₀ γ t α) • e₀.1, by
      change proj U g hcoc ((fwdProd g i₀ γ t α) • e₀.1) = x₀
      rw [hp.map_smul]; exact e₀.2⟩
  have hmap : (Path.Homotopic.Quotient.mk Γ).map ⟨proj U g hcoc, hp.continuous⟩ =
      (Path.Homotopic.Quotient.mk γ).cast e₀.2 e₁.2 := by
    change Path.Homotopic.Quotient.mk (Γ.map hp.continuous) =
      Path.Homotopic.Quotient.mk (γ.cast e₀.2 e₁.2)
    congr 1
  have hmono_eq := hp.isCoveringMap.monodromy_eq_of_map_eq
    (ex := e₀) (ey := e₁) (Γ := Path.Homotopic.Quotient.mk Γ) hmap
  exact (congrArg Subtype.val hmono_eq).symm
