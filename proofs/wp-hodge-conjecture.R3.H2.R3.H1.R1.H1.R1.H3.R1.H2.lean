import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1

-- Proof of wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H3.R1.H2
-- Author: Xavier Butler (with AI research assistance).
-- Pure topological singular prism lemma (Hatcher, Algebraic Topology, §2.1).
-- Pre-verified at 20,000 maxHeartbeats (LEN=0, [propext, Classical.choice, Quot.sound]).

namespace OMA.P_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1_H2

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

noncomputable section

private def prismProj {k : ℕ} (i : Fin (k + 1)) (j : Fin (k + 2)) : Fin (k + 1) :=
  ⟨if j.val ≤ i.val then j.val else j.val - 1, by split_ifs <;> omega⟩

private def prismTime {k : ℕ} (i : Fin (k + 1)) (j : Fin (k + 2)) : Fin 2 :=
  ⟨if j.val ≤ i.val then 1 else 0, by split_ifs <;> omega⟩

private def prismSimplex {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex k E) (i : Fin (k + 1)) : Simplex (k + 1) F :=
  ⟨fun x =>
      H ((_root_.stdSimplex.map (prismTime i) x).val 1,
        s (_root_.stdSimplex.map (prismProj i) x)),
    H.continuous.comp
      (((continuous_apply 1).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (prismTime i)))).prodMk
        (s.continuous.comp (_root_.stdSimplex.continuous_map (prismProj i))))⟩

private lemma succAbove_val_eq {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; exact h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
    rfl

private lemma prismFace_cancel {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex k E) (i : Fin k) :
    simplexFace (prismSimplex H s i.castSucc) i.castSucc.succ =
      simplexFace (prismSimplex H s i.succ) i.succ.castSucc := by
  have ht : (prismTime i.castSucc) ∘ i.castSucc.succ.succAbove =
      (prismTime i.succ) ∘ i.succ.castSucc.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply, prismTime, succAbove_val_eq, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hp : (prismProj i.castSucc) ∘ i.castSucc.succ.succAbove =
      (prismProj i.succ) ∘ i.succ.castSucc.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply, prismProj, succAbove_val_eq, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  ext1 x
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, prismSimplex,
    _root_.stdSimplex.map_comp_apply, ht, hp]

private def prismSwap {k : ℕ} (p : Fin (k + 2) × Fin (k + 1)) : Fin (k + 2) × Fin (k + 1) :=
  (p.1.succAbove p.2,
    ⟨if p.2.val < p.1.val then p.1.val - 1 else p.1.val, by split_ifs <;> omega⟩)

private lemma prismSwap_involutive {k : ℕ} : Function.Involutive (prismSwap (k := k)) := by
  rintro ⟨i, j⟩
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [prismSwap, succAbove_val_eq] <;> split_ifs <;> omega

private lemma prismFace_inner {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex (k + 1) E) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    simplexFace (prismSimplex H s i) (i.succ.succAbove (i.succAbove j)) =
      prismSimplex H (simplexFace s (prismSwap (i, j)).1) (prismSwap (i, j)).2 := by
  have ht : (prismTime i) ∘ (i.succ.succAbove (i.succAbove j)).succAbove =
      prismTime (prismSwap (i, j)).2 := by
    funext v
    apply Fin.ext
    simp only [Function.comp_apply, prismTime, prismSwap, succAbove_val_eq, Fin.val_succ]
    split_ifs <;> omega
  have hp : (prismProj i) ∘ (i.succ.succAbove (i.succAbove j)).succAbove =
      (prismSwap (i, j)).1.succAbove ∘ prismProj (prismSwap (i, j)).2 := by
    funext v
    apply Fin.ext
    simp only [Function.comp_apply, prismProj, prismSwap, succAbove_val_eq, Fin.val_succ]
    split_ifs <;> omega
  ext1 x
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, prismSimplex,
    _root_.stdSimplex.map_comp_apply, ht, hp]

private lemma prismFace_ends {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex k E) (f g : C(E, F))
    (h0 : ∀ x, H (0, s x) = f (s x)) (h1 : ∀ x, H (1, s x) = g (s x)) :
    simplexFace (prismSimplex H s 0) 0 = f.comp s ∧
      simplexFace (prismSimplex H s (Fin.last k)) (Fin.last (k + 1)) = g.comp s := by
  have ht0 : (prismTime (0 : Fin (k + 1))) ∘ (0 : Fin (k + 2)).succAbove = fun _ => 0 := by
    funext j; apply Fin.ext; simp [prismTime]
  have hp0 : (prismProj (0 : Fin (k + 1))) ∘ (0 : Fin (k + 2)).succAbove = id := by
    funext j; apply Fin.ext; simp [prismProj]
  have ht1 : (prismTime (Fin.last k)) ∘ (Fin.last (k + 1)).succAbove = fun _ => 1 := by
    funext j; apply Fin.ext
    simp only [Function.comp_apply, prismTime, succAbove_val_eq, Fin.val_last, Fin.val_one]
    split_ifs <;> omega
  have hp1 : (prismProj (Fin.last k)) ∘ (Fin.last (k + 1)).succAbove = id := by
    funext j; apply Fin.ext
    simp only [Function.comp_apply, prismProj, succAbove_val_eq, Fin.val_last, id_eq]
    split_ifs <;> omega
  constructor
  · ext1 x
    simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, prismSimplex,
      _root_.stdSimplex.map_comp_apply, ht0, hp0, _root_.stdSimplex.map_id_apply]
    have hval : (_root_.stdSimplex.map (fun _ : Fin (k + 1) => (0 : Fin 2)) x).val 1 = 0 := by
      change FunOnFinite.linearMap ℝ ℝ _ x.val (1 : Fin 2) = 0
      simp [FunOnFinite.linearMap_apply_apply]
    rw [hval]
    exact h0 x
  · ext1 x
    simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, prismSimplex,
      _root_.stdSimplex.map_comp_apply, ht1, hp1, _root_.stdSimplex.map_id_apply]
    have hval : (_root_.stdSimplex.map (fun _ : Fin (k + 1) => (1 : Fin 2)) x).val 1 = 1 := by
      change FunOnFinite.linearMap ℝ ℝ _ x.val (1 : Fin 2) = 1
      simp [FunOnFinite.linearMap_apply_apply, x.property.2]
    rw [hval]
    exact h1 x

private def prismOp {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(ℝ × E, F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain (k + 1) F :=
  Finsupp.linearCombination ℚ (fun s =>
    ∑ i : Fin (k + 1), (-1 : ℚ) ^ i.val • Finsupp.single (prismSimplex H s i) (1 : ℚ))

private lemma prismOp_single {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex k E) :
    prismOp H k (Finsupp.single s (1 : ℚ)) =
      ∑ i : Fin (k + 1), (-1 : ℚ) ^ i.val • Finsupp.single (prismSimplex H s i) (1 : ℚ) := by
  simp [prismOp, Finsupp.linearCombination_single]

private lemma boundary_single {D : Type} [TopologicalSpace D] {k : ℕ}
    (s : Simplex (k + 1) D) :
    boundary k (Finsupp.single s (1 : ℚ)) =
      ∑ i : Fin (k + 2), (-1 : ℚ) ^ i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  simp [boundary, Finsupp.linearCombination_single, Finsupp.smul_single]

private lemma prismOp_chainIn {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) {S : Set E} {T : Set F}
    (hT : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, H (t, z) ∈ T)
    {c : Chain k E} (hc : ChainIn S c) :
    ChainIn T (prismOp H k c) := by
  classical
  intro r hr y
  by_contra hy
  apply hr
  have hc_sum : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    ext x
    simp [Finsupp.smul_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finsupp.mem_support_iff]
  rw [hc_sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul, prismOp_single, Finsupp.smul_apply, Finsupp.finsetSum_apply]
  have hzero : (∑ i : Fin (k + 1),
      ((-1 : ℚ) ^ i.val • Finsupp.single (prismSimplex H s i) (1 : ℚ)) r) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : r ≠ prismSimplex H s i := by
      rintro rfl
      apply hy
      apply hT _ (hc s (Finsupp.mem_support_iff.mp hs) _)
      let w := _root_.stdSimplex.map (prismTime i) y
      refine ⟨w.property.1 1, ?_⟩
      have hsum := w.property.2
      rw [Fin.sum_univ_two] at hsum
      exact (le_add_of_nonneg_left (w.property.1 0)).trans hsum.le
    simp [Finsupp.single_eq_of_ne hne]
  rw [hzero, smul_zero]

private lemma prism_weighted_face {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex k E) (i : Fin (k + 1)) :
    (-1 : ℚ) ^ i.val • boundary k (Finsupp.single (prismSimplex H s i) (1 : ℚ)) =
      Finsupp.single (simplexFace (prismSimplex H s i) i.castSucc) (1 : ℚ) -
      Finsupp.single (simplexFace (prismSimplex H s i) i.succ) (1 : ℚ) +
      ∑ j : Fin k, (-1 : ℚ) ^ (i.val + (i.succ.succAbove (i.succAbove j)).val) •
        Finsupp.single (simplexFace (prismSimplex H s i) (i.succ.succAbove (i.succAbove j))) (1 : ℚ) := by
  have hsq : (-1 : ℚ) ^ i.val * (-1 : ℚ) ^ i.val = 1 := by rw [← mul_pow]; norm_num
  have hei : i.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
  rw [boundary_single, Fin.sum_univ_succAbove _ i.succ, Fin.sum_univ_succAbove _ i, hei]
  simp only [smul_add, Fin.val_succ, Fin.val_castSucc, Finset.smul_sum, smul_smul,
    pow_succ, ← mul_assoc, hsq, one_smul, one_mul, neg_one_smul, pow_add]
  abel

private lemma prism_outer_sum {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex k E) (f g : C(E, F))
    (h0 : ∀ x, H (0, s x) = f (s x)) (h1 : ∀ x, H (1, s x) = g (s x)) :
    (∑ i : Fin (k + 1),
        (Finsupp.single (simplexFace (prismSimplex H s i) i.castSucc) (1 : ℚ) -
         Finsupp.single (simplexFace (prismSimplex H s i) i.succ) (1 : ℚ))) =
      Finsupp.single (f.comp s) (1 : ℚ) - Finsupp.single (g.comp s) (1 : ℚ) := by
  obtain ⟨he0, he1⟩ := prismFace_ends H s f g h0 h1
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => Finsupp.single (simplexFace (prismSimplex H s i) i.succ) (1 : ℚ))]
  have hc : (∑ i : Fin k, Finsupp.single (simplexFace (prismSimplex H s i.castSucc) i.castSucc.succ) (1 : ℚ)) =
      ∑ i : Fin k, Finsupp.single (simplexFace (prismSimplex H s i.succ) i.succ.castSucc) (1 : ℚ) :=
    Finset.sum_congr rfl fun i _ => congrArg (fun u => Finsupp.single u (1 : ℚ)) (prismFace_cancel H s i)
  rw [hc, show (0 : Fin (k + 1)).castSucc = 0 from rfl,
    show (Fin.last k).succ = Fin.last (k + 1) from rfl, he0, he1]
  abel

private lemma prism_sign {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 1)) :
    (-1 : ℚ) ^ (i.val + (i.succ.succAbove (i.succAbove j)).val) =
      -((-1 : ℚ) ^ (prismSwap (i, j)).1.val * (-1 : ℚ) ^ (prismSwap (i, j)).2.val) := by
  rw [← pow_add]
  have hval : i.val + (i.succ.succAbove (i.succAbove j)).val =
      (prismSwap (i, j)).1.val + (prismSwap (i, j)).2.val + 1 := by
    simp only [prismSwap, succAbove_val_eq, Fin.val_succ]
    split_ifs <;> omega
  rw [hval, pow_succ]
  ring

private lemma prism_boundary_zero {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(ℝ × E, F)) (s : Simplex 0 E) (f g : C(E, F))
    (h0 : ∀ x, H (0, s x) = f (s x)) (h1 : ∀ x, H (1, s x) = g (s x)) :
    boundary 0 (prismOp H 0 (Finsupp.single s (1 : ℚ))) =
      Finsupp.single (f.comp s) (1 : ℚ) - Finsupp.single (g.comp s) (1 : ℚ) := by
  rw [prismOp_single, map_sum]
  simp only [map_smul, prism_weighted_face, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact prism_outer_sum H s f g h0 h1

private lemma prism_boundary_succ {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
    (H : C(ℝ × E, F)) (s : Simplex (k + 1) E) (f g : C(E, F))
    (h0 : ∀ x, H (0, s x) = f (s x)) (h1 : ∀ x, H (1, s x) = g (s x)) :
    boundary (k + 1) (prismOp H (k + 1) (Finsupp.single s (1 : ℚ))) =
      Finsupp.single (f.comp s) (1 : ℚ) - Finsupp.single (g.comp s) (1 : ℚ) -
        prismOp H k (boundary k (Finsupp.single s (1 : ℚ))) := by
  let e : Equiv.Perm (Fin (k + 2) × Fin (k + 1)) :=
    ⟨prismSwap, prismSwap, prismSwap_involutive, prismSwap_involutive⟩
  let term : Fin (k + 2) × Fin (k + 1) → Chain (k + 1) F := fun p =>
    ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
      Finsupp.single (prismSimplex H (simplexFace s p.1) p.2) (1 : ℚ)
  have hreindex : (∑ i, ∑ j, term (prismSwap (i, j))) = ∑ i, ∑ j, term (i, j) := by
    have h := Equiv.sum_comp e term
    simp only [Fintype.sum_prod_type] at h
    exact h
  rw [prismOp_single, map_sum]
  simp only [map_smul, prism_weighted_face, Finset.sum_add_distrib, prism_outer_sum H s f g h0 h1,
    prismFace_inner, prism_sign, neg_smul, Finset.sum_neg_distrib]
  rw [boundary_single, map_sum]
  simp only [map_smul, prismOp_single, Finset.smul_sum, smul_smul]
  rw [hreindex, sub_eq_add_neg (Finsupp.single (f.comp s) (1 : ℚ) - Finsupp.single (g.comp s) (1 : ℚ))]

theorem proof_H2 : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  intro E F _ _ S T k c hc hcyc f g H hH
  refine ⟨prismOp H k c, prismOp_chainIn H (fun z hz => (hH z hz).2.2) hc, ?_⟩
  have hc_sum : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    ext x
    simp [Finsupp.smul_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finsupp.mem_support_iff]
  let pushF : Chain k E →ₗ[ℚ] Chain k F :=
    Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (f.comp s) (1 : ℚ))
  let pushG : Chain k E →ₗ[ℚ] Chain k F :=
    Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (g.comp s) (1 : ℚ))
  cases k with
  | zero =>
    rw [hc_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have hsS : ∀ x, s x ∈ S := hc s (Finsupp.mem_support_iff.mp hs)
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simpa [pushF, pushG, Finsupp.linearCombination_single] using
      prism_boundary_zero H s f g (fun x => (hH _ (hsS x)).1) (fun x => (hH _ (hsS x)).2.1)
  | succ k =>
    have hbd : boundary k c = 0 := hcyc
    have hmain : boundary (k + 1) (prismOp H (k + 1) c) =
        pushF c - pushG c - prismOp H k (boundary k c) := by
      conv_lhs => rw [hc_sum]
      conv_rhs => rw [hc_sum]
      simp only [map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hsS : ∀ x, s x ∈ S := hc s (Finsupp.mem_support_iff.mp hs)
      simp only [map_smul, ← smul_sub]
      congr 1
      simpa [pushF, pushG, Finsupp.linearCombination_single] using
        prism_boundary_succ H s f g (fun x => (hH _ (hsS x)).1) (fun x => (hH _ (hsS x)).2.1)
    rw [hmain, hbd, map_zero, sub_zero]

end

end OMA.P_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1.H2 :=
  OMA.P_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1_H2.proof_H2
