import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R3

-- Step wp-hodge-conjecture.R2.H1.R1.H2.R3.H3: hypothesis H3 of reduction wp-hodge-conjecture.R2.H1.R1.H2.R3
-- Credit: @benfavre

namespace OMA.P_wp_hodge_conjecture_R2_H1_R1_H2_R3_H3

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

private abbrev AVert (k N : ℕ) := Fin (k + 1) → BarySimplex N
private abbrev AChain (k N : ℕ) := AVert k N →₀ ℚ

private lemma single_eq_smul {α : Type*} (x : α) (q : ℚ) :
    Finsupp.single x q = q • Finsupp.single x (1 : ℚ) := by
  simp

private lemma eq_of_single_apply_ne_zero {α : Type*} {x y : α} {q : ℚ}
    (h : Finsupp.single x q y ≠ 0) : y = x := by
  by_contra hne
  exact h (Finsupp.single_eq_of_ne hne)

private noncomputable def affMap {k N : ℕ} (v : AVert k N) : Simplex k (BarySimplex N) where
  toFun t := ⟨fun j => ∑ i : Fin (k + 1), t.val i * (v i).val j, by
    refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j), ?_⟩
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin (k + 1), ∑ j : Fin (N + 1), t.val i * (v i).val j = t.val i := fun i => by
      rw [← Finset.mul_sum, (v i).2.2, mul_one]
    simp_rw [h1]
    exact t.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private lemma affMap_apply_val {k N : ℕ} (v : AVert k N) (t : BarySimplex k) (j : Fin (N + 1)) :
    ((affMap v t) : Fin (N + 1) → ℝ) j = ∑ i : Fin (k + 1), t.val i * (v i).val j := rfl

private lemma affMap_idVerts (N : ℕ) :
    affMap (stdSimplex.vertex (S := ℝ) (X := Fin (N + 1))) = ContinuousMap.id (BarySimplex N) := by
  ext t j
  change ((affMap (stdSimplex.vertex (S := ℝ) (X := Fin (N + 1))) t) : Fin (N + 1) → ℝ) j = t.val j
  rw [affMap_apply_val]
  simp [Pi.single_apply]

private lemma affMap_comp {m k N : ℕ} (φ : AVert k N) (w : AVert m k) :
    (affMap φ).comp (affMap w) = affMap (fun i => affMap φ (w i)) := by
  ext t j
  change ∑ a : Fin (k + 1), (∑ i : Fin (m + 1), t.val i * (w i).val a) * (φ a).val j =
    ∑ i : Fin (m + 1), t.val i * (∑ a : Fin (k + 1), (w i).val a * (φ a).val j)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private def aFace {k N : ℕ} (v : AVert (k + 1) N) (i : Fin (k + 2)) : AVert k N :=
  fun j => v (i.succAbove j)

private lemma simplexFace_affMap {k N : ℕ} (v : AVert (k + 1) N) (i : Fin (k + 2)) :
    simplexFace (affMap v) i = affMap (aFace v i) := by
  ext t j
  change ∑ a : Fin (k + 2), (stdSimplex.map i.succAbove t).val a * (v a).val j =
    ∑ l : Fin (k + 1), t.val l * (v (i.succAbove l)).val j
  have hmap : ∀ a : Fin (k + 2),
      (stdSimplex.map i.succAbove t).val a = ∑ x : Fin (k + 1) with i.succAbove x = a, t.val x :=
    fun a => FunOnFinite.linearMap_apply_apply ℝ ℝ i.succAbove t.val a
  simp_rw [hmap]
  rw [Fin.sum_univ_succAbove _ i]
  have hzero : (∑ x : Fin (k + 1) with i.succAbove x = i, t.val x) * (v i).val j = 0 := by
    have hempty : Finset.univ.filter (fun x : Fin (k + 1) => i.succAbove x = i) = ∅ := by
      ext x
      simp [Fin.succAbove_ne]
    rw [hempty, Finset.sum_empty, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsing : Finset.univ.filter (fun x : Fin (k + 1) => i.succAbove x = i.succAbove l) = {l} := by
    ext x
    simp [(Fin.succAbove_right_injective).eq_iff]
  rw [hsing, Finset.sum_singleton]

private lemma simplexFace_comp {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (s : Simplex (k + 1) E) (i : Fin (k + 2)) :
    simplexFace (f.comp s) i = f.comp (simplexFace s i) := rfl

private noncomputable def aBoundary (k N : ℕ) : AChain (k + 1) N →ₗ[ℚ] AChain k N :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (aFace v i) ((-1 : ℚ) ^ i.val))

private lemma aBoundary_single {k N : ℕ} (v : AVert (k + 1) N) :
    aBoundary k N (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), Finsupp.single (aFace v i) ((-1 : ℚ) ^ i.val) := by
  simp [aBoundary]

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex (k + 1) E) :
    boundary k (Finsupp.single s 1) =
      ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

private def swapPair {k : ℕ} : (Fin (k + 3) × Fin (k + 2)) ≃ (Fin (k + 3) × Fin (k + 2)) where
  toFun p := (p.1.succAbove p.2, p.2.predAbove p.1)
  invFun p := (p.1.succAbove p.2, p.2.predAbove p.1)
  left_inv p := by
    ext <;> simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  right_inv p := by
    ext <;> simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

private lemma sign_swapPair {k : ℕ} (p : Fin (k + 3) × Fin (k + 2)) :
    (-1 : ℚ) ^ (swapPair p).1.val * (-1 : ℚ) ^ (swapPair p).2.val =
      - ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) := by
  rcases p with ⟨i, j⟩
  simp only [swapPair, Equiv.coe_fn_mk]
  rcases Fin.lt_or_le j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hi : 1 ≤ i.val := by
      have : j.val < i.val := h
      omega
    have hval : (i.pred (Fin.ne_zero_of_lt h)).val + 1 = i.val := by
      simp [Fin.val_pred]
      omega
    rw [← hval, pow_succ, Fin.val_castSucc]
    ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    simp only [Fin.val_succ, Fin.coe_castPred, pow_succ]
    ring

private lemma sum_eq_zero_of_invol {α M : Type*} [Fintype α] [AddCommGroup M] [Module ℚ M]
    (e : α ≃ α) (f : α → M) (h : ∀ x, f (e x) = - f x) :
    ∑ x : α, f x = 0 := by
  have h1 : ∑ x : α, f x = ∑ x : α, f (e x) := (Equiv.sum_comp e f).symm
  have h2 : ∑ x : α, f (e x) = - ∑ x : α, f x := by
    simp_rw [h, Finset.sum_neg_distrib]
  have h3 : (2 : ℚ) • (∑ x : α, f x) = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (∑ x : α, f x)]
    rw [← h2, ← h1]
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

private lemma aBoundary_comp_aBoundary (k N : ℕ) (α : AChain (k + 2) N) :
    aBoundary k N (aBoundary (k + 1) N α) = 0 := by
  refine Finsupp.induction_linear α (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  rw [single_eq_smul, map_smul, map_smul]
  suffices h : aBoundary k N (aBoundary (k + 1) N (Finsupp.single v 1)) = 0 by
    rw [h, smul_zero]
  rw [aBoundary_single, map_sum]
  have hterm : ∀ i : Fin (k + 3),
      aBoundary k N (Finsupp.single (aFace v i) ((-1 : ℚ) ^ i.val)) =
        ∑ j : Fin (k + 2), Finsupp.single (aFace (aFace v i) j)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val) := fun i => by
    rw [single_eq_smul, map_smul, aBoundary_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  refine sum_eq_zero_of_invol swapPair _ fun p => ?_
  have hface : aFace (aFace v (swapPair p).1) (swapPair p).2 = aFace (aFace v p.1) p.2 := by
    funext l
    exact congrArg v (Fin.succAbove_succAbove_succAbove_predAbove p.1 p.2 l)
  rw [hface, sign_swapPair, Finsupp.single_neg]

private lemma boundary_comp_boundary (k : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (k + 2) E) :
    boundary k (boundary (k + 1) c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun s q => ?_)
  rw [single_eq_smul, map_smul, map_smul]
  suffices h : boundary k (boundary (k + 1) (Finsupp.single s 1)) = 0 by
    rw [h, smul_zero]
  rw [boundary_single, map_sum]
  have hterm : ∀ i : Fin (k + 3),
      boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) =
        ∑ j : Fin (k + 2), Finsupp.single (simplexFace (simplexFace s i) j)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val) := fun i => by
    rw [single_eq_smul, map_smul, boundary_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  refine sum_eq_zero_of_invol swapPair _ fun p => ?_
  have hface : simplexFace (simplexFace s (swapPair p).1) (swapPair p).2 =
      simplexFace (simplexFace s p.1) p.2 := by
    ext t
    simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    congr 2
    funext l
    exact Fin.succAbove_succAbove_succAbove_predAbove p.1 p.2 l
  rw [hface, sign_swapPair, Finsupp.single_neg]

private noncomputable def push {k N : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E) :
    AChain k N →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (s.comp (affMap v)) 1)

private lemma push_single {k N : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (v : AVert k N) :
    push s (Finsupp.single v 1) = Finsupp.single (s.comp (affMap v)) 1 := by
  simp [push]

private lemma push_idVerts {N : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E) :
    push s (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (N + 1))) 1) =
      Finsupp.single s 1 := by
  rw [push_single, affMap_idVerts]
  rfl

private lemma boundary_push {k N : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (α : AChain (k + 1) N) :
    boundary k (push s α) = push s (aBoundary k N α) := by
  refine Finsupp.induction_linear α (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [push_single, boundary_single, aBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_smul (aFace v i), map_smul, push_single, Finsupp.smul_single, smul_eq_mul, mul_one,
    simplexFace_comp, simplexFace_affMap]

private noncomputable def affPush {m k N : ℕ} (φ : AVert k N) :
    AChain m k →ₗ[ℚ] AChain m N :=
  Finsupp.linearCombination ℚ (fun w => Finsupp.single (fun i => affMap φ (w i)) 1)

private lemma affPush_single {m k N : ℕ} (φ : AVert k N) (w : AVert m k) :
    affPush φ (Finsupp.single w 1) = Finsupp.single (fun i => affMap φ (w i)) 1 := by
  simp [affPush]

private lemma push_affPush {m k N : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex N E) (φ : AVert k N) (α : AChain m k) :
    push s (affPush φ α) = push (s.comp (affMap φ)) α := by
  refine Finsupp.induction_linear α (by simp) (fun a b ha hb => by simp [ha, hb]) (fun w q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [affPush_single, push_single, push_single, ← affMap_comp]
  rfl

private lemma aBoundary_affPush {m k N : ℕ} (φ : AVert k N) (α : AChain (m + 1) k) :
    aBoundary m N (affPush φ α) = affPush φ (aBoundary m k α) := by
  refine Finsupp.induction_linear α (by simp) (fun a b ha hb => by simp [ha, hb]) (fun w q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [affPush_single, aBoundary_single, aBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_smul (aFace w i), map_smul, affPush_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

private noncomputable def bary {k N : ℕ} (v : AVert k N) : BarySimplex N :=
  ⟨fun j => (∑ i : Fin (k + 1), (v i).val j) / (k + 1 : ℝ), by
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    refine ⟨fun j => div_nonneg (Finset.sum_nonneg fun i _ => (v i).2.1 j) hk.le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_comm]
    have h1 : ∀ i : Fin (k + 1), ∑ j : Fin (N + 1), (v i).val j = 1 := fun i => (v i).2.2
    simp_rw [h1]
    simp [Finset.sum_const, nsmul_eq_mul, div_self hk.ne']⟩

private lemma bary_val {k N : ℕ} (v : AVert k N) (j : Fin (N + 1)) :
    (bary v).val j = (∑ i : Fin (k + 1), (v i).val j) / (k + 1 : ℝ) := rfl

private lemma affMap_bary {m k N : ℕ} (φ : AVert k N) (w : AVert m k) :
    affMap φ (bary w) = bary (fun i => affMap φ (w i)) := by
  ext j
  change ((affMap φ (bary w)) : Fin (N + 1) → ℝ) j = (bary (fun i => affMap φ (w i))).val j
  simp only [affMap_apply_val, bary_val]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

private noncomputable def aCone {N : ℕ} (b : BarySimplex N) (k : ℕ) :
    AChain k N →ₗ[ℚ] AChain (k + 1) N :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons b v) 1)

private lemma aCone_single {N : ℕ} (b : BarySimplex N) (k : ℕ) (v : AVert k N) :
    aCone b k (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
  simp [aCone]

private lemma affPush_aCone {m k N : ℕ} (φ : AVert k N) (b : BarySimplex k) (α : AChain m k) :
    affPush φ (aCone b m α) = aCone (affMap φ b) m (affPush φ α) := by
  refine Finsupp.induction_linear α (by simp) (fun a b ha hb => by simp [ha, hb]) (fun w q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [aCone_single, affPush_single, affPush_single, aCone_single]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

private lemma aFace_cons_zero {k N : ℕ} (b : BarySimplex N) (v : AVert k N) :
    aFace (Fin.cons b v) 0 = v := by
  funext j
  simp [aFace]

private lemma aFace_cons_succ {k N : ℕ} (b : BarySimplex N) (v : AVert (k + 1) N)
    (i : Fin (k + 2)) :
    aFace (Fin.cons b v) i.succ = Fin.cons b (aFace v i) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · have h0 : i.succ.succAbove 0 = 0 := by
      simp [Fin.succAbove]
    simp [aFace, h0]
  · intro l
    have hl : i.succ.succAbove l.succ = (i.succAbove l).succ := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp <;> omega
    simp [aFace, hl]

private noncomputable def aug {N : ℕ} : AChain 0 N →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private lemma aug_aBoundary_zero {N : ℕ} (α : AChain 1 N) :
    aug (aBoundary 0 N α) = 0 := by
  refine Finsupp.induction_linear α (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  rw [single_eq_smul, map_smul, map_smul]
  suffices h : aug (aBoundary 0 N (Finsupp.single v 1)) = 0 by rw [h, smul_zero]
  rw [aBoundary_single, Fin.sum_univ_two]
  simp [aug]

private lemma aBoundary_aCone_zero {N : ℕ} (b : BarySimplex N) (α : AChain 0 N) :
    aBoundary 0 N (aCone b 0 α) = α - aug α • Finsupp.single (fun _ => b) 1 := by
  refine Finsupp.induction_linear α (by simp)
    (fun x y hx hy => by simp [hx, hy, add_smul]; abel) (fun v q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, smul_assoc, ← smul_sub]
  congr 1
  rw [aCone_single, aBoundary_single, Fin.sum_univ_two, aFace_cons_zero]
  have h1 : aFace (Fin.cons b v) 1 = (fun _ : Fin 1 => b) := by
    funext j
    fin_cases j
    simp [aFace]
  rw [h1]
  simp [aug, sub_eq_add_neg]

private lemma aBoundary_aCone_succ {N : ℕ} (b : BarySimplex N) (k : ℕ) (α : AChain (k + 1) N) :
    aBoundary (k + 1) N (aCone b (k + 1) α) = α - aCone b k (aBoundary k N α) := by
  refine Finsupp.induction_linear α (by simp)
    (fun x y hx hy => by simp [hx, hy]; abel) (fun v q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
  congr 1
  rw [aCone_single, aBoundary_single, Fin.sum_univ_succ, aFace_cons_zero,
    aBoundary_single, map_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, mul_neg_one, Finsupp.single_neg,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aFace_cons_succ, single_eq_smul (aFace v i), map_smul, aCone_single, Finsupp.smul_single,
    smul_eq_mul, mul_one]

private noncomputable def aSd : ∀ (k N : ℕ), AChain k N →ₗ[ℚ] AChain k N
  | 0, _ => LinearMap.id
  | k + 1, N =>
      Finsupp.linearCombination ℚ (fun v =>
        aCone (bary v) k (aSd k N (aBoundary k N (Finsupp.single v 1))))

private lemma aSd_zero (N : ℕ) (α : AChain 0 N) : aSd 0 N α = α := rfl

private lemma aSd_succ_single (k N : ℕ) (v : AVert (k + 1) N) :
    aSd (k + 1) N (Finsupp.single v 1) =
      aCone (bary v) k (aSd k N (aBoundary k N (Finsupp.single v 1))) := by
  simp [aSd]

private lemma aBoundary_aSd : ∀ (k N : ℕ) (α : AChain (k + 1) N),
    aBoundary k N (aSd (k + 1) N α) = aSd k N (aBoundary k N α)
  | 0, N, α => by
      refine Finsupp.induction_linear α (by simp) (fun x y hx hy => by simp [hx, hy]) (fun v q => ?_)
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [aSd_succ_single, aSd_zero, aBoundary_aCone_zero, aug_aBoundary_zero,
        zero_smul, sub_zero]
  | k + 1, N, α => by
      refine Finsupp.induction_linear α (by simp) (fun x y hx hy => by simp [hx, hy]) (fun v q => ?_)
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [aSd_succ_single, aBoundary_aCone_succ, aBoundary_aSd k N, aBoundary_comp_aBoundary,
        map_zero, map_zero, sub_zero]

private lemma affPush_aSd : ∀ (m k N : ℕ) (φ : AVert k N) (α : AChain m k),
    affPush φ (aSd m k α) = aSd m N (affPush φ α)
  | 0, _, _, _, _ => rfl
  | m + 1, k, N, φ, α => by
      refine Finsupp.induction_linear α (by simp) (fun x y hx hy => by simp [hx, hy]) (fun w q => ?_)
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [aSd_succ_single, affPush_single, aSd_succ_single, affPush_aCone, affMap_bary,
        affPush_aSd m k N φ, ← aBoundary_affPush, affPush_single]

private noncomputable def aT : ∀ (k N : ℕ), AChain k N →ₗ[ℚ] AChain (k + 1) N
  | 0, _ => 0
  | k + 1, N =>
      Finsupp.linearCombination ℚ (fun v =>
        aCone (bary v) (k + 1)
          (Finsupp.single v 1 - aSd (k + 1) N (Finsupp.single v 1) -
            aT k N (aBoundary k N (Finsupp.single v 1))))

private lemma aT_zero (N : ℕ) (α : AChain 0 N) : aT 0 N α = 0 := rfl

private lemma aT_succ_single (k N : ℕ) (v : AVert (k + 1) N) :
    aT (k + 1) N (Finsupp.single v 1) =
      aCone (bary v) (k + 1)
        (Finsupp.single v 1 - aSd (k + 1) N (Finsupp.single v 1) -
          aT k N (aBoundary k N (Finsupp.single v 1))) := by
  simp [aT]

private lemma aBoundary_aT : ∀ (k N : ℕ) (α : AChain (k + 1) N),
    aBoundary (k + 1) N (aT (k + 1) N α) + aT k N (aBoundary k N α) =
      α - aSd (k + 1) N α
  | 0, N, α => by
      refine Finsupp.induction_linear α (by simp)
        (fun x y hx hy => by
          simp only [map_add]
          calc aBoundary 1 N (aT 1 N x) + aBoundary 1 N (aT 1 N y) +
                (aT 0 N (aBoundary 0 N x) + aT 0 N (aBoundary 0 N y))
              = (aBoundary 1 N (aT 1 N x) + aT 0 N (aBoundary 0 N x)) +
                (aBoundary 1 N (aT 1 N y) + aT 0 N (aBoundary 0 N y)) := by abel
            _ = (x - aSd 1 N x) + (y - aSd 1 N y) := congrArg₂ (· + ·) hx hy
            _ = x + y - (aSd 1 N x + aSd 1 N y) := by abel)
        (fun v q => ?_)
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [aT_succ_single, aT_zero, sub_zero, add_zero, aBoundary_aCone_succ, map_sub,
        aBoundary_aSd 0 N, aSd_zero, sub_self, map_zero, sub_zero]
  | k + 1, N, α => by
      refine Finsupp.induction_linear α (by simp)
        (fun x y hx hy => by
          simp only [map_add]
          calc aBoundary (k + 2) N (aT (k + 2) N x) + aBoundary (k + 2) N (aT (k + 2) N y) +
                (aT (k + 1) N (aBoundary (k + 1) N x) + aT (k + 1) N (aBoundary (k + 1) N y))
              = (aBoundary (k + 2) N (aT (k + 2) N x) + aT (k + 1) N (aBoundary (k + 1) N x)) +
                (aBoundary (k + 2) N (aT (k + 2) N y) + aT (k + 1) N (aBoundary (k + 1) N y)) := by abel
            _ = (x - aSd (k + 2) N x) + (y - aSd (k + 2) N y) := congrArg₂ (· + ·) hx hy
            _ = x + y - (aSd (k + 2) N x + aSd (k + 2) N y) := by abel)
        (fun v q => ?_)
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [aT_succ_single, aBoundary_aCone_succ]
      have hinner :
          aBoundary (k + 1) N
            (Finsupp.single v 1 - aSd (k + 2) N (Finsupp.single v 1) -
              aT (k + 1) N (aBoundary (k + 1) N (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, aBoundary_aSd (k + 1) N]
        have hih := aBoundary_aT k N (aBoundary (k + 1) N (Finsupp.single v 1))
        rw [aBoundary_comp_aBoundary, map_zero, add_zero] at hih
        rw [hih, sub_self]
      rw [hinner, map_zero, sub_zero, sub_add_cancel]

private lemma affPush_aT : ∀ (m k N : ℕ) (φ : AVert k N) (α : AChain m k),
    affPush φ (aT m k α) = aT m N (affPush φ α)
  | 0, _, _, _, _ => by simp [aT]
  | m + 1, k, N, φ, α => by
      refine Finsupp.induction_linear α (by simp) (fun x y hx hy => by simp [hx, hy]) (fun w q => ?_)
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [aT_succ_single, affPush_single, aT_succ_single, affPush_aCone, affMap_bary]
      congr 1
      rw [map_sub, map_sub, affPush_single, affPush_aSd (m + 1) k N φ, affPush_single,
        affPush_aT m k N φ, ← aBoundary_affPush, affPush_single]

private noncomputable def sd (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s =>
    push s (aSd k k (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (k + 1))) 1)))

private noncomputable def chainT (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s =>
    push s (aT k k (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (k + 1))) 1)))

private lemma sd_single {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) :
    sd k (Finsupp.single s 1) =
      push s (aSd k k (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (k + 1))) 1)) := by
  simp [sd]

private lemma chainT_single {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) :
    chainT k (Finsupp.single s 1) =
      push s (aT k k (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (k + 1))) 1)) := by
  simp [chainT]

private lemma sd_push {k N : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (α : AChain k N) :
    sd k (push s α) = push s (aSd k N α) := by
  refine Finsupp.induction_linear α (by simp) (fun x y hx hy => by simp [hx, hy]) (fun v q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [push_single, sd_single, ← push_affPush, affPush_aSd, affPush_single]
  have hv : (fun i : Fin (k + 1) => affMap v (stdSimplex.vertex (S := ℝ) i)) = v := by
    funext i
    ext j
    change ((affMap v (stdSimplex.vertex (S := ℝ) i)) : Fin (N + 1) → ℝ) j = (v i).val j
    rw [affMap_apply_val]
    simp [Pi.single_apply]
  rw [hv]

private lemma sd_iter_single {k : ℕ} {E : Type*} [TopologicalSpace E] (r : ℕ) (s : Simplex k E) :
    (sd k)^[r] (Finsupp.single s 1) =
      push s ((aSd k k)^[r] (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (k + 1))) 1)) := by
  induction r with
  | zero => exact (push_idVerts s).symm
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sd_push]

private lemma simplexFace_eq_comp_affMap {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) :
    simplexFace s i = s.comp (affMap (aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i)) := by
  rw [← simplexFace_affMap, affMap_idVerts]
  rfl

private lemma boundary_sd {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary k (sd (k + 1) c) = sd k (boundary k c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy]) (fun s q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [sd_single, boundary_push, aBoundary_aSd, boundary_single, map_sum, aBoundary_single,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_smul (simplexFace s i), single_eq_smul (aFace _ i), map_smul, map_smul, map_smul]
  congr 1
  rw [sd_single, simplexFace_eq_comp_affMap, ← push_affPush, affPush_aSd, affPush_single]
  have hv : (fun j : Fin (k + 1) =>
      affMap (aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i)
        (stdSimplex.vertex (S := ℝ) j)) =
      aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i := by
    funext j
    ext l
    change ((affMap (aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i)
      (stdSimplex.vertex (S := ℝ) j)) : Fin (k + 2) → ℝ) l =
      (aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i j).val l
    rw [affMap_apply_val]
    simp [Pi.single_apply]
  rw [hv]

private lemma boundary_sd_iter {k : ℕ} {E : Type*} [TopologicalSpace E] (r : ℕ)
    (c : Chain (k + 1) E) :
    boundary k ((sd (k + 1))^[r] c) = (sd k)^[r] (boundary k c) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', boundary_sd, ih]

private lemma boundary_chainT {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary (k + 1) (chainT (k + 1) c) + chainT k (boundary k c) = c - sd (k + 1) c := by
  refine Finsupp.induction_linear c (by simp)
    (fun x y hx hy => by
      simp only [map_add]
      calc boundary (k + 1) (chainT (k + 1) x) + boundary (k + 1) (chainT (k + 1) y) +
            (chainT k (boundary k x) + chainT k (boundary k y))
          = (boundary (k + 1) (chainT (k + 1) x) + chainT k (boundary k x)) +
            (boundary (k + 1) (chainT (k + 1) y) + chainT k (boundary k y)) := by abel
        _ = (x - sd (k + 1) x) + (y - sd (k + 1) y) := congrArg₂ (· + ·) hx hy
        _ = x + y - (sd (k + 1) x + sd (k + 1) y) := by abel)
    (fun s q => ?_)
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
  congr 1
  rw [chainT_single, boundary_push, sd_single, ← push_idVerts s, ← map_sub, ← aBoundary_aT k (k + 1),
    map_add]
  congr 1
  rw [push_idVerts, boundary_single, map_sum, aBoundary_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_smul (simplexFace s i), single_eq_smul (aFace _ i), map_smul, map_smul, map_smul]
  congr 1
  rw [chainT_single, simplexFace_eq_comp_affMap, ← push_affPush, affPush_aT, affPush_single]
  have hv : (fun j : Fin (k + 1) =>
      affMap (aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i)
        (stdSimplex.vertex (S := ℝ) j)) =
      aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i := by
    funext j
    ext l
    change ((affMap (aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i)
      (stdSimplex.vertex (S := ℝ) j)) : Fin (k + 2) → ℝ) l =
      (aFace (stdSimplex.vertex (S := ℝ) (X := Fin (k + 2))) i j).val l
    rw [affMap_apply_val]
    simp [Pi.single_apply]
  rw [hv]

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs
  exact False.elim (hs rfl)

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) :
    ChainIn X (a + b) := by
  intro s hs t
  by_cases h1 : a s ≠ 0
  · exact ha s h1 t
  · push Not at h1
    have h2 : b s ≠ 0 := by
      intro h2
      exact hs (by simp [h1, h2])
    exact hb s h2 t

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (q : ℚ) {a : Chain k E} (ha : ChainIn X a) :
    ChainIn X (q • a) := by
  intro s hs t
  exact ha s (fun h => hs (by simp [h])) t

private lemma chainIn_sum {ι : Type*} {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (h : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | insert a s has ih =>
      rw [Finset.sum_insert has]
      exact chainIn_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma chainIn_push {k N : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {s : Simplex N E} (hs : ∀ t, s t ∈ X) (α : AChain k N) :
    ChainIn X (push s α) := by
  refine Finsupp.induction_linear α (by simpa using chainIn_zero X)
    (fun a b ha hb => by rw [map_add]; exact chainIn_add ha hb)
    (fun v q => ?_)
  rw [single_eq_smul, map_smul, push_single]
  refine chainIn_smul q ?_
  intro σ hσ t
  have hEq : σ = s.comp (affMap v) := eq_of_single_apply_ne_zero hσ
  subst hEq
  exact hs (affMap v t)

private lemma chainIn_boundary {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain (k + 1) E} (hc : ChainIn X c) :
    ChainIn X (boundary k c) := by
  rw [boundary, Finsupp.linearCombination_apply, Finsupp.sum]
  refine chainIn_sum _ _ fun s hs => chainIn_smul _ (chainIn_sum _ _ fun i _ => ?_)
  intro τ hτ t
  have hEq : τ = simplexFace s i := eq_of_single_apply_ne_zero hτ
  subst hEq
  exact hc s (Finsupp.mem_support_iff.mp hs) (stdSimplex.map i.succAbove t)

private lemma chainIn_sd {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) :
    ChainIn X (sd k c) := by
  rw [sd, Finsupp.linearCombination_apply, Finsupp.sum]
  refine chainIn_sum _ _ fun s hs => chainIn_smul _ (chainIn_push ?_ _)
  exact hc s (Finsupp.mem_support_iff.mp hs)

private lemma chainIn_sd_iter {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn X ((sd k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact chainIn_sd ih

private lemma chainIn_chainT {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) :
    ChainIn X (chainT k c) := by
  rw [chainT, Finsupp.linearCombination_apply, Finsupp.sum]
  refine chainIn_sum _ _ fun s hs => chainIn_smul _ (chainIn_push ?_ _)
  exact hc s (Finsupp.mem_support_iff.mp hs)

private def InConv {k N : ℕ} (C : Set (Fin (N + 1) → ℝ)) (α : AChain k N) : Prop :=
  ∀ v, α v ≠ 0 → ∀ i : Fin (k + 1), (v i).val ∈ C

private lemma inConv_zero {k N : ℕ} (C : Set (Fin (N + 1) → ℝ)) :
    InConv C (0 : AChain k N) := fun _ h => False.elim (h rfl)

private lemma inConv_add {k N : ℕ} {C : Set (Fin (N + 1) → ℝ)} {α β : AChain k N}
    (hα : InConv C α) (hβ : InConv C β) : InConv C (α + β) := by
  intro v hv i
  by_cases h1 : α v ≠ 0
  · exact hα v h1 i
  · push Not at h1
    exact hβ v (fun h2 => hv (by simp [h1, h2])) i

private lemma inConv_smul {k N : ℕ} {C : Set (Fin (N + 1) → ℝ)} (q : ℚ) {α : AChain k N}
    (hα : InConv C α) : InConv C (q • α) :=
  fun v hv i => hα v (fun h => hv (by simp [h])) i

private lemma inConv_sum {ι : Type*} {k N : ℕ} {C : Set (Fin (N + 1) → ℝ)}
    (S : Finset ι) (f : ι → AChain k N) (h : ∀ i ∈ S, InConv C (f i)) :
    InConv C (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using inConv_zero C
  | insert a s has ih =>
      rw [Finset.sum_insert has]
      exact inConv_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma bary_mem_convex {k N : ℕ} {C : Set (Fin (N + 1) → ℝ)} (hC : Convex ℝ C)
    {v : AVert k N} (hv : ∀ i, (v i).val ∈ C) :
    (bary v).val ∈ C := by
  have hsum : (bary v).val = ∑ i : Fin (k + 1), ((1 : ℝ) / (k + 1 : ℝ)) • (v i).val := by
    ext j
    simp [bary_val, div_eq_inv_mul, Finset.mul_sum]
  rw [hsum]
  refine hC.sum_mem (fun _ _ => by positivity) ?_ (fun i _ => hv i)
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  simp [hk]

private lemma inConv_aCone {k N : ℕ} {C : Set (Fin (N + 1) → ℝ)} {b : BarySimplex N}
    (hb : b.val ∈ C) {α : AChain k N} (hα : InConv C α) :
    InConv C (aCone b k α) := by
  rw [aCone, Finsupp.linearCombination_apply, Finsupp.sum]
  refine inConv_sum _ _ fun v hv => inConv_smul _ ?_
  intro w hw j
  have hEq : w = Fin.cons b v := eq_of_single_apply_ne_zero hw
  subst hEq
  refine Fin.cases hb (fun l => hα v (Finsupp.mem_support_iff.mp hv) l) j

private lemma inConv_aBoundary {k N : ℕ} {C : Set (Fin (N + 1) → ℝ)} {α : AChain (k + 1) N}
    (hα : InConv C α) : InConv C (aBoundary k N α) := by
  rw [aBoundary, Finsupp.linearCombination_apply, Finsupp.sum]
  refine inConv_sum _ _ fun v hv => inConv_smul _ (inConv_sum _ _ fun i _ => ?_)
  intro w hw j
  have hEq : w = aFace v i := eq_of_single_apply_ne_zero hw
  subst hEq
  exact hα v (Finsupp.mem_support_iff.mp hv) (i.succAbove j)

private lemma inConv_aSd : ∀ {k N : ℕ} {C : Set (Fin (N + 1) → ℝ)}, Convex ℝ C →
    ∀ {α : AChain k N}, InConv C α → InConv C (aSd k N α)
  | 0, _, _, _, _, hα => hα
  | k + 1, N, C, hC, α, hα => by
      rw [aSd, Finsupp.linearCombination_apply, Finsupp.sum]
      refine inConv_sum _ _ fun v hv => inConv_smul _ ?_
      have hvC : ∀ i, (v i).val ∈ C := hα v (Finsupp.mem_support_iff.mp hv)
      refine inConv_aCone (bary_mem_convex hC hvC) (inConv_aSd hC (inConv_aBoundary ?_))
      intro w hw i
      have hEq : w = v := eq_of_single_apply_ne_zero hw
      subst hEq
      exact hvC i

private def SmallMesh {k N : ℕ} (D : ℝ) (α : AChain k N) : Prop :=
  ∀ v, α v ≠ 0 → ∀ i j : Fin (k + 1), dist (v i) (v j) ≤ D

private lemma smallMesh_zero {k N : ℕ} (D : ℝ) : SmallMesh D (0 : AChain k N) :=
  fun _ h => False.elim (h rfl)

private lemma smallMesh_add {k N : ℕ} {D : ℝ} {α β : AChain k N}
    (hα : SmallMesh D α) (hβ : SmallMesh D β) : SmallMesh D (α + β) := by
  intro v hv i j
  by_cases h1 : α v ≠ 0
  · exact hα v h1 i j
  · push Not at h1
    exact hβ v (fun h2 => hv (by simp [h1, h2])) i j

private lemma smallMesh_smul {k N : ℕ} {D : ℝ} (q : ℚ) {α : AChain k N}
    (hα : SmallMesh D α) : SmallMesh D (q • α) :=
  fun v hv i j => hα v (fun h => hv (by simp [h])) i j

private lemma smallMesh_sum {ι : Type*} {k N : ℕ} {D : ℝ}
    (S : Finset ι) (f : ι → AChain k N) (h : ∀ i ∈ S, SmallMesh D (f i)) :
    SmallMesh D (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using smallMesh_zero D
  | insert a s has ih =>
      rw [Finset.sum_insert has]
      exact smallMesh_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma dist_bary_vertex_le {k N : ℕ} {v : AVert (k + 1) N} {D : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (j : Fin (k + 2)) :
    dist (bary v).val (v j).val ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * D := by
  rw [dist_eq_norm]
  have hdiff : (bary v).val - (v j).val =
      ((1 : ℝ) / (k + 2 : ℝ)) • ∑ i : Fin (k + 2), ((v i).val - (v j).val) := by
    ext l
    simp only [Pi.sub_apply, bary_val, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hk : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk, hk2]
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum_le : ‖∑ i : Fin (k + 2), ((v i).val - (v j).val)‖ ≤ (k + 1 : ℝ) * D := by
    calc ‖∑ i : Fin (k + 2), ((v i).val - (v j).val)‖
        ≤ ∑ i : Fin (k + 2), ‖(v i).val - (v j).val‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.univ.erase j, ‖(v i).val - (v j).val‖ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, norm_zero, zero_add]
      _ ≤ ∑ _i ∈ Finset.univ.erase j, D :=
            Finset.sum_le_sum fun i _ => by simpa [Subtype.dist_eq, dist_eq_norm] using hv i j
      _ = (k + 1 : ℝ) * D := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  calc ((1 : ℝ) / (k + 2 : ℝ)) * ‖∑ i : Fin (k + 2), ((v i).val - (v j).val)‖
      ≤ ((1 : ℝ) / (k + 2 : ℝ)) * ((k + 1 : ℝ) * D) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) * D := by ring

private lemma smallMesh_aSd_single : ∀ {k N : ℕ} {D : ℝ}, 0 ≤ D → ∀ {v : AVert k N},
    (∀ i j, dist (v i) (v j) ≤ D) →
    SmallMesh (((k : ℝ) / (k + 1 : ℝ)) * D) (aSd k N (Finsupp.single v 1))
  | 0, _, D, _, v, _ => by
      intro w hw i j
      fin_cases i; fin_cases j
      simp
  | k + 1, N, D, hD, v, hv => by
      rw [aSd_succ_single]
      set R : ℝ := ((k + 1 : ℝ) / (k + 2 : ℝ)) * D
      have hratio : ((k : ℝ) / (k + 1 : ℝ)) * D ≤ R := by
        dsimp [R]
        refine mul_le_mul_of_nonneg_right ?_ hD
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      set C : Set (Fin (N + 1) → ℝ) := Metric.closedBall (bary v).val R
      have hCconv : Convex ℝ C := convex_closedBall _ _
      have hvC : ∀ l : Fin (k + 2), (v l).val ∈ C := fun l => by
        rw [Metric.mem_closedBall, dist_comm]
        exact dist_bary_vertex_le hv l
      have hbdC : InConv C (aBoundary k N (Finsupp.single v 1)) := by
        refine inConv_aBoundary ?_
        intro w hw l
        have hEq : w = v := eq_of_single_apply_ne_zero hw
        subst hEq
        exact hvC l
      have hsdC : InConv C (aSd k N (aBoundary k N (Finsupp.single v 1))) :=
        inConv_aSd hCconv hbdC
      have hsdMesh : SmallMesh R (aSd k N (aBoundary k N (Finsupp.single v 1))) := by
        rw [aBoundary_single, map_sum]
        refine smallMesh_sum _ _ fun i _ => ?_
        rw [single_eq_smul, map_smul]
        refine smallMesh_smul _ ?_
        have hface : SmallMesh (((k : ℝ) / (k + 1 : ℝ)) * D)
            (aSd k N (Finsupp.single (aFace v i) 1)) :=
          smallMesh_aSd_single hD (fun a b => hv (i.succAbove a) (i.succAbove b))
        intro w hw a b
        exact le_trans (hface w hw a b) hratio
      rw [aCone, Finsupp.linearCombination_apply, Finsupp.sum]
      refine smallMesh_sum _ _ fun w hw => smallMesh_smul _ ?_
      have hws : aSd k N (aBoundary k N (Finsupp.single v 1)) w ≠ 0 :=
        Finsupp.mem_support_iff.mp hw
      intro u hu i j
      have hEq : u = Fin.cons (bary v) w := eq_of_single_apply_ne_zero hu
      subst hEq
      have hR : 0 ≤ R := by dsimp [R]; positivity
      have hR' : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) * D = R := by
        dsimp [R]; push_cast; ring
      rw [hR']
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (by simpa using hR) (fun b => ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ, Subtype.dist_eq]
        rw [dist_comm]
        exact Metric.mem_closedBall.mp (hsdC w hws b)
      · intro a
        refine Fin.cases ?_ (fun b => ?_) j
        · simp only [Fin.cons_zero, Fin.cons_succ, Subtype.dist_eq]
          exact Metric.mem_closedBall.mp (hsdC w hws a)
        · simp only [Fin.cons_succ]
          exact hsdMesh w hws a b

private lemma smallMesh_aSd {k N : ℕ} {D : ℝ} (hD : 0 ≤ D) {α : AChain k N}
    (hα : SmallMesh D α) :
    SmallMesh (((k : ℝ) / (k + 1 : ℝ)) * D) (aSd k N α) := by
  rw [← Finsupp.sum_single α, Finsupp.sum, map_sum]
  refine smallMesh_sum _ _ fun v hv => ?_
  rw [single_eq_smul, map_smul]
  exact smallMesh_smul _ (smallMesh_aSd_single hD (hα v (Finsupp.mem_support_iff.mp hv)))

private lemma smallMesh_aSd_iter {k N : ℕ} (r : ℕ) {D : ℝ} (hD : 0 ≤ D) {α : AChain k N}
    (hα : SmallMesh D α) :
    SmallMesh ((((k : ℝ) / (k + 1 : ℝ)) ^ r) * D) ((aSd k N)^[r] α) := by
  induction r with
  | zero => simpa using hα
  | succ r ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact smallMesh_aSd (by positivity) ih

private lemma dist_affMap_le {k N : ℕ} {v : AVert k N} {D : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (t : BarySimplex k) :
    dist (affMap v t) (v 0) ≤ D := by
  have hmem : (affMap v t).val ∈ Metric.closedBall (v 0).val D := by
    have hsum : (affMap v t).val = ∑ i : Fin (k + 1), t.val i • (v i).val := by
      ext j
      change ((affMap v t) : Fin (N + 1) → ℝ) j = _
      simp [affMap_apply_val]
    rw [hsum]
    refine (convex_closedBall (v 0).val D).sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => ?_)
    rw [Metric.mem_closedBall, ← Subtype.dist_eq]
    exact hv i 0
  rw [Subtype.dist_eq]
  exact Metric.mem_closedBall.mp hmem

private lemma smallMesh_idVerts (k : ℕ) :
    SmallMesh (1 : ℝ) (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (k + 1))) (1 : ℚ)) := by
  intro v hv i j
  have hEq : v = stdSimplex.vertex (S := ℝ) (X := Fin (k + 1)) := eq_of_single_apply_ne_zero hv
  subst hEq
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  simp only [Pi.sub_apply, Pi.single_apply, Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma exists_small_subdivision {n k : ℕ} {Z A B : Set (HSpace n)}
    (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B)
    (c : Chain k (HSpace n)) (hc : ChainIn Z c) :
    ∃ r : ℕ, ∀ σ, ((sd k)^[r] c) σ ≠ 0 → (∀ t, σ t ∈ A) ∨ (∀ t, σ t ∈ B) := by
  classical
  have hlebesgue : ∀ s ∈ c.support,
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : BarySimplex k,
        Metric.ball x δ ⊆ s ⁻¹' A ∨ Metric.ball x δ ⊆ s ⁻¹' B := by
    intro s hs
    have hcs : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
    let U : Bool → Set (BarySimplex k) := fun b => if b then s ⁻¹' A else s ⁻¹' B
    have hUopen : ∀ b, IsOpen (U b) := by
      intro b; cases b
      · exact hB.preimage s.continuous
      · exact hA.preimage s.continuous
    have hUcov : (Set.univ : Set (BarySimplex k)) ⊆ ⋃ b, U b := by
      intro t _
      rcases hZ (hc s hcs t) with htA | htB
      · exact Set.mem_iUnion.mpr ⟨true, htA⟩
      · exact Set.mem_iUnion.mpr ⟨false, htB⟩
    obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUopen hUcov
    refine ⟨δ, hδpos, fun x => ?_⟩
    rcases hδ x (Set.mem_univ x) with ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  choose δ hδpos hδball using hlebesgue
  by_cases hne : c.support.Nonempty
  · let δ0 : ℝ := (c.support.attach.image (fun s => δ s.1 s.2)).min' (by
      rcases hne with ⟨s, hs⟩
      exact ⟨δ s hs, Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩⟩)
    have hδ0pos : 0 < δ0 := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨s, hs⟩, _, rfl⟩
      exact hδpos s hs
    have hδ0le : ∀ s (hs : s ∈ c.support), δ0 ≤ δ s hs := fun s hs =>
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    have hlt : (k : ℝ) / (k + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (k : ℝ) / (k + 1 : ℝ)) hlt
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨r, hr⟩ := htend δ0 hδ0pos
    refine ⟨r, fun σ hσ => ?_⟩
    have hrr : ((k : ℝ) / (k + 1 : ℝ)) ^ r < δ0 := by
      have h1 := hr r le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    have hmesh : SmallMesh (((k : ℝ) / (k + 1 : ℝ)) ^ r * 1)
        ((aSd k k)^[r] (Finsupp.single (stdSimplex.vertex (S := ℝ) (X := Fin (k + 1))) (1 : ℚ))) :=
      smallMesh_aSd_iter r zero_le_one (smallMesh_idVerts k)
    have hiter_lin : (sd k)^[r] c = ∑ s ∈ c.support, c s • (sd k)^[r] (Finsupp.single s 1) := by
      have hlin : ∀ m (x : Chain k (HSpace n)),
          (sd k)^[m] x = ∑ s ∈ x.support, x s • (sd k)^[m] (Finsupp.single s 1) := by
        intro m x
        induction m with
        | zero =>
            calc x = ∑ s ∈ x.support, Finsupp.single s (x s) := (Finsupp.sum_single x).symm
              _ = ∑ s ∈ x.support, x s • Finsupp.single s 1 :=
                    Finset.sum_congr rfl fun s _ => single_eq_smul s (x s)
        | succ m ihm =>
            rw [Function.iterate_succ_apply', ihm, map_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [map_smul, Function.iterate_succ_apply']
      exact hlin r c
    rw [hiter_lin] at hσ
    have hmem : σ ∈ (∑ s ∈ c.support, c s • (sd k)^[r] (Finsupp.single s 1)).support :=
      Finsupp.mem_support_iff.mpr hσ
    have hex := Finset.mem_of_subset Finsupp.support_finsetSum hmem
    rw [Finset.mem_biUnion] at hex
    rcases hex with ⟨s, hs, hσs⟩
    rw [Finsupp.mem_support_iff] at hσs
    have hσs' : ((sd k)^[r] (Finsupp.single s 1)) σ ≠ 0 := fun h => hσs (by simp [h])
    rw [sd_iter_single, push, Finsupp.linearCombination_apply, Finsupp.sum] at hσs'
    have hmem2 := Finset.mem_of_subset Finsupp.support_finsetSum (Finsupp.mem_support_iff.mpr hσs')
    rw [Finset.mem_biUnion] at hmem2
    rcases hmem2 with ⟨v, hv, hσv⟩
    rw [Finsupp.smul_single, Finsupp.mem_support_iff] at hσv
    have hEq : σ = s.comp (affMap v) := eq_of_single_apply_ne_zero hσv
    subst hEq
    have hvmesh : ∀ i j, dist (v i) (v j) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ r := by
      intro i j
      simpa using hmesh v (Finsupp.mem_support_iff.mp hv) i j
    have hball : ∀ t : BarySimplex k, affMap v t ∈ Metric.ball (v 0) (δ s hs) := fun t => by
      rw [Metric.mem_ball]
      calc dist (affMap v t) (v 0)
          ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ r := dist_affMap_le hvmesh t
        _ < δ0 := hrr
        _ ≤ δ s hs := hδ0le s hs
    rcases hδball s hs (v 0) with hsubA | hsubB
    · exact Or.inl fun t => hsubA (hball t)
    · exact Or.inr fun t => hsubB (hball t)
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
    subst hne
    refine ⟨0, fun σ hσ => False.elim (hσ rfl)⟩

end OMA.P_wp_hodge_conjecture_R2_H1_R1_H2_R3_H3

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R3.H3 := by
  classical
  intro n m Z A B hA hB hZ c hc hcyc
  open OMA.S_wp_hodge_conjecture OMA.P_wp_hodge_conjecture_R2_H1_R1_H2_R3_H3 in
  obtain ⟨r, hr⟩ := exists_small_subdivision hA hB hZ c hc
  set c' : Chain (m + 2) (HSpace n) := (sd (m + 2))^[r] c
  set a : Chain (m + 2) (HSpace n) := c'.filter (fun σ => ∀ t, σ t ∈ A)
  set b : Chain (m + 2) (HSpace n) := c'.filter (fun σ => ¬ ∀ t, σ t ∈ A)
  set t : Chain (m + 3) (HSpace n) :=
    ∑ j ∈ Finset.range r, chainT (m + 2) ((sd (m + 2))^[j] c)
  have hc'Z : ChainIn Z c' := chainIn_sd_iter r hc
  have hab : a + b = c' := Finsupp.filter_add_filter_not c' (fun σ => ∀ t, σ t ∈ A)
  have haZA : ChainIn (Z ∩ A) a := by
    intro σ hσ x
    have h1 : (∀ y, σ y ∈ A) ∧ c' σ ≠ 0 := by
      simpa [a, Finsupp.filter_apply] using hσ
    exact ⟨hc'Z σ h1.2 x, h1.1 x⟩
  have hbZB : ChainIn (Z ∩ B) b := by
    intro σ hσ x
    have h1 : (¬ ∀ y, σ y ∈ A) ∧ c' σ ≠ 0 := by
      simpa [b, Finsupp.filter_apply] using hσ
    refine ⟨hc'Z σ h1.2 x, ?_⟩
    rcases hr σ h1.2 with hAllA | hAllB
    · exact False.elim (h1.1 hAllA)
    · exact hAllB x
  have hsd0 : ∀ j : ℕ, (sd (m + 1))^[j] (0 : Chain (m + 1) (HSpace n)) = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hcyc_ab : IsCycle (a + b) := by
    change boundary (m + 1) (a + b) = 0
    rw [hab, boundary_sd_iter]
    have hc0 : boundary (m + 1) c = 0 := hcyc
    rw [hc0]
    exact hsd0 r
  have hbd_eq : boundary (m + 1) a = - boundary (m + 1) b := by
    have hsum : boundary (m + 1) a + boundary (m + 1) b = 0 := by
      rw [← map_add]
      exact hcyc_ab
    exact eq_neg_of_add_eq_zero_left hsum
  have hbd_a_ZAB : ChainIn (Z ∩ (A ∩ B)) (boundary (m + 1) a) := by
    have h1 : ChainIn (Z ∩ A) (boundary (m + 1) a) := chainIn_boundary haZA
    have h2 : ChainIn (Z ∩ B) (boundary (m + 1) b) := chainIn_boundary hbZB
    intro τ hτ x
    have hA' := h1 τ hτ x
    have hτb : boundary (m + 1) b τ ≠ 0 := by
      intro hb0
      exact hτ (by rw [hbd_eq, Finsupp.neg_apply, hb0, neg_zero])
    have hB' := h2 τ hτb x
    exact ⟨hA'.1, hA'.2, hB'.2⟩
  have hcyc_bda : IsCycle (boundary (m + 1) a) :=
    boundary_comp_boundary m a
  have htZ : ChainIn Z t := by
    refine chainIn_sum _ _ fun j _ => chainIn_chainT (chainIn_sd_iter j hc)
  have hbd_t : boundary (m + 2) t = c - (a + b) := by
    rw [hab]
    dsimp [t, c']
    rw [map_sum]
    have hstep : ∀ j : ℕ,
        boundary (m + 2) (chainT (m + 2) ((sd (m + 2))^[j] c)) =
          (sd (m + 2))^[j] c - (sd (m + 2))^[j + 1] c := fun j => by
      have h := boundary_chainT ((sd (m + 2))^[j] c)
      have hbdj : boundary (m + 1) ((sd (m + 2))^[j] c) = 0 := by
        rw [boundary_sd_iter]
        have hc0 : boundary (m + 1) c = 0 := hcyc
        rw [hc0]
        exact hsd0 j
      rw [hbdj, map_zero, add_zero] at h
      simpa [Function.iterate_succ_apply'] using h
    simp_rw [hstep]
    clear hstep htZ hcyc_bda hbd_a_ZAB hbd_eq hcyc_ab hbZB haZA hab hc'Z hr a b t c'
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        abel
  exact ⟨a, b, haZA, hbZB, hbd_a_ZAB, hcyc_bda, hcyc_ab, t, htZ, hbd_t⟩
