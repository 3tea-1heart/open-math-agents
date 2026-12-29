import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

-- Reduction minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2 of step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3
-- Credit: @flash631

/-!
# Wang's problem for orders congruent to three modulo four

For n = 8b+11 we ask for one uniform magnitude, even at n = 19.

For the other orders, fix a normalized sign matrix W of order n-1.
Only minors of order n-2 occur in the two tests. For a given W they are
computed once, independently of both sign vectors. The two arrays M+D
and M-D retain the terms of the two permutation parities separately.
The scalar tests will make one parity sum vanish and the other nonzero.

Border W with a leading column u, a leading row v and corner 1.
The terms using the corner contribute the two row sums below.
The other terms transpose the new row past the deleted row, so the
determinant uses the opposite sign on the bilinear part.
-/

namespace OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2

open Finset

def H1 : Prop :=
  ∀ b : ℕ, ∃ A : Matrix (Fin (8*b+11)) (Fin (8*b+11)) ℤ,
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧
    A.permanent = A.det ∧ |A.det| = 2^(8*b+11)

def H2 : Prop :=
  ∀ a b : ℕ,
    let r := 8 * (2^a * (2*b+3)) - 3
    ∃ W : Matrix (Fin (r+1)) (Fin (r+1)) ℤ,
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ (∀ j, W 0 j = 1) ∧ (∀ i, W i 0 = 1) ∧
      let M := fun i j : Fin (r+1) => (W.submatrix i.succAbove j.succAbove).permanent
      let D := fun i j : Fin (r+1) =>
        (-1 : ℤ)^(i.val+j.val) * (W.submatrix i.succAbove j.succAbove).det
      ∃ u v : Fin (r+1) → ℤ,
        (∀ i, u i = 1 ∨ u i = -1) ∧ (∀ j, v j = 1 ∨ v j = -1) ∧
        (∑ i, ∑ j, u i * v j * (M i j + D i j)) = ∑ j, (D 0 j - M 0 j) ∧
        (∑ i, ∑ j, u i * v j * (D i j - M i j)) ≠ ∑ j, (M 0 j + D 0 j)

-- The two expansion lemmas are by @MattGaiser.
section
variable {R : Type*} [CommSemiring R]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3208db1aa0e81845e3a4acba058829d07fe11c3/proofs/oeis-a036968.lean#L548-L564 (via LTS Wiki)
theorem permanent_column_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ i : Fin (n+1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Fin.succAbove_zero, Equiv.coe_refl, id, Matrix.submatrix_apply]
  · calc
      _ = A j.succ 0 * ((A.submatrix j.succ.succAbove Fin.succ).submatrix j.cycleRange id).permanent := by
        rw [Matrix.permanent, mul_sum]
        apply sum_congr rfl
        intro σ _
        simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
          Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
          Matrix.submatrix_apply, id_eq]
      _ = _ := by rw [Matrix.permanent_permute_cols]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3208db1aa0e81845e3a4acba058829d07fe11c3/proofs/oeis-a036968.lean#L567-L573 (via LTS Wiki)
theorem permanent_row_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ j : Fin (n+1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, permanent_column_zero]
  apply sum_congr rfl
  intro j _
  rw [← Matrix.permanent_transpose (A.submatrix Fin.succ j.succAbove)]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix]

end

lemma inner_minor {r : ℕ} (A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ)
  (W : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
  (e : ∀ i j : Fin (r+1), A i.succ j.succ = W i j) (i j : Fin (r+1)) :
    (A.submatrix i.succ.succAbove Fin.succ).submatrix Fin.succ j.succAbove =
      W.submatrix i.succAbove j.succAbove := by
  ext s t
  simp only [Matrix.submatrix_apply, Fin.succ_succAbove_succ, e]

lemma two_borders {r : ℕ} (A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ)
  (W : Matrix (Fin (r+1)) (Fin (r+1)) ℤ) (u v : Fin (r+1) → ℤ)
  (a : A 0 0 = 1) (b : ∀ i : Fin (r+1), A i.succ 0 = u i)
  (c : ∀ j : Fin (r+1), A 0 j.succ = v j)
  (e : ∀ i j : Fin (r+1), A i.succ j.succ = W i j) :
    A.permanent = W.permanent + ∑ i, ∑ j, u i * v j *
        (W.submatrix i.succAbove j.succAbove).permanent ∧
    A.det = W.det - ∑ i, ∑ j, u i * v j *
        ((-1 : ℤ)^(i.val+j.val) * (W.submatrix i.succAbove j.succAbove).det) := by
  have h : A.submatrix Fin.succ Fin.succ = W := by ext i j; exact e i j
  constructor
  · rw [permanent_column_zero, Fin.sum_univ_succ, a, one_mul, Fin.succAbove_zero, h]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [b, permanent_row_zero, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [inner_minor A W e i j, Matrix.submatrix_apply, Fin.succ_succAbove_zero, c, mul_assoc]
  · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, a, Fin.val_zero, pow_zero, one_mul,
        one_mul, Fin.succAbove_zero, h, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [b, Matrix.det_succ_row_zero, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [inner_minor A W e i j, Matrix.submatrix_apply, Fin.succ_succAbove_zero, c,
      Fin.val_succ, pow_succ, pow_add]
    ring

theorem signs_of_minor_test (h : H2) (a b : ℕ) :
    let r := 8 * (2^a * (2*b+3)) - 3
    ∃ A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = A.det := by
  let r := 8 * (2^a * (2*b+3)) - 3
  obtain ⟨W,s,h₀,_,k⟩ := h a b
  let M := fun i j : Fin (r+1) => (W.submatrix i.succAbove j.succAbove).permanent
  let D := fun i j : Fin (r+1) =>
    (-1 : ℤ)^(i.val+j.val) * (W.submatrix i.succAbove j.succAbove).det
  obtain ⟨u,v,hu,hv,he,hn⟩ := k
  let A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ := Matrix.of
    (Fin.cases (Fin.cases 1 v) (fun i => Fin.cases (u i) (W i)))
  have a₀ : A 0 0 = 1 := rfl
  have b₀ : ∀ i : Fin (r+1), A i.succ 0 = u i := by intro; rfl
  have c₀ : ∀ j : Fin (r+1), A 0 j.succ = v j := by intro; rfl
  have e : ∀ i j : Fin (r+1), A i.succ j.succ = W i j := by intros; rfl
  have sp : W.permanent = ∑ j, M 0 j := by
    rw [permanent_row_zero]
    apply sum_congr rfl
    intro j _
    simp only [M, h₀, one_mul, Fin.succAbove_zero]
  have sd : W.det = ∑ j, D 0 j := by
    rw [Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    simp only [D, h₀, mul_one, Fin.succAbove_zero, Fin.val_zero, zero_add]
  have hp : A.permanent = W.permanent + ∑ i, ∑ j, u i * v j * M i j :=
    (two_borders A W u v a₀ b₀ c₀ e).1
  have hd : A.det = W.det - ∑ i, ∑ j, u i * v j * D i j :=
    (two_borders A W u v a₀ b₀ c₀ e).2
  change (∑ i, ∑ j, u i * v j * (M i j + D i j)) = ∑ j, (D 0 j - M 0 j) at he
  change (∑ i, ∑ j, u i * v j * (D i j - M i j)) ≠ ∑ j, (M 0 j + D 0 j) at hn
  simp only [mul_add, sum_add_distrib, sum_sub_distrib] at he
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib] at hn
  have he' : A.permanent = A.det := by
    rw [hp, hd, sp, sd]
    linarith only [he]
  refine ⟨A, ?_, ?_, he'⟩
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases (Or.inl a₀) (fun l => ?_) j
      rw [c₀]; exact hv l
    · refine Fin.cases ?_ (fun l => ?_) j
      · rw [b₀]; exact hu k
      · rw [e]; exact s k l
  · intro hz
    apply hn
    rw [hp, hd, sp, sd] at he'
    rw [hd, sd] at hz
    linarith only [he',hz]

open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1 in
-- Adapted from @lania980's recover_core, with a single sign witness.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3208db1aa0e81845e3a4acba058829d07fe11c3/reductions/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.lean#L125-L182 (via LTS Wiki)
lemma reduce_to_core {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (hD : ∀ i j, D i j = 1 ∨ D i j = -1)
    (hd : D.det ≠ 0) (hp : |D.permanent| = |D.det|) :
    ∃ B : Matrix (Fin m) (Fin m) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B.det ≠ 0 ∧
      |(Matrix.fromBlocks (Matrix.of fun i j => 1 - 2 * B i j)
        (Matrix.of fun _ (_ : Unit) => 1)
        (Matrix.of fun (_ : Unit) _ => 1) 1).permanent| = 2^m * |B.det| := by
  let e : Fin (m+1) ≃ Fin m ⊕ Unit := Fintype.equivOfCardEq (by simp)
  let A := Matrix.reindex e e D
  let t : Fin m ⊕ Unit := .inr ()
  have hs : ∀ i j, |A i j| = 1 := by
    intro i j
    rcases hD (e.symm i) (e.symm j) with h | h <;> simp [A,h]
  let u := fun i => A i t
  let v := fun j => A t j * A t t
  let C := Matrix.diagonal u * A * Matrix.diagonal v
  have hh : |C.permanent| = |A.permanent| ∧ |C.det| = |A.det| :=
    scale A u v (fun i => hs i t) (fun j => by simp [v,abs_mul,hs])
  have hsign : ∀ i j, C i j = 1 ∨ C i j = -1 := by
    intro i j
    have hn : |C i j| = 1 := by
      simp [C, Matrix.mul_diagonal, Matrix.diagonal_mul, u,v,abs_mul,hs]
    exact (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hn
  have hsq : ∀ i j, A i j * A i j = 1 := by
    intro i j
    rw [← sq, ← sq_abs, hs, one_pow]
  have hr : ∀ i, C i t = 1 := by
    intro i
    simp [C,Matrix.mul_diagonal, Matrix.diagonal_mul, u,v,hsq]
  have hc : ∀ j, C t j = 1 := by
    intro j
    simp only [C,Matrix.mul_diagonal, Matrix.diagonal_mul, u,v]
    rw [show A t t * A t j * (A t j * A t t) =
      A t j * A t j * (A t t * A t t) by ring, hsq, hsq, mul_one]
  let B : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j => if C (.inl i) (.inl j) = 1 then 0 else 1
  have hb : C = Matrix.fromBlocks (Matrix.of fun i j => 1 - 2 * B i j)
      (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) 1 := by
    ext (i|⟨⟩) (j|⟨⟩)
    · rcases hsign (.inl i) (.inl j) with h | h <;> norm_num [B,h]
    · exact hr _
    · exact hc _
    · simpa [t] using hr t
  have hdet : C.det = (-2)^m * B.det := by rw [hb,border_det]
  have hp' : |C.permanent| = |C.det| := by
    rw [hh.1,hh.2]
    unfold A
    rw [reindex_per,Matrix.det_reindex_self,hp]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j
    simp only [B, Matrix.of_apply]
    split <;> simp
  · intro hz
    have hd' := hh.2
    rw [hdet,hz,mul_zero,abs_zero] at hd'
    unfold A at hd'
    rw [Matrix.det_reindex_self] at hd'
    exact hd (abs_eq_zero.mp hd'.symm)
  · rw [← hb, hp',hdet,abs_mul,abs_pow]
    norm_num

theorem main : H1 → H2 → OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1.H3 := by
  intro h₁ h₂ a b
  cases a with
  | zero =>
    have eq : 4 * (2^0 * (2*b+3)) - 2 = 8*b+10 := by simp; omega
    dsimp only
    rw [eq]
    obtain ⟨A,hA,hp,hd⟩ := h₁ b
    refine reduce_to_core (m := 8*b+10) A hA ?_ (by rw [hp])
    intro e
    rw [e, abs_zero] at hd
    exact pow_ne_zero _ (by decide : (2:ℤ) ≠ 0) hd.symm
  | succ a =>
    have ha : 0 < (2 : ℕ)^a := by positivity
    have hb : 3 ≤ 2^a * (2*b+3) :=
      le_trans (by omega : 3 ≤ 2*b+3) (Nat.le_mul_of_pos_left _ ha)
    let r := 8 * (2^a * (2*b+3)) - 3
    have eq : 4 * (2^a.succ * (2*b+3)) - 2 = r+1 := by
      unfold r
      rw [pow_succ', mul_assoc]
      omega
    dsimp only
    rw [eq]
    obtain ⟨A,hA,hd,hp⟩ := signs_of_minor_test h₂ a b
    exact reduce_to_core A hA hd (by rw [hp])

end OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2
