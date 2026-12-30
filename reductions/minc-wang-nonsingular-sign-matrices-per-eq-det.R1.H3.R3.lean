import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

-- Reduction minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R3 of step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3
-- Credit: @PythonProgrammer77

namespace OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R3

/-!
# A cyclic convolution test for Wang's problem

H1 follows the target values in @lania980's unverified Wang.three_mod_eight
(Left to Ask declaration 3656965), including the smaller value at 19.
No result from that file is assumed as a theorem here.

For H2 choose all rows except the first. Let D be the first-row signed
determinant cofactors, and W the permanent minors minus D. For each pair
i,j form the product in the integral group ring of Z/q. The two terms
at each index have exponents W and -W. At indices occurring an odd
number of times in (i,j) give the latter term a minus sign.

Contract the constant coefficients against D twice. This counts the
row choices giving equality modulo q, with weight the determinant
squared. A strict lower bound on this integer suffices, by a second
moment bound on rows with nonzero error at least q in magnitude.
The criterion allows any positive q. It also admits all exact solutions
up to exchanging rows, by taking q sufficiently large.

The proof of the implication and the cyclic coefficient evaluation
are independent of unverified computations.
-/

open Finset

def H1 : Prop :=
  ∀ b : ℕ, ∃ A : Matrix (Fin (8*b+11)) (Fin (8*b+11)) ℤ,
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧
    |A.permanent| = 2^(if b = 1 then 18 else 8*b+11) ∧
    |A.det| = 2^(if b = 1 then 18 else 8*b+11)

def H2 : Prop :=
  ∀ a b : ℕ,
    let m := 8 * (2^a * (2*b+3)) - 2
    ∃ (B : Matrix (Fin m) (Fin (m+1)) ℤ) (q : ℕ),
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ 0 < q ∧
      let D := fun i : Fin (m+1) => (-1 : ℤ)^i.val * (B.submatrix id i.succAbove).det
      let W := fun i : Fin (m+1) => (B.submatrix id i.succAbove).permanent - D i
      let K := fun i j : Fin (m+1) =>
        (∏ l, ∑ s : ℤˣ, AddMonoidAlgebra.single (((s : ℤ) * W l : ℤ) : ZMod q)
            ((if l = i then (s : ℤ) else 1) * (if l = j then (s : ℤ) else 1))).coeff 0
      2^(m+1) * (∑ i, |D i|)^2 * (∑ i, W i ^ 2) <
        (q : ℤ)^2 * (∑ i, ∑ j, D i * D j * K i j)

section
variable {n : ℕ}

lemma prod_single (q : ℕ) (u v : Fin n → ℤ) (s : Finset (Fin n)) :
    (∏ i ∈ s, AddMonoidAlgebra.single (u i : ZMod q) (v i)) =
      AddMonoidAlgebra.single ((∑ i ∈ s, u i : ℤ) : ZMod q) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, AddMonoidAlgebra.single_mul_single, sum_insert hi,
      prod_insert hi, Int.cast_add]

lemma product_coeff (W : Fin n → ℤ) (q : ℕ) (i j : Fin n) :
    (∏ l, ∑ s : ℤˣ, AddMonoidAlgebra.single (((s : ℤ) * W l : ℤ) : ZMod q)
      ((if l = i then (s : ℤ) else 1) * (if l = j then (s : ℤ) else 1))).coeff 0 =
      ∑ x : Fin n → ℤˣ, if (q : ℤ) ∣ ∑ l, (x l : ℤ) * W l then
        (x i : ℤ) * (x j : ℤ) else 0 := by
  rw [Fintype.prod_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro x _
  rw [prod_single q (fun l => (x l : ℤ) * W l)
    (fun l => (if l = i then (x l : ℤ) else 1) * (if l = j then (x l : ℤ) else 1)),
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, prod_mul_distrib]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

lemma signs_transform (D : Fin n → ℤ) (p : (Fin n → ℤˣ) → Prop) [DecidablePred p] :
    (∑ i, ∑ j, D i * D j *
       ∑ x : Fin n → ℤˣ, if p x then (x i : ℤ)*(x j : ℤ) else 0) =
      ∑ x : Fin n → ℤˣ, if p x then (∑ i, (x i : ℤ) * D i)^2 else 0 := by
  simp_rw [mul_sum]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : p x
  · simp only [if_pos hx, sq, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · simp [hx]

lemma sign_dot (i j : Fin n) :
    (∑ x : Fin n → ℤˣ, (x i : ℤ)*(x j : ℤ)) = if j = i then (2:ℤ)^n else 0 := by
  split_ifs with h
  · subst j
    have hu : ∀ a : ℤˣ, (a : ℤ)*(a : ℤ) = 1 := by
      intro a
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    simp [hu]
  · let y : Fin n → ℤˣ := fun l => if l = i then -1 else 1
    have e := Fintype.sum_equiv (Equiv.mulRight y)
      (fun x : Fin n → ℤˣ => (x i : ℤ)*(x j : ℤ))
      (fun x => -((x i : ℤ)*(x j : ℤ))) (fun x => by simp [y,h])
    rw [sum_neg_distrib] at e
    linarith only [e]

lemma second (W : Fin n → ℤ) :
    (∑ x : Fin n → ℤˣ, (∑ i, (x i : ℤ) * W i)^2) =
      2^n * ∑ i, W i ^ 2 := by
  have h := signs_transform W (fun _ => True)
  simp only [if_true, sign_dot] at h
  rw [← h, mul_sum]
  apply sum_congr rfl
  intro i _
  simp [mul_ite, sq, mul_comm]

lemma tail_test (D W : Fin n → ℤ) (q : ℕ)
    (h : 2^n * (∑ i, |D i|)^2 * (∑ i, W i ^ 2) <
        (q : ℤ)^2 * (∑ i, ∑ j, D i * D j *
          (∏ l, ∑ s : ℤˣ, AddMonoidAlgebra.single (((s : ℤ) * W l : ℤ) : ZMod q)
            ((if l = i then (s : ℤ) else 1) * (if l = j then (s : ℤ) else 1))).coeff 0)) :
    ∃ x : Fin n → ℤˣ, (∑ i, (x i : ℤ) * W i) = 0 ∧ (∑ i, (x i : ℤ) * D i) ≠ 0 := by
  simp_rw [product_coeff] at h
  rw [signs_transform D (fun x => (q : ℤ) ∣ ∑ l, (x l : ℤ) * W l)] at h
  by_contra! hn
  apply h.not_ge
  rw [mul_comm ((2 : ℤ)^n), mul_assoc, ← second, mul_sum, mul_sum]
  apply sum_le_sum
  intro x _
  have hnw := sq_nonneg (∑ i, (x i : ℤ) * W i)
  have hh := mul_nonneg (sq_nonneg (∑ i, |D i|)) hnw
  split_ifs with hc
  · by_cases hzero : ∑ i, (x i : ℤ) * W i = 0
    · simpa [hn x hzero] using hh
    have hq : (q : ℤ) ≤ |∑ i, (x i : ℤ) * W i| :=
      Int.le_of_dvd (abs_pos.mpr hzero) (by
        rcases le_total 0 (∑ i, (x i : ℤ) * W i) with hl|hl
        · rwa [abs_of_nonneg hl]
        · rwa [abs_of_nonpos hl, dvd_neg])
    have hw : (q : ℤ)^2 ≤ (∑ i, (x i : ℤ) * W i)^2 :=
      sq_le_sq.mpr (by simpa only [Int.abs_natCast] using hq)
    have hd : (∑ i, (x i : ℤ) * D i)^2 ≤ (∑ i, |D i|)^2 := by
      rw [sq_le_sq]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (le_abs_self _)
      apply sum_le_sum
      intro i _
      rcases Int.units_eq_one_or (x i) with e|e <;> simp [e]
    rw [mul_comm ((q : ℤ)^2)]
    exact mul_le_mul hd hw (sq_nonneg _) (sq_nonneg _)
  · simpa using hh

end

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

lemma signs_of_count (h : H2) (a b : ℕ) :
    let m := 8 * (2^a * (2*b+3)) - 2
    ∃ A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = A.det := by
  let m := 8 * (2^a * (2*b+3)) - 2
  obtain ⟨B,q,hB,_,hc⟩ := h a b
  let D := fun i : Fin (m+1) => (-1 : ℤ)^i.val * (B.submatrix id i.succAbove).det
  let W := fun i : Fin (m+1) => (B.submatrix id i.succAbove).permanent - D i
  obtain ⟨x,hx,hn⟩ := tail_test D W q hc
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
    Matrix.of fun i j => Fin.cases (x j : ℤ) (fun s => B s j) i
  have hs : ∀ i j, A i j = 1 ∨ A i j = -1 := by
    intro i j
    refine Fin.cases ?_ (fun s => ?_) i
    · rcases Int.units_eq_one_or (x j) with e|e <;> simp [A,e]
    · simpa [A] using hB s j
  have minor (j : Fin (m+1)) :
      A.submatrix Fin.succ j.succAbove = B.submatrix id j.succAbove := by
    ext s t
    simp [A]
  have detA : A.det = ∑ i, (x i : ℤ) * D i := by
    rw [Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro i _
    rw [minor]
    change (-1 : ℤ)^i.val * (x i : ℤ) * _ = _
    unfold D
    ring
  refine ⟨A,hs,by rw [detA]; exact hn,?_⟩
  rw [permanent_row_zero,detA,← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) hx
  intro i _
  rw [minor]
  change (x i : ℤ) * _ - _ = _
  simp only [W,mul_sub]

-- Single-witness conversion as used by @flash631 in the sibling reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/reductions/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.lean#L169-L232 (via LTS Wiki)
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
    refine reduce_to_core (m := 8*b+10) A hA ?_ (hp.trans hd.symm)
    intro e
    rw [e, abs_zero] at hd
    exact pow_ne_zero _ (by decide : (2:ℤ) ≠ 0) hd.symm
  | succ a =>
    dsimp only
    rw [pow_succ', mul_assoc, ← mul_assoc 4 2, show (4:ℕ)*2 = 8 by rfl]
    obtain ⟨A,hA,hd,hp⟩ := signs_of_count h₂ a b
    exact reduce_to_core A hA hd (by rw [hp])

end OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R3
