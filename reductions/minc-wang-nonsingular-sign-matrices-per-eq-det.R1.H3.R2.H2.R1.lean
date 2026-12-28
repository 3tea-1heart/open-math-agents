import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2

-- Reduction minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.H2.R1 of step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.H2
-- Credit: @flash631

/-!
# Two free rows for Wang's sign matrix problem

The two numerical arrays come from one rectangular block with two spare
columns. Its square minors have order n-2. Choose a sign row v and expand
each (n-1)-row cofactor along v. The first hypothesis justifies exact
division by the indicated power of two, even if the cofactor vanishes.

H2 is a concrete seed at order 23. H3 starts at 39. In its second branch,
S gives the negative entries of the other free row. A congruence on the
scaled coefficients f suffices because their sum of absolute values is
less than the modulus. The test on g excludes singular completions.
The bit bound w can be chosen after v. For example the certificates I
computed for 39 and 47 use w = 45 and w = 59 respectively. These finite
computations motivate the statements and are not used as premises here.

There is also a symmetry option for the same higher orders. The half
exchange preserves a doubled block while negating the new column off
the corner. Both contractions in the border identities vanish.
-/


namespace WangBorder
open Finset OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2

-- Credit: @lania980
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3208db1aa0e81845e3a4acba058829d07fe11c3/reductions/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.lean#L104-L123 (via LTS Wiki)
lemma normal {r : ℕ} (A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ)
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1) (hd : A.det ≠ 0) (hp : A.permanent = A.det) :
    ∃ C : Matrix (Fin (r+2)) (Fin (r+2)) ℤ, (∀ i j, C i j = 1 ∨ C i j = -1) ∧
      C.det ≠ 0 ∧ C.permanent = C.det ∧ C 0 0 = 1 ∧
      (∀ i : Fin (r+1), C i.succ (Fin.succ 0) = 1) ∧
      (∀ j : Fin (r+1), C (Fin.succ 0) j.succ = 1) := by
  let t : Fin (r+2) := Fin.succ 0
  let u : Fin (r+2) → ℤ := Fin.cases (A 0 0) (fun i => A i.succ t)
  let v : Fin (r+2) → ℤ := Fin.cases 1 (fun j => A t j.succ * A t t)
  let C := Matrix.diagonal u * A * Matrix.diagonal v
  have hab : ∀ i j, |A i j| = 1 := by
    intro i j
    rcases hs i j with h | h <;> simp [h]
  have hs2 (i j) : A i j * A i j = 1 := by rw [← sq, ← sq_abs, hab, one_pow]
  have hu (i) : |u i| = 1 := by
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [u,hab]
  have hv (i) : |v i| = 1 := by
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [v,abs_mul,hab]
  have hc : C.permanent = (∏ i, u i) * A.permanent * (∏ j, v j) := by
    unfold Matrix.permanent
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hu' : (∏ i, u (σ i)) = ∏ i, u i := Fintype.prod_equiv σ _ _ (fun _ => rfl)
    simp only [C, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.prod_mul_distrib, hu']
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp
    simp only [C, Matrix.mul_diagonal, Matrix.diagonal_mul, abs_mul, hab, hu, hv, mul_one]
  · have h := (OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1.scale A u v hu hv).2
    change |C.det| = |A.det| at h
    exact fun e => hd (abs_eq_zero.mp (h.symm.trans (by rw [e, abs_zero])))
  · rw [hc, hp]
    unfold C
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  · simp [C, Matrix.mul_diagonal, Matrix.diagonal_mul, u, v, hs2]
  · intro i
    simp only [C, Matrix.mul_diagonal, Matrix.diagonal_mul, u, v, Fin.cases_succ]
    change A i.succ t * A i.succ t * (A t t * A t t) = 1
    rw [hs2, hs2, mul_one]
  · intro j
    simp only [C, Matrix.mul_diagonal, Matrix.diagonal_mul, u, v, Fin.cases_succ]
    change A t t * A t j.succ * (A t j.succ * A t t) = 1
    rw [show A t t * A t j.succ * (A t j.succ * A t t) =
      A t j.succ * A t j.succ * (A t t * A t t) by ring, hs2, hs2, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/813ac0ee4a1b96914a9fd6caaee77960f245cbba/reductions/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.lean#L120-L167 (via LTS Wiki)
lemma to_minors {r : ℕ} (A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ)
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1) (hd : A.det ≠ 0) (hp : A.permanent = A.det) :
    ∃ W : Matrix (Fin (r+1)) (Fin (r+1)) ℤ,
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ (∀ j, W 0 j = 1) ∧ (∀ i, W i 0 = 1) ∧
      let M := fun i j : Fin (r+1) => (W.submatrix i.succAbove j.succAbove).permanent
      let D := fun i j : Fin (r+1) =>
        (-1 : ℤ)^(i.val+j.val) * (W.submatrix i.succAbove j.succAbove).det
      ∃ u v : Fin (r+1) → ℤ,
        (∀ i, u i = 1 ∨ u i = -1) ∧ (∀ j, v j = 1 ∨ v j = -1) ∧
        (∑ i, ∑ j, u i * v j * (M i j + D i j)) = ∑ j, (D 0 j - M 0 j) ∧
        (∑ i, ∑ j, u i * v j * (D i j - M i j)) ≠ ∑ j, (M 0 j + D 0 j) := by
  obtain ⟨C, s, hne, hh, h, hl, ht⟩ := normal A hs hd hp
  let W := C.submatrix Fin.succ Fin.succ
  let u := fun i : Fin (r+1) => C i.succ 0
  let v := fun j : Fin (r+1) => C 0 j.succ
  let M := fun i j : Fin (r+1) => (W.submatrix i.succAbove j.succAbove).permanent
  let D := fun i j : Fin (r+1) =>
    (-1 : ℤ)^(i.val+j.val) * (W.submatrix i.succAbove j.succAbove).det
  have h₀ : ∀ j, W 0 j = 1 := ht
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
  have e : C.permanent = W.permanent + ∑ i, ∑ j, u i * v j * M i j ∧
      C.det = W.det - ∑ i, ∑ j, u i * v j * D i j :=
    two_borders C W u v h (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  refine ⟨W, fun i j => s i.succ j.succ, h₀, hl, u, v, fun i => s i.succ 0,
    fun j => s 0 j.succ, ?_, ?_⟩
  · change (∑ i, ∑ j, u i * v j * (M i j + D i j)) = ∑ j, (D 0 j - M 0 j)
    simp only [mul_add, sum_add_distrib, sum_sub_distrib]
    linarith only [e.1, e.2, sp, sd, hh]
  · change (∑ i, ∑ j, u i * v j * (D i j - M i j)) ≠ ∑ j, (M 0 j + D 0 j)
    intro he
    simp only [mul_sub, sum_add_distrib, sum_sub_distrib] at he
    apply hne
    linarith only [e.1, e.2, sp, sd, hh, he]

end WangBorder



namespace WangBorder

open Finset
open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2
open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

lemma sign_border {r : ℕ} (W : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (hs : ∀ i j, W i j = 1 ∨ W i j = -1)
    (p : Equiv.Perm (Fin (r+1))) (hm : ∀ i j, W (p i) (p j) = W i j)
    (u : Fin (r+1) → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (ho : ∀ i, u (p i) = -u i) :
    ∃ A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.permanent = W.permanent ∧ A.det = W.det := by
  let A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ :=
    Matrix.of (Fin.cases (fun _ => 1) (fun i => Fin.cases (u i) (W i)))
  let q : Equiv.Perm (Fin (r+2)) := Equiv.Perm.decomposeFin.symm (0,p)
  let B := Matrix.reindex q.symm q.symm A
  have br (i j) : B i j = A (q i) (q j) := rfl
  have h₀ : q 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero _ _
  have hq (i : Fin (r+1)) : q i.succ = (p i).succ := by
    simp [q, Equiv.Perm.decomposeFin_symm_apply_succ]
  have b₀ : B 0 0 = 1 := by rw [br, h₀]; rfl
  have bc (i : Fin (r+1)) : B i.succ 0 = -u i := by rw [br, hq, h₀]; exact ho i
  have bt (j : Fin (r+1)) : B 0 j.succ = 1 := by rw [br, h₀]; rfl
  have bw (i j : Fin (r+1)) : B i.succ j.succ = W i j := by
    rw [br, hq, hq]
    exact hm i j
  obtain ⟨ha, da⟩ := two_borders A W u (fun _ => 1) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨hb, db⟩ := two_borders B W (fun i => -u i) (fun _ => 1) b₀ bc bt bw
  simp only [B, reindex_per, Matrix.det_reindex_self, neg_mul, sum_neg_distrib] at hb db
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases (Or.inl rfl) (fun k => ?_) i
    exact Fin.cases (hu k) (fun l => hs k l) j
  · linarith only [ha,hb]
  · linarith only [da,db]

lemma two_det {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks X Y Y X).det = (X-Y).det * (X+Y).det := by
  let I : Matrix (Fin k) (Fin k) ℤ := 1
  let L := Matrix.fromBlocks I 0 I I
  let R := Matrix.fromBlocks I 0 (-I) I
  have hl : L.det = 1 := by simp [L, I]
  have hr : R.det = 1 := by simp [R, I]
  have he : L * Matrix.fromBlocks X Y Y X * R =
      Matrix.fromBlocks (X-Y) Y 0 (X+Y) := by
    simp only [L, R, I, Matrix.fromBlocks_multiply, one_mul, zero_mul, mul_zero, mul_one,
      zero_add, add_zero, mul_neg, sub_eq_add_neg]
    rw [add_comm Y X, add_neg_cancel]
  have h := congrArg Matrix.det he
  rwa [Matrix.det_mul, Matrix.det_mul, hl, hr, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₂₁] at h

lemma double_border {k r : ℕ} (h : k+k = r+1)
    (X Y : Matrix (Fin k) (Fin k) ℤ)
    (hx : ∀ i j, X i j = 1 ∨ X i j = -1) (hy : ∀ i j, Y i j = 1 ∨ Y i j = -1) :
    ∃ A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A.permanent = (Matrix.fromBlocks X Y Y X).permanent ∧ A.det = (X-Y).det * (X+Y).det := by
  let T := Matrix.fromBlocks X Y Y X
  let e : Fin k ⊕ Fin k ≃ Fin (r+1) := Fintype.equivOfCardEq (by simpa using h)
  let W := Matrix.reindex e e T
  let p := e.symm.trans ((Equiv.sumComm (Fin k) (Fin k)).trans e)
  let u : Fin (r+1) → ℤ :=
    fun i => Sum.elim (fun _ => 1) (fun _ => -1) (e.symm i)
  have hs : ∀ i j, W i j = 1 ∨ W i j = -1 := by
    intro i j
    change T (e.symm i) (e.symm j) = 1 ∨ T (e.symm i) (e.symm j) = -1
    cases e.symm i <;> cases e.symm j <;> first | apply hx | apply hy
  have ep (i) : e.symm (p i) = (e.symm i).swap := by simp [p]
  have hm : ∀ i j, W (p i) (p j) = W i j := by
    intro i j
    change T (e.symm (p i)) (e.symm (p j)) = T (e.symm i) (e.symm j)
    rw [ep, ep]
    cases e.symm i <;> cases e.symm j <;> rfl
  have hu : ∀ i, u i = 1 ∨ u i = -1 := by
    intro i
    unfold u
    cases e.symm i <;> simp
  have ho : ∀ i, u (p i) = -u i := by
    intro i
    unfold u
    rw [ep]
    cases e.symm i <;> simp
  rw [← two_det]
  simpa only [W, T, reindex_per, Matrix.det_reindex_self] using sign_border W hs p hm u hu ho

end WangBorder


namespace WangRows

lemma zero_check {t m : ℤ} (h : m ∣ t) (hb : |t| < m) : t = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
  exact lt_of_lt_of_le hb (le_abs_self _)

end WangRows

namespace OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    (∀ i j, A i j = 1 ∨ A i j = -1) →
    (2 : ℤ)^(n - Nat.log 2 (n+1)) ∣ A.permanent ∧
    (2 : ℤ)^(n - Nat.log 2 (n+1)) ∣ A.det

def H2 : Prop :=
  ∃ A : Matrix (Fin 23) (Fin 23) ℤ,
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧
    A.permanent = -16777216 ∧ A.det = -16777216

def H3 : Prop :=
  ∀ a b : ℕ, a+b ≠ 0 →
    let k := 4 * (2^a * (2*b+3)) - 1
    let r := 8 * (2^a * (2*b+3)) - 3
    (∃ X Y : Matrix (Fin k) (Fin k) ℤ,
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧ (∀ i j, Y i j = 1 ∨ Y i j = -1) ∧
      (Matrix.fromBlocks X Y Y X).permanent = (X-Y).det * (X+Y).det ∧
      (X-Y).det * (X+Y).det ≠ 0) ∨
    (∃ B : Matrix (Fin r) (Fin (r+2)) ℤ, (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      ∃ v : Fin (r+2) → ℤ, (∀ i, v i = 1 ∨ v i = -1) ∧
      let C := fun (i : Fin (r+2)) (j : Fin (r+1)) =>
        B.submatrix id (i.succAbove ∘ j.succAbove)
      let q := (2 : ℤ)^(r+1 - Nat.log 2 (r+2))
      let f := fun i : Fin (r+2) =>
        (∑ j : Fin (r+1), v (i.succAbove j) *
          ((C i j).permanent - (-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
      let g := fun i : Fin (r+2) =>
        (∑ j : Fin (r+1), v (i.succAbove j) *
          ((-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
      ∃ w : ℕ, ∃ S : Finset (Fin (r+2)),
        (∑ i, |f i|) < (2 : ℤ)^w ∧
        (2 : ℤ)^w ∣ (∑ i, f i) - 2 * ∑ i ∈ S, f i ∧
        (∑ i, g i) ≠ 2 * ∑ i ∈ S, g i)

lemma signed_total {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℤ) :
    (∑ i, (if i ∈ S then (-1 : ℤ) else 1) * f i) =
      (∑ i, f i) - 2 * ∑ i ∈ S, f i := by
  have e : (∑ i, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
    rw [← sum_filter]
    simp
  rw [← e, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [h]
  ring

lemma find_row {n : ℕ} (f g : Fin n → ℤ) (w : ℕ) (S : Finset (Fin n))
    (hb : (∑ i, |f i|) < (2 : ℤ)^w)
    (hm : (2 : ℤ)^w ∣ (∑ i, f i) - 2 * ∑ i ∈ S, f i)
    (hd : (∑ i, g i) ≠ 2 * ∑ i ∈ S, g i) :
    ∃ u : Fin n → ℤ, (∀ i, u i = 1 ∨ u i = -1) ∧
      (∑ i, u i * f i) = 0 ∧ (∑ i, u i * g i) ≠ 0 := by
  let u := fun i => if i ∈ S then (-1 : ℤ) else 1
  have hu (i) : u i = 1 ∨ u i = -1 := by
    by_cases h : i ∈ S <;> simp [u, h]
  refine ⟨u, hu, ?_, ?_⟩
  · rw [← signed_total] at hm
    apply WangRows.zero_check (m := (2 : ℤ)^w)
    · exact hm
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    have h (i) : |u i * f i| = |f i| := by
      rcases hu i with e|e <;> simp [e]
    simpa only [h] using hb
  · unfold u
    rw [signed_total]
    exact sub_ne_zero.mpr hd

open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2 in
lemma columns {r : ℕ}
    (B : Matrix (Fin r) (Fin (r+2)) ℤ)
    (v : Fin (r+2) → ℤ)
    (A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ)
    (e : ∀ j, A (Fin.succ 0) j = v j)
    (t : ∀ i j, A i.succ.succ j = B i j)
    (i : Fin (r+2)) :
    let C := fun j : Fin (r+1) => B.submatrix id (i.succAbove ∘ j.succAbove)
    let L := A.submatrix Fin.succ i.succAbove
    L.permanent = ∑ j, v (i.succAbove j) * (C j).permanent ∧
    (-1 : ℤ)^i.val * L.det =
      ∑ j, v (i.succAbove j) * ((-1 : ℤ)^(i.val+j.val) * (C j).det) := by
  let L := A.submatrix Fin.succ i.succAbove
  have c (j : Fin (r+1)) : L 0 j = v (i.succAbove j) := e _
  have h (j : Fin (r+1)) : L.submatrix Fin.succ j.succAbove =
      B.submatrix id (i.succAbove ∘ j.succAbove) := by
    ext s z
    exact t s _
  change L.permanent = _ ∧ (-1 : ℤ)^i.val * L.det = _
  constructor
  · rw [permanent_row_zero]
    simp only [c, h]
  · rw [Matrix.det_succ_row_zero, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [c, h, pow_add]
    ring

lemma of_partition {r : ℕ} (h₁ : H1)
    (B : Matrix (Fin r) (Fin (r+2)) ℤ)
    (hs : ∀ i j, B i j = 1 ∨ B i j = -1)
    (v : Fin (r+2) → ℤ) (hv : ∀ j, v j = 1 ∨ v j = -1)
    (h :
      let C := fun (i : Fin (r+2)) (j : Fin (r+1)) =>
        B.submatrix id (i.succAbove ∘ j.succAbove)
      let q := (2 : ℤ)^(r+1 - Nat.log 2 (r+2))
      let f := fun i : Fin (r+2) =>
        (∑ j : Fin (r+1), v (i.succAbove j) *
          ((C i j).permanent - (-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
      let g := fun i : Fin (r+2) =>
        (∑ j : Fin (r+1), v (i.succAbove j) *
          ((-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
      ∃ w : ℕ, ∃ S : Finset (Fin (r+2)),
        (∑ i, |f i|) < (2 : ℤ)^w ∧
        (2 : ℤ)^w ∣ (∑ i, f i) - 2 * ∑ i ∈ S, f i ∧
        (∑ i, g i) ≠ 2 * ∑ i ∈ S, g i) :
    ∃ A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A.det ≠ 0 ∧ A.permanent = A.det := by
  let C := fun (i : Fin (r+2)) (j : Fin (r+1)) =>
    B.submatrix id (i.succAbove ∘ j.succAbove)
  let q := (2 : ℤ)^(r+1 - Nat.log 2 (r+2))
  let f := fun i : Fin (r+2) =>
    (∑ j : Fin (r+1), v (i.succAbove j) *
      ((C i j).permanent - (-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
  let g := fun i : Fin (r+2) =>
    (∑ j : Fin (r+1), v (i.succAbove j) *
      ((-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
  obtain ⟨w, S, hb, hm, hn⟩ := h
  obtain ⟨u, hu, hp, hd⟩ := find_row f g w S hb hm hn
  let A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ := Matrix.of
    (Fin.cases u (Fin.cases v (fun i => B i)))
  have ha (i j) : A i j = 1 ∨ A i j = -1 := by
    refine Fin.cases (hu j) (fun k => ?_) i
    exact Fin.cases (hv j) (fun l => hs l j) k
  have ha₀ (j) : A 0 j = u j := rfl
  let L := fun i : Fin (r+2) => A.submatrix Fin.succ i.succAbove
  have hz (i : Fin (r+2)) :
      q * f i = (L i).permanent - (-1 : ℤ)^i.val * (L i).det ∧
      q * g i = (-1 : ℤ)^i.val * (L i).det := by
    have hup : q ∣ (L i).permanent ∧ q ∣ (L i).det :=
      h₁ _ (L i) (fun a b => ha a.succ (i.succAbove b))
    have hdv : q ∣ (-1 : ℤ)^i.val * (L i).det := dvd_mul_of_dvd_right hup.2 _
    have hsums :
        (L i).permanent = ∑ j, v (i.succAbove j) * (C i j).permanent ∧
        (-1 : ℤ)^i.val * (L i).det =
          ∑ j, v (i.succAbove j) * ((-1 : ℤ)^(i.val+j.val) * (C i j).det) :=
      columns B v A (fun _ => rfl) (fun _ _ => rfl) i
    constructor
    · have e : f i = ((L i).permanent - (-1 : ℤ)^i.val * (L i).det) / q := by
        rw [hsums.1, hsums.2]
        simp only [f, mul_sub, sum_sub_distrib]
      rw [e, Int.mul_ediv_cancel' (dvd_sub hup.1 hdv)]
    · have e : g i = ((-1 : ℤ)^i.val * (L i).det) / q := by
        rw [hsums.2]
      rw [e, Int.mul_ediv_cancel' hdv]
  have d : A.det = q * ∑ i, u i * g i := by
    rw [Matrix.det_succ_row_zero, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ha₀, mul_left_comm q, (hz i).2]
    change _ * (L i).det = _
    ring
  refine ⟨A, ha, ?_, ?_⟩
  · rw [d]
    exact mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)) hd
  · have e : A.permanent - A.det = q * ∑ i, u i * f i := by
      rw [OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2.permanent_row_zero,
        Matrix.det_succ_row_zero, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [ha₀, mul_left_comm q, (hz i).1]
      change u i * (L i).permanent - _ * (L i).det = _
      ring
    exact sub_eq_zero.mp (by rw [e, hp, mul_zero])

theorem main : H1 → H2 → H3 → OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2.H2 := by
  intro h₁ h₂ h₃ a b
  by_cases hz : a+b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    obtain ⟨A, hs, hp, hd⟩ := h₂
    exact WangBorder.to_minors (r := 21) A hs (by rw [hd]; decide) (hp.trans hd.symm)
  let k := 4 * (2^a * (2*b+3)) - 1
  let r := 8 * (2^a * (2*b+3)) - 3
  have e : k+k = r+1 := by
    have ha : 0 < (2 : ℕ)^a := by positivity
    have hb : 3 ≤ 2^a * (2*b+3) :=
      le_trans (by omega : 3 ≤ 2*b+3) (Nat.le_mul_of_pos_left _ ha)
    unfold k r
    omega
  rcases h₃ a b hz with h|h
  · obtain ⟨X, Y, hx, hy, hp, hd⟩ := h
    obtain ⟨A, hs, ap, ad⟩ := WangBorder.double_border e X Y hx hy
    exact WangBorder.to_minors A hs (by rw [ad]; exact hd)
      (ap.trans (hp.trans ad.symm))
  · obtain ⟨B, hs, v, hv, hw⟩ := h
    obtain ⟨A, ha, hd, hp⟩ := of_partition h₁ B hs v hv hw
    exact WangBorder.to_minors A ha hd hp

end OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1
