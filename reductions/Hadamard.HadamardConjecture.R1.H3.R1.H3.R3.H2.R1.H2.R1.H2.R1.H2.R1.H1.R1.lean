import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @oskarssarns

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Matrix Finset
open scoped Matrix
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1

/- The order-12 design below turns an arbitrary Williamson-type quadruple
of order w into a sign matrix of order 12w. This also covers noncyclic
quadruples, for which a one-dimensional sequence test would not suffice.
At w = 173 we use the four different blocks in the first block row of
the published array, each normalized to start with +1. The masks are
column major, starting at the low bit, with bit 1 denoting -1.

For larger indices either a small quadruple or an orthogonal array
with five rows missing suffices. We separate prime and composite w.
The five-row completion argument is specialized from PR 370567. -/
-- Source: https://math74.com/Hadamard/02/Hadamard_2076.png
-- Source: https://math74.com/Hadamard/Data/Matrices/SBH-86.txt
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370508
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370567
-- Source: https://thesis.caltech.edu/2899/ (Verheiden, stronger general completion theorem)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H3.lean#L3540-L3618 (via LTS Wiki)

def H1 : Prop :=
  ∀ k : ℕ, 579 ≤ k →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) →
    k % 4 = 3 → ∀ w : ℕ, k = 3*w → w.Prime →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,
        33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,
        63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,
        93,95,99,101,105,107,111,113,115,117,119,123,125,129,131,
        133,135,137,141,143,145,147,153,155,159,161,165,169,171,175,
        177,183,185,189,195,209,257,401,513,641,1281,1353,1601,2049,2081} : Finset ℕ) ∨ ∃ r : ℕ, t = 2^(r+1) + 1) ∧
      w ∈ ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,
        33,37,39,41,43,45,49,51,55,57,61,63,69,75,79,
        85,87,91,97,99,115,117,121,129,135,139,141,145,147,157,
        159,169,175,177,181,187,195,199,205,225,229,231,255,261,265,
        285,289,297,301,307,309,313,327,331,337,339,355,365,367,379,
        381,405,415,441,469,481,499,505,531,549,559,591,615,619,645,
        649,651,661,717,727,741,745,801,805,807,811} : Finset ℕ)) →
    (∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0) ∨
    ∃ A : Matrix (Fin (4*k - 5)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1

def H2 : Prop :=
  ∀ k : ℕ, 579 ≤ k →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) →
    k % 4 = 3 → ∀ w : ℕ, k = 3*w → ¬ w.Prime →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,
        33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,
        63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,
        93,95,99,101,105,107,111,113,115,117,119,123,125,129,131,
        133,135,137,141,143,145,147,153,155,159,161,165,169,171,175,
        177,183,185,189,195,209,257,401,513,641,1281,1353,1601,2049,2081} : Finset ℕ) ∨ ∃ r : ℕ, t = 2^(r+1) + 1) ∧
      w ∈ ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,
        33,37,39,41,43,45,49,51,55,57,61,63,69,75,79,
        85,87,91,97,99,115,117,121,129,135,139,141,145,147,157,
        159,169,175,177,181,187,195,199,205,225,229,231,255,261,265,
        285,289,297,301,307,309,313,327,331,337,339,355,365,367,379,
        381,405,415,441,469,481,499,505,531,549,559,591,615,619,645,
        649,651,661,717,727,741,745,801,805,807,811} : Finset ℕ)) →
    (∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0) ∨
    ∃ A : Matrix (Fin (4*k - 5)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1

section Products

/- The coefficient of each unordered pair of labels controls the
corresponding row inner product. The smaller matrices need neither
cyclic structure nor reflection symmetry. -/
set_option maxHeartbeats 1600000 in
theorem design_product {t w : ℕ} (D : Fin (4*t) → Fin (4*t) → Fin 4)
    (E : Fin (4*t) → Fin (4*t) → ℤ) (pm : ∀ r c, E r c = 1 ∨ E r c = -1)
    (design : ∀ r s i j,
      (∑ c, if min (D r c) (D s c) = i ∧ max (D r c) (D s c) = j then
        E r c * E s c else 0) = if r = s ∧ i = j then (t:ℤ) else 0)
    (quad : ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (t * w)) M := by
  obtain ⟨W, sign, cross, total⟩ := quad
  let A : Matrix (Fin (4*t) × Fin w) (Fin (4*t) × Fin w) ℤ :=
    fun p q => E p.1 q.1 * W (D p.1 q.1) p.2 q.2
  refine real_of_sign_gram (by simp [mul_assoc]) A ?_ ?_
  · rintro ⟨r,a⟩ ⟨c,x⟩
    change E r c * W (D r c) a x = 1 ∨ E r c * W (D r c) a x = -1
    rcases pm r c with h | h <;> rcases sign (D r c) a x with g | g <;> simp [h,g]
  ext ⟨r,a⟩ ⟨s,b⟩
  let C (i j : Fin 4) := ∑ x, W i a x * W j b x
  have sort (i j : Fin 4) : C (min i j) (max i j) = C i j := by
    rcases le_total i j with u | u
    · rw [min_eq_left u, max_eq_right u]
    · rw [min_eq_right u, max_eq_left u]
      exact cross j i a b
  have block (c : Fin (4*t)) :
      (∑ x, A (r,a) (c,x) * A (s,b) (c,x)) =
        ∑ i, ∑ j, (if min (D r c) (D s c) = i ∧ max (D r c) (D s c) = j then
          E r c * E s c else 0) * C i j := by
    simp only [ite_mul, zero_mul, ite_and, sum_ite_irrel, sum_const_zero,
      sum_ite_eq, mem_univ, if_true, sort]
    unfold C
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp [A]
    ring
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, block]
  rw [sum_comm]
  simp_rw [show ∀ i, (∑ c, ∑ j, (if min (D r c) (D s c) = i ∧ max (D r c) (D s c) = j then
    E r c * E s c else 0) * C i j) =
    ∑ j, (if r = s ∧ i = j then (t:ℤ) else 0) * C i j from fun i => by
      rw [sum_comm]
      simp_rw [← sum_mul, design]]
  by_cases h : r = s
  · subst s
    have tot : (∑ i, C i i) = if a = b then 4 * (w:ℤ) else 0 := total a b
    simp only [true_and, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
      ← mul_sum, tot, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    split <;> push_cast <;> ring
  · simp [h, Matrix.smul_apply]

/- A design with three occurrences of each label per row. -/
set_option maxHeartbeats 4000000 in
theorem triple {w : ℕ} (quad : ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (3 * w)) M :=
  design_product (t := 3)
    ![![0, 1, 2, 3, 0, 1, 0, 3, 2, 1, 2, 3],
    ![2, 0, 1, 0, 1, 3, 3, 2, 0, 2, 3, 1],
    ![1, 2, 0, 1, 3, 0, 2, 0, 3, 3, 1, 2],
    ![3, 0, 1, 0, 1, 2, 2, 1, 3, 3, 0, 2],
    ![0, 1, 3, 2, 0, 1, 1, 3, 2, 0, 2, 3],
    ![1, 3, 0, 1, 2, 0, 3, 2, 1, 2, 3, 0],
    ![0, 3, 2, 2, 1, 3, 0, 1, 2, 0, 3, 1],
    ![3, 2, 0, 1, 3, 2, 2, 0, 1, 3, 1, 0],
    ![2, 0, 3, 3, 2, 1, 1, 2, 0, 1, 0, 3],
    ![1, 2, 3, 3, 0, 2, 0, 3, 1, 0, 1, 2],
    ![2, 3, 1, 0, 2, 3, 3, 1, 0, 2, 0, 1],
    ![3, 1, 2, 2, 3, 0, 1, 0, 3, 1, 2, 0]]
    ![![1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1],
    ![1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1],
    ![1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1],
    ![-1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1],
    ![-1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1],
    ![1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1],
    ![-1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1],
    ![1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1],
    ![1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1],
    ![1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1],
    ![-1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1],
    ![1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1]]
    (by decide +kernel) (by decide +kernel) quad

/- The low eight bits of a byte select the nonzero digits. For the
two radices we can verify this elementary identity exhaustively. -/
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem spread_byte (r : ℕ) (hr : r = 2048 ∨ r = 2048^173)
    (a : Fin 256) :
    ((a.val * (((r/2)^8 - 1)/(r/2-1))) &&& ((r^8 - 1)/(r-1))) =
      ∑ i : Fin 8, (if a.val.testBit i.val then 1 else 0) * r^i.val := by
  revert a
  rcases hr with rfl | rfl <;> decide +kernel

/- Group the 173 entries into 22 bytes, with three zero padding bits. -/
set_option maxHeartbeats 1800000 in
theorem expand_bits (r : ℕ) (hr : r = 2048 ∨ r = 2048^173) (u : ℕ)
    (hu : u < 2 ^ 173) :
    let mask := (r^8 - 1)/(r-1)
    let spread := ((r/2)^8 - 1)/(r/2-1)
    let chunk (k : Fin 22) := ((u >>> (8*k.val)) % 256 * spread) &&& mask
    (∑ k, chunk k * r^(8*k.val)) =
    ∑ i : Fin 173, (if u.testBit i.val then 1 else 0) * r^i.val := by
  let d (i : ℕ) := (if u.testBit i then 1 else 0) * r^i
  let a (k : Fin 22) : Fin 256 := ⟨(u >>> (8*k.val)) % 256, Nat.mod_lt _ (by decide)⟩
  have bit (k : Fin 22) (i : Fin 8) :
      (a k).val.testBit i.val = u.testBit (i.val + 8*k.val) := by
    change ((u >>> (8*k.val)) % 2^8).testBit i.val = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and,
      Nat.testBit_shiftRight, Nat.add_comm]
  have pad : (∑ i : Fin (22*8), d i.val) = ∑ i : Fin 173, d i.val := by
    change (∑ i : Fin (173+3), d i.val) = _
    rw [Fin.sum_univ_add]
    have zero (i : Fin 3) : d (173 + i.val) = 0 := by
      have h := Nat.testBit_lt_two_pow (i := 173+i.val) (x := u)
        (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [d, h]
    simp [zero]
  change _ = ∑ i : Fin 173, d i.val
  rw [← pad, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  have step := congrArg (fun z : ℕ => z * r^(8*k.val)) (spread_byte r hr (a k))
  simp only [sum_mul, bit, mul_assoc, ← pow_add] at step
  exact step

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem column_value (r : ℕ) (hr : r = 2048 ∨ r = 2048^173) (b : ℕ) (z : Fin 173) :
    let u := (b >>> (173 * z.val)) % 2^173
    let mask := (r^8 - 1)/(r-1)
    let spread := ((r/2)^8 - 1)/(r/2-1)
    let chunk (k : Fin 22) := ((u >>> (8*k.val)) % 256 * spread) &&& mask
    (↑((r^173 - 1)/(r-1) : ℕ) : ℤ) - 2 * (↑(∑ k, chunk k * r^(8*k.val)) : ℤ) =
      ∑ x : Fin 173, (if b.testBit (173*z.val + x.val) then (-1:ℤ) else 1) * (r:ℤ)^x.val := by
  let u := (b >>> (173*z.val)) % 2^173
  have h := expand_bits r hr u (Nat.mod_lt _ (by decide))
  have geo : (r^173 - 1)/(r-1) = ∑ x : Fin 173, r^x.val := by
    rcases hr with rfl | rfl <;> decide +kernel
  dsimp only at h ⊢
  unfold u at h
  rw [h, geo, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Nat.testBit_mod_two_pow, decide_eq_true x.isLt, Bool.true_and,
    Nat.testBit_shiftRight, Nat.cast_mul, Nat.cast_pow]
  split <;> simp
  ring

/- Column products give polynomials in two variables. The second
variable is evaluated at the 173rd power of the first, so that each
pair of row indices has a separate digit. -/
set_option maxHeartbeats 2400000 in
theorem double_gram {w : ℕ} [NeZero w] (small : 8*w + 2 ≤ 2048)
    (b : Fin 4 → ℕ)
    (check :
      let f (i : Fin 4) (x z : Fin w) : ℤ :=
        if (b i).testBit (w * z.val + x.val) then -1 else 1
      let p (i : Fin 4) (z : Fin w) := ∑ x, f i x z * (2048:ℤ)^x.val
      let q (i : Fin 4) (z : Fin w) := ∑ y, f i y z * ((2048:ℤ)^w)^y.val
      let c (i j : Fin 4) := ∑ z, p i z * q j z
      (∑ i, c i i) = (∑ x : Fin w, 4 * (w:ℤ) * (2048:ℤ)^(x.val+w*x.val)) ∧
        ∀ i j, i < j → c i j = c j i) :
    ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0 := by
  let f (i : Fin 4) (x z : Fin w) : ℤ :=
    if (b i).testBit (w * z.val + x.val) then -1 else 1
  let p (i : Fin 4) (z : Fin w) := ∑ x, f i x z * (2048:ℤ)^x.val
  let q (i : Fin 4) (z : Fin w) := ∑ y, f i y z * ((2048:ℤ)^w)^y.val
  let c (i j : Fin 4) := ∑ z, p i z * q j z
  let C (i j : Fin 4) (t : Fin w × Fin w) := ∑ z, f i t.2 z * f j t.1 z
  let P (t : Fin w × Fin w) := (2048:ℤ)^(finProdFinEquiv t).val
  have pm (i x z) : f i x z = 1 ∨ f i x z = -1 := by unfold f; split <;> simp
  have bound (i j t) : |C i j t| ≤ (w:ℤ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have aux (z) : |f i t.2 z * f j t.1 z| = 1 := by
      rcases pm i t.2 z with h | h <;> rcases pm j t.1 z with g | g <;> simp [h,g]
    simp only [aux, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, le_refl]
  have pack (i j) : (∑ t, C i j t * P t) = c i j := by
    unfold C c
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    unfold p q
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [show P (y,x) = (2048:ℤ)^(x.val+w*y.val) from rfl, pow_add, pow_mul]
    ring
  have inj (u v : Fin w × Fin w → ℤ) (hu : ∀ t, |u t| ≤ 4 * (w:ℤ))
      (hv : ∀ t, |v t| ≤ 4 * (w:ℤ))
      (eq : (∑ t, u t * P t) = ∑ t, v t * P t)
      (t : Fin w × Fin w) : u t = v t := by
    let e : Fin w × Fin w ≃ Fin (w*w) := finProdFinEquiv
    have huq := cyclic_unique 2048 (by decide)
      (fun a : Fin (w*w) => u (e.symm a) - v (e.symm a))
    have bd (a : Fin (w*w)) : |u (e.symm a) - v (e.symm a)| ≤ 2048 - 2 := by
      refine le_trans (abs_sub _ _) ?_
      have := hu (e.symm a)
      have := hv (e.symm a)
      omega
    have z : (∑ a, (u (e.symm a) - v (e.symm a)) * (2048:ℤ)^a.val) ≡ 0
        [ZMOD (2048:ℤ)^(w*w) - 1] := by
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply, sub_mul, sum_sub_distrib]
      change (∑ t, u t * P t) - (∑ t, v t * P t) ≡ 0 [ZMOD _]
      rw [eq, sub_self]
    simpa [sub_eq_zero] using huq bd z (e t)
  have lt (i j : Fin 4) (h : i < j) (t) : C i j t = C j i t := by
    refine inj (C i j) (C j i)
      (fun a => le_trans (bound i j a) (by omega))
      (fun a => le_trans (bound j i a) (by omega)) ?_ t
    rw [pack, pack]
    exact check.2 i j h
  refine ⟨f, pm, ?_, ?_⟩
  · intro i j x y
    rcases lt_trichotomy i j with h | rfl | h
    · exact lt i j h (y,x)
    · rfl
    · exact (lt j i h (y,x)).symm
  · intro x y
    refine inj (fun t => ∑ i, C i i t)
      (fun t => if t.2 = t.1 then 4 * (w:ℤ) else 0) ?_ ?_ ?_ (y,x)
    · intro a
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      simpa using sum_le_sum (s := univ) (fun i _ => bound i i a)
    · intro a
      split <;> simp
    · simp only [sum_mul]
      rw [sum_comm]
      simp only [pack]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      exact check.1

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem check173 (b : Fin 4 → ℕ)
    (test :
      let f (i : Fin 4) (z : Fin 173) := ((b i) >>> (173 * z.val)) % 2^173
      let val (r : ℕ) (u : ℕ) : ℤ :=
        let mask := (r^8 - 1)/(r-1)
        let spread := ((r/2)^8 - 1)/(r/2-1)
        let chunk (k : Fin 22) := ((u >>> (8*k.val)) % 256 * spread) &&& mask
        ((r^173 - 1)/(r-1) : ℕ) - 2 * (↑(∑ k, chunk k * r^(8*k.val)) : ℤ)
      let p (i : Fin 4) (z : Fin 173) := val 2048 (f i z)
      let q (i : Fin 4) (z : Fin 173) := val (2048^173) (f i z)
      let c (i j : Fin 4) := ∑ z, p i z * q j z
      (∑ i, c i i) = 692 * (↑(((2048^174)^173 - 1)/(2048^174-1):ℕ):ℤ) ∧
      ∀ i j, i < j → c i j = c j i) :
    ∃ M, Hadamard.IsHadamard' (n := 2076) M := by
  apply triple (w := 173)
  apply double_gram (by decide) b
  have diag : 692 * (↑(((2048^174)^173 - 1)/(2048^174-1):ℕ):ℤ) =
      (∑ x : Fin 173, 4 * (173:ℤ) * (2048:ℤ)^(x.val+173*x.val)) := by decide +kernel
  dsimp only at test ⊢
  have low := column_value 2048 (Or.inl rfl)
  have high := column_value (2048^173) (Or.inr rfl)
  dsimp only at low high
  simp only [low, high, diag, Nat.cast_pow, Nat.cast_ofNat] at test
  exact test

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem order2076 : ∃ M, Hadamard.IsHadamard' (n := 2076) M :=
  check173
    ![0x987e1987ff99819e607e0007e06798199ffe1987e198c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8987e1987ff99819e607e0007e06798199ffe1987e1c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0f8987e1987ff99819e607e0007e06798199ffe1987e1c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f098987e1987ff99819e607e0007e06798199ffe1987e4c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f218987e1987ff99819e607e0007e06798199ffe1987f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3fe18987e1987ff99819e607e0007e06798199ffe1987f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3fe18987e1987ff99819e607e0007e06798199ffe1987f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3fe18987e1987ff99819e607e0007e06798199ffe1987f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc27e18987e1987ff99819e607e0007e06798199ffe1993f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc87e18987e1987ff99819e607e0007e06798199ffe19c3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0cf87e18987e1987ff99819e607e0007e06798199ffe19c3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0c987e18987e1987ff99819e607e0007e06798199ffe1cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff0f987e18987e1987ff99819e607e0007e06798199ffe1cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff09987e18987e1987ff99819e607e0007e06798199ffe4cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfff21987e18987e1987ff99819e607e0007e06798199fff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfffe1987e18987e1987ff99819e607e0007e06798199fff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfffe1987e18987e1987ff99819e607e0007e06798199fff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfffe1987e18987e1987ff99819e607e0007e06798199fff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfffe1987e18987e1987ff99819e607e0007e06798199fff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfffe1987e18987e1987ff99819e607e0007e06798199fff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0ccfffe1987e18987e1987ff99819e607e0007e06798199fff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0cc9ffe1987e18987e1987ff99819e607e0007e0679819cfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0cf9ffe1987e18987e1987ff99819e607e0007e0679819cfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0c99ffe1987e18987e1987ff99819e607e0007e067981ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0f99ffe1987e18987e1987ff99819e607e0007e067981ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc0999ffe1987e18987e1987ff99819e607e0007e067984ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc2199ffe1987e18987e1987ff99819e607e0007e067990ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cc8199ffe1987e18987e1987ff99819e607e0007e0679c0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033cf8199ffe1987e18987e1987ff99819e607e0007e0679c0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033c98199ffe1987e18987e1987ff99819e607e0007e067cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033f98199ffe1987e18987e1987ff99819e607e0007e067cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f033f98199ffe1987e18987e1987ff99819e607e0007e067cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f032798199ffe1987e18987e1987ff99819e607e0007e073cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f03e798199ffe1987e18987e1987ff99819e607e0007e073cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f026798199ffe1987e18987e1987ff99819e607e0007e133cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f086798199ffe1987e18987e1987ff99819e607e0007e433cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003f206798199ffe1987e18987e1987ff99819e607e0007f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003fe06798199ffe1987e18987e1987ff99819e607e0007f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003fe06798199ffe1987e18987e1987ff99819e607e0007f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f0003fe06798199ffe1987e18987e1987ff99819e607e0007f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f00027e06798199ffe1987e18987e1987ff99819e607e0013f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f00087e06798199ffe1987e18987e1987ff99819e607e0043f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f00207e06798199ffe1987e18987e1987ff99819e607e0103f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f00807e06798199ffe1987e18987e1987ff99819e607e0403f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f02007e06798199ffe1987e18987e1987ff99819e607e1003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f08007e06798199ffe1987e18987e1987ff99819e607e4003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303f20007e06798199ffe1987e18987e1987ff99819e607f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303fe0007e06798199ffe1987e18987e1987ff99819e607f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303fe0007e06798199ffe1987e18987e1987ff99819e607f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf303fe0007e06798199ffe1987e18987e1987ff99819e607f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf3027e0007e06798199ffe1987e18987e1987ff99819e613f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf3087e0007e06798199ffe1987e18987e1987ff99819e643f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf3207e0007e06798199ffe1987e18987e1987ff99819e703f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf3e07e0007e06798199ffe1987e18987e1987ff99819e703f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cf2607e0007e06798199ffe1987e18987e1987ff99819f303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cfe607e0007e06798199ffe1987e18987e1987ff99819f303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0cfe607e0007e06798199ffe1987e18987e1987ff99819f303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0c9e607e0007e06798199ffe1987e18987e1987ff9981cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc0f9e607e0007e06798199ffe1987e18987e1987ff9981cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc099e607e0007e06798199ffe1987e18987e1987ff9984cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc219e607e0007e06798199ffe1987e18987e1987ff9990cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccc819e607e0007e06798199ffe1987e18987e1987ff99c0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffccf819e607e0007e06798199ffe1987e18987e1987ff99c0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffcc9819e607e0007e06798199ffe1987e18987e1987ff9cc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffcf9819e607e0007e06798199ffe1987e18987e1987ff9cc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3ffc99819e607e0007e06798199ffe1987e18987e1987ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3fff99819e607e0007e06798199ffe1987e18987e1987ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3fff99819e607e0007e06798199ffe1987e18987e1987ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3fff99819e607e0007e06798199ffe1987e18987e1987ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3fff99819e607e0007e06798199ffe1987e18987e1987ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3fff99819e607e0007e06798199ffe1987e18987e1987ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc3fff99819e607e0007e06798199ffe1987e18987e1987ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc27ff99819e607e0007e06798199ffe1987e18987e1993ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cc87ff99819e607e0007e06798199ffe1987e18987e19c3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0cf87ff99819e607e0007e06798199ffe1987e18987e19c3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0c987ff99819e607e0007e06798199ffe1987e18987e1cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f0f987ff99819e607e0007e06798199ffe1987e18987e1cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f09987ff99819e607e0007e06798199ffe1987e18987e4cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3f21987ff99819e607e0007e06798199ffe1987e18987f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3fe1987ff99819e607e0007e06798199ffe1987e18987f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3fe1987ff99819e607e0007e06798199ffe1987e18987f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c3fe1987ff99819e607e0007e06798199ffe1987e18987f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c27e1987ff99819e607e0007e06798199ffe1987e18993f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8c87e1987ff99819e607e0007e06798199ffe1987e189c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8f87e1987ff99819e607e0007e06798199ffe1987e189c3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0c8987e1987ff99819e607e0007e06798199ffe1987e18cc3f0cc3ffccc0cf303f0003f033cc0ccfff0cc3f0cbffffffffffffffffffffffffffffffffffffffffffe,
      0x787f879e1ffe7e18019e619ff9e06001e18780786663c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c333787f879e1ffe7e18019e619ff9e06001e18780786663c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c333187f879e1ffe7e18019e619ff9e06001e18780786666c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c333307f879e1ffe7e18019e619ff9e06001e1878078666783fc3cf0fff3f0c00cf30cffcf03000f0c3c03c3333c7f879e1ffe7e18019e619ff9e06001e1878078666783fc3cf0fff3f0c00cf30cffcf03000f0c3c03c3333c7f879e1ffe7e18019e619ff9e06001e1878078666783fc3cf0fff3f0c00cf30cffcf03000f0c3c03c3333c1f879e1ffe7e18019e619ff9e06001e1878078666786fc3cf0fff3f0c00cf30cffcf03000f0c3c03c3333c37879e1ffe7e18019e619ff9e06001e1878078666787bc3cf0fff3f0c00cf30cffcf03000f0c3c03c3333c3d879e1ffe7e18019e619ff9e06001e1878078666787ec3cf0fff3f0c00cf30cffcf03000f0c3c03c3333c3f079e1ffe7e18019e619ff9e06001e1878078666787f83cf0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc79e1ffe7e18019e619ff9e06001e1878078666787f83cf0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc79e1ffe7e18019e619ff9e06001e1878078666787f83cf0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc19e1ffe7e18019e619ff9e06001e1878078666787f86cf0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc31e1ffe7e18019e619ff9e06001e1878078666787f878f0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc3de1ffe7e18019e619ff9e06001e1878078666787f878f0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc3c61ffe7e18019e619ff9e06001e1878078666787f879b0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc3cc1ffe7e18019e619ff9e06001e1878078666787f879e0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf1ffe7e18019e619ff9e06001e1878078666787f879e0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf1ffe7e18019e619ff9e06001e1878078666787f879e0fff3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf07fe7e18019e619ff9e06001e1878078666787f879e1bff3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0dfe7e18019e619ff9e06001e1878078666787f879e1eff3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0f7e7e18019e619ff9e06001e1878078666787f879e1fbf3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fde7e18019e619ff9e06001e1878078666787f879e1fef3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0ff67e18019e619ff9e06001e1878078666787f879e1ffb3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0ffc7e18019e619ff9e06001e1878078666787f879e1ffe3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fff7e18019e619ff9e06001e1878078666787f879e1ffe3f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fff1e18019e619ff9e06001e1878078666787f879e1ffe6f0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fff3618019e619ff9e06001e1878078666787f879e1ffe7b0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fff3c18019e619ff9e06001e1878078666787f879e1ffe7e0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f18019e619ff9e06001e1878078666787f879e1ffe7e0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f18019e619ff9e06001e1878078666787f879e1ffe7e0c00cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f00019e619ff9e06001e1878078666787f879e1ffe7e1800cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c019e619ff9e06001e1878078666787f879e1ffe7e1800cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c019e619ff9e06001e1878078666787f879e1ffe7e1800cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c019e619ff9e06001e1878078666787f879e1ffe7e1800cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c019e619ff9e06001e1878078666787f879e1ffe7e1800cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c019e619ff9e06001e1878078666787f879e1ffe7e1800cf30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c001e619ff9e06001e1878078666787f879e1ffe7e18018f30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00de619ff9e06001e1878078666787f879e1ffe7e18018f30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00c6619ff9e06001e1878078666787f879e1ffe7e18019b30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cc619ff9e06001e1878078666787f879e1ffe7e18019e30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf619ff9e06001e1878078666787f879e1ffe7e18019e30cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf019ff9e06001e1878078666787f879e1ffe7e18019e60cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf319ff9e06001e1878078666787f879e1ffe7e18019e60cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf319ff9e06001e1878078666787f879e1ffe7e18019e60cffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf301ff9e06001e1878078666787f879e1ffe7e18019e618ffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf30dff9e06001e1878078666787f879e1ffe7e18019e618ffcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf30c7f9e06001e1878078666787f879e1ffe7e18019e619bfcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cdf9e06001e1878078666787f879e1ffe7e18019e619efcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cf79e06001e1878078666787f879e1ffe7e18019e619fbcf03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cfd9e06001e1878078666787f879e1ffe7e18019e619fecf03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cff1e06001e1878078666787f879e1ffe7e18019e619ff8f03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffde06001e1878078666787f879e1ffe7e18019e619ff8f03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffc606001e1878078666787f879e1ffe7e18019e619ff9b03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcc06001e1878078666787f879e1ffe7e18019e619ff9e03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf06001e1878078666787f879e1ffe7e18019e619ff9e03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf06001e1878078666787f879e1ffe7e18019e619ff9e03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf06001e1878078666787f879e1ffe7e18019e619ff9e03000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf00001e1878078666787f879e1ffe7e18019e619ff9e06000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03001e1878078666787f879e1ffe7e18019e619ff9e06000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03001e1878078666787f879e1ffe7e18019e619ff9e06000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03001e1878078666787f879e1ffe7e18019e619ff9e06000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03001e1878078666787f879e1ffe7e18019e619ff9e06000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03001e1878078666787f879e1ffe7e18019e619ff9e06000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03001e1878078666787f879e1ffe7e18019e619ff9e06000f0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf0300061878078666787f879e1ffe7e18019e619ff9e06001b0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03000c1878078666787f879e1ffe7e18019e619ff9e06001e0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03000f1878078666787f879e1ffe7e18019e619ff9e06001e0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03000f1878078666787f879e1ffe7e18019e619ff9e06001e0c3c03c3333c3fc3cf0fff3f0c00cf30cffcf03000f0078078666787f879e1ffe7e18019e619ff9e06001e183c03c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c78078666787f879e1ffe7e18019e619ff9e06001e183c03c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c78078666787f879e1ffe7e18019e619ff9e06001e183c03c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c18078666787f879e1ffe7e18019e619ff9e06001e186c03c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c30078666787f879e1ffe7e18019e619ff9e06001e187803c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c078666787f879e1ffe7e18019e619ff9e06001e187803c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c078666787f879e1ffe7e18019e619ff9e06001e187803c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c078666787f879e1ffe7e18019e619ff9e06001e187803c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c078666787f879e1ffe7e18019e619ff9e06001e187803c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c018666787f879e1ffe7e18019e619ff9e06001e187806c3333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c030666787f879e1ffe7e18019e619ff9e06001e18780783333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c666787f879e1ffe7e18019e619ff9e06001e18780783333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c666787f879e1ffe7e18019e619ff9e06001e18780783333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c066787f879e1ffe7e18019e619ff9e06001e18780786333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c366787f879e1ffe7e18019e619ff9e06001e18780786333c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c306787f879e1ffe7e18019e619ff9e06001e18780786633c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c336787f879e1ffe7e18019e619ff9e06001e18780786633c3fc3cf0fff3f0c00cf30cffcf03000f0c3c03c3300000000000000000000000000000000000000000000,
      0x154b334b4ab52ad2d332d52aab353354cb532cb52d4a55a665a5aa56a969666956aaa6566559a5669a5695a554b334b4ab52ad2d332d4aab353354cb532cb52d4a955a665a5aa56a96966695aaa6566559a5669a5695a9554b334b4ab52ad2d332d2ab353354cb532cb52d4aa555a665a5aa56a96966696aa6566559a5669a5695aa5554b334b4ab52ad2d332cab353354cb532cb52d4aa9555a665a5aa56a9696669aa6566559a5669a5695aa8d554b334b4ab52ad2d3332b353354cb532cb52d4aaa9555a665a5aa56a9696666a6566559a5669a5695aaa2d554b334b4ab52ad2d334b353354cb532cb52d4aaaa9555a665a5aa56a969665a6566559a5669a5695aaa92d554b334b4ab52ad2d333353354cb532cb52d4aaaa69555a665a5aa56a9696666566559a5669a5695aaaa32d554b334b4ab52ad2d35353354cb532cb52d4aaaaa69555a665a5aa56a969656566559a5669a5695aaaa932d554b334b4ab52ad2d3353354cb532cb52d4aaab2669555a665a5aa56a96966566559a5669a5695aaaa6332d554b334b4ab52ad2d553354cb532cb52d4aaab2a669555a665a5aa56a9695566559a5669a5695aaaa69332d554b334b4ab52ad2d53354cb532cb52d4aaab326669555a665a5aa56a969566559a5669a5695aaaa665332d554b334b4ab52ad2d3354cb532cb52d4aaab3496669555a665a5aa56a96966559a5669a5695aaaa658d332d554b334b4ab52ad33354cb532cb52d4aaab35296669555a665a5aa56a9666559a5669a5695aaaa6562d332d554b334b4ab52ad5354cb532cb52d4aaab352a96669555a665a5aa56a956559a5669a5695aaaa65692d332d554b334b4ab52ad354cb532cb52d4aaab3532696669555a665a5aa56a96559a5669a5695aaaa656652d332d554b334b4ab52ad54cb532cb52d4aaab35329696669555a665a5aa56a9559a5669a5695aaaa65668d2d332d554b334b4ab52b54cb532cb52d4aaab353329696669555a665a5aa56a559a5669a5695aaaa656662d2d332d554b334b4ab52d4cb532cb52d4aaab35334a9696669555a665a5aa56959a5669a5695aaaa656658ad2d332d554b334b4ab534cb532cb52d4aaab353352a9696669555a665a5aa5659a5669a5695aaaa6566562ad2d332d554b334b4ab54cb532cb52d4aaab353354aa9696669555a665a5aa559a5669a5695aaaa65665592ad2d332d554b334b4ab54b532cb52d4aaab353354a6a9696669555a665a5aa55a5669a5695aaaa656655a52ad2d332d554b334b4ab4b532cb52d4aaab353354c96a9696669555a665a5aa5a5669a5695aaaa6566559952ad2d332d554b334b4ab3532cb52d4aaab353354ca56a9696669555a665a5aa65669a5695aaaa6566559a352ad2d332d554b334b4ad532cb52d4aaab353354caa56a9696669555a665a5a95669a5695aaaa6566559a8b52ad2d332d554b334b4b532cb52d4aaab353354cb2a56a9696669555a665a5a5669a5695aaaa6566559a62b52ad2d332d554b334b4d32cb52d4aaab353354cb4aa56a9696669555a665a59669a5695aaaa6566559a58ab52ad2d332d554b334b532cb52d4aaab353354cb52aa56a9696669555a665a5669a5695aaaa6566559a564ab52ad2d332d554b334b52cb52d4aaab353354cb529aa56a9696669555a665a569a5695aaaa6566559a5694ab52ad2d332d554b334b2cb52d4aaab353354cb5325aa56a9696669555a665a69a5695aaaa6566559a56634ab52ad2d332d554b334ccb52d4aaab353354cb532a5aa56a9696669555a66599a5695aaaa6566559a5668b4ab52ad2d332d554b3354b52d4aaab353354cb532aa5aa56a9696669555a6655a5695aaaa6566559a566a4b4ab52ad2d332d554b334b52d4aaab353354cb532c9a5aa56a9696669555a665a5695aaaa6566559a566994b4ab52ad2d332d554b33352d4aaab353354cb532ca5a5aa56a9696669555a6665695aaaa6566559a5669a34b4ab52ad2d332d554b3552d4aaab353354cb532caa5a5aa56a9696669555a655695aaaa6566559a5669a934b4ab52ad2d332d554b352d4aaab353354cb532cb265a5aa56a9696669555a65695aaaa6566559a5669a6334b4ab52ad2d332d554b52d4aaab353354cb532cb4a65a5aa56a9696669555a5695aaaa6566559a5669a59334b4ab52ad2d332d554b2d4aaab353354cb532cb52665a5aa56a9696669555a695aaaa6566559a5669a563334b4ab52ad2d332d554cd4aaab353354cb532cb52a665a5aa56a9696669555995aaaa6566559a5669a568b334b4ab52ad2d332d55554aaab353354cb532cb52aa665a5aa56a969666955555aaaa6566559a5669a56a4b334b4ab52ad2d332d5554aaab353354cb532cb52c9a665a5aa56a96966695555aaaa6566559a5669a56994b334b4ab52ad2d332d554aaab353354cb532cb52d25a665a5aa56a9696669555aaaa6566559a5669a569654b334b4ab52ad2d332d54aaab353354cb532cb52d495a665a5aa56a969666955aaaa6566559a5669a569595555555555555555555552aaaaaaaaaaaaaaaaaaaac5555555555555555555556aaaaaaaaaaaaaaaaaaaa92aab353354cb532cb52d4b2d354b2cccacccb2d534aaaaa6566559a5669a5695a69655a6999a999a69565a8aab353354cb532cb52d4ab2d354b2cccacccb2d534aaaa6566559a5669a5695aa69655a6999a999a69565a2ab353354cb532cb52d4aab2d354b2cccacccb2d534aaa6566559a5669a5695aaa69655a6999a999a695658ab353354cb532cb52d4aacb2d354b2cccacccb2d532aa6566559a5669a5695aa9a69655a6999a999a695662b353354cb532cb52d4aab4b2d354b2cccacccb2d52aa6566559a5669a5695aaa5a69655a6999a999a69568b353354cb532cb52d4aaab4b2d354b2cccacccb2d52a6566559a5669a5695aaaa5a69655a6999a999a69563353354cb532cb52d4aaab34b2d354b2cccacccb2d4a6566559a5669a5695aaaa65a69655a6999a999a6959353354cb532cb52d4aaaad34b2d354b2cccacccb2d26566559a5669a5695aaaa965a69655a6999a999a696353354cb532cb52d4aaab3534b2d354b2cccacccb2ca566559a5669a5695aaaa6565a69655a6999a999a69953354cb532cb52d4aaab2d534b2d354b2cccacccb2a566559a5669a5695aaaa69565a69655a6999a999a6a53354cb532cb52d4aaab32d534b2d354b2cccacccb2966559a5669a5695aaaa669565a69655a6999a999a693354cb532cb52d4aaab34ad534b2d354b2cccacccb266559a5669a5695aaaa65a9565a69655a6999a999a63354cb532cb52d4aaab3532d534b2d354b2cccacccaa6559a5669a5695aaaa65669565a69655a6999a999a9354cb532cb52d4aaab352b2d534b2d354b2cccaccca6559a5669a5695aaaa656a69565a69655a6999a999a354cb532cb52d4aaab3532b2d534b2d354b2cccaccca559a5669a5695aaaa6566a69565a69655a6999a999954cb532cb52d4aaab3532cb2d534b2d354b2cccacca559a5669a5695aaaa65669a69565a69655a6999a99a54cb532cb52d4aaab35332cb2d534b2d354b2cccacc959a5669a5695aaaa656669a69565a69655a6999a9994cb532cb52d4aaab35334ccb2d534b2d354b2cccaca59a5669a5695aaaa6566599a69565a69655a6999a9a4cb532cb52d4aaab353352ccb2d534b2d354b2cccac99a5669a5695aaaa65665699a69565a69655a6999a98cb532cb52d4aaab353354cccb2d534b2d354b2cccaa9a5669a5695aaaa656655999a69565a69655a6999aa4b532cb52d4aaab353354acccb2d534b2d354b2ccca9a5669a5695aaaa656655a999a69565a69655a6999a8b532cb52d4aaab353354cacccb2d534b2d354b2cccaa5669a5695aaaa6566559a999a69565a69655a6999a3532cb52d4aaab353354caacccb2d534b2d354b2ccca5669a5695aaaa6566559aa999a69565a69655a69999532cb52d4aaab353354cacacccb2d534b2d354b2cca5669a5695aaaa6566559a9a999a69565a69655a699a532cb52d4aaab353354cb2cacccb2d534b2d354b2cc9669a5695aaaa6566559a69a999a69565a69655a699932cb52d4aaab353354cb4ccacccb2d534b2d354b2ca669a5695aaaa6566559a599a999a69565a69655a69a32cb52d4aaab353354cb52ccacccb2d534b2d354b2ca69a5695aaaa6566559a5699a999a69565a69655a6992cb52d4aaab353354cb52cccacccb2d534b2d354b2a69a5695aaaa6566559a56999a999a69565a69655a6a2cb52d4aaab353354cb532cccacccb2d534b2d354b2a9a5695aaaa6566559a566999a999a69565a69655a68cb52d4aaab353354cb532acccacccb2d534b2d354b29a5695aaaa6566559a566a999a999a69565a69655a64b52d4aaab353354cb532b2cccacccb2d534b2d354a9a5695aaaa6566559a566a6999a999a69565a69655a8b52d4aaab353354cb532cb2cccacccb2d534b2d354aa5695aaaa6566559a5669a6999a999a69565a69655a352d4aaab353354cb532cab2cccacccb2d534b2d354a5695aaaa6566559a5669aa6999a999a69565a69655952d4aaab353354cb532cacb2cccacccb2d534b2d3525695aaaa6566559a5669a9a6999a999a69565a6965652d4aaab353354cb532cb34b2cccacccb2d534b2d349695aaaa6566559a5669a65a6999a999a69565a696592d4aaab353354cb532cb4d4b2cccacccb2d534b2d32695aaaa6566559a5669a595a6999a999a69565a69662d4aaab353354cb532cb5354b2cccacccb2d534b2d2a95aaaa6566559a5669a5655a6999a999a69565a6968d4aaab353354cb532cb52b54b2cccacccb2d534b2d295aaaa6566559a5669a56a55a6999a999a69565a69654aaab353354cb532cb52b354b2cccacccb2d534b2c95aaaa6566559a5669a56a655a6999a999a69565a6994aaab353354cb532cb52cd354b2cccacccb2d534b2a5aaaa6566559a5669a5699655a6999a999a69565a6a4aaab353354cb532cb52d2d354b2cccacccb2d534b29aaaa6566559a5669a56969655a6999a999a69565a68aaab353354cb532cb52d4ad354b2cccacccb2d534b2aaaa6566559a5669a5695a9655a6999a999a69565a62aaaaaaaaaaaaaaaaaaaacaaaaaaaaaaaaaaaaaaaab2aaaaaaaaaaaaaaaaaaaa9aaaaaaaaaaaaaaaaaaaaa40000000000000000000000000000000000000000000,
      0xd2cab4d33353334d2acb52aab353354cb532cb52d4a969aa596665666596a9a56aaa6566559a5669a5695a4d2cab4d33353334d2acb4aab353354cb532cb52d4a9969aa596665666596a9a5aaa6566559a5669a5695a94d2cab4d33353334d2acb2ab353354cb532cb52d4aa5969aa596665666596a9a6aa6566559a5669a5695aa34d2cab4d33353334d2accab353354cb532cb52d4aaa5969aa596665666596a99aa6566559a5669a5695aa8b4d2cab4d33353334d2ad2b353354cb532cb52d4aaaa5969aa596665666596a96a6566559a5669a5695aaa4b4d2cab4d33353334d2acb353354cb532cb52d4aaa9a5969aa596665666596a9a6566559a5669a5695aaa8cb4d2cab4d33353334d2b3353354cb532cb52d4aaaa9a5969aa596665666596a66566559a5669a5695aaaa2cb4d2cab4d33353334d2d353354cb532cb52d4aaaaa9a5969aa59666566659696566559a5669a5695aaaa8acb4d2cab4d33353334d3353354cb532cb52d4aaab2a9a5969aa5966656665966566559a5669a5695aaaa62acb4d2cab4d33353334d553354cb532cb52d4aaab2aa9a5969aa596665666595566559a5669a5695aaaa692acb4d2cab4d33353334d53354cb532cb52d4aaab326a9a5969aa59666566659566559a5669a5695aaaa6652acb4d2cab4d33353334d3354cb532cb52d4aaab3496a9a5969aa5966656665966559a5669a5695aaaa658d2acb4d2cab4d333533353354cb532cb52d4aaab35296a9a5969aa596665666566559a5669a5695aaaa6564d2acb4d2cab4d33353335354cb532cb52d4aaab352996a9a5969aa59666566656559a5669a5695aaaa65694d2acb4d2cab4d3335333354cb532cb52d4aaab3532596a9a5969aa5966656666559a5669a5695aaaa656634d2acb4d2cab4d333533554cb532cb52d4aaab3532a596a9a5969aa596665665559a5669a5695aaaa6566934d2acb4d2cab4d33353354cb532cb52d4aaab353326596a9a5969aa59666566559a5669a5695aaaa65666334d2acb4d2cab4d3335354cb532cb52d4aaab35334a6596a9a5969aa5966656559a5669a5695aaaa656659334d2acb4d2cab4d333534cb532cb52d4aaab35335266596a9a5969aa596665659a5669a5695aaaa6566563334d2acb4d2cab4d33354cb532cb52d4aaab353354a66596a9a5969aa59666559a5669a5695aaaa65665593334d2acb4d2cab4d33354b532cb52d4aaab353354a666596a9a5969aa5966655a5669a5695aaaa656655a53334d2acb4d2cab4d3334b532cb52d4aaab353354c9666596a9a5969aa596665a5669a5695aaaa6566559953334d2acb4d2cab4d3333532cb52d4aaab353354ca5666596a9a5969aa5966665669a5695aaaa6566559a353334d2acb4d2cab4d335532cb52d4aaab353354caa5666596a9a5969aa596655669a5695aaaa6566559a9353334d2acb4d2cab4d33532cb52d4aaab353354cb265666596a9a5969aa59665669a5695aaaa6566559a63353334d2acb4d2cab4d3532cb52d4aaab353354cb4a65666596a9a5969aa5965669a5695aaaa6566559a593353334d2acb4d2cab4d332cb52d4aaab353354cb52665666596a9a5969aa596669a5695aaaa6566559a5633353334d2acb4d2cab4d52cb52d4aaab353354cb52a665666596a9a5969aa59569a5695aaaa6566559a56933353334d2acb4d2cab4d2cb52d4aaab353354cb5326665666596a9a5969aa5969a5695aaaa6566559a566533353334d2acb4d2cab4ccb52d4aaab353354cb53296665666596a9a5969aa599a5695aaaa6566559a5668d33353334d2acb4d2cab54b52d4aaab353354cb532a96665666596a9a5969aa55a5695aaaa6566559a566a4d33353334d2acb4d2cab4b52d4aaab353354cb532c996665666596a9a5969aa5a5695aaaa6566559a566994d33353334d2acb4d2cab352d4aaab353354cb532ca596665666596a9a5969aa65695aaaa6566559a5669a34d33353334d2acb4d2cad52d4aaab353354cb532caa596665666596a9a5969a95695aaaa6566559a5669a8b4d33353334d2acb4d2cb52d4aaab353354cb532cb2a596665666596a9a5969a5695aaaa6566559a5669a62b4d33353334d2acb4d2cd2d4aaab353354cb532cb4aa596665666596a9a59699695aaaa6566559a5669a58ab4d33353334d2acb4d2d2d4aaab353354cb532cb52aa596665666596a9a5969695aaaa6566559a5669a564ab4d33353334d2acb4d2cd4aaab353354cb532cb529aa596665666596a9a596995aaaa6566559a5669a568cab4d33353334d2acb4d354aaab353354cb532cb52a9aa596665666596a9a59655aaaa6566559a5669a56a2cab4d33353334d2acb4d54aaab353354cb532cb52ca9aa596665666596a9a5955aaaa6566559a5669a56992cab4d33353334d2acb4d4aaab353354cb532cb52d269aa596665666596a9a595aaaa6566559a5669a569652cab4d33353334d2acb4caaab353354cb532cb52d4969aa596665666596a9a59aaaa6566559a5669a56959555555555555555555554aaaaaaaaaaaaaaaaaaaaac555555555555555555555aaaaaaaaaaaaaaaaaaaaa92aab353354cb532cb52d4aab4ccb4b54ad52d2ccd2aaaaa6566559a5669a5695aaa599a5a55a956969996a8aab353354cb532cb52d4aaab4ccb4b54ad52d2ccd2aaaa6566559a5669a5695aaaa599a5a55a956969996a2ab353354cb532cb52d4aaaab4ccb4b54ad52d2ccd2aaa6566559a5669a5695aaaaa599a5a55a9569699968ab353354cb532cb52d4aaaaab4ccb4b54ad52d2ccd2aa6566559a5669a5695aaaaaa599a5a55a9569699962b353354cb532cb52d4aab2aab4ccb4b54ad52d2cccaa6566559a5669a5695aaa6aaa599a5a55a956969998b353354cb532cb52d4aaad2aab4ccb4b54ad52d2ccaa6566559a5669a5695aaa96aaa599a5a55a9569699a3353354cb532cb52d4aaaad2aab4ccb4b54ad52d2cca6566559a5669a5695aaaa96aaa599a5a55a95696999353354cb532cb52d4aaaacd2aab4ccb4b54ad52d2ca6566559a5669a5695aaaa996aaa599a5a55a956969a353354cb532cb52d4aaab2cd2aab4ccb4b54ad52d2ca566559a5669a5695aaaa6996aaa599a5a55a956969953354cb532cb52d4aaab2ccd2aab4ccb4b54ad52d2a566559a5669a5695aaaa69996aaa599a5a55a95696a53354cb532cb52d4aaab32ccd2aab4ccb4b54ad52d2966559a5669a5695aaaa669996aaa599a5a55a9569693354cb532cb52d4aaab34accd2aab4ccb4b54ad52d266559a5669a5695aaaa65a9996aaa599a5a55a956963354cb532cb52d4aaab3532ccd2aab4ccb4b54ad52ca6559a5669a5695aaaa65669996aaa599a5a55a95699354cb532cb52d4aaab352d2ccd2aab4ccb4b54ad52a6559a5669a5695aaaa656969996aaa599a5a55a956a354cb532cb52d4aaab3532d2ccd2aab4ccb4b54ad52a559a5669a5695aaaa6566969996aaa599a5a55a956954cb532cb52d4aaab3532ad2ccd2aab4ccb4b54ad52559a5669a5695aaaa6566a969996aaa599a5a55a95654cb532cb52d4aaab353332d2ccd2aab4ccb4b54ad4959a5669a5695aaaa656666969996aaa599a5a55a9594cb532cb52d4aaab35334d2d2ccd2aab4ccb4b54ad259a5669a5695aaaa6566596969996aaa599a5a55a964cb532cb52d4aaab35335352d2ccd2aab4ccb4b54ac99a5669a5695aaaa65665656969996aaa599a5a55a98cb532cb52d4aaab353354d52d2ccd2aab4ccb4b54aa9a5669a5695aaaa656655956969996aaa599a5a55aa4b532cb52d4aaab353354ad52d2ccd2aab4ccb4b54a9a5669a5695aaaa656655a956969996aaa599a5a55a8b532cb52d4aaab353354cad52d2ccd2aab4ccb4b54aa5669a5695aaaa6566559a956969996aaa599a5a55a3532cb52d4aaab353354caad52d2ccd2aab4ccb4b54a5669a5695aaaa6566559aa956969996aaa599a5a559532cb52d4aaab353354cacad52d2ccd2aab4ccb4b525669a5695aaaa6566559a9a956969996aaa599a5a56532cb52d4aaab353354cb34ad52d2ccd2aab4ccb4b49669a5695aaaa6566559a65a956969996aaa599a5a5932cb52d4aaab353354cb4d4ad52d2ccd2aab4ccb4b2669a5695aaaa6566559a595a956969996aaa599a5a632cb52d4aaab353354cb5354ad52d2ccd2aab4ccb4aa69a5695aaaa6566559a5655a956969996aaa599a5a92cb52d4aaab353354cb52b54ad52d2ccd2aab4ccb4a69a5695aaaa6566559a56a55a956969996aaa599a5a2cb52d4aaab353354cb532b54ad52d2ccd2aab4ccb4a9a5695aaaa6566559a566a55a956969996aaa599a58cb52d4aaab353354cb532cb54ad52d2ccd2aab4ccb29a5695aaaa6566559a5669a55a956969996aaa599a64b52d4aaab353354cb532b4b54ad52d2ccd2aab4cca9a5695aaaa6566559a566a5a55a956969996aaa599a8b52d4aaab353354cb532cb4b54ad52d2ccd2aab4ccaa5695aaaa6566559a5669a5a55a956969996aaa599a352d4aaab353354cb532cab4b54ad52d2ccd2aab4cca5695aaaa6566559a5669aa5a55a956969996aaa599952d4aaab353354cb532cacb4b54ad52d2ccd2aab4ca5695aaaa6566559a5669a9a5a55a956969996aaa59a52d4aaab353354cb532cb2cb4b54ad52d2ccd2aab4c9695aaaa6566559a5669a69a5a55a956969996aaa5992d4aaab353354cb532cb4ccb4b54ad52d2ccd2aab4a695aaaa6566559a5669a599a5a55a956969996aaa5a2d4aaab353354cb532cb52ccb4b54ad52d2ccd2aab4a95aaaa6566559a5669a5699a5a55a956969996aaa58d4aaab353354cb532cb52cccb4b54ad52d2ccd2aab295aaaa6566559a5669a56999a5a55a956969996aaa654aaab353354cb532cb52b4ccb4b54ad52d2ccd2aaa95aaaa6566559a5669a56a599a5a55a956969996aaa94aaab353354cb532cb52cb4ccb4b54ad52d2ccd2aaa5aaaa6566559a5669a569a599a5a55a956969996aaa4aaab353354cb532cb52d2b4ccb4b54ad52d2ccd2aa9aaaa6566559a5669a5696a599a5a55a956969996aa8aaab353354cb532cb52d4ab4ccb4b54ad52d2ccd2aaaaaa6566559a5669a5695aa599a5a55a956969996aa2aaaaaaaaaaaaaaaaaaaacaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaaaaaaaaaaaaaa80000000000000000000000000000000000000000000]
    (by decide +kernel)

end Products

theorem gram_bounds {n d : ℕ} (h : 0 < n) (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = d)
    (inner : ∀ x y, ∑ z, R x z * R y z = (n:ℤ) * R x y) :
    (∀ x y, -(d:ℤ) ≤ R x y ∧ R x y ≤ d) ∧
    ∀ x y, (R x y = d ∨ R x y = -(d:ℤ)) →
      (∀ z, R x z = R y z) ∨ (∀ z, R x z = -R y z) := by
  have sq (x y : Fin n) (t : ℤ) (ht : t = 1 ∨ t = -1) :
      ∑ z, (R x z - t * R y z)^2 = 2 * (n:ℤ) * (d - t * R x y) := by
    have e (z : Fin n) : (R x z - t * R y z)^2 =
        R x z * R x z + R y z * R y z - 2*t*(R x z * R y z) := by
      rcases ht with e | e <;> rw [e] <;> ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, inner, diag]
    ring
  have hn : (0:ℤ) < 2 * (n:ℤ) := by omega
  constructor
  · intro x y
    have le (t : ℤ) (ht : t = 1 ∨ t = -1) : 0 ≤ (d:ℤ) - t * R x y := by
      apply nonneg_of_mul_nonneg_right _ hn
      rw [← sq x y t ht]
      exact sum_nonneg fun z _ => sq_nonneg _
    have a := le 1 (Or.inl rfl)
    have b := le (-1) (Or.inr rfl)
    omega
  intro x y e
  have same (t : ℤ) (ht : t = 1 ∨ t = -1) (he : (d:ℤ) = t * R x y) :
      ∀ z, R x z = t * R y z := by
    have a := sq x y t ht
    rw [← he, sub_self, mul_zero] at a
    intro z
    have b := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp a z (mem_univ z)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp b)
  rcases e with e | e
  · left
    simpa using same 1 (Or.inl rfl) (by omega)
  · right
    simpa using same (-1) (Or.inr rfl) (by omega)

/-- Parallel residual rows have the same least representative. -/
theorem representatives {n d : ℕ} (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = d)
    (parallel : ∀ x y, (R x y = d ∨ R x y = -(d:ℤ)) →
      (∀ z, R x z = R y z) ∨ (∀ z, R x z = -R y z)) :
    ∃ f : Fin n → Fin n, (∀ x, f (f x) = f x) ∧
      ∀ x y, f x = f y ↔ R x y = d ∨ R x y = -(d:ℤ) := by
  let S (x : Fin n) := univ.filter (fun y => R x y = d ∨ R x y = -(d:ℤ))
  have mem (x y : Fin n) : y ∈ S x ↔ R x y = d ∨ R x y = -(d:ℤ) := by simp [S]
  have ne (x) : (S x).Nonempty := ⟨x, (mem x x).mpr (Or.inl (diag x))⟩
  let f (x) := (S x).min' (ne x)
  have pick (x) : f x ∈ S x := min'_mem _ _
  have same (x y) (hy : y ∈ S x) : S x = S y := by
    ext z
    rw [mem, mem]
    rcases parallel x y ((mem x y).mp hy) with h | h
    · rw [h]
    · rw [h]; omega
  have eq (x y) (hy : y ∈ S x) : f x = f y := by
    unfold f
    simp only [same x y hy]
  refine ⟨f, fun x => (eq x _ (pick x)).symm, fun x y => ?_⟩
  refine ⟨fun h => ?_, fun h => eq x y ((mem x y).mpr h)⟩
  have hx := same x _ (pick x)
  rw [h, ← same y _ (pick y)] at hx
  rw [← mem, hx]
  exact (mem y y).mpr (Or.inl (diag y))

/-- At deficit four with no entries ±2, the residual rows have
disjoint supports up to sign. Take one representative of each support. -/
theorem four_disjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (R : Matrix (Fin n) (Fin n) ℤ)
    (kernel : ∀ i x, ∑ z, A i z * R x z = 0)
    (f : Fin n → Fin n) (idem : ∀ x, f (f x) = f x)
    (mem : ∀ x y, f x = f y ↔ R x y = 4 ∨ R x y = -4)
    (vals : ∀ x y, R x y = 4 ∨ R x y = -4 ∨ R x y = 0) :
    ∃ a : Fin n → ℤ, (∀ z, a z = 1 ∨ a z = -1) ∧ (∀ i, ∑ z, A i z * a z = 0) := by
  let S := univ.filter (fun y => f y = y)
  let a (z : Fin n) := R (f z) z / 4
  have val (z : Fin n) := (mem (f z) z).mp (idem z)
  have split (z : Fin n) : 4 * a z = ∑ y ∈ S, R y z := by
    rw [sum_eq_single (f z)]
    · unfold a
      have := val z
      omega
    · intro y hy hne
      have fixed := (mem_filter.mp hy).2
      have := vals y z
      have out : f y ≠ f z := by rwa [fixed]
      have h := mt (mem y z).mpr out
      omega
    · simp [S, idem]
  refine ⟨a, fun z => by unfold a; have := val z; omega, ?_⟩
  intro i
  have eq : 4 * ∑ z, A i z * a z = 0 := by
    simp only [mul_sum, mul_left_comm (4:ℤ) (A i _), split]
    rw [sum_comm]
    simp only [kernel, sum_const_zero]
  omega

/-- At deficit five the absence of an entry ±3 forces two rows
of inner product ±n to agree in sign everywhere after alignment.
That is impossible, since one of the products has magnitude five. -/
theorem five_pair {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = 5) (sym : ∀ x z, R x z = R z x)
    (inner : ∀ x y, ∑ z, R x z * R y z = (n:ℤ) * R x y)
    (mod4 : ∀ x y z (t : ℤ), t = 1 ∨ t = -1 →
        (4:ℤ) ∣ R x z + t * R y z - (R x x + t * R y x))
    (vals : ∀ x y, R x y = 5 ∨ R x y = -5 ∨ R x y = 1 ∨ R x y = -1)
    (x y : Fin n) (e : R y x = 1 ∨ R y x = -1) : False := by
  obtain ⟨t, sign, eq⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ t * R y x = 1 := by
    rcases e with e | e
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have pos (z : Fin n) : 1 ≤ R x z * (t * R y z) := by
    have d := mod4 x y z (-t) (by omega)
    rw [diag, neg_mul, neg_mul, eq] at d
    have hx := vals x z
    have hy : t * R y z = 5 ∨ t * R y z = -5 ∨ t * R y z = 1 ∨ t * R y z = -1 := by
      have := vals y z
      rcases sign with h | h <;> rw [h] <;> omega
    rcases (show 1 ≤ R x z ∧ 1 ≤ t * R y z ∨
      R x z ≤ -1 ∧ t * R y z ≤ -1 by omega) with ⟨a,b⟩ | ⟨a,b⟩ <;> nlinarith
  have lt : (∑ _z : Fin n, (1:ℤ)) < ∑ z, R x z * (t * R y z) :=
    sum_lt_sum (fun z _ => pos z) ⟨x, mem_univ _, by rw [diag, eq]; norm_num⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_left_comm (R x _) t, ← mul_sum, inner] at lt
  rw [sym x y, mul_left_comm, eq, mul_one] at lt
  exact lt_irrefl _ lt

section Completion

/- When the residual matrix has a suitably small difference or
sum of rows its entries are automatically ±2 by congruence and norm.
The only remaining case is deficit four with disjoint supports. -/
set_option maxHeartbeats 1800000 in
theorem fill_one {m n d : ℕ} (size : m + d = n) (lo : 1 ≤ d) (hi : d ≤ 5)
    (div4 : 4 ∣ n) (A : Matrix (Fin m) (Fin n) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = (n:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ a : Fin n → ℤ, (∀ z, a z = 1 ∨ a z = -1) ∧ (∀ i, ∑ z, A i z * a z = 0) := by
  let R : Matrix (Fin n) (Fin n) ℤ := (n : ℤ) • 1 - Aᵀ * A
  have sym : Rᵀ = R := by simp [R]
  have orth : A * Rᵀ = 0 := by
    rw [sym]
    unfold R
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ortho,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have sqR : R * Rᵀ = (n : ℤ) • R := by
    calc
      _ = ((n:ℤ) • 1 - Aᵀ * A) * Rᵀ := rfl
      _ = _ := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, orth,
          Matrix.mul_zero, sub_zero, sym]
  have kernel (i : Fin m) (x : Fin n) : ∑ z, A i z * R x z = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun orth i) x
  have inner (x y : Fin n) : ∑ z, R x z * R y z = (n:ℤ) * R x y := by
    simpa [Matrix.mul_apply, Matrix.smul_apply] using congrFun (congrFun sqR x) y
  have entry (x z : Fin n) :
      R x z = (if x = z then (n : ℤ) else 0) - ∑ i, A i x * A i z := by
    simp only [R, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have diag (x : Fin n) : R x x = d := by
    have unit (i : Fin m) : A i x * A i x = 1 := by
      rcases pm i x with h | h <;> simp [h]
    simp only [entry, if_true, unit, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    omega
  have dn : (4 : ℤ) ∣ n := by exact_mod_cast div4
  have mult (x z : Fin n) : (4 : ℤ) ∣ if x = z then (n:ℤ) else 0 := by
    split <;> simp [dn]
  have diff (x u v : Fin n) : (2 : ℤ) ∣ R x u - R x v := by
    rw [entry, entry]
    have h := dvd_sub (mult x u) (mult x v)
    have h' : (2:ℤ) ∣ ∑ i, (A i x * A i u - A i x * A i v) := by
      refine dvd_sum fun i _ => ?_
      rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      rcases pm i u with a | a <;> rcases pm i v with b | b <;> simp [a, b]
    rw [sum_sub_distrib] at h'
    omega

  have mod4 (x y z : Fin n) (t : ℤ) (sign : t = 1 ∨ t = -1) :
      (4:ℤ) ∣ R x z + t * R y z - (R x x + t * R y x) := by
    have sumdiv : (4:ℤ) ∣ ∑ i, (A i x + t * A i y) * (A i z - A i x) := by
      refine dvd_sum fun i _ => ?_
      rcases pm i x with a | a <;> rcases pm i y with b | b <;>
        rcases pm i z with c | c <;> rcases sign with e | e <;> norm_num [a, b, c, e]
    simp only [add_mul, mul_sub, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at sumdiv
    rw [entry, entry, entry, entry]
    have h1 := mult x z
    have h2 := mult y z
    have h3 := mult x x
    have h4 := mult y x
    rcases sign with e | e <;> rw [e] at sumdiv ⊢ <;> simp only [one_mul, neg_one_mul] at sumdiv ⊢ <;> omega

  have sy (x y : Fin n) : R x y = R y x := congrFun (congrFun sym y) x
  obtain ⟨bound, par⟩ := gram_bounds (by omega) R diag inner
  obtain ⟨f, idem, mem⟩ := representatives R diag par
  have parity (x y : Fin n) : (2:ℤ) ∣ R x y - (d:ℤ) := by
    simpa only [diag] using diff x y x
  let u₀ : Fin n := ⟨0, by omega⟩
  have find (h : 2 ≤ d) : ∃ y, -(d:ℤ) < R y u₀ ∧ R y u₀ < (d:ℤ) := by
    by_contra! h'
    have bound' : ∀ y, (d:ℤ) * d ≤ R u₀ y * R u₀ y := by
      intro y
      rw [sy]
      by_cases e : -(d:ℤ) < R y u₀
      · have := h' y e; nlinarith
      · nlinarith
    have hsum := sum_le_sum (s := univ) (fun y _ => bound' y)
    rw [inner, diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have gt : (d:ℤ) < (d:ℤ) * (d:ℤ) := by nlinarith
    exact (not_lt_of_ge hsum) (mul_lt_mul_of_pos_left gt (by omega))
  by_cases pick : ∃ (x y : Fin n) (t : ℤ), (t = 1 ∨ t = -1) ∧ R x x + t * R y x = 2
  case neg =>
    have skip (x y : Fin n) : R x y ≠ (d:ℤ) - 2 ∧ R x y ≠ 2 - (d:ℤ) :=
      ⟨fun h => pick ⟨y, x, -1, Or.inr rfl, by rw [diag]; omega⟩,
       fun h => pick ⟨y, x, 1, Or.inl rfl, by rw [diag]; omega⟩⟩
    have low : 2 ≤ d := by
      by_contra h
      exact pick ⟨u₀, u₀, 1, Or.inl rfl, by rw [diag]; omega⟩
    obtain ⟨y, lt, gt⟩ := find low
    have p := parity y u₀
    have q := skip y u₀
    rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
    · exact four_disjoint A R kernel f idem mem (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega)
    · exact (five_pair R diag sy inner mod4 (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega)
        u₀ y (by omega)).elim
  obtain ⟨x, y, t, sign, relation⟩ := pick
  let u (z : Fin n) := R x z + t * R y z
  have residue (z : Fin n) : (4:ℤ) ∣ u z - 2 := by
    have := mod4 x y z t sign
    rw [relation] at this
    exact this

  have energy : ∑ z, u z * u z = ∑ _z : Fin n, (4:ℤ) := by
    have eq (z : Fin n) : u z * u z =
        R x z * R x z + R y z * R y z + 2 * t * (R y z * R x z) := by
      unfold u
      rcases sign with e | e <;> rw [e] <;> ring
    simp only [eq, sum_add_distrib, ← mul_sum, inner, diag, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [diag] at relation
    linear_combination 2 * (n : ℤ) * relation
  have lower (z : Fin n) : 4 ≤ u z * u z := by
    have h := residue z
    rcases (show u z ≤ -2 ∨ 2 ≤ u z by omega) with hz | hz <;> nlinarith
  have signs (z : Fin n) : u z = 2 ∨ u z = -2 := by
    have eq := (sum_eq_sum_iff_of_le (fun z _ => lower z)).mp energy.symm z (mem_univ z)
    have : (u z - 2) * (u z + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  refine ⟨fun z => u z / 2, fun z => by change u z / 2 = 1 ∨ u z / 2 = -1; have := signs z; omega, ?_⟩
  intro i
  have van : ∑ z, A i z * u z = 0 := by
    simp only [u, mul_add, mul_left_comm (A i _) t, sum_add_distrib, ← mul_sum, kernel,
      mul_zero, add_zero]
  have dbl : 2 * ∑ z, A i z * (u z / 2) = 0 := by
    rw [mul_sum, ← van]
    apply sum_congr rfl
    intro z _
    rw [mul_left_comm, show 2 * (u z / 2) = u z by have := signs z; omega]
  change ∑ z, A i z * (u z / 2) = 0
  omega

/-- Augment any eligible partial matrix while preserving its rows. -/
theorem keep_rows {n : ℕ} (div4 : 4 ∣ n) (d : ℕ) (hi : d ≤ 5)
    {m : ℕ}
    (size : m + d = n) (A : Matrix (Fin m) (Fin n) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = (n:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ (H : Matrix (Fin n) (Fin n) ℤ) (σ : Fin m ↪ Fin n),
      (∀ i z, H (σ i) z = A i z) ∧ (∀ i z, H i z = 1 ∨ H i z = -1) ∧
        H * Hᵀ = (n:ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  induction d generalizing m with
  | zero =>
    simp only [Nat.add_zero] at size
    subst m
    exact ⟨A, Function.Embedding.refl _, fun _ _ => rfl, pm, ortho⟩
  | succ d ih =>
    obtain ⟨a, signs, dot⟩ := fill_one size (Nat.succ_pos d) hi div4 A pm ortho
    let T : Matrix (Fin (m + 1)) (Fin n) ℤ :=
      Fin.cons (α := fun _ => Fin n → ℤ) a (fun i => A i)
    have top (z : Fin n) : T 0 z = a z := rfl
    have below (i : Fin m) (z : Fin n) : T i.succ z = A i z := by simp [T]
    suffices h : (∀ i j, T i j = 1 ∨ T i j = -1) ∧
        T * Tᵀ = (n:ℤ) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) by
      obtain ⟨H, σ, incl, signsH, gramH⟩ :=
        ih (by omega) (m := m + 1) (by omega) T h.1 h.2
      let emb : Fin m ↪ Fin n :=
        ⟨fun i => σ i.succ, fun _ _ eq => Fin.succ_inj.mp (σ.injective eq)⟩
      exact ⟨H, emb, fun i z => (incl i.succ z).trans (below i z), signsH, gramH⟩
    constructor
    · intro i j
      cases i using Fin.cases with
      | zero => exact signs j
      | succ i => rw [below]; exact pm i j
    · ext i j
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply]
      cases i using Fin.cases <;> cases j using Fin.cases
      · have unit (z : Fin n) : a z * a z = 1 := by
          rcases signs z with h | h <;> simp [h]
        simp [top, unit]
      · rename_i j
        simp only [top, below, Ne.symm (Fin.succ_ne_zero j), if_false, smul_zero]
        simpa only [mul_comm] using dot j
      · simp [below, top, dot]
      · rename_i i j
        simpa only [below, Fin.succ_inj, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun ortho i) j

end Completion

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ k lo _ h4 h2 twin tower special spence _ hm h3 prod
  have hk : 0 < k := by omega
  apply puncture hk
  by_cases small : k < 579
  · have cases : k = 507 ∨ k = 519 ∨ k = 531 ∨ k = 543 ∨ k = 555 ∨ k = 567 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (prod ⟨3,169,rfl,Or.inl (by decide +kernel),by decide +kernel⟩).elim
    · exact order2076
    · exact (prod ⟨3,177,rfl,Or.inl (by decide +kernel),by decide +kernel⟩).elim
    · exact (prod ⟨3,181,rfl,Or.inl (by decide +kernel),by decide +kernel⟩).elim
    · exact (prod ⟨15,37,rfl,Or.inl (by decide +kernel),by decide +kernel⟩).elim
    · exact (prod ⟨9,63,rfl,Or.inl (by decide +kernel),by decide +kernel⟩).elim
  obtain ⟨w, hw⟩ := h3
  have result : (∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0) ∨
    ∃ A : Matrix (Fin (4*k - 5)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1 := by
    by_cases hp : w.Prime
    · exact h₁ k (by omega) h4 h2 twin tower special spence hm w hw hp prod
    · exact h₂ k (by omega) h4 h2 twin tower special spence hm w hw hp prod
  rcases result with quad | ⟨A, pm, gram⟩
  · rw [hw]
    exact triple quad
  obtain ⟨H, _, _, signs, orth⟩ :=
    keep_rows (dvd_mul_right 4 k) 5 le_rfl (by omega) A pm gram
  exact real_of_sign_gram (Fintype.card_fin _) H signs (by rw [Fintype.card_fin]; exact orth)

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
