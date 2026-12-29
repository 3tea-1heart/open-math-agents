import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @oskarssarns

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Matrix Finset
open scoped Matrix
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1

/- The signed array identity is the Goethals-Seidel calculation with
a symmetric pairing in place of scalar multiplication. This gives
a product for arbitrary Williamson-type quadruples. It works even
when the two orders share a factor.

The T table gains five periodic examples and the singleton. The W
table gains seven examples with at most one asymmetric sequence,
two bordered examples, the order-109 quadruple and the singleton.
The finite cross product has 96 x 112 pairs, giving 7203 distinct
orders. Golay multiplication supplies additional unbounded lengths.

Three noncyclic quadruples are encoded column by column, low bit
first, with one denoting a minus sign. At order 109 take the four
distinct blocks up to sign in the first block row of the published
order-3052 array and normalize their upper left entries to +1.
At orders 47 and 83 use the borders in the data file. We verify
the actual Gram identities, including amicability.

The sieve goes through k = 954. For larger indices outside this
family only six missing rows have to be completed. Separate the
multiples of five from the indices coprime to both three and five. -/
-- Source: https://math74.com/Hadamard/Data/T-matrices.txt
-- Source: https://math74.com/Hadamard/Data/Williamson-type.txt
-- Source: https://math74.com/Hadamard/03/Hadamard_3052.png
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400337 (packed Gram test)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370567 (Golay product and completion)
-- Source: https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Diskrete_Mathematik/Publications-schmidt/sequences.pdf (Theorem 5.1.1 and §5.2)
-- Source: https://thesis.caltech.edu/2899/ (Verheiden, stronger general completion theorem)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H3.lean#L3540-L3618 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370508
-- Source: https://math74.com/Hadamard/Data/T-sequences.txt
-- Source: https://math74.com/Hadamard/Data/Williamson.txt
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355355
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370444
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/reductions/oeis-a007299.R1.H1.R1.lean#L506-L734 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/431e26878ca7fa39480d0c0a6bf6598f99a9e80a/proofs/Hadamard.HadamardConjecture.variants.first_cases.lean (via LTS Wiki)
-- Credit: @koolkao for the integer constructions, correlation checks and sequence data.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354985
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355085

def H1 : Prop :=
  ∀ k : ℕ, 955 ≤ k → ¬ k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) →
    k % 4 = 3 → ¬ 3 ∣ k → 5 ∣ k →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ (({1,103,151,163,463,631} : Finset ℕ) ∪
      ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,
        35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,
        67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,99,
        101,105,107,111,113,115,117,119,123,125,129,131,133,135,137,141,
        143,145,147,153,155,159,161,165,169,171,175,177,183,185,189,195,
        209,257,401,513,641,1281,1353,1601,2049,2081} : Finset ℕ)) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1) ∧
      w ∈ (({1,35,47,59,65,67,83,93,109,127,153} : Finset ℕ) ∪
      ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,
        37,39,41,43,45,49,51,55,57,61,63,69,75,79,85,87,
        91,97,99,115,117,121,129,135,139,141,145,147,157,159,169,175,
        177,181,187,195,199,205,225,229,231,255,261,265,285,289,297,301,
        307,309,313,327,331,337,339,355,365,367,379,381,405,415,441,469,
        481,499,505,531,549,559,591,615,619,645,649,651,661,717,727,741,
        745,801,805,807,811} : Finset ℕ))) →
    ∃ A : Matrix (Fin (4*k - 6)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1

def H2 : Prop :=
  ∀ k : ℕ, 955 ≤ k → ¬ k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) →
    k % 4 = 3 → ¬ 3 ∣ k → ¬ 5 ∣ k →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ (({1,103,151,163,463,631} : Finset ℕ) ∪
      ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,
        35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,
        67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,99,
        101,105,107,111,113,115,117,119,123,125,129,131,133,135,137,141,
        143,145,147,153,155,159,161,165,169,171,175,177,183,185,189,195,
        209,257,401,513,641,1281,1353,1601,2049,2081} : Finset ℕ)) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1) ∧
      w ∈ (({1,35,47,59,65,67,83,93,109,127,153} : Finset ℕ) ∪
      ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,
        37,39,41,43,45,49,51,55,57,61,63,69,75,79,85,87,
        91,97,99,115,117,121,129,135,139,141,145,147,157,159,169,175,
        177,181,187,195,199,205,225,229,231,255,261,265,285,289,297,301,
        307,309,313,327,331,337,339,355,365,367,379,381,405,415,441,469,
        481,499,505,531,549,559,591,615,619,645,649,651,661,717,727,741,
        745,801,805,807,811} : Finset ℕ))) →
    ∃ A : Matrix (Fin (4*k - 6)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1

section Arrays

/- From a T sequence over any finite abelian group, construct a
signed array with four labels. Its Gram identity holds for any
symmetric pairing C of labels, including inner products between
different rows of noncyclic matrices. -/
set_option maxHeartbeats 6200000 in
theorem labelled_array {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G → Fin 4) (v : G → ℤ) (sv : ∀ x, v x = 1 ∨ v x = -1)
    (cancel : ∀ s : G, s ≠ 0 →
      (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0) :
    ∃ D : (Fin 4 × G) → (Fin 4 × G) → ℤ × Fin 4,
      (∀ r z, (D r z).1 = 1 ∨ (D r z).1 = -1) ∧
      ∀ (C : Fin 4 → Fin 4 → ℤ), (∀ i j, C i j = C j i) →
        ∀ r s, (∑ z, (D r z).1 * (D s z).1 * C (D r z).2 (D s z).2) =
          if r = s then (Fintype.card G:ℤ) * ∑ i, C i i else 0 := by
  let L : Fin 4 → Fin 4 → ℤ × Fin 4 :=
    ![![(1,0),(-1,1),(-1,2),(-1,3)], ![(1,1),(1,0),(-1,3),(1,2)],
      ![(1,2),(1,3),(1,0),(-1,1)], ![(1,3),(-1,2),(1,1),(1,0)]]
  let F (i : Fin 4) (x : G) : ℤ × Fin 4 := (v x * (L i (a x)).1, (L i (a x)).2)
  let neg (p : ℤ × Fin 4) : ℤ × Fin 4 := (-p.1, p.2)
  let gsV (a b c d : G → ℤ × Fin 4) : Fin 4 → Fin 4 → G → G → ℤ × Fin 4 :=
    ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
      ![fun x z => neg (b (-z + -x)), fun x z => a (z + -x), fun x z => neg (d (z + x)), fun x z => c (z + x)],
      ![fun x z => neg (c (-z + -x)), fun x z => d (z + x), fun x z => a (z + -x), fun x z => neg (b (z + x))],
      ![fun x z => neg (d (-z + -x)), fun x z => neg (c (z + x)), fun x z => b (z + x), fun x z => a (z + -x)]]

  let D (r z : Fin 4 × G) := gsV (F 0) (F 1) (F 2) (F 3) r.1 z.1 r.2 z.2
  refine ⟨D, ?_, ?_⟩
  · have pm (i x) : (F i x).1 = 1 ∨ (F i x).1 = -1 := by
      have sign : ∀ i j, (L i j).1 = 1 ∨ (L i j).1 = -1 := by decide +kernel
      rcases sv x with h | h <;> rcases sign i (a x) with g | g <;> simp [F, h, g]
    have npm (i x) : -(F i x).1 = 1 ∨ -(F i x).1 = -1 := by
      rcases pm i x with e | e <;> simp [e]
    rintro ⟨i,x⟩ ⟨k,z⟩
    fin_cases i <;> fin_cases k <;> simp only [D, gsV, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, neg] <;> first | apply pm | apply npm
  intro C sym
  let dot (p q : ℤ × Fin 4) := p.1 * q.1 * C p.2 q.2
  have swap (p q) : dot p q = dot q p := by unfold dot; rw [sym, mul_comm p.1]
  have neg₁ (p q) : dot (neg p) q = -dot p q := by simp [dot, neg]
  have neg₂ (p q) : dot p (neg q) = -dot p q := by simp [dot, neg]
  let corr (f g : G → ℤ × Fin 4) (s : G) : ℤ := ∑ w, dot (f w) (g (w + s))

  let conv (f g : G → ℤ × Fin 4) (t : G) : ℤ := ∑ w, dot (f w) (g (t - w))

  have sum_shift_shift (f g : G → ℤ × Fin 4) (u v : G) : ∑ z, dot (f (z + u)) (g (z + v)) = corr f g (v - u) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]; congr 2; abel

  have sum_rev_rev (f g : G → ℤ × Fin 4) (u v : G) : ∑ z, dot (f (-z + u)) (g (-z + v)) = corr f g (v - u) := by
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

  have sum_shift_rev (f g : G → ℤ × Fin 4) (u v : G) : ∑ z, dot (f (z + u)) (g (-z + v)) = conv f g (u + v) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]; congr 2; abel

  have sum_rev_shift (f g : G → ℤ × Fin 4) (u v : G) : ∑ z, dot (f (-z + u)) (g (z + v)) = conv f g (u + v) := by
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

  have corr_swap (f g : G → ℤ × Fin 4) (s : G) : corr g f s = corr f g (-s) := by
    unfold corr
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun w => ?_)
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; exact swap _ _

  have conv_swap (f g : G → ℤ × Fin 4) (t : G) : conv g f t = conv f g t := by
    unfold conv
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight t)) _ _ (fun w => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    rw [show t - (-w + t) = w by abel, show -w + t = t - w by abel]; exact swap _ _

  have autocorr_neg (f : G → ℤ × Fin 4) (s : G) : corr f f (-s) = corr f f s := by
    rw [← corr_swap]

  have gsV_prod (a b c d : G → ℤ × Fin 4) (i j : Fin 4) (x y : G) :
      ∑ k, ∑ z, dot (gsV a b c d i k x z) (gsV a b c d j k y z) =
        if i = j then corr a a (-1 • y + x) + corr b b (-1 • y + x) + corr c c (-1 • y + x) +
          corr d d (-1 • y + x) else 0 := by
    have key : ∀ f : G → ℤ × Fin 4, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
      rw [← autocorr_neg]; congr 1; abel
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [gsV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg₁, neg₂,
        Finset.sum_neg_distrib, neg_neg, sum_shift_shift, sum_rev_rev, sum_shift_rev, sum_rev_shift] <;>
      (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
        corr_swap d c, conv_swap b a, conv_swap c a, conv_swap d a, conv_swap c b, conv_swap d b,
        conv_swap d c]) <;> abel_nf <;> (try simp only [key]) <;>
      (try simp only [↓reduceIte]) <;> abel

  have local_id (i j : Fin 4) :
      ∑ k, dot (L k i) (L k j) = if i = j then ∑ k, C k k else 0 := by
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [dot, L, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, neg_mul, mul_neg, neg_neg, one_mul, mul_one] <;>
      (try simp only [sym 0 1, sym 0 2, sym 0 3, sym 1 2, sym 1 3, sym 2 3]) <;> ring
  have tot (s : G) : (∑ i, corr (F i) (F i) s) =
      if s = 0 then (Fintype.card G:ℤ) * ∑ i, C i i else 0 := by
    have step (x : G) :
        (∑ i, dot (F i x) (F i (x+s))) =
        (if a x = a (x+s) then v x * v (x+s) else 0) * ∑ i, C i i := by
      have part (i) : dot (F i x) (F i (x+s)) =
          v x * v (x+s) * dot (L i (a x)) (L i (a (x+s))) := by
        dsimp [dot, F]
        ring
      simp only [part, ← mul_sum, local_id]
      split <;> simp
    unfold corr
    rw [sum_comm]
    simp only [step, ← sum_mul]
    by_cases h : s = 0
    · have unit (x) : v x * v x = 1 := by rcases sv x with e | e <;> simp [e]
      simp [h, unit]
    · simp [h, cancel s h]
  rintro ⟨i,x⟩ ⟨j,y⟩
  rw [Fintype.sum_prod_type]
  change (∑ k, ∑ z, dot (gsV (F 0) (F 1) (F 2) (F 3) i k x z)
    (gsV (F 0) (F 1) (F 2) (F 3) j k y z)) = _
  rw [gsV_prod]
  simp only [Fin.sum_univ_four] at tot
  rw [tot]
  have iff : -1 • y + x = 0 ↔ x = y := by rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero]
  simp only [iff]
  by_cases h : i = j <;> simp [h, Fin.sum_univ_four]

theorem product {t w : ℕ} [NeZero t]
    (ht : ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0)
    (quad : ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (t*w)) M := by
  obtain ⟨a,v,sv,cancel⟩ := ht
  obtain ⟨D,pm,prod⟩ := labelled_array a v sv cancel
  obtain ⟨W,sign,cross,total⟩ := quad
  let A : Matrix ((Fin 4 × Fin t) × Fin w) ((Fin 4 × Fin t) × Fin w) ℤ :=
    fun p q => (D p.1 q.1).1 * W (D p.1 q.1).2 p.2 q.2
  refine real_of_sign_gram (by simp [mul_assoc]) A ?_ ?_
  · rintro ⟨r,x⟩ ⟨s,y⟩
    dsimp [A]
    rcases pm r s with h | h <;> rcases sign (D r s).2 x y with g | g <;> simp [h,g]
  ext ⟨r,x⟩ ⟨s,y⟩
  let C (i j) := ∑ z, W i x z * W j y z
  have block (u) : (∑ z, A (r,x) (u,z) * A (s,y) (u,z)) =
      (D r u).1 * (D s u).1 * C (D r u).2 (D s u).2 := by
    unfold C
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    dsimp [A]
    ring
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, block]
  have tot : (∑ i, C i i) = if x = y then 4*(w:ℤ) else 0 := total x y
  rw [prod C (fun i j => cross i j x y) r s, tot]
  by_cases h : r = s <;> by_cases e : x = y <;>
    simp [h, e, Matrix.smul_apply]
  ring

/- The low eight bits of a byte select the nonzero digits. For the
two radices we can verify this elementary identity exhaustively. -/
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem spread_byte (r : ℕ) (hr : r = 2048 ∨ r = 2048^47 ∨ r = 2048^83 ∨ r = 2048^109)
    (a : Fin 256) :
    ((a.val * (((r/2)^8 - 1)/(r/2-1))) &&& ((r^8 - 1)/(r-1))) =
      ∑ i : Fin 8, (if a.val.testBit i.val then 1 else 0) * r^i.val := by
  revert a
  rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

/- Group up to 109 entries into 14 bytes, padding with zero bits. -/
set_option maxHeartbeats 1800000 in
theorem expand_bits {w : ℕ} (size : w ≤ 112) (r : ℕ)
    (hr : r = 2048 ∨ r = 2048^47 ∨ r = 2048^83 ∨ r = 2048^109) (u : ℕ)
    (hu : u < 2 ^ w) :
    let mask := (r^8 - 1)/(r-1)
    let spread := ((r/2)^8 - 1)/(r/2-1)
    let chunk (k : Fin 14) := ((u >>> (8*k.val)) % 256 * spread) &&& mask
    (∑ k, chunk k * r^(8*k.val)) =
    ∑ i : Fin w, (if u.testBit i.val then 1 else 0) * r^i.val := by
  let d (i : ℕ) := (if u.testBit i then 1 else 0) * r^i
  let a (k : Fin 14) : Fin 256 := ⟨(u >>> (8*k.val)) % 256, Nat.mod_lt _ (by decide)⟩
  have bit (k : Fin 14) (i : Fin 8) :
      (a k).val.testBit i.val = u.testBit (i.val + 8*k.val) := by
    change ((u >>> (8*k.val)) % 2^8).testBit i.val = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and,
      Nat.testBit_shiftRight, Nat.add_comm]
  have pad : (∑ i : Fin (14*8), d i.val) = ∑ i : Fin w, d i.val := by
    rw [Fin.sum_univ_eq_sum_range d, Fin.sum_univ_eq_sum_range d]
    symm
    refine sum_subset (range_mono size) ?_
    intro x _ h
    have le : w ≤ x := by simpa using h
    have hx := Nat.testBit_lt_two_pow (i := x) (x := u)
      (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) le))
    simp [d, hx]
  change _ = ∑ i : Fin w, d i.val
  rw [← pad, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  have step := congrArg (fun z : ℕ => z * r^(8*k.val)) (spread_byte r hr (a k))
  simp only [sum_mul, bit, mul_assoc, ← pow_add] at step
  exact step

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem column_value {w : ℕ} (hw : w = 47 ∨ w = 83 ∨ w = 109) (r : ℕ) (hr : r = 2048 ∨ r = 2048^w) (b : ℕ) (z : Fin w) :
    let u := (b >>> (w * z.val)) % 2^w
    let mask := (r^8 - 1)/(r-1)
    let spread := ((r/2)^8 - 1)/(r/2-1)
    let chunk (k : Fin 14) := ((u >>> (8*k.val)) % 256 * spread) &&& mask
    (↑((r^w - 1)/(r-1) : ℕ) : ℤ) - 2 * (↑(∑ k, chunk k * r^(8*k.val)) : ℤ) =
      ∑ x : Fin w, (if b.testBit (w*z.val + x.val) then (-1:ℤ) else 1) * (r:ℤ)^x.val := by
  let u := (b >>> (w*z.val)) % 2^w
  have hr' : r = 2048 ∨ r = 2048^47 ∨ r = 2048^83 ∨ r = 2048^109 := by
    rcases hr with h | h
    · exact Or.inl h
    · rcases hw with rfl | rfl | rfl <;> simp [h]
  have h := expand_bits (w := w) (by omega) r hr' u (Nat.mod_lt _ (by positivity))
  have geo : (r^w - 1)/(r-1) = ∑ x : Fin w, r^x.val := by
    rcases hw with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> decide +kernel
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
theorem compressed {w : ℕ} [NeZero w] (hw : w = 47 ∨ w = 83 ∨ w = 109)
    (b : Fin 4 → ℕ)
    (test :
      let f (i : Fin 4) (z : Fin w) := ((b i) >>> (w * z.val)) % 2^w
      let val (r : ℕ) (u : ℕ) : ℤ :=
        let mask := (r^8 - 1)/(r-1)
        let spread := ((r/2)^8 - 1)/(r/2-1)
        let chunk (k : Fin 14) := ((u >>> (8*k.val)) % 256 * spread) &&& mask
        ((r^w - 1)/(r-1) : ℕ) - 2 * (↑(∑ k, chunk k * r^(8*k.val)) : ℤ)
      let p (i : Fin 4) (z : Fin w) := val 2048 (f i z)
      let q (i : Fin 4) (z : Fin w) := val (2048^w) (f i z)
      let c (i j : Fin 4) := ∑ z, p i z * q j z
      (∑ i, c i i) = 4 * (w:ℤ) * (↑(((2048^(w+1))^w - 1)/(2048^(w+1)-1):ℕ):ℤ) ∧
      ∀ i j, i < j → c i j = c j i) :
    ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0 := by
  apply double_gram (by omega) b
  have diag : 4 * (w:ℤ) * (↑(((2048^(w+1))^w - 1)/(2048^(w+1)-1):ℕ):ℤ) =
      (∑ x : Fin w, 4 * (w:ℤ) * (2048:ℤ)^(x.val+w*x.val)) := by
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  dsimp only at test ⊢
  have low := column_value hw 2048 (Or.inl rfl)
  have high := column_value hw (2048^w) (Or.inr rfl)
  dsimp only at low high
  simp only [low, high, diag, Nat.cast_pow, Nat.cast_ofNat] at test
  exact test


set_option maxHeartbeats 13000000 in
set_option maxRecDepth 8192 in
theorem blocks47 :
    ∃ W : Fin 4 → Fin 47 → Fin 47 → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (47 : ℤ) else 0 :=
  compressed (w := 47) (by decide)
    ![0xc68bb6e8b1871a2edba2c60c68bb6e8b1831a2edba2c60e68bb6e8b1835a2edba2c60ce8bb6e8b1831a2edba2c60c68bb6e8b1831e2edba2c60c68bb6e8b1831b2edba2c60c6abb6e8b1831a6edba2c60c68bb6e8b1831a3edba2c60c68bb6e8b1831a2edba2c60c68bb6e8b1831a2fdba2c60c68bb6e8b1831a2edba2c60c68bbee8b1831a2edba2c60c68bb6e8b1831a2edfa2c60c68bb6e8b1831a2edba2c60c68bb6e8b1831a2edbe2c60c68bb6e8b1831a2edbb2c60c68bb6eab1831a2edba6c60c68bb6e8b1831a2edba3c60c68bb6e8b1831a2edba2c60c68bb6e8b9831a2edba2d60c68bb6e8b3831a2edba2c60c68bb6e8b1831a2edba2c70c68bb6e8b1a31a2edba2c64c68bb6e8b18fffffffffffe,
      0xf05a6ab2d07af05a6ab2d076f05a6ab2d06ef05a6ab2d05ef05a6ab2d01ef05a6ab2d01ef05a6ab2d01ef05a6ab2d01ef05a6ab2d01ef05a6ab2d41ef05a6ab2c41ef05a6ab2d41ef05a6ab2b41ef05a6ab2341ef05a6ab2b41ef05a6ab0b41ef05a6ab0b41ef05a6ab4b41ef05a6aacb41ef05a6a8cb41ef05a6aacb41ef05a6a2cb41ef05a6aacb41ef05a68acb41ef05a6aacb41ef05a62acb41ef05a6aacb41ef05a5aacb41ef05a1aacb41ef05a1aacb41ef05a9aacb41ef0589aacb41ef05a9aacb41ef0569aacb41ef0469aacb41ef0569aacb41ef0169aacb41ef0169aacb41ef0169aacb41ef0169aacb41ef0169aacb41ef4169aacb41eec169aacb41edc169aacb41ebc169aacb41e000000000000,
      0x1bb95254eec01bb95254eec01bb95254eec01bb95254eed01bb95254eeb01bb95254ee301bb95254eeb01bb95254edb01bb95254ebb01bb95254e3b01bb95254ebb01bb95254dbb01bb95254bbb01bb952543bb01bb952543bb01bb952553bb01bb952513bb01bb952553bb01bb952453bb01bb952553bb01bb952153bb01bb952153bb01bb952953bb01bb950953bb01bb950953bb01bb954953bb01bb944953bb01bb954953bb01bb914953bb01bb954953bb01bb854953bb01bb854953bb01bba54953bb01bb654953bb01bae54953bb01b8e54953bb01bae54953bb01b6e54953bb01aee54953bb018ee54953bb01aee54953bb016ee54953bb006ee54953bb006ee54953bb006ee54953bb0000000000000,
      0xf6390704e37af6390704e376f6390704e36ef6390704e35ef6390704e31ef6390704e35ef6390704e2def6390704e0def6390704e0def6390704e0def6390704e8def6390704d8def6390704b8def639070438def639070438def639070538def639070138def639070138def639070138def639070138def639070138def639074138def63906c138def63905c138def63901c138def63901c138def63901c138def63901c138def63901c138def63941c138def63841c138def63841c138def63a41c138def63641c138def62e41c138def60e41c138def60e41c138def60e41c138def68e41c138def58e41c138def18e41c138def58e41c138deed8e41c138dedd8e41c138debd8e41c138de000000000000]
    (by decide +kernel)

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 8192 in
theorem blocks83 :
    ∃ W : Fin 4 → Fin 83 → Fin 83 → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (83 : ℤ) else 0 :=
  compressed (w := 83) (by decide)
    ![0x1fbb575244f0225456dd83eed5d4913c089515b7617bb575244f0225456dd86eed5d4913c089515b761dbb575244f0225456dd87aed5d4913c089515b761f3b575244f0225456dd87eed5d4913c089515b761f9b575244f0225456dd87ead5d4913c089515b761fb3575244f0225456dd87eed5d4913c089515b761fb9575244f0225456dd87ee95d4913c089515b761fbb575244f0225456dd87eec5d4913c089515b761fbb575244f0225456dd87eed1d4913c089515b761fbb575244f0225456dd87eed4d4913c089515b761fbb555244f0225456dd87eed594913c089515b761fbb575244f0225456dd87eed5c4913c089515b761fbb575244f0225456dd87eed5d0913c089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb575044f0225456dd87eed5d4913c089515b761fbb575244f0225456dd87eed5d4813c089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb575244f0225456dd87eed5d4903c089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb57524470225456dd87eed5d4912c089515b761fbb575244d0225456dd87eed5d49138089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb575244f0025456dd87eed5d4913c089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb575244f0205456dd87eed5d4913c089515b761fbb575244f0225456dd87eed5d4913c088515b761fbb575244f0225456dd87eed5d4913c089115b761fbb575244f0225456dd87eed5d4913c089415b761fbb575244f0225456dd87eed5d4913c089515b761fbb575244f0225456dd87eed5d4913c089505b761fbb575244f0225456dd87eed5d4913c089511b761fbb575244f0225456dd87eed5d4913c089514b761fbb575244f0225454dd87eed5d4913c089515b761fbb575244f02254565d87eed5d4913c089515a761fbb575244f0225456dd87eed5d4913c089515b361fbb575244f0225456d587eed5d4913c089515b661fbb575244f0225456dd87eed5d4913c089515b721fbb575244f0225456dd07eed5d4913c089515b761fbb575244f0225456dd87eed5d4913c089515b761fbb575244f0225456dd8000000000000000000000,
      0xe72c17cb180c69f41a73ee72c17cb180c69f41a73ee72c17cb180c69f41a73ee72c17cb180c69f41a72ee72c17cb180c69f41a74ee72c17cb180c69f41a7cee72c17cb180c69f41a7cee72c17cb180c69f41a7cee72c17cb180c69f41a5cee72c17cb180c69f41a9cee72c17cb180c69f41b9cee72c17cb180c69f41a9cee72c17cb180c69f41e9cee72c17cb180c69f41e9cee72c17cb180c69f4169cee72c17cb180c69f4269cee72c17cb180c69f4469cee72c17cb180c69f4869cee72c17cb180c69f5069cee72c17cb180c69f7069cee72c17cb180c69f5069cee72c17cb180c69fd069cee72c17cb180c69fd069cee72c17cb180c69fd069cee72c17cb180c69fd069cee72c17cb180c69fd069cee72c17cb180c697d069cee72c17cb180c6a7d069cee72c17cb180c6e7d069cee72c17cb180c6a7d069cee72c17cb180c7a7d069cee72c17cb180c7a7d069cee72c17cb180c5a7d069cee72c17cb180c9a7d069cee72c17cb180d1a7d069cee72c17cb180f1a7d069cee72c17cb180f1a7d069cee72c17cb180b1a7d069cee72c17cb18131a7d069cee72c17cb18231a7d069cee72c17cb18431a7d069cee72c17cb18831a7d069cee72c17cb19031a7d069cee72c17cb1a031a7d069cee72c17cb1e031a7d069cee72c17cb1e031a7d069cee72c17cb16031a7d069cee72c17cb26031a7d069cee72c17cb46031a7d069cee72c17cbc6031a7d069cee72c17cbc6031a7d069cee72c17cac6031a7d069cee72c17cec6031a7d069cee72c17cac6031a7d069cee72c17d2c6031a7d069cee72c17f2c6031a7d069cee72c17f2c6031a7d069cee72c17f2c6031a7d069cee72c17f2c6031a7d069cee72c17f2c6031a7d069cee72c15f2c6031a7d069cee72c1df2c6031a7d069cee72c15f2c6031a7d069cee72c25f2c6031a7d069cee72c45f2c6031a7d069cee72c85f2c6031a7d069cee72d05f2c6031a7d069cee72f05f2c6031a7d069cee72f05f2c6031a7d069cee72b05f2c6031a7d069cee73b05f2c6031a7d069cee72b05f2c6031a7d069cee74b05f2c6031a7d069cee7cb05f2c6031a7d069cee7cb05f2c6031a7d069cee7cb05f2c6031a7d069cee5cb05f2c6031a7d069cee9cb05f2c6031a7d069cef9cb05f2c6031a7d069cef9cb05f2c6031a7d069cef9cb05f2c6031a7d069ceffffffffffffffffffffe,
      0x4d86bd61b2a6c35eb0d904d86bd61b2a6c35eb0d944d86bd61b2a6c35eb0d844d86bd61b2a6c35eb0d844d86bd61b2a6c35eb0da44d86bd61b2a6c35eb0d644d86bd61b2a6c35eb0c644d86bd61b2a6c35eb0d644d86bd61b2a6c35eb0b644d86bd61b2a6c35eb03644d86bd61b2a6c35eb03644d86bd61b2a6c35eb03644d86bd61b2a6c35eb03644d86bd61b2a6c35eb43644d86bd61b2a6c35eac3644d86bd61b2a6c35e8c3644d86bd61b2a6c35eac3644d86bd61b2a6c35e2c3644d86bd61b2a6c35eac3644d86bd61b2a6c35dac3644d86bd61b2a6c35bac3644d86bd61b2a6c357ac3644d86bd61b2a6c347ac3644d86bd61b2a6c357ac3644d86bd61b2a6c317ac3644d86bd61b2a6c357ac3644d86bd61b2a6c2d7ac3644d86bd61b2a6c0d7ac3644d86bd61b2a6c0d7ac3644d86bd61b2a6c0d7ac3644d86bd61b2a6c0d7ac3644d86bd61b2a6d0d7ac3644d86bd61b2a6b0d7ac3644d86bd61b2a630d7ac3644d86bd61b2a6b0d7ac3644d86bd61b2a5b0d7ac3644d86bd61b2a1b0d7ac3644d86bd61b2a1b0d7ac3644d86bd61b2a9b0d7ac3644d86bd61b289b0d7ac3644d86bd61b2a9b0d7ac3644d86bd61b229b0d7ac3644d86bd61b2a9b0d7ac3644d86bd61b0a9b0d7ac3644d86bd61b0a9b0d7ac3644d86bd61b4a9b0d7ac3644d86bd61aca9b0d7ac3644d86bd618ca9b0d7ac3644d86bd61aca9b0d7ac3644d86bd616ca9b0d7ac3644d86bd606ca9b0d7ac3644d86bd606ca9b0d7ac3644d86bd606ca9b0d7ac3644d86bd606ca9b0d7ac3644d86bd686ca9b0d7ac3644d86bd586ca9b0d7ac3644d86bd186ca9b0d7ac3644d86bd586ca9b0d7ac3644d86bc586ca9b0d7ac3644d86bd586ca9b0d7ac3644d86bb586ca9b0d7ac3644d86b7586ca9b0d7ac3644d86af586ca9b0d7ac3644d868f586ca9b0d7ac3644d86af586ca9b0d7ac3644d862f586ca9b0d7ac3644d86af586ca9b0d7ac3644d85af586ca9b0d7ac3644d81af586ca9b0d7ac3644d81af586ca9b0d7ac3644d81af586ca9b0d7ac3644d81af586ca9b0d7ac3644da1af586ca9b0d7ac3644d61af586ca9b0d7ac3644c61af586ca9b0d7ac3644d61af586ca9b0d7ac3644b61af586ca9b0d7ac3644361af586ca9b0d7ac3644361af586ca9b0d7ac3645361af586ca9b0d7ac3641361af586ca9b0d7ac364000000000000000000000,
      0x9447e7e229ca23f3f114a9447e7e229ca23f3f11429447e7e229ca23f3f11429447e7e229ca23f3f11529447e7e229ca23f3f11129447e7e229ca23f3f11529447e7e229ca23f3f10529447e7e229ca23f3f10529447e7e229ca23f3f10529447e7e229ca23f3f14529447e7e229ca23f3f04529447e7e229ca23f3f04529447e7e229ca23f3f04529447e7e229ca23f3f44529447e7e229ca23f3ec4529447e7e229ca23f3dc4529447e7e229ca23f3bc4529447e7e229ca23f37c4529447e7e229ca23f2fc4529447e7e229ca23f0fc4529447e7e229ca23f0fc4529447e7e229ca23f4fc4529447e7e229ca23ecfc4529447e7e229ca23dcfc4529447e7e229ca23bcfc4529447e7e229ca237cfc4529447e7e229ca22fcfc4529447e7e229ca20fcfc4529447e7e229ca20fcfc4529447e7e229ca20fcfc4529447e7e229ca28fcfc4529447e7e229ca08fcfc4529447e7e229ca08fcfc4529447e7e229ca08fcfc4529447e7e229ca88fcfc4529447e7e229c888fcfc4529447e7e229ca88fcfc4529447e7e229c288fcfc4529447e7e229c288fcfc4529447e7e229d288fcfc4529447e7e229b288fcfc4529447e7e2297288fcfc4529447e7e2287288fcfc4529447e7e2287288fcfc4529447e7e22a7288fcfc4529447e7e2227288fcfc4529447e7e22a7288fcfc4529447e7e20a7288fcfc4529447e7e20a7288fcfc4529447e7e20a7288fcfc4529447e7e28a7288fcfc4529447e7e08a7288fcfc4529447e7e08a7288fcfc4529447e7e08a7288fcfc4529447e7e88a7288fcfc4529447e7d88a7288fcfc4529447e7b88a7288fcfc4529447e7788a7288fcfc4529447e6f88a7288fcfc4529447e5f88a7288fcfc4529447e1f88a7288fcfc4529447e1f88a7288fcfc4529447e9f88a7288fcfc4529447d9f88a7288fcfc4529447b9f88a7288fcfc452944779f88a7288fcfc4529446f9f88a7288fcfc4529445f9f88a7288fcfc4529441f9f88a7288fcfc4529441f9f88a7288fcfc4529441f9f88a7288fcfc4529451f9f88a7288fcfc4529411f9f88a7288fcfc4529411f9f88a7288fcfc4529411f9f88a7288fcfc4529511f9f88a7288fcfc4529111f9f88a7288fcfc4529511f9f88a7288fcfc4528511f9f88a7288fcfc4528511f9f88a7288fcfc452a511f9f88a7288fcfc452000000000000000000000]
    (by decide +kernel)

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 8192 in
theorem blocks109 :
    ∃ W : Fin 4 → Fin 109 → Fin 109 → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (109 : ℤ) else 0 :=
  compressed (w := 109) (by decide)
    ![0xe7f9e019e607801e06798079fe7b3fcf00cf303c00f033cc03cff3ee7f9e019e607801e06798079fe7b3fcf00cf303c00f033cc03cff26e7f9e019e607801e06798079ff3b3fcf00cf303c00f033cc03cffe6e7f9e019e607801e06798079ff3b3fcf00cf303c00f033cc03cffe6e7f9e019e607801e06798079ff3b3fcf00cf303c00f033cc03cffe6e7f9e019e607801e06798079ff3b3fcf00cf303c00f033cc03cffe6e7f9e019e607801e06798079ff3b3fcf00cf303c00f033cc03c9fe6e7f9e019e607801e0679807cff3b3fcf00cf303c00f033cc03f9fe6e7f9e019e607801e0679807cff3b3fcf00cf303c00f033cc03f9fe6e7f9e019e607801e0679807cff3b3fcf00cf303c00f033cc0279fe6e7f9e019e607801e0679813cff3b3fcf00cf303c00f033cc0879fe6e7f9e019e607801e0679843cff3b3fcf00cf303c00f033cc2079fe6e7f9e019e607801e0679903cff3b3fcf00cf303c00f033cc8079fe6e7f9e019e607801e0679c03cff3b3fcf00cf303c00f033cf8079fe6e7f9e019e607801e0679c03cff3b3fcf00cf303c00f033c98079fe6e7f9e019e607801e067cc03cff3b3fcf00cf303c00f033f98079fe6e7f9e019e607801e067cc03cff3b3fcf00cf303c00f033f98079fe6e7f9e019e607801e067cc03cff3b3fcf00cf303c00f032798079fe6e7f9e019e607801e073cc03cff3b3fcf00cf303c00f03e798079fe6e7f9e019e607801e073cc03cff3b3fcf00cf303c00f026798079fe6e7f9e019e607801e133cc03cff3b3fcf00cf303c00f086798079fe6e7f9e019e607801e433cc03cff3b3fcf00cf303c00f206798079fe6e7f9e019e607801f033cc03cff3b3fcf00cf303c00fe06798079fe6e7f9e019e607801f033cc03cff3b3fcf00cf303c00fe06798079fe6e7f9e019e607801f033cc03cff3b3fcf00cf303c009e06798079fe6e7f9e019e607804f033cc03cff3b3fcf00cf303c021e06798079fe6e7f9e019e607810f033cc03cff3b3fcf00cf303c081e06798079fe6e7f9e019e607840f033cc03cff3b3fcf00cf303c201e06798079fe6e7f9e019e607900f033cc03cff3b3fcf00cf303c801e06798079fe6e7f9e019e607c00f033cc03cff3b3fcf00cf303f801e06798079fe6e7f9e019e607c00f033cc03cff3b3fcf00cf303f801e06798079fe6e7f9e019e607c00f033cc03cff3b3fcf00cf3027801e06798079fe6e7f9e019e613c00f033cc03cff3b3fcf00cf3087801e06798079fe6e7f9e019e643c00f033cc03cff3b3fcf00cf3207801e06798079fe6e7f9e019e703c00f033cc03cff3b3fcf00cf3e07801e06798079fe6e7f9e019e703c00f033cc03cff3b3fcf00cf2607801e06798079fe6e7f9e019f303c00f033cc03cff3b3fcf00cfe607801e06798079fe6e7f9e019f303c00f033cc03cff3b3fcf00cfe607801e06798079fe6e7f9e019f303c00f033cc03cff3b3fcf00c9e607801e06798079fe6e7f9e01cf303c00f033cc03cff3b3fcf00f9e607801e06798079fe6e7f9e01cf303c00f033cc03cff3b3fcf0099e607801e06798079fe6e7f9e04cf303c00f033cc03cff3b3fcf0219e607801e06798079fe6e7f9e10cf303c00f033cc03cff3b3fcf0819e607801e06798079fe6e7f9e40cf303c00f033cc03cff3b3fcf2019e607801e06798079fe6e7f9f00cf303c00f033cc03cff3b3fcfe019e607801e06798079fe6e7f9f00cf303c00f033cc03cff3b3fcfe019e607801e06798079fe6e7f9f00cf303c00f033cc03cff3b3fc9e019e607801e06798079fe6e7fcf00cf303c00f033cc03cff3b3ff9e019e607801e06798079fe6e7fcf00cf303c00f033cc03cff3b3ff9e019e607801e06798079fe6e7fcf00cf303c00f033cc03cff3b3ff9e019e607801e06798079fe6e7fcf00cf303c00f033cc03cff3b3ff9e019e607801e06798079fe6e7fcf00cf303c00f033cc03cff3b27f9e019e607801e06798079fe6f3fcf00cf303c00f033cc03cff3be7f9e019e607801e06798079fe6f3fcf00cf303c00f033cc03cff3bffffffffffffffffffffffffffe,
      0x61e60661f9ff80181e67e61e7e030f30330fcffc00c0f33f30f3f061e60661f9ff80181e67e61e7e030f30330fcffc00c0f33f30f3f001e60661f9ff80181e67e61e7e060f30330fcffc00c0f33f30f3f031e60661f9ff80181e67e61e7e060f30330fcffc00c0f33f30f3f031e60661f9ff80181e67e61e7e060f30330fcffc00c0f33f30f3f030660661f9ff80181e67e61e7e061b30330fcffc00c0f33f30f3f030c60661f9ff80181e67e61e7e061e30330fcffc00c0f33f30f3f030f60661f9ff80181e67e61e7e061e30330fcffc00c0f33f30f3f030f00661f9ff80181e67e61e7e061e60330fcffc00c0f33f30f3f030f30661f9ff80181e67e61e7e061e60330fcffc00c0f33f30f3f030f30661f9ff80181e67e61e7e061e60330fcffc00c0f33f30f3f030f30661f9ff80181e67e61e7e061e60330fcffc00c0f33f30f3f030f30061f9ff80181e67e61e7e061e60630fcffc00c0f33f30f3f030f30361f9ff80181e67e61e7e061e60630fcffc00c0f33f30f3f030f30301f9ff80181e67e61e7e061e60660fcffc00c0f33f30f3f030f30331f9ff80181e67e61e7e061e60660fcffc00c0f33f30f3f030f30331f9ff80181e67e61e7e061e60660fcffc00c0f33f30f3f030f3033079ff80181e67e61e7e061e60661bcffc00c0f33f30f3f030f30330d9ff80181e67e61e7e061e60661ecffc00c0f33f30f3f030f30330f1ff80181e67e61e7e061e60661f8ffc00c0f33f30f3f030f30330fdff80181e67e61e7e061e60661f8ffc00c0f33f30f3f030f30330fc7f80181e67e61e7e061e60661f9bfc00c0f33f30f3f030f30330fcdf80181e67e61e7e061e60661f9efc00c0f33f30f3f030f30330fcf780181e67e61e7e061e60661f9fbc00c0f33f30f3f030f30330fcfd80181e67e61e7e061e60661f9fec00c0f33f30f3f030f30330fcff00181e67e61e7e061e60661f9ff800c0f33f30f3f030f30330fcffc0181e67e61e7e061e60661f9ff800c0f33f30f3f030f30330fcffc0181e67e61e7e061e60661f9ff800c0f33f30f3f030f30330fcffc0181e67e61e7e061e60661f9ff800c0f33f30f3f030f30330fcffc0181e67e61e7e061e60661f9ff800c0f33f30f3f030f30330fcffc0181e67e61e7e061e60661f9ff800c0f33f30f3f030f30330fcffc0001e67e61e7e061e60661f9ff80180f33f30f3f030f30330fcffc00c1e67e61e7e061e60661f9ff80180f33f30f3f030f30330fcffc00c1e67e61e7e061e60661f9ff80180f33f30f3f030f30330fcffc00c1e67e61e7e061e60661f9ff80180f33f30f3f030f30330fcffc00c0667e61e7e061e60661f9ff80181b33f30f3f030f30330fcffc00c0c67e61e7e061e60661f9ff80181e33f30f3f030f30330fcffc00c0f67e61e7e061e60661f9ff80181e33f30f3f030f30330fcffc00c0f07e61e7e061e60661f9ff80181e63f30f3f030f30330fcffc00c0f37e61e7e061e60661f9ff80181e63f30f3f030f30330fcffc00c0f31e61e7e061e60661f9ff80181e66f30f3f030f30330fcffc00c0f33661e7e061e60661f9ff80181e67b30f3f030f30330fcffc00c0f33c61e7e061e60661f9ff80181e67e30f3f030f30330fcffc00c0f33f61e7e061e60661f9ff80181e67e30f3f030f30330fcffc00c0f33f01e7e061e60661f9ff80181e67e60f3f030f30330fcffc00c0f33f31e7e061e60661f9ff80181e67e60f3f030f30330fcffc00c0f33f31e7e061e60661f9ff80181e67e60f3f030f30330fcffc00c0f33f3067e061e60661f9ff80181e67e61b3f030f30330fcffc00c0f33f30c7e061e60661f9ff80181e67e61e3f030f30330fcffc00c0f33f30f7e061e60661f9ff80181e67e61e3f030f30330fcffc00c0f33f30f1e061e60661f9ff80181e67e61e6f030f30330fcffc00c0f33f30f36061e60661f9ff80181e67e61e7b030f30330fcffc00c0f33f30f3c061e60661f9ff80181e67e61e7e030f30330fcffc00c0f33f30f3f061e60661f9ff80181e67e61e7e030f30330fcffc00c0f33f30f3f0000000000000000000000000000,
      0x134cb2b32b554b4b554accacb34a659a6a66a555a5a555a99a9a65a334cb2b32b554b4b554accacb34a659a6a66a555a5a555a99a9a659334cb2b32b554b4b554accacb326659a6a66a555a5a555a99a9a665334cb2b32b554b4b554accacb296659a6a66a555a5a555a99a9a68d334cb2b32b554b4b554accacb296659a6a66a555a5a555a99a9a64d334cb2b32b554b4b554accaca996659a6a66a555a5a555a99a9a8cd334cb2b32b554b4b554accaca996659a6a66a555a5a555a99a9a2cd334cb2b32b554b4b554accaca996659a6a66a555a5a555a99a992cd334cb2b32b554b4b554accaa6996659a6a66a555a5a555a99aa32cd334cb2b32b554b4b554accaa6996659a6a66a555a5a555a99a8b2cd334cb2b32b554b4b554accaa6996659a6a66a555a5a555a99a2b2cd334cb2b32b554b4b554accaa6996659a6a66a555a5a555a9992b2cd334cb2b32b554b4b554aca6a6996659a6a66a555a5a555a9a32b2cd334cb2b32b554b4b554aca6a6996659a6a66a555a5a555a9932b2cd334cb2b32b554b4b554aa66a6996659a6a66a555a5a555aa332b2cd334cb2b32b554b4b554aa66a6996659a6a66a555a5a555a8b32b2cd334cb2b32b554b4b554aa66a6996659a6a66a555a5a555a2b32b2cd334cb2b32b554b4b554aa66a6996659a6a66a555a5a55592b32b2cd334cb2b32b554b4b5526a66a6996659a6a66a555a5a55652b32b2cd334cb2b32b554b4b5496a66a6996659a6a66a555a5a55952b32b2cd334cb2b32b554b4b5256a66a6996659a6a66a555a5a56552b32b2cd334cb2b32b554b4b4956a66a6996659a6a66a555a5a59552b32b2cd334cb2b32b554b4b2556a66a6996659a6a66a555a5a65552b32b2cd334cb2b32b554b4a9556a66a6996659a6a66a555a5a8d552b32b2cd334cb2b32b554b4a9556a66a6996659a6a66a555a5a2d552b32b2cd334cb2b32b554b4a9556a66a6996659a6a66a555a592d552b32b2cd334cb2b32b554b269556a66a6996659a6a66a555a652d552b32b2cd334cb2b32b554a969556a66a6996659a6a66a555a8d2d552b32b2cd334cb2b32b554a969556a66a6996659a6a66a555a2d2d552b32b2cd334cb2b32b554a969556a66a6996659a6a66a55592d2d552b32b2cd334cb2b32b5526969556a66a6996659a6a66a55652d2d552b32b2cd334cb2b32b5496969556a66a6996659a6a66a55952d2d552b32b2cd334cb2b32b5256969556a66a6996659a6a66a56552d2d552b32b2cd334cb2b32b4956969556a66a6996659a6a66a59552d2d552b32b2cd334cb2b32b2556969556a66a6996659a6a66a65552d2d552b32b2cd334cb2b32a9556969556a66a6996659a6a66a8d552d2d552b32b2cd334cb2b32a9556969556a66a6996659a6a66a2d552d2d552b32b2cd334cb2b32a9556969556a66a6996659a6a668ad552d2d552b32b2cd334cb2b32a9556969556a66a6996659a6a664ad552d2d552b32b2cd334cb2b29a9556969556a66a6996659a6a68cad552d2d552b32b2cd334cb2b29a9556969556a66a6996659a6a64cad552d2d552b32b2cd334cb2a99a9556969556a66a6996659a6a8ccad552d2d552b32b2cd334cb2a99a9556969556a66a6996659a6a2ccad552d2d552b32b2cd334cb2a99a9556969556a66a6996659a68accad552d2d552b32b2cd334cb2a99a9556969556a66a6996659a64accad552d2d552b32b2cd334ca9a99a9556969556a66a6996659a8caccad552d2d552b32b2cd334ca9a99a9556969556a66a6996659a2caccad552d2d552b32b2cd334ca9a99a9556969556a66a699665992caccad552d2d552b32b2cd334a69a99a9556969556a66a699665a32caccad552d2d552b32b2cd334a69a99a9556969556a66a699665932caccad552d2d552b32b2cd332669a99a9556969556a66a699666532caccad552d2d552b32b2cd329669a99a9556969556a66a699668d32caccad552d2d552b32b2cd329669a99a9556969556a66a699662aaaaaaaaaaaaaaaaaaaaaaaaab2aaaaaaaaaaaaaaaaaaaaaaaaaa4000000000000000000000000000,
      0xb4cb2b32b554b4b554accacb34aa59a6a66a555a5a555a99a9a65a2b4cb2b32b554b4b554accacb34aa59a6a66a555a5a555a99a9a6592b4cb2b32b554b4b554accacb326a59a6a66a555a5a555a99a9a6652b4cb2b32b554b4b554accacb296a59a6a66a555a5a555a99a9a68d2b4cb2b32b554b4b554accacb296a59a6a66a555a5a555a99a9a64d2b4cb2b32b554b4b554accaca996a59a6a66a555a5a555a99a9a8cd2b4cb2b32b554b4b554accaca996a59a6a66a555a5a555a99a9a2cd2b4cb2b32b554b4b554accaca996a59a6a66a555a5a555a99a992cd2b4cb2b32b554b4b554accaa6996a59a6a66a555a5a555a99aa32cd2b4cb2b32b554b4b554accaa6996a59a6a66a555a5a555a99a8b2cd2b4cb2b32b554b4b554accaa6996a59a6a66a555a5a555a99a2b2cd2b4cb2b32b554b4b554accaa6996a59a6a66a555a5a555a9992b2cd2b4cb2b32b554b4b554aca6a6996a59a6a66a555a5a555a9a32b2cd2b4cb2b32b554b4b554aca6a6996a59a6a66a555a5a555a9932b2cd2b4cb2b32b554b4b554aa66a6996a59a6a66a555a5a555aa332b2cd2b4cb2b32b554b4b554aa66a6996a59a6a66a555a5a555a8b32b2cd2b4cb2b32b554b4b554aa66a6996a59a6a66a555a5a555a2b32b2cd2b4cb2b32b554b4b554aa66a6996a59a6a66a555a5a55592b32b2cd2b4cb2b32b554b4b5526a66a6996a59a6a66a555a5a55652b32b2cd2b4cb2b32b554b4b5496a66a6996a59a6a66a555a5a55952b32b2cd2b4cb2b32b554b4b5256a66a6996a59a6a66a555a5a56552b32b2cd2b4cb2b32b554b4b4956a66a6996a59a6a66a555a5a59552b32b2cd2b4cb2b32b554b4b2556a66a6996a59a6a66a555a5a65552b32b2cd2b4cb2b32b554b4a9556a66a6996a59a6a66a555a5a8d552b32b2cd2b4cb2b32b554b4a9556a66a6996a59a6a66a555a5a2d552b32b2cd2b4cb2b32b554b4a9556a66a6996a59a6a66a555a592d552b32b2cd2b4cb2b32b554b269556a66a6996a59a6a66a555a652d552b32b2cd2b4cb2b32b554a969556a66a6996a59a6a66a555a8d2d552b32b2cd2b4cb2b32b554a969556a66a6996a59a6a66a555a2d2d552b32b2cd2b4cb2b32b554a969556a66a6996a59a6a66a55592d2d552b32b2cd2b4cb2b32b5526969556a66a6996a59a6a66a55652d2d552b32b2cd2b4cb2b32b5496969556a66a6996a59a6a66a55952d2d552b32b2cd2b4cb2b32b5256969556a66a6996a59a6a66a56552d2d552b32b2cd2b4cb2b32b4956969556a66a6996a59a6a66a59552d2d552b32b2cd2b4cb2b32b2556969556a66a6996a59a6a66a65552d2d552b32b2cd2b4cb2b32a9556969556a66a6996a59a6a66a8d552d2d552b32b2cd2b4cb2b32a9556969556a66a6996a59a6a66a2d552d2d552b32b2cd2b4cb2b32a9556969556a66a6996a59a6a668ad552d2d552b32b2cd2b4cb2b32a9556969556a66a6996a59a6a664ad552d2d552b32b2cd2b4cb2b29a9556969556a66a6996a59a6a68cad552d2d552b32b2cd2b4cb2b29a9556969556a66a6996a59a6a64cad552d2d552b32b2cd2b4cb2a99a9556969556a66a6996a59a6a8ccad552d2d552b32b2cd2b4cb2a99a9556969556a66a6996a59a6a2ccad552d2d552b32b2cd2b4cb2a99a9556969556a66a6996a59a68accad552d2d552b32b2cd2b4cb2a99a9556969556a66a6996a59a64accad552d2d552b32b2cd2b4ca9a99a9556969556a66a6996a59a8caccad552d2d552b32b2cd2b4ca9a99a9556969556a66a6996a59a2caccad552d2d552b32b2cd2b4ca9a99a9556969556a66a6996a5992caccad552d2d552b32b2cd2b4a69a99a9556969556a66a6996a5a32caccad552d2d552b32b2cd2b4a69a99a9556969556a66a6996a5932caccad552d2d552b32b2cd2b2669a99a9556969556a66a6996a6532caccad552d2d552b32b2cd2a9669a99a9556969556a66a6996a8d32caccad552d2d552b32b2cd2a9669a99a9556969556a66a6996a2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000000000000000000]
    (by decide +kernel)

/-- Use a back-circulant for the first sign sequence. Only the other
three sequences need reflection symmetry. -/
theorem near_quad {w : ℕ} [NeZero w] (f : Fin 4 → Fin w → ℤ)
    (pm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (even : ∀ i, i ≠ 0 → ∀ x, f i (-x) = f i x)
    (sum : ∀ s : Fin w, (∑ i, ∑ x, f i x * f i (x+s)) = if s = 0 then 4*(w:ℤ) else 0) :
    ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0 := by
  let W (i : Fin 4) (a x : Fin w) := f i (x + if i = 0 then a else -a)
  have mixed (j : Fin 4) (hj : j ≠ 0) (a b : Fin w) :
      ∑ x, W 0 a x * W j b x = ∑ x, W j a x * W 0 b x := by
    refine Fintype.sum_equiv (Equiv.addRight (a-b)) _ _ (fun x => ?_)
    simp only [W, hj, if_false, if_true, Equiv.coe_addRight]
    rw [show x+(a-b)+ -a = x + -b by abel, show x+(a-b)+b = x+a by abel, mul_comm]
  refine ⟨W, fun i a x => pm i _, ?_, ?_⟩
  · intro i j a b
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; rfl
      · exact mixed j hj a b
    by_cases hj : j = 0
    · subst j; exact (mixed i hi a b).symm
    refine Fintype.sum_equiv ((Equiv.neg _).trans (Equiv.addRight (a+b))) _ _ (fun x => ?_)
    simp only [W, hi, hj, if_false, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    rw [show -x+(a+b)+ -a = -(x + -b) by abel, show -x+(a+b)+ -b = -(x + -a) by abel,
      even j hj, even i hi, mul_comm]
  · intro a b
    have row (i : Fin 4) :
        (∑ x, W i a x * W i b x) = ∑ x, f i x * f i (x+(b-a)) := by
      by_cases hi : i = 0
      · refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => ?_)
        simp only [W, hi, if_true, Equiv.coe_addRight]
        rw [show x+a+(b-a) = x+b by abel]
      · rw [← reverse_shift (f i) (b-a)]
        refine Fintype.sum_equiv (Equiv.addRight (-a)) _ _ (fun x => ?_)
        simp only [W, if_neg hi, Equiv.coe_addRight]
        rw [show x + -a + -(b-a) = x + -b by abel]
    simp only [row, sum, sub_eq_zero, eq_comm (a := b)]

theorem near_test {w : ℕ} [NeZero w] (small : 8 * w + 2 ≤ 32768) (b : Fin 4 → ℕ)
    (even : ∀ i, i ≠ 0 → ∀ x, (b i).testBit (-x : Fin w).val = (b i).testBit x.val)
    (test : let f (i : Fin 4) (x : Fin w) : ℤ := if (b i).testBit x.val then -1 else 1
            (∑ i, (∑ x, f i x * (32768:ℤ)^(-x).val) * (∑ x, f i x * (32768:ℤ)^x.val)) %
              ((32768:ℤ)^w - 1) = (4 * (w:ℤ)) % ((32768:ℤ)^w - 1)) :
    ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0 := by
  let f (i : Fin 4) (x : Fin w) : ℤ := if (b i).testBit x.val then -1 else 1
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by unfold f; split <;> simp
  refine near_quad f pm (fun i hi x => by simp only [f, even i hi]) ?_
  have one (i x) : |f i x| ≤ 1 := by rcases pm i x with h | h <;> simp [h]
  have pack := packed_correlations 32768 (by omega) f one
    (fun u => if u = 0 then 4 * (w:ℤ) else 0)
    (by intro u; split <;> simp)
    (by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Fin.val_zero, pow_zero, mul_one]
      exact test)
  exact pack

/- Turyn multiplication for binary Golay pairs. Test the aperiodic
correlations against an arbitrary function on the signed displacements.
Under reversal and exchange of the outer two indices their difference
stays fixed. This cancels the mixed products pointwise. -/
set_option maxHeartbeats 1400000 in
theorem golay_product {m n : ℕ}
    (hm : ∃ a b : Fin m → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (m : ℤ) * F 0)
    (hn : ∃ a b : Fin n → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (n : ℤ) * F 0) :
    ∃ a b : Fin (m * n) → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * ((m * n : ℕ) : ℤ) * F 0 := by
  obtain ⟨a, b, sa, ha⟩ := hm
  obtain ⟨c, d, sc, hc⟩ := hn
  let X (i : Fin m) (j : Fin n) := (if c j = d j then a i else b i) * c j
  let Y (i : Fin m) (j : Fin n) := (if c j = d j then -b i else a i) * c j
  let Z (i : Fin m) (j : Fin n) := Y i.rev j
  let flat (u : Fin m → Fin n → ℤ) (x : Fin (m*n)) :=
    u (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  have pm (i : Fin m) (j : Fin n) :
      (X i j = 1 ∨ X i j = -1) ∧ (Y i j = 1 ∨ Y i j = -1) := by
    unfold X Y
    split <;> rcases (sa i).1 with ha | ha <;> rcases (sa i).2 with hb | hb <;>
      rcases (sc j).1 with hc | hc <;> simp [ha, hb, hc]
  refine ⟨flat X, flat Z, fun x => ⟨(pm _ _).1, (pm _ _).2⟩, ?_⟩
  intro F
  let D (i k : Fin m) (j l : Fin n) :=
    F ((j.val:ℤ) - l.val + n * ((i.val:ℤ) - k.val))
  have expand (u : Fin m → Fin n → ℤ) :
      (∑ x, ∑ y, flat u x * flat u y * F ((x.val : ℤ) - y.val)) =
        ∑ i, ∑ k, ∑ j, ∑ l, u i j * u k l * D i k j l := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (f := fun k j => ∑ l, u i j * u k l * D i k j l)]
    apply sum_congr rfl
    intro j _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [flat, Equiv.symm_apply_apply, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    unfold D
    congr 2
    ring
  have flip : (∑ i, ∑ k, ∑ j, ∑ l, Z i j * Z k l * D i k j l) =
      ∑ i, ∑ k, ∑ j, ∑ l, Y k j * Y i l * D i k j l := by
    rw [sum_comm]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have rev : ((k.rev.val:ℤ) - i.rev.val) = (i.val:ℤ) - k.val := by
      rw [Fin.val_rev, Fin.val_rev]
      omega
    change (∑ j, ∑ l, Y i.rev j * Y k.rev l * D i k j l) =
      ∑ j, ∑ l, Y i.rev j * Y k.rev l * D k.rev i.rev j l
    simp only [D, rev]
  have entry (i k : Fin m) (j l : Fin n) :
      2 * (X i j * X k l + Y k j * Y i l) =
        (a i * a k + b i * b k) * (c j * c l + d j * d l) := by
    have neg (x) (h : ¬ c x = d x) : d x = -c x := by have := sc x; omega
    unfold X Y
    by_cases hj : c j = d j
    · by_cases hl : c l = d l
      · simp only [if_pos hj, if_pos hl]
        rw [← hj, ← hl]
        ring
      · simp only [if_pos hj, if_neg hl]
        rw [← hj, neg l hl]
        ring
    · by_cases hl : c l = d l
      · simp only [if_neg hj, if_pos hl]
        rw [neg j hj, ← hl]
        ring
      · simp only [if_neg hj, if_neg hl]
        rw [neg j hj, neg l hl]
        ring
  have inner (i k : Fin m) :
      (∑ j, ∑ l, (c j * c l + d j * d l) * D i k j l) =
      2 * (n:ℤ) * F (n * ((i.val:ℤ) - k.val)) := by
    simpa only [D, zero_add] using hc (fun z => F (z + n * ((i.val:ℤ) - k.val)))
  have total : (∑ i, ∑ k, (a i * a k + b i * b k) * F (n * ((i.val:ℤ) - k.val))) =
      2 * (m:ℤ) * F 0 := by
    simpa only [mul_zero] using ha (fun z => F (n * z))
  simp only [add_mul, sum_add_distrib, Nat.cast_mul]
  rw [expand X, expand Z, flip]
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  simp only [← sum_add_distrib, ← add_mul, mul_sum, ← mul_assoc (2:ℤ) (_ + _) _, entry]
  simp only [mul_assoc (_ + _) (_ + _) _, ← mul_sum, inner]
  simp only [mul_left_comm _ (2*(n:ℤ)), ← mul_sum, total]
  ring

/-- Check each integer lag inside a finite range and change the
weights afterwards. -/
theorem golay_test {n : ℕ} (hn : 0 < n) (x y : ℕ)
    (test : let a (i : Fin n) : ℤ := if x.testBit i.val then -1 else 1
            let b (i : Fin n) : ℤ := if y.testBit i.val then -1 else 1
            ∀ z : Fin (n+n), (∑ i, ∑ j,
              if i.val + n = j.val + z.val then a i * a j + b i * b j else 0) =
              if z.val = n then 2 * (n:ℤ) else 0) :
    ∃ a b : Fin n → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (n : ℤ) * F 0 := by
  let a (i : Fin n) : ℤ := if x.testBit i.val then -1 else 1
  let b (i : Fin n) : ℤ := if y.testBit i.val then -1 else 1
  refine ⟨a, b, fun i => by unfold a b; split_ifs <;> simp, ?_⟩
  intro F
  let P (i j : Fin n) (z : Fin (n+n)) :=
    (if i.val + n = j.val + z.val then a i * a j + b i * b j else 0) *
      F ((z.val:ℤ) - n)
  have pick (i j : Fin n) :
      (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val) = ∑ z, P i j z := by
    let u : Fin (n+n) := ⟨i.val + n - j.val, by omega⟩
    rw [sum_eq_single u]
    · unfold P
      rw [if_pos (show i.val + n = j.val + u.val by dsimp [u]; omega)]
      rw [show (u.val:ℤ) - n = (i.val:ℤ) - j.val by dsimp [u]; omega]
    · intro z _ h
      have : i.val + n ≠ j.val + z.val := by
        intro e
        exact h (Fin.ext (by dsimp [u]; omega))
      simp [P, this]
    · simp
  simp only [pick]
  have change_order (i) : ∑ j, ∑ z, P i j z = ∑ z, ∑ j, P i j z := sum_comm
  simp only [change_order]
  rw [sum_comm]
  change ∀ z : Fin (n+n), (∑ i, ∑ j,
      if i.val + n = j.val + z.val then a i * a j + b i * b j else 0) =
      if z.val = n then 2 * (n:ℤ) else 0 at test
  simp only [P, ← sum_mul, test]
  rw [sum_eq_single (⟨n, by omega⟩ : Fin (n+n))]
  · simp
  · intro z _ h
    have : z.val ≠ n := fun e => h (Fin.ext e)
    simp [this]
  · simp

theorem golay_pow {n : ℕ}
    (h : ∃ a b : Fin n → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (n : ℤ) * F 0) (r : ℕ) :
    ∃ a b : Fin (n^r : ℕ) → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * ((n^r : ℕ) : ℤ) * F 0 := by
  induction r with
  | zero =>
    simp only [pow_zero]
    exact golay_test (n := 1) (by decide) 0 0 (by decide +kernel)
  | succ r ih =>
    rw [pow_succ]
    exact golay_product ih h

/-- All classical binary Golay lengths, by three verified seed pairs.
The lowest bit corresponds to the first coordinate in each pair. -/
theorem golay_lengths (i j l : ℕ) :
    ∃ a b : Fin (2^i * 10^j * 26^l : ℕ) → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * ((2^i * 10^j * 26^l : ℕ) : ℤ) * F 0 := by
  exact golay_product
    (golay_product
      (golay_pow (golay_test (n := 2) (by decide) 0 2 (by decide +kernel)) i)
      (golay_pow (golay_test (n := 10) (by decide) 212 772 (by decide +kernel)) j))
    (golay_pow (golay_test (n := 26) (by decide) 6477200 60622224 (by decide +kernel)) l)


/- These T certificates require only periodic cancellation. -/
set_option maxHeartbeats 6200000 in
set_option maxRecDepth 8192 in
theorem more_T {t : ℕ} [NeZero t] (h : t ∈ ({1, 103, 151, 163, 463, 631} : Finset ℕ)) :
    ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => 0, fun _ => 1, by simp, fun s hs => (hs (Subsingleton.elim _ _)).elim⟩
  · exact T_test (t := 103) (by decide)
      0x172653f972acfc0fff7ebfd158
      0x48a3ef684b168dbf8dc86c24d8
      0x2b47b63161312049828a778852
      (by decide +kernel)
  · exact T_test (t := 151) (by decide)
      0x64dfb81a22b5033ad9e71ad3888e96ddb23688
      0x3b0c82feb679f9cf5c6d7e74b3ed2e4ad43a60
      0x52ed1ae00d43cf50aeb6aa30959029b8227050
      (by decide +kernel)
  · exact T_test (t := 163) (by decide)
      0x79dbe088ebbc75a5bdd9ceef6db5fde2feffd7e78
      0x379c5edd0c2fb84cd2ccbbcb7f3c3eabf9e67e7f4
      0x5e1e07530eb8e434c546042a12d230976d8836b3a
      (by decide +kernel)
  · exact T_test (t := 463) (by decide)
      0x45ed7060e56b0165b7b9935849ed2fe8479176bb491c7def55e9c317fbc5333f92c379a426a1042179806aa15c6b3535cf8fdb5aa46fc9cf4a7c
      0x94a44b8dee894fe19e5828b9c71744399d00da46144edfe6c50e0dc26e71413da9428c0222771304ed98a8ab49bd8616ab5dfacab3f2e2e8a3a
      0x60e1cc7bcc62d1804f86991b91a602d8cb98ebbb0b17811b20409501546c9fe7e4aca4d22b1a0a7b149762008b34d1de3a125e16587b21a376b1
      (by decide +kernel)
  · exact T_test (t := 631) (by decide)
      0x509f54640104b72db37fa2ad320c48c85f72406da4e9bce853c4930495c0d9cb3d1567af2b35f77e1f023a7a5415afce21fd12db309c70c1656998d8a1130166b9cd7285b04d00a1133458c85b815c
      0x3f1d1a357bb047b7715e9b89afda863e08b25855a55aee88a2c54f110d07fbda69a3ffb2908d42d4ad0a72b4b0007b8108b3312a6d20b82ed873d1106236937731482864e724fd1385f05030c24740
      0x479005f077939daa04a1558e60e90322b776b4e46db04818a2e24da6b10ab725bec485f1f8ad9384b4c521faca1d6f48e3145bfb0418ffd95ea5ccc071b888fcd41c235a674035087476d156042544
      (by decide +kernel)

set_option maxHeartbeats 4900000 in
set_option maxRecDepth 8192 in
theorem more_W {w : ℕ} [NeZero w] (h : w ∈ ({1, 35, 47, 59, 65, 67, 83, 93, 109, 127, 153} : Finset ℕ)) :
    ∃ W : Fin 4 → Fin w → Fin w → ℤ,
      (∀ i a x, W i a x = 1 ∨ W i a x = -1) ∧
      (∀ i j a b, ∑ x, W i a x * W j b x = ∑ x, W j a x * W i b x) ∧
      ∀ a b, (∑ i, ∑ x, W i a x * W i b x) = if a = b then 4 * (w : ℤ) else 0 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact near_test (w := 1) (by decide)
      ![0, 0, 0, 0]
      (by decide +kernel) (by decide +kernel)
  · exact near_test (w := 35) (by decide)
      ![0x79932d8a8, 0x7f84f21ff, 0x69539ca97, 0x54d8f1b2b]
      (by decide +kernel) (by decide +kernel)
  · exact blocks47
  · exact near_test (w := 59) (by decide)
      ![0x7c39ba4625d9c3c, 0x790a2916894509e, 0x6f0ab6e676d50f6, 0x7dd606e07606bbe]
      (by decide +kernel) (by decide +kernel)
  · exact near_test (w := 65) (by decide)
      ![0x11646fa61d6bc8cf4, 0xd37d7013203afb2c, 0x8b180ed7adc06344, 0x164a381a85607149a]
      (by decide +kernel) (by decide +kernel)
  · exact near_test (w := 67) (by decide)
      ![0x75306af6965e37652, 0x6c604fbbfddf20636, 0x33a3cab79ed53c5cc, 0x53f077ac935ee0fca]
      (by decide +kernel) (by decide +kernel)
  · exact blocks83
  · exact near_test (w := 93) (by decide)
      ![0x1a699ef40e9cabc86450cb4c, 0xf850a57f2bedf53fa94287c, 0x1dcd7122cfbc0f7cd123acee, 0xac27e6cef16da3dcd9f90d4]
      (by decide +kernel) (by decide +kernel)
  · exact blocks109
  · exact near_test (w := 127) (by decide)
      ![0x7b8a91cc8317a5f4d05a173ecc76ae20, 0x68d4e724bd7e4d718eb27ebd24e72b16, 0x153765e2f7c77b81dee3ef47a6eca80, 0x16786e856dfdc5366ca3bfb6a1761e68]
      (by decide +kernel) (by decide +kernel)
  · exact near_test (w := 153) (by decide)
      ![0x25d5b03b30a98279f7b7be790654337036ae90, 0x1da2b4fc44f563d8628485186f1abc88fcb516e, 0xd8aa0f249f6e61882d4ad04619dbe493c1546c, 0xd8ab0f241f6e21880d4ac04611dbe093c3546c]
      (by decide +kernel) (by decide +kernel)

theorem expanded {k t w : ℕ} (hk : 0 < k) (eq : k = t*w)
    (ht : (t ∈ (({1, 103, 151, 163, 463, 631} : Finset ℕ) ∪
      ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
        35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65,
        67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 99,
        101, 105, 107, 111, 113, 115, 117, 119, 123, 125, 129, 131, 133, 135, 137, 141,
        143, 145, 147, 153, 155, 159, 161, 165, 169, 171, 175, 177, 183, 185, 189, 195,
        209, 257, 401, 513, 641, 1281, 1353, 1601, 2049, 2081} : Finset ℕ)) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1))
    (hw : w ∈ (({1, 35, 47, 59, 65, 67, 83, 93, 109, 127, 153} : Finset ℕ) ∪
      ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
        37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75, 79, 85, 87,
        91, 97, 99, 115, 117, 121, 129, 135, 139, 141, 145, 147, 157, 159, 169, 175,
        177, 181, 187, 195, 199, 205, 225, 229, 231, 255, 261, 265, 285, 289, 297, 301,
        307, 309, 313, 327, 331, 337, 339, 355, 365, 367, 379, 381, 405, 415, 441, 469,
        481, 499, 505, 531, 549, 559, 591, 615, 619, 645, 649, 651, 661, 717, 727, 741,
        745, 801, 805, 807, 811} : Finset ℕ))) :
    ∃ M, Hadamard.IsHadamard' (n := 4*k) M := by
  have : NeZero t := ⟨by rintro rfl; simp at eq; omega⟩
  have : NeZero w := ⟨by rintro rfl; simp at eq; omega⟩
  subst k
  have T : ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
    rcases ht with h | ⟨i,j,l,e⟩
    · rcases mem_union.mp h with u | u
      · exact more_T u
      · exact tTable u
    · rw [Nat.two_mul] at e
      subst t
      obtain ⟨a,b,pm,h⟩ := golay_lengths i j l
      exact pair_T a b pm (fun F hF => by rw [h, hF, mul_zero])
  rcases mem_union.mp hw with u | u
  · exact product T (more_W u)
  · exact combine T (wTable u)

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 8192 in
theorem finite_gap : ∀ i : Fin 955, 500 ≤ i.val → i.val % 4 = 3 → ¬ 3 ∣ i.val →
    ¬ i.val.Prime → ¬ IsPrimePow (4*i.val-1) → ¬ IsPrimePow (2*i.val-1) →
    i.val ∈ ({515, 527, 539, 575, 583, 595, 611, 623, 655, 667, 679, 695, 703, 707, 731, 763,
        779, 803, 851, 899, 943} : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem initial {k : ℕ} (lo : 500 ≤ k) (hi : k < 955) (h4 : k % 4 = 3)
    (h3 : ¬ 3 ∣ k) (hc : ¬ k.Prime)
    (hp : ¬ IsPrimePow (4*k-1)) (hq : ¬ IsPrimePow (2*k-1)) :
    ∃ M, Hadamard.IsHadamard' (n := 4*k) M := by
  have small : k ∈ ({515, 527, 539, 575, 583, 595, 611, 623, 655, 667, 679, 695, 703, 707, 731, 763,
        779, 803, 851, 899, 943} : Finset ℕ) :=
    finite_gap ⟨k,hi⟩ lo h4 h3 hc hp hq
  simp only [mem_insert, mem_singleton] at small
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expanded (t := 103) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 17) (w := 31) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 11) (w := 49) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 5) (w := 115) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 53) (w := 11) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 7) (w := 85) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 13) (w := 47) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 89) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 131) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 23) (w := 29) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 7) (w := 97) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 5) (w := 139) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 19) (w := 37) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 101) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 17) (w := 43) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 7) (w := 109) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 19) (w := 41) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 73) (w := 11) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 23) (w := 37) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 29) (w := 31) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact expanded (t := 23) (w := 41) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)

end Arrays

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

/- Suppose no residual entry has magnitude four. Nonzero supports
then coincide or are disjoint. The second moment counts parallel rows.
For two nonparallel rows in a support, their mixed moment forces it
to contain at least half the coordinates. -/
set_option maxHeartbeats 1500000 in
theorem six_pair {n p : ℕ} (size : n = 4*p) (odd : Odd p) (triple : ¬ 3 ∣ p)
    (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = 6) (sym : ∀ x z, R x z = R z x)
    (inner : ∀ x y, ∑ z, R x z * R y z = (n:ℤ) * R x y)
    (mod4 : ∀ x y z (t : ℤ), t = 1 ∨ t = -1 →
        (4:ℤ) ∣ R x z + t * R y z - (R x x + t * R y x))
    (vals : ∀ x y, R x y = 6 ∨ R x y = -6 ∨ R x y = 2 ∨ R x y = -2 ∨ R x y = 0)
    (parallel : ∀ x y, (R x y = 6 ∨ R x y = -6) →
      (∀ z, R x z = R y z) ∨ (∀ z, R x z = -R y z))
    (f : Fin n → Fin n) (mem : ∀ x y, f x = f y ↔ R x y = 6 ∨ R x y = -6) : False := by
  let S (x : Fin n) := univ.filter (fun y => R x y ≠ 0)
  let r (x : Fin n) := (univ.filter fun y => f x = f y).card
  have smem (x y) : y ∈ S x ↔ R x y ≠ 0 := by simp [S]
  have same (x y : Fin n) (hy : y ∈ S x) : S x = S y := by
    ext z
    rw [smem, smem]
    have a := (smem x y).mp hy
    have d := mod4 x y z 1 (Or.inl rfl)
    rw [diag, sym y x] at d
    have b := vals x y
    have c := vals x z
    have e := vals y z
    omega
  have count (x) : (S x).card + 8*r x = 6*p := by
    have e (z) : R x z * R x z =
        (if R x z ≠ 0 then (4:ℤ) else 0) + (if f x = f z then (32:ℤ) else 0) := by
      have h := mem x z
      rcases vals x z with v | v | v | v | v <;> norm_num [v] at h ⊢ <;> simp [h]
    have b := inner x x
    simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, diag] at b
    change (↑(S x).card:ℤ) * 4 + ↑(r x) * 32 = (n:ℤ)*6 at b
    omega
  have small (x) : 2*r x ≤ p := by
    have cx := count x
    obtain ⟨y, hy, ne⟩ : ∃ y ∈ S x, f x ≠ f y := by
      by_contra! h
      have eq : S x = univ.filter (fun y => f x = f y) := by
        ext y
        simp only [S, mem_filter, mem_univ, true_and]
        refine ⟨fun hy => h y ((smem x y).mpr hy), fun h' => ?_⟩
        rcases (mem x y).mp h' with hh | hh <;> omega
      have e : (S x).card = r x := congrArg Finset.card eq
      omega
    have xy : R x y = 2 ∨ R x y = -2 := by
      have := mt (mem x y).mpr ne
      have := (smem x y).mp hy
      have := vals x y
      omega
    have estimate (z : Fin n) :
        (if R x z ≠ 0 then (-8:ℤ) else 0) +
          (if f x = f z then 32 else 0) + (if f y = f z then 32 else 0)
          ≤ R x y * (R x z * R y z) := by
      by_cases a : f x = f z
      · have b : f y ≠ f z := by rw [← a]; exact Ne.symm ne
        rw [if_pos a, if_neg b]
        have e := (mem x z).mp a
        rw [if_pos (show R x z ≠ 0 by omega), sym x z, sym y z]
        rcases parallel x z e with v | v <;>
          have hx := v x <;> have hy := v y <;> rw [diag] at hx <;>
          rcases xy with q | q <;> rw [q] at hy ⊢ <;> nlinarith
      rw [if_neg a]
      by_cases b : f y = f z
      · rw [if_pos b, sym x z, sym y z]
        rcases parallel y z ((mem y z).mp b) with v | v <;>
          have hx := v x <;> have hy := v y <;> rw [diag] at hy <;>
          rw [sym y x] at hx <;> rcases xy with q | q <;>
          rw [q] at hx ⊢ <;> split <;> first | omega | nlinarith
      rw [if_neg b, add_zero, add_zero]
      have ax := mt (mem x z).mpr a
      have by' := mt (mem y z).mpr b
      have xx := vals x z
      have yy := vals y z
      rcases (show R x z = 2 ∨ R x z = -2 ∨ R x z = 0 by omega) with e | e | e <;>
        rcases xy with q | q <;> norm_num [e, q] <;> omega
    have est := sum_le_sum (s := univ) (fun z _ => estimate z)
    simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, inner] at est
    change (↑(S x).card : ℤ) * (-8) + ↑(r x) * 32 + ↑(r y) * 32 ≤
      R x y * ((n:ℤ) * R x y) at est
    have cy := count y
    rw [← same x y hy] at cy
    rcases xy with q | q <;> rw [q] at est <;> omega
  obtain ⟨k, hk⟩ := odd
  let x : Fin n := ⟨0, by omega⟩
  have high (x : Fin n) : n < 2*(S x).card := by
    have := count x
    have := small x
    omega
  obtain ⟨y, hy⟩ : ∃ y, R x y = 0 := by
    by_contra! h
    have eq : S x = univ := by ext z; simp [S, h z]
    have c := count x
    rw [eq, card_univ, Fintype.card_fin] at c
    omega
  have dis : Disjoint (S x) (S y) := by
    refine disjoint_left.mpr fun z hx hz => ?_
    have eq := (same x z hx).trans (same y z hz).symm
    have memy : y ∈ S x := by rw [eq, smem, diag]; norm_num
    exact (smem x y).mp memy hy
  have cap := card_le_univ (S x ∪ S y)
  rw [card_union_of_disjoint dis, Fintype.card_fin] at cap
  have := high x
  have := high y
  omega

section Completion

/- When the residual matrix has a suitably small difference or
sum of rows its entries are automatically ±2 by congruence and norm.
The only remaining case is deficit four with disjoint supports. -/
set_option maxHeartbeats 1800000 in
theorem fill_one {m n d : ℕ} (size : m + d = n) (lo : 1 ≤ d) (hi : d ≤ 6)
    (side : d = 6 → ∃ k : ℕ, n = 4*k ∧ Odd k ∧ ¬ 3 ∣ k)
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
    rcases (show d = 4 ∨ d = 5 ∨ d = 6 by omega) with rfl | rfl | rfl
    · exact four_disjoint A R kernel f idem mem (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega)
    · exact (five_pair R diag sy inner mod4 (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega)
        u₀ y (by omega)).elim
    · obtain ⟨p, hn, odd, triple⟩ := side rfl
      exact (six_pair hn odd triple R diag sy inner mod4 (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega) par f mem).elim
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
theorem keep_rows {n : ℕ} (div4 : 4 ∣ n) (d : ℕ) (hi : d ≤ 6)
    (side : d = 6 → ∃ k : ℕ, n = 4*k ∧ Odd k ∧ ¬ 3 ∣ k) {m : ℕ}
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
    obtain ⟨a, signs, dot⟩ := fill_one size (Nat.succ_pos d) hi side div4 A pm ortho
    let T : Matrix (Fin (m + 1)) (Fin n) ℤ :=
      Fin.cons (α := fun _ => Fin n → ℤ) a (fun i => A i)
    have top (z : Fin n) : T 0 z = a z := rfl
    have below (i : Fin m) (z : Fin n) : T i.succ z = A i z := by simp [T]
    suffices h : (∀ i j, T i j = 1 ∨ T i j = -1) ∧
        T * Tᵀ = (n:ℤ) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) by
      obtain ⟨H, σ, incl, signsH, gramH⟩ :=
        ih (by omega) (by intro hd; omega) (m := m + 1) (by omega) T h.1 h.2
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

theorem six_missing {p : ℕ} (odd : Odd p) (triple : ¬ 3 ∣ p) (big : 2 ≤ p)
    (A : Matrix (Fin (4*p - 6)) (Fin (4*p)) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = ((4*p:ℕ):ℤ) • (1 : Matrix (Fin (4*p - 6)) (Fin (4*p - 6)) ℤ)) :
    ∃ M, Hadamard.IsHadamard' (n := 4*p) M := by
  obtain ⟨H, _, _, signs, gram⟩ := keep_rows (dvd_mul_right 4 p) 6 le_rfl
    (fun _ => ⟨p, rfl, odd, triple⟩) (by omega) A pm ortho
  exact real_of_sign_gram (Fintype.card_fin _) H signs (by rw [Fintype.card_fin]; exact gram)

end Completion

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ k lo hc h4 h2 twin tower special spence _ hm h3 _
  have hk : 0 < k := by omega
  apply puncture hk
  by_cases small : k < 955
  · exact initial lo small hm h3 hc h4 h2
  by_cases prod : (∃ t w : ℕ, k = t*w ∧
      (t ∈ (({1,103,151,163,463,631} : Finset ℕ) ∪
      ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,
        35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,
        67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,99,
        101,105,107,111,113,115,117,119,123,125,129,131,133,135,137,141,
        143,145,147,153,155,159,161,165,169,171,175,177,183,185,189,195,
        209,257,401,513,641,1281,1353,1601,2049,2081} : Finset ℕ)) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1) ∧
      w ∈ (({1,35,47,59,65,67,83,93,109,127,153} : Finset ℕ) ∪
      ({3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,
        37,39,41,43,45,49,51,55,57,61,63,69,75,79,85,87,
        91,97,99,115,117,121,129,135,139,141,145,147,157,159,169,175,
        177,181,187,195,199,205,225,229,231,255,261,265,285,289,297,301,
        307,309,313,327,331,337,339,355,365,367,379,381,405,415,441,469,
        481,499,505,531,549,559,591,615,619,645,649,651,661,717,727,741,
        745,801,805,807,811} : Finset ℕ)))
  · obtain ⟨t,w,e,hT,hW⟩ := prod
    exact expanded hk e hT hW
  have result : ∃ A : Matrix (Fin (4*k - 6)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1 := by
    by_cases h5 : 5 ∣ k
    · exact h₁ k (by omega) hc h4 h2 twin tower special spence hm h3 h5 prod
    · exact h₂ k (by omega) hc h4 h2 twin tower special spence hm h3 h5 prod
  obtain ⟨A,pm,orth⟩ := result
  exact six_missing (p := k) (by rw [Nat.odd_iff]; omega) h3 (by omega) A pm orth

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
