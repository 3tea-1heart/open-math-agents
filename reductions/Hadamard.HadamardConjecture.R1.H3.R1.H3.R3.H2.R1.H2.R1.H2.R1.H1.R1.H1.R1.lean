import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @oskarssarns

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Matrix Finset
open scoped Matrix
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1 (fast_matrix)
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1

/- The prime indices in this branch are coprime to three. So one
can leave six rows out and apply the residual Gram completion
argument from PR 370567. A different sufficient certificate consists
of four cyclic sign sequences. For these we only need an upper bound
on half the nonzero correlations and a lower bound on total energy.
For a border the prescribed row sums already determine that energy.

The remaining cases distinguish the two nonzero residues modulo 3.
They exclude the three indices certified below. When k is 1 modulo 3
the candidate 4k-1 is divisible by 3. When k is 2 modulo 3 it is 2k-1
that is divisible by 3. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370444
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355355
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370567
-- Source: https://thesis.caltech.edu/2899/ (Verheiden, stronger general completion theorem)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H3.lean#L3540-L3618 (via LTS Wiki)

def H1 : Prop :=
  ∀ k : ℕ, 659 ≤ k → k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 1259 →
    k % 8 = 3 → k % 3 = 1 →
    (∃ (n : ℕ) (b : Bool) (f : Fin 4 → Fin n → ℤ),
      k = n + (if b then 1 else 0) ∧
      (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (∀ s : Fin n, 0 < s.val → 2 * s.val ≤ n →
        (∑ i, ∑ x, f i x * f i (x+s)) ≤ if b then -4 else 0) ∧
      4 * (n:ℤ) + (n-1:ℤ) * (if b then -4 else 0) ≤ ∑ i, (∑ x, f i x)^2 ∧
      (b = true → ∀ i : Fin 4, (∑ x, f i x) = if i = 3 then 2 else 0)) ∨
    ∃ A : Matrix (Fin (4*k - 6)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1

def H2 : Prop :=
  ∀ k : ℕ, 659 ≤ k → k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 1259 →
    k % 8 = 3 → k % 3 = 2 →
    (∃ (n : ℕ) (b : Bool) (f : Fin 4 → Fin n → ℤ),
      k = n + (if b then 1 else 0) ∧
      (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (∀ s : Fin n, 0 < s.val → 2 * s.val ≤ n →
        (∑ i, ∑ x, f i x * f i (x+s)) ≤ if b then -4 else 0) ∧
      4 * (n:ℤ) + (n-1:ℤ) * (if b then -4 else 0) ≤ ∑ i, (∑ x, f i x)^2 ∧
      (b = true → ∀ i : Fin 4, (∑ x, f i x) = if i = 3 then 2 else 0)) ∨
    ∃ A : Matrix (Fin (4*k - 6)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1

/-- Keep any initial set of columns, transposed into integer rows. -/
theorem take_rows {m n : ℕ} (size : m ≤ n)
    (H : ∃ M, Hadamard.IsHadamard' (n := n) M) :
    ∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = (n:ℤ) • 1 := by
  obtain ⟨M, signs, gram⟩ := H
  let e := Fin.castLE size
  let A : Matrix (Fin m) (Fin n) ℤ := fun i j => if M j (e i) = 1 then 1 else -1
  have cast (i j) : (A i j : ℝ) = M j (e i) := by
    have h := signs j (e i)
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h <;> norm_num [A, h]
  refine ⟨A, fun i j => by dsimp [A]; split <;> simp, ?_⟩
  ext i j
  have h := congrFun (congrFun gram (e i)) (e j)
  have he : e i = e j ↔ i = j :=
    ⟨fun h => Fin.ext (congrArg (fun z : Fin n => z.val) h), congrArg e⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.natCast_apply, he] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  simp only [cast]
  simpa only [Nat.cast_ite, Nat.cast_zero] using h

/-- The sum over all cyclic shifts is the sum of the four squared
row sums. A one-sided test and the total therefore force equality
at every shift. The test only needs one representative of each pair. -/
theorem energy_test {n : ℕ} [NeZero n] (border : Bool)
    (f : Fin 4 → Fin n → ℤ) (pm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (cap : ∀ s : Fin n, 0 < s.val → 2 * s.val ≤ n →
      (∑ i, ∑ x, f i x * f i (x+s)) ≤ if border then -4 else 0)
    (mass : 4 * (n:ℤ) + (n-1:ℤ) * (if border then -4 else 0) ≤
      ∑ i, (∑ x, f i x)^2)
    (sums : border = true → ∀ i : Fin 4, (∑ x, f i x) = if i = 3 then 2 else 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (n + if border then 1 else 0)) M := by
  let c (s : Fin n) := ∑ i, ∑ x, f i x * f i (x+s)
  let a : ℤ := if border then -4 else 0
  let d (s : Fin n) : ℤ := a + if s = 0 then 4*(n:ℤ) - a else 0
  have upper (s) : c s ≤ d s := by
    by_cases zero : s = 0
    · subst s
      have unit (i x) : f i x * f i x = 1 := by
        rcases pm i x with h | h <;> simp [h]
      simp [c, unit, d]
    · simpa only [d, if_neg zero, add_zero] using
        half_period f (fun u => u ≤ a) cap s zero
  have square (i : Fin 4) :
      ∑ s, ∑ x, f i x * f i (x+s) = (∑ x, f i x)^2 := by
    rw [sum_comm, sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    exact congrArg (fun y => f i x * y) (Equiv.sum_comp (Equiv.addLeft x) (f i))
  have total : ∑ s, d s ≤ ∑ s, c s := by
    unfold c d
    rw [sum_comm (f := fun s i => ∑ x, f i x * f i (x+s))]
    simp only [square, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_ite_eq', mem_univ, if_true]
    change (n:ℤ) * a + (4 * (n:ℤ) - a) ≤ _
    rw [show (n:ℤ) * a + (4 * (n:ℤ) - a) = 4 * (n:ℤ) + (n-1:ℤ)*a by ring]
    exact mass
  have eq (s) : c s = d s := by
    refine le_antisymm (upper s) (le_of_not_gt fun h => ?_)
    exact (not_lt_of_ge total) (sum_lt_sum (fun t _ => upper t) ⟨s, mem_univ s, h⟩)
  suffices H : ∃ M, Hadamard.IsHadamard' (n := 4 * (Fintype.card (Fin n) +
      if border then 1 else 0)) M by rwa [Fintype.card_fin] at H
  refine four_blocks border (f 0) (f 1) (f 2) (f 3)
    (fun x => ⟨pm 0 x, pm 1 x, pm 2 x, pm 3 x⟩) ?_ ?_
  · intro s hs
    simpa [c, d, hs, Fin.sum_univ_four, a] using eq s
  · intro hb
    exact ⟨by simpa using sums hb 0, by simpa using sums hb 1,
      by simpa using sums hb 2, by simpa using sums hb 3⟩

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

-- Source: https://math74.com/Hadamard/Data/B-sequences.txt (B(522,1), MiddletownBooks)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4400000 in
theorem order2092 : ∃ M, Hadamard.IsHadamard' (n := 2092) M :=
  fast_matrix (n := 522) (by decide) true
    ![0x2b491217db76328442ec3194f6dcaedb19fa4f91bb82fe4dae89754f54743a21899181025daa4249bc3a1e9df8403660a1b60c373ebef195596c35e469bcb17dee2,
      0x2534f5ca9399c6ab9077c7f6492d0d19260251ef385e16ea66beae402277a7892455b8d353de00d605c568f020cac0e35ea6b377114ff2eafab36d4ba7d56376188,
      0x2d3267ce2e70cdc9e8f94b70cc15a87a5c167dff1b5c0f0a11dccd5e2ad1a5cca47d90bf1dd0d657dd65efc0528058315b3633d8614720ee29b2bc8287ef1c6a012,
      0x348e3168ada109301f8505a69b103df72cb560e1c47a2edef9bd2542c1c76a7d12b977cc508fd031fce207b7b7d961374dd3913911ac58843e319d513b9bfc14597]
    (by decide +kernel) (by decide +kernel)

-- Source: https://math74.com/Hadamard/Data/A-sequences.txt (A(571), Kishan Kumar)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4400000 in
theorem order2284 : ∃ M, Hadamard.IsHadamard' (n := 2284) M :=
  fast_matrix (n := 571) (by decide) false
    ![0x4756ee955305d3d0e5a05fec39a634ecc7cdfb8e1d358185d1284192e1da87c32d915b1c0420a08df81c769804e12ab59ca8893aec63359404ef5b627d985ba1c2dc2c2dcd700d2,
      0x6420266aadfcb0ad9a3563acba3a7871c4cd1318ed8060eb9d3ca9eaa9b1b3fe25ba000404c2d3c8f6474846bca7203c17ed4860d40652bb230057b8d16cd1b172d5e67e7f8ae7a,
      0x25416e38156eedf00d44c45fbddbede6cdf62702e2bb410d52ba28c7308383c9f4e08a6ee271d93d20bb00fd785075f525a0c558984a9697ab5625c71f3ce01bf3827004d252ba0,
      0x43927a058d3f9bb0d8b6f351585b5cdaf1131aa4c614cac170166a6291738c299dc2a88d0929fc1da40f1fd9db49d8a6225981f582ef64db8d2cba200f33a9679b4a922df41eb6]
    (by decide +kernel) (by simp)

-- Source: https://math74.com/Hadamard/Data/B-sequences.txt (B(1258,1))
-- Source: https://doi.org/10.5281/zenodo.25303706 (Yuriy Matveev)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4400000 in
theorem order5036 : ∃ M, Hadamard.IsHadamard' (n := 5036) M :=
  fast_matrix (n := 1258) (by decide) true
    ![0x325f6d879398d9776b5b7ac0318c17010d9e64fa883c36ac3c96a554dda668e7c5ca225fe5644e7584c5337952eecd2bb59c7d4570e0d0fe6f57765f68bf27f00c70deb0f7a0146ce362b090ec4c47a41e11b1f89849a5a42d40c3c4e13215c4eb9e047804ad149183bea72baab57d99489aeadf496f3d613e8352ffa264c6982d2446814523f3e578718661ff84edfcfceb138d4a99525fbe25ec18360,
      0x1841c64e4f6112ad9234acb913c7bebd8dab09d7278a91e96d380875f15714b806692428a177e968fd30a002f82cd2887e59638d82425aa9a6f2e5b8d309d8a410374682b0beb0a7aaafc6e3f84fcc149a9a91f6fe79baf54b40c7390e8c5c8074ef72bffe1288b591d479d150b9d45af62d2f7e27c0388d3af8031a133fd53f88039f76f6f0bdf8a16d8976979037cbc1a28d331e65fc57cda74aac897,
      0x1a55ce85db45e449537154a8ab76d8299266866e3cbe332fc4404cd36d8e94585e294add61d9c4595bf30513f0119ed8576b20e57d8de07b2f445766ce89a9926e17a6fb2f0595c5eeb443067098a0470bdcd8eca3ea1c76d6d85cfbda8037c174557cdbda4047f1e72c1f82af0131157b22b0707d5320b499196983a950f341de41118a79ba9b6067b4ec74c631ebb87bfadbdb6f2ad808462825ffb8f,
      0x382cdcd46529ab542e0c533c93dcc56bb372473dbce69ac364ae6def68c3de2cf3762aed3feb81076c5e27d5a49464420c987294563156f395183edbdf383bceb8a46b40a8d7965d38c6316298017388303be28393ffe0b2b14fcf289cd844c25b98342ae4c9d7a7b8ec42e1f1355360a201b42fbb3a02154f69d9ac6f1316d87057e2e0100215aadba9d339e21cf47b76c0cdf3db79109f9d785768473]
    (by decide +kernel) (by decide +kernel)

/- Only two indices require new certificates before 659. -/
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem prime_gap : ∀ i : Fin 659, 500 ≤ i.val → i.val.Prime → i.val % 8 = 3 →
    i.val ≠ 643 → ¬ IsPrimePow (4*i.val - 1) → ¬ IsPrimePow (2*i.val - 1) →
    i.val = 523 ∨ i.val = 571 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ k low hp h4 h2 twin tower special spence h643 h8
  apply take_rows (Nat.sub_le _ _)
  by_cases small : k < 659
  · have cases : k = 523 ∨ k = 571 := prime_gap ⟨k,small⟩ low hp h8 h643 h4 h2
    rcases cases with rfl | rfl
    · exact order2092
    · exact order2284
  by_cases h : k = 1259
  · subst k
    exact order5036
  have third : ¬ 3 ∣ k := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  have result : (∃ (n : ℕ) (b : Bool) (f : Fin 4 → Fin n → ℤ),
      k = n + (if b then 1 else 0) ∧
      (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (∀ s : Fin n, 0 < s.val → 2 * s.val ≤ n →
        (∑ i, ∑ x, f i x * f i (x+s)) ≤ if b then -4 else 0) ∧
      4 * (n:ℤ) + (n-1:ℤ) * (if b then -4 else 0) ≤ ∑ i, (∑ x, f i x)^2 ∧
      (b = true → ∀ i : Fin 4, (∑ x, f i x) = if i = 3 then 2 else 0)) ∨
    ∃ A : Matrix (Fin (4*k - 6)) (Fin (4*k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = ((4*k:ℕ):ℤ) • 1 := by
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with e | e
    · exact h₁ k (by omega) hp h4 h2 twin tower special spence h h8 e
    · exact h₂ k (by omega) hp h4 h2 twin tower special spence h h8 e
  rcases result with ⟨n,b,f,eq,pm,cap,mass,sums⟩ | ⟨A,pm,gram⟩
  · have : NeZero n := ⟨by split at eq <;> omega⟩
    rw [eq]
    exact energy_test b f pm cap mass sums
  · exact six_missing (p := k) (by rw [Nat.odd_iff]; omega) third (by omega) A pm gram

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
