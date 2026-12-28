import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1

-- Source: https://oeis.org/A249609
-- Credit: @PythonProgrammer77
-- Reuses my digit-parity argument from PR #390741.

-- Specification: number of ones in the low k bits, with zero padding.
private def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x % 2 + ones k (x/2)

private theorem ones_digits (k x : ℕ) (h : x < 2^k) :
    ones k x = (Nat.digits 2 x).count 1 := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    simp [this, ones]
  | succ k ih =>
    rw [pow_succ] at h
    rw [ones, ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h)]
    by_cases hx : x = 0
    · simp [hx]
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hx)]
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e, add_comm]

private theorem ones_append (a b x : ℕ) :
    ones (a+b) x = ones a x + ones b (x / 2^a) := by
  induction a generalizing x with
  | zero => simp [ones]
  | succ a ih =>
    rw [Nat.succ_add, ones, ih, ones, Nat.div_div_eq_div_mul, pow_succ', add_assoc]

private theorem ones_xor (k x y : ℕ) :
    ones k (x ^^^ y) % 2 = (ones k x + ones k y) % 2 := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [ones, Nat.xor_mod_two_eq, Nat.xor_div_two, ones, ones]
    have := ih (x/2) (y/2)
    omega

-- Fold the two halves together. Upper bits are immaterial at the next level.
private def fold : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | k+1, x => fold k (x ^^^ (x >>> (2^k)))

private theorem fold_spec (k x : ℕ) : fold k x = ones (2^k) x % 2 := by
  induction k generalizing x with
  | zero => simp [fold, ones]
  | succ k ih =>
    rw [fold, ih, ones_xor, Nat.shiftRight_eq_div_pow, pow_succ, mul_two, ones_append]

private theorem by_folds (n i k : ℕ)
    (hsize : (n.descFactorial i / i.factorial) >>> (2^k) = 0)
    (hpar : fold k (n.descFactorial i / i.factorial) = 0) :
    OeisA249609.isEvil (n.choose i) = true := by
  -- Test the width by discarding low bits, avoiding the enormous upper bound.
  rw [Nat.shiftRight_eq_div_pow] at hsize
  have hlt : n.descFactorial i / i.factorial < 2^(2^k) := by
    exact (Nat.div_eq_zero_iff.mp hsize).resolve_left (by positivity)
  rw [fold_spec, ones_digits _ _ hlt] at hpar
  unfold OeisA249609.isEvil
  rw [Nat.choose_eq_descFactorial_div_factorial, hpar]
  rfl

private def row := 2^738281

-- For q = 227 use index 26, with room for 2^25 binary digits.
private theorem witness : OeisA249609.isEvil (row.choose 26) = true :=
  by_folds row 26 25 (by decide +kernel) (by decide +kernel)

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro q hq hm
  rw [Nat.mod_eq_of_lt (by omega : q < 9450)] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have eq : q = 227 := by omega
  subst q
  rw [show 3240 * 227 + 2801 = (738281 : ℕ) by decide]
  change ∃ k ∈ List.range' 1 row, OeisA249609.isEvil (row.choose k) = true
  refine ⟨26, List.mem_range'.mpr ⟨25, ?_, rfl⟩, witness⟩
  decide +kernel
