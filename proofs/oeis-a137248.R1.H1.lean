import OMAReductions.R_oeis_a137248_R1

-- Credit: @ckpxgfnksd-max
-- Source: https://oeis.org/A137248, digit-product step of #226634.

namespace DigitProduct

private lemma cube_le (l : List ℕ) (digits : ∀ d ∈ l, d < 10) :
    l.prod ^ 3 ≤ 3 ^ l.sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have h := digits d (.head _)
    have hd : d ^ 3 ≤ 3 ^ d := by interval_cases d <;> decide
    rw [List.prod_cons, List.sum_cons, mul_pow, pow_add]
    exact Nat.mul_le_mul hd (ih (fun t ht => digits t (.tail _ ht)))

/-- Among the excluded digits, 5 has the largest ratio d³ / 3^d. -/
theorem excluded (l : List ℕ) (digits : ∀ d ∈ l, d < 10)
    (bad : ∃ d ∈ l, d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4) :
    243 * l.prod ^ 3 ≤ 125 * 3 ^ l.sum := by
  obtain ⟨d,hd,h2,h3,h4⟩ := bad
  have h := digits d hd
  have loss : 243 * d ^ 3 ≤ 125 * 3 ^ d := by
    interval_cases d <;> first | decide | contradiction
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hd
  have rest : (a ++ b).prod ^ 3 ≤ 3 ^ (a ++ b).sum := by
    apply cube_le
    intro t ht
    apply digits
    simp only [List.mem_append, List.mem_cons] at ht ⊢
    tauto
  have bound := Nat.mul_le_mul loss rest
  simp only [List.prod_append, List.prod_cons, List.sum_append, List.sum_cons, mul_pow,
    pow_add] at bound ⊢
  convert bound using 1 <;> ring

/-- Each 2 contributes a factor 8/9, and each 4 contributes its square. -/
theorem restricted (l : List ℕ) (good : ∀ d ∈ l, d = 2 ∨ d = 3 ∨ d = 4) :
    9 ^ (l.count 2 + 2 * l.count 4) * l.prod ^ 3 =
      8 ^ (l.count 2 + 2 * l.count 4) * 3 ^ l.sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    specialize ih (fun t ht => good t (.tail _ ht))
    have step {i : ℕ} (count : (d :: l).count 2 + 2 * (d :: l).count 4 =
        i + (l.count 2 + 2 * l.count 4)) (hd : 9 ^ i * d ^ 3 = 8 ^ i * 3 ^ d) :
        9 ^ ((d :: l).count 2 + 2 * (d :: l).count 4) * (d :: l).prod ^ 3 =
          8 ^ ((d :: l).count 2 + 2 * (d :: l).count 4) * 3 ^ (d :: l).sum := by
      rw [count, List.prod_cons, List.sum_cons, mul_pow, pow_add, pow_add, pow_add]
      convert congrArg₂ (· * ·) hd ih using 1 <;> ring
    rcases good d (.head _) with rfl | rfl | rfl
    · exact step (i := 1) (by simp; omega) (by decide)
    · exact step (i := 0) (by simp) (by decide)
    · exact step (i := 2) (by simp; omega) (by decide)

end DigitProduct

theorem OMA.solution : OMA.R_oeis_a137248_R1.H1 := by
  intro q r digits bad good limit same
  have bound := DigitProduct.excluded q digits bad
  rw [same] at bound
  have exactRatio := DigitProduct.restricted r good
  let t := r.count 2 + 2 * r.count 4
  have gap : 9 ^ t * 125 < 243 * 8 ^ t := by
    change t ≤ 5 at limit
    interval_cases t <;> decide
  have h : 9 ^ t * 243 * q.prod ^ 3 < 9 ^ t * 243 * r.prod ^ 3 := by
    calc
      _ = 9 ^ t * (243 * q.prod ^ 3) := by ring
      _ ≤ 9 ^ t * (125 * 3 ^ r.sum) := Nat.mul_le_mul_left _ bound
      _ = 9 ^ t * 125 * 3 ^ r.sum := by ring
      _ < 243 * 8 ^ t * 3 ^ r.sum := Nat.mul_lt_mul_of_pos_right gap (by positivity)
      _ = 243 * (8 ^ t * 3 ^ r.sum) := by ring
      _ = 243 * (9 ^ t * r.prod ^ 3) := congrArg (243 * ·) exactRatio.symm
      _ = _ := by ring
  exact lt_of_not_ge fun le => h.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3))
