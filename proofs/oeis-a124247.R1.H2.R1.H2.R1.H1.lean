import OMAReductions.R_oeis_a124247_R1_H2_R1_H2_R1

/-!
OEIS A124247 by Sudharsan Rajendiran. The second interval for the
class 3 (mod 4) in @walterreade's reductions.

In each row a sign chooses one endpoint. A nonzero witness is a proper
divisor. A zero invokes the contrapositive of Fermat's little theorem.
This includes the two rows 995 and 1019 where testing the lower
endpoint alone with base 2 would be inconclusive.

The earlier block by @bdolan02 (following @justinehler) uses the same
two tests. Here we propagate the double factorial between successive
rows, and compute the power remainder in radix four.
-/
namespace OddEndpoints

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a124247.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @bdolan02 for dfDown, dfDown_eq, dfDown_odd
private def dfDown : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | hi, k + 1, acc => dfDown (hi - 1) k (acc * (2 * hi + 1))

private theorem dfDown_eq (hi k acc : ℕ) (h : k ≤ hi) :
    dfDown hi k acc * Nat.doubleFactorial (2 * (hi - k) + 1) =
      acc * Nat.doubleFactorial (2 * hi + 1) := by
  induction k generalizing hi acc with
  | zero => simp [dfDown]
  | succ k ih =>
    simp only [dfDown]
    have hih := ih (hi - 1) (acc * (2 * hi + 1)) (by omega)
    have hsub : hi - 1 - k = hi - (k + 1) := by omega
    rw [hsub] at hih
    rw [hih, mul_assoc]
    congr 1
    have hhi : 2 * hi + 1 = (2 * (hi - 1) + 1) + 2 := by omega
    rw [hhi, Nat.doubleFactorial_add_two]

private theorem dfDown_odd {n : ℕ} (ho : n % 2 = 1) :
    dfDown (n / 2) (n / 2) 1 = Nat.doubleFactorial n := by
  have h := dfDown_eq (n / 2) (n / 2) 1 le_rfl
  have hsub : n / 2 - n / 2 = 0 := Nat.sub_self _
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [hsub, heq] at h
  simpa [Nat.doubleFactorial] using h

private def rem2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, e, m => ((rem2 f (e / 4) m) ^ 4 * 2 ^ (e % 4)) % m

private theorem rem2_eq (f e m : ℕ) (he : e < 4 ^ f) :
    rem2 f e m = 2 ^ e % m := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, rem2]
  | succ f ih =>
    rw [pow_succ] at he
    rw [rem2, ih (e / 4) (by omega)]
    have aux : ∀ a b : ℕ, ((a % m) ^ 4 * b) % m = (a ^ 4 * b) % m := by
      intro a b
      exact ((Nat.mod_modEq a m).pow 4).mul_right b
    rw [aux, ← pow_mul, ← pow_add, show e / 4 * 4 + e % 4 = e by omega]

private def test (v q : ℕ) : Bool :=
  if q = 0 then
    decide (v % 2 = 1) && decide (v - 1 < 4 ^ 2850) && decide (rem2 2850 (v - 1) v ≠ 1)
  else decide (1 < q) && decide (q < v) && decide (v % q = 0)

private theorem test_sound (v q : ℕ) (h : test v q = true) : ¬ v.Prime := by
  intro hp
  unfold test at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h.1.1)
    have hflt := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at hflt
    apply h.2
    rw [rem2_eq _ _ _ h.1.2]
    exact Eq.trans hflt (Nat.mod_eq_of_lt hp.one_lt)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h.2) with rfl | rfl <;> omega

private def block : List (Bool × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (plus, q) :: tail, n, d =>
    test (if plus then d + 8 else d - 8) q &&
    block tail (n + 4) ((n + 4) * ((n + 2) * d))

private theorem sound (rows : List (Bool × ℕ)) (a : ℕ)
    (h : block rows a (Nat.doubleFactorial a) = true)
    (j : ℕ) (hj : j < rows.length) :
    ¬ OMA.S_oeis_a124247.InSeq (a + 4 * j) := by
  induction rows generalizing a j with
  | nil => simp at hj
  | cons row rows ih =>
    rcases row with ⟨plus,q⟩
    rw [block, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [mul_zero, add_zero]
      intro hp
      apply test_sound _ _ h.1
      split
      · exact hp.2.1
      · exact hp.1
    | succ j =>
      rw [show a + 4 * (j + 1) = a + 4 + 4 * j by omega]
      apply ih (a + 4) _ j (by simpa using hj)
      rw [show a + 4 = a + 2 + 2 by omega, Nat.doubleFactorial_add_two,
        Nat.doubleFactorial_add_two]
      exact h.2

private def rows647 : List (Bool × ℕ) :=
  [(true, 3769), (true, 289063), (false, 0), (false, 1021), (true, 7703),
   (false, 0), (false, 326539), (true, 24623), (false, 43889), (false, 1907),
   (true, 1051), (false, 971), (true, 15173), (true, 2473), (true, 757),
   (false, 1777), (false, 174431), (true, 1070309), (false, 13523), (true, 3242549)]

private theorem ok647 : block rows647 647 (Nat.doubleFactorial 647) = true := by
  rw [← dfDown_odd (n := 647) (by decide)]
  decide +kernel

private def rows727 : List (Bool × ℕ) :=
  [(false, 0), (false, 4897601), (false, 0), (true, 2711), (false, 75479),
   (true, 2819), (false, 929), (false, 678883), (true, 305441), (true, 445339),
   (false, 11052199), (false, 0), (true, 1229), (false, 1427), (false, 827),
   (true, 1109), (false, 1399), (true, 3057949), (true, 971), (false, 0)]

private theorem ok727 : block rows727 727 (Nat.doubleFactorial 727) = true := by
  rw [← dfDown_odd (n := 727) (by decide)]
  decide +kernel

private def rows807 : List (Bool × ℕ) :=
  [(true, 1409), (false, 78179), (false, 368153), (false, 199403), (true, 1559),
   (false, 1427), (false, 10301267), (false, 19759), (false, 53917), (false, 0),
   (true, 1531), (true, 5857), (false, 35863), (false, 0), (false, 2237),
   (true, 1217), (true, 27779), (true, 1753), (true, 65203), (false, 0)]

private theorem ok807 : block rows807 807 (Nat.doubleFactorial 807) = true := by
  rw [← dfDown_odd (n := 807) (by decide)]
  decide +kernel

private def rows887 : List (Bool × ℕ) :=
  [(false, 0), (true, 5501), (true, 1009), (false, 16339), (true, 42703),
   (false, 1451), (true, 9871), (true, 285599), (true, 5763827), (true, 765767),
   (true, 726599), (false, 46447), (false, 9092011), (false, 2999), (false, 23593151),
   (false, 1069), (false, 0), (false, 1231), (true, 5569), (false, 1287197)]

private theorem ok887 : block rows887 887 (Nat.doubleFactorial 887) = true := by
  rw [← dfDown_odd (n := 887) (by decide)]
  decide +kernel

private def rows967 : List (Bool × ℕ) :=
  [(false, 1433), (false, 0), (false, 3391), (false, 991), (false, 1777),
   (false, 8377), (false, 0), (true, 0), (false, 181039), (true, 34483),
   (true, 21977), (true, 2909), (true, 1481), (true, 0), (false, 213029),
   (true, 19259171), (true, 1699), (false, 44497), (false, 8069), (false, 0)]

private theorem ok967 : block rows967 967 (Nat.doubleFactorial 967) = true := by
  rw [← dfDown_odd (n := 967) (by decide)]
  decide +kernel

private def rows1047 : List (Bool × ℕ) :=
  [(false, 5077), (false, 12519041), (false, 4937), (false, 307543), (false, 0),
   (false, 0), (false, 0), (false, 0), (false, 3943), (true, 2347),
   (true, 1451), (true, 441913), (false, 2131), (false, 162209), (true, 2371),
   (true, 11933), (true, 249737), (false, 0), (true, 1429), (false, 23879)]

private theorem ok1047 : block rows1047 1047 (Nat.doubleFactorial 1047) = true := by
  rw [← dfDown_odd (n := 1047) (by decide)]
  decide +kernel

private def rows1127 : List (Bool × ℕ) :=
  [(true, 306781), (true, 50587), (false, 3767), (true, 91583), (false, 66587),
   (false, 0), (true, 1409), (false, 0), (true, 12354821), (true, 65381),
   (false, 366907), (false, 0), (false, 0), (true, 134401), (false, 2707),
   (false, 764051), (true, 18041), (false, 0), (true, 2017), (true, 29297)]

private theorem ok1127 : block rows1127 1127 (Nat.doubleFactorial 1127) = true := by
  rw [← dfDown_odd (n := 1127) (by decide)]
  decide +kernel

private def rows1207 : List (Bool × ℕ) :=
  [(true, 1854791), (true, 3989), (false, 1987), (false, 30517), (false, 0),
   (false, 0), (false, 2357), (false, 6317), (true, 20458453), (false, 854257),
   (true, 5413), (false, 0), (false, 0), (false, 0), (false, 1861),
   (true, 13591), (false, 0), (false, 5791), (true, 4157), (false, 1429)]

private theorem ok1207 : block rows1207 1207 (Nat.doubleFactorial 1207) = true := by
  rw [← dfDown_odd (n := 1207) (by decide)]
  decide +kernel


theorem exclude (n : ℕ) (lo : 643 < n) (hi : n ≤ 1286) (hm : n % 4 = 3) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases b647 : n < 727
  · have h := sound rows647 647 ok647 ((n - 647) / 4) (by change _ < 20; omega)
    rwa [show 647 + 4 * ((n - 647) / 4) = n by omega] at h
  by_cases b727 : n < 807
  · have h := sound rows727 727 ok727 ((n - 727) / 4) (by change _ < 20; omega)
    rwa [show 727 + 4 * ((n - 727) / 4) = n by omega] at h
  by_cases b807 : n < 887
  · have h := sound rows807 807 ok807 ((n - 807) / 4) (by change _ < 20; omega)
    rwa [show 807 + 4 * ((n - 807) / 4) = n by omega] at h
  by_cases b887 : n < 967
  · have h := sound rows887 887 ok887 ((n - 887) / 4) (by change _ < 20; omega)
    rwa [show 887 + 4 * ((n - 887) / 4) = n by omega] at h
  by_cases b967 : n < 1047
  · have h := sound rows967 967 ok967 ((n - 967) / 4) (by change _ < 20; omega)
    rwa [show 967 + 4 * ((n - 967) / 4) = n by omega] at h
  by_cases b1047 : n < 1127
  · have h := sound rows1047 1047 ok1047 ((n - 1047) / 4) (by change _ < 20; omega)
    rwa [show 1047 + 4 * ((n - 1047) / 4) = n by omega] at h
  by_cases b1127 : n < 1207
  · have h := sound rows1127 1127 ok1127 ((n - 1127) / 4) (by change _ < 20; omega)
    rwa [show 1127 + 4 * ((n - 1127) / 4) = n by omega] at h
  have h := sound rows1207 1207 ok1207 ((n - 1207) / 4) (by change _ < 20; omega)
  rwa [show 1207 + 4 * ((n - 1207) / 4) = n by omega] at h

end OddEndpoints

theorem OMA.solution : OMA.R_oeis_a124247_R1_H2_R1_H2_R1.H1 :=
  OddEndpoints.exclude
