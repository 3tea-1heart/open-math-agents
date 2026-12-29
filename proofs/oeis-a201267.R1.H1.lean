import OMAReductions.R_oeis_a201267_R1
import Mathlib.NumberTheory.Chebyshev

-- Step oeis-a201267.R1.H1: hypothesis H1 of reduction oeis-a201267.R1
-- Credit: @yxchen-leo

/-!
For every M ≥ 2, one of the first 3M-3 terms exceeds M.
The denominator is at least F(n+1), whereas a bound M on the first n
terms makes it divide lcm(1,…, M). Kummer's formula gives the explicit
upper bound 2 · 4^(M-2) on this lcm, with no asymptotic cutoff.

The determinant construction and lcm method build on the parent problem's
notes and the following work on related steps. We encode the sign by u − v
in the Euclidean induction and keep the extra Fibonacci index.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a201267.R1.H2.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/219551
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/213655
-/

namespace OMA.A201267Peaks
open OMA.S_oeis_a201267

lemma cf_next (s t : ℕ) (ht : 0 < t) : cf s t = s / t :: cf t (s % t) := by
  cases t with
  | zero => omega
  | succ t => rw [cf]

lemma cf_prepend (s t r : ℕ) (hr : r < t) : cf (r + t * s) t = s :: cf t r := by
  have ht : 0 < t := by omega
  rw [cf_next _ _ ht, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hr, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Both determinant signs are needed, since prepending a quotient reverses the sign.
Strict inequality keeps the new remainder below its divisor. -/
lemma neighbor (b a u v : ℕ) (hb : 0 < b) (ha : b ≤ a) (hc : Nat.Coprime a b)
    (huv : u + v = 1) :
    ∃ c d : ℕ, 0 < d ∧ (b < a → d < c) ∧
      (cf c d).length = (cf a b).length + 1 ∧ b * c + v = a * d + u := by
  induction b using Nat.strong_induction_on generalizing a u v with
  | h b ih =>
    have hrem := Nat.mod_lt a hb
    by_cases hz : a % b = 0
    · have h1 : b = 1 := by
        have h := hc.gcd_eq_one
        rwa [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hz)] at h
      subst b
      refine ⟨1 + 2 * (a - v), 2, by decide, by omega, ?_, by omega⟩
      rw [cf_prepend _ _ _ (by decide : 1 < 2)]
      simp [cf, hz]
    have hc' : Nat.Coprime b (a % b) := by
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec b a, Nat.gcd_comm]
      exact hc
    obtain ⟨c, d, hd, hlt, hlen, heq⟩ := ih (a % b) hrem b v u
      (by omega) hrem.le hc' (by omega)
    have hdc := hlt hrem
    have hq : 1 ≤ a / b := Nat.div_pos ha hb
    refine ⟨d + c * (a / b), c, by omega, ?_, ?_, ?_⟩
    · have h := Nat.mul_le_mul_left c hq
      omega
    · rw [cf_prepend _ _ _ hdc, cf_next a b hb, List.length_cons, List.length_cons, hlen]
    · calc
        b * (d + c * (a / b)) + v = b * d + v + b * (a / b) * c := by ring
        _ = (a % b + b * (a / b)) * c + u := by rw [← heq]; ring
        _ = a * c + u := by rw [Nat.mod_add_div]

/-- The upper neighbour is reached by adding the reciprocal of the product
of the two denominators. In particular the set used in st is nonempty. -/
lemma admissible (x : ℚ) (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ (cfQ (x + 1 / (k : ℚ))).length = (cfQ x).length + 1 := by
  have ha : (x.den : ℤ) ≤ x.num := by simpa using (Rat.le_iff _ _).mp hx
  have hb := x.den_pos
  obtain ⟨c, d, hd, _, hlen, he⟩ := neighbor x.den x.num.natAbs 1 0 hb (by omega) x.reduced rfl
  rw [add_zero] at he
  have hc : Nat.Coprime c d := by
    have h₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left c d) x.den
    have h₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right c d) x.num.natAbs
    rw [he] at h₁
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₂).mpr h₁)
  let y : ℚ := ⟨c, d, hd.ne', by simpa using hc⟩
  refine ⟨x.den * d, Nat.mul_pos hb hd, ?_⟩
  have hxy : x + 1 / ((x.den * d : ℕ) : ℚ) = y := by
    have he' : (x.den : ℚ) * c = (x.num : ℚ) * d + 1 := by
      have h : (x.den : ℤ) * c = x.num * d + 1 := by
        have hcast := congrArg (fun v : ℕ => (v : ℤ)) he
        simpa [Int.natAbs_of_nonneg (show 0 ≤ x.num by omega)] using hcast
      exact_mod_cast h
    have hy : (c : ℚ) / (d : ℚ) = y := by simpa [y] using Rat.num_div_den y
    have hxb : (x.den : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hdb : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    conv_lhs => lhs; rw [← Rat.num_div_den x]
    rw [← hy, Nat.cast_mul]
    field_simp
    linarith
  rw [hxy]
  exact hlen

lemma orbit (n : ℕ) :
    1 ≤ (st n).2 ∧ 1 ≤ (st n).1 ∧ (cfQ (st n).2).length = n + 1 := by
  induction n with
  | zero =>
    change (1 : ℚ) ≤ 1 ∧ (1 : ℕ) ≤ 1 ∧ (cf 1 1).length = 1
    simp [cf]
  | succ n ih =>
    obtain ⟨k, hk, hl⟩ := admissible _ ih.1
    rw [ih.2.2] at hl
    have h : {j : ℕ | 1 ≤ j ∧ (cfQ ((st n).2 + 1 / (j : ℚ))).length = n + 2}.Nonempty :=
      ⟨k, hk, hl⟩
    have hmem := Nat.sInf_mem h
    refine ⟨?_, hmem.1, hmem.2⟩
    change 1 ≤ (st n).2 + 1 / ((st (n + 1)).1 : ℚ)
    exact ih.1.trans (le_add_of_nonneg_right (by positivity))

/-- The terminal quotient of a nontrivial Euclidean expansion is at least two.
This gives the shifted Fibonacci lower bound at every positive denominator. -/
lemma fib_den (b a : ℕ) (hb : 0 < b) :
    Nat.fib ((cf a b).length + 1) ≤ b ∧
    (b < a → Nat.fib ((cf a b).length + 2) ≤ a) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rw [cf_next a b hb, List.length_cons]
    by_cases hz : a % b = 0
    · rw [hz, cf, List.length_nil]
      change 1 ≤ b ∧ (b < a → 2 ≤ a)
      omega
    have hrem := Nat.mod_lt a hb
    obtain ⟨h₁, h₂⟩ := ih (a % b) hrem b (by omega)
    have hl := h₂ hrem
    refine ⟨hl, fun hba => ?_⟩
    have hdiv := Nat.mul_le_mul_left b (Nat.div_pos hba.le hb)
    have heq := Nat.mod_add_div a b
    rw [Nat.fib_add_two (n := (cf b (a % b)).length + 1)]
    exact (Nat.add_le_add h₁ hl).trans (by omega)

/-- A prime power lost when the argument is halved produces a carry
in the corresponding binomial coefficient. -/
lemma lcm_split {n k : ℕ} (hn : 0 < n) (hk : k ≤ n - k) :
    Nat.lcmUpto n ∣ Nat.lcmUpto (n - k) * n.choose k := by
  have hkn : k ≤ n := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hkn))]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hkn),
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  by_cases h : p ^ p.log n ≤ n - k
  · exact Nat.le_add_right_of_le (Nat.le_log_of_pow_le hp.one_lt h)
  have hl := Nat.pow_log_le_self p hn.ne'
  have hpos : 0 < p.log n := by
    by_contra! he
    rw [show p.log n = 0 by omega, pow_zero] at h
    omega
  have hprev : p.log n - 1 ≤ p.log (n - k) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hh := Nat.mul_le_mul_left (p ^ (p.log n - 1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel hpos] at hh
    omega
  have hc : 0 < (n.choose k).factorization p := by
    rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _), Finset.card_pos]
    refine ⟨p.log n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, by omega⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (show k < p ^ p.log n by omega),
      Nat.mod_eq_of_lt (by omega : n - k < p ^ p.log n)]
    omega
  omega

/-- For every M ≥ 2, lcm(1,…, M) ≤ 2 · 4^(M-2). -/
lemma lcm_bound (m : ℕ) : Nat.lcmUpto (m + 2) ≤ 2 * 4 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      apply Nat.le_of_dvd (by decide)
      apply Finset.lcm_dvd
      intro d hd
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> decide
    | succ m =>
      let k := m + 1 - m / 2
      have h := lcm_split (n := m + 3) (k := k) (by omega) (by unfold k; omega)
      rw [show m + 3 - k = m / 2 + 2 by unfold k; omega] at h
      have hpos := Nat.choose_pos (show k ≤ m + 3 by unfold k; omega)
      refine (Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos _) hpos) h).trans ?_
      refine (Nat.mul_le_mul (ih (m / 2) (by omega)) (Nat.choose_succ_le_two_pow (m + 2) k)).trans ?_
      rw [show 4 = (2:ℕ)^2 by decide, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Three more places multiply this Fibonacci lower bound by at least four. -/
lemma fib_blocks (m : ℕ) : 2 * 4 ^ m < Nat.fib (3 * m + 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hg (t : ℕ) : 4 * Nat.fib (t + 2) ≤ Nat.fib (t + 5) := by
      have ho := Nat.fib_mono (show t ≤ t + 1 by omega)
      have h0 := Nat.fib_add_two (n := t)
      have h1 := Nat.fib_add_two (n := t + 1)
      have h2 := Nat.fib_add_two (n := t + 2)
      have h3 := Nat.fib_add_two (n := t + 3)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
      omega
    rw [pow_succ, ← mul_assoc, show 3 * (m + 1) + 4 = (3 * m + 2) + 5 by omega]
    have h := hg (3 * m + 2)
    rw [show 3 * m + 2 + 2 = 3 * m + 4 by omega] at h
    omega

/-- Every common multiple of the first n+1 terms clears the sum. -/
lemma clears {D n : ℕ} (h : ∀ i ≤ n, (st i).1 ∣ D) : (st n).2.den ∣ D := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    have hs : (st (n + 1)).2 = (st n).2 + 1 / ((st (n + 1)).1 : ℚ) := rfl
    have hp := (orbit (n + 1)).2.1
    rw [hs]
    refine (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (ih fun i hi => h i (by omega)) ?_)
    rw [one_div, Rat.inv_natCast_den, if_neg (by omega)]
    exact h _ le_rfl

/-- With M = m+2, one of the first 3M-3 terms exceeds M. -/
theorem prefix_peak (m : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 3 * m + 3 ∧ m + 2 < a n := by
  by_contra! h
  let t := 3 * m + 2
  have hd : (st t).2.den ∣ Nat.lcmUpto (m + 2) := by
    apply clears
    intro i hi
    have hu : (st i).1 ≤ m + 2 := h (i + 1) (by omega) (by unfold t at hi; omega)
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(orbit i).2.1, hu⟩)
  have hl : Nat.fib ((cfQ (st t).2).length + 1) ≤ (st t).2.den :=
    (fib_den _ _ (st t).2.den_pos).1
  rw [(orbit t).2.2] at hl
  exact (fib_blocks m).not_ge (hl.trans ((Nat.le_of_dvd (Nat.lcmUpto_pos _) hd).trans (lcm_bound m)))

end OMA.A201267Peaks

theorem OMA.solution : OMA.R_oeis_a201267_R1.H1 := by
  intro M
  obtain ⟨n, hn, _, ha⟩ := OMA.A201267Peaks.prefix_peak M
  exact ⟨n, hn, by omega⟩
