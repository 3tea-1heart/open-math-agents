import OMAReductions.R_oeis_a356751_R2

-- Reduction oeis-a356751.R2.H2.R2 of step oeis-a356751.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a356751_R2_H2_R2

/- A356751, the tail beyond 377. Marco Ripà, https://oeis.org/A356751.
Credit: @JeremyDevs for the statement, @MBimrose for the parent reduction.
The local test is adapted from @para1lel, with @ivillar for Mertens I.
The extension to a general threshold builds on our A356756 work at
https://github.com/lefttosolve2/open-math-agents/pull/390529.

Write 4m−1 = q v² with q squarefree. For a fixed q take odd primes p
with Jacobi symbol (p/q) = 1 until their reciprocal sum exceeds 1.01.
We prove in done130 that this stopping point always exists. H2 is the remaining
bounded check for each surviving q, with no bound assumed on q itself.

The file also proves two estimates and checks the converse.
* admissible130 shows that even the sum of q^(−s) over the possible
  squarefree kernels in H2 converges for every s > 0.
* either130 shows that o(√N) parameters m below N have any fixed positive
  proportion of prime values, for either x²−x+m or x²+x+m.
* reverse130 verifies necessity of the remaining H2.

For the first estimate, a deficit on a prime interval forces a large
moment of the Jacobi characters. Distinct kernels are orthogonal over
whole periods. For the second, count the remaining square multiples
and exclude every fixed kernel using primes in a progression.
-/
open Finset Filter
open scoped Classical

-- Credit: @para1lel, with @ivillar for the Mertens estimate. Adapted from A356756.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2610f9a249be96b46ce10e9102729849823848f8/reductions/oeis-a356756.R1.H1.R1.lean#L30-L488
open Finset Filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/BalancedPrimes.balanced_primes.R1.H2.lean#L33-L220 (via LTS Wiki)
-- Mertens I by @ivillar, originally from PR #2471. Constants are written inline here.

namespace Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over naturals of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) ≤
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- Mertens' first theorem with an explicit constant. -/
theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤
      (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1200000 in
/-- Eight applications of Mertens I give a prime band with enough reciprocal
mass for the second moment. The sum of 1/k for k from 5 to 12 exceeds 1.019. -/
theorem prime_band : ∀ᶠ t : ℕ in atTop,
    203/200 ≤ ∑ p ∈ Nat.primesLE (t^12) \ Nat.primesLE (t^4), (1:ℝ)/p := by
  have hlim : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop
      (2000*(Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))))),
    eventually_ge_atTop 2] with t ht h2
  have ht' : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  let F (n : ℕ) := ∑ p ∈ Nat.primesLE (t^n), (1:ℝ)/p
  have mono (i j : ℕ) (h : i ≤ j) : Nat.primesLE (t^i) ⊆ Nat.primesLE (t^j) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.pow_le_pow_right (by omega) h), h₂⟩
  have step (k : ℕ) : (999/1000 : ℝ) / (k+1) ≤ F (k+1) - F k := by
    have h₀ := (abs_le.mp (abs_sum_log_div_sub_log_le_nat (t^k))).2
    have h₁ := (abs_le.mp (abs_sum_log_div_sub_log_le_nat (t^(k+1)))).1
    push_cast at h₀ h₁
    rw [Real.log_pow] at h₀ h₁
    push_cast at h₁
    have comp : ∑ p ∈ Nat.primesLE (t^(k+1)) \ Nat.primesLE (t^k), Real.log p / p ≤
        (k+1 : ℝ) * Real.log t * (F (k+1) - F k) := by
      unfold F
      rw [← sum_sdiff_eq_sub (mono k (k+1) (by omega)), mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      have bound := Real.log_le_log (show (0 : ℝ) < p by exact_mod_cast hprime.pos)
        (show (p : ℝ) ≤ (↑(t^(k+1) : ℕ) : ℝ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at bound
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right bound (by positivity)
    rw [sum_sdiff_eq_sub (mono k (k+1) (by omega))] at comp
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
    apply le_of_mul_le_mul_left _ ht'
    linarith only [comp,ht,h₀,h₁]
  rw [sum_sdiff_eq_sub (mono 4 12 (by decide))]
  change (203/200 : ℝ) ≤ F 12 - F 4
  have h4 := step 4
  have h5 := step 5
  have h6 := step 6
  have h7 := step 7
  have h8 := step 8
  have h9 := step 9
  have h10 := step 10
  have h11 := step 11
  norm_num at h4 h5 h6 h7 h8 h9 h10 h11
  linarith only [h4,h5,h6,h7,h8,h9,h10,h11]

end Mertens
private lemma period_sum {d : ℕ} [NeZero d] (f : ZMod d → ℝ) :
    ∑ t ∈ range d, f t = ∑ x, f x := by
  refine sum_bij (fun t _ => (t : ZMod d)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb h
    exact (ZMod.natCast_eq_natCast_iff ..).mp h |>.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  · intro x _
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

private lemma chunks {d : ℕ} [NeZero d] (f : ZMod d → ℝ) (N : ℕ) :
    ∑ t ∈ range N, f t = (N / d : ℕ) * (∑ x, f x) + ∑ t ∈ range (N % d), f t := by
  have hh (a b : ℕ) : ∑ t ∈ range (a + d*b), f t =
      (b : ℝ) * (∑ x, f x) + ∑ t ∈ range a, f t := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, ← add_assoc, add_comm _ d, sum_range_add, period_sum]
      simp only [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_succ]
      rw [ih]; ring
  simpa only [Nat.mod_add_div] using hh (N % d) (N / d)


private lemma period_estimate {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (a C : ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∑ x, f x = p*a) (hc : p*a ≤ C) (n : ℕ) :
    n*a - C ≤ ∑ x ∈ range n, f x ∧ ∑ x ∈ range n, f x ≤ n*a + C := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right
    (he ▸ show 0 ≤ ∑ x, f x from sum_nonneg fun x _ => hf x)
    (by exact_mod_cast NeZero.pos p : (0:ℝ) < p)
  have lo : 0 ≤ ∑ t ∈ range (n%p), f t := sum_nonneg fun _ _ => hf _
  have hi : ∑ t ∈ range (n%p), f t ≤ p*a := by
    rw [← he, ← period_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt _ (NeZero.pos p)).le)
      fun _ _ _ => hf _
  have modle : (↑(n%p) : ℝ) ≤ p := by exact_mod_cast (Nat.mod_lt n (NeZero.pos p)).le
  have decomp : (↑(n%p) : ℝ) + p * ↑(n/p) = n := by exact_mod_cast Nat.mod_add_div n p
  rw [chunks, he]
  constructor <;> linarith only [lo, hi, hc, congrArg (· * a) decomp,
    mul_le_mul_of_nonneg_right modle ha, mul_nonneg (Nat.cast_nonneg (α := ℝ) (n%p)) ha]

private lemma product_bound {p q : ℕ} [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (f : ZMod p → ℝ) (g : ZMod q → ℝ) (a b : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (he : ∑ x, f x = p*a) (hd : ∑ x, g x = q*b)
    (hc : p*a ≤ 2) (hk : q*b ≤ 2) (n : ℕ) :
    ∑ t ∈ range n, f t * g t ≤ n*(a*b) + 4 := by
  let e := ZMod.chineseRemainder hpq
  let F : ZMod (p*q) → ℝ := fun x => f (e x).1 * g (e x).2
  have ht (t : ℕ) : f t * g t = F t := by simp [F, map_natCast]
  have hF : ∑ x, F x = (↑(p*q) : ℝ) * (a*b) := by
    rw [Fintype.sum_equiv e.toEquiv F (fun x => f x.1 * g x.2) (fun _ => rfl),
      Fintype.sum_prod_type, ← sum_mul_sum, he, hd, Nat.cast_mul]; ring
  simp_rw [ht]
  apply (period_estimate F (a*b) 4 (fun x => mul_nonneg (hf _) (hg _)) hF _ n).2
  rw [Nat.cast_mul, mul_mul_mul_comm]
  have hl : 0 ≤ q*b := hd ▸ show 0 ≤ ∑ x, g x from sum_nonneg fun x _ => hg x
  linarith [mul_le_mul_of_nonneg_right hc hl]

set_option maxHeartbeats 1000000 in
/-- The incomplete periods cost at most four per ordered pair. The same
bound works for arbitrary nonnegative weights of total mass at most two. -/
private theorem second_moment (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (f : (p : ℕ) → ZMod p → ℝ) (a : ℕ → ℝ) (B c : ℝ)
    (hB : 0 ≤ B) (hB' : B ≤ 2) (hc : 0 ≤ c)
    (h : ∀ p ∈ P, ∀ [NeZero p], (∀ x, 0 ≤ f p x ∧ f p x ≤ B) ∧
      (∑ x, f p x) = p*a p ∧ p*a p ≤ 2) :
    ∑ t ∈ range n, (c - ∑ p ∈ P, f p t)^2 ≤
      n*((c - ∑ p ∈ P, a p)^2 + B * ∑ p ∈ P, a p) + 4*P.card^2 + 4*c*P.card := by
  let F (t : ℕ) := ∑ p ∈ P, f p t
  let A := ∑ p ∈ P, a p
  have low : (n:ℝ)*A - 2*P.card ≤ ∑ t ∈ range n, F t := by
    unfold F A
    rw [sum_comm, mul_sum, mul_comm (2:ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hmem
    let : NeZero p := ⟨(hp p hmem).ne_zero⟩
    obtain ⟨hf,he,hc'⟩ := h p hmem
    exact (period_estimate _ _ _ (fun x => (hf x).1) he hc' n).1
  have pair (p : ℕ) (i : p ∈ P) (q : ℕ) (j : q ∈ P) :
      ∑ t ∈ range n, f p t * f q t ≤
        n*(a p*a q) + 4 + (if p = q then (n:ℝ)*B*a p else 0) := by
    let : NeZero p := ⟨(hp p i).ne_zero⟩
    let : NeZero q := ⟨(hp q j).ne_zero⟩
    obtain ⟨hf,he,hp'⟩ := h p i
    split
    · subst q
      have hu := (period_estimate _ _ _ (fun x => (hf x).1) he hp' n).2
      calc
        _ ≤ ∑ t ∈ range n, B * f p t := sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (hf _).2 (hf _).1
        _ ≤ B*(n*a p+2) := by rw [← mul_sum]; gcongr
        _ ≤ _ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_self_nonneg (a p))]
    · rename_i hne
      obtain ⟨hg,hd,hq'⟩ := h q j
      rw [add_zero]
      exact product_bound ((Nat.coprime_primes (hp p i) (hp q j)).mpr hne)
        (f p) (f q) _ _ (fun x => (hf x).1) (fun x => (hg x).1) he hd hp' hq' n
  have high : ∑ t ∈ range n, F t ^ 2 ≤ n*(A*A) + 4*P.card^2 + n*B*A := by
    unfold F A
    simp_rw [sq (∑ p ∈ P, f p _), sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, (n*(a p*a q) + 4 +
          (if p = q then (n:ℝ)*B*a p else 0)) := by
        refine sum_le_sum fun p i => ?_
        rw [sum_comm]; exact sum_le_sum (pair p i)
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
        rw [sum_congr rfl (show ∀ p ∈ P, (if p ∈ P then n*B*a p else 0) =
          n*B*a p from fun p i => if_pos i)]
        simp only [← mul_sum, ← sum_mul]
        ring
  change ∑ t ∈ range n, (c - F t)^2 ≤ _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum]
  unfold A at low high
  linarith only [high, mul_le_mul_of_nonneg_left low hc]

/- Index t represents x=t+1. For fixed p the graph a=-((t+1)^2+(t+1)) has
one point over each t and at most two over any parameter a. -/
private lemma roots_bounds (p : ℕ) (hp : p.Prime) (a : ZMod p) :
    0 ≤ (∑ t ∈ range p, if a = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) ∧
      (∑ t ∈ range p, if a = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨sum_nonneg fun _ _ => by split <;> simp, ?_⟩
  rw [period_sum (fun t : ZMod p => if a = -((t+1)^2+(t+1)) then (1:ℝ) else 0), ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one]
  let R := univ.filter (fun t : ZMod p => a = -((t+1)^2+(t+1)))
  change (R.card : ℝ) ≤ 2
  suffices R.card ≤ 2 by exact_mod_cast this
  rcases R.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  apply le_trans _ (card_le_two (a := x) (b := -3-x))
  apply card_le_card
  intro y hy
  have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  have h' : (y-x)*(y+x+3) = 0 := by linear_combination h
  simp only [mem_insert, mem_singleton]
  rcases mul_eq_zero.mp h' with h₁|h₂
  · exact .inl (sub_eq_zero.mp h₁)
  · right; linear_combination h₂

private lemma prime_positions (m : ℕ) : ((Icc 1 m).filter (fun x => (x^2 + x + m).Prime)).card =
    ((range m).filter fun t => ((t+1)^2+(t+1)+m).Prime).card := by
  symm
  refine card_bij (fun t _ => t+1) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter,mem_range] at ht
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), ht.2⟩
  · intro t _ u _ h; omega
  · intro x hx
    simp only [mem_filter,mem_Icc] at hx
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),hx.2⟩,rfl⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2610f9a249be96b46ce10e9102729849823848f8/reductions/oeis-a356756.R1.H1.R1.lean#L436-L488
-- Credit: @para1lel for the majority case and the underlying second moment.
set_option maxHeartbeats 1200000 in
/-- A proportion of at least 1/K prime values bounds the sum of local
root densities on every set of at most √m/100 primes no larger than m. -/
theorem rootGeneral129 {K m : ℕ} (hm : 0 < m) (hgood : m ≤ K * ((Icc 1 m).filter (fun x => (x^2 + x + m).Prime)).card)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ m) (hsize : 10000*P.card^2 ≤ m) :
    ∑ p ∈ P,
      (∑ t ∈ range p, if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) / p ≤
        2*(K:ℝ) := by
  let f (p : ℕ) (x : ZMod p) := if (m : ZMod p) = -((x+1)^2+(x+1)) then (1:ℝ) else 0
  let a (p : ℕ) :=
    (∑ t ∈ range p, if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) / p
  let A := ∑ p ∈ P, a p
  have ha : 0 ≤ A := sum_nonneg fun p i => div_nonneg
    (roots_bounds p (hp p i).1 _).1 (by positivity)
  have up := second_moment m P (fun p i => (hp p i).1) f a 1 (A+1) (by norm_num)
    (by norm_num) (by positivity) (by
      intro p i hne
      have he : (p:ℝ)*a p =
          (∑ t ∈ range p,
            if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) :=
        mul_div_cancel₀ _ (by exact_mod_cast hne.out)
      refine ⟨fun x => ?_, ?_, he.le.trans (roots_bounds p (hp p i).1 _).2⟩
      · unfold f; split <;> norm_num
      · rw [he]; exact (period_sum (f p)).symm)
  let E := (range m).filter fun t => ((t+1)^2+(t+1)+m).Prime
  have low : E.card * (A+1)^2 ≤ ∑ t ∈ range m, (A+1 - ∑ p ∈ P, f p t)^2 := by
    have sub : E ⊆ range m := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t ht => ?_
    have hq := (mem_filter.mp ht).2
    have hz : ∑ p ∈ P, f p t = 0 := by
      apply sum_eq_zero
      intro p i
      apply if_neg
      intro he
      have hd : p ∣ (t+1)^2+(t+1)+m := by
        apply (ZMod.natCast_eq_zero_iff _ p).mp
        push_cast
        rw [he]; ring
      have eq := (Nat.prime_dvd_prime_iff_eq (hp p i).1 hq).mp hd
      have := (hp p i).2
      omega
    rw [hz,sub_zero]
  have ec : (m:ℝ) ≤ K*(E.card:ℝ) := by rw [prime_positions] at hgood; exact_mod_cast hgood
  have hs : 10000*(P.card:ℝ)^2 ≤ m := by exact_mod_cast hsize
  have hs' : 10000*(P.card:ℝ) ≤ m := by
    exact_mod_cast (show 10000*P.card ≤ m from le_trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) P.card)) hsize)
  have mm : (0:ℝ) < m := by exact_mod_cast hm
  have short : (E.card:ℝ)*(A+1)^2 ≤ (m:ℝ)*(2*(A+1)) := by
    have cap : (E.card:ℝ)*(A+1)^2 ≤
        m*((A+1-A)^2 + 1*A) + 4*P.card^2 + 4*(A+1)*P.card := low.trans up
    linarith only [cap,hs,mul_le_mul_of_nonneg_right hs' (show 0 ≤ A+1 by positivity),
      mul_nonneg mm.le ha, mm]
  change A ≤ 2*(K:ℝ)
  refine le_trans (show A ≤ A+1 by linarith) ?_
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)*(A+1) by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_right ec (sq_nonneg (A+1)),
    mul_le_mul_of_nonneg_left short (Nat.cast_nonneg K)]

/-- Concatenating complete prime bands increases the available
reciprocal mass beyond any given constant. -/
theorem primeMass129 (K : ℕ) : ∀ᶠ u : ℕ in atTop,
    2*(K:ℝ)+1 ≤ ∑ p ∈ Nat.primesLE (u^(12*3^(2*K))) \ Nat.primesLE (u^4), (1:ℝ)/p := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 Mertens.prime_band
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 2] with u hu up
  let F (i : ℕ) := ∑ p ∈ Nat.primesLE (u^(4*3^i)), (1:ℝ)/p
  have lower (i : ℕ) : 1 ≤ F (i+1) - F i := by
    have le : u^(4*3^i) ≤ u^(4*3^(i+1)) :=
      Nat.pow_le_pow_right (by omega) (by rw [pow_succ];omega)
    unfold F
    rw [← sum_sdiff_eq_sub (Nat.primesLE_mono le)]
    have m := hL (u^(3^i)) (hu.trans (Nat.le_self_pow (by positivity) _))
    rw [← pow_mul,← pow_mul,show 3^i * 12 = 4*3^(i+1) by ring,mul_comm (3^i) 4] at m
    exact le_trans (by norm_num) m
  have h := sum_le_sum (s := range (2*K+1)) (fun i _ => lower i)
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,sum_range_sub] at h
  have le : u^4 ≤ u^(12*3^(2*K)) :=
    Nat.pow_le_pow_right (by omega) (by have p : 0 < 3^(2*K) := (by positivity); omega)
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono le)]
  unfold F at h
  rw [show 4*3^(2*K+1) = 12*3^(2*K) by ring,pow_zero,mul_one] at h
  push_cast at h
  exact h

theorem algebra130 {s t : ℝ} {d k r : ℕ} (sp : 0 ≤ s) (ht : 1 ≤ t) (hk : 0 < k)
    (hr : 36*d ≤ r) (sq : s ≤ t^(12*d*k))
    (u : (s*(1/(k:ℝ))^k)^2 ≤ (t^(r+1))^k / (t^r)^(2*k) *
      ((k:ℝ)^k * (s * (t^(r+1))^k + s^2 * (t^(12*d*k))^2))) :
    s ≤ (2*(k:ℝ)^(3*k)) * t^(2*k) := by
  have tp : 0 < t := zero_lt_one.trans_le ht
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  rcases sp.eq_or_lt with h | ps
  · rw [← h]
    positivity
  have small : s^2 * (t^(12*d*k))^2 ≤ s * (t^(r+1))^k := by
    calc
      _ = s * (s * (t^(12*d*k))^2) := by ring
      _ ≤ s * (t^(12*d*k) * (t^(12*d*k))^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sq (sq_nonneg _)) sp
      _ = s * t^(36*d*k) := by
        rw [← pow_mul, ← pow_add, show 12*d*k + 12*d*k*2 = 36*d*k by ring]
      _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht
          (Nat.mul_le_mul_right k (by omega : 36*d ≤ r+1))) sp
  have v : (s*(1/(k:ℝ))^k)^2 ≤ s * ((2*(k:ℝ)^k) * t^(2*k)) := by
    refine u.trans ?_
    calc
      _ ≤ (t^(r+1))^k / (t^r)^(2*k) *
          ((k:ℝ)^k * (s * (t^(r+1))^k + s * (t^(r+1))^k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add_right small _) (by positivity)) (by positivity)
      _ = _ := by
        rw [div_mul_eq_mul_div, div_eq_iff (by positivity), pow_succ t r, mul_pow,
          Nat.mul_comm 2 k, pow_mul (t^r) k 2, pow_mul t k 2]
        ring
  rw [div_pow, one_pow, mul_one_div, div_pow, div_le_iff₀ (by positivity)] at v
  apply (mul_le_mul_iff_right₀ ps).mp
  calc
    s * s = s^2 := (pow_two s).symm
    _ ≤ _ := v
    _ = _ := by rw [Nat.mul_comm 3 k, pow_mul (k:ℝ) k 3]; ring

-- Every prime occurring in a tuple also occurs in any other tuple
-- with the same product, so each coordinate has at most k choices.
private theorem tupleMultiplicity130 (k n : ℕ) (A : Finset ℕ)
    (hp : ∀ p ∈ A, p.Prime) :
    ((Fintype.piFinset (fun _ : Fin k => A)).filter
      (fun a => (∏ i, a i) = n)).card ≤ k^k := by
  let T := (Fintype.piFinset (fun _ : Fin k => A)).filter (fun a => (∏ i, a i) = n)
  change T.card ≤ k^k
  rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  obtain ⟨ta,na⟩ := mem_filter.mp ha
  let U := univ.image a
  have ub : U.card ≤ k := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_image_le (s := univ) (f := a))
  have sub : T ⊆ Fintype.piFinset (fun _ : Fin k => U) := by
    intro b hb
    obtain ⟨tb,nb⟩ := mem_filter.mp hb
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have pr := hp (b i) (Fintype.mem_piFinset.mp tb i)
    have dv : b i ∣ ∏ j, a j := by
      rw [na, ← nb]
      exact dvd_prod_of_mem _ (mem_univ i)
    obtain ⟨j,hj,hdiv⟩ := (pr.prime.dvd_finsetProd_iff a).mp dv
    have pr' := hp (a j) (Fintype.mem_piFinset.mp ta j)
    exact mem_image.mpr ⟨j,hj,((Nat.prime_dvd_prime_iff_eq pr pr').mp hdiv).symm⟩
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left ub k

-- Only multiplicativity is assumed. The tuple must have positive length
-- since the identically zero function is allowed.
private theorem tupleProduct130 {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ)
    (fm : ∀ n m, f (n*m) = f n * f m) (a : Fin k → ℕ) :
    (∏ i, -f (a i) / (a i : ℝ)) =
      ((-1 : ℝ)^k / ((∏ i, a i : ℕ) : ℝ)) * f (∏ i, a i) := by
  have mult (s : Finset (Fin k)) (hs : s.Nonempty) :
      f (∏ i ∈ s, a i) = ∏ i ∈ s, f (a i) := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi ih =>
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h]
      rw [prod_insert hi, prod_insert hi, fm, ih h]
  have ne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  rw [prod_div_distrib, mult univ ne, Nat.cast_prod]
  simp_rw [← neg_one_mul (f (a _))]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

private theorem tupleExpansion130 {k : ℕ} (hk : 0 < k) (A : Finset ℕ)
    (f : ℕ → ℝ) (fm : ∀ n m, f (n*m) = f n * f m) :
    (∑ p ∈ A, -f p / (p : ℝ))^k =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k => A),
        ((-1 : ℝ)^k / ((∏ i, a i : ℕ) : ℝ)) * f (∏ i, a i) := by
  have eq := prod_univ_sum (fun _ : Fin k => A) (fun _ p => -f p / (p : ℝ))
  rw [prod_const, card_univ, Fintype.card_fin] at eq
  exact eq.trans (sum_congr rfl fun a _ => tupleProduct130 hk f fm a)

theorem tuple130 (k P B : ℕ) (hk : 0 < k) (pP : 0 < P) (pb : P ≤ B)
    (A S : Finset ℕ) (hp : ∀ p ∈ A, p.Prime ∧ P < p ∧ p ≤ B)
    (f : ℕ → ℕ → ℝ) (fm : ∀ q ∈ S, ∀ n m, f q (n*m) = f q n * f q m)
    (δ : ℝ) (dp : 0 < δ) (bias : ∀ q ∈ S, δ ≤ ∑ p ∈ A, (-f q p) / (p:ℝ)) :
    ((S.card:ℝ) * δ^k)^2 ≤ (B:ℝ)^k / (P:ℝ)^(2*k) *
      ((k:ℝ)^k * ∑ n ∈ Icc 1 (B^k), (∑ q ∈ S, f q n)^2) := by
  let T := Fintype.piFinset (fun _ : Fin k => A)
  let ν := fun a : Fin k → ℕ => ∏ i, a i
  let w := fun a : Fin k → ℕ => (-1:ℝ)^k / (ν a : ℝ)
  let V := fun n : ℕ => ∑ q ∈ S, f q n
  have count : T.card ≤ B^k := by
    have sub : A ⊆ Ioc P B := fun p i => mem_Ioc.mpr (hp p i).2
    have card : A.card ≤ B := by
      refine (card_le_card sub).trans ?_
      rw [Nat.card_Ioc]
      exact (Nat.le_add_right (B-P) P).trans_eq (Nat.sub_add_cancel pb)
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left card k
  have bounds (a : Fin k → ℕ) (ha : a ∈ T) : P^k ≤ ν a ∧ ν a ≤ B^k := by
    have h (i) := (hp (a i) (Fintype.mem_piFinset.mp ha i)).2
    constructor
    · simpa only [ν, prod_const, card_univ, Fintype.card_fin] using
        prod_le_prod (s := univ) (fun _ _ => Nat.zero_le P) (fun i _ => (h i).1.le)
    · simpa only [ν, prod_const, card_univ, Fintype.card_fin] using
        prod_le_prod (s := univ) (fun i _ => Nat.zero_le (a i)) (fun i _ => (h i).2)
  have first : (∑ a ∈ T, (w a)^2) ≤ (B:ℝ)^k / (P:ℝ)^(2*k) := by
    calc
      _ ≤ ∑ _a ∈ T, (1:ℝ) / (P:ℝ)^(2*k) := by
        refine sum_le_sum ?_
        intro a ha
        have sq : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; norm_num
        have low : (P:ℝ)^k ≤ (ν a : ℝ) := by exact_mod_cast (bounds a ha).1
        unfold w
        rw [div_pow, sq, Nat.mul_comm 2 k, pow_mul]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by positivity) low 2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
  have second : (∑ a ∈ T, (V (ν a))^2) ≤ (k:ℝ)^k * ∑ n ∈ Icc 1 (B^k), (V n)^2 := by
    have inside : ∀ a ∈ T, ν a ∈ Icc 1 (B^k) := fun a ha =>
      mem_Icc.mpr ⟨le_trans (Nat.pow_pos pP) (bounds a ha).1, (bounds a ha).2⟩
    rw [← sum_fiberwise_of_maps_to' inside (fun n => (V n)^2), mul_sum]
    refine sum_le_sum ?_
    intro n _
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast tupleMultiplicity130 k n A (fun p i => (hp p i).1)) (sq_nonneg _)
  have low : (S.card:ℝ) * δ^k ≤ ∑ a ∈ T, w a * V (ν a) := by
    calc
      _ = ∑ _q ∈ S, δ^k := by simp
      _ ≤ ∑ q ∈ S, (∑ p ∈ A, (-f q p) / (p:ℝ))^k :=
        sum_le_sum fun q hq => pow_le_pow_left₀ dp.le (bias q hq) k
      _ = ∑ q ∈ S, ∑ a ∈ T, w a * f q (ν a) :=
        sum_congr rfl fun q hq => tupleExpansion130 hk A (f q) (fm q hq)
      _ = ∑ a ∈ T, w a * V (ν a) := by rw [sum_comm]; simp only [V, mul_sum]
  exact (pow_le_pow_left₀ (by positivity) low 2).trans
    ((sum_mul_sq_le_sq_mul_sq T w (fun a => V (ν a))).trans
      (mul_le_mul first second (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))

-- If a squarefree q fails to divide r, then qr has a prime factor p of multiplicity one.
private theorem split130 {q r : ℕ} (sq : Squarefree q) (odd : q % 4 = 3)
    (nr : r ≠ 0) (nd : ¬ q ∣ r) :
    ∃ b p : ℕ, q*r = b*p ∧ p.Prime ∧ p ≠ 2 ∧ p.Coprime b := by
  have ns : ¬ q.primeFactors ⊆ r.primeFactors := by
    rw [← Nat.prod_primeFactors_dvd_iff nr, Nat.prod_primeFactors_of_squarefree sq]
    exact nd
  obtain ⟨p,hp,hn⟩ := Finset.not_subset.mp ns
  obtain ⟨pr,dv⟩ := (Nat.mem_primeFactors_of_ne_zero sq.ne_zero).mp hp
  have ne : p ≠ 2 := by rintro rfl; omega
  have cop : p.Coprime r := pr.coprime_iff_not_dvd.mpr fun h =>
    hn ((Nat.mem_primeFactors_of_ne_zero nr).mpr ⟨pr,h⟩)
  obtain ⟨c,rfl⟩ := dv
  exact ⟨c*r, p, by ring, pr, ne, (Nat.coprime_of_squarefree_mul sq).mul_right cop⟩

-- A complete progression with step coprime to p visits each residue once.
private theorem progression130 {b p : ℕ} (pr : p.Prime) (ne : p ≠ 2)
    (cop : p.Coprime b) (a : ℕ) :
    (∑ s ∈ range p, jacobiSym ((a+b*s : ℕ) : ℤ) p) = 0 := by
  let : Fact p.Prime := ⟨pr⟩
  have bn : (b : ZMod p) ≠ 0 :=
    fun h => (pr.coprime_iff_not_dvd.mp cop) ((ZMod.natCast_eq_zero_iff b p).mp h)
  calc
    _ = ∑ x : ZMod p, quadraticChar (ZMod p) x := by
      refine sum_bij' (fun s _ => (a : ZMod p) + b*s)
        (fun x _ => ((x-a)/b).val) (fun _ _ => mem_univ _)
        (fun _ _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ ?_
      · intro s hs
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ bn,
          ZMod.val_natCast_of_lt (mem_range.mp hs)]
      · intro x _
        rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ bn, add_sub_cancel]
      · intro s _
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
        push_cast
        rfl
    _ = 0 := quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])

-- Split a complete period into b progressions of length p.
private theorem rows130 (g : ℕ → ℤ) (b p : ℕ) :
    (∑ x ∈ range (b*p), g x) =
      ∑ r ∈ range b, ∑ s ∈ range p, g (r+b*s) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    exact congrArg (_ + ·) (sum_congr rfl fun r _ => by rw [Nat.add_comm r])

private theorem complete130 {d : ℕ} (hd : 0 < d)
    (split : ∃ b p : ℕ, d = b*p ∧ p.Prime ∧ p ≠ 2 ∧ p.Coprime b) (a : ℕ) :
    (∑ n ∈ range d, jacobiSym ((a+n : ℕ) : ℤ) d) = 0 := by
  obtain ⟨b,p,rfl,pr,ne,cop⟩ := split
  have nb : b ≠ 0 := left_ne_zero_of_mul hd.ne'
  rw [rows130]
  apply sum_eq_zero
  intro r _
  calc
    _ = ∑ s ∈ range p, jacobiSym ((a+r : ℕ) : ℤ) b *
          jacobiSym ((a+r+b*s : ℕ) : ℤ) p := by
      refine sum_congr rfl fun s _ => ?_
      rw [← Nat.add_assoc, jacobiSym.mul_right' _ nb pr.ne_zero]
      refine congrArg (· * _) (jacobiSym.mod_left' ?_)
      rw [Nat.cast_add, Nat.cast_mul, Int.add_mul_emod_self_left]
    _ = 0 := by rw [← mul_sum, progression130 pr ne cop, mul_zero]

-- Remove full periods from the end of the summation interval.
private theorem remainder130 {d : ℕ} (hd : 0 < d)
    (split : ∃ b p : ℕ, d = b*p ∧ p.Prime ∧ p ≠ 2 ∧ p.Coprime b) (M : ℕ) :
    (∑ n ∈ range M, jacobiSym ((1+n : ℕ) : ℤ) d) ≤ (d : ℤ) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h : d ≤ M
    · have hlt : M-d < M := by omega
      have shift : (∑ n ∈ range d, jacobiSym ((1+(M-d+n) : ℕ) : ℤ) d) = 0 := by
        simpa only [Nat.add_assoc] using complete130 hd split (1+(M-d))
      have old := ih _ hlt
      conv_lhs => rw [← Nat.sub_add_cancel h, sum_range_add, shift, add_zero]
      exact old
    · calc
        _ ≤ ∑ _n ∈ range M, (1 : ℤ) := by
          refine sum_le_sum fun n _ => ?_
          rcases jacobiSym.trichotomy ((1+n : ℕ) : ℤ) d with e|e|e <;> rw [e] <;> norm_num
        _ ≤ _ := by simp; omega

private theorem pair130 {q r Q : ℕ} (M : ℕ)
    (hq : Squarefree q ∧ q % 4 = 3 ∧ q ≤ Q) (hr : Squarefree r ∧ r % 4 = 3 ∧ r ≤ Q) :
    (∑ n ∈ Icc 1 M, (jacobiSym (n : ℤ) q : ℝ) * (jacobiSym (n : ℤ) r : ℝ)) ≤
      (if q = r then (M : ℝ) else 0) + (Q : ℝ)^2 := by
  by_cases eq : q = r
  · rw [if_pos eq, eq]
    calc
      _ ≤ ∑ _n ∈ Icc 1 M, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        rcases jacobiSym.trichotomy n r with e|e|e <;> rw [e] <;> norm_num
      _ ≤ _ := by simp [Nat.card_Icc]
  rw [if_neg eq, zero_add]
  have split : ∃ b p : ℕ, q*r = b*p ∧ p.Prime ∧ p ≠ 2 ∧ p.Coprime b := by
    by_cases h : q ∣ r
    · rw [Nat.mul_comm]
      exact split130 hr.1 hr.2.1 hq.1.ne_zero (fun e => eq (Nat.dvd_antisymm h e))
    exact split130 hq.1 hq.2.1 hr.1.ne_zero h
  have hd : 0 < q*r := Nat.pos_of_ne_zero (mul_ne_zero hq.1.ne_zero hr.1.ne_zero)
  calc
    _ = ((∑ n ∈ range M, jacobiSym ((1+n : ℕ) : ℤ) (q*r) : ℤ) : ℝ) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp only [Int.cast_sum, jacobiSym.mul_right' _ hq.1.ne_zero hr.1.ne_zero, Int.cast_mul]
    _ ≤ ((q*r : ℕ) : ℝ) := by exact_mod_cast remainder130 hd split M
    _ ≤ _ := by
      rw [sq, Nat.cast_mul]
      exact_mod_cast Nat.mul_le_mul hq.2.2 hr.2.2

theorem ortho130 (S : Finset ℕ) (Q M : ℕ)
    (hs : ∀ q ∈ S, Squarefree q ∧ q % 4 = 3 ∧ q ≤ Q) :
    (∑ n ∈ Icc 1 M, (∑ q ∈ S, (jacobiSym (n:ℤ) q : ℝ))^2) ≤
      (S.card:ℝ) * M + (S.card:ℝ)^2 * (Q:ℝ)^2 := by
  calc
    _ = ∑ q ∈ S, ∑ r ∈ S, ∑ n ∈ Icc 1 M,
          (jacobiSym (n : ℤ) q : ℝ) * (jacobiSym (n : ℤ) r : ℝ) := by
      simp only [sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ q ∈ S, ∑ r ∈ S, ((if q = r then (M : ℝ) else 0) + (Q : ℝ)^2) :=
      sum_le_sum fun q hq => sum_le_sum fun r hr => pair130 M (hs q hq) (hs r hr)
    _ = ∑ _q ∈ S, ((M : ℝ) + S.card * (Q : ℝ)^2) := by
      refine sum_congr rfl fun q hq => ?_
      simp [sum_add_distrib, hq]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- If a common interval of primes has a substantial deficit for each
of s distinct squarefree kernels, the character second moment bounds s. -/
theorem bsize130 (d k r t : ℕ) (hk : 0 < k) (hr : 36*d ≤ r) (ht : 2 ≤ t)
    (S : Finset ℕ) (hs : ∀ q ∈ S, Squarefree q ∧ q % 4 = 3 ∧ q < (t+1)^(6*d*k))
    (h : ∀ q ∈ S, 1/(k:ℝ) ≤
      ∑ p ∈ Nat.primesLE (t^(r+1)) \ Nat.primesLE (t^r), -(jacobiSym (p:ℤ) q : ℝ) / (p:ℝ)) :
    (S.card:ℝ) ≤ 2*(k:ℝ)^(3*k)*(t:ℝ)^(2*k) := by
  have tp : 0 < t := by omega
  have upper : (t+1)^(6*d*k) ≤ t^(12*d*k) := by
    have le : t+1 ≤ t^2 := by nlinarith
    simpa only [← pow_mul,show 2*(6*d*k)=12*d*k by ring] using Nat.pow_le_pow_left le (6*d*k)
  have ss : S ⊆ range (t^(12*d*k)) := fun q i => mem_range.mpr ((hs q i).2.2.trans_le upper)
  have sc := card_le_card ss
  rw [card_range] at sc
  refine algebra130 (d := d) (by positivity) (by exact_mod_cast (show 1 ≤ t by omega)) hk hr
    (by exact_mod_cast sc) ?_
  let A := Nat.primesLE (t^(r+1)) \ Nat.primesLE (t^r)
  have hp : ∀ p ∈ A, p.Prime ∧ t^r < p ∧ p ≤ t^(r+1) := by
    intro p i
    obtain ⟨mid,out⟩ := mem_sdiff.mp i
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mid
    exact ⟨pr,lt_of_not_ge (fun e => out (Nat.mem_primesLE.mpr ⟨e,pr⟩)),le⟩
  have u := tuple130 k (t^r) (t^(r+1)) hk (by positivity)
    (Nat.pow_le_pow_right tp (by omega)) A S hp
    (fun q n => (jacobiSym (n:ℤ) q:ℝ))
    (by intro q _ n m; rw [Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul])
    _ (by positivity) h
  have o := ortho130 S (t^(12*d*k)) ((t^(r+1))^k)
    (fun q i => ⟨(hs q i).1,(hs q i).2.1,(mem_range.mp (ss i)).le⟩)
  simp only [Nat.cast_pow] at u o
  exact u.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left o (by positivity)) (by positivity))

theorem disc130 {m q v p : ℕ} (rep : 4*m = q*v^2+1) (hq : q % 4 = 3)
    (hp : p.Prime) (po : 2 < p) :
    1 + (jacobiSym (p:ℤ) q : ℝ) ≤ 2 * ∑ y ∈ range p,
      if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1)) then (1:ℝ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let f (y : ℕ) := if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
    then (1:ℝ) else 0
  have fp (y : ℕ) : 0 ≤ f y := by unfold f; split <;> norm_num
  change 1 + (jacobiSym (p:ℤ) q : ℝ) ≤ 2 * ∑ y ∈ range p, f y
  by_cases neg : jacobiSym (p:ℤ) q = -1
  · rw [neg,Int.cast_neg,Int.cast_one,add_neg_cancel]
    exact mul_nonneg (by norm_num) (sum_nonneg fun y _ => fp y)
  have odd : Odd p := hp.eq_two_or_odd'.resolve_left po.ne'
  have qr : jacobiSym (p:ℤ) q = jacobiSym (-(q:ℤ)) p := by
    rw [jacobiSym.neg _ odd]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with h|h
    · rw [ZMod.χ₄_nat_one_mod_four h,one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four h
        (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hq))
    · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul]
      exact jacobiSym.quadratic_reciprocity_three_mod_four h hq
  have sq : IsSquare (-(q:ZMod p)) := by
    rw [qr,ZMod.nonsquare_iff_jacobiSym_eq_neg_one] at neg
    simpa using neg
  obtain ⟨w,hw⟩ := sq
  have two : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) po
  let y : ZMod p := (w*v - 1)/2 - 1
  have step : 2*(y+1)+1 = w*v := by
    unfold y
    rw [sub_add_cancel,mul_div_cancel₀ _ two,sub_add_cancel]
  have disc : (2*(y+1)+1)^2 = 1 - 4*m := by
    have e := congrArg (fun n : ℕ => (n:ZMod p)) rep
    push_cast at e
    rw [step,mul_pow,pow_two w,← hw,e]
    ring
  have root : f y.val = 1 := by
    unfold f
    rw [if_pos]
    rw [ZMod.natCast_zmod_val]
    have four : (4:ZMod p) ≠ 0 := by
      rw [show (4:ZMod p) = 2*2 by norm_num]
      exact mul_ne_zero two two
    apply mul_left_cancel₀ four
    linear_combination disc
  have low : 1 ≤ ∑ j ∈ range p, f j :=
    root.ge.trans (single_le_sum (fun j _ => fp j) (mem_range.mpr y.val_lt))
  have cap : (jacobiSym (p:ℤ) q : ℝ) ≤ 1 := by
    rcases jacobiSym.trichotomy (p:ℤ) q with h|h|h <;> norm_num [h]
  linarith

open Filter
/-- Removing square factors of the discriminant can only lose a factor
two in the local density test. This produces a test in q alone. -/
theorem remove130 {K m q v : ℕ} (rep : 4*m = q*v^2+1) (hq : q % 4 = 3)
    (test : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) → 10000*P.card^2 ≤ m →
      ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
        then (1:ℝ) else 0) / p ≤ 2*(K:ℝ)) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
      ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 4*(K:ℝ) := by
  intro P hp hsize
  have vp : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega] at rep
    simp at rep
  have le : q ≤ q*v^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h := test P (fun p i => ⟨(hp p i).1,by have := (hp p i).2.2;omega⟩) (by omega)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)).trans (by linarith))
  rw [mul_sum]
  exact sum_le_sum fun p i => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (disc130 rep hq (hp p i).1 (hp p i).2.1) (by positivity)

/-- Pigeonhole the deficit into an interval narrow on a logarithmic scale. -/
theorem force130 {q K k t z : ℕ} (kt : z < k) (zp : 0 < z) (ht : 40000 ≤ t) (low : t^(6*k) ≤ q)
    (mass : 4*(K:ℝ)+1 ≤ ∑ p ∈ Nat.primesLE (t^k) \ Nat.primesLE (t^z), (1:ℝ)/p)
    (test : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
      ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 4*(K:ℝ)) :
    ∃ r ∈ Ico z k, 1/(k:ℝ) ≤ ∑ p ∈ Nat.primesLE (t^(r+1)) \ Nat.primesLE (t^r),
      -(jacobiSym (p:ℤ) q : ℝ) / (p:ℝ) := by
  let P := Nat.primesLE (t^k) \ Nat.primesLE (t^z)
  have tp : 0 < t := by omega
  have kp : 0 < k := by omega
  have cap : 40000*(t^k)^2 ≤ q := by
    have le : 40000 ≤ t^(4*k) := ht.trans (Nat.le_self_pow (by omega) t)
    refine le_trans (Nat.mul_le_mul_right _ le) ?_
    rwa [← pow_mul,← pow_add,show 4*k+k*2 = 6*k by omega]
  have lt : 4*t^k ≤ q := by have := Nat.le_self_pow (by decide : 2 ≠ 0) (t^k); omega
  have hp (p) (i : p ∈ P) : p.Prime ∧ 2 < p ∧ p ≤ t^k := by
    obtain ⟨mid,out⟩ := mem_sdiff.mp i
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mid
    have h : t^z < p := lt_of_not_ge (fun e => out (Nat.mem_primesLE.mpr ⟨e,pr⟩))
    have := Nat.le_self_pow (zp.ne' : z ≠ 0) t
    exact ⟨pr,by omega,le⟩
  have pc : P.card ≤ t^k := by
    have sb : P ⊆ Icc 1 (t^k) := fun p i => mem_Icc.mpr ⟨(hp p i).1.pos,(hp p i).2.2⟩
    simpa using card_le_card sb
  have cert := test P (fun p i =>
    ⟨(hp p i).1,(hp p i).2.1,(Nat.mul_le_mul_left 4 (hp p i).2.2).trans lt⟩)
    ((Nat.mul_le_mul_left 40000 (Nat.pow_le_pow_left pc 2)).trans cap)
  let f (p : ℕ) := -(jacobiSym (p:ℤ) q : ℝ) / (p:ℝ)
  let F (i : ℕ) := ∑ p ∈ Nat.primesLE (t^i), f p
  have diff (i j : ℕ) (h : i ≤ j) :
      (∑ p ∈ Nat.primesLE (t^j) \ Nat.primesLE (t^i), f p) = F j - F i :=
    sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.pow_le_pow_right tp h))
  have gap : 1 ≤ F k - F z := by
    rw [← diff _ _ kt.le]
    change 4*(K:ℝ)+1 ≤ ∑ p ∈ P, (1:ℝ)/p at mass
    change 1 ≤ ∑ p ∈ P, f p
    simp only [add_div,sum_add_distrib] at cert
    simp only [f,neg_div,sum_neg_distrib]
    linarith only [mass,cert]
  by_contra! nope
  have small : (∑ r ∈ Ico z k, (F (r+1) - F r)) < ∑ _r ∈ Ico z k, 1/(k:ℝ) := by
    refine sum_lt_sum_of_nonempty (nonempty_Ico.mpr kt) fun r hr => ?_
    rw [← diff _ _ (Nat.le_succ r)]
    exact nope r hr
  rw [sum_Ico_sub F kt.le,sum_const,Nat.card_Ico,nsmul_eq_mul] at small
  have cap' : ((k-z:ℕ):ℝ) * (1/(k:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le k z)
  exact gap.not_gt (small.trans_le cap')

theorem multi130 {N U : ℕ} (up : 0 < U) (E S : Finset ℕ) (sub : E ⊆ range N)
    (rep : ∀ m ∈ E, ∃ q ∈ S, U^2 ≤ q ∧ ∃ v : ℕ, 4*m = q*v^2+1) :
    (E.card:ℝ) * U ≤ (S.card:ℝ) * (2 * Real.sqrt N) := by
  let K := ⌊2 * Real.sqrt N / U⌋₊
  have cap : E.card ≤ (S ×ˢ Ioc 0 K).card := by
    refine card_le_card_of_surjOn (fun t : ℕ × ℕ => (t.1*t.2^2+1)/4) ?_
    intro m hm
    obtain ⟨q,hq,big,v,eq⟩ := rep m hm
    have vp : 0 < v := by
      by_contra! h
      rw [show v = 0 by omega] at eq
      norm_num at eq
    have small : (v*U)^2 ≤ 4*N := by
      rw [mul_pow,mul_comm (v^2)]
      have := mem_range.mp (sub hm)
      exact (Nat.mul_le_mul_right (v^2) big).trans (by omega)
    have bound : v ≤ K := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity : (0:ℝ) < U)]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow (2:ℝ),Real.sq_sqrt (Nat.cast_nonneg N)]
      norm_num
      exact_mod_cast small
    refine ⟨(q,v),mem_product.mpr ⟨hq,mem_Ioc.mpr ⟨vp,bound⟩⟩,?_⟩
    change (q*v^2+1)/4 = m
    rw [← eq,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  rw [card_product,Nat.card_Ioc,Nat.sub_zero] at cap
  have cast : (E.card:ℝ) ≤ S.card * (K:ℝ) := by exact_mod_cast cap
  have floor : (K:ℝ)*U ≤ 2 * Real.sqrt N :=
    (le_div_iff₀ (by positivity : (0:ℝ) < U)).mp (Nat.floor_le (by positivity))
  exact (mul_le_mul_of_nonneg_right cast (Nat.cast_nonneg U)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg _))

theorem rep130 {m : ℕ} (hm : 0 < m) :
    ∃ q v : ℕ, Squarefree q ∧ q % 4 = 3 ∧ 4*m = q*v^2+1 := by
  obtain ⟨q,v,eq,sf⟩ := Nat.sq_mul_squarefree (4*m-1)
  rw [mul_comm] at eq
  refine ⟨q,v,sf,?_,by omega⟩
  have mod : q*v^2 % 4 = 3 := by omega
  have sq : v^2 % 4 = 0 ∨ v^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt v (by decide : 0 < 4)
    interval_cases v % 4 <;> decide
  rw [Nat.mul_mod] at mod
  rcases sq with h|h
  · simp [h] at mod
  · simpa [h] using mod

-- Take the first power strictly larger than q.
private theorem band130 {e : ℕ} (he : e ≠ 0) (q : ℕ) :
    ∃ t ≤ q, t^e ≤ q ∧ q < (t+1)^e := by
  have large : q < (q+1)^e :=
    lt_of_lt_of_le (Nat.lt_succ_self q) (le_self_pow₀ (by omega) he)
  have ex : ∃ t : ℕ, q < (t+1)^e := ⟨q,large⟩
  refine ⟨Nat.find ex, Nat.find_min' ex large, ?_, Nat.find_spec ex⟩
  by_cases z : Nat.find ex = 0
  · simp [z, zero_pow he]
  have h := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  exact le_of_not_gt h


theorem tail130 {k : ℕ} (hk : 2 ≤ k) (F : ℕ → Prop) [DecidablePred F]
    (bound : ∃ C : ℝ, ∀ᶠ t : ℕ in Filter.atTop,
      (((Ico (t^(6*k)) ((t+1)^(6*k))).filter F).card:ℝ) ≤ C * (t:ℝ)^(2*k)) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (N : ℕ) (E : Finset ℕ), E ⊆ range N →
      (∀ m ∈ E, ∃ q v : ℕ, F q ∧ Q ≤ q ∧ 4*m = q*v^2+1) →
      (E.card:ℝ) ≤ ε * Real.sqrt N := by
  obtain ⟨C,hC⟩ := bound
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 hC
  let S := fun t : ℕ => (Ico (t^(6*k)) ((t+1)^(6*k))).filter F
  let w := fun t : ℕ => (1 / (t:ℝ)^k) * (C*2)
  have sw : Summable w := (Real.summable_one_div_nat_pow.mpr hk).mul_right (C*2)
  intro ε he
  -- Beyond L, any finite collection of bands has total weight at most ε.
  obtain ⟨A,hA⟩ := summable_iff_vanishing_norm.mp sw ε he
  let L := T + A.sup id + 1
  refine ⟨L^(6*k), ?_⟩
  intro N E sub rep
  let H := fun t : ℕ => E.filter fun m =>
    ∃ q ∈ S t, (t^(3*k))^2 ≤ q ∧ ∃ v : ℕ, 4*m = q*v^2+1
  let I := Ico L (4*N)
  have cover : E ⊆ I.biUnion H := by
    intro m hm
    obtain ⟨q,v,fq,pq,eq⟩ := rep m hm
    obtain ⟨t,tq,lo,hi⟩ := band130 (show 6*k ≠ 0 by omega) q
    have low : L ≤ t := by
      by_contra! h
      exact pq.not_gt (lt_of_lt_of_le hi (Nat.pow_le_pow_left h _))
    have vn : 0 < v := by
      by_contra! h
      rw [show v = 0 by omega] at eq
      simp at eq
    have le : q ≤ q*v^2 := Nat.le_mul_of_pos_right _ (by positivity)
    have mn := mem_range.mp (sub hm)
    have ti : t ∈ I := mem_Ico.mpr ⟨low,by omega⟩
    have sq : (t^(3*k))^2 ≤ q := by
      rw [← pow_mul, show 3*k*2 = 6*k by omega]
      exact lo
    exact mem_biUnion.mpr ⟨t,ti,mem_filter.mpr
      ⟨hm,q,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,fq⟩,sq,v,eq⟩⟩
  have card : E.card ≤ ∑ t ∈ I, (H t).card :=
    (card_le_card cover).trans card_biUnion_le
  have band (t : ℕ) (ht : t ∈ I) : ((H t).card:ℝ) ≤ w t * Real.sqrt N := by
    have ht' : T + A.sup id + 1 ≤ t := (mem_Ico.mp ht).1
    have tp : 0 < t := by omega
    have tr : 0 < (t:ℝ) := by exact_mod_cast tp
    have size : ((S t).card:ℝ) ≤ C * (t:ℝ)^(2*k) := hT t (by omega)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (t:ℝ)^(3*k) by positivity)
    calc
      _ ≤ ((S t).card:ℝ) * (2 * Real.sqrt N) := by
        rw [← Nat.cast_pow]
        exact multi130 (by positivity) (H t) (S t) (Subset.trans (filter_subset _ _) sub)
          fun _ h => (mem_filter.mp h).2
      _ ≤ C * (t:ℝ)^(2*k) * (2 * Real.sqrt N) := by gcongr
      _ = _ := by
        dsimp only [w]
        rw [show 3*k = 2*k+k by omega, pow_add]
        field_simp
  have disj : Disjoint I A := by
    apply Finset.disjoint_left.mpr
    intro t ht ha
    have low : T + A.sup id + 1 ≤ t := (mem_Ico.mp ht).1
    have high : t ≤ A.sup id := Finset.le_sup (f := id) ha
    omega
  have sumw : ∑ t ∈ I, w t ≤ ε := (le_abs_self _).trans (hA I disj).le
  calc
    _ ≤ ∑ t ∈ I, ((H t).card:ℝ) := by exact_mod_cast card
    _ ≤ ∑ t ∈ I, w t * Real.sqrt N := sum_le_sum band
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right sumw (by positivity)

theorem little130 (S : ℕ → Prop) [DecidablePred S]
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (N : ℕ) (E : Finset ℕ), E ⊆ range N →
      (∀ m ∈ E, S m ∧ M ≤ m) → (E.card:ℝ) ≤ ε * Real.sqrt N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (((range N).filter S).card:ℝ) ≤ ε * Real.sqrt N := by
  intro ε he
  have hp : 0 < ε/2 := half_pos he
  obtain ⟨M,hM⟩ := h (ε/2) hp
  have ev : ∀ᶠ N : ℕ in Filter.atTop, (M:ℝ) ≤ ε/2 * Real.sqrt N :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hp).eventually
      (Filter.eventually_ge_atTop (M:ℝ))
  filter_upwards [ev] with N hn
  let E := (range N).filter fun m => S m ∧ M ≤ m
  have cover : (range N).filter S ⊆ range M ∪ E := by
    intro m hm
    obtain ⟨mn,sm⟩ := mem_filter.mp hm
    rcases lt_or_ge m M with lt|ge
    · exact mem_union.mpr (.inl (mem_range.mpr lt))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mn,sm,ge⟩))
  have card := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at card
  have large := hM N E (filter_subset _ _) fun _ hm => (mem_filter.mp hm).2
  calc
    _ ≤ (M:ℝ) + E.card := by exact_mod_cast card
    _ ≤ ε/2 * Real.sqrt N + ε/2 * Real.sqrt N := add_le_add hn large
    _ = _ := by ring

section
open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

-- On primes the logarithm in the numerator is absorbed by the extra power
-- of n. On nonprimes we use the convergent majorant at exponent one.
private theorem apMajorant130 {q : ℕ} (a : ZMod q) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc 1 2) :
    ‖residueClass a n / (n:ℝ)^x * (x-1)‖ ≤
      (if n.Prime then 0 else residueClass a n) / (n:ℝ) +
      (if n.Prime ∧ (n : ZMod q) = a then 1 / (n:ℝ) else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have xp := sub_pos.mpr hx.1
  have nonneg := div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg np.le x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg nonneg xp.le)]
  by_cases pr : n.Prime
  · rw [if_pos pr, zero_div, zero_add]
    by_cases cond : (n : ZMod q) = a
    · rw [if_pos ⟨pr,cond⟩]
      have h := (residueClass_le a n).trans
        ((vonMangoldt_apply_prime pr).le.trans (Real.log_le_rpow_div np.le xp))
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) np, one_mul]
      exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ xp).mp h) np.le).trans_eq
        (by rw [← Real.rpow_add_one np.ne', sub_add_cancel])
    · simp [cond]
  · simp only [pr, false_and, if_false, add_zero]
    have den : (n : ℝ) ≤ (n:ℝ)^x := by
      conv_lhs => rw [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
    exact (mul_le_of_le_one_right nonneg (by linarith [hx.2])).trans
      (div_le_div_of_nonneg_left (residueClass_nonneg a n) np den)

-- Summability of the reciprocal primes would make the residue vanish.
private theorem apDivergence130 {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then 1 / (n:ℝ) else 0 := by
  intro sm
  let F := fun (x : ℝ) (n : ℕ) => residueClass a n / (n:ℝ)^x * (x-1)
  have interval : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Set.Ioc 1 2 := Ioc_mem_nhdsGT one_lt_two
  have point (n : ℕ) : Tendsto (fun x => F x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : ContinuousAt (fun x : ℝ => F x n) 1 := by
      unfold F
      exact (continuousAt_const.div (Real.continuousAt_const_rpow np.ne')
        (by positivity)).mul (continuousAt_id.sub continuousAt_const)
    simpa [F] using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  have lim : Tendsto (fun x => ∑' n, F x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => (0 : ℝ))
      ((summable_residueClass_non_primes_div a).add sm) point
      (interval.mono fun _ hx n => apMajorant130 a n hx)
    simpa only [tsum_zero] using h
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have lim' : Tendsto (fun x => (∑' n, F x n) + C * (x-1)) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have aux : Tendsto (fun x : ℝ => C * (x-1)) (𝓝[>] 1) (𝓝 (C * (1-1))) :=
      tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.sub tendsto_const_nhds))
    simpa only [sub_self, mul_zero, add_zero] using lim.add aux
  have pos : 0 < (q.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  apply pos.not_ge
  refine ge_of_tendsto lim' ?_
  filter_upwards [interval] with x hx
  unfold F
  rw [tsum_mul_right, ← add_mul]
  exact (div_le_iff₀ (sub_pos.mpr hx.1)).mp (sub_le_iff_le_add.mp (hC hx))

theorem ap130 (q : ℕ) (hq : 0 < q) (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p : ZMod q) = 1) ∧
      B < ∑ p ∈ P, (1:ℝ)/p := by
  let : NeZero q := ⟨hq.ne'⟩
  by_contra! h
  apply apDivergence130 (a := (1 : ZMod q)) isUnit_one
  refine summable_of_sum_le (c := B+1) ?_ ?_
  · intro n
    change (0 : ℝ) ≤ if n.Prime ∧ (n : ZMod q) = 1 then 1 / (n:ℝ) else 0
    split <;> positivity
  intro U
  rw [← sum_filter]
  let P := U.filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = 1
  change (∑ p ∈ P, (1:ℝ)/p) ≤ B+1
  have small : (∑ p ∈ P.erase 2, (1:ℝ)/p) ≤ B := by
    apply h
    intro p hp
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨pr,c⟩ := (mem_filter.mp mem).2
    exact ⟨pr,lt_of_le_of_ne pr.two_le ne.symm,c⟩
  by_cases two : 2 ∈ P
  · rw [← sum_erase_add _ _ two]
    exact add_le_add small (by norm_num)
  · rw [erase_eq_of_notMem two] at small
    exact small.trans (by linarith)
end

theorem cut130
    (K Q : ℕ) : ∃ M : ℕ, ∀ m q v : ℕ, M ≤ m → q % 4 = 3 → 4*m = q*v^2+1 →
    (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) → 10000*P.card^2 ≤ m →
      ∑ p ∈ P, (∑ y ∈ range p,
        if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1)) then (1:ℝ) else 0) / p ≤
        2*(K:ℝ)) → Q ≤ q := by
  choose! P hP hB using fun (q : ℕ) (hq : 0 < q) => ap130 q hq (2*(K:ℝ))
  let cost (q : ℕ) := max (10000*(P q).card^2) ((P q).sup id)
  refine ⟨(range Q).sup cost, ?_⟩
  intro m q v hm hq rep bound
  by_contra! h
  have qp : 0 < q := by omega
  have small : cost q ≤ m := (Finset.le_sup (f := cost) (mem_range.mpr h)).trans hm
  obtain ⟨size,lim⟩ := max_le_iff.mp small
  have allp (p : ℕ) (hp : p ∈ P q) : p.Prime ∧ p ≤ m :=
    ⟨(hP q qp p hp).1, (Finset.le_sup (f := id) hp).trans lim⟩
  apply (hB q qp).not_ge
  refine le_trans (sum_le_sum ?_) (bound (P q) allp size)
  intro p hp
  obtain ⟨prime,po,one⟩ := hP q qp p hp
  have mod : (p:ℤ) % q = 1 % (q:ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff',Int.cast_natCast,Int.cast_one]
    exact one
  have low := disc130 rep hq prime po
  rw [jacobiSym.mod_left' mod,jacobiSym.one_left,Int.cast_one] at low
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem shift130 (m : ℕ) (hm : 1 < m) :
    ((Icc 1 m).filter (fun x => (x^2-x+m).Prime)).card =
    ((Icc 1 m).filter (fun x => (x^2+x+m).Prime)).card + (if m.Prime then 1 else 0) := by
  let f (x : ℕ) := if (x^2+x+m).Prime then 1 else 0
  have last : f m = 0 := by
    have comp : ¬ (m^2+m+m).Prime :=
      Nat.not_prime_of_mul_eq (a := m) (b := m+2) (by ring) hm.ne' (by omega)
    exact if_neg comp
  have first : f 0 = (if m.Prime then 1 else 0) := by simp [f]
  have shift (x : ℕ) : (1+x)^2 - (1+x) + m = x^2+x+m := by
    rw [show (1+x)^2 = x^2 + x + (1+x) by ring, Nat.add_sub_cancel]
  have sums (g : ℕ → ℕ) : (∑ x ∈ Icc 1 m, g x) = ∑ x ∈ range m, g (1+x) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [card_filter,sums,card_filter,sums]
  simp_rw [shift]
  calc
    (∑ x ∈ range m, f x) = ∑ x ∈ range (m+1), f x := by rw [sum_range_succ,last,add_zero]
    _ = (∑ x ∈ range m, f (1+x)) + (if m.Prime then 1 else 0) := by
      rw [sum_range_succ',first]
      simp_rw [add_comm 1]

theorem shiftBound130 (m K : ℕ) (hm : 1 < m) (hk : 2*K ≤ m)
    (good : m ≤ K * ((Icc 1 m).filter (fun x => (x^2-x+m).Prime)).card) :
    m ≤ (2*K) * ((Icc 1 m).filter (fun x => (x^2+x+m).Prime)).card := by
  rw [shift130 m hm,Nat.mul_add] at good
  rw [Nat.mul_assoc]
  split at good <;> simp only [Nat.mul_one,Nat.mul_zero] at good <;> omega

/-- For every positive integer d, the admissible squarefree parts are
sparse even on the scale of the power 1/(3d). -/
theorem kernel130 (K : ℕ) (F : ℕ → Prop) [DecidablePred F]
    (good : ∀ q, F q → Squarefree q ∧ q % 4 = 3 ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
        ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 4*(K:ℝ)) :
    ∀ d : ℕ, 0 < d → ∃ k : ℕ, 2 ≤ k ∧ ∃ C : ℝ, ∀ᶠ t : ℕ in Filter.atTop,
      (((Ico (t^(6*d*k)) ((t+1)^(6*d*k))).filter F).card:ℝ) ≤ C * (t:ℝ)^(2*k) := by
  intro d dp
  let k := 9*d * (12*3^(2*(2*K)))
  have gt : 36*d < k := by
    have pos : 0 < 3^(2*(2*K)) := by positivity
    unfold k
    nlinarith
  have kp : 0 < k := by omega
  have zp : 0 < 36*d := by omega
  refine ⟨k,by omega, ((Ico (36*d) k).card:ℝ)*(2*(k:ℝ)^(3*k)), ?_⟩
  have lim : Tendsto (fun t : ℕ => t^(9*d)) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_self_pow (by omega) t) tendsto_id
  filter_upwards [lim.eventually (primeMass129 (2*K)), eventually_ge_atTop 40000] with t band ht
  change 2*((↑(2*K:ℕ)):ℝ)+1 ≤
    ∑ p ∈ Nat.primesLE ((t^(9*d))^(12*3^(2*(2*K)))) \ Nat.primesLE ((t^(9*d))^4), (1:ℝ)/p at band
  rw [← pow_mul,← pow_mul, show 9*d*4 = 36*d by ring,Nat.cast_mul,Nat.cast_ofNat,
    ← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] at band
  let E := (Ico (t^(6*d*k)) ((t+1)^(6*d*k))).filter F
  let S (r : ℕ) := E.filter fun q => 1/(k:ℝ) ≤
    ∑ p ∈ Nat.primesLE (t^(r+1)) \ Nat.primesLE (t^r), -(jacobiSym (p:ℤ) q : ℝ) / (p:ℝ)
  have cov : E ⊆ (Ico (36*d) k).biUnion S := by
    intro q i
    have lo : t^(6*k) ≤ q := by
      refine le_trans (Nat.pow_le_pow_right (by omega : 0 < t) ?_) (mem_Ico.mp (mem_filter.mp i).1).1
      exact Nat.mul_le_mul_right k (by omega)
    obtain ⟨r,mr,hr⟩ := force130 gt zp ht lo band (good q (mem_filter.mp i).2).2.2
    exact mem_biUnion.mpr ⟨r,mr,mem_filter.mpr ⟨i,hr⟩⟩
  have one (r : ℕ) (mr : r ∈ Ico (36*d) k) :
      ((S r).card:ℝ) ≤ 2*(k:ℝ)^(3*k) * (t:ℝ)^(2*k) := by
    refine bsize130 d k r t kp (mem_Ico.mp mr).1 (by omega) (S r) ?_
      (fun q i => (mem_filter.mp i).2)
    intro q i
    obtain ⟨iq,fq⟩ := mem_filter.mp (mem_filter.mp i).1
    exact ⟨(good q fq).1,(good q fq).2.1,(mem_Ico.mp iq).2⟩
  calc
    _ ≤ ∑ r ∈ Ico (36*d) k, ((S r).card:ℝ) := by
      exact_mod_cast (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _r ∈ Ico (36*d) k, 2*(k:ℝ)^(3*k) * (t:ℝ)^(2*k) := sum_le_sum one
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

theorem kernelsum130 (F : ℕ → Prop) [DecidablePred F]
    (h : ∀ d : ℕ, 0 < d → ∃ k : ℕ, 2 ≤ k ∧ ∃ C : ℝ, ∀ᶠ t : ℕ in Filter.atTop,
      (((Ico (t^(6*d*k)) ((t+1)^(6*d*k))).filter F).card:ℝ) ≤ C * (t:ℝ)^(2*k))
    (s : ℝ) (hs : 0 < s) :
    Summable (fun q : ℕ => if F q then 1 / (q:ℝ)^s else 0) := by
  -- Choose the width exponent e so that e*s exceeds the counting exponent by at least 2.
  obtain ⟨d,hd⟩ := exists_nat_gt (1/s)
  have dp : 0 < d := by exact_mod_cast lt_trans (by positivity : 0 < 1/s) hd
  obtain ⟨k,hk,C,hC⟩ := h d dp
  let e := 6*d*k
  have ep : e ≠ 0 := by unfold e; positivity
  have expo : ((2*k+2:ℕ):ℝ) ≤ (e:ℝ)*s := by
    calc
      _ ≤ (6:ℝ)*k := by exact_mod_cast (show 2*k+2 ≤ 6*k by omega)
      _ ≤ (6:ℝ)*k*(d*s) := le_mul_of_one_le_right (by positivity) ((div_lt_iff₀ hs).mp hd).le
      _ = _ := by unfold e; push_cast; ring
  let f := fun q : ℕ => if F q then 1 / (q:ℝ)^s else 0
  have fn (q : ℕ) : 0 ≤ f q := by unfold f; split <;> positivity
  let g := fun t : ℕ => ∑ q ∈ Ico (t^e) ((t+1)^e), f q
  have gn (t : ℕ) : 0 ≤ g t := sum_nonneg fun q _ => fn q
  -- Each sufficiently late band is dominated by C/t².
  have sg : Summable g := by
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C)
    filter_upwards [hC,Filter.eventually_ge_atTop (1:ℕ)] with t size tp
    have tr : (1:ℝ) ≤ t := by exact_mod_cast tp
    have tpos : (0:ℝ) < t := lt_of_lt_of_le zero_lt_one tr
    rw [Real.norm_eq_abs,abs_of_nonneg (gn t)]
    let A := (Ico (t^e) ((t+1)^e)).filter F
    calc
      g t = ∑ q ∈ A, 1 / (q:ℝ)^s := by unfold A; rw [sum_filter]
      _ ≤ ∑ _q ∈ A, 1 / (t:ℝ)^(2*k+2) := by
        refine sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity) ?_
        have low := (mem_Ico.mp (mem_filter.mp hq).1).1
        calc
          _ = (t:ℝ)^((2*k+2:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (t:ℝ)^((e:ℝ)*s) := Real.rpow_le_rpow_of_exponent_le tr expo
          _ = ((t:ℝ)^e)^s := Real.rpow_natCast_mul tpos.le e s
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast low) hs.le
      _ = (A.card:ℝ) * (1 / (t:ℝ)^(2*k+2)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ C * (t:ℝ)^(2*k) * (1 / (t:ℝ)^(2*k+2)) :=
        mul_le_mul_of_nonneg_right size (by positivity)
      _ = C * (1 / (t:ℝ)^2) := by rw [pow_add]; field_simp
  -- Consecutive bands telescope to the original partial sums.
  have joined (n : ℕ) : (∑ q ∈ range (n^e), f q) = ∑ t ∈ range n, g t := by
    induction n with
    | zero => simp [zero_pow ep]
    | succ n ih =>
      rw [sum_range_succ,← ih]
      exact (sum_range_add_sum_Ico f (Nat.pow_le_pow_left (Nat.le_succ n) e)).symm
  refine summable_of_sum_range_le (c := ∑' t, g t) fn fun n => ?_
  have step : n ≤ (n+1)^e := le_trans (Nat.le_succ n) (le_self_pow₀ (by omega) ep)
  calc
    _ ≤ ∑ q ∈ range ((n+1)^e), f q :=
      sum_le_sum_of_subset_of_nonneg (range_mono step) fun q _ _ => fn q
    _ = ∑ t ∈ range (n+1), g t := joined (n+1)
    _ ≤ _ := sg.sum_le_tsum _ fun t _ => gn t

/-- Uniform little-o bound using only the local test, valid for an arbitrary
predicate of the parameter. -/
theorem thin130 (K : ℕ) (S : ℕ → Prop) [DecidablePred S]
    (good : ∀ᶠ m : ℕ in atTop, S m → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≤ m) → 10000*P.card^2 ≤ m →
      ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
        then (1:ℝ) else 0) / p ≤ 2*(K:ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (((range N).filter S).card:ℝ) ≤ ε * Real.sqrt N := by
  classical
  let F (q : ℕ) := Squarefree q ∧ q % 4 = 3 ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
        ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 4*(K:ℝ)
  obtain ⟨k,kp,bound⟩ := kernel130 K F (fun _ f => f) 1 (by decide)
  rw [Nat.mul_one] at bound
  obtain ⟨A,hA⟩ := eventually_atTop.1 good
  refine little130 S ?_
  intro ε ep
  obtain ⟨Q,hQ⟩ := tail130 kp F bound ε ep
  obtain ⟨M,hM⟩ := cut130 K Q
  refine ⟨A+M+1, ?_⟩
  intro N E sub mem
  apply hQ N E sub
  intro m i
  obtain ⟨sm,lm⟩ := mem m i
  obtain ⟨q,v,sq,odd,rep⟩ := rep130 (by omega : 0 < m)
  have loc := hA m (by omega) sm
  exact ⟨q,v,⟨sq,odd,remove130 rep odd loc⟩,hM m q v (by omega) odd rep loc,rep⟩

/-- The non-strict threshold covers both A356751 and A356756. The
formula is counted at positions 1 through m, with either sign. -/
theorem either130 (K : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun m => 0 < m ∧
        (m ≤ K * ((Icc 1 m).filter (fun x => (x^2-x+m).Prime)).card ∨
         m ≤ K * ((Icc 1 m).filter (fun x => (x^2+x+m).Prime)).card)).card:ℝ) ≤
          ε * Real.sqrt N := by
  apply thin130 (2*K)
  filter_upwards [eventually_ge_atTop (2*K+2)] with m h
  rintro ⟨hm,hc⟩
  refine rootGeneral129 hm ?_
  rcases hc with neg|pos
  · exact shiftBound130 m K (by omega) (by omega) neg
  · exact pos.trans (Nat.mul_le_mul_right _ (by omega))

/-- The distinct squarefree parts are thinner still. -/
theorem powers130 (K : ℕ) (s : ℝ) (hs : 0 < s) :
    ∀ F : ℕ → Prop, ∀ [DecidablePred F],
    (∀ q, F q → Squarefree q ∧ q % 4 = 3 ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
        ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 4*(K:ℝ)) →
    Summable (fun q : ℕ => if F q then 1 / (q:ℝ)^s else 0) := by
  intro F inst good
  exact kernelsum130 F (kernel130 K F good) s hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2610f9a249be96b46ce10e9102729849823848f8/reductions/oeis-a356756.R1.H1.R1.lean#L436-L488
-- Credit: @para1lel for the second moment proof at the half threshold.
-- Here we allow the loss of the value m at the left endpoint.
set_option maxHeartbeats 1200000 in
/-- A prime proportion of at least 0.498 forces the sum of local root densities below
1.01 on *every* collection of at most √m/100 primes. Their product need
not be small. Apply the moment bound at one plus the mean (Cantelli). -/
theorem tight130 {m : ℕ} (hm : 0 < m) (hgood : 498*m ≤ 1000 * ((Icc 1 m).filter (fun x => (x^2 + x + m).Prime)).card)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ m) (hsize : 10000*P.card^2 ≤ m) :
    ∑ p ∈ P,
      (∑ t ∈ range p, if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) / p ≤
        101/100 := by
  let f (p : ℕ) (x : ZMod p) := if (m : ZMod p) = -((x+1)^2+(x+1)) then (1:ℝ) else 0
  let a (p : ℕ) :=
    (∑ t ∈ range p, if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) / p
  let A := ∑ p ∈ P, a p
  have ha : 0 ≤ A := sum_nonneg fun p i => div_nonneg
    (roots_bounds p (hp p i).1 _).1 (by positivity)
  have up := second_moment m P (fun p i => (hp p i).1) f a 1 (A+1) (by norm_num)
    (by norm_num) (by positivity) (by
      intro p i hne
      have he : (p:ℝ)*a p =
          (∑ t ∈ range p,
            if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) :=
        mul_div_cancel₀ _ (by exact_mod_cast hne.out)
      refine ⟨fun x => ?_, ?_, he.le.trans (roots_bounds p (hp p i).1 _).2⟩
      · unfold f; split <;> norm_num
      · rw [he]; exact (period_sum (f p)).symm)
  let E := (range m).filter fun t => ((t+1)^2+(t+1)+m).Prime
  have low : E.card * (A+1)^2 ≤ ∑ t ∈ range m, (A+1 - ∑ p ∈ P, f p t)^2 := by
    have sub : E ⊆ range m := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t ht => ?_
    have hq := (mem_filter.mp ht).2
    have hz : ∑ p ∈ P, f p t = 0 := by
      apply sum_eq_zero
      intro p i
      apply if_neg
      intro he
      have hd : p ∣ (t+1)^2+(t+1)+m := by
        apply (ZMod.natCast_eq_zero_iff _ p).mp
        push_cast
        rw [he]; ring
      have eq := (Nat.prime_dvd_prime_iff_eq (hp p i).1 hq).mp hd
      have := (hp p i).2
      omega
    rw [hz,sub_zero]
  have ec : 498*(m:ℝ) ≤ 1000*E.card := by rw [prime_positions] at hgood; exact_mod_cast hgood
  have full : 498*(m:ℝ)*(A+1)^2 ≤ 1000*(m*((A+1-A)^2 + 1*A) + 4*P.card^2 + 4*(A+1)*P.card) := by
    linarith only [low,up,mul_le_mul_of_nonneg_right ec (sq_nonneg (A+1))]
  have hs : 10000*(P.card:ℝ)^2 ≤ m := by exact_mod_cast hsize
  have hs' : 10000*(P.card:ℝ) ≤ m := by
    exact_mod_cast (show 10000*P.card ≤ m from le_trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) P.card)) hsize)
  change A ≤ 101/100
  by_contra! h
  have mm : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)*(A+1)*(A-101/100) := by exact mul_pos (by positivity) (by linarith)
  linarith only [full,hs,mul_le_mul_of_nonneg_right hs' (show 0 ≤ A+1 by positivity),
    hpos, mul_nonneg mm.le ha, mm]


/-- Removing square factors of the discriminant can only lose a factor
two in the local density test. This produces a test in q alone. -/
theorem removeTight130 {m q v : ℕ} (rep : 4*m = q*v^2+1) (hq : q % 4 = 3)
    (test : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) → 10000*P.card^2 ≤ m →
      ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
        then (1:ℝ) else 0) / p ≤ 101/100) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
      ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 202/100 := by
  intro P hp hsize
  have vp : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega] at rep
    simp at rep
  have le : q ≤ q*v^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h := test P (fun p i => ⟨(hp p i).1,by have := (hp p i).2.2;omega⟩) (by omega)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)).trans (by linarith))
  rw [mul_sum]
  exact sum_le_sum fun p i => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (disc130 rep hq (hp p i).1 (hp p i).2.1) (by positivity)


/-- For q ≡ 3 mod 4, stop when the odd primes with Jacobi symbol +1
have accumulated reciprocal mass greater than 1.01. This always happens
by done130, even restricting to primes congruent to 1 modulo q. -/
def H1 : Prop :=
  ∀ q : ℕ, q % 4 = 3 → ∃ B : ℕ, 101/100 <
    ∑ p ∈ (Nat.primesLE B).filter (fun p : ℕ => 2 < p ∧ jacobiSym (p:ℤ) q = 1), (1:ℝ)/p

/-- Only squarefree kernels passing the local tests remain. For each
kernel use the first stopping point B and check the bounded range of
parameters below the displayed cutoff. -/
def H2 : Prop :=
  ∀ q : ℕ, Squarefree q → q % 4 = 3 →
    (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
      ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 202/100) →
    ∀ B : ℕ,
    101/100 < ∑ p ∈ (Nat.primesLE B).filter (fun p : ℕ => 2 < p ∧ jacobiSym (p:ℤ) q = 1), (1:ℝ)/p →
    (∀ b < B,
      ∑ p ∈ (Nat.primesLE b).filter (fun p : ℕ => 2 < p ∧ jacobiSym (p:ℤ) q = 1), (1:ℝ)/p ≤ 101/100) →
    ∀ m v : ℕ, 4*m = q*v^2+1 → Odd m → ¬ 3 ∣ m → 377 < m →
      m < max B (10000*((Nat.primesLE B).filter
        (fun p : ℕ => 2 < p ∧ jacobiSym (p:ℤ) q = 1)).card^2) →
      2 * (((Icc 1 m).filter fun x => (x^2+x+m).Prime).card + if m.Prime then 1 else 0) ≤ m

theorem done130 : H1 := by
  intro q hq
  obtain ⟨P,hP,h⟩ := ap130 q (by omega) (101/100)
  refine ⟨P.sup id,h.trans_le (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))⟩
  intro p i
  obtain ⟨pr,po,one⟩ := hP p i
  have mod : (p:ℤ) % q = 1 % (q:ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff',Int.cast_natCast,Int.cast_one]
    exact one
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_sup (f := id) i,pr⟩,po,
    (jacobiSym.mod_left' mod).trans (jacobiSym.one_left q)⟩

theorem final130 (a : H1) (b : H2) :
    ∀ m : ℕ, Odd m → ¬ 3 ∣ m → 377 < m →
    ¬ (0 < m ∧ m < 2 * ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime)).card) := by
  intro m odd nd big good
  obtain ⟨q,v,sq,hq,rep⟩ := rep130 good.1
  have rich := good.2
  rw [shift130 m (by omega)] at rich
  have loc := tight130 good.1 (by split at rich <;> omega)
  have test := removeTight130 rep hq loc
  have ex := a q hq
  let B := Nat.find ex
  have hit := Nat.find_spec ex
  have low := b q sq hq test B hit (fun c h => le_of_not_gt (Nat.find_min ex h))
    m v rep odd nd big
  apply rich.not_ge
  apply low
  by_contra! h
  obtain ⟨hb,size⟩ := max_le_iff.mp h
  let P := (Nat.primesLE B).filter (fun p : ℕ => 2 < p ∧ jacobiSym (p:ℤ) q = 1)
  have hp (p) (i : p ∈ P) : p.Prime ∧ p ≤ m := by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp i).1
    exact ⟨pr,le.trans hb⟩
  apply hit.not_ge
  refine le_trans (sum_le_sum ?_) (loc P hp size)
  intro p i
  obtain ⟨po,one⟩ := (mem_filter.mp i).2
  have lo := disc130 rep hq (hp p i).1 po
  rw [one,Int.cast_one] at lo
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Every remaining squarefree kernel in H2 belongs to a single set with
a convergent reciprocal power sum at every positive exponent. -/
theorem admissible130 (s : ℝ) (hs : 0 < s) :
    let F (q : ℕ) := Squarefree q ∧ q % 4 = 3 ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p ≤ q) → 40000*P.card^2 ≤ q →
        ∑ p ∈ P, (1 + (jacobiSym (p:ℤ) q : ℝ)) / p ≤ 202/100
    Summable (fun q : ℕ => if F q then 1 / (q:ℝ)^s else 0) := by
  intro F
  refine powers130 1 s hs F ?_
  rintro q ⟨sq,odd,test⟩
  exact ⟨sq,odd,fun P hp size => (test P hp size).trans (by norm_num)⟩

/-- The outstanding computation follows from the original exclusion. -/
theorem reverse130
    (h : ∀ m : ℕ, Odd m → ¬ 3 ∣ m → 377 < m →
      ¬ (0 < m ∧ m < 2 * ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime)).card)) :
    H2 := by
  intro q _ _ _ B _ _ m v _ odd nd big _
  by_contra! hgt
  exact h m odd nd big ⟨by omega,by rwa [shift130 m (by omega)]⟩

theorem main : H1 → H2 → OMA.R_oeis_a356751_R2.H2 := by
  exact final130

end OMA.R_oeis_a356751_R2_H2_R2
