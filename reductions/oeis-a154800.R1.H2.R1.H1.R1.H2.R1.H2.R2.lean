import OMAReductions.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1

-- Reduction oeis-a154800.R1.H2.R1.H1.R1.H2.R1.H2.R2 of step oeis-a154800.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1_H2_R2

/-!
A divisor decomposition for the binary Goldbach problem on multiples of six.

Write p = 6a+1 and q = 6k-p. For squarefree q > 1, put
  T(q) = ∑_{de=q, d<e} μ(d) log(e/d).
Swapping the divisors gives μ(q)μ(d) = μ(e). Subtracting the swapped
sum replaces the positive part of the logarithm by the full logarithm.
Möbius inversion then gives (1 - μ(q)) T(q) = 2 Λ(q).

H1 concerns primes in progressions with moduli at most √(6k).
H2 bounds a signed Möbius correlation. Both are open inputs. The
one-sided gap between the bounds yields a lower bound k on the sum
of 2 log(p) Λ(q) over prime p and squarefree q. The squarefree
restriction is important because q ≡ 5 mod 6 does not exclude prime
cubes, for instance 6 · 820 = 7 + 17³.
-/

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.Moebius

private theorem complement_mu {n d : ℕ} (hs : Squarefree n) (hd : d ∣ n) :
    (μ n : ℝ) * (μ d : ℝ) = (μ (n / d) : ℝ) := by
  have h : Squarefree (n / d * d) := (Nat.div_mul_cancel hd).symm ▸ hs
  obtain ⟨hc, _, hsd⟩ := Nat.squarefree_mul_iff.mp h
  have he : μ n = μ (n / d) * μ d := by
    simpa only [Nat.div_mul_cancel hd] using
      isMultiplicative_moebius.map_mul_of_coprime hc
  have he' : μ n * μ d = μ (n / d) := by
    rw [he, mul_assoc, ← sq, moebius_sq_eq_one_of_squarefree hsd, mul_one]
  exact_mod_cast he'

private theorem parity_identity {n : ℕ} (hn : 1 < n) (hs : Squarefree n) :
    (1 - (μ n : ℝ)) *
      (∑ d ∈ n.divisors, (μ d : ℝ) * max (Real.log ↑(n / d) - Real.log ↑d) 0) =
      2 * vonMangoldt n := by
  have hz : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
    have hz' : ∑ d ∈ n.divisors, μ d = 0 := by
      rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply, if_neg hn.ne']
    exact_mod_cast hz'
  have hl : vonMangoldt n =
      ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ↑(n / d) := by
    rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
    simp only [intCoe_apply, log_apply]
    exact Nat.sum_divisorsAntidiagonal (fun d e => (μ d : ℝ) * Real.log ↑e)
  have hr :
      (μ n : ℝ) * (∑ d ∈ n.divisors, (μ d : ℝ) *
          max (Real.log ↑(n / d) - Real.log ↑d) 0) =
      ∑ d ∈ n.divisors, (μ d : ℝ) * max (Real.log ↑d - Real.log ↑(n / d)) 0 := by
    rw [Finset.mul_sum, ← Nat.sum_div_divisors n
      (fun d => (μ d : ℝ) * max (Real.log ↑d - Real.log ↑(n / d)) 0)]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdv, hn0⟩ := Nat.mem_divisors.mp hd
    rw [← mul_assoc, complement_mu hs hdv, Nat.div_div_self hdv hn0]
  rw [sub_mul, one_mul, hr, hl]
  conv_rhs => rw [← sub_zero (2 * _), ← mul_zero (Real.log n), ← hz]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_mem_divisors hd
  have hq0 := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) hdv) hd0
  have hlog : Real.log (n : ℝ) = Real.log ↑(n / d) + Real.log ↑d := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.div_mul_cancel hdv]
  rw [hlog]
  rcases le_total (Real.log ↑(n / d)) (Real.log ↑d) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

private theorem prime_of_squarefree_weight {n : ℕ}
    (hs : Squarefree n) (h : vonMangoldt n ≠ 0) : n.Prime := by
  obtain ⟨p, k, hp, hk, rfl⟩ := vonMangoldt_ne_zero_iff.mp h
  have he : k = 1 := by
    by_contra he
    have hu := hs p (by rw [← sq]; exact pow_dvd_pow p (by omega : 2 ≤ k))
    exact hp.not_isUnit hu
  simpa only [he, pow_one] using Nat.prime_iff.mpr hp

private theorem short_sum {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    (∑ d ∈ n.divisors, (μ d : ℝ) * max (Real.log ↑(n / d) - Real.log ↑d) 0) =
    ∑ d ∈ Icc 1 (Nat.sqrt N), if d ∣ n ∧ d * d ≤ n then
      (μ d : ℝ) * (Real.log ↑(n / d) - Real.log ↑d) else 0 := by
  have hset : n.divisors.filter (fun d => d * d ≤ n) =
      (Icc 1 (Nat.sqrt N)).filter (fun d => d ∣ n ∧ d * d ≤ n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, hd'⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hd, Nat.le_sqrt.mpr (hd'.trans hle)⟩,
        (Nat.mem_divisors.mp hd).1, hd'⟩
    · rintro ⟨_, hd, hd'⟩
      exact ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hd'⟩
  rw [← Finset.sum_filter, ← hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hdv := (Nat.mem_divisors.mp hd).1
  have hq0 := Nat.div_pos (Nat.le_of_dvd hn hdv) hd0
  by_cases he : d * d ≤ n
  · have h : Real.log (d : ℝ) ≤ Real.log ↑(n / d) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_div_iff_mul_le hd0).mpr he)
    rw [if_pos he, max_eq_left (sub_nonneg.mpr h)]
  · have h : Real.log ↑(n / d) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (by positivity)
        (by exact_mod_cast (lt_of_not_ge (mt (Nat.le_div_iff_mul_le hd0).mp he)).le)
    rw [if_neg he, max_eq_right (sub_nonpos.mpr h), mul_zero]

/-- A lower bound for primes in residue classes modulo short divisors.
The inner divisibility condition fixes 6a+1 modulo d. -/
def H1 : Prop :=
  ∀ k : ℕ, 634 < k →
    let q := fun a : ℕ => 6 * k - (6 * a + 1)
    let s := (range k).filter fun a => (6 * a + 1).Prime ∧ Squarefree (q a)
    8 * (k : ℝ) ≤ ∑ d ∈ Icc 1 (Nat.sqrt (6 * k)), (μ d : ℝ) *
      ∑ a ∈ s, if d ∣ q a ∧ d * d ≤ q a then
        Real.log ↑(6 * a + 1 : ℕ) * (Real.log ↑(q a / d) - Real.log ↑d) else 0

/-- One-sided parity cancellation over shifted primes. No squarefree
condition is needed here since the outer Möbius weight enforces it. -/
def H2 : Prop :=
  ∀ k : ℕ, 634 < k →
    let q := fun a : ℕ => 6 * k - (6 * a + 1)
    (∑ a ∈ (range k).filter (fun a => (6 * a + 1).Prime),
      Real.log ↑(6 * a + 1 : ℕ) * (μ (q a) : ℝ) *
        ∑ d ∈ (q a).divisors, (μ d : ℝ) *
          max (Real.log ↑(q a / d) - Real.log ↑d) 0) ≤ 7 * (k : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hA hB k hk
  let q := fun a : ℕ => 6 * k - (6 * a + 1)
  let P := (range k).filter fun a => (6 * a + 1).Prime
  let S := (range k).filter fun a => (6 * a + 1).Prime ∧ Squarefree (q a)
  let w := fun a : ℕ => Real.log ↑(6 * a + 1 : ℕ)
  let T := fun n : ℕ => ∑ d ∈ n.divisors, (μ d : ℝ) *
    max (Real.log ↑(n / d) - Real.log ↑d) 0
  have hq (a : ℕ) (ha : a ∈ S) : 1 < q a := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    unfold q
    omega
  have h₁ : 8 * (k : ℝ) ≤ ∑ a ∈ S, w a * T (q a) := by
    refine (hA k hk).trans_eq ?_
    dsimp only
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    unfold T
    rw [short_sum (lt_trans Nat.zero_lt_one (hq a ha)) (Nat.sub_le (6*k) (6*a+1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold w
    split <;> ring
  have h₂ : (∑ a ∈ S, w a * (μ (q a) : ℝ) * T (q a)) ≤ 7 * (k : ℝ) := by
    have hsub : S ⊆ P := by
      intro a ha
      obtain ⟨ha', hp, _⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha', hp⟩
    refine le_trans (le_of_eq (Finset.sum_subset hsub ?_)) (hB k hk)
    intro a ha hna
    obtain ⟨ha', hp⟩ := Finset.mem_filter.mp ha
    have hns : ¬ Squarefree (q a) :=
      fun hs => hna (Finset.mem_filter.mpr ⟨ha', hp, hs⟩)
    simp only [moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, mul_zero, zero_mul]
  have hm : (k : ℝ) ≤ ∑ a ∈ S, 2 * w a * vonMangoldt (q a) := by
    have he := sub_le_sub h₁ h₂
    rw [← Finset.sum_sub_distrib] at he
    refine le_trans (by linarith : (k : ℝ) ≤ 8 * k - 7 * (k : ℝ)) (he.trans_eq ?_)
    refine Finset.sum_congr rfl fun a ha => ?_
    have hs := (Finset.mem_filter.mp ha).2.2
    have hi := parity_identity (hq a ha) hs
    unfold T
    linear_combination w a * hi
  have hpos := lt_of_lt_of_le (by positivity : 0 < (k : ℝ)) hm
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨ha', hp, hs⟩ := Finset.mem_filter.mp ha
  have hprime := prime_of_squarefree_weight hs (right_ne_zero_of_mul hne)
  have hak := Finset.mem_range.mp ha'
  refine ⟨a, k - 1 - a, by omega, hp, ?_⟩
  rwa [show 6 * (k - 1 - a) + 5 = q a by unfold q; omega]

end OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1_H2_R2
