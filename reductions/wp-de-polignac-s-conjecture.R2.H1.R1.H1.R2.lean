import OMAReductions.R_wp_de_polignac_s_conjecture_R2_H1_R1

-- Credit: @kumagi
/-! A hyperbola decomposition of the logarithmically weighted prime-pair problem. -/
namespace OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R2

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Fold the two logarithmic Möbius identities about the diagonal.
Square divisors on the diagonal carry zero weight. -/
lemma folded (n : ℕ) :
    (∑ z ∈ n.divisorsAntidiagonal with z.1 < z.2,
      ((μ z.1 : ℝ) - μ z.2) * (Real.log z.2 - Real.log z.1)) = 2 * Λ n := by
  let T := n.divisorsAntidiagonal
  let f (z : ℕ × ℕ) := (μ z.1 : ℝ) * (Real.log z.2 - Real.log z.1)
  have whole : ∑ z ∈ T, f z = 2 * Λ n := by
    simp only [f, T, mul_sub, sum_sub_distrib]
    have hx : (∑ z ∈ n.divisorsAntidiagonal, (μ z.1 : ℝ) * Real.log z.2) = Λ n := by
      simpa only [ArithmeticFunction.mul_apply, log_apply, intCoe_apply] using
        congrArg (fun g : ArithmeticFunction ℝ => g n) moebius_mul_log_eq_vonMangoldt
    have hy : (∑ z ∈ n.divisorsAntidiagonal, (μ z.1 : ℝ) * Real.log z.1) = -Λ n := by
      rw [Nat.sum_divisorsAntidiagonal (fun i _ => (μ i : ℝ) * Real.log i)]
      exact sum_moebius_mul_log_eq
    rw [hx, hy]
    ring
  have flip : (∑ z ∈ T with z.2 < z.1, f z) =
      ∑ z ∈ T with z.1 < z.2, f z.swap := by
    refine sum_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · intro z hz
      exact mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr (mem_filter.mp hz).1,
        (mem_filter.mp hz).2⟩
    · intro z hz
      exact mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr (mem_filter.mp hz).1,
        (mem_filter.mp hz).2⟩
  have drop : (∑ z ∈ T with ¬ z.1 < z.2, f z) = ∑ z ∈ T with z.2 < z.1, f z := by
    apply Eq.symm
    refine sum_subset (fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, not_lt_of_ge (mem_filter.mp hz).2.le⟩) ?_
    intro z hz h
    have hle := le_of_not_gt (mem_filter.mp hz).2
    have eq := hle.eq_or_lt.resolve_right (fun hlt => h (mem_filter.mpr ⟨(mem_filter.mp hz).1, hlt⟩))
    simp [f, eq]
  rw [← sum_filter_add_sum_filter_not T (fun z => z.1 < z.2), drop, flip, ← sum_add_distrib] at whole
  refine Eq.trans (sum_congr rfl ?_) whole
  intro z _
  simp only [f, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Regroup the triangular sum by the product, keeping the prime condition
only on the shifted product. The subtraction on naturals introduces no
extra points since zero is not prime. -/
lemma triangle (d N : ℕ) :
    (∑ z ∈ (range N ×ˢ range N) with
        z.1 < z.2 ∧ z.1 * z.2 < N ∧ (z.1 * z.2 - d).Prime,
      ((μ z.1 : ℝ) - μ z.2) * (Real.log z.2 - Real.log z.1) / ↑(z.1 * z.2)) =
    2 * ∑ n ∈ range N with (n-d).Prime, Λ n / n := by
  let B := (range N).filter (fun n => (n-d).Prime)
  let T (n : ℕ) := n.divisorsAntidiagonal.filter fun z => z.1 < z.2
  let w (n : ℕ) (z : ℕ × ℕ) :=
    ((μ z.1 : ℝ) - μ z.2) * (Real.log z.2 - Real.log z.1) / (n : ℝ)
  trans ∑ n ∈ B, ∑ z ∈ T n, w n z
  · rw [sum_sigma' B T w]
    refine sum_bij' (fun z _ => ⟨z.1 * z.2, z⟩) (fun v _ => v.2) ?_ ?_
      (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨_, hlt, hN, hp⟩ := mem_filter.mp hz
      have := hp.pos
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hN, hp⟩,
        mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by dsimp; omega⟩, hlt⟩⟩
    · rintro ⟨n, a, b⟩ hv
      obtain ⟨hn, hz⟩ := mem_sigma.mp hv
      obtain ⟨hN, hp⟩ := mem_filter.mp hn
      obtain ⟨hab, hlt⟩ := mem_filter.mp hz
      obtain ⟨eq, ne⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      change a * b = n at eq
      subst n
      have ha := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (dvd_mul_right a b)
      have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (dvd_mul_left b a)
      have h := mem_range.mp hN
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (ha.trans_lt h), mem_range.mpr (hb.trans_lt h)⟩, hlt, h, hp⟩
    · rintro ⟨n, z⟩ hv
      have e : z.1 * z.2 = n :=
        (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hv).2).1).1
      subst n
      rfl
  · rw [mul_sum]
    refine sum_congr rfl ?_
    intro n _
    dsimp only [w, T]
    rw [← sum_div, folded, mul_div_assoc]

/-- Proper prime powers are harmless even before restricting the other endpoint. -/
lemma powers : Summable (fun n : ℕ => (if n.Prime then 0 else Λ n) / n) := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr ?_
  intro n
  have h : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [vonMangoldt.residueClass, h]

lemma log_bound (p d : ℕ) (hp : p.Prime) :
    Real.log ↑(p+d) ≤ ((d : ℝ)+1) * ((Nat.log 2 p : ℝ)+1) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hu : (p : ℝ) < 2 ^ (Nat.log 2 p + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hb : Real.log p ≤ (Nat.log 2 p : ℝ)+1 := by
    have h := Real.log_le_log hp0 hu.le
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (Nat.log 2 p : ℝ) + 1))
  rw [Nat.cast_add]
  have hc : (p : ℝ) + d ≤ p * ((d : ℝ) + 1) := by nlinarith
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_mul hp0.ne' (by positivity)] at h
  have hd := Real.log_le_sub_one_of_pos (by positivity : 0 < (d : ℝ)+1)
  nlinarith [show 0 ≤ (d : ℝ) * Nat.log 2 p by positivity]

/-- Summability in the original problem would bound the shifted
von Mangoldt sum, including all powers, uniformly in the cutoff. -/
lemma transfer (d : ℕ)
    (h : Summable (fun p : ℕ => if p.Prime ∧ (p + d).Prime then
      ((Nat.log 2 p : ℝ) + 1) / p else 0)) :
    Summable (fun n : ℕ => if (n-d).Prime then Λ n / n else 0) := by
  have hp : Summable (fun n : ℕ => if (n-d).Prime ∧ n.Prime then Λ n / n else 0) := by
    apply (summable_nat_add_iff d).mp
    refine ((h.mul_left ((d : ℝ)+1))).of_nonneg_of_le ?_ ?_
    · intro p
      split_ifs <;> positivity [vonMangoldt_nonneg (n := p+d)]
    · intro p
      rw [Nat.add_sub_cancel]
      split_ifs with hpair
      · rw [vonMangoldt_apply_prime hpair.2, ← mul_div_assoc]
        exact div_le_div₀ (by positivity) (log_bound p d hpair.1)
          (by exact_mod_cast hpair.1.pos) (by exact_mod_cast Nat.le_add_right p d)
      · simp
  refine (hp.add powers).of_nonneg_of_le ?_ ?_
  · intro n
    split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  · intro n
    by_cases a : (n-d).Prime <;> by_cases b : n.Prime <;>
      simp [a, b, div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma harmonic :
    Tendsto (fun N : ℕ => ∑ p ∈ range N with p.Prime, (1 : ℝ) / p) atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := {p : ℕ | p.Prime}.indicator (fun p => (1 : ℝ) / p))
    (by intro n; simp only [Set.indicator, Set.mem_ofPred_eq]; split <;> positivity)).mp
    not_summable_one_div_on_primes
  simpa only [sum_filter, Set.indicator, Set.mem_ofPred_eq] using h

/-- Small factor: a lower bound for a signed sum of prime progression
weights, with the modulus a below the square root of the product. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → Even d →
    ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ range N with p.Prime, (1 : ℝ) / p) / 2 ≤
        ∑ z ∈ (range N ×ˢ range N) with
            z.1 < z.2 ∧ z.1 * z.2 < N ∧ (z.1 * z.2 - d).Prime,
          (μ z.1 : ℝ) * (Real.log z.2 - Real.log z.1) / ↑(z.1 * z.2)

/-- Large factor: one-sided Möbius cancellation is only needed along
an unbounded sequence of cutoffs, which may depend on the shift. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → Even d →
    ∃ᶠ N : ℕ in atTop,
      (∑ z ∈ (range N ×ˢ range N) with
          z.1 < z.2 ∧ z.1 * z.2 < N ∧ (z.1 * z.2 - d).Prime,
        (μ z.2 : ℝ) * (Real.log z.2 - Real.log z.1) / ↑(z.1 * z.2)) ≤
      (∑ p ∈ range N with p.Prime, (1 : ℝ) / p) / 4

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1.H1 := by
  intro small large d hd hu he hs
  let f := fun n : ℕ => if (n-d).Prime then Λ n / n else 0
  have hf : Summable f := transfer d hs
  have hbig := harmonic.eventually (eventually_gt_atTop (8 * ∑' n, f n))
  obtain ⟨N, hB, hA, hP⟩ :=
    ((large d hd hu he).and_eventually ((small d hd hu he).and hbig)).exists
  have upper : (∑ n ∈ range N with (n-d).Prime, Λ n / n) ≤ ∑' n, f n := by
    rw [sum_filter]
    apply hf.sum_le_tsum
    intro n _
    simp only [f]
    split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  have identity := triangle d N
  simp only [sub_mul, sub_div, sum_sub_distrib] at identity
  linarith only [identity, hA, hB, upper, hP]

end OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R2
