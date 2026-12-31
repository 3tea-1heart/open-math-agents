import OMAReductions.R_oeis_a175403_R1_H3_R1

-- Proof of oeis-a175403.R1.H3.R1.H1
-- If q = n / 10^j >= 10 has last digit 0 or 1 and even tens digit, write q = 20 * t + d
-- with t >= 1 and d < 2. Then (n * 5) / 10^(j + 1) = 10 * t > 0 ends in 0,
-- so 0 appears in Nat.digits 10 (n * 5).

private lemma zero_mem_digits_of_div {m k : ℕ}
    (hpos : 0 < m / 10 ^ k) (hz : m / 10 ^ k % 10 = 0) :
    0 ∈ Nat.digits 10 m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hpos hz
    rw [Nat.digits_def' (by decide : 1 < 10) hpos, hz]
    exact List.mem_cons_self
  | succ k ih =>
    have hdiv_eq : m / 10 ^ (k + 1) = (m / 10) / 10 ^ k := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv_eq] at hpos hz
    have hm_pos : 0 < m := by
      by_contra h
      have h0 : m = 0 := by omega
      simp [h0] at hpos
    rw [Nat.digits_def' (by decide : 1 < 10) hm_pos]
    exact List.mem_cons_of_mem _ (ih hpos hz)

theorem OMA.solution : OMA.R_oeis_a175403_R1_H3_R1.H1 := by
  intro n j hq_ge hq_mod hq_even
  let p := 10 ^ j
  have hp_pos : 0 < p := by positivity
  let q := n / p
  let r := n % p
  have hn_eq : n = p * q + r := (Nat.div_add_mod n p).symm
  have hr_lt : r < p := Nat.mod_lt n hp_pos
  have hq10 : 10 ≤ q := hq_ge
  have hqd : q % 10 < 2 := hq_mod
  have hqt : q / 10 % 2 = 0 := hq_even
  let t := q / 20
  let d := q % 10
  have ht_pos : 0 < t := by omega
  have hq_eq : q = 20 * t + d := by omega
  have hdiv : (n * 5) / 10 ^ (j + 1) = 10 * t := by
    have hpow : 10 ^ (j + 1) = 10 * p := by rw [pow_succ']
    rw [hpow]
    have hmul : n * 5 = (10 * p) * (10 * t) + (5 * d * p + 5 * r) := by
      rw [hn_eq, hq_eq]
      ring
    have hrem : 5 * d * p + 5 * r < 10 * p := by
      have hd_le : d ≤ 1 := by omega
      nlinarith
    rw [hmul, Nat.mul_add_div (by positivity : 0 < 10 * p), Nat.div_eq_of_lt hrem, add_zero]
  refine zero_mem_digits_of_div (k := j + 1) ?_ ?_
  · rw [hdiv]; omega
  · rw [hdiv]; omega
