import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

/-!
# Sub-Average Prime-Gap Discharge (`(n + 1) * (p_{n+1} - p_n) ≤ p_n`) and `p_n ≡ 1, 5 (mod 6)` Split for `Firoozbakht.firoozbakht_conjecture.R1.H2.R1.H2`

Unconditionally proves that for every `n ≥ 50`, `p_n = n.nth Nat.Prime` satisfies `5 ≤ p_n`
(hence `p_n % 6 = 1 ∨ p_n % 6 = 5`) and `p_n < p_{n+1}`, and discharges ALL sub-average prime gaps
`(n + 1) * (p_{n+1} - p_n) ≤ p_n` via `1 + x ≤ exp x`:
`(p_{n+1} / p_n) ^ (n + 1) = (1 + (p_{n+1} - p_n) / p_n) ^ (n + 1) ≤ exp 1 < 3 < p_n`,
giving `p_{n+1} ^ (n + 1) < p_n ^ (n + 2)` in `ℕ`.

Splits the remaining large-gap indices (`p_n < (n + 1) * (p_{n+1} - p_n)`, `50 ≤ n`) cleanly by
the residue class of `p_n` modulo `6` into:
- `H1`: large-gap primes with `p_n % 6 = 1`;
- `H2`: large-gap primes with `p_n % 6 = 5`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1_H2_R2

private lemma nth_prime_ge_five {n : ℕ} (hn : 2 ≤ n) : 5 ≤ n.nth Nat.Prime := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h0 : 0 < 1 := by omega
  have h1 : 1 < 2 := by omega
  have hp0 : Nat.Prime (Nat.nth Nat.Prime 0) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have hp1 : Nat.Prime (Nat.nth Nat.Prime 1) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 1
  have hp2 : Nat.Prime (Nat.nth Nat.Prime 2) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 2
  have hlt01 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 := hmono h0
  have hlt12 : Nat.nth Nat.Prime 1 < Nat.nth Nat.Prime 2 := hmono h1
  have hge2 : 2 ≤ Nat.nth Nat.Prime 0 := hp0.two_le
  have hne4 : Nat.nth Nat.Prime 2 ≠ 4 := fun h => absurd (h ▸ hp2) (by decide)
  have hge5 : 5 ≤ Nat.nth Nat.Prime 2 := by omega
  exact le_trans hge5 (hmono.monotone hn)

private lemma prime_mod_six_one_or_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  omega

private lemma sub_average_gap_discharge {n : ℕ} (hn : 50 ≤ n)
    (hgap : (n + 1) * ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ≤ n.nth Nat.Prime) :
    ((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2) := by
  set p := n.nth Nat.Prime
  set q := (n + 1).nth Nat.Prime
  have hp5 : 5 ≤ p := nth_prime_ge_five (by omega)
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : p < q := hmono (Nat.lt_succ_self n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_eq : (q : ℝ) = (p : ℝ) * (1 + ((q - p : ℕ) : ℝ) / (p : ℝ)) := by
    have hnat : q = p + (q - p) := (Nat.add_sub_of_le hpq.le).symm
    have hcast : (q : ℝ) = (p : ℝ) + ((q - p : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast]
    field_simp [hp_pos.ne']
  have hexp_le : ((n + 1 : ℕ) : ℝ) * (((q - p : ℕ) : ℝ) / (p : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hp_pos]
    exact_mod_cast hgap
  have hpow_le : (1 + ((q - p : ℕ) : ℝ) / (p : ℝ)) ^ (n + 1) ≤ Real.exp 1 := by
    have h1 : 1 + ((q - p : ℕ) : ℝ) / (p : ℝ) ≤ Real.exp (((q - p : ℕ) : ℝ) / (p : ℝ)) := by
      linarith [Real.add_one_le_exp (((q - p : ℕ) : ℝ) / (p : ℝ))]
    have hnn : 0 ≤ 1 + ((q - p : ℕ) : ℝ) / (p : ℝ) := by positivity
    calc (1 + ((q - p : ℕ) : ℝ) / (p : ℝ)) ^ (n + 1)
        ≤ (Real.exp (((q - p : ℕ) : ℝ) / (p : ℝ))) ^ (n + 1) := pow_le_pow_left₀ hnn h1 (n + 1)
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (((q - p : ℕ) : ℝ) / (p : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_le
  have hexp_lt : Real.exp 1 < (p : ℝ) := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    linarith
  have hreal : (q : ℝ) ^ (n + 1) < (p : ℝ) ^ (n + 2) := by
    rw [hq_eq, mul_pow]
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ (n + 1) := pow_pos hp_pos (n + 1)
    calc (p : ℝ) ^ (n + 1) * (1 + ((q - p : ℕ) : ℝ) / (p : ℝ)) ^ (n + 1)
        ≤ (p : ℝ) ^ (n + 1) * Real.exp 1 := mul_le_mul_of_nonneg_left hpow_le hpn_pos.le
      _ < (p : ℝ) ^ (n + 1) * (p : ℝ) := mul_lt_mul_of_pos_left hexp_lt hpn_pos
      _ = (p : ℝ) ^ (n + 2) := by rw [← pow_succ]
  exact_mod_cast hreal

/-- Large-gap primes (`p_n < (n + 1) * (p_{n+1} - p_n)`, `50 ≤ n`) with `p_n ≡ 1 (mod 6)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n.nth Nat.Prime % 6 = 1 →
    n.nth Nat.Prime < (n + 1) * ((n + 1).nth Nat.Prime - n.nth Nat.Prime) →
    ((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2)

/-- Large-gap primes (`p_n < (n + 1) * (p_{n+1} - p_n)`, `50 ≤ n`) with `p_n ≡ 5 (mod 6)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n.nth Nat.Prime % 6 = 5 →
    n.nth Nat.Prime < (n + 1) * ((n + 1).nth Nat.Prime - n.nth Nat.Prime) →
    ((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2)

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hgap : (n + 1) * ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ≤ n.nth Nat.Prime
  · exact sub_average_gap_discharge hn hgap
  · have hlarge : n.nth Nat.Prime < (n + 1) * ((n + 1).nth Nat.Prime - n.nth Nat.Prime) := by omega
    have hp : (n.nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    have hp5 : 5 ≤ n.nth Nat.Prime := nth_prime_ge_five (by omega)
    rcases prime_mod_six_one_or_five hp hp5 with hm1 | hm5
    · exact h1 n hn hm1 hlarge
    · exact h2 n hn hm5 hlarge

end OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1_H2_R2
