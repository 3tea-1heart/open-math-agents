import OMAReductions.R_WieferichPrime_infinite_isWieferichPrime_R1

/-!
# Square divisors at factorial exponents

For a square divisor d² of 2^(n!) - 1 with d coprime to n!, every prime
factor p of d exceeds n. The order of 2 modulo p² divides both n! and p(p-1),
so the factor p can be cancelled. Conversely a qualifying prime p supplies
such a divisor at n = p-1. The factorial condition thus gives an equivalent
problem with no primality or multiplicative order test in the open step.
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1

/-- Descent from an arbitrary exponent coprime to the prime, for any base. -/
def H1 : Prop :=
  ∀ a p m : ℕ, p.Prime → p.Coprime m → 0 < m → 0 < a →
    p ^ 2 ∣ a ^ m - 1 → p ^ 2 ∣ a ^ (p - 1) - 1

/-- Unbounded factorial indices with a nontrivial square divisor away from the factorial. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ n d : ℕ, B ≤ n ∧ 1 < d ∧ d.Coprime n.factorial ∧
    d ^ 2 ∣ 2 ^ n.factorial - 1

private theorem pow_dvd_sub_iff (a p m : ℕ) (ha : 0 < a) :
    p ^ 2 ∣ a ^ m - 1 ↔ (a : ZMod (p ^ 2)) ^ m = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow m a ha), Nat.ModEq.comm,
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]

/-- The order loses the possible extra prime factor in the totient of the square. -/
theorem descent : H1 := by
  intro a p m hp hcop hm ha hd
  have hpow := (pow_dvd_sub_iff a p m ha).mp hd
  have hpa : ¬ p ∣ a := by
    intro h
    have hdiv : p ∣ a ^ m - 1 := dvd_trans (dvd_pow_self _ (by decide)) hd
    have hsum := dvd_pow h hm.ne'
    exact hp.not_dvd_one ((Nat.dvd_sub_iff_right (Nat.one_le_pow m a ha) hsum).mp hdiv)
  have heuler := Nat.ModEq.pow_totient (hp.coprime_pow_of_not_dvd (m := 2) hpa)
  rw [Nat.totient_prime_pow hp (by decide), show 2 - 1 = (1 : ℕ) by decide, pow_one] at heuler
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heuler
  rw [Nat.cast_pow, Nat.cast_one] at he
  apply (pow_dvd_sub_iff a p (p - 1) ha).mpr
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one hpow) hcop.symm).dvd_of_dvd_mul_left
    (orderOf_dvd_of_pow_eq_one he)

private theorem above (h₁ : H1) (h₂ : H2) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ IsWieferichPrime p := by
  obtain ⟨n, d, hn, hd, hc, hs⟩ := h₂ B
  have hp := Nat.minFac_prime hd.ne'
  have hpc := Nat.Coprime.of_dvd_left (Nat.minFac_dvd d) hc
  have hgt : n < d.minFac := by
    by_contra! hle
    exact (hp.coprime_iff_not_dvd.mp hpc) (Nat.dvd_factorial hp.pos hle)
  exact ⟨d.minFac, hn.trans_lt hgt, hp, h₁ 2 _ _ hp hpc (Nat.factorial_pos n) (by decide)
    ((pow_dvd_pow_of_dvd (Nat.minFac_dvd d) 2).trans hs)⟩

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrime_R1.H2 := by
  intro h₁ h₂ m
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨p, hp, hw⟩ := above h₁ h₂ N
    let S := {q : ℕ | IsWieferichPrime q} ∩ Set.Iio N
    have hf : S.Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    have hnot : p ∉ S := fun h => (not_lt_of_ge hp.le) h.2
    have hsub : insert p S ⊆ {q : ℕ | IsWieferichPrime q} ∩ Set.Iio (p + 1) := by
      rintro q (rfl | h)
      · exact ⟨hw, Nat.lt_succ_self _⟩
      · exact ⟨h.1, lt_trans h.2 (by omega : N < p + 1)⟩
    refine ⟨p + 1, le_trans ?_ (Set.ncard_le_ncard hsub
      ((Set.finite_Iio _).subset Set.inter_subset_right))⟩
    rw [Set.ncard_insert_of_notMem hnot hf]
    exact Nat.succ_le_succ hN

/-- The counting statement already forces the proposed factorial witnesses. -/
theorem converse (h : OMA.R_WieferichPrime_infinite_isWieferichPrime_R1.H2) : H2 := by
  intro B
  obtain ⟨N, hN⟩ := h (B + 1)
  obtain ⟨p, ⟨hw, _⟩, hp⟩ : ∃ p ∈ {q : ℕ | IsWieferichPrime q} ∩ Set.Iio N, B < p := by
    by_contra! hle
    have hsub : {q : ℕ | IsWieferichPrime q} ∩ Set.Iio N ⊆ Set.Iic B \ {0} := by
      intro q hq
      exact ⟨hle q hq, hq.1.prime.ne_zero⟩
    have hcard := Set.ncard_le_ncard hsub
    simp at hcard
    omega
  have hprime := hw.prime
  have hpos : 0 < p - 1 := by have := hprime.one_lt; omega
  refine ⟨p - 1, p, by omega, hprime.one_lt, hprime.coprime_iff_not_dvd.mpr ?_, ?_⟩
  · intro hd
    have := hprime.dvd_factorial.mp hd
    omega
  · obtain ⟨k, hk⟩ := Nat.dvd_factorial hpos (le_refl _)
    rw [hk, pow_mul, pow_dvd_sub_iff _ _ _ (by positivity)]
    have hpow := (pow_dvd_sub_iff 2 p (p - 1) (by decide)).mp hw.sq_dvd_pow_sub_one
    rw [Nat.cast_pow, hpow, one_pow]

end OMA.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1
