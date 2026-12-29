import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @vavo
-- Adapted from @para1lel (#374913), proofs/mo-235576.R3.H2.R1.H2.R1.H2.R1.H1.lean

namespace Window235576

open ArithmeticFunction

private lemma sigma_mul_primes {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2) :
    sigma 1 ((p1 * p2) ^ 2) = (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hp1 hp2).mpr hne).pow 2 2),
    sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2]
  simp [Finset.sum_range_succ]
  ring

private def good (i j : ℕ) : Bool :=
  if 7 ≤ i ∧ i < j ∧ 300 < i*j ∧ i*j ≤ 600 then
    ((i*j)^2 - 1) % ((i^2+i+1)*(j^2+j+1) - (i*j)^2) != 0
  else true

set_option maxRecDepth 4096 in
private theorem pairs :
    ((List.range 25).all fun i => (List.range 86).all (good i)) = true := by
  decide +kernel

private theorem exclude {i j : ℕ} (hi : i < 25) (hj : j < 86) (a : 7 ≤ i)
    (b : i < j) (c : 300 < i*j) (d : i*j ≤ 600) :
    ¬ ((i^2+i+1)*(j^2+j+1) - (i*j)^2) ∣ (i*j)^2 - 1 := by
  have row := List.all_eq_true.mp pairs i (List.mem_range.mpr hi)
  have h := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  rw [good, if_pos ⟨a,b,c,d⟩] at h
  exact fun hd => (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hd)

private lemma sig4 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    sigma 1 (p^4 * q^2) = (p^4+p^3+p^2+p+1)*(q^2+q+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hp hq).mpr h).pow 4 2),
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]
  simp [Finset.sum_range_succ]
  ring

private theorem exceptional : ¬ 8 ∣ sigma 1 ((7*11*7) ^ 2) - (7*11*7) ^ 2 := by
  have h := sig4 (by decide : Nat.Prime 7) (by decide : Nat.Prime 11) (by decide)
  have e : (7*11*7:ℕ)^2 = 7^4*11^2 := by decide
  have h' := (congrArg (fun n => sigma 1 n) e).trans h
  rw [h']
  decide +kernel

end Window235576

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b q lo hb_le hodd hb_nt hq_pr hq5 hgt _hq5_7 h8 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨u, hu, v, hv, huv⟩ := hb_nt
  rw [Finset.mem_coe, Nat.mem_primeFactors] at hu hv
  obtain ⟨p1, p2, hp1, hp2, h1d, h2d, h12⟩ :
      ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 ∣ b ∧ p2 ∣ b ∧ p1 < p2 := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, hu.1, hv.1, hu.2.1, hv.2.1, h⟩
    · exact ⟨v, u, hv.1, hu.1, hv.2.1, hu.2.1, h⟩
  have hp1_gt : 5 < p1 := lt_of_le_of_lt hq5 (hgt p1 hp1 h1d)
  have hp1_ge7 : 7 ≤ p1 := by
    by_contra hlt; push Not at hlt
    have : p1 = 6 := by omega
    subst this; exact absurd hp1 (by decide)
  have hmul_dvd : p1 * p2 ∣ b :=
    ((Nat.coprime_primes hp1 hp2).mpr (ne_of_lt h12)).mul_dvd_of_dvd_of_dvd h1d h2d
  obtain ⟨k, rfl⟩ := hmul_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
  by_cases hne : k = 1
  · subst k
    simp only [mul_one] at hb_le lo heq
    have lim : p2 < 86 := by
      have := Nat.mul_le_mul_right p2 hp1_ge7
      omega
    have small : p1 < 25 := by
      by_contra! h
      have := Nat.mul_le_mul h (show 25 ≤ p2 by omega)
      omega
    have nd := Window235576.exclude small lim hp1_ge7 h12 lo hb_le
    rw [Window235576.sigma_mul_primes hp1 hp2 h12.ne] at heq
    exact nd ⟨q, by rw [← heq, mul_comm]⟩
  ·
    have hk2 : 2 ≤ k := by omega
    obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hrb : r ∣ p1 * p2 * k := dvd_mul_of_dvd_right hrk _
    have hr7 : 7 ≤ r := by
      have hr5 : 5 < r := lt_of_le_of_lt hq5 (hgt r hrp hrb)
      by_contra hlt; push Not at hlt
      have : r = 6 := by omega
      subst this; exact absurd hrp (by decide)
    have hr_le_k : r ≤ k := Nat.le_of_dvd hk_pos hrk
    have h11 : 11 ≤ p2 := by
      have h8 : 8 ≤ p2 := by omega
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> exact absurd hp2 (by decide)
    have h77 : 77 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge7 h11
    have hk7 : 7 ≤ k := hr7.trans hr_le_k
    have hk : k = 7 := by
      have := Nat.mul_le_mul_right k h77
      omega
    subst k
    have h1 : p1 = 7 := by
      have := Nat.mul_le_mul_left p1 h11
      omega
    subst p1
    have h2 : p2 = 11 := by
      by_contra h
      have : p2 = 12 := by omega
      subst p2
      exact absurd hp2 (by decide)
    subst p2
    exact Window235576.exceptional h8
