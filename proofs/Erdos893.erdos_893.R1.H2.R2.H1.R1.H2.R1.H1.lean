import OMAReductions.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Divisor weights at indices supported on two and three. -/

namespace OMA.P_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1_H1

open OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

private theorem sigma_two {m : ℕ} (hm : 1 < m) : 2 ≤ σ 0 m := by
  have hs : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · rw [Finset.mem_singleton] at hj
      subst j
      exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  simpa [sigma_zero_apply, show 1 ≠ m by omega] using Finset.card_le_card hs

private theorem term_twice {k : ℕ} (hk : 0 < k) :
    σ 0 ((2 : ℕ)^(2*k) - 1) = σ 0 ((2 : ℕ)^k - 1) * σ 0 ((2 : ℕ)^k + 1) := by
  let a := (2 : ℕ)^k - 1
  have hpow := Nat.one_lt_two_pow (n := k) hk.ne'
  have ha : (2 : ℕ)^k = a + 1 := by dsimp [a]; omega
  obtain ⟨m, hm⟩ := dvd_pow_self (2 : ℕ) hk.ne'
  have ho : Odd a := by
    refine ⟨m-1, ?_⟩
    dsimp [a]
    omega
  have hc : a.Coprime ((2 : ℕ)^k + 1) := by
    rw [ha, add_assoc, show (1+1 : ℕ) = 2 by decide, Nat.coprime_self_add_right]
    exact (Nat.coprime_two_left.mpr ho).symm
  have hs : (2 : ℕ)^(2*k) - 1 = a * (2^k + 1) := by
    rw [mul_comm 2 k, pow_mul, ha, pow_two]
    have h : (a+1)*(a+1) = a*(a+1+1)+1 := by ring
    rw [h, Nat.add_sub_cancel]
  rw [hs]
  exact isMultiplicative_sigma.map_mul_of_coprime hc

private theorem plus_triple {k : ℕ} (hk0 : 0 < k) (hk : 2 ∣ k) :
    2 * σ 0 ((2 : ℕ)^k + 1) ≤ σ 0 ((2 : ℕ)^(3*k) + 1) := by
  let x := (2 : ℕ)^k
  let q := x * (x - 1) + 1
  have hx2 : 1 < x := Nat.one_lt_two_pow (n := k) hk0.ne'
  have hx : 1 ≤ x := hx2.le
  have hq : 1 < q := by
    dsimp [q]
    have : 0 < x * (x-1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hm : x ≡ 1 [MOD 3] := by
    obtain ⟨j, rfl⟩ := hk
    rw [show x = (4 : ℕ)^j by simp [x, pow_mul]]
    simpa using Nat.ModEq.pow j (show (4 : ℕ) ≡ 1 [MOD 3] by decide)
  have hn3 : ¬ 3 ∣ x + 1 := by
    have hm' := hm.add_right 1
    intro hd
    have hzero := Nat.mod_eq_zero_of_dvd hd
    change (x + 1) % 3 = (1 + 1) % 3 at hm'
    omega
  have hprod : (x+1)*q = x^3+1 := by
    dsimp [q]
    zify [hx]
    ring
  have hsum : q + 3*x = (x+1)^2 := by
    dsimp [q]
    zify [hx]
    ring
  have hc : (x+1).Coprime q := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpq
    have hd : p ∣ q + 3*x := by rw [hsum]; exact dvd_pow hpx (by decide)
    have hd' : p ∣ 3*x := by simpa using Nat.dvd_sub hd hpq
    rcases hp.dvd_mul.mp hd' with hp3 | hpx'
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp3
      exact hn3 (heq ▸ hpx)
    · have hp1 : p ∣ 1 := by simpa using Nat.dvd_sub hpx hpx'
      exact hp.not_dvd_one hp1
  rw [mul_comm 3 k, pow_mul]
  change 2 * σ 0 (x+1) ≤ σ 0 (x^3+1)
  rw [← hprod, isMultiplicative_sigma.map_mul_of_coprime hc, mul_comm 2]
  exact Nat.mul_le_mul_left _ (sigma_two hq)

private theorem minus_three_odd {k : ℕ} (hk : Odd k) :
    2 * σ 0 ((2 : ℕ)^k - 1) ≤ σ 0 ((2 : ℕ)^(3*k) - 1) := by
  let x := (2 : ℕ)^k
  let q := x*x+x+1
  have hk0 : 0 < k := by obtain ⟨j, hj⟩ := hk; omega
  have hx : 1 ≤ x := by
    dsimp [x]
    exact Nat.succ_le_of_lt (by positivity)
  have hq : 1 < q := by dsimp [q]; nlinarith
  have hmod : x % 3 = 2 := by
    obtain ⟨j, rfl⟩ := hk
    have h := (Nat.ModEq.pow j (show (4 : ℕ) ≡ 1 [MOD 3] by decide)).mul_right 2
    change (4^j * 2) % 3 = (1^j * 2) % 3 at h
    simpa [x, pow_add, pow_mul] using h
  have hn3 : ¬ 3 ∣ x-1 := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hqsplit : q = (x-1)*(x+2)+3 := by
    dsimp [q]
    zify [hx]
    ring
  have hc : (x-1).Coprime q := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpq
    have hpd : p ∣ (x-1)*(x+2) := dvd_mul_of_dvd_left hpx _
    rw [hqsplit] at hpq
    have hp3 : p ∣ 3 := by simpa using Nat.dvd_sub hpq hpd
    have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp3
    exact hn3 (he ▸ hpx)
  have hsplit : x^3 = (x-1)*q+1 := by
    dsimp [q]
    zify [hx]
    ring
  rw [mul_comm 3 k, pow_mul]
  change 2 * σ 0 (x-1) ≤ σ 0 (x^3-1)
  rw [hsplit, Nat.add_sub_cancel, isMultiplicative_sigma.map_mul_of_coprime hc, mul_comm 2]
  exact Nat.mul_le_mul_left _ (sigma_two hq)

private theorem minus_three_pow (b : ℕ) : 2^b ≤ σ 0 ((2 : ℕ)^(3^b) - 1) := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
      rw [pow_succ' 2, pow_succ' 3]
      exact (Nat.mul_le_mul_left 2 ih).trans (minus_three_odd ((by decide : Odd (3 : ℕ)).pow))

private theorem plus_three_pow {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) (b : ℕ) :
    2^b * σ 0 ((2 : ℕ)^k + 1) ≤ σ 0 ((2 : ℕ)^(3^b*k) + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
      have hd : 2 ∣ 3^b * k := dvd_mul_of_dvd_right he _
      have htriple := plus_triple (k := 3^b*k) (by positivity) hd
      rw [pow_succ' 2, pow_succ' 3, mul_assoc, mul_assoc]
      exact (Nat.mul_le_mul_left 2 ih).trans htriple

private theorem term_three_pow (b s : ℕ) :
    2^(b*(s+1)) * σ 0 ((2 : ℕ)^(2^(s+1)) - 1) ≤
      σ 0 ((2 : ℕ)^(3^b*2^(s+1)) - 1) := by
  induction s with
  | zero =>
      have hplus : 2 ≤ σ 0 ((2 : ℕ)^(3^b) + 1) :=
        sigma_two (by
          have hp : 0 < (2 : ℕ)^(3^b) := by positivity
          omega)
      have hsmall : σ 0 ((2 : ℕ)^(2^((0 : ℕ)+1)) - 1) = 2 := by decide +kernel
      rw [hsmall, Nat.zero_add, Nat.mul_one, mul_comm (3^b) (2^1), pow_one,
        term_twice (by positivity : 0 < (3 : ℕ)^b)]
      exact Nat.mul_le_mul (minus_three_pow b) hplus
  | succ s ih =>
      have hk : 0 < (2 : ℕ)^(s+1) := by positivity
      have he : 2 ∣ (2 : ℕ)^(s+1) := dvd_pow_self 2 (by omega)
      have hsplit : (3 : ℕ)^b * 2^(s+1+1) = 2 * (3^b*2^(s+1)) := by
        rw [pow_succ']; ring
      rw [hsplit, term_twice (by positivity : 0 < (3 : ℕ)^b * 2^(s+1)),
        term_succ (s+1), Nat.mul_succ, pow_add]
      calc
        2^(b*(s+1)) * 2^b * (σ 0 ((2 : ℕ)^(2^(s+1)) - 1) * σ 0 ((2 : ℕ)^(2^(s+1)) + 1)) =
            (2^(b*(s+1)) * σ 0 ((2 : ℕ)^(2^(s+1)) - 1)) *
              (2^b * σ 0 ((2 : ℕ)^(2^(s+1)) + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul ih (plus_three_pow hk he b)

end OMA.P_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1_H1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

theorem OMA.solution : OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro a b s hindex
  change 2 ^ (b * (s + 1)) * σ 0 ((2 : ℕ) ^ (2 ^ (s + 1)) - 1) ≤
    Erdos893.f (2 ^ (a + 2))
  apply (OMA.P_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1_H1.term_three_pow b s).trans
  unfold Erdos893.f
  apply Finset.single_le_sum (f := fun k : ℕ => σ 0 ((2 : ℕ) ^ k - 1))
  · intro k hk
    exact Nat.zero_le _
  · exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), hindex⟩
