import OMAReductions.R_Erdos893_erdos_893_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1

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

theorem term_succ (a : ℕ) : σ 0 ((2 : ℕ)^(2^(a+1)) - 1) = σ 0 ((2 : ℕ)^(2^a) - 1) * σ 0 ((2 : ℕ)^(2^a) + 1) := by
  rw [pow_succ' (2 : ℕ) a, term_twice (by positivity : 0 < (2 : ℕ)^a)]

theorem term_growth (a : ℕ) : 2 * σ 0 ((2 : ℕ)^(2^a) - 1) ≤ σ 0 ((2 : ℕ)^(2^(a+1)) - 1) := by
  rw [term_succ, mul_comm 2]
  apply Nat.mul_le_mul_left
  apply sigma_two
  have : 0 < (2 : ℕ)^(2^a) := by positivity
  omega

private theorem mono_f : Monotone Erdos893.f := by
  intro x y h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans h⟩)
    (fun _ _ _ => Nat.zero_le _)

private theorem term_le_f {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    σ 0 ((2 : ℕ)^k - 1) ≤ Erdos893.f n := by
  exact Finset.single_le_sum (f := fun j => σ 0 ((2 : ℕ)^j - 1)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨hk, hn⟩)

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

private theorem triple_succ (a : ℕ) :
    2^(a+1) * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) ≤ σ 0 ((2 : ℕ)^(3*2^(a+1)) - 1) := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    have hplus := plus_triple (k := 2^(a+1)) (by positivity)
      (dvd_pow_self 2 (by omega : a+1 ≠ 0))
    have he : 3 * 2^(a+1+1) = 2 * (3 * 2^(a+1)) := by rw [pow_succ']; ring
    rw [he, term_twice (by positivity : 0 < 3 * 2^(a+1)), term_succ, pow_succ']
    calc
      2 * 2^(a+1) * (σ 0 ((2 : ℕ)^(2^(a+1)) - 1) * σ 0 ((2 : ℕ)^(2^(a+1)) + 1)) =
          (2^(a+1) * σ 0 ((2 : ℕ)^(2^(a+1)) - 1)) * (2 * σ 0 ((2 : ℕ)^(2^(a+1)) + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih hplus

private theorem triple (a : ℕ) : 2^a * σ 0 ((2 : ℕ)^(2^a) - 1) ≤ σ 0 ((2 : ℕ)^(3*2^a) - 1) := by
  cases a with
  | zero => decide +kernel
  | succ a => exact triple_succ a

/-- The weight on the powers of two is constant within each dyadic interval.
It is at most twice the weight at the largest power of two in that interval. -/
def H1 : Prop :=
  ∀ a n : ℕ, 2^a ≤ n → n < 2^(a+1) →
    (∑ k ∈ (Icc 1 n).filter (fun k => (k.divisors.filter Odd).card ≤ 1), σ 0 ((2 : ℕ)^k - 1)) = (∑ k ∈ (Icc 1 (2^a)).filter (fun k => (k.divisors.filter Odd).card ≤ 1), σ 0 ((2 : ℕ)^k - 1)) ∧ (∑ k ∈ (Icc 1 n).filter (fun k => (k.divisors.filter Odd).card ≤ 1), σ 0 ((2 : ℕ)^k - 1)) ≤ 2 * σ 0 ((2 : ℕ)^(2^a) - 1)

/-- Only test the left endpoint of a dyadic interval. The two Fermat bounds
discard the cases where one explicit term already supplies the required
growth. The remaining estimate concerns two fixed sums for each exponent. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ A : ℕ, ∀ a : ℕ, A ≤ a →
    Erdos893.f (2^(a+1)) < 4 * (∑ k ∈ (Icc 1 (2^(a+1))).filter (fun k => (k.divisors.filter Odd).card ≤ 1), σ 0 ((2 : ℕ)^k - 1)) →
    σ 0 ((2 : ℕ)^(2^(a+1)) + 1) < C → 2^a < C * σ 0 ((2 : ℕ)^(2^a) + 1) →
    C * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) ≤ Erdos893.f (2^(a+2))

theorem main : H1 → H2 → OMA.R_Erdos893_erdos_893_R1_H2_R2.H1 := by
  intro blocks endpoints M _hM
  let C := 8*(M+1)
  obtain ⟨A, hA⟩ := endpoints C (by dsimp [C]; omega)
  refine ⟨2^(A+2), fun n hn hconc => ?_⟩
  let D (i : ℕ) : ℕ :=
    ∑ k ∈ (Icc 1 i).filter (fun k => (k.divisors.filter Odd).card ≤ 1), σ 0 ((2 : ℕ)^k - 1)
  change Erdos893.f n < 4 * D n at hconc
  let b := Nat.log 2 n
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hb : 2^b ≤ n := Nat.pow_log_le_self 2 hn0.ne'
  have hb' : n < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hAb : A+2 ≤ b := Nat.le_log_of_pow_le (by decide) hn
  let a := b-1
  have he : b = a+1 := by dsimp [a]; omega
  rw [he] at hb hb'
  obtain ⟨hD, hD'⟩ := blocks (a+1) n hb hb'
  change D n = D (2^(a+1)) at hD
  change D n ≤ 2 * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) at hD'
  have hstart : Erdos893.f (2^(a+1)) < 4 * D (2^(a+1)) := by
    rw [← hD]
    exact (mono_f hb).trans_lt hconc
  have hbound : C * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) ≤ Erdos893.f (2^(a+2)) := by
    by_cases hnext : C ≤ σ 0 ((2 : ℕ)^(2^(a+1)) + 1)
    · calc
        C * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) ≤ σ 0 ((2 : ℕ)^(2^(a+1)) + 1) * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) :=
          Nat.mul_le_mul_right _ hnext
        _ = σ 0 ((2 : ℕ)^(2^(a+2)) - 1) := by rw [mul_comm, ← term_succ]
        _ ≤ Erdos893.f (2^(a+2)) := term_le_f (by positivity) le_rfl
    by_cases hprev : C * σ 0 ((2 : ℕ)^(2^a) + 1) ≤ 2^a
    · calc
        C * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) = (C * σ 0 ((2 : ℕ)^(2^a) + 1)) * σ 0 ((2 : ℕ)^(2^a) - 1) := by rw [term_succ]; ring
        _ ≤ 2^a * σ 0 ((2 : ℕ)^(2^a) - 1) := Nat.mul_le_mul_right _ hprev
        _ ≤ σ 0 ((2 : ℕ)^(3*2^a) - 1) := triple a
        _ ≤ Erdos893.f (2^(a+2)) := term_le_f (by positivity) (by rw [pow_add]; omega)
    · exact hA a (by omega) hstart (lt_of_not_ge hnext) (lt_of_not_ge hprev)
  calc
    (M+1) * Erdos893.f n ≤ C * σ 0 ((2 : ℕ)^(2^(a+1)) - 1) := by
      dsimp [C]
      rw [mul_comm 8 (M+1), mul_assoc]
      apply Nat.mul_le_mul_left
      omega
    _ ≤ Erdos893.f (2^(a+2)) := hbound
    _ ≤ Erdos893.f (2*n) := mono_f (by
      rw [show a+2 = (a+1)+1 by rfl, pow_succ']
      exact Nat.mul_le_mul_left _ hb)

end OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1
