import OMAReductions.R_Erdos893_erdos_893_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos893_erdos_893_R1_H2_R2_H1_R1_H1

open Finset ArithmeticFunction OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1

open scoped ArithmeticFunction.sigma BigOperators

private theorem filter_odd_power {k : ℕ} (hk : 0 < k) :
    (k.divisors.filter Odd).card ≤ 1 ↔ ∃ i : ℕ, k = 2^i := by
  constructor
  · intro h
    obtain ⟨i, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
    have h1 : 1 ∈ k.divisors.filter Odd :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hk.ne'⟩, by decide⟩
    have hm' : m ∈ k.divisors.filter Odd := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨2^i, by rw [hkm, mul_comm]⟩, hk.ne'⟩, hm⟩
    have he := Finset.card_le_one.mp h m hm' 1 h1
    exact ⟨i, by simpa [he] using hkm⟩
  · rintro ⟨i, rfl⟩
    apply Finset.card_le_one.mpr
    have only_one : ∀ d ∈ (Nat.divisors (2^i)).filter Odd, d = 1 := by
      intro d hd
      obtain ⟨hd, hodd⟩ := Finset.mem_filter.mp hd
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.dvd_of_mem_divisors hd)
      cases j with
      | zero => rfl
      | succ j =>
        exact ((Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))).elim
    intro x hx y hy
    rw [only_one x hx, only_one y hy]

private theorem block_sum {a n : ℕ} (hlo : 2^a ≤ n) (hhi : n < 2^(a+1)) :
    (∑ k ∈ (Icc 1 n).filter (fun k => (k.divisors.filter Odd).card ≤ 1), σ 0 ((2 : ℕ)^k - 1)) = ∑ j ∈ range (a+1), σ 0 ((2 : ℕ)^(2^j) - 1) := by
  let e : ℕ ↪ ℕ := ⟨fun j => 2^j, Nat.pow_right_injective (by decide)⟩
  have hs : (Icc 1 n).filter (fun k => (k.divisors.filter Odd).card ≤ 1)
      = (range (a+1)).map e := by
    ext k
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hk⟩
      obtain ⟨j, rfl⟩ := (filter_odd_power (by omega)).mp hk
      have hj : j < a+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        (hkn.trans_lt hhi)
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      change (1 ≤ 2^j ∧ 2^j ≤ n) ∧ ((Nat.divisors (2^j)).filter Odd).card ≤ 1
      have hj0 : 0 < (2 : ℕ)^j := by positivity
      have hjn := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (by omega : j ≤ a)).trans hlo
      exact ⟨⟨hj0, hjn⟩, (filter_odd_power hj0).mpr ⟨j, rfl⟩⟩
  rw [hs, Finset.sum_map]
  rfl

private theorem geometric_bound (a : ℕ) :
    (∑ j ∈ range (a+1), σ 0 ((2 : ℕ)^(2^j) - 1)) ≤ 2 * σ 0 ((2 : ℕ)^(2^a) - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hg := term_growth a
    omega

theorem blocks : H1 := by
  intro a n hlo hhi
  rw [block_sum hlo hhi, block_sum (n := 2^a) le_rfl (by
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a))]
  exact ⟨rfl, geometric_bound a⟩

end OMA.P_Erdos893_erdos_893_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1.H1 :=
  OMA.P_Erdos893_erdos_893_R1_H2_R2_H1_R1_H1.blocks
