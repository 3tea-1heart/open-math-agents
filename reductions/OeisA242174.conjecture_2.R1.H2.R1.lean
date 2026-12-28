import OMAReductions.R_OeisA242174_conjecture_2_R1
import Mathlib

namespace OMA.R_OeisA242174_conjecture_2_R1_H2_R1

open OeisA242174

-- A binomial moment on just the last row. Its weight vanishes below d.
private theorem transfer (r n k d : ℕ) (hr : 2 < r) (h : d + k = n) :
    (∑ j ∈ Finset.range (n+1), n.choose j ^ r * j.choose d ^ r) = n.choose d ^ r * franel r k := by
  have hz : (∑ j ∈ Finset.range d, n.choose j ^ r * j.choose d ^ r) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), zero_pow (by omega : r ≠ 0), mul_zero]
  rw [show n + 1 = d + (k + 1) by omega, Finset.sum_range_add, hz, zero_add]
  unfold franel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_pow, Nat.choose_mul (Nat.le_add_right d j), show n - d = k by omega,
    show d + j - d = j by omega, mul_pow]

private theorem smallRow (r k : ℕ) (hr : 2 < r) :
    franel r k ≤ (2 ^ k) ^ r := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [hs]
  unfold franel
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (2 ^ k) ^ s * k.choose j := by
      apply Finset.sum_le_sum
      intro j _
      rw [pow_succ (k.choose j) s]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_two_pow k j) s)
    _ = _ := by rw [← Finset.mul_sum, Nat.sum_range_choose, pow_succ]

-- Separate weights supported strictly above the midpoint from those
-- whose support overlaps its reflection. Small earlier rows are excluded.
def H1 : Prop := ∀ r : ℕ, 2 < r → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    ∀ n : ℕ, n^3 < p → p ∣ franel r n →
    ∀ d : ℕ, n < 2*d → d < n → p ≤ (2 ^ (n-d)) ^ r → ¬ p ∣ (∑ j ∈ Finset.range (n+1), n.choose j ^ r * j.choose d ^ r)

def H2 : Prop := ∀ r : ℕ, 2 < r → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    ∀ n : ℕ, n^3 < p → p ∣ franel r n →
    ∀ d : ℕ, 0 < d → 2*d ≤ n → p ≤ (2 ^ (n-d)) ^ r → ¬ p ∣ (∑ j ∈ Finset.range (n+1), n.choose j ^ r * j.choose d ^ r)

theorem main : H1 → H2 → OMA.R_OeisA242174_conjecture_2_R1.H2 := by
  intro far near r hr
  obtain ⟨A, ha⟩ := far r hr
  obtain ⟨B, hb⟩ := near r hr
  refine ⟨max A B, fun n hn k hk hkn p hp hd => ?_⟩
  by_contra! hbig
  have hpk := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hpn := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hpos : 0 < franel r k := by
    have h := Finset.single_le_sum (f := fun j => k.choose j ^ r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    change 1 ≤ franel r k
    simpa [franel] using h
  have hcut : p ≤ (2 ^ (n - (n-k))) ^ r := by
    rw [show n - (n-k) = k by omega]
    exact (Nat.le_of_dvd hpos hpk).trans (smallRow r k hr)
  have hm : p ∣ (∑ j ∈ Finset.range (n+1), n.choose j ^ r * j.choose (n-k) ^ r) := by
    rw [transfer r n k (n-k) hr (by omega)]
    exact dvd_mul_of_dvd_right hpk _
  have hl : max A B ≤ p := hn.trans ((show n ≤ n^3 by simpa using Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ (3:ℕ) by decide)).trans hbig.le)
  rcases lt_or_ge n (2*(n-k)) with h | h
  · exact ha p hp ((le_max_left A B).trans hl) n hbig hpn (n-k) h (by omega) hcut hm
  · exact hb p hp ((le_max_right A B).trans hl) n hbig hpn (n-k) (by omega) h hcut hm

end OMA.R_OeisA242174_conjecture_2_R1_H2_R1
