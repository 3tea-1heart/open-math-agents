import OMAReductions.R_oeis_a227202_R1
import Mathlib

-- Reduction oeis-a227202.R1.H2.R1
-- Credit: @TheBeems
-- A closed cut b has no edge from a prime below b to a value above b.
-- Existence of successors is separate since an empty infimum is zero.
-- This criterion is sufficient and may be stronger than orbit intersection.

namespace OMA.R_oeis_a227202_R1_H2_R1

open OMA.S_oeis_a227202

theorem hit_cut (b : ℕ)
    (step : ∀ p : ℕ, p.Prime → p < b → p < next p ∧ (next p).Prime ∧ next p ≤ b)
    (k p : ℕ) (hp : p.Prime) (hle : p ≤ b) (fuel : b - p ≤ k) :
    ∃ n : ℕ, next^[n] p = b := by
  induction k generalizing p with
  | zero =>
    have he : p = b := by omega
    exact ⟨0, he⟩
  | succ k ih =>
    by_cases he : p = b
    · exact ⟨0, he⟩
    obtain ⟨hgt, hpr, hub⟩ := step p hp (by omega)
    obtain ⟨n, hn⟩ := ih (next p) hpr hub (by omega)
    exact ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ q : ℕ, p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)

def H2 : Prop :=
  ∀ a : ℕ, ∃ b : ℕ, a < b ∧ ∀ p : ℕ, p.Prime → p < b → next p ≤ b

theorem main : H1 → H2 → OMA.R_oeis_a227202_R1.H2 := by
  intro exists_next cuts r hr hr200 _
  obtain ⟨b, hb, closed⟩ := cuts r
  have step : ∀ p : ℕ, p.Prime → p < b → p < next p ∧ (next p).Prime ∧ next p ≤ b := by
    intro p hp hpb
    have hne : ({q : ℕ | p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)} :
        Set ℕ).Nonempty := exists_next p hp
    have hm := Nat.sInf_mem hne
    exact ⟨hm.1, hm.2.1, closed p hp hpb⟩
  obtain ⟨m, hm⟩ := hit_cut b step b r hr hb.le (by omega)
  obtain ⟨n, hn⟩ := hit_cut b step b 2 Nat.prime_two (by omega) (by omega)
  exact ⟨m, n, hm.trans hn.symm⟩

end OMA.R_oeis_a227202_R1_H2_R1
