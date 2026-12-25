import OMAReductions.R_oeis_a298904_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Close the starting prime range under *every* prime-factor step, then check
landings from the peaks with at least three distinct successor factors.
The uniform bound 11 is attained starting at 193.
-/
namespace TripleLanding

open OMA.S_oeis_a298904

-- Only five primes above the initial range are needed for closure.

private def zone (n : ℕ) : Prop :=
  n ≤ 300 ∨ n = 313 ∨ n = 397 ∨ n = 421 ∨ n = 457 ∨ n = 541
private instance (n : ℕ) : Decidable (zone n) := by unfold zone; infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem closed : ∀ n : ℕ, n < 542 → zone n → n.Prime →
    ∀ r ∈ (2*n-1).primeFactors, zone r := by decide +kernel

private theorem cap {q : ℕ} (h : zone q) : q ≤ 541 := by
  unfold zone at h
  omega

private theorem land {q r : ℕ} (hq : q.Prime) (h : Step q r) :
    r ∈ (2*q-1).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨h.1, h.2, by have := hq.two_le; omega⟩

private theorem invariant {p q : ℕ} (hs : p ≤ 300) (hp : p.Prime) (hq : q ∈ Reach p) :
    zone q ∧ q.Prime := by
  induction hq with
  | refl => exact ⟨Or.inl hs, hp⟩
  | tail _ e ih =>
    exact ⟨closed _ (Nat.lt_succ_of_le (cap ih.1)) ih.1 ih.2 _ (land ih.2 e), e.1⟩

set_option maxRecDepth 8000 in
private theorem landing : ∀ n : ℕ, n < 542 → zone n → n % 12 = 1 → n.Prime →
    3 ≤ (2*n-1).primeFactors.card → ∀ r ∈ (2*n-1).primeFactors, r ≤ 11 := by
  decide +kernel

private theorem attained : 193 ≤ 300 ∧ Nat.Prime 193 ∧ 193 ∈ Reach 193 ∧ 193 % 12 = 1 ∧
      3 ≤ (2*193-1).primeFactors.card ∧ Step 193 11 := by
  exact ⟨by decide, by decide +kernel,
    Relation.ReflTransGen.refl,
    by decide, by decide +kernel, by decide +kernel, by decide⟩

end TripleLanding

theorem OMA.solution : OMA.R_oeis_a298904_R1_H1_R1_H2_R1.H1 := by
  intro p hs hp
  refine ⟨11, ?_⟩
  intro q hq hm hc r hr
  obtain ⟨z, h⟩ := TripleLanding.invariant hs hp hq
  exact TripleLanding.landing q (Nat.lt_succ_of_le (TripleLanding.cap z)) z hm h hc r
    (TripleLanding.land h hr)
