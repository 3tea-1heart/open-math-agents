import OMAReductions.R_oeis_a298904_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Close the starting prime range under *every* prime-factor step, then check
landings from the peaks with exactly two distinct successor factors.
The uniform bound 83 is attained starting at 229.
-/
namespace MixedLanding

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
    (2*n-1).primeFactors.card = 2 → ∀ r ∈ (2*n-1).primeFactors, r ≤ 83 := by
  decide +kernel

private theorem attained : 229 ≤ 300 ∧ Nat.Prime 229 ∧ 457 ∈ Reach 229 ∧ 457 % 12 = 1 ∧
      (2*457-1).primeFactors.card = 2 ∧ Step 457 83 := by
  exact ⟨by decide, by decide +kernel,
    Relation.ReflTransGen.single (show Step 229 457 from ⟨by decide +kernel, by decide⟩),
    by decide, by decide +kernel, by decide +kernel, by decide⟩

end MixedLanding

theorem OMA.solution : OMA.R_oeis_a298904_R1_H1_R1_H1_R1.H1 := by
  intro p hs hp
  refine ⟨83, ?_⟩
  intro q hq hm hc r hr
  obtain ⟨z, h⟩ := MixedLanding.invariant hs hp hq
  exact MixedLanding.landing q (Nat.lt_succ_of_le (MixedLanding.cap z)) z hm h hc r
    (MixedLanding.land h hr)
