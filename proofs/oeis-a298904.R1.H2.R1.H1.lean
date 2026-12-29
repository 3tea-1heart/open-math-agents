import OMAReductions.R_oeis_a298904_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
The bound 541 holds for every reachable vertex, without the residue or
mixed-factor restrictions. It is attained at a mixed peak reached from
271. This also gives finiteness of each entire reachable set in range.
-/
namespace PeakBound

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

private theorem finite {p : ℕ} (hs : p ≤ 300) (hp : p.Prime) : (Reach p).Finite := by
  apply (Set.finite_Iic 541).subset
  intro q hq
  exact cap (invariant hs hp hq).1

private theorem attained : 271 ≤ 300 ∧ Nat.Prime 271 ∧ 541 ∈ Reach 271 ∧
    541 % 12 = 1 ∧ ¬ Nat.Prime (2*541-1) ∧ 1 < (2*541-1 : ℕ).primeFactors.card := by
  exact ⟨by decide, by decide +kernel,
    Relation.ReflTransGen.single (show Step 271 541 from ⟨by decide +kernel, by decide⟩),
    by decide, by decide +kernel, by decide +kernel⟩

end PeakBound

theorem OMA.solution : OMA.R_oeis_a298904_R1_H2_R1.H1 := by
  intro p hs hp
  refine ⟨541, ?_⟩
  intro q hq _ _ _
  exact PeakBound.cap (PeakBound.invariant hs hp hq).1
