import OMAReductions.R_oeis_a298904_R1_H1_R1_H1_R1

-- Source: https://oeis.org/A298904
-- Credit: @PythonProgrammer77
open OMA.S_oeis_a298904

-- Closed set argument reused from my proof in #390630.
-- A finite set containing the starting primes and closed under every step.
private def nodes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
   151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 313, 397, 421,
   457, 541]

set_option maxRecDepth 4096 in
private theorem invariant {p q : ℕ} (hu : p ≤ 300) (hp : p.Prime)
    (hr : q ∈ Reach p) : q ∈ nodes := by
  have start : ∀ x ∈ List.range 301, Nat.Prime x → x ∈ nodes := by decide +kernel
  have closed : ∀ x ∈ nodes, 0 < x ∧
      ∀ r ∈ (2*x-1).primeFactorsList, r ∈ nodes := by decide +kernel
  change Relation.ReflTransGen Step p q at hr
  induction hr with
  | refl => exact start p (List.mem_range.mpr (by omega)) hp
  | @tail x y _ step ih =>
    obtain ⟨hx, hs⟩ := closed x ih
    exact hs y (Nat.mem_primeFactorsList'.mpr ⟨step.1, step.2, by omega⟩)

set_option maxRecDepth 4096 in
private theorem doubles : ∀ x ∈ nodes, x % 12 = 1 →
    (2*x-1).primeFactors.card = 2 → 0 < x ∧
    ∀ y ∈ (2*x-1).primeFactorsList, y ≤ 83 := by decide +kernel

-- This single edge after a reachable vertex attains the uniform bound.
set_option maxRecDepth 4096 in
private theorem sharp : Nat.Prime 229 ∧ 457 ∈ Reach 229 ∧ 457 % 12 = 1 ∧
    (2*457-1 : ℕ).primeFactors.card = 2 ∧ Step 457 83 := by
  refine ⟨by decide +kernel, Relation.ReflTransGen.single ?_, by decide, by decide +kernel, ?_⟩ <;>
    unfold Step <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a298904_R1_H1_R1_H1_R1.H1 := by
  intro p hu hp
  refine ⟨83, ?_⟩
  intro q hq h12 h2 r hs
  obtain ⟨hqpos, hb⟩ := doubles q (invariant hu hp hq) h12 h2
  exact hb r (Nat.mem_primeFactorsList'.mpr ⟨hs.1, hs.2, by omega⟩)
