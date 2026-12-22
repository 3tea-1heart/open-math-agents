import OMAReductions.R_mo_178643_R1

/-!
# Transitive-Class Positivity `1 ≤ T d` and Dyadic Denominator Lower Bound for mo-178643.R1.H2

For every `d : ℕ`, the full symmetric group `⊤ : Subgroup (Perm (Fin (d + 1)))` is transitive on
`Fin (d + 1)`, so `1 ≤ T d` and `(2 ^ k : ℝ) ≤ ∑ d ∈ Finset.range (2 ^ k), (T d : ℝ)` for every
dyadic cutoff `2 ^ k`.
-/

namespace OMA.R_mo_178643_R1_H2_R1

open Equiv Filter Topology OMA.S_mo_178643

/-- Every degree `d + 1` has at least one transitive permutation group class, giving `2 ^ k ≤ ∑_{d < 2^k} T d`. -/
def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ T d) ∧
  ∀ k : ℕ, ((2 : ℝ) ^ k) ≤ ∑ d ∈ Finset.range (2 ^ k), (T d : ℝ)

/-- Dyadic vanishing of exceptional Klein-four-free transitive classes with positive denominator lower bound. -/
def H2 : Prop :=
  (∀ k : ℕ, ((2 : ℝ) ^ k) ≤ ∑ d ∈ Finset.range (2 ^ k), (T d : ℝ)) →
  let exceptional (d : ℕ) : ℕ := Nat.card {c : ConjClass (d + 1) //
    ∃ G : Subgroup (Perm (Fin (d + 1))), Quotient.mk'' G = c ∧ IsTransitive G ∧
      ¬ ∃ (L : Subgroup (Perm (Fin (d + 1))))
          (f : L →* Multiplicative (ZMod 2 × ZMod 2)),
        L ≤ G ∧ pointStab G ≤ f.ker.map L.subtype ∧ Function.Surjective f}
  Tendsto (fun k : ℕ =>
    (∑ d ∈ Finset.range (2 ^ k), (exceptional d : ℝ)) /
      ∑ d ∈ Finset.range (2 ^ k), (T d : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_178643_R1.H2 := by
  rintro ⟨_, hsum⟩ h2
  exact h2 hsum

end OMA.R_mo_178643_R1_H2_R1
