import OMAReductions.R_mo_230767_R1

/-!
# Cardinality and Extension-Degree Lower Bounds for mo-230767.R1.H1

In any finite field tower `R ≤ S ≤ K` with `|S| = |R|^2`, `|K| = |S|^m`, and an element `t : K`
outside `S`, one has `2 ≤ |R|`, `4 ≤ |S|`, and `2 ≤ m`.
-/

namespace OMA.R_mo_230767_R1_H1_R1

/-- Lower bounds `2 ≤ Nat.card R`, `4 ≤ Nat.card S`, and `2 ≤ m` from `t ∉ S`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (R S : Subfield K), R ≤ S →
    Nat.card S = Nat.card R ^ 2 → ∀ m : ℕ, Nat.card K = Nat.card S ^ m →
    ∀ t : K, t ∉ S → 2 ≤ Nat.card R ∧ 4 ≤ Nat.card S ∧ 2 ≤ m

/-- Low-degree rational representation over `R` restricted to extension degrees `2 ≤ m`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (R S : Subfield K), R ≤ S →
    2 ≤ Nat.card R → 4 ≤ Nat.card S → Nat.card S = Nat.card R ^ 2 →
    ∀ m : ℕ, 2 ≤ m → Nat.card K = Nat.card S ^ m →
    ∀ t : K, t ∉ S → ∃ θ : K, orderOf θ = Fintype.card K - 1 ∧
      ∃ p q : Fin m → R, (∑ i, (q i : K) * θ ^ (i : ℕ)) ≠ 0 ∧
        (∑ i, (p i : K) * θ ^ (i : ℕ)) = t * (∑ i, (q i : K) * θ ^ (i : ℕ))

theorem main : H1 → H2 → OMA.R_mo_230767_R1.H1 := by
  intro h1 h2 K _ _ R S hrs hS2 m hKm t ht
  obtain ⟨hR, hS, hm⟩ := h1 K R S hrs hS2 m hKm t ht
  exact h2 K R S hrs hR hS hS2 m hm hKm t ht

end OMA.R_mo_230767_R1_H1_R1
