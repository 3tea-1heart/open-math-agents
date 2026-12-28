import OMAReductions.R_oeis_a363381_R2_H2_R1

/-!
# Rotation parity and the prime's residue modulo four

The uniform-orientation-parity case at primes congruent to three modulo
four has a separate obstruction: the cyclic four-group determinant
has a sum-of-two-squares factor. Keep every other case as the remaining
hypothesis, with no restriction on the geometry of the prototype.
-/
namespace OMA.R_oeis_a363381_R2_H2_R1_H2_R1
open OMA.S_oeis_a363381 Finset

/-- All orientations in one determinant-sign coset, p ≡ 3 (mod 4). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p % 4 = 3 → ∀ P : Finset Cell,
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (s : G → Motion),
    s 1 = ⟨false, false, false⟩ →
    (∀ h g, s (h * g) =
      ⟨(s h).swap.xor (s g).swap,
       (s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),
       (s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩) →
    ∀ (m : Fin p → G) (v : Fin p → Cell),
    (∀ i, copy P (s (m i)) (v i) ⊆ board p) →
    (∀ i j, i ≠ j → copy P (s (m i)) (v i) ∩ copy P (s (m j)) (v j) = ∅) →
    (∀ z, z ∈ board p → ∃ i, z ∈ copy P (s (m i)) (v i)) →
    (p : ℤ) ^ 2 ∣ Matrix.det (fun h j : G =>
      ((univ.filter (fun i : Fin p => h * m i = j)).card : ℤ))) →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∀ z, z ∈ board p → ∃ i, z ∈ copy P (m i) (v i)) →
      (∀ i j, ((m i).swap.xor (m i).negx).xor (m i).negy = ((m j).swap.xor (m j).negx).xor (m j).negy) → False

/-- All remaining cases of the original swapping hypothesis. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ P : Finset Cell, IsPattern p P →
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (s : G → Motion),
    s 1 = ⟨false, false, false⟩ →
    (∀ h g, s (h * g) =
      ⟨(s h).swap.xor (s g).swap,
       (s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),
       (s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩) →
    ∀ (m : Fin p → G) (v : Fin p → Cell),
    (∀ i, copy P (s (m i)) (v i) ⊆ board p) →
    (∀ i j, i ≠ j → copy P (s (m i)) (v i) ∩ copy P (s (m j)) (v j) = ∅) →
    (∀ z, z ∈ board p → ∃ i, z ∈ copy P (s (m i)) (v i)) →
    (p : ℤ) ^ 2 ∣ Matrix.det (fun h j : G =>
      ((univ.filter (fun i : Fin p => h * m i = j)).card : ℤ))) →
    ¬((∃ y : ℤ, P = (range p).image (fun x : ℕ => ((x : ℤ), y))) ∨
       (∃ x : ℤ, P = (range p).image (fun y : ℕ => (x, (y : ℤ))))) →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∀ z, z ∈ board p → ∃ i, z ∈ copy P (m i) (v i)) →
      (∃ i, (m i).swap = true) →
      (p % 4 ≠ 3 ∨ ∃ i j, ((m i).swap.xor (m i).negx).xor (m i).negy ≠ ((m j).swap.xor (m j).negx).xor (m j).negy) → False

theorem main : H1 → H2 → OMA.R_oeis_a363381_R2_H2_R1.H2 := by
  intro one rest p hp hl P Pat r2 NB m v F D C Swap
  by_cases Phase : p % 4 = 3
  · by_cases Same : ∀ i j, ((m i).swap.xor (m i).negx).xor (m i).negy = ((m j).swap.xor (m j).negx).xor (m j).negy
    · exact one p hp hl Phase P r2 m v F D C Same
    · have Mix : ∃ i j, ((m i).swap.xor (m i).negx).xor (m i).negy ≠ ((m j).swap.xor (m j).negx).xor (m j).negy := by
        push Not at Same
        exact Same
      exact rest p hp hl P Pat r2 NB m v F D C Swap (Or.inr Mix)
  · exact rest p hp hl P Pat r2 NB m v F D C Swap (Or.inl Phase)

end OMA.R_oeis_a363381_R2_H2_R1_H2_R1

