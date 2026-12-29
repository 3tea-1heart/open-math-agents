import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2

/-!
# Complementary Farey cones for periodic odd words

The parent equality gives the exponent-word length and sum as positive
combinations of the two Farey neighbors. We separate the adjacent cones
`u ≤ v` and `v < u`. The first cone is the range where the finer run-product
cycle bound can apply: compress an arbitrary sequence of exponent-one steps,
then its next exponent of at least two, before multiplying the cycle bounds.
Both hypotheses must be discharged separately; this file only proves the split.
-/

-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1

def H1 : Prop := ∀ u v : ℕ, 0 < u → 0 < v → u ≤ v → ∀ bs : List ℕ,
    bs.length+1 = 665*u + 2301*v → bs.sum+1 = 1054*u + 3647*v →
    (∀ b ∈ bs, 1 ≤ b) → ∀ x : ℕ, 1048576 ≤ x → x % 2 = 1 →
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 ≠
      ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x

def H2 : Prop := ∀ u v : ℕ, 0 < u → 0 < v → v < u → ∀ bs : List ℕ,
    bs.length+1 = 665*u + 2301*v → bs.sum+1 = 1054*u + 3647*v →
    (∀ b ∈ bs, 1 ≤ b) → ∀ x : ℕ, 1048576 ≤ x → x % 2 = 1 →
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 ≠
      ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 u v hu hv bs hl hs hp x hx ho
  by_cases h : u ≤ v
  · exact h1 u v hu hv h bs hl hs hp x hx ho
  · exact h2 u v hu hv (Nat.lt_of_not_ge h) bs hl hs hp x hx ho

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1
