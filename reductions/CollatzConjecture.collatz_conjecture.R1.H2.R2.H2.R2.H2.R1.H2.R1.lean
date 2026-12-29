import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1

/-!
# Refined complementary cones for periodic odd words

Use both floor endpoints in a high exponent run with no exponent-one
prefix. The resulting tighter endpoint envelope rules out 4u ≤ 5v;
positivity of the folded numerator independently rules out 41v ≤ 2u.
This reduction separates the two provable outer cones from the remaining
open middle cone, preserving the original guarded integer fold unchanged.
-/
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1

def H1 : Prop := ∀ u v : ℕ, 0 < u → 0 < v → v < u → 4*u ≤ 5*v → ∀ bs : List ℕ,
    bs.length+1 = 665*u + 2301*v → bs.sum+1 = 1054*u + 3647*v →
    (∀ b ∈ bs, 1 ≤ b) → ∀ x : ℕ, 1048576 ≤ x → x % 2 = 1 →
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 ≠
      ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x

def H2 : Prop := ∀ u v : ℕ, 0 < u → 0 < v → v < u → 5*v < 4*u → 2*u < 41*v → ∀ bs : List ℕ,
    bs.length+1 = 665*u + 2301*v → bs.sum+1 = 1054*u + 3647*v →
    (∀ b ∈ bs, 1 ≤ b) → ∀ x : ℕ, 1048576 ≤ x → x % 2 = 1 →
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 ≠
      ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x

def H3 : Prop := ∀ u v : ℕ, 0 < u → 0 < v → v < u → 41*v ≤ 2*u → ∀ bs : List ℕ,
    bs.length+1 = 665*u + 2301*v → bs.sum+1 = 1054*u + 3647*v →
    (∀ b ∈ bs, 1 ≤ b) → ∀ x : ℕ, 1048576 ≤ x → x % 2 = 1 →
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 ≠
      ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 u v hu hv huv bs hl hs hp x hx ho
  by_cases hlow : 4*u ≤ 5*v
  · exact h1 u v hu hv huv hlow bs hl hs hp x hx ho
  · by_cases hhigh : 41*v ≤ 2*u
    · exact h3 u v hu hv huv hhigh bs hl hs hp x hx ho
    · exact h2 u v hu hv huv (by omega) (by omega) bs hl hs hp x hx ho

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1
