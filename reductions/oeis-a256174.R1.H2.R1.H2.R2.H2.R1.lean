import OMAReductions.R_oeis_a256174_R1_H2_R1_H2_R2

/-!
Refine H2 at b = 10.
-/

namespace OMA.R_oeis_a256174_R1_H2_R1_H2_R2_H2_R1

open OMA.S_oeis_a256174

def H1 : Prop :=
  ∀ b : ℕ, 0 < b → b ≤ 10 → (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
    (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b+1 = 3 * p ^ e →
      p ∣ 1059118675701801114400 ∧ p ≠ 83) →
    ∀ (a d : ℕ) (ms : List ℕ), 3 ≤ ms.length →
    let rs := a :: (ms ++ [d])
    let n := b*(b+1)
    let t := (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0))
    let missing := fun p e : ℕ =>
      p.Prime ∧ 0 < e ∧ p^e ∣ n ∧ ¬ p^(e+1) ∣ n ∧ ¬ p^e ∣ a*d
    (∀ r ∈ rs, 0 < r) → t.1 = t.2 → t.1 < b →
    (∀ p e m : ℕ, p.Prime → n = p^e*m →
      let w := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+((m:ℤ))*z.2, ((m:ℤ))*z.1) else (z.1,0)) (1,1))
      (w.1:ZMod p) = (w.2:ZMod p)) →
    (∃ p e : ℕ, missing p e) →
    (∀ p e : ℕ, missing p e → (∀ r ∈ ms, ¬ p^(e+1) ∣ r) ∧
      ∃ (l r : List ℕ) (u v : ℕ), ms = l ++ u::v::r ∧ p^e ∣ u ∧ p^e ∣ v) →
    (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (n:ℕ)) 1) ≠ 1

def H2 : Prop :=
  ∀ b : ℕ, 10 < b → (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
    (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b+1 = 3 * p ^ e →
      p ∣ 1059118675701801114400 ∧ p ≠ 83) →
    ∀ (a d : ℕ) (ms : List ℕ), 3 ≤ ms.length →
    let rs := a :: (ms ++ [d])
    let n := b*(b+1)
    let t := (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0))
    let missing := fun p e : ℕ =>
      p.Prime ∧ 0 < e ∧ p^e ∣ n ∧ ¬ p^(e+1) ∣ n ∧ ¬ p^e ∣ a*d
    (∀ r ∈ rs, 0 < r) → t.1 = t.2 → t.1 < b →
    (∀ p e m : ℕ, p.Prime → n = p^e*m →
      let w := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+((m:ℤ))*z.2, ((m:ℤ))*z.1) else (z.1,0)) (1,1))
      (w.1:ZMod p) = (w.2:ZMod p)) →
    (∃ p e : ℕ, missing p e) →
    (∀ p e : ℕ, missing p e → (∀ r ∈ ms, ¬ p^(e+1) ∣ r) ∧
      ∃ (l r : List ℕ) (u v : ℕ), ms = l ++ u::v::r ∧ p^e ∣ u ∧ p^e ∣ v) →
    (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (n:ℕ)) 1) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a256174_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 10
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a256174_R1_H2_R1_H2_R2_H2_R1
