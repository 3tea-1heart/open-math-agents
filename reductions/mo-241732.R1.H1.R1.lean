import OMAReductions.R_mo_241732_R1

/-!
# Positivity of the Logarithmic Restart Budget `K` in mo-241732.R1.H1

For every scale `2 ≤ B`, `14 ≤ Nat.log 2 (B ^ 14)` and `4 * L ^ 2 < 2 ^ L ≤ B ^ 14`
(`L = Nat.log 2 (B ^ 14)`), ensuring `1 ≤ K = B ^ 14 / (4 * L ^ 2)` and normalizing `H1` to
cutoffs `2 ≤ b`.
-/

namespace OMA.R_mo_241732_R1_H1_R1

open Finset OMA.S_mo_241732

/-- Logarithmic and budget lower bounds `14 ≤ L` and `1 ≤ K` for all `2 ≤ B`. -/
def H1 : Prop :=
  ∀ B : ℕ, 2 ≤ B →
    14 ≤ Nat.log 2 (B ^ 14) ∧
      1 ≤ (B ^ 14) / (4 * (Nat.log 2 (B ^ 14)) ^ 2)

/-- Restart moment-matching lower bound restricted to `2 ≤ b` with `14 ≤ L` and `1 ≤ K`. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ B : ℕ, b ≤ B ∧
    let X := B ^ 14
    let h := B ^ 10
    let L := Nat.log 2 X
    let K := X / (4 * L ^ 2)
    let F := fun a : Finset ℕ × ℕ =>
      let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
      (insert v a.1, v)
    let R := fun s : ℕ => F^[h] (Icc 1 s, s)
    let S := fun s : ℕ => (Icc 1 (s + h)).image x
    let I := (Ico X (3 * X)).filter fun s =>
      Icc 1 s ⊆ S s ∧ (R s).2 = x (s + h) ∧
      (∑ y ∈ (R s).1, (y : ℤ)) = (∑ y ∈ S s, (y : ℤ)) ∧
      (∑ y ∈ (R s).1, (y : ℤ) ^ 2) = (∑ y ∈ S s, (y : ℤ) ^ 2)
    14 ≤ L ∧ 1 ≤ K → 3 * K < 2 * I.card

theorem main : H1 → H2 → OMA.R_mo_241732_R1.H1 := by
  intro h1 h2 b
  obtain ⟨B, hB, hcard⟩ := h2 (max b 2) (le_max_right b 2)
  have hbB : b ≤ B := (le_max_left b 2).trans hB
  have hB2 : 2 ≤ B := (le_max_right b 2).trans hB
  dsimp only at hcard
  exact ⟨B, hbB, hcard (h1 B hB2)⟩

end OMA.R_mo_241732_R1_H1_R1
