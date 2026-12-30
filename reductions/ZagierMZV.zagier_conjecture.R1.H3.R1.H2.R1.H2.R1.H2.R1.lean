import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1

/-!
Split H2 at n = 304.
-/

namespace OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open ZagierMZV

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∀ T : Finset (List ℕ),
    (∀ s ∈ T, s.sum = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3) →
    LinearIndependent ℚ (fun s : ↥T =>
      ∑' m : {f : Fin s.val.reverse.length → ℕ // StrictMono f},
        ∏ i : Fin s.val.reverse.length, 1 / ((m.val i : ℝ) + 1) ^ (s.val.reverse.get i))

open ZagierMZV

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∀ T : Finset (List ℕ),
    (∀ s ∈ T, s.sum = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3) →
    LinearIndependent ℚ (fun s : ↥T =>
      ∑' m : {f : Fin s.val.reverse.length → ℕ // StrictMono f},
        ∏ i : Fin s.val.reverse.length, 1 / ((m.val i : ℝ) + 1) ^ (s.val.reverse.get i))

open ZagierMZV

theorem main : H1 → H2 → OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 304
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1
