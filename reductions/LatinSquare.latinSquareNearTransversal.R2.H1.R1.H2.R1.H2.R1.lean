import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (T : LatinSquare n), Even n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      (∀ i j, h (T.mat i j) = f i * g j) ∧
      (¬ ∃ σ : G ≃ G, Function.Injective (fun x : G => x * σ x))) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (T : LatinSquare n), Even n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      (∀ i j, h (T.mat i j) = f i * g j) ∧
      (¬ ∃ σ : G ≃ G, Function.Injective (fun x : G => x * σ x))) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1
