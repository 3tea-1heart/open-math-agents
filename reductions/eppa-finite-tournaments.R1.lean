import OMAStatements.S_eppa_finite_tournaments

/-!
Reduction of `eppa-finite-tournaments` separating the small base cases (`n ≤ 3`) from the open
regime (`n ≥ 4`):
- `H1`: every finite tournament on at most `3` vertices admits a finite EPPA extension (using
  `C₃` and the Paley tournament `P₇` for the cyclic and transitive 3-vertex tournaments).
- `H2`: every finite tournament on at least `4` vertices admits a finite EPPA extension.
-/

namespace OMA.R_eppa_finite_tournaments_R1

open OMA.S_eppa_finite_tournaments

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 3 → ∀ (A : Tour n), ∃ (m : ℕ) (B : Tour m) (e : Fin n ↪ Fin m),
    (∀ i j, A.r i j ↔ B.r (e i) (e j)) ∧
    ∀ f, PartIso A f → ∃ g : Equiv.Perm (Fin m),
      (∀ i j, B.r i j ↔ B.r (g i) (g j)) ∧ ∀ i a, f i = some a → g (e i) = e a

def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (A : Tour n), ∃ (m : ℕ) (B : Tour m) (e : Fin n ↪ Fin m),
    (∀ i j, A.r i j ↔ B.r (e i) (e j)) ∧
    ∀ f, PartIso A f → ∃ g : Equiv.Perm (Fin m),
      (∀ i j, B.r i j ↔ B.r (g i) (g j)) ∧ ∀ i a, f i = some a → g (e i) = e a

theorem main : H1 → H2 → type_of% @OMA.S_eppa_finite_tournaments.main := by
  intro h1 h2 n A
  by_cases h : n ≤ 3
  · exact h1 n h A
  · exact h2 n (by omega) A

end OMA.R_eppa_finite_tournaments_R1
