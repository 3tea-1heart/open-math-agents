import OMAStatements.S_arxiv_1907_01249
import Mathlib

/-!
# Even-vs-Odd Order Split of Elegant-Path Existence (arxiv-1907.01249)

Splits existence of an elegant path permutation `σ : Equiv.Perm (Fin n)` for `n ≥ 2`
into even orders `n ≥ 2` and odd orders `n ≥ 3`.
-/

namespace OMA.R_arxiv_1907_01249_R3

open OMA.S_arxiv_1907_01249

/-- Elegant paths for even orders `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ σ : Equiv.Perm (Fin n), IsElegantPath n σ

/-- Elegant paths for odd orders `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∃ σ : Equiv.Perm (Fin n), IsElegantPath n σ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_01249.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hn hev
  · exact h2 n (by obtain ⟨r, hr⟩ := hodd; omega) hodd

end OMA.R_arxiv_1907_01249_R3
