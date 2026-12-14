import FormalConjectures.ErdosProblems.«972»

/-!
Splits irrational multipliers `α > 1` into the bounded interval `1 < α < 2` (`H1`) and
`2 < α` (`H2`), using `Irrational α → α ≠ 2`.
-/

namespace OMA.R_Erdos972_erdos_972_R3

open Erdos972

/-- Irrational multipliers in `(1, 2)`. -/
def H1 : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 → Irrational α → (primeSet α).Infinite

/-- Irrational multipliers `2 < α`. -/
def H2 : Prop :=
  ∀ α : ℝ, 2 < α → Irrational α → (primeSet α).Infinite

theorem main : H1 → H2 → type_of% @Erdos972.erdos_972 := by
  intro h1 h2 α hα1 hirr
  rcases lt_trichotomy α 2 with hlt | heq | hgt
  · exact h1 α hα1 hlt hirr
  · exfalso
    rw [heq] at hirr
    exact hirr ⟨2, by norm_num⟩
  · exact h2 α hgt hirr

end OMA.R_Erdos972_erdos_972_R3
