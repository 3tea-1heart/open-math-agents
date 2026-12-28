import FormalConjectures.Wikipedia.SierpinskiNumber

/-!
# Covering-Set Membership vs. Minimality Split for Selfridge's Sierpiński Conjecture (`R2`)

Splits `IsLeast {k | k.IsSierpinskiNumber} 78557` into:
- `H1`: Selfridge's theorem that `78557` is a Sierpiński number,
- `H2`: minimality (no `k < 78557` is a Sierpiński number).
-/

namespace OMA.R_SierpinskiNumber_selfridge_conjecture_R2

/-- `78557` is a Sierpiński number (Selfridge 1962). -/
def H1 : Prop :=
  (78557 : ℕ).IsSierpinskiNumber

/-- No natural number strictly less than `78557` is a Sierpiński number. -/
def H2 : Prop :=
  ∀ k : ℕ, k < 78557 → ¬ k.IsSierpinskiNumber

theorem main : H1 → H2 → type_of% @SierpinskiNumber.selfridge_conjecture := by
  intro h1 h2
  refine ⟨h1, fun k hk => ?_⟩
  by_contra hlt
  exact h2 k (Nat.lt_of_not_ge hlt) hk

end OMA.R_SierpinskiNumber_selfridge_conjecture_R2
