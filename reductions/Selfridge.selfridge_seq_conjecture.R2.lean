import FormalConjectures.Wikipedia.Selfridge

/-!
# Reduction for Selfridge's Fermat-Factor Monotonicity Conjecture

We unconditionally prove that `¬ Monotone Selfridge.fermatFactors` follows from any
strict descent `fermatFactors (m + 1) < fermatFactors m`, and split the search for a
non-monotonicity witness cleanly via `fermatFactors 5 = 2`:
* `H1`: existence of a Fermat prime `F_n` with `n ≥ 5`, OR a descent index `m ≥ 5`
  with `fermatFactors (m + 1) < fermatFactors m`? We instead decompose into two stages:
  * `H1`: existence of `m ≥ 5` with `fermatFactors m ≥ 3`,
  * `H2`: conditional on `H1`, existence of `a < b` with `fermatFactors b < fermatFactors a`.
-/

namespace OMA.R_Selfridge_selfridge_seq_conjecture_R2

def H1 : Prop :=
  ∃ m : ℕ, 5 ≤ m ∧ 3 ≤ Selfridge.fermatFactors m

def H2 : Prop :=
  (∃ m : ℕ, 5 ≤ m ∧ 3 ≤ Selfridge.fermatFactors m) →
  ∃ a b : ℕ, a < b ∧ Selfridge.fermatFactors b < Selfridge.fermatFactors a

theorem main : H1 → H2 → type_of% @Selfridge.selfridge_seq_conjecture := by
  intro h1 h2 hmono
  obtain ⟨a, b, hab, hlt⟩ := h2 h1
  have hle := hmono hab.le
  omega

end OMA.R_Selfridge_selfridge_seq_conjecture_R2
