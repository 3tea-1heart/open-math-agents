-- corrects: mo-415488
import Mathlib

/-!
# Is the commutator of unitaries at distance o(√n) from the identity of smaller order?

Source: https://mathoverflow.net/questions/415488 (asked by BharatRam)
Credit: @yhay81

The source takes unitary n × n matrices A, B for which the Frobenius norms ‖A - I‖ and ‖B - I‖ are o(√n),
and asks whether ‖AB - BA‖ is still asymptotically strictly smaller than ‖A - I‖ and ‖B - I‖, as it is in
a small ball around the identity.

`CommutatorShrinks` is that assertion for sequences A n, B n in U(n), with `asymptotically strictly smaller`
read as little-o. The theorem says that the answer is no. Its second part shows that the answer depends
neither on bounded sequences nor on the little-o reading: for every rate r with r → ∞ and r = o(√n) there
are A n, B n whose distances from the identity have exact order r, and whose commutator has Frobenius norm
equal to √2 times each of the two distances.

The former edition did not state this asymptotic question. It combined an upper bound, one family of
examples in dimension 2k + k², and an average over coordinate permutations that the source does not mention.

The idea of the example, an orthogonal sum of N ≤ n copies of a noncommuting pair in U(2), is due to
Christian Remling in the comments.

Not treated: the open-ended request `what can we say about ‖AB - BA‖`, and the hope for a small commutator
`at least statistically with some sharp estimates`, for which the question fixes no probability law.
-/

namespace OMA.S_mo_415488_c2

open Filter Asymptotics
open scoped Matrix.Norms.Frobenius

/-- The Frobenius distance from the identity. -/
noncomputable def dist1 {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  ‖(A : Matrix (Fin n) (Fin n) ℂ) - 1‖

/-- The Frobenius norm of the commutator AB - BA. -/
noncomputable def comm {n : ℕ} (A B : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  ‖(A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)
    - (B : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ)‖

/-- The assertion the source asks about. -/
def CommutatorShrinks : Prop :=
  ∀ A B : (n : ℕ) → Matrix.unitaryGroup (Fin n) ℂ,
    (fun n => dist1 (A n)) =o[atTop] (fun n : ℕ => √(n : ℝ)) →
    (fun n => dist1 (B n)) =o[atTop] (fun n : ℕ => √(n : ℝ)) →
    (fun n => comm (A n) (B n)) =o[atTop] (fun n => dist1 (A n)) ∧
    (fun n => comm (A n) (B n)) =o[atTop] (fun n => dist1 (B n))

theorem main :
    ¬ CommutatorShrinks ∧
    ∀ r : ℕ → ℝ, Tendsto r atTop atTop → r =o[atTop] (fun n : ℕ => √(n : ℝ)) →
      ∃ A B : (n : ℕ) → Matrix.unitaryGroup (Fin n) ℂ,
        (fun n => dist1 (A n)) =Θ[atTop] r ∧
        (fun n => dist1 (B n)) =Θ[atTop] r ∧
        ∀ n, comm (A n) (B n) = √2 * dist1 (A n) ∧ comm (A n) (B n) = √2 * dist1 (B n) := by
  sorry

end OMA.S_mo_415488_c2
