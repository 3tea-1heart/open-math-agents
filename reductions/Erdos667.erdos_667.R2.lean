import FormalConjectures.ErdosProblems.«667»

/-!
# Trivial Low-p Discharge (p ≤ 2) and Clique-Size Split of Erdos Problem 667

Unconditionally proves `StrictMonoOn (c p) (Set.Icc 1 ((p - 1).choose 2 + 1))` for all
`p ≤ 2` (since `(p - 1).choose 2 = 0` collapses the interval to the singleton `{1}`),
and splits `p ≥ 3` into `p = 3` and `p ≥ 4`.
-/

namespace OMA.R_Erdos667_erdos_667_R2

open Erdos667

/-- The base non-degenerate case `p = 3` (interval `Set.Icc 1 2`). -/
def H1 : Prop :=
  StrictMonoOn (c 3) (Set.Icc 1 2)

/-- Higher clique sizes `p ≥ 4`. -/
def H2 : Prop :=
  ∀ p : ℕ, 4 ≤ p → StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

theorem main : H1 → H2 → type_of% @Erdos667.erdos_667 := by
  intro h1 h2 p
  match p with
  | 0 | 1 | 2 =>
    intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    norm_num at ha hb
    omega
  | 3 => exact h1
  | n + 4 => exact h2 (n + 4) (by omega)

end OMA.R_Erdos667_erdos_667_R2
