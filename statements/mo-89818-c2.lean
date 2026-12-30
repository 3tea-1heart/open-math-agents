-- corrects: mo-89818
import Mathlib

/-!
# Is there a stronger bound than `P_m ≤ P` for the shifted Lyapunov equation?

Source: https://mathoverflow.net/questions/89818
Credit: @yhay81

The source takes real `n × n` matrices with `A` stable and `Q` positive semidefinite, the solution `P`
of `A P + P Aᵀ + Q = 0` and, for `α > 0`, the solution `P_m` of
`(A - α I) P_m + P_m (A - α I)ᵀ + Q = 0`. It notes `P_m ≤ P` and asks whether a stronger bound
exists, for example one of the form `P_m ≤ f(α) P`.

The theorem answers this for every size `n ≥ 1` and every `α > 0`.
* A factor that depends only on `α` (and `n`) cannot improve the bound: the least real `c` with
  `P_m ≤ c P` for all stable `A`, all positive semidefinite `Q` and all solutions `P`, `P_m` is `c = 1`.
* A factor that may also depend on `A` can: for each stable `A` there is `c < 1` such that `P_m ≤ c P`
  for all positive semidefinite `Q`. No formula for this `c` is claimed.

Conventions: `X ≤ Y` means that `Y - X` is positive semidefinite. Stable means that every complex
eigenvalue has negative real part. `P` and `P_m` are only assumed to satisfy the equations. The source
calls them positive definite; this is not assumed, and it holds in the examples used for the first
part. The empty size `n = 0` is excluded.

The former edition treated real numbers only, that is, the case `n = 1`.

The answer by Pait says that a bound in terms of `α` only should fail when the eigenvalues of `A` are
fast; the proof of the first part uses this idea with `A = -s I`, `Q = I` and large `s`. The answer by
Gustave Bainier gives a different bound, whose factor depends on `A` and on `P`.
-/

namespace OMA.S_mo_89818_c2

open Matrix

/-- Every complex eigenvalue of the real matrix `A` has negative real part. -/
def Stable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re < 0

/-- `P` solves the continuous Lyapunov equation `A P + P Aᵀ + Q = 0`. -/
def Lyapunov {n : ℕ} (A Q P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A * P + P * Aᵀ + Q = 0

theorem main : ∀ n : ℕ, 0 < n → ∀ α : ℝ, 0 < α →
    IsLeast {c : ℝ | ∀ A Q P Pm : Matrix (Fin n) (Fin n) ℝ, Stable A → Q.PosSemidef →
      Lyapunov A Q P → Lyapunov (A - α • (1 : Matrix (Fin n) (Fin n) ℝ)) Q Pm →
        (c • P - Pm).PosSemidef} 1 ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, Stable A → ∃ c : ℝ, c < 1 ∧
      ∀ Q P Pm : Matrix (Fin n) (Fin n) ℝ, Q.PosSemidef →
        Lyapunov A Q P → Lyapunov (A - α • (1 : Matrix (Fin n) (Fin n) ℝ)) Q Pm →
          (c • P - Pm).PosSemidef := by
  sorry

end OMA.S_mo_89818_c2
