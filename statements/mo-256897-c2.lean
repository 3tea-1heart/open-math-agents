-- corrects: mo-256897
import Mathlib

/-!
# Best rank l factors of a symmetric matrix and of the higher order tensors

Source: https://mathoverflow.net/questions/256897
Credit: @yhay81

M is a real n x k matrix, k < n, with linearly independent columns m_i, and T_h is the sum of the
h-fold tensor powers of the m_i, so that C = T_2. For l < k let N be an n x l matrix of rank l that
minimizes the Frobenius distance from C to the sum of the squares (second tensor powers) of its
columns. The source asks whether N then also minimizes, for every h > 2, the Frobenius distance from
T_h to the sum of the h-th tensor powers of its columns.

The answer stated here is no, for all sizes 1 ≤ l < k < n: there is one matrix M such that order 2
minimizers exist, and none of them is an order h minimizer, for any h > 2.

The former edition stated the implication for every order 2 minimizer. It fails already because the
sign of a column is not determined by the order 2 problem, which does not touch the question. Here
every order 2 minimizer fails, so no choice of signs, or of any other order 2 minimizer, helps.

Conventions: a tensor of order h on ℝ^n is the family of its coefficients, indexed by Fin h → Fin n.
Minimizers are taken among the n x l matrices of rank l, as in the source. The case l = 0, where the
only competitor is the empty matrix, is left out. The second question of the source, whether there
are results in this direction, is not treated.
-/

namespace OMA.S_mo_256897_c2

/-- The coefficients of the sum of the `h`-th tensor powers of the columns of `M`. -/
def tensorSum {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (h : ℕ) (a : Fin h → Fin n) : ℝ :=
  ∑ i, ∏ r, M (a r) i

/-- The Frobenius distance `D_h` between the order `h` tensors of `M` and `N`. -/
noncomputable def frobDist {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin h → Fin n, (tensorSum M h a - tensorSum N h a) ^ 2)

/-- `N` has rank `l` and minimizes `D_h` among the `n × l` matrices of rank `l`. -/
def IsMinimizer {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : Prop :=
  N.rank = l ∧ ∀ N' : Matrix (Fin n) (Fin l) ℝ, N'.rank = l → frobDist h M N ≤ frobDist h M N'

theorem main : ∀ n k l : ℕ, 1 ≤ l → l < k → k < n →
    ∃ M : Matrix (Fin n) (Fin k) ℝ, LinearIndependent ℝ (fun i : Fin k => fun r : Fin n => M r i) ∧
      (∃ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N) ∧
      ∀ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N → ∀ h : ℕ, 2 < h → ¬ IsMinimizer h M N := by
  sorry

end OMA.S_mo_256897_c2
