-- corrects: mo-290828
import Mathlib

/-!
# The largest eigenvalue of a symmetric Bernoulli matrix, divided by n

Source: https://mathoverflow.net/questions/290828
Credit: @yhay81

Let `X` be the random symmetric `n × n` matrix whose diagonal entries are fixed as 1 and whose
entries above the diagonal are independent Bernoulli(`p`) variables. The source quotes a result on
the constant at which `λ₁(X / √n)` concentrates, and asks whether there is a similar result for
`λ₁(X) / n`. The answer stated here: for every `p` in `[0, 1]`, `λ₁(X) / n` concentrates at `p`
as `n → ∞`, that is, for every `ε > 0` the probability of `|λ₁(X) / n - p| ≥ ε` tends to 0.
This value was suggested by Brendan McKay in a comment under the question.

The former edition stated only that `λ₁(X / √n)` and `λ₁(X) / √n` have the same law at each fixed
size `n`; it contained no statement about `λ₁(X) / n`.

Conventions:
* The matrices of different sizes may live on different probability spaces, and nothing is assumed
  about their joint law.
* `bernoulliMeasure 1 0 p` gives mass `p` to the value 1 and mass `1 - p` to the value 0.
* `largestEigenvalue A` is the supremum of the real spectrum of `A`. For a real symmetric matrix of
  positive size this spectrum is finite and nonempty, so the supremum is the largest eigenvalue.
  The size `n = 0` has no influence on the limit.

Not treated: the preliminary question of the source, whether `λ₁(X / √n)` and `λ₁(X) / √n` have the
same distribution as `n → ∞`, and its remark that in a simulation `λ₁(X) / n` looks Gaussian.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_290828_c2

/-- The largest eigenvalue of a real symmetric matrix. -/
noncomputable def largestEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (spectrum ℝ A)

/-- `X` is a random symmetric matrix with unit diagonal whose entries above the diagonal are
independent and Bernoulli(`p`) distributed. -/
structure IsSymmetricBernoulli {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (p : Set.Icc (0 : ℝ) 1) {n : ℕ} (X : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : ∀ ω, (X ω).IsSymm
  diag : ∀ ω i, X ω i i = 1
  law : ∀ i j, i < j → HasLaw (fun ω => X ω i j) (bernoulliMeasure 1 0 p) P
  indep : iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => X ω e.1.1 e.1.2) P

theorem main : ∀ (p : Set.Icc (0 : ℝ) 1)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ),
    (∀ n, IsSymmetricBernoulli (P n) p (X n)) →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => P n {ω | ε ≤ |largestEigenvalue (X n ω) / n - (p : ℝ)|})
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_290828_c2
