-- corrects: mo-200925
import Mathlib

/-!
# Which normalization keeps the eigenvalues of a Wigner matrix from being large

Source: https://mathoverflow.net/questions/200925
Credit: @yhay81

The source takes two independent i.i.d. families of mean zero variables, `Z i j` for `i < j` and
`Y i`, forms the symmetric matrix `W_N` with these entries, divides it by `√N`, and asks for an
intuition or a short proof that this is the normalization that controls the eigenvalues from being
large. The former edition only computed the sum of the squared entries of a deterministic `±1`
matrix, with no random matrix and no eigenvalue.

This edition states the claim for an arbitrary sequence of scaling factors `c N`. The condition
`|c N| * √N ≤ C` for all `N`, that is `c N = O(1/√N)`, is equivalent to each of the following:

* the expected mean of the squares of the eigenvalues of `c N • W_N` stays bounded in `N`;
* for every `ε > 0` there is a bound `K` such that, for every `N`, the expected proportion of
  eigenvalues of `c N • W_N` of absolute value above `K` is at most `ε`.

So the factor `1/√N` keeps the eigenvalues under control in both senses, and no factor of larger
order does. The second sense is about proportions of eigenvalues, as is the semicircle law named in
the source; nothing is stated about the single largest eigenvalue.

Conventions: indices start at `0`; eigenvalues are counted with multiplicity, as roots of the
characteristic polynomial. The source does not write any moment condition except mean zero; here
the variances are finite and the variance of the off-diagonal entries is not zero. The laws of `Z`
and `Y` may differ. The first equivalence follows the answer by Marcel, who computes the average of
the trace of `X ^ 2` once from the eigenvalues and once from the entries. In the second one, the
proof also compares `W_N` with the matrix of its truncated and recentred off-diagonal entries and
uses the trace of the fourth power of that matrix. The request for an
intuition is not something a formal statement can treat.
-/

namespace OMA.S_mo_200925_c2

open MeasureTheory ProbabilityTheory

/-- The symmetric `N × N` matrix with entries `Z i j` above the diagonal and `Y i` on it,
before any normalization. -/
def wigner {Ω : Type} (Z : ℕ → ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i < j then Z i j ω else if j < i then Z j i ω else Y i ω

/-- The real eigenvalues of a square matrix, with multiplicity. -/
noncomputable def eigs {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Multiset ℝ :=
  A.charpoly.roots

theorem main : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (Z : ℕ → ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ),
    -- all the variables `Z i j` with `i < j` and `Y i` are independent
    iIndepFun (Sum.elim (fun p : {p : ℕ × ℕ // p.1 < p.2} => Z p.1.1 p.1.2) Y) P →
    -- each of the two families is identically distributed
    (∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P) →
    (∀ i, IdentDistrib (Y i) (Y 0) P P) →
    -- mean zero, finite variance, and the off-diagonal entries are not almost surely zero
    MemLp (Z 0 1) 2 P → MemLp (Y 0) 2 P →
    ∫ ω, Z 0 1 ω ∂P = 0 → ∫ ω, Y 0 ω ∂P = 0 →
    0 < ∫ ω, (Z 0 1 ω) ^ 2 ∂P →
    ∀ c : ℕ → ℝ,
      ((∃ C : ℝ, ∀ N : ℕ,
          ∫ ω, ((eigs (c N • wigner Z Y N ω)).map (fun x => x ^ 2)).sum ∂P ≤ C * N) ↔
        ∃ C : ℝ, ∀ N : ℕ, |c N| * Real.sqrt N ≤ C) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ N : ℕ,
          ∫⁻ ω, (((eigs (c N • wigner Z Y N ω)).filter (fun x => K < |x|)).card : ENNReal) ∂P
            ≤ ENNReal.ofReal (ε * N)) ↔
        ∃ C : ℝ, ∀ N : ℕ, |c N| * Real.sqrt N ≤ C) := by
  sorry

end OMA.S_mo_200925_c2
