-- corrects: mo-458529
import Mathlib

/-!
# The kernel differences of discrete orthogonal polynomials in terms of `P_n` and `P_{n-1}`

Source: https://mathoverflow.net/questions/458529
Credit: @yhay81

For monic polynomials orthogonal with respect to `⟨f, g⟩ = ∑_{k=0}^{N} f(k) g(k) ρ(k)`, the source asks to
show that `𝒦_{n-1}^{(0,j)}(x, y) = A(x, y) P_n(x) + B(x, y) P_{n-1}(x)` for `x ≠ y`, gives a derivation
by a Leibniz rule for `Δ`, and ends with the question whether that derivation is correct.

The former edition only asserted that some `A` and `B` exist, did not treat the derivation, and took the
Christoffel-Darboux formula as a hypothesis. Here `main` states four things.
1. The Leibniz rule as printed in the source, with `Δ^{n-k} g(x-k)`, is false.
2. With `Δ^{n-k} g(x+k)` in its place the rule holds.
3. The closed form that the source derives for `Δ^j_y (P(y)/(x-y))` is correct, for every function `P`,
   whenever its denominator `[x-y]_{j+1}` is not zero.
4. There are `A` and `B` for which the representation holds for all `x ≠ y`, and they are the ones
   given by the source's closed forms wherever `[x-y]_{j+1} ≠ 0`. If `x - y` is one of `1, ..., j`, the source's formula
   divides by zero, and there only the existence of `A` and `B` is asserted.

Conventions. `Δ` is Mathlib's `fwdDiff 1`, `[z]_k` is `descPochhammer`, `‖P‖²` is `⟨P, P⟩`, and the weight
is positive on `0, ..., N`. The source allows `n = 0`, where `P_{-1}` is not defined; we take
`1 ≤ n ≤ N`. The Christoffel-Darboux formula is not assumed. Two slips in the source's displays are
not formalised: the first display of the derivation has `𝒦_n` for `𝒦_{n-1}`, and the two intermediate
sums for `Δ^j_y (P_{n-1}(y)/(x-y))` start at `k = 1` and have `Δ^j` where `k = 0` and `Δ^k` are needed.
-/

namespace OMA.S_mo_458529_c2

open Polynomial Finset

/-- The inner product `⟨f, g⟩ = ∑_{k=0}^{N} f(k) g(k) ρ(k)`. -/
noncomputable def ip (N : ℕ) (ρ : ℕ → ℝ) (f g : ℝ[X]) : ℝ :=
  ∑ k ∈ range (N + 1), f.eval (k : ℝ) * g.eval (k : ℝ) * ρ k

/-- `P_0, ..., P_N` are monic, `P_n` has degree `n`, and they are pairwise orthogonal. -/
def IsMonicOrthogonal (N : ℕ) (ρ : ℕ → ℝ) (P : ℕ → ℝ[X]) : Prop :=
  (∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) ∧
    ∀ m ≤ N, ∀ n ≤ N, m ≠ n → ip N ρ (P m) (P n) = 0

/-- The reproducing kernel `𝒦_n(x, y) = ∑_{k=0}^{n} P_k(x) P_k(y) / ‖P_k‖²`. -/
noncomputable def kernel (N : ℕ) (ρ : ℕ → ℝ) (P : ℕ → ℝ[X]) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (P k).eval x * (P k).eval y / ip N ρ (P k) (P k)

/-- The iterated forward difference `Δ^j f`, with `Δ f(x) = f(x+1) - f(x)`. -/
noncomputable def diff (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := (fwdDiff (1 : ℝ))^[j] f

/-- The falling factorial `[z]_k = z (z-1) ... (z-k+1)`. -/
noncomputable def falling (z : ℝ) (k : ℕ) : ℝ := (descPochhammer ℝ k).eval z

/-- The source's closed form `j!/[x-y]_{j+1} ∑_{k=0}^{j} Δ^k f(y)/k! [x-y]_k`. -/
noncomputable def closedForm (j : ℕ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (j.factorial : ℝ) / falling (x - y) (j + 1) *
    ∑ k ∈ range (j + 1), diff k f y / (k.factorial : ℝ) * falling (x - y) k

theorem main :
    (¬ ∀ (n : ℕ) (f g : ℝ → ℝ) (x : ℝ), diff n (fun t => f t * g t) x =
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * diff k f x * diff (n - k) g (x - k)) ∧
    (∀ (n : ℕ) (f g : ℝ → ℝ) (x : ℝ), diff n (fun t => f t * g t) x =
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * diff k f x * diff (n - k) g (x + k)) ∧
    (∀ (j : ℕ) (f : ℝ → ℝ) (x y : ℝ), falling (x - y) (j + 1) ≠ 0 →
        diff j (fun t => f t / (x - t)) y = closedForm j f x y) ∧
    (∀ (N : ℕ) (ρ : ℕ → ℝ) (P : ℕ → ℝ[X]), (∀ k ≤ N, 0 < ρ k) → IsMonicOrthogonal N ρ P →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ j : ℕ, ∃ A B : ℝ → ℝ → ℝ,
        (∀ x y : ℝ, x ≠ y → diff j (fun t => kernel N ρ P (n - 1) x t) y =
          A x y * (P n).eval x + B x y * (P (n - 1)).eval x) ∧
        ∀ x y : ℝ, falling (x - y) (j + 1) ≠ 0 →
          A x y = closedForm j (fun t => (P (n - 1)).eval t) x y /
              ip N ρ (P (n - 1)) (P (n - 1)) ∧
          B x y = -(closedForm j (fun t => (P n).eval t) x y /
              ip N ρ (P (n - 1)) (P (n - 1)))) := by
  sorry

end OMA.S_mo_458529_c2
