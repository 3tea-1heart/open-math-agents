import OMAReductions.R_arxiv_1907_05379_R1

/-!
# Split of the finite-block criterion for the longest convex chain

Splits `arxiv-1907.05379.R1.H4` into its upper-bound and strict-lower-bound halves.
-/

namespace OMA.R_arxiv_1907_05379_R1_H4_R1

open OMA.S_arxiv_1907_05379 Filter Finset Topology

private noncomputable def trunc (a : ℕ → ℝ) (t m : ℕ) : ℝ :=
  ∑ j ∈ range m, Real.exp (-(t : ℝ)^3) * ((t : ℝ)^3)^j / j.factorial * a j

/-- Upper half of the finite-block criterion: every positive block test is at most 3. -/
def H1 : Prop :=
  ∀ p q r : ℝ × ℝ, AffineIndependent ℝ ![p,q,r] →
    ∀ t : ℕ, 0 < t → ∀ m : ℕ,
      trunc (expectedLongest p q r) t m / t ≤ 3

/-- Strict lower half of the finite-block criterion: block tests approach 3 from below. -/
def H2 : Prop :=
  ∀ p q r : ℝ × ℝ, AffineIndependent ℝ ![p,q,r] →
    ∀ r' : ℝ, r' < 3 →
      ∃ t : ℕ, 0 < t ∧ ∃ m : ℕ,
        r' < trunc (expectedLongest p q r) t m / t

theorem main : H1 → H2 → OMA.R_arxiv_1907_05379_R1.H4 := by
  intro h1 h2 p q r hp
  change (∀ t : ℕ, 0 < t → ∀ m : ℕ,
      trunc (expectedLongest p q r) t m / t ≤ 3) ∧
    (∀ r' : ℝ, r' < 3 →
      ∃ t : ℕ, 0 < t ∧ ∃ m : ℕ,
        r' < trunc (expectedLongest p q r) t m / t)
  exact ⟨h1 p q r hp, h2 p q r hp⟩

end OMA.R_arxiv_1907_05379_R1_H4_R1
