-- corrects: mo-457936
import Mathlib

/-!
# Limiting distribution of the peaks of Dyck paths of length 2n with about n/2 peaks

Source: https://mathoverflow.net/questions/457936
Credit: @yhay81

The question. D(n,k) is the set of Dyck words of length 2n with k peaks, a peak being an
occurrence of `()`; its position is q when the places q and q+1 of the word (counted from 1) hold
`(` and `)`. The measure μ(n,k) puts mass 1/(k * #D(n,k)) at q/(2n) for every word in D(n,k) and
every peak position q of that word. What is the weak limit of μ(n,k) when k/n tends to 1/2?

The statement. The weak limit is the uniform distribution on [0,1]: for all sequences n, k of
natural numbers with n → ∞ and k/n → 1/2, and for every bounded continuous f, the integral of f
against μ(n,k) tends to the integral of f over [0,1].

Conventions. Dyck words are Mathlib's `DyckWord`, whose lists are indexed from 0, so place q is the
list index q-1. The normalising constant is the cardinality of D(n,k), which the source identifies
with the Narayana number N(n,k). The degenerate cases n = 0, k = 0 and D(n,k) empty occur for only
finitely many terms of the sequences considered, so they do not affect the limit.

The former edition stated that the Dyck words of semilength n are counted by the Catalan number;
peaks did not occur in it.

In the comments under the question David E Speyer writes that he suspects equidistribution and
sketches an argument for it. The weak limit is the only question of the source.
-/

namespace OMA.S_mo_457936_c2

open Filter Topology MeasureTheory

/-- The positions of the peaks of a Dyck word, counted from 1: all q such that
the places q and q+1 hold an up step and a down step. -/
def peaks (w : DyckWord) : Finset ℕ :=
  (Finset.Icc 1 (w.toList.length - 1)).filter
    (fun q => w.toList[q - 1]? = some DyckStep.U ∧ w.toList[q]? = some DyckStep.D)

/-- The Dyck words of length 2n with exactly k peaks. -/
def D (n k : ℕ) : Finset {w : DyckWord // w.semilength = n} :=
  Finset.univ.filter (fun w => (peaks w.1).card = k)

/-- The averaged, rescaled distribution of the peak positions over all words in D(n,k). -/
noncomputable def μ (n k : ℕ) : Measure ℝ :=
  (((D n k).card : ENNReal)⁻¹ * (k : ENNReal)⁻¹) •
    ∑ w ∈ D n k, ∑ q ∈ peaks w.1, Measure.dirac ((q : ℝ) / (2 * (n : ℝ)))

theorem main : ∀ n k : ℕ → ℕ, Tendsto n atTop atTop →
    Tendsto (fun j => (k j : ℝ) / (n j : ℝ)) atTop (𝓝 (1 / 2)) →
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun j => ∫ x, f x ∂(μ (n j) (k j))) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  sorry

end OMA.S_mo_457936_c2
