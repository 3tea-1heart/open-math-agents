-- corrects: arxiv-2302.00760
import Mathlib

/-!
# Coupling a permuted random walk on a regular tree above the lazy random walk

Source: https://arxiv.org/abs/2302.00760, *Random walks on regular trees can not be slowed down*,
by Omer Angel, Jacob Richey, Yinon Spinka and Amir Yehudayoff.
Credit: @yhay81

Let `d > 2` and let `o` be the root of the `d`-regular tree. The lazy random walk `X` starts at `o`,
and `X (t+1)` is uniform on the `d + 1` vertices at distance at most one from `X t`. Given
permutations `π 1, π 2, ...` of the vertices, the permuted walk `Y` starts at `o`, and `Y (t+1)` is
the image under `π (t+1)` of a uniform vertex at distance at most one from `Y t`.
The paper proves that `|Y t|` stochastically dominates `|X t|` at each fixed time `t`. In its
subsection `The speed process` it compares the two processes as a whole, and for `d > 2` and
general permutations it leaves the following open: can the two processes always be coupled so
that, almost surely, `|X t| ≤ |Y t|` for all large enough `t`?
The statement below says that they can.

The former edition stated Proposition 4.1 of the paper, an auxiliary inequality on neighborhoods
which the paper proves, and not this question.

Conventions. `|v|` is the graph distance `G.dist o v`. `IsPermutedLazyWalk` gives the law of a process
by the probability of every finite path; the lazy walk is the case in which all permutations are
the identity. A coupling is a pair of processes with these laws on one probability space.
Not treated here: the question of the abstract whether the walk can be slowed down, which the paper
answers itself, and the less specific question how strong the failure of a pathwise comparison can
be for general permutations.

On the proof. The paper couples a walk on the integers with a copy of itself that stays ahead by almost the
square root of `t`, and it notes that a coupling of `X` and `Y` with a smaller loss would then be
enough. The proof given with this statement follows that plan.
-/

namespace OMA.S_arxiv_2302_00760_c2

open MeasureTheory Filter

/-- `Y` is the lazy random walk on `G` started at `o`, with the permutation `π t` applied right after
step `t` (`t = 1, 2, ...`). Every path `w 0, ..., w n` with `w 0 = o`, in which the preimage of
`w (i+1)` under `π (i+1)` is equal or adjacent to `w i` for each `i < n`, has probability
`(d + 1)⁻¹ ^ n`; every other path has probability zero. -/
def IsPermutedLazyWalk {V Ω : Type} [MeasurableSpace Ω] (G : SimpleGraph V) (d : ℕ) (o : V)
    (π : ℕ → Equiv.Perm V) (μ : Measure Ω) (Y : ℕ → Ω → V) : Prop :=
  (∀ t v, MeasurableSet {ω | Y t ω = v}) ∧
  ∀ (n : ℕ) (w : ℕ → V),
    ((w 0 = o ∧ ∀ i < n, w i = (π (i + 1)).symm (w (i + 1)) ∨
        G.Adj (w i) ((π (i + 1)).symm (w (i + 1)))) →
      μ.real {ω | ∀ i ≤ n, Y i ω = w i} = ((d + 1 : ℝ)⁻¹) ^ n) ∧
    (¬ (w 0 = o ∧ ∀ i < n, w i = (π (i + 1)).symm (w (i + 1)) ∨
        G.Adj (w i) ((π (i + 1)).symm (w (i + 1)))) →
      μ.real {ω | ∀ i ≤ n, Y i ω = w i} = 0)

theorem main : ∀ (V : Type) (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ) (o : V)
    (π : ℕ → Equiv.Perm V), 2 < d → G.IsTree → G.IsRegularOfDegree d →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X Y : ℕ → Ω → V),
      IsProbabilityMeasure μ ∧
      IsPermutedLazyWalk G d o (fun _ => Equiv.refl V) μ X ∧
      IsPermutedLazyWalk G d o π μ Y ∧
      ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, G.dist o (X t ω) ≤ G.dist o (Y t ω) := by
  sorry

end OMA.S_arxiv_2302_00760_c2
