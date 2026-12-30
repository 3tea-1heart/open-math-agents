-- corrects: mo-337031
import Mathlib

/-! Source: https://mathoverflow.net/questions/337031
The space of geometric p-rough paths (closure of smooth lifts, based increments, p-variation topology)
is homeomorphic to a Fréchet space, for every n, p ≥ 1 and T > 0. -/
namespace OMA.S_mo_337031_c2

open scoped ContDiff

noncomputable section

/-- Nondegenerate subintervals of [0,T]. -/
abbrev Segment (T : ℝ) := {u : ℝ × ℝ // 0 ≤ u.1 ∧ u.1 < u.2 ∧ u.2 ≤ T}

/-- Tensor coordinates at the positive levels through floor p. -/
abbrev Increments (n : ℕ) (p T : ℝ) :=
  (j : Fin ⌊p⌋₊) → (Fin (j.val + 1) → Fin n) → Segment T → ℝ

/-- Iterated integral in the coordinate word w, with last letter integrated last. -/
def coord {n : ℕ} (x : Fin n → ℝ → ℝ) (s : ℝ) :
    (k : ℕ) → (Fin k → Fin n) → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, w, t =>
    ∫ u in s..t, coord x s k (fun i => w i.castSucc) u * deriv (x (w (Fin.last k))) u

def lift {n : ℕ} (p T : ℝ) (x : Fin n → ℝ → ℝ) : Increments n p T :=
  fun j w I => coord x I.val.1 (j.val + 1) w I.val.2

/-- A common strict bound on the suprema of coordinate variation sums. -/
def near {n : ℕ} {p T : ℝ} (X Y : Increments n p T) (ε : ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < ε ∧
    ∀ (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (m : ℕ) (I : Fin m → Segment T),
      (∀ a b : Fin m, a < b → (I a).val.2 ≤ (I b).val.1) →
      (∑ a : Fin m, |X j w (I a) - Y j w (I a)| ^ (p / ((j.val : ℝ) + 1))) ≤ b

/-- Based geometric rough paths, by approximation by smooth lifts. -/
abbrev Geometric (n : ℕ) (p T : ℝ) :=
  {X : Increments n p T // ∀ ε : ℝ, 0 < ε →
    ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧ near X (lift p T x) ε}

def variationTopology (n : ℕ) (p T : ℝ) : TopologicalSpace (Geometric n p T) :=
  TopologicalSpace.generateFrom {U | ∃ (X : Geometric n p T) (ε : ℝ),
    0 < ε ∧ U = {Y : Geometric n p T | near X.val Y.val ε}}

theorem main :
    ∀ (n : ℕ) (p T : ℝ), 1 ≤ p → 0 < T →
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : MetricSpace E)
        (_ : IsUniformAddGroup E) (_ : CompleteSpace E) (_ : ContinuousSMul ℝ E)
        (_ : LocallyConvexSpace ℝ E),
        Nonempty (@Homeomorph (Geometric n p T) E (variationTopology n p T) inferInstance) := by sorry

end

end OMA.S_mo_337031_c2
