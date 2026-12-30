-- corrects: mo-284437
import Mathlib

/-!
# Sehgal's fixed point theorem on complete Menger spaces without the condition T(x,x) >= x

Source: https://mathoverflow.net/questions/284437
Credit: @yhay81

The question quotes the theorem of Sehgal and Bharucha-Reid: a contraction on a complete Menger
space has a unique fixed point if the t-norm T satisfies (A1) T(x,x) >= x for all x in [0,1] and
(A2) T is continuous. It asks whether the theorem can be generalized by dropping (A1).

`main` states that generalization: for every nonempty set S, every continuous t-norm T, every
complete Menger space (S, F, T) and every probabilistic contraction G of it, G has exactly one
fixed point. The proof file refutes it.

The former edition asked for a contraction without a fixed point but did not require S to be
nonempty, so the empty set was a counterexample. Here S is nonempty.

Conventions. The source calls F a collection of distribution functions and does not list the
axioms of a Menger space; the usual ones are used: every F p q is nondecreasing and
left-continuous with limits 0 and 1 at minus and plus infinity, F p q 0 = 0, F p q = 1 on the
positive reals exactly when p = q, F p q = F q p, and T (F p q x) (F q r y) <= F p r (x + y) for
x, y >= 0. A sequence u converges to p when F (u n) p eps > 1 - lam eventually, for all
eps, lam > 0. The constant k in Definition 4, whose range the source does not give, lies strictly
between 0 and 1.

The source asks no other question. The counterexample in the proof file (the natural numbers with
the successor map and the product t-norm) is the space described in the header of the former
edition.
-/

namespace OMA.S_mo_284437_c2

open Filter Topology unitInterval

/-- Triangular norm on the unit interval, properties (Delta 1)-(Delta 4). -/
structure IsTNorm (T : I → I → I) : Prop where
  comm : ∀ a b, T a b = T b a
  mono : ∀ a b c d, a ≤ c → b ≤ d → T a b ≤ T c d
  assoc : ∀ a b c, T a (T b c) = T (T a b) c
  one : ∀ a, T a 1 = a

/-- Distribution function: nondecreasing, left-continuous, with limits 0 and 1. -/
structure IsDistFun (f : ℝ → I) : Prop where
  mono : Monotone f
  left_cont : ∀ x, ContinuousWithinAt f (Set.Iio x) x
  atBot : Tendsto f atBot (𝓝 0)
  atTop : Tendsto f atTop (𝓝 1)

/-- Definition 1: `(S, F, T)` is a Menger space. -/
structure IsMenger {S : Type} (F : S → S → ℝ → I) (T : I → I → I) : Prop where
  tnorm : IsTNorm T
  dist : ∀ p q, IsDistFun (F p q)
  zero : ∀ p q, F p q 0 = 0
  eq_iff : ∀ p q, (∀ x, 0 < x → F p q x = 1) ↔ p = q
  symm : ∀ p q, F p q = F q p
  triangle : ∀ p q r x y, 0 ≤ x → 0 ≤ y → T (F p q x) (F q r y) ≤ F p r (x + y)

/-- Definition 2: probabilistic fundamental sequence. -/
def IsFundamental {S : Type} (F : S → S → ℝ → I) (u : ℕ → S) : Prop :=
  ∀ ε > (0 : ℝ), ∀ lam > (0 : ℝ), ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M, (F (u n) (u m) ε : ℝ) > 1 - lam

/-- Convergence of a sequence to a point. -/
def ConvergesTo {S : Type} (F : S → S → ℝ → I) (u : ℕ → S) (p : S) : Prop :=
  ∀ ε > (0 : ℝ), ∀ lam > (0 : ℝ), ∃ M : ℕ, ∀ n ≥ M, (F (u n) p ε : ℝ) > 1 - lam

/-- Definition 3: every fundamental sequence converges to a point of `S`. -/
def IsComplete {S : Type} (F : S → S → ℝ → I) : Prop :=
  ∀ u : ℕ → S, IsFundamental F u → ∃ p, ConvergesTo F u p

/-- Definition 4: probabilistic contraction. -/
def IsContraction {S : Type} (F : S → S → ℝ → I) (G : S → S) : Prop :=
  ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ p q x, 0 < x → F p q x ≤ F (G p) (G q) (k * x)

theorem main : ∀ (S : Type) (_ : Nonempty S) (T : I → I → I) (F : S → S → ℝ → I) (G : S → S),
    Continuous (fun z : I × I => T z.1 z.2) → IsMenger F T → IsComplete F → IsContraction F G →
    ∃! p, G p = p := by
  sorry

end OMA.S_mo_284437_c2
