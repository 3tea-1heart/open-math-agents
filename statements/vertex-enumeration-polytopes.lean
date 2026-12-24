import Mathlib

/-!
# Output-polynomial vertex enumeration for bounded polyhedra

Source: https://arxiv.org/abs/2401.16675v2
Reference: TCS500,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Algorithms.lean#L94
Credit: @sbkoth

Open problem: does there exist a deterministic algorithm that, given a rational matrix `A`
(`m × d`) and vector `b ∈ ℚ^m` such that the polyhedron `P = {x ∈ ℚ^d : A x ≤ b}` is
bounded, outputs a duplicate-free list of all vertices (extreme points) of `P` in time
polynomial in the input encoding length plus the number of vertices `|V|`?

Notes on faithfulness:
* Since `P` is defined by rational linear inequalities, every real extreme point satisfies a
  full-rank subsystem `A_I x = b_I` and hence lies in `ℚ^d`. Moreover, a point `v ∈ P` is
  an extreme point of `{x ∈ ℝ^d : A x ≤ b}` if and only if it cannot be written as the
  midpoint of two distinct points of `{x ∈ ℚ^d : A x ≤ b}` (because a nontrivial feasible
  perturbation direction solves the homogeneous rational system `A_i u = 0` over the active
  constraints, which has a nonzero real solution iff it has a nonzero rational solution).
* By Hadamard's inequality, every vertex has bit-length polynomial in the input encoding
  length, so time polynomial in `input_len + |V|` is equivalent to time polynomial in
  `input_len + output_len`.
* Output-polynomial runtime is formalized directly via Mathlib's `Turing.TM2OutputsInTime`
  on a single finite-alphabet `Turing.FinTM2` machine (`∀ k, Finite (tm.Γ k)`).
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_vertex_enumeration_polytopes

/-- The rational polyhedron `P = {x ∈ ℚ^d : A x ≤ b}`. -/
def polyhedron {m d : ℕ} (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) : Set (Fin d → ℚ) :=
  {x | ∀ i : Fin m, (∑ j : Fin d, A i j * x j) ≤ b i}

/-- Boundedness of the polyhedron `P = {x ∈ ℚ^d : A x ≤ b}`. -/
def IsBounded {m d : ℕ} (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) : Prop :=
  ∃ R : ℚ, ∀ x ∈ polyhedron A b, ∀ j : Fin d, |x j| ≤ R

/-- Vertex (extreme point) of `P = {x ∈ ℚ^d : A x ≤ b}`. -/
def IsVertex {m d : ℕ} (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) (v : Fin d → ℚ) : Prop :=
  v ∈ polyhedron A b ∧
  ∀ x y : Fin d → ℚ, x ∈ polyhedron A b → y ∈ polyhedron A b →
    (∀ j : Fin d, v j = (x j + y j) / 2) → x = y

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of an integer (sign bit plus magnitude). -/
def encInt (z : ℤ) : List Bool :=
  (decide (z < 0)) :: encNat z.natAbs

/-- Self-delimiting binary encoding of a reduced rational number `(num, den)`. -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- Self-delimiting encoding of a rational vector `v ∈ ℚ^d`. -/
def encVec {d : ℕ} (v : Fin d → ℚ) : List Bool :=
  (List.ofFn v).flatMap (fun q => true :: encRat q) ++ [false]

/-- Self-delimiting encoding of a linear inequality system `(m, d, A, b)`, charging `m`
and `d` in unary. -/
def encSystem {m d : ℕ} (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) : List Bool :=
  List.replicate m true ++ [false] ++
    List.replicate d true ++ [false] ++
    (List.ofFn (fun i : Fin m =>
      (List.ofFn (fun j : Fin d => encRat (A i j))).flatten ++ encRat (b i))).flatten

/-- Self-delimiting encoding of a list of rational vertices. -/
def encVerts {d : ℕ} (V : List (Fin d → ℚ)) : List Bool :=
  V.flatMap (fun v => true :: encVec v) ++ [false]

/-- Does there exist an output-polynomial deterministic Turing machine that lists all
vertices of every bounded rational polyhedron `P = {x : A x ≤ b}`? (A proof of either this
statement or its negation resolves the problem.) -/
theorem main :
    ∃ (tm : Turing.FinTM2)
      (inEq : tm.Γ tm.k₀ ≃ Bool)
      (outEq : tm.Γ tm.k₁ ≃ Bool)
      (p : Polynomial ℕ),
      (∀ k, Finite (tm.Γ k)) ∧
      ∀ (m d : ℕ) (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ),
        IsBounded A b →
        ∃ V : List (Fin d → ℚ),
          V.Nodup ∧
          (∀ v : Fin d → ℚ, v ∈ V ↔ IsVertex A b v) ∧
          Nonempty (Turing.TM2OutputsInTime tm
            ((encSystem A b).map inEq.invFun)
            (Option.some ((encVerts V).map outEq.invFun))
            (p.eval ((encSystem A b).length + V.length))) := by
  sorry

end OMA.S_vertex_enumeration_polytopes
