-- corrects: mo-184890
import Mathlib

/-!
# An orthonormal basis of the Sobolev space `W_2^m` on the unit interval

Source: https://mathoverflow.net/questions/184890
Credit: @yhay81

The source considers, for functions `f : [0,1] → ℝ`, the space `W_2^m` of those `f` for which
`f, f', ..., f^(m-1)` are absolutely continuous and `f^(m)` is in `L^2`, with the norm (its example)
`‖f‖^2 = ∑_{q<m} (∫ f^(q))^2 + ∫ (f^(m))^2`, and asks in question 1: is there an orthonormal basis
or a Parseval frame for `W_2^m`?

The statement below answers yes for this norm and every `m ≥ 1`, with an explicit orthonormal basis:
the functions `B_k / k!` for `0 ≤ k ≤ m`, where `B_k` is the `k`-th Bernoulli polynomial, together
with `√2 (2πn)^(-m) cos (2πnx)` and `√2 (2πn)^(-m) sin (2πnx)` for `n ≥ 1`. It says that these
functions lie in the space, that they are orthonormal, that every `f` in the space is the sum of its
expansion in the norm of the space, and that Parseval's identity holds; so the family is also a
Parseval frame.

The former edition stated that every real Hilbert space has a Hilbert basis and did not mention
Sobolev spaces or the norm of the source.

Conventions. Elements of the space are represented by functions `ℝ → ℝ`, of which only the values
on `[0,1]` are used: derivatives are taken within `[0,1]` (one-sided at the end points) and
integrals are over `[0,1]`. The inner product is the one that belongs to the norm above.
The case `m = 0`, where the space is just `L^2`, is left out.

Not treated: norms other than the example written out in the source; question 2, which asks what an
extension of `W_2^m` to `ℝ^n`-valued functions is; and the use the asker names in a comment, writing
the reproducing kernel through such a basis.

Joonas Ilmavirta noted in a comment that without periodicity the Fourier functions still give a
large orthogonal set, which one might be able to extend to a basis. Michael Renardy's
answer describes a different basis, the eigenfunctions of `d^(2m)/dx^(2m)` with natural boundary
conditions.
-/

namespace OMA.S_mo_184890_c2

open MeasureTheory Set Filter Topology

/-- The `q`-th derivative of `f` on the interval `[0,1]` (one-sided at the end points). -/
noncomputable def D (q : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin q f (Icc 0 1)

/-- `f` belongs to `W_2^m`: the derivatives of order less than `m` exist on all of `[0,1]` and are
absolutely continuous there, and the `m`-th derivative is square integrable on `[0,1]`. -/
def InSobolev (m : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ q, q + 1 < m → DifferentiableOn ℝ (D q f) (Icc 0 1)) ∧
  (∀ q, q < m → AbsolutelyContinuousOnInterval (D q f) 0 1) ∧
  MemLp (D m f) 2 (volume.restrict (Icc 0 1))

/-- The inner product `∑_{q<m} (∫ f^(q)) (∫ g^(q)) + ∫ f^(m) g^(m)` on `W_2^m`. -/
noncomputable def ip (m : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ∑ q ∈ Finset.range m, (∫ x in (0 : ℝ)..1, D q f x) * (∫ x in (0 : ℝ)..1, D q g x) +
    ∫ x in (0 : ℝ)..1, D m f x * D m g x

/-- The squared norm `∑_{q<m} (∫ f^(q))^2 + ∫ (f^(m))^2` of the source. -/
noncomputable def normSq (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ q ∈ Finset.range m, (∫ x in (0 : ℝ)..1, D q f x) ^ 2 + ∫ x in (0 : ℝ)..1, (D m f x) ^ 2

/-- The basis: `B_k / k!` for `k ≤ m`, then the scaled cosines and sines of frequency `n + 1`. -/
noncomputable def basis (m : ℕ) : Fin (m + 1) ⊕ (ℕ ⊕ ℕ) → ℝ → ℝ
  | .inl k => fun x => ((Polynomial.bernoulli k).map (algebraMap ℚ ℝ)).eval x / (k : ℕ).factorial
  | .inr (.inl n) => fun x =>
      √2 / (2 * Real.pi * (n + 1)) ^ m * Real.cos (2 * Real.pi * (n + 1) * x)
  | .inr (.inr n) => fun x =>
      √2 / (2 * Real.pi * (n + 1)) ^ m * Real.sin (2 * Real.pi * (n + 1) * x)

/-- For every `m ≥ 1` the family `basis m` is an orthonormal basis of `W_2^m`. -/
theorem main : ∀ m : ℕ, 1 ≤ m →
    (∀ i, InSobolev m (basis m i)) ∧
    (∀ i j, ip m (basis m i) (basis m j) = if i = j then 1 else 0) ∧
    ∀ f : ℝ → ℝ, InSobolev m f →
      Tendsto (fun s : Finset (Fin (m + 1) ⊕ (ℕ ⊕ ℕ)) =>
        normSq m (fun x => f x - ∑ i ∈ s, ip m f (basis m i) * basis m i x)) atTop (𝓝 0) ∧
      HasSum (fun i => ip m f (basis m i) ^ 2) (normSq m f) := by
  sorry

end OMA.S_mo_184890_c2
