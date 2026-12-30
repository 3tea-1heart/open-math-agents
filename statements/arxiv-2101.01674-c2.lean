-- corrects: arxiv-2101.01674
import Mathlib

/-!
# Modularity of premodular categories from Seifert fibered spaces and torus bundles

Source: https://arxiv.org/abs/2101.01674 (Shawn X. Cui, Yang Qiu, Zhenghan Wang, From Three
Dimensional Manifolds to Modular Tensor Categories, v4).

Question (abstract): the authors conjecture that a premodular category resulting from their
construction is modular if and only if the three-manifold is a `ℤ₂`-homology sphere. The
construction covers Seifert fibered spaces `{0; (o,0); (p₁,q₁), (p₂,q₂), (p₃,q₃)}` (Theorem 3.4)
and the torus bundles over the circle with monodromy `(a b; c d) ∈ SL(2, ℤ)`,
`N = a + d + 2 > 4` odd and `gcd(c, N) = 1` (Theorem 4.3). Both families are treated in full.

The former edition stated only Lemma 3.5 of the paper, an exponential sum.

Statement.
* Seifert spaces, all `p_k ≥ 2`: the equivalence holds unless two of the `p_k` are `2` and the third
  is odd or `2`. For those exceptional triples it fails: the category is modular, but the manifold is
  not a `ℤ₂`-homology sphere. The paper asserts the equivalence as Proposition 3.6 without
  excluding them. Example: `p = (2,2,5)`, `q = (1,1,1)`.
* Torus bundles: the equivalence holds. As the paper says after Theorem 4.3, neither side is true.

Conventions.
* Modular means that the S-matrix is nondegenerate. The categories are not constructed here; they
  enter through the S-matrices that the paper gives for them: products of S-matrices of `TLJ(A_k)`
  over triples of labels of equal parity (Section 3.3), and equations (72), (73).
* A closed orientable `M` is a `ℤ₂`-homology sphere iff `H₁(M; ℤ₂) = 0`, that is, iff every
  homomorphism `π₁(M) → ℤ/2` is trivial. The groups `π₁(M)` are given by the presentations
  in Section 3.1 and equation (52).
* `p_k ≥ 2`, so that the three fibers are singular and `TLJ(A_k)` is defined.

Not treated: the second conjecture of the abstract (condensation of bosons leads to modular or
super-modular categories), and the conjecture, quoted there from earlier work, that every modular
tensor category comes from a three-manifold and a semi-simple Lie group.

Proof: as in the paper's proof of Proposition 3.6, nondegeneracy is shown by computing the square of
the S-matrix; in the degenerate cases two rows of the S-matrix are equal.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2101_01674_c2

open Complex
open scoped commutatorElement

/-- `Hom(G, ℤ/2)` is trivial; for `G = π₁(M)` this says `H₁(M; ℤ₂) = 0`. -/
def IsZ2Trivial (G : Type) [Group G] : Prop := ∀ f : G →* Multiplicative (ZMod 2), f = 1

/-- Relators of `π₁` of the Seifert space, in the generators `x_k` (`some k`) and `h` (`none`):
`x_k ^ p_k * h ^ q_k`, `[x_k, h]` and `x₁ x₂ x₃`. -/
def seifertRels (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) : Set (FreeGroup (Option (Fin 3))) :=
  {w | (∃ k : Fin 3, w = FreeGroup.of (some k) ^ p k * FreeGroup.of none ^ q k) ∨
    (∃ k : Fin 3, w = ⁅(FreeGroup.of (some k) : FreeGroup (Option (Fin 3))), FreeGroup.of none⁆) ∨
    w = FreeGroup.of (some 0) * FreeGroup.of (some 1) * FreeGroup.of (some 2)}

/-- The quantum integer `[n]_A = (A^(2n) - A^(-2n)) / (A^2 - A^(-2))`. -/
noncomputable def qint (A : ℂ) (n : ℤ) : ℂ :=
  (A ^ (2 * n) - A ^ (-2 * n)) / (A ^ (2 : ℤ) - A ^ (-2 : ℤ))

/-- The S-matrix entry `(-1)^(i+j) [(i+1)(j+1)]_A` of `TLJ(A)`. -/
noncomputable def tljS (A : ℂ) (i j : ℕ) : ℂ := (-1) ^ (i + j) * qint A ((i + 1) * (j + 1))

/-- The integer `c_k` of Section 3.3, where `p s - q r = 1`. -/
def cval (p : ℕ) (q s r : ℤ) : ℤ :=
  if Odd q then p * q * s - r else p * q * s - r * ((p : ℤ) - 1) ^ 2

/-- The Kauffman variable `A_k = -exp(2πi c_k / (4 p_k))` of Section 3.3. -/
noncomputable def kauffman (p : ℕ) (c : ℤ) : ℂ := -exp (2 * Real.pi * I * c / (4 * p))

/-- Labels: triples `j_k ∈ {0, …, p_k - 2}`, all even or all odd. -/
abbrev Label (p : Fin 3 → ℕ) :=
  {j : (k : Fin 3) → Fin (p k - 1) // ∀ k l, (j k : ℕ) % 2 = (j l : ℕ) % 2}

/-- The S-matrix of the premodular category of Theorem 3.4. -/
noncomputable def seifertS (p : Fin 3 → ℕ) (q s r : Fin 3 → ℤ) : Matrix (Label p) (Label p) ℂ :=
  Matrix.of fun i j =>
    ∏ k, tljS (kauffman (p k) (cval (p k) (q k) (s k) (r k))) (i.1 k : ℕ) (j.1 k : ℕ)

/-- Two of the `p_k` are `2` and the third is odd or `2`. -/
def Exceptional (p : Fin 3 → ℕ) : Prop :=
  ∃ k l m : Fin 3, k ≠ l ∧ k ≠ m ∧ l ≠ m ∧ p k = 2 ∧ p l = 2 ∧ (Odd (p m) ∨ p m = 2)

/-- Relators of `π₁` of the torus bundle, equation (52), in the generators `x`, `y`, `h`:
`[x, y] = 1`, `h⁻¹ x h = x^a y^c`, `h⁻¹ y h = x^b y^d`. -/
def torusRels (a b c d : ℤ) : Set (FreeGroup (Fin 3)) :=
  let x := FreeGroup.of (0 : Fin 3)
  let y := FreeGroup.of (1 : Fin 3)
  let h := FreeGroup.of (2 : Fin 3)
  {⁅x, y⁆, h⁻¹ * x * h * (x ^ a * y ^ c)⁻¹, h⁻¹ * y * h * (x ^ b * y ^ d)⁻¹}

/-- The S-matrix (72), (73) of `C(so_N, q, 2N)_ad`, where `q = exp(mπi/(2N))`:
`inl` are the labels `1, Z`, and `inr k` is the label `Y_{k+1}`, `1 ≤ k + 1 ≤ (N - 1) / 2`. -/
noncomputable def torusS (N m : ℤ) :
    Matrix (Fin 2 ⊕ Fin ((N.toNat - 1) / 2)) (Fin 2 ⊕ Fin ((N.toNat - 1) / 2)) ℂ :=
  Matrix.of fun i j => match i, j with
    | .inl _, .inl _ => 1
    | .inl _, .inr _ => 2
    | .inr _, .inl _ => 2
    | .inr k, .inr l =>
      4 * Complex.cos (2 * m * ((k : ℕ) + 1) * ((l : ℕ) + 1) * Real.pi / N)

/-- The conjecture for both families, with the exact exceptions among the Seifert spaces. In the
torus family `c'` is an inverse of `c` modulo `N = a + d + 2`, and `m = -2c' - N`. -/
theorem main :
    (∀ (p : Fin 3 → ℕ) (q s r : Fin 3 → ℤ),
      (∀ k, 2 ≤ p k) → (∀ k, p k * s k - q k * r k = 1) →
      (¬ Exceptional p →
        (IsUnit (seifertS p q s r).det ↔ IsZ2Trivial (PresentedGroup (seifertRels p q)))) ∧
      (Exceptional p →
        IsUnit (seifertS p q s r).det ∧ ¬ IsZ2Trivial (PresentedGroup (seifertRels p q)))) ∧
    (∀ a b c d c' : ℤ, a * d - b * c = 1 → 4 < a + d + 2 → Odd (a + d + 2) →
      IsCoprime c (a + d + 2) → c * c' ≡ 1 [ZMOD (a + d + 2)] →
      (IsUnit (torusS (a + d + 2) (-2 * c' - (a + d + 2))).det ↔
        IsZ2Trivial (PresentedGroup (torusRels a b c d)))) := by
  sorry

end OMA.S_arxiv_2101_01674_c2
