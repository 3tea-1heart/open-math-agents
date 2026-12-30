-- corrects: arxiv-2501.07319
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Linear resolutions of homological shift ideals of powers of edge ideals (Conjecture B)

**Correction (second reading).** The previous version stated Conjecture A of the paper, on the
persistence of associated primes. The question is Conjecture B (= Conjecture 4.1): if `I(G)` has a
linear resolution, then `HS_i(I(G)^k)` has a linear resolution for all `i ≥ 0` and all `k ≫ 0`.
What changed: `main`, the new definition `HasLinearResolution`, and the removal of
`associatedToQuotient`. The other definitions are unchanged.

Source: Antonino Ficarra and Ayesha Asloob Qureshi, *Edge ideals and their asymptotic syzygies*,
https://arxiv.org/abs/2501.07319v3, Conjecture B.

Notes.
* `HasKoszulHomology J a i` says that the multigraded Betti number `β_{i,a}(J)` is nonzero, read on
  the upper Koszul complex of `J` in degree `a`. So `HasLinearResolution J` says that for some `d`
  every nonzero `β_{i,a}(J)` has `|a| = i + d`; for `i = 0` this says that `J` is generated in
  degree `d`.
* The zero ideal has no nonzero Betti number, so it counts as having a linear resolution. This is
  needed for the paper's "for all `i ≥ 0`": `HS_i(I^k) = 0` once `i` exceeds the projective
  dimension of `I^k`.
* The bound on `k` may depend on `i`. Since `HS_i(I^k) = 0` for `i ≥ n`, a bound that serves every
  `i` is equivalent.
* The case `i = 0` follows from a theorem of Herzog, Hibi and Zheng. The paper proves `i = 1`
  (Theorem 4.2) and some families of graphs.
-/

namespace OMA.S_arxiv_2501_07319_c2

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ
abbrev Support (n : ℕ) := Finset (Fin n)

noncomputable def edgeIdeal {n : ℕ} (K : Type) [Field K] (G : SimpleGraph (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ u v : Fin n, G.Adj u v ∧ f = MvPolynomial.X u * MvPolynomial.X v}

def KoszulFace {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (S : Support n) : Prop :=
  (∀ j ∈ S, 0 < a j) ∧
    MvPolynomial.monomial (a - ∑ j ∈ S, Finsupp.single j 1) (1 : K) ∈ J

def IsKoszulChain {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ)
    (z : Support n → K) : Prop :=
  ∀ S, z S ≠ 0 → S.card = i ∧ KoszulFace J a S

/-- The Koszul boundary in one multidegree, with the vertex order fixing signs. -/
def boundary {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) : K :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    (-1 : K) ^ (S.filter (fun v => v < j)).card * z (insert j S)

def HasKoszulHomology {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ) : Prop :=
  ∃ z : Support n → K, IsKoszulChain J a i z ∧ (∀ S, boundary z S = 0) ∧
    ¬ ∃ w : Support n → K, IsKoszulChain J a (i + 1) w ∧ (∀ S, boundary w S = z S)

noncomputable def shiftIdeal {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (i : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ a : Exponent n, HasKoszulHomology J a i ∧
    f = MvPolynomial.monomial a (1 : K)}

/-- `J` has a linear resolution: for some `d`, every nonzero multigraded Betti number
`β_{i,a}(J)` sits in total degree `i + d`. -/
def HasLinearResolution {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ d : ℕ, ∀ (i : ℕ) (a : Exponent n), HasKoszulHomology J a i → ∑ j, a j = i + d

/-- Conjecture B on linear resolutions of homological shift ideals of high powers of an edge
ideal with a linear resolution. -/
theorem main :
    ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)),
      HasLinearResolution (edgeIdeal K G) →
      ∀ i : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        HasLinearResolution (shiftIdeal ((edgeIdeal K G) ^ k) i) := by
  sorry

end OMA.S_arxiv_2501_07319_c2
