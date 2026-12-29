-- corrects: mo-286306
import Mathlib

/-!
# The explicit formula for the higher Bockstein

Source: https://mathoverflow.net/questions/286306
Credit: @yhay81

Question: the Bockstein on mod p homology is given by `β[c ⊗ 1] = [(1/p) ∂c ⊗ 1]`. Is the higher
Bockstein `β_r : H_n(X; ℤ/p^r) → H_{n-1}(X; ℤ/p^r)` given by `β_r[c ⊗ 1] = [(1/p^r) ∂c ⊗ 1]`?

The former edition proved that `(1/p^r) ∂c` is a cycle and how it depends on the lift `c`, but
contained neither homology groups nor a Bockstein map. This edition states the formula itself.

Conventions. `X` is a topological space, `chains X` is its integral singular chain complex, and
`H_n(X; ℤ/m)` is the homology of `chains X ⊗ ℤ/m`. As settled in the comments under the question
(yoyostein, citing McCleary, and Mark Grant), `β_r` is the connecting homomorphism of the
coefficient sequence `0 → ℤ/p^r → ℤ/p^(2r) → ℤ/p^r → 0`, whose first map is multiplication by `p^r`
and whose second map is reduction. The degree `n` of the source is written `n + 1` here; in degree 0
the target of `β_r` is zero.

`main` says: the sequence of chain complexes is exact; every class `h` in `H_{n+1}(X; ℤ/p^r)` is
`[c ⊗ 1]` for an integral chain `c`; and for every such `c` there is exactly one integral chain `b`
with `p^r b = ∂c`, that is `b = (1/p^r) ∂c`, and `β_r h = [b ⊗ 1]`.

The formula is the asker's guess; in a comment the asker reports deriving it from the connecting
homomorphism, which is also the argument used for the proof.
-/

namespace OMA.S_mo_286306_c2

open CategoryTheory MonoidalCategory TensorProduct

/-- The integral singular chain complex of `X`. -/
noncomputable def chains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X

/-- The singular chain complex `chains X ⊗ ℤ/m` with coefficients in `ℤ/m`. -/
noncomputable def chainsMod (X : TopCat.{0}) (m : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((tensorRight (ModuleCat.of ℤ (ZMod m))).mapHomologicalComplex _).obj (chains X)

/-- The chain map `chains X ⊗ ℤ/m → chains X ⊗ ℤ/k` induced by a map of coefficients. -/
noncomputable def coeffMap (X : TopCat.{0}) {m k : ℕ} (f : ZMod m →+ ZMod k) :
    chainsMod X m ⟶ chainsMod X k :=
  (NatTrans.mapHomologicalComplex
    ((tensoringRight (ModuleCat.{0} ℤ)).map (ModuleCat.ofHom f.toIntLinearMap)) _).app (chains X)

/-- Multiplication by `q`, as a map `ℤ/q → ℤ/q²`, `x mod q ↦ q x mod q²`. -/
def mulMap (q : ℕ) : ZMod q →+ ZMod (q ^ 2) :=
  ZMod.lift q ⟨(AddMonoidHom.mulLeft (q : ZMod (q ^ 2))).comp (Int.castAddHom (ZMod (q ^ 2))), by
    have h : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := ZMod.natCast_self _
    simpa [pow_two] using h⟩

/-- Reduction `ℤ/q² → ℤ/q`. -/
def redMap (q : ℕ) : ZMod (q ^ 2) →+ ZMod q :=
  (ZMod.castHom (dvd_pow_self q two_ne_zero) (ZMod q)).toAddMonoidHom

/-- The sequence `chains X ⊗ ℤ/q → chains X ⊗ ℤ/q² → chains X ⊗ ℤ/q`. For `q = p ^ r` this is the
coefficient sequence `ℤ/p^r → ℤ/p^(2r) → ℤ/p^r` that defines the higher Bockstein `β_r`. -/
noncomputable def bocksteinSeq (X : TopCat.{0}) (q : ℕ) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) where
  X₁ := chainsMod X q
  X₂ := chainsMod X (q ^ 2)
  X₃ := chainsMod X q
  f := coeffMap X (mulMap q)
  g := coeffMap X (redMap q)
  zero := by
    have h : (redMap q).toIntLinearMap ∘ₗ (mulMap q).toIntLinearMap = 0 := by
      ext x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      have h1 : mulMap q (k : ZMod q) = (((q : ℤ) * k : ℤ) : ZMod (q ^ 2)) := by simp [mulMap]
      change redMap q (mulMap q (k : ZMod q)) = 0
      rw [h1]
      change ZMod.castHom (dvd_pow_self q two_ne_zero) (ZMod q) _ = 0
      rw [map_intCast]
      simp
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    change (LinearMap.lTensor ((chains X).X n) (redMap q).toIntLinearMap) ∘ₗ
      (LinearMap.lTensor ((chains X).X n) (mulMap q).toIntLinearMap) = 0
    rw [← LinearMap.lTensor_comp, h, LinearMap.lTensor_zero]

/-- The chain `c ⊗ 1` in `chains X ⊗ ℤ/m`. -/
noncomputable def tensorOne {X : TopCat.{0}} (m : ℕ) {n : ℕ} (c : (chains X).X n) :
    (chainsMod X m).X n :=
  c ⊗ₜ[ℤ] (1 : ZMod m)

/-- `x` is a cycle of `K` and `h` is its homology class `[x]`. -/
def IsClassOf {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n : ℕ} (h : K.homology n) (x : K.X n) :
    Prop :=
  ∃ z : K.cycles n, K.iCycles n z = x ∧ K.homologyπ n z = h

theorem main : ∀ (X : TopCat.{0}) (p r : ℕ), p.Prime → 1 ≤ r →
    ∃ hS : (bocksteinSeq X (p ^ r)).ShortExact,
      ∀ (n : ℕ) (h : (chainsMod X (p ^ r)).homology (n + 1)),
        (∃ c : (chains X).X (n + 1), IsClassOf h (tensorOne (p ^ r) c)) ∧
        ∀ c : (chains X).X (n + 1), IsClassOf h (tensorOne (p ^ r) c) →
          ∃ b : (chains X).X n,
            (p : ℤ) ^ r • b = (chains X).d (n + 1) n c ∧
            (∀ b' : (chains X).X n, (p : ℤ) ^ r • b' = (chains X).d (n + 1) n c → b' = b) ∧
            IsClassOf (K := chainsMod X (p ^ r)) (hS.δ (n + 1) n (by simp) h)
              (tensorOne (p ^ r) b) := by
  sorry

end OMA.S_mo_286306_c2
