-- corrects: mo-359456
import Mathlib

/-!
# Does the column filtration spectral sequence approach the homology of the product total complex?

Source: https://mathoverflow.net/questions/359456
Credit: @yhay81

For a double complex `C` that is zero in the fourth quadrant, the source says that the spectral
sequence of the filtration by columns weakly converges to the homology of `Tot^∏ C`. It asks
why it need not approach this homology, and expects that it does for categories of modules.
`main` states that expectation for left modules over an arbitrary ring. The proof
given with this edition refutes it.

The former edition was about one fixed map on integer sequences; it did not define a double complex,
its product total complex, the spectral sequence or weak convergence.

Conventions.
* `C_{p,q}` is `(C.X p).X q`; both differentials lower the degree. Squares commute in Mathlib's double
  complexes, so the total differential is `d^h + (-1)^p d^v`.
* A chain of `Tot^∏ C` of degree `n` is a family `x p q` that vanishes unless `p + q = n`.
* The filtration by columns is increasing: step `k` consists of the chains that vanish in the
  columns `p > k`.
* `E^∞` is the usual quotient of the intersection of the `Z^r` by the union of the `B^r`.
* As in the source, a filtration of the homology is part of what weak convergence asks for. The
  hypothesis (weak convergence, as asserted in the source) is for the filtration induced from
  `Tot^∏ C`; the conclusion allows any filtration, so a refutation excludes all of them.

Not treated: the same expectation for categories of sheaves, other abelian categories, and the
remark of the source that the filtration on the total complex itself seems to be Hausdorff.

Tyler Lawson's comment names the reason for the failure (inverse limits are not exact, so the
filtration on homology can fail to be Hausdorff). The double complex used in the refutation is
the one described in the header of the former edition; it lives in `p ≤ 0`, `q ≥ 1`.
-/

namespace OMA.S_mo_359456_c2

/-- Double complexes of left `R`-modules, with `C_{p,q} = (C.X p).X q`. -/
abbrev DoubleComplex (R : Type) [Ring R] :=
  HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℤ) (ComplexShape.down ℤ)

section
variable {R : Type} [Ring R] (C : DoubleComplex R)

/-- All families of elements `x p q` of `C_{p,q}`. -/
abbrev Fam := ∀ p q : ℤ, (C.X p).X q

/-- The total differential `d^h + (-1)^p d^v`. -/
def totD : Fam C →ₗ[R] Fam C where
  toFun x p q := ((C.d (p + 1) p).f q).hom (x (p + 1) q) +
    (p.negOnePow : ℤ) • ((C.X p).d (q + 1) q).hom (x p (q + 1))
  map_add' x y := by
    funext p q
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r x := by
    funext p q
    simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply]
    rw [smul_comm]

/-- The chains of degree `n` of the product total complex. -/
def tot (n : ℤ) : Submodule R (Fam C) where
  carrier := {x | ∀ p q, p + q ≠ n → x p q = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy p q h => by simp [hx p q h, hy p q h]
  smul_mem' := fun r x hx p q h => by simp [hx p q h]

/-- Families that vanish in the columns `p > k`. -/
def columnsLE (k : ℤ) : Submodule R (Fam C) where
  carrier := {x | ∀ p q, k < p → x p q = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy p q h => by simp [hx p q h, hy p q h]
  smul_mem' := fun r x hx p q h => by simp [hx p q h]

/-- Step `k` of the filtration by columns, in degree `n`. -/
def totFil (n k : ℤ) : Submodule R (Fam C) := tot C n ⊓ columnsLE C k

def cycles (n : ℤ) : Submodule R (Fam C) := tot C n ⊓ LinearMap.ker (totD C)

def boundaries (n : ℤ) : Submodule R (Fam C) := (tot C (n + 1)).map (totD C)

/-- The homology `H_n(Tot^∏ C)`. -/
abbrev H (n : ℤ) := cycles C n ⧸ (boundaries C n).submoduleOf (cycles C n)

/-- The induced filtration on `H_n`: the classes that have a cycle in step `k` as representative. -/
def inducedFil (n k : ℤ) : Submodule R (H C n) :=
  ((totFil C n k).submoduleOf (cycles C n)).map (Submodule.mkQ _)

/-- `A^r_p` in degree `n`: the chains in step `p` whose differential lies in step `p - r`. -/
def approxCycles (n p : ℤ) (r : ℕ) : Submodule R (Fam C) :=
  totFil C n p ⊓ (totFil C (n - 1) (p - r)).comap (totD C)

/-- The preimage in step `p` of `Z^∞_p`, the intersection of the images of all `A^r_p`
in step `p` modulo step `p - 1`. -/
def zInf (n p : ℤ) : Submodule R (Fam C) :=
  ⨅ r : ℕ, (approxCycles C n p r ⊔ totFil C n (p - 1))

/-- The preimage in step `p` of `B^∞_p`, the union of the images of all `d (A^r_{p+r})`
in step `p` modulo step `p - 1`. -/
def bInf (n p : ℤ) : Submodule R (Fam C) :=
  (⨆ r : ℕ, (approxCycles C (n + 1) (p + r) r).map (totD C)) ⊔ totFil C n (p - 1)

/-- The term `E^∞_{p,q}`, where `n = p + q`. -/
abbrev EInf (n p : ℤ) := zInf C n p ⧸ (bInf C n p).submoduleOf (zInf C n p)

/-- The graded piece `F_p / F_{p-1}` of a filtration. -/
abbrev Gr {M : Type} [AddCommGroup M] [Module R M] (F : ℤ → Submodule R M) (p : ℤ) :=
  F p ⧸ (F (p - 1)).submoduleOf (F p)

/-- The spectral sequence weakly converges to `H_*(Tot^∏ C)` with respect to the filtrations `F`. -/
def WeaklyConverges (F : ∀ n : ℤ, ℤ → Submodule R (H C n)) : Prop :=
  (∀ n, Monotone (F n)) ∧ ∀ p q : ℤ, Nonempty (EInf C (p + q) p ≃ₗ[R] Gr (F (p + q)) p)

/-- The spectral sequence approaches `H_*(Tot^∏ C)`: it weakly converges with respect to
filtrations that are exhaustive and Hausdorff. -/
def Approaches : Prop :=
  ∃ F : ∀ n : ℤ, ℤ → Submodule R (H C n), WeaklyConverges C F ∧
    ∀ n, (⋃ k, (F n k : Set (H C n))) = Set.univ ∧ (⋂ k, (F n k : Set (H C n))) = {0}

end

/-- Over every ring, if a double complex of modules is zero in the fourth quadrant and its column
spectral sequence weakly converges to `H_*(Tot^∏ C)`, then it approaches `H_*(Tot^∏ C)`. -/
theorem main : ∀ (R : Type) [Ring R] (C : DoubleComplex R),
    (∀ p q : ℤ, 0 < p → q < 0 → CategoryTheory.Limits.IsZero ((C.X p).X q)) →
    WeaklyConverges C (inducedFil C) → Approaches C := by
  sorry

end OMA.S_mo_359456_c2
