import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4
import Mathlib

-- Credit: @wcwishson
-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/278389
-- Original formalization by @wcwishson, commit bc70b5813ec9413758b18fff487c3d64eb29ba45.
-- Apache License 2.0. 本版改写了归约与证明接口，将二次曲面的公共引理移至 R4。
/-!
# Joint splitting

The even Clifford algebra supplies a five-dimensional remainder after
two hyperbolic planes have been removed over a suitable extension.
Using a subform theorem and the classification of small Pfister forms,
we split three planes while preserving a nonsplit auxiliary form.
The auxiliary form controls the ten-form by its signed determinant or
by its expression as a sum of binary norm forms. This gives Witt index
between one and three over a field where the nine-form has index at least three.

The octonion calculations adapt @deepqntm's work and the polynomial
arguments use @anywheredoor's specialization calculations.

Parts of this file adapt the following Open Math Agents contributions
under the Apache License, Version 2.0.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R2.H4.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94cd3f93b34bd87c04cd329b10fec45bf26c4815/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R3.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R2.H3.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R2.H3.R1.lean (via LTS Wiki)
-- Source: https://lefttosolve.com/p/KaplanskyUInvariant.u_invariant_values.variants.nine/agent.txt
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/KaplanskyUInvariant.u_invariant_values.variants.kaplansky_conjecture.lean#L2693-L3203


section

private theorem cons_indep {K T : Type*} [Field K] [Field T] [Algebra K T]
    [Algebra (RatFunc K) T] [IsScalarTower K (RatFunc K) T] {n : ℕ} (t : Fin n → T)
    (ht : AlgebraicIndependent (RatFunc K) t) :
    AlgebraicIndependent K (Fin.cons (algebraMap (RatFunc K) T RatFunc.X) t) := by
  let head : Unit → RatFunc K := fun _ ↦ RatFunc.X
  have hx : AlgebraicIndependent K head := algebraicIndependent_unique_type_iff.mpr
    RatFunc.transcendental_X
  have hs := hx.sumElim_comp ht
  let g : Fin (n+1) → Fin n ⊕ Unit := Fin.cons (Sum.inr ()) Sum.inl
  have hg : Function.Injective g := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [g]
  convert hs.comp g hg using 1
  funext i
  cases i using Fin.cases <;> rfl

section

namespace KaplanskyTrans

open Polynomial
open scoped TensorProduct

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

/-- The coefficientwise embedding of an algebra polynomial ring into its
scalar extension by the rational function field. -/
noncomputable def polynomialImage : A[X] →ₐ[K] RatFunc K ⊗[K] A :=
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  f.comp e.toAlgHom

theorem polynomialImage_injective : Function.Injective (polynomialImage K A) := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) s.toLinearMap (RatFunc.algebraMap_injective K)
  exact hf.comp e.injective

theorem polynomialImage_C (a : A) : polynomialImage K A (C a) = (1 : RatFunc K) ⊗ₜ[K] a := by
  simp [polynomialImage,Algebra.TensorProduct.includeLeft_apply]

theorem polynomialImage_map (p : K[X]) : polynomialImage K A (p.map (algebraMap K A)) =
    (algebraMap K[X] (RatFunc K) p) ⊗ₜ[K] (1:A) := by
  have h : polyEquivTensor K A (p.map (algebraMap K A)) = (1:A) ⊗ₜ[K] p := by
    apply (polyEquivTensor K A).symm.injective
    rw [AlgEquiv.symm_apply_apply,polyEquivTensor_symm_apply_tmul_eq_smul,one_smul]
  simp [polynomialImage, h]

/-- A finite list of rational scalar extensions admits one nonzero scalar polynomial
whose product with every member belongs to the polynomial algebra. -/
theorem polynomialImage_clear (xs : List (RatFunc K ⊗[K] A)) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q =
      algebraMap (RatFunc K) _ (algebraMap K[X] (RatFunc K) p) * x := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let j := polynomialImage K A
  have mult (p : K[X]) (u : A[X]) :
      j (p.map (algebraMap K A)*u) = s p • j u := by
    rw [map_mul, Algebra.smul_def]
    exact congrArg (· * j u) (polynomialImage_map K A p)
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : A[X]), p ≠ 0 ∧ j b = s p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1,0,one_ne_zero,by simp⟩
    | tmul r d =>
      refine ⟨r.denom,r.num.map (algebraMap K A) * C d,r.denom_ne_zero,?_⟩
      have den : s r.denom * r = s r.num := by
        have nz : s r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [mult, show j (C d) = _ from polynomialImage_C K A d, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,den]
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q.map (algebraMap K A)*u + p.map (algebraMap K A)*v,mul_ne_zero hp hq,?_⟩
      rw [map_add,mult,mult,hu,hv,smul_smul,smul_smul,mul_comm (s q),map_mul,smul_add]
  suffices ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], j q = s p • x by
    obtain ⟨p,hp,h⟩ := this
    refine ⟨p,hp,?_⟩
    intro x hx
    obtain ⟨q,hq⟩ := h x hx
    refine ⟨q,?_⟩
    rw [show polynomialImage K A q = s p • x from hq,Algebra.smul_def]
    rfl
  induction xs with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,u,hp,hu⟩ := clear x
    obtain ⟨q,hq,htail⟩ := ih
    refine ⟨p*q, mul_ne_zero hp hq,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨q.map (algebraMap K A)*u,by rw [mult,hu,smul_smul,mul_comm (s q),map_mul]⟩
    · obtain ⟨v,hv⟩ := htail y hy
      exact ⟨p.map (algebraMap K A)*v,by rw [mult,hv,smul_smul,map_mul]⟩

/-- The same common denominator as a central nonzero element of the tensor algebra. -/
theorem polynomialImage_clear_central [Nontrivial A] (xs : List (RatFunc K ⊗[K] A)) :
    ∃ z : RatFunc K ⊗[K] A, z ≠ 0 ∧ (∀ x, Commute z x) ∧
      (∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q = z*x) ∧
      ∃ p : K[X], polynomialImage K A (p.map (algebraMap K A)) = z := by
  obtain ⟨p,hp,h⟩ := polynomialImage_clear K A xs
  let z := algebraMap (RatFunc K) (RatFunc K ⊗[K] A) (algebraMap K[X] (RatFunc K) p)
  have eq : polynomialImage K A (p.map (algebraMap K A)) = z := polynomialImage_map K A p
  have nz : z ≠ 0 := by
    intro hz
    have zeroP := polynomialImage_injective K A (eq.trans (hz.trans (map_zero _).symm))
    apply hp
    exact Polynomial.map_injective (algebraMap K A) (algebraMap K A).injective
      (zeroP.trans (Polynomial.map_zero _).symm)
  exact ⟨z,nz,Algebra.commutes _,h,p,eq⟩

end KaplanskyTrans
end

section

namespace KaplanskyTrans

open Polynomial
open scoped TensorProduct

/-- Purely transcendental extension preserves the absence of zero divisors,
including for noncommutative coefficient algebras. -/
theorem ratFunc_noZeroDivisors (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [NoZeroDivisors A] : NoZeroDivisors (RatFunc K ⊗[K] A) := by
  classical
  let j : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f : K[X] ⊗[K] A →ₐ[K] RatFunc K ⊗[K] A := Algebra.TensorProduct.map j (AlgHom.id K A)
  have hf : Function.Injective f := by
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap
      (RatFunc.algebraMap_injective K)
  let eqv := (Algebra.TensorProduct.comm K K[X] A).trans (polyEquivTensor K A).symm
  let _ : NoZeroDivisors (K[X] ⊗[K] A) :=
    Function.Injective.noZeroDivisors eqv eqv.injective (map_zero _) (map_mul _)
  have scal (p : K[X]) (a : K[X] ⊗[K] A) : f (p • a) = j p • f a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul q d =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, f, Algebra.TensorProduct.map_tmul,
        map_mul, AlgHom.id_apply]
    | add _ _ ih ih' => rw [smul_add, map_add, ih, ih', map_add, smul_add]
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : K[X] ⊗[K] A),
      p ≠ 0 ∧ f b = j p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num ⊗ₜ[K] d, r.denom_ne_zero, ?_⟩
      have den : j r.denom * r = j r.num := by
        have nz : j r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [TensorProduct.smul_tmul', smul_eq_mul, den]
      rfl
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q • u + p • v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, scal, scal, hu,hv, smul_smul, smul_smul, mul_comm (j q), map_mul, smul_add]
  constructor
  intro x y xy
  obtain ⟨p,u,hp,hu⟩ := clear x
  obtain ⟨q,v,hq,hv⟩ := clear y
  have uv : u*v=0 := hf (by
    rw [map_mul,hu,hv,map_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,xy,smul_zero,smul_zero])
  rcases eq_zero_or_eq_zero_of_mul_eq_zero uv with h | h
  · exact Or.inl ((smul_eq_zero.mp (hu.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hp))
  · exact Or.inr ((smul_eq_zero.mp (hv.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hq))

end KaplanskyTrans
end

section

open Polynomial

namespace KaplanskyTower

/-- A nonzero additive subgroup of the polynomial ring over a division ring, closed under
right multiplication, is generated on the right by a monic polynomial. -/
theorem polynomial_right_principal {D : Type*} [DivisionRing D] (I : AddSubgroup D[X])
    (nonzero : ∃ p ∈ I, p ≠ 0) (right : ∀ p ∈ I, ∀ q : D[X], p*q ∈ I) :
    ∃ u ∈ I, u.Monic ∧ ∀ p ∈ I, ∃ q, p = u*q := by
  classical
  let property (n : ℕ) := ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n
  have inhabited : ∃ n, property n := by
    obtain ⟨p,hp,notzero⟩ := nonzero
    exact ⟨p.natDegree,p,hp,notzero,rfl⟩
  obtain ⟨p,hp,np,degr⟩ := Nat.find_spec inhabited
  let u := p * C p.leadingCoeff⁻¹
  have mon : u.Monic := monic_mul_leadingCoeff_inv np
  have inI : u ∈ I := right p hp _
  have du : u.natDegree = Nat.find inhabited := by
    dsimp [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr np)),degr]
  refine ⟨u,inI,mon,?_⟩
  intro v hv
  have sum := modByMonic_add_div v u
  have inside : v %ₘ u ∈ I := by
    have h := I.sub_mem hv (right u inI (v /ₘ u))
    rw [eq_sub_of_add_eq sum]
    exact h
  have zero : v %ₘ u = 0 := by
    by_contra ne
    have low := natDegree_lt_natDegree ne (degree_modByMonic_lt v mon)
    have high : Nat.find inhabited ≤ (v %ₘ u).natDegree :=
      Nat.find_min' inhabited ⟨v %ₘ u,inside,ne,rfl⟩
    omega
  exact ⟨v /ₘ u,by simpa [zero] using sum.symm⟩

/-- A fractional right polynomial ideal over a division ring is principal whenever it admits
a common left denominator. No centrality assumption on that denominator is needed. -/
theorem principal_fractional_lattice {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x) :
    ∃ u ∈ L, u ≠ 0 ∧ ∀ x ∈ L, ∃ p : D[X], x = u*j p := by
  classical
  obtain ⟨c,hc,denom⟩ := clear
  let I : AddSubgroup D[X] :=
    { carrier := {p | c⁻¹ * j p ∈ L}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change c⁻¹ * j (x+y) ∈ L
        simpa only [map_add,mul_add] using L.add_mem hx hy
      neg_mem' := by
        intro x hx
        change c⁻¹ * j (-x) ∈ L
        simpa only [map_neg,mul_neg] using L.neg_mem hx }
  have stable (p : D[X]) (hp : p ∈ I) (q : D[X]) : p*q ∈ I := by
    change c⁻¹ * j (p*q) ∈ L
    rw [map_mul,← mul_assoc]
    exact right _ hp _
  have inhabited : ∃ p ∈ I,p ≠ 0 := by
    obtain ⟨x,hx,xne⟩ := nonzero
    obtain ⟨a,ha⟩ := denom _ hx
    refine ⟨a,?_,?_⟩
    · change c⁻¹*j a ∈ L
      rwa [ha,inv_mul_cancel_left₀ hc]
    · intro az
      rw [az,map_zero] at ha
      exact (mul_ne_zero hc xne) ha.symm
  obtain ⟨p,hp,mon,gen⟩ := polynomial_right_principal I inhabited stable
  have nonzeroP : j p ≠ 0 := fun h => mon.ne_zero (inj ((map_zero j).symm ▸ h))
  refine ⟨c⁻¹*j p,hp,mul_ne_zero (inv_ne_zero hc) nonzeroP,?_⟩
  intro x hx
  obtain ⟨v,hv⟩ := denom x hx
  have eq : c⁻¹*j v = x := by rw [hv,inv_mul_cancel_left₀ hc]
  have mem : v ∈ I := by change c⁻¹*j v ∈ L; rwa [eq]
  obtain ⟨q,hq⟩ := gen v mem
  exact ⟨q, by rw [← eq,hq,map_mul,mul_assoc]⟩

/-- A family preserving the same fractional lattice can be conjugated simultaneously
into the polynomial ring. -/
theorem simultaneous_polynomial {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x)
    (Y : Set E) (stable : ∀ y ∈ Y, ∀ x ∈ L, y*x ∈ L) :
    ∃ u : E, u ≠ 0 ∧ ∀ y ∈ Y, ∃ p : D[X], j p = u⁻¹*y*u := by
  obtain ⟨u,hu,une,gen⟩ := principal_fractional_lattice j inj L nonzero right clear
  refine ⟨u,une,?_⟩
  intro y hy
  obtain ⟨p,eq⟩ := gen (y*u) (stable y hy u hu)
  exact ⟨p,by rw [mul_assoc,eq,inv_mul_cancel_left₀ une]⟩

end KaplanskyTower

namespace KaplanskyStraight

/-- Ordered products of an anticommuting family are stable, up to central
coefficients, under left multiplication by every family member. -/
theorem stable_words {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ words : List E, 1∈words ∧ ∀ y∈ys, ∀ u∈words,
      ∃ v∈words,∃ c:R,y*u=v*algebraMap R E c := by
  induction ys with
  | nil => exact ⟨[1],by simp,by simp⟩
  | cons a ys ih =>
    obtain ⟨comm,rest⟩ := List.pairwise_cons.mp anti
    obtain ⟨tail,one,stable⟩ := ih rest (fun _ h => square _ (List.mem_cons_of_mem _ h))
    let all := tail ++ tail.map (fun v => a*v)
    have old {v:E} (h:v∈tail) : v∈all := List.mem_append_left _ h
    have new {v:E} (h:v∈tail) : a*v∈all := List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩)
    refine ⟨all,old one,?_⟩
    intro y hy u hu
    have hu' := List.mem_append.mp hu
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases hu' with h | h
      · exact ⟨y*u,new h,1,by simp⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨c,hc⟩ := square y (List.mem_cons_self)
        exact ⟨v,old hv,c,by rw [←mul_assoc,hc,Algebra.commutes]⟩
    · rcases hu' with h | h
      · obtain ⟨v,hv,c,hc⟩ := stable y hy u h
        exact ⟨v,old hv,c,hc⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨w,hw,c,hc⟩ := stable y hy v hv
        exact ⟨a*w,new hw,-c,by rw [←mul_assoc,comm y hy,neg_mul,mul_assoc,hc,←mul_assoc,map_neg,mul_neg]⟩

end KaplanskyStraight

namespace KaplanskyStraight

open Polynomial

/-- The right polynomial span of the finite Clifford monomials is a
nonzero stable lattice with a common denominator. -/
theorem stable_lattice {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : Polynomial D →+* E) (as_poly : ∀ r:R, ∃p, j p = algebraMap R E r)
    (clear : ∀ w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ L : AddSubgroup E, (1:E)∈L ∧
      (∀ x∈L,∀p : Polynomial D,x*j p∈L) ∧
      (∃c:E,c≠0 ∧ ∀x∈L,∃p,j p=c*x) ∧
      ∀y∈ys,∀x∈L,y*x∈L := by
  classical
  obtain ⟨words,one,stable⟩ := stable_words ys anti square
  let A : Set E := {x | ∃ v∈words, ∃ p : Polynomial D, x = v*j p}
  let L := AddSubgroup.closure A
  have term (v : E) (hv:v∈words) (p : Polynomial D) : v*j p∈L :=
    AddSubgroup.subset_closure ⟨v,hv,p,rfl⟩
  obtain ⟨c,nz,clears⟩ := clear words
  refine ⟨L,by simpa using term 1 one 1,?_,⟨c,nz,?_⟩,?_⟩
  · intro x hx p
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      simpa [map_mul,mul_assoc] using term v hv (q*p)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact L.add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact L.neg_mem hx
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨p,hp⟩ := clears v hv
      exact ⟨p*q,by rw [map_mul,hp,mul_assoc]⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,hp⟩ := hx
      obtain ⟨q,hq⟩ := hy
      exact ⟨p+q,by rw [map_add,hp,hq,mul_add]⟩
    | neg x _ hx =>
      obtain ⟨p,hp⟩ := hx
      exact ⟨-p,by rw [map_neg,hp,mul_neg]⟩
  · intro y hy x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨w,hw,b,hb⟩ := stable y hy v hv
      obtain ⟨p,hp⟩ := as_poly b
      rw [←mul_assoc,hb,←hp,mul_assoc,←map_mul]
      exact term w hw _
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add]; exact L.add_mem hx hz
    | neg x _ hx => rw [mul_neg]; exact L.neg_mem hx

end KaplanskyStraight

namespace KaplanskyStraight

open Polynomial

theorem constant_of_square {D : Type*} [DivisionRing D] (q : D[X]) (a : D)
    (h : q*q = C a) : q = C (q.coeff 0) := by
  by_cases q0 : q=0
  · simp [q0]
  have deg := natDegree_mul q0 q0
  rw [h,natDegree_C] at deg
  exact eq_C_of_natDegree_eq_zero (by omega)

set_option maxHeartbeats 700000 in
theorem components_of_square {D : Type*} [DivisionRing D] (p : D[X]) (u v : D)
    (h : p*p = C u * X^2+C v) :
    p.coeff 1*p.coeff 1 = u ∧ p.coeff 0*p.coeff 0 = v ∧
      p.coeff 1*p.coeff 0 = -(p.coeff 0*p.coeff 1) := by
  have le : p.natDegree ≤ 1 := by
    by_cases p0 : p=0
    · simp [p0]
    have hd := natDegree_mul p0 p0
    have bound : (C u * X^2+C v).natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
      (natDegree_C_mul_X_pow_le u 2) (by rw [natDegree_C]; omega))
    rw [←h,hd] at bound
    omega
  have hi : p.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have first := congrArg (fun z : D[X] => z.coeff 0) h
  have second := congrArg (fun z : D[X] => z.coeff 1) h
  have third := congrArg (fun z : D[X] => z.coeff 2) h
  simp only [coeff_add, C_mul_X_pow_eq_monomial] at first second third
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ] at third
  change p.coeff 0*p.coeff 2 + p.coeff 1*p.coeff 1 + p.coeff 2*p.coeff 0 = u at third
  simp [hi] at third
  simp [mul_coeff_one, coeff_monomial] at second
  simp [coeff_monomial] at first
  exact ⟨third,first,eq_neg_of_add_eq_zero_left (by rwa [add_comm])⟩

end KaplanskyStraight

namespace KaplanskyStraight

open Polynomial

theorem step {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : D[X] →+* E) (inj : Function.Injective j)
    (as_poly : ∀r : R,∃p,j p=algebraMap R E r)
    (clear : ∀w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    {m : ℕ} (a : Fin m → D) (u v : D) (old : Fin m → E) (y : E)
    (scalar : ∀i,∃c:R,j (C (a i))=algebraMap R E c)
    (curScalar : ∃c:R,j (C u*X^2+C v)=algebraMap R E c)
    (osq : ∀i,old i*old i=j (C (a i))) (ysq : y*y=j (C u*X^2+C v))
    (anti : ∀i k,i≠k → old i*old k=-(old k*old i)) (cross : ∀i,old i*y=-(y*old i)) :
    ∃g : Fin m → D,∃b c:D, (∀i,g i*g i=a i) ∧ b*b=u ∧ c*c=v ∧ b*c=-(c*b) ∧
      (∀i k,i≠k → g i*g k=-(g k*g i)) ∧ (∀i,g i*b=-(b*g i)) ∧ (∀i,g i*c=-(c*g i)) := by
  classical
  let ys := y :: List.ofFn old
  have hanti : ys.Pairwise fun a b => b*a = -(a*b) := List.pairwise_cons.mpr ⟨by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact cross i, List.pairwise_ofFn.mpr fun {_ _} h => anti _ _ h.ne'⟩
  have hsquare (w : E) (hw : w ∈ ys) : ∃r:R,w*w=algebraMap R E r := by
    rcases List.mem_cons.mp hw with rfl | ht
    · rwa [ysq]
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      rw [osq]; exact scalar i
  obtain ⟨L,one,closed,den,stable⟩ := stable_lattice j as_poly clear ys hanti hsquare
  obtain ⟨k,k0,hk⟩ := KaplanskyTower.simultaneous_polynomial j inj L ⟨1,one,one_ne_zero⟩ closed den {z | z∈ys} stable
  let conj (z : E) := k⁻¹*z*k
  have mul (x z : E) : conj x*conj z = conj (x*z) := by simp [conj,mul_assoc,k0]
  have neg (x : E) : conj (-x) = -conj x := by simp [conj]
  have center (p : D[X]) (hp : ∃c:R,j p=algebraMap R E c) : conj (j p)=j p := by
    obtain ⟨c,hc⟩ := hp
    rw [hc]
    change k⁻¹ * algebraMap R E c * k = _
    rw [mul_assoc,Algebra.commutes,←mul_assoc,inv_mul_cancel₀ k0,one_mul]
  obtain ⟨Y,hY⟩ := hk y (List.mem_cons_self)
  choose Q hQ using fun i => hk (old i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have Qsq (i : Fin m) : Q i * Q i=C (a i) := by
    apply inj
    rw [map_mul,hQ]
    exact (mul _ _).trans ((congrArg conj (osq i)).trans (center _ (scalar i)))
  have Ysq : Y*Y=C u*X^2+C v := by
    apply inj
    rw [map_mul,hY]
    exact (mul _ _).trans ((congrArg conj ysq).trans (center _ curScalar))
  let g (i : Fin m) := (Q i).coeff 0
  have Qc (i : Fin m) : Q i = C (g i) := constant_of_square _ _ (Qsq i)
  have lifted {p q : D[X]} {x z : E} (hp : j p=conj x) (hq : j q=conj z) (xz:x*z=-(z*x)) :
      p*q=-(q*p) := by
    apply inj
    rw [map_neg,map_mul,map_mul,hp,hq,mul,mul,xz,neg]
  obtain ⟨b2,c2,bc⟩ := components_of_square Y u v Ysq
  refine ⟨g,Y.coeff 1,Y.coeff 0,fun i => ?_,b2,c2,bc,?_,?_,?_⟩
  · simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (Qsq i)
  · intro i l hil
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) (hQ l) (anti i l hil))
  · intro i
    have eqn := lifted (hQ i) hY (cross i)
    rw [Qc] at eqn
    simpa using congrArg (fun p : D[X] => p.coeff 1) eqn
  · intro i
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) hY (cross i))

end KaplanskyStraight

open scoped TensorProduct
open Polynomial

namespace KaplanskyStraight

/-- Over a rational-function extension of a finite division algebra, an anticommuting
family with one quadratic square specializes to a family with two more constant terms. -/
theorem ratFunc_step {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] {m : ℕ} (c : Fin m → K) (b a : K)
    (old : Fin m → RatFunc K ⊗[K] D) (y : RatFunc K ⊗[K] D)
    (osq : ∀ i, old i*old i = algebraMap (RatFunc K) _ (RatFunc.C (c i)))
    (ysq : y*y = algebraMap (RatFunc K) _ (RatFunc.C b*RatFunc.X^2+RatFunc.C a))
    (anti : ∀ i k, i ≠ k → old i*old k = -(old k*old i))
    (cross : ∀ i, old i*y = -(y*old i)) :
    ∃ g : Fin m → D, ∃ v w : D,
      (∀ i, g i*g i=algebraMap K D (c i)) ∧ v*v=algebraMap K D b ∧ w*w=algebraMap K D a ∧
      v*w=-(w*v) ∧ (∀ i k, i ≠ k → g i*g k=-(g k*g i)) ∧
      (∀ i, g i*v=-(v*g i)) ∧ (∀ i, g i*w=-(w*g i)) := by
  let E := RatFunc K ⊗[K] D
  let j := (KaplanskyTrans.polynomialImage K D).toRingHom
  let f := (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K))
  let : Algebra K[X] E := f.toAlgebra' (fun p z => Algebra.commutes _ _)
  have central (p : K[X]) : j (p.map (algebraMap K D)) = algebraMap K[X] E p :=
    KaplanskyTrans.polynomialImage_map K D p
  have i1 (k : K) : j (C (algebraMap K D k)) = algebraMap (RatFunc K) E (RatFunc.C k) := by
    have h := central (C k)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C] using h
  have i2 : j (C (algebraMap K D b)*X^2+C (algebraMap K D a)) =
      algebraMap (RatFunc K) E (RatFunc.C b*RatFunc.X^2+RatFunc.C a) := by
    have h := central (C b*X^2+C a)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have one_ne : (1:E) ≠ 0 := fun h => one_ne_zero
    (KaplanskyTrans.polynomialImage_injective K D (((map_one j).trans h).trans (map_zero j).symm))
  let : Nontrivial E := nontrivial_of_ne 1 0 one_ne
  let : NoZeroDivisors E := KaplanskyTrans.ratFunc_noZeroDivisors K D
  let : IsDomain E := NoZeroDivisors.to_isDomain E
  let : DivisionRing E := divisionRingOfFiniteDimensional (RatFunc K) E
  apply step (R := K[X]) j (KaplanskyTrans.polynomialImage_injective K D)
    (fun p => ⟨_,central p⟩) ?_ (fun i => algebraMap K D (c i))
    (algebraMap K D b) (algebraMap K D a) old y ?_ ?_ ?_ ?_ anti cross
  · intro words
    obtain ⟨z,nz,hc,mem,p,hp⟩ := KaplanskyTrans.polynomialImage_clear_central K D words
    exact ⟨z,nz,mem⟩
  · intro i
    exact ⟨C (c i), by simpa using central (C (c i))⟩
  · refine ⟨C b*X^2+C a,?_⟩
    rw [i2]
    change _ = algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) _)
    simp [RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  · intro i
    exact (osq i).trans (i1 _).symm
  · exact ysq.trans i2.symm

end KaplanskyStraight
end

section

open scoped TensorProduct
open Polynomial

namespace KaplanskyTrans

universe u

/-- A list of square roots with the Clifford anticommutation relations. -/
abbrev Frame {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ} (c : Fin n → K) :=
  ∃ g : Fin n → A, (∀ i, g i*g i = algebraMap K A (c i)) ∧
    ∀ i j, i ≠ j → g i*g j = -(g j*g i)

theorem noncomm_basechange (K S T A : Type u) [Field K] [Field S] [Field T]
    [Ring A] [Algebra K A] [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T] :
    Nonempty ((T ⊗[K] A) ≃ₐ[T] T ⊗[S] (S ⊗[K] A)) :=
  ⟨AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K S T T A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)⟩

/-- Unfold the variables of a diagonal affine pencil, preserving the
algebra and recovering a whole Clifford frame from one square root. -/
theorem independent_pencil_induction
    (step : ∀ (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
        [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K),
      Frame (A := RatFunc K ⊗[K] A)
        (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
          (fun i => algebraMap K (RatFunc K) (c i))) →
      Frame (A := A) (Fin.cons a (Fin.cons b c))) (n : ℕ) (K A : Type u)
    [Field K] [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (a : K) (c : Fin n → K) :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra K T) (t : Fin n → T) (δ : T),
      AlgebraicIndependent K t ∧ NoZeroDivisors (T ⊗[K] A) ∧
      δ = algebraMap K T a + ∑ i, algebraMap K T (c i) * t i ^ 2 ∧
      (∀ x : T ⊗[K] A, x*x = algebraMap T _ δ → Frame (A := A) (Fin.cons a c)) := by
  induction n generalizing K A with
  | zero =>
    let e := Algebra.TensorProduct.lid K A
    refine ⟨K, inferInstance, inferInstance, Fin.elim0, a,
      algebraicIndependent_empty_type_iff.mpr (algebraMap K K).injective,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), by simp, ?_⟩
    intro x hx
    refine ⟨fun _ => e x, ?_, ?_⟩
    · intro i
      have hi : i=0 := Fin.ext (by omega)
      subst i
      change e x * e x = algebraMap K A a
      rw [←map_mul, hx,e.commutes]
    · intro i j ne
      exact (ne (Fin.ext (by omega))).elim
  | succ n ih =>
    let S := RatFunc K
    let B := S ⊗[K] A
    let k := algebraMap K S
    let a' : S := k (c 0) * RatFunc.X ^ 2 + k a
    let c' (i : Fin n) := k (c i.succ)
    let _ : NoZeroDivisors B := ratFunc_noZeroDivisors K A
    let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
      K S A k.injective
    obtain ⟨T, fT, algS, ts, δ, ht, hd, value, lift⟩ := ih S B a' c'
    let j := algebraMap S T
    let _ : Algebra K T := (j.comp k).toAlgebra
    let _ : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e⟩ := noncomm_basechange K S T A
    let _ := hd
    refine ⟨T, fT, inferInstance, Fin.cons (j RatFunc.X) ts, δ, cons_indep ts ht,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), ?_, ?_⟩
    · rw [value, Fin.sum_univ_succ]
      simp only [a', c', map_add, map_mul, map_pow, Fin.cons_zero, Fin.cons_succ]
      change j (k (c 0))*j RatFunc.X^2 + j (k a) + _ = j (k a) + (j (k (c 0))*j RatFunc.X^2 + _)
      ac_rfl
    · intro x hx
      have found := lift (e x) (by rw [←map_mul,hx,e.commutes])
      have descent := step K A a (c 0) (fun i => c i.succ) found
      have tu : Fin.cons (c 0) (fun i => c i.succ) = c := Fin.cons_self_tail c
      rwa [tu] at descent

end KaplanskyTrans
end

section

namespace KaplanskyTrans

theorem anticommuting_cons {A : Type*} [Ring A] {n : ℕ} (a : A) (v : Fin n → A)
    (old : ∀ i j, i ≠ j → v i * v j = -(v j * v i))
    (cross : ∀ i, v i * a = -(a * v i)) :
    let g : Fin (n+1) → A := Fin.cons a v
    ∀ i j, i ≠ j → g i * g j = -(g j * g i) := by
  intro g i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h
    exact False.elim (h rfl)
  · intro _
    exact (neg_neg _).symm.trans (congrArg Neg.neg (cross j)).symm
  · intro _
    exact cross i
  · intro h
    exact old i j fun eq => h (congrArg Fin.succ eq)

universe u

theorem frame_of_parts {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (a b : K) (r : Fin n → K) (g : Fin n → A) (v u : A)
    (old : ∀ i, g i*g i=algebraMap K A (r i)) (sqv : v*v=algebraMap K A b)
    (squ : u*u=algebraMap K A a) (pair : v*u=-(u*v))
    (anti : ∀ i j, i ≠ j → g i*g j=-(g j*g i))
    (yv : ∀ i, g i*v=-(v*g i)) (yu : ∀ i, g i*u=-(u*g i)) :
    Frame (A := A) (Fin.cons a (Fin.cons b r)) := by
  let h : Fin (n+1) → A := Fin.cons v g
  refine ⟨Fin.cons u h, ?_, anticommuting_cons u h (anticommuting_cons v g anti yv) ?_⟩
  · exact Fin.cases squ (Fin.cases sqv old)
  · exact Fin.cases pair yu

end KaplanskyTrans
end

section

namespace KaplanskyTrans

open scoped TensorProduct

universe u

theorem frame_step (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K) :
    Frame (A := RatFunc K ⊗[K] A)
      (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
        (fun i => algebraMap K (RatFunc K) (c i))) →
    Frame (A := A) (Fin.cons a (Fin.cons b c)) := by
  rintro ⟨g, sqs, anti⟩
  let _ := NoZeroDivisors.to_isDomain A
  let _ := divisionRingOfFiniteDimensional K A
  obtain ⟨h, v, u, hh, hv, hu, pair, ha, hy, hz⟩ := KaplanskyStraight.ratFunc_step
    c b a (fun i => g i.succ) (g 0)
    (fun i => sqs i.succ) (sqs 0)
    (fun i j ne => anti i.succ j.succ (fun h => ne (Fin.succ_injective n h)))
    (fun i => anti i.succ 0 i.succ_ne_zero)
  exact frame_of_parts a b c h v u hh hv hu pair ha hy hz

end KaplanskyTrans
end

section

namespace KaplanskyQuadric

/-- Over a division ring, a central quadratic extension has no zero divisors
exactly when its radicand has no square root in the division ring. This
coordinate calculation uses the coefficient order arising from a central
indeterminate and does not require the division ring to commute. -/
theorem quadratic_pair_criterion {D : Type*} [DivisionRing D] (δ : D) :
    (∀ a b c d : D, a * c + b * δ * d = 0 → a * d + b * c = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0)) ↔ (∀ u : D, u * u ≠ δ) := by
  constructor
  · intro nozero u square
    have first : -u * u + 1 * δ * 1 = 0 := by simp [square]
    have second : -u * 1 + 1 * u = 0 := by simp
    rcases nozero (-u) 1 u 1 first second with zero | zero <;> exact one_ne_zero zero.2
  · intro nosquare a b c d hre him
    by_cases hb : b = 0
    · subst b
      by_cases ha : a = 0
      · exact Or.inl ⟨ha, rfl⟩
      · right
        exact ⟨(mul_eq_zero.mp (by simpa using hre)).resolve_left ha,
          (mul_eq_zero.mp (by simpa using him)).resolve_left ha⟩
    let u := b⁻¹ * a
    have bu : b * u = a := by simp [u, hb]
    have real : u * c + δ * d = 0 := by
      apply (mul_eq_zero.mp (show b * (u * c + δ * d) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using hre)).resolve_left hb
    have imag : u * d + c = 0 := by
      apply (mul_eq_zero.mp (show b * (u * d + c) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using him)).resolve_left hb
    have ceq : c = -(u * d) := (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using imag))
    have cancel : (δ - u * u) * d = 0 := by
      rw [ceq, mul_neg, ← mul_assoc] at real
      rw [sub_mul, sub_eq_neg_add]
      exact real
    have dz : d = 0 := (mul_eq_zero.mp cancel).resolve_left
      (sub_ne_zero.mpr (nosquare u).symm)
    exact Or.inr ⟨by simpa [dz] using ceq, dz⟩

end KaplanskyQuadric
end

section

namespace KaplanskyQuadric

open scoped TensorProduct

/-- Scalar extension to a quadratic algebra preserves division precisely
when the radicand has no square root in the original division algebra. -/
theorem nosquare_iff_quadratic_tensor {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (δ : K) :
    NoZeroDivisors (QuadraticAlgebra K δ 0 ⊗[K] D) ↔
      ∀ u : D, u * u ≠ algebraMap K D δ := by
  let Q := QuadraticAlgebra K δ 0
  let w : Q := QuadraticAlgebra.omega
  let pair (a b : D) : Q ⊗[K] D := (1 : Q) ⊗ₜ[K] a + w ⊗ₜ[K] b
  let re : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)
  let im : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)
  have parts (a b : D) : re (pair a b) = a ∧ im (pair a b) = b := by
    have re1 : (1 : Q).re = 1 := rfl
    have im1 : (1 : Q).im = 0 := rfl
    simp [pair, re, im, w, re1, im1]
  have zero (a b : D) : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      exact ⟨(parts a b).1.symm.trans ((congrArg re h).trans (map_zero re)),
        (parts a b).2.symm.trans ((congrArg im h).trans (map_zero im))⟩
    · rintro ⟨rfl, rfl⟩
      simp [pair]
  have decompose (x : Q ⊗[K] D) : ∃ a b, x = pair a b := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, ((zero 0 0).2 ⟨rfl, rfl⟩).symm⟩
    | tmul v d =>
      obtain ⟨r, s⟩ := v
      refine ⟨r • d, s • d, ?_⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, TensorProduct.add_tmul]
      simp [pair, w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by simp only [pair, TensorProduct.tmul_add]; abel⟩
  have product (a b c d : D) :
      pair a b * pair c d = pair (a*c+b*algebraMap K D δ*d) (a*d+b*c) := by
    have ww : w*w = δ • (1 : Q) := by simp [w, Q, QuadraticAlgebra.omega_mul_omega_eq_add]
    have scalar : b * algebraMap K D δ * d = δ • (b*d) := by
      rw [← Algebra.commutes δ b, ← Algebra.smul_def, smul_mul_assoc]
    simp only [pair, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ww, scalar, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    abel
  rw [← quadratic_pair_criterion]
  constructor
  · intro domain a b c d hre him
    have z : pair a b * pair c d = 0 := (product a b c d).trans ((zero _ _).2 ⟨hre,him⟩)
    exact (domain.eq_zero_or_eq_zero_of_mul_eq_zero z).imp (zero a b).mp (zero c d).mp
  · intro criterion
    constructor
    intro x y h
    obtain ⟨a, b, rfl⟩ := decompose x
    obtain ⟨c, d, rfl⟩ := decompose y
    obtain ⟨hre, him⟩ := (zero _ _).mp ((product a b c d).symm.trans h)
    exact (criterion a b c d hre him).imp (zero a b).mpr (zero c d).mpr

end KaplanskyQuadric
end

section

namespace KaplanskyIndex

open Finset

/-- Nonzero simultaneous eigenvectors with distinct eigenvalue profiles are
linearly independent. The operators need only be diagonal on the given family. -/
theorem independent_of_profiles {K A I J : Type*} [Field K] [AddCommGroup A] [Module K A]
    (v : I → A) (nz : ∀ i, v i ≠ 0) (T : J → A →ₗ[K] A) (χ : I → J → K)
    (eig : ∀ i j, T j (v i) = χ i j • v i)
    (sep : ∀ {i i'}, i ≠ i' → ∃ j, χ i j ≠ χ i' j) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c zero i hi
    by_cases possible : ∃ b ∈ S, b ≠ i
    · obtain ⟨b,hb,ne⟩ := possible
      obtain ⟨j,dist⟩ := sep ne.symm
      let U : A →ₗ[K] A := T j - χ b j • LinearMap.id
      have action (a : I) : U (v a) = (χ a j - χ b j) • v a := by
        simp [U,eig,sub_smul]
      have rel := congrArg U zero
      simp only [map_sum,map_smul,action,smul_smul,map_zero] at rel
      have erased : ∑ a ∈ S.erase b, (c a * (χ a j - χ b j)) • v a = 0 := by
        rwa [← Finset.sum_erase_add _ _ hb,sub_self,mul_zero,zero_smul,add_zero] at rel
      exact (mul_eq_zero.mp (ih (S.erase b) (Finset.erase_ssubset hb) _ erased i
        (Finset.mem_erase.mpr ⟨ne.symm,hi⟩))).resolve_right (sub_ne_zero.mpr dist)
    · have single : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun b hb => by by_contra bad; exact possible ⟨b,hb,bad⟩⟩
      rw [single,Finset.sum_singleton] at zero
      exact (smul_eq_zero.mp zero).resolve_right (nz i)

end KaplanskyIndex
end

section

namespace KaplanskyIndex

/-- On an even set, the parities of all single-element erasures determine
a subset. For the empty ambient set this says its powerset is a singleton. -/
theorem even_erasure_parity_injective {I : Type*} [Fintype I] [DecidableEq I]
    (ev : Fintype.card I % 2 = 0) :
    Function.Injective (fun S : Finset I => fun k => (S.erase k).card % 2) := by
  intro S T eq
  have relation (k : I) := congrFun eq k
  have info (U : Finset I) (k : I) :
      (U.erase k).card + (if k ∈ U then 1 else 0) = U.card := by
    split_ifs with h
    · exact Finset.card_erase_add_one h
    · simp [Finset.erase_eq_of_notMem h]
  by_cases par : S.card % 2 = T.card % 2
  · ext k
    have a := info S k
    have b := info T k
    have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
    by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all <;> omega
  · have comp : S = Tᶜ := by
      ext k
      have a := info S k
      have b := info T k
      have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
      by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all
      all_goals omega
    have sum : S.card + T.card = Fintype.card I := by rw [comp,Finset.card_compl_add_card]
    omega

end KaplanskyIndex
end

section

namespace KaplanskyIndex

/-- For any even number of anticommuting units, the ordered Clifford monomials
are linearly independent; in particular the algebra has the stated dimension bound. -/
theorem pow_card_le_finrank_of_anticommuting {K A I : Type*} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (g : I → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * g j = -(g j * (g i : A) : A)) :
    2 ^ Fintype.card I ≤ Module.finrank K A := by
  classical
  let flip (k : I) (l : List (I)) := l.foldr (fun j b => if j = k then b else !b) false
  let letters (m : Finset I) := m.toList
  let word (l : List (I)) := (l.map g).prod
  have move (k : I) (l : List (I)) :
      (g k : A) * (word l : A) = if flip k l then -((word l : A) * (g k : A))
        else (word l : A) * (g k : A) := by
    induction l with
    | nil => simp [flip,word]
    | cons j l ih =>
      change (g k : A) * ((g j : A) * (word l : A)) = _
      have split : flip k (j::l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change (g k : A) * ((g j : A) * (word l : A)) = if _ then
        -((g j : A) * (word l : A) * (g k : A)) else (g j : A) * (word l : A) * (g k : A)
      by_cases eq : j = k
      · subst j
        calc
          _ = (g k : A) * (if flip k l then -((word l : A) * (g k : A))
                  else (word l : A) * (g k : A)) := congrArg (fun z : A => (g k : A) * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc,anti k j (Ne.symm eq),neg_mul,mul_assoc,ih]
        cases flip k l <;> simp [eq,mul_assoc]
  let v (m : Finset I) : A := word (letters m)
  let T (k : I) : A →ₗ[K] A := {
    toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
    map_add' := fun _ _ => by simp [mul_add,add_mul]
    map_smul' := fun r x => by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  }
  let χ (m : Finset I) (k : I) : K := if flip k (letters m) then -1 else 1
  have eig (m : Finset I) (k : I) : T k (v m) = χ m k • v m := by
    change ((g k : A) * (word _ : A)) * ((g k)⁻¹ : Aˣ) = _
    rw [move]
    cases h : flip k (letters m) <;> simp [χ,v,h,mul_assoc,neg_mul]
  have count (k : I) (l : List I) :
      (if flip k l then 1 else 0 : ℕ) = l.countP (fun j => decide (j ≠ k)) % 2 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if (if j = k then flip k l else !flip k l) then 1 else 0) = _
      by_cases e : j = k
      · simp [e,ih]
      · cases h : flip k l <;> simp [e,h] at ih ⊢ <;> omega
  have erase (k : I) (m : Finset I) : (if flip k (letters m) then 1 else 0 : ℕ) =
      (m.erase k).card % 2 := by
    rw [count]
    have c := m.nodup_toList.card_eq_countP (P := fun j => j ≠ k)
    rw [Finset.toList_toFinset,Finset.filter_ne'] at c
    exact congrArg (· % 2) c.symm
  have sep {a b : Finset I} (ne : a ≠ b) : ∃ k, χ a k ≠ χ b k := by
    by_contra! same
    have flags : (fun k => flip k (letters a)) = (fun k => flip k (letters b)) := by
      funext k
      have eq := same k
      have diff : (-1 : K) ≠ 1 := by
        intro bad
        exact NeZero.ne (2 : K) (by linear_combination -bad)
      cases ha : flip k (letters a) <;> cases hb : flip k (letters b)
      · rfl
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq))
      · rfl
    apply ne (even_erasure_parity_injective ev ?_)
    funext k
    change (a.erase k).card % 2 = (b.erase k).card % 2
    rw [← erase k a,← erase k b]
    exact congrArg (fun t : Bool => if t then 1 else 0) (congrFun flags k)
  have indep := independent_of_profiles v (fun m => (word (letters m)).ne_zero) T χ eig sep
  simpa using indep.fintype_card_le_finrank

end KaplanskyIndex
end

section

namespace KaplanskyIndex

/-- A sufficiently small algebra cannot represent a diagonal Clifford system
with invertible scalar squares. -/
theorem no_frame_below_pow {K A I : Type*} [Field K] [NeZero (2 : K)] [Ring A]
    [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (bound : Module.finrank K A < 2 ^ Fintype.card I)
    (w : I → K) (nz : ∀ i, w i ≠ 0) :
    ¬ ∃ x : I → A, (∀ i, x i ^ 2 = algebraMap K A (w i)) ∧
        ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
  rintro ⟨x,sq,anti⟩
  have unit (i : I) : IsUnit (x i) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [sq]
    exact (isUnit_iff_ne_zero.mpr (nz i)).map (algebraMap K A)
  exact (not_le_of_gt bound) (pow_card_le_finrank_of_anticommuting (K := K) ev
    (fun i => (unit i).unit) (fun i j ne => by simpa using anti i j ne))

end KaplanskyIndex
end

open scoped TensorProduct in
private theorem division_small_chart {K A : Type} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (hsize : Module.finrank K A < 256) (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) + ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    NoZeroDivisors (Q ⊗[K] A) := by
  intro R L δ Q
  let c := -(b 8)⁻¹
  let v (k : Fin 8) := c * b k.castSucc.castSucc
  obtain ⟨T, instT, algT, t, d, ht, dom, hd, extract⟩ :=
    KaplanskyTrans.independent_pencil_induction (@KaplanskyTrans.frame_step) 8 K A (c * b 9) v
  let φ : L →ₐ[K] T := IsFractionRing.liftAlgHom
    (g := MvPolynomial.aeval t) (algebraicIndependent_iff_injective_aeval.mp ht)
  have hX (k : Fin 8) : φ (algebraMap R L (MvPolynomial.X k)) = t k := by
    dsimp only [φ, IsFractionRing.liftAlgHom_apply]
    rw [IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X t k
  have hδ : φ δ = d := by
    rw [hd]
    simp only [δ, map_neg, map_mul, map_add, map_sum, map_pow, φ.commutes, hX, c, v]
    rw [mul_add, Finset.mul_sum]
    have hn : φ (-(algebraMap K L ((b 8)⁻¹))) = -(algebraMap K T ((b 8)⁻¹)) :=
      (map_neg φ _).trans (congrArg Neg.neg (φ.commutes _))
    simp only [mul_assoc, hn]
  let B := L ⊗[K] A
  let f : B →ₐ[K] T ⊗[K] A := Algebra.TensorProduct.map φ (AlgHom.id K A)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) φ.toLinearMap φ.injective
  let _ : NoZeroDivisors B := hf.noZeroDivisors f (map_zero _) (map_mul _)
  let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
    K L A (algebraMap K L).injective
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional L B
  have hns : ∀ x : B, x * x ≠ algebraMap L B δ := by
    intro x hx
    have sqr : f x * f x = algebraMap T (T ⊗[K] A) d := by
      rw [← map_mul, hx, ← hδ]
      change (φ δ) ⊗ₜ[K] (AlgHom.id K A 1) = (φ δ) ⊗ₜ[K] 1
      rfl
    obtain ⟨g, hs, ha⟩ := extract (f x) sqr
    have hv (i : Fin 8) : v i ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb _)
    apply KaplanskyIndex.no_frame_below_pow (K := K) (A := A) (I := Fin 8)
      (by decide) (by simpa using hsize) v hv
    exact ⟨fun i ↦ g i.succ, fun i ↦ by simpa only [sq, Fin.cons_succ] using hs i.succ,
      fun i j h ↦ ha i.succ j.succ (Fin.succ_injective _ |>.ne h)⟩
  let _ : NoZeroDivisors (Q ⊗[L] B) :=
    (KaplanskyQuadric.nosquare_iff_quadratic_tensor δ).mpr hns
  have hn : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
    ⟨OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4.quadric_radicand_not_sq b hb⟩
  let _ : Field Q := inferInstance
  obtain ⟨e⟩ := KaplanskyTrans.noncomm_basechange K L Q A
  exact e.injective.noZeroDivisors e (map_zero _) (map_mul _)

open scoped TensorProduct in
private theorem rat_domain {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] :
    NoZeroDivisors ((FractionRing (MvPolynomial (Fin 8) K)) ⊗[K] D) := by
  obtain ⟨T, instT, algT, t, _, ht, dom, _, _⟩ :=
    KaplanskyTrans.independent_pencil_induction (@KaplanskyTrans.frame_step) 8 K D 0 0
  let L := FractionRing (MvPolynomial (Fin 8) K)
  let φ : L →ₐ[K] T := IsFractionRing.liftAlgHom
    (g := MvPolynomial.aeval t) (algebraicIndependent_iff_injective_aeval.mp ht)
  let f := Algebra.TensorProduct.map φ (AlgHom.id K D)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := D) φ.toLinearMap φ.injective
  exact hf.noZeroDivisors f (map_zero _) (map_mul _)

private theorem dim_le_of_rep {F D V : Type} [Field F] [DivisionRing D] [Algebra F D]
    [AddCommGroup V] [Module F V] [Nontrivial V] [FiniteDimensional F V]
    (ρ : D →ₐ[F] Module.End F V) : Module.finrank F D ≤ Module.finrank F V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ev := (LinearMap.applyₗ (R := F) v).comp ρ.toLinearMap
  apply LinearMap.finrank_le_finrank_of_injective (f := ev)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra h
  exact hv (calc
    v = ρ (x⁻¹ * x) v := by rw [inv_mul_cancel₀ h, map_one, Module.End.one_apply]
    _ = 0 := by rw [map_mul, Module.End.mul_apply]; change ρ x⁻¹ (ev x) = 0; rw [hx, map_zero])

private noncomputable def restrictedEvenAction {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 9 → K) {V : Type} [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower K F V]
    (r : CliffordAlgebra.even (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i)))
      →ₐ[F] Module.End F V) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) →ₐ[K] Module.End K V := by
  let f := ((Algebra.ofId K F).compLeft (Fin 9)).toLinearMap
  let A := QuadraticMap.weightedSumSquares K a
  let B := QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))
  let h := (CliffordAlgebra.even.ι B).compr₂ r
  let res : Module.End F V →ₗ[K] Module.End K V :=
    { toFun := LinearMap.restrictScalars K
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hab (x : Fin 9 → K) : B (f x) = algebraMap K F (A x) := by
    simp [B, A, f, QuadraticMap.weightedSumSquares_apply]
  refine CliffordAlgebra.even.lift A ⟨
    (((h.bilin.restrictScalars₁₂ K K).compl₁₂ f f).compr₂ res), ?_, ?_⟩
  · intro x
    change (h.bilin (f x) (f x)).restrictScalars K = _
    rw [h.contract, hab]
    ext v
    exact IsScalarTower.algebraMap_smul F _ _
  · intro x y z
    ext v
    change (h.bilin (f x) (f y) * h.bilin (f y) (f z)) v = A y • (h.bilin (f x) (f z)) v
    rw [h.contract_mid, hab, LinearMap.smul_apply, IsScalarTower.algebraMap_smul]

open scoped TensorProduct

private noncomputable def diagonalIsometry {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) :
    (QuadraticForm.baseChange F (QuadraticMap.weightedSumSquares K a)).IsometryEquiv
      (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))) := by
  let E := TensorProduct.piScalarRight K F F (Fin 9)
  let A := QuadraticMap.weightedSumSquares K a
  let B := QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))
  have h : B.comp E.toLinearMap = QuadraticForm.baseChange F A := by
    apply baseChange_ext
    intro x
    simp [B, A, E, QuadraticMap.comp_apply, TensorProduct.piScalarRight_apply,
      QuadraticForm.baseChange_tmul, Algebra.smul_def, QuadraticMap.weightedSumSquares_apply]
  exact ⟨E, fun x ↦ DFunLike.congr_fun h x⟩

private noncomputable def diagonalFullEquiv {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) :
    (F ⊗[K] CliffordAlgebra (QuadraticMap.weightedSumSquares K a)) ≃ₐ[F]
      CliffordAlgebra (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))) :=
  (CliffordAlgebra.equivBaseChange F _).symm.trans
    (CliffordAlgebra.equivOfIsometry (diagonalIsometry (F := F) a))

private theorem diagonalFullEquiv_gen {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) (v : Fin 9 → K) :
    diagonalFullEquiv (F := F) a (1 ⊗ₜ[K] CliffordAlgebra.ι _ v) =
      CliffordAlgebra.ι _ (fun i ↦ algebraMap K F (v i)) := by
  change CliffordAlgebra.map (diagonalIsometry (F := F) a).toIsometry (CliffordAlgebra.ofBaseChange F (QuadraticMap.weightedSumSquares K a) (1 ⊗ₜ[K] CliffordAlgebra.ι _ v)) = _
  rw [CliffordAlgebra.ofBaseChange_tmul_ι, CliffordAlgebra.map_apply_ι]
  congr 1
  change TensorProduct.piScalarRight K F F (Fin 9) _ = _
  simp [TensorProduct.piScalarRight_apply, Algebra.smul_def]

open scoped TensorProduct in
private noncomputable def diagonalEvenEquiv {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) :
    (F ⊗[K] (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a))) ≃ₐ[F]
       CliffordAlgebra.even (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))) := by
  classical
  let A := QuadraticMap.weightedSumSquares K a
  let B := QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))
  let U := CliffordAlgebra.even A
  let W := CliffordAlgebra.even B
  let e := diagonalFullEquiv (F := F) a
  let j : (F ⊗[K] U) →ₐ[F] (F ⊗[K] CliffordAlgebra A) :=
    Algebra.TensorProduct.map (AlgHom.id F F) U.val
  let h := e.toAlgHom.comp j
  have inj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap U.val.toLinearMap Subtype.val_injective
  have range_eq : h.range = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
      | tmul r u =>
        have mem (z : CliffordAlgebra A) (hz : z ∈ U) : e ((1:F) ⊗ₜ[K] z) ∈ W := by
          induction z, hz using CliffordAlgebra.even_induction A with
          | algebraMap c =>
            rw [show ((1:F) ⊗ₜ[K] algebraMap K (CliffordAlgebra A) c) =
                algebraMap F _ (algebraMap K F c) by
              rw [Algebra.algebraMap_eq_smul_one c,
                ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
              rfl, e.commutes]
            exact W.algebraMap_mem _
          | add x y hx hy ihx ihy => simpa [TensorProduct.tmul_add] using W.add_mem ihx ihy
          | ι_mul_ι_mul x y z hz ih =>
            have mul1 (x y : CliffordAlgebra A) : (1:F) ⊗ₜ[K] (x*y) =
                ((1:F) ⊗ₜ[K] x) * ((1:F) ⊗ₜ[K] y) := by simp
            rw [mul1, map_mul, mul1, map_mul, diagonalFullEquiv_gen, diagonalFullEquiv_gen]
            exact W.mul_mem (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero B _ _) ih
        change e (r ⊗ₜ[K] (u : CliffordAlgebra A)) ∈ W
        have eqr : r ⊗ₜ[K] (u : CliffordAlgebra A) = r • ((1:F) ⊗ₜ[K] (u : CliffordAlgebra A)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [eqr, map_smul]
        exact W.smul_mem (mem u u.property) r
    · intro x hx
      induction x, hx using CliffordAlgebra.even_induction B with
      | algebraMap c => exact h.range.algebraMap_mem c
      | add x y hx hy ix iy => exact h.range.add_mem ix iy
      | ι_mul_ι_mul x y z hz ih =>
        apply h.range.mul_mem _ ih
        let v (i : Fin 9) : Fin 9 → K := Pi.single i (1 : K)
        let w (i : Fin 9) := fun j ↦ algebraMap K F (v i j)
        have gen (i j : Fin 9) : CliffordAlgebra.ι B (w i) * CliffordAlgebra.ι B (w j) ∈ h.range := by
          refine ⟨1 ⊗ₜ[K] (CliffordAlgebra.even.ι A).bilin (v i) (v j), ?_⟩
          change e (1 ⊗ₜ[K] (CliffordAlgebra.ι A (v i) * CliffordAlgebra.ι A (v j))) = _
          rw [show (1:F) ⊗ₜ[K] (CliffordAlgebra.ι A (v i) * CliffordAlgebra.ι A (v j)) =
              ((1:F) ⊗ₜ[K] CliffordAlgebra.ι A (v i)) * ((1:F) ⊗ₜ[K] CliffordAlgebra.ι A (v j)) by simp,
            map_mul, diagonalFullEquiv_gen, diagonalFullEquiv_gen]
        have decomp (v' : Fin 9 → F) : v' = ∑ i, v' i • w i := by
          ext j
          simp [w, v, Pi.single_apply, Finset.sum_apply, apply_ite]
        rw [decomp x, decomp y, map_sum, map_sum, Finset.sum_mul]
        apply h.range.sum_mem
        intro i _
        rw [Finset.mul_sum]
        apply h.range.sum_mem
        intro j _
        rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
        exact h.range.smul_mem (h.range.smul_mem (gen i j) _) _
  exact (AlgEquiv.ofInjective h (e.injective.comp inj)).trans (Subalgebra.equivOfEq _ _ range_eq)

open scoped TensorProduct

end

namespace Nine

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

noncomputable def radicand {K : Type} [Field K] (b : Fin 10 → K) :
    FractionRing (MvPolynomial (Fin 8) K) :=
  let R := MvPolynomial (Fin 8) K
  let L := FractionRing R
  (-algebraMap K L (b 8)⁻¹) *
    (algebraMap K L (b 9) + ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
      (algebraMap R L (MvPolynomial.X k)) ^ 2)

end Nine

namespace Nine

namespace PfisterOctonion

variable {F I : Type} [Field F] [Fintype I]

private def dot (w x y : I → F) : F := ∑ i, w i * x i * y i

private def weights (a b c : F) : Fin 8 → F := ![1, a, b, a*b, c, a*c, b*c, a*b*c]

/-- Left multiplication in the basis obtained by three Cayley–Dickson doublings,
with successive generator squares `-a`, `-b`, `-c`. -/
private def leftMatrix (a b c : F) (z : Fin 8 → F) : Matrix (Fin 8) (Fin 8) F :=
  !![z 0, -a*z 1, -b*z 2, -a*b*z 3, -c*z 4, -a*c*z 5, -b*c*z 6, -a*b*c*z 7;
     z 1, z 0, -b*z 3, b*z 2, -c*z 5, c*z 4, b*c*z 7, -b*c*z 6;
     z 2, a*z 3, z 0, -a*z 1, -c*z 6, -a*c*z 7, c*z 4, a*c*z 5;
     z 3, -z 2, z 1, z 0, -c*z 7, c*z 6, -c*z 5, c*z 4;
     z 4, a*z 5, b*z 6, a*b*z 7, z 0, -a*z 1, -b*z 2, -a*b*z 3;
     z 5, -z 4, b*z 7, -b*z 6, z 1, z 0, b*z 3, -b*z 2;
     z 6, -a*z 7, -z 4, a*z 5, z 2, -a*z 3, z 0, a*z 1;
     z 7, z 6, -z 5, -z 4, z 3, z 2, -z 1, z 0]

private def conjugate (z : Fin 8 → F) : Fin 8 → F :=
  ![z 0, -z 1, -z 2, -z 3, -z 4, -z 5, -z 6, -z 7]

private def leftMul (a b c : F) (z : Fin 8 → F) := (leftMatrix a b c z).mulVecLin

set_option maxHeartbeats 3200000 in
private lemma adjoint (a b c : F) (z x y : Fin 8 → F) :
    dot (weights a b c) x (leftMul a b c (conjugate z) y) =
      dot (weights a b c) (leftMul a b c z x) y := by
  simp [leftMul, Matrix.mulVec, dotProduct, dot,
    weights, leftMatrix, conjugate, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 4800000 in
private lemma conj_left_cancel (a b c : F) (z x : Fin 8 → F) :
    leftMul a b c (conjugate z) (leftMul a b c z x) = dot (weights a b c) z z • x := by
  funext i
  fin_cases i <;>
    simp [leftMul, Matrix.mulVec, dotProduct, dot,
      weights, leftMatrix, conjugate, Fin.sum_univ_succ] <;> ring

private lemma norm_left (a b c : F) (z x : Fin 8 → F) :
    dot (weights a b c) (leftMul a b c z x) (leftMul a b c z x) =
      dot (weights a b c) z z * dot (weights a b c) x x := by
  rw [← adjoint, conj_left_cancel]
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PfisterOctonion
end Nine

namespace Nine

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

def NoZero {K : Type} [Field K] {n : ℕ} (a : Fin n → K) : Prop :=
  ∀ v : Fin n → K, (∑ i, a i * v i ^ 2) = 0 → v = 0

end Nine

namespace Nine

/-- Anisotropy persists over a purely transcendental extension. -/
theorem anisotropic_pure {K : Type} [Field K] [Infinite K] {m n : ℕ} (a : Fin n → K)
    (ha : ∀ v : Fin n → K, (∑ i, a i * v i ^ 2) = 0 → v = 0) :
    let L := FractionRing (MvPolynomial (Fin m) K)
    ∀ v : Fin n → L, (∑ i, algebraMap K L (a i) * v i ^ 2) = 0 → v = 0 := by
  classical
  intro L v he
  let R := MvPolynomial (Fin m) K
  let S := nonZeroDivisors R
  let D := IsLocalization.commonDenom S Finset.univ v
  let d : R := D
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero D.2
  let numer := fun i : Fin n =>
    IsLocalization.integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hn (i : Fin n) :
      algebraMap R L (numer i) = algebraMap R L d * v i := by
    simpa only [numer, d, D, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hC (c : K) : algebraMap R L (MvPolynomial.C c) = algebraMap K L c := by
    rw [IsScalarTower.algebraMap_apply K R L]
    rfl
  have hp : (∑ i, MvPolynomial.C (a i) * numer i ^ 2) = 0 := by
    apply IsFractionRing.injective R L
    simp only [map_zero, map_sum, map_mul, map_pow, hn, hC]
    rw [← mul_zero ((algebraMap R L d)^2), ← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext i
  have hz : numer i = 0 := by
    apply MvPolynomial.funext
    intro r
    rw [map_zero]
    have hr := congrArg (MvPolynomial.eval r) hp
    simp only [map_zero, map_sum, map_mul, map_pow, MvPolynomial.eval_C] at hr
    exact congrFun (ha (fun j => MvPolynomial.eval r (numer j)) hr) i
  have h := hn i
  rw [hz, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hd)

end Nine

namespace Nine

variable {K : Type} [Field K] {m n : ℕ}

def Frame (a : Fin m → K) (d : Fin n → K) : Prop :=
  (∀ i, d i ≠ 0) ∧ ∃ u : Fin n → Fin m → K,
    ∀ i j, (∑ k, a k * u i k * u j k) = if i = j then d i else 0

end Nine

namespace Nine

variable {K : Type} [Field K] {m n : ℕ}

namespace Five

def B (a x y : Fin m → K) : K := ∑ i, a i * x i * y i

lemma symm (a x y : Fin m → K) : B a x y = B a y x := by
  unfold B
  exact Finset.sum_congr rfl fun i _ => by ring

lemma self (a x : Fin m → K) : B a x x = ∑ i, a i * x i ^ 2 := by
  simp only [B, sq, mul_assoc]

lemma find (a : Fin m → K) (u : Fin n → Fin m → K) (h : n < m) :
    ∃ x : Fin m → K, x ≠ 0 ∧ ∀ i, B a (u i) x = 0 := by
  let f : (Fin m → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x i => B a (u i) x
      map_add' := by
        intro x y
        funext i
        simp [B, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext i
        simp only [B, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  by_contra! hn
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    obtain ⟨i, hi⟩ := hn x hne
    exact hi (congrFun (LinearMap.mem_ker.mp hx) i)
  have hm := LinearMap.finrank_le_finrank_of_injective hi
  simp at hm
  omega

def Gram (a : Fin m → K) (d : Fin n → K) (u : Fin n → Fin m → K) : Prop :=
  ∀ i j, B a (u i) (u j) = if i = j then d i else 0

lemma cons {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (hu : Gram a d u) {x : Fin m → K} {r : K} (hx : B a x x = r)
    (ho : ∀ i, B a (u i) x = 0) :
    Gram a (Fin.cons r d) (Fin.cons x u) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [hx]
  · next j => simp [symm a x, ho, (Fin.succ_ne_zero j).symm]
  · simp [ho]
  · simp [hu _ _]

lemma extra (a : Fin m → K) (ha : NoZero a) (u : Fin n → Fin m → K)
    (l : ℕ) (h : n + l ≤ m) :
    ∃ (d : Fin l → K) (w : Fin l → Fin m → K), (∀ j, d j ≠ 0) ∧ Gram a d w ∧
      ∀ i j, B a (u i) (w j) = 0 := by
  induction l with
  | zero =>
    exact ⟨0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ j => Fin.elim0 j⟩
  | succ l ih =>
    obtain ⟨d, w, hd, hw, ho⟩ := ih (by omega)
    obtain ⟨x, hx, hox⟩ := find a (Fin.append u w) (by omega)
    have hxu (i) : B a (u i) x = 0 := by simpa using hox (Fin.castAdd l i)
    have hxw (j) : B a (w j) x = 0 := by simpa using hox (Fin.natAdd n j)
    have hn : B a x x ≠ 0 := fun hz => hx (ha x ((self a x).symm.trans hz))
    refine ⟨Fin.cons (B a x x) d, Fin.cons x w, ?_, cons hw rfl hxw, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [hn, hd]
    · intro i j
      cases j using Fin.cases <;> simp [hxu, ho]

def extend {E : Type} [Field E] (f : K →+* E) (u : Fin n → Fin m → K) :=
  fun i => f ∘ u i

lemma map_B {E : Type} [Field E] (f : K →+* E) (a x y : Fin m → K) :
    B (f ∘ a) (f ∘ x) (f ∘ y) = f (B a x y) := by
  simp only [B, map_sum, map_mul, Function.comp_apply]

lemma Gram.map {E : Type} [Field E] (f : K →+* E)
    {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) : Gram (f ∘ a) (f ∘ d) (extend f u) := by
  intro i j
  unfold extend
  rw [map_B, h i j, apply_ite f, map_zero]
  rfl

def comb (u : Fin n → Fin m → K) (x : Fin n → K) : Fin m → K :=
  fun k => ∑ i, x i * u i k

lemma comb_right (a y : Fin m → K) (u : Fin n → Fin m → K) (x : Fin n → K) :
    B a y (comb u x) = ∑ i, x i * B a y (u i) := by
  simp only [B, comb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma row {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) (x : Fin n → K) (j : Fin n) :
    B a (u j) (comb u x) = x j * d j := by
  rw [comb_right]
  simp [h j, mul_ite]

lemma comb_zero {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) (hd : ∀ i, d i ≠ 0)
    (x : Fin n → K) (hx : comb u x = 0) : x = 0 := by
  funext j
  have hz := row h x j
  rw [hx] at hz
  exact (mul_eq_zero.mp (show x j * d j = 0 from hz.symm.trans (by simp [B]))).resolve_right (hd j)

lemma norm {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) (x : Fin n → K) :
    B a (comb u x) (comb u x) = B d x x := by
  rw [comb_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symm, row h]
  ring

lemma restrict_zero {a : Fin m → K} (ha : NoZero a)
    {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) (hd : ∀ i, d i ≠ 0)
    (x : Fin n → K) (hx : B d x x = 0) : x = 0 := by
  apply comb_zero h hd x
  apply ha
  rw [← self, norm h, hx]

lemma right_add (a x y z : Fin m → K) : B a x (y + z) = B a x y + B a x z := by
  simp [B, mul_add, Finset.sum_add_distrib]

end Five

open Five

end Nine

namespace Nine

open Polynomial
open scoped Polynomial

variable {K : Type} [Field K] {n : ℕ}

/-- The top coefficient is the original form evaluated on the top
coefficients of the coordinate polynomials. -/
private theorem cassels_top (a : Fin n → K) (ha : NoZero a)
    (r : Fin n → K[X]) (hr : r ≠ 0) :
    ∃ j, r j ≠ 0 ∧ (∀ i, (r i).natDegree ≤ (r j).natDegree) ∧
      (∑ i, C (a i) * r i ^ 2) ≠ 0 := by
  classical
  let T := Finset.univ.filter fun i => r i ≠ 0
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hr
  have ht : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨j, hj, hmax⟩ := T.exists_max_image (fun i => (r i).natDegree) ht
  let m := (r j).natDegree
  have hm (i) : (r i).natDegree ≤ m := by
    by_cases hi : r i = 0
    · simp [hi]
    · exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hn : r j ≠ 0 := (Finset.mem_filter.mp hj).2
  refine ⟨j, hn, hm, fun h => ?_⟩
  let z : Fin n → K := fun i => (r i).coeff m
  have coeff (i) : (C (a i) * r i ^ 2).coeff (2 * m) = a i * z i ^ 2 := by
    rw [coeff_C_mul]
    rcases (hm i).lt_or_eq with hi | hi
    · have hs : (r i ^ 2).natDegree < 2 * m := natDegree_pow_le.trans_lt (by omega)
      simp [z, coeff_eq_zero_of_natDegree_lt hi, coeff_eq_zero_of_natDegree_lt hs]
    · simp only [z, ← hi, coeff_pow_mul_natDegree, coeff_natDegree]
  have hz : z = 0 := ha z (by
    have he := congrArg (fun p : K[X] => p.coeff (2 * m)) h
    simpa only [finsetSum_coeff, coeff, coeff_zero] using he)
  exact (leadingCoeff_ne_zero.mpr hn) (congrFun hz j)

private theorem cassels_linear {A : Type} [CommRing A] (w u r : Fin n → A) (s t : A) :
    (∑ i, w i * (s * u i + t * r i) ^ 2) =
      s ^ 2 * (∑ i, w i * u i ^ 2) + 2 * s * t * (∑ i, w i * u i * r i) +
        t ^ 2 * (∑ i, w i * r i ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Reflection in the remainder vector, with denominators cleared. -/
private theorem cassels_descent (a : Fin n → K) (ha : NoZero a)
    (f d : K[X]) (hd : d ≠ 0) (x : Fin n → K[X])
    (hx : (∑ i, C (a i) * x i ^ 2) = d ^ 2 * f) :
    ∃ y : Fin n → K[X], (∑ i, C (a i) * y i ^ 2) = f := by
  induction d using WellFounded.induction (measure (fun p : K[X] => p.natDegree)).wf
      generalizing x with
  | h d ih =>
    let u (i) := x i / d
    let r (i) := x i % d
    let A := ∑ i, C (a i) * u i ^ 2
    let B := ∑ i, C (a i) * u i * r i
    let R := ∑ i, C (a i) * r i ^ 2
    have hq : d ^ 2 * A + 2 * d * B + R = d ^ 2 * f := by
      have he := cassels_linear (fun i => C (a i)) u r d 1
      simp only [u, r, one_mul, mul_one, one_pow, EuclideanDomain.div_add_mod] at he
      exact he.symm.trans hx
    by_cases hr : r = 0
    · refine ⟨u, mul_left_cancel₀ (pow_ne_zero 2 hd) ?_⟩
      simpa [A, B, R, hr] using hq
    let t := f - A
    let s := d * t - 2 * B
    have hs : R = d * s := by
      dsimp only [s, t]
      linear_combination hq
    obtain ⟨j, hj, hm, hR⟩ := cassels_top a ha r hr
    have hs0 : s ≠ 0 := fun h => hR (by rw [show (∑ i, C (a i) * r i ^ 2) = d * s from hs,
      h, mul_zero])
    have hjd : (r j).natDegree < d.natDegree := by
      have hlt : (r j).degree < d.degree := Polynomial.degree_mod_lt (x j) hd
      rwa [degree_eq_natDegree hj, degree_eq_natDegree hd, Nat.cast_lt] at hlt
    have hbound : R.natDegree ≤ 2 * (r j).natDegree := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le _ (hm i))
    rw [hs, natDegree_mul hd hs0] at hbound
    have hsd : s.natDegree < d.natDegree := by omega
    refine ih s hsd hs0 (fun i => s * u i + -t * r i) ?_
    rw [cassels_linear (fun i => C (a i)) u r s (-t)]
    change s ^ 2 * A + 2 * s * -t * B + (-t) ^ 2 * R = s ^ 2 * f
    rw [hs]
    dsimp only [s, t]
    ring

/-- The Cassels-Pfister theorem in one variable. A polynomial represented
over the rational function field by an anisotropic diagonal form is already
represented by a polynomial vector. -/
theorem cassels_pfister (a : Fin n → K) (ha : NoZero a) (f : K[X]) (x : Fin n → RatFunc K)
    (hx : (∑ i, algebraMap K (RatFunc K) (a i) * x i ^ 2) = algebraMap K[X] (RatFunc K) f) :
    ∃ y : Fin n → K[X], (∑ i, C (a i) * y i ^ 2) = f := by
  classical
  let S := nonZeroDivisors K[X]
  let D := IsLocalization.commonDenom S Finset.univ x
  let d : K[X] := D
  let v := fun i => IsLocalization.integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero D.2
  let j := algebraMap K[X] (RatFunc K)
  have hv (i) : j (v i) = j d * x i := by
    simpa only [v, j, d, D, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hc (c : K) : j (C c) = algebraMap K (RatFunc K) c := by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    rfl
  refine cassels_descent a ha f d hd v ?_
  apply RatFunc.algebraMap_injective K
  change j _ = j _
  simp only [map_sum, map_mul, map_pow, hc, hv]
  rw [← show (∑ i, algebraMap K (RatFunc K) (a i) * x i ^ 2) = j f from hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Nine

namespace Nine

open Polynomial

private lemma square_constant_linear {K : Type} [Field K] (p : K[X]) :
    (p ^ 2).coeff 0 = p.coeff 0 ^ 2 ∧
      (p ^ 2).coeff 1 = 2 * p.coeff 1 * p.coeff 0 := by
  have h (m : ℕ) : (p ^ 2).coeff m = ∑ k ∈ Finset.range m.succ,
      p.coeff k * p.coeff (m - k) := by
    rw [sq, coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => p.coeff i * p.coeff j) m
  rw [h, h]
  simp [Finset.sum_range_succ, sq]
  ring

/-- The two coefficient vectors of a polynomial representation of
`c X² + d` have the prescribed norms and are orthogonal. -/
theorem cassels_degree {K : Type} [Field K] [NeZero (2 : K)] {n : ℕ}
    (a : Fin n → K) (ha : NoZero a) (c d : K) (T : Fin n → K[X])
    (h : (∑ i, C (a i) * T i ^ 2) = C c * X ^ 2 + C d) :
    ∃ x y : Fin n → K, (∑ i, a i * x i ^ 2) = c ∧
      (∑ i, a i * y i ^ 2) = d ∧ (∑ i, a i * x i * y i) = 0 := by
  have coeffs (m : ℕ) : (∑ i, a i * (T i ^ 2).coeff m) =
      (if m = 2 then c else 0) + (if m = 0 then d else 0) := by
    have he := congrArg (fun p : K[X] => p.coeff m) h
    rw [finsetSum_coeff, coeff_add, coeff_C_mul_X_pow, coeff_C] at he
    simpa only [coeff_C_mul] using he
  have low (j : Fin n) : (T j).natDegree ≤ 1 := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨j, Finset.mem_univ j⟩ (fun i => (T i).natDegree)
    have top (i : Fin n) : (T i).natDegree ≤ (T k).natDegree :=
      hk ▸ Finset.le_sup (f := fun t => (T t).natDegree) (Finset.mem_univ i)
    by_contra! hdeg
    have lt : 1 < (T k).natDegree := hdeg.trans_le (top j)
    have he := coeffs (2 * (T k).natDegree)
    rw [if_neg (by omega), if_neg (by omega), add_zero] at he
    have he' : (∑ i, a i * (T i).coeff (T k).natDegree ^ 2) = 0 := by
      rw [← he]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun z => a i * z) (coeff_pow_of_natDegree_le (top i)).symm
    have hz := congrFun (ha (fun i => (T i).coeff (T k).natDegree) he') k
    change (T k).coeff (T k).natDegree = 0 at hz
    rw [coeff_natDegree, leadingCoeff_eq_zero] at hz
    simp [hz] at lt
  refine ⟨fun i => (T i).coeff 1, fun i => (T i).coeff 0, ?_, ?_, ?_⟩
  · calc
      _ = ∑ i, a i * (T i ^ 2).coeff 2 := Finset.sum_congr rfl fun i _ =>
        congrArg (fun z => a i * z) (coeff_pow_of_natDegree_le (m := 2) (low i)).symm
      _ = c := by simpa using coeffs 2
  · calc
      _ = ∑ i, a i * (T i ^ 2).coeff 0 := Finset.sum_congr rfl fun i _ =>
        congrArg (fun z => a i * z) (square_constant_linear _).1.symm
      _ = d := by simpa using coeffs 0
  · apply mul_left_cancel₀ (NeZero.ne (2 : K))
    rw [mul_zero, Finset.mul_sum]
    calc
      _ = ∑ i, a i * (T i ^ 2).coeff 1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(square_constant_linear _).2]
        ring
      _ = 0 := by simpa using coeffs 1

end Nine

namespace Nine

/-- Move variable zero to the outer rational function field and move the
remaining variables into the field of coefficients. -/
theorem cassels_var (K : Type) [Field K] (m : ℕ) :
    let R := MvPolynomial (Fin (m+1)) K
    let S := MvPolynomial (Fin m) K
    let L := FractionRing S
    ∃ f : FractionRing R →+* RatFunc L,
      (∀ c : K, f (algebraMap K (FractionRing R) c) = RatFunc.C (algebraMap K L c)) ∧
      f (algebraMap R (FractionRing R) (MvPolynomial.X 0)) = RatFunc.X ∧
      ∀ i : Fin m, f (algebraMap R (FractionRing R) (MvPolynomial.X i.succ)) =
        RatFunc.C (algebraMap S L (MvPolynomial.X i)) := by
  intro R S L
  let e : R ≃ₐ[K] Polynomial S := MvPolynomial.finSuccEquiv K m
  let j : Polynomial S →+* Polynomial L := Polynomial.mapRingHom (algebraMap S L)
  let g : R →+* RatFunc L := (algebraMap (Polynomial L) (RatFunc L)).comp
    (j.comp e.toAlgHom.toRingHom)
  have hj : Function.Injective j :=
    Polynomial.map_injective _ (IsFractionRing.injective S L)
  have hg : Function.Injective g :=
    (RatFunc.algebraMap_injective L).comp (hj.comp e.injective)
  refine ⟨IsFractionRing.lift hg, fun c => ?_, ?_, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply K R (FractionRing R), IsFractionRing.lift_algebraMap]
    change algebraMap (Polynomial L) (RatFunc L)
      ((e (algebraMap K R c)).map (algebraMap S L)) = _
    rw [e.commutes, IsScalarTower.algebraMap_apply K S L]
    change algebraMap (Polynomial L) (RatFunc L)
      ((Polynomial.C (algebraMap K S c)).map (algebraMap S L)) = _
    rw [Polynomial.map_C, RatFunc.algebraMap_C]
  · rw [IsFractionRing.lift_algebraMap]
    change algebraMap (Polynomial L) (RatFunc L)
      (((MvPolynomial.finSuccEquiv K m) (MvPolynomial.X 0)).map (algebraMap S L)) = _
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, RatFunc.algebraMap_X]
  · rw [IsFractionRing.lift_algebraMap]
    change algebraMap (Polynomial L) (RatFunc L)
      (((MvPolynomial.finSuccEquiv K m) (MvPolynomial.X i.succ)).map (algebraMap S L)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, RatFunc.algebraMap_C]

end Nine

namespace Nine

/-- A diagonal form representing a constant over a rational function field
already represents it over the infinite field of constants. -/
theorem descend_value {K : Type} [Field K] [Infinite K] {m n : ℕ} (a : Fin n → K) (c : K) :
    let L := FractionRing (MvPolynomial (Fin m) K)
    ∀ x : Fin n → L, (∑ i, algebraMap K L (a i) * x i ^ 2) = algebraMap K L c →
      ∃ y : Fin n → K, (∑ i, a i * y i ^ 2) = c := by
  classical
  intro L x h
  let R := MvPolynomial (Fin m) K
  let S := nonZeroDivisors R
  let D := IsLocalization.commonDenom S Finset.univ x
  let d : R := D
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero D.2
  let numer := fun i : Fin n =>
    IsLocalization.integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hn (i : Fin n) : algebraMap R L (numer i) = algebraMap R L d * x i := by
    simpa only [numer, d, D, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hC (k : K) : algebraMap R L (MvPolynomial.C k) = algebraMap K L k := by
    rw [IsScalarTower.algebraMap_apply K R L]
    rfl
  have hp : (∑ i, MvPolynomial.C (a i) * numer i ^ 2) = MvPolynomial.C c * d ^ 2 := by
    apply IsFractionRing.injective R L
    simp only [map_sum, map_mul, map_pow, hn, hC]
    rw [← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨r, hr⟩ : ∃ r : Fin m → K, MvPolynomial.eval r d ≠ 0 := by
    by_contra! he
    exact hd (MvPolynomial.funext fun r => (he r).trans (map_zero _).symm)
  have he := congrArg (MvPolynomial.eval r) hp
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C] at he
  refine ⟨fun i => MvPolynomial.eval r (numer i) / MvPolynomial.eval r d, ?_⟩
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, he]
  exact mul_div_cancel_right₀ c (pow_ne_zero _ hr)

end Nine

namespace Nine

open Five

private lemma frame_surjective {K : Type} [Field K] {m : ℕ} {a d : Fin m → K}
    {u : Fin m → Fin m → K} (hu : Gram a d u) (hd : ∀ i, d i ≠ 0) :
    Function.Surjective (comb u) := by
  let T : (Fin m → K) →ₗ[K] (Fin m → K) :=
    { toFun := comb u
      map_add' := by
        intro x y
        funext i
        simp [comb, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext i
        simp [comb, Finset.mul_sum, mul_assoc] }
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact comb_zero hu hd x (LinearMap.mem_ker.mp hx)
  exact LinearMap.surjective_of_injective hT

/-- The complement has an anisotropic diagonal form over the original
field. The same diagonal coefficients work over every extension. -/
theorem diagonal_complement_frame {K : Type} [Field K] {n : ℕ} (a : Fin (n+1) → K)
    (ha : NoZero a) (x : Fin (n+1) → K) (hx : (∑ i, a i * x i ^ 2) ≠ 0) :
    ∃ d : Fin n → K, NoZero d ∧ (∃ u, Gram a d u ∧ ∀ i, B a (u i) x = 0) ∧
      ∀ (E : Type) [Field E] (f : K →+* E) (v : Fin (n+1) → E),
        (∑ i, f (a i) * f (x i) * v i) = 0 →
          ∃ w : Fin n → E, (∑ i, f (d i) * w i ^ 2) = ∑ i, f (a i) * v i ^ 2 := by
  obtain ⟨d, u, hd, hu, ho⟩ := extra a ha (fun _ : Fin 1 => x) n (by omega)
  have ho' (j) : B a (u j) x = 0 := (Five.symm _ _ _).trans (ho 0 j)
  let D : Fin (n+1) → K := Fin.cons (B a x x) d
  let U : Fin (n+1) → Fin (n+1) → K := Fin.cons x u
  have hU : Gram a D U := cons hu rfl ho'
  have hD (i) : D i ≠ 0 := by
    cases i using Fin.cases <;> simp only [D, Fin.cons_zero, Fin.cons_succ]
    · rwa [Five.self]
    · exact hd _
  refine ⟨d, fun w hw => restrict_zero ha hu hd w ((Five.self _ _).trans hw), ⟨u, hu, ho'⟩, ?_⟩
  intro E _ f v hv
  have hn (i) : (f ∘ D) i ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hD i)
  obtain ⟨y, hy⟩ := frame_surjective (hU.map f) hn v
  have h0 : y 0 = 0 := by
    have he := row (hU.map f) y 0
    rw [hy, show extend f U 0 = f ∘ x by simp [extend, U]] at he
    exact (mul_eq_zero.mp (he.symm.trans hv)).resolve_right (hn 0)
  refine ⟨fun i => y i.succ, ?_⟩
  have hnorm := Five.norm (hU.map f) y
  rw [hy, Five.self, Five.self, Fin.sum_univ_succ (f := fun i => (f ∘ D) i * y i ^ 2)] at hnorm
  simpa only [Function.comp_apply, D, Fin.cons_succ, h0, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add] using hnorm.symm

end Nine

namespace Nine

/-- If two vectors have equal norms, reflection sends one to the other
and transports any orthogonal vector without changing its norm. -/
theorem match_value {K : Type} [Field K] {n : ℕ} (a : Fin n → K) (ha : NoZero a)
    (x y v : Fin n → K) (h : (∑ i, a i * x i ^ 2) = ∑ i, a i * y i ^ 2)
    (hv : (∑ i, a i * x i * v i) = 0) :
    ∃ w : Fin n → K, (∑ i, a i * y i * w i) = 0 ∧
      (∑ i, a i * w i ^ 2) = ∑ i, a i * v i ^ 2 := by
  by_cases he : x = y
  · exact ⟨v, he ▸ hv, rfl⟩
  let u := x - y
  let r := ∑ i, a i * u i ^ 2
  let s := ∑ i, a i * y i * v i
  have hr : r ≠ 0 := fun hz => he (sub_eq_zero.mp (ha u hz))
  have ht : 2 * (∑ i, a i * y i * u i) = -r := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← sub_eq_zero.mpr h]
    simp only [r, u, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hu : (∑ i, a i * u i * v i) = -s := by
    simp only [u, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, hv, zero_sub, s]
  let t := 2*s/r
  refine ⟨fun i => v i + t * u i, ?_, ?_⟩
  · calc
      _ = s + s/r * (2 * ∑ i, a i * y i * u i) := by
        change _ = (∑ i, a i * y i * v i) + s/r * (2 * ∑ i, a i * y i * u i)
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold t; field_simp
      _ = 0 := by rw [ht]; field_simp; ring
  · calc
      _ = (∑ i, a i * v i ^ 2) + 2*t * (∑ i, a i * u i * v i) + t^2*r := by
        simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hu]; unfold t; field_simp; ring

end Nine

namespace Nine

def octWeights {K : Type} [Field K] (a b c : K) : Fin 8 → K :=
  ![1, a, b, a*b, c, a*c, b*c, a*b*c]

theorem octWeights_map {K L : Type} [Field K] [Field L] (f : K →+* L) (a b c : K) :
    octWeights (f a) (f b) (f c) = f ∘ octWeights a b c := by
  funext i
  fin_cases i <;> simp [octWeights]

end Nine

namespace Nine

open CliffordAlgebra

/-- Pair an even element with an even element shifted by an invertible vector.
The grade involution separates the two summands. -/
private theorem even_pair_injective {K : Type} [Field K] [NeZero (2 : K)]
    {V : Type} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (v : V) (hv : Q v ≠ 0) :
    ∃ T : (even Q × even Q) →ₗ[K] CliffordAlgebra Q, Function.Injective T := by
  let T : (even Q × even Q) →ₗ[K] CliffordAlgebra Q :=
    { toFun := fun p => p.1.val + ι Q v * p.2.val
      map_add' := by
        rintro ⟨x, y⟩ ⟨z, w⟩
        change (x.val + z.val) + ι Q v * (y.val + w.val) =
          (x.val + ι Q v * y.val) + (z.val + ι Q v * w.val)
        rw [mul_add, add_add_add_comm]
      map_smul' := by
        rintro a ⟨x, y⟩
        change a • x.val + ι Q v * (a • y.val) = a • (x.val + ι Q v * y.val)
        rw [smul_add, mul_smul_comm] }
  refine ⟨T, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, y⟩ h
  have hxy : x.val + ι Q v * y.val = 0 := LinearMap.mem_ker.mp h
  have hx' : involute x.val = x.val := involute_eq_of_mem_even x.2
  have hy' : involute y.val = y.val := involute_eq_of_mem_even y.2
  have hrev := congrArg involute hxy
  rw [map_add, hx', map_mul, involute_ι, hy', neg_mul, map_zero] at hrev
  have hx : x.val = 0 := by
    have h2 : (2 : K) • x.val = 0 := by
      rw [two_smul K, ← add_zero (x.val + x.val), ← add_neg_cancel (ι Q v * y.val),
        add_add_add_comm, hxy, hrev, zero_add, add_neg_cancel]
    exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne _)
  rw [hx, zero_add] at hxy
  have hy : y.val = 0 := by
    have hq : Q v • y.val = 0 := by
      rw [Algebra.smul_def, ← ι_sq_scalar Q v, mul_assoc, hxy, mul_zero]
    exact (smul_eq_zero.mp hq).resolve_left hv
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

/-- A nondegenerate diagonal nine-form has even Clifford dimension at most 256. -/
theorem even_bound {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K)
    (ha : ∀ i, a i ≠ 0) :
    Module.finrank K (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) ≤ 256 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let Q := QuadraticMap.weightedSumSquares K a
  let b := ((Pi.basisFun K (Fin 9)).ExteriorAlgebra).map (equivExterior Q).symm
  have hfull : Module.finrank K (CliffordAlgebra Q) = 512 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_finset, Fintype.card_fin]
    decide
  have _ : Module.Finite K (CliffordAlgebra Q) := Module.finite_of_finrank_pos
    (hfull.symm ▸ (by decide : (0 : ℕ) < 512))
  have hv : Q (Pi.single 0 1) ≠ 0 := by
    simpa [Q, QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite] using ha 0
  obtain ⟨T, hT⟩ := even_pair_injective Q _ hv
  have h := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_prod, hfull] at h
  change Module.finrank K (even Q) ≤ 256
  omega

end Nine

namespace Nine

open KaplanskyIndex

/-- In the full-dimensional case any element commuting with the generators
of the Clifford frame is a scalar. -/
theorem commutant_even {K A : Type} [Field K] [NeZero (2 : K)] [Ring A]
    [Nontrivial A] [Algebra K A] [FiniteDimensional K A] {n : ℕ}
    (heven : n % 2 = 0) (hd : Module.finrank K A ≤ 2^n)
    (g : Fin n → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * (g j : A) = -((g j : A) * (g i : A)))
    (x : A) (hx : ∀ i, x * (g i : A) = (g i : A) * x) :
    ∃ c : K, x = algebraMap K A c := by
  classical
  let I := Fin n
  have ev : Fintype.card I % 2 = 0 := by simpa [I] using heven
  let flip (k : I) (l : List (I)) := l.foldr (fun j b => if j = k then b else !b) false
  let letters (m : Finset I) := m.toList
  let word (l : List (I)) := (l.map g).prod
  have move (k : I) (l : List (I)) :
      (g k : A) * (word l : A) = if flip k l then -((word l : A) * (g k : A))
        else (word l : A) * (g k : A) := by
    induction l with
    | nil => simp [flip,word]
    | cons j l ih =>
      change (g k : A) * ((g j : A) * (word l : A)) = _
      have split : flip k (j::l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change (g k : A) * ((g j : A) * (word l : A)) = if _ then
        -((g j : A) * (word l : A) * (g k : A)) else (g j : A) * (word l : A) * (g k : A)
      by_cases eq : j = k
      · subst j
        calc
          _ = (g k : A) * (if flip k l then -((word l : A) * (g k : A))
                  else (word l : A) * (g k : A)) := congrArg (fun z : A => (g k : A) * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc,anti k j (Ne.symm eq),neg_mul,mul_assoc,ih]
        cases flip k l <;> simp [eq,mul_assoc]
  let v (m : Finset I) : A := word (letters m)
  let T (k : I) : A →ₗ[K] A := {
    toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
    map_add' := fun _ _ => by simp [mul_add,add_mul]
    map_smul' := fun r x => by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  }
  let χ (m : Finset I) (k : I) : K := if flip k (letters m) then -1 else 1
  have eig (m : Finset I) (k : I) : T k (v m) = χ m k • v m := by
    change ((g k : A) * (word _ : A)) * ((g k)⁻¹ : Aˣ) = _
    rw [move]
    cases h : flip k (letters m) <;> simp [χ,v,h,mul_assoc,neg_mul]
  have count (k : I) (l : List I) :
      (if flip k l then 1 else 0 : ℕ) = l.countP (fun j => decide (j ≠ k)) % 2 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if (if j = k then flip k l else !flip k l) then 1 else 0) = _
      by_cases e : j = k
      · simp [e,ih]
      · cases h : flip k l <;> simp [e,h] at ih ⊢ <;> omega
  have erase (k : I) (m : Finset I) : (if flip k (letters m) then 1 else 0 : ℕ) =
      (m.erase k).card % 2 := by
    rw [count]
    have c := m.nodup_toList.card_eq_countP (P := fun j => j ≠ k)
    rw [Finset.toList_toFinset,Finset.filter_ne'] at c
    exact congrArg (· % 2) c.symm
  have sep {a b : Finset I} (ne : a ≠ b) : ∃ k, χ a k ≠ χ b k := by
    by_contra! same
    have flags : (fun k => flip k (letters a)) = (fun k => flip k (letters b)) := by
      funext k
      have eq := same k
      have diff : (-1 : K) ≠ 1 := by
        intro bad
        exact NeZero.ne (2 : K) (by linear_combination -bad)
      cases ha : flip k (letters a) <;> cases hb : flip k (letters b)
      · rfl
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq))
      · rfl
    apply ne (even_erasure_parity_injective ev ?_)
    funext k
    change (a.erase k).card % 2 = (b.erase k).card % 2
    rw [← erase k a,← erase k b]
    exact congrArg (fun t : Bool => if t then 1 else 0) (congrFun flags k)
  have indep := independent_of_profiles v (fun m => (word (letters m)).ne_zero) T χ eig sep
  have hcard : Fintype.card (Finset I) = Module.finrank K A :=
    le_antisymm indep.fintype_card_le_finrank (by simpa [I] using hd)
  have hx' : x ∈ Submodule.span K (Set.range v) := by
    rw [indep.span_eq_top_of_card_eq_finrank' hcard]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
  have fixed (k : I) : T k x = x := by
    change (g k : A) * x * ((g k)⁻¹ : Aˣ) = x
    rw [← hx, mul_assoc, Units.mul_inv, mul_one]
  have trivial (k : I) : χ ∅ k = 1 := by simp [χ, letters, flip]
  have vanish (m : Finset I) (hm : m ≠ ∅) : c m = 0 := by
    obtain ⟨k, hk⟩ := sep hm
    rw [trivial] at hk
    have hz : ∑ s, (c s * (χ s k - 1)) • v s = 0 := by
      have he := congrArg (T k) hc
      simp only [map_sum, map_smul, eig, smul_smul, fixed] at he
      simp only [mul_sub, mul_one, sub_smul, Finset.sum_sub_distrib, he, hc, sub_self]
    have he := linearIndependent_iff'.mp indep Finset.univ _ hz m (Finset.mem_univ m)
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hk)
  refine ⟨c ∅, ?_⟩
  rw [← hc, Finset.sum_eq_single ∅]
  · simp [v, word, letters, Algebra.smul_def]
  · exact fun m _ hm => by rw [vanish _ hm, zero_smul]
  · simp

end Nine

namespace Nine

open KaplanskyIndex

/-- Every nontrivial quotient inherits the eight anticommuting units.
The same dimension bound on the quotient forces its kernel to be zero. -/
theorem simple_eight {K A : Type} [Field K] [NeZero (2 : K)] [Ring A]
    [Nontrivial A] [Algebra K A] [FiniteDimensional K A] (hd : Module.finrank K A ≤ 256)
    (g : Fin 8 → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * (g j : A) = -((g j : A) * (g i : A))) :
    IsSimpleRing A ∧ Module.finrank K A = 256 := by
  have ev : Fintype.card (Fin 8) % 2 = 0 := by simp
  have hdim : Module.finrank K A = 256 := by
    apply le_antisymm hd
    simpa using pow_card_le_finrank_of_anticommuting (K := K) ev g anti
  refine ⟨isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, ?_⟩, hdim⟩
  intro I instI
  by_cases hI : I = ⊤
  · exact Or.inr hI
  left
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let f := Ideal.Quotient.mkₐ K I
  have hf : Function.Surjective f.toLinearMap := Ideal.Quotient.mk_surjective
  have _ : FiniteDimensional K (A ⧸ I) := Module.Finite.of_surjective f.toLinearMap hf
  let u (i : Fin 8) := Units.map f.toMonoidHom (g i)
  have hu (i j) (h : i ≠ j) :
      (u i : A ⧸ I) * u j = -(u j * (u i : A ⧸ I)) := by
    change f (g i) * f (g j) = -(f (g j) * f (g i))
    rw [← map_mul, anti _ _ h, map_neg, map_mul]
  have hq : 256 ≤ Module.finrank K (A ⧸ I) := by
    simpa using pow_card_le_finrank_of_anticommuting (K := K) ev u hu
  have hsame : Module.finrank K A = Module.finrank K (A ⧸ I) :=
    le_antisymm (hd.trans hq) (LinearMap.finrank_le_finrank_of_surjective hf)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hsame).mpr hf
  apply le_antisymm _ bot_le
  intro x hx
  have hx0 : f.toLinearMap x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact show x = 0 from inj (hx0.trans (map_zero _).symm)

end Nine

namespace Nine

open CliffordAlgebra

/-- Multiplying the last eight orthogonal generators by the first places them
in the even algebra and preserves pairwise anticommutation. -/
theorem even_generators {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K)
    (ha : ∀ i, a i ≠ 0) :
    let A := CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)
    ∃ g : Fin 8 → Aˣ, ∀ i j, i ≠ j →
      (g i : A) * (g j : A) = -((g j : A) * (g i : A)) := by
  intro A
  let Q := QuadraticMap.weightedSumSquares K a
  let e : Fin 9 → Fin 9 → K := fun i => Pi.single i 1
  have hq (i) : Q (e i) = a i := by
    simp [Q, e, QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite]
  have ho (i j : Fin 9) (hne : i ≠ j) : Q.IsOrtho (e i) (e j) := by
    rw [QuadraticMap.isOrtho_def]
    simp only [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k = i
    · subst k
      simp [e, hne]
    · simp [e, h]
  let u : Fin 8 → A := fun i => (CliffordAlgebra.even.ι Q).bilin (e 0) (e i.succ)
  have hprod (i j : Fin 8) : (u i * u j).val =
      -(algebraMap K (CliffordAlgebra Q) (a 0) * (ι Q (e i.succ) * ι Q (e j.succ))) := by
    change ι Q (e 0) * ι Q (e i.succ) * (ι Q (e 0) * ι Q (e j.succ)) = _
    rw [mul_ι_mul_ι_mul_comm_of_isOrtho _ (ho _ _ (Fin.succ_ne_zero i)) _,
      ι_sq_scalar, hq]
  let d (i : Fin 8) := -(a 0 * a i.succ)
  have hd (i) : d i ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (ha _) (ha _))
  have hu (i) : u i * u i = algebraMap K A (d i) := by
    apply Subtype.ext
    rw [hprod, ι_sq_scalar, hq, ← map_mul, ← map_neg]
    rfl
  have hunit (i) : (d i)⁻¹ • (u i * u i) = 1 := by
    rw [hu, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ (hd i), map_one]
  let g (i : Fin 8) : Aˣ :=
    ⟨u i, (d i)⁻¹ • u i, by rw [mul_smul_comm, hunit], by rw [smul_mul_assoc, hunit]⟩
  refine ⟨g, fun i j hij => ?_⟩
  change u i * u j = -(u j * u i)
  apply Subtype.ext
  change (u i * u j).val = -(u j * u i).val
  rw [hprod, hprod, ι_mul_ι_comm_of_isOrtho (ho _ _ ((Fin.succ_injective 8).ne hij)),
    mul_neg]

end Nine

namespace Nine

open CliffordAlgebra

/-- If a nine-form has an isotropic vector x, multiplying it on either side
by the first coordinate vector gives two elements of the even algebra with zero product. -/
theorem aniso_of_even_domain {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K)
    (ha : ∀ i, a i ≠ 0)
    [NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a))] :
    NoZero a := by
  let _ := invertibleOfNonzero (two_ne_zero' K)
  let q := QuadraticMap.weightedSumSquares K a
  let w : Fin 9 → K := Pi.single 0 1
  have hw : q w = a 0 := by
    simp [q, w, Pi.single_apply]
  have hu : IsUnit (ι q w) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [sq, ι_sq_scalar, hw]
    exact (isUnit_iff_ne_zero.mpr (ha 0)).map (algebraMap K (CliffordAlgebra q))
  intro x hx
  have hq : q x = 0 := by
    simpa only [q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
  let u : even q := (even.ι q).bilin w x
  let v : even q := (even.ι q).bilin x w
  have hzero : u * v = 0 := by
    apply Subtype.ext
    change ι q w * ι q x * (ι q x * ι q w) = 0
    rw [mul_assoc, ← mul_assoc (ι q x), ι_sq_scalar, hq, map_zero, zero_mul, mul_zero]
  have hi : ι q x = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact hu.mul_right_eq_zero.mp (congrArg Subtype.val h)
    · exact hu.mul_left_eq_zero.mp (congrArg Subtype.val h)
  funext i
  let f : Module.Dual K (Fin 9 → K) := LinearMap.proj i
  have hc := contractLeft_ι q f x
  rw [hi, map_zero] at hc
  exact (map_eq_zero_iff _ (algebraMap K (CliffordAlgebra q)).injective).mp hc.symm

end Nine

namespace Nine

private def swaps : ℕ → ℕ
  | 0 => 0
  | n+1 => n + swaps n

/-- The product of nine generators commutes with each generator, and
its square is the product of their squares, since there are 36 swaps. -/
theorem volume_prod {K A : Type} [Field K] [Ring A] [Algebra K A]
    (w : Fin 9 → K) (g : Fin 9 → A) (hs : ∀ i, g i ^ 2 = algebraMap K A (w i))
    (ha : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    let v := ((Finset.univ : Finset (Fin 9)).toList.map g).prod
    v ^ 2 = algebraMap K A (∏ i, w i) ∧ ∀ i, v * g i = g i * v := by
  classical
  let word (l : List (Fin 9)) := (l.map g).prod
  let count (k : Fin 9) (l : List (Fin 9)) := l.countP (fun i => decide (i ≠ k))
  have move (k : Fin 9) (l : List (Fin 9)) :
      g k * word l = (-1 : K) ^ count k l • (word l * g k) := by
    induction l with
    | nil => simp [word, count]
    | cons j l ih =>
      have eq : word (j::l) = g j * word l := rfl
      rw [eq, ← mul_assoc]
      by_cases h : j = k
      · subst j
        have e : count k (k::l) = count k l := by simp [count]
        rw [e, mul_assoc, mul_assoc, ih, Algebra.mul_smul_comm]
      · have e : count k (j::l) = count k l + 1 := by simp [count, h]
        rw [e, ha k j (Ne.symm h), neg_mul, mul_assoc, ih, Algebra.mul_smul_comm, pow_succ,
          mul_neg_one, neg_smul, mul_assoc]
  have square (l : List (Fin 9)) (hl : l.Nodup) :
      word l * word l = (-1 : K) ^ swaps l.length • algebraMap K A (l.map w).prod := by
    induction l with
    | nil => simp [word, swaps]
    | cons j l ih =>
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl
      have hc : count j l = l.length :=
        List.countP_eq_length.mpr (fun i hi => by simpa using (show i ≠ j from
          fun h => hn (h ▸ hi)))
      have mv : word l * g j = (-1 : K) ^ l.length • (g j * word l) := by
        rw [move, hc, smul_smul, ← pow_add, ← two_mul, pow_mul]
        simp
      have eq : word (j::l) = g j * word l := rfl
      rw [eq, mul_assoc, ← mul_assoc (word l), mv, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, mul_assoc (g j) (word l), ← mul_assoc,
        ← sq, hs, ih hd, Algebra.mul_smul_comm, smul_smul, ← pow_add,
        List.length_cons, swaps, List.map_cons, List.prod_cons, map_mul]
  let S := (Finset.univ : Finset (Fin 9))
  refine ⟨?_, ?_⟩
  · rw [sq, square _ S.nodup_toList, Finset.prod_map_toList, Finset.length_toList]
    have he : swaps S.card = 36 := by rw [show S.card = 9 by simp [S]]; rfl
    rw [he, neg_one_pow_eq_pow_mod_two]
    change (-1 : K) ^ 0 • _ = _
    rw [pow_zero, one_smul]
  · intro i
    have c := S.nodup_toList.card_eq_countP (P := fun j => j ≠ i)
    rw [Finset.toList_toFinset, Finset.filter_ne', Finset.card_erase_of_mem
      (show i ∈ S from Finset.mem_univ i), show S.card = 9 by simp [S]] at c
    have hc : count i S.toList = 8 := c.symm
    rw [move, hc, neg_one_pow_eq_pow_mod_two]
    change _ = (-1 : K) ^ 0 • _
    rw [pow_zero, one_smul]

end Nine

namespace Nine

open scoped TensorProduct
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

abbrev EvenAlg {K : Type} [Field K] (a : Fin 9 → K) :=
  CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)

theorem even_finite {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K) :
    FiniteDimensional K (EvenAlg a) := by
  let _ := invertibleOfNonzero (two_ne_zero' K)
  let b := (Pi.basisFun K (Fin 9)).ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior (QuadraticMap.weightedSumSquares K a)).symm
  let _ := Module.Finite.of_basis b
  infer_instance

theorem even_simple {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) :
    IsSimpleRing (EvenAlg a) ∧ Module.finrank K (EvenAlg a) = 256 := by
  let _ := invertibleOfNonzero (two_ne_zero' K)
  have _ := even_finite a
  obtain ⟨g, hg⟩ := even_generators a ha
  exact simple_eight (even_bound a ha) g hg

end Nine

namespace Nine

open scoped TensorProduct

/-- Scalar extension commutes with matrices of any finite size. -/
private noncomputable def extend_matrix_fin {K E D : Type} [Field K] [Field E] [Algebra K E]
    [Ring D] [Algebra K D] {n : ℕ} :
    (E ⊗[K] Matrix (Fin n) (Fin n) D) ≃ₐ[E] Matrix (Fin n) (Fin n) (E ⊗[K] D) :=
  (Algebra.TensorProduct.congr (Matrix.uniqueAlgEquiv (m := Unit) (A := E) (R := E)).symm
    (AlgEquiv.refl (R := K) (A₁ := Matrix (Fin n) (Fin n) D))).trans
    ((Matrix.kroneckerTMulAlgEquiv Unit (Fin n) K E E D).trans
      (Matrix.reindexAlgEquiv E _ (Equiv.punitProd (Fin n))))

/-- When the even Clifford algebra is a two-by-two matrix algebra over a
division algebra of dimension 64, the presentation persists on the quadric. -/
theorem lower_index {K A D : Type} [Field K] [NeZero (2 : K)] [Ring A] [Algebra K A]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (hd : Module.finrank K D = 64)
    (e : A ≃ₐ[K] Matrix (Fin 2) (Fin 2) D) (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0)
    [Fact (∀ r, r ^ 2 ≠ radicand b + 0 * r)] :
    let Q := QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) (radicand b) 0
    let _ : Field Q := inferInstance
    ∃ (E : Type) (_ : DivisionRing E) (_ : Algebra Q E) (_ : FiniteDimensional Q E),
      Module.finrank Q E = 64 ∧ Nonempty ((Q ⊗[K] A) ≃ₐ[Q] Matrix (Fin 2) (Fin 2) E) := by
  intro Q instQ
  let E := Q ⊗[K] D
  let _ : Nontrivial E := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
    K Q D (algebraMap K Q).injective
  let _ : NoZeroDivisors E := division_small_chart (A := D) (by omega) b hb
  let _ : IsDomain E := NoZeroDivisors.to_isDomain E
  let _ : DivisionRing E := divisionRingOfFiniteDimensional Q E
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · change Module.finrank Q (Q ⊗[K] D) = 64
    rw [Module.finrank_baseChange, hd]
  · exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl (R := Q) (A₁ := Q)) e).trans
      extend_matrix_fin⟩

end Nine

open scoped TensorProduct

namespace Nine

/-- A division algebra over L remains represented on the column space
of any matrix presentation of its extension to a quadratic field Q. -/
private theorem column_bound {L Q B D : Type} [Field L] [Field Q]
    [Algebra L Q] [FiniteDimensional L Q] [DivisionRing B] [Algebra L B]
    [FiniteDimensional L B] [DivisionRing D] [Algebra Q D] [FiniteDimensional Q D]
    (hQ : Module.finrank L Q = 2) {n : ℕ} [NeZero n]
    (p : (Q ⊗[L] B) →ₐ[Q] Matrix (Fin n) (Fin n) D) :
    Module.finrank L B ≤ 2 * (n * Module.finrank Q D) := by
  let _ : Algebra L D := Algebra.compHom D (algebraMap L Q)
  let _ : IsScalarTower L Q D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let V := Fin n → D
  have hdim : Module.finrank L V = 2 * (n * Module.finrank Q D) := by
    rw [← Module.finrank_mul_finrank L Q V, hQ]
    simp [V, Module.finrank_pi_fintype]
  let _ : Module.Finite L V := Module.Finite.trans Q V
  let act : Matrix (Fin n) (Fin n) D →ₐ[L] Module.End L V :=
    (endVecAlgEquivMatrixEnd (Fin n) L L _).symm.toAlgHom.comp (Algebra.lmul L _).mapMatrix
  let rep : B →ₐ[L] Module.End L V :=
    act.comp ((p.restrictScalars L).comp Algebra.TensorProduct.includeRight)
  rw [← hdim]
  exact dim_le_of_rep rep

section

variable {K A : Type} [Field K] [NeZero (2 : K)] [Ring A] [Nontrivial A]
    [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A] (hd : Module.finrank K A = 256)
    (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0) [Fact (∀ r : FractionRing (MvPolynomial (Fin 8) K), r ^ 2 ≠ radicand b + 0 * r)]

include hd hb

/-- A quadratic extension after a purely transcendental extension can
reduce the division index by a factor of at most two. -/
theorem half :
    let Q := QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) (radicand b) 0
    ∀ {n : ℕ} (D : Type) [DivisionRing D] [Algebra Q D] [FiniteDimensional Q D],
      ((Q ⊗[K] A) ≃ₐ[Q] Matrix (Fin n) (Fin n) D) → n ≤ 2 := by
  intro Q n D _ _ _ e
  let L := FractionRing (MvPolynomial (Fin 8) K)
  have hns : Fact (∀ r : L, r ^ 2 ≠ radicand b + 0 * r) :=
    ⟨OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4.quadric_radicand_not_sq b hb⟩
  let _ : Field Q := @QuadraticAlgebra.instField L _ (radicand b) 0 hns
  have dim := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, hd, Module.finrank_matrix, Fintype.card_fin] at dim
  have hn : n ≠ 0 := by intro h; simp [h] at dim
  let _ : NeZero n := ⟨hn⟩
  let _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : DivisionRing A := divisionRingOfFiniteDimensional K A
  let B := L ⊗[K] A
  let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
    K L A (algebraMap K L).injective
  let _ : NoZeroDivisors B := rat_domain
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional L B
  obtain ⟨f⟩ := KaplanskyTrans.noncomm_basechange K L Q A
  have hle := column_bound (L := L) (Q := Q) (B := B) (QuadraticAlgebra.finrank_eq_two _ _)
    (f.symm.trans e).toAlgHom
  rw [Module.finrank_baseChange, hd] at hle
  rw [mul_assoc] at dim
  exact le_of_mul_le_mul_right (dim.symm.trans_le hle) (by omega)

end
end Nine

namespace Nine

open scoped TensorProduct
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

/-- A two-by-two matrix algebra over a degree-eight division
algebra, expressed through the dimension of the latter. -/
def IndexEight (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D) (_ : FiniteDimensional K D),
    Module.finrank K D = 64 ∧ Nonempty (A ≃ₐ[K] Matrix (Fin 2) (Fin 2) D)

def HighIndex {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  NoZeroDivisors (EvenAlg a) ∨ IndexEight K (EvenAlg a)

private theorem from_matrix_bound {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [IsSimpleRing A] (hd : Module.finrank K A = 256)
    (h : ∀ {n : ℕ} (D : Type) [DivisionRing D] [Algebra K D] [FiniteDimensional K D],
      (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) → n ≤ 2) :
    NoZeroDivisors A ∨ IndexEight K A := by
  let _ : IsArtinianRing A := isArtinian_of_tower K inferInstance
  obtain ⟨n, hn, D, divD, algD, fdD, ⟨ψ⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have dim := ψ.toLinearEquiv.finrank_eq
  rw [hd, Module.finrank_matrix, Fintype.card_fin] at dim
  have hle := h D ψ
  have hne : n ≠ 0 := fun e => by simp [e] at dim
  have hn' : n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl | rfl
  · have _ : NoZeroDivisors (Matrix (Fin 1) (Fin 1) D) := by
      constructor
      intro x y hxy
      have h : x 0 0 * y 0 0 = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hxy 0) 0
      rcases mul_eq_zero.mp h with hx | hy
      · left; ext i j; fin_cases i; fin_cases j; exact hx
      · right; ext i j; fin_cases i; fin_cases j; exact hy
    exact Or.inl (ψ.injective.noZeroDivisors ψ (map_zero _) (map_mul _))
  · exact Or.inr ⟨D, divD, algD, fdD, by omega, ⟨ψ⟩⟩

theorem index_eight_next {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K)
    (h : IndexEight K (EvenAlg a)) (b : Fin 10 → K) (hb : NoZero b)
    [Fact (∀ r, r ^ 2 ≠ radicand b + 0 * r)] :
    let Q := QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) (radicand b) 0
    IndexEight Q (EvenAlg (algebraMap K Q ∘ a)) := by
  intro Q
  obtain ⟨D, _, _, _, hd, ⟨e⟩⟩ := h
  let _ := invertibleOfNonzero (two_ne_zero' K)
  obtain ⟨E, _, _, _, he, ⟨u⟩⟩ :=
    lower_index hd e b (anisotropic_ten_coeff_ne_zero b hb)
  exact ⟨E, inferInstance, inferInstance, inferInstance, he,
    ⟨(diagonalEvenEquiv (F := Q) a).symm.trans u⟩⟩

set_option maxHeartbeats 1000000 in
theorem high_next {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K)
    (ha : ∀ i, a i ≠ 0) (h : HighIndex a) (b : Fin 10 → K) (hb : NoZero b)
    [Fact (∀ r, r ^ 2 ≠ radicand b + 0 * r)] :
    let Q := QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) (radicand b) 0
    HighIndex (algebraMap K Q ∘ a) := by
  intro Q
  rcases h with h | h
  · let _ := invertibleOfNonzero (two_ne_zero' K)
    let f := algebraMap K Q
    have _ : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) f.injective
    have _ := even_finite a
    have _ := even_finite (f ∘ a)
    obtain ⟨_, hdim⟩ := even_simple a ha
    obtain ⟨_, hdim'⟩ := even_simple (f ∘ a) (fun i => (map_ne_zero_iff f f.injective).mpr (ha i))
    apply from_matrix_bound hdim'
    intro n D _ _ _ e
    exact half hdim b (anisotropic_ten_coeff_ne_zero b hb) D
      ((diagonalEvenEquiv (F := Q) a).trans e)
  · exact Or.inr (index_eight_next a h b hb)

end Nine

namespace Nine

open CliffordAlgebra

private theorem volume_odd (K : Type) [Field K] (q : QuadraticForm K (Fin 9 → K))
    (e : Fin 9 → Fin 9 → K) :
    ((Finset.univ : Finset (Fin 9)).toList.map (fun i => ι q (e i))).prod ∈ evenOdd q 1 := by
  have aux (l : List (Fin 9)) : (l.map (fun i => ι q (e i))).prod ∈ evenOdd q l.length := by
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero]
        using SetLike.one_mem_graded (evenOdd q)
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact SetLike.mul_mem_graded (ι_mem_evenOdd_one q (e i)) ih
  have h := aux Finset.univ.toList
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin, show ((9 : ℕ) : ZMod 2) = 1 by decide] at h
  exact h

private theorem central_vector_zero {K : Type} [Field K] [NeZero (2 : K)]
    (q : QuadraticForm K (Fin 9 → K)) (x : Fin 9 → K)
    (h : ∀ i : Fin 9, ι q x * ι q (Pi.single i 1) = ι q (Pi.single i 1) * ι q x) : x = 0 := by
  let _ := invertibleOfNonzero (two_ne_zero' K)
  funext j
  obtain ⟨i, hi⟩ := exists_ne j
  let f : Module.Dual K (Fin 9 → K) := LinearMap.proj j
  let v : Fin 9 → K := Pi.single i 1
  have hf : f v = 0 := by change (Pi.single i 1 : Fin 9 → K) j = 0; simp [hi.symm]
  have hg := congrArg (contractLeft (Q := q) f) (h i)
  change contractLeft _ (ι q x * ι q v) = contractLeft _ (ι q v * ι q x) at hg
  rw [contractLeft_ι_mul, contractLeft_ι_mul, contractLeft_ι, contractLeft_ι, hf,
    map_zero, mul_zero, sub_zero, zero_smul, zero_sub, ← Algebra.commutes, ← Algebra.smul_def] at hg
  have hz : (2 : K) • (f x • ι q v) = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact hg
  have hnv : ι q v ≠ 0 := by
    intro h0
    let g : Module.Dual K (Fin 9 → K) := LinearMap.proj i
    have hv : g v = 1 := by change (Pi.single i 1 : Fin 9 → K) i = 1; simp
    have he := contractLeft_ι q g v
    rw [h0, map_zero, hv, map_one] at he
    exact zero_ne_one he
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (two_ne_zero' K))).resolve_right hnv

/-- The determinant is the square of an invertible odd element which
commutes with the image of the underlying vector space. -/
theorem volume_nine {K : Type} [Field K] [NeZero (2 : K)] (a : Fin 9 → K)
    (ha : ∀ i, a i ≠ 0) :
    let q := QuadraticMap.weightedSumSquares K a
    ∃ z : CliffordAlgebra q, z ^ 2 = algebraMap K (CliffordAlgebra q) (∏ i, a i) ∧
      (∀ x, Commute (ι q x) z) ∧ z ∈ evenOdd q 1 ∧ IsUnit z := by
  intro q
  let e : Fin 9 → Fin 9 → K := fun i => Pi.single i 1
  let g : Fin 9 → CliffordAlgebra q := fun i => ι q (e i)
  let d := ∏ i, a i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have hs (i) : g i ^ 2 = algebraMap K (CliffordAlgebra q) (a i) := by
    unfold g
    rw [sq, ι_sq_scalar]
    simp [q, e, Pi.single_apply]
  have anti (i j : Fin 9) (hne : i ≠ j) : g i * g j = -(g j * g i) := by
    apply ι_mul_ι_comm_of_isOrtho
    rw [QuadraticMap.isOrtho_def]
    simp only [q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k = i
    · subst k
      simp [e, hne]
    · simp [e, h]
  let z := (Finset.univ.toList.map g).prod
  obtain ⟨hz, hcomm⟩ := volume_prod a g hs anti
  change z ^ 2 = algebraMap K (CliffordAlgebra q) d at hz
  change ∀ i, z * g i = g i * z at hcomm
  have hunit : IsUnit z := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [hz]
    exact (isUnit_iff_ne_zero.mpr hd).map (algebraMap K (CliffordAlgebra q))
  have hcentral (x : Fin 9 → K) : Commute (ι q x) z := by
    have he : (∑ i, x i • e i) = x := by
      funext i
      simp [e, Finset.sum_apply, Pi.single_apply]
    have hexp : ι q x = ∑ i, x i • g i := by
      simpa only [g, map_sum, map_smul] using congrArg (ι q) he.symm
    change ι q x * z = z * ι q x
    rw [hexp, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm]
  exact ⟨z, hz, hcentral, volume_odd K q e, hunit⟩

/-- If a nonsingular diagonal nine-form represents its determinant,
the product of a representing vector and the volume has square equal
to the square of a scalar. In a domain this would make the vector central. -/
theorem not_domain_of_det {K : Type} [Field K] [NeZero (2 : K)]
    (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) (x : Fin 9 → K)
    (hx : (∑ i, a i * x i ^ 2) = ∏ i, a i) :
    ¬ NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) := by
  intro inst
  let q := QuadraticMap.weightedSumSquares K a
  let e : Fin 9 → Fin 9 → K := fun i => Pi.single i 1
  let g : Fin 9 → CliffordAlgebra q := fun i => ι q (e i)
  let d := ∏ i, a i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have hq : q x = d := by
    simpa only [q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
  obtain ⟨z, hz, hcentral, hodd, hunit⟩ := volume_nine a ha
  change z ^ 2 = algebraMap K (CliffordAlgebra q) d at hz
  have heven : ι q x * z ∈ even q := by
    have h := SetLike.mul_mem_graded (ι_mem_evenOdd_one q x) hodd
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at h
    exact h
  let u : even q := ⟨ι q x * z, heven⟩
  let c := algebraMap K (even q) d
  have hu : u ^ 2 = c ^ 2 := by
    apply Subtype.ext
    change (ι q x * z) ^ 2 = algebraMap K (CliffordAlgebra q) d ^ 2
    rw [(hcentral x).mul_pow, hz, sq (ι q x), ι_sq_scalar, hq, sq]
  have hc : Commute c u := Algebra.commutes _ _
  have hprod : (u + c) * (u - c) = 0 := by rw [← hc.symm.sq_sub_sq, hu, sub_self]
  have scalar : ∃ r : K, ι q x * z = algebraMap K (CliffordAlgebra q) r := by
    rcases mul_eq_zero.mp hprod with h | h
    · refine ⟨-d, ?_⟩
      rw [map_neg]
      exact congrArg Subtype.val (eq_neg_of_add_eq_zero_left h)
    · exact ⟨d, congrArg Subtype.val (sub_eq_zero.mp h)⟩
  obtain ⟨r, hr⟩ := scalar
  have h0 : x = 0 := by
    apply central_vector_zero q
    intro i
    change ι q x * g i = g i * ι q x
    apply hunit.mul_right_cancel
    have hcomm : g i * z = z * g i := hcentral (e i)
    rw [mul_assoc, hcomm, ← mul_assoc, mul_assoc (g i), hr, Algebra.commutes]
  exact hd (by rw [← hq, h0, map_zero])

end Nine

namespace Nine

def Represents {K : Type} [Field K] {n : ℕ} (a : Fin n → K) (t : K) : Prop :=
  ∃ v : Fin n → K, (∑ i, a i * v i ^ 2) = t

/-- Adding the last coefficient -t tests representation of t. -/
theorem append_test {K : Type} [Field K] {n : ℕ} (a : Fin n → K)
    (ha : NoZero a) (t : K) :
    ¬ NoZero (Fin.snoc a (-t) : Fin (n+1) → K) ↔ Represents a t := by
  constructor
  · intro h
    unfold NoZero at h
    push Not at h
    obtain ⟨w, hw, hn⟩ := h
    rw [Fin.sum_univ_castSucc] at hw
    simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_mul, ← sub_eq_add_neg,
      sub_eq_zero] at hw
    have ht : w (Fin.last n) ≠ 0 := by
      intro h0
      rw [h0, sq, zero_mul, mul_zero] at hw
      have hs := ha (fun i => w i.castSucc) hw
      apply hn
      funext i
      cases i using Fin.lastCases with
      | last => exact h0
      | cast i => exact congrFun hs i
    refine ⟨fun i => w i.castSucc / w (Fin.last n), ?_⟩
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hw, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht)]
  · rintro ⟨v, hv⟩ h
    let w : Fin (n+1) → K := Fin.snoc v 1
    have hw := h w (by
      rw [Fin.sum_univ_castSucc]
      simp [w, hv])
    simpa [w] using congrFun hw (Fin.last n)

end Nine

namespace Nine

open Five

lemma comb_pair {K : Type} [Field K] {m n : ℕ} {a : Fin m → K} {d : Fin n → K}
    {u : Fin n → Fin m → K} (hu : Gram a d u) (x y : Fin n → K) :
    B a (comb u x) (comb u y) = B d x y := by
  rw [comb_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Five.symm, row hu]
  ring

open Polynomial in
set_option maxHeartbeats 1200000 in
/-- Cassels-Pfister subform theorem in coordinates. A representation over
the generic affine chart gives a whole orthogonal frame over the base. -/
theorem cassels_subform {K : Type} [Field K] [NeZero (2 : K)] [Infinite K] {m n : ℕ}
    (a : Fin m → K) (ha : NoZero a) (b : Fin n → K) (hb : ∀ i, b i ≠ 0)
    (c : K) (hc : c ≠ 0) :
    let R := MvPolynomial (Fin n) K
    let L := FractionRing R
    ∀ v : Fin m → L, (∑ i, algebraMap K L (a i) * v i ^ 2) =
      algebraMap K L c + ∑ i, algebraMap K L (b i) *
      (algebraMap R L (MvPolynomial.X i)) ^ 2 → Frame a (Fin.snoc b c) := by
  induction n generalizing m with
  | zero =>
    intro R L v h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    obtain ⟨z, hz⟩ := descend_value (m := 0) a c v h
    refine ⟨?_, fun _ => z, ?_⟩
    · intro i
      rw [show i = Fin.last 0 by omega, Fin.snoc_last]
      exact hc
    · intro i j
      rw [show i = Fin.last 0 by omega, show j = Fin.last 0 by omega, if_pos rfl,
        Fin.snoc_last, ← hz]
      exact Five.self a z
  | succ n ih =>
    intro R L v h
    let S := MvPolynomial (Fin n) K
    let M := FractionRing S
    let j := algebraMap K M
    have _ : NeZero (2 : M) := NeZero.nat_of_injective (n := 2) j.injective
    have ham : NoZero (j ∘ a) := anisotropic_pure (m := n) a ha
    let r := j c + ∑ i : Fin n, j (b i.succ) * (algebraMap S M (MvPolynomial.X i)) ^ 2
    obtain ⟨f, fc, fzero, fsucc⟩ := cassels_var K n
    have he : (∑ i, algebraMap M (RatFunc M) ((j ∘ a) i) * (f (v i)) ^ 2) =
        algebraMap M[X] (RatFunc M) (C (j (b 0)) * X^2 + C r) := by
      change ∀ c : K, f (algebraMap K L c) = RatFunc.C (j c) at fc
      change f (algebraMap R L (MvPolynomial.X 0)) = RatFunc.X at fzero
      change ∀ i : Fin n, f (algebraMap R L (MvPolynomial.X i.succ)) =
        RatFunc.C (algebraMap S M (MvPolynomial.X i)) at fsucc
      have h' := congrArg f h
      rw [Fin.sum_univ_succ (f := fun i => algebraMap K L (b i) *
        (algebraMap R L (MvPolynomial.X i)) ^ 2)] at h'
      simp only [map_sum, map_add, map_mul, map_pow, fc, fzero, fsucc] at h'
      simp only [r, map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_sum]
      exact h'.trans (by rw [add_left_comm])
    obtain ⟨T, hT⟩ := cassels_pfister (j ∘ a) ham _ (fun i => f (v i)) he
    obtain ⟨x, y, hx, hy, hxy⟩ := cassels_degree (j ∘ a) ham (j (b 0)) r T hT
    obtain ⟨z, hz⟩ := descend_value (m := n) a (b 0) x hx
    cases m with
    | zero => exact (hb 0 (by simpa using hz.symm)).elim
    | succ m =>
      have hxz : (∑ i, (j ∘ a) i * x i ^ 2) = ∑ i, (j ∘ a) i * j (z i) ^ 2 := by
        rw [hx, ← hz, map_sum]
        simp [map_mul, map_pow]
      obtain ⟨w, hw, heq⟩ := match_value (j ∘ a) ham x (j ∘ z) y hxz hxy
      obtain ⟨d, hd, ⟨u, hu, hzu⟩, hcomp⟩ :=
        diagonal_complement_frame a ha z (hz ▸ hb 0)
      obtain ⟨p, hp⟩ := hcomp M j w hw
      obtain ⟨hd', q, hq⟩ := ih (m := m) d hd (fun i => b i.succ)
        (fun i => hb i.succ) p (hp.trans (heq.trans hy))
      have head : (Fin.cons (b 0) (fun i : Fin n => b i.succ) : Fin (n+1) → K) = b := by
        funext i
        cases i using Fin.cases <;> simp
      have hcns : (Fin.cons (b 0) (Fin.snoc (fun i : Fin n => b i.succ) c) : Fin (n+2) → K) =
        Fin.snoc b c := by rw [Fin.cons_snoc_eq_snoc_cons, head]
      rw [← hcns]
      refine ⟨?_, Fin.cons z (fun i => comb u (q i)), cons ?_ ((Five.self _ _).trans hz) ?_⟩
      · intro i
        cases i using Fin.cases
        · simpa using hb 0
        · next i => simpa using hd' i
      · intro i l
        rw [comb_pair hu]
        exact hq i l
      · intro i
        rw [Five.symm, comb_right]
        simp only [fun l => (Five.symm a z (u l)).trans (hzu l), mul_zero, Finset.sum_const_zero]

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m n l : ℕ}

lemma Gram_append {a : Fin m → K} {d : Fin n → K} {e : Fin l → K}
    {u : Fin n → Fin m → K} {v : Fin l → Fin m → K}
    (hu : Gram a d u) (hv : Gram a e v) (h : ∀ i j, B a (u i) (v j) = 0) :
    Gram a (Fin.append d e) (Fin.append u v) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp [hu _ _]
  · next i j =>
      rw [if_neg (by simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega)]
      simp [h i j]
  · next i j =>
      rw [if_neg (by simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega)]
      simp [Five.symm a (v i), h j i]
  · simp [hv _ _]

lemma gram_determinant {a d : Fin m → K} {u : Fin m → Fin m → K}
    (hu : Gram a d u) :
    ∃ t : K, (∏ i, d i) = t^2 * ∏ i, a i := by
  let U := Matrix.of u
  have h : U * Matrix.diagonal a * U.transpose = Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply, ← hu i j]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U, Matrix.of_apply, B]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨U.det, ?_⟩
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_diagonal] at hd
  rw [← hd]
  ring

lemma frame_restrict {a : Fin (n+l) → K} {d : Fin n → K} {e : Fin l → K}
    {u : Fin n → Fin (n+l) → K} {v : Fin l → Fin (n+l) → K}
    (hu : Gram a d u) (hv : Gram a e v) (h : ∀ i j, B a (u i) (v j) = 0)
    (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) (w : Fin (n+l) → K)
    (hw : ∀ j, B a (v j) w = 0) :
    ∃ y, B d y y = B a w w := by
  have hn (i) : Fin.append d e i ≠ 0 := by
    cases i using Fin.addCases <;> simp [hd, he]
  have hg := Gram_append hu hv h
  obtain ⟨x, hx⟩ := frame_surjective hg hn w
  have hz (j : Fin l) : x (Fin.natAdd n j) = 0 := by
    have eq := row hg x (Fin.natAdd n j)
    rw [hx, Fin.append_right, hw j] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right (hn _)
  refine ⟨fun i => x (Fin.castAdd l i), ?_⟩
  rw [← hx, Five.norm hg, Five.self, Five.self, Fin.sum_univ_add (a := n) (b := l)]
  simp only [Fin.append_left, hz, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Finset.sum_const_zero, add_zero]

end Nine

namespace Nine.PfisterOctonion

variable {F : Type} [Field F]

set_option maxHeartbeats 1000000 in
lemma add_leftMul (a b c : F) (x y : Fin 8 → F) :
    leftMul a b c (x+y) = leftMul a b c x + leftMul a b c y := by
  apply LinearMap.ext
  intro z
  change (leftMatrix a b c (x+y)).mulVec z =
    (leftMatrix a b c x).mulVec z + (leftMatrix a b c y).mulVec z
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, leftMatrix, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1000000 in
lemma smul_leftMul (a b c r : F) (x : Fin 8 → F) :
    leftMul a b c (r • x) = r • leftMul a b c x := by
  apply LinearMap.ext
  intro z
  change (leftMatrix a b c (r • x)).mulVec z = r • (leftMatrix a b c x).mulVec z
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, leftMatrix, Fin.sum_univ_succ] <;> ring

def octOne (F : Type) [Field F] : Fin 8 → F := ![1, 0, 0, 0, 0, 0, 0, 0]

lemma leftMul_one (a b c : F) (x : Fin 8 → F) : leftMul a b c x (octOne F) = x := by
  funext i
  fin_cases i <;>
    simp [leftMul, Matrix.mulVec, dotProduct, leftMatrix, Fin.sum_univ_succ, octOne]

end Nine.PfisterOctonion

namespace Nine

open Five

variable {K : Type} [Field K]

lemma B_add_norm {n : ℕ} (d x y : Fin n → K) :
    B d (x+y) (x+y) = B d x x + B d y y + 2 * B d x y := by
  rw [right_add, Five.symm d (x+y) x, Five.symm d (x+y) y,
    right_add, right_add, Five.symm d y x]
  ring

variable [NeZero (2 : K)]

lemma polarize_sim {n : ℕ} (d : Fin n → K) (f : (Fin n → K) →ₗ[K] (Fin n → K))
    (r : K) (h : ∀ x, B d (f x) (f x) = r * B d x x) (x y : Fin n → K) :
    B d (f x) (f y) = r * B d x y := by
  have he := h (x+y)
  rw [map_add, B_add_norm, h, h, B_add_norm] at he
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  linear_combination he

/-- The fourth vector can be constructed without any associativity
assumption on the octonions. Write w = u z and use v z. -/
theorem comp_fourth (d : Fin 8 → K) (ha : NoZero d) (u v w : Fin 8 → K)
    (m : (Fin 8 → K) →ₗ[K] (Fin 8 → K) →ₗ[K] (Fin 8 → K)) (e : Fin 8 → K)
    (he : ∀ x, m x e = x) (hm : ∀ x y, B d (m x y) (m x y) = B d x x * B d y y) :
    B d u u ≠ 0 → B d u v = 0 → B d u w = 0 → B d v w = 0 →
    ∃ t, B d u t = 0 ∧ B d v t = 0 ∧ B d w t = 0 ∧
      B d t t * B d u u = B d v v * B d w w := by
  intro hu huv huw hvw
  have hi : Function.Injective (m u) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply ha
    rw [← Five.self]
    apply (mul_eq_zero.mp _).resolve_left hu
    rw [← hm, LinearMap.mem_ker.mp hx]
    simp [B]
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hi w
  have hp (y) : B d (m u y) (m v y) = 0 := by
    change B d (m.flip y u) (m.flip y v) = 0
    rw [polarize_sim d (m.flip y) (B d y y) (fun x => (hm x y).trans (mul_comm _ _)) u v,
      huv, mul_zero]
  have hez : B d e z = 0 := by
    have h := polarize_sim d (m u) _ (hm u) e z
    rw [he, hz, huw] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hu
  refine ⟨m v z, ?_, ?_, hz ▸ hp z, ?_⟩
  · have h := hp (e + z)
    rw [map_add, map_add, he, he, hz, right_add, Five.symm _ (u+w) v, right_add,
      Five.symm d v u, huv, hvw, Five.symm d (u+w) (m v z), right_add, Five.symm d (m v z) u,
      Five.symm d (m v z) w, ← hz, hp] at h
    simpa using h
  · have h := polarize_sim d (m v) _ (hm v) e z
    simpa only [he, hez, mul_zero] using h
  · rw [← hz, hm, hm]
    ring

end Nine

namespace Nine

open Five PfisterOctonion

theorem oct_fourth {K : Type} [Field K] [NeZero (2 : K)] (a b c : K)
    (ha : NoZero (octWeights a b c)) (u v w : Fin 8 → K) :
    let d := octWeights a b c
    B d u u ≠ 0 → B d u v = 0 → B d u w = 0 → B d v w = 0 →
    ∃ t, B d u t = 0 ∧ B d v t = 0 ∧ B d w t = 0 ∧
      B d t t * B d u u = B d v v * B d w w := by
  let m : (Fin 8 → K) →ₗ[K] (Fin 8 → K) →ₗ[K] (Fin 8 → K) :=
    { toFun := leftMul a b c
      map_add' := add_leftMul a b c
      map_smul' := smul_leftMul a b c }
  refine comp_fourth _ ha u v w m (octOne K) (leftMul_one a b c) ?_
  intro x y
  simp only [m, LinearMap.coe_mk, AddHom.coe_mk, B, octWeights]
  simpa only [dot, weights] using norm_left a b c x y

end Nine

namespace Nine

open Five

lemma scale_norm {K : Type} [Field K] {n : ℕ} (b x : Fin n → K) (t : K) :
    B b (t • x) (t • x) = t^2 * B b x x := by
  simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 900000 in
theorem neighbor_det {K : Type} [Field K] [NeZero (2 : K)] (a b c : K)
    (ha : NoZero (octWeights a b c)) (d : Fin 5 → K) (hd : Frame (octWeights a b c) d) :
    ∃ z, B d z z = ∏ i, d i := by
  let p := octWeights a b c
  obtain ⟨hn, u, hu⟩ := hd
  change Gram p d u at hu
  obtain ⟨e, v, he, hv, ho⟩ := extra p ha u 3 (by decide)
  have hvv (i) : B p (v i) (v i) = e i := (hv i i).trans (if_pos rfl)
  have hv' (i j) (hij : i ≠ j) : B p (v i) (v j) = 0 :=
    (hv i j).trans (if_neg hij)
  obtain ⟨w, hw0, hw1, hw2, hnw⟩ := oct_fourth a b c ha (v 0) (v 1) (v 2)
    (by rw [hvv]; exact he _) (hv' _ _ (by decide)) (hv' _ _ (by decide)) (hv' _ _ (by decide))
  obtain ⟨x, hx⟩ := frame_restrict hu hv ho hn he w (by
    intro j
    fin_cases j
    · exact hw0
    · exact hw1
    · exact hw2)
  have hw : B d x x * e 0 ^ 2 = ∏ i, e i := by
    change B p w w * B p (v 0) (v 0) = B p (v 1) (v 1) * B p (v 2) (v 2) at hnw
    rw [hvv, hvv, hvv, ← hx] at hnw
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    change B d x x * e 0 ^ 2 = e 0 * (e 1 * e 2)
    rw [← hnw]
    ring
  have hp : (∏ i, p i) = ((a*b*c)^2)^2 := by
    simp [p, octWeights, Fin.prod_univ_succ]
    ring
  obtain ⟨t, ht⟩ := gram_determinant (Gram_append hu hv ho)
  rw [Fin.prod_univ_add, hp] at ht
  simp only [Fin.append_left, Fin.append_right, ← mul_pow] at ht
  have hE : (∏ i, e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => he i
  refine ⟨(t * (a*b*c)^2 * e 0 / (∏ i, e i)) • x, ?_⟩
  rw [scale_norm, div_pow, mul_pow, ← ht]
  field_simp
  linear_combination (∏ i, d i) * hw

end Nine

namespace Nine

open Five PfisterOctonion

theorem quadratic_split_pair {L : Type} [Field L] [NeZero (2 : L)] {n : ℕ} (d : Fin n → L)
    (hd : NoZero d) (δ : L)
    [Fact (∀ r, r ^ 2 ≠ δ + 0 * r)]
    (h : ¬ NoZero (algebraMap L (QuadraticAlgebra L δ 0) ∘ d)) :
    ∃ x y, B d y y ≠ 0 ∧ B d x x = -δ * B d y y ∧ B d x y = 0 := by
  unfold NoZero at h
  push Not at h
  obtain ⟨v, he, hv⟩ := h
  let x (i) := (v i).re
  let y (i) := (v i).im
  have hre := congrArg (QuadraticAlgebra.reₗ δ 0) he
  have him := congrArg (QuadraticAlgebra.imₗ δ 0) he
  rw [map_sum, map_zero] at hre him
  have hn : B d x x = -δ * B d y y := by
    rw [neg_mul, eq_neg_iff_add_eq_zero, ← hre]
    simp only [B, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, x, y, QuadraticAlgebra.reₗ_apply, sq,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
    ring
  refine ⟨x, y, ?_, hn, ?_⟩
  · intro h0
    have hx := hd x ((Five.self _ _).symm.trans (hn.trans (by rw [h0, mul_zero])))
    have hy := hd y ((Five.self _ _).symm.trans h0)
    apply hv
    funext i
    exact QuadraticAlgebra.ext (congrFun hx i) (congrFun hy i)
  · apply mul_left_cancel₀ (two_ne_zero' L)
    rw [mul_zero, ← him]
    simp only [B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, x, y, QuadraticAlgebra.imₗ_apply, sq, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
    ring

end Nine

namespace Nine.Spin

open Five

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}

def Relations (d : Fin n → K) (g : Fin n → A) : Prop :=
  (∀ i, g i * g i = algebraMap K A (d i)) ∧
  ∀ i j, i ≠ j → g i * g j = -(g j * g i)

def vec (g : Fin n → A) (x : Fin n → K) : A := ∑ i, x i • g i

variable {d : Fin n → K} {g : Fin n → A}

lemma Relations.coord (hg : Relations d g) (x : Fin n → K) (i : Fin n) :
    vec g x * g i + g i * vec g x = (2 : K) • algebraMap K A (d i * x i) := by
  simp only [vec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    smul_mul_assoc, mul_smul_comm, ← smul_add]
  rw [Finset.sum_eq_single i]
  · rw [hg.1, smul_add, two_smul, Algebra.smul_def, ← map_mul, mul_comm (x i)]
  · intro j _ hji
    rw [hg.2 j i hji, neg_add_cancel, smul_zero]
  · simp

lemma Relations.polar (hg : Relations d g) (x y : Fin n → K) :
    vec g x * vec g y + vec g y * vec g x = (2 : K) • algebraMap K A (B d x y) := by
  change vec g x * (∑ j, y j • g j) + (∑ j, y j • g j) * vec g x = _
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    smul_mul_assoc, mul_smul_comm, ← smul_add, hg.coord, B, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, Algebra.smul_def (y i), ← map_mul, mul_comm (y i)]

lemma Relations.ortho (hg : Relations d g) {x y : Fin n → K} (h : B d x y = 0) :
    vec g x * vec g y = -(vec g y * vec g x) := by
  rw [← add_eq_zero_iff_eq_neg, hg.polar, h, map_zero, smul_zero]

lemma comm_squares [NoZeroDivisors A] {x y : A} (h : x * y = y * x) (hs : x * x = y * y) :
    x = y ∨ x = -y := by
  have hz : (x - y) * (x + y) = 0 := by
    rw [sub_mul, mul_add, mul_add, h, hs, add_comm (y*y), sub_self]
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp

lemma anti_ne_comm (K : Type) [Field K] [Algebra K A] [NeZero (2 : K)] [NoZeroDivisors A] {x y : A} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x * y = -(y * x)) (hc : x * y = y * x) : False := by
  have he : (2 : K) • (y * x) = 0 := by
    rw [two_smul, ← hc, add_eq_zero_iff_eq_neg]
    exact h.trans (congrArg Neg.neg hc.symm)
  exact mul_ne_zero hy hx ((smul_eq_zero.mp he).resolve_left (two_ne_zero' K))

variable [NeZero (2 : K)] [Nontrivial A]

lemma Relations.square (hg : Relations d g) (x : Fin n → K) :
    vec g x * vec g x = algebraMap K A (B d x x) := by
  have h := hg.polar x x
  rw [← two_smul K] at h
  exact (smul_right_injective A (two_ne_zero' K)) h

lemma Relations.inject (hg : Relations d g) (hd : ∀ i, d i ≠ 0) (x : Fin n → K)
    (h : vec g x = 0) : x = 0 := by
  funext i
  have he := hg.coord x i
  rw [h, zero_mul, mul_zero, zero_add] at he
  have hz := (smul_eq_zero.mp he.symm).resolve_left (two_ne_zero' K)
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K A).injective).mp hz)).resolve_left (hd i)

variable [NoZeroDivisors A]

lemma Relations.aniso (hg : Relations d g) (hd : ∀ i, d i ≠ 0) : NoZero d := by
  intro x h
  apply hg.inject hd
  apply eq_zero_of_mul_self_eq_zero
  rw [hg.square, Five.self, h, map_zero]

lemma Relations.no_square (hg : Relations d g) (hd : ∀ i, d i ≠ 0)
    (hn : 1 < n) (x : Fin n → K) (s : K) (hs : s ≠ 0) : B d x x ≠ s^2 := by
  intro he
  obtain ⟨y, hy, ho⟩ := Five.find d (fun _ : Fin 1 => x) hn
  have hx : vec g x ≠ 0 := by
    intro h
    have h0 := hg.square x
    rw [h, mul_zero, he] at h0
    exact (map_ne_zero_iff _ (algebraMap K A).injective).mpr (pow_ne_zero _ hs) h0.symm
  have hgy : vec g y ≠ 0 := fun h => hy (hg.inject hd y h)
  apply anti_ne_comm (K := K) hx hgy (hg.ortho (ho 0))
  have eq : vec g x * vec g x = algebraMap K A s * algebraMap K A s := by
    rw [hg.square, he, sq, map_mul]
  rcases comm_squares (Algebra.commutes s (vec g x)).symm eq with h | h
  · rw [h, Algebra.commutes]
  · rw [h, neg_mul, mul_neg, Algebra.commutes]

end Nine.Spin

namespace Nine.Spin

open Five

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    {d : Fin n → K} {a : K} {g : Fin (n+1) → A}

lemma Relations.tail (hg : Relations (Fin.cons a d) g) :
    Relations d (fun i => g i.succ) := by
  refine ⟨fun i => ?_, fun i j h => hg.2 _ _ ((Fin.succ_injective n).ne h)⟩
  simpa only [Fin.cons_succ] using hg.1 i.succ

lemma commute_prod {x y z : A} (hy : x * y = -(y * x)) (hz : x * z = -(z * x)) :
    x * (y * z) = y * z * x := by
  rw [← mul_assoc, hy, neg_mul, mul_assoc, hz, mul_neg, neg_neg, mul_assoc]

variable [NeZero (2 : K)] [Nontrivial A] [NoZeroDivisors A]

end Nine.Spin

namespace Nine.Spin

open Five
open scoped TensorProduct

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}

lemma Relations.tensor {d : Fin n → K} {g : Fin n → A} (hg : Relations d g)
    (L : Type) [Field L] [Algebra K L] :
    Relations (algebraMap K L ∘ d) (fun i => (1 : L) ⊗ₜ[K] g i) := by
  let f : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight
  change Relations _ (f ∘ g)
  constructor
  · intro i
    rw [Function.comp_apply, ← map_mul, hg.1, f.commutes, Function.comp_apply,
      ← IsScalarTower.algebraMap_apply K L (L ⊗[K] A)]
  · intro i j hij
    simp only [Function.comp_apply, ← map_mul, hg.2 i j hij, map_neg]

lemma map_head {L : Type} [Field L] (f : K →+* L) (a : K) (d : Fin n → K) :
    f ∘ (Fin.cons a d : Fin (n+1) → K) = Fin.cons (f a) (f ∘ d) := by
  funext i
  cases i using Fin.cases <;> simp

end Nine.Spin

namespace Nine.Spin

open Five

variable {K : Type} [Field K] {n : ℕ} {a s : K} {d : Fin n → K}

lemma head_ne (ha : a ≠ 0) (hd : ∀ i, d i ≠ 0) :
    ∀ i, (Fin.cons a d : Fin (n+1) → K) i ≠ 0 := by
  intro i
  cases i using Fin.cases <;> simp [ha, hd]

end Nine.Spin

namespace Nine.Spin

/-- The product of five generators commutes with each generator, and
its square is the product of their squares, since there are 10 swaps. -/
theorem volume_five {K A : Type} [Field K] [Ring A] [Algebra K A]
    (w : Fin 5 → K) (g : Fin 5 → A) (hs : ∀ i, g i ^ 2 = algebraMap K A (w i))
    (ha : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    let v := ((Finset.univ : Finset (Fin 5)).toList.map g).prod
    v ^ 2 = algebraMap K A (∏ i, w i) ∧ ∀ i, v * g i = g i * v := by
  classical
  let word (l : List (Fin 5)) := (l.map g).prod
  let count (k : Fin 5) (l : List (Fin 5)) := l.countP (fun i => decide (i ≠ k))
  have move (k : Fin 5) (l : List (Fin 5)) :
      g k * word l = (-1 : K) ^ count k l • (word l * g k) := by
    induction l with
    | nil => simp [word, count]
    | cons j l ih =>
      have eq : word (j::l) = g j * word l := rfl
      rw [eq, ← mul_assoc]
      by_cases h : j = k
      · subst j
        have e : count k (k::l) = count k l := by simp [count]
        rw [e, mul_assoc, mul_assoc, ih, Algebra.mul_smul_comm]
      · have e : count k (j::l) = count k l + 1 := by simp [count, h]
        rw [e, ha k j (Ne.symm h), neg_mul, mul_assoc, ih, Algebra.mul_smul_comm, pow_succ,
          mul_neg_one, neg_smul, mul_assoc]
  have square (l : List (Fin 5)) (hl : l.Nodup) :
      word l * word l = (-1 : K) ^ swaps l.length • algebraMap K A (l.map w).prod := by
    induction l with
    | nil => simp [word, swaps]
    | cons j l ih =>
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl
      have hc : count j l = l.length :=
        List.countP_eq_length.mpr (fun i hi => by simpa using (show i ≠ j from
          fun h => hn (h ▸ hi)))
      have mv : word l * g j = (-1 : K) ^ l.length • (g j * word l) := by
        rw [move, hc, smul_smul, ← pow_add, ← two_mul, pow_mul]
        simp
      have eq : word (j::l) = g j * word l := rfl
      rw [eq, mul_assoc, ← mul_assoc (word l), mv, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, mul_assoc (g j) (word l), ← mul_assoc,
        ← sq, hs, ih hd, Algebra.mul_smul_comm, smul_smul, ← pow_add,
        List.length_cons, swaps, List.map_cons, List.prod_cons, map_mul]
  let S := (Finset.univ : Finset (Fin 5))
  refine ⟨?_, ?_⟩
  · rw [sq, square _ S.nodup_toList, Finset.prod_map_toList, Finset.length_toList]
    have he : swaps S.card = 10 := by rw [show S.card = 5 by simp [S]]; rfl
    rw [he, neg_one_pow_eq_pow_mod_two]
    change (-1 : K) ^ 0 • _ = _
    rw [pow_zero, one_smul]
  · intro i
    have c := S.nodup_toList.card_eq_countP (P := fun j => j ≠ i)
    rw [Finset.toList_toFinset, Finset.filter_ne', Finset.card_erase_of_mem
      (show i ∈ S from Finset.mem_univ i), show S.card = 5 by simp [S]] at c
    have hc : count i S.toList = 4 := c.symm
    rw [move, hc, neg_one_pow_eq_pow_mod_two]
    change _ = (-1 : K) ^ 0 • _
    rw [pow_zero, one_smul]

theorem Relations.five_det {K A : Type} [Field K] [NeZero (2 : K)] [Ring A] [Nontrivial A]
    [Algebra K A] [FiniteDimensional K A] (hsize : Module.finrank K A ≤ 16)
    {d : Fin 5 → K} {g : Fin 5 → A} (hg : Relations d g) (hd : ∀ i, d i ≠ 0) :
    ∃ c : K, c ^ 2 = ∏ i, d i := by
  have hu (i : Fin 4) : IsUnit (g i.succ) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [sq, hg.1]
    exact (isUnit_iff_ne_zero.mpr (hd _)).map (algebraMap K A)
  let x := ((Finset.univ : Finset (Fin 5)).toList.map g).prod
  obtain ⟨hx, hc⟩ := volume_five d g (fun i => by rw [sq, hg.1]) hg.2
  obtain ⟨c, h⟩ := commutant_even (n := 4) (by decide) hsize (fun i => (hu i).unit)
    (fun i j h => hg.2 _ _ ((Fin.succ_injective _).ne h)) x (fun i => hc i.succ)
  refine ⟨c, (algebraMap K A).injective ?_⟩
  rw [map_pow, ← h]
  exact hx

end Nine.Spin

namespace Nine.Spin

open CliffordAlgebra Five

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}

lemma Relations.morphism {d : Fin n → K} {g : Fin n → A}
    (hg : Relations d g) {D : Type} [Ring D] [Algebra K D] (φ : A →ₐ[K] D) :
    Relations d (φ ∘ g) := by
  constructor
  · intro i
    rw [Function.comp_apply, ← map_mul, hg.1, φ.commutes]
  · intro i j hij
    rw [Function.comp_apply, Function.comp_apply, ← map_mul, ← map_mul, hg.2 _ _ hij, map_neg]

end Nine.Spin

namespace Nine.Spin

open scoped TensorProduct
variable {K : Type} [Field K]

def signedHead {n : ℕ} (d : Fin n → K) : Fin (n+1) → K := Fin.cons (-1) d

end Nine.Spin

namespace Nine.Spin

open scoped TensorProduct

variable {K : Type} [Field K] {n : ℕ}

def coeffs (b : Fin (n+1) → K) (i : Fin n) : K := -(b 0)⁻¹ * b i.succ

lemma coeffs_ne (b : Fin (n+1) → K) (hb : ∀ i, b i ≠ 0) (i) : coeffs b i ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 0))) (hb _)

lemma signed_scale (b : Fin (n+1) → K) (h : b 0 ≠ 0) :
    b = (-b 0) • signedHead (coeffs b) := by
  funext i
  cases i using Fin.cases
  · simp [signedHead]
  · simp [signedHead, coeffs, ← mul_assoc, h]

lemma map_scale_zero {L : Type} [Field L] (f : K →+* L) (d : Fin n → K) (c : K)
    (hc : c ≠ 0) : NoZero (f ∘ (c • d)) ↔ NoZero (f ∘ d) := by
  have h := (map_ne_zero_iff _ f.injective).mpr hc
  unfold NoZero
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    ← Finset.mul_sum, mul_eq_zero, h, false_or]

lemma signed_iff {L : Type} [Field L] (f : K →+* L) (b : Fin (n+1) → K)
    (h : b 0 ≠ 0) : NoZero (f ∘ b) ↔ NoZero (signedHead (f ∘ coeffs b)) := by
  have he : f ∘ signedHead (coeffs b) = signedHead (f ∘ coeffs b) := by
    rw [signedHead, map_head, map_neg, map_one]
    rfl
  nth_rw 1 [signed_scale b h]
  rw [map_scale_zero f _ _ (neg_ne_zero.mpr h), he]

lemma point_signed {L : Type} [Field L] (f : K →+* L) (d : Fin (n+1) → K)
    (t : Fin n → L) (z : L)
    (h : z^2 = f (d 0) + ∑ i, f (d i.succ) * t i ^ 2) :
    ¬ NoZero (signedHead (f ∘ d)) := by
  intro hn
  let v : Fin (n+2) → L := Fin.cons z (Fin.cons 1 t)
  have hv : v = 0 := by
    apply hn
    rw [Fin.sum_univ_succ]
    simp only [v, signedHead, Fin.cons_zero, Fin.cons_succ, neg_one_mul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_pow, mul_one, Function.comp_apply, h,
      neg_add_cancel]
  exact one_ne_zero (congrFun hv (Fin.succ 0))

lemma map_norm_sum {L E : Type} [Field L] [Field E] (k : L →+* E) (a : L)
    (v t : Fin n → L) :
    k (a + ∑ i, v i * t i ^ 2) = k a + ∑ i, k (v i) * k (t i)^2 := by
  simp only [map_add, map_sum, map_mul, map_pow]

theorem split_or_frame (A : Type) [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] (b : Fin (n+2) → K) (hb : b 0 ≠ 0) :
    (∃ (E : Type) (_ : Field E) (_ : Algebra K E),
      ¬ NoZero (algebraMap K E ∘ b) ∧ NoZeroDivisors (E ⊗[K] A)) ∨
      ∃ g : Fin (n+1) → A, Relations (coeffs b) g := by
  let d := coeffs b
  obtain ⟨T, _, _, t, δ, _, hdom, he, extract⟩ :=
    KaplanskyTrans.independent_pencil_induction (@KaplanskyTrans.frame_step)
      n K A (d 0) (fun i => d i.succ)
  let D := T ⊗[K] A
  let j := algebraMap K T
  by_cases h : ∃ x : D, x*x = algebraMap T D δ
  · obtain ⟨x, hx⟩ := h
    have hcons : (Fin.cons (d 0) (fun i : Fin n => d i.succ) : Fin (n+1) → K) = d := by
      funext i
      cases i using Fin.cases <;> simp
    have hf := extract x hx
    rw [hcons] at hf
    exact Or.inr hf
  push Not at h
  have hn : Fact (∀ r, r ^ 2 ≠ δ + 0 * r) := by
    constructor
    intro r hr
    apply h (algebraMap T D r)
    rw [← map_mul, ← sq, hr, zero_mul, add_zero]
  let _ : Nontrivial D :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K T A j.injective
  let _ : IsDomain D := NoZeroDivisors.to_isDomain D
  let _ : DivisionRing D := divisionRingOfFiniteDimensional T D
  let E := QuadraticAlgebra T δ 0
  let k : T →+* E := algebraMap T E
  let _ : NoZeroDivisors (E ⊗[T] D) :=
    (KaplanskyQuadric.nosquare_iff_quadratic_tensor δ).mpr h
  obtain ⟨e⟩ := KaplanskyTrans.noncomm_basechange K T E A
  refine Or.inl ⟨E, inferInstance, inferInstance, ?_,
    e.injective.noZeroDivisors e (map_zero _) (map_mul _)⟩
  rw [signed_iff _ b hb]
  apply point_signed (algebraMap K E) d (fun i => k (t i)) QuadraticAlgebra.omega
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have he' : k δ = k (j (d 0)) + ∑ i : Fin n, k (j (d i.succ)) * k (t i) ^ 2 := by
    exact (congrArg k he).trans (map_norm_sum k (j (d 0)) (fun i => j (d i.succ)) t)
  rw [IsScalarTower.algebraMap_eq K T E]
  exact he'

end Nine.Spin

namespace Nine.Spin

open scoped TensorProduct

variable {K : Type} [Field K] {n : ℕ}

lemma coeff_ne {b : Fin n → K} (hb : NoZero b) (i : Fin n) : b i ≠ 0 := by
  intro hi
  have he : (Pi.single i 1 : Fin n → K) = 0 :=
    hb _ (by simp [Pi.single_apply, hi])
  exact (one_ne_zero (α := K)) (by simpa using congrFun he i)

variable [NeZero (2 : K)]

theorem split_smaller (A : Type) [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] (hev : n % 2 = 0)
    (hs : Module.finrank K A < 2^n) (b : Fin (n+2) → K) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E),
      ¬ NoZero (algebraMap K E ∘ b) ∧ NoZeroDivisors (E ⊗[K] A) := by
  by_cases hb : NoZero b
  swap
  · let e := Algebra.TensorProduct.lid K A
    exact ⟨K, inferInstance, inferInstance, hb, e.injective.noZeroDivisors e (map_zero _) (map_mul _)⟩
  rcases split_or_frame A b (coeff_ne hb 0) with h | ⟨g, hg⟩
  · exact h
  exfalso
  apply KaplanskyIndex.no_frame_below_pow (K := K) (A := A)
    (I := Fin n) (by simpa using hev) (by simpa using hs) (fun i => coeffs b i.succ)
    (fun i => coeffs_ne b (coeff_ne hb) _)
  exact ⟨fun i => g i.succ, fun i => (sq _).trans (hg.1 _),
    fun _ _ hij => hg.2 _ _ ((Fin.succ_injective _).ne hij)⟩

end Nine.Spin

namespace Nine.Spin

variable {K D : Type} [Field K] [Ring D] [Algebra K D]

def commuting (K : Type) [Field K] {D : Type} [Ring D] [Algebra K D] (z : D) :
    Subalgebra K D := Subalgebra.centralizer K ({z} : Set D)

lemma mem_commuting (K : Type) [Field K] {D : Type} [Ring D] [Algebra K D]
    (z x : D) : x ∈ commuting K z ↔ z*x = x*z := by
  simp [commuting, Subalgebra.mem_centralizer_iff]

theorem commute_scalar {z : D} {a : K} (hz : z*z = algebraMap K D a)
    [Fact (∀ x, x^2 ≠ a + 0*x)] :
    let C := commuting K z
    let L := QuadraticAlgebra K a 0
    ∃ _ : Algebra L C, IsScalarTower K L C := by
  intro C L
  let u : C := ⟨z, (mem_commuting K z z).mpr rfl⟩
  have hu : u * u = a • (1 : C) + (0 : K) • u := by
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
    exact Subtype.ext hz
  let f : L →ₐ[K] C := QuadraticAlgebra.lift ⟨u, hu⟩
  have hc (x : L) (y : C) : f x * y = y * f x := by
    change (x.re • (1 : C) + x.im • u)*y = y*(x.re • (1 : C) + x.im • u)
    have h : u*y = y*u := Subtype.ext ((mem_commuting K z y.val).mp y.property)
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, h]
  let _ := f.toRingHom.toAlgebra' hc
  exact ⟨inferInstance, IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm⟩

theorem commuting_bound [NeZero (2 : K)] [FiniteDimensional K D] [NoZeroDivisors D]
    (z w : D) (hz : z ≠ 0) (hw : w ≠ 0) (ha : z*w = -(w*z)) :
    2 * Module.finrank K (commuting K z) ≤ Module.finrank K D := by
  let C := commuting K z
  let f : (C × C) →ₗ[K] D :=
    { toFun := fun u => u.1.val + w*u.2.val
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, Subalgebra.coe_add, mul_add]
        abel
      map_smul' := by
        intro c u
        change c • u.1.val + w*(c • u.2.val) = c • (u.1.val + w*u.2.val)
        rw [mul_smul_comm, smul_add] }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x,y⟩ hxy
    have he : x.val = -(w*y.val) := add_eq_zero_iff_eq_neg.mp (LinearMap.mem_ker.mp hxy)
    have hx := (mem_commuting K z _).mp x.property
    have hy := (mem_commuting K z _).mp y.property
    have h : z*(w*y.val) = -(w*y.val*z) := by
      rw [← mul_assoc, ha, neg_mul, mul_assoc, hy, mul_assoc]
    rw [he, mul_neg, neg_mul, neg_inj] at hx
    have hy' : y.val = 0 := by
      by_contra hn
      exact anti_ne_comm K hz (mul_ne_zero hw hn) h hx
    exact Prod.ext (Subtype.ext (show x.val = 0 by rw [he, hy', mul_zero, neg_zero]))
      (Subtype.ext hy')
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod, ← two_mul] at hdim
  exact hdim

end Nine.Spin

namespace Nine.Spin

open scoped TensorProduct

variable {K : Type} [Field K] {n : ℕ}

/-- The dimension bound is the dimension of the even Clifford algebra. -/
def Full (d : Fin n → K) : Prop :=
  ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
    (_ : FiniteDimensional K D) (_ : NoZeroDivisors D),
    Module.finrank K D ≤ 2^(n-1) ∧ ∃ g : Fin n → D, Relations d g

lemma swap_anti {D : Type} [Ring D] {u v : D} (h : u*v = -(v*u)) :
    v*u = -(u*v) := by rw [h, neg_neg]

lemma pair_anti {D : Type} [Ring D] {u v : D} (h : u*v = -(v*u)) :
    u*v*u = -(u*(u*v)) := by
  rw [mul_assoc, swap_anti h, mul_neg]

lemma prod_sq {D : Type} [Ring D] [Algebra K D] {u v : D} {a b : K} (h : u*v = -(v*u))
    (hu : u*u = algebraMap K D a) (hv : v*v = algebraMap K D b) :
    u*v*(u*v) = algebraMap K D (-(a*b)) := by
  rw [← mul_assoc, pair_anti h, neg_mul, mul_assoc, mul_assoc, hv, ← mul_assoc, hu,
    map_neg, map_mul]

variable [NeZero (2 : K)]

lemma Full.aniso {r : Fin n → K} (h : Full r) (hr : ∀ i, r i ≠ 0) : NoZero r := by
  obtain ⟨_, _, _, _, _, _, _, _, hg⟩ := h
  exact hg.aniso hr

lemma pair_nonsquare {D : Type} [Ring D] [Nontrivial D] [Algebra K D] [NoZeroDivisors D]
    {z u : D} (hz : z ≠ 0) (hu : u ≠ 0) (h : z*u = -(u*z)) {δ : K}
    (hs : z*z = algebraMap K D δ) : Fact (∀ r, r ^ 2 ≠ δ + 0 * r) := by
  constructor
  intro r hr
  rw [zero_mul, add_zero] at hr
  have he : z*z = algebraMap K D r * algebraMap K D r := by rw [hs, ← map_mul, ← sq, hr]
  apply anti_ne_comm K hz hu h
  rcases comm_squares (Algebra.commutes r z).symm he with hh | hh
  · rw [hh, Algebra.commutes]
  · rw [hh, neg_mul, mul_neg, Algebra.commutes]

set_option maxHeartbeats 800000 in
/-- Adjoining a square root of minus the product of two coefficients
splits their binary form. The remaining generators belong to the centralizer. -/
theorem Full.reduce {r : Fin (n+2) → K} (h : Full r) (hr : ∀ i, r i ≠ 0) (hn : 1 ≤ n) :
    ∃ (L : Type) (_ : Field L) (j : K →+* L) (w : L),
      w^2 = j (-(r 0 * r 1)) ∧ Full (fun i : Fin n => j (r i.succ.succ)) := by
  obtain ⟨D, _, _, _, _, _, hs, g, hg⟩ := h
  let z := g 0*g 1
  let δ := -(r 0*r 1)
  have hne (i) : g i ≠ 0 := by
    intro hi
    apply (map_ne_zero_iff _ (algebraMap K D).injective).mpr (hr i)
    rw [← hg.1, hi, zero_mul]
  have hz : z ≠ 0 := mul_ne_zero (hne _) (hne _)
  have hp := hg.2 0 1 (Fin.succ_ne_zero (0 : Fin (n+1))).symm
  have hu : z*g 0 = -(g 0*z) := pair_anti hp
  have hz2 : z*z = algebraMap K D δ := prod_sq hp (hg.1 _) (hg.1 _)
  have _ := pair_nonsquare hz (hne 0) hu hz2
  let L := QuadraticAlgebra K δ 0
  let j : K →+* L := algebraMap K L
  let C := commuting K z
  obtain ⟨alg, tower⟩ := commute_scalar hz2
  have hfd : FiniteDimensional L C := Module.Finite.of_restrictScalars_finite K L C
  have hc : Module.finrank L C ≤ 2^(n-1) := by
    have hb := commuting_bound (K := K) z (g 0) hz (hne _) hu
    change 2 * Module.finrank K C ≤ Module.finrank K D at hb
    rw [← Module.finrank_mul_finrank K L C, QuadraticAlgebra.finrank_eq_two] at hb
    have hpow : 2^(n+2-1) = 4 * 2^(n-1) := by
      rw [show n+2-1 = 2+(n-1) by omega, pow_add]
      rfl
    exact le_of_mul_le_mul_left (a := 4) (by
      rw [← hpow]
      simpa only [← mul_assoc, show (2:ℕ)*2 = 4 by decide] using hb.trans hs) (by decide)
  have hcomm (i : Fin n) : g i.succ.succ ∈ C := by
    apply (mem_commuting K z _).mpr
    exact (commute_prod (hg.2 i.succ.succ 0 (Fin.succ_ne_zero _))
      (hg.2 i.succ.succ 1 ((Fin.succ_injective _).ne (Fin.succ_ne_zero i)))).symm
  let v (i : Fin n) : C := ⟨g i.succ.succ, hcomm i⟩
  refine ⟨L, inferInstance, j, QuadraticAlgebra.omega, ?_, C, inferInstance, inferInstance,
    alg, hfd, inferInstance, hc, v, ?_, ?_⟩
  · rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  · intro i
    change v i * v i = algebraMap L C (algebraMap K L _)
    rw [← IsScalarTower.algebraMap_apply K L C]
    exact Subtype.ext (hg.1 _)
  · intro i k hik
    exact Subtype.ext (hg.2 i.succ.succ k.succ.succ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne hik)))

end Nine.Spin

namespace Nine.Spin

open scoped TensorProduct

variable {K : Type} [Field K] {n : ℕ}
variable [NeZero (2 : K)]

theorem Full.split_large {m : ℕ} {r : Fin n → K} (h : Full r)
    (hev : m%2 = 0) (hm : n-1 < m) (b : Fin (m+2) → K) :
    ∃ (E : Type) (_ : Field E) (f : K →+* E),
      ¬ NoZero (f ∘ b) ∧ Full (f ∘ r) := by
  obtain ⟨D, _, _, _, _, _, hs, g, hg⟩ := h
  obtain ⟨E, _, _, hb, hdom⟩ := split_smaller D hev
    (hs.trans_lt (Nat.pow_lt_pow_right (by decide) hm)) b
  have _ : Nontrivial (E ⊗[K] D) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K E D
      (algebraMap K E).injective
  exact ⟨E, inferInstance, algebraMap K E, hb, E ⊗[K] D, inferInstance, inferInstance,
    inferInstance, inferInstance, hdom, by rw [Module.finrank_baseChange]; exact hs,
    _, hg.tensor E⟩

end Nine.Spin

namespace Nine

open Five

variable {K : Type} [Field K] {n m l : ℕ} {a : Fin m → K} {d : Fin n → K}

lemma Frame.map {L : Type} [Field L] (h : Frame a d) (f : K →+* L) :
    Frame (f ∘ a) (f ∘ d) := by
  obtain ⟨hd, u, hu⟩ := h
  exact ⟨fun i => (map_ne_zero_iff _ f.injective).mpr (hd i), extend f u,
    Gram.map f (show Gram a d u from hu)⟩

lemma Frame.trans {e : Fin l → K} (h : Frame a d) (h' : Frame d e) : Frame a e := by
  obtain ⟨_, u, hu⟩ := h
  obtain ⟨he, v, hv⟩ := h'
  exact ⟨he, fun i => comb u (v i),
    fun i j => (comb_pair (show Gram a d u from hu) (v i) (v j)).trans (hv i j)⟩

lemma Frame.refl (ha : ∀ i, a i ≠ 0) : Frame a a := by
  refine ⟨ha, fun i => Pi.single i 1, fun i j => ?_⟩
  simp [Pi.single_apply, mul_ite]
  split_ifs with h1 h2 <;> grind

lemma Frame.head (h : Frame a d) {c : K} (hc : c ≠ 0) :
    Frame (Fin.cons c a : Fin (m+1) → K) (Fin.cons c d : Fin (n+1) → K) := by
  obtain ⟨hd, u, hu⟩ := h
  let t (i : Fin n) : Fin (m+1) → K := Fin.cons 0 (u i)
  let e : Fin (m+1) → K := Fin.cons 1 (0 : Fin m → K)
  refine ⟨Spin.head_ne hc hd, Fin.cons e t, Five.cons ?_ ?_ ?_⟩
  · intro i j
    unfold B
    rw [Fin.sum_univ_succ]
    simpa [t] using hu i j
  · simp [B, e, Fin.sum_univ_succ]
  · intro i
    simp [B, e, t, Fin.sum_univ_succ]

lemma B_sub_right (a x y z : Fin m → K) :
    B a x (y-z) = B a x y - B a x z := by
  simp [B, mul_sub, Finset.sum_sub_distrib]

lemma B_smul_right (a x y : Fin m → K) (t : K) :
    B a x (t • y) = t * B a x y := by
  simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma orthog_point (ha : ∀ i, a i ≠ 0) (x : Fin m → K) (hx : x ≠ 0) :
    ∃ y, B a x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨Pi.single i 1, ?_⟩
  simpa [B, Pi.single_apply, mul_ite] using mul_ne_zero (ha i) hi

variable [NeZero (2 : K)]

lemma orthog_regular (ha : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    {u : Fin n → Fin m → K} (hu : Gram a d u) (hn : n < m) :
    ∃ z, B a z z ≠ 0 ∧ ∀ i, B a (u i) z = 0 := by
  obtain ⟨x, hx, ho⟩ := Five.find a u hn
  obtain ⟨y, hy⟩ := orthog_point ha x hx
  let k (i) := B a (u i) y / d i
  let w := y - comb u k
  have hw (i) : B a (u i) w = 0 := by
    unfold w
    rw [B_sub_right, row hu, show k i = _ from rfl, div_mul_cancel₀ _ (hd i), sub_self]
  have hr : B a x w ≠ 0 := by
    unfold w
    rw [B_sub_right, comb_right]
    simpa only [fun i => (Five.symm a x (u i)).trans (ho i), mul_zero,
      Finset.sum_const_zero, sub_zero] using hy
  by_contra! h
  have qx : B a x x = 0 := by
    by_contra hn'
    obtain ⟨i, hi⟩ := h x hn'
    exact hi (ho i)
  have qw : B a w w = 0 := by
    by_contra hn'
    obtain ⟨i, hi⟩ := h w hn'
    exact hi (hw i)
  have q : B a (x+w) (x+w) ≠ 0 := by
    rw [B_add_norm, qx, qw, zero_add, zero_add]
    exact mul_ne_zero (two_ne_zero' K) hr
  obtain ⟨i, hi⟩ := h _ q
  exact hi (by rw [right_add, ho, hw, zero_add])

lemma extend_regular (ha : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    {u : Fin n → Fin m → K} (hu : Gram a d u) (l : ℕ) (hn : n + l ≤ m) :
    ∃ (e : Fin l → K) (v : Fin l → Fin m → K), (∀ i, e i ≠ 0) ∧ Gram a e v ∧
      ∀ i j, B a (u i) (v j) = 0 := by
  induction l with
  | zero =>
    exact ⟨0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ j => Fin.elim0 j⟩
  | succ l ih =>
    obtain ⟨e, v, he, hv, h⟩ := ih (by omega)
    have hde (i) : Fin.append d e i ≠ 0 := by
      cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> first
        | apply hd
        | apply he
    obtain ⟨z, hz, ho⟩ := orthog_regular ha hde (Gram_append hu hv h) (by omega)
    have hzu (i) : B a (u i) z = 0 := by simpa only [Fin.append_left] using ho (Fin.castAdd l i)
    have hzv (i) : B a (v i) z = 0 := by simpa only [Fin.append_right] using ho (Fin.natAdd n i)
    refine ⟨_, _, Spin.head_ne hz he, Five.cons hv rfl hzv, fun i j => ?_⟩
    cases j using Fin.cases <;> simp [hzu, h]

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m n : ℕ}

def hyp (c : K) (r : Fin n → K) : Fin (n+2) → K := Fin.cons c (Fin.cons (-c) r)

lemma hyp_map {L : Type} [Field L] (f : K →+* L) (c : K) (r : Fin n → K) :
    f ∘ hyp c r = hyp (f c) (f ∘ r) := by
  unfold hyp
  rw [Spin.map_head, Spin.map_head, map_neg]

lemma Frame.hyp {a : Fin m → K} {d : Fin n → K} (h : Frame a d) {c : K} (hc : c ≠ 0) :
    Frame (Nine.hyp c a) (Nine.hyp c d) :=
  (h.head (neg_ne_zero.mpr hc)).head hc

lemma frame_hyp_ne {a : Fin m → K} {d : Fin n → K} {c : K}
    (h : Frame a (hyp c d)) : c ≠ 0 ∧ ∀ i, d i ≠ 0 :=
  ⟨h.1 0, fun i => h.1 i.succ.succ⟩

lemma B_sub_norm (a x y : Fin m → K) :
    B a (x-y) (x-y) = B a x x + B a y y - 2*B a x y := by
  rw [B_sub_right, Five.symm a (x-y) x, Five.symm a (x-y) y,
    B_sub_right, B_sub_right, Five.symm a y x]
  ring

lemma hyp_pair (a : Fin m → K) (ha : ∀ i, a i ≠ 0) (h : ¬ NoZero a) :
    ∃ (c : K) (y z : Fin m → K), c ≠ 0 ∧ B a y y = c ∧ B a z z = -c ∧ B a y z = 0 := by
  unfold NoZero at h
  push Not at h
  obtain ⟨x, hx, hn⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let y := (Pi.single i 1 : Fin m → K)
  have hy : B a y y = a i := by simp [B, y, Pi.single_apply]
  have hxy : B a x y ≠ 0 := by
    simpa [B, y, Pi.single_apply, mul_ite] using mul_ne_zero (ha i) hi
  let t := a i / B a x y
  have he : B a (t • x) y = a i := by
    rw [Five.symm, B_smul_right, Five.symm]
    exact div_mul_cancel₀ _ hxy
  refine ⟨a i, y, t • x - y, ha i, hy, ?_, ?_⟩
  · rw [B_sub_norm, he, hy, scale_norm, Five.self, hx]
    ring
  · rw [B_sub_right, Five.symm, he, hy, sub_self]

theorem split_hyp [NeZero (2 : K)] (a : Fin (n+2) → K)
    (ha : ∀ i, a i ≠ 0) (h : ¬ NoZero a) :
    ∃ c : K, ∃ d : Fin n → K, Frame a (hyp c d) := by
  obtain ⟨c, y, z, hc, hy, hz, ho⟩ := hyp_pair a ha h
  have hnc := neg_ne_zero.mpr hc
  have hu : Gram a ![c, -c] ![y,z] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hy, hz, ho, (Five.symm a z y).trans ho]
  have hd (i : Fin 2) : ![c, -c] i ≠ 0 := by
    fin_cases i <;> simp [hc]
  obtain ⟨d, v, hd', hv, hv'⟩ := extend_regular ha hd hu n (by omega)
  have hzy : B a z y = 0 := (Five.symm _ _ _).trans ho
  have hzy' (j) : B a (v j) z = 0 := (Five.symm _ _ _).trans (hv' 1 j)
  have hyy' (j) : B a (v j) y = 0 := (Five.symm _ _ _).trans (hv' 0 j)
  refine ⟨c, d, Spin.head_ne hc (Spin.head_ne hnc hd'), _,
    Five.cons (Five.cons hv hz hzy') hy ?_⟩
  intro i
  cases i using Fin.cases <;> simp [hzy, hyy']

lemma Frame.scale_axes {a : Fin m → K} {d : Fin n → K}
    (h : Frame a d) (s : Fin n → K) (hs : ∀ i, s i ≠ 0) :
    Frame a (fun i => s i ^ 2 * d i) := by
  obtain ⟨hd, u, hu⟩ := h
  refine ⟨fun i => mul_ne_zero (pow_ne_zero _ (hs i)) (hd i), fun i => s i • u i, ?_⟩
  change Gram a d u at hu
  change Gram a _ _
  intro i j
  rw [B_smul_right, Five.symm, B_smul_right, hu j i]
  by_cases he : j = i
  · subst j
    rw [if_pos rfl, if_pos rfl]
    ring
  · rw [if_neg he, if_neg (Ne.symm he), mul_zero, mul_zero]

theorem binary_hyp (a : Fin (n+2) → K) (ha : ∀ i, a i ≠ 0) (w : K)
    (hw : w^2 = -(a 0*a 1)) :
    Frame a (hyp (a 0) (fun i : Fin n => a i.succ.succ)) := by
  have hn : w ≠ 0 := fun h => neg_ne_zero.mpr (mul_ne_zero (ha _) (ha _))
    (hw.symm.trans (by simp [h]))
  let t : Fin (n+2) → K := Fin.cons 1 (Fin.cons (w/a 1) (fun _ : Fin n => 1))
  have ht (i) : t i ≠ 0 := by
    cases i using Fin.cases
    · simp [t]
    · next j =>
      cases j using Fin.cases <;> simp [t, div_ne_zero hn (ha 1)]
  have he : (fun i => t i ^ 2 * a i) = hyp (a 0) (fun i : Fin n => a i.succ.succ) := by
    funext i
    cases i using Fin.cases
    · simp [hyp, t]
    · next j =>
      cases j using Fin.cases
      · change (w/a 1)^2 * a 1 = -(a 0)
        rw [div_pow, hw]
        field_simp [ha]
      · simp [hyp, t]
  rw [← he]
  exact (Frame.refl ha).scale_axes t ht

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m : ℕ}

def TwoPlanes (a : Fin 9 → K) (r : Fin 5 → K) : Prop :=
  ∃ (x y c : K), c ≠ 0 ∧ Frame a (hyp x (hyp y (c • r)))

lemma map_scale_diag {L : Type} [Field L] (j : K →+* L) (c : K) (v : Fin m → K) :
    j ∘ (c • v) = j c • (j ∘ v) := by
  funext i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]

lemma Frame.map_hyp {L : Type} [Field L] {a : Fin m → K} {n : ℕ} {d : Fin n → K}
    {x : K} (h : Frame a (Nine.hyp x d)) (j : K →+* L)
    {l : ℕ} {v : Fin l → L} (h' : Frame (j ∘ d) v) :
    Frame (j ∘ a) (Nine.hyp (j x) v) := by
  have hh := h.map j
  rw [hyp_map] at hh
  exact hh.trans (h'.hyp (frame_hyp_ne hh).1)

lemma map_ne_diag {L : Type} [Field L] (f : K →+* L) {v : Fin m → K}
    (hv : ∀ i, v i ≠ 0) (i) : (f ∘ v) i ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hv i)

variable [NeZero (2 : K)]

theorem two_of_seven {a : Fin 9 → K} {s : Fin 7 → K} {x t : K}
    (h : Frame a (hyp x (t • s))) (ht : t ≠ 0)
    (hs : Spin.Full s) (hn : ∀ i, s i ≠ 0) :
    ∃ (L : Type) (_ : Field L) (f : K →+* L) (r : Fin 5 → L),
      TwoPlanes (f ∘ a) r ∧ Spin.Full r ∧ ∀ i, r i ≠ 0 := by
  obtain ⟨L, _, f, w, hw, hr⟩ := hs.reduce (n := 5) hn (by decide)
  let r (i : Fin 5) := f (s i.succ.succ)
  let v := f ∘ (t • s)
  have h0 : (f t * w)^2 = -(v 0*v 1) := by
    simp only [v, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow, hw, map_neg]
    ring
  have hv (i) : v i ≠ 0 := map_ne_diag f (frame_hyp_ne h).2 i
  have hu := binary_hyp (n := 5) v hv (f t * w) h0
  have he : (fun i : Fin 5 => v i.succ.succ) = f t • r := by
    funext i
    simp [v, r]
  rw [he] at hu
  exact ⟨L, inferInstance, f, r,
    ⟨f x, v 0, f t, (map_ne_zero_iff _ f.injective).mpr ht, h.map_hyp f hu⟩, hr,
    fun i => (map_ne_zero_iff _ f.injective).mpr (hn _)⟩

end Nine

namespace Nine.Spin

open Matrix

variable {D : Type} [DivisionRing D]

lemma nil_line (N : Matrix (Fin 2) (Fin 2) D) (hn : N ≠ 0) (hs : N*N = 0) :
    ∃ v : Fin 2 → D, v ≠ 0 ∧ ∀ X : Matrix (Fin 2) (Fin 2) D,
      X*N = -(N*X) → ∃ c : D, v ᵥ* X = c • v := by
  let f := N.vecMulLinear
  have hk : LinearMap.ker f ≠ ⊤ := by
    intro h
    apply hn
    apply Matrix.ext_of_single_vecMul
    intro i
    rw [Matrix.vecMul_zero]
    exact LinearMap.mem_ker.mp (show Pi.single i 1 ∈ LinearMap.ker f from h.symm ▸ trivial)
  have hr : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [f, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hs, Matrix.vecMul_zero]
  have hdim : Module.finrank D (LinearMap.ker f) = 1 := by
    have lt := Submodule.finrank_lt hk
    have rk := f.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at lt rk
    have le := Submodule.finrank_mono hr
    omega
  obtain ⟨v, hv, hv0⟩ := (LinearMap.ker f).ne_bot_iff.mp (Submodule.isAtom_iff_finrank_eq_one.mpr hdim).ne_bot
  refine ⟨v, hv0, fun X hx => ?_⟩
  have hk' : v ᵥ* X ∈ LinearMap.ker f := by
    have hz : v ᵥ* N = 0 := LinearMap.mem_ker.mp hv
    rw [LinearMap.mem_ker]
    change v ᵥ* X ᵥ* N = 0
    rw [vecMul_vecMul, hx, vecMul_neg, ← vecMul_vecMul, hz, zero_vecMul, neg_zero]
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hdim hv hv0] at hk'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hk'
  exact ⟨c, hc.symm⟩

variable {K : Type} [Field K] [Algebra K D] {n : ℕ}

lemma nil_restrict {r : Fin n → K} {g : Fin n → Matrix (Fin 2) (Fin 2) D}
    (h : Relations r g) (N : Matrix (Fin 2) (Fin 2) D) (hn : N ≠ 0) (hs : N*N = 0)
    (ha : ∀ i, g i*N = -(N*g i)) : ∃ u : Fin n → D, Relations r u := by
  obtain ⟨v, hv, he⟩ := nil_line N hn hs
  choose u hu using fun i => he (g i) (ha i)
  have hp (i j) : v ᵥ* (g i * g j) = (u i * u j) • v := by
    rw [← vecMul_vecMul, hu, smul_vecMul, hu, smul_smul]
  have hi : Function.Injective (fun x : D => x • v) := by
    intro x y hxy
    change x • v = y • v at hxy
    have h0 : (x-y) • v = 0 := by rw [sub_smul, hxy, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv)
  refine ⟨u, ?_, ?_⟩
  · intro i
    apply hi
    change (u i * u i) • v = algebraMap K D (r i) • v
    rw [← hp, h.1, Algebra.algebraMap_eq_smul_one, vecMul_smul, vecMul_one]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  · intro i j hij
    apply hi
    change (u i * u j) • v = -(u j * u i) • v
    rw [neg_smul, ← hp, ← hp, h.2 i j hij, vecMul_neg]

lemma matrix_tail [NeZero (2 : K)]
    {g : Fin (n+2) → Matrix (Fin 2) (Fin 2) D} {a : K} {r : Fin n → K}
    (h : Relations (hyp a r) g) (ha : a ≠ 0) :
    ∃ u : Fin n → D, Relations r u := by
  let i := (0 : Fin (n+2))
  let j := (0 : Fin (n+1)).succ
  let N := g i + g j
  have hi : g i * g i = algebraMap K _ a := h.1 _
  have hj : g j * g j = algebraMap K _ (-a) := h.1 _
  have hij : g i * g j = -(g j * g i) := h.2 i j (Fin.succ_ne_zero _).symm
  have hn : N ≠ 0 := by
    intro h0
    have he := add_eq_zero_iff_eq_neg.mp h0
    have eq : a = -a := by
      apply (algebraMap K (Matrix (Fin 2) (Fin 2) D)).injective
      rw [← hi, ← hj, he, neg_mul_neg]
    exact mul_ne_zero (two_ne_zero' K) ha (by rw [two_mul, add_eq_zero_iff_eq_neg]; exact eq)
  have hs : N*N = 0 := by
    unfold N
    rw [add_mul, mul_add, mul_add, hi, hj, hij, map_neg]
    abel
  have hg : Relations r (fun k : Fin n => g k.succ.succ) := h.tail.tail
  apply nil_restrict hg N hn hs
  intro k
  have hki : k.succ.succ ≠ i := Fin.succ_ne_zero _
  have hkj : k.succ.succ ≠ j := (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
  rw [show N = g i + g j from rfl, mul_add, add_mul, h.2 _ _ hki, h.2 _ _ hkj, neg_add]

end Nine.Spin

namespace Nine.Spin

open Five CliffordAlgebra
open scoped TensorProduct

variable {K : Type} [Field K] [NeZero (2 : K)]

lemma matrix_generators {m : ℕ} [NeZero m] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0) {D : Type}
    [DivisionRing D] [Algebra K D] (e : EvenAlg a ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    ∃ g : Fin 9 → Matrix (Fin m) (Fin m) D, Relations ((∏ i, a i) • a) g := by
  let q := QuadraticMap.weightedSumSquares K a
  let d := ∏ i, a i
  obtain ⟨z, hz, hc, hodd, _⟩ := volume_nine a ha
  let b (i : Fin 9) := (Pi.single i 1 : Fin 9 → K)
  have mem (i) : ι q (b i) * z ∈ even q := by
    have h := SetLike.mul_mem_graded (ι_mem_evenOdd_one q (b i)) hodd
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at h
    exact h
  let g (i) : even q := ⟨ι q (b i) * z, mem i⟩
  have mul (i j) : (g i * g j).val = ι q (b i) * ι q (b j) * (z * z) := by
    change ι q (b i) * z * (ι q (b j) * z) = _
    rw [← mul_assoc, mul_assoc (ι q (b i)), ← (hc (b j)).eq]
    simp only [q, mul_assoc]
  have h : Relations (d • a) g := by
    constructor
    · intro i
      apply Subtype.ext
      change (g i * g i).val = algebraMap K (CliffordAlgebra q) (d * a i)
      have hq : q (b i) = a i := by simp [q, b, Pi.single_apply]
      rw [mul, ι_sq_scalar, hq, ← sq z, hz, mul_comm d, map_mul]
    · intro i j hij
      have ho : q.IsOrtho (b i) (b j) := by
        rw [QuadraticMap.isOrtho_def]
        simp only [q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Pi.add_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : k = i
        · subst k
          simp [b, hij]
        · simp [b, h]
      apply Subtype.ext
      change (g i * g j).val = -(g j * g i).val
      rw [mul, mul, ι_mul_ι_comm_of_isOrtho ho, neg_mul]
  exact ⟨_, h.morphism e.toAlgHom⟩

lemma Relations.rebase {A : Type} [Ring A] [Nontrivial A] [Algebra K A] {m n : ℕ}
    {a : Fin m → K} {c : K} {g : Fin m → A} {d : Fin n → K}
    (hg : Relations (c • a) g) (h : Frame a d) :
    ∃ u : Fin n → A, Relations (c • d) u := by
  obtain ⟨_, v, hv⟩ := h
  have hb (i j) : B (c • a) (v i) (v j) = c * (if i = j then d i else 0) := by
    rw [← hv i j]
    simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun i => vec g (v i), fun i => ?_, fun i j hij => ?_⟩
  · rw [hg.square, hb, if_pos rfl]
    rfl
  · apply hg.ortho
    rw [hb, if_neg hij, mul_zero]

lemma split_nine (D : Type) [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    (hd : Module.finrank K D = 64) (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E),
      ¬ NoZero (algebraMap K E ∘ a) ∧ NoZeroDivisors (E ⊗[K] D) := by
  rcases split_or_frame (n := 7) D a (ha 0) with h | ⟨g, hg⟩
  · exact h
  exfalso
  apply KaplanskyIndex.no_frame_below_pow (K := K) (A := D) (I := Fin 8)
    (by decide) (by rw [hd]; decide) (coeffs a) (coeffs_ne a ha)
  exact ⟨g, fun i => (sq _).trans (hg.1 _), hg.2⟩

set_option maxHeartbeats 1000000 in
theorem full_seven {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0) (h : IndexEight K (EvenAlg a)) :
    ∃ (E : Type) (_ : Field E) (f : K →+* E) (s : Fin 7 → E) (x t : E),
      Frame (f ∘ a) (hyp x (t • s)) ∧ t ≠ 0 ∧ Full s ∧ ∀ i, s i ≠ 0 := by
  obtain ⟨D, _, _, _, hd, ⟨e⟩⟩ := h
  obtain ⟨g, hg⟩ := matrix_generators ha e
  obtain ⟨E, _, _, hz, hdom⟩ := split_nine D hd a ha
  let f := algebraMap K E
  let B := E ⊗[K] D
  have _ : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  let _ : Nontrivial B :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K E D f.injective
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional E B
  let d := f (∏ i, a i)
  have hne : d ≠ 0 := (map_ne_zero_iff _ f.injective).mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i))
  let φ : (E ⊗[K] Matrix (Fin 2) (Fin 2) D) →ₐ[E] Matrix (Fin 2) (Fin 2) B :=
    Algebra.TensorProduct.lift (Algebra.ofId E _)
      (Algebra.TensorProduct.includeRight : D →ₐ[K] E ⊗[K] D).mapMatrix
      (fun r _ => Algebra.commutes r _)
  have hg' := ((hg.tensor E).morphism φ)
  rw [map_scale_diag] at hg'
  obtain ⟨x, r, hu⟩ := split_hyp (n := 7) _ (map_ne_diag f ha) hz
  obtain ⟨hx, hr⟩ := frame_hyp_ne hu
  obtain ⟨u, hU⟩ := hg'.rebase hu
  have he : d • hyp x r = hyp (d*x) (d • r) := by
    funext i
    cases i using Fin.cases
    · simp [hyp]
    · next j => cases j using Fin.cases <;> simp [hyp]
  change Relations (d • hyp x r) u at hU
  rw [he] at hU
  obtain ⟨v, hv⟩ := matrix_tail hU (mul_ne_zero hne hx)
  have hbr : Module.finrank E B = 64 := by rw [Module.finrank_baseChange]; exact hd
  refine ⟨E, inferInstance, f, d • r, x, d⁻¹, ?_, inv_ne_zero hne,
    ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hbr.le, v, hv⟩,
    fun i => mul_ne_zero hne (hr i)⟩
  rw [inv_smul_smul₀ hne]
  exact hu

end Nine.Spin

namespace Nine

open Five

variable {K : Type} [Field K] {m n k : ℕ} {a : Fin m → K} {d : Fin n → K}

/-- A point of the orthogonal Grassmannian, given with an ordered basis. -/
def IsotropicSpace (a : Fin m → K) (k : ℕ) : Prop :=
  ∃ f : (Fin k → K) →ₗ[K] (Fin m → K), Function.Injective f ∧
    ∀ x y, B a (f x) (f y) = 0

def WittBound (a : Fin m → K) (k : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] (Fin m → K)), Function.Injective f →
    (∀ x y, B a (f x) (f y) = 0) → Module.finrank K V ≤ k

lemma WittBound.le (h : WittBound a k) (hs : IsotropicSpace a n) : n ≤ k := by
  obtain ⟨f, hi, hf⟩ := hs
  simpa using h _ f hi hf

lemma NoZero.witt (h : NoZero a) : WittBound a 0 := by
  intro V _ _ _ f hi hf
  have h0 (x : V) : x = 0 := hi ((h (f x) ((Five.self a (f x)).symm.trans (hf x x))).trans
    (map_zero f).symm)
  have _ : Subsingleton V := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  exact Module.finrank_zero_of_subsingleton.le

lemma B_hyp (c : K) (x y : Fin (m+2) → K) : B (hyp c a) x y =
    c * x 0 * y 0 + (-c) * x 1 * y 1 +
      B a (fun i => x i.succ.succ) (fun i => y i.succ.succ) := by
  unfold B hyp
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [add_assoc]

lemma WittBound.add_hyp (h : WittBound a k) {c : K} (hc : c ≠ 0) :
    WittBound (hyp c a) (k+1) := by
  intro V _ _ _ f hi hf
  classical
  let u := (LinearMap.proj (R := K) 0).comp f
  let w := (LinearMap.proj (R := K) 1).comp f
  let g : V →ₗ[K] (Fin m → K) := LinearMap.pi fun i =>
    (LinearMap.proj i.succ.succ).comp f
  have he (x y) : c * u x * u y + (-c) * w x * w y + B a (g x) (g y) = 0 := by
    exact (B_hyp (a := a) c (f x) (f y)).symm.trans (hf x y)
  let p := if u = w then u else u - w
  have hu (x : LinearMap.ker p) : u x = w x := by
    have hx := LinearMap.mem_ker.mp x.property
    by_cases h' : u = w
    · rw [h']
    · simpa only [p, if_neg h', LinearMap.sub_apply, sub_eq_zero] using hx
  have hg : Function.Injective (g.comp (LinearMap.ker p).subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hxg : g x = 0 := LinearMap.mem_ker.mp hx
    have hxu : u x = 0 := by
      by_cases h' : u = w
      · simpa only [p, if_pos h'] using LinearMap.mem_ker.mp x.property
      · by_contra hn
        apply h'
        ext y
        have hev := he x y
        rw [← hu x, hxg, show B a 0 (g y) = 0 by simp [B], add_zero] at hev
        apply mul_left_cancel₀ (mul_ne_zero hc hn)
        linear_combination hev
    apply Subtype.ext
    apply hi
    change f x.val = f 0
    rw [map_zero]
    funext i
    cases i using Fin.cases
    · exact hxu
    · next j =>
      cases j using Fin.cases
      · exact (hu x).symm.trans hxu
      · exact congrFun hxg _
  have hr := h _ _ hg (by
    intro x y
    have e := he x y
    rw [hu x, hu y] at e
    change B a (g x) (g y) = 0
    linear_combination e)
  have hb := Submodule.finrank_le (LinearMap.range p)
  rw [Module.finrank_self] at hb
  rw [← LinearMap.finrank_range_add_finrank_ker p]
  omega

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m n k : ℕ} {a : Fin m → K} {d : Fin n → K}

theorem Frame.linear (h : Frame a d) :
    ∃ f : (Fin n → K) →ₗ[K] (Fin m → K), Function.Injective f ∧
      ∀ x y, B a (f x) (f y) = B d x y := by
  obtain ⟨hd, u, hu⟩ := h
  change Gram a d u at hu
  let T : (Fin n → K) →ₗ[K] (Fin m → K) :=
    { toFun := comb u
      map_add' := by
        intro x y
        funext i
        simp [comb, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext i
        simp [comb, Finset.mul_sum, mul_assoc] }
  refine ⟨T, ?_, comb_pair hu⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  exact comb_zero hu hd x (LinearMap.mem_ker.mp hx)

lemma Frame.space (h : Frame a d) (hs : IsotropicSpace d k) : IsotropicSpace a k := by
  obtain ⟨f, hi, hf⟩ := h.linear
  obtain ⟨g, hj, hg⟩ := hs
  exact ⟨f.comp g, hi.comp hj, fun x y => (hf _ _).trans (hg x y)⟩

lemma Frame.witt {b : Fin m → K} (h : Frame a b) (hw : WittBound b k) : WittBound a k := by
  obtain ⟨f, hi, hf⟩ := h.linear
  let e := LinearEquiv.ofBijective f ⟨hi, LinearMap.surjective_of_injective hi⟩
  intro V _ _ _ g hj hg
  refine hw V (e.symm.toLinearMap.comp g) (e.symm.injective.comp hj) ?_
  intro x y
  change B b (e.symm (g x)) (e.symm (g y)) = 0
  rw [← hf]
  change B a (e (e.symm (g x))) (e (e.symm (g y))) = 0
  rw [e.apply_symm_apply, e.apply_symm_apply, hg]

lemma IsotropicSpace.zero (a : Fin m → K) : IsotropicSpace a 0 := by
  refine ⟨0, fun x y _ => Subsingleton.elim x y, fun x y => ?_⟩
  simp [B]

lemma IsotropicSpace.add_hyp (h : IsotropicSpace a k) (c : K) :
    IsotropicSpace (hyp c a) (k+1) := by
  obtain ⟨f, hi, hf⟩ := h
  let t : (Fin (k+1) → K) →ₗ[K] (Fin k → K) := LinearMap.pi fun i => LinearMap.proj i.succ
  let g : (Fin (k+1) → K) →ₗ[K] (Fin (m+2) → K) :=
    { toFun := fun x => Fin.cons (x 0) (Fin.cons (x 0) (f (t x)))
      map_add' := by
        intro x y
        funext i
        cases i using Fin.cases
        · simp
        · next j => cases j using Fin.cases <;> simp
      map_smul' := by
        intro r x
        funext i
        cases i using Fin.cases
        · simp
        · next j => cases j using Fin.cases <;> simp }
  have hl (x) (i : Fin m) : g x i.succ.succ = f (t x) i := by
    simp [g]
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy
    have he : t x = t y := hi (by
      funext i
      rw [← hl, ← hl, hxy])
    funext i
    cases i using Fin.cases
    · exact congrFun hxy 0
    · exact congrFun he _
  · intro x y
    rw [B_hyp]
    simp only [hl]
    change c * x 0 * y 0 + (-c) * x 0 * y 0 + B a (f (t x)) (f (t y)) = 0
    rw [hf]
    ring

end Nine

namespace Nine

open Five Module Submodule

variable {K : Type} [Field K] {m k : ℕ} {a : Fin m → K}

/-- Field-valued points of the orthogonal Grassmannian. -/
structure OGr (a : Fin m → K) (k : ℕ) where
  carrier : Submodule K (Fin m → K)
  dim : finrank K carrier = k
  perp : ∀ x ∈ carrier, ∀ y ∈ carrier, B a x y = 0

theorem space_iff : IsotropicSpace a k ↔ Nonempty (OGr a k) := by
  constructor
  · rintro ⟨f, hi, hf⟩
    refine ⟨f.range, by rw [LinearMap.finrank_range_of_inj hi]; simp, ?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hf x y
  · rintro ⟨A⟩
    let e := LinearEquiv.ofFinrankEq (R := K) (Fin k → K) A.carrier (by simp [A.dim])
    exact ⟨A.carrier.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective,
      fun x y => A.perp _ (e x).property _ (e y).property⟩

namespace OGr

def pair (a x : Fin m → K) : (Fin m → K) →ₗ[K] K where
  toFun := B a x
  map_add' := right_add a x
  map_smul' c y := B_smul_right a x y c

end OGr
end Nine

namespace Nine

open IntermediateField Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]

/-- A finite generating tuple has full transcendence degree only if it is independent. -/
lemma independent_of_trdeg [Finite ι] (x : ι → L)
    (h : #ι ≤ Algebra.trdeg K (adjoin K (Set.range x))) : AlgebraicIndependent K x := by
  let A := Algebra.adjoin K (Set.range x)
  let E := adjoin K (Set.range x)
  have he := trdeg_add_eq K A (A := E)
  rw [trdeg_eq_zero (R := ↥A), add_zero] at he
  let y : ι → A := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  have ht : Algebra.adjoin K (Set.range y) = ⊤ := by
    have hy : Set.range y = (Subtype.val : A → L) ⁻¹' Set.range x := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact Set.mem_range_self i
      · rintro ⟨i, hi⟩
        exact ⟨i, Subtype.ext hi⟩
    rw [hy]
    exact Algebra.adjoin_adjoin_coe_preimage
  have _ : Algebra.IsIntegral (Algebra.adjoin K (Set.range y)) A := by
    apply Algebra.isIntegral_of_surjective
    intro z
    exact ⟨⟨z, by rw [ht]; trivial⟩, rfl⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K y
    (h.trans he.ge)
  exact hb.1.map' (f := A.val) Subtype.val_injective

end Nine

namespace Nine

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K : Type} [Field K] [NeZero (2 : K)] {a : Fin 9 → K}

lemma domain_snoc (ha : ∀ i, a i ≠ 0) (h : NoZeroDivisors (EvenAlg a)) :
    NoZero (Fin.snoc a (-(∏ i, a i)) : Fin 10 → K) := by
  by_contra h'
  obtain ⟨x, hx⟩ := (append_test a (aniso_of_even_domain a ha) _).mp h'
  exact not_domain_of_det a ha x hx h

set_option maxHeartbeats 900000 in
theorem HighIndex.to_eight (ha : ∀ i, a i ≠ 0) (h : HighIndex a) :
    ∃ (E : Type) (_ : Field E) (f : K →+* E), IndexEight E (EvenAlg (f ∘ a)) := by
  rcases h with h | h
  · let b : Fin 10 → K := Fin.snoc a (-(∏ i, a i))
    have hb : NoZero b := domain_snoc ha h
    have hn := anisotropic_ten_coeff_ne_zero b hb
    have _ : Fact (∀ r, r^2 ≠ radicand b + 0*r) := ⟨quadric_radicand_not_sq b hn⟩
    let Q := QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) (radicand b) 0
    let f := algebraMap K Q
    have _ : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) f.injective
    refine ⟨Q, inferInstance, f, (high_next a ha (.inl h) b hb).resolve_left ?_⟩
    intro hd
    have hm : (Fin.snoc (f ∘ a) (-(∏ i, (f ∘ a) i)) : Fin 10 → Q) = f ∘ b := by
      funext i
      change Fin (9 + 1) at i
      cases i using Fin.lastCases <;>
        simp only [Function.comp_apply, b, Fin.snoc_last, Fin.snoc_castSucc, map_neg, map_prod]
    have hq := domain_snoc (map_ne_diag f ha) hd
    rw [hm] at hq
    obtain ⟨v, hv, hvq⟩ := quadric_isotropic_point b hn
    exact hv (hq v hvq)
  · exact ⟨K, inferInstance, RingHom.id K, h⟩

end Nine

namespace Nine

open Submodule Module
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K L M : Type} [Field K] [Field L] [Field M] {a : Fin 9 → K}

/-- Scalar extension of a linear subspace inside a coordinate space. -/
def scalarSpace {n : ℕ} (S : Submodule L (Fin n → L)) (f : L →+* M) :
    Submodule M (Fin n → M) :=
  span M ((fun x => f ∘ x) '' (S : Set (Fin n → L)))

end Nine

namespace Nine.Geo

open Module Submodule Five

variable {m n : ℕ} {K L E R : Type} [Field K] [Field L] [Field E] [CommRing R]

def UnitRows (p : Fin n → Fin m) (u : Fin n → Fin m → R) : Prop :=
  ∀ i j, u i (p j) = if i = j then 1 else 0

def rowSpace (u : Fin n → Fin m → L) : Submodule L (Fin m → L) :=
  span L (Set.range u)

lemma row_mem (u : Fin n → Fin m → L) (i) : u i ∈ rowSpace u :=
  subset_span (Set.mem_range_self i)

variable {p : Fin n → Fin m} {u : Fin n → Fin m → L} {U : Submodule L (Fin m → L)}

lemma UnitRows.map {z : Fin n → Fin m → R} (h : UnitRows p z) (f : R →+* E) :
    UnitRows p (fun i => f ∘ z i) := by
  intro i j
  simp [h i j, apply_ite f]

lemma UnitRows.pivot (h : UnitRows p u) (x : Fin n → L) (j) :
    comb u x (p j) = x j := by simp [comb, h _ _, mul_ite]

lemma UnitRows.dim (h : UnitRows p u) : finrank L (rowSpace u) = n := by
  have hi : LinearIndependent L u := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx j
    rw [← h.pivot x j]
    simpa [comb] using congrFun hx (p j)
  rw [rowSpace, finrank_span_eq_card hi, Fintype.card_fin]

lemma UnitRows.rows (h : UnitRows p u) (hd : finrank L U = n)
    (hu : ∀ i, u i ∈ U) : rowSpace u = U := by
  refine eq_of_le_of_finrank_le (span_le.mpr (Set.range_subset_iff.mpr hu)) ?_
  exact h.dim.ge.trans' hd.le

lemma rowSpace_map (u : Fin n → Fin m → L) (f : L →+* E) :
    scalarSpace (rowSpace u) f = rowSpace (fun i => f ∘ u i) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ span L (Set.range u) at hx
    change f ∘ x ∈ rowSpace (fun i => f ∘ u i)
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact row_mem _ i
    | zero =>
      rw [show f ∘ (0 : Fin m → L) = 0 by ext; simp]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show f ∘ (x + y) = (f ∘ x) + (f ∘ y) by ext; simp]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [show f ∘ (a • x) = f a • (f ∘ x) by ext; simp]
      exact Submodule.smul_mem _ _ hx
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨_, row_mem _ i, rfl⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule

variable {m n : ℕ} {L : Type} [Field L]

lemma cut_rank {U : Submodule L (Fin m → L)} (h : finrank L U = n + 1)
    (p : (Fin m → L) →ₗ[L] L) (hp : ∃ v ∈ U, p v ≠ 0) :
    finrank L (U ⊓ p.ker : Submodule L _) = n := by
  obtain ⟨v, hv, hn⟩ := hp
  have hlt : finrank L (U ⊓ p.ker : Submodule L _) < n + 1 := by
    by_contra! h'
    have e := eq_of_le_of_finrank_le (inf_le_left (a := U) (b := p.ker))
      (h.le.trans h')
    exact hn (LinearMap.mem_ker.mp ((inf_eq_left.mp e) hv))
  have hu := finrank_sup_add_finrank_inf_eq U p.ker
  rw [h] at hu
  have hf := p.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le p.range
  rw [finrank_self] at hl
  have ht := Submodule.finrank_le (U ⊔ p.ker : Submodule L _)
  omega

variable (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Algebra R L] [IsFractionRing R L]

lemma unit_vector {U : Submodule L (Fin m → L)} (h : 0 < finrank L U) :
    ∃ (v : Fin m → R) (j : Fin m), v j = 1 ∧ algebraMap R L ∘ v ∈ U := by
  obtain ⟨u, hu⟩ := finrank_pos_iff_exists_ne_zero.mp h
  have hn : ∃ i, u.val i ≠ 0 := by
    by_contra! hz
    exact hu (Subtype.ext (funext hz))
  obtain ⟨j, hj⟩ := hn
  let w := ValuationRing.valuation R L
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_max_image (fun i => w (u.val i))
    ⟨j, Finset.mem_univ j⟩
  have hne : u.val l ≠ 0 := by
    intro h0
    have hw := hl j (Finset.mem_univ _)
    simp [hj, h0] at hw
  have hx (i) : ∃ x, algebraMap R L x = u.val i / u.val l := by
    apply (ValuationRing.mem_integer_iff R L _).mp
    change w (u.val i / u.val l) ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (by exact pos_iff_ne_zero.mpr (by simpa using hne))).mpr
      (hl i (Finset.mem_univ _))
  choose v hv using hx
  refine ⟨v, l, (IsFractionRing.injective R L) ?_, ?_⟩
  · rw [hv, div_self hne, map_one]
  · rw [show algebraMap R L ∘ v = (u.val l)⁻¹ • u.val by
      ext i; simp [hv, div_eq_mul_inv, mul_comm]]
    exact U.smul_mem _ u.property

set_option maxHeartbeats 600000 in
theorem integral_chart (U : Submodule L (Fin m → L)) (hd : finrank L U = n) :
    ∃ (p : Fin n → Fin m) (u : Fin n → Fin m → R), UnitRows p u ∧
      rowSpace (fun i => algebraMap R L ∘ u i) = U := by
  induction n generalizing U with
  | zero =>
    let u : Fin 0 → Fin m → R := Fin.elim0
    let p : Fin 0 → Fin m := Fin.elim0
    have h : UnitRows p u := fun i => i.elim0
    exact ⟨p, u, h, (h.map _).rows hd fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v, j, hj, hv⟩ := unit_vector R (U := U) (by omega)
    let q : (Fin m → L) →ₗ[L] L := LinearMap.proj j
    have hp : ∃ x ∈ U, q x ≠ 0 := ⟨_, hv, by simp [q, hj]⟩
    obtain ⟨p, u, hu, he⟩ := ih _ (cut_rank hd q hp)
    have hm (i) : algebraMap R L ∘ u i ∈ U ⊓ q.ker := he ▸ row_mem _ i
    have hz (i) : u i j = 0 := (IsFractionRing.injective R L) (by
      rw [map_zero]; exact LinearMap.mem_ker.mp (hm i).2)
    let w : Fin m → R := v - ∑ i, v (p i) • u i
    have hj' : w j = 1 := by simp [w, Finset.sum_apply, hz, hj]
    have hw (i) : w (p i) = 0 := by simp [w, Finset.sum_apply, hu _ _, mul_ite]
    let p' : Fin (n+1) → Fin m := Fin.cons j p
    let u' : Fin (n+1) → Fin m → R := Fin.cons w u
    have hu' : UnitRows p' u' := by
      intro i l
      cases i using Fin.cases <;> cases l using Fin.cases <;>
        simp [p', u', hj', hw, hz, hu _ _]
      exact Ne.symm (Fin.succ_ne_zero _)
    refine ⟨p', u', hu', (hu'.map _).rows hd ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      have h : algebraMap R L ∘ w = algebraMap R L ∘ v -
          ∑ i, algebraMap R L (v (p i)) • (algebraMap R L ∘ u i) := by
        ext l; simp only [w, Finset.sum_apply, Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, map_sub, map_sum, map_mul]
      change algebraMap R L ∘ w ∈ U
      rw [h]
      exact U.sub_mem hv (U.sum_mem fun i _ => U.smul_mem _ (hm i).1)
    | succ i =>
      simp only [u', Fin.cons_succ]
      exact (hm i).1

lemma chart (U : Submodule L (Fin m → L)) (hd : finrank L U = n) :
    ∃ (p : Fin n → Fin m) (u : Fin n → Fin m → L), UnitRows p u ∧ rowSpace u = U := by
  obtain ⟨p,u,h,e⟩ := integral_chart L U hd
  exact ⟨p,u,h,e⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule

variable {R S K L M k F : Type} [CommRing R] [CommRing S] [Field K] [Field L]
  [Field M] [Field k] [Field F] {m : ℕ}

theorem scalarSpace_dim (f : L →+* M) (A : Submodule L (Fin m → L)) :
    finrank M (scalarSpace A f) = finrank L A := by
  obtain ⟨p, u, h, he⟩ := chart A rfl
  rw [← he, rowSpace_map]
  exact (h.map f).dim.trans h.dim.symm

end Nine.Geo

namespace Nine.Geo

open Five Module Submodule LinearMap

variable {K : Type} [Field K] {m : ℕ} {a : Fin m → K}

def pairing (a : Fin m → K) : LinearMap.BilinForm K (Fin m → K) where
  toFun := OGr.pair a
  map_add' x y := by
    apply LinearMap.ext; intro z
    change B a (x+y) z = B a x z + B a y z
    rw [Five.symm, right_add, Five.symm a z x, Five.symm a z y]
  map_smul' c x := by
    apply LinearMap.ext; intro z
    change B a (c • x) z = c * B a x z
    rw [Five.symm, B_smul_right, Five.symm a z x]

lemma nondeg (ha : ∀ i, a i ≠ 0) : (pairing a).Nondegenerate := by
  constructor
  · intro x h
    by_contra hn
    obtain ⟨y,hy⟩ := orthog_point ha x hn
    exact hy (h y)
  · intro x h
    by_contra hn
    obtain ⟨y,hy⟩ := orthog_point ha x hn
    exact hy ((Five.symm _ _ _).trans (h y))

abbrev perp (a : Fin m → K) (W : Submodule K (Fin m → K)) :=
  (pairing a).orthogonal W

lemma perp_apply {W : Submodule K (Fin m → K)} {u v : Fin m → K}
    (hu : u ∈ W) (hv : v ∈ perp a W) : B a u v = 0 :=
  BilinForm.mem_orthogonal_iff.mp hv _ hu

lemma perp_rank (ha : ∀ i, a i ≠ 0) (W : Submodule K (Fin m → K)) :
    finrank K (perp a W) = m - finrank K W := by
  rw [perp, BilinForm.finrank_orthogonal (nondeg ha), finrank_pi, Fintype.card_fin]

variable [NeZero (2 : K)]

end Nine.Geo

namespace Nine.Geo

open Five Module Submodule

variable {K : Type} [Field K] {m : ℕ} {a v : Fin m → K}

def mirror (a v : Fin m → K) : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun x := x - (2 * B a v x / B a v v) • v
  map_add' x y := by
    rw [right_add, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, B_smul_right, RingHom.id_apply, smul_eq_mul]
    ring

lemma mirror_eq (a v x : Fin m → K) :
    mirror a v x = x - (2 * B a v x / B a v v) • v := rfl

lemma mirror_pair (hv : B a v v ≠ 0) (x y : Fin m → K) :
    B a (mirror a v x) (mirror a v y) = B a x y := by
  rw [mirror_eq, mirror_eq, B_sub_right, B_smul_right, Five.symm a _ y, B_sub_right,
    B_smul_right, Five.symm a y x, Five.symm a (_-_) v, B_sub_right, B_smul_right, Five.symm a y v]
  field_simp
  ring

variable [NeZero (2 : K)]

end Nine.Geo

namespace Nine.Geo

open Five Module Submodule

variable {m n : ℕ} {K L : Type} [Field K] [Field L] {a : Fin m → K}
  {u : Fin n → Fin m → K}

structure IsoRows (a : Fin m → K) (u : Fin n → Fin m → K) : Prop where
  ind : LinearIndependent K u
  ortho : ∀ i j, B a (u i) (u j) = 0

lemma IsoRows.rank (h : IsoRows a u) : finrank K (rowSpace u) = n := by
  rw [rowSpace, finrank_span_eq_card h.ind, Fintype.card_fin]

lemma IsoRows.row_perp (h : IsoRows a u) (i : Fin n) : u i ∈ perp a (rowSpace u) := by
  have e : rowSpace u ≤ (OGr.pair a (u i)).ker :=
    span_le.mpr (Set.range_subset_iff.mpr (h.ortho i))
  exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
    (Five.symm a _ _).trans (LinearMap.mem_ker.mp (e hy))

def IsoRows.space (h : IsoRows a u) : OGr a n where
  carrier := rowSpace u
  dim := h.rank
  perp x hx y hy := by
    have e : rowSpace u ≤ perp a (rowSpace u) :=
      span_le.mpr (Set.range_subset_iff.mpr h.row_perp)
    exact perp_apply hx (e hy)

theorem space_rows (A : OGr a n) : ∃ u : Fin n → Fin m → K, IsoRows a u ∧ rowSpace u = A.carrier := by
  obtain ⟨p,u,h,e⟩ := chart A.carrier A.dim
  have hu (i) : u i ∈ A.carrier := e ▸ row_mem _ i
  exact ⟨u, ⟨linearIndependent_iff_card_eq_finrank_span.mpr
    ((Fintype.card_fin _).trans h.dim.symm), fun i j => A.perp _ (hu i) _ (hu j)⟩,e⟩

lemma IsoRows.map (h : IsoRows a u) (f : K →+* L) :
    IsoRows (f ∘ a) (fun i => f ∘ u i) := by
  constructor
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    have he := scalarSpace_dim f (rowSpace u)
    rw [rowSpace_map, h.rank] at he
    exact (Fintype.card_fin n).trans he.symm
  · intro i j
    simpa only [B, map_zero, Function.comp_apply, map_sum, map_mul] using congrArg f (h.ortho i j)

end Nine.Geo

namespace Nine.Geo

open IntermediateField MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L M ι : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

abbrev coords (K : Type) [Field K] [Algebra K L] (x : ι → L) := adjoin K (Set.range x)

def coord (K : Type) [Field K] [Algebra K L] (x : ι → L) (i : ι) : coords K x :=
  ⟨x i, subset_adjoin _ _ (Set.mem_range_self _)⟩

end Nine.Geo

namespace Nine.Geo

open Cardinal IntermediateField MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L M E ι τ : Type} [Field K] [Field L] [Field M] [Field E] [Algebra K L]

noncomputable abbrev dim (K : Type) [Field K] [Algebra K L] (x : ι → L) := Algebra.trdeg K (coords K x)

lemma dim_le {T : IntermediateField K L} {x : ι → L} (hx : ∀ i, x i ∈ T) :
    dim K x ≤ Algebra.trdeg K T := by
  let j := inclusion (show coords K x ≤ T from adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx))
  exact trdeg_le_of_injective j j.injective

lemma independent_le_dim {x : ι → L} (f : τ → ι) (h : AlgebraicIndependent K (x ∘ f)) :
    #τ ≤ dim K x := by
  have hi := AlgebraicIndependent.of_comp (x := coord K x ∘ f) (coords K x).val h
  exact hi.cardinalMk_le_trdeg

theorem dim_subtuple (K : Type) [Field K] [Algebra K L] (x : ι → L) :
    ∃ (J : Type) (f : J → ι), AlgebraicIndependent K (x ∘ f) ∧ #J = dim K x := by
  let A := Algebra.adjoin K (Set.range x)
  have he := trdeg_add_eq K A (A := coords K x)
  rw [trdeg_eq_zero (R := ↥A), add_zero] at he
  let s := (Subtype.val : A → L) ⁻¹' Set.range x
  have ht : Algebra.adjoin K s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have _ : Algebra.IsIntegral (Algebra.adjoin K s) A := by
    apply Algebra.isIntegral_of_surjective
    intro z
    exact ⟨⟨z, by rw [ht]; trivial⟩,rfl⟩
  obtain ⟨t,hsub,hb⟩ := exists_isTranscendenceBasis_subset (R := K) s
  have hy (j : t) : ∃ i, x i = j.val.val := hsub j.property
  choose f hf using hy
  refine ⟨t,f,?_,hb.cardinalMk_eq_trdeg.trans he⟩
  rw [show x ∘ f = A.val ∘ (Subtype.val : t → A) from funext hf]
  exact hb.1.map' Subtype.val_injective

lemma dim_card (K : Type) [Field K] [Algebra K L] (x : ι → L) : dim K x ≤ #ι := by
  obtain ⟨J,f,h,hf⟩ := dim_subtuple K x
  rw [← hf]
  exact mk_le_of_injective (Function.Injective.of_comp h.injective)

end Nine.Geo

namespace Nine.Geo

open IntermediateField Cardinal Submodule Module Five

variable {K L ι τ : Type} [Field K] [Field L] [Algebra K L] {m n : ℕ}

lemma dim_tower (T : IntermediateField K L) (x : ι → L) :
    dim K x ≤ Algebra.trdeg K T + dim T x := by
  let D := coords T x
  have _ : FaithfulSMul T D := (faithfulSMul_iff_algebraMap_injective T D).mpr
    (algebraMap T D).injective
  refine (dim_le (T := D.restrictScalars K) fun i => (coord T x i).property).trans ?_
  change Algebra.trdeg K D ≤ _
  rw [← trdeg_add_eq K T]

lemma dim_via (T : IntermediateField K L) (y : τ → L) {x : ι → L}
    (h : ∀ i, x i ∈ coords T y) : dim K x ≤ Algebra.trdeg K T + dim T y :=
  (dim_tower T x).trans (add_le_add le_rfl (dim_le h))

lemma dim_compose (K : Type) [Field K] [Algebra K L] (x : ι → L) (y : τ → L)
    (h : ∀ i, x i ∈ coords K y) : dim K x ≤ dim K y := dim_le h

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five Cardinal

variable {K L : Type} [Field K] [Field L] {m n d : ℕ}

lemma select_subspace {V : Submodule L (Fin m → L)} (h : n ≤ finrank L V) :
    ∃ D : Submodule L (Fin m → L), D ≤ V ∧ finrank L D = n := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨(span L (Set.range f)).map V.subtype, ?_, ?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · rw [finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]

variable [Algebra K L]

end Nine.Geo

namespace Nine.Geo

open Cardinal IntermediateField

variable {K F M ι τ : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M]

lemma independent_dim {x : ι → M} (hx : AlgebraicIndependent K x) : dim K x = #ι :=
  le_antisymm (dim_card _ _) (independent_le_dim id hx)

end Nine.Geo

namespace Nine.Hyperplane

open Geo Five Module Submodule

variable {K L : Type} [Field K] [Field L] {m k n : ℕ}
  {b : Fin m → K} {x : Fin m → K}

lemma witt_sub (h : WittBound b k) {W : Submodule K (Fin m → K)}
    (hw : ∀ u ∈ W, ∀ v ∈ W, B b u v = 0) : finrank K W ≤ k :=
  h W W.subtype Subtype.val_injective (fun u v => hw _ u.property _ v.property)

lemma witt_of_sub (h : ∀ W : Submodule K (Fin m → K),
    (∀ u ∈ W, ∀ v ∈ W, B b u v = 0) → finrank K W ≤ k) : WittBound b k := by
  intro V _ _ _ f hi hf
  rw [← LinearMap.finrank_range_of_inj hi]
  apply h
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  exact hf u v

lemma witt_mono (h : WittBound b n) (hl : n ≤ k) : WittBound b k :=
  fun V _ _ _ f hi hf => (h V f hi hf).trans hl

lemma witt_iff : WittBound b k ↔ ∀ n, IsotropicSpace b n → n ≤ k := by
  refine ⟨fun h _ => h.le,fun h => witt_of_sub ?_⟩
  exact fun W hw => h _ (space_iff.mpr ⟨W,rfl,hw⟩)

lemma witt_half (hb : ∀ i, b i ≠ 0) : WittBound b (m/2) := by
  apply witt_of_sub
  intro W hw
  have hl : W ≤ perp b W := fun _ hv =>
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hu => hw _ hu _ hv
  have hd := finrank_mono hl
  rw [perp_rank hb] at hd
  omega

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Five Module Submodule

variable {K L : Type} [Field K] [Field L] {m k n : ℕ}
  {b : Fin m → K} {x : Fin m → K}

lemma noZero_of_bound (h : WittBound b 0) : NoZero b := by
  intro x hx
  by_contra hn
  have hz : B b x x = 0 := (Five.self b x).trans hx
  have hl : finrank K (K ∙ x) ≤ 0 := by
    apply witt_sub h
    intro u hu v hv
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hv
    rw [B_smul_right,Five.symm,B_smul_right,hz,mul_zero,mul_zero]
  rw [finrank_span_singleton hn] at hl
  omega

lemma witt_extension [NeZero (2 : K)] (f : K →+* L)
    (keep : ∀ {j : ℕ} (d : Fin j → K), NoZero d → NoZero (f ∘ d))
    (hb : ∀ i, b i ≠ 0) (h : WittBound b k) : WittBound (f ∘ b) k := by
  induction k generalizing m with
  | zero => exact (keep b (noZero_of_bound h)).witt
  | succ k ih =>
    by_cases hz : NoZero b
    · exact witt_mono (keep b hz).witt (Nat.zero_le _)
    match m with
    | 0 => exact witt_mono (witt_half (map_ne_diag f hb)) (by omega)
    | 1 => exact witt_mono (witt_half (map_ne_diag f hb)) (by omega)
    | m+2 =>
      obtain ⟨c,d,hd⟩ := split_hyp b hb hz
      have ht : WittBound d k := witt_iff.mpr fun j hj =>
        Nat.le_of_succ_le_succ (h.le (hd.space (hj.add_hyp c)))
      obtain ⟨hc,hne⟩ := frame_hyp_ne hd
      apply (hd.map f).witt
      rw [hyp_map]
      exact (ih hne ht).add_hyp ((map_ne_zero_iff _ f.injective).mpr hc)

variable [Algebra K L] [CharZero K]

end Nine.Hyperplane

namespace Nine.Transfer

open Geo Five Hyperplane Module IntermediateField MvPolynomial

variable {K L M : Type} [Field K] [Field L] [Field M] {k m : ℕ} {b : Fin m → K}

lemma rational_witt (n : ℕ) [CharZero K] (hb : ∀ i, b i ≠ 0) (hw : WittBound b k) :
    WittBound (algebraMap K (FractionRing (MvPolynomial (Fin n) K)) ∘ b) k :=
  witt_extension _ (fun d h => anisotropic_pure (m := n) d h) hb hw

lemma space_map {l : ℕ} (f : K →+* L) (h : IsotropicSpace b l) :
    IsotropicSpace (f ∘ b) l := by
  obtain ⟨A⟩ := space_iff.mp h
  obtain ⟨v,hv,_⟩ := space_rows A
  exact space_iff.mpr ⟨(hv.map f).space⟩

variable [Algebra K M] [CharZero K] {a : Fin 9 → K} {u : Fin 3 → Fin 9 → M}

end Nine.Transfer

namespace Nine.Transfer

open Geo Five Hyperplane Module IntermediateField MvPolynomial

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra F M] [CharZero K] {k : ℕ} {a : Fin 9 → K} {b : Fin 10 → K}
  {x : Fin 10 → F} {u v : Fin 3 → Fin 9 → M}

def Joint (a : Fin 9 → K) (b : Fin 10 → K) (k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (f : K →+* L),
    IsotropicSpace (f ∘ a) 3 ∧ ¬ NoZero (f ∘ b) ∧ WittBound (f ∘ b) k

end Nine.Transfer

namespace Nine.Transfer

open Geo Five Hyperplane Module IntermediateField
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K F M : Type} [Field K] [Field F] [Field M]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M] [CharZero K]
  {a : Fin 9 → K} {b : Fin 10 → K} {x : Fin 10 → F} {u v : Fin 3 → Fin 9 → M}
  {d k : ℕ}

def ReverseTest (k : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
    (∀ i, a i ≠ 0) → HighIndex a → ∀ b : Fin 10 → K, NoZero b → Joint a b k

end Nine.Transfer

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {m n : ℕ} {a b c : List K} {x y : K}

def Reg (a : List K) : Prop := ∀ x ∈ a, x ≠ 0

def An (a : List K) : Prop := NoZero a.get

def Represents (a : List K) (x : K) : Prop := ∃ u, B a.get u u = x

def Hyper (a : List K) : Prop :=
  ∃ k, a.length = 2*k ∧ IsotropicSpace a.get k

structure Eqv (a b : List K) : Prop where
  reg : Reg a
  len : a.length = b.length
  frame : Frame a.get b.get

omit [Field K] in
lemma by_list {P : ∀ {n : ℕ}, (Fin n → K) → Prop} (f : Fin n → K)
    (a : List K) (h : a = List.ofFn f) : P a.get ↔ P f := by
  have e : a.length = n := by rw [h,List.length_ofFn]
  subst n
  have hf : a.get = f := by
    apply List.ofFn_injective
    rw [List.ofFn_get]
    exact h
  rw [hf]

omit [Field K] in
lemma on_list (P : ∀ {n : ℕ}, (Fin n → K) → Prop) (f : Fin n → K) :
    P (List.ofFn f).get ↔ P f := by
  exact by_list (P := @P) f _ rfl

omit [Field K] in
lemma get_head (x : K) (a : List K) : (x :: a).get = (Fin.cons x a.get : Fin (a.length+1) → K) := by
  funext i
  cases i using Fin.cases <;> simp

omit [Field K] in
lemma fn_head (x : K) (v : Fin n → K) :
    List.ofFn (Fin.cons x v : Fin (n+1) → K) = x :: List.ofFn v := by
  rw [List.ofFn_succ]
  simp

lemma reg_get : Reg a ↔ ∀ i, a.get i ≠ 0 :=
  ⟨fun h i => h _ (List.get_mem a i),fun h _ hx => by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact h i⟩

lemma reg_fn {f : Fin n → K} : Reg (List.ofFn f) ↔ ∀ i, f i ≠ 0 := by
  rw [reg_get]
  exact on_list (fun u => ∀ i, u i ≠ 0) f

lemma an_fn {f : Fin n → K} : An (List.ofFn f) ↔ NoZero f :=
  on_list NoZero f

lemma rep_fn {f : Fin n → K} : Represents (List.ofFn f) x ↔ ∃ u, B f u u = x :=
  on_list (fun v => ∃ u, B v u u = x) f

lemma hyper_fn {f : Fin n → K} :
    Hyper (List.ofFn f) ↔ ∃ k, n = 2*k ∧ IsotropicSpace f k := by
  exact on_list (fun {m} v => ∃ k, m = 2*k ∧ IsotropicSpace v k) f

lemma reg_cons : Reg (x :: a) ↔ x ≠ 0 ∧ Reg a := by simp [Reg]

lemma reg_append : Reg (a ++ b) ↔ Reg a ∧ Reg b := by simp [Reg,or_imp,forall_and]

lemma Reg.map (h : Reg a) (f : K →+* L) : Reg (a.map f) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact (map_ne_zero_iff _ f.injective).mpr (h v hv)

lemma An.reg (h : An a) : Reg a := reg_get.mpr (Spin.coeff_ne h)

lemma Eqv.other (h : Eqv a b) : Reg b := reg_get.mpr h.frame.1

lemma Eqv.refl (ha : Reg a) : Eqv a a := ⟨ha,rfl,Frame.refl (reg_get.mp ha)⟩

lemma Eqv.trans (h : Eqv a b) (g : Eqv b c) : Eqv a c :=
  ⟨h.reg,h.len.trans g.len,h.frame.trans g.frame⟩

lemma Eqv.head (h : Eqv a b) (hx : x ≠ 0) : Eqv (x :: a) (x :: b) := by
  refine ⟨reg_cons.mpr ⟨hx,h.reg⟩,by simp [h.len],?_⟩
  rw [get_head,get_head]
  exact h.frame.head hx

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {m n : ℕ} {a b c : List K} {x y : K}

lemma frame_reverse {p : Fin m → K} {q : Fin n → K}
    (e : m = n) (hp : ∀ i, p i ≠ 0) (h : Frame p q) : Frame q p := by
  subst n
  obtain ⟨f,hi,hf⟩ := h.linear
  choose t ht using fun i => LinearMap.surjective_of_injective hi (Pi.single i 1)
  refine ⟨hp,t,?_⟩
  change Gram q p t
  intro i j
  rw [← hf,ht,ht]
  simp [B,Pi.single_apply,mul_ite]
  split_ifs with h1 h2 <;> grind

lemma Eqv.symm (h : Eqv a b) : Eqv b a :=
  ⟨h.other,h.len.symm,frame_reverse h.len (reg_get.mp h.reg) h.frame⟩

lemma frame_fn {p : Fin m → K} {q : Fin n → K} :
    Frame (List.ofFn p).get (List.ofFn q).get ↔ Frame p q :=
  (on_list (fun v => Frame v (List.ofFn q).get) p).trans (on_list (fun v => Frame p v) q)

lemma eqv_fn {p q : Fin n → K} (hp : ∀ i, p i ≠ 0) (h : Frame p q) :
    Eqv (List.ofFn p) (List.ofFn q) :=
  ⟨reg_fn.mpr hp,by simp,frame_fn.mpr h⟩

lemma Eqv.map (h : Eqv a b) (f : K →+* L) : Eqv (a.map f) (b.map f) := by
  refine ⟨h.reg.map f,by simp [h.len],?_⟩
  rw [← List.ofFn_get a,← List.ofFn_get b,List.map_ofFn,List.map_ofFn,frame_fn]
  exact h.frame.map f

lemma Eqv.det (h : Eqv a b) : ∃ t : K, b.prod = t^2 * a.prod := by
  have hd {i j : ℕ} {p : Fin i → K} {q : Fin j → K} (e : i = j) (hf : Frame p q) :
      ∃ t : K, (∏ i, q i) = t^2 * ∏ i, p i := by
    subst j
    obtain ⟨_,u,hu⟩ := hf
    exact gram_determinant (show Gram p q u from hu)
  have he := hd h.len h.frame
  simpa only [← List.prod_ofFn,List.ofFn_get] using he

lemma Eqv.an (h : Eqv a b) (ha : An a) : An b :=
  noZero_of_bound (witt_of_sub (by
    intro W hw
    exact ha.witt.le (h.frame.space (space_iff.mpr ⟨W,rfl,hw⟩))))

lemma Eqv.hyper (h : Eqv a b) (hb : Hyper b) : Hyper a := by
  obtain ⟨k,hk,hi⟩ := hb
  exact ⟨k,h.len.trans hk,h.frame.space hi⟩

lemma Eqv.rep (h : Eqv a b) (hv : Represents b x) : Represents a x := by
  obtain ⟨u,hu⟩ := hv
  obtain ⟨f,_,hf⟩ := h.frame.linear
  exact ⟨f u,(hf u u).trans hu⟩

lemma swap_head (hx : x ≠ 0) (hy : y ≠ 0) (ha : Reg a) :
    Eqv (x :: y :: a) (y :: x :: a) := by
  have hr : Reg (x :: y :: a) := reg_cons.mpr ⟨hx,reg_cons.mpr ⟨hy,ha⟩⟩
  have hs : Reg (y :: x :: a) := reg_cons.mpr ⟨hy,reg_cons.mpr ⟨hx,ha⟩⟩
  let e := Equiv.swap (0 : Fin (a.length+2)) 1
  have he (i : Fin (a.length+2)) : (x :: y :: a).get (e i) = (y :: x :: a).get i := by
    cases i using Fin.cases
    · simp [e]
    · next j =>
      cases j using Fin.cases
      · simp [e]
      · next k =>
        have hfix : e k.succ.succ = k.succ.succ := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          ((Fin.succ_injective _).ne (Fin.succ_ne_zero k))
        rw [hfix]
        rfl
  refine ⟨hr,rfl,reg_get.mp hs,fun i => Pi.single (e i) 1,?_⟩
  intro i j
  change B (x :: y :: a).get (Pi.single (e i) 1) (Pi.single (e j) 1) = _
  simp [B,Pi.single_apply,mul_ite,e.injective.eq_iff]
  split_ifs <;> grind

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {m n : ℕ} {a b c d : List K} {x y : K}

lemma Reg.head (h : Reg (x :: a)) : x ≠ 0 := (reg_cons.mp h).1

lemma Reg.tail (h : Reg (x :: a)) : Reg a := (reg_cons.mp h).2

lemma Reg.perm (h : Reg a) (e : a.Perm b) : Reg b := fun z hz => h z (e.mem_iff.mpr hz)

lemma perm (e : a.Perm b) (ha : Reg a) : Eqv a b := by
  induction e with
  | nil => exact .refl ha
  | cons x _ ih => exact (ih ha.tail).head ha.head
  | swap => exact swap_head ha.head ha.tail.head ha.tail.tail
  | trans e _ ih jh => exact (ih ha).trans (jh (ha.perm e))

lemma commute (ha : Reg a) (hb : Reg b) : Eqv (a ++ b) (b ++ a) :=
  perm List.perm_append_comm (reg_append.mpr ⟨ha,hb⟩)

lemma Eqv.left (h : Eqv a b) (hc : Reg c) : Eqv (c ++ a) (c ++ b) := by
  induction c with
  | nil => exact h
  | cons x c ih => exact (ih hc.tail).head hc.head

lemma Eqv.right (h : Eqv a b) (hc : Reg c) : Eqv (a ++ c) (b ++ c) :=
  (commute h.reg hc).trans ((h.left hc).trans (commute hc h.other))

lemma Eqv.add (h : Eqv a b) (g : Eqv c d) : Eqv (a ++ c) (b ++ d) :=
  (h.right g.reg).trans (g.left h.other)

lemma shuffle (ha : Reg a) (hb : Reg b) (hc : Reg c) (hd : Reg d) :
    Eqv ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using ((commute hb hc).left ha).right hd

def scale (x : K) (a : List K) : List K := a.map (x * ·)

@[simp] lemma len_scale (x : K) (a : List K) : (scale x a).length = a.length :=
  List.length_map _

@[simp] lemma scale_append (x : K) (a b : List K) :
    scale x (a ++ b) = scale x a ++ scale x b := List.map_append

@[simp] lemma scale_cons (x y : K) (a : List K) :
    scale x (y :: a) = x*y :: scale x a := rfl

lemma scale_scale (x y : K) (a : List K) : scale x (scale y a) = scale (x*y) a := by
  simp only [scale,List.map_map,Function.comp_def,mul_assoc]

lemma scale_map (f : K →+* L) (x : K) (a : List K) :
    (scale x a).map f = scale (f x) (a.map f) := by
  simp only [scale,List.map_map,Function.comp_def,map_mul]

lemma Reg.scale (ha : Reg a) (hx : x ≠ 0) : Reg (scale x a) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact mul_ne_zero hx (ha y hy)

lemma B_scale (x : K) (f u v : Fin n → K) : B (x • f) u v = x * B f u v := by
  simp only [B,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma scale_get (x : K) (a : List K) :
    scale x a = List.ofFn (x • a.get) := by
  calc
    _ = (List.ofFn a.get).map (x * ·) := by rw [List.ofFn_get]; rfl
    _ = _ := List.map_ofFn

lemma Eqv.scale (h : Eqv a b) (hx : x ≠ 0) : Eqv (scale x a) (scale x b) := by
  refine ⟨h.reg.scale hx,by simp [h.len],?_⟩
  rw [scale_get,scale_get,frame_fn]
  obtain ⟨hb,u,hu⟩ := h.frame
  change Gram _ _ _ at hu
  refine ⟨fun i => mul_ne_zero hx (hb i),u,?_⟩
  change Gram _ _ _
  intro i j
  rw [B_scale,hu i j,mul_ite,mul_zero]
  rfl

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {m n k : ℕ} {a b c : List K} {x y : K}

lemma space_down {p : Fin n → K} (h : IsotropicSpace p k) (hm : m ≤ k) :
    IsotropicSpace p m := by
  obtain ⟨A⟩ := space_iff.mp h
  obtain ⟨D,hl,he⟩ := select_subspace (V := A.carrier) (hm.trans A.dim.ge)
  exact space_iff.mpr ⟨D,he,fun u hu v hv => A.perp u (hl hu) v (hl hv)⟩

lemma bound_iff {p : Fin n → K} : WittBound p k ↔ ¬ IsotropicSpace p (k+1) := by
  refine ⟨fun h hs => (Nat.not_succ_le_self k) (h.le hs),fun h => witt_iff.mpr ?_⟩
  intro m hm
  exact le_of_not_gt fun he => h (space_down hm he)

lemma an_iff : An a ↔ WittBound a.get 0 := ⟨fun h => NoZero.witt h,noZero_of_bound⟩

lemma Hyper.plane (ha : Hyper a) (x : K) : Hyper (x :: -x :: a) := by
  obtain ⟨k,hk,h⟩ := ha
  refine ⟨k+1,by simp [hk]; omega,?_⟩
  rw [get_head,get_head]
  exact h.add_hyp x

lemma Hyper.cancel (h : Hyper (x :: -x :: a)) (hx : x ≠ 0) : Hyper a := by
  obtain ⟨k,hk,hi⟩ := h
  simp only [List.length_cons] at hk
  rw [get_head,get_head] at hi
  match k with
  | 0 => omega
  | 1 => exact ⟨0,by omega,IsotropicSpace.zero _⟩
  | k+2 =>
    refine ⟨k+1,by omega,?_⟩
    by_contra hn
    exact (bound_iff.mp ((bound_iff.mpr hn).add_hyp hx)) hi

lemma hyper_empty : Hyper ([] : List K) := ⟨0,rfl,IsotropicSpace.zero _⟩

lemma Hyper.empty (h : Hyper a) (ha : An a) : a = [] := by
  obtain ⟨k,hk,hi⟩ := h
  have he := (an_iff.mp ha).le hi
  exact List.length_eq_zero_iff.mp (by omega)

lemma Hyper.map (h : Hyper a) (f : K →+* L) : Hyper (a.map f) := by
  obtain ⟨k,hk,hi⟩ := h
  rw [← List.ofFn_get a,List.map_ofFn,hyper_fn]
  exact ⟨k,hk,space_map f hi⟩

lemma Hyper.scale (h : Hyper a) (x : K) : Hyper (scale x a) := by
  obtain ⟨k,hk,g,hg,he⟩ := h
  rw [scale_get,hyper_fn]
  refine ⟨k,hk,g,hg,fun u v => ?_⟩
  rw [B_scale,he,mul_zero]

lemma eqv_plane {p : Fin (n+2) → K} {r : Fin n → K} (hp : ∀ i, p i ≠ 0)
    (h : Frame p (hyp x r)) : Eqv (List.ofFn p) (x :: -x :: List.ofFn r) := by
  have hf := eqv_fn hp h
  rwa [hyp,fn_head,fn_head] at hf

lemma an_one (hx : x ≠ 0) : An [x] := by
  intro v hv
  have he : x * v 0 ^ 2 = 0 := by simpa using hv
  have hh := sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hx)
  exact funext fun i => by rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]; exact hh

variable [NeZero (2 : K)]

lemma take_plane (ha : Reg a) (hh : ¬ An a) :
    ∃ (x : K) (b : List K), Eqv a (x :: -x :: b) := by
  cases a with
  | nil => exact (hh fun v _ => funext fun i => Fin.elim0 i).elim
  | cons u a =>
    cases a with
    | nil => exact (hh (an_one ha.head)).elim
    | cons v a =>
      obtain ⟨x,d,h⟩ := split_hyp (n := a.length) _ (reg_get.mp ha) hh
      exact ⟨x,List.ofFn d,by simpa only [List.ofFn_get] using eqv_plane (reg_get.mp ha) h⟩

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b c d : List K} {x : K}

abbrev opp (a : List K) : List K := scale (-1) a

lemma Reg.opposite (ha : Reg a) : Reg (opp a) := ha.scale (neg_ne_zero.mpr one_ne_zero)

lemma Hyper.opposite (ha : Hyper a) : Hyper (opp a) := ha.scale _

lemma Eqv.iff_hyper (h : Eqv a b) : Hyper a ↔ Hyper b := ⟨h.symm.hyper,h.hyper⟩

lemma Reg.neg_pair (h : Reg a) : Hyper (a ++ opp a) := by
  induction a with
  | nil => exact hyper_empty
  | cons x a ih =>
    have hp := (ih h.tail).plane x
    have he : Eqv (a ++ -x :: opp a) (-x :: (a ++ opp a)) := by
      simpa only [List.append_assoc,List.nil_append,List.cons_append] using
        (commute h.tail (show Reg [-x] by simpa [Reg] using h.head)).right h.tail.opposite
    apply (he.head h.head).hyper at hp
    simpa only [opp,scale_cons,neg_one_mul,List.cons_append] using hp

variable [NeZero (2 : K)]

lemma Hyper.remove {a : List K} (ha : Hyper a) (ra : Reg a) (rb : Reg b) :
    Hyper (a ++ b) ↔ Hyper b := by
  by_cases hh : An a
  · rw [ha.empty hh,List.nil_append]
  obtain ⟨x,r,h⟩ := take_plane ra hh
  have hx := h.other.head
  have hr := (h.symm.hyper ha).cancel hx
  rw [(h.right rb).iff_hyper]
  change Hyper (x :: -x :: (r ++ b)) ↔ _
  exact (show Hyper (x :: -x :: (r ++ b)) ↔ Hyper (r ++ b) from
    ⟨fun ht => ht.cancel hx,fun ht => ht.plane x⟩).trans (hr.remove h.other.tail.tail rb)
termination_by a.length
decreasing_by have he := h.len; simp only [List.length_cons] at he; omega

lemma Hyper.add (ha : Hyper a) (hb : Hyper b) (ra : Reg a) (rb : Reg b) :
    Hyper (a ++ b) := (ha.remove ra rb).mpr hb

lemma difference (ra : Reg a) (rb : Reg b) (rc : Reg c)
    (h : Hyper (a ++ b)) (h' : Hyper (a ++ c)) : Hyper (b ++ opp c) := by
  have he := h.add h'.opposite (reg_append.mpr ⟨ra,rb⟩) (reg_append.mpr ⟨ra,rc⟩).opposite
  rw [opp,scale_append] at he
  exact (ra.neg_pair.remove (reg_append.mpr ⟨ra,ra.opposite⟩) (reg_append.mpr ⟨rb,rc.opposite⟩)).mp
    ((shuffle ra rb ra.opposite rc.opposite).symm.hyper he)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {m n : ℕ} {a b c : List K} {x : K}
  {p : Fin n → K} {u v : Fin n → K}

lemma reflect_equal (h : B p u u = B p v v) (hn : B p (u-v) (u-v) ≠ 0) :
    mirror p (u-v) u = v := by
  have he : 2 * B p (u-v) u = B p (u-v) (u-v) := by
    rw [B_sub_norm,Five.symm p (u-v),B_sub_right,h]
    ring
  rw [mirror_eq,he,div_self hn,one_smul,sub_sub_cancel]

lemma B_neg_both (p u v : Fin n → K) : B p (-u) (-v) = B p u v := by
  simp [B]

variable [NeZero (2 : K)]

lemma align (h : B p u u = B p v v) (hu : B p u u ≠ 0) :
    ∃ f : (Fin n → K) → (Fin n → K), f u = v ∧ ∀ w z, B p (f w) (f z) = B p w z := by
  by_cases hn : B p (u-v) (u-v) ≠ 0
  · exact ⟨_,reflect_equal h hn,mirror_pair hn⟩
  have hn' : B p (u - -v) (u - -v) ≠ 0 := by
    rw [sub_neg_eq_add,B_add_norm]
    rw [ne_eq,not_not,B_sub_norm] at hn
    intro hs
    apply mul_ne_zero (two_ne_zero' K) (mul_ne_zero (two_ne_zero' K) hu)
    linear_combination hn + hs + 2 * h
  have he := reflect_equal (h.trans (B_neg_both p v v).symm) hn'
  refine ⟨fun w => -mirror p (u - -v) w,by simp only [he,neg_neg],fun w z => ?_⟩
  rw [B_neg_both,mirror_pair hn']

lemma frame_cancel {r : Fin m → K} {s : Fin n → K}
    (h : Frame (Fin.cons x r : Fin (m+1) → K) (Fin.cons x s : Fin (n+1) → K)) :
    Frame r s := by
  let d : Fin (m+1) → K := Fin.cons x r
  let e : Fin (m+1) → K := Pi.single 0 1
  obtain ⟨hr,t,ht⟩ := h
  change Gram d (Fin.cons x s) t at ht
  have hx : x ≠ 0 := hr 0
  have he : B d e e = x := by simp [e,d,B,Pi.single_apply]
  have ht0 : B d (t 0) (t 0) = x := by rw [ht 0 0,if_pos rfl,Fin.cons_zero]
  obtain ⟨f,hf,hp⟩ := align (ht0.trans he.symm) (ht0 ▸ hx)
  have hz (i : Fin n) : f (t i.succ) 0 = 0 := by
    have ho : B d e (f (t i.succ)) = 0 := by
      rw [← hf,hp,ht 0 _,if_neg (Fin.succ_ne_zero _).symm]
    simpa [d,e,B,Pi.single_apply,hx] using ho
  refine ⟨fun i => hr i.succ,fun i j => f (t i.succ) j.succ,?_⟩
  intro i j
  have hh := (hp (t i.succ) (t j.succ)).trans (ht _ _)
  rw [B,Fin.sum_univ_succ] at hh
  simpa only [hz,d,Fin.cons_succ,Fin.succ_inj,mul_zero,zero_mul,zero_add] using hh

lemma Eqv.cancel (h : Eqv (x :: a) (x :: b)) : Eqv a b := by
  refine ⟨h.reg.tail,by simpa using h.len,?_⟩
  have hf := h.frame
  rw [get_head,get_head] at hf
  exact frame_cancel hf

lemma Eqv.drop (h : Eqv (c ++ a) (c ++ b)) : Eqv a b := by
  induction c with
  | nil => exact h
  | cons x c ih => exact ih (Eqv.cancel h)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {m n : ℕ} {a b c : List K} {x : K}

def Contains (a b : List K) : Prop := ∃ c, Eqv a (b ++ c)

omit [Field K] in
lemma fn_append (p : Fin m → K) (q : Fin n → K) :
    List.ofFn (Fin.append p q) = List.ofFn p ++ List.ofFn q := by
  rw [List.ofFn_add]
  have h (i : Fin m) : Fin.castLE (Nat.le_add_right m n) i = Fin.castAdd n i := rfl
  simp only [h,Fin.append_left,Fin.append_right]

lemma frame_size {p : Fin m → K} {q : Fin n → K} (h : Frame p q) : n ≤ m := by
  obtain ⟨_,hi,_⟩ := h.linear
  simpa using LinearMap.finrank_le_finrank_of_injective hi

lemma Contains.size (h : Contains a b) : b.length ≤ a.length := by
  obtain ⟨r,hr⟩ := h
  rw [hr.len,List.length_append]
  omega

lemma Contains.trans (h : Contains a b) (g : Contains b c) : Contains a c := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := g
  exact ⟨s ++ r,by simpa only [List.append_assoc] using hr.trans (hs.right (reg_append.mp hr.other).2)⟩

lemma Contains.complete (h : Contains a b) (he : a.length = b.length) : Eqv a b := by
  obtain ⟨r,hr⟩ := h
  have hh := hr.len
  rw [List.length_append] at hh
  have hz : r = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [hz] using hr

lemma Contains.left (h : Eqv a (b ++ c)) : Contains a b := ⟨c,h⟩

lemma Contains.right (h : Eqv a (b ++ c)) : Contains a c := by
  obtain ⟨hb,hc⟩ := reg_append.mp h.other
  exact ⟨b,h.trans (commute hb hc)⟩

lemma Contains.map {L : Type} [Field L] (h : Contains a b) (f : K →+* L) :
    Contains (a.map f) (b.map f) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r.map f,by simpa only [List.map_append] using hr.map f⟩

lemma Contains.scale (h : Contains a b) (hx : x ≠ 0) : Contains (scale x a) (scale x b) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨Forms.scale x r,by simpa only [scale_append] using hr.scale hx⟩

variable [NeZero (2 : K)]

lemma contains_of_frame (ha : Reg a) (h : Frame a.get b.get) : Contains a b := by
  have hle := frame_size h
  obtain ⟨hb,u,hu⟩ := h
  obtain ⟨d,v,hd,hv,hp⟩ := extend_regular (reg_get.mp ha) hb
    (show Gram a.get b.get u from hu) (a.length - b.length) (by omega)
  refine ⟨List.ofFn d,ha,by simp; omega,?_⟩
  rw [show b ++ List.ofFn d = List.ofFn (Fin.append b.get d) by rw [fn_append,List.ofFn_get]]
  apply (on_list (fun w => Frame a.get w) _).mpr
  refine ⟨?_,Fin.append u v,Gram_append (show Gram a.get b.get u from hu) hv hp⟩
  intro i
  cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> first
    | apply hb
    | apply hd

lemma Represents.extract (h : Represents a x) (ha : Reg a) (hx : x ≠ 0) :
    ∃ r, Eqv a (x :: r) := by
  obtain ⟨u,hu⟩ := h
  have hf : Frame a.get [x].get := by
    refine ⟨reg_get.mp (by simpa [Reg] using hx),fun _ => u,?_⟩
    intro i j
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    rw [hi,hj,if_pos rfl]
    exact hu
  exact contains_of_frame ha hf

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b : List K} {c x y : K}

lemma zero_rep (a : List K) : Represents a 0 := ⟨0,by simp [B]⟩

lemma empty_rep : Represents [] x ↔ x = 0 := by
  refine ⟨?_,fun h => h.symm ▸ zero_rep _⟩
  rintro ⟨v,hv⟩
  simpa [B] using hv.symm

lemma norm_head (c : K) (a : List K) (v : Fin (c::a).length → K) :
    B (c::a).get v v = c * v 0 ^ 2 + B a.get (fun i => v i.succ) (fun i => v i.succ) := by
  rw [get_head]
  change B (Fin.cons c a.get : Fin (a.length+1) → K) v v = _
  rw [Five.self,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Five.self]

lemma rep_cons : Represents (c :: a) x ↔ ∃ t y, Represents a y ∧ c*t^2 + y = x := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v 0,_,⟨fun i : Fin a.length => v i.succ,rfl⟩,?_⟩
    exact (norm_head c a v).symm.trans hv
  · rintro ⟨t,y,⟨v,hv⟩,rfl⟩
    refine ⟨Fin.cons t v,?_⟩
    rw [norm_head]
    simp only [Fin.cons_zero,Fin.cons_succ,hv]

lemma head_rep (c : K) (a : List K) : Represents (c :: a) c :=
  rep_cons.mpr ⟨1,0,zero_rep _,by ring⟩

lemma Represents.head (h : Represents a x) (c : K) : Represents (c :: a) x :=
  rep_cons.mpr ⟨0,x,h,by ring⟩

lemma rep_append : Represents (a ++ b) x ↔ ∃ y z, Represents a y ∧ Represents b z ∧ y+z=x := by
  induction a generalizing x with
  | nil => simp [empty_rep]
  | cons c a ih =>
    rw [List.cons_append,rep_cons]
    constructor
    · rintro ⟨s,t,ht,rfl⟩
      obtain ⟨y,z,hy,hz,rfl⟩ := ih.mp ht
      exact ⟨_,z,rep_cons.mpr ⟨s,y,hy,rfl⟩,hz,add_assoc _ _ _⟩
    · rintro ⟨t,z,ht,hz,rfl⟩
      obtain ⟨s,y,hy,rfl⟩ := rep_cons.mp ht
      exact ⟨s,_,ih.mpr ⟨y,z,hy,hz,rfl⟩,(add_assoc _ _ _).symm⟩

lemma Contains.rep (h : Contains a b) (hv : Represents b x) : Represents a x := by
  obtain ⟨r,hr⟩ := h
  exact hr.rep (rep_append.mpr ⟨x,0,hv,zero_rep _,add_zero _⟩)

lemma Represents.sq_mul (h : Represents a x) (y : K) : Represents a (y^2*x) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨y • u,by rw [scale_norm,hu]⟩

lemma rep_scale : Represents (scale c a) x ↔ ∃ y, Represents a y ∧ c*y = x := by
  rw [scale_get,rep_fn]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,⟨v,rfl⟩,(B_scale _ _ _ _).symm.trans hv⟩
  · rintro ⟨y,⟨v,hv⟩,rfl⟩
    exact ⟨v,by rw [B_scale,hv]⟩

lemma an_cons : An (c :: a) ↔ An a ∧ ¬ Represents a (-c) := by
  constructor
  · intro h
    constructor
    · intro v hv
      have hh : (Fin.cons 0 v : Fin (a.length+1) → K) = 0 := by
        apply h
        rw [← Five.self,norm_head]
        simp only [Fin.cons_zero,Fin.cons_succ,Five.self,hv]
        ring
      exact funext fun i => by simpa using congrFun hh i.succ
    · rintro ⟨v,hv⟩
      have hh : (Fin.cons 1 v : Fin (a.length+1) → K) = 0 := by
        apply h
        rw [← Five.self,norm_head]
        rw [Five.self] at hv
        simp only [Fin.cons_zero,Fin.cons_succ,Five.self,hv]
        ring
      exact (one_ne_zero (α := K)) (by simpa using congrFun hh 0)
  · rintro ⟨ha,hc⟩ v hv
    rw [← Five.self,norm_head] at hv
    let w := fun i : Fin a.length => v i.succ
    have he : B a.get w w = -(c * v 0 ^ 2) := eq_neg_of_add_eq_zero_right hv
    have h0 : v 0 = 0 := by
      by_contra hn
      apply hc
      exact ⟨(v 0)⁻¹ • w,by rw [scale_norm,he]; field_simp⟩
    have hw : w = 0 := ha w (by simpa only [Five.self,h0,zero_pow (by decide : 2 ≠ 0),
      mul_zero,neg_zero] using he)
    funext i
    cases i using Fin.cases
    · exact h0
    · exact congrFun hw _

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b c : List K} {x : K}

lemma an_empty : An ([] : List K) := fun _ _ => funext fun i => Fin.elim0 i

lemma An.tail (h : An (x :: a)) : An a := (an_cons.mp h).1

lemma An.right (h : An (a ++ b)) : An b := by
  induction a with
  | nil => exact h
  | cons x a ih => exact ih (An.tail h)

lemma An.left (h : An (a ++ b)) : An a := by
  obtain ⟨ha,hb⟩ := reg_append.mp h.reg
  exact ((commute ha hb).an h).right

lemma Contains.an (h : Contains a b) (ha : An a) : An b := by
  obtain ⟨r,hr⟩ := h
  exact (hr.an ha).left

lemma An.scale (h : An a) (hx : x ≠ 0) : An (scale x a) := by
  rw [scale_get,an_fn]
  intro v hv
  apply h
  rw [← Five.self,B_scale] at hv
  exact (Five.self _ _).symm.trans ((mul_eq_zero.mp hv).resolve_left hx)

lemma An.opposite (h : An a) : An (opp a) := h.scale (neg_ne_zero.mpr one_ne_zero)

lemma an_add (ha : An a) (hb : An b)
    (hs : ∀ x : K, Represents a x → Represents b (-x) → x = 0) : An (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons c a ih =>
    refine an_cons.mpr ⟨ih ha.tail (fun x h => hs x (h.head c)),?_⟩
    intro h
    obtain ⟨y,z,hy,hz,e⟩ := rep_append.mp h
    have he : Represents (c :: a) (-z) := rep_cons.mpr ⟨1,y,hy,by linear_combination e⟩
    have h0 := neg_eq_zero.mp (hs _ he (by rwa [neg_neg]))
    rw [h0,add_zero] at e
    exact (an_cons.mp ha).2 (e ▸ hy)

lemma common_value (ha : An a) (hb : An b) (h : ¬ An (a ++ opp b)) :
    ∃ x : K, x ≠ 0 ∧ Represents a x ∧ Represents b x := by
  by_contra! hn
  apply h (an_add ha hb.opposite ?_)
  intro x hx hy
  by_contra h0
  obtain ⟨y,hy',he⟩ := rep_scale.mp hy
  rw [neg_one_mul,neg_inj] at he
  exact hn x h0 hx (he ▸ hy')

variable [NeZero (2 : K)]

theorem common_subform {a b : List K} (ha : An a) (hb : An b) :
    ∃ t r s, Eqv a (t ++ r) ∧ Eqv b (t ++ s) ∧ An (r ++ opp s) := by
  by_cases he : An (a ++ opp b)
  · exact ⟨[],a,b,Eqv.refl ha.reg,Eqv.refl hb.reg,he⟩
  obtain ⟨x,hx,h1,h2⟩ := common_value ha hb he
  obtain ⟨r,hr⟩ := h1.extract ha.reg hx
  obtain ⟨s,hs⟩ := h2.extract hb.reg hx
  obtain ⟨t,r',s',h3,h4,h5⟩ := common_subform (hr.an ha).tail (hs.an hb).tail
  exact ⟨x :: t,r',s',hr.trans (h3.head hx),hs.trans (h4.head hx),h5⟩
termination_by a.length
decreasing_by have := hr.len; simp at this; omega

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {a b : List K} {d x y : K}

abbrev duo (d x : K) := [x, -d*x]

def blocks (d : K) : List K → List K
  | [] => []
  | x :: a => duo d x ++ blocks d a

@[simp] lemma len_blocks (d : K) (a : List K) : (blocks d a).length = 2*a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [blocks,duo,List.length_append,List.length_cons,
      List.length_nil,ih]; omega

lemma blocks_map (f : K →+* L) (d : K) (a : List K) :
    (blocks d a).map f = blocks (f d) (a.map f) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [blocks,List.map_append,duo,List.map_cons,List.map_nil,
      map_mul,map_neg,ih]

lemma reg_duo (hd : d ≠ 0) (hx : x ≠ 0) : Reg (duo d x) := by simp [Reg,duo,hx,hd]

lemma Reg.blocks (ha : Reg a) (hd : d ≠ 0) : Reg (blocks d a) := by
  induction a with
  | nil => exact ha
  | cons x a ih => exact reg_append.mpr ⟨reg_duo hd ha.head,ih ha.tail⟩

lemma reg_of_blocks (h : Reg (blocks d a)) : Reg a := by
  induction a with
  | nil => simp [Reg]
  | cons x a ih =>
    rw [blocks,reg_append] at h
    exact reg_cons.mpr ⟨h.1.head,ih h.2⟩

lemma reg_prod (ha : Reg a) : a.prod ≠ 0 := by
  induction a with
  | nil => exact one_ne_zero
  | cons x a ih => exact mul_ne_zero ha.head (ih ha.tail)

variable [NeZero (2 : K)]

lemma binary_hyper (ha : Reg a) (he : a.length = 2) (h : ¬ An a) : Hyper a := by
  obtain ⟨x,r,hr⟩ := take_plane ha h
  have hl := hr.len
  simp only [List.length_cons] at hl
  have hh : r = [] := List.length_eq_zero_iff.mp (by omega)
  exact hr.hyper (hh.symm ▸ hyper_empty.plane x)

lemma duo_split (hd : d ≠ 0) (hx : x ≠ 0) (he : y^2 = d) : Hyper (duo d x) := by
  have hh := reg_duo hd hx
  apply binary_hyper hh rfl
  intro h
  have ht := (swap_head hx hh.tail.head hh.tail.tail).an h
  apply (an_cons.mp ht).2
  simpa [he] using (head_rep x []).sq_mul y

lemma blocks_split (hd : d ≠ 0) (ha : Reg a) (he : y^2 = d) : Hyper (blocks d a) := by
  induction a with
  | nil => exact hyper_empty
  | cons x a ih =>
    exact (duo_split hd ha.head he).add (ih ha.tail) (reg_duo hd ha.head) (ha.tail.blocks hd)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a : List K} {x y d : K}

omit [Field K] in
lemma get_pair (x y : K) : [x,y].get = (![x,y] : Fin 2 → K) := by
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

lemma pair_frame (hx : x ≠ 0) (hy : y ≠ 0) (u v : Fin a.length → K)
    (hu : B a.get u u = x) (hv : B a.get v v = y) (hp : B a.get v u = 0) :
    Frame a.get [x,y].get := by
  rw [get_pair]
  refine ⟨by intro i; fin_cases i <;> simp [hx,hy],![u,v],?_⟩
  change Gram a.get ![x,y] ![u,v]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu,hv,hp,Five.symm a.get u v]

variable [CharZero K]

lemma blocks_of_quad {a : List K} (h : An a) (d : K) [hs : Fact (∀ r, r ^ 2 ≠ d + 0 * r)]
    (hh : Hyper (a.map (algebraMap K (QuadraticAlgebra K d 0)))) :
    ∃ l, Eqv a (blocks d l) := by
  by_cases he : a = []
  · subst a
    exact ⟨[],Eqv.refl h.reg⟩
  let Q := QuadraticAlgebra K d 0
  let f := algebraMap K Q
  have hd : d ≠ 0 := by simpa [eq_comm] using hs.out 0
  have hn : ¬ An (a.map f) := fun ht => he (List.map_eq_nil_iff.mp (hh.empty ht))
  rw [← List.ofFn_get a,List.map_ofFn,an_fn] at hn
  obtain ⟨x,y,hy,hx,hp⟩ := Nine.quadratic_split_pair a.get h d hn
  let c := B a.get y y
  obtain ⟨r,hr⟩ := contains_of_frame h.reg (pair_frame hy
    (mul_ne_zero (neg_ne_zero.mpr hd) hy) y x rfl hx hp)
  have hr' : Eqv a (duo d c ++ r) := hr
  have ha : An r := (hr'.an h).right
  have hd' := (map_ne_zero_iff _ f.injective).mpr hd
  have hc' := (map_ne_zero_iff _ f.injective).mpr hy
  have hw : (QuadraticAlgebra.omega : Q)^2 = f d := by
    simpa [sq,f,Q] using QuadraticAlgebra.omega_mul_omega_eq_algebraMap
      (a := d) (b := (0 : K))
  have ht := (hr'.map f).symm.hyper hh
  rw [List.map_append,show (duo d c).map f = duo (f d) (f c) by simp only [duo,List.map_cons,List.map_nil,map_neg,map_mul]] at ht
  have hh' := ((duo_split hd' hc' hw).remove (reg_duo hd' hc') (ha.reg.map f)).mp ht
  obtain ⟨l,hl⟩ := blocks_of_quad ha d hh'
  exact ⟨c::l,hr'.trans (hl.left (reg_duo hd hy))⟩
termination_by a.length
decreasing_by have := hr'.len; simp [duo] at this; omega

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a : List K} {x y d z u v : K}

def DNorm (d x : K) : Prop := ∃ a b : K, x = a^2 - d*b^2

lemma DNorm.mul (hx : DNorm d x) (hy : DNorm d y) : DNorm d (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,e,rfl⟩ := hy
  exact ⟨a*c+d*b*e,a*e+b*c,by ring⟩

lemma dnorm_sq (d x : K) : DNorm d (x^2) := ⟨x,0,by ring⟩

lemma DNorm.strip (hx : x ≠ 0) (h : DNorm d (x^2 * y)) : DNorm d y := by
  have ht := (dnorm_sq d x⁻¹).mul h
  rwa [← mul_assoc,← mul_pow,inv_mul_cancel₀ hx,one_pow,one_mul] at ht

lemma reg_pair (hx : x ≠ 0) (hy : y ≠ 0) : Reg [x,y] := by simp [Reg,hx,hy]

lemma pair_change (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (a b c e : K) (hh : x*a^2 + y*b^2 = u) (hi : x*c^2 + y*e^2 = v)
    (hp : x*c*a+y*e*b = 0) : Eqv [x,y] [u,v] := by
  refine ⟨reg_pair hx hy,rfl,pair_frame hu hv ![a,b] ![c,e] ?_ ?_ ?_⟩
  · simpa [get_pair,B,Fin.sum_univ_two,sq,mul_assoc] using hh
  · simpa [get_pair,B,Fin.sum_univ_two,sq,mul_assoc] using hi
  · simpa [get_pair,B,Fin.sum_univ_two,mul_assoc] using hp

lemma duo_norm : Represents (duo d x) y ↔ ∃ t, DNorm d t ∧ x*t = y := by
  simp only [duo,rep_cons,empty_rep]
  constructor
  · rintro ⟨a,r,⟨b,s,rfl,rfl⟩,rfl⟩
    exact ⟨_,⟨a,b,rfl⟩,by ring⟩
  · rintro ⟨t,⟨a,b,rfl⟩,rfl⟩
    exact ⟨a,_,⟨b,0,rfl,rfl⟩,by ring⟩

lemma duo_move (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : Represents (duo d x) y) :
    Eqv (duo d x) (duo d y) := by
  obtain ⟨_,⟨a,b,rfl⟩,rfl⟩ := duo_norm.mp h
  exact pair_change hx (mul_ne_zero (neg_ne_zero.mpr hd) hx) hy
    (mul_ne_zero (neg_ne_zero.mpr hd) hy) a b (d*b) a (by ring) (by ring) (by ring)

lemma pair_add (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (he : x+y = z) :
    Eqv [x,y] [z,x*y/z] := by
  subst z
  refine pair_change hx hy hz (div_ne_zero (mul_ne_zero hx hy) hz)
    1 1 (y/(x+y)) (-x/(x+y)) (by ring) ?_ ?_
  · field_simp
    ring
  · field_simp
    ring

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b : List K} {x y d z u v : K}

lemma blocks_sum (hd : d ≠ 0) (ha : Reg a) : Eqv (blocks d a) (a ++ scale (-d) a) := by
  induction a with
  | nil => exact .refl ha
  | cons x a ih =>
    have hx : Reg [x] := by simpa [Reg] using ha.head
    have hn := neg_ne_zero.mpr hd
    exact ((ih ha.tail).left (reg_duo hd ha.head)).trans
      (shuffle hx (hx.scale hn) ha.tail (ha.tail.scale hn))

lemma Eqv.blocks (h : Eqv a b) (hd : d ≠ 0) : Eqv (blocks d a) (blocks d b) :=
  (blocks_sum hd h.reg).trans ((h.add (h.scale (neg_ne_zero.mpr hd))).trans
    (blocks_sum hd h.other).symm)

lemma blocks_move (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Represents (duo d x) y) (ha : Reg a) :
    Eqv (blocks d (x::a)) (blocks d (y::a)) :=
  (duo_move hd hx hy h).right (ha.blocks hd)

lemma blocks_represent (hd : d ≠ 0) (ha : Reg a) (hz : z ≠ 0)
    (h : Represents (blocks d a) z) :
    ∃ b t, Eqv (blocks d a) (blocks d (z::b)) ∧ DNorm d t ∧ z*b.prod = a.prod*t := by
  induction a generalizing z with
  | nil => exact (hz (empty_rep.mp h)).elim
  | cons x a ih =>
    obtain ⟨s,u,hs,hu,he⟩ := rep_append.mp (show Represents (duo d x ++ blocks d a) z from h)
    by_cases h0 : s = 0
    · rw [h0,zero_add] at he
      subst u
      obtain ⟨b,t,hb,ht,hp⟩ := ih ha.tail hz hu
      have hr := (reg_of_blocks hb.other).tail
      refine ⟨x::b,t,(hb.left (reg_duo hd ha.head)).trans
        ((swap_head ha.head hz hr).blocks hd),ht,?_⟩
      simp only [List.prod_cons]
      linear_combination x * hp
    obtain ⟨v,hv,he'⟩ := duo_norm.mp hs
    have hh := blocks_move hd ha.head h0 hs ha.tail
    by_cases h1 : u = 0
    · rw [h1,add_zero] at he
      subst s
      refine ⟨a,v,hh,hv,?_⟩
      rw [List.prod_cons,← he']
      ring
    obtain ⟨b,t,hb,ht,hp⟩ := ih ha.tail h1 hu
    have hr := (reg_of_blocks hb.other).tail
    have hj := hh.trans (hb.left (reg_duo hd h0))
    have hk := ((pair_add h0 h1 hz he).right hr).blocks hd
    refine ⟨s*u/z::b,v*t,hj.trans hk,hv.mul ht,?_⟩
    simp only [List.prod_cons]
    rw [← mul_assoc,mul_div_cancel₀ _ hz,mul_assoc s,hp,← he']
    ring

variable [CharZero K]

lemma quad_partner (h : An (x::a)) (d : K) [hs : Fact (∀ r, r ^ 2 ≠ d + 0 * r)]
    (hh : Hyper ((x::a).map (algebraMap K (QuadraticAlgebra K d 0)))) :
    Represents a (-d*x) := by
  obtain ⟨l,hl⟩ := blocks_of_quad h d hh
  have hd : d ≠ 0 := by simpa [eq_comm] using hs.out 0
  obtain ⟨b,t,hb,_⟩ := blocks_represent hd (reg_of_blocks hl.other) h.reg.head
    (hl.symm.rep (head_rep x a))
  have he : Eqv (x::a) (x :: -d*x :: blocks d b) := hl.trans hb
  exact he.cancel.rep (head_rep _ _)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b : List K} {x y d : K}

lemma duo_an (hd : ∀ t, t^2 ≠ d) (hx : x ≠ 0) : An (duo d x) := by
  have hn : d ≠ 0 := by simpa [eq_comm] using hd 0
  have hr := reg_duo hn hx
  apply (swap_head hx hr.tail.head hr.tail.tail).symm.an
  refine an_cons.mpr ⟨an_one hx,?_⟩
  intro h
  obtain ⟨t,v,hv,ht⟩ := rep_cons.mp h
  rw [empty_rep] at hv
  apply hd t
  apply mul_left_cancel₀ hx
  rw [hv,add_zero] at ht
  linear_combination ht

lemma opposite_blocks (hd : ∀ t, t^2 ≠ d) (ha : Reg a) (hi : ¬ An (blocks d a)) :
    ∃ b x t, Eqv (blocks d a) (blocks d (x :: -x :: b)) ∧ DNorm d t ∧
      -(x^2) * b.prod = a.prod * t := by
  have hn : d ≠ 0 := by simpa [eq_comm] using hd 0
  induction a with
  | nil => exact (hi an_empty).elim
  | cons c a ih =>
    by_cases hh : An (blocks d a)
    · have hv : ∃ x, x ≠ 0 ∧ Represents (duo d c) x ∧ Represents (blocks d a) (-x) := by
        by_contra! h
        exact hi (an_add (duo_an hd ha.head) hh (fun x h1 h2 =>
          by_contra fun h0 => h x h0 h1 h2))
      obtain ⟨x,hx,hc,ht⟩ := hv
      obtain ⟨v,hv,he⟩ := duo_norm.mp hc
      obtain ⟨b,t,hb,ht',hp⟩ := blocks_represent hn ha.tail (neg_ne_zero.mpr hx) ht
      refine ⟨b,x,v*t,(duo_move hn ha.head hx hc).add hb,hv.mul ht',?_⟩
      rw [List.prod_cons]
      calc
        _ = x * (-x*b.prod) := by ring
        _ = _ := by rw [hp,← he]; ring
    · obtain ⟨b,x,t,hb,ht,hp⟩ := ih ha.tail hh
      have hr := reg_of_blocks hb.other
      have he := (swap_head ha.head hr.head hr.tail).trans
        ((swap_head ha.head hr.tail.head hr.tail.tail).head hr.head)
      refine ⟨c::b,x,t,(hb.left (reg_duo hn ha.head)).trans (he.blocks hn),ht,?_⟩
      simp only [List.prod_cons]
      linear_combination c * hp

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {a b : List K} {x d : K} {i j : ℕ}

def Wide (a : List K) (i : ℕ) : Prop := IsotropicSpace a.get i

lemma wide_fn {n : ℕ} {f : Fin n → K} :
    Wide (List.ofFn f) i ↔ IsotropicSpace f i := on_list (fun v => IsotropicSpace v i) f

lemma Wide.mono (h : Wide a i) (he : j ≤ i) : Wide a j := space_down h he

lemma Wide.iso (h : Wide a i) (hi : 0 < i) : ¬ An a := fun ha =>
  hi.not_ge ((an_iff.mp ha).le h)

lemma Eqv.wide (h : Eqv a b) (hi : Wide b i) : Wide a i := h.frame.space hi

lemma Wide.cancel (h : Wide (x :: -x :: a) (i+1)) (hx : x ≠ 0) : Wide a i := by
  unfold Wide at *
  rw [get_head,get_head] at h
  cases i with
  | zero => exact IsotropicSpace.zero _
  | succ i =>
    by_contra hn
    exact bound_iff.mp ((bound_iff.mpr hn).add_hyp hx) h

lemma Wide.plane (h : Wide a i) (x : K) : Wide (x :: -x :: a) (i+1) := by
  unfold Wide
  rw [get_head,get_head]
  exact IsotropicSpace.add_hyp h x

lemma Wide.neg_pair (h : Wide (a ++ opp a ++ b) (i + a.length)) (ha : Reg a) (hb : Reg b) :
    Wide b i := by
  induction a with
  | nil => exact h
  | cons x a ih =>
    have he : Eqv (a ++ -x :: opp a) (-x :: (a ++ opp a)) := by
      simpa only [List.append_assoc,List.nil_append,List.cons_append] using
        (commute ha.tail (show Reg [-x] by simpa [Reg] using ha.head)).right ha.tail.opposite
    simp only [opp,scale_cons,neg_one_mul,List.cons_append] at h
    exact ih ((((he.head ha.head).right hb).symm.wide h).cancel ha.head) ha.tail

lemma Wide.append (h : Wide a i) (ha : Reg a) (hb : Reg b) : Wide (a ++ b) i := by
  induction b with
  | nil => simpa using h
  | cons x b ih =>
    have hr := reg_append.mpr ⟨ha,hb.tail⟩
    have he : Eqv (a ++ x :: b) (x :: (a ++ b)) := by
      simpa only [List.append_assoc,List.nil_append,List.cons_append] using
        (commute ha (show Reg [x] by simpa [Reg] using hb.head)).right hb.tail
    apply he.wide
    have hf : Frame (Fin.cons x (a ++ b).get : Fin ((a ++ b).length+1) → K) (a ++ b).get := by
      refine ⟨reg_get.mp hr,fun j => Pi.single j.succ 1,?_⟩
      intro u v
      simp [Pi.single_apply,mul_ite]
      split_ifs <;> grind
    unfold Wide
    rw [get_head]
    exact hf.space (ih hb.tail)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b : List K} {x y d : K} {k : ℕ}

lemma opp_duo (d x : K) : duo d (-x) = opp (duo d x) := by
  simp [duo,opp,scale,mul_neg,neg_mul]

lemma block_planes (d x : K) (b : List K) :
    blocks d (x :: -x :: b) = duo d x ++ opp (duo d x) ++ blocks d b := by
  rw [blocks,blocks,opp_duo,List.append_assoc]

lemma two_block_split (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : DNorm d (-(x*y))) : Hyper (blocks d [x,y]) := by
  have h : DNorm d (-x/y) := by
    apply DNorm.strip hy
    rwa [show y^2 * (-x/y) = -(x*y) by field_simp]
  have hr : Represents (duo d y) (-x) :=
    duo_norm.mpr ⟨-x/y,h,mul_div_cancel₀ _ hy⟩
  have he := (blocks_move hd hy (neg_ne_zero.mpr hx) hr (show Reg [] by simp [Reg])).left
    (reg_duo hd hx)
  have he' : Eqv (blocks d [x,y]) (blocks d [x,-x]) := he
  apply he'.hyper
  rw [block_planes,blocks,List.append_nil]
  exact (reg_duo hd hx).neg_pair

variable [NeZero (2 : K)]

theorem hermitian_split (hd : d ≠ 0) (ha : Reg a) (he : a.length = 2*(k+1))
    (hn : DNorm d ((-1)^(k+1) * a.prod)) (hw : Wide (blocks d a) (2*k)) :
    Hyper (blocks d a) := by
  by_cases hs : ∃ t, t^2 = d
  · obtain ⟨t,ht⟩ := hs
    exact blocks_split hd ha ht
  push Not at hs
  induction k generalizing a with
  | zero =>
    match a with
    | x :: y :: b =>
      have h0 : b = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at he; omega)
      subst b
      exact two_block_split hd ha.head ha.tail.head (by simpa using hn)
    | [] => simp at he
    | [_] => simp at he
  | succ k ih =>
    obtain ⟨b,x,t,hb,ht,hp⟩ := opposite_blocks hs ha (hw.iso (by omega))
    have hr := reg_of_blocks hb.other
    have hx := hr.head
    have hl := hb.len
    simp only [len_blocks,List.length_cons] at hl
    have hn' : DNorm d ((-1)^(k+1)*b.prod) := by
      apply DNorm.strip hx
      have hh := hn.mul ht
      rw [mul_assoc,← hp,pow_succ _ (k+1)] at hh
      convert hh using 1
      ring
    rw [block_planes] at hb
    have hw' : Wide (duo d x ++ opp (duo d x) ++ blocks d b) (2*k+(duo d x).length) := by
      rw [show 2*k+(duo d x).length = 2*(k+1) by simp [duo]; omega]
      exact hb.symm.wide hw
    have hb' := hr.tail.tail
    have hs' := hb'.blocks hd
    have hd' := reg_duo hd hx
    have hh := ih hb' (by omega) hn' (hw'.neg_pair hd' hs')
    exact hb.hyper (hd'.neg_pair.add hh (reg_append.mpr ⟨hd',hd'.opposite⟩) hs')

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {a b : List K} {x y z : K} {k : ℕ}

lemma prod_map (a : List K) (f : K →+* L) : (a.map f).prod = f a.prod := by
  induction a <;> simp_all

lemma Eqv.square (h : Eqv a b) (hs : ∃ t : K, t^2 = (-1)^k * a.prod) :
    ∃ t : K, t^2 = (-1)^k * b.prod := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨u,hu⟩ := h.det
  exact ⟨t*u,by rw [mul_pow,ht,hu]; ring⟩

lemma square_cancel (hx : x ≠ 0)
    (h : ∃ t : K, t^2 = (-1)^(k+1) * (x :: -x :: a).prod) :
    ∃ t : K, t^2 = (-1)^k * a.prod := by
  obtain ⟨u,hu⟩ := h
  rw [List.prod_cons,List.prod_cons,pow_succ (-1 : K) k] at hu
  refine ⟨u/x,?_⟩
  rw [div_pow,hu]
  field_simp

variable [NeZero (2 : K)]

lemma binary_square (hx : x ≠ 0) (hy : y ≠ 0) (hz : z^2 = -(x*y)) :
    Hyper [x,y] := by
  apply binary_hyper (reg_pair hx hy) rfl
  intro ha
  apply (an_cons.mp ha).2
  have he : (z/y)^2 * y = -x := by
    rw [div_pow,hz]
    field_simp
  exact he ▸ (head_rep y []).sq_mul (z/y)

lemma square_split (ha : Reg a) (he : a.length = 2*(k+1))
    (hs : ∃ t : K, t^2 = (-1)^(k+1) * a.prod) (hw : Wide a k) : Hyper a := by
  induction k generalizing a with
  | zero =>
    obtain ⟨z,hz⟩ := hs
    match a with
    | x :: y :: b =>
      have h0 : b = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at he; omega)
      subst b
      exact binary_square ha.head ha.tail.head (z := z) (by simpa using hz)
    | [] => simp at he
    | [_] => simp at he
  | succ k ih =>
    obtain ⟨x,r,hr⟩ := take_plane ha (hw.iso (by omega))
    have hl := hr.len
    simp only [List.length_cons] at hl
    have hx := hr.other.head
    exact hr.hyper ((ih hr.other.tail.tail (by omega) (square_cancel hx (hr.square hs))
      ((hr.symm.wide hw).cancel hx)).plane x)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L M : Type} [Field K] [Field L] [Field M] {a b r : List K} {i : ℕ}

structure TestForm (r : List K) : Prop where
  reg : Reg r
  even : Even r.length
  small : r.length ≤ 12
  nonsplit : ¬ Hyper r

lemma TestForm.map (h : TestForm r) (f : K →+* L) (hh : ¬ Hyper (r.map f)) :
    TestForm (r.map f) :=
  ⟨h.reg.map f,by simpa using h.even,by simpa using h.small,hh⟩

def CanOpen (p : List K) : Prop :=
  ∀ r, TestForm r → ∃ (L : Type) (_ : Field L) (f : K →+* L), ¬ An (p.map f) ∧ ¬ Hyper (r.map f)

def CanSplit (a : List K) (i : ℕ) : Prop :=
  ∀ r, TestForm r → ∃ (L : Type) (_ : Field L) (f : K →+* L), Wide (a.map f) i ∧ ¬ Hyper (r.map f)

def OpenTen : Prop := ∀ (K : Type) [Field K] [CharZero K] (p : List K),
  Reg p → p.length = 10 → CanOpen p

def ThreeAfterTwo : Prop := ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
  (∀ j, a j ≠ 0) → HighIndex a → ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
  finrank K L ≤ 2 → CanSplit (List.ofFn (algebraMap K L ∘ a)) 3

lemma map_comp (a : List K) (f : K →+* L) (g : L →+* M) :
    a.map (g.comp f) = (a.map f).map g := by rw [List.map_map]; rfl

theorem joint_of_capture {p : Fin 9 → K} {q : Fin 10 → K}
    {r : List L} (f : K →+* L) (hq : ∀ i, q i ≠ 0)
    (hp : CanSplit (List.ofFn (f ∘ p)) 3) (ho : OpenTen)
    (hr : TestForm r) (hc : ∀ (M : Type) [Field M] (g : L →+* M),
      IsotropicSpace (g ∘ f ∘ q) 4 → Hyper (r.map g)) [CharZero K] : Joint p q 3 := by
  obtain ⟨E,_,u,he,hu⟩ := hp r hr
  have _ := charZero_of_injective_ringHom (u.comp f).injective
  obtain ⟨F,_,v,hv,hh⟩ := ho E (List.ofFn (u ∘ f ∘ q)) (reg_fn.mpr
    (map_ne_diag u (map_ne_diag f hq))) (by simp) _ (hr.map u hu)
  rw [List.map_ofFn,wide_fn] at he
  rw [List.map_ofFn,an_fn] at hv
  refine ⟨F,_,(v.comp u).comp f,space_map v he,hv,bound_iff.mpr ?_⟩
  intro hs
  exact hh (by rw [← map_comp]; exact hc F (v.comp u) hs)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {a b : List K} {x y d : K} {k : ℕ}

lemma Wide.tail (h : Wide (x::a) (k+1)) (hr : Reg (x::a)) : Wide a k := by
  have hn : Reg [-x] := by simpa [Reg] using hr.head
  have ht := (commute hr hn).symm.wide (h.append hr hn)
  exact ((swap_head (neg_ne_zero.mpr hr.head) hr.head hr.tail).symm.wide ht).cancel hr.head

lemma block_test (hd : d ≠ 0) (he : a.length = 5) (h : An (blocks d a)) :
    TestForm (blocks d (-a.prod :: a)) := by
  have ha := reg_of_blocks h.reg
  have hr := (reg_cons.mpr ⟨neg_ne_zero.mpr (reg_prod ha),ha⟩).blocks hd
  refine ⟨hr,⟨6,by simp [he]⟩,by simp [he],?_⟩
  rintro ⟨j,hj,hw⟩
  have he' : j = 6 := by simp [he] at hj; omega
  subst j
  have hw' : Wide (blocks d (-a.prod :: a)) 6 := hw
  rw [blocks] at hw' hr
  have hh := (Wide.tail hw' hr).tail hr.tail
  exact hh.iso (by omega) h

lemma block_capture (hd : d ≠ 0) (ha : Reg a) (he : a.length = 5)
    (f : K →+* L) [CharZero L] (hw : Wide ((blocks d a).map f) 4) :
    Hyper ((blocks d (-a.prod :: a)).map f) := by
  have hd' := (map_ne_zero_iff _ f.injective).mpr hd
  have ha' := ha.map f
  have hn := neg_ne_zero.mpr (reg_prod ha')
  rw [blocks_map,List.map_cons,map_neg,← prod_map]
  rw [blocks_map] at hw
  refine hermitian_split (k := 2) hd' (reg_cons.mpr ⟨hn,ha'⟩) (by simp [he]) ?_ ?_
  · convert dnorm_sq (f d) (a.map f).prod using 1
    rw [List.prod_cons]
    ring
  · have hh := reg_duo hd' hn
    exact (commute hh (ha'.blocks hd')).wide (hw.append (ha'.blocks hd') hh)

lemma signed_capture {q : Fin 10 → K} (hq : ∀ i, q i ≠ 0) [CharZero K]
    (hs : ∃ t : K, t^2 = -(List.ofFn q).prod) (f : K →+* L) (hw : IsotropicSpace (f ∘ q) 4) :
    Hyper ((List.ofFn q).map f) := by
  have _ := charZero_of_injective_ringHom f.injective
  refine square_split (k := 4) ((reg_fn.mpr hq).map f) (by simp) ?_ ?_
  · obtain ⟨t,ht⟩ := hs
    refine ⟨f t,?_⟩
    rw [← map_pow,ht,map_neg,prod_map]
    ring
  · rwa [List.map_ofFn,wide_fn]

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] [CharZero K] {p : Fin 9 → K} {q : Fin 10 → K}
  {a : List K} {d : K}

lemma joint_signed (ht : ThreeAfterTwo) (ho : OpenTen) (hp : ∀ i, p i ≠ 0)
    (hi : HighIndex p) (hq : ∀ i, q i ≠ 0)
    [Algebra K L] [FiniteDimensional K L] (hl : finrank K L ≤ 2)
    (hs : ∃ t : L, t^2 = -(algebraMap K L) (List.ofFn q).prod)
    (hn : ¬ Hyper ((List.ofFn q).map (algebraMap K L))) : Joint p q 3 := by
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  rw [List.map_ofFn] at hn
  have hr : TestForm (List.ofFn (algebraMap K L ∘ q)) :=
    ⟨reg_fn.mpr (map_ne_diag _ hq),⟨5,by simp⟩,by simp,hn⟩
  refine joint_of_capture (algebraMap K L) hq (ht K p hp hi L hl) ho hr (fun M _ g h =>
    signed_capture (map_ne_diag _ hq) ?_ g h)
  rwa [← List.map_ofFn,prod_map]

lemma joint_blocks (ht : ThreeAfterTwo) (ho : OpenTen) (hp : ∀ i, p i ≠ 0)
    (hi : HighIndex p) (hq : An (List.ofFn q)) (hd : d ≠ 0)
    (he : Eqv (List.ofFn q) (blocks d a)) : Joint p q 3 := by
  have hl : a.length = 5 := by
    have := he.len
    rw [List.length_ofFn,len_blocks] at this
    omega
  have hh := ht K p hp hi K (by simp)
  refine joint_of_capture (algebraMap K K) (reg_fn.mp hq.reg) hh ho
    (block_test hd hl (he.an hq)) ?_
  intro M _ g h
  have _ := charZero_of_injective_ringHom g.injective
  apply block_capture hd (reg_of_blocks he.other) hl
  apply (he.map g).symm.wide
  rw [List.map_ofFn,wide_fn]
  exact h

theorem reverse_of_preservation (ht : ThreeAfterTwo) (ho : OpenTen) : ReverseTest 3 := by
  intro K _ _ p hp hi q hq
  have ha := an_fn.mpr hq
  have hr := reg_fn.mp ha.reg
  let d := -(List.ofFn q).prod
  have hd : d ≠ 0 := neg_ne_zero.mpr (reg_prod ha.reg)
  by_cases hs : ∃ t, t^2 = d
  · refine joint_signed (L := K) ht ho hp hi hr (by simp) (by simpa [d] using hs) ?_
    intro hh
    have he := hh.empty (by simpa using ha)
    simp at he
  push Not at hs
  have _ : Fact (∀ t, t^2 ≠ d + 0*t) := ⟨by simpa using hs⟩
  let Q := QuadraticAlgebra K d 0
  let f := algebraMap K Q
  by_cases hh : Hyper ((List.ofFn q).map f)
  · obtain ⟨a,he⟩ := blocks_of_quad ha d hh
    exact joint_blocks ht ho hp hi ha hd he
  · refine joint_signed (L := Q) ht ho hp hi hr (QuadraticAlgebra.finrank_eq_two _ _).le
      ⟨QuadraticAlgebra.omega,?_⟩ hh
    rw [← map_neg]
    change (QuadraticAlgebra.omega : Q)^2 = f d
    simpa [sq,Q,f] using QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := d) (b := (0 : K))

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {a b c p r : List K} {x y : K}

def Kills (p r : List K) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L), ¬ An (p.map f) → Hyper (r.map f)

lemma Kills.map (h : Kills p r) (f : K →+* L) : Kills (p.map f) (r.map f) := by
  intro M _ g hi
  rw [← map_comp] at hi ⊢
  exact h M _ hi

lemma Kills.an (h : Kills p r) (hn : ¬ Hyper r) : An p := by
  by_contra hp
  apply hn
  simpa using h K (RingHom.id K) (by simpa using hp)

lemma Kills.pre (h : Kills p r) (he : Contains p a) : Kills a r :=
  fun L _ f ht => h L f fun ha => ht ((he.map f).an ha)

lemma Kills.post (h : Kills p r) (he : Eqv r a) : Kills p a :=
  fun L _ f ht => (he.map f).symm.hyper (h L f ht)

lemma Kills.scale_left (h : Kills p r) (hx : x ≠ 0) : Kills (scale x p) r := by
  intro L _ f ht
  rw [scale_map] at ht
  exact h L f (fun ha => ht (ha.scale ((map_ne_zero_iff _ f.injective).mpr hx)))

lemma Kills.scale_right (h : Kills p r) (x : K) : Kills p (scale x r) := by
  intro L _ f ht
  rw [scale_map]
  exact (h L f ht).scale _

lemma Kills.cancel (h : Kills p (x :: -x :: r)) (hx : x ≠ 0) : Kills p r := by
  intro L _ f ht
  have hh := h L f ht
  rw [List.map_cons,List.map_cons,map_neg] at hh
  exact hh.cancel ((map_ne_zero_iff _ f.injective).mpr hx)

lemma Represents.map (h : Represents a x) (f : K →+* L) : Represents (a.map f) (f x) := by
  obtain ⟨u,hu⟩ := h
  rw [← List.ofFn_get a,List.map_ofFn,rep_fn]
  exact ⟨f ∘ u,by rw [← hu]; simp [B,map_sum]⟩

lemma An.pure [Infinite K] (h : An a) (m : ℕ) :
    An (a.map (algebraMap K (FractionRing (MvPolynomial (Fin m) K)))) := by
  rw [← List.ofFn_get a,List.map_ofFn,an_fn]
  exact anisotropic_pure (m := m) _ h

variable [CharZero K]

lemma Kills.partner (h : Kills (x::a) (x::b)) (ha : An (x::a)) (hb : An (x::b))
    (hv : Represents a y) : Represents b y := by
  by_cases hy : y = 0
  · subst y
    exact zero_rep _
  have hx := ha.reg.head
  let d := -y/x
  have he : -d*x = y := by unfold d; field_simp
  have _ : Fact (∀ t, t^2 ≠ d + 0*t) := by
    constructor
    intro t ht
    rw [zero_mul,add_zero] at ht
    have ht' : t ≠ 0 := fun hz =>
      div_ne_zero (neg_ne_zero.mpr hy) hx (show d = 0 by rw [← ht,hz]; simp)
    apply (an_cons.mp ha).2
    have hz : t⁻¹^2 * y = -x := by
      rw [inv_pow,ht]
      unfold d
      field_simp
    rw [← hz]
    exact hv.sq_mul _
  let Q := QuadraticAlgebra K d 0
  let f := algebraMap K Q
  let t := (QuadraticAlgebra.omega : Q)
  have ht : t^2 = f d := by
    simpa [t,sq,Q,f] using QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := d) (b := (0 : K))
  have hn : t ≠ 0 := by
    intro hz
    have hd : f d ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (div_ne_zero (neg_ne_zero.mpr hy) hx)
    exact hd (by rw [← ht,hz]; simp)
  rw [← he]
  apply quad_partner hb d
  apply h Q f
  rw [List.map_cons,an_cons]
  intro hh
  apply hh.2
  have hz : t⁻¹^2 * f y = -f x := by
    rw [inv_pow,ht,← he,map_mul,map_neg]
    rw [neg_mul,mul_neg,inv_mul_cancel_left₀ (show f d ≠ 0 by rw [← ht]; exact pow_ne_zero _ hn)]
  rw [← hz]
  exact (hv.map f).sq_mul _

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] [CharZero K] {a b p r : List K} {x y z : K} {n : ℕ}

theorem contains_of_generic (p : Fin (n+1) → K) (hp : ∀ i, p i ≠ 0) (hb : An b)
    (h : ∀ (m : ℕ), let L := FractionRing (MvPolynomial (Fin m) K)
      ∀ y : L, Represents ((List.ofFn p).map (algebraMap K L)) y →
        Represents (b.map (algebraMap K L)) y) : Contains b (List.ofFn p) := by
  let R := MvPolynomial (Fin n) K
  let L := FractionRing R
  let f := algebraMap K L
  let u (i : Fin n) := algebraMap R L (MvPolynomial.X i)
  let y := f (p (Fin.last n)) + ∑ i, f (p i.castSucc) * u i ^ 2
  have hr : Represents ((List.ofFn p).map f) y := by
    rw [List.map_ofFn,rep_fn]
    refine ⟨Fin.snoc u 1,?_⟩
    rw [Five.self,Fin.sum_univ_castSucc]
    simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last,one_pow,mul_one,y,add_comm]
  have ht : Represents (b.map f) y := h n y hr
  rw [← List.ofFn_get b,List.map_ofFn,rep_fn] at ht
  obtain ⟨v,hv⟩ := ht
  rw [Five.self] at hv
  have he := Nine.cassels_subform b.get hb (fun i : Fin n => p i.castSucc)
    (fun _ => hp _) (p (Fin.last n)) (hp _) v hv
  rw [show (Fin.snoc (fun i : Fin n => p i.castSucc) (p (Fin.last n)) : Fin (n+1) → K) = p
    from Fin.snoc_init_self p] at he
  exact contains_of_frame hb.reg ((on_list (fun q => Frame b.get q) p).mpr he)

theorem Kills.same (h : Kills (x::a) (x::b)) (ha : An (x::a)) (hb : An (x::b)) :
    Contains b a := by
  cases a with
  | nil => exact ⟨b,Eqv.refl hb.tail.reg⟩
  | cons u a =>
    let p : Fin (a.length+1) → K := (u::a).get
    have he : List.ofFn p = u::a := List.ofFn_get _
    rw [← he]
    apply contains_of_generic p (reg_get.mp ha.tail.reg) hb.tail
    intro m L y hv
    have _ := charZero_of_injective_ringHom (algebraMap K L).injective
    rw [he] at hv
    exact (h.map (algebraMap K L)).partner (ha.pure m) (hb.pure m) hv

lemma Kills.include_scaled (h : Kills p r) (hp : An p) (hr : An r)
    (hv : Represents p x) (hx : x ≠ 0) (hw : Represents r (z*x)) (hz : z ≠ 0) :
    Contains r (scale z p) := by
  have hn := mul_ne_zero hz hx
  obtain ⟨a,ha⟩ := (show Represents (scale z p) (z*x) from rep_scale.mpr ⟨x,hv,rfl⟩).extract
    (hp.reg.scale hz) hn
  obtain ⟨b,hb⟩ := hw.extract hr.reg hn
  have he : Contains (scale z p) (z*x::a) := ⟨[],by simpa using ha⟩
  obtain ⟨t,ht⟩ := (((h.scale_left hz).pre he).post hb).same (ha.an (hp.scale hz)) (hb.an hr)
  have ht' : Eqv (z*x::b) ((z*x::a) ++ t) := ht.head hn
  exact ⟨t,(hb.trans ht').trans (ha.symm.right (reg_append.mp ht.other).2)⟩

theorem Kills.size (h : Kills p r) (hp : An p) (hr : An r) (hne : r ≠ []) :
    p.length ≤ r.length := by
  match p,r with
  | [],r => simp
  | x::p,[] => contradiction
  | x::p,y::r =>
    have hv : Represents (y::r) (y/x*x) := by rw [div_mul_cancel₀ _ hp.reg.head]; exact head_rep _ _
    simpa only [len_scale] using
      (h.include_scaled hp hr (head_rep _ _) hp.reg.head hv (div_ne_zero hr.reg.head hp.reg.head)).size

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b : List K} {x y z w t : K}

lemma reg_single (hx : x ≠ 0) : Reg [x] := by simpa [Reg] using hx

lemma sq_scale (ha : Reg a) (ht : t ≠ 0) : Eqv a (scale (t^2) a) := by
  induction a with
  | nil => exact Eqv.refl ha
  | cons x a ih =>
    have hx := ha.head
    have hn := mul_ne_zero (pow_ne_zero 2 ht) hx
    have he : Eqv [x] [t^2*x] := by
      refine ⟨reg_single hx,rfl,reg_get.mp (reg_single hn),fun _ _ => t,?_⟩
      intro i j
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _,
        show j = 0 from Subsingleton.elim (α := Fin 1) _ _,if_pos rfl]
      simp [sq]
      ring
    exact he.add (ih ha.tail)

lemma pair_twice (h : Eqv [x,y] [z,w]) (ha : Reg a) :
    Eqv (scale x a ++ scale y a) (scale z a ++ scale w a) := by
  induction a with
  | nil => exact .refl ha
  | cons t a ih =>
    have hx := h.reg.head
    have hy := h.reg.tail.head
    have hz := h.other.head
    have hw := h.other.tail.head
    have hh : Eqv [x*t,y*t] [z*t,w*t] := by simpa [scale,mul_comm t] using h.scale ha.head
    have hr := ha.tail
    have ht := ha.head
    have h1 := shuffle (reg_single (mul_ne_zero hx ht)) (hr.scale hx)
      (reg_single (mul_ne_zero hy ht)) (hr.scale hy)
    have h2 := shuffle (reg_single (mul_ne_zero hz ht)) (hr.scale hz)
      (reg_single (mul_ne_zero hw ht)) (hr.scale hw)
    exact h1.trans ((hh.add (ih hr)).trans h2.symm)

lemma scale_product (h1 : Eqv a (scale x a)) (h2 : Eqv a (scale y a)) :
    Eqv a (scale (x*y) a) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_mul]
    exact h1
  rw [← scale_scale]
  exact h1.trans (h2.scale hx)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a : List K} {c x y z : K}

def Round (a : List K) : Prop := ∀ x, x ≠ 0 → Represents a x → Eqv a (scale x a)

def twice (a : List K) (c : K) := a ++ scale c a

@[simp] lemma len_twice (a : List K) (c : K) : (twice a c).length = 2*a.length := by
  simp [twice,two_mul]

lemma reg_twice (ha : Reg a) (hc : c ≠ 0) : Reg (twice a c) :=
  reg_append.mpr ⟨ha,ha.scale hc⟩

lemma twice_similarity (h : Eqv a (scale x a)) (hc : c ≠ 0) :
    Eqv (twice a c) (scale x (twice a c)) := by
  rw [twice,scale_append,scale_scale,mul_comm x c,← scale_scale]
  exact h.add (h.scale hc)

lemma twice_exchange (ha : Reg a) (hc : c ≠ 0) :
    Eqv (twice a c) (scale c (twice a c)) := by
  rw [twice,scale_append,scale_scale,← sq]
  exact (commute ha (ha.scale hc)).trans ((sq_scale ha hc).left (ha.scale hc))

lemma twice_combine (h1 : Eqv a (scale x a)) (h2 : Eqv a (scale y a))
    (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (he : x+c*y = z) :
    Eqv (twice a c) (scale z (twice a c)) := by
  have hr := h1.reg
  have hi := h1.add (h2.scale hc)
  rw [scale_scale] at hi
  have hj := pair_twice (pair_add hx (mul_ne_zero hc hy) hz he) hr
  have hk : Eqv (scale (x*(c*y)/z) a) (scale (z*c) a) := by
    have hu := ((scale_product h1 h2).symm.trans (sq_scale hr hz)).scale (div_ne_zero hc hz)
    rw [scale_scale,scale_scale,
      show c/z*(x*y) = x*(c*y)/z by ring,show c/z*z^2 = z*c by field_simp] at hu
    exact hu
  rw [twice,scale_append,scale_scale]
  exact hi.trans (hj.trans (hk.left (hr.scale hz)))

lemma round_twice (ha : Reg a) (h : Round a) (hc : c ≠ 0) : Round (twice a c) := by
  intro z hz hv
  obtain ⟨x,y,hx,hy,e⟩ := rep_append.mp hv
  obtain ⟨u,hu,rfl⟩ := rep_scale.mp hy
  by_cases hx' : x = 0
  · rw [hx',zero_add] at e
    subst z
    have hn := right_ne_zero_of_mul hz
    exact scale_product (twice_exchange ha hc) (twice_similarity (h u hn hu) hc)
  by_cases hu' : u = 0
  · rw [hu',mul_zero,add_zero] at e
    subst z
    exact twice_similarity (h x hx' hx) hc
  exact twice_combine (h x hx' hx) (h u hu' hu) hc hx' hu' hz e

lemma round_one : Round ([1] : List K) := by
  intro z hz h
  obtain ⟨t,u,hu,ht⟩ := rep_cons.mp h
  rw [empty_rep] at hu
  rw [hu,one_mul,add_zero] at ht
  subst z
  exact sq_scale (reg_single one_ne_zero) (fun e => hz (by rw [e]; simp))

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {a b : List K} {x y c : K}

structure Pf (a : List K) : Prop where
  reg : Reg a
  behavior : ∀ (L : Type) [Field L] [CharZero L] (f : K →+* L),
    (An (a.map f) ∧ Round (a.map f)) ∨ Hyper (a.map f)

lemma pf_one : Pf ([1] : List K) := by
  refine ⟨reg_single one_ne_zero,fun L _ _ f => Or.inl ?_⟩
  rw [List.map_cons,map_one,List.map_nil]
  exact ⟨an_one one_ne_zero,round_one⟩

lemma twice_map (a : List K) (c : K) (f : K →+* L) :
    (twice a c).map f = twice (a.map f) (f c) := by rw [twice,List.map_append,scale_map,twice]

lemma twice_iso (ha : An a) (h : Round a) (hc : c ≠ 0) (hi : ¬ An (twice a c)) :
    Hyper (twice a c) := by
  have hv : ∃ x, x ≠ 0 ∧ Represents a x ∧ Represents (scale c a) (-x) := by
    by_contra! hn
    exact hi (an_add ha (ha.scale hc) (fun x hx hy => by_contra fun hz => hn x hz hx hy))
  obtain ⟨x,hx,h1,h2⟩ := hv
  obtain ⟨y,hy,he⟩ := rep_scale.mp h2
  have hy' : y ≠ 0 := by rintro rfl; simp [hx] at he
  have hr := h x hx h1
  have ht := (h y hy' hy).scale hc
  rw [scale_scale,he,← neg_one_mul x,← scale_scale] at ht
  exact (hr.add ht).hyper hr.other.neg_pair

lemma Pf.twice (ha : Pf a) (hc : c ≠ 0) : Pf (twice a c) := by
  refine ⟨reg_twice ha.reg hc,?_⟩
  intro L _ _ f
  rw [twice_map]
  have hn := (map_ne_zero_iff _ f.injective).mpr hc
  rcases ha.behavior L f with ⟨h,r⟩ | h
  · by_cases hi : An (Forms.twice (a.map f) (f c))
    · exact Or.inl ⟨hi,round_twice h.reg r hn⟩
    · exact Or.inr (twice_iso h r hn hi)
  · exact Or.inr (h.add (h.scale _) (ha.reg.map f) ((ha.reg.map f).scale hn))

lemma Pf.kills [CharZero K] (ha : Pf a) : Kills a a := by
  intro L _ f hh
  have _ := charZero_of_injective_ringHom f.injective
  exact (ha.behavior L f).resolve_left (fun h => hh h.1)

lemma Pf.neighbor [CharZero K] (ha : Pf a) (hc : c ≠ 0) (hu : Represents a 1) :
    Kills (a ++ [c]) (Forms.twice a c) := by
  have hv : Represents (scale c a) c := rep_scale.mpr ⟨1,hu,mul_one c⟩
  obtain ⟨r,hr⟩ := hv.extract (ha.reg.scale hc) hc
  exact (ha.twice hc).kills.pre (show Contains (Forms.twice a c) (a ++ [c]) from ⟨r,by rw [List.append_assoc]; exact hr.left ha.reg⟩)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {a b c r p t : List K} {x : K}

lemma Eqv.included (h : Eqv a b) : Contains a b := ⟨[],by simpa using h⟩

lemma Contains.reg (h : Contains a b) : Reg a := by
  obtain ⟨_,ha⟩ := h
  exact ha.reg

lemma Contains.other (h : Contains a b) : Reg b := by
  obtain ⟨_,ha⟩ := h
  exact (reg_append.mp ha.other).1

lemma Contains.add_left (h : Contains a b) (hc : Reg c) : Contains (c ++ a) (c ++ b) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,by rw [List.append_assoc]; exact hr.left hc⟩

lemma Contains.cancel [NeZero (2 : K)] (h : Contains (c ++ a) (c ++ b)) :
    Contains a b := by
  obtain ⟨r,hr⟩ := h
  rw [List.append_assoc] at hr
  exact ⟨r,hr.drop⟩

lemma opp_map (f : K →+* L) (a : List K) :
    (opp a).map f = opp (a.map f) := by rw [opp,scale_map,map_neg,map_one]

lemma opp_scale (x : K) (a : List K) : opp (scale x a) = scale (-x) a := by
  rw [opp,scale_scale,neg_one_mul]

lemma Eqv.opposite (h : Eqv a b) : Eqv (opp a) (opp b) := h.scale (neg_ne_zero.mpr one_ne_zero)

variable [CharZero K]

lemma Kills.diff (h : Kills p (a ++ b)) (g : Kills p (a ++ c))
    (ha : Reg a) (hb : Reg b) (hc : Reg c) : Kills p (b ++ opp c) := by
  intro L _ f hi
  have _ := charZero_of_injective_ringHom f.injective
  have hh := h L f hi
  have hg := g L f hi
  rw [List.map_append] at hh hg ⊢
  rw [opp_map]
  exact difference (ha.map f) (hb.map f) (hc.map f) hh hg

lemma Kills.drop (h : Kills p ((t ++ a) ++ opp (t ++ b))) (ht : Reg t) (ha : Reg a)
    (hb : Reg b) : Kills p (a ++ opp b) := by
  rw [opp,scale_append] at h
  have he := h.post (shuffle ht ha ht.opposite hb.opposite)
  intro L _ f hi
  have _ := charZero_of_injective_ringHom f.injective
  have hh := he L f hi
  rw [List.map_append] at hh
  have hh' := (reg_append.mpr ⟨ht,ht.opposite⟩).map f
  have hw := ht.neg_pair.map f
  exact (hw.remove hh' ((reg_append.mpr ⟨ha,hb.opposite⟩).map f)).mp hh

lemma Kills.common (h : Kills p (a ++ opp b)) (he : Eqv a (t ++ c))
    (hf : Eqv b (t ++ r)) : Kills p (c ++ opp r) :=
  (h.post (he.add hf.opposite)).drop (reg_append.mp he.other).1
    (reg_append.mp he.other).2 (reg_append.mp hf.other).2

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] [CharZero K] {a b p r s t : List K} {x c : K}

lemma no_remainder (hp : An (a ++ [c])) (hr : An ((c :: t) ++ r))
    (hs : An (r ++ opp s)) (he : Eqv (scale c a) ((c :: t) ++ s))
    (hk : Kills (a ++ [c]) (r ++ opp s)) : s = [] := by
  cases s with
  | nil => rfl
  | cons x s =>
    have hc := hr.reg.head
    have hh := reg_append.mp he.other
    have hv := (Contains.right he).rep (head_rep x s)
    obtain ⟨y,hy,hy'⟩ := rep_scale.mp hv
    have hn := hh.2.head
    have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy'; exact hn hy'.symm
    have hu : Represents (a ++ [c]) y := rep_append.mpr ⟨y,0,hy,zero_rep _,add_zero _⟩
    have hw : Represents (r ++ opp (x::s)) (-c*y) := by
      refine rep_append.mpr ⟨0,-x,zero_rep _,rep_scale.mpr ⟨x,head_rep _ _,neg_one_mul _⟩,?_⟩
      rw [zero_add,neg_mul,hy']
    have hi := hk.include_scaled hp hs hu hy0 hw (neg_ne_zero.mpr hc)
    have hj := hi.trans ((Contains.left (Eqv.refl hp.reg)).scale (neg_ne_zero.mpr hc))
    rw [← opp_scale] at hj
    have ht := he.trans (commute hh.1 hh.2)
    have hf := ((commute hs.left.reg hs.right.reg).symm.included.trans hj).trans
      ht.opposite.included
    rw [opp,opp,scale_append] at hf
    have hf' : Contains r (opp (c::t)) := hf.cancel
    have hneg : Represents r (-c) := hf'.rep (by
      rw [opp,scale_cons,neg_one_mul]
      exact head_rep _ _)
    have hbad : Represents (t ++ r) (-c) :=
      rep_append.mpr ⟨0,-c,zero_rep _,hneg,zero_add _⟩
    exact ((an_cons.mp hr).2 hbad).elim

theorem grow_summand (ha : Pf a) (hu : Represents a 1) (h : An (a ++ c :: b))
    (hk : Kills (a ++ c :: b) (a ++ c :: b)) : Contains (c::b) (scale c a) := by
  have hc := h.right.reg.head
  have hr := ha.reg.scale hc
  have ht : Contains (a ++ c::b) (a ++ [c]) := ⟨b,by rw [List.append_assoc]; exact .refl h.reg⟩
  have hdiff := (hk.pre ht).diff (ha.neighbor hc hu) ha.reg h.right.reg hr
  have hv := (show Represents (scale c a) c from rep_scale.mpr ⟨1,hu,mul_one c⟩)
  obtain ⟨d,hd⟩ := hv.extract hr hc
  obtain ⟨t,r,s,he,hf,hs⟩ := common_subform h.right.tail (hd.an (h.left.scale hc)).tail
  have h1 : Eqv (c::b) ((c::t) ++ r) := he.head hc
  have h2 : Eqv (scale c a) ((c::t) ++ s) := hd.trans (hf.head hc)
  have he' := no_remainder (ht.an h) (h1.an h.right) hs h2 (hdiff.common h1 h2)
  rw [he',List.append_nil] at h2
  exact (Contains.left h1).trans h2.symm.included

theorem grow (h : An r) (hk : Kills r r) (ha : Pf a) (hu : Represents a 1)
    (hi : Contains r a) (hl : a.length < r.length) :
    ∃ c, c ≠ 0 ∧ Contains r (twice a c) := by
  obtain ⟨b,hb⟩ := hi
  cases b with
  | nil => rw [hb.len,List.append_nil] at hl; omega
  | cons c b =>
    have hs := hb.an h
    have hh := (hk.pre hb.included).post hb
    exact ⟨c,hs.right.reg.head,hb.included.trans ((grow_summand ha hu hs hh).add_left ha.reg)⟩

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b r : List K} {x : K}

lemma twice_unit (h : Represents a 1) (x : K) : Represents (twice a x) 1 :=
  rep_append.mpr ⟨1,0,h,zero_rep _,add_zero _⟩

lemma three_doubles (x y z : K) :
    twice (twice (twice [1] x) y) z = List.ofFn (octWeights x y z) := by
  simp [twice,scale,List.ofFn_succ,octWeights,mul_comm,mul_left_comm]

def Oct (r : List K) : Prop :=
  ∃ z x y w : K, z ≠ 0 ∧ Eqv (scale z r) (List.ofFn (octWeights x y w))

lemma Oct.len (h : Oct r) : r.length = 8 := by
  obtain ⟨_,_,_,_,_,he⟩ := h
  simpa only [len_scale,List.length_ofFn] using he.len

variable [CharZero K]

lemma normalized_oct (ha : An r) (hk : Kills r r) (hl : 5 ≤ r.length) (hh : r.length ≤ 12)
    (hu : Represents r 1) : ∃ x y z, Eqv r (List.ofFn (octWeights x y z)) := by
  obtain ⟨t,ht⟩ := hu.extract ha.reg one_ne_zero
  have h0 : Contains r [1] := ⟨t,ht⟩
  have hu0 := head_rep (1 : K) []
  obtain ⟨x,hx,h1⟩ := grow ha hk pf_one hu0 h0 (by simp; omega)
  have hp1 := pf_one.twice hx
  have hu1 := twice_unit hu0 x
  obtain ⟨y,hy,h2⟩ := grow ha hk hp1 hu1 h1 (by simp; omega)
  have hp2 := hp1.twice hy
  have hu2 := twice_unit hu1 y
  obtain ⟨z,hz,h3⟩ := grow ha hk hp2 hu2 h2 (by simp; omega)
  have hle := h3.size
  have he : r.length ≤ 8 := by
    by_contra! hn
    obtain ⟨v,_,h4⟩ := grow ha hk (hp2.twice hz) (twice_unit hu2 z) h3 (by simpa using hn)
    have := h4.size
    simp only [len_twice,List.length_cons,List.length_nil] at this
    omega
  refine ⟨x,y,z,?_⟩
  rw [← three_doubles]
  exact h3.complete (le_antisymm (by simpa using he) hle)

theorem classify (ha : An r) (hk : Kills r r) (hl : 5 ≤ r.length) (hh : r.length ≤ 12) :
    Oct r := by
  cases r with
  | nil => simp at hl
  | cons c r =>
    have hn := inv_ne_zero ha.reg.head
    have hu : Represents (scale c⁻¹ (c::r)) 1 :=
      rep_scale.mpr ⟨c,head_rep _ _,inv_mul_cancel₀ ha.reg.head⟩
    obtain ⟨x,y,z,he⟩ := normalized_oct (ha.scale hn) ((hk.scale_left hn).scale_right _)
      (by rwa [len_scale]) (by rwa [len_scale]) hu
    exact ⟨c⁻¹,x,y,z,hn,he⟩

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {p r : List K}

lemma TestForm.nonempty (hr : TestForm r) : r ≠ [] := by
  rintro rfl
  exact hr.nonsplit hyper_empty

lemma TestForm.an_source (hr : TestForm r) (h : Kills p r) : An p := h.an hr.nonsplit

lemma TestForm.shrink [NeZero (2 : K)] (hr : TestForm r) (h : Kills p r) (hi : ¬ An r) :
    ∃ t, TestForm t ∧ Kills p t ∧ t.length + 2 = r.length := by
  obtain ⟨x,t,he⟩ := take_plane hr.reg hi
  have hx := he.other.head
  have hl : t.length + 2 = r.length := he.len.symm
  refine ⟨t,⟨he.other.tail.tail,?_,?_,fun ht => hr.nonsplit (he.hyper (ht.plane x))⟩,
    (h.post he).cancel hx,hl⟩
  · obtain ⟨k,hk⟩ := hr.even
    exact ⟨k-1,by omega⟩
  · have := hr.small
    omega

lemma can_open_of_impossible (h : ∀ r, TestForm r → Kills p r → False) : CanOpen p := by
  intro r hr
  by_contra! hn
  exact h r hr (fun L _ f hi => hn L _ f hi)

lemma large_impossible (m : ℕ) : ∀ (K : Type) [Field K] [CharZero K] (p r : List K),
    9 ≤ p.length → TestForm r → Kills p r → r.length = m → False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ _ p r hp hr hk hm
    have hs : Kills r r := by
      intro L _ f hi
      have _ := charZero_of_injective_ringHom f.injective
      by_contra hn
      obtain ⟨t,ht,hk',hl⟩ := (hr.map f hn).shrink (hk.map f) hi
      rw [List.length_map] at hl
      exact ih t.length (by omega) L (p.map f) t (by simpa using hp) ht hk' rfl
    have ha := hs.an hr.nonsplit
    have hl := hp.trans (hk.size (hr.an_source hk) ha hr.nonempty)
    have he := (classify ha hs (by omega) hr.small).len
    omega

theorem large_open [CharZero K] (hp : 9 ≤ p.length) : CanOpen p :=
  can_open_of_impossible fun r hr h => large_impossible _ K p r hp hr h rfl

theorem open_ten : OpenTen := by
  intro K _ _ p _ hp
  exact large_open (by omega)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module Cardinal IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n m : ℕ}

lemma cone_tail {p : Fin (n+1) → K} {w : Fin (n+1) → L}
    (hp : p 0 ≠ 0) (hw : B (algebraMap K L ∘ p) w w = 0) (hd : #(Fin n) ≤ dim K w) :
    AlgebraicIndependent K (w ∘ Fin.succ) := by
  let T := coords K (w ∘ Fin.succ)
  let y := fun _ : Unit => w 0
  have hn : (algebraMap K L ∘ p) 0 ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hp
  have hs : w 0^2 ∈ T := by
    rw [Five.self,Fin.sum_univ_succ] at hw
    have he := eq_neg_of_add_eq_zero_left hw
    rw [← mul_div_cancel_left₀ (w 0^2) hn,he]
    exact T.div_mem (T.neg_mem (T.sum_mem fun i _ => T.mul_mem (T.algebraMap_mem _)
      (by rw [sq]; exact T.mul_mem (coord K (w ∘ Fin.succ) i).property (coord K (w ∘ Fin.succ) i).property)))
      (T.algebraMap_mem _)
  have _ : FiniteDimensional T (coords T y) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    exact (IsAlgebraic.of_pow (n := 2) (by decide) (show IsAlgebraic T (w 0^2) from
      isAlgebraic_algebraMap (R := ↥T) (A := L) (⟨_,hs⟩ : T))).isIntegral
  have ht : dim K w ≤ Algebra.trdeg K T + dim T y := by
    apply dim_via
    intro i
    cases i using Fin.cases
    · exact (coord T y ()).property
    · next i => exact (coords T y).algebraMap_mem (coord K (w ∘ Fin.succ) i)
  rw [show dim T y = 0 from trdeg_eq_zero,add_zero] at ht
  exact independent_of_trdeg _ (hd.trans ht)

lemma gram_dim {p : Fin m → K} {r : Fin n → K} {u : Fin n → Fin m → K}
    (hr : ∀ i, r i ≠ 0) (hu : Gram p r u) (x : Fin n → L) :
    dim K x ≤ dim K (comb (extend (algebraMap K L) u) x) := by
  let f := algebraMap K L
  let w := comb (extend f u) x
  let T := coords K w
  apply dim_le (T := T)
  intro j
  rw [← mul_div_cancel_right₀ (x j) (map_ne_diag f hr j),← row (hu.map f) x j]
  exact T.div_mem (T.sum_mem fun i _ => T.mul_mem
    (T.mul_mem (T.algebraMap_mem _) (T.algebraMap_mem _)) (coord K w i).property)
    (T.algebraMap_mem _)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module Cardinal IntermediateField MvPolynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

lemma plane_parameters [CharZero K] {t : Fin (n+1) → L} (ht : AlgebraicIndependent K t)
    (x : L) (hx : x ≠ 0) (r : Fin n → L) :
    ∃ w : Fin (n+2) → L, B (hyp x r) w w = 0 ∧ #(Fin (n+1)) ≤ dim K w := by
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  have h0 : t 0 ≠ 0 := fun h => ht.transcendental 0 (by rw [h]; exact isAlgebraic_zero)
  let v := t ∘ Fin.succ
  let b := B r v v / (x*t 0)
  let w : Fin (n+2) → L := Fin.cons ((t 0 - b)/2) (Fin.cons ((t 0 + b)/2) v)
  have w0 : w 0 = (t 0 - b)/2 := rfl
  have w1 : w 1 = (t 0 + b)/2 := rfl
  have wi (i : Fin n) : w i.succ.succ = v i := by simp [w]
  refine ⟨w,?_,?_⟩
  · rw [B_hyp,w0,w1]
    simp only [wi]
    have hb : b * (x*t 0) = B r v v := div_mul_cancel₀ _ (mul_ne_zero hx h0)
    linear_combination -hb
  · rw [← independent_dim ht]
    apply dim_compose
    intro i
    cases i using Fin.cases
    · rw [show t 0 = w 0 + w 1 by rw [w0,w1]; ring]
      exact add_mem (coord K w 0).property (coord K w 1).property
    · next i =>
      rw [show t i.succ = w i.succ.succ from (wi i).symm]
      exact (coord K w i.succ.succ).property

lemma free_indets (K : Type) [Field K] (n : ℕ) :
    let R := MvPolynomial (Fin n) K
    let F := FractionRing R
    AlgebraicIndependent K (fun i : Fin n => algebraMap R F (X i)) := by
  intro R F
  exact (MvPolynomial.algebraicIndependent_X (Fin n) K).map'
    (f := IsScalarTower.toAlgHom K R F) (IsFractionRing.injective R F)

lemma cone_param [CharZero K] {p : Fin (n+2) → K} (hp : ∀ i, p i ≠ 0) (hi : ¬ NoZero p) :
    let L := FractionRing (MvPolynomial (Fin (n+1)) K)
    ∃ w : Fin (n+2) → L, B (algebraMap K L ∘ p) w w = 0 ∧
      AlgebraicIndependent K (w ∘ Fin.succ) := by
  intro L
  let f := algebraMap K L
  obtain ⟨x,r,he⟩ := split_hyp (n := n) p hp hi
  have hx := (map_ne_zero_iff _ f.injective).mpr (frame_hyp_ne he).1
  obtain ⟨u,hu,hd⟩ := plane_parameters (free_indets K (n+1)) (f x) hx (f ∘ r)
  obtain ⟨hr,v,hv⟩ := he
  have hg : Gram p (hyp x r) v := hv
  have hw : B (f ∘ p) (comb (extend f v) u) (comb (extend f v) u) = 0 := by
    rw [comb_pair (hg.map f),hyp_map]
    exact hu
  exact ⟨_,hw,cone_tail (hp 0) hw (hd.trans (gram_dim hr hg u))⟩

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module Cardinal IntermediateField MvPolynomial

variable {K M : Type} [Field K] [Field M] {n : ℕ}

noncomputable abbrev Fr (K : Type) [Field K] (n : ℕ) := FractionRing (MvPolynomial (Fin n) K)

noncomputable def indet (K : Type) [Field K] (n : ℕ) (i : Fin n) : Fr K n :=
  algebraMap (MvPolynomial (Fin n) K) (Fr K n) (X i)

noncomputable def rad (p : Fin (n+1) → K) : Fr K n :=
  -(∑ i : Fin n, algebraMap K (Fr K n) (p i.succ) * indet K n i ^ 2) /
    algebraMap K (Fr K n) (p 0)

abbrev Cone (p : Fin (n+1) → K) := QuadraticAlgebra (Fr K n) (rad p) 0

lemma cone_root {p : Fin (n+1) → K} (hp : p 0 ≠ 0) (f : Fr K n →+* M)
    (x : M) (hx : x^2 = f (rad p)) :
    B (f ∘ algebraMap K (Fr K n) ∘ p) (Fin.cons x (f ∘ indet K n)) (Fin.cons x (f ∘ indet K n)) = 0 := by
  rw [Five.self,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply,hx,rad,map_div₀,map_neg,
    map_sum,map_mul,map_pow]
  rw [mul_div_cancel₀ _ ((map_ne_zero_iff _ f.injective).mpr
    ((map_ne_zero_iff _ (algebraMap K (Fr K n)).injective).mpr hp)),neg_add_cancel]

lemma cone_variables (f : Fr K (n+1) →+* M) (x : M) :
    (Fin.cons x (f ∘ indet K (n+1)) : Fin (n+2) → M) ≠ 0 := by
  intro h
  have he : f (indet K (n+1) 0) = 0 := congrFun h (Fin.succ 0)
  have ht := (free_indets K (n+1)).transcendental 0
  change Transcendental K (indet K (n+1) 0) at ht
  exact ht (by rw [(map_eq_zero_iff _ f.injective).mp he]; exact isAlgebraic_zero)

lemma cone_ns [Infinite K] {p : Fin (n+2) → K} (hp : NoZero p) :
    Fact (∀ r, r^2 ≠ rad p + 0*r) := by
  constructor
  intro r hr
  rw [zero_mul,add_zero] at hr
  let f := RingHom.id (Fr K (n+1))
  have hh := cone_root (Spin.coeff_ne hp 0) f r hr
  exact cone_variables f r (anisotropic_pure (m := n+1) p hp _ ((Five.self _ _).symm.trans hh))

lemma cone_iso {p : Fin (n+2) → K} (hp : p 0 ≠ 0) [Fact (∀ r, r^2 ≠ rad p + 0*r)] :
    ¬ NoZero (algebraMap K (Cone p) ∘ p) := by
  let f := algebraMap (Fr K (n+1)) (Cone p)
  have ht : (QuadraticAlgebra.omega : Cone p)^2 = f (rad p) := by
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have hh := cone_root hp f _ ht
  intro h
  rw [IsScalarTower.algebraMap_eq K (Fr K (n+1)) (Cone p)] at h
  exact cone_variables f _ (h _ ((Five.self _ _).symm.trans hh))

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module Cardinal IntermediateField MvPolynomial

variable {K L M : Type} [Field K] [Field L] [Field M] {n : ℕ}

lemma cone_eval [Algebra K M] {p : Fin (n+1) → K} (hp : p 0 ≠ 0) (w : Fin (n+1) → M)
    (hw : B (algebraMap K M ∘ p) w w = 0) (hi : AlgebraicIndependent K (w ∘ Fin.succ)) :
    ∃ f : Cone p →+* M, ∀ x : K, f (algebraMap K (Cone p) x) = algebraMap K M x := by
  let R := MvPolynomial (Fin n) K
  let e : R →ₐ[K] M := MvPolynomial.aeval (w ∘ Fin.succ)
  have he : Function.Injective e := hi
  let j : Fr K n →ₐ[K] M := IsFractionRing.liftAlgHom he
  have hX (i : Fin n) : j (indet K n i) = w i.succ := by
    rw [show j = IsFractionRing.liftAlgHom he from rfl,indet,
      IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X _ _
  have ha := (map_ne_zero_iff _ (algebraMap K M).injective).mpr hp
  have hd : w 0 * w 0 = j (rad p) := by
    rw [Five.self,Fin.sum_univ_succ] at hw
    simp only [rad,map_div₀,map_neg,map_mul,map_pow,map_sum,j.commutes,hX]
    apply (eq_div_iff ha).mpr
    rw [mul_comm _ (algebraMap K M _),← sq]
    exact eq_neg_of_add_eq_zero_left hw
  let _ : Algebra (Fr K n) M := j.toRingHom.toAlgebra
  have root : w 0 * w 0 = rad p • (1 : M) + (0 : Fr K n) • w 0 := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one]
    exact hd
  let g : Cone p →ₐ[Fr K n] M := QuadraticAlgebra.lift ⟨w 0,root⟩
  refine ⟨g.toRingHom,fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply K (Fr K n) (Cone p)]
  exact (g.commutes (algebraMap K (Fr K n) x)).trans (j.commutes x)

structure Universal (p : List K) (f : K →+* L) : Prop where
  iso : ¬ An (p.map f)
  lift : ∀ (M : Type) [Field M] (g : K →+* M), ¬ An (p.map g) →
    ∃ (n : ℕ) (j : L →+* Fr M n), ∀ x, j (f x) = algebraMap M (Fr M n) (g x)

lemma universal_cone [CharZero K] {p : Fin (n+2) → K} (ha : NoZero p) :
    ∃ (L : Type) (_ : Field L) (f : K →+* L), Universal (List.ofFn p) f := by
  have _ := cone_ns ha
  have hp := Spin.coeff_ne ha
  refine ⟨Cone p,_,algebraMap K (Cone p),?_,?_⟩
  · rw [List.map_ofFn,an_fn]
    exact cone_iso (hp 0)
  intro M _ g hi
  rw [List.map_ofFn,an_fn] at hi
  let _ := g.toAlgebra
  have _ := charZero_of_injective_ringHom g.injective
  obtain ⟨w,hw,ht⟩ := cone_param (map_ne_diag g hp) hi
  let F := Fr M (n+1)
  have he (x : K) : algebraMap K F x = algebraMap M F (g x) := IsScalarTower.algebraMap_apply K M F x
  have hw' : B (algebraMap K F ∘ p) w w = 0 := by
    simp only [B,Function.comp_apply,he]
    exact hw
  obtain ⟨j,hj⟩ := cone_eval (hp 0) w hw' (ht.restrictScalars (algebraMap K M).injective)
  exact ⟨n+1,j,fun x => (hj x).trans (he x)⟩

theorem universal [CharZero K] (p : List K) (hl : 2 ≤ p.length) :
    ∃ (L : Type) (_ : Field L) (f : K →+* L), Universal p f := by
  by_cases hi : An p
  · match p with
    | [] => simp at hl
    | [_] => simp at hl
    | x::y::p =>
      obtain ⟨L,_,f,hf⟩ := universal_cone (n := p.length)
        (show NoZero (x::y::p).get from hi)
      exact ⟨L,_,f,by simpa only [List.ofFn_get] using hf⟩
  · exact ⟨K,_,RingHom.id K,by simpa using hi,fun M _ g _ =>
      ⟨0,(algebraMap M (Fr M 0)).comp g,fun _ => rfl⟩⟩

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module
open scoped TensorProduct

variable {K L M F : Type} [Field K] [Field L] [Field M] [Field F] {a b p r : List K}
  {n k : ℕ} {f : K →+* L} {g : K →+* M}

lemma map_square (a : List K) {u : L →+* F} {v : M →+* F} (h : ∀ x, u (f x) = v (g x)) :
    (a.map f).map u = (a.map g).map v := by
  rw [List.map_map,List.map_map,show (u ∘ f : K → F) = v ∘ g from funext h]

lemma wide_descend [CharZero K] (ha : Reg a) (h : Wide (a.map (algebraMap K (Fr K n))) k) :
    Wide a k := by
  cases k with
  | zero => exact IsotropicSpace.zero _
  | succ k =>
    by_contra hn
    rw [← List.ofFn_get a,List.map_ofFn,wide_fn] at h
    exact bound_iff.mp (rational_witt n (reg_get.mp ha) (bound_iff.mpr hn)) h

lemma hyper_descend [CharZero K] (ha : Reg a) (h : Hyper (a.map (algebraMap K (Fr K n)))) :
    Hyper a := by
  obtain ⟨k,hk,hi⟩ := h
  rw [List.length_map] at hk
  exact ⟨k,hk,wide_descend (n := n) ha hi⟩

lemma Universal.keeps [CharZero K] (h : Universal p f) (hr : TestForm r)
    (hi : ¬ An (p.map g)) (hh : ¬ Hyper (r.map g)) : TestForm (r.map f) := by
  have _ := charZero_of_injective_ringHom g.injective
  obtain ⟨n,j,hj⟩ := h.lift M g hi
  apply hr.map f
  intro ht
  have he := ht.map j
  rw [map_square r hj] at he
  exact hh (hyper_descend (hr.reg.map g) he)

lemma rational_domain (K D : Type) [Field K] [Ring D] [Nontrivial D] [Algebra K D]
    [FiniteDimensional K D] [NoZeroDivisors D] (n : ℕ) :
    NoZeroDivisors (Fr K n ⊗[K] D) := by
  obtain ⟨T,_,_,t,_,ht,dom,_,_⟩ :=
    KaplanskyTrans.independent_pencil_induction (@KaplanskyTrans.frame_step) n K D 0 0
  let j : Fr K n →ₐ[K] T := IsFractionRing.liftAlgHom
    (g := MvPolynomial.aeval t) (algebraicIndependent_iff_injective_aeval.mp ht)
  let φ := Algebra.TensorProduct.map j (AlgHom.id K D)
  have hi : Function.Injective φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := D) j.toLinearMap j.injective
  exact hi.noZeroDivisors φ (map_zero _) (map_mul _)

lemma full_extend {s : Fin n → K} (hs : Spin.Full s) (k : ℕ) :
    Spin.Full (algebraMap K (Fr K k) ∘ s) := by
  obtain ⟨D,_,_,_,_,_,hd,g,hg⟩ := hs
  let E := Fr K k
  have _ : Nontrivial (E ⊗[K] D) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K E D
      (algebraMap K E).injective
  exact ⟨E ⊗[K] D,inferInstance,inferInstance,inferInstance,inferInstance,rational_domain K D k,
    by rw [Module.finrank_baseChange]; exact hd,_,hg.tensor E⟩

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] {p r a : List K} {x z : K} {k n : ℕ}

def planes (K : Type) [Field K] : ℕ → List K
  | 0 => []
  | k+1 => 1 :: -1 :: planes K k

@[simp] lemma len_planes (K : Type) [Field K] (k : ℕ) : (planes K k).length = 2*k := by
  induction k <;> simp_all [planes]
  omega

lemma planes_map (f : K →+* L) (k : ℕ) : (planes K k).map f = planes L k := by
  induction k <;> simp_all [planes]

lemma plane_eqv [CharZero K] (hx : x ≠ 0) : Eqv [x,-x] [1,-1] := by
  apply pair_change hx (neg_ne_zero.mpr hx) one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    ((x+1)/(2*x)) ((x-1)/(2*x)) ((x-1)/(2*x)) ((x+1)/(2*x))
  · field_simp
    ring
  · field_simp
    ring
  · ring

lemma plane_standard [CharZero K] (h : Eqv a (x :: -x :: r)) : Eqv a (1 :: -1 :: r) :=
  h.trans ((plane_eqv h.other.head).right h.other.tail.tail)

lemma split_standard [CharZero K] (hp : Reg p) (hi : ¬ An p) :
    ∃ r, Eqv p (1 :: -1 :: r) := by
  obtain ⟨x,r,h⟩ := take_plane hp hi
  exact ⟨r,plane_standard h⟩

lemma planes_wide (a : List K) (k : ℕ) : Wide (planes K k ++ a) k := by
  induction k with
  | zero => exact IsotropicSpace.zero _
  | succ k ih => exact ih.plane 1

lemma Wide.remove_left (h : Wide (a ++ r) (n+a.length)) (ha : Reg a) (hr : Reg r) :
    Wide r n := by
  induction a with
  | nil => exact h
  | cons x a ih =>
    exact ih (Wide.tail h (reg_cons.mpr ⟨ha.head,reg_append.mpr ⟨ha.tail,hr⟩⟩)) ha.tail

lemma an_short (ha : An a) (hr : Reg r) (h : Hyper (a ++ r)) :
    a.length ≤ r.length := by
  obtain ⟨n,hn,hw⟩ := h
  rw [List.length_append] at hn
  by_contra! hh
  have h' := (commute ha.reg hr).symm.wide (show Wide (a ++ r) n from hw)
  exact ((h'.mono (show 1+r.length ≤ n by omega)).remove_left hr ha.reg).iso one_pos ha

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {a b r : List K} {x y z c : K} {s : Fin 5 → K}

lemma frame_prefix (hb : Reg b) (r : List K) : Frame (b ++ r).get b.get := by
  induction b with
  | nil =>
    exact ⟨reg_get.mp hb,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons x b ih =>
    rw [List.cons_append,get_head,get_head]
    exact (ih hb.tail).head hb.head

lemma Contains.frame (h : Contains a b) : Frame a.get b.get := by
  have hb := h.other
  obtain ⟨r,hr⟩ := h
  exact hr.frame.trans (frame_prefix hb r)

lemma scaled_fn {n : ℕ} (x : K) (v : Fin n → K) :
    scale x (List.ofFn v) = List.ofFn (x • v) := List.map_ofFn

lemma oct_pf (hr : Reg (List.ofFn (octWeights x y z))) : Pf (List.ofFn (octWeights x y z)) := by
  have h := reg_fn.mp hr
  have hx : x ≠ 0 := h 1
  have hy : y ≠ 0 := h 2
  have hz : z ≠ 0 := h 4
  rw [← three_doubles]
  exact ((pf_one.twice hx).twice hy).twice hz

variable [CharZero K]

lemma full_no_det (hs : Spin.Full s) (hn : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (v : Fin 5 → K) : B (c • s) v v ≠ ∏ i, (c • s) i := by
  intro h
  obtain ⟨D,_,_,_,_,_,hd,g,hg⟩ := hs
  obtain ⟨u,hu⟩ := hg.five_det hd hn
  have hu' : u ≠ 0 := fun he => (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)
    (by rw [← hu,he]; simp)
  simp only [B_scale,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at h
  apply hg.no_square hn (by decide) v (c^2*u) (mul_ne_zero (pow_ne_zero 2 hc) hu')
  apply mul_left_cancel₀ hc
  rw [h,mul_pow,hu]
  ring

lemma full_no_oct (hs : Spin.Full s) (hn : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (h : Contains (List.ofFn (octWeights x y z)) (scale c (List.ofFn s))) : False := by
  rw [scaled_fn] at h
  by_cases ha : NoZero (octWeights x y z)
  · obtain ⟨v,hv⟩ := neighbor_det x y z ha _ (frame_fn.mp h.frame)
    exact full_no_det hs hn hc v hv
  have hh := (oct_pf h.reg).kills K (RingHom.id K) (by rw [List.map_ofFn,an_fn]; exact ha)
  rw [List.map_ofFn] at hh
  change Hyper (List.ofFn (octWeights x y z)) at hh
  obtain ⟨r,hr⟩ := h
  have hb : An (List.ofFn (c • s)) := by
    rw [← scaled_fn]
    exact (an_fn.mpr (hs.aniso hn)).scale hc
  have he := an_short hb (reg_append.mp hr.other).2 (hr.symm.hyper hh)
  have hl := hr.len
  simp only [List.length_append,List.length_ofFn] at he hl
  omega

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L M : Type} [Field K] [Field L] [Field M] {a p r : List K} {k : ℕ}
  {s : Fin 5 → K} {z : K}

structure TailFive (p : List K) (k : ℕ) (s : Fin 5 → K) (z : K) : Prop where
  unit : z ≠ 0
  diag : ∀ i, s i ≠ 0
  full : Spin.Full s
  iso : Eqv p (planes K k ++ scale z (List.ofFn s))

def Reach (p : List K) (k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (f : K →+* L) (s : Fin 5 → L) (z : L), TailFive (p.map f) k s z

lemma TailFive.map (h : TailFive p k s z) (f : K →+* L) (hf : Spin.Full (f ∘ s)) :
    TailFive (p.map f) k (f ∘ s) (f z) := by
  refine ⟨(map_ne_zero_iff _ f.injective).mpr h.unit,map_ne_diag _ h.diag,hf,?_⟩
  have he := h.iso.map f
  rwa [List.map_append,planes_map,scale_map,List.map_ofFn] at he

lemma TailFive.len (h : TailFive p k s z) : p.length = 2*k + 5 := by
  simpa only [List.length_append,len_planes,len_scale,List.length_ofFn] using h.iso.len

lemma TailFive.opened (h : TailFive p (k+1) s z) : ¬ An p :=
  (h.iso.wide (planes_wide _ _)).iso (by omega)

lemma TailFive.pull (h : TailFive p k s z) (he : Eqv a p) : TailFive a k s z :=
  ⟨h.unit,h.diag,h.full,he.trans h.iso⟩

lemma TailFive.cancel [CharZero K] (h : TailFive (1 :: -1 :: p) (k+1) s z) :
    TailFive p k s z := ⟨h.unit,h.diag,h.full,h.iso.cancel.cancel⟩

lemma Reach.len (h : Reach p k) : p.length = 2*k + 5 := by
  obtain ⟨_,_,_,_,_,hh⟩ := h
  simpa only [List.length_map] using hh.len

lemma Reach.pull (h : Reach p k) (he : Eqv a p) : Reach a k := by
  obtain ⟨L,_,f,s,z,hh⟩ := h
  exact ⟨L,_,f,s,z,hh.pull (he.map f)⟩

lemma Reach.cancel [CharZero K] (h : Reach (1 :: -1 :: p) (k+1)) : Reach p k := by
  obtain ⟨L,_,f,s,z,hh⟩ := h
  have _ := charZero_of_injective_ringHom f.injective
  rw [List.map_cons,List.map_cons,map_neg,map_one] at hh
  exact ⟨L,_,f,s,z,hh.cancel⟩

lemma Reach.no_oct [CharZero K] (h : Reach p k) (hp : An p) (hr : An r)
    (hk : Kills p r) (ho : Oct r) : False := by
  obtain ⟨d,x,y,w,hd,he⟩ := ho
  have ha := he.an (hr.scale hd)
  have hj := (hk.scale_right d).post he
  have hl := h.len
  cases p with
  | nil => simp at hl
  | cons u p =>
    have hu := hp.reg.head
    have h1 : Represents (List.ofFn (octWeights x y w)) 1 := by
      rw [← three_doubles]
      exact twice_unit (twice_unit (twice_unit (head_rep _ _) _) _) _
    have h2 := hj.include_scaled hp ha (head_rep _ _) hu
      (show Represents (List.ofFn (octWeights x y w)) (u⁻¹*u) by rw [inv_mul_cancel₀ hu]; exact h1)
      (inv_ne_zero hu)
    obtain ⟨L,_,f,v,c,hv⟩ := h
    have _ := charZero_of_injective_ringHom f.injective
    have h3 := h2.map f
    rw [List.map_ofFn,← octWeights_map,scale_map] at h3
    have hn := (map_ne_zero_iff _ f.injective).mpr (inv_ne_zero hu)
    have h4 := h3.trans ((Contains.right hv.iso).scale hn)
    rw [scale_scale] at h4
    exact full_no_oct hv.full hv.diag (mul_ne_zero hn hv.unit) h4

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L M : Type} [Field K] [Field L] [Field M] {p r : List K} {k : ℕ}
  {s : Fin 5 → K} {f : K →+* L} {g : K →+* M}

lemma large_list [CharZero K] (hs : Spin.Full s) (r : List K)
    (he : Even r.length) (hl : 8 ≤ r.length) :
    ∃ (L : Type) (_ : Field L) (f : K →+* L), ¬ An (r.map f) ∧ Spin.Full (f ∘ s) := by
  match r with
  | [] => simp at hl
  | [_] => simp at hl
  | x::y::r =>
    simp only [List.length_cons] at he hl
    obtain ⟨n,hn⟩ := he
    obtain ⟨L,_,f,hi,hf⟩ := hs.split_large (m := r.length) (by omega) (by omega) (x::y::r).get
    refine ⟨L,_,f,?_,hf⟩
    rw [← List.ofFn_get (x::y::r),List.map_ofFn,an_fn]
    exact hi

lemma Universal.witness (h : Universal r f) (hi : ¬ An (r.map g)) {v : Fin 5 → M} {z : M}
    (hw : TailFive (p.map g) k v z) : Reach (p.map f) k := by
  obtain ⟨n,j,hj⟩ := h.lift M g hi
  let u := algebraMap M (Fr M n)
  refine ⟨Fr M n,_,j,u ∘ v,u z,?_⟩
  rw [map_square p hj]
  exact hw.map u (full_extend hw.full n)

lemma Universal.opened (h : Universal p f) (hw : Reach p (k+1)) : Reach (p.map f) (k+1) := by
  obtain ⟨M,_,g,v,z,hv⟩ := hw
  exact h.witness hv.opened hv

lemma Universal.large [CharZero K] (h : Universal r f) (he : Even r.length) (hl : 8 ≤ r.length)
    (hw : Reach p k) : Reach (p.map f) k := by
  obtain ⟨M,_,g,v,z,hv⟩ := hw
  have _ := charZero_of_injective_ringHom g.injective
  obtain ⟨N,_,u,hi,hf⟩ := large_list hv.full (r.map g)
    (by rwa [List.length_map]) (by rwa [List.length_map])
  have hh := hv.map u hf
  rw [← map_comp] at hi hh
  exact h.witness hi hh

lemma TestForm.size [CharZero K] {r : List K} (hr : TestForm r) (h : Kills p r) :
    p.length ≤ r.length := by
  by_cases ha : An r
  · exact h.size (hr.an_source h) ha hr.nonempty
  obtain ⟨t,ht,hk,hl⟩ := hr.shrink h ha
  exact (ht.size hk).trans (by omega)
termination_by r.length
decreasing_by omega

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K : Type} [Field K] {p r : List K} {k : ℕ}

lemma Reach.reg (h : Reach p k) : Reg p := by
  obtain ⟨L,_,f,_,_,hs⟩ := h
  intro x hx
  exact (map_ne_zero_iff _ f.injective).mp (hs.iso.reg (f x) (List.mem_map_of_mem hx))

lemma reach_impossible (m : ℕ) : ∀ (K : Type) [Field K] [CharZero K] (p r : List K),
    Reach p k → TestForm r → Kills p r → r.length = m → False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ _ p r hp hr hk hm
    have hl := hp.len
    have hs : Kills r r := by
      intro L _ f hi
      have _ := charZero_of_injective_ringHom f.injective
      by_contra hn
      have hh : 8 ≤ r.length := by
        obtain ⟨t,ht,he,hd⟩ := (hr.map f hn).shrink (hk.map f) hi
        have hu := ht.size he
        obtain ⟨i,hj⟩ := hr.even
        rw [List.length_map] at hd hu
        omega
      obtain ⟨H,_,j,hj⟩ := universal r (by omega)
      have _ := charZero_of_injective_ringHom j.injective
      have hH := hj.keeps hr hi hn
      obtain ⟨t,ht,he,hd⟩ := hH.shrink (hk.map j) hj.iso
      rw [List.length_map] at hd
      exact ih t.length (by omega) H _ t (hj.large hr.even hh hp) ht he rfl
    have ha := hs.an hr.nonsplit
    have hb := hr.size hk
    exact hp.no_oct (hr.an_source hk) ha hk (classify ha hs (by omega) hr.small)

variable [CharZero K]

theorem Reach.open_form (h : Reach p k) : CanOpen p :=
  can_open_of_impossible fun r hr hk => reach_impossible _ K p r h hr hk rfl

lemma Reach.one (h : Reach p (k+1)) (hr : TestForm r) :
    ∃ (L : Type) (_ : Field L) (f : K →+* L) (s : List L),
      Eqv (p.map f) (1 :: -1 :: s) ∧ Reach s k ∧ TestForm (r.map f) := by
  obtain ⟨M,_,g,hi,hn⟩ := h.open_form r hr
  obtain ⟨L,_,f,hf⟩ := universal p (by rw [h.len]; omega)
  have _ := charZero_of_injective_ringHom f.injective
  obtain ⟨s,hs⟩ := split_standard (h.reg.map f) hf.iso
  exact ⟨L,_,f,s,hs,((hf.opened h).pull hs.symm).cancel,hf.keeps hr hi hn⟩

omit [CharZero K] in
lemma iso_wide (h : ¬ An p) : Wide p 1 := by
  by_contra hh
  exact h (an_iff.mpr (bound_iff.mpr hh))

theorem Reach.split (k : ℕ) : ∀ (K : Type) [Field K] [CharZero K] (p : List K),
    Reach p k → CanSplit p (k+1) := by
  induction k with
  | zero =>
    intro K _ _ p h r hr
    obtain ⟨L,_,f,hi,hn⟩ := h.open_form r hr
    have _ := charZero_of_injective_ringHom f.injective
    exact ⟨L,_,f,iso_wide hi,hn⟩
  | succ k ih =>
    intro K _ _ p h r hr
    obtain ⟨L,_,f,s,hs,hf,ht⟩ := h.one hr
    have _ := charZero_of_injective_ringHom f.injective
    obtain ⟨M,_,g,hw,hn⟩ := ih L s hf _ ht
    refine ⟨M,_,g.comp f,?_,by rwa [map_comp]⟩
    rw [map_comp]
    apply (hs.map g).wide
    rw [List.map_cons,List.map_cons,map_neg]
    exact hw.plane (g 1)

end Nine.Forms

namespace Nine.Forms

open Five Geo Hyperplane Transfer Module

variable {K L : Type} [Field K] [Field L] [CharZero K] {a : Fin 9 → K}
  {s : Fin 5 → K} {p : List K}

def Witness (a : Fin 9 → K) : Prop :=
  ∃ (L : Type) (_ : Field L) (f : K →+* L) (s : Fin 5 → L),
    TwoPlanes (f ∘ a) s ∧ Spin.Full s ∧ ∀ i, s i ≠ 0

lemma witness_tail (ha : ∀ i, a i ≠ 0) (h : TwoPlanes a s) (hs : Spin.Full s)
    (hn : ∀ i, s i ≠ 0) : ∃ z, TailFive (List.ofFn a) 2 s z := by
  obtain ⟨x,y,c,hc,hh⟩ := h
  have he := eqv_fn ha hh
  rw [hyp,hyp,fn_head,fn_head,fn_head,fn_head,← scaled_fn] at he
  have h1 := plane_standard he
  have h2 := (plane_eqv h1.other.tail.tail.head).right h1.other.tail.tail.tail.tail
  exact ⟨c,hc,hn,hs,h1.trans ((h2.head h1.other.tail.head).head h1.other.head)⟩

lemma witness_reach (ha : ∀ i, a i ≠ 0) (hw : Witness a) : Reach (List.ofFn a) 2 := by
  obtain ⟨L,_,f,r,hf,hr,hn⟩ := hw
  have _ := charZero_of_injective_ringHom f.injective
  obtain ⟨z,hz⟩ := witness_tail (map_ne_diag f ha) hf hr hn
  exact ⟨L,_,f,r,z,by rwa [List.map_ofFn]⟩

lemma witness_high (ha : ∀ i, a i ≠ 0) (hi : HighIndex a) : Witness a := by
  obtain ⟨L,_,f,hf⟩ := hi.to_eight ha
  have _ := charZero_of_injective_ringHom f.injective
  obtain ⟨M,_,g,v,_,_,he,ht,hv,hn⟩ := Spin.full_seven (map_ne_diag f ha) hf
  have _ := charZero_of_injective_ringHom g.injective
  obtain ⟨F,_,u,w,hw,hu,hr⟩ := two_of_seven he ht hv hn
  exact ⟨F,_,(u.comp g).comp f,w,hw,hu,hr⟩

def AfterTwo : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
    (∀ j, a j ≠ 0) → HighIndex a → ∀ (L : Type) [Field L] [Algebra K L]
      [FiniteDimensional K L], finrank K L ≤ 2 → Witness (algebraMap K L ∘ a)

theorem after_two_suffices (h : AfterTwo) : ThreeAfterTwo := by
  intro K _ _ a ha hi L _ _ _ hl
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  exact Reach.split 2 L _ (witness_reach (map_ne_diag _ ha) (h K a ha hi L hl))

end Nine.Forms

namespace Nine.Forms

open Module Matrix

variable {K V D : Type} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
  [FiniteDimensional K V] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]

lemma two_columns (ρ : Matrix (Fin 2) (Fin 2) D →ₐ[K] Module.End K V) :
    2 * finrank K D ≤ finrank K V := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hi : ∃ i : Fin 2, ρ (single i i 1) v ≠ 0 := by
    by_contra! hn
    apply hv
    have hsum := congrArg (fun X : Matrix (Fin 2) (Fin 2) D => ρ X v) sum_single_one
    simpa only [map_sum,LinearMap.sum_apply,hn,Finset.sum_const_zero,map_one,Module.End.one_apply]
      using hsum.symm
  obtain ⟨i,hi⟩ := hi
  let A : D × D →ₗ[K] Matrix (Fin 2) (Fin 2) D :=
    (singleLinearMap K 0 i).comp (LinearMap.fst K D D) +
    (singleLinearMap K 1 i).comp (LinearMap.snd K D D)
  let ev := ((LinearMap.applyₗ (R := K) v).comp ρ.toLinearMap).comp A
  have he : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h (Y : Matrix (Fin 2) (Fin 2) D) : Y * A x ≠ single i i 1 := by
      intro hy
      apply hi
      rw [← hy,map_mul,Module.End.mul_apply]
      change ρ Y (ev x) = 0
      rw [hx,map_zero]
    have ha : A x = single 0 i x.1 + single 1 i x.2 := rfl
    apply Prod.ext
    · change x.1 = 0
      by_contra h0
      apply h (single i 0 x.1⁻¹)
      rw [ha,mul_add,single_mul_single_same,single_mul_single_of_ne _ _ _ _
        (by decide : (0 : Fin 2) ≠ 1),inv_mul_cancel₀ h0,add_zero]
    · change x.2 = 0
      by_contra h1
      apply h (single i 1 x.2⁻¹)
      rw [ha,mul_add,single_mul_single_of_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
        single_mul_single_same,inv_mul_cancel₀ h1,zero_add]
  simpa only [Module.finrank_prod,two_mul] using LinearMap.finrank_le_finrank_of_injective he

lemma high_dimension [CharZero K] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hi : HighIndex a) (ρ : EvenAlg a →ₐ[K] Module.End K V) : 128 ≤ finrank K V := by
  rcases hi with h | ⟨B,_,_,_,hb,⟨e⟩⟩
  · have _ := even_finite a
    have _ : IsDomain (EvenAlg a) := NoZeroDivisors.to_isDomain _
    let _ := divisionRingOfFiniteDimensional K (EvenAlg a)
    have hd := dim_le_of_rep ρ
    rw [(even_simple a ha).2] at hd
    omega
  · have hd := two_columns (ρ.comp e.symm.toAlgHom)
    rw [hb] at hd
    exact hd

end Nine.Forms

namespace Nine.Forms

open Module Matrix

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [CharZero K] {a : Fin 9 → K}

def IndexFour (a : Fin 9 → K) : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D) (_ : FiniteDimensional K D),
    finrank K D = 16 ∧ Nonempty (EvenAlg a ≃ₐ[K] Matrix (Fin 4) (Fin 4) D)

lemma restricted_bound (ha : ∀ i, a i ≠ 0) (hi : HighIndex a) (hl : finrank K L ≤ 2)
    {n : ℕ} [NeZero n] {D : Type} [DivisionRing D] [Algebra L D] [FiniteDimensional L D]
    (e : EvenAlg (algebraMap K L ∘ a) ≃ₐ[L] Matrix (Fin n) (Fin n) D) :
    128 ≤ 2 * (n * finrank L D) := by
  let _ : Algebra K D := Algebra.compHom D (algebraMap K L)
  let _ : IsScalarTower K L D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let V := Fin n → D
  let _ : Module.Finite K V := Module.Finite.trans L V
  let act : Matrix (Fin n) (Fin n) D →ₐ[L] Module.End L V :=
    (endVecAlgEquivMatrixEnd (Fin n) L L _).symm.toAlgHom.comp (Algebra.lmul L _).mapMatrix
  let ρ := restrictedEvenAction (F := L) a (act.comp e.toAlgHom)
  have hd := high_dimension ha hi ρ
  rw [← Module.finrank_mul_finrank K L V] at hd
  have hv : finrank L V = n * finrank L D := by simp [V,finrank_pi_fintype]
  rw [hv] at hd
  exact hd.trans (Nat.mul_le_mul_right _ hl)

lemma sizes {n d : ℕ} (hd : 256 = n*n*d) (hl : 128 ≤ 2*(n*d)) :
    n = 1 ∨ n = 2 ∧ d = 64 ∨ n = 4 ∧ d = 16 := by
  have h := Nat.mul_le_mul_left n hl
  rw [show n*(2*(n*d)) = 2*(n*n*d) by ring,← hd] at h
  have hn : n ≤ 4 := by omega
  interval_cases n <;> omega

theorem index_after (ha : ∀ i, a i ≠ 0) (hi : HighIndex a) (hl : finrank K L ≤ 2) :
    HighIndex (algebraMap K L ∘ a) ∨ IndexFour (algebraMap K L ∘ a) := by
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  let b := algebraMap K L ∘ a
  let A := EvenAlg b
  have _ := even_finite b
  obtain ⟨ha',hd⟩ := even_simple b (map_ne_diag _ ha)
  have _ : IsArtinianRing A := isArtinian_of_tower L inferInstance
  obtain ⟨n,hn,D,divD,algD,fdD,⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite L A
  have he := e.toLinearEquiv.finrank_eq
  change finrank L (EvenAlg b) = _ at he
  rw [hd,Module.finrank_matrix,Fintype.card_fin] at he
  have hb := restricted_bound ha hi hl e
  rcases sizes he hb with rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have _ : NoZeroDivisors (Matrix (Fin 1) (Fin 1) D) := by
      constructor
      intro x y hxy
      have h : x 0 0 * y 0 0 = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hxy 0) 0
      rcases mul_eq_zero.mp h with hx | hy
      · left; ext i j; fin_cases i; fin_cases j; exact hx
      · right; ext i j; fin_cases i; fin_cases j; exact hy
    exact .inl (.inl (e.injective.noZeroDivisors e (map_zero _) (map_mul _)))
  · exact .inl (.inr ⟨D,divD,algD,fdD,h,⟨e⟩⟩)
  · exact .inr ⟨D,divD,algD,fdD,h,⟨e⟩⟩

def FourWitness : Prop := ∀ (L : Type) [Field L] [CharZero L] (b : Fin 9 → L),
  (∀ i, b i ≠ 0) → IndexFour b → Witness b

theorem after_of_four (h : FourWitness) : AfterTwo := by
  intro K _ _ a ha hi L _ _ _ hl
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  rcases index_after ha hi hl with he | he
  · exact witness_high (map_ne_diag _ ha) he
  · exact h L _ (map_ne_diag _ ha) he

end Nine.Forms

namespace Nine.Forms

open Matrix Module

variable {D : Type} [DivisionRing D] {n m : ℕ}

lemma row_matrix (f : (Fin m → D) →ₗ[D] (Fin m → D)) :
    ∃ X : Matrix (Fin m) (Fin m) D, ∀ v, v ᵥ* X = f v := by
  refine ⟨Matrix.of (fun i => f (Pi.single i 1)),fun v => ?_⟩
  have he : (∑ i, v i • (Pi.single i 1 : Fin m → D)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [vecMul_eq_sum]
  calc
    _ = f (∑ i, v i • (Pi.single i 1 : Fin m → D)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul f (v i) (Pi.single i 1)).symm
    _ = _ := congrArg f he

lemma row_action (W : Submodule D (Fin n → D)) (hd : finrank D W = m) :
    ∃ e : (Fin m → D) →ₗ[D] (Fin n → D), Function.Injective e ∧
      ∀ X : Matrix (Fin n) (Fin n) D, (∀ v ∈ W, v ᵥ* X ∈ W) →
        ∃ Y : Matrix (Fin m) (Fin m) D, ∀ v, e (v ᵥ* Y) = e v ᵥ* X := by
  let E := (Module.finBasisOfFinrankEq D W hd).equivFun
  let e := W.subtype.comp E.symm.toLinearMap
  refine ⟨e,Subtype.val_injective.comp E.symm.injective,?_⟩
  intro X hX
  let A : W →ₗ[D] W := X.vecMulLinear.restrict hX
  let T := (E.toLinearMap.comp A).comp E.symm.toLinearMap
  obtain ⟨Y,hY⟩ := row_matrix T
  refine ⟨Y,fun v => ?_⟩
  rw [hY]
  change (E.symm (E (A (E.symm v)))).val = _
  rw [E.symm_apply_apply]
  rfl

lemma half_kernel (N U : Matrix (Fin (2*m)) (Fin (2*m)) D)
    (hn : N*N = 0) (hu : U*N + N*U = 1) : finrank D (LinearMap.ker N.vecMulLinear) = m := by
  have he : LinearMap.range N.vecMulLinear = LinearMap.ker N.vecMulLinear := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      rw [LinearMap.mem_ker]
      simp only [vecMulLinear_apply,vecMul_vecMul,hn,vecMul_zero]
    · intro v hv
      have hz : v ᵥ* N = 0 := LinearMap.mem_ker.mp hv
      refine ⟨v ᵥ* U,?_⟩
      have h := congrArg (fun X => v ᵥ* X) hu
      simp only [vecMul_add,← vecMul_vecMul,hz,zero_vecMul,add_zero,vecMul_one] at h
      exact h
  have hd := N.vecMulLinear.finrank_range_add_finrank_ker
  rw [he,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  omega

end Nine.Forms

namespace Nine.Forms

open Matrix Module Spin

variable {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {n m l : ℕ}

lemma restrict_relations {r : Fin n → K} {g : Fin n → Matrix (Fin l) (Fin l) D}
    (hg : Relations r g) (W : Submodule D (Fin l → D)) (hd : finrank D W = m)
    (hw : ∀ i, ∀ v ∈ W, v ᵥ* g i ∈ W) :
    ∃ h : Fin n → Matrix (Fin m) (Fin m) D, Relations r h := by
  obtain ⟨e,he,hu⟩ := row_action W hd
  choose h hh using fun i => hu (g i) (hw i)
  have hm (v : Fin m → D) (i j) :
      e (v ᵥ* (h i * h j)) = e v ᵥ* (g i * g j) := by
    rw [← vecMul_vecMul,hh,hh,vecMul_vecMul]
  refine ⟨h,fun i => ?_,fun i j hij => ?_⟩
  · apply vecMul_injective
    funext v
    apply he
    change e (v ᵥ* (h i * h i)) = e (v ᵥ* (algebraMap K _ (r i)))
    rw [hm,hg.1,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      vecMul_smul,vecMul_smul,vecMul_one,vecMul_one]
    exact ((e.restrictScalars K).map_smul (r i) v).symm
  · apply vecMul_injective
    funext v
    apply he
    change e (v ᵥ* (h i * h j)) = e (v ᵥ* -(h j * h i))
    rw [vecMul_neg,map_neg,hm,hm,hg.2 i j hij,vecMul_neg]

lemma compress [NeZero (2 : K)]
    {g : Fin (n+2) → Matrix (Fin (2*m)) (Fin (2*m)) D} {a : K} {r : Fin n → K}
    (h : Relations (hyp a r) g) (ha : a ≠ 0) :
    ∃ u : Fin n → Matrix (Fin m) (Fin m) D, Relations r u := by
  let i := (0 : Fin (n+2))
  let j := (0 : Fin (n+1)).succ
  let N := g i + g j
  let U := (2*a)⁻¹ • g i
  have hi : g i * g i = algebraMap K _ a := h.1 _
  have hj : g j * g j = algebraMap K _ (-a) := h.1 _
  have hij : g i * g j = -(g j * g i) := h.2 i j (Fin.succ_ne_zero _).symm
  have hs : N*N = 0 := by
    unfold N
    rw [add_mul,mul_add,mul_add,hi,hj,hij,map_neg]
    abel
  have hu : U*N + N*U = 1 := by
    unfold U
    rw [smul_mul_assoc,mul_smul_comm,← smul_add]
    have he : g i*N + N*g i = algebraMap K _ (2*a) := by
      unfold N
      rw [mul_add,add_mul,hij,hi,two_mul a,map_add]
      abel
    rw [he,Algebra.algebraMap_eq_smul_one,inv_smul_smul₀ (mul_ne_zero (two_ne_zero' K) ha)]
  have hg : Relations r (fun k : Fin n => g k.succ.succ) := h.tail.tail
  apply restrict_relations hg _ (half_kernel N U hs hu)
  intro k v hv
  have hki : k.succ.succ ≠ i := Fin.succ_ne_zero _
  have hkj : k.succ.succ ≠ j := (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
  have hk : g k.succ.succ * N = -(N * g k.succ.succ) := by
    unfold N
    rw [mul_add,add_mul,h.2 _ _ hki,h.2 _ _ hkj,neg_add]
  have hv' : v ᵥ* N = 0 := LinearMap.mem_ker.mp hv
  change (v ᵥ* g k.succ.succ) ∈ LinearMap.ker N.vecMulLinear
  rw [LinearMap.mem_ker,vecMulLinear_apply,vecMul_vecMul,hk,vecMul_neg,
    ← vecMul_vecMul,hv',zero_vecMul,neg_zero]

end Nine.Forms

namespace Nine.Forms

open Matrix Module Spin
open scoped TensorProduct

variable {K D : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] {n m : ℕ}

lemma split_preserving (hd : finrank K D = 16) (hn : (n+1)%2 = 0) (hl : 5 ≤ n)
    {a : Fin (n+2) → K} (ha : ∀ i, a i ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E),
      ¬ NoZero (algebraMap K E ∘ a) ∧ NoZeroDivisors (E ⊗[K] D) := by
  rcases split_or_frame (n := n) D a (ha 0) with h | ⟨g,hg⟩
  · exact h
  exfalso
  have hs : 16 < 2^(n+1) := by
    exact lt_of_lt_of_le (show 16 < 2^6 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  apply KaplanskyIndex.no_frame_below_pow (K := K) (A := D) (I := Fin (n+1))
    (by simpa using hn) (by simpa [hd] using hs) (coeffs a) (coeffs_ne a ha)
  exact ⟨g,fun i => (sq _).trans (hg.1 _),hg.2⟩

omit [CharZero K] in
lemma scale_hyp (x y : K) (r : Fin n → K) : x • hyp y r = hyp (x*y) (x • r) := by
  funext i
  cases i using Fin.cases
  · simp [hyp]
  · next j => cases j using Fin.cases <;> simp [hyp]

set_option maxHeartbeats 900000 in
lemma matrix_step [NeZero m] (hd : finrank K D = 16) (hn : (n+1)%2 = 0) (hl : 5 ≤ n)
    {a : Fin (n+2) → K} (ha : ∀ i, a i ≠ 0) {c : K}
    {g : Fin (n+2) → Matrix (Fin m) (Fin m) D} (hg : Relations (c • a) g) :
    ∃ (E : Type) (_ : Field E) (f : K →+* E)
      (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : FiniteDimensional E B),
      finrank E B = 16 ∧ ∃ (x : E) (r : Fin n → E), Frame (f ∘ a) (hyp x r) ∧
        ∃ u : Fin (n+2) → Matrix (Fin m) (Fin m) B, Relations (hyp (f c*x) (f c • r)) u := by
  obtain ⟨E,_,_,hz,hdom⟩ := split_preserving hd hn hl ha
  let f := algebraMap K E
  let B := E ⊗[K] D
  have _ := charZero_of_injective_ringHom f.injective
  let _ : Nontrivial B :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K E D f.injective
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional E B
  let φ : (E ⊗[K] Matrix (Fin m) (Fin m) D) →ₐ[E] Matrix (Fin m) (Fin m) B :=
    Algebra.TensorProduct.lift (Algebra.ofId E _)
      (Algebra.TensorProduct.includeRight : D →ₐ[K] E ⊗[K] D).mapMatrix
      (fun r _ => Algebra.commutes r _)
  have hG := (hg.tensor E).morphism φ
  rw [map_scale_diag] at hG
  obtain ⟨x,r,hu⟩ := split_hyp (n := n) _ (map_ne_diag f ha) hz
  obtain ⟨u,hU⟩ := hG.rebase hu
  rw [scale_hyp] at hU
  have hB : finrank E B = 16 := by rw [Module.finrank_baseChange]; exact hd
  exact ⟨E,_,f,B,inferInstance,inferInstance,inferInstance,hB,x,r,hu,u,hU⟩

end Nine.Forms

namespace Nine.Forms

open Matrix Module Spin

set_option maxHeartbeats 1200000 in
theorem four_witness : FourWitness := by
  intro K _ _ a ha hi
  obtain ⟨D,_,_,_,hd,⟨e⟩⟩ := hi
  let c := ∏ i, a i
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  obtain ⟨g,hg⟩ := matrix_generators ha e
  obtain ⟨L,_,f,B,_,_,_,hb,x,r,hr,u,hu⟩ :=
    matrix_step (n := 7) hd (by decide) (by decide) ha hg
  have _ := charZero_of_injective_ringHom f.injective
  have hc' := (map_ne_zero_iff _ f.injective).mpr hc
  obtain ⟨hx,hr'⟩ := frame_hyp_ne hr
  obtain ⟨v,hv⟩ := compress (m := 2) hu (mul_ne_zero hc' hx)
  obtain ⟨M,_,j,A,_,_,_,hd',y,s,hs,w,hw⟩ :=
    matrix_step (n := 5) hb (by decide) (by decide) hr' hv
  have _ := charZero_of_injective_ringHom j.injective
  let d := j (f c)
  have hne : d ≠ 0 := (map_ne_zero_iff _ j.injective).mpr hc'
  obtain ⟨hy,hs'⟩ := frame_hyp_ne hs
  obtain ⟨z,hz⟩ := matrix_tail hw (mul_ne_zero hne hy)
  refine ⟨M,_,j.comp f,d • s,⟨j x,y,d⁻¹,inv_ne_zero hne,?_⟩,
    ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hd'.le,z,hz⟩,
    fun i => mul_ne_zero hne (hs' i)⟩
  rw [inv_smul_smul₀ hne]
  exact hr.map_hyp j hs

end Nine.Forms

open Nine.Forms

set_option maxHeartbeats 700000 in
theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4.H2 := by
  refine ⟨fun _ _ a => Nine.HighIndex a, ?_, ?_⟩
  · intro K _ a h
    exact Or.inl h
  · intro K _ _ a ha hi b hb
    refine ⟨?_, ?_⟩
    · exact reverse_of_preservation (after_two_suffices (after_of_four four_witness)) open_ten
        K a ha hi b hb
    · intro R T d hd
      exact @Nine.high_next K _ _ a ha hi b hb hd
