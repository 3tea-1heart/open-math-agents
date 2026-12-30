-- corrects: mo-433840
import Mathlib

/-!
# H^1 of the Weil restriction of G_m and of the norm-one torus

Source: https://mathoverflow.net/questions/433840 (asked by Evan O'Dorney)
Credit: @yhay81

The source asks: if L/K is a finite separable field extension and G is the torus Res_{L/K} G_m, or
the torus ker(Nm : Res_{L/K} G_m → G_m), does it follow that H^1(K, G) = 0?

Answer stated here, for every finite separable L/K:
* H^1(K, Res_{L/K} G_m) is trivial;
* H^1(K, ker Nm) is isomorphic to K^× / Nm(L^×), so it is trivial exactly when every
  nonzero element of K is a norm from L;
* for ℂ/ℝ the group H^1(ℝ, ker Nm) has exactly two elements, so the second torus can have
  nontrivial H^1, already for a quadratic extension.

The former edition only stated that -1 satisfies a cocycle identity and is not the inverse of a
complex norm; it contained no torus and no cohomology group, and left out Res_{L/K} G_m.

Conventions. A commutative group functor over K sends commutative K-algebras to commutative groups.
Res_{L/K} G_m is A ↦ (A ⊗_K L)^×, and Nm is the norm of the free A-algebra A ⊗_K L. H^1(K, G) is
Galois cohomology: locally constant 1-cocycles Gal(K^s/K) → G(K^s) modulo coboundaries, where K^s is
a separable closure of K. The source also mentions flat cohomology, which is not treated. The source
asks in general `What about more general algebraic tori?`; only its two explicit families are treated.

The vanishing for Res_{L/K} G_m is noted in a comment by Gro-Tsen, and the value ℤ/2 for ℂ/ℝ in a
comment by S. carmeli.
-/

namespace OMA.S_mo_433840_c2

open CategoryTheory TensorProduct

universe u

/-- The absolute Galois group of `K`. -/
abbrev Gal (K : Type u) [Field K] : Type u := SeparableClosure K ≃ₐ[K] SeparableClosure K

section Cohomology

variable (K : Type u) [Field K] (G : CommAlgCat.{u} K ⥤ CommGrpCat.{u})

/-- The group `G(K^s)`. -/
abbrev Pts : Type u := G.obj (CommAlgCat.of K (SeparableClosure K))

/-- The action of an element of the Galois group on `G(K^s)`, by functoriality. -/
noncomputable def act (σ : Gal K) : Pts K G →* Pts K G :=
  (G.map (CommAlgCat.ofHom (σ : SeparableClosure K →ₐ[K] SeparableClosure K))).hom

/-- Continuous 1-cocycles `c (σ τ) = c σ * σ (c τ)`, with `G(K^s)` discrete and the Krull topology
on the Galois group. -/
def Z1 : Subgroup (Gal K → Pts K G) where
  carrier := {c | IsLocallyConstant c ∧ ∀ σ τ, c (σ * τ) = c σ * act K G σ (c τ)}
  one_mem' := ⟨IsLocallyConstant.const 1, fun σ τ => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨ha.1.mul hb.1, fun σ τ => by
    simp only [Pi.mul_apply, ha.2, hb.2, map_mul]; exact mul_mul_mul_comm _ _ _ _⟩
  inv_mem' := fun {a} ha => ⟨ha.1.inv, fun σ τ => by
    simp only [Pi.inv_apply, ha.2, map_inv, mul_inv]⟩

/-- The cocycles that are coboundaries `σ ↦ σ b / b` with `b ∈ G(K^s)`. -/
def B1 : Subgroup (Z1 K G) where
  carrier := {c | ∃ b : Pts K G, ∀ σ, c.1 σ = act K G σ b / b}
  one_mem' := ⟨1, fun σ => by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, fun σ => by
      rw [map_mul, mul_div_mul_comm, ← hx, ← hy]; rfl⟩
  inv_mem' := by
    rintro a ⟨x, hx⟩
    exact ⟨x⁻¹, fun σ => by
      rw [map_inv, ← inv_div_inv, inv_inv, inv_inv, ← inv_div, ← hx]; rfl⟩

/-- The Galois cohomology group `H^1(K, G)`. -/
abbrev H1 : Type u := Z1 K G ⧸ B1 K G

end Cohomology

section Tori

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The torus `Res_{L/K} G_m`, that is `A ↦ (A ⊗_K L)^×`. -/
def resGm : CommAlgCat.{u} K ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (A ⊗[K] L)ˣ
  map f := CommGrpCat.ofHom
    (Units.map (Algebra.TensorProduct.map f.hom (AlgHom.id K L) : _ →* _))
  map_id A := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]

/-- The norm `(A ⊗_K L)^× → A^×` on `A`-points. -/
noncomputable def Nm (A : CommAlgCat.{u} K) : (A ⊗[K] L)ˣ →* Aˣ :=
  Units.map (Algebra.norm A)

/-- The norm-one torus `ker(Nm : Res_{L/K} G_m → G_m)`, that is `A ↦ {x ∈ (A ⊗_K L)^× | Nm x = 1}`. -/
noncomputable def normOne [FiniteDimensional K L] : CommAlgCat.{u} K ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (Nm K L A).ker
  map {A B} f := CommGrpCat.ofHom
    ((((resGm K L).map f).hom.comp (Nm K L A).ker.subtype).codRestrict (Nm K L B).ker (by
      rintro ⟨x, hx⟩
      have key : ∀ y : A ⊗[K] L,
          Algebra.norm B (Algebra.TensorProduct.map f.hom (AlgHom.id K L) y) =
            f.hom (Algebra.norm A y) := fun y => by
        let b := Module.finBasis K L
        rw [Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis A b),
          Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis B b), AlgHom.map_det]
        congr 1
        ext i j
        rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
          Algebra.leftMulMatrix_eq_repr_mul]
        induction y with
        | zero => simp
        | add y z hy hz => simp only [map_add, add_mul, Finsupp.add_apply, hy, hz]
        | tmul r l => simp [Algebra.TensorProduct.basis_repr_tmul]
      have hx' : Algebra.norm A (x : A ⊗[K] L) = 1 := congrArg Units.val hx
      exact Units.ext ((key x).trans (by rw [hx', map_one]; rfl))))
  map_id A := by
    ext x
    exact congrArg Units.val (congrArg (fun h => h.hom x.1) ((resGm K L).map_id A))
  map_comp f g := by
    ext x
    exact congrArg Units.val (congrArg (fun h => h.hom x.1) ((resGm K L).map_comp f g))

end Tori

theorem main :
    (∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [Algebra.IsSeparable K L],
      Subsingleton (H1 K (resGm K L)) ∧
      Nonempty (H1 K (normOne K L) ≃* Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range)) ∧
    Nat.card (H1 ℝ (normOne ℝ ℂ)) = 2 := by
  sorry

end OMA.S_mo_433840_c2
