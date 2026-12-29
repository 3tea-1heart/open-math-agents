import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/

-- Apache-2.0. Copyright 2026 Levent Alpöge (original) and Andrew V. Sutherland (readable edition).
-- Signed support definitions excerpted from the pinned source. Scopes and imports adapted.
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean

noncomputable section
namespace DeductionImpl.ArtinReciprocity
open NumberField NumberField.InfinitePlace
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
def IdealIsMaximalCondition (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥
end DeductionImpl.ArtinReciprocity
namespace NormPullback
open NumberField
variable {F : Type} [Field F] [NumberField F]
def modulus (F : Type) [Field F] [NumberField F] (B : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(B : 𝓞 F)}

end NormPullback
end

namespace NormPullback
open NumberField Ideal DeductionImpl.ArtinReciprocity
lemma frobOver (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] (P : Ideal (𝓞 K)) (hp : Prime P) :
    ∃ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal ∧ J.LiesOver P ∧
      ∀ x : 𝓞 E, σ • x - x ^ P.absNorm ∈ J := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  obtain ⟨J, hj, ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
  haveI : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K E
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(E/K) J
  refine ⟨σ, J, hj, ho, fun x => ?_⟩
  rw [J.over_def P]
  exact hσ x

end NormPullback


namespace Sprint01

open scoped IsMulCommutative

variable {G A B : Type} [Group G] [Group A] [IsCyclic A] [CommGroup B]

theorem abelian (φ : G →* A) (ψ : G →* B)
    (hi : Function.Injective (fun σ => (φ σ, ψ σ))) : IsMulCommutative G := by
  refine ⟨⟨fun x y => hi ?_⟩⟩
  exact Prod.ext ((map_mul φ x y).trans ((mul_comm _ _).trans (map_mul φ y x).symm))
    ((map_mul ψ x y).trans ((mul_comm _ _).trans (map_mul ψ y x).symm))

/-- The cyclotomic kernel surjects onto the graph quotient and embeds
in A, including when the cyclotomic and original extensions intersect. -/
theorem groups [Finite G] [Finite A] [IsMulCommutative G]
    (φ : G →* A) (ψ : G →* B)
    (hi : Function.Injective (fun σ => (φ σ, ψ σ)))
    (σ : G) (hper : Nat.card A ∣ orderOf (ψ σ)) :
    let H := (Subgroup.zpowers (ψ σ)).comap ψ
    let C := (Subgroup.zpowers σ).subgroupOf H
    IsCyclic (H ⧸ C) ∧ Nat.card (H ⧸ C) ∣ Nat.card A ∧
      Nat.card H = Nat.card (H ⧸ C) * orderOf (ψ σ) := by
  let H := (Subgroup.zpowers (ψ σ)).comap ψ
  let C := (Subgroup.zpowers σ).subgroupOf H
  have hker : ψ.ker ≤ H := by
    intro x hx
    change ψ x ∈ Subgroup.zpowers (ψ σ)
    rw [MonoidHom.mem_ker.mp hx]
    exact one_mem _
  have hz : Subgroup.zpowers σ ≤ H := by
    intro x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    change ψ (σ ^ i) ∈ Subgroup.zpowers (ψ σ)
    rw [map_zpow]
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, rfl⟩
  let r := φ.comp ψ.ker.subtype
  have hr : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    apply hi
    exact Prod.ext h ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm)
  haveI : IsCyclic ψ.ker := isCyclic_of_injective r hr
  let q := QuotientGroup.mk' C
  let p := q.comp (Subgroup.inclusion hker)
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C y
    obtain ⟨i, he⟩ := Subgroup.mem_zpowers_iff.mp
      (show ψ x.val ∈ Subgroup.zpowers (ψ σ) from x.property)
    have hzi : σ ^ i ∈ Subgroup.zpowers σ := Subgroup.mem_zpowers_iff.mpr ⟨i, rfl⟩
    let z : H := ⟨σ ^ i, hz hzi⟩
    have hzq : q z = 1 := (QuotientGroup.eq_one_iff (N := C) z).mpr hzi
    have hk : x.val / σ ^ i ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_div, map_zpow, he, div_self']
    refine ⟨⟨_, hk⟩, ?_⟩
    change q (x / z) = q x
    rw [map_div, hzq, div_one]
  refine ⟨isCyclic_of_surjective p hp, (Subgroup.card_dvd_of_surjective p hp).trans
    (Subgroup.card_dvd_of_injective r hr), ?_⟩
  have ho : orderOf σ = orderOf (ψ σ) := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (orderOf_map_dvd ψ σ)
    apply hi
    refine Prod.ext ?_ ?_
    · change φ (σ ^ orderOf (ψ σ)) = φ 1
      rw [map_pow, map_one]
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans hper)
    · change ψ (σ ^ orderOf (ψ σ)) = ψ 1
      rw [map_pow, pow_orderOf_eq_one, map_one]
  have hcard : Nat.card C = orderOf (ψ σ) := by
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hz).toEquiv).trans
      ((Nat.card_zpowers σ).trans ho)
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup C).trans
    (congrArg (Nat.card (H ⧸ C) * ·) hcard)

end Sprint01


namespace Sprint02

open NumberField IntermediateField

/-- The embedded base extension and the field generated by the primitive
root are both normal over K. Their compositum exhausts E. -/
private theorem normalOverBase (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [IsGalois K L]
    {m : ℕ} [NeZero m] {z : E} (hz : IsPrimitiveRoot z m)
    (hg : adjoin L ({z} : Set E) = ⊤) : IsGalois K E := by
  let i := IsScalarTower.toAlgHom K L E
  let A := i.fieldRange
  let B := adjoin K ({z} : Set E)
  letI : Normal K A := Normal.of_algEquiv i.equivFieldRange
  letI : IsCyclotomicExtension {m} K B := hz.intermediateField_adjoin_isCyclotomicExtension K
  letI : IsGalois K B := IsCyclotomicExtension.isGalois {m} K B
  have hjoin : A ⊔ B = ⊤ := by
    apply top_le_iff.mp
    intro x _
    have hx : x ∈ adjoin L ({z} : Set E) := by rw [hg]; exact IntermediateField.mem_top
    refine adjoin_induction L (p := fun y _ => y ∈ A ⊔ B) ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact (le_sup_right : B ≤ A ⊔ B) (subset_adjoin K _ hy)
    · intro y
      exact (le_sup_left : A ≤ A ⊔ B) (show algebraMap L E y ∈ i.fieldRange from ⟨y, rfl⟩)
    · exact fun _ _ _ _ ha hb => add_mem ha hb
    · exact fun _ _ ha => inv_mem ha
    · exact fun _ _ _ _ ha hb => mul_mem ha hb
  have hn : Normal K (A ⊔ B : IntermediateField K E) := inferInstance
  rw [hjoin] at hn
  exact isGalois_iff.mpr ⟨inferInstance, Normal.of_algEquiv
    (topEquiv : (⊤ : IntermediateField K E) ≃ₐ[K] E)⟩

theorem extension (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : ℕ) (hm : 1 < m) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : Algebra L E)
      (_ : IsScalarTower K L E) (_ : IsGalois K E) (ζ : 𝓞 E),
      IsPrimitiveRoot ζ m ∧ IntermediateField.adjoin L ({(ζ : E)} : Set E) = ⊤ := by
  letI : NeZero m := ⟨by omega⟩
  let E := CyclotomicField m L
  obtain ⟨z, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot L E
    (Set.mem_singleton m) (NeZero.ne m)
  have hg : adjoin L ({z} : Set E) = ⊤ :=
    adjoin_eq_top_of_algebra L _ (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    normalOverBase K L E hz hg, hz.toInteger, hz.toInteger_isPrimitiveRoot, hg⟩

theorem jointInjective {K L E : Type} [Field K] [Field L] [Field E] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] {m : ℕ}
    (ζ : 𝓞 E) (φ : Gal(E/K) →* Gal(L/K)) (ψ : Gal(E/K) →* (ZMod m)ˣ)
    (hg : IntermediateField.adjoin L ({(ζ : E)} : Set E) = ⊤)
    (hφ : ∀ σ : Gal(E/K), ∀ x : L, algebraMap L E (φ σ x) = σ (algebraMap L E x))
    (hψ : ∀ σ : Gal(E/K), σ (ζ : E) = (ζ : E) ^ (ψ σ : ZMod m).val) :
    Function.Injective (fun σ => (φ σ, ψ σ)) := by
  intro σ τ h
  have h₁ : φ σ = φ τ := congrArg Prod.fst h
  have h₂ : ψ σ = ψ τ := congrArg Prod.snd h
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ adjoin L ({(ζ : E)} : Set E) := by rw [hg]; exact IntermediateField.mem_top
  refine adjoin_induction L (p := fun y _ => σ y = τ y) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy, hψ σ, hψ τ, h₂]
  · intro y
    rw [← hφ σ, ← hφ τ, h₁]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, map_mul, ha, hb]

end Sprint02

namespace Sprint03

open NumberField IntermediateField

set_option maxHeartbeats 1000000 in
private theorem relative {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [IsMulCommutative Gal(E/K)]
    (H C : Subgroup Gal(E/K)) (hle : C ≤ H) :
    let F := fixedField H
    let D := fixedField C
    letI : Algebra F D := (IntermediateField.inclusion (fixedField_le hle)).toAlgebra
    Nonempty ((H ⧸ C.subgroupOf H) ≃* Gal(D/F)) := by
  let F := fixedField H
  let D := fixedField C
  letI : Algebra F D := (IntermediateField.inclusion (fixedField_le hle)).toAlgebra
  haveI : IsScalarTower K F D := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower F D E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsGalois F D := IsGalois.tower_top_of_isGalois K F D
  let e : H ≃* Gal(E/F) := subgroupEquivAlgEquiv H
  let r : Gal(E/F) →* Gal(D/F) := AlgEquiv.restrictNormalHom D
  let f := r.comp e.toMonoidHom
  have hs : Function.Surjective f :=
    (show Function.Surjective r from AlgEquiv.restrictNormalHom_surjective E).comp e.surjective
  refine ⟨QuotientGroup.liftEquiv _ hs ?_⟩
  apply SetLike.ext
  intro g
  change g.val ∈ C ↔ f g = 1
  have comm (x : D) : ((f g x : D) : E) = g.val (x : E) :=
    AlgEquiv.restrictNormal_commutes (e g) D x
  have hc : g.val ∈ C ↔ ∀ x : D, g.val (x : E) = (x : E) := by
    have he : D.fixingSubgroup = C := fixingSubgroup_fixedField C
    rw [← he]
    exact ⟨fun h x => h x, fun h x => h x⟩
  rw [hc]
  constructor
  · intro h
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((comm x).trans (h x))
  · intro h x
    rw [← comm, h]
    rfl

set_option maxHeartbeats 1000000 in
theorem fields {K L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    [Algebra K E] [IsGalois K E] {m : ℕ}
    (φ : Gal(E/K) →* Gal(L/K)) (ψ : Gal(E/K) →* (ZMod m)ˣ)
    (hi : Function.Injective (fun σ => (φ σ, ψ σ)))
    (σ : Gal(E/K)) (hper : Nat.card Gal(L/K) ∣ orderOf (ψ σ)) :
    ∃ (F D : Type) (_ : Field F) (_ : NumberField F) (_ : Field D) (_ : NumberField D)
      (_ : Algebra K F) (_ : Algebra K D) (_ : Algebra F D) (_ : Algebra F E)
      (_ : Algebra D E) (_ : IsScalarTower K F D) (_ : IsScalarTower K F E)
      (_ : IsScalarTower F D E) (_ : IsGalois K D) (_ : IsGalois F D)
      (_ : IsCyclic Gal(D/F)) (_ : IsGalois F E) (_ : IsScalarTower K D E) (_ : IsGalois K F),
      Nat.card Gal(D/F) ∣ Nat.card Gal(L/K) ∧
      Nat.card Gal(E/F) ≤ Nat.card Gal(D/F) * orderOf (ψ σ) ∧
      ∀ x : 𝓞 D, σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x := by
  haveI := Sprint01.abelian φ ψ hi
  let H := (Subgroup.zpowers (ψ σ)).comap ψ
  let C := Subgroup.zpowers σ
  have hle : C ≤ H := Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers (ψ σ))
  let F := fixedField H
  let D := fixedField C
  letI : Algebra F D := (IntermediateField.inclusion (fixedField_le hle)).toAlgebra
  haveI : IsScalarTower K F D := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower F D E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsGalois F D := IsGalois.tower_top_of_isGalois K F D
  obtain ⟨cy, hd, ho⟩ := Sprint01.groups φ ψ hi σ hper
  haveI : IsCyclic (H ⧸ C.subgroupOf H) := cy
  obtain ⟨e⟩ := relative H C hle
  haveI : IsCyclic Gal(D/F) := isCyclic_of_surjective e e.surjective
  have he : Nat.card Gal(D/F) = Nat.card (H ⧸ C.subgroupOf H) :=
    Nat.card_congr e.symm.toEquiv
  have hf : Nat.card Gal(E/F) = Nat.card H :=
    Nat.card_congr (subgroupEquivAlgEquiv H).symm.toEquiv
  refine ⟨F, D, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [he]
    exact hd
  · rw [hf, he]
    exact le_of_eq ho
  · intro x
    apply Subtype.ext
    exact (mem_fixedField_iff C _).mp (x : D).property σ (Subgroup.mem_zpowers σ)

end Sprint03


namespace Sprint04
open NumberField Ideal DeductionImpl.ArtinReciprocity
open scoped Pointwise Classical

private theorem same_frobenius (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (V W : Ideal (𝓞 E)) [V.IsMaximal] [W.IsMaximal]
    (heq : V.under (𝓞 D) = W.under (𝓞 D)) (hi : W.inertia Gal(E/D) = ⊥)
    (g h : Gal(E/D)) (hg : IsArithFrobAt (𝓞 D) g V) (hh : IsArithFrobAt (𝓞 D) h W) :
    h = g := by
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro σ x y
    change σ • (algebraMap (𝓞 D) (𝓞 E) x * y) = algebraMap (𝓞 D) (𝓞 E) x * (σ • y)
    have hf : σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x :=
      RingOfIntegers.ext (σ.commutes (x : D))
    rw [smul_mul', hf]
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
    refine ⟨fun x hx => ?_⟩
    have fixed (σ : Gal(E/D)) : σ (x : E) = (x : E) :=
      congrArg (algebraMap (𝓞 E) E) (hx σ)
    obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
    have hint : IsIntegral ℤ d := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
      rw [hd]
      exact RingOfIntegers.isIntegral_coe x
    exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩
  obtain ⟨u, hu⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 D) (𝓞 E) Gal(E/D) V W heq
  have hu' := hg.conj u
  rw [← hu] at hu'
  have hm := hh.mul_inv_mem_inertia hu'
  rw [hi] at hm
  letI : CommGroup Gal(E/D) := IsCyclic.commGroup
  have he : h = u * g * u⁻¹ := mul_inv_eq_one.mp (Subgroup.mem_bot.mp hm)
  rw [he,mul_comm u g,mul_assoc,mul_inv_cancel,mul_one]



theorem restrict_congruence (K L E : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Field E] [NumberField E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E] [IsGalois K L]
    (σ : Gal(E/K)) (J : Ideal (𝓞 E)) (n : ℕ)
    (hf : ∀ x : 𝓞 E, σ • x - x ^ n ∈ J) (x : 𝓞 L) :
    σ.restrictNormal L • x - x ^ n ∈ J.under (𝓞 L) := by
  let i := algebraMap (𝓞 L) (𝓞 E)
  have hi : i (σ.restrictNormal L • x) = σ • i x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ L (x : L))
  change i (σ.restrictNormal L • x - x ^ n) ∈ J
  rw [map_sub,map_pow,hi]
  exact hf (i x)

set_option maxHeartbeats 700000 in
theorem phi_eq (K L E : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra K L] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K))
    (ha : ∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q)
    (Q : Ideal (𝓞 K)) (hp : Prime Q) (hu : ¬ IdealIsMaximalCondition K L Q)
    (σ : Gal(E/K)) (J : Ideal (𝓞 E)) (hJ : J.IsMaximal) (hover : J.LiesOver Q)
    (hf : ∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) :
    σ.restrictNormal L = a Q := by
  letI := hJ
  letI := hover
  obtain ⟨V,hV,hVQ,hv⟩ := ha Q hp
  letI := hV
  let W := J.under (𝓞 L)
  haveI : W.IsMaximal := Ideal.IsMaximal.under (𝓞 L) J
  haveI : J.LiesOver W := by unfold W; infer_instance
  have hw : W.under (𝓞 K) = Q := (Ideal.LiesOver.tower_bot J W Q).over.symm
  have hi : W.inertia Gal(L/K) = ⊥ := by
    by_contra bad
    exact hu ⟨W,inferInstance,hw,bad⟩
  refine same_frobenius K L V W (hVQ.over.symm.trans hw.symm) hi (a Q) (σ.restrictNormal L) ?_ ?_
  · intro x
    rw [← hVQ.over]
    exact hv x
  · intro x
    rw [hw]
    exact restrict_congruence K L E σ J Q.absNorm hf x

end Sprint04


namespace Sprint05

open NumberField

theorem coordinate (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {m : ℕ} [NeZero m] {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ m) :
    ∃ ψ : Gal(E/K) →* (ZMod m)ˣ,
      (∀ σ : Gal(E/K), σ (ζ : E) = (ζ : E) ^ (ψ σ : ZMod m).val) ∧
      ∀ Q : Ideal (𝓞 K), Q.absNorm.Coprime m →
        ∀ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal → J.LiesOver Q →
          (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
          (ψ σ : ZMod m) = Q.absNorm := by
  have hz : IsPrimitiveRoot (algebraMap (𝓞 E) E ζ) m :=
    hζ.map_of_injective (IsFractionRing.injective (𝓞 E) E)
  let ψ := hz.autToPow K
  refine ⟨ψ, fun σ => (hz.autToPow_spec K σ).symm, ?_⟩
  intro Q hc σ J hJ hJQ hσ
  let π := Ideal.Quotient.mk J
  have hn : J.absNorm ≠ 1 := fun he => hJ.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have hcop : J.absNorm.Coprime m := by
    rw [← Ideal.absNorm_pow_inertiaDeg Q J]
    exact hc.pow_left _
  have hπ : IsPrimitiveRoot (π ζ) m := hζ.idealQuotient_mk hn hcop
  have ha : ζ ^ (ψ σ : ZMod m).val = σ • ζ := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_pow]
    exact hz.autToPow_spec K σ
  have he : π (σ • ζ) = π (ζ ^ Q.absNorm) := Ideal.Quotient.eq.mpr (hσ ζ)
  apply ZMod.val_injective
  apply hπ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  change π ζ ^ (ψ σ : ZMod m).val = π ζ ^ (Q.absNorm : ZMod m).val
  rw [← map_pow, ha, he, map_pow, ZMod.val_natCast]
  have hm := pow_mod_orderOf (π ζ) Q.absNorm
  rw [← hπ.eq_orderOf] at hm
  exact hm.symm

end Sprint05




/-!
Unique Frobenius at a fixed prime forces trivial inertia. The two
coordinate rules in Towers imply this uniqueness without any further
assumptions on the construction of the cyclotomic extension.
-/

namespace Sprint07
open NumberField Ideal
open DeductionImpl.ArtinReciprocity

theorem unique_inertia (K E : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] (J : Ideal (𝓞 E)) [J.IsMaximal] [J.LiesOver Q]
    (unique : ∀ σ τ : Gal(E/K),
      (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
      (∀ x : 𝓞 E, τ • x - x ^ Q.absNorm ∈ J) → σ = τ) :
    J.ramificationIdx (𝓞 K) = 1 := by
  haveI : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K E
  obtain ⟨τ,hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(E/K) J
  have ht (x : 𝓞 E) : τ • x - x ^ Q.absNorm ∈ J := by
    rw [J.over_def Q]
    exact hτ x
  have hi : J.inertia Gal(E/K) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro s hs
    suffices s * τ = τ from mul_right_cancel (this.trans (one_mul τ).symm)
    refine unique _ _ ?_ ht
    intro x
    rw [mul_smul]
    have h : s • (τ • x) - τ • x ∈ J := hs (τ • x)
    simpa only [sub_add_sub_cancel] using J.add_mem h (ht x)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Q J Gal(E/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) Q J, hi]
  exact Subgroup.card_bot

theorem support (K L F D E : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [NumberField F] [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra K L] [Algebra K F] [Algebra K D] [Algebra K E]
    [Algebra F D] [Algebra D E] [IsScalarTower K F D] [IsScalarTower K D E]
    [IsGalois F D] [IsGalois K E] {N m : ℕ}
    (a : Ideal (𝓞 K) → Gal(L/K)) (φ : Gal(E/K) →* Gal(L/K))
    (ψ : Gal(E/K) →* (ZMod m)ˣ) (P : Ideal (𝓞 K)) (_hp : Prime P)
    (hP : P.absNorm.Coprime (N*m))
    (hinj : Function.Injective (fun σ => (φ σ, ψ σ)))
    (coords : ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime (N*m) →
      ∀ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal → J.LiesOver Q →
      (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
        φ σ = a Q ∧ (ψ σ : ZMod m) = Q.absNorm) :
    ∀ R : Ideal (𝓞 F), R.IsMaximal → IdealIsMaximalCondition F D R →
      R.absNorm.Coprime P.absNorm := by
  rintro R hR ⟨T,hT,ht,hbad⟩
  by_contra h
  haveI : T.LiesOver R := ⟨ht.symm⟩
  let Q := R.under (𝓞 K)
  haveI : R.LiesOver Q := by unfold Q; infer_instance
  haveI hQ : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 K) R
  have hq : Prime Q := Ideal.prime_of_isPrime
    (Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField K)) hQ.isPrime
  have good : Q.absNorm.Coprime (N*m) := by
    rw [← Ideal.absNorm_pow_inertiaDeg Q R,
      Nat.coprime_pow_left_iff (Ideal.inertiaDeg_pos R (𝓞 K))] at h
    obtain ⟨p, n, hn, _, hp, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
    rw [he, Nat.coprime_pow_left_iff hn, hp.coprime_iff_not_dvd] at h
    rw [he, Nat.coprime_pow_left_iff hn]
    exact Nat.Coprime.of_dvd_left (not_not.mp h) hP
  obtain ⟨J,hJ,hJT⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) T
  haveI : T.LiesOver Q := Ideal.LiesOver.trans T R Q
  haveI hJQ : J.LiesOver Q := Ideal.LiesOver.trans J T Q
  have he : J.ramificationIdx (𝓞 K) = 1 := by
    apply unique_inertia K E Q J
    intro σ τ hσ hτ
    obtain ⟨a₁,b₁⟩ := coords Q hq good σ J hJ hJQ hσ
    obtain ⟨a₂,b₂⟩ := coords Q hq good τ J hJ hJQ hτ
    exact hinj (Prod.ext (a₁.trans a₂.symm) (Units.ext (b₁.trans b₂.symm)))
  rw [Ideal.ramificationIdx_tower T J, Ideal.ramificationIdx_tower R T] at he
  have he' : T.ramificationIdx (𝓞 F) = 1 := by
    apply Nat.dvd_one.mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  haveI : IsGaloisGroup Gal(D/F) (𝓞 F) (𝓞 D) :=
    IsGaloisGroup.of_isFractionRing _ _ _ F D
  apply hbad
  rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn R T,
    Ideal.ramificationIdxIn_eq_ramificationIdx R T Gal(D/F), he']

end Sprint07

-- The inertia criterion below is adapted from the following Apache-2.0 source.
-- Copyright 2026 Levent Alpöge (original) and Andrew V. Sutherland (readable edition).
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/OneLeCardIdeal.lean

namespace Sprint10
open NumberField
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma qDvdDifferentIdeal (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal)
    (hI : Q.inertia Gal(L/K) ≠ ⊥) : Q ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  by_contra h
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (not_dvd_differentIdeal_iff (A := 𝓞 K)).1 h
  have he : Q.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  apply hI
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(L/K), he]

/-- The contraction of the different excludes all ramified residue characteristics at once. -/
theorem exclude :
    ∃ b : Ideal (𝓞 K), b ≠ ⊥ ∧ ∀ N : ℕ, Ideal.span {(N : 𝓞 K)} ≤ b →
      ∀ n : ℕ, n.Coprime N → ∀ R : Ideal (𝓞 K), R.IsMaximal →
        (∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = R ∧ Q.inertia Gal(L/K) ≠ ⊥) →
        R.absNorm.Coprime n := by
  let D := differentIdeal (𝓞 K) (𝓞 L)
  refine ⟨D.under (𝓞 K), Ideal.under_ne_bot (𝓞 K) (show D ≠ ⊥ from differentIdeal_ne_bot), ?_⟩
  rintro N hN n hn R _ ⟨Q, hQ, hQR, hI⟩
  have hd : D ≤ Q := Ideal.le_of_dvd (qDvdDifferentIdeal K L Q hQ hI)
  have hle : Ideal.span {(N : 𝓞 K)} ≤ R := by
    rw [← hQR]
    exact hN.trans (show D.under (𝓞 K) ≤ Q.under (𝓞 K) from fun _ hx => hd hx)
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast] at hdiv
  exact Nat.Coprime.of_dvd_left hdiv (hn.symm.pow_left _)

/-- The coprimality conclusion at the prime itself rules out any nontrivial inertia. -/
theorem good {P : Ideal (𝓞 K)} (hP : P.IsMaximal)
    (h : ∀ R : Ideal (𝓞 K), R.IsMaximal →
      (∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = R ∧ Q.inertia Gal(L/K) ≠ ⊥) →
      R.absNorm.Coprime P.absNorm) :
    ¬ ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = P ∧ Q.inertia Gal(L/K) ≠ ⊥ := by
  intro hbad
  apply hP.ne_top
  apply Ideal.absNorm_eq_one_iff.mp
  simpa [Nat.Coprime] using h P hP hbad

end Sprint10


namespace Sprint01

open NumberField Ideal NormPullback DeductionImpl.ArtinReciprocity

lemma period {m q n : ℕ} (y : (ZMod m)ˣ) (hy : (y : ZMod m) = q)
    (test : ∀ k : ℕ, q ^ k ≡ 1 [MOD m] → n ∣ k) : n ∣ orderOf y := by
  apply test
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow, Nat.cast_one, ← hy, ← Units.val_pow_eq_pow_val,
    pow_orderOf_eq_one, Units.val_one]


section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
theorem degree_one {P : Ideal (𝓞 K)} (hp : Prime P) {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver P] (he : ∀ x : 𝓞 L, x - x ^ P.absNorm ∈ Q) :
    Q.inertiaDeg (𝓞 K) = 1 := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hp0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have hp1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
  have hpos : 1 < P.absNorm := by omega
  have hpow := Ideal.absNorm_pow_inertiaDeg P Q
  have hQ : Q.absNorm ≠ 0 := by rw [← hpow]; exact pow_ne_zero _ hp0
  letI : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  letI : Finite (𝓞 L ⧸ Q) := Nat.finite_of_card_ne_zero hQ
  letI : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hall (y : 𝓞 L ⧸ Q) : y = y ^ P.absNorm := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (he x)
    rw [map_sub, map_pow, sub_eq_zero] at h
    exact h
  have hd : Q.absNorm - 1 ∣ P.absNorm - 1 := by
    change Nat.card (𝓞 L ⧸ Q) - 1 ∣ _
    rw [Nat.card_eq_fintype_card, ← FiniteField.forall_pow_eq_one_iff]
    intro u
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos (by omega : 0 < P.absNorm),
      one_mul, ← hall]
  have hle := Nat.le_of_dvd (by omega : 0 < P.absNorm - 1) hd
  have hdpos := Q.inertiaDeg_pos (𝓞 K)
  by_contra hn
  have hlt := pow_lt_pow_right₀ hpos (show 1 < Q.inertiaDeg (𝓞 K) by omega)
  rw [pow_one, hpow] at hlt
  omega
end

section
variable {F : Type} [Field F] [NumberField F]
theorem degreeOneNorm {K : Type} [Field K] [NumberField K] [Algebra K F] [IsGalois K F]
    {P : Ideal (𝓞 K)} (hp : Prime P) {J : Ideal (𝓞 F)} [J.IsMaximal] [J.LiesOver P]
    (he : ∀ x : 𝓞 F, x - x ^ P.absNorm ∈ J) :
    Ideal.relNorm (𝓞 K) J = P := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  rw [Ideal.relNorm_eq_pow_of_isMaximal J P, degree_one (Q := J) hp he, pow_one]

lemma cyclo {m : ℕ} [NeZero m] {ζ : 𝓞 F} (hz : IsPrimitiveRoot ζ m)
    (J : Ideal (𝓞 F)) [J.IsMaximal] (hc : J.absNorm.Coprime m) :
    (J.absNorm : ZMod m) = 1 := by
  letI : Field (𝓞 F ⧸ J) := Ideal.Quotient.field J
  letI : Fintype (𝓞 F ⧸ J) := Fintype.ofFinite _
  have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.IsMaximal.ne_top (inferInstance : J.IsMaximal))
  have hp := hz.idealQuotient_mk (I := J) h1 hc
  have hd : m ∣ J.absNorm - 1 := by
    apply hp.dvd_of_pow_eq_one
    change _ ^ (Nat.card (𝓞 F ⧸ J) - 1) = 1
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (hp.ne_zero (NeZero.ne m))
  have h0 : 0 < J.absNorm := Nat.card_pos (α := 𝓞 F ⧸ J)
  have he := (ZMod.natCast_eq_zero_iff (J.absNorm - 1) m).mpr hd
  rw [Nat.cast_sub h0, Nat.cast_one, sub_eq_zero] at he
  exact he

end

/-- Equality in both coordinates identifies a Frobenius power before
restriction to the graph field. Only the generator must fix that field. -/
lemma graphLift {K L D E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra K L] [Algebra K D] [Algebra K E] [Algebra D E]
    [IsScalarTower K D E] [IsGalois K E] {m N : ℕ}
    (a : Ideal (𝓞 K) → Gal(L/K)) (P : Ideal (𝓞 K)) (hp : Prime P)
    (hP : P.absNorm.Coprime (N*m))
    (φ : Gal(E/K) →* Gal(L/K)) (ψ : Gal(E/K) →* (ZMod m)ˣ)
    (hinj : Function.Injective (fun σ => (φ σ, ψ σ)))
    (fix : ∀ σ : Gal(E/K), φ σ = a P → (ψ σ : ZMod m) = P.absNorm →
      ∀ x : 𝓞 D, σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x)
    (coords : ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime (N*m) →
      ∀ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal → J.LiesOver Q →
      (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
      φ σ = a Q ∧ (ψ σ : ZMod m) = Q.absNorm)
    (Q : Ideal (𝓞 K)) (hq : Prime Q) (hQ : Q.absNorm.Coprime (N*m))
    (k : ℕ) (he : a Q = a P ^ k) (hk : Q.absNorm ≡ P.absNorm ^ k [MOD m]) :
    ∃ J : Ideal (𝓞 D), J.IsMaximal ∧ J.LiesOver Q ∧
      ∀ x : 𝓞 D, x - x ^ Q.absNorm ∈ J := by
  obtain ⟨τ, R, hr, hrp, hτ⟩ := frobOver K E P hp
  obtain ⟨σ, S, hs, hsq, hσ⟩ := frobOver K E Q hq
  obtain ⟨ht, htp⟩ := coords P hp hP τ R hr hrp hτ
  obtain ⟨ht', hsq'⟩ := coords Q hq hQ σ S hs hsq hσ
  have ep : σ = τ ^ k := by
    apply hinj
    refine Prod.ext ?_ ?_
    · change φ σ = φ (τ ^ k)
      rw [ht', he, map_pow, ht]
    · change ψ σ = ψ (τ ^ k)
      apply Units.ext
      rw [hsq', map_pow, Units.val_pow_eq_pow_val, htp, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
  let J := S.under (𝓞 D)
  haveI : S.LiesOver J := by unfold J; infer_instance
  refine ⟨J, Ideal.IsMaximal.under (𝓞 D) S, Ideal.LiesOver.tower_bot S J Q, ?_⟩
  intro x
  let i := algebraMap (𝓞 D) (𝓞 E)
  have hpow (j : ℕ) : (τ ^ j) • i x = i x := by
    induction j with
    | zero => rw [pow_zero, one_smul]
    | succ j ih => rw [pow_succ', mul_smul, ih]; exact fix τ ht htp x
  change i (x - x ^ Q.absNorm) ∈ S
  rw [map_sub, map_pow]
  have h := hσ (i x)
  rw [ep, hpow] at h
  exact h

end Sprint01

open NumberField Ideal NormPullback Sprint01

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro K L _ _ _ _ _ _ _ a ha
  obtain ⟨b, hb, avoid⟩ := Sprint10.exclude K L
  refine ⟨b, hb, ?_⟩
  intro N _ hNb P hp hpN m hm _ hmP test
  letI : NeZero m := ⟨by omega⟩
  have hP : P.absNorm.Coprime (N*m) :=
    Nat.coprime_mul_iff_right.mpr ⟨hpN, hmP.symm⟩
  obtain ⟨E, fE, nE, kE, lE, kLE, gKE, ζ, hz, hg⟩ := Sprint02.extension K L m hm
  let φ : Gal(E/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  obtain ⟨ψ, hψ, hfrob⟩ := Sprint05.coordinate K E hz
  have hinj : Function.Injective (fun σ => (φ σ, ψ σ)) :=
    Sprint02.jointInjective ζ φ ψ hg (fun σ x => AlgEquiv.restrictNormal_commutes σ L x) hψ
  have coords (Q : Ideal (𝓞 K)) (hq : Prime Q) (hQ : Q.absNorm.Coprime (N*m))
      (τ : Gal(E/K)) (J : Ideal (𝓞 E)) (hJ : J.IsMaximal) (ho : J.LiesOver Q)
      (hc : ∀ x : 𝓞 E, τ • x - x ^ Q.absNorm ∈ J) :
      φ τ = a Q ∧ (ψ τ : ZMod m) = Q.absNorm := by
    obtain ⟨hn, hm'⟩ := Nat.coprime_mul_iff_right.mp hQ
    have hmax := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hq) hq.ne_zero
    have hu := Sprint10.good K L hmax (avoid N hNb Q.absNorm hn)
    exact ⟨Sprint04.phi_eq K L E a ha Q hq hu τ J hJ ho hc, hfrob Q hm' τ J hJ ho hc⟩
  obtain ⟨σ, R, hR, hover, hs⟩ := frobOver K E P hp
  obtain ⟨hφσ, hψσ⟩ := coords P hp hP σ R hR hover hs
  have hper := period (ψ σ) hψσ test
  obtain ⟨F, D, fF, nF, fD, nD, kF, kD, fD', fE', dE, kFD, kFE, fDE,
      gKD, gFD, cy, gFE, kDE, gKF, hd, hsize, hfix⟩ :=
    Sprint03.fields φ ψ hinj σ hper
  refine ⟨F,D,E,fF,nF,fD,nD,fE,nE,kF,fD',fE',gFD,cy,gFE,
    hd,?_,Sprint07.support K L F D E a φ ψ P hp hP hinj coords,?_,?_⟩
  · intro y hy
    have he : y = ψ σ := Units.ext (hy.trans hψσ.symm)
    rw [he]
    exact hsize
  · intro J hJ _ hJM
    letI : J.IsMaximal := hJ
    letI : NeZero m := ⟨by omega⟩
    refine ⟨⟨Ideal.relNorm (𝓞 L) J, ?_⟩, ⟨Ideal.relNorm (𝓞 D) J, ?_⟩,
      cyclo hz J (Nat.coprime_mul_iff_right.mp hJM).2⟩
    · rw [Ideal.relNorm_relNorm, Ideal.relNorm_relNorm]
    · rw [Ideal.relNorm_relNorm]
  intro Q hQ hQB k hq hk
  have fix (τ : Gal(E/K)) (hτ : φ τ = a P) (hτ' : (ψ τ : ZMod m) = P.absNorm) :
      ∀ x : 𝓞 D, τ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x := by
    have he : τ = σ := hinj (Prod.ext (hτ.trans hφσ.symm)
      (Units.ext (hτ'.trans hψσ.symm)))
    rw [he]
    exact hfix
  obtain ⟨J,hJ,hj,hcong⟩ :=
    graphLift (D := D) (N := N) a P hp hP φ ψ hinj fix coords Q hQ hQB k hq hk
  letI : J.IsMaximal := hJ
  letI : J.LiesOver Q := hj
  refine ⟨J, ?_⟩
  rw [Ideal.relNorm_relNorm]
  exact degreeOneNorm hQ hcong
