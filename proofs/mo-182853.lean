import OMAStatements.S_mo_182853
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
import Mathlib.CategoryTheory.Localization.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_mo_182853
open scoped ZeroObject

namespace OMA

lemma exactAb (S : ShortComplex Ab) (h : S.Exact) : Function.Exact S.f S.g := by
  intro y
  exact ⟨fun hy => (ShortComplex.ab_exact_iff S).mp h y hy, by rintro ⟨x, rfl⟩; exact S.ab_zero_apply x⟩

section
variable {k C : Type*} [Field k] [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [Linear k C] [∀ l : ℤ, (shiftFunctor C l).Additive] [Pretriangulated C]

abbrev post {A X Y : C} (f : X ⟶ Y) : (A ⟶ X) →ₗ[k] (A ⟶ Y) where
  toFun x := x ≫ f
  map_add' x y := by simp
  map_smul' r x := by simp

abbrev d₁ (A : C) (T : Triangle C) (l : ℤ) := post (k := k) (A := A) (T.mor₁⟦l⟧')
abbrev d₂ (A : C) (T : Triangle C) (l : ℤ) := post (k := k) (A := A) (T.mor₂⟦l⟧')
abbrev d₃ (A : C) (T : Triangle C) (l : ℤ) := post (k := k) (A := A)
  (T.mor₃⟦l⟧' ≫ (shiftFunctorAdd' C 1 l (l+1) (by omega)).inv.app T.obj₁)

lemma chain (A : C) (T : Triangle C) (hT : T ∈ distTriang C) (l : ℤ) :
    Function.Exact (d₃ (k := k) A T l) (d₁ (k := k) A T (l+1)) ∧
    Function.Exact (d₁ (k := k) A T l) (d₂ (k := k) A T l) ∧
    Function.Exact (d₂ (k := k) A T l) (d₃ (k := k) A T l) := by
  let G := preadditiveCoyoneda.obj (Opposite.op A)
  let δ : (A ⟶ T.obj₃⟦l⟧) → (A ⟶ T.obj₁⟦(l+1)⟧) := fun x => G.homologySequenceδ T l (l+1) rfl x
  have hd : δ = (d₃ (k := k) A T l : _ → _) := by
    funext x
    exact preadditiveCoyoneda_homologySequenceδ_apply T l (l+1) rfl x
  have h₁ : Function.Exact δ (d₁ (k := k) A T (l+1)) := exactAb _ (G.homologySequence_exact₁ T hT l (l+1) rfl)
  have h₂ : Function.Exact (d₁ (k := k) A T l) (d₂ (k := k) A T l) := exactAb _ (G.homologySequence_exact₂ T hT l)
  have h₃ : Function.Exact (d₂ (k := k) A T l) δ := exactAb _ (G.homologySequence_exact₃ T hT l (l+1) rfl)
  rw [hd] at h₁ h₃
  exact ⟨h₁, h₂, h₃⟩

noncomputable def postIso {A X Y : C} (e : X ≅ Y) : (A ⟶ X) ≃ₗ[k] (A ⟶ Y) :=
  { post (k := k) e.hom with
    invFun := fun x => x ≫ e.inv
    left_inv := by intro x; simp
    right_inv := by intro x; simp }

def boundedHom (k : Type*) [Field k] [Linear k C] (A : C) : ObjectProperty C := fun X =>
  (∀ l : ℤ, Module.Finite k (A ⟶ X⟦l⟧)) ∧ {l : ℤ | ¬ Subsingleton (A ⟶ X⟦l⟧)}.Finite

lemma zeroBound (A X : C) (h : ∀ l : ℤ, Subsingleton (A ⟶ X⟦l⟧)) : boundedHom k A X := by
  refine ⟨fun l => ?_, Set.finite_empty.subset ?_⟩
  · have := h l
    infer_instance
  · intro l hl
    exact (hl (h l)).elim

instance boundedIso (A : C) : (boundedHom k A).IsClosedUnderIsomorphisms where
  of_iso e h := by
    refine ⟨fun l => ?_, h.2.subset ?_⟩
    · have := h.1 l
      exact Module.Finite.of_surjective (postIso (k := k) ((shiftFunctor C l).mapIso e)).toLinearMap
        (postIso (k := k) (A := A) ((shiftFunctor C l).mapIso e)).surjective
    · intro l hl hs
      exact hl ((postIso (k := k) (A := A) ((shiftFunctor C l).mapIso e)).symm.toEquiv.subsingleton)

lemma vanishOfZero (A X : C) (h : IsZero X) (l : ℤ) : Subsingleton (A ⟶ X⟦l⟧) :=
  ⟨fun f g => ((shiftFunctor C l).map_isZero h).eq_of_tgt f g⟩

instance boundedTriang (A : C) : (boundedHom k A).IsTriangulated := by
  let P := boundedHom k A
  let : P.ContainsZero := ⟨⟨0, isZero_zero C, zeroBound (k := k) A _ (vanishOfZero A _ (isZero_zero C))⟩⟩
  let : P.IsStableUnderShift ℤ := ⟨fun a => ⟨by
    intro X hX
    change P (X⟦a⟧)
    have ee (l : ℤ) := postIso (k := k) (A := A) ((shiftFunctorAdd C a l).app X)
    refine ⟨fun l => ?_, (hX.2.preimage (f := fun l => a+l) (fun _ _ _ _ h => add_left_cancel h)).subset ?_⟩
    · have := hX.1 (a+l)
      exact Module.Finite.of_surjective (ee l).toLinearMap (ee l).surjective
    · intro l hl hs
      exact hl ((ee l).symm.toEquiv.subsingleton)⟩⟩
  let : P.IsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
    intro T hT h₁ h₃
    refine ⟨fun l => ?_, (h₁.2.union h₃.2).subset ?_⟩
    · have := h₁.1 l
      have := h₃.1 l
      have h := (chain (k := k) A T hT l).2.1
      have := isNoetherian_of_range_eq_ker _ _ h.linearMap_ker_eq.symm
      infer_instance
    · intro l hl
      by_contra hn
      have s₁ : Subsingleton (A ⟶ T.obj₁⟦l⟧) := not_not.mp fun h => hn (Or.inl h)
      have s₃ : Subsingleton (A ⟶ T.obj₃⟦l⟧) := not_not.mp fun h => hn (Or.inr h)
      apply hl
      apply subsingleton_of_forall_eq (0 : A ⟶ T.obj₂⟦l⟧)
      intro y
      obtain ⟨x, hx⟩ := ((chain (k := k) A T hT l).2.1 y).mp (Subsingleton.elim _ _)
      rw [← hx, show x = 0 from Subsingleton.elim _ _, map_zero])
  exact ⟨⟩

noncomputable def parity (k : Type*) [Field k] [Linear k C] (A X : C) : ZMod 2 :=
  ∑ᶠ l : ℤ, (Module.finrank k (A ⟶ X⟦l⟧) : ZMod 2)

lemma parityIso (A : C) {X Y : C} (e : X ≅ Y) : parity k A X = parity k A Y := by
  unfold parity
  congr 1
  funext l
  rw [(postIso (k := k) (A := A) ((shiftFunctor C l).mapIso e)).finrank_eq]

lemma parityVanish (A X : C) (h : ∀ l : ℤ, Subsingleton (A ⟶ X⟦l⟧)) : parity k A X = 0 := by
  have hh (l : ℤ) : Module.finrank k (A ⟶ X⟦l⟧) = 0 := by
    have := h l
    exact Module.finrank_zero_of_subsingleton
  simp [parity, hh]

lemma rankExact {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W] [Module.Finite k V]
    (f : U →ₗ[k] V) (g : V →ₗ[k] W) (h : Function.Exact f g) :
    Module.finrank k V = Module.finrank k f.range + Module.finrank k g.range := by
  rw [← h.linearMap_ker_eq, add_comm, LinearMap.finrank_range_add_finrank_ker]

lemma rankRangeZero {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
    (f : U →ₗ[k] V) (s : Subsingleton U) : (Module.finrank k f.range : ZMod 2) = 0 := by
  have : Subsingleton f.range := ⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext (congrArg f (Subsingleton.elim x y))⟩
  simp [Module.finrank_zero_of_subsingleton]

lemma parity_add (A : C) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : boundedHom k A T.obj₁) (h₂ : boundedHom k A T.obj₂) (h₃ : boundedHom k A T.obj₃) :
    parity k A T.obj₂ = parity k A T.obj₁ + parity k A T.obj₃ := by
  let r₁ (l : ℤ) : ZMod 2 := Module.finrank k (d₁ (k := k) A T l).range
  let r₂ (l : ℤ) : ZMod 2 := Module.finrank k (d₂ (k := k) A T l).range
  let r₃ (l : ℤ) : ZMod 2 := Module.finrank k (d₃ (k := k) A T l).range
  have fin {X : C} (h : boundedHom k A X) {f : ℤ → ZMod 2}
      (hf : ∀ l, Subsingleton (A ⟶ X⟦l⟧) → f l = 0) : (Function.support f).Finite :=
    h.2.subset (fun l hl hl' => hl (hf l hl'))
  have hf₁ : (Function.support r₁).Finite := fin h₁ fun l => rankRangeZero (d₁ A T l)
  have hf₂ : (Function.support r₂).Finite := fin h₂ fun l => rankRangeZero (d₂ A T l)
  have hf₃ : (Function.support r₃).Finite := fin h₃ fun l => rankRangeZero (d₃ A T l)
  let e : ℤ ≃ ℤ := Equiv.addRight (-1)
  have hf₀ : (Function.support (r₃ ∘ e)).Finite := hf₃.preimage e.injective.injOn
  let a (l : ℤ) : ZMod 2 := Module.finrank k (A ⟶ T.obj₁⟦l⟧)
  have ha (l : ℤ) : a (l+1) = r₃ l + r₁ (l+1) := by
    have := h₁.1 (l+1)
    simpa only [a, r₃, r₁, Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod 2))
      (rankExact _ _ (chain (k := k) A T hT l).1)
  have h₁' (l : ℤ) : (Module.finrank k (A ⟶ T.obj₁⟦l⟧) : ZMod 2) = (r₃ ∘ e) l + r₁ l := by
    have he : e l + 1 = l := by change l + (-1) + 1 = l; omega
    have h := ha (e l)
    rw [he] at h
    exact h
  have h₂' (l : ℤ) : (Module.finrank k (A ⟶ T.obj₂⟦l⟧) : ZMod 2) = r₁ l + r₂ l := by
    have := h₂.1 l
    simpa only [r₁, r₂, Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod 2))
      (rankExact _ _ (chain (k := k) A T hT l).2.1)
  have h₃' (l : ℤ) : (Module.finrank k (A ⟶ T.obj₃⟦l⟧) : ZMod 2) = r₂ l + r₃ l := by
    have := h₃.1 l
    simpa only [r₂, r₃, Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod 2))
      (rankExact _ _ (chain (k := k) A T hT l).2.2)
  unfold parity
  simp only [h₁', h₂', h₃']
  rw [finsum_add_distrib hf₀ hf₁, finsum_add_distrib hf₁ hf₂, finsum_add_distrib hf₂ hf₃]
  rw [show finsum (r₃ ∘ e) = finsum r₃ from finsum_comp_equiv e]
  have hsum (z : ZMod 2) : z + z = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
  rw [show finsum r₃ + finsum r₁ + (finsum r₂ + finsum r₃) =
    (finsum r₁ + finsum r₂) + (finsum r₃ + finsum r₃) by abel, hsum, add_zero]

abbrev triAdd (q : C → ZMod 2) := ∀ T : Triangle C, T ∈ distTriang C → q T.obj₂ = q T.obj₁ + q T.obj₃

variable [IsTriangulated C]

lemma allOfFull {n : ℕ} {E : Fin (n+1) → C} (hE : IsFullExceptionalSequence (k := k) E)
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ j, P (E j)) (X : C) : P X := by
  have : P.ι.IsEquivalence := hE.2 P h
  obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage P.ι X
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e Y.property

lemma agree {n : ℕ} {E : Fin (n+1) → C} (hE : IsFullExceptionalSequence (k := k) E)
    (p q : C → ZMod 2) (hp₀ : p 0 = 0) (hq₀ : q 0 = 0)
    (hp : triAdd p) (hq : triAdd q)
    (hpI : ∀ {X Y : C}, (X ≅ Y) → p X = p Y) (hqI : ∀ {X Y : C}, (X ≅ Y) → q X = q Y)
    (h : ∀ j, p (E j) = q (E j)) (X : C) : p X = q X := by
  let P : ObjectProperty C := fun X => p X = q X
  let : P.IsClosedUnderIsomorphisms := ⟨fun e hX => (hpI e).symm.trans (hX.trans (hqI e))⟩
  let : P.ContainsZero := ⟨⟨0, isZero_zero C, hp₀.trans hq₀.symm⟩⟩
  have s₁ (X : C) (hx : P X) : P (X⟦(1 : ℤ)⟧) := by
    have h₁ := hp _ (contractible_distinguished₂ X)
    have h₂ := hq _ (contractible_distinguished₂ X)
    change p 0 = p X + p (X⟦(1 : ℤ)⟧) at h₁
    change q 0 = q X + q (X⟦(1 : ℤ)⟧) at h₂
    change p X = q X at hx
    rw [hp₀, hx] at h₁
    rw [hq₀] at h₂
    exact add_left_cancel (h₁.symm.trans h₂)
  have sneg (X : C) (hx : P X) : P (X⟦(-1 : ℤ)⟧) := by
    let Y := X⟦(-1 : ℤ)⟧
    have e : X ≅ Y⟦(1 : ℤ)⟧ := ((shiftFunctorZero C ℤ).app X).symm.trans
      ((shiftFunctorAdd' C (-1 : ℤ) 1 0 (by norm_num)).app X)
    have hh : p (Y⟦(1 : ℤ)⟧) = q (Y⟦(1 : ℤ)⟧) := (hpI e).symm.trans (hx.trans (hqI e))
    have h₁ := hp _ (contractible_distinguished₂ Y)
    have h₂ := hq _ (contractible_distinguished₂ Y)
    change p 0 = p Y + p (Y⟦(1 : ℤ)⟧) at h₁
    change q 0 = q Y + q (Y⟦(1 : ℤ)⟧) at h₂
    rw [hp₀, hh] at h₁
    rw [hq₀] at h₂
    exact add_right_cancel (h₁.symm.trans h₂)
  let : P.IsStableUnderShift ℤ := ⟨fun a => ⟨by
    intro Y hY
    change P (Y⟦a⟧)
    have hadd (a b : ℤ) (ha : P (Y⟦a⟧)) (hs : ∀ Z, P Z → P (Z⟦b⟧)) : P (Y⟦(a+b)⟧) :=
      ObjectProperty.IsClosedUnderIsomorphisms.of_iso ((shiftFunctorAdd C a b).app Y).symm (hs _ ha)
    induction a using Int.induction_on with
    | zero => exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso ((shiftFunctorZero C ℤ).app Y).symm hY
    | succ i ih => exact hadd i 1 ih s₁
    | pred i ih => simpa only [sub_eq_add_neg] using hadd (-(i : ℤ)) (-1) ih sneg⟩⟩
  let : P.IsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
    intro T hT h₁ h₃
    exact (hp T hT).trans ((congrArg₂ (· + ·) h₁ h₃).trans (hq T hT).symm))
  let : P.IsTriangulated := ⟨⟩
  exact allOfFull hE P h X

lemma compare {n m : ℕ} {E : Fin (n+1) → C} {F : Fin (m+1) → C}
    (hF : IsFullExceptionalSequence (k := k) F)
    (χ : Fin (n+1) → C → ZMod 2)
    (hz : ∀ i, χ i 0 = 0) (ht : ∀ i, triAdd (χ i))
    (hi : ∀ i {X Y : C}, (X ≅ Y) → χ i X = χ i Y)
    (he : ∀ i j, χ i (E j) = if i = j then 1 else 0) : n ≤ m := by
  classical
  let Q (c : Fin (n+1) → ZMod 2) (X : C) := ∑ i, c i * χ i X
  have qz (c) : Q c 0 = 0 := by simp [Q, hz]
  have qt (c) : triAdd (Q c) := by
    intro T hT
    simp [Q, ht _ _ hT, mul_add, Finset.sum_add_distrib]
  have qi (c) {X Y : C} (e : X ≅ Y) : Q c X = Q c Y := by simp [Q, hi _ e]
  have qe (c) (j) : Q c (E j) = c j := by simp [Q, he]
  let M (c : Fin (n+1) → ZMod 2) (j : Fin (m+1)) := Q c (F j)
  have inj : Function.Injective M := by
    intro a b hab
    funext j
    rw [← qe a j, ← qe b j]
    exact agree hF (Q a) (Q b) (qz a) (qz b) (qt a) (qt b) (qi a) (qi b)
      (fun j => congrFun hab j) (E j)
  have hc := Fintype.card_le_of_injective M inj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  have hh := (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).le_iff_le.mp hc
  omega

def tail {n : ℕ} (E : Fin (n+1) → C) (i : Fin (n+1)) : ObjectProperty C :=
  fun X => ∃ j, i ≤ j ∧ E j = X

abbrev cut {n : ℕ} (E : Fin (n+1) → C) (i : Fin (n+1)) :=
  ((tail E i).shiftClosure ℤ).leftOrthogonal

lemma inCut {n : ℕ} {E : Fin (n+1) → C} (h : IsExceptionalSequence (k := k) E)
    {i j : Fin (n+1)} (hj : j < i) : cut E i (E j) := by
  intro Y f hY
  obtain ⟨Z, l, e, q, hq, rfl⟩ := ((tail E i).prop_shiftClosure_iff Y).mp hY
  have := h.1 j q (hj.trans_le hq) l
  have z : f ≫ e.hom = 0 := Subsingleton.elim _ _
  simpa using congrArg (fun g => g ≫ e.inv) z

lemma orthCut {n : ℕ} {E : Fin (n+1) → C} {i j : Fin (n+1)} (hj : i ≤ j) (l : ℤ) :
    (cut E i).rightOrthogonal (E j⟦l⟧) := by
  intro X f hX
  exact hX f (((tail E i).prop_shiftClosure_iff _).mpr ⟨E j, l, Iso.refl _, j, hj, rfl⟩)

lemma killed (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {X : C} (hX : P X) :
    IsZero (P.trW.Q.obj X) := by
  have h : P.trW (0 : (0 : C) ⟶ X) := ObjectProperty.trW.mk P (contractible_distinguished₁ X) hX
  have := Localization.inverts P.trW.Q P.trW _ h
  exact (P.trW.Q.map_isZero (isZero_zero C)).of_iso (asIso (P.trW.Q.map (0 : (0 : C) ⟶ X))).symm

noncomputable def locHom (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (A X : C) (l : ℤ) (h : P.rightOrthogonal (X⟦l⟧)) :
    (A ⟶ X⟦l⟧) ≃ₗ[k] (P.trW.Q.obj A ⟶ (P.trW.Q.obj X)⟦l⟧) := by
  let W := P.trW
  let Q := W.Q
  let e := LinearEquiv.ofBijective (Q.mapLinearMap k : (A ⟶ X⟦l⟧) →ₗ[k] (Q.obj A ⟶ Q.obj (X⟦l⟧)))
    (h.map_bijective_of_isTriangulated Q A)
  exact e.trans (postIso ((Q.commShiftIso l).app X))

lemma invariants {n : ℕ} {E : Fin (n+1) → C} (hE : IsFullExceptionalSequence (k := k) E) :
    ∃ χ : Fin (n+1) → C → ZMod 2,
      (∀ i, χ i 0 = 0) ∧ (∀ i, triAdd (χ i)) ∧
      (∀ i {X Y : C}, (X ≅ Y) → χ i X = χ i Y) ∧
      (∀ i j, χ i (E j) = if i = j then 1 else 0) := by
  classical
  let Q (i : Fin (n+1)) := (cut E i).trW.Q
  let A (i : Fin (n+1)) := (Q i).obj (E i)
  let χ (i : Fin (n+1)) (X : C) := parity k (A i) ((Q i).obj X)
  have z (i j : Fin (n+1)) (h : j < i) : IsZero ((Q i).obj (E j)) := killed _ (inCut hE.1 h)
  have hom (i j : Fin (n+1)) (h : i ≤ j) (l : ℤ) :=
    locHom (k := k) (cut E i) (E i) (E j) l (orthCut h l)
  have van (i j : Fin (n+1)) (h : i < j) (l : ℤ) :
      Subsingleton (A i ⟶ ((Q i).obj (E j))⟦l⟧) := by
    have := hE.1.1 i j h l
    exact (hom i j h.le l).symm.toEquiv.subsingleton
  have sv (i : Fin (n+1)) (l : ℤ) (hl : l ≠ 0) : Subsingleton (A i ⟶ (A i)⟦l⟧) := by
    have := hE.1.2.1 i l hl
    exact (hom i i le_rfl l).symm.toEquiv.subsingleton
  have e₀ (i : Fin (n+1)) : Nonempty ((A i ⟶ (A i)⟦(0 : ℤ)⟧) ≃ₗ[k] k) := by
    obtain ⟨e⟩ := hE.1.2.2 i
    exact ⟨(hom i i le_rfl 0).symm.trans e⟩
  have bound (i : Fin (n+1)) (X : C) : boundedHom k (A i) ((Q i).obj X) := by
    let P := (boundedHom k (A i)).inverseImage (Q i)
    apply allOfFull hE P _ X
    intro j
    rcases lt_trichotomy j i with hj | rfl | hj
    · exact zeroBound (k := k) _ _ (vanishOfZero _ _ (z i j hj))
    · refine ⟨fun l => ?_, (Set.finite_singleton (0 : ℤ)).subset ?_⟩
      · by_cases hl : l = 0
        · subst l
          obtain ⟨e⟩ := e₀ j
          exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
        · have := sv j l hl
          infer_instance
      · intro l hl
        by_contra hh
        exact hl (sv j l hh)
    · exact zeroBound (k := k) _ _ (van i j hj)
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · intro i
    exact parityVanish _ _ (vanishOfZero _ _ ((Q i).map_isZero (isZero_zero C)))
  · intro i T hT
    exact parity_add (A i) ((Q i).mapTriangle.obj T) ((Q i).map_distinguished T hT)
      (bound i _) (bound i _) (bound i _)
  · intro i X Y e
    exact parityIso (A i) ((Q i).mapIso e)
  · intro i j
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [if_neg hj.ne.symm]
      exact parityVanish _ _ (vanishOfZero _ _ (z i j hj))
    · rw [if_pos rfl]
      have hh (l : ℤ) (hl : l ≠ 0) : (Module.finrank k (A j ⟶ (A j)⟦l⟧) : ZMod 2) = 0 := by
        have := sv j l hl
        simp [Module.finrank_zero_of_subsingleton]
      change parity k (A j) (A j) = 1
      rw [parity, finsum_eq_single _ 0 hh]
      obtain ⟨e⟩ := e₀ j
      rw [e.finrank_eq, Module.finrank_self, Nat.cast_one]
    · rw [if_neg hj.ne]
      exact parityVanish _ _ (van i j hj)

lemma lengthLE {n m : ℕ} {E : Fin (n+1) → C} {F : Fin (m+1) → C}
    (hE : IsFullExceptionalSequence (k := k) E) (hF : IsFullExceptionalSequence (k := k) F) : n ≤ m := by
  obtain ⟨χ, hz, ht, hi, he⟩ := invariants hE
  exact compare hF χ hz ht hi he

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_182853.main := by
  intro k _ D _ _ _ _ _ _ _ _ n m E F hE hF
  exact le_antisymm (OMA.lengthLE hE hF) (OMA.lengthLE hF hE)
