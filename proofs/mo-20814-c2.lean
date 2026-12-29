import OMAStatements.S_mo_20814_c2
import Mathlib

namespace OMA.P_mo_20814_c2

open OMA.S_mo_20814_c2

universe u v w

variable {S : Type u} {S' : Type v} {H : Type w} [Group H]

/-- The relators of `N`. -/
abbrev relN (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool))) : Set (FreeGroup (S × H)) :=
  {x | ∃ h : H, ∃ r ∈ R, x = rewrite p q h r}

lemma mk_cons_true {A : Type*} (a : A) (w : List (A × Bool)) :
    FreeGroup.mk ((a, true) :: w) = FreeGroup.of a * FreeGroup.mk w := by
  rw [FreeGroup.of, FreeGroup.mul_mk]; rfl

lemma mk_cons_false {A : Type*} (a : A) (w : List (A × Bool)) :
    FreeGroup.mk ((a, false) :: w) = (FreeGroup.of a)⁻¹ * FreeGroup.mk w := by
  rw [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk]; rfl

/-- Left translation of the second coordinate commutes with the rewriting. -/
lemma map_rewrite (p : S → H) (q : S' → H) (h0 : H) (w : List ((S ⊕ S') × Bool)) :
    ∀ h : H, FreeGroup.map (fun x : S × H => (x.1, h0 * x.2)) (rewrite p q h w)
      = rewrite p q (h0 * h) w := by
  induction w with
  | nil => intro h; simp [rewrite]
  | cons a w ih =>
    intro h
    obtain ⟨s | t, _ | _⟩ := a <;> simp [rewrite, ih, mul_assoc]

/-- The key identity of the rewriting, in any group `P`. -/
lemma key {P : Type*} [Group P] (p : S → H) (q : S' → H) (f : FreeGroup (S × H) →* P) (j : H →* P)
    (l : FreeGroup (S ⊕ S') →* P) (hl : ∀ t, l (FreeGroup.of (Sum.inr t)) = j (q t))
    (hf : ∀ s h, f (FreeGroup.of (s, h)) =
      j h * (l (FreeGroup.of (Sum.inl s)) * (j (p s))⁻¹) * (j h)⁻¹)
    (w : List ((S ⊕ S') × Bool)) :
    ∀ h : H, f (rewrite p q h w) * j (h * FreeGroup.lift (Sum.elim p q) (FreeGroup.mk w))
      = j h * l (FreeGroup.mk w) := by
  induction w with
  | nil => intro h; simp [rewrite, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    intro h
    obtain ⟨s | t, _ | _⟩ := a
    · have := ih (h * (p s)⁻¹)
      rw [mk_cons_false, map_mul (FreeGroup.lift _), map_mul l, rewrite, map_mul, mul_assoc (f _)]
      simp only [map_inv, FreeGroup.lift_apply_of, Sum.elim_inl]
      rw [← mul_assoc h, this, map_mul j, hf]
      simp [mul_assoc]
    · have := ih (h * p s)
      rw [mk_cons_true, map_mul (FreeGroup.lift _), map_mul l, rewrite, map_mul, mul_assoc (f _)]
      simp only [FreeGroup.lift_apply_of, Sum.elim_inl]
      rw [← mul_assoc h, this, map_mul j, hf]
      simp [mul_assoc]
    · have := ih (h * (q t)⁻¹)
      rw [mk_cons_false, map_mul (FreeGroup.lift _), map_mul l, rewrite]
      simp only [map_inv, FreeGroup.lift_apply_of, Sum.elim_inr]
      rw [← mul_assoc h, this, map_mul j, hl]
      simp [mul_assoc]
    · have := ih (h * q t)
      rw [mk_cons_true, map_mul (FreeGroup.lift _), map_mul l, rewrite]
      simp only [FreeGroup.lift_apply_of, Sum.elim_inr]
      rw [← mul_assoc h, this, map_mul j, hl]
      simp [mul_assoc]

/-- `h0` acts on the presented group by `(s, h) ↦ (s, h0 h)`. -/
def act (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool))) (h0 : H) :
    PresentedGroup (relN p q R) →* PresentedGroup (relN p q R) :=
  PresentedGroup.toGroup (f := fun x : S × H => PresentedGroup.of (x.1, h0 * x.2)) (by
    rintro _ ⟨h, r, hr, rfl⟩
    have e : FreeGroup.lift (fun x : S × H =>
        (PresentedGroup.of (x.1, h0 * x.2) : PresentedGroup (relN p q R)))
        = (PresentedGroup.mk _).comp (FreeGroup.map (fun x : S × H => (x.1, h0 * x.2))) := by
      ext x; simp [PresentedGroup.of]
    rw [e, MonoidHom.comp_apply, map_rewrite]
    exact PresentedGroup.one_of_mem ⟨h0 * h, r, hr, rfl⟩)

lemma act_of (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool))) (h0 : H) (s : S) (h : H) :
    act p q R h0 (PresentedGroup.of (s, h)) = PresentedGroup.of (s, h0 * h) :=
  PresentedGroup.toGroup.of _

lemma act_mul (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool))) (a b : H) :
    (act p q R a).comp (act p q R b) = act p q R (a * b) := by
  apply PresentedGroup.ext
  rintro ⟨s, h⟩
  simp [act_of, mul_assoc]

lemma act_one (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool))) :
    act p q R 1 = MonoidHom.id _ := by
  apply PresentedGroup.ext
  rintro ⟨s, h⟩
  simp [act_of]

/-- The action as a homomorphism to the automorphism group. -/
def actHom (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool))) :
    H →* MulAut (PresentedGroup (relN p q R)) where
  toFun h := MonoidHom.toMulEquiv (act p q R h) (act p q R h⁻¹)
    (by rw [act_mul, inv_mul_cancel, act_one]) (by rw [act_mul, mul_inv_cancel, act_one])
  map_one' := by
    ext x
    exact DFunLike.congr_fun (act_one p q R) x
  map_mul' a b := by
    ext x
    exact (DFunLike.congr_fun (act_mul p q R a b) x).symm

lemma actHom_of (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool))) (h0 : H) (s : S)
    (h : H) :
    actHom p q R h0 (PresentedGroup.of (s, h)) = PresentedGroup.of (s, h0 * h) :=
  act_of p q R h0 s h

theorem core (p : S → H) (q : S' → H) (R : Set (List ((S ⊕ S') × Bool)))
    (rel : Set (FreeGroup (S ⊕ S')))
    (hR : ∀ r ∈ R, FreeGroup.mk r ∈ rel)
    (hrel : ∀ x ∈ rel, (∃ r ∈ R, x = FreeGroup.mk r) ∨ ∃ y : FreeGroup S', x = FreeGroup.map Sum.inr y)
    (j : H →* PresentedGroup rel) (π : PresentedGroup rel →* H) (hπj : ∀ h, π (j h) = h)
    (hπp : ∀ s, π (PresentedGroup.of (Sum.inl s)) = p s)
    (hjq : ∀ t, j (q t) = PresentedGroup.of (Sum.inr t))
    (hH : Subgroup.closure (Set.range q) = ⊤) :
    ∃ μ : PresentedGroup (relN p q R) →* PresentedGroup rel, Function.Injective μ ∧
      (∀ s h, μ (PresentedGroup.of (s, h)) =
        j h * (PresentedGroup.of (Sum.inl s) * (j (p s))⁻¹) * (j h)⁻¹) ∧
      ∀ g, π g = 1 → ∃ m, μ m = g := by
  have hπq : ∀ t, π (PresentedGroup.of (Sum.inr t)) = q t := fun t => by rw [← hjq, hπj]
  -- the `H`-part of a word is its image under `π`
  have hπ : π.comp (PresentedGroup.mk rel) = FreeGroup.lift (Sum.elim p q) := by
    ext x
    rcases x with s | t
    · exact (hπp s).trans (by simp)
    · exact (hπq t).trans (by simp)
  have hπ1 : ∀ x ∈ rel, FreeGroup.lift (Sum.elim p q) x = 1 := by
    intro x hx
    rw [← hπ, MonoidHom.comp_apply, PresentedGroup.one_of_mem hx, map_one]
  -- the map `μ`
  let f0 : S × H → PresentedGroup rel := fun x =>
    j x.2 * (PresentedGroup.of (Sum.inl x.1) * (j (p x.1))⁻¹) * (j x.2)⁻¹
  have hμ0 : ∀ x ∈ relN p q R, FreeGroup.lift f0 x = 1 := by
    rintro _ ⟨h, r, hr, rfl⟩
    have := key p q (FreeGroup.lift f0) j (PresentedGroup.mk rel) (fun t => (hjq t).symm)
      (fun s h => by simp [f0, PresentedGroup.of]) r h
    rw [hπ1 _ (hR r hr), PresentedGroup.one_of_mem (hR r hr)] at this
    simpa using this
  let μ : PresentedGroup (relN p q R) →* PresentedGroup rel := PresentedGroup.toGroup hμ0
  have hμ : ∀ s h, μ (PresentedGroup.of (s, h)) =
      j h * (PresentedGroup.of (Sum.inl s) * (j (p s))⁻¹) * (j h)⁻¹ := fun s h =>
    PresentedGroup.toGroup.of hμ0
  -- the map `L` to the semidirect product
  let l0 : S ⊕ S' → PresentedGroup (relN p q R) ⋊[actHom p q R] H :=
    Sum.elim (fun s => SemidirectProduct.inl (PresentedGroup.of (s, 1)) * SemidirectProduct.inr (p s))
      (fun t => SemidirectProduct.inr (q t))
  have hinl : ∀ s h, (SemidirectProduct.inl (PresentedGroup.of (s, h)) :
      PresentedGroup (relN p q R) ⋊[actHom p q R] H) =
      SemidirectProduct.inr h * SemidirectProduct.inl (PresentedGroup.of (s, 1)) *
        (SemidirectProduct.inr h)⁻¹ := by
    intro s h
    rw [← map_inv, ← SemidirectProduct.inl_aut, actHom_of, mul_one]
  have hl0 : ∀ x ∈ rel, FreeGroup.lift l0 x = 1 := by
    intro x hx
    rcases hrel x hx with ⟨r, hr, rfl⟩ | ⟨y, rfl⟩
    · have := key p q (SemidirectProduct.inl.comp (PresentedGroup.mk (relN p q R)))
        SemidirectProduct.inr (FreeGroup.lift l0) (fun t => by simp [l0])
        (fun s h => by
          have := hinl s h
          simpa [l0, PresentedGroup.of] using this) r 1
      rw [hπ1 _ hx, MonoidHom.comp_apply,
        PresentedGroup.one_of_mem (show rewrite p q 1 r ∈ relN p q R from ⟨1, r, hr, rfl⟩)] at this
      simpa using this.symm
    · have e1 : (FreeGroup.lift l0).comp (FreeGroup.map Sum.inr)
          = SemidirectProduct.inr.comp (FreeGroup.lift q) := by
        ext t <;> simp [l0]
      have e2 : (FreeGroup.lift (Sum.elim p q)).comp (FreeGroup.map Sum.inr) = FreeGroup.lift q := by
        ext t; simp
      have h1 := hπ1 _ hx
      rw [← MonoidHom.comp_apply, e2] at h1
      rw [← MonoidHom.comp_apply, e1, MonoidHom.comp_apply, h1, map_one]
  let L : PresentedGroup rel →* PresentedGroup (relN p q R) ⋊[actHom p q R] H :=
    PresentedGroup.toGroup hl0
  have hLs : ∀ s, L (PresentedGroup.of (Sum.inl s)) =
      SemidirectProduct.inl (PresentedGroup.of (s, 1)) * SemidirectProduct.inr (p s) := fun s =>
    PresentedGroup.toGroup.of hl0
  have hLt : ∀ t, L (PresentedGroup.of (Sum.inr t)) = SemidirectProduct.inr (q t) := fun t =>
    PresentedGroup.toGroup.of hl0
  have hLj : L.comp j = SemidirectProduct.inr := by
    apply MonoidHom.eq_of_eqOn_dense hH
    rintro _ ⟨t, rfl⟩
    rw [MonoidHom.comp_apply, hjq, hLt]
  have hLj' : ∀ h, L (j h) = SemidirectProduct.inr h := fun h => DFunLike.congr_fun hLj h
  -- `L ∘ μ = inl`
  have hLμ : L.comp μ = SemidirectProduct.inl := by
    apply PresentedGroup.ext
    rintro ⟨s, h⟩
    rw [MonoidHom.comp_apply, hμ, hinl]
    simp only [map_mul, map_inv, hLj', hLs]
    group
  -- the map back
  let Ψ : PresentedGroup (relN p q R) ⋊[actHom p q R] H →* PresentedGroup rel :=
    SemidirectProduct.lift μ j (by
      intro h0
      apply PresentedGroup.ext
      rintro ⟨s, h⟩
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, actHom_of, hμ, MulAut.conj_apply,
        map_mul]
      group)
  have hΨL : Ψ.comp L = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro (s | t)
    · rw [MonoidHom.comp_apply, hLs]
      simp [Ψ, hμ]
    · rw [MonoidHom.comp_apply, hLt]
      simp [Ψ, hjq]
  refine ⟨μ, ?_, hμ, ?_⟩
  · intro a b hab
    have h1 : L (μ a) = L (μ b) := by rw [hab]
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hLμ] at h1
    exact SemidirectProduct.inl_injective h1
  · intro g hg
    have h1 : Ψ (L g) = g := DFunLike.congr_fun hΨL g
    have h2 : π.comp μ = 1 := by
      apply PresentedGroup.ext
      rintro ⟨s, h⟩
      simp [hμ, hπj, hπp]
    have h3 : μ (L g).left * j (L g).right = g := h1
    refine ⟨(L g).left, ?_⟩
    have h4 := congrArg π h3
    rw [map_mul, hπj, hg, ← MonoidHom.comp_apply, h2, MonoidHom.one_apply, one_mul] at h4
    rwa [h4, map_one, mul_one] at h3

end OMA.P_mo_20814_c2

open OMA.S_mo_20814_c2 OMA.P_mo_20814_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_20814_c2.main := by
  intro S S' R R' N H _ hc q hq hH _ p hp
  let E := SemidirectProduct.mulEquivSubgroup hc
  let π : PresentedGroup (relators R R') →* H :=
    SemidirectProduct.rightHom.comp E.symm.toMonoidHom
  have hπH : ∀ h : H, π h = h := by
    intro h
    have : E.symm (h : PresentedGroup (relators R R')) = SemidirectProduct.inr h := by
      rw [MulEquiv.symm_apply_eq]
      simp [E, SemidirectProduct.mulEquivSubgroup, SemidirectProduct.monoidHomSubgroup]
    change SemidirectProduct.rightHom (E.symm _) = h
    rw [this]; simp
  have hπN : ∀ n ∈ N, π n = 1 := by
    intro n hn
    have : E.symm n = SemidirectProduct.inl ⟨n, hn⟩ := by
      rw [MulEquiv.symm_apply_eq]
      simp [E, SemidirectProduct.mulEquivSubgroup, SemidirectProduct.monoidHomSubgroup]
    change SemidirectProduct.rightHom (E.symm _) = 1
    rw [this]; simp
  have hπp : ∀ s, π (PresentedGroup.of (Sum.inl s)) = p s := by
    intro s
    have := hπN _ (hp s)
    rw [map_mul, map_inv, hπH] at this
    exact mul_inv_eq_one.mp this
  obtain ⟨μ, hinj, hμ, hsurj⟩ := core p q R (relators R R')
    (fun r hr => Or.inl ⟨r, hr, rfl⟩)
    (by
      rintro x (⟨r, hr, rfl⟩ | ⟨w, _, rfl⟩)
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨_, rfl⟩)
    H.subtype π hπH hπp hq hH
  have hrange : μ.range = N := by
    apply le_antisymm
    · rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
        Subgroup.closure_le]
      rintro _ ⟨_, ⟨⟨s, h⟩, rfl⟩, rfl⟩
      rw [hμ]
      exact Subgroup.Normal.conj_mem inferInstance _ (hp s) _
    · intro n hn
      exact hsurj n (hπN n hn)
  refine ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange), fun s h => ?_⟩
  exact hμ s h
