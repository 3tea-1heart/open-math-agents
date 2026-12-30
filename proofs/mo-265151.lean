import OMAStatements.S_mo_265151

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open OMA.S_mo_265151

namespace ShiftObstruction

/-- 所有使 X 成为 X[k] 的收缩对象的 k 构成非空有界整数集。
若 X[m] 是 X[n] 的收缩对象，此集合在加上 n - m 后仍落在自身中。 -/
private theorem retract_shift_eq {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (t : TStructure C) (X : C) (hb : t.bounded X)
    (hx : ¬ IsZero X) (m n : ℤ) (r : Retract (X⟦m⟧) (X⟦n⟧)) : m = n := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hb
  let S : Set ℤ := {k | Nonempty (Retract X (X⟦k⟧))}
  have h₀ : S.Nonempty := ⟨0, ⟨Retract.ofIso (shiftZero ℤ X).symm⟩⟩
  have lo : BddBelow S := by
    refine ⟨a - b, ?_⟩
    rintro k ⟨p⟩
    by_contra! h
    have hk := t.isGE_shift X a k (a - k) (by omega)
    exact hx (IsZero.of_mono_eq_zero p.i (t.zero p.i b (a - k) (by omega)))
  have hi : BddAbove S := by
    refine ⟨b - a, ?_⟩
    rintro k ⟨p⟩
    by_contra! h
    have hk := t.isLE_shift X b k (b - k) (by omega)
    exact hx (IsZero.of_epi_eq_zero p.r (t.zero p.r (b - k) a (by omega)))
  have step : ∀ k ∈ S, k + (n - m) ∈ S := by
    rintro k ⟨p⟩
    let e := (shiftFunctorAdd' C m (k - m) k (by omega)).app X
    let f := (shiftFunctorAdd' C n (k - m) (k + (n - m)) (by omega)).app X
    exact ⟨((p.trans (Retract.ofIso e)).trans (r.map (shiftFunctor C (k - m)))).trans
      (Retract.ofIso f.symm)⟩
  have h₁ := csInf_le lo (step _ (Int.csInf_mem h₀ lo))
  have h₂ := le_csSup hi (step _ (Int.csSup_mem h₀ hi))
  omega

private theorem bounded_retract {A : Type 1} [Category.{0} A] [Abelian A]
    [HasDerivedCategory.{1} A] (X : DerivedCategory.Bounded A) (hx : ¬ IsZero X)
    (m n : ℤ) : Nonempty (Retract (X⟦m⟧) (X⟦n⟧)) ↔ m = n := by
  constructor
  · rintro ⟨r⟩
    let I : DerivedCategory.Bounded A ⥤ DerivedCategory A := DerivedCategory.Bounded.ι
    have hX : ¬ IsZero (I.obj X) := fun h => hx (IsZero.of_full_of_faithful_of_isZero I X h)
    exact retract_shift_eq DerivedCategory.TStructure.t (I.obj X) X.property hX m n
      (((Retract.ofIso ((I.commShiftIso m).app X).symm).trans (r.map I)).trans
        (Retract.ofIso ((I.commShiftIso n).app X)))
  · rintro rfl
    exact ⟨Retract.refl _⟩

/-- 将移位的复合公式降到自然同构类，再提升到中心。 -/
private theorem central_embedding (D : Type*) [Category* D] [HasShift D ℤ]
    (h : Function.Injective (fun n : ℤ => toSkeleton (shiftFunctor D n))) :
    ∃ s : Multiplicative ℤ →* Subgroup.center (gradedAut D),
      Function.Injective s ∧
      ∀ n : ℤ, (s (Multiplicative.ofAdd n)).val.val.val = toSkeleton (shiftFunctor D n) := by
  let _ := endofunctorMonoidalCategory D
  let S := fun n : ℤ => toSkeleton (shiftFunctor D n)
  let M := Submonoid.centralizer (Set.range S)
  have mulS (m n : ℤ) : S (m + n) = S m * S n :=
    (congr_toSkeleton_of_iso (shiftFunctorAdd D m n)).trans
      (Skeleton.toSkeleton_tensorObj (shiftFunctor D m) (shiftFunctor D n))
  have mem (n : ℤ) : S n ∈ M := by
    apply Submonoid.mem_centralizer_iff.mpr
    rintro _ ⟨m, rfl⟩
    rw [← mulS, ← mulS, add_comm]
  let p : Multiplicative ℤ →* M :=
    { toFun := fun n => ⟨S n.toAdd, mem _⟩
      map_one' := Subtype.ext (congr_toSkeleton_of_iso (shiftFunctorZero D ℤ))
      map_mul' := fun a b => Subtype.ext (mulS a.toAdd b.toAdd) }
  have hp (a : Multiplicative ℤ) : p.toHomUnits a ∈ Subgroup.center (gradedAut D) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Units.ext
    apply Subtype.ext
    exact (Submonoid.mem_centralizer_iff.mp g.val.property (S a.toAdd) ⟨a.toAdd, rfl⟩).symm
  refine ⟨p.toHomUnits.codRestrict (Subgroup.center (gradedAut D)) hp, ?_, fun _ => rfl⟩
  intro a b hab
  apply Multiplicative.toAdd.injective
  apply h
  exact congrArg (fun g : Subgroup.center (gradedAut D) => g.val.val.val) hab

end ShiftObstruction

open ShiftObstruction

theorem OMA.solution : type_of% @OMA.S_mo_265151.main := by
  intro A _ _ _ hA D
  obtain ⟨Y, hY⟩ := hA
  let X : D := ⟨(DerivedCategory.singleFunctor A 0).obj Y,
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩
  have hx : ¬ IsZero X := by
    intro hz
    apply hY
    exact IsZero.of_full_of_faithful_of_isZero (DerivedCategory.singleFunctor A 0) Y
      (DerivedCategory.Bounded.ι.map_isZero hz)
  have detect (m n : ℤ) (r : Retract (shiftFunctor D m) (shiftFunctor D n)) : m = n :=
    (bounded_retract X hx m n).mp ⟨r.map ((evaluation D D).obj X)⟩
  refine ⟨central_embedding D ?_, bounded_retract, ?_⟩
  · intro m n h
    exact detect m n (Retract.ofIso (Skeleton.isoOfEq h))
  · intro E _ R hR
    refine ⟨fun n => (hR n).witness, ?_⟩
    intro m n
    constructor
    · rintro ⟨r⟩
      exact detect m n (((Retract.ofIso (hR m).getIso.symm).trans (r.map R)).trans
        (Retract.ofIso (hR n).getIso))
    · rintro rfl
      exact ⟨Retract.refl _⟩
