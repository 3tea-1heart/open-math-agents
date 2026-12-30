import OMAStatements.S_mo_496254

open CategoryTheory OMA.S_mo_496254

namespace OMA.S_mo_496254

private theorem dualComparison :
    ∃ e : hasLeast.FullSubcategory ≌ hasGreatest.FullSubcategory,
      e.functor ⋙ hasGreatest.ι = hasLeast.ι ⋙ PartOrd.dual := by
  let : hasGreatest.IsClosedUnderIsomorphisms := by
    constructor
    rintro P Q i ⟨t, ht⟩
    refine ⟨i.hom t, fun y => ?_⟩
    have h := i.hom.hom.monotone (ht (i.inv y))
    exact (PartOrd.hom_inv_apply i y) ▸ h
  have h : hasGreatest.inverseImage PartOrd.dualEquiv.functor = hasLeast := rfl
  exact ⟨PartOrd.dualEquiv.congrFullSubcategory h, rfl⟩

-- 把常值最大元函子沿等价拉回，再与每个常值函子比较。
private theorem pullGreatest {P Q X Y : PartOrd.{0}} (p : P) (hY : hasGreatest Y)
    (e : (P ⥤ Q) ≌ (X ⥤ Y)) : hasGreatest Q := by
  obtain ⟨t, ht⟩ := hY
  let T : X ⥤ Y := (Functor.const X).obj t
  refine ⟨(e.inverse.obj T).obj p, fun q => ?_⟩
  let K : P ⥤ Q := (Functor.const P).obj q
  let α : e.functor.obj K ⟶ T :=
    { app x := homOfLE (ht ((e.functor.obj K).obj x))
      naturality _ _ _ := Subsingleton.elim _ _ }
  let η : K ⟶ e.inverse.obj T := e.unit.app K ≫ e.inverse.map α
  exact leOfHom (η.app p)

private theorem pullLeast {P Q X Y : PartOrd.{0}} (p : P) (hY : hasLeast Y)
    (e : (P ⥤ Q) ≌ (X ⥤ Y)) : hasLeast Q := by
  obtain ⟨b, hb⟩ := hY
  let I : X ⥤ Y := (Functor.const X).obj b
  refine ⟨(e.inverse.obj I).obj p, fun q => ?_⟩
  let K : P ⥤ Q := (Functor.const P).obj q
  let α : I ⟶ e.functor.obj K :=
    { app x := homOfLE (hb ((e.functor.obj K).obj x))
      naturality _ _ _ := Subsingleton.elim _ _ }
  let η : e.inverse.obj I ⟶ K := e.inverse.map α ≫ e.unitInv.app K
  exact leOfHom (η.app p)

end OMA.S_mo_496254

theorem OMA.solution : type_of% @OMA.S_mo_496254.main := by
  refine ⟨?_, dualComparison, ?_, ?_⟩
  · intro P Q F G
    refine ⟨⟨fun α β => NatTrans.ext (funext fun _ => Subsingleton.elim _ _)⟩, ?_, ?_⟩
    · rintro ⟨i⟩
      exact CategoryTheory.Functor.ext (F := F) (G := G)
        (fun p => (i.app p).to_eq) (fun _ _ _ => Subsingleton.elim _ _)
    · rintro rfl
      exact ⟨Iso.refl _⟩
  · refine ⟨⟨PartOrd.of ℕ, 0, Nat.zero_le⟩, ?_⟩
    rintro B X Y ⟨e⟩
    obtain ⟨b, _⟩ := B.property
    obtain ⟨n, hn⟩ := pullGreatest b Y.property e
    exact Nat.not_succ_le_self n (hn (Nat.succ n))
  · refine ⟨⟨PartOrd.of ℕᵒᵈ, OrderDual.toDual 0, fun n => Nat.zero_le (OrderDual.ofDual n)⟩, ?_⟩
    rintro Y A B ⟨e⟩
    obtain ⟨y, _⟩ := Y.property
    obtain ⟨n, hn⟩ := pullLeast y B.property e
    exact Nat.not_succ_le_self (OrderDual.ofDual n)
      (hn (OrderDual.toDual (Nat.succ (OrderDual.ofDual n))))
