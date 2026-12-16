import OMAStatements.S_mo_179798

open OMA.S_mo_179798

namespace OMA

def orderedCat : SmallCat where
  Obj := Nat
  Hom x y := PLift (x ≤ y)
  id _ := ⟨Nat.le_refl _⟩
  comp f g := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

instance orderedThin (X Y : orderedCat.Obj) : Subsingleton (orderedCat.Hom X Y) :=
  inferInstanceAs (Subsingleton (PLift (Nat.le X Y)))

def closureEndo : Endo orderedCat where
  obj X := Nat.max 1 X
  map f := ⟨Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans f.down (Nat.le_max_right _ _)⟩⟩
  map_id X := @Subsingleton.elim _ (orderedThin (Nat.max 1 X) (Nat.max 1 X)) _ _
  map_comp := by
    intro X Y Z f g
    exact @Subsingleton.elim _ (orderedThin (Nat.max 1 X) (Nat.max 1 Z)) _ _

def thinNat {F G : Endo orderedCat}
    (h : ∀ X, Nat.le (F.obj X) (G.obj X)) : NatTrans orderedCat F G where
  app X := ⟨h X⟩
  naturality _ := Subsingleton.elim _ _

def idCo : ComonadOn orderedCat (Endo.id orderedCat) where
  counit := thinNat (fun _ => Nat.le_refl _)
  comul := thinNat (fun _ => Nat.le_refl _)
  left_counit _ := Subsingleton.elim _ _
  right_counit _ := Subsingleton.elim _ _
  coassoc _ := Subsingleton.elim _ _

def closureBic : Bicomodule orderedCat (Endo.id orderedCat) idCo closureEndo where
  coactL := thinNat (fun _ => Nat.le_refl _)
  coactR := thinNat (fun _ => Nat.le_refl _)
  counitL _ := Subsingleton.elim _ _
  counitR _ := Subsingleton.elim _ _
  coassocL _ := Subsingleton.elim _ _
  coassocR _ := Subsingleton.elim _ _
  compat _ := Subsingleton.elim _ _

def thinEqualizer {F G : Endo orderedCat} (a b : NatTrans orderedCat F G) :
    Equalizer orderedCat a b where
  obj := F
  incl := thinNat (fun _ => Nat.le_refl _)
  cond _ := Subsingleton.elim _ _
  lift _ h _ := h
  lift_fac _ _ _ _ := Subsingleton.elim _ _
  lift_uniq _ _ _ _ _ := Subsingleton.elim _ _

def closureInternal : InternalCategory orderedCat where
  ob := Endo.id orderedCat
  obComonad := idCo
  arr := closureEndo
  arrBicom := closureBic
  cotensor := thinEqualizer _ _
  idArr := thinNat (fun X => Nat.le_max_right 1 X)
  compArr := thinNat (fun X => by
    change Nat.max 1 (Nat.max 1 X) ≤ Nat.max 1 X
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_refl _⟩)
  idArr_coactL _ := Subsingleton.elim _ _
  idArr_coactR _ := Subsingleton.elim _ _
  left_id _ _ _ := Subsingleton.elim _ _
  right_id _ _ _ := Subsingleton.elim _ _
  assoc := by intros; apply Subsingleton.elim

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179798.main) := by
  intro h
  obtain ⟨F⟩ := h orderedCat closureInternal
  have bad : 1 ≤ 0 := (F.toComonad.counit.app (0 : Nat)).down
  exact Nat.not_succ_le_zero 0 bad
