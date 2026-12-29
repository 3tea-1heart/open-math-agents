import OMAStatements.S_mo_295062
import Mathlib

namespace OMA.P_mo_295062

open OMA.S_mo_295062

variable (C : ExactCat)

@[simp] lemma addZero {A B : C.Obj} (f : C.Hom A B) : C.add f (C.zeroHom A B) = f :=
  (C.add_comm _ _).trans (C.zero_add f)

lemma cols {A D X : C.Obj} (f g : C.Hom (C.biproduct A D) X)
    (hl : C.comp f (C.inl A D) = C.comp g (C.inl A D))
    (hr : C.comp f (C.inr A D) = C.comp g (C.inr A D)) : f = g := by
  rw [← C.comp_id f,← C.comp_id g,← C.biproduct_id]
  simp only [C.comp_add,← C.comp_assoc,hl,hr]

lemma rows {A D X : C.Obj} (f g : C.Hom X (C.biproduct A D))
    (h₁ : C.comp (C.fst A D) f = C.comp (C.fst A D) g)
    (h₂ : C.comp (C.snd A D) f = C.comp (C.snd A D) g) : f = g := by
  rw [← C.id_comp f,← C.id_comp g,← C.biproduct_id]
  simp only [C.add_comp,C.comp_assoc,h₁,h₂]

lemma corner {A D : C.Obj} (h : C.Hom D A) (a : C.Hom A A) (d : C.Hom D D) :
    C.comp (C.fst A D) (C.comp (C.comp (C.add (C.id _) (C.comp (C.inl A D) (C.comp h (C.snd A D))))
      (biproductMap C a d)) (C.inr A D)) = C.comp h d := by
  simp [biproductMap,C.add_comp,C.comp_add,C.comp_assoc,← C.comp_assoc (C.fst A D),← C.comp_assoc (C.snd A D),C.fst_inl,
    C.fst_inr,C.snd_inl,C.snd_inr,C.id_comp,C.comp_id,C.zero_comp,C.comp_zero,C.zero_add]

lemma essential (hs : AllExactSplit C) (E : S2Obj C) :
    Nonempty (S2Iso C (phi2Obj C E.A E.D) E) := by
  obtain ⟨r,s,hri,hps,hrs,hsum⟩ := hs E.i E.p E.exact
  have hpi := C.exact_comp_zero E.exact
  let f := C.add (C.comp E.i (C.fst E.A E.D)) (C.comp s (C.snd E.A E.D))
  obtain ⟨e1,e2⟩ : C.comp f (C.inl _ _) = E.i ∧ C.comp f (C.inr _ _) = s := by
    constructor <;> simp [f,C.add_comp,C.comp_assoc,C.fst_inl,C.fst_inr,C.snd_inl,C.snd_inr,C.comp_id,C.zero_comp,C.zero_add]
  have e3 : C.comp E.p f = C.snd E.A E.D := by
    apply cols C <;> simp [C.comp_assoc,e1,e2,hpi,hps,C.snd_inl,C.snd_inr]
  let j : Iso C (C.biproduct E.A E.D) E.B := ⟨f,C.add (C.comp (C.inl _ _) r) (C.comp (C.inr _ _) E.p),
    by rw [C.comp_add,← C.comp_assoc,← C.comp_assoc,e1,e2,hsum],
    by apply cols C <;> simp [C.add_comp,C.comp_assoc,e1,e2,hri,hps,hrs,hpi,C.id_comp,C.comp_id,C.zero_comp,C.zero_add]⟩
  exact ⟨⟨Iso.refl C _,j,Iso.refl C _,e1.trans (C.comp_id _).symm,e3.trans (C.id_comp _).symm⟩⟩

lemma comparison : Function.Surjective (compK0 C) ∧
    (AllExactSplit C → Function.Bijective (compK0 C)) := by
  have surj : Function.Surjective (compK0 C) := Quot.ind fun p => ⟨k0MonMk C p,rfl⟩
  refine ⟨surj,fun hs => ⟨Function.LeftInverse.injective
    (g := Quot.lift (k0MonMk C) fun _ _ h => Quot.sound ?_) (Quot.ind fun _ => rfl),surj⟩⟩
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | iso h₁ h₂ => exact .iso h₁ h₂
  | cancel => exact .cancel _ _ _
  | add_cong _ _ ih₁ ih₂ => exact ih₁.add_cong ih₂
  | exact i p he =>
    obtain ⟨u⟩ := essential C hs ⟨_,_,_,i,p,he⟩
    exact .iso ⟨u.isoB.symm⟩ ⟨.refl C _⟩

lemma isoExt {A B : C.Obj} (u v : Iso C A B) (h : u.hom = v.hom) : u = v := by
  have hi : u.inv = v.inv := by
    rw [← C.comp_id u.inv,← v.hom_inv,← h,← C.comp_assoc,u.inv_hom,C.id_comp]
  cases u; cases v; congr

lemma sExt {E F : S2Obj C} (u v : S2Iso C E F)
    (ha : u.isoA.hom = v.isoA.hom) (hb : u.isoB.hom = v.isoB.hom)
    (hd : u.isoD.hom = v.isoD.hom) : u = v := by
  cases u; cases v; congr <;> apply isoExt C <;> assumption

lemma observable (f : C.Obj → Nat) (hi : ∀ {A B}, Iso C A B → f A = f B)
    (ha : ∀ A B, f (C.biproduct A B) = f A + f B) {x y} (ne : (f x.1 : Int) - f x.2 ≠ f y.1 - f y.2) :
    k0MonMk C x ≠ k0MonMk C y := by
  have H {x y} (h : MonoidalRel C x y) : (f x.1 : Int) - f x.2 = f y.1 - f y.2 := by
    induction h with
    | iso h₁ h₂ => rw [h₁.elim hi,h₂.elim hi]
    | cancel => simp only [ha]; omega
    | add_cong => simp only [ha] at *; omega
    | _ => omega
  exact fun e => ne (congrArg (Quot.lift (fun p : C.Obj × C.Obj => (f p.1 : Int) - f p.2) fun _ _ => H) e)

lemma f2split : AllExactSplit f2VecCat := by
  intro A B D i p ⟨r,s,hr,hs,hrs,hsum⟩
  refine ⟨r,s,?_,?_,?_,?_⟩ <;> change F2Lin.mk _ _ _ = F2Lin.mk _ _ _ <;> congr <;> funext x
  exacts [hr x,hs x,hrs x,funext (hsum x)]

lemma f2iso {A B : Nat} (e : Iso f2VecCat A B) : A = B :=
  Nat.pow_right_injective (a := 2) le_rfl (by simpa using Fintype.card_congr (⟨e.hom.toFun,e.inv.toFun,
    fun x => congrArg (·.toFun x) e.inv_hom,fun x => congrArg (·.toFun x) e.hom_inv⟩ : (Fin A → Bool) ≃ (Fin B → Bool)))

lemma z4iso {p q : Nat × Nat} (e : Iso z4ModCat p q) : p.1 + p.2 = q.1 + q.2 := by
  have inj : Function.Injective (![0,2] : Fin 2 → Fin 4) := by decide
  have sq : ∀ z : Fin 4, z + z = 0 → ∃ w, ![0,2] w = z := by decide
  have key (p : Nat × Nat) : Nat.card {x : Z4Carrier p // z4Add x x = z4Zero p} = 2 ^ (p.1 + p.2) := by
    refine (Nat.card_eq_of_bijective (fun y : (Fin p.1 → Fin 2) × (Fin p.2 → Fin 2) =>
      (⟨(y.1,![0,2] ∘ y.2),Prod.ext (funext fun i => (by decide : ∀ z : Fin 2, z + z = 0) (y.1 i))
        (funext fun j => (by decide : ∀ z : Fin 2, ![(0 : Fin 4),2] z + ![0,2] z = 0) (y.2 j))⟩ :
        {x : Z4Carrier p // z4Add x x = z4Zero p})) ⟨?_,?_⟩).symm.trans (by simp [pow_add])
    · exact fun a b h => Function.injective_id.prodMap inj.comp_left (congrArg Subtype.val h)
    · intro ⟨x,h⟩
      choose w hw using fun j => sq (x.2 j) (congrFun (congrArg Prod.snd h) j)
      exact ⟨(x.1,w),Subtype.ext (Prod.ext rfl (funext hw))⟩
  have inv {p q} (e : Iso z4ModCat p q) (x) : e.inv.toFun (e.hom.toFun x) = x := congrArg (·.toFun x) e.inv_hom
  have tor {p q : Nat × Nat} (f : Z4Hom p q) (x) (h : z4Add x x = z4Zero p) : z4Add (f.toFun x) (f.toFun x) = z4Zero q := by
    rw [← f.map_add,h,f.map_zero]
  have := Nat.card_congr ((⟨e.hom.toFun,e.inv.toFun,inv e,inv e.symm⟩ : Z4Carrier p ≃ Z4Carrier q).subtypeEquiv
    (q := fun x => z4Add x x = z4Zero q) fun x => ⟨tor e.hom x,fun h => inv e x ▸ tor e.inv _ h⟩)
  rw [key,key] at this
  exact Nat.pow_right_injective le_rfl this

instance (p : Nat × Nat) : Fintype (Z4Carrier p) := by delta Z4Carrier; infer_instance
instance (p : Nat × Nat) : DecidableEq (Z4Carrier p) := by delta Z4Carrier; infer_instance

def inclusion : Z4Hom (1,0) (0,1) := ⟨fun x => id (Fin.elim0,fun _ => ![0,2] (x.1 0)),by decide,by decide⟩

def projection : Z4Hom (0,1) (1,0) := ⟨fun x => id (fun _ => ![0,1,0,1] (x.2 0),Fin.elim0),by decide,by decide⟩

lemma exampleExact : z4ModCat.IsExact inclusion projection := by
  dsimp only [z4ModCat]; decide

end OMA.P_mo_295062

open OMA.S_mo_295062 OMA.P_mo_295062 in
theorem OMA.solution : type_of% @OMA.S_mo_295062.main := by
  refine ⟨fun C => ⟨rfl,fun x y => Quot.induction_on₂ x y fun _ _ => rfl,comparison C⟩,
    fun C => ⟨fun _ _ => rfl,fun _ => rfl,fun A D => ⟨fun _ => rfl,?_,fun h k => ?_,fun u => ?_⟩,essential C⟩,
    ⟨f2split,observable f2VecCat (fun n => n) f2iso (fun _ _ => rfl) (by decide),
      (comparison _).2 f2split,f2VecCat.id _,fun h => ?_⟩,
    fun h => ?_,observable z4ModCat (fun p => p.1 + p.2) z4iso (fun _ _ => add_add_add_comm _ _ _ _) (by decide),
    Quot.sound (ExactRel.exact _ _ exampleExact)⟩
  · apply sExt C <;> simp [shearIso,S2Iso.id,Iso.refl,phi2Obj,C.comp_zero,C.zero_comp]
  · apply sExt C <;> simp [shearIso,S2Iso.comp,Iso.trans,Iso.refl,phi2Obj,C.add_comp,C.comp_add,C.comp_assoc,C.id_comp,C.comp_id,← C.comp_assoc (C.snd A D),C.snd_inl,C.comp_zero,C.zero_comp,C.zero_add,C.add_assoc,C.add_comm]
  · let k (w : S2Iso C (phi2Obj C A D) (phi2Obj C A D)) := C.comp (C.fst A D) (C.comp w.isoB.hom (C.inr A D))
    have e (v w) (hk : k v = k w) (ha : v.isoA.hom = w.isoA.hom) (hd : v.isoD.hom = w.isoD.hom) : v = w :=
      sExt C v w ha (cols C _ _ ((v.comm_left.trans (congrArg _ ha)).trans w.comm_left.symm) (rows C _ _ hk
        ((C.comp_assoc _ _ _).symm.trans ((congrArg (C.comp · _) (v.comm_right.trans ((congrArg (C.comp · _) hd).trans
          w.comm_right.symm))).trans (C.comp_assoc _ _ _))))) hd
    have g (h) : k (S2Iso.comp C (shearIso C A D h) (phi2Iso C (retract2Iso C u))) = C.comp h u.isoD.hom :=
      corner C h _ _
    have cancel (x : C.Hom D A) (d : Iso C D D) : C.comp (C.comp x d.inv) d.hom = x := by
      rw [C.comp_assoc,d.inv_hom,C.comp_id]
    exact ⟨C.comp (k u) u.isoD.inv,e _ _ ((g _).trans (cancel _ u.isoD)).symm (C.id_comp _).symm (C.id_comp _).symm,
      fun h hh => ((congrArg (C.comp · _) ((congrArg k hh).trans (g h))).trans (cancel h u.isoD.symm)).symm⟩
  · cases congrArg (·.isoB.hom.toFun (fun j => j.1 == 1) ⟨0,show 0 < 2 by decide⟩) h
  · obtain ⟨u⟩ := essential z4ModCat h ⟨_,_,_,_,_,exampleExact⟩
    exact absurd (z4iso u.isoB) (by decide)
