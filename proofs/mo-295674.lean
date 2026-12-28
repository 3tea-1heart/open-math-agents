import OMAStatements.S_mo_295674

/-!
# Proof for MathOverflow #295674: (Co)Monad Extension of Lawvere Theories and the Tails Bimonad

All four parts of `OMA.S_mo_295674.main`: the nullary obstruction, the bijection
`CoendCounit L ≃ LawvereCounit L`, the comonad induced by a `LawvereComonadTheory L`, and the
NonEmptyList / Tails bimonad, whose co-substitution is the canonical representative of `tails w`.
-/

namespace OMA.S_mo_295674_Proof

open OMA.S_mo_295674

/-! ### Counits -/

def coendCounitEquiv (L : FinArityFamily) : CoendCounit L ≃ LawvereCounit L where
  toFun E :=
    { sel := fun α => E.app (Quot.mk _ ⟨_, α, id⟩)
      sel_nat := fun σ α =>
        (congrArg E.app (Quot.sound (.step σ α id))).trans (E.nat σ (Quot.mk _ ⟨_, α, id⟩)) }
  invFun e :=
    { app := Quot.lift (fun r => r.args (e.sel r.oper))
        fun _ _ ⟨σ, α, v⟩ => congrArg v (e.sel_nat σ α)
      nat := fun _ => Quot.ind fun _ => rfl }
  left_inv := fun ⟨_, nat⟩ => by
    dsimp only
    congr
    funext _ x
    induction x using Quot.ind with
    | _ r => exact (nat r.args (Quot.mk _ ⟨_, r.oper, id⟩)).symm
  right_inv _ := rfl

/-! ### A Lawvere comonad theory gives a comonad -/

def comonadOfLawvereTheory (L : FinArityFamily) (T : LawvereComonadTheory L) :
    SetComonad (coendFunctor L) where
  eps := ((coendCounitEquiv L).symm T.1).app
  delta := Quot.lift
    (fun r => Quot.mk _ ⟨_, T.coOuter r.oper, fun i => Quot.mk _ ⟨_, T.coInner r.oper i, r.args⟩⟩)
    fun _ _ ⟨σ, α, v⟩ => congrArg (coendMap L (coendMap L v)) (T.coSubst_nat σ α)
  eps_nat := ((coendCounitEquiv L).symm T.1).nat
  delta_nat _ := Quot.ind fun _ => rfl
  left_counit := Quot.ind fun r => congrArg (coendMap L r.args) (T.left_counit_law r.oper)
  right_counit := Quot.ind fun r => congrArg (coendMap L r.args) (T.right_counit_law r.oper)
  coassoc := Quot.ind fun r =>
    congrArg (coendMap L (coendMap L (coendMap L r.args))) (T.coassoc_law r.oper)

/-! ### The NonEmptyList / Tails bimonad -/

variable {α β : Type 0}

def neListComonad : SetComonad neListFunctor := by
  refine ⟨NEList.head, NEList.tails, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    rename_i x <;> obtain ⟨h, t⟩ := x <;> induction t generalizing h <;>
    simp_all [neListFunctor, NEList.tails, NEList.map]

def neListMonad : SetMonad neListFunctor := by
  refine ⟨NEList.singleton, NEList.join, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    dsimp only [neListFunctor] at * <;>
    simp [NEList.map, NEList.join, NEList.singleton, List.map_flatMap, List.flatMap_map,
      List.flatMap_assoc] <;> rfl

private lemma neList_map_comp {γ : Type 0} (f : α → β) (g : β → γ) (xs : NEList α) :
    NEList.map (g ∘ f) xs = NEList.map g (NEList.map f xs) := by
  simp [NEList.map]

private lemma neList_map_inj {f : α → β} (hf : Function.Injective f) :
    Function.Injective (NEList.map f) := fun ⟨_, _⟩ ⟨_, _⟩ h => by
  obtain ⟨h₁, h₂⟩ := NEList.mk.inj h
  exact congr (congrArg NEList.mk (hf h₁)) ((List.map_inj_right fun _ _ => (hf ·)).1 h₂)

private def neRange (n : Nat) : NEList (Fin (n + 1)) := ⟨0, (List.finRange (n + 1)).tail⟩

private lemma neList_map_get_comp (f : α → β) (xs : NEList α) {k : Nat} (hk : xs.tail.length = k) :
    NEList.map (fun i : Fin (k + 1) => f ((xs.head :: xs.tail).get (i.cast (by simp [hk]))))
      (neRange k) = NEList.map f xs :=
  congrArg (NEList.mk _) (List.ext_getElem (by simp [neRange, hk]) (by simp [neRange]))

/-- Canonical representative of a nonempty list. -/
private def canon (xs : NEList α) : CoendRaw semigroupFamily α :=
  ⟨_, neRange xs.tail.length, fun i => (xs.head :: xs.tail).get (i.cast (by simp))⟩

def coendSemigroupEquiv (X : Type 0) : CoendObj semigroupFamily X ≃ NEList X where
  toFun := Quot.lift (fun r => NEList.map r.args r.oper)
    fun _ _ ⟨σ, a, v⟩ => (neList_map_comp σ v a).symm
  invFun xs := Quot.mk _ (canon xs)
  left_inv := Quot.ind fun ⟨n, w, v⟩ => by
    show Quot.mk _ (canon (NEList.map v w)) = _
    have h : (NEList.tail w).length = (NEList.map v w).tail.length := (List.length_map ..).symm
    let σ := fun i : Fin ((NEList.map v w).tail.length + 1) =>
      (NEList.head w :: NEList.tail w).get (i.cast (congrArg Nat.succ h.symm))
    have e : (canon (NEList.map v w)).3 = v ∘ σ :=
      funext fun _ => List.getElem_map v (l := NEList.head w :: NEList.tail w)
    exact (congrArg (fun a => Quot.mk (CoendRel semigroupFamily X) ⟨_, neRange _, a⟩) e).trans
      ((Quot.sound (.step (L := semigroupFamily) σ (neRange _) v)).symm.trans
      (congrArg (fun u => Quot.mk (CoendRel semigroupFamily X) ⟨n, u, v⟩)
        ((neList_map_get_comp id w h).trans (neListFunctor.map_id w))))
  right_inv xs := (neList_map_get_comp id xs rfl).trans (neListFunctor.map_id xs)

private def emb {n : Nat} (u : NEList (Fin n)) : CoendObj semigroupFamily (Fin n) :=
  Quot.mk _ ⟨n, u, id⟩

private def dbl {n : Nat} (u : NEList (Fin n)) :=
  coendMap semigroupFamily emb (Quot.mk _ (canon (NEList.tails u)))

def semigroupComonadTheory : LawvereComonadTheory semigroupFamily where
  sel w := NEList.head w
  sel_nat _ _ := rfl
  coArity w := (canon (NEList.tails w)).1
  coOuter w := (canon (NEList.tails w)).2
  coInner w := (canon (NEList.tails w)).3
  coSubst_nat σ w := (coendSemigroupEquiv _).injective <|
    (neList_map_get_comp emb (NEList.tails (NEList.map σ w)) rfl).trans <|
    (congrArg (NEList.map emb) (neListComonad.delta_nat σ w)).trans <|
    (neList_map_comp (NEList.map σ) emb _).symm.trans <|
    (congrArg (NEList.map · _)
      (funext fun u => Quot.sound (.step (L := semigroupFamily) σ u id))).trans
    (neList_map_get_comp (fun u => Quot.mk (CoendRel semigroupFamily _) ⟨_, u, σ⟩)
      (NEList.tails w) rfl).symm
  left_counit_law w := congrArg emb (neListComonad.left_counit w)
  right_counit_law w := (coendSemigroupEquiv _).injective <|
    (neList_map_get_comp NEList.head (NEList.tails w) rfl).trans <|
    (neListComonad.right_counit w).trans (neListFunctor.map_id w).symm
  coassoc_law w := (coendSemigroupEquiv _).injective <|
    neList_map_inj (coendSemigroupEquiv _).injective <|
    (congrArg (NEList.map _) (neList_map_get_comp
      (fun u => Quot.mk (CoendRel semigroupFamily _) ⟨_, u, emb ∘ (canon (NEList.tails w)).3⟩)
      (NEList.tails (neRange _)) rfl)).trans <|
    (neList_map_comp _ _ _).symm.trans <|
    (neListComonad.delta_nat (emb ∘ (canon (NEList.tails w)).3) (neRange _)).symm.trans <|
    (congrArg NEList.tails (neList_map_get_comp emb (NEList.tails w) rfl)).trans <|
    (neListComonad.delta_nat emb _).trans <|
    (congrArg (NEList.map (NEList.map emb)) (neListComonad.coassoc w)).trans <|
    (neList_map_comp NEList.tails _ _).symm.trans <|
    (congrArg (NEList.map · _)
      (funext fun u => (neList_map_get_comp emb (NEList.tails u) rfl).symm)).trans <|
    (neList_map_comp dbl (coendSemigroupEquiv _) _).trans
    (congrArg (NEList.map _) (neList_map_get_comp dbl (NEList.tails w) rfl)).symm

end OMA.S_mo_295674_Proof

theorem OMA.solution : type_of% @OMA.S_mo_295674.main :=
  ⟨⟨fun _ ⟨C⟩ => ⟨fun x => (C.eps x).elim⟩, ⟨fun C => (C.eps ([] : List PEmpty)).elim⟩⟩,
   fun L => ⟨⟨OMA.S_mo_295674_Proof.coendCounitEquiv L⟩,
     fun ⟨E⟩ => ⟨fun α => ((OMA.S_mo_295674_Proof.coendCounitEquiv L E).sel α).elim0⟩⟩,
   fun L T => ⟨OMA.S_mo_295674_Proof.comonadOfLawvereTheory L T⟩,
   ⟨OMA.S_mo_295674_Proof.semigroupComonadTheory⟩,
   fun X => ⟨OMA.S_mo_295674_Proof.coendSemigroupEquiv X⟩,
   ⟨OMA.S_mo_295674_Proof.neListMonad⟩,
   ⟨OMA.S_mo_295674_Proof.neListComonad⟩,
   fun _ => rfl, fun x => OMA.S_mo_295674.NEList.tails.eq_1 x, fun _ => rfl,
   fun ⟨h, t⟩ ys => by
     induction t generalizing h <;> simp_all [OMA.S_mo_295674.NEList.append,
       OMA.S_mo_295674.NEList.tails, OMA.S_mo_295674.NEList.map]⟩
