import OMAStatements.S_mo_469786
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_469786

theorem w3_lc_ext {X : TopSpace} {f g : LocConst X} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

def w3phi {S T : DirSystem} (f : S.dir.Idx → T.dir.Idx) (g : ∀ i, S.obj i → T.obj (f i))
    (c : ∀ {i j} (h : S.dir.le i j) x, dirLimMk T (f i) (g i x) = dirLimMk T (f j) (g j (S.map h x))) :
    DirectLimit S → DirectLimit T :=
  Quot.lift (fun p => dirLimMk T (f p.1) (g p.1 p.2)) fun _ _ ⟨_, h1, h2, e⟩ =>
    (c h1 _).trans (e ▸ (c h2 _).symm)

theorem w3_inj (X : TopSpace) (A : X.Carrier → Prop) :
    Function.Injective (tautnessMap h0Functor X A) := by
  rintro ⟨U, u⟩ ⟨V, v⟩ h
  choose Wu hWu using u.isOpen_fiber
  choose Wv hWv using v.isOpen_fiber
  exact Quot.sound ⟨⟨fun x => (U.set x ∧ V.set x) ∧ ∃ m, Wu m x ∧ Wv m x,
    X.isOpen_inter (X.isOpen_inter U.isOpen V.isOpen)
      (X.isOpen_sUnion _ fun m => X.isOpen_inter (hWu m).1 (hWv m).1),
    fun x hx => ⟨⟨U.superset x hx, V.superset x hx⟩, _, ((hWu _).2 ⟨x, U.superset x hx⟩).1 rfl,
      ((hWv _).2 ⟨x, V.superset x hx⟩).1 (congrFun (congrArg LocConst.toFun h) ⟨x, hx⟩).symm⟩⟩,
    fun _ h => h.1.1, fun _ h => h.1.2,
    w3_lc_ext fun ⟨x, ⟨a, b⟩, m, c, d⟩ => (((hWu m).2 ⟨x, a⟩).2 c).trans (((hWv m).2 ⟨x, b⟩).2 d).symm⟩

theorem w3_surj (X : TopSpace) (A : X.Carrier → Prop) (hs : FiberSeparable X A) :
    Function.Surjective (tautnessMap h0Functor X A) := fun f => by
  obtain ⟨sep, hop, hsep⟩ := hs f
  exact ⟨dirLimMk _ ⟨_, X.isOpen_sUnion _ hop, fun x hx => ⟨_, hsep ⟨x, hx⟩⟩⟩
    ⟨fun y => (sep y.1).getD 0, fun m => ⟨_, hop m, fun ⟨y, m', hm'⟩ => by simp [hm']⟩⟩,
    w3_lc_ext fun a => congrArg (Option.getD · 0) (hsep a)⟩

def w3c {α : Type} (m : Int) : LocConst (discreteTop α) := ⟨fun _ => m, fun _ => trivial⟩

def w3ev : DirectLimit (applyFunctor h0Functor tailInvSystem) → Prop :=
  Quot.lift (fun p => ∀ᶠ k in Filter.atTop, ∀ h : Nat.le p.1 k, p.2.toFun ⟨k, h⟩ = 0)
    fun _ _ ⟨k, _, _, e⟩ => propext <| Filter.eventually_congr <|
      (Filter.eventually_ge_atTop (α := Nat) k).mono fun t ht => by
        have e' := congrFun (congrArg LocConst.toFun e) ⟨t, ht⟩
        exact ⟨fun a _ => e'.symm.trans (a _), fun a _ => e'.trans (a _)⟩

theorem w3_tail_ne : dirLimMk (applyFunctor h0Functor tailInvSystem) (0 : Nat) (w3c 0) ≠
    dirLimMk (applyFunctor h0Functor tailInvSystem) (0 : Nat) (w3c 1) := fun h => by
  obtain ⟨N, hN⟩ := ((congrArg w3ev h).mp (.of_forall fun _ _ => rfl)).exists
  exact one_ne_zero (hN (Nat.zero_le N))

theorem w3_tail_empty (s : (invLimitTop tailInvSystem).Carrier) : False :=
  Nat.not_succ_le_self _ ((s.1 ((s.1 (0 : Nat)).1 + 1)).2.trans
    (congrArg Subtype.val (s.2 (Nat.zero_le _))).le)

def w3pt (c : Fin 2) : (invLimitTop constFin2InvSystem).Carrier := ⟨fun _ => c, fun _ => rfl⟩

def w3homeo (X : TopSpace) (A : X.Carrier → Prop) (hR : RegularClosed X A) :
    Homeo (subspaceTop X A) (invLimitTop (closedNbhdSystem X A)) where
  toMap :=
    { toFun := fun a => ⟨fun C : ClosedNbhd X A =>
        ⟨a.1, C.interior_disjoint_compl a.1 (C.superset_interior a.1 a.2)⟩, fun _ => rfl⟩
      isOpen_preimage := fun {U} hU => by
        refine ⟨fun x => ∃ p : { p : ClosedNbhd X A × (X.Carrier → Prop) // X.IsOpen p.2 ∧
            ∀ t : (invLimitTop (closedNbhdSystem X A)).Carrier, p.2 (t.1 p.1).1 → U t }, p.1.2 x,
          X.isOpen_sUnion _ fun p => p.2.1, fun a => ⟨fun ha => ?_, fun ⟨p, h⟩ => p.2.2 _ h⟩⟩
        obtain ⟨i, V, ⟨W, hW, hVW⟩, hVs, hsub⟩ := hU _ ha
        exact ⟨⟨(i, W), hW, fun t ht => hsub t ((hVW _).2 ht)⟩, (hVW _).1 hVs⟩ }
  invMap :=
    { toFun := fun s => ⟨(s.1 (closedNbhdSystem X A).dir.base).1, hR.inter_eq _ fun C =>
        congrArg Subtype.val (s.2 (i := (closedNbhdSystem X A).dir.base) (j := C) fun _ _ h => h) ▸
          (s.1 C).2⟩
      isOpen_preimage := fun ⟨W0, hW0, hVW⟩ _ hs =>
        ⟨(closedNbhdSystem X A).dir.base, fun y => W0 y.1, ⟨W0, hW0, fun _ => Iff.rfl⟩,
          (hVW _).1 hs, fun _ ht => (hVW _).2 ht⟩ }
  left_inv _ := rfl
  right_inv s := Subtype.ext <| funext fun C => Subtype.ext
    (congrArg Subtype.val (s.2 (i := (closedNbhdSystem X A).dir.base) (j := C) fun _ _ h => h)).symm

def w3int (X : TopSpace) (A : X.Carrier → Prop) (C : ClosedNbhd X A) : OpenNbhd X A :=
  ⟨C.interior, C.interior_open, C.superset_interior⟩

def w3Psi (F : ContraFunctor) (X : TopSpace) (A : X.Carrier → Prop) :
    DirectLimit (applyFunctor F (closedNbhdSystem X A)) →
      DirectLimit (applyFunctor F (openNbhdSystem X A)) :=
  w3phi (w3int X A) (fun C : ClosedNbhd X A => F.map (subspaceIncl C.interior_disjoint_compl))
    fun {i j} h x => by
      obtain ⟨k, a, b⟩ := (openNbhdSystem X A).dir.directed (w3int X A i) (w3int X A j)
      exact Quot.sound ⟨k, a, b, (F.map_comp _ _ _).symm.trans
        (.symm <| (congrArg _ (F.map_comp _ _ _).symm).trans (F.map_comp _ _ _).symm)⟩

theorem w3_part1b (X : TopSpace) (A : X.Carrier → Prop) (hR : RegularClosed X A)
    (F : ContraFunctor) (hc : IsContinuousAt F (closedNbhdSystem X A)) : IsTautAt F X A := by
  let e := w3homeo X A hR
  have hb : Function.Bijective (F.map e.toMap) :=
    Function.bijective_iff_has_inverse.2 ⟨F.map e.invMap,
      fun y => by rw [← F.map_comp, F.map_congr _ (.id _) e.right_inv, F.map_id],
      fun y => by rw [← F.map_comp, F.map_congr _ (.id _) e.left_inv, F.map_id]⟩
  have hT : tautnessMap F X A ∘ w3Psi F X A = F.map e.toMap ∘ continuityMap F (closedNbhdSystem X A) :=
    funext <| Quot.ind fun p => (F.map_comp _ _ _).symm.trans (.symm (F.map_comp _ _ _).symm)
  have hP : Function.Surjective (w3Psi F X A) := Quot.ind fun ⟨U, u⟩ => by
    obtain ⟨C, hC⟩ := hR.closed_nbhd_cofinal U
    exact ⟨dirLimMk _ C (F.map (subspaceIncl hC) u), Quot.sound ⟨w3int X A C, fun _ h => h,
      fun x hx => hC x (C.interior_disjoint_compl x hx),
      (congrArg _ (F.map_comp _ _ _).symm).trans (F.map_comp _ _ _).symm⟩⟩
  have hRb := hb.comp hc
  rw [← hT] at hRb
  exact ⟨hRb.1.of_comp_right hP, hRb.2.of_comp⟩

end OMA.S_mo_469786

theorem OMA.solution : type_of% @OMA.S_mo_469786.main := by
  open OMA.S_mo_469786 in
  exact ⟨fun X A hR => ⟨⟨w3homeo X A hR⟩, w3_part1b X A hR⟩,
    fun S T C => ⟨⟨w3phi C.toIdx C.toMap fun h x => Quot.sound (C.to_compat h x),
      w3phi C.invIdx C.invMap fun h x => Quot.sound (C.inv_compat h x),
      Quot.ind fun _ => Quot.sound (C.left_cofinal _ _), Quot.ind fun _ => Quot.sound (C.right_cofinal _ _)⟩⟩,
    fun X A => ⟨w3_inj X A, fun hs => ⟨w3_inj X A, w3_surj X A hs⟩⟩,
    ⟨fun _ A => ⟨w3_inj _ A, w3_surj _ A fun f => by
        classical exact ⟨fun x => if h : A x then some (f.toFun ⟨x, h⟩) else none, fun _ => trivial,
          fun x => dif_pos x.2⟩⟩,
      w3_tail_empty, ⟨_, _, w3_tail_ne⟩,
      fun hc => w3_tail_ne (hc.1 (w3_lc_ext fun x => (w3_tail_empty x).elim))⟩,
    ⟨⟨Quot.ind fun ⟨i, f⟩ => Quot.ind fun ⟨j, g⟩ h => Quot.sound ⟨(max (i : Nat) j : Nat),
        Nat.le_max_left _ _, Nat.le_max_right _ _, w3_lc_ext fun c => congrArg (LocConst.toFun · (w3pt c)) h⟩,
      fun hh => ⟨dirLimMk _ (0 : Nat) ⟨fun c => hh.toFun (w3pt c), fun _ => trivial⟩,
        w3_lc_ext fun s => congrArg hh.toFun
          (Subtype.ext (funext fun n => (s.2 (i := (0 : Nat)) (Nat.zero_le n)).symm))⟩⟩,
      dirLimMk _ (0 : Nat) (w3c 0), dirLimMk _ (0 : Nat) (w3c 1), fun h =>
        zero_ne_one (congrArg (fun q => (continuityMap h0Functor constFin2InvSystem q).toFun (w3pt 0)) h)⟩⟩
