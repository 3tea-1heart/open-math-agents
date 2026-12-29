import OMAStatements.S_mo_421886
import Mathlib.Tactic

section

open OMA.S_mo_421886

namespace OMA.P_mo_421886

instance (G : AbGrp) : AddCommGroup G.Carrier :=
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  { add := G.add, zero := G.zero, neg := G.neg, nsmul := nsmulRec, zsmul := zsmulRec,
    add_assoc := G.add_assoc, zero_add := G.zero_add, add_zero := G.add_zero, add_comm := G.add_comm,
    neg_add_cancel := fun a => (G.add_comm _ _).trans (G.add_neg a) }

def ofG (A : Type) [AddCommGroup A] : AbGrp :=
  ⟨A, 0, (· + ·), (- ·), add_assoc, zero_add, add_zero, add_neg_cancel, add_comm⟩

def ab {A B : AbGrp} (g : A.Carrier →+ B.Carrier) : AbHom A B :=
  ⟨g, g.map_add, g.map_zero, g.map_neg⟩

def hm {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  .mk' f.toFun f.map_add

theorem abExt {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

theorem cochExt {A B : CochZ} {f g : CochMap A B} (h : ∀ k x, (f.fn k).toFun x = (g.fn k).toFun x) :
    f = g := by
  cases f; cases g; congr; exact funext fun k => abExt (h k)

theorem abc {A B D : AbGrp} {f : AbHom A B} {g : AbHom B D} :
    IsAbIso f → IsAbIso g → IsAbIso (g.comp f) :=
  fun ⟨f', f1, f2⟩ ⟨g', g1, g2⟩ => ⟨f'.comp g', fun x => (congrArg _ (g1 _)).trans (f1 x),
    fun y => (congrArg _ (f2 _)).trans (g2 y)⟩

theorem isoc {X Y : CochZ} {e : CochMap X Y} (k : Int) : IsIso CochCat e → IsAbIso (e.fn k) :=
  fun ⟨g, h1, h2⟩ => ⟨g.fn k, fun x => congrArg (fun F : CochMap X X => (F.fn k).toFun x) h1,
    fun y => congrArg (fun F : CochMap Y Y => (F.fn k).toFun y) h2⟩

end OMA.P_mo_421886

open OMA.P_mo_421886

theorem OMA.solution : type_of% @OMA.S_mo_421886.main := by
  have cat : ∀ (n : Int) (X : CochZ), IsCatTruncated n X → IsZeroCoch X := fun n X h => by
    have cyc : ∀ p (y : (X.obj p).Carrier), (X.d p).toFun y = 0 → y = 0 := fun p y hy => by
      let K := (hm (X.d p)).ker
      let ι : ∀ j, K →+ (X.obj j).Carrier := Pi.single p K.subtype
      let A : CochZ := ⟨fun _ => ofG K, fun _ => .zero _ _, fun _ _ => rfl⟩
      let F : CochMap (shiftCoch (n + 1) A) X :=
        ⟨fun j => ab (ι j), fun j (z : K) => (ι (j + 1)).map_zero.trans (by
          obtain rfl | hj := eq_or_ne j p
          · simp [ab, ι]
            exact Eq.symm z.2
          · simp [ab, ι, hj]
            exact (X.d j).map_zero.symm)⟩
      have := congrArg (fun G : CochMap _ X => (G.fn p).toFun (⟨y, hy⟩ : K)) (h A (n + 1) (by omega) F)
      simp [ab, ι, F] at this
      exact this
    exact fun m x => cyc m x (cyc _ _ (X.d_sq m x))
  refine ⟨fun C L R hO => ?_, ⟨?_, fun X => ⟨fun h x y => h x y rfl, fun h a b _ => h a b⟩⟩,
    fun n => ⟨?_, fun K => ⟨fun h k hk x => let ⟨_, h1, _⟩ := h k hk; (h1 x).symm.trans (h1 0),
      fun h k hk => ⟨.zero _ _, fun x => (h k hk x).symm, fun _ => rfl⟩⟩⟩,
    cat, fun k hk => ?_, fun n h => one_ne_zero (show (1 : Int) = 0 from cat n _ h 0 (1 : Int))⟩
  · have endo : ∀ {X M Y : C.Obj} (l : C.Hom X M) (r : C.Hom M Y), L l → R r →
        ∀ e, C.comp e l = l → C.comp r e = r → e = C.id M := fun l r hl hr e h1 h2 => by
      obtain ⟨d, -, hd⟩ := hO.lift l r l r hl hr rfl
      exact (hd e h1 h2).trans (hd _ (C.id_comp l) (C.comp_id r)).symm
    refine ⟨fun f => ⟨fun ⟨g, hg1, hg2⟩ => ?_, fun ⟨hl, hr⟩ => ?_⟩, fun g f hf hg => ?_,
      fun g f hf hg => ?_, fun l₁ r₁ l₂ r₂ hl₁ hr₁ hl₂ hr₂ h => ?_, fun T X => ?_⟩
    · obtain ⟨M, l, r, hl, hr, hrl⟩ := hO.factor f
      have he : C.comp l (C.comp g r) = C.id M := endo l r hl hr _
        (by rw [C.assoc, C.assoc, hrl, hg1, C.comp_id]) (by rw [← C.assoc, ← C.assoc, hrl, hg2, C.id_comp])
      rw [← hrl]
      exact ⟨hO.L_comp_iso r l ⟨C.comp l g, by rw [C.assoc]; exact he, by rw [← C.assoc, hrl, hg2]⟩ hl,
        hO.R_iso_comp r l hr ⟨C.comp g r, by rw [C.assoc, hrl, hg1], he⟩⟩
    · obtain ⟨d, h, -⟩ := hO.lift f f _ _ hl hr ((C.comp_id f).trans (C.id_comp f).symm)
      exact ⟨d, h⟩
    · obtain ⟨M, l, r, hl, hr, hrl⟩ := hO.factor (C.comp g f)
      obtain ⟨d, ⟨h1, h2⟩, -⟩ := hO.lift f r l g hf hr hrl
      obtain ⟨e, ⟨h3, h4⟩, -⟩ := hO.lift g r d (C.id _) hg hr (by rw [h2, C.id_comp])
      rw [← hrl]
      exact hO.L_comp_iso r l ⟨e, endo l r hl hr _ (by rw [C.assoc, hrl, ← C.assoc, h3, h1])
        (by rw [← C.assoc, h4, C.id_comp]), h4⟩ hl
    · obtain ⟨M, l, r, hl, hr, hrl⟩ := hO.factor (C.comp g f)
      obtain ⟨d, ⟨h1, h2⟩, -⟩ := hO.lift l g f r hl hg hrl.symm
      obtain ⟨e, ⟨h3, h4⟩, -⟩ := hO.lift l f (C.id _) d hl hf (by rw [C.comp_id, h1])
      rw [← hrl]
      exact hO.R_iso_comp r l hr ⟨e, h3, endo l r hl hr _ (by rw [C.assoc, h3, C.comp_id])
        (by rw [← C.assoc, hrl, C.assoc, h4, h2])⟩
    · obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := hO.lift l₁ r₂ l₂ r₁ hl₁ hr₂ h.symm
      obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := hO.lift l₂ r₁ l₁ r₂ hl₂ hr₁ h
      exact ⟨u, ⟨v, endo l₁ r₁ hl₁ hr₁ _ (by rw [C.assoc, hu1, hv1]) (by rw [← C.assoc, hv2, hu2]),
        endo l₂ r₂ hl₂ hr₂ _ (by rw [C.assoc, hv1, hu1]) (by rw [← C.assoc, hu2, hv2])⟩, hu1, hu2, hu⟩
    · obtain ⟨M, l, r, hl, hr, -⟩ := hO.factor (T.toTerm X)
      obtain rfl := T.toTerm_unique M r
      refine ⟨M, l, hr, fun Y hY f => ?_⟩
      obtain ⟨g, ⟨hg1, -⟩, hg⟩ := hO.lift l (T.toTerm Y) f (T.toTerm M) hl hY
        ((T.toTerm_unique X _).trans (T.toTerm_unique X _).symm)
      exact ⟨g, hg1, fun g' hg' => hg g' hg' (T.toTerm_unique M _)⟩
  · exact ⟨fun {X Y : Type} (f : X → Y) => ⟨↥(Set.range f), Set.rangeFactorization f, Subtype.val, Set.rangeFactorization_surjective,
        fun _ _ => Subtype.ext, rfl⟩,
      fun l r u v hl hr h => ⟨u ∘ Function.surjInv hl,
        ⟨funext fun a => hr _ _ ((congrFun h _).trans
            ((congrArg v (Function.surjInv_eq hl _)).trans (congrFun h a).symm)),
          funext fun b => (congrFun h _).trans (congrArg v (Function.surjInv_eq hl b))⟩,
        fun d h1 _ => funext fun b => (congrArg d (Function.surjInv_eq hl b)).symm.trans (congrFun h1 _)⟩,
      fun e l ⟨g, _, h⟩ hl z => let ⟨a, ha⟩ := hl (g z); ⟨a, (congrArg e ha).trans (congrFun h z)⟩,
      fun r e hr ⟨g, h, _⟩ a b hab => (congrFun h a).symm.trans ((congrArg g (hr _ _ hab)).trans (congrFun h b))⟩
  · refine ⟨fun {X Y : CochZ} (f : CochMap X Y) => ?_,
      fun {A B X Y : CochZ} (l : CochMap A B) (r : CochMap X Y) (u : CochMap A X) (v : CochMap B Y) hl hr h => ?_,
      fun {X Y Z : CochZ} (e : CochMap Y Z) (l : CochMap X Y) he hl k hk => abc (hl k hk) (isoc k he),
      fun {X Y Z : CochZ} (r : CochMap Y Z) (e : CochMap X Y) hr he k hk => abc (isoc k he) (hr k hk)⟩
    · let γ k := (AddMonoidHom.id _).prod (hm (f.fn k))
      let π (k : Int) : (X.obj k).Carrier × (Y.obj k).Carrier →+ (X.obj k).Carrier × (Y.obj k).Carrier :=
        if k ≤ n then (γ k).comp (.fst _ _)
        else (AddMonoidHom.inr _ _).comp (.snd _ _)
      let D k := (hm (X.d k)).prodMap (hm (Y.d k))
      have sq : ∀ (Z : CochZ) j x, hm (Z.d (j + 1)) (hm (Z.d j) x) = 0 := fun Z => Z.d_sq
      have comm : ∀ j x, hm (Y.d j) (hm (f.fn j) x) = hm (f.fn (j + 1)) (hm (X.d j) x) :=
        fun j x => (f.comm j x).symm
      let M : CochZ := ⟨fun k => ofG (π k).range,
        fun k => ab ((π (k + 1)).rangeRestrict.comp ((D k).comp (π k).range.subtype)),
        fun k (p : (π k).range) => Subtype.ext (by
          show π (k + 1 + 1) (D (k + 1) (π (k + 1) (D k p.1))) = 0
          simp only [π, D, γ]
          split_ifs <;> first | omega | simp [sq, comm])⟩
      refine ⟨M, ⟨fun k => ab ((π k).rangeRestrict.comp (γ k)),
          fun k x => Subtype.ext ?_⟩,
        ⟨fun k => ab ((AddMonoidHom.snd _ _).comp (π k).range.subtype), fun k (p : (π k).range) => ?_⟩,
        fun k hk => ⟨ab ((AddMonoidHom.fst _ _).comp (π k).range.subtype), fun x => ?_,
          fun (p : (π k).range) => ?_⟩,
        fun k hk => ⟨ab ((π k).rangeRestrict.comp (AddMonoidHom.inr _ _)), fun (p : (π k).range) => ?_,
          fun y => ?_⟩,
        cochExt fun k x => ?_⟩
      · show π (k + 1) (γ (k + 1) (hm (X.d k) x)) = π (k + 1) (D k (π k (γ k x)))
        simp only [π, D, γ]
        split_ifs <;> first | omega | simp [comm]
      · obtain ⟨_, q, rfl⟩ := p
        show (π (k + 1) (D k (π k q))).2 = hm (Y.d k) (π k q).2
        simp only [π, D, γ]
        split_ifs <;> first | omega | simp [comm]
      · show (π k (γ k x)).1 = x
        simp [π, γ, hk]
      · obtain ⟨_, q, rfl⟩ := p
        exact Subtype.ext (show π k (γ k (π k q).1) = π k q by simp [π, γ, hk])
      · obtain ⟨_, q, rfl⟩ := p
        exact Subtype.ext (show π k (0, (π k q).2) = π k q by simp [π, hk.not_ge])
      · show (π k (0, y)).2 = y
        simp [π, hk.not_ge]
      · show (π k (γ k x)).2 = hm (f.fn k) x
        simp only [π, γ]
        split_ifs <;> rfl
    · have h' : ∀ k a, (r.fn k).toFun ((u.fn k).toFun a) = (v.fn k).toFun ((l.fn k).toFun a) :=
        fun k a => congrArg (fun F : CochMap A Y => (F.fn k).toFun a) h
      have key : ∀ k, ∃ d : AbHom (B.obj k) (X.obj k), (∀ a, d.toFun ((l.fn k).toFun a) = (u.fn k).toFun a) ∧
          ∀ b, (r.fn k).toFun (d.toFun b) = (v.fn k).toFun b := fun k => by
        by_cases hk : k ≤ n
        · obtain ⟨g, g1, g2⟩ := hl k hk
          exact ⟨(u.fn k).comp g, fun a => congrArg _ (g1 a), fun b => (h' _ _).trans (congrArg _ (g2 b))⟩
        · obtain ⟨g, g1, g2⟩ := hr k (by omega)
          exact ⟨g.comp (v.fn k), fun a => (congrArg _ (h' _ _).symm).trans (g1 _), fun b => g2 _⟩
      choose D hD1 hD2 using key
      have uniq : ∀ i j, i ≤ j → ∀ s t : (B.obj i).Carrier → (X.obj j).Carrier,
          (∀ a, s ((l.fn i).toFun a) = t ((l.fn i).toFun a)) →
          (∀ b, (r.fn j).toFun (s b) = (r.fn j).toFun (t b)) → ∀ b, s b = t b := fun i j _ s t h1 h2 b => by
        by_cases hi : i ≤ n
        · obtain ⟨g, -, g2⟩ := hl i hi
          rw [← g2 b]; exact h1 _
        · obtain ⟨g, g1, -⟩ := hr j (by omega)
          exact Function.LeftInverse.injective g1 (h2 b)
      refine ⟨⟨D, fun k => uniq k (k + 1) (by omega) _ _ (fun a => ?_) fun b => ?_⟩,
        ⟨cochExt hD1, cochExt hD2⟩, fun (d : CochMap B X) h1 h2 => cochExt fun k =>
          uniq k k le_rfl _ _ (fun a => ?_) fun b => ?_⟩
      · rw [← l.comm, hD1, hD1, u.comm]
      · rw [hD2, v.comm, r.comm, hD2]
      · exact (congrArg (fun F : CochMap A X => (F.fn k).toFun a) h1).trans (hD1 k a).symm
      · exact (congrArg (fun F : CochMap B Y => (F.fn k).toFun b) h2).trans (hD2 k b).symm
  · have : Subsingleton (intAtZero.obj k).Carrier :=
      (show intAtZero.obj k = zeroAb from if_neg (by omega)) ▸ inferInstanceAs (Subsingleton PUnit)
    exact ⟨.zero _ _, fun x => Subsingleton.elim _ _, fun _ => rfl⟩

end
