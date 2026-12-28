import OMAStatements.S_mo_496693
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

namespace OMA.Mo496693
open OMA.S_mo_496693
universe u

variable {C D : PreaddCat.{u}}

local instance homGroup {X Y : C.Obj} : AddCommGroup (C.Hom X Y) :=
  { @AddGroup.ofLeftAxioms _ ⟨C.add⟩ ⟨C.neg⟩ ⟨C.zero X Y⟩ C.add_assoc C.zero_add C.neg_add_cancel with
    add_comm := C.add_comm }

private def q0 {X Y Z : C.Obj} (g : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (C.comp · g) (C.add_comp · · g)

private def q1 {X Y Z : C.Obj} (f : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (C.comp f) (C.comp_add f)

private theorem q2 {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (0 : C.Hom X Y) g = 0 := (q0 g).map_zero
private theorem q3 {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (0 : C.Hom Y Z) = 0 := (q1 f).map_zero
private theorem q4 {X Y : C.Obj} : C.zero X Y = 0 := rfl
private theorem q6 {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (-f) g = -(C.comp f g) := (q0 g).map_neg f
private theorem q7 {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (-g) = -(C.comp f g) := (q1 f).map_neg g
private theorem q8 {X Y Z : C.Obj} (f f' : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (f + f') g = C.comp f g + C.comp f' g := C.add_comp f f' g
private theorem q9 {X Y Z : C.Obj} (f : C.Hom X Y) (g g' : C.Hom Y Z) :
    C.comp f (g + g') = C.comp f g + C.comp f g' := C.comp_add f g g'

private theorem q10 (T : AddFunctor C D) (X Y : C.Obj) :
    T.map (C.zero X Y) = D.zero (T.obj X) (T.obj Y) :=
  (AddMonoidHom.mk' (@T.map X Y) T.map_add).map_zero

private theorem q11 {A B M T : C.Obj} (b : Biproduct C A B M) (f g : C.Hom M T)
    (hl : C.comp b.inl f = C.comp b.inl g) (hr : C.comp b.inr f = C.comp b.inr g) : f = g := by
  have ht : C.comp b.fst b.inl + C.comp b.snd b.inr = C.id M := b.total
  rw [← C.id_comp f, ← C.id_comp g, ← ht]
  simp only [q8, C.comp_assoc, hl, hr]

private theorem q37 {A B M T : C.Obj} (b : Biproduct C A B M) (f g : C.Hom T M)
    (hl : C.comp f b.fst = C.comp g b.fst) (hr : C.comp f b.snd = C.comp g b.snd) : f = g := by
  have ht : C.comp b.fst b.inl + C.comp b.snd b.inr = C.id M := b.total
  rw [← C.comp_id f, ← C.comp_id g, ← ht]
  simp only [q9, ← C.comp_assoc, hl, hr]

private theorem q13 {P A : CochainComplex C} {f : ChainMap P A}
    (H : ChainHomotopy f (zeroChainMap P A)) {i j k : Int}
    (h : i + 1 = j) (h' : j + 1 = k) :
    C.comp (H.h h) (A.d h) + C.comp (P.d h') (H.h h') = f.f j :=
  (H.homotopy h h').trans (sub_zero (f.f j))

private def q14 {P A : CochainComplex C} {f : ChainMap P A}
    (b : ∀ {i j : Int}, i + 1 = j → C.Hom (P.obj j) (A.obj i))
    (hb : ∀ {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k),
      C.comp (b h) (A.d h) + C.comp (P.d h') (b h') = f.f j) :
    ChainHomotopy f (zeroChainMap P A) :=
  ⟨b, fun h h' => (hb h h').trans (sub_zero _).symm⟩

private theorem q15 {A : CochainComplex C} (ha : IsAcyclic C A)
    {Q : C.Obj} (hq : IsProjective C Q) {i j k : Int}
    (h : i + 1 = j) (h' : j + 1 = k) (r : C.Hom Q (A.obj j))
    (hr : C.comp r (A.d h') = 0) : ∃ t : C.Hom Q (A.obj i), C.comp t (A.d h) = r := by
  obtain ⟨Z, ι, p, hk, hp, hd⟩ := ha h h'
  obtain ⟨v, hv, _⟩ := hk.2 r hr
  obtain ⟨t, ht⟩ := hq p hp v
  exact ⟨t, by rw [← hd, ← C.comp_assoc, ht, hv]⟩

private theorem q16 {P : CochainComplex C} (S : SemiProjFiltration C P) :
    IsKProjective C P := by
  intro A ha f
  let fS (n : Nat) := compChainMap (S.toP n) f
  let H (n : Nat) := ChainHomotopy (fS n) (zeroChainMap (S.F n) A)
  have fcomm (n : Nat) (i : Int) :
      C.comp ((S.step n).f i) ((fS (n+1)).f i) = (fS n).f i :=
    (C.comp_assoc _ _ _).symm.trans (congrArg (C.comp · _) ((S.exhaustive i).comm n))
  have base : H 0 := by
    apply q14 (fun _ => 0)
    intro i j k h h'
    rw [q2, q3, add_zero, ← C.id_comp ((fS 0).f j), S.base_zero, q4, q2]
  have extend (n : Nat) (old : H n) :
      ∃ next : H (n+1), ∀ {i j : Int} (h : i + 1 = j),
        C.comp ((S.step n).f j) (next.h h) = old.h h := by
    let B := S.F (n+1)
    let b := S.split n
    let a {i j : Int} (h : i + 1 = j) := C.comp (b j).fst (old.h h)
    have la {i j : Int} (h : i + 1 = j) : C.comp (b j).inl (a h) = old.h h := by
      dsimp only [a]
      rw [← C.comp_assoc, (b j).inl_fst, C.id_comp]
    have ld {i j : Int} (h : i + 1 = j) :
        C.comp (b i).inl (B.d h) = C.comp ((S.F n).d h) (b j).inl := by
      simpa only [b, B, S.split_inl] using (S.step n).comm h
    have zd {i j : Int} (h : i + 1 = j) : C.comp (B.d h) (b j).snd = 0 := by
      apply q11 (b i)
      · rw [← C.comp_assoc, ld h, C.comp_assoc, (b j).inl_snd, q4, q3, q3]
      · rw [q3]
        exact S.diff_quot_zero n h
    -- The defect of the extended homotopy factors through the projective complement.
    let r {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :=
      (fS (n+1)).f j + -(C.comp (a h) (A.d h) + C.comp (B.d h') (a h'))
    have lr {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) : C.comp (b j).inl (r h h') = 0 := by
      dsimp only [r]
      simp only [q9, q7, ← C.comp_assoc, la, ld]
      rw [C.comp_assoc ((S.F n).d h'), la, q13 old h h', S.split_inl, fcomm n j, add_neg_cancel]
    have rs {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
        r h h' = C.comp (b j).snd (C.comp (b j).inr (r h h')) := by
      apply q11 (b j)
      · rw [lr, ← C.comp_assoc, (b j).inl_snd, q4, q2]
      · rw [← C.comp_assoc (b j).inr, (b j).inr_snd, C.id_comp]
    have rr {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) : C.comp (r h h') (A.d h') = 0 := by
      have dr : C.comp (r h h') (A.d h') = C.comp (B.d h') (r h' rfl) := by
        dsimp only [r]
        simp only [q8, q6, q9, q7, C.comp_assoc]
        rw [(fS (n+1)).comm h', A.d_comp_d, q4, q3, zero_add, ← C.comp_assoc (B.d h') (B.d _),
          B.d_comp_d, q4, q2, add_zero]
      rw [dr, rs, ← C.comp_assoc, zd, q2]
    have lifts (i j : Int) (h : i + 1 = j) :
        ∃ t : C.Hom (S.Q n j) (A.obj i), C.comp t (A.d h) = C.comp (b j).inr (r h rfl) :=
      q15 ha (S.Q_proj n j) h rfl _ (by rw [C.comp_assoc, rr, q3])
    choose t ht using lifts
    refine ⟨q14 (fun {_ j} h => a h + C.comp (b j).snd (t _ _ h)) (fun {_ j _} h h' => ?_),
      fun h => ?_⟩
    · subst h'
      rw [q8, q9, ← C.comp_assoc (B.d _) (b _).snd, zd, q2, add_zero, C.comp_assoc (b j).snd, ht, ← rs]
      dsimp only [r, B]
      abel
    · dsimp only [q14]
      rw [← S.split_inl, q9, la, ← C.comp_assoc, (b _).inl_snd, q4, q2, add_zero]
  -- Descend the compatible homotopies along the degreewise colimits.
  choose next hnext using extend
  let allH : (n : Nat) → H n := Nat.rec base next
  choose v hv using fun i j (h : i + 1 = j) =>
    (S.exhaustive j).exists_desc (fun n => (allH n).h h) fun n => hnext n (allH n) h
  refine ⟨q14 (v _ _) fun {_ j _} h h' => (S.exhaustive j).uniq fun n => ?_⟩
  rw [q9, ← C.comp_assoc, hv, ← C.comp_assoc, (S.toP n).comm h', C.comp_assoc, hv]
  exact q13 (allH n) h h'

private def q17 (T : AddFunctor C D) {U V : CochainComplex C} (f : ChainMap U V) :
    ChainMap (mapComplex T U) (mapComplex T V) :=
  ⟨fun k => T.map (f.f k), fun h =>
    (T.map_comp _ _).symm.trans ((congrArg _ (f.comm h)).trans (T.map_comp _ _))⟩

private def q18 (T : AddFunctor C D) {U V W : C.Obj} (b : Biproduct C U V W) :
    Biproduct D (T.obj U) (T.obj V) (T.obj W) := by
  refine ⟨T.map b.inl, T.map b.inr, T.map b.fst, T.map b.snd, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← T.map_comp, ← T.map_add, b.inl_fst, b.inr_snd, b.inl_snd, b.inr_fst, b.total,
      T.map_id, q10]

private def q19 (T : AddFunctor C D) (hc : PreservesSeqColimits T)
    (hp : ∀ Q : C.Obj, IsProjective C Q → IsProjective D (T.obj Q))
    {P : CochainComplex C} (S : SemiProjFiltration C P) :
    SemiProjFiltration D (mapComplex T P) where
  F n := mapComplex T (S.F n)
  step n := q17 T (S.step n)
  toP n := q17 T (S.toP n)
  base_zero k := (T.map_id _).symm.trans ((congrArg _ (S.base_zero k)).trans (q10 T _ _))
  exhaustive k := hc _ _ _ (S.exhaustive k)
  Q n k := T.obj (S.Q n k)
  Q_proj n k := hp _ (S.Q_proj n k)
  split n k := q18 T (S.split n k)
  split_inl n k := congrArg (fun f => T.map f) (S.split_inl n k)
  diff_quot_zero n {i j} h := by
    change D.comp (T.map _) (D.comp (T.map _) (T.map _)) = _
    rw [← T.map_comp, ← T.map_comp, S.diff_quot_zero, q10]

private theorem q20 {U V W T : C.Obj} (b : Biproduct C U V W)
    (x : C.Hom T U) (y : C.Hom T V) :
    C.comp (C.comp x b.inl + C.comp y b.inr) b.fst = x := by
  rw [q8, C.comp_assoc, C.comp_assoc, b.inl_fst, b.inr_fst, C.comp_id, q4, q3, add_zero]

private theorem q21 {U V W T : C.Obj} (b : Biproduct C U V W)
    (x : C.Hom T U) (y : C.Hom T V) :
    C.comp (C.comp x b.inl + C.comp y b.inr) b.snd = y := by
  rw [q8, C.comp_assoc, C.comp_assoc, b.inl_snd, b.inr_snd, C.comp_id, q4, q3, zero_add]

private def q22 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a i : Int} (h : a + 1 = i) :
    Biproduct C (X.obj i) (Y.obj a) (M.obj a) :=
  h ▸ m.biprod a

private def q25 {X Y : CochainComplex C} (s : ChainMap X Y)
    {i b : Int} (e : b = i) : C.Hom (X.obj i) (Y.obj b) :=
  e ▸ s.f b

private theorem q28 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) (h' : i + 1 = j) :
    C.comp (M.d h) (q22 m hb).fst = C.comp (q22 m ha).fst (-(X.d h')) ∧
    C.comp (M.d h) (q22 m hb).snd =
      C.comp (q22 m ha).fst (q25 s (h.symm.trans ha)) + C.comp (q22 m ha).snd (Y.d h) := by
  have e : M.d h = C.comp (C.comp (q22 m ha).fst (-(X.d h'))) (q22 m hb).inl +
      C.comp (C.comp (q22 m ha).fst (q25 s (h.symm.trans ha)) + C.comp (q22 m ha).snd (Y.d h))
        (q22 m hb).inr := by
    subst i b j
    simp only [q22, q25]
    refine q11 (m.biprod a) _ _ ?_ ?_ <;>
      simp only [m.d_inl rfl, m.d_inr rfl, q9, ← C.comp_assoc, (m.biprod a).inl_fst,
        (m.biprod a).inl_snd, (m.biprod a).inr_fst, (m.biprod a).inr_snd, C.id_comp, q4, q2,
        add_zero, zero_add] <;> rfl
  rw [e, q20, q21]
  exact ⟨rfl, rfl⟩

private theorem q30 (i : Int) : i - 1 + 1 = i := by omega
private theorem q31 {i j : Int} (h : i + 1 = j) : (i - 1) + 1 = j - 1 := by omega

private abbrev q32 (M : CochainComplex C) : CochainComplex C where
  obj i := M.obj (i - 1)
  d h := -(M.d (q31 h))
  d_comp_d h h' := by
    rw [q6, q7, neg_neg]
    exact M.d_comp_d _ _

private theorem q34 {P X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) (hp : IsKProjective C P) (hm : IsAcyclic C M)
    (g : ChainMap P Y) :
    ∃ f : ChainMap P X, Nonempty (ChainHomotopy (compChainMap f s) g) := by
  let G : ChainMap P M :=
    ⟨fun j => C.comp (g.f j) (m.biprod j).inr, fun h => by
      rw [C.comp_assoc, m.d_inr, ← C.comp_assoc, g.comm, C.comp_assoc]⟩
  obtain ⟨H⟩ := hp M hm G
  let α {i j : Int} (h : i + 1 = j) := C.comp (H.h h) (q22 m h).fst
  let β {i j : Int} (h : i + 1 = j) := C.comp (H.h h) (q22 m h).snd
  let F (j : Int) := α (q30 j)
  have f_eq {i j : Int} (h : i + 1 = j) : F j = α h := by
    obtain rfl : i = j - 1 := by omega
    rfl
  have proj {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
      C.comp (α h) (X.d h') = C.comp (P.d h') (α h') ∧
      C.comp (α h) (s.f j) + C.comp (β h) (Y.d h) + C.comp (P.d h') (β h') = g.f j := by
    have hh : C.comp (H.h h) (M.d h) + C.comp (P.d h') (H.h h') =
        C.comp (g.f j) (q22 m h').inr := by
      subst h'
      exact q13 H h rfl
    have e := q28 m h h' h h'
    constructor
    · have := congrArg (C.comp · (q22 m h').fst) hh
      simp only [q8, C.comp_assoc, e.1, (q22 m h').inr_fst, q4, q3, q7] at this
      exact (C.comp_assoc _ _ _).trans (neg_add_eq_zero.1 this)
    · have := congrArg (C.comp · (q22 m h').snd) hh
      simp only [q8, C.comp_assoc, e.2, (q22 m h').inr_snd, C.comp_id, q9] at this
      simpa only [α, β, C.comp_assoc, q25] using this
  refine ⟨⟨F, fun {j _} h' => ?_⟩, ⟨⟨fun h => -β h, fun {_ j _} h h' => ?_⟩⟩⟩
  · rw [f_eq h']
    exact (proj (q30 j) h').1
  · change C.comp (-β h) (Y.d h) + C.comp (P.d h') (-β h') = C.comp (F j) (s.f j) + -(g.f j)
    rw [f_eq h, q6, q7, ← (proj h h').2]
    abel

private theorem q36 {P X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) (hp : IsKProjective C P) (hm : IsAcyclic C M)
    (f g : ChainMap P X)
    (hh : Nonempty (ChainHomotopy (compChainMap f s) (compChainMap g s))) :
    Nonempty (ChainHomotopy f g) := by
  obtain ⟨H⟩ := hh
  have hA : IsAcyclic C (q32 M) := by
    intro i j k h h'
    obtain ⟨Z, ι, p, hk, he, hd⟩ := hm (q31 h) (q31 h')
    exact ⟨Z, ι, -p, ⟨(q7 _ _).trans (neg_eq_zero.2 hk.1),
        fun g hg => hk.2 g (neg_eq_zero.1 ((q7 _ _).symm.trans hg))⟩,
      fun v w e => he v w (neg_inj.1 ((q6 _ _).symm.trans (e.trans (q6 _ _)))),
      (q6 _ _).trans (congrArg _ hd)⟩
  let B (i : Int) := q22 m (q30 i)
  let a (i : Int) := f.f i + -(g.f i)
  let b (i : Int) := -H.h (q30 i)
  have q35 {c e i j : Int} (ha : c + 1 = i) (hb : e + 1 = j) (h : c + 1 = e) (h' : i + 1 = j) :
      C.comp (a i) (q25 s (h.symm.trans ha)) + C.comp (-H.h ha) (Y.d h) =
        -(C.comp (P.d h') (-H.h hb)) := by
    subst i e j
    have hh : C.comp (H.h rfl) (Y.d rfl) + C.comp (P.d rfl) (H.h rfl) =
        C.comp (f.f (c+1)) (s.f (c+1)) + -(C.comp (g.f (c+1)) (s.f (c+1))) :=
      H.homotopy (rfl : c+1 = c+1) rfl
    change C.comp (f.f (c+1) + -(g.f (c+1))) (s.f (c+1)) + C.comp (-H.h _) (Y.d _) =
      -(C.comp (P.d _) (-H.h _))
    rw [q8, q6, q6, q7, ← hh]
    abel
  -- The difference and its homotopy in Y give a map to the shifted cone.
  let J : ChainMap P (q32 M) :=
    ⟨fun i => C.comp (a i) (B i).inl + C.comp (b i) (B i).inr, fun {i j} h => by
      have e := q28 m (q30 i) (q30 j) (q31 h) h
      apply q37 (B j)
      · rw [C.comp_assoc, C.comp_assoc, q20, q6 (M.d _), e.1, q7, q7, q7, neg_neg, ← C.comp_assoc, q20]
        simp only [a, q8, q9, q6, q7, f.comm, g.comm]
      · rw [C.comp_assoc, C.comp_assoc, q21, q6 (M.d _), e.2, q7, q9, ← C.comp_assoc, ← C.comp_assoc,
          q20, q21, q35 (q30 i) (q30 j) (q31 h) h, neg_neg]⟩
  obtain ⟨K⟩ := hp (q32 M) hA J
  refine ⟨⟨fun {i _} h => C.comp (K.h h) (B i).fst, fun {i j _} h h' => ?_⟩⟩
  have he := (congrArg (C.comp · (B j).fst) (q13 K h h')).trans (q20 _ _ _)
  simp only [q32, q8, C.comp_assoc, q6, B, (q28 m (q30 i) (q30 j) (q31 h) h).1, q7, neg_neg] at he
  change C.comp (C.comp (K.h h) (B i).fst) (X.d h) +
    C.comp (P.d h') (C.comp (K.h h') (B j).fst) = a j
  rwa [C.comp_assoc]

end OMA.Mo496693

open OMA.Mo496693 in
theorem OMA.solution : type_of% @OMA.S_mo_496693.main := by
  exact ⟨fun _ _ ⟨S⟩ => q16 S, fun _ _ T hc hp _ ⟨S⟩ => ⟨⟨q19 T hc hp S⟩, q16 (q19 T hc hp S)⟩,
    fun _ _ _ _ _ _ hp ⟨m⟩ hm => ⟨q36 m hp hm, q34 m hp hm⟩⟩
