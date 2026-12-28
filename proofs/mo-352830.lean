import OMAStatements.S_mo_352830

namespace OMA.P_mo_352830

open OMA.S_mo_352830

variable {C : SmallCat}

/-- Two solutions of a uniquely solvable pair of equations agree. -/
theorem eu {α : Type} {p q : α → Prop} (h : ∃ d, (p d ∧ q d) ∧ ∀ d', p d' → q d' → d' = d)
    {a b : α} (x : p a) (y : q a) (z : p b) (w : q b) : a = b :=
  let ⟨_, _, h⟩ := h
  (h a x y).trans (h b z w).symm

theorem has {A B X Y : C.Obj} {l : C.Hom A B} {r : C.Hom X Y} (h : IsOrth l r) : HasLift l r :=
  fun u v s => let ⟨d, hd, _⟩ := h u v s; ⟨d, hd⟩

theorem pbx {P X Y Z W : C.Obj} {p1 : C.Hom P X} {p2 : C.Hom P Z} {r : C.Hom X Y}
    {g : C.Hom Z Y} (h : IsPullbackSq p1 p2 r g) {d d' : C.Hom W P}
    (a : C.comp p1 d = C.comp p1 d') (b : C.comp p2 d = C.comp p2 d') : d = d' :=
  eu (h.2 (C.comp p1 d) (C.comp p2 d) (by rw [← C.assoc, h.1, C.assoc])) rfl rfl a.symm b.symm

theorem rlp (S : MorClass C) : RightClosed (RLP S) := by
  refine ⟨fun f ⟨g, a, b⟩ _ _ l _ u v s =>
      ⟨C.comp g v, by rw [C.assoc, ← s, ← C.assoc, a, C.id_comp], by rw [← C.assoc, b, C.id_comp]⟩,
    fun g f hg hf _ _ l hl u v s => ?_,
    fun f g ⟨i1, r1, i2, r2, h1, h2, h3, h4⟩ hg _ _ l hl u v s => ?_,
    fun p1 p2 r g h hr _ _ l hl u v s => ?_⟩
  · obtain ⟨d, a, b⟩ := hg l hl (C.comp f u) v (by rw [← C.assoc, s])
    obtain ⟨e, c, c'⟩ := hf l hl u d a.symm
    exact ⟨e, c, by rw [C.assoc, c', b]⟩
  · obtain ⟨d, a, b⟩ := hg l hl (C.comp i1 u) (C.comp i2 v)
      (by rw [← C.assoc, h3, C.assoc, s, ← C.assoc])
    exact ⟨C.comp r1 d, by rw [C.assoc, a, ← C.assoc, h1, C.id_comp],
      by rw [← C.assoc, h4, C.assoc, b, ← C.assoc, h2, C.id_comp]⟩
  · obtain ⟨d, a, b⟩ := hr l hl (C.comp p1 u) (C.comp g v)
      (by rw [← C.assoc, h.1, C.assoc, s, ← C.assoc])
    obtain ⟨e, ⟨e1, e2⟩, _⟩ := h.2 d v b
    exact ⟨e, pbx h (by rw [← C.assoc, e1, a]) (by rw [← C.assoc, e2, s]), e2⟩

/-- Uniqueness half of right orthogonality. -/
def Uq (S : MorClass C) : MorClass C := fun {X _} r =>
  ∀ {A B : C.Obj} (l : C.Hom A B), S l → ∀ d d' : C.Hom B X,
    C.comp d l = C.comp d' l → C.comp r d = C.comp r d' → d = d'

theorem uq (S : MorClass C) : RightClosed (Uq S) :=
  ⟨fun f ⟨g, a, _⟩ _ _ _ _ d d' _ e => by
      rw [← C.id_comp d, ← a, C.assoc, e, ← C.assoc, a, C.id_comp],
    fun g f hg hf _ _ l hl d d' a e => hf l hl d d' a
      (hg l hl _ _ (by rw [C.assoc, a, ← C.assoc]) (by simpa only [C.assoc] using e)),
    fun f g ⟨i1, r1, i2, r2, h1, _, h3, _⟩ hg _ _ l hl d d' a e => by
      have := hg l hl (C.comp i1 d) (C.comp i1 d') (by rw [C.assoc, a, ← C.assoc])
        (by rw [← C.assoc, h3, C.assoc, e, ← C.assoc, ← h3, C.assoc])
      rw [← C.id_comp d, ← h1, C.assoc, this, ← C.assoc, h1, C.id_comp],
    fun p1 p2 r g h hr _ _ l hl d d' a e => pbx h (hr l hl _ _ (by rw [C.assoc, a, ← C.assoc])
      (by rw [← C.assoc, h.1, C.assoc, e, ← C.assoc, ← h.1, C.assoc])) e⟩

theorem ro (S : MorClass C) {X Y : C.Obj} (f : C.Hom X Y) : ROrth S f ↔ RLP S f ∧ Uq S f :=
  ⟨fun h => ⟨fun l hl => has (h l hl), fun l hl d d' a e =>
      eu (h l hl (C.comp d l) (C.comp f d) (by rw [C.assoc])) rfl rfl a.symm e.symm⟩,
    fun h _ _ l hl u v s =>
      let ⟨d, hd⟩ := h.1 l hl u v s
      ⟨d, hd, fun d' x y => h.2 l hl d' d (x.trans hd.1.symm) (y.trans hd.2.symm)⟩⟩

theorem rorth (S : MorClass C) : RightClosed (ROrth S) := by
  have a := rlp S
  have b := uq S
  simp only [RightClosed, ro]
  exact ⟨fun f h => ⟨a.1 f h, b.1 f h⟩, fun g f x y => ⟨a.2.1 g f x.1 y.1, b.2.1 g f x.2 y.2⟩,
    fun f g r x => ⟨a.2.2.1 f g r x.1, b.2.2.1 f g r x.2⟩,
    fun p1 p2 r g h x => ⟨a.2.2.2 p1 p2 r g h x.1, b.2.2.2 p1 p2 r g h x.2⟩⟩

abbrev op (C : SmallCat) : SmallCat :=
  ⟨C.Obj, fun X Y => C.Hom Y X, C.id, fun g f => C.comp f g, fun f => C.comp_id f,
    fun f => C.id_comp f, fun h g f => (C.assoc f g h).symm⟩

theorem dual {M : MorClass C} {N : MorClass (op C)}
    (e : ∀ {X Y : C.Obj} (f : C.Hom X Y), M f ↔ N (X := Y) (Y := X) f) (h : RightClosed N) :
    LeftClosed M :=
  ⟨fun f ⟨g, a, b⟩ => (e f).2 (h.1 f ⟨g, b, a⟩),
    fun g f x y => (e _).2 (h.2.1 f g ((e f).1 y) ((e g).1 x)),
    fun f g ⟨i1, r1, i2, r2, a, b, c, d⟩ x =>
      (e f).2 (h.2.2.1 f g ⟨r2, i2, r1, i1, b, a, d.symm, c.symm⟩ ((e g).1 x)),
    fun l g q1 q2 p x => (e q2).2 (h.2.2.2 q1 q2 l g p ((e l).1 x))⟩

theorem liftop {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) (h : HasLift l r) :
    HasLift (C := op C) r l :=
  fun u v s => let ⟨d, x, y⟩ := h v u s.symm; ⟨d, y, x⟩

theorem orthop {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) (h : IsOrth l r) :
    IsOrth (C := op C) r l :=
  fun u v s => let ⟨d, ⟨x, y⟩, z⟩ := h v u s.symm; ⟨d, ⟨y, x⟩, fun d' a b => z d' b a⟩

theorem llp (S : MorClass C) : LeftClosed (LLP S) :=
  dual (N := RLP (C := op C) fun f => S f)
    (fun _ => ⟨fun h _ _ r hr => liftop _ _ (h r hr), fun h _ _ r hr => liftop _ _ (h r hr)⟩)
    (rlp _)

theorem lorth (S : MorClass C) : LeftClosed (LOrth S) :=
  dual (N := ROrth (C := op C) fun f => S f)
    (fun _ => ⟨fun h _ _ r hr => orthop _ _ (h r hr), fun h _ _ r hr => orthop _ _ (h r hr)⟩)
    (rorth _)

theorem leg {M : MorClass C} (hRC : RightClosed M) (hPB : HasMPullbacks M)
    {X Y E : C.Obj} {f : C.Hom X Y} {l : C.Hom X E} {r : C.Hom E Y}
    (hR : IsCodomainReflection M f l r) : LOrth M l := by
  obtain ⟨hr, hrl, univ⟩ := hR
  intro A B m hm u v s
  obtain ⟨P, p1, p2, pb⟩ := hPB m v hm
  obtain ⟨k, ⟨k1, k2⟩, _⟩ := pb.2 u l s
  have hu := univ _ k (hRC.2.1 r p2 hr (hRC.2.2.2 p1 p2 m v pb hm)) (by rw [C.assoc, k2, hrl])
  obtain ⟨h, ⟨h1, h2⟩, _⟩ := id hu
  have ph : C.comp p2 h = C.id E := eu (univ r l hr hrl) (by rw [C.assoc, h1, k2])
    (by rw [← C.assoc, h2]) (C.id_comp l) (C.comp_id r)
  refine ⟨C.comp p1 h, ⟨by rw [C.assoc, h1, k1], by rw [← C.assoc, pb.1, C.assoc, ph, C.comp_id]⟩,
    fun d' a b => ?_⟩
  obtain ⟨h', ⟨e1, e2⟩, _⟩ := pb.2 d' (C.id E) (by rw [C.comp_id, b])
  rw [← e1, eu (a := h') hu (pbx pb (by rw [← C.assoc, e1, a, k1]) (by rw [← C.assoc, e2, C.id_comp, k2]))
    (by rw [C.assoc, e2, C.comp_id]) h1 h2]

theorem ofs (M : MorClass C) (hRC : RightClosed M) (hPB : HasMPullbacks M)
    (hRefl : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      ∃ (E : C.Obj) (l : C.Hom X E) (r : C.Hom E Y), IsCodomainReflection M f l r) :
    IsOFS (LOrth M) M := by
  refine ⟨fun f => ?_, fun _ => Iff.rfl, fun f => ⟨fun h _ _ _ hl => hl f h, fun h => ?_⟩⟩
  · obtain ⟨E, l, r, hR⟩ := hRefl f
    exact ⟨E, l, r, leg hRC hPB hR, hR.1, hR.2.1⟩
  · obtain ⟨E, l, r, hR⟩ := hRefl f
    have hl : LOrth M l := leg hRC hPB hR
    obtain ⟨d, ⟨a, b⟩, _⟩ := h l hl (C.id _) r (by rw [C.comp_id, hR.2.1])
    have e : C.comp l d = C.id E := eu (hl r hR.1 l r rfl) (by rw [C.assoc, a, C.comp_id])
      (by rw [← C.assoc, hR.2.1, b]) (C.id_comp l) (C.comp_id r)
    rw [← hR.2.1]
    exact hRC.2.1 r l hR.1 (hRC.1 l ⟨d, a, e⟩)

abbrev P : SmallCat :=
  ⟨Nat, fun i j => PLift (i ≤ j), fun _ => ⟨Nat.le_refl _⟩,
    fun g f => ⟨Nat.le_trans f.down g.down⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

abbrev L : MorClass P := fun {i j : Nat} _ => j ≤ 1 ∨ i = j

abbrev R : MorClass P := fun {i j : Nat} _ => 1 ≤ i ∨ i = j

theorem orth {A B X Y : Nat} {l : P.Hom A B} {r : P.Hom X Y} (hl : B ≤ 1 ∨ A = B)
    (hr : 1 ≤ X ∨ X = Y) : IsOrth l r :=
  fun u v _ => ⟨⟨by have := u.down; have := v.down; omega⟩, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩

theorem fac {X Y : Nat} (f : P.Hom X Y) :
    ∃ (E : Nat) (l : P.Hom X E) (r : P.Hom E Y), L l ∧ R r ∧ P.comp r l = f := by
  have := f.down
  exact ⟨max X (min Y 1), ⟨by omega⟩, ⟨by omega⟩, by show _ ∨ _; omega, by show _ ∨ _; omega, rfl⟩

theorem left {X Y : Nat} (f : P.Hom X Y) (h : LLP R f) : L f := by
  obtain ⟨E, l, r, hl, hr, -⟩ := fac f
  obtain ⟨d, -⟩ := h r hr l ⟨Nat.le_refl _⟩ rfl
  cases Nat.le_antisymm r.down d.down
  exact hl

theorem right {X Y : Nat} (f : P.Hom X Y) (h : RLP L f) : R f := by
  obtain ⟨E, l, r, hl, hr, -⟩ := fac f
  obtain ⟨d, -⟩ := h l hl ⟨Nat.le_refl _⟩ r rfl
  cases Nat.le_antisymm d.down l.down
  exact hr

theorem bad (K : MorClass P) (hK : RightClosed K)
    (h : ∀ {X Y : Nat} (f : P.Hom X Y), ¬ (X = 0 ∧ Y = 2) ↔ K f) : False :=
  (h _).2 (hK.2.1 (⟨by decide⟩ : P.Hom 1 2) (⟨by decide⟩ : P.Hom 0 1)
    ((h _).1 (by decide)) ((h _).1 (by decide))) ⟨rfl, rfl⟩

end OMA.P_mo_352830

theorem OMA.solution : type_of% @OMA.S_mo_352830.main :=
  open OMA.P_mo_352830 in
  ⟨fun _ S => ⟨rlp S, rorth S, llp S, lorth S⟩, fun _ M => ofs M,
    ⟨P, L, R, 0, 1, 1, 2, 0, 2, ⟨by decide⟩, ⟨by decide⟩, ⟨by decide⟩,
      ⟨fac, fun f => ⟨fun h _ _ _ hr => orth h hr, fun h => left f fun r hr => has (h r hr)⟩,
        fun f => ⟨fun h _ _ _ hl => orth hl h, fun h => right f fun l hl => has (h l hl)⟩⟩,
      ⟨fac, fun f => ⟨fun h _ _ _ hr => has (orth h hr), left f⟩,
        fun f => ⟨fun h _ _ _ hl => has (orth hl h), right f⟩⟩,
      by decide, by decide, by decide⟩,
    ⟨P, fun {i j : Nat} _ => ¬ (i = 0 ∧ j = 2), fun _ ⟨g, _⟩ ⟨_, _⟩ => by have := g.down; omega,
      fun L ⟨_, _, h⟩ => bad _ (rlp L) h, fun L ⟨_, _, h⟩ => bad _ (rorth L) h⟩⟩
