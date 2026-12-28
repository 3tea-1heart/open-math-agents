import OMAStatements.S_mo_475066
import Mathlib

section
open OMA.S_mo_475066
open CategoryTheory Limits

theorem zero_ext {X Y : FinStar} [IsEmpty Y.I] (f g : X ⟶ Y) : f = g := funext fun _ => Subsingleton.elim (α := Option Y.I) _ _
theorem inert_zero {X Y : FinStar} [IsEmpty Y.I] (f : X ⟶ Y) : Inert f := isEmptyElim

theorem iso_tot {X Y : FinStar} (e : X ≅ Y) (i : X.I) : ∃ j, FinStar.ap e.hom i = some j ∧ FinStar.ap e.inv j = some i :=
  Option.bind_eq_some_iff.1 (congrFun e.hom_inv_id i)

theorem inert_iso {X Y : FinStar} (e : X ≅ Y) : Inert e.hom := fun j => by
  obtain ⟨i, h1, h2⟩ := iso_tot e.symm j
  refine ⟨i, h2, fun i' h => ?_⟩
  obtain ⟨j', h3, h4⟩ := iso_tot e i'
  cases h.symm.trans h3
  exact Option.some.inj (h4.symm.trans h1)

theorem inert_comp {X Y Z : FinStar} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Inert f) (hg : Inert g) : Inert (f ≫ g) := fun j => by
  obtain ⟨y, hy, uy⟩ := hg j
  obtain ⟨x, hx, ux⟩ := hf y
  refine ⟨x, Option.bind_eq_some_iff.2 ⟨y, hx, hy⟩, fun x' h => ?_⟩
  obtain ⟨y', h1, h2⟩ := Option.bind_eq_some_iff.1 h
  cases uy y' h2
  exact ux x' h1

/-- X without the element i -/
def del (X : FinStar) (i : X.I) : FinStar := ⟨{j // j ≠ i}, have := X.fin; inferInstance⟩

section
open Classical
noncomputable def r (X : FinStar) (i : X.I) : X ⟶ del X i := fun j => (Equiv.optionSubtypeNe i).symm j
def s (X : FinStar) (i : X.I) : del X i ⟶ X := fun j => some j.1
theorem r_self (X : FinStar) (i : X.I) : FinStar.ap (r X i) i = none := Equiv.optionSubtypeNe_symm_self i
theorem r_ne (X : FinStar) (i j : X.I) (h : j ≠ i) : FinStar.ap (r X i) j = some ⟨j, h⟩ := Equiv.optionSubtypeNe_symm_of_ne h
theorem r_inert (X : FinStar) (i : X.I) : Inert (r X i) := fun j => ⟨j.1, r_ne X i j.1 j.2, fun _ h => (Equiv.symm_apply_eq (Equiv.optionSubtypeNe i)).1 h⟩
theorem del_card {X : FinStar} {n : ℕ} (h : Nat.card X.I = n + 1) : ∃ i : X.I, Nat.card (del X i).I = n := by
  have := X.fin
  obtain ⟨⟨i⟩, -⟩ := Nat.card_pos_iff.1 (by omega : 0 < Nat.card X.I)
  have := Nat.card_congr (Equiv.optionSubtypeNe i)
  rw [Finite.card_option, h] at this
  exact ⟨i, Nat.succ.inj this⟩
end

theorem rs {X Y : FinStar} (i : X.I) (j : (del X i).I) (f : X ⟶ Y) (h : IsRho f j.1) : r X i ≫ s X i ≫ f = f := funext fun k => by
  change (FinStar.ap (r X i) k).bind _ = FinStar.ap f k
  by_cases h' : k = i
  · rw [h', r_self]; exact (h.2.2 i j.2.symm).symm
  · rw [r_ne X i k h']; rfl

theorem s_rho {X Y : FinStar} (i : X.I) (j : (del X i).I) (f : X ⟶ Y) (h : IsRho f j.1) : IsRho (s X i ≫ f) j := by
  refine ⟨fun y => ?_, h.2.1, fun k hk => h.2.2 _ (mt Subtype.ext hk)⟩
  obtain ⟨k, hk, uk⟩ := h.1 y
  obtain rfl : k = j.1 := by_contra fun hne => nomatch hk.symm.trans (h.2.2 k hne)
  exact ⟨j, hk, fun k' hk' => Subtype.ext (uk k'.1 hk')⟩

theorem sqr {P X Y Y' K : FinStar} [IsEmpty K.I] (i : X.I) (e : P ≅ X) (e' : Y ≅ del X i) (f : P ⟶ Y) (f' : P ⟶ Y') (g : Y ⟶ K) (g' : Y' ⟶ K)
    (h : f ≫ e'.hom = e.hom ≫ r X i) (h' : IsRho (e.inv ≫ f') i) : SegalSquare f f' g g' := by
  have hf : f = (e.hom ≫ r X i) ≫ e'.inv := by simp [← h]
  have key : ∀ k, FinStar.ap f k = none ↔ FinStar.ap f' k ≠ none := fun k => by
    obtain ⟨j, hj, hj'⟩ := iso_tot e k
    have a : FinStar.ap f' k = FinStar.ap (e.inv ≫ f') j := (congrArg (Option.bind · f') hj').symm
    have b : FinStar.ap f k = (FinStar.ap (r X i) j).bind e'.inv := by
      rw [hf]; exact congrArg (fun t => (t.bind (r X i)).bind e'.inv) hj
    rw [a, b]
    by_cases hji : j = i
    · obtain ⟨y, hy⟩ := h'.2.1
      rw [hji, r_self, hy]; simp
    · obtain ⟨y, hy, -⟩ := iso_tot e'.symm ⟨j, hji⟩
      rw [r_ne X i j hji, h'.2.2 j hji]
      exact iff_of_false (fun h => nomatch hy.symm.trans h) (· rfl)
  refine ⟨?_, by simpa using inert_comp (inert_iso e) h'.1, inert_zero g, inert_zero g', zero_ext _ _,
    fun k => or_iff_not_imp_left.2 fun a => (key k).1 (not_not.1 a), fun k a b => (a ((key k).2 b)).elim⟩
  rw [hf]; exact inert_comp (inert_comp (inert_iso e) (r_inert X i)) (inert_iso e'.symm)

variable {O : Type*} [Category O] {p : O ⥤ FinStar}

theorem cq {x y z : O} {φ : x ⟶ y} (h : Cocart p φ) {a b : y ⟶ z} (h1 : p.map a = p.map b) (h2 : φ ≫ a = φ ≫ b) : a = b :=
  (h (φ ≫ b) (p.map b) (p.map_comp _ _).symm).unique ⟨h1, h2⟩ ⟨rfl, rfl⟩

theorem cc {x y w : O} {φ : x ⟶ y} {ψ : y ⟶ w} (h : Cocart p φ) (h' : Cocart p ψ) : Cocart p (φ ≫ ψ) := by
  intro z g k hk
  simp at hk
  obtain ⟨a, ⟨a1, a2⟩, ua⟩ := h g _ hk
  obtain ⟨b, ⟨b1, b2⟩, ub⟩ := h' a k a1.symm
  exact ⟨b, ⟨b1, by simp [b2, a2]⟩, fun c ⟨h1, h2⟩ => ub c ⟨h1, ua _ ⟨by simp [h1], by simpa using h2⟩⟩⟩

theorem cx {x y w : O} {φ : x ⟶ y} {ψ : y ⟶ w} (h : Cocart p φ) (h' : Cocart p (φ ≫ ψ)) : Cocart p ψ := by
  intro z g k hk
  obtain ⟨a, ⟨a1, a2⟩, ua⟩ := h' (φ ≫ g) k (by simp [hk])
  exact ⟨a, ⟨a1, cq h (by simp [a1, hk]) (by simpa using a2)⟩, fun b ⟨h1, h2⟩ => ua b ⟨h1, by simp [h2]⟩⟩

theorem ci {x y : O} (φ : x ⟶ y) [IsIso φ] : Cocart p φ := fun g _ hk =>
  ⟨inv φ ≫ g, ⟨by simp [← hk], by simp⟩, fun _ hb => by simp [← hb.2]⟩

theorem cu {x y y' : O} {φ : x ⟶ y} {φ' : x ⟶ y'} (h : Cocart p φ) (h' : Cocart p φ') (e : p.obj y ≅ p.obj y') (he : p.map φ ≫ e.hom = p.map φ') :
    ∃ θ : y ≅ y', φ ≫ θ.hom = φ' := by
  obtain ⟨a, ⟨a1, a2⟩, -⟩ := h φ' e.hom he
  obtain ⟨b, ⟨b1, b2⟩, -⟩ := h' φ e.inv (e.comp_inv_eq.2 he.symm)
  exact ⟨⟨a, b, cq h (by simp [a1, b1]) (by simp [reassoc_of% a2, b2]), cq h' (by simp [a1, b1]) (by simp [reassoc_of% b2, a2])⟩, a2⟩

/-- factorization through a cocartesian map, target over zero -/
theorem cz {x y c : O} [IsEmpty (p.obj c).I] {φ : x ⟶ y} (h : Cocart p φ) (u : x ⟶ c) : ∃ v : y ⟶ c, φ ≫ v = u :=
  (h u (fun _ => none) (zero_ext _ _)).exists.imp fun _ => And.right
theorem cze {x y c : O} [IsEmpty (p.obj c).I] {φ : x ⟶ y} (h : Cocart p φ) {v w : y ⟶ c} (hh : φ ≫ v = φ ≫ w) : v = w := cq h (zero_ext _ _) hh

theorem lemA (hp : IsGeneralizedOperad p) (c : O) [IsEmpty (p.obj c).I] (n : ℕ) : ∀ (X : FinStar), Nat.card X.I = n →
    ∀ (y : X.I → O) (v : ∀ i, y i ⟶ c), (∀ i, Cocart p (v i)) → ∀ (f : ∀ i, X ⟶ p.obj (y i)), (∀ i, IsRho (f i) i) →
    ∃ (x : O) (e : p.obj x ≅ X) (u : x ⟶ c), Cocart p u ∧ ∀ i, ∃ φ : x ⟶ y i, Cocart p φ ∧ p.map φ = e.hom ≫ f i ∧ φ ≫ v i = u := by
  induction n with
  | zero =>
    intro X hX y v hv f hf
    have := X.fin
    have : IsEmpty X.I := Finite.card_eq_zero_iff.1 hX
    exact ⟨c, ⟨fun _ => none, fun _ => none, zero_ext _ _, zero_ext _ _⟩, 𝟙 c, ci _, isEmptyElim⟩
  | succ n ih =>
    intro X hX y v hv f hf
    obtain ⟨i0, hn⟩ := del_card hX
    obtain ⟨x', e', u', hu', hφ'⟩ := ih (del X i0) hn (fun i => y i.1) (fun i => v i.1) (fun i => hv i.1)
      (fun i => s X i0 ≫ f i.1) (fun i => s_rho i0 i _ (hf i.1))
    obtain ⟨x, e, φ, φ2, h1, h2, h3, h4, h5⟩ := hp.2.1 u' (v i0) hu' (hv i0) X _ _
      (sqr i0 (Iso.refl X) e' (r X i0 ≫ e'.inv) (f i0) _ _ (by simp) (by simpa using hf i0))
    refine ⟨x, e, φ ≫ u', cc h1 hu', fun i => ?_⟩
    by_cases hi : i = i0
    · subst hi; exact ⟨φ2, h2, h4, h5.symm⟩
    · obtain ⟨φ', k1, k2, k3⟩ := hφ' ⟨i, hi⟩
      exact ⟨φ ≫ φ', cc h1 k1, by simp [h3, k2, rs i0 ⟨i, hi⟩ (f i) (hf i)], by simp [k3]⟩

theorem lemB (hp : IsGeneralizedOperad p) (c : O) [IsEmpty (p.obj c).I] (n : ℕ) : ∀ (X : FinStar), Nat.card X.I = n →
    ∀ (x : O) (e : p.obj x ≅ X) (u : x ⟶ c), Cocart p u → ∀ (y : X.I → O) (φ : ∀ i, x ⟶ y i) (v : ∀ i, y i ⟶ c),
      (∀ i, Cocart p (φ i)) → (∀ i, IsRho (e.inv ≫ p.map (φ i)) i) → (∀ i, φ i ≫ v i = u) →
      ∀ (z : O) (w : z ⟶ c) (a : ∀ i, z ⟶ y i) (h : p.obj z ⟶ p.obj x), (∀ i, a i ≫ v i = w) → (∀ i, h ≫ p.map (φ i) = p.map (a i)) →
      ∃! g : z ⟶ x, p.map g = h ∧ (∀ i, g ≫ φ i = a i) ∧ g ≫ u = w := by
  induction n with
  | zero =>
    intro X hX x e u hu y φ v hφ hr hv z w a h ha hh
    have := X.fin
    have hE : IsEmpty X.I := Finite.card_eq_zero_iff.1 hX
    have : IsEmpty (p.obj x).I := ⟨fun i => hE.elim (iso_tot e i).choose⟩
    obtain ⟨t, t2⟩ := cz hu (𝟙 x)
    have t3 : t ≫ u = 𝟙 c := cze hu (by simp [reassoc_of% t2])
    exact ⟨w ≫ t, ⟨zero_ext _ _, isEmptyElim, by simp [t3]⟩, fun g hg => by simp [← hg.2.2, t2]⟩
  | succ n ih =>
    intro X hX x e u hu y φ v hφ hr hv z w a h ha hh
    obtain ⟨i0, hn⟩ := del_card hX
    obtain ⟨x', e', ρ, hρ, hρc⟩ := hp.1 x (del X i0) (e.hom ≫ r X i0) (inert_comp (inert_iso e) (r_inert X i0))
    choose φ' h1 h2 using fun i : (del X i0).I => (hρc (φ i.1) (e'.hom ≫ s X i0 ≫ e.inv ≫ p.map (φ i.1))
      (by simp [reassoc_of% hρ, rs i0 i _ (hr i.1)])).exists
    obtain ⟨u', hu'⟩ := cz hρc u
    have hu'c : Cocart p u' := cx hρc (hu' ▸ hu)
    obtain ⟨g', ⟨g1, g2, g3⟩, ug⟩ := ih (del X i0) hn x' e' u' hu'c (fun i => y i.1) φ' (fun i => v i.1)
      (fun i => cx hρc ((h2 i).symm ▸ hφ i.1))
      (fun i => by simpa [h1] using s_rho i0 i _ (hr i.1))
      (fun i => cze hρc (by simp [reassoc_of% h2, hv, hu'])) z w (fun i => a i.1) (h ≫ p.map ρ) (fun i => ha i.1)
      (fun i => by simp [← p.map_comp, h2, hh])
    obtain ⟨g, ⟨k1, k2, k3⟩, uk⟩ := hp.2.2 ρ (φ i0) u' (v i0) hρc (hφ i0) hu'c (cx (hφ i0) ((hv i0).symm ▸ hu)) (by rw [hu', hv])
      (sqr i0 e e' _ _ _ _ hρ (hr i0)) g' (a i0) h (by rw [g3, ha]) g1.symm (hh i0)
    refine ⟨g, ⟨k1, fun i => ?_, by rw [← hu', reassoc_of% k2, g3]⟩, fun b ⟨b1, b2, b3⟩ =>
      uk b ⟨b1, ug _ ⟨by simp [b1], fun i => by simpa [h2] using b2 i.1, by simp [hu', b3]⟩, b2 i0⟩⟩
    by_cases hi : i = i0
    · subst hi; exact k3
    · rw [← h2 ⟨i, hi⟩, reassoc_of% k2]; exact g2 ⟨i, hi⟩

section
variable (c : O) [IsEmpty (p.obj c).I]

theorem m1 {x y : Member p c} (f : x ⟶ y) (h : Cocart p f.hom.left) : Cocart (memberProj p c) f := by
  intro z g k hk
  obtain ⟨a, ⟨a1, a2⟩, ua⟩ := h g.hom.left k hk
  exact ⟨⟨Over.homMk a (cze h (by simp [reassoc_of% a2]))⟩, ⟨a1, by ext; exact a2⟩, fun b ⟨b1, b2⟩ => by
    ext; exact ua _ ⟨b1, by rw [← b2]; rfl⟩⟩

theorem lift_m (hp : IsGeneralizedOperad p) (x : Member p c) (J : FinStar) (f : p.obj x.obj.left ⟶ J) (hf : Inert f) :
    ∃ (y : Member p c) (e : p.obj y.obj.left ≅ J) (φ : x ⟶ y), p.map φ.hom.left ≫ e.hom = f ∧ Cocart p φ.hom.left := by
  obtain ⟨y, e, φ, h1, h2⟩ := hp.1 _ J f hf
  obtain ⟨w, hw⟩ := cz h2 x.obj.hom
  exact ⟨⟨Over.mk w, cx h2 (hw.symm ▸ x.property)⟩, e, ⟨Over.homMk φ hw⟩, h1, h2⟩

theorem m2 (hp : IsGeneralizedOperad p) {x y : Member p c} (f : x ⟶ y) (h : Cocart (memberProj p c) f) (hi : Inert (p.map f.hom.left)) :
    Cocart p f.hom.left := by
  obtain ⟨y', e, φ, h1, h2⟩ := lift_m c hp x _ _ hi
  obtain ⟨θ, rfl⟩ := cu (m1 c φ h2) h e h1
  exact cc h2 (ci ((ObjectProperty.ι _ ⋙ Over.forget c).mapIso θ).hom)
end

theorem memOp (hp : IsGeneralizedOperad p) (c : O) (hc : OverZero p c) : IsOperad (memberProj p c) := by
  have : IsEmpty (p.obj c).I := hc
  refine ⟨fun x J f hf => ?_, fun X y f hf => ?_, fun x y φ hφ z a h hh => ?_⟩
  · obtain ⟨y, e, φ, h1, h2⟩ := lift_m c hp x J f hf
    exact ⟨y, e, φ, h1, m1 c φ h2⟩
  · obtain ⟨x, e, u, hu, hφ⟩ := lemA hp c _ X rfl (fun i => (y i).obj.left) (fun i => (y i).obj.hom) (fun i => (y i).property) f hf
    choose φ h1 h2 h3 using hφ
    exact ⟨⟨Over.mk u, hu⟩, e, fun i => ⟨Over.homMk (φ i) (h3 i)⟩, fun i => ⟨m1 c _ (h1 i), h2 i⟩⟩
  · obtain ⟨g, ⟨g1, g2, g3⟩, ug⟩ := lemB hp c _ _ rfl _ (Iso.refl _) _ x.property (fun i => (y i).obj.left)
      (fun i => (φ i).hom.left) (fun i => (y i).obj.hom) (fun i => m2 c hp _ (hφ i).1 (hφ i).2.1)
      (fun i => (hφ i).2) (fun i => Over.w _) _ z.obj.hom (fun i => (a i).hom.left) h (fun i => Over.w _) hh
    exact ⟨⟨Over.homMk g g3⟩, ⟨g1, fun i => by ext; exact g2 i⟩, fun b ⟨b1, b2⟩ => by
      ext; exact ug _ ⟨b1, fun i => by rw [← b2 i]; rfl, Over.w _⟩⟩

theorem toZero (hp : IsGeneralizedOperad p) (x : O) : ∃ (c : O) (_ : IsEmpty (p.obj c).I) (u : x ⟶ c), Cocart p u := by
  obtain ⟨y, e, φ, -, h2⟩ := hp.1 x ⟨Empty, inferInstance⟩ (fun _ => none) (inert_zero _)
  exact ⟨y, ⟨fun i => (iso_tot e i).choose.elim⟩, φ, h2⟩

theorem refl_zero (hp : IsGeneralizedOperad p) : (OverZero p).ι.IsRightAdjoint := by
  choose L hL u hu using toZero hp
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (F_obj := fun x => ⟨L x, hL x⟩)
    (fun x d => Equiv.ofBijective (fun g : (⟨L x, hL x⟩ : (OverZero p).FullSubcategory) ⟶ d => u x ≫ g.hom) ?_) fun _ _ _ _ _ => (Category.assoc _ _ _).symm⟩⟩
  have : IsEmpty (p.obj d.obj).I := d.property
  refine ⟨fun a b h => ObjectProperty.hom_ext _ (cze (hu x) h), fun g => ?_⟩
  obtain ⟨v, hv⟩ := cz (c := d.obj) (hu x) g
  exact ⟨⟨v⟩, hv⟩

theorem contr_iff (hp : IsGeneralizedOperad p) :
    IsOperad p ↔ (∃ c : O, OverZero p c) ∧ ∀ c d : O, OverZero p c → OverZero p d → Nonempty (Unique (c ⟶ d)) := by
  constructor
  · intro h
    refine ⟨?_, fun c d _ (_ : IsEmpty (p.obj d).I) => ?_⟩
    · obtain ⟨x, e, -⟩ := h.2.1 ⟨Empty, inferInstance⟩ nofun nofun nofun
      exact ⟨x, ⟨fun i => (iso_tot e i).choose.elim⟩⟩
    · obtain ⟨g, -, ug⟩ := h.2.2 d isEmptyElim isEmptyElim isEmptyElim (z := c) isEmptyElim (fun _ => none) isEmptyElim
      exact ⟨⟨⟨g⟩, fun g' => ug g' ⟨zero_ext _ _, isEmptyElim⟩⟩⟩
  · rintro ⟨⟨c, hc⟩, hu⟩
    have : IsEmpty (p.obj c).I := hc
    have ex : ∀ x : O, ∃ u : x ⟶ c, Cocart p u ∧ ∀ v : x ⟶ c, v = u := fun x => by
      obtain ⟨d, hd, t, ht⟩ := toZero hp x
      obtain ⟨a⟩ := hu d c hd hc
      obtain ⟨b⟩ := hu c d hc hd
      obtain ⟨_⟩ := hu c c hc hc
      obtain ⟨_⟩ := hu d d hd hd
      have : IsIso a.default := ⟨b.default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      refine ⟨t ≫ a.default, cc ht (ci _), fun v => ?_⟩
      obtain ⟨w, rfl⟩ := cz ht v
      rw [a.uniq w]
    choose u hu1 hu2 using ex
    refine ⟨hp.1, fun X y f hf => ?_, fun x y φ hφ z a h hh => ?_⟩
    · obtain ⟨x, e, u, hu, hφ⟩ := lemA hp c _ X rfl y (fun i => u (y i)) (fun i => hu1 (y i)) f hf
      choose φ h1 h2 _ using hφ
      exact ⟨x, e, φ, fun i => ⟨h1 i, h2 i⟩⟩
    · obtain ⟨g, ⟨g1, g2, g3⟩, ug⟩ := lemB hp c _ _ rfl _ (Iso.refl _) _ (hu1 x) y φ (fun i => u (y i)) (fun i => (hφ i).1)
        (fun i => (hφ i).2) (fun i => hu2 x _) z (u z) a h (fun i => hu2 z _) hh
      exact ⟨g, ⟨g1, g2⟩, fun b hb => ug b ⟨hb.1, hb.2, hu2 z _⟩⟩

variable (C : Type*) [Category C]
theorem pc {x y : C × FinStar} (φ : x ⟶ y) [IsIso φ.1] : Cocart (CategoryTheory.Prod.snd C FinStar) φ := fun g k hk =>
  ⟨(inv φ.1 ≫ g.1, k), ⟨rfl, Prod.ext (by simp) hk⟩, fun _ ⟨b1, b2⟩ => Prod.ext (by simp [← b2]) b1⟩
theorem pi_iso {x y : C × FinStar} (φ : x ⟶ y) (h : Cocart (CategoryTheory.Prod.snd C FinStar) φ) : IsIso φ.1 := by
  obtain ⟨θ, t⟩ := cu h (pc C (y := (x.1, y.2)) (𝟙 x.1, φ.2)) (Iso.refl _) (Category.comp_id _)
  have : IsIso θ.hom.1 := ((CategoryTheory.Prod.fst _ _).mapIso θ).isIso_hom
  exact IsIso.of_isIso_fac_right (congrArg Prod.fst t)

theorem exGen : IsGeneralizedOperad (CategoryTheory.Prod.snd C FinStar) := by
  refine ⟨fun x J f _ => ⟨(x.1, J), Iso.refl _, (𝟙 _, f), Category.comp_id _, pc C _⟩, ?_, ?_⟩
  · intro y y' k ψ ψ' h h' X f f' hs
    have := pi_iso C ψ h
    have := pi_iso C ψ' h'
    exact ⟨(y.1, X), Iso.refl _, (𝟙 _, f), (ψ.1 ≫ inv ψ'.1, f'), pc C _, pc C _,
      (Category.id_comp _).symm, (Category.id_comp _).symm, Prod.ext (by simp) hs.2.2.2.2.1⟩
  · intro x y y' k φ φ' ψ ψ' h1 _ _ h4 h5 _ z a a' h h6 h7 h8
    have := pi_iso C φ h1
    have := pi_iso C ψ' h4
    have e5 : φ.1 ≫ ψ.1 = φ'.1 ≫ ψ'.1 := congrArg Prod.fst h5
    have e6 : a.1 ≫ ψ.1 = a'.1 ≫ ψ'.1 := congrArg Prod.fst h6
    refine ⟨(a.1 ≫ inv φ.1, h), ⟨rfl, Prod.ext (by simp) h7, Prod.ext ?_ h8⟩, fun _ ⟨b1, b2, _⟩ => Prod.ext (by simp [← b2]) b1⟩
    rw [← cancel_mono ψ'.1, ← e6]; simp [← e5]

theorem OMA.solution : type_of% @OMA.S_mo_475066.main := by
  exact ⟨fun _ _ _ hp => ⟨refl_zero hp, memOp hp, contr_iff hp⟩, exGen⟩
end
