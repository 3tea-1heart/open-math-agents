import OMAStatements.S_mo_220169_c2

namespace OMA.P_mo_220169_c2

open FreeGroup (of freeGroupCongr)
open scoped commutatorElement

section core

variable {T : Type} (κ : FreeGroup T →* FreeGroup T)

abbrev J : Type := κ.range × {r : T // κ (of r) ≠ of r}

def act : κ.range →* MulAut (FreeGroup (J κ)) where
  toFun w := freeGroupCongr
    { toFun := fun j => (w * j.1, j.2)
      invFun := fun j => (w⁻¹ * j.1, j.2)
      left_inv := fun j => by simp
      right_inv := fun j => by simp }
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro j
    simp
  map_mul' a b := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro j
    simp [mul_assoc]

theorem act_of (w : κ.range) (j : J κ) : act κ w (of j) = of (w * j.1, j.2) := by
  simp [act]

def θ : FreeGroup (J κ) →* FreeGroup T :=
  FreeGroup.lift fun j => (j.1 : FreeGroup T) * of j.2.1 * (κ (of j.2.1))⁻¹ * (j.1 : FreeGroup T)⁻¹

theorem θ_of (j : J κ) : θ κ (of j) =
    (j.1 : FreeGroup T) * of j.2.1 * (κ (of j.2.1))⁻¹ * (j.1 : FreeGroup T)⁻¹ := by
  simp [θ]

def back : FreeGroup (J κ) ⋊[act κ] κ.range →* FreeGroup T :=
  SemidirectProduct.lift (θ κ) κ.range.subtype (by
    intro w
    apply FreeGroup.ext_hom
    intro j
    simp [act_of, θ_of, mul_assoc])

open Classical in
noncomputable def Ψ : FreeGroup T →* FreeGroup (J κ) ⋊[act κ] κ.range :=
  FreeGroup.lift fun t =>
    if h : κ (of t) = of t then SemidirectProduct.inr (κ.rangeRestrict (of t))
    else SemidirectProduct.inl (of ((1 : κ.range), ⟨t, h⟩)) *
      SemidirectProduct.inr (κ.rangeRestrict (of t))

theorem Ψ_pos {t : T} (h : κ (of t) = of t) :
    Ψ κ (of t) = SemidirectProduct.inr (κ.rangeRestrict (of t)) := by
  simp [Ψ, h]

theorem Ψ_neg {t : T} (h : κ (of t) ≠ of t) :
    Ψ κ (of t) = SemidirectProduct.inl (of ((1 : κ.range), ⟨t, h⟩)) *
      SemidirectProduct.inr (κ.rangeRestrict (of t)) := by
  simp [Ψ, h]

theorem back_Ψ (g : FreeGroup T) : back κ (Ψ κ g) = g := by
  have : (back κ).comp (Ψ κ) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro t
    by_cases h : κ (of t) = of t
    · simp [Ψ_pos κ h, back, h]
    · simp [Ψ_neg κ h, back, θ_of]
  exact DFunLike.congr_fun this g

theorem Ψ_right (g : FreeGroup T) : (Ψ κ g).right = κ.rangeRestrict g := by
  have : SemidirectProduct.rightHom.comp (Ψ κ) = κ.rangeRestrict := by
    apply FreeGroup.ext_hom
    intro t
    by_cases h : κ (of t) = of t
    · simp [Ψ_pos κ h]
    · simp [Ψ_neg κ h]
  exact DFunLike.congr_fun this g

variable (hκ : ∀ t, κ (of t) = 1 ∨ ∃ s, κ (of t) = of s ∧ κ (of s) = of s)
include hκ

theorem idem (g : FreeGroup T) : κ (κ g) = κ g := by
  have : κ.comp κ = κ := by
    apply FreeGroup.ext_hom
    intro t
    rcases hκ t with h | ⟨s, h, h'⟩
    · simp [h]
    · simp [h, h']
  exact DFunLike.congr_fun this g

theorem Ψ_κ (g : FreeGroup T) : Ψ κ (κ g) = SemidirectProduct.inr (κ.rangeRestrict g) := by
  have : (Ψ κ).comp κ = SemidirectProduct.inr.comp κ.rangeRestrict := by
    apply FreeGroup.ext_hom
    intro t
    rcases hκ t with h | ⟨s, h, h'⟩
    · have : κ.rangeRestrict (of t) = 1 := by ext1; simpa using h
      simp [h, this]
    · have : κ.rangeRestrict (of t) = κ.rangeRestrict (of s) := by ext1; simp [h, h']
      simp [h, this, Ψ_pos κ h']
  exact DFunLike.congr_fun this g

theorem Ψ_W (w : κ.range) : Ψ κ w = SemidirectProduct.inr w := by
  obtain ⟨_, g, rfl⟩ := w
  exact Ψ_κ κ hκ g

theorem Ψ_θ (g : FreeGroup (J κ)) : Ψ κ (θ κ g) = SemidirectProduct.inl g := by
  have : (Ψ κ).comp (θ κ) = SemidirectProduct.inl := by
    apply FreeGroup.ext_hom
    rintro ⟨w, r, hr⟩
    have h1 : SemidirectProduct.inl (φ := act κ) (of (w, ⟨r, hr⟩)) =
        SemidirectProduct.inr w * SemidirectProduct.inl (of ((1 : κ.range), ⟨r, hr⟩)) *
          SemidirectProduct.inr w⁻¹ := by
      rw [← SemidirectProduct.inl_aut, act_of, mul_one]
    simp only [MonoidHom.comp_apply, θ_of, map_mul, map_inv, Ψ_W κ hκ, Ψ_κ κ hκ, Ψ_neg κ hr]
    rw [h1]
    simp [mul_assoc]
  exact DFunLike.congr_fun this g

theorem θ_inj : Function.Injective (θ κ) := by
  intro a b h
  have := congrArg (Ψ κ) h
  rw [Ψ_θ κ hκ, Ψ_θ κ hκ] at this
  exact SemidirectProduct.inl_injective this

theorem θ_range : (θ κ).range = κ.ker := by
  apply le_antisymm
  · have : κ.comp (θ κ) = 1 := by
      apply FreeGroup.ext_hom
      rintro ⟨w, r, hr⟩
      simp [θ_of, idem κ hκ]
    rintro _ ⟨g, rfl⟩
    exact DFunLike.congr_fun this g
  · intro g hg
    have h1 : (Ψ κ g).right = 1 := by
      rw [Ψ_right]; ext1; simpa using hg
    refine ⟨(Ψ κ g).left, ?_⟩
    conv_rhs => rw [← back_Ψ κ g, ← SemidirectProduct.inl_left_mul_inr_right (Ψ κ g), h1]
    simp [back]

end core

theorem key {G T I : Type} [Group G] (b : T → G) (hb : Function.Injective (FreeGroup.lift b))
    (κ : G →* G) (hκ : ∀ t, κ (b t) = 1 ∨ ∃ s, κ (b t) = b s ∧ κ (b s) = b s)
    (w : I → G) (r : I → T) (hw : ∀ i, w i ∈ (FreeGroup.lift b).range ∧ κ (w i) = w i)
    (hr : ∀ i, κ (b (r i)) ≠ b (r i))
    (inj : ∀ i j, w i = w j → r i = r j → i = j)
    (surj : ∀ g t, g ∈ (FreeGroup.lift b).range → κ g = g → κ (b t) ≠ b t →
      ∃ i, w i = g ∧ r i = t) :
    Function.Injective (FreeGroup.lift fun i => w i * b (r i) * (κ (b (r i)))⁻¹ * (w i)⁻¹) ∧
    (FreeGroup.lift fun i => w i * b (r i) * (κ (b (r i)))⁻¹ * (w i)⁻¹).range =
      (FreeGroup.lift b).range ⊓ κ.ker := by
  classical
  have ex : ∀ t, ∃ x : FreeGroup T, FreeGroup.lift b x = κ (b t) ∧
      (x = 1 ∨ ∃ s, x = of s ∧ κ (b s) = b s) := by
    intro t
    rcases hκ t with h | ⟨s, h, h'⟩
    · exact ⟨1, by simp [h], Or.inl rfl⟩
    · exact ⟨of s, by simp [h], Or.inr ⟨s, rfl, h'⟩⟩
  choose f hf hf' using ex
  let k : FreeGroup T →* FreeGroup T := FreeGroup.lift f
  have hk : ∀ g, FreeGroup.lift b (k g) = κ (FreeGroup.lift b g) := by
    intro g
    have : (FreeGroup.lift b).comp k = κ.comp (FreeGroup.lift b) := by
      apply FreeGroup.ext_hom
      intro t
      simp [k, hf]
    exact DFunLike.congr_fun this g
  have hfix : ∀ g, k g = g ↔ κ (FreeGroup.lift b g) = FreeGroup.lift b g := by
    intro g
    rw [← hk]
    exact ⟨fun h => by rw [h], fun h => hb h⟩
  have hfixt : ∀ t, k (of t) = of t ↔ κ (b t) = b t := by
    intro t
    simpa using hfix (of t)
  have hk1 : ∀ t, k (of t) = 1 ∨ ∃ s, k (of t) = of s ∧ k (of s) = of s := by
    intro t
    rcases hf' t with h | ⟨s, h, h'⟩
    · left; simp [k, h]
    · right; exact ⟨s, by simp [k, h], (hfixt s).2 h'⟩
  have hid := idem k hk1
  choose q hq using fun i => (hw i).1
  have hqk : ∀ i, q i ∈ k.range := fun i =>
    ⟨q i, (hfix _).2 (by rw [hq]; exact (hw i).2)⟩
  let e : I → J k := fun i => (⟨q i, hqk i⟩, ⟨r i, fun h => hr i ((hfixt _).1 h)⟩)
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      have h1 : q i = q j := congrArg (fun z : J k => (z.1 : FreeGroup T)) h
      have h2 : r i = r j := congrArg (fun z : J k => (z.2 : T)) h
      exact inj i j (by rw [← hq, ← hq, h1]) h2
    · rintro ⟨⟨g, hg⟩, ⟨t, ht⟩⟩
      have hg' : k g = g := by
        obtain ⟨g', rfl⟩ := hg
        exact hid g'
      obtain ⟨i, h1, h2⟩ := surj (FreeGroup.lift b g) t ⟨g, rfl⟩ ((hfix g).1 hg')
        (fun h => ht ((hfixt t).2 h))
      refine ⟨i, ?_⟩
      have h3 : q i = g := hb (by rw [hq, h1])
      subst h3 h2
      rfl
  let E : I ≃ J k := Equiv.ofBijective e he
  have hc : (FreeGroup.lift fun i => w i * b (r i) * (κ (b (r i)))⁻¹ * (w i)⁻¹) =
      ((FreeGroup.lift b).comp (θ k)).comp (freeGroupCongr E).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    have : E i = e i := rfl
    simp [θ_of, this, e, hk, hq]
  constructor
  · rw [hc]
    exact (hb.comp (θ_inj k hk1)).comp (freeGroupCongr E).injective
  · rw [hc]
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      have : θ k (freeGroupCongr E x) ∈ k.ker := by rw [← θ_range k hk1]; exact ⟨_, rfl⟩
      change κ (FreeGroup.lift b (θ k (freeGroupCongr E x))) = 1
      rw [← hk, MonoidHom.mem_ker.1 this, map_one]
    · rintro ⟨⟨x, rfl⟩, hx⟩
      have hx' : x ∈ (θ k).range := by
        rw [θ_range k hk1]
        apply hb
        rw [hk, map_one]
        exact hx
      obtain ⟨y, rfl⟩ := hx'
      exact ⟨(freeGroupCongr E).symm y,
        congrArg (fun z => FreeGroup.lift b (θ k z)) ((freeGroupCongr E).apply_symm_apply y)⟩


section levels

open OMA.S_mo_220169_c2

theorem kk (i : Fin 3) (g : F) : kill i (kill i g) = kill i g := by
  have : (kill i).comp (kill i) = kill i := by
    apply FreeGroup.ext_hom
    intro a
    fin_cases i <;> fin_cases a <;> simp [kill]
  exact DFunLike.congr_fun this g

theorem kc (i j : Fin 3) (g : F) : kill i (kill j g) = kill j (kill i g) := by
  have : (kill i).comp (kill j) = (kill j).comp (kill i) := by
    apply FreeGroup.ext_hom
    intro a
    fin_cases i <;> fin_cases j <;> fin_cases a <;> simp [kill]
  exact DFunLike.congr_fun this g

theorem k3 (g : F) : kill 2 (kill 1 (kill 0 g)) = 1 := by
  have : (kill 2).comp ((kill 1).comp (kill 0)) = 1 := by
    apply FreeGroup.ext_hom
    intro a
    fin_cases a <;> simp [kill]
  exact DFunLike.congr_fun this g

theorem k0x : kill 0 (of 0) = 1 := by simp [kill]
theorem k1x : kill 1 (of 0) = of 0 := by simp [kill]
theorem k2x : kill 2 (of 0) = of 0 := by simp [kill]

theorem gen_inj {T G : Type} [Group G] {b : T → G} (h : Function.Injective (FreeGroup.lift b)) :
    Function.Injective b := by
  intro s t hst
  apply FreeGroup.of_injective
  apply h
  simpa using hst

theorem gen_ne {T G : Type} [Group G] {b : T → G} (h : Function.Injective (FreeGroup.lift b))
    (t : T) : b t ≠ 1 := by
  intro ht
  apply FreeGroup.of_ne_one t
  apply h
  simpa using ht

abbrev I1 : Type := {u : F // kill 0 u = u}

def β (u : I1) : F := u.1 * of 0 * u.1⁻¹

theorem lev1 : Function.Injective (FreeGroup.lift β) ∧ (FreeGroup.lift β).range = (kill 0).ker := by
  have hid : (FreeGroup.lift (of : Fin 3 → F)) = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro a
    simp
  have h := key (I := I1) (of : Fin 3 → F) (by rw [hid]; exact fun a b h => h) (kill 0)
    (by
      intro t
      fin_cases t
      · left; simp [kill]
      · right; exact ⟨1, by simp [kill]⟩
      · right; exact ⟨2, by simp [kill]⟩)
    (fun i => i.1) (fun _ => 0)
    (fun i => ⟨by rw [hid]; exact ⟨i.1, rfl⟩, i.2⟩)
    (fun i => by rw [k0x]; exact (FreeGroup.of_ne_one _).symm)
    (fun i j h _ => Subtype.ext h)
    (by
      intro g t _ hg ht
      refine ⟨⟨g, hg⟩, rfl, ?_⟩
      fin_cases t
      · rfl
      · exact absurd (by simp [kill]) ht
      · exact absurd (by simp [kill]) ht)
  have e : (fun i : I1 => i.1 * of 0 * (kill 0 (of 0))⁻¹ * i.1⁻¹) = β := by
    funext i
    simp [k0x, β]
  rw [e, hid] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [MonoidHom.range_eq_top.2 (fun x => ⟨x, rfl⟩), top_inf_eq]

structure I2 where
  v : F
  u : F
  hu : kill 0 u = u ∧ kill 2 u ≠ u
  hv : kill 2 v = v ∧ kill 0 v = 1

def b2 (i : I2) : F := b i.v i.u

theorem lev2 : Function.Injective (FreeGroup.lift b2) ∧
    (FreeGroup.lift b2).range = (kill 0).ker ⊓ (kill 2).ker := by
  have hβ : ∀ (u : I1), kill 2 (β u) = β ⟨kill 2 u.1, by rw [kc, u.2]⟩ := by
    intro u
    simp [β, k2x]
  have hS : ∀ u : I1, kill 2 (β u) = β u ↔ kill 2 u.1 = u.1 := by
    intro u
    rw [hβ]
    constructor
    · intro h
      exact congrArg Subtype.val (gen_inj lev1.1 h)
    · intro h
      congr 1
      exact Subtype.ext h
  have h := key (I := I2) β lev1.1 (kill 2)
    (fun t => Or.inr ⟨_, hβ t, (hS _).2 (kk 2 _)⟩)
    (fun i => i.v) (fun i => ⟨i.u, i.hu.1⟩)
    (fun i => ⟨by rw [lev1.2]; exact i.hv.2, i.hv.1⟩)
    (fun i h => i.hu.2 ((hS _).1 h))
    (by
      rintro ⟨v, u, _, _⟩ ⟨v', u', _, _⟩ h1 h2
      have h2' := congrArg Subtype.val h2
      simp only at h1 h2'
      subst h1 h2'
      rfl)
    (by
      intro g t hg hg' ht
      rw [lev1.2] at hg
      exact ⟨⟨g, t.1, ⟨t.2, fun h => ht ((hS t).2 h)⟩, ⟨hg', hg⟩⟩, rfl, rfl⟩)
  have e : (fun i : I2 => i.v * β ⟨i.u, i.hu.1⟩ * (kill 2 (β ⟨i.u, i.hu.1⟩))⁻¹ * i.v⁻¹) = b2 := by
    funext i
    rw [hβ]
    rfl
  rw [e, lev1.2] at h
  exact h

theorem lev3 : Function.Injective (FreeGroup.lift c) ∧
    (FreeGroup.lift c).range = ((kill 0).ker ⊓ (kill 2).ker) ⊓ (kill 1).ker := by
  have h0 : ∀ v u : F, kill 1 (b v u) = b (kill 1 v) (kill 1 u) := by
    intro v u
    simp [b, k1x, kc 1 2]
  have h1 : ∀ v : F, b v 1 = 1 := by
    intro v
    simp [b]
  have h2 : ∀ i : I2, kill 2 (kill 1 i.u) = 1 := by
    intro i
    rw [← i.hu.1]
    exact k3 _
  let m : (i : I2) → kill 1 i.u ≠ 1 → I2 := fun i hi =>
    ⟨kill 1 i.v, kill 1 i.u, ⟨by rw [kc, i.hu.1], by rw [h2]; exact hi.symm⟩,
      ⟨by rw [kc, i.hv.1], by rw [kc, i.hv.2, map_one]⟩⟩
  have hS : ∀ i : I2, kill 1 (b2 i) = b2 i ↔ (kill 1 i.v = i.v ∧ kill 1 i.u = i.u) := by
    intro i
    constructor
    · intro h
      by_cases hi : kill 1 i.u = 1
      · exfalso
        apply gen_ne lev2.1 i
        rw [← h]
        change kill 1 (b i.v i.u) = 1
        rw [h0, hi, h1]
      · have h' : b2 (m i hi) = b2 i := by
          rw [← h]
          exact (h0 _ _).symm
        have h3 := gen_inj lev2.1 h'
        exact ⟨congrArg I2.v h3, congrArg I2.u h3⟩
    · rintro ⟨h3, h4⟩
      change kill 1 (b i.v i.u) = b i.v i.u
      rw [h0, h3, h4]
  have h := key (I := Index) b2 lev2.1 (kill 1)
    (by
      intro i
      by_cases hi : kill 1 i.u = 1
      · left
        change kill 1 (b i.v i.u) = 1
        rw [h0, hi, h1]
      · right
        exact ⟨m i hi, h0 _ _, (hS _).2 ⟨kk 1 _, kk 1 _⟩⟩)
    (fun t => t.p) (fun t => ⟨t.v, t.u, t.hu, t.hv⟩)
    (fun t => ⟨by rw [lev2.2]; exact ⟨t.hp.2.1, t.hp.2.2⟩, t.hp.1⟩)
    (fun t h => t.hvu ((hS _).1 h))
    (by
      rintro ⟨p, v, u, _, _, _, _⟩ ⟨p', v', u', _, _, _, _⟩ h1 h2
      have h3 := congrArg I2.v h2
      have h4 := congrArg I2.u h2
      simp only at h1 h3 h4
      subst h1 h3 h4
      rfl)
    (by
      intro g t hg hg' ht
      rw [lev2.2] at hg
      exact ⟨⟨g, t.v, t.u, t.hu, t.hv, fun h => ht ((hS t).2 h), ⟨hg', hg.1, hg.2⟩⟩, rfl, rfl⟩)
  rw [lev2.2] at h
  exact h

theorem K_eq : K = ((kill 0).ker ⊓ (kill 2).ker) ⊓ (kill 1).ker := by
  ext g
  simp only [K, MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one, Subgroup.mem_inf]
  tauto

end levels

/-- Upper unitriangular integer `4 × 4` matrices, by their entries. -/
structure U where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

theorem U.ext' {x y : U} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) (h4 : x.d = y.d)
    (h5 : x.e = y.e) (h6 : x.f = y.f) : x = y := by
  cases x; cases y; simp_all

/-- `a = m₁₂, b = m₂₃, c = m₃₄, d = m₁₃, e = m₂₄, f = m₁₄`. -/
instance : Mul U := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d + x.a * y.b,
  x.e + y.e + x.b * y.c, x.f + y.f + x.a * y.e + x.d * y.c⟩⟩
instance : One U := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Inv U := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d + x.a * x.b, -x.e + x.b * x.c,
  -x.f + x.a * x.e + x.d * x.c - x.a * x.b * x.c⟩⟩

@[simp] theorem mul_a (x y : U) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : U) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : U) : (x * y).c = x.c + y.c := rfl
@[simp] theorem mul_d (x y : U) : (x * y).d = x.d + y.d + x.a * y.b := rfl
@[simp] theorem mul_e (x y : U) : (x * y).e = x.e + y.e + x.b * y.c := rfl
@[simp] theorem mul_f (x y : U) : (x * y).f = x.f + y.f + x.a * y.e + x.d * y.c := rfl
@[simp] theorem one_a : (1 : U).a = 0 := rfl
@[simp] theorem one_b : (1 : U).b = 0 := rfl
@[simp] theorem one_c : (1 : U).c = 0 := rfl
@[simp] theorem one_d : (1 : U).d = 0 := rfl
@[simp] theorem one_e : (1 : U).e = 0 := rfl
@[simp] theorem one_f : (1 : U).f = 0 := rfl
@[simp] theorem inv_a (x : U) : (x⁻¹).a = -x.a := rfl
@[simp] theorem inv_b (x : U) : (x⁻¹).b = -x.b := rfl
@[simp] theorem inv_c (x : U) : (x⁻¹).c = -x.c := rfl
@[simp] theorem inv_d (x : U) : (x⁻¹).d = -x.d + x.a * x.b := rfl
@[simp] theorem inv_e (x : U) : (x⁻¹).e = -x.e + x.b * x.c := rfl
@[simp] theorem inv_f (x : U) :
    (x⁻¹).f = -x.f + x.a * x.e + x.d * x.c - x.a * x.b * x.c := rfl

instance : Group U := Group.ofLeftAxioms
  (fun x y z => by apply U.ext' <;> simp <;> ring)
  (fun x => by apply U.ext' <;> simp)
  (fun x => by apply U.ext' <;> simp <;> ring)

section second

open OMA.S_mo_220169_c2

/-- `x ↦ 1 + E₂₃`, `y ↦ 1 + E₁₂`, `z ↦ 1 + E₃₄`. -/
def φ : F →* U := FreeGroup.lift ![⟨0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩]

theorem φx : φ (of 0) = ⟨0, 1, 0, 0, 0, 0⟩ := by simp [φ]
theorem φy : φ (of 1) = ⟨1, 0, 0, 0, 0, 0⟩ := by simp [φ]
theorem φz : φ (of 2) = ⟨0, 0, 1, 0, 0, 0⟩ := by simp [φ]

theorem ex0 (g : F) : (φ g).a = (φ (kill 0 g)).a ∧ (φ g).c = (φ (kill 0 g)).c := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => fin_cases i <;> simp [kill, φx, φy, φz]
  | inv_of i h => simp [h.1, h.2]
  | mul x y hx hy => simp [hx.1, hx.2, hy.1, hy.2]

theorem ex1 (g : F) : (φ g).b = (φ (kill 1 g)).b ∧ (φ g).c = (φ (kill 1 g)).c ∧
    (φ g).e = (φ (kill 1 g)).e := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => fin_cases i <;> simp [kill, φx, φy, φz]
  | inv_of i h => simp [h.1, h.2.1, h.2.2]
  | mul x y hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

theorem ex2 (g : F) : (φ g).a = (φ (kill 2 g)).a ∧ (φ g).b = (φ (kill 2 g)).b ∧
    (φ g).d = (φ (kill 2 g)).d := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => fin_cases i <;> simp [kill, φx, φy, φz]
  | inv_of i h => simp [h.1, h.2.1, h.2.2]
  | mul x y hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

theorem A_ne : Subgroup.closure A ≠ K := by
  intro h
  have hle : Subgroup.closure A ≤ φ.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, w, hw, rfl⟩
    have h0 := ex0 u
    have h1 := ex1 v
    have h2 := ex2 w
    rw [MonoidHom.mem_ker.1 hu] at h0
    rw [MonoidHom.mem_ker.1 hv] at h1
    rw [MonoidHom.mem_ker.1 hw] at h2
    simp only [map_one, one_a, one_b, one_c, one_d, one_e] at h0 h1 h2
    obtain ⟨a1, a2⟩ := h0
    obtain ⟨b1, b2, b3⟩ := h1
    obtain ⟨c1, c2, c3⟩ := h2
    change φ _ = 1
    simp only [commutatorElement_def, map_mul, map_inv]
    apply U.ext' <;> simp [a1, a2, b1, b2, b3, c1, c2, c3] <;> ring
  have hmem : ⁅(of 1 : F), ⁅(of 0 : F), (of 2 : F)⁆⁆ ∈ K := by
    rw [K_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp [MonoidHom.mem_ker, commutatorElement_def, kill]
  rw [← h] at hmem
  have h3 := congrArg U.f (MonoidHom.mem_ker.1 (hle hmem))
  simp [commutatorElement_def, φx, φy, φz] at h3

end second

end OMA.P_mo_220169_c2

open OMA.P_mo_220169_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_220169_c2.main := by
  refine ⟨?_, A_ne⟩
  have hr := lev3.2.trans K_eq.symm
  refine ⟨FreeGroupBasis.ofRepr
    ((MonoidHom.ofInjective lev3.1).trans (MulEquiv.subgroupCongr hr)).symm, ?_⟩
  intro t
  change FreeGroup.lift OMA.S_mo_220169_c2.c (FreeGroup.of t) = _
  simp
