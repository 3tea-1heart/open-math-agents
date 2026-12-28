import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- Cyclic layers and p-group reductions inspired by Maghsoudi, Marušič, Miraftab,
https://arxiv.org/abs/2611.13415v1. -/
open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
/-!
Directed cyclic layers in the sense of Maghsoudi, Marušič, Miraftab,
arXiv:2611.13415, Lemma 2.4. We work directly on a set with a group action.
The proof below shrinks the group by component potentials after removing
one orbit of arcs at a time.
-/

open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop}

/-- A directed graph with no sources or sinks whose underlying graph is connected. -/
structure Base (R : V → V → Prop) : Prop where
  out (x : V) : ∃ y, R x y
  back (y : V) : ∃ x, R x y
  linked (x y : V) : EqvGen R x y

def Stable (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop :=
  ∀ (g : G) {x y : V}, R x y → R (g • x) (g • y)

def Follows (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop :=
  ∀ {x y z : V}, R x y → R x z → ∃ g : G, g • y = z

def Semiregular (G V : Type) [Group G] [MulAction G V] : Prop :=
  ∀ g : G, ∀ x : V, g • x = x → ∀ y : V, g • y = y

structure Layers (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop
    extends Base R where
  stable : Stable G R
  follows : Follows G R

def Deterministic (R : V → V → Prop) : Prop :=
  ∀ {x y z : V}, R x y → R x z → y = z

/-- A spanning directed cycle contained in R, allowing one- and two-vertex cycles. -/
def Tour (R : V → V → Prop) : Prop :=
  ∃ T : V → V → Prop, T ≤ R ∧ Base T ∧ Deterministic T

theorem Tour.mono (h : Tour T) (sub : T ≤ R) : Tour R := by
  obtain ⟨U,ut,base,det⟩ := h
  exact ⟨U,ut.trans sub,base,det⟩

theorem equiv_of_arcs {W : Type} {S : W → W → Prop} (f : V → W)
    (h : ∀ {x y}, R x y → EqvGen S (f x) (f y)) {x y : V} (path : EqvGen R x y) :
    EqvGen S (f x) (f y) := by
  induction path with
  | rel x y e => exact h e
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem Stable.walk (h : Stable G R) (g : G) {x y : V} (path : EqvGen R x y) :
    EqvGen R (g • x) (g • y) :=
  equiv_of_arcs (g • ·) (fun {_ _} e => .rel _ _ (h g e)) path

theorem fix_iff (U : V → Prop) (h : ∀ {x y}, R x y → (U x ↔ U y))
    {x y : V} (w : EqvGen R x y) : U x ↔ U y := by
  induction w with
  | rel x y e => exact h e
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- A component stabilizer in a group preserving a relation. -/
def componentGroup (x : V) (h : Stable G R) : Subgroup G where
  carrier := {g | EqvGen R x (g • x)}
  one_mem' := by simpa using EqvGen.refl (r := R) x
  mul_mem' := by
    intro g k hg hk
    simpa [mul_smul] using EqvGen.trans _ _ _ hg (h.walk g hk)
  inv_mem' := by
    intro g hg
    simpa using EqvGen.symm _ _ (h.walk g⁻¹ hg)

theorem component_mem (x : V) (h : Stable G R) {g k : G}
    (eq : EqvGen R (g • x) (k • x)) : g⁻¹*k ∈ componentGroup x h := by
  change EqvGen R x ((g⁻¹*k) • x)
  simpa [mul_smul] using h.walk g⁻¹ eq

/-- Every component of a spanning subgraph with an outgoing arc at each
vertex meets every orbit of the original action. -/
theorem covers_components (h : Layers G R) (sub : T ≤ R) (stable : Stable G T)
    (out : ∀ x, ∃ y, T x y) (x y : V) : ∃ g : G, EqvGen T (g • x) y := by
  let U := fun z : V => ∃ g : G, EqvGen T (g • x) z
  have invariant (z : V) (k : G) : U z ↔ U (k • z) := by
    constructor
    · rintro ⟨g,e⟩
      exact ⟨k*g,by simpa [mul_smul] using stable.walk k e⟩
    · rintro ⟨g,e⟩
      exact ⟨k⁻¹*g,by simpa [mul_smul] using stable.walk k⁻¹ e⟩
  have steps : ∀ {a b : V}, R a b → (U a ↔ U b) := by
    intro a b e
    obtain ⟨c,f⟩ := out a
    obtain ⟨k,rfl⟩ := h.follows (sub a c f) e
    refine Iff.trans ?_ (invariant c k)
    exact ⟨fun ⟨g,t⟩ => ⟨g,.trans _ _ _ t (.rel _ _ f)⟩,
      fun ⟨g,t⟩ => ⟨g,.trans _ _ _ t (.symm _ _ (.rel _ _ f))⟩⟩
  exact (fix_iff U steps (h.linked x y)).mp ⟨1,by simpa using EqvGen.refl (r := T) x⟩

theorem linked_of_component_top (x : V) (h : Stable G R)
    (cover : ∀ y, ∃ g : G, EqvGen R (g • x) y)
    (full : componentGroup x h = ⊤) : ∀ a b, EqvGen R a b := by
  have all (y : V) : EqvGen R x y := by
    obtain ⟨g,t⟩ := cover y
    have hg : g ∈ componentGroup x h := full ▸ Subgroup.mem_top g
    exact .trans _ _ _ hg t
  exact fun a b => .trans _ _ _ (.symm _ _ (all a)) (all b)

end Gillibert.Two.Layer
end

section
open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop} {x y : V}

def SameArc (G : Type) [Group G] [MulAction G V] (x y a b : V) : Prop :=
  ∃ g : G, g • x = a ∧ g • y = b

def eraseOrbit (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) (x y : V) :
    V → V → Prop := fun a b => R a b ∧ ¬ SameArc G x y a b

theorem SameArc.smul (g : G) {a b : V} (t : SameArc G x y a b) :
    SameArc G x y (g • a) (g • b) := by
  obtain ⟨k,rfl,rfl⟩ := t
  exact ⟨g*k,mul_smul _ _ _,mul_smul _ _ _⟩

theorem Semiregular.equal (h : Semiregular G V) {a b : G} {x : V} (e : a • x = b • x)
    (y : V) : a • y = b • y := by
  apply smul_left_cancel a⁻¹
  rw [inv_smul_smul,← mul_smul]
  exact (h _ x (by rw [mul_smul,← e,inv_smul_smul]) y).symm

theorem stable_erase (h : Stable G R) (x y : V) : Stable G (eraseOrbit G R x y) := by
  intro g a b e
  refine ⟨h g e.1,fun t => e.2 ?_⟩
  simpa using t.smul g⁻¹

theorem regular_erase (h : Layers G R) (free : Semiregular G V)
    (hy : R x y) {z : V} (hz : R x z) (ne : y ≠ z) :
    (∀ a, ∃ b, eraseOrbit G R x y a b) ∧ (∀ b, ∃ a, eraseOrbit G R x y a b) := by
  let T := eraseOrbit G R x y
  have stable := stable_erase h.stable x y
  have remain : T x z := by
    refine ⟨hz,?_⟩
    rintro ⟨g,e,f⟩
    exact ne ((free g x e y).symm.trans f)
  constructor
  · intro a
    obtain ⟨b,e⟩ := h.out a
    by_cases t : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := t
      exact ⟨g • z,stable g remain⟩
    · exact ⟨b,e,t⟩
  · intro b
    obtain ⟨a,e⟩ := h.back b
    by_cases t : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := t
      obtain ⟨k,hk⟩ := h.follows hz hy
      exact ⟨g • k • x,stable g (by simpa only [hk] using stable k remain)⟩
    · exact ⟨a,e,t⟩

theorem eq_of_arcs {W : Type} (f : V → W)
    (h : ∀ {a b}, T a b → f a = f b) {a b : V} (e : EqvGen T a b) : f a = f b := by
  induction e with
  | rel x y e => exact h e
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- Descend the coloring by components to a quotient of the acting group. -/
theorem coloring (x : V) (s : Stable G T)
    (cover : ∀ y, ∃ g : G, EqvGen T (g • x) y)
    (M : Subgroup G) [M.Normal] (le : componentGroup x s ≤ M) :
    ∃ f : V → G ⧸ M, (∀ g : G, ∀ v, f (g • v) = (QuotientGroup.mk' M) g * f v) ∧
      ∀ a b, T a b → f a = f b := by
  choose t path using cover
  let q := QuotientGroup.mk' M
  refine ⟨fun y => q (t y),?_,?_⟩
  · intro g v
    rw [← map_mul]
    apply QuotientGroup.eq.mpr
    apply le
    apply component_mem
    exact .trans _ _ _ (path _) (.symm _ _ (by simpa [mul_smul] using s.walk g (path v)))
  · intro a b e
    apply QuotientGroup.eq.mpr
    apply le
    apply component_mem
    exact .trans _ _ _ (path a) (.trans _ _ _ (.rel _ _ e) (.symm _ _ (path b)))

theorem nonzero_jump (h : Base R) (x y : V) (M : Subgroup G) [M.Normal] (ne : M ≠ ⊤)
    (f : V → G ⧸ M) (act : ∀ g : G, ∀ v, f (g • v) = (QuotientGroup.mk' M) g * f v)
    (flat : ∀ a b, eraseOrbit G R x y a b → f a = f b) :
    f y * (f x)⁻¹ ≠ 1 := by
  intro eq
  have e : f y = f x := mul_inv_eq_one.mp eq
  have along : ∀ {a b}, R a b → f a = f b := by
    intro a b t
    by_cases omitE : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := omitE
      rw [act,act,e]
    · exact flat _ _ ⟨t,omitE⟩
  apply ne
  apply top_unique
  intro g _
  have g1 := eq_of_arcs f along (h.linked (g • x) x)
  rw [act] at g1
  exact (QuotientGroup.eq_one_iff _).mp (mul_right_cancel (g1.trans (one_mul _).symm))

variable [Finite G] {p : ℕ} [Fact p.Prime]

omit [Finite G] in
theorem coatom_hom (gp : IsPGroup p G) (M : Subgroup G) [M.Normal] (co : IsCoatom M)
    (d : G ⧸ M) (ne : d ≠ 1) :
    ∃ f : (G ⧸ M) →* Multiplicative (ZMod p), f d = Multiplicative.ofAdd 1 := by
  let q := QuotientGroup.mk' M
  let L := (Subgroup.zpowers d).comap q
  have lt : M < L := by
    apply lt_of_le_of_ne
    · intro x hx
      change q x ∈ Subgroup.zpowers d
      rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact Subgroup.one_mem _
    · intro e
      obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective M d
      have xm : x ∈ M := by
        rw [e]
        change (QuotientGroup.mk' M) x ∈ Subgroup.zpowers d
        rw [hx]
        exact Subgroup.mem_zpowers _
      exact ne (hx.symm.trans ((QuotientGroup.eq_one_iff _).mpr xm))
  have gen : ∀ z, z ∈ Subgroup.zpowers d := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M z
    exact (show x ∈ L by rw [co.2 _ lt]; trivial)
  have dvd : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣ orderOf d := by
    change addOrderOf (1 : ZMod p) ∣ orderOf d
    rw [ZMod.addOrderOf_one]
    exact (gp.to_quotient M).dvd_orderOf ne
  exact ⟨monoidHomOfForallMemZpowers gen dvd,monoidHomOfForallMemZpowers_apply_gen gen dvd⟩

/-- In a minimal connected system, every removable orbit induces a potential
which increases by one exactly on that orbit. -/
theorem potential (gp : IsPGroup p G) (h : Layers G R) (x y : V)
    (out : ∀ a, ∃ b, eraseOrbit G R x y a b)
    (bad : ¬ ∀ a b, EqvGen (eraseOrbit G R x y) a b) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (f : V → ZMod p),
      (∀ g : G, ∀ v, f (g • v) = Multiplicative.toAdd (χ g) + f v) ∧
      ∀ a b, R a b → f b - f a = if SameArc G x y a b then 1 else 0 := by
  let T := eraseOrbit G R x y
  have s : Stable G T := stable_erase h.stable x y
  have cover := covers_components h (show T ≤ R from fun _ _ e => e.1) s out x
  have proper : componentGroup x s ≠ ⊤ := fun e => bad (linked_of_component_top x s cover e)
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left proper
  have : Group.IsNilpotent G := gp.isNilpotent
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  obtain ⟨c,act,flat⟩ := coloring x s cover M le
  have non := nonzero_jump h.toBase x y M co.1 c act flat
  obtain ⟨u,hu⟩ := coatom_hom gp M co _ non
  let χ := u.comp (QuotientGroup.mk' M)
  let f := fun v => Multiplicative.toAdd (u (c v))
  have a (g : G) (v : V) : f (g • v) = Multiplicative.toAdd (χ g) + f v := by
    unfold f
    rw [act,map_mul]
    rfl
  refine ⟨χ,f,a,?_⟩
  intro j k e
  split_ifs with same
  · obtain ⟨g,rfl,rfl⟩ := same
    rw [a,a,add_sub_add_left_eq_sub,sub_eq_add_neg]
    rw [map_mul,map_inv] at hu
    exact congrArg Multiplicative.toAdd hu
  · apply sub_eq_zero.mpr
    exact congrArg (fun z => Multiplicative.toAdd (u z)) (flat j k ⟨e,same⟩).symm

end Gillibert.Two.Layer
end

section
open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop}
    {x y : V} [Finite V] {p : ℕ} [Fact p.Prime]

/-- A potential with unit increment across one layer cannot be constant
on each layer. The sum of its increments around the quotient would be one. -/
theorem jump_not_invariant (h : Layers G R) (x : V)
    (f : V → ZMod p) (inc : ∀ a b, R a b → f b - f a = if a ∈ orbit G x then 1 else 0) :
    ¬ ∀ (g : G) (v : V), f (g • v) = f v := by
  intro inv
  let Q := Set.range (orbit G : V → Set V)
  let q := fun v : V => (⟨orbit G v,v,rfl⟩ : Q)
  have eq (a b : V) : q a = q b ↔ a ∈ orbit G b := by
    exact (Subtype.ext_iff.trans orbit_eq_iff)
  have sur : Function.Surjective q := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  choose r hr using (show ∀ z, ∃ v, q v = z from sur)
  choose u hu using h.out
  let next := fun z : Q => q (u (r z))
  have step (a b : V) (ab : R a b) : next (q a) = q b := by
    obtain ⟨g,e⟩ := mem_orbit_iff.mp ((eq _ _).mp (hr (q a)))
    have t : R (r (q a)) (g • b) := e ▸ h.stable g ab
    obtain ⟨k,d⟩ := h.follows t (hu (r (q a)))
    exact (eq _ _).mpr ⟨k*g,(mul_smul _ _ _).trans d⟩
  have onto : Function.Surjective next := by
    intro z
    obtain ⟨v,rfl⟩ := sur z
    obtain ⟨a,e⟩ := h.back v
    exact ⟨q a,step _ _ e⟩
  let nice := Equiv.ofBijective next ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  let F := fun z : Q => f (r z)
  have fq (v : V) : F (q v) = f v := by
    obtain ⟨g,e⟩ := mem_orbit_iff.mp ((eq _ _).mp (hr (q v)))
    exact (congrArg f e.symm).trans (inv g v)
  have one (z : Q) : F (nice z) - F z = if z = q x then 1 else 0 := by
    obtain ⟨v,rfl⟩ := sur z
    change F (next (q v)) - _ = _
    rw [step _ _ (hu v),fq,fq,inc _ _ (hu v)]
    simp only [eq]
  let _ := Fintype.ofFinite Q
  have bad : (0 : ZMod p) = 1 := by
    calc
      _ = ∑ z : Q, (F (nice z) - F z) := by
        rw [Finset.sum_sub_distrib,nice.sum_comp F,sub_self]
      _ = _ := by simp [one]
  exact zero_ne_one bad

variable [Finite G]

theorem sum_potentials (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V)
    (min : ∀ T : V → V → Prop, T ≤ R → Layers G T → R ≤ T)
    {z : V} (hy : R x y) (hz : R x z) (ne : y ≠ z) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (f : V → ZMod p),
      (∀ g : G, ∀ v, f (g • v) = Multiplicative.toAdd (χ g) + f v) ∧
      ∀ a b, R a b → f b - f a = if a ∈ orbit G x then 1 else 0 := by
  let A := {w : V // R x w}
  let _ := Fintype.ofFinite A
  have reg (w : A) :
      (∀ a, ∃ b, eraseOrbit G R x w a b) ∧ (∀ b, ∃ a, eraseOrbit G R x w a b) := by
    by_cases wy : (w:V) = y
    · exact regular_erase h free w.2 hz (wy ▸ ne)
    · exact regular_erase h free w.2 hy wy
  have bad (w : A) : ¬ ∀ a b, EqvGen (eraseOrbit G R x w) a b := by
    intro linked
    have le := min (eraseOrbit G R x w) (fun _ _ e => e.1)
      ⟨⟨(reg w).1,(reg w).2,linked⟩,stable_erase h.stable x w,
        fun {_ _ _} e d => h.follows e.1 d.1⟩
    exact (le x w w.2).2 ⟨1,one_smul _ _,one_smul _ _⟩
  have p' (w : A) := potential gp h x w (reg w).1 (bad w)
  choose χ f act inc using p'
  refine ⟨∏ w, χ w,fun v => ∑ w, f w v,?_,?_⟩
  · intro g v
    simp only [act,MonoidHom.finsetProd_apply,toAdd_prod,Finset.sum_add_distrib]
  · intro a b e
    rw [← Finset.sum_sub_distrib]
    simp_rw [fun w => inc w a b e]
    split_ifs with m
    · obtain ⟨g,rfl⟩ := mem_orbit_iff.mp m
      have ex : R x (g⁻¹ • b) := by simpa using h.stable g⁻¹ e
      let w : A := ⟨_,ex⟩
      have same : SameArc G x w (g • x) b := ⟨g,rfl,smul_inv_smul _ _⟩
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
      · exact if_pos same
      · intro t _ nt
        apply if_neg
        rintro ⟨k,d,u⟩
        rw [free.equal d t] at u
        exact nt (Subtype.ext ((smul_eq_iff_eq_inv_smul g).mp u))
    · apply Finset.sum_eq_zero
      intro t _
      exact if_neg (fun ⟨g,d,_⟩ => m ⟨g,d⟩)

theorem shrink (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V)
    (min : ∀ T : V → V → Prop, T ≤ R → Layers G T → R ≤ T)
    (bad : ¬ Deterministic R) : ∃ K : Subgroup G, K < ⊤ ∧ Layers K R := by
  unfold Deterministic at bad
  push Not at bad
  obtain ⟨x,y,z,hy,hz,ne⟩ := bad
  obtain ⟨χ,f,act,inc⟩ := sum_potentials gp h free min hy hz ne
  refine ⟨χ.ker,lt_top_iff_ne_top.mpr ?_,h.toBase,fun g => h.stable g.1,?_⟩
  · intro full
    apply jump_not_invariant h x f inc
    intro g v
    have m : χ g = 1 := MonoidHom.mem_ker.mp (full ▸ Subgroup.mem_top g)
    rw [act,m]
    exact zero_add _
  · intro a b c e d
    obtain ⟨g,rfl⟩ := h.follows e d
    have ef : f (g • b) = f b :=
      sub_left_inj.mp ((inc a _ d).trans (inc a b e).symm)
    have m : g ∈ χ.ker := by
      apply MonoidHom.mem_ker.mpr
      apply Multiplicative.toAdd.injective
      rw [act] at ef
      exact add_right_cancel (ef.trans (zero_add _).symm)
    exact ⟨⟨g,m⟩,rfl⟩

/-- Directed cyclic-layer theorem for p-groups. -/
theorem cyclic_layers {G : Type} [Group G] [Finite G] [MulAction G V] {R : V → V → Prop}
    (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V) :
    Tour R := by
  let family := {T : V → V → Prop | T ≤ R ∧ Layers G T}
  obtain ⟨T,⟨sub,ht⟩,min⟩ := (Set.toFinite family).exists_minimal
    (show family.Nonempty from ⟨R,le_rfl,h⟩)
  by_cases det : Deterministic T
  · exact ⟨T,sub,ht.toBase,det⟩
  obtain ⟨K,lt,lay⟩ := shrink gp ht free
    (fun U ut hu => min ⟨ut.trans sub,hu⟩ ut) det
  have fk : Semiregular K V := fun g x e => free g x e
  exact (cyclic_layers (G := K) (R := T) (gp.to_subgroup K) lay fk).mono sub
termination_by Nat.card G
decreasing_by
  have le := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr lt)
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at le
  exact lt_of_lt_of_eq (show Nat.card K < Nat.card (⊤ : Subgroup G) from le) Subgroup.card_top


end Gillibert.Two.Layer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {P W : Subgroup G} {p : ℕ}

def FixGenerated (W : Subgroup G) (V : Type) [MulAction G V] : Prop :=
  ∀ L : Subgroup G, (∀ g ∈ W, ∀ v : V, g • v = v → g ∈ L) → W ≤ L

theorem Semiregular.mono (h : Semiregular P V) (le : W ≤ P) : Semiregular W V :=
  fun g => h ⟨g,le g.2⟩

theorem semi_bot : Semiregular (⊥ : Subgroup G) V := by
  intro g _ _ v
  rw [Subgroup.smul_def,Subgroup.mem_bot.mp g.2,one_smul]

theorem semi_kernel (h : Semiregular P V) :
    Semiregular (P ⊔ (toPermHom G V).ker : Subgroup G) V := by
  intro g x e y
  rw [Subgroup.smul_def] at e ⊢
  obtain ⟨a,ha,b,hb,m⟩ := Subgroup.mem_sup_of_normal_right.mp g.2
  have trivial (z : V) : b • z = z := Equiv.ext_iff.mp (MonoidHom.mem_ker.mp hb) z
  rw [← m,mul_smul,trivial] at e ⊢
  exact h ⟨a,ha⟩ x e y

theorem power_witness {v : V} (n : ℕ) {g : G}
    (mem : g ∈ W) (fix : g • v = v) (bad : ∃ y : V, g • y ≠ y) (pow : g^(p^n) = 1) :
    ∃ w ∈ W, w • v = v ∧ (∃ y : V, w • y ≠ y) ∧ w^p ∈ (toPermHom G V).ker := by
  induction n generalizing g with
  | zero =>
    simp at pow
    obtain ⟨y,e⟩ := bad
    exact (e (by rw [pow,one_smul])).elim
  | succ n ih =>
    by_cases h : g^p ∈ (toPermHom G V).ker
    · exact ⟨g,mem,fix,bad,h⟩
    have fix' : g^p • v = v := mem_stabilizer_iff.mp ((stabilizer G v).pow_mem fix _)
    have bad' : ∃ y : V, g^p • y ≠ y := by
      by_contra! contra
      exact h (MonoidHom.mem_ker.mpr (Equiv.ext contra))
    rw [pow_succ',pow_mul] at pow
    exact ih (W.pow_mem mem _) fix' bad' pow

theorem central_step [Finite G] [Fact p.Prime] (gp : IsPGroup p P)
    (bad : ¬ Semiregular P V) :
    ∃ n : ℕ, ¬ Semiregular (P.lowerCentralSeries n) V ∧
      Semiregular (P.lowerCentralSeries (n+1)) V := by
  obtain ⟨m,e⟩ := (P.isNilpotent_iff_lowerCentralSeries).mp gp.isNilpotent
  have some : ∃ n, Semiregular (P.lowerCentralSeries n) V :=
    ⟨m,by rw [e]; exact semi_bot⟩
  have nz : Nat.find some ≠ 0 := by
    intro eq
    have h := Nat.find_spec some
    rw [eq,Subgroup.lowerCentralSeries_zero] at h
    exact bad h
  let n := Nat.find some - 1
  have hn : n + 1 = Nat.find some := Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)
  exact ⟨n,Nat.find_min some (show n < Nat.find some by omega),by rw [hn]; exact Nat.find_spec some⟩

theorem closure_powers {D : Subgroup G} [D.Normal] {u : G} (up : u^p ∈ D)
    (comm : ⁅Subgroup.normalClosure {u},Subgroup.normalClosure {u}⁆ ≤ D)
    (w : G) (hw : w ∈ Subgroup.normalClosure {u}) : w^p ∈ D := by
  let q := QuotientGroup.mk' D
  suffices q w ^ p = 1 by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [← QuotientGroup.mk'_apply D,map_pow]
    exact this
  change w ∈ Subgroup.closure (Group.conjugatesOfSet {u}) at hw
  induction hw using Subgroup.closure_induction with
  | one => simp
  | mem z hz =>
    obtain ⟨a,ha,e⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain ⟨g,rfl⟩ := isConj_iff.mp e
    rw [← map_pow,conj_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.Normal.conj_mem inferInstance _ up _)
  | mul x y hx hy ix iy =>
    have c : Commute (q x) (q y) := by
      rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (comm (Subgroup.commutator_mem_commutator hx hy))
    rw [map_mul,c.mul_pow,ix,iy,one_mul]
  | inv x _ ih => rw [map_inv,inv_pow,ih,inv_one]

/-- At the last obstructed step of the lower central series, take the
normal closure of a stabilizer element whose action has order p. -/
theorem exists_section [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (bad : ¬ Semiregular P V) :
    ∃ W D : Subgroup G, W.Normal ∧ W ≤ P ∧ ¬ Semiregular W V ∧ FixGenerated W V ∧
      D ≤ W ∧ Semiregular D V ∧ ⁅W,P⁆ ≤ D ∧ ∀ w ∈ W, w^p ∈ D := by
  obtain ⟨n,fail,ok⟩ := central_step gp bad
  let L := P.lowerCentralSeries n
  let U := P.lowerCentralSeries (n+1) ⊔ (toPermHom G V).ker
  have lp : L ≤ P := P.lowerCentralSeries_le_self n
  unfold Semiregular at fail
  push Not at fail
  obtain ⟨g,v,fix,y,move⟩ := fail
  obtain ⟨m,pow⟩ := gp ⟨g,lp g.2⟩
  obtain ⟨u,hu,uv,⟨z,uz⟩,up⟩ := power_witness (p := p) m g.2
    (show (g:G) • v = v from fix) ⟨y,move⟩ (congrArg P.subtype pow)
  let W := Subgroup.normalClosure {u}
  have uw : u ∈ W := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have wl : W ≤ L := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hu)
  have wp := wl.trans lp
  have cu : ⁅W,P⁆ ≤ U := (Subgroup.commutator_mono wl le_rfl).trans le_sup_left
  refine ⟨W,W ⊓ U,inferInstance,wp,fun h => uz (h ⟨u,uw⟩ v uv z),?_,inf_le_left,
    (semi_kernel ok).mono inf_le_right,le_inf (Subgroup.commutator_le_left _ _) cu,?_⟩
  · intro K k
    unfold W
    apply (Subgroup.closure_le _).mpr
    intro a ha
    have aw : a ∈ W := Subgroup.conjugatesOfSet_subset_normalClosure ha
    obtain ⟨b,hb,e⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp hb
    obtain ⟨x,rfl⟩ := isConj_iff.mp e
    apply k _ aw (x • v)
    simp only [mul_smul,inv_smul_smul,uv]
  · intro w hw
    exact ⟨W.pow_mem hw _,closure_powers
      (show u^p ∈ U from (show (toPermHom G V).ker ≤ U from le_sup_right) up)
      ((Subgroup.commutator_mono le_rfl wp).trans cu) w hw⟩

end Gillibert.Two.Layer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {P W N D : Subgroup G} {p : ℕ}

def Transitive (G V : Type) [Group G] [MulAction G V] : Prop :=
  ∀ x y : V, ∃ g : G, g • x = y

def AtMostTwo (P : Subgroup G) (V : Type) [MulAction G V] : Prop :=
  ∃ x y : V, ∀ z, z ∈ orbit P x ∨ z ∈ orbit P y

theorem Semiregular.card (h : Semiregular N V) (x y : V) :
    (orbit N x).ncard = (orbit N y).ncard := by
  have eq : stabilizer N x = stabilizer N y := by
    ext g
    rw [mem_stabilizer_iff,mem_stabilizer_iff]
    exact ⟨fun e => h g x e y,fun e => h g y e x⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_congr (orbitEquivQuotientStabilizer N x),
    Nat.card_congr (orbitEquivQuotientStabilizer N y),eq]

theorem normal_orbit [h : W.Normal] (g : G) (x : V) :
    (fun z : V => g • z) '' orbit W x = orbit W (g • x) := by
  ext y
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨⟨_,h.conj_mem _ w.2 g⟩,by simp [Subgroup.smul_def,mul_smul]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨⟨_,h.conj_mem' _ w.2 g⟩,rfl⟩,by simp [Subgroup.smul_def,mul_smul]⟩

theorem normal_card [W.Normal] (tr : Transitive G V) (x y : V) :
    (orbit W x).ncard = (orbit W y).ncard := by
  obtain ⟨g,rfl⟩ := tr x y
  rw [← normal_orbit]
  exact (Set.ncard_image_of_injective _ (fun _ _ h => smul_left_cancel g h)).symm

theorem orbit_sub (le : N ≤ W) (x : V) : orbit N x ⊆ orbit W x := by
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨n,le n.2⟩,rfl⟩

/-- N and the W-stabilizer of a vertex together. -/
def fiber (N W : Subgroup G) (x : V) := N ⊔ W ⊓ stabilizer G x

theorem fiber_smul [h : W.Normal] (comm : ⁅W,P⁆ ≤ N)
    (x : V) (g : P) : fiber N W (g • x) ≤ fiber N W x := by
  refine sup_le le_sup_left ?_
  rintro w ⟨hw,fix⟩
  have f : (g:G)⁻¹*w*g ∈ W ⊓ stabilizer G x := by
    refine ⟨h.conj_mem' _ hw _,mem_stabilizer_iff.mpr ?_⟩
    change w • ((g:G) • x) = (g:G) • x at fix
    rw [mul_smul,mul_smul,fix,inv_smul_smul]
  have c := comm (Subgroup.commutator_mem_commutator hw (P.inv_mem g.2))
  have m := (fiber N W x).mul_mem ((show N ≤ fiber N W x from le_sup_left) c)
    ((show W ⊓ stabilizer G x ≤ fiber N W x from le_sup_right) f)
  simpa [commutatorElement_def,mul_assoc] using m

theorem orbit_of_fiber (nw : N ≤ W) (norm : W ≤ Subgroup.normalizer (N : Set G))
    {x : V} (full : W ≤ fiber N W x) : orbit N x = orbit W x := by
  refine Set.Subset.antisymm (orbit_sub nw x) ?_
  rintro _ ⟨w,rfl⟩
  have m : (w:G) ∈ (↑(N ⊔ W ⊓ stabilizer G x) : Set G) := full w.2
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ (inf_le_left.trans norm)] at m
  obtain ⟨a,ha,b,hb,e⟩ := m
  refine ⟨⟨a,ha⟩,?_⟩
  have bx : b • x = x := hb.2
  change a • x = (w:G) • x
  change a*b = (w:G) at e
  rw [← e,mul_smul,bx]

theorem outside_two {U L : Subgroup G} (h : ¬ W ≤ U) (k : ¬ W ≤ L) :
    ∃ w ∈ W, w ∉ U ∧ w ∉ L := by
  obtain ⟨x,hx,xu⟩ := Set.not_subset.mp h
  obtain ⟨y,hy,yl⟩ := Set.not_subset.mp k
  by_cases xl : x ∈ L
  · by_cases yu : y ∈ U
    · exact ⟨x*y,W.mul_mem hx hy,fun e => xu ((U.mul_mem_cancel_right yu).mp e),
        fun e => yl ((L.mul_mem_cancel_left xl).mp e)⟩
    · exact ⟨y,hy,yu,yl⟩
  · exact ⟨x,hx,xu,xl⟩

theorem prime_step {U : Subgroup G} (hp : p.Prime) {w : G} (out : w ∉ U)
    (pow : w^p ∈ N) (le : N ≤ U) {i : ℕ} (wi : w^i ∈ U) : w^i ∈ N := by
  by_cases dvd : p ∣ i
  · obtain ⟨k,rfl⟩ := dvd
    rw [pow_mul]
    exact N.pow_mem pow _
  have cop := hp.coprime_iff_not_dvd.mpr dvd
  have e : (1:ℤ) = p * p.gcdA i + i * p.gcdB i := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  exfalso
  apply out
  have t := U.mul_mem (U.zpow_mem (le pow) (p.gcdA i)) (U.zpow_mem wi (p.gcdB i))
  rwa [← zpow_natCast w p,← zpow_natCast w i,← zpow_mul,← zpow_mul,← zpow_add,← e,zpow_one] at t

theorem enlarge_semi [Finite G] (hp : p.Prime) (semi : Semiregular N V)
    (nw : N ≤ W) (norm : W ≤ Subgroup.normalizer (N : Set G))
    {w : G} (hw : w ∈ W) (out : ∀ x : V, w ∉ fiber N W x) (pow : w^p ∈ N) :
    Semiregular (N ⊔ Subgroup.zpowers w : Subgroup G) V := by
  intro g x fix
  have gg : (g:G) ∈ W := (sup_le nw (Subgroup.zpowers_le.mpr hw)) g.2
  have gf : (g:G) ∈ fiber N W x := (show W ⊓ stabilizer G x ≤ fiber N W x from le_sup_right)
    ⟨gg,fix⟩
  have m : (g:G) ∈ (↑(N ⊔ Subgroup.zpowers w) : Set G) := g.2
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ ((Subgroup.zpowers_le.mpr hw).trans norm)] at m
  obtain ⟨a,ha,b,hb,e⟩ := m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hb)
  have nf : N ≤ fiber N W x := le_sup_left
  rw [← e] at gf
  have wi := ((fiber N W x).mul_mem_cancel_left (nf ha)).mp gf
  have gn : (g:G) ∈ N := e ▸ N.mul_mem ha (prime_step hp (out x) pow nf wi)
  exact semi ⟨g,gn⟩ x fix

/-- In a central elementary abelian section, at most two stabilizer images
of the same size admit a common complement. The preimage N acts
semiregularly and has the same orbits as W. -/
theorem common_subgroup [Finite G] [Finite V] [W.Normal] (hp : p.Prime)
    (tr : Transitive G V) (two : AtMostTwo P V) (wp : W ≤ P)
    (dw : D ≤ W) (sd : Semiregular D V) (comm : ⁅W,P⁆ ≤ D) (pow : ∀ w ∈ W, w^p ∈ D) :
    ∃ N : Subgroup G, N ≤ W ∧ Semiregular N V ∧ ∀ x : V, orbit N x = orbit W x := by
  let Good := fun A : Subgroup G => A ≤ W ∧ Semiregular A V
  have base : Good D := ⟨dw,sd⟩
  obtain ⟨N,dn,⟨nw,sn⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have cn := comm.trans dn
  have norm : W ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.le_normalizer_iff_commutator_le_left.mpr ((Subgroup.commutator_mono nw wp).trans cn)
  obtain ⟨x,y,cover⟩ := two
  have one : ∃ v : V, W ≤ fiber N W v := by
    by_contra! h
    obtain ⟨w,hw,hx,hy⟩ := outside_two (h x) (h y)
    have out (z : V) : w ∉ fiber N W z := by
      intro hz
      rcases cover z with ⟨g,rfl⟩ | ⟨g,rfl⟩
      · exact hx (fiber_smul cn x g hz)
      · exact hy (fiber_smul cn y g hz)
    have j : Good (N ⊔ Subgroup.zpowers w) :=
      ⟨sup_le nw (Subgroup.zpowers_le.mpr hw),enlarge_semi hp sn nw norm hw out (dn (pow w hw))⟩
    have le := max j le_sup_left
    exact hx ((show N ≤ fiber N W x from le_sup_left) ((Subgroup.zpowers_le.mp (le_sup_right.trans le))))
  obtain ⟨v,hv⟩ := one
  refine ⟨N,nw,sn,fun z => Set.eq_of_subset_of_ncard_le (orbit_sub nw z) ?_⟩
  rw [sn.card z v,normal_card (W := W) tr z v,orbit_of_fiber nw norm hv]

end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W : Subgroup G} {R : V → V → Prop} {q : V → Y}

structure Projection (W : Subgroup G) (q : V → Y) : Prop where
  onto : Function.Surjective q
  act (g : G) (x : V) : q (g • x) = g • q x
  fibers (x y : V) : q x = q y ↔ x ∈ orbit W y

theorem exists_projection (V : Type) [MulAction G V] (W : Subgroup G) [W.Normal] :
    ∃ (Y : Type) (_ : MulAction G Y) (q : V → Y), Projection W q := by
  let Q := orbitRel.Quotient W V
  let q : V → Q := Quotient.mk _
  have well (g : G) {x y : V} (h : orbitRel W V x y) :
      orbitRel W V (g • x) (g • y) := by
    apply orbitRel_apply.mpr
    rw [← normal_orbit]
    exact ⟨x,orbitRel_apply.mp h,rfl⟩
  let a : MulAction G Q := {
    smul := fun g => Quotient.map (g • ·) (fun _ _ h => well g h)
    one_smul := by
      intro x
      obtain ⟨v,rfl⟩ := Quotient.exists_rep x
      exact congrArg q (one_smul _ v)
    mul_smul := by
      intro g k x
      obtain ⟨v,rfl⟩ := Quotient.exists_rep x
      exact congrArg q (mul_smul g k v) }
  exact ⟨Q,a,q,Quotient.exists_rep,fun _ _ => rfl,fun _ _ => Quotient.eq.trans orbitRel_apply⟩

theorem Projection.card_lt [Finite V] (proj : Projection W q) (bad : ¬ Semiregular W V) :
    Nat.card Y < Nat.card V := by
  have le := Nat.card_le_card_of_surjective q proj.onto
  refine lt_of_le_of_ne le ?_
  intro h
  have bij := (Nat.bijective_iff_surjective_and_card q).mpr ⟨proj.onto,h.symm⟩
  exact bad (fun g _ _ y => bij.1 ((proj.fibers _ _).mpr ⟨g,rfl⟩))

theorem Projection.transitive (proj : Projection W q) (tr : Transitive G V) :
    Transitive G Y := by
  intro x y
  obtain ⟨a,rfl⟩ := proj.onto x
  obtain ⟨b,rfl⟩ := proj.onto y
  obtain ⟨g,rfl⟩ := tr a b
  exact ⟨g,(proj.act _ _).symm⟩

theorem Projection.two (proj : Projection W q) (two : AtMostTwo P V) : AtMostTwo P Y := by
  obtain ⟨a,b,t⟩ := two
  refine ⟨q a,q b,?_⟩
  intro z
  obtain ⟨v,rfl⟩ := proj.onto z
  rcases t v with ⟨g,rfl⟩|⟨g,rfl⟩
  · exact Or.inl ⟨g,(proj.act g _).symm⟩
  · exact Or.inr ⟨g,(proj.act g _).symm⟩

def imageRel (q : V → Y) (R : V → V → Prop) (x y : Y) : Prop :=
  ∃ a b : V, q a = x ∧ q b = y ∧ R a b

theorem Projection.image_stable (proj : Projection W q) (s : Stable G R) :
    Stable G (imageRel q R) := by
  rintro g _ _ ⟨a,b,rfl,rfl,e⟩
  exact ⟨g • a,g • b,proj.act _ _,proj.act _ _,s g e⟩

theorem Projection.quot_eq (proj : Projection W q) (g : W) (x : V) :
    q (g • x) = q x := (proj.fibers _ _).mpr ⟨g,rfl⟩

theorem Projection.preimage_out (proj : Projection W q) (s : Stable G R)
    {a : V} {z : Y} (e : imageRel q R (q a) z) : ∃ b, R a b ∧ q b = z := by
  obtain ⟨b,c,h,rfl,t⟩ := e
  obtain ⟨g,rfl⟩ := (proj.fibers _ _).mp h.symm
  exact ⟨g • c,s g t,proj.quot_eq g c⟩

theorem Projection.preimage_back (proj : Projection W q) (s : Stable G R)
    {b : V} {z : Y} (e : imageRel q R z (q b)) : ∃ a, R a b ∧ q a = z := by
  obtain ⟨a,c,rfl,h,t⟩ := e
  obtain ⟨g,rfl⟩ := (proj.fibers _ _).mp h.symm
  exact ⟨g • a,s g t,proj.quot_eq g a⟩

theorem Projection.image_base (proj : Projection W q) (h : Base R) : Base (imageRel q R) where
  out x := by
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,e⟩ := h.out a
    exact ⟨q b,a,b,rfl,rfl,e⟩
  back y := by
    obtain ⟨b,rfl⟩ := proj.onto y
    obtain ⟨a,e⟩ := h.back b
    exact ⟨q a,a,b,rfl,rfl,e⟩
  linked x y := by
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,rfl⟩ := proj.onto y
    exact equiv_of_arcs q (fun {u v} e => .rel _ _ ⟨u,v,rfl,rfl,e⟩) (h.linked a b)

theorem Projection.image_layers (proj : Projection W q) (s : Stable G R)
    (h : Layers P R) : Layers P (imageRel q R) where
  toBase := proj.image_base h.toBase
  stable := fun g => proj.image_stable s g.1
  follows := by
    intro x y z xy xz
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,e,rfl⟩ := proj.preimage_out s xy
    obtain ⟨c,f,rfl⟩ := proj.preimage_out s xz
    obtain ⟨g,rfl⟩ := h.follows e f
    exact ⟨g,(proj.act g _).symm⟩

end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W N : Subgroup G} {R : V → V → Prop} {q : V → Y} {T : Y → Y → Prop}
    {p : ℕ}

/-- An invariant spanning relation that meets all W-orbits in every component
is connected when the W-stabilizers generate W. -/
theorem linked_of_generated [Finite G] [Group.IsNilpotent W]
    (s : Stable W R) (gen : FixGenerated W V) (x : V)
    (cover : ∀ y, ∃ g : W, EqvGen R (g • x) y) : ∀ a b, EqvGen R a b := by
  apply linked_of_component_top x s cover
  by_contra ne
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left ne
  have norm : Subgroup.normalizer (M : Set W) = ⊤ :=
    co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top)
  have gen' : W ≤ M.map W.subtype := by
    refine gen _ ?_
    intro g hg v fix
    let u : W := ⟨g,hg⟩
    obtain ⟨k,e⟩ := cover v
    have d : EqvGen R (u • k • x) v := by
      have uv : u • v = v := fix
      simpa only [uv] using s.walk u e
    have m : k⁻¹*(u*k) ∈ M := by
      apply le
      apply component_mem
      rw [mul_smul]
      exact .trans _ _ _ e (.symm _ _ d)
    have kn : k ∈ Subgroup.normalizer (M : Set W) := norm ▸ Subgroup.mem_top k
    have um : u ∈ M := by
      apply (Subgroup.mem_normalizer_iff''.mp kn _).mpr
      rwa [mul_assoc]
    exact Subgroup.mem_map.mpr ⟨u,um,rfl⟩
  apply co.1
  apply top_unique
  intro u _
  obtain ⟨v,hv,e⟩ := Subgroup.mem_map.mp (gen' u.2)
  exact (show v = u from Subtype.ext e) ▸ hv

def restrictRel (q : V → Y) (R : V → V → Prop) (T : Y → Y → Prop) (x y : V) : Prop :=
  R x y ∧ T (q x) (q y)

theorem Projection.restrict_stable (proj : Projection W q) (s : Stable G R) (T : Y → Y → Prop) :
    Stable W (restrictRel q R T) := by
  intro g a b e
  exact ⟨s g e.1,by rw [proj.quot_eq,proj.quot_eq];exact e.2⟩

theorem Projection.restrict_cover (proj : Projection W q) (s : Stable G R)
    (sub : T ≤ imageRel q R) (base : Base T) (x y : V) :
    ∃ g : W, EqvGen (restrictRel q R T) (g • x) y := by
  let L := restrictRel q R T
  have stable := proj.restrict_stable s T
  let U := fun z : Y => ∀ v, q v = z → ∃ g : W, EqvGen L (g • x) v
  have same {v : V} (t : ∃ g : W, EqvGen L (g • x) v) : U (q v) := by
    intro w e
    obtain ⟨k,rfl⟩ := (proj.fibers _ _).mp e
    obtain ⟨g,d⟩ := t
    exact ⟨k*g,by simpa [mul_smul] using stable.walk k d⟩
  have steps : ∀ {a b}, T a b → (U a ↔ U b) := by
    intro a b e
    obtain ⟨i,j,rfl,rfl,r⟩ := sub _ _ e
    have d : EqvGen L i j := .rel _ _ ⟨r,e⟩
    constructor
    · intro hi
      obtain ⟨g,t⟩ := hi i rfl
      exact same ⟨g,.trans _ _ _ t d⟩
    · intro hj
      obtain ⟨g,t⟩ := hj j rfl
      exact same ⟨g,.trans _ _ _ t (.symm _ _ d)⟩
  have start : U (q x) := same ⟨1,by simpa using EqvGen.refl (r := L) x⟩
  exact (fix_iff U steps (base.linked (q x) (q y))).mp start y rfl

theorem Projection.lift_tour [Finite V] [Finite G] [Fact p.Prime] (proj : Projection W q)
    (s : Stable G R) (gp : IsPGroup p W) (gen : FixGenerated W V)
    (nw : N ≤ W) (semi : Semiregular N V) (same : ∀ x : V, orbit N x = orbit W x)
    (tour : Tour (imageRel q R)) : Tour R := by
  obtain ⟨T,sub,base,det⟩ := tour
  have : Group.IsNilpotent W := gp.isNilpotent
  let L := restrictRel q R T
  have h : Layers N L := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro a
      obtain ⟨b,e⟩ := base.out (q a)
      obtain ⟨v,d,rfl⟩ := proj.preimage_out s (sub _ _ e)
      exact ⟨v,d,e⟩
    · intro b
      obtain ⟨a,e⟩ := base.back (q b)
      obtain ⟨u,d,rfl⟩ := proj.preimage_back s (sub _ _ e)
      exact ⟨u,d,e⟩
    · intro a b
      exact linked_of_generated (proj.restrict_stable s T) gen a
        (proj.restrict_cover s sub base a) a b
    · intro g a b e
      exact proj.restrict_stable s T ⟨g,nw g.2⟩ e
    · intro a b c e d
      have m := (proj.fibers _ _).mp (det d.2 e.2)
      rw [← same] at m
      exact mem_orbit_iff.mp m
  exact (cyclic_layers (gp.to_le nw) h semi).mono (fun _ _ e => e.1)

/-- At most two cyclic layers. A normal p-group may have nontrivial
stabilizers, provided its ambient symmetry group is transitive. -/
theorem two_layers {V : Type} [Finite V] [MulAction G V] {R : V → V → Prop}
    [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (tr : Transitive G V) (two : AtMostTwo P V) (s : Stable G R) (h : Layers P R) :
    Tour R := by
  by_cases free : Semiregular P V
  · exact cyclic_layers gp h free
  obtain ⟨W,D,norm,wp,bad,gen,dw,sd,comm,pow⟩ := exists_section gp free
  obtain ⟨N,nw,semi,same⟩ := common_subgroup (Fact.out : p.Prime) tr two wp dw sd comm pow
  obtain ⟨Y,act,q,proj⟩ := exists_projection V W
  have : Finite Y := Finite.of_surjective q proj.onto
  have tour := two_layers (V := Y) (R := imageRel q R) gp (proj.transitive tr) (proj.two two)
    (proj.image_stable s) (proj.image_layers s h)
  exact proj.lift_tour s (gp.to_le wp) gen nw semi same tour
termination_by Nat.card V
decreasing_by exact proj.card_lt bad


end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V]
    {H P N : Subgroup G} {R : V → V → Prop} {p n : ℕ}

theorem orbit_card (G : Type) [Group G] [MulAction G V] (x : V) :
    (orbit G x).ncard = (stabilizer G x).index := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (orbitEquivQuotientStabilizer G x),
    Subgroup.index_eq_card]

/-- Every Sylow p subgroup is transitive on each p-power orbit. -/
theorem sylow_orbit [Finite V] [Finite G] [Fact p.Prime] (P : Sylow p G) (x : V)
    (card : (orbit G x).ncard = p^n) : orbit (P : Subgroup G) x = orbit G x := by
  let Q : Subgroup G := P
  have div : (stabilizer G x).index ∣ Q.index * (stabilizer Q x).index := by
    let A := Q ⊓ stabilizer G x
    have e : (stabilizer Q x) = A.subgroupOf Q := by
      ext g
      exact ⟨fun h => ⟨g.2,h⟩,fun h => h.2⟩
    rw [mul_comm,e]
    change (stabilizer G x).index ∣ A.relIndex Q * Q.index
    rw [Subgroup.relIndex_mul_index (show A ≤ Q from inf_le_left)]
    exact Subgroup.index_dvd_of_le inf_le_right
  rw [← orbit_card,← orbit_card,card] at div
  have cop : (p^n).Coprime Q.index :=
    ((Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index).symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨g,rfl⟩
    exact ⟨g.1,rfl⟩
  · rw [card]
    have pos : 0 < (orbit Q x).ncard := by
      rw [← Nat.card_coe_set_eq]
      have : Nonempty (orbit Q x) := ⟨x,mem_orbit_self _⟩
      exact Nat.card_pos
    exact Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_left div)

theorem mapped_orbit (Q : Subgroup H) (x : V) :
    orbit (Q.map H.subtype) x = orbit Q x := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨a,ha,e⟩ := Subgroup.mem_map.mp g.2
    exact ⟨⟨a,ha⟩,congrArg (fun z : G => z • x) e⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,Subgroup.mem_map_of_mem H.subtype g.2⟩,rfl⟩

theorem transitive_normalizer [H.Normal] (tr : Transitive G V)
    (orbits : ∀ v : V, orbit P v = orbit H v)
    (frattini : Subgroup.normalizer (P : Set G) ⊔ H = ⊤) :
    Transitive (Subgroup.normalizer (P : Set G)) V := by
  intro x y
  obtain ⟨g,rfl⟩ := tr x y
  obtain ⟨k,hk,h,hh,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ Subgroup.normalizer (P : Set G) ⊔ H by rw [frattini];trivial)
  have m : h • x ∈ orbit P x := by rw [orbits]; exact ⟨⟨h,hh⟩,rfl⟩
  obtain ⟨u,hu⟩ := mem_orbit_iff.mp m
  exact ⟨⟨k*u,(Subgroup.normalizer (P : Set G)).mul_mem hk (Subgroup.le_normalizer u.2)⟩,
    by rw [Subgroup.smul_def,mul_smul,mul_smul];exact congrArg (k • ·) hu⟩

/-- A normal subgroup with one or two cyclic layers of common p-power
size can be replaced by a Sylow subgroup and its transitive normalizer. -/
theorem two_power_orbits [Finite V] [Finite G] [H.Normal] [Fact p.Prime]
    (tr : Transitive G V) (two : AtMostTwo H V) (s : Stable G R) (h : Layers H R)
    (card : ∀ x : V, (orbit H x).ncard = p^n) : Tour R := by
  let Q : Sylow p H := Classical.choice inferInstance
  let P := (Q : Subgroup H).map H.subtype
  let N := Subgroup.normalizer (P : Set G)
  let A := P.subgroupOf N
  have pn : P ≤ N := Subgroup.le_normalizer
  have : A.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (show N ≤ N from le_rfl)
  have gp : IsPGroup p A := (Q.isPGroup'.map H.subtype).comap_subtype
  have same (x : V) : orbit P x = orbit H x :=
    (mapped_orbit (Q : Subgroup H) x).trans (sylow_orbit Q x (card x))
  have an (x : V) : orbit A x = orbit H x := by
    rw [← mapped_orbit A x,Subgroup.map_subgroupOf_eq_of_le pn,same]
  have two' : AtMostTwo A V := by
    obtain ⟨x,y,t⟩ := two
    exact ⟨x,y,fun z => by rw [an,an];exact t z⟩
  have hn : Layers A R := by
    refine ⟨h.toBase,fun g => s g.1.1,?_⟩
    intro x y z e d
    apply mem_orbit_iff.mp
    rw [an]
    exact mem_orbit_iff.mpr (h.follows e d)
  exact two_layers gp (transitive_normalizer tr same Q.normalizer_sup_eq_top) two'
    (fun g => s g.1) hn


end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two.Layer

variable {V G A : Type} [Group G] [MulAction G V] {R : V → V → Prop} {c : V → A}

def Preservers (G : Type) [Group G] [MulAction G V] (c : V → A) : Subgroup G where
  carrier := {g | ∀ x : V, c (g • x) = c x}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul,hg,hh]
  inv_mem' := by
    intro g hg x
    exact (hg (g⁻¹ • x)).symm.trans (by rw [smul_inv_smul])

def TwoColors (c : V → A) : Prop :=
  ∀ x y z, c x ≠ c y → c x ≠ c z → c y = c z

theorem preserves_of_fixed (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    {g : G} {x : V} (fixed : c (g • x) = c x) : g ∈ Preservers G c := by
  let U := fun z => c (g • z) = c z
  have inv : ∀ {a b}, R a b → (U a ↔ U b) := by
    intro a b e
    constructor
    · intro fa
      exact two a (g • b) b (fun d => diff (s g e) (fa.trans d)) (diff e)
    · intro fb
      exact two b (g • a) a (fun d => (diff (s g e)).symm (fb.trans d)) (diff e).symm
  exact fun y => (fix_iff U inv (h.linked x y)).mp fixed

theorem preserves_equal (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    (g : G) {x y : V} (e : c x = c y) : c (g • x) = c (g • y) := by
  by_cases fix : g ∈ Preservers G c
  · exact (fix x).trans (e.trans (fix y).symm)
  have change (z : V) : c z ≠ c (g • z) :=
    fun m => fix (preserves_of_fixed s h diff two m.symm)
  exact two x _ _ (change x) (e ▸ change y)

theorem color_layers {p n : ℕ} [Fact p.Prime] [Finite V] [Finite G]
    (tr : Transitive G V) (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    (x : V) (card : {v | c v = c x}.ncard = p^n) : Tour R := by
  let H := Preservers G c
  have : H.Normal := by
    constructor
    intro k hk g v
    rw [mul_smul,mul_smul]
    exact (preserves_equal s h diff two g (hk (g⁻¹ • v))).trans (by rw [smul_inv_smul])
  have fiber (v : V) : orbit H v = {w | c w = c v} := by
    ext w
    constructor
    · rintro ⟨g,rfl⟩
      exact g.2 v
    · intro e
      obtain ⟨g,rfl⟩ := tr v w
      exact ⟨⟨g,preserves_of_fixed s h diff two e⟩,rfl⟩
  have both : AtMostTwo H V := by
    obtain ⟨y,d⟩ := h.out x
    refine ⟨x,y,fun z => ?_⟩
    rw [fiber,fiber]
    by_cases zx : c z = c x
    · exact Or.inl zx
    · exact Or.inr (two x z y (Ne.symm zx) (diff d))
  refine two_power_orbits (p := p) (n := n) tr both s ⟨h,fun g => s g.1,?_⟩ ?_
  · intro a b d e f
    apply mem_orbit_iff.mp
    rw [fiber]
    exact two a d b (diff f) (diff e)
  · intro v
    rw [normal_card (W := H) tr v x,fiber,card]

theorem graph_base {Γ : SimpleGraph V} (hc : Γ.Connected)
    (out : ∀ x, ∃ y, Γ.Adj x y) : Base Γ.Adj where
  out := out
  back y := by
    obtain ⟨x,h⟩ := out y
    exact ⟨x,h.symm⟩
  linked x y := by
    have h := hc.preconnected x y
    rw [SimpleGraph.reachable_eq_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ e)

/-- Bipartite vertex-transitive graphs with p-power part size have a
directed tour in their symmetric orientation. -/
theorem bipartite_tour [Finite V] {Γ : SimpleGraph V}
    (hc : Γ.Connected) (vt : IsVertexTransitive Γ)
    (out : ∀ x, ∃ y, Γ.Adj x y)
    (diff : ∀ {a b}, Γ.Adj a b → c a ≠ c b) (two : TwoColors c)
    {p n : ℕ} (hp : p.Prime) (x : V) (card : {v | c v = c x}.ncard = p^n) :
    Tour Γ.Adj := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Γ ≃g Γ) := DFunLike.finite _
  exact color_layers (G := Γ ≃g Γ) vt
    (fun g {_ _} e => g.map_adj_iff.mpr e) (graph_base hc out) diff two x card


end Gillibert.Two.Layer
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} [Finite V] {R : V → V → Prop}

theorem Layer.Tour.permutation (tour : Layer.Tour R) (x : V) :
    ∃ f : V → V, (∀ v, R v (f v)) ∧ ∀ v, ∃ i : ℕ, f^[i] x = v := by
  obtain ⟨T,sub,base,det⟩ := tour
  choose f hf using base.out
  have bij : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    intro v
    obtain ⟨a,e⟩ := base.back v
    exact ⟨a,det (hf a) e⟩
  let U := {y : V | ∃ i : ℕ, f^[i] x = y}
  have step (a : V) (ha : a ∈ U) : f a ∈ U := by
    obtain ⟨i,rfl⟩ := ha
    exact ⟨i+1,Function.iterate_succ_apply' f _ x⟩
  let g : U → U := fun z => ⟨f z,step z z.2⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (bij (congrArg Subtype.val e))
  have inv : ∀ {a b}, T a b → (a ∈ U ↔ b ∈ U) := by
    intro a b e
    rw [det e (hf a)]
    refine ⟨step _ ,fun h => ?_⟩
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨f a,h⟩
    exact (show (z:V) = a from bij (congrArg Subtype.val hz)) ▸ z.2
  exact ⟨f,fun v => sub _ _ (hf v),
    fun v => (Layer.fix_iff (· ∈ U) inv (base.linked x v)).mp ⟨0,rfl⟩⟩

theorem Layer.Tour.path [DecidableEq V] {Γ : SimpleGraph V} (tour : Layer.Tour Γ.Adj) (x : V) :
    ∃ (u v : V) (q : Γ.Walk u v), q.IsHamiltonian := by
  obtain ⟨f,arcs,sur⟩ := tour.permutation x
  let e := fun i : ℕ => f^[i] x
  let n := Nat.card V
  have bij := orbit_bijective e sur (fun i j k h => by
    unfold e at *
    rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply,h]) rfl
  let l := (List.range n).map e
  have all (v : V) : v ∈ l := by
    obtain ⟨i,hi⟩ := bij.2 v
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr i.isLt,hi⟩
  refine path_of_order l (List.ne_nil_of_mem (all x)) ?_ ?_ all
  · unfold l
    rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i _
    change Γ.Adj (f^[i] x) (f^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact arcs _
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj eq
    exact congrArg Fin.val (bij.1 (a₁ := ⟨i,List.mem_range.mp hi⟩)
      (a₂ := ⟨j,List.mem_range.mp hj⟩) eq)

variable {G : Type} [Group G] {S : Set G}

theorem path_of_two_power_classes [Finite G]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have out (u : Vertex G S) : ∃ v, (gGraph G S).Adj u v := by
    obtain ⟨x,hx⟩ := covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_point u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_point u.1 s x (h ▸ ne.symm)⟩
  have two : Layer.TwoColors (fun v : Vertex G S => v.1) := by
    intro x y z hy hz
    rcases all x.1 with e|e
    · exact ((all y.1).resolve_left (fun f => hy (e.trans f.symm))).trans
        ((all z.1).resolve_left (fun f => hz (e.trans f.symm))).symm
    · exact ((all y.1).resolve_right (fun f => hy (e.trans f.symm))).trans
        ((all z.1).resolve_right (fun f => hz (e.trans f.symm))).symm
  have size : {v : Vertex G S | v.1 = (point s 1).1}.ncard = p^n := by
    let A := {v : Vertex G S | v.1 = s}
    let f : Cycles (s:G) → A := fun u => ⟨⟨s,u⟩,rfl⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G)) (congrArg Subtype.val h),?_⟩
      rintro ⟨⟨u,c⟩,h⟩
      change u = s at h
      subst u
      exact ⟨c,rfl⟩
    change A.ncard = p^n
    rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),card]
  exact (Layer.bipartite_tour hc vt out (fun {_ _} h => h.1) two hp (point s 1) size).path
    (point s 1)


end Gillibert.Two
end

section
/-!
Symmetries of bipartite incidence graphs, with a transitive group on
oriented edges starting from either color.
-/

open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V G : Type} [Group G] [MulAction G V] {R : V → V → Prop} {c : V → Bool}

def VT (R : V → V → Prop) : Prop := ∀ a b, ∃ f : R ≃r R, f a = b

def nb (R : V → V → Prop) (x : V) := {y | R x y}

noncomputable def deg (R : V → V → Prop) (x : V) := (nb R x).ncard

noncomputable def overlap (R : V → V → Prop) (x y : V) := (nb R x ∩ nb R y).ncard

structure Incidence (G : Type) [Group G] [MulAction G V] (R : V → V → Prop)
    (c : V → Bool) : Prop where
  base : Base R
  sym : ∀ {a b}, R a b → R b a
  swap : ∀ {a b}, R a b → c b = !(c a)
  stable : Stable G R
  color : ∀ g : G, ∀ a, c (g • a) = c a
  arcs : ∀ {a b x y}, R a b → R x y → c a = c x → ∃ g : G, g • a = x ∧ g • b = y

theorem overlap_self (R : V → V → Prop) (x : V) : overlap R x x = deg R x := by
  simp [overlap,deg]

theorem overlap_comm (R : V → V → Prop) (x y : V) : overlap R x y = overlap R y x := by
  rw [overlap,overlap,Set.inter_comm]

theorem overlap_le [Finite V] (R : V → V → Prop) (x y : V) : overlap R x y ≤ deg R x :=
  Set.ncard_mono Set.inter_subset_left

theorem overlap_map (f : R ≃r R) (x y : V) :
    overlap R (f x) (f y) = overlap R x y := by
  have eq : nb R (f x) ∩ nb R (f y) = f '' (nb R x ∩ nb R y) := by
    ext z
    obtain ⟨a,rfl⟩ := f.surjective z
    constructor
    · exact fun ⟨u,v⟩ => ⟨a,⟨f.map_rel_iff.mp u,f.map_rel_iff.mp v⟩,rfl⟩
    · rintro ⟨b,⟨u,v⟩,e⟩
      have ba := f.injective e
      subst b
      exact ⟨f.map_rel_iff.mpr u,f.map_rel_iff.mpr v⟩
  exact congrArg Set.ncard eq |>.trans (Set.ncard_image_of_injective _ f.injective)

theorem deg_map (f : R ≃r R) (x : V) : deg R (f x) = deg R x := by
  simpa only [overlap_self] using overlap_map f x x

theorem Incidence.act (h : Incidence G R c) (g : G) : ∀ {a b}, R (g • a) (g • b) ↔ R a b :=
  fun {_ _} => ⟨fun e => by simpa using h.stable g⁻¹ e,h.stable g⟩

noncomputable def Incidence.iso (h : Incidence G R c) (g : G) : R ≃r R where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := h.act g

theorem Incidence.orbit_eq (h : Incidence G R c) (x : V) :
    orbit G x = {v | c v = c x} := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    exact h.color _ _
  · intro e
    obtain ⟨y,a⟩ := h.base.out x
    obtain ⟨w,b⟩ := h.base.out v
    obtain ⟨g,r,_⟩ := h.arcs a b (Eq.symm e)
    exact ⟨g,r⟩

theorem Incidence.deg_dvd (h : Incidence G R c) (x : V) : deg R x ∣ Nat.card G := by
  obtain ⟨y,e⟩ := h.base.out x
  have eq : nb R x = orbit (stabilizer G x) y := by
    ext z
    constructor
    · intro t
      obtain ⟨g,a,b⟩ := h.arcs e t rfl
      exact ⟨⟨g,a⟩,b⟩
    · rintro ⟨g,rfl⟩
      have fix : (g:G) • x = x := g.2
      have m := h.stable g.1 e
      rw [fix] at m
      exact m
  rw [deg,eq,orbit_card]
  exact (Subgroup.index_dvd_card _).trans ((stabilizer G x).card_subgroup_dvd_card)

theorem Incidence.layer_dvd (h : Incidence G R c) (x : V) :
    {v | c v = c x}.ncard ∣ Nat.card G := by
  rw [← h.orbit_eq x,orbit_card]
  exact Subgroup.index_dvd_card _

theorem Incidence.deg_eq (h : Incidence G R c) {x y : V} (e : c x = c y) :
    deg R x = deg R y := by
  obtain ⟨g,rfl⟩ := (show y ∈ orbit G x by rw [h.orbit_eq];exact e.symm)
  exact (deg_map (h.iso g) x).symm

theorem Incidence.overlap_color [Finite V] (h : Incidence G R c)
    {x y : V} (pos : 0 < overlap R x y) : c x = c y := by
  obtain ⟨z,hx,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  exact (h.swap (h.sym hx)).trans (h.swap (h.sym hy)).symm

theorem Incidence.deg_pos [Finite V] (h : Incidence G R c) (x : V) : 0 < deg R x :=
  (Set.ncard_pos (Set.toFinite _)).mpr (h.base.out x)

theorem Incidence.overlap_eq [Finite V] (h : Incidence G R c)
    {x y : V} (e : overlap R x y = deg R x) : nb R x = nb R y := by
  have same := h.overlap_color (e.symm ▸ h.deg_pos x)
  have incl : nb R x ∩ nb R y = nb R x :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left e.ge
  exact Set.eq_of_subset_of_ncard_le
    (by rw [← incl];exact Set.inter_subset_right) (h.deg_eq same).ge

theorem Incidence.power_tour [Finite V] (h : Incidence G R c) (vt : VT R)
    {p n : ℕ} (hp : p.Prime) (x : V) (size : {v | c v = c x}.ncard = p^n) : Tour R := by
  have : Finite (R ≃r R) := DFunLike.finite _
  have : Fact p.Prime := ⟨hp⟩
  refine color_layers (G := R ≃r R) vt (fun f {_ _} e => f.map_rel_iff.mpr e)
    h.base ?_ ?_ x size
  · intro a b e
    rw [h.swap e]
    cases c a <;> decide
  · intro a b d
    cases c a <;> cases c b <;> cases c d <;> decide

end Gillibert.Two.Product
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G}

namespace Product

/-- Left action by inverse right translations on the coset vertices. -/
local instance rightAction : MulAction G (Vertex G S) where
  smul g v := ⟨v.1,Quotient.map (· * g⁻¹) (by
    intro x y he
    apply QuotientGroup.rightRel_apply.mpr
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp he) v.2⟩
  one_smul := by
    rintro ⟨s,u⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep u
    change point s (x * (1:G)⁻¹) = point s x
    rw [inv_one,mul_one]
  mul_smul := by
    rintro g k ⟨s,u⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep u
    change point s (x * (g*k)⁻¹) = point s (x * k⁻¹ * g⁻¹)
    rw [mul_inv_rev,mul_assoc]



theorem point_right (g : G) (s : S) (x : G) :
    g • point s x = point s (x*g⁻¹) := rfl

theorem right_of_tag {g : G} {a b : Vertex G S} {x y : G}
    (hx : Quotient.mk _ x = a.2) (hy : Quotient.mk _ y = b.2)
    (eq : a.1 = b.1) (move : x * g⁻¹ = y) : g • a = b := by
  have ha := (Core.pt_rep_iff a x).mpr hx
  have hb := (Core.pt_rep_iff b y).mpr hy
  exact (congrArg (g • ·) ha.symm).trans (by rw [point_right,move,eq,hb])

theorem incidence_of_pair (hc : (gGraph G S).Connected)
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) :
    Incidence G (gGraph G S).Adj (fun v => decide (v.1 = s)) := by
  let c := fun v : Vertex G S => decide (v.1 = s)
  have out (u : Vertex G S) : ∃ v, (gGraph G S).Adj u v := by
    obtain ⟨x,hx⟩ := covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_point u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_point u.1 s x (h ▸ ne.symm)⟩
  have same (a b : Vertex G S) (e : c a = c b) : a.1 = b.1 := by
    rcases all a.1 with h|h <;> rcases all b.1 with k|k <;> simp [c,h,k,ne.symm] at e ⊢
  have swap {a b : Vertex G S} (e : (gGraph G S).Adj a b) : c b = !(c a) := by
    have d := e.1
    rcases all a.1 with h|h <;> rcases all b.1 with k|k <;> simp [c,h,k,ne.symm] at d ⊢
  refine ⟨Layer.graph_base hc out,fun {_ _} e => e.symm,swap,?_,fun _ _ => rfl,?_⟩
  · rintro g a b ⟨d,x,hx,kx⟩
    have map (v : Vertex G S) (e : Quotient.mk _ x = v.2) :
        g • v = point v.1 (x*g⁻¹) :=
      (congrArg (g • ·) ((Core.pt_rep_iff v x).mpr e).symm).trans (point_right _ _ _)
    rw [map a hx,map b kx]
    exact adj_point _ _ _ d
  · intro a b v w ab vw col
    change c a = c v at col
    have col' : c b = c w := by rw [swap ab,swap vw,col]
    obtain ⟨_,x,hx,kx⟩ := ab
    obtain ⟨_,y,hy,ky⟩ := vw
    let g := y⁻¹*x
    have move : x*g⁻¹ = y := by simp [g]
    exact ⟨g,right_of_tag hx hy (same a v col) move,right_of_tag kx ky (same b w col') move⟩

theorem vt_of_graph {V : Type} {Γ : SimpleGraph V} (vt : IsVertexTransitive Γ) :
    VT Γ.Adj := by
  intro a b
  obtain ⟨f,h⟩ := vt a b
  exact ⟨⟨f.toEquiv,fun {_ _} => f.map_adj_iff⟩,h⟩

end Product

end Gillibert.Two
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V X Y P Q : Type} [Group P] [MulAction P X] [Group Q] [MulAction Q Y]
    {R : V → V → Prop} {U : X → X → Prop} {T : Y → Y → Prop}
    {c : V → Bool} {d : X → Bool} {e : Y → Bool} {l : V → X} {r : V → Y}

/-- One connected component of a direct product of bipartite graphs,
with coordinates of coprime group orders. -/
structure Tensor (P Q : Type) [Group P] [MulAction P X] [Group Q] [MulAction Q Y]
    (R : V → V → Prop) (U : X → X → Prop) (T : Y → Y → Prop)
    (c : V → Bool) (d : X → Bool) (e : Y → Bool) (l : V → X) (r : V → Y) : Prop where
  left : Incidence P U d
  right : Incidence Q T e
  cop : (Nat.card P).Coprime (Nat.card Q)
  lc (v : V) : d (l v) = c v
  rc (v : V) : e (r v) = c v
  ls : Function.Surjective l
  rs : Function.Surjective r
  injective : Function.Injective (fun v => (l v,r v))
  mix (x : X) (y : Y) : d x = e y → ∃ v, l v = x ∧ r v = y
  adj (a b : V) : R a b ↔ U (l a) (l b) ∧ T (r a) (r b)

namespace Tensor

theorem flip (h : Tensor P Q R U T c d e l r) : Tensor Q P R T U c e d r l where
  left := h.right
  right := h.left
  cop := h.cop.symm
  lc := h.rc
  rc := h.lc
  ls := h.rs
  rs := h.ls
  injective := by
    intro x y he
    exact h.injective (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  mix y x t := by obtain ⟨v,a,b⟩ := h.mix x y t.symm;exact ⟨v,b,a⟩
  adj a b := (h.adj a b).trans and_comm

theorem compatible (h : Tensor P Q R U T c d e l r) (a : V) :
    d (l a) = e (r a) := (h.lc a).trans (h.rc a).symm

theorem lift_edge (h : Tensor P Q R U T c d e l r) {x y : X} (xy : U x y) :
    ∃ a b, R a b ∧ l a = x ∧ l b = y := by
  obtain ⟨a,rfl⟩ := h.ls x
  obtain ⟨z,t⟩ := h.right.base.out (r a)
  have col : d y = e z := by rw [h.left.swap xy,h.right.swap t,h.compatible]
  obtain ⟨b,v,w⟩ := h.mix y z col
  exact ⟨a,b,(h.adj a b).mpr (by rw [v,w];exact ⟨xy,t⟩),rfl,v⟩

theorem overlap_mul (h : Tensor P Q R U T c d e l r) (a b : V) :
    overlap R a b = overlap U (l a) (l b) * overlap T (r a) (r b) := by
  let f := fun v => (l v,r v)
  have m : f '' (nb R a ∩ nb R b) =
      (nb U (l a) ∩ nb U (l b)) ×ˢ (nb T (r a) ∩ nb T (r b)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨v,⟨av,bv⟩,eq⟩
      change (l v,r v) = (x,y) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨i,j⟩ := (h.adj _ _).mp av
      obtain ⟨k,w⟩ := (h.adj _ _).mp bv
      exact ⟨⟨i,k⟩,⟨j,w⟩⟩
    · rintro ⟨⟨i,k⟩,⟨j,w⟩⟩
      have col : d x = e y := by rw [h.left.swap i,h.right.swap j,h.compatible]
      obtain ⟨v,rfl,rfl⟩ := h.mix x y col
      exact ⟨v,⟨(h.adj _ _).mpr ⟨i,j⟩,(h.adj _ _).mpr ⟨k,w⟩⟩,rfl⟩
  unfold overlap
  rw [← Set.ncard_image_of_injective _ h.injective,m,Set.ncard_prod]

theorem deg_mul (h : Tensor P Q R U T c d e l r) (v : V) :
    deg R v = deg U (l v) * deg T (r v) := by
  simpa only [overlap_self] using h.overlap_mul v v

theorem deg_left_eq (h : Tensor P Q R U T c d e l r) (f : R ≃r R) (a : V) :
    deg U (l (f a)) = deg U (l a) := by
  have cop (x y : V) : (deg U (l x)).Coprime (deg T (r y)) :=
    h.cop.of_dvd (h.left.deg_dvd _) (h.right.deg_dvd _)
  have t := deg_map f a
  rw [h.deg_mul,h.deg_mul] at t
  exact Nat.dvd_antisymm
    ((cop (f a) a).dvd_of_dvd_mul_right (by rw [← t]; exact dvd_mul_right _ _))
    ((cop a (f a)).dvd_of_dvd_mul_right (by rw [t]; exact dvd_mul_right _ _))

end Tensor
end Gillibert.Two.Product
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V X Y P Q : Type} [Group P] [MulAction P X] [Group Q] [MulAction Q Y]
    {R : V → V → Prop} {U : X → X → Prop} {T : Y → Y → Prop}
    {c : V → Bool} {d : X → Bool} {e : Y → Bool} {l : V → X} {r : V → Y}
    [Finite V] [Finite X] [Finite Y]

/-- Same-color vertices are linked by steps with a common neighbor. -/
theorem Incidence.even (h : Incidence P U d) {x y : X} (eq : d x = d y) :
    EqvGen (fun i j => 0 < overlap U i j) x y := by
  let L := fun i j => 0 < overlap U i j
  let A := fun u => if d u = d x then EqvGen L x u else ∀ v, U u v → EqvGen L x v
  have step {a b : X} (ab : U a b) (ax : d a = d x) : A a ↔ A b := by
    have ne : d b ≠ d x := by rw [h.swap ab,ax];cases d x <;> decide
    simp only [A,if_pos ax,if_neg ne]
    refine ⟨?_,fun k => k _ (h.sym ab)⟩
    intro k v t
    exact .trans _ _ _ k (.rel _ _ ((Set.ncard_pos (Set.toFinite _)).mpr ⟨b,ab,h.sym t⟩))
  have inv : ∀ {a b}, U a b → (A a ↔ A b) := by
    intro a b ab
    by_cases ax : d a = d x
    · exact step ab ax
    have bx : d b = d x := by
      rw [h.swap ab]
      revert ax
      cases d a <;> cases d x <;> decide
    exact (step (h.sym ab) bx).symm
  have m : A x := by simp [A,EqvGen.refl]
  have z := (fix_iff A inv (h.base.linked x y)).mp m
  simpa only [A,if_pos eq.symm] using z

/-- A common-neighbor step that cannot be split at a better overlap. -/
def Atomic (R : V → V → Prop) (a b : V) : Prop :=
  0 < overlap R a b ∧ ¬ ∃ v, overlap R a b < overlap R a v ∧ overlap R a b < overlap R v b

/-- For an atomic step, divisibility by the entire left degree identifies
changes invisible to the left coordinate. -/
def RightStep (R : V → V → Prop) (U : X → X → Prop) (l : V → X) (a b : V) : Prop :=
  Atomic R a b ∧ deg U (l a) ∣ overlap R a b

namespace Tensor

omit [Finite V] in
theorem atomic_pure (h : Tensor P Q R U T c d e l r)
    {a b : V} (atomic : Atomic R a b) :
    nb U (l a) = nb U (l b) ∨ nb T (r a) = nb T (r b) := by
  obtain ⟨pos,irr⟩ := atomic
  rw [h.overlap_mul] at pos
  have py := Nat.pos_of_mul_pos_left pos
  have px := Nat.pos_of_mul_pos_right pos
  by_contra! fail
  have xlt : overlap U (l a) (l b) < deg U (l a) :=
    lt_of_le_of_ne (overlap_le _ _ _) (fun eq => fail.1 (h.left.overlap_eq eq))
  have ylt : overlap T (r a) (r b) < deg T (r b) := by
    rw [overlap_comm]
    exact lt_of_le_of_ne (overlap_le _ _ _) (fun eq => fail.2 (h.right.overlap_eq eq).symm)
  obtain ⟨v,hv,kv⟩ := h.mix (l a) (r b) ((h.compatible a).trans (h.right.overlap_color py))
  apply irr
  refine ⟨v,?_,?_⟩
  · rw [h.overlap_mul,h.overlap_mul,hv,kv,overlap_self]
    exact Nat.mul_lt_mul_of_pos_right xlt py
  · rw [h.overlap_mul,h.overlap_mul,hv,kv,overlap_self]
    exact Nat.mul_lt_mul_of_pos_left ylt px

omit [Finite V] in
theorem right_step_eq (h : Tensor P Q R U T c d e l r)
    {a b : V} (step : RightStep R U l a b) : nb U (l a) = nb U (l b) := by
  rcases h.atomic_pure step.1 with eq|eq
  · exact eq
  have dvd := step.2
  have pos := step.1.1
  rw [h.overlap_mul,show overlap T (r a) (r b) = deg T (r a) by
    unfold overlap;rw [← eq,Set.inter_self];rfl] at dvd pos
  have cop : (deg U (l a)).Coprime (deg T (r a)) :=
    h.cop.of_dvd (h.left.deg_dvd _) (h.right.deg_dvd _)
  exact h.left.overlap_eq (le_antisymm (overlap_le _ _ _)
    (Nat.le_of_dvd (Nat.pos_of_mul_pos_right pos) (cop.dvd_of_dvd_mul_right dvd)))

theorem right_twin (h : Tensor P Q R U T c d e l r)
    {a b : V} (left : nb U (l a) = nb U (l b)) (right : r a = r b) :
    RightStep R U l a b := by
  have eq : overlap R a b = deg R a := by
    rw [h.overlap_mul,h.deg_mul,right,overlap_self]
    unfold overlap
    rw [← left,Set.inter_self]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [eq,h.deg_mul]
    exact Nat.mul_pos (h.left.deg_pos _) (h.right.deg_pos _)
  · rintro ⟨v,lt,_⟩
    rw [eq] at lt
    exact lt.not_ge (overlap_le _ _ _)
  · rw [eq,h.deg_mul]
    exact dvd_mul_right _ _

omit [Finite Y] in

theorem decompose (h : Tensor P Q R U T c d e l r)
    (a b : V) (eq : l a = l b) (pos : 0 < overlap R a b) :
    EqvGen (RightStep R U l) a b := by
  by_cases atomic : Atomic R a b
  · exact .rel a b ⟨atomic,by rw [h.overlap_mul,← eq,overlap_self];exact dvd_mul_right _ _⟩
  obtain ⟨v,va,vb⟩ := not_not.mp (fun bad => atomic ⟨pos,bad⟩)
  have p := pos.trans va
  rw [h.overlap_mul] at p
  have dv := h.left.overlap_color (Nat.pos_of_mul_pos_right p)
  obtain ⟨w,wx,wy⟩ := h.mix (l a) (r v) (dv.trans (h.compatible v))
  have aw : overlap R a b < overlap R a w := by
    refine va.trans_le ?_
    rw [h.overlap_mul,h.overlap_mul,wx,wy,overlap_self]
    exact Nat.mul_le_mul_right _ (overlap_le _ _ _)
  have wb : overlap R a b < overlap R w b := by
    refine vb.trans_le ?_
    rw [h.overlap_mul,h.overlap_mul,wx,wy,eq,overlap_self,overlap_comm U]
    exact Nat.mul_le_mul_right _ (overlap_le _ _ _)
  exact .trans _ _ _ (h.decompose a w wx.symm (pos.trans aw))
    (h.decompose w b (wx.trans eq) (pos.trans wb))
termination_by Nat.card V - overlap R a b
decreasing_by
  · have le : overlap R a w ≤ Nat.card V := (Set.ncard_mono (Set.subset_univ _)).trans_eq (Set.ncard_univ V)
    omega
  · have le : overlap R w b ≤ Nat.card V := (Set.ncard_mono (Set.subset_univ _)).trans_eq (Set.ncard_univ V)
    omega

theorem right_link (h : Tensor P Q R U T c d e l r)
    {a b : V} (eq : nb U (l a) = nb U (l b)) : EqvGen (RightStep R U l) a b := by
  let L := RightStep R U l
  let F := fun y => ∃ v, l v = l a ∧ r v = y ∧ EqvGen L a v
  have lift {y z : Y} (p : 0 < overlap T y z) (m : F y) : F z := by
    obtain ⟨v,vx,rfl,path⟩ := m
    obtain ⟨w,wx,wy⟩ := h.mix (l v) z ((h.compatible v).trans (h.right.overlap_color p))
    have pos : 0 < overlap R v w := by
      rw [h.overlap_mul,wx,wy,overlap_self]
      exact Nat.mul_pos (h.left.deg_pos _) p
    exact ⟨w,wx.trans vx,wy,.trans _ _ _ path (h.decompose _ _ wx.symm pos)⟩
  have start : F (r a) := ⟨a,rfl,rfl,.refl _⟩
  have same : e (r a) = e (r b) := by
    obtain ⟨x,hx⟩ := h.left.base.out (l a)
    have h' : U (l b) x := by change x ∈ nb U (l b);rw [← eq];exact hx
    rw [← h.compatible,← h.compatible,h.left.swap (h.left.sym hx),h.left.swap (h.left.sym h')]
  have m : F (r b) := (fix_iff F (fun {_ _} p =>
    ⟨lift p,lift (by rwa [overlap_comm])⟩) (h.right.even same)).mp start
  obtain ⟨v,vx,vy,path⟩ := m
  exact .trans _ _ _ path (.rel _ _ (h.right_twin (by rw [vx,eq]) vy))

theorem maps_twins (h : Tensor P Q R U T c d e l r) (f : R ≃r R)
    {a b : V} (eq : nb U (l a) = nb U (l b)) : nb U (l (f a)) = nb U (l (f b)) := by
  refine eq_of_arcs (fun v => nb U (l (f v))) ?_ (h.right_link eq)
  intro x y step
  apply h.right_step_eq
  refine ⟨⟨by rw [overlap_map];exact step.1.1,?_⟩,by rw [h.deg_left_eq,overlap_map];exact step.2⟩
  rintro ⟨v,lx,ly⟩
  obtain ⟨w,rfl⟩ := f.surjective v
  rw [overlap_map,overlap_map] at lx ly
  exact step.1.2 ⟨w,lx,ly⟩

end Tensor
end Gillibert.Two.Product
end

section
/-!
Projecting vertex transitivity to the two factors.  The left coordinate
of an image is determined up to twins. Hall's theorem makes consistent
choices of twin representatives, and a swap gives a prescribed target.
-/

open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V X Y G P Q : Type} [Group G] [MulAction G V]
    [Group P] [MulAction P X] [Group Q] [MulAction Q Y]
    {R : V → V → Prop} {U : X → X → Prop} {T : Y → Y → Prop}
    {c : V → Bool} {d : X → Bool} {e : Y → Bool} {l : V → X} {r : V → Y}

theorem Incidence.layer_eq (h : Incidence G R c) (vt : VT R) (a b : V) :
    {v | c v = c a}.ncard = {v | c v = c b}.ncard := by
  obtain ⟨f,rfl⟩ := vt a b
  have pres (g : R ≃r R) {x y : V} (he : c x = c y) : c (g x) = c (g y) := by
    refine preserves_equal (G := R ≃r R) (fun u {_ _} m => u.map_rel_iff.mpr m)
      h.base ?_ ?_ g he
    · intro u v m
      rw [h.swap m]
      cases c u <;> decide
    · intro x y z
      cases c x <;> cases c y <;> cases c z <;> decide
  have eq : f '' {v | c v = c a} = {v | c v = c (f a)} := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact pres f hv
    · intro e
      exact ⟨f.symm x,by simpa using pres f.symm e,f.apply_symm_apply _⟩
  rw [← eq,Set.ncard_image_of_injective _ f.injective]

theorem Incidence.change (h : Incidence P U d) {x y z w : X}
    (a : nb U x = nb U z) (b : nb U y = nb U w) (t : U x y) : U z w := by
  have t' : U z y := by change y ∈ nb U z;rw [← a];exact t
  apply h.sym
  change z ∈ nb U w
  rw [← b]
  exact h.sym t'

noncomputable def Incidence.switch (h : Incidence P U d) {x y : X}
    (eq : nb U x = nb U y) : U ≃r U where
  toEquiv := Equiv.swap x y
  map_rel_iff' := by
    have same (z : X) : nb U (Equiv.swap x y z) = nb U z := by
      by_cases a : z = x
      · rw [a,Equiv.swap_apply_left,eq]
      by_cases b : z = y
      · rw [b,Equiv.swap_apply_right,eq]
      rw [Equiv.swap_apply_of_ne_of_ne a b]
    intro a b
    exact ⟨h.change (same _) (same _),h.change (same _).symm (same _).symm⟩

namespace Tensor

theorem layer_mul (h : Tensor P Q R U T c d e l r) (v : V) :
    {a | c a = c v}.ncard =
      {x | d x = d (l v)}.ncard * {y | e y = e (r v)}.ncard := by
  have eq : (fun a => (l a,r a)) '' {a | c a = c v} =
      {x | d x = d (l v)} ×ˢ {y | e y = e (r v)} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨a,ha,t⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      exact ⟨(h.lc a).trans (ha.trans (h.lc v).symm),
        (h.rc a).trans (ha.trans (h.rc v).symm)⟩
    · rintro ⟨i,j⟩
      obtain ⟨a,rfl,rfl⟩ := h.mix x y (i.trans ((h.compatible v).trans j.symm))
      exact ⟨a,(h.lc a).symm.trans (i.trans (h.lc v)),rfl⟩
  rw [← Set.ncard_image_of_injective _ h.injective,eq,Set.ncard_prod]

theorem layer_eq (h : Tensor P Q R U T c d e l r) (inc : Incidence G R c)
    (vt : VT R) (a b : V) :
    {x | d x = d (l a)}.ncard = {x | d x = d (l b)}.ncard := by
  have cop (x y : V) : {v | d v = d (l x)}.ncard.Coprime {v | e v = e (r y)}.ncard :=
    h.cop.of_dvd (h.left.layer_dvd _) (h.right.layer_dvd _)
  have t := inc.layer_eq vt a b
  rw [h.layer_mul,h.layer_mul] at t
  exact Nat.dvd_antisymm
    ((cop a b).dvd_of_dvd_mul_right (by rw [← t]; exact dvd_mul_right _ _))
    ((cop b a).dvd_of_dvd_mul_right (by rw [t]; exact dvd_mul_right _ _))

theorem fiber_size (h : Tensor P Q R U T c d e l r) (a : V) :
    {v | l v = l a}.ncard = {y | e y = e (r a)}.ncard := by
  have inj : Set.InjOn r {v | l v = l a} := fun v hv w hw t =>
    h.injective (Prod.ext (hv.trans hw.symm) t)
  have eq : r '' {v | l v = l a} = {y | e y = e (r a)} := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (h.compatible v).symm.trans ((congrArg d hv).trans (h.compatible a))
    · intro hy
      exact h.mix (l a) y ((h.compatible a).trans hy.symm)
  rw [← inj.ncard_image,eq]

variable [Finite V] [Finite X]

theorem project_perm (f : V ≃ V) (x₀ : V) (uniform : ∀ x : X,
    {v | l v = x}.ncard = {v | l v = l x₀}.ncard) :
    ∃ g : X ≃ X, ∀ x, ∃ a : V, l a = x ∧ l (f a) = g x := by
  let k := {v | l v = l x₀}.ncard
  have pos : 0 < k := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀,rfl⟩
  let s := fun x => (Set.toFinite {v | l v = x}).toFinset
  have mem (x : X) (v : V) : v ∈ s x ↔ l v = x := Set.Finite.mem_toFinset _
  have scard (x : X) : (s x).card = k := by
    rw [← Set.ncard_eq_toFinset_card,uniform]
  have size (A : Finset X) : (A.biUnion s).card = A.card * k := by
    have disj : (A : Set X).PairwiseDisjoint s := by
      intro x _ y _ ne
      exact Finset.disjoint_left.mpr fun v vx vy =>
        ne (((mem _ _).mp vx).symm.trans ((mem _ _).mp vy))
    rw [Finset.card_biUnion disj]
    simp [scard]
  let cand := fun x => (s x).image (fun v => l (f v))
  have hall (A : Finset X) : A.card ≤ (A.biUnion cand).card := by
    have incl : (A.biUnion s).image f ⊆ (A.biUnion cand).biUnion s := by
      intro v hv
      obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨x,hx,ax⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨l (f a),
        Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨a,ax,rfl⟩⟩,
        (mem _ _).mpr rfl⟩
    have le := Finset.card_le_card incl
    rw [Finset.card_image_of_injective _ f.injective,size,size] at le
    exact Nat.le_of_mul_le_mul_right le pos
  obtain ⟨g,inj,hit⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' cand).mp hall
  refine ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,fun x => ?_⟩
  obtain ⟨a,m,ha⟩ := Finset.mem_image.mp (hit x)
  exact ⟨a,(mem _ _).mp m,ha⟩

variable [Finite Y]

theorem lift_preserves (h : Tensor P Q R U T c d e l r)
    (f : R ≃r R) (g : X ≃ X) (hit : ∀ x, ∃ a, l a = x ∧ l (f a) = g x)
    {x y : X} (xy : U x y) : U (g x) (g y) := by
  have same (v : V) : nb U (l (f v)) = nb U (g (l v)) := by
    obtain ⟨a,eq,t⟩ := hit (l v)
    rw [← t]
    exact h.maps_twins f (by rw [eq])
  obtain ⟨a,b,t,rfl,rfl⟩ := h.lift_edge xy
  exact h.left.change (same _) (same _) (((h.adj _ _).mp (f.map_rel_iff.mpr t)).1)

theorem left_vt (h : Tensor P Q R U T c d e l r) (inc : Incidence G R c) (vt : VT R) :
    VT U := by
  intro x y
  obtain ⟨a,rfl⟩ := h.ls x
  obtain ⟨b,rfl⟩ := h.ls y
  obtain ⟨f,rfl⟩ := vt a b
  obtain ⟨g,hit⟩ := project_perm (l := l) f.toEquiv a (by
    intro x
    obtain ⟨z,rfl⟩ := h.ls x
    rw [h.fiber_size,h.fiber_size,h.flip.layer_eq inc vt z a])
  have rev (x : X) : ∃ v, l v = x ∧ l (f.symm v) = g.symm x := by
    obtain ⟨z,hz,t⟩ := hit (g.symm x)
    exact ⟨f z,t.trans (g.apply_symm_apply _),by rw [f.symm_apply_apply,hz]⟩
  let u : U ≃r U := {
    toEquiv := g
    map_rel_iff' := by
      intro x y
      refine ⟨fun t => ?_,h.lift_preserves f g hit⟩
      simpa using h.lift_preserves f.symm g.symm rev t }
  have eq : nb U (g (l a)) = nb U (l (f a)) := by
    obtain ⟨v,hv,t⟩ := hit (l a)
    rw [← t]
    exact h.maps_twins f (by rw [hv])
  exact ⟨u.trans (h.left.switch eq),Equiv.swap_apply_left _ _⟩

end Tensor
end Gillibert.Two.Product
end

section
/-!
Two factor tours combine by synchronized traversal.  Their lengths have
greatest common divisor two, exactly the parity constraint on the colors.
-/
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V X Y G P Q : Type} [Group G] [MulAction G V]
    [Group P] [MulAction P X] [Group Q] [MulAction Q Y]
    {R A : V → V → Prop} {U : X → X → Prop} {T : Y → Y → Prop}
    {c : V → Bool} {d : X → Bool} {e : Y → Bool} {l : V → X} {r : V → Y}

theorem iterate_color (h : Incidence G R c) {f : V → V} (arcs : ∀ v, R v (f v))
    (v : V) (n : ℕ) : c (f^[n] v) = if n % 2 = 0 then c v else !(c v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',h.swap (arcs _),ih]
    by_cases q : n % 2 = 0
    · rw [if_pos q,if_neg (by omega)]
    · rw [if_neg q,if_pos (by omega),Bool.not_not]

theorem parity {i j : ℕ} {a : Bool}
    (h : (if i % 2 = 0 then a else !a) = if j % 2 = 0 then a else !a) :
    i ≡ j [MOD 2] := by
  change i % 2 = j % 2
  split_ifs at h <;> first | omega | cases a <;> contradiction

theorem iterate_mod {f : V → V} {v : V} {n i j : ℕ}
    (per : Function.IsPeriodicPt f n v) (eq : i ≡ j [MOD n]) :
    f^[i] v = f^[j] v := by
  rw [← per.iterate_mod_apply i,← per.iterate_mod_apply j,show i%n = j%n from eq]

variable [Finite V]

theorem Incidence.card (h : Incidence G R c) (vt : VT R) (a : V) :
    Nat.card V = 2 * {v | c v = c a}.ncard := by
  obtain ⟨b,t⟩ := h.base.out a
  have eq : {v | c v = c a}ᶜ = {v | c v = c b} := by
    ext x
    change c x ≠ c a ↔ c x = c b
    rw [h.swap t]
    cases c x <;> cases c a <;> decide
  rw [← Set.ncard_add_ncard_compl {v | c v = c a},eq,← h.layer_eq vt a b,two_mul]

theorem iterate_periodic {f : V → V} (inj : Function.Injective f) (x : V)
    (sur : ∀ v, ∃ i : ℕ, f^[i] x = v) : Function.IsPeriodicPt f (Nat.card V) x := by
  let e := fun i : ℕ => f^[i] x
  have bij := orbit_bijective e sur (fun i j k h => by
    unfold e at *
    rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply,h]) rfl
  obtain ⟨⟨j,hj⟩,eq⟩ := bij.2 (e (Nat.card V))
  change f^[j] x = f^[Nat.card V] x at eq
  cases j with
  | zero => exact eq.symm
  | succ j =>
    have t : f^[j] x = f^[Nat.card V-1] x := by
      apply inj
      rw [← Function.iterate_succ_apply' f,← Function.iterate_succ_apply' f,
        show (Nat.card V - 1).succ = Nat.card V by omega,eq]
    have z := congrArg Fin.val
      (bij.1 (a₁ := ⟨j,by omega⟩) (a₂ := ⟨Nat.card V-1,by omega⟩) t)
    change j = Nat.card V - 1 at z
    omega

theorem cycle_function (base : Base A) (det : Deterministic A) (x : V) :
    ∃ f : V → V, (∀ v, A v (f v)) ∧ (∀ v, ∃ i : ℕ, f^[i] x = v) ∧
      Function.IsPeriodicPt f (Nat.card V) x := by
  obtain ⟨f,arcs,sur⟩ := Tour.permutation (R := A) ⟨A,le_rfl,base,det⟩ x
  refine ⟨f,arcs,sur,iterate_periodic ?_ x sur⟩
  apply Finite.injective_iff_surjective.mpr
  intro v
  obtain ⟨a,t⟩ := base.back v
  exact ⟨a,det (arcs a) t⟩

namespace Tensor

variable [Finite X] [Finite Y]

omit [Finite V] in
theorem gcd_card (h : Tensor P Q R U T c d e l r)
    (vx : VT U) (vy : VT T) (x : X) (y : Y) :
    (Nat.card X).gcd (Nat.card Y) = 2 := by
  have cop := h.cop.of_dvd (h.left.layer_dvd x) (h.right.layer_dvd y)
  rw [h.left.card vx x,h.right.card vy y,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]

omit [Finite V] in
theorem tour (h : Tensor P Q R U T c d e l r)
    (vx : VT U) (vy : VT T) (left : Tour U) (right : Tour T) : Tour R := by
  obtain ⟨A,la,aBase,da⟩ := left
  obtain ⟨B,lb,bBase,db⟩ := right
  let L := fun a b => A (l a) (l b) ∧ B (r a) (r b)
  refine ⟨L,fun a b t => (h.adj a b).mpr ⟨la _ _ t.1,lb _ _ t.2⟩,⟨?_,?_,?_⟩,?_⟩
  · intro a
    obtain ⟨x,u⟩ := aBase.out (l a)
    obtain ⟨y,v⟩ := bBase.out (r a)
    have col : d x = e y := by
      rw [h.left.swap (la _ _ u),h.right.swap (lb _ _ v),h.compatible]
    obtain ⟨b,hb,kb⟩ := h.mix x y col
    exact ⟨b,by unfold L;rw [hb,kb];exact ⟨u,v⟩⟩
  · intro a
    obtain ⟨x,u⟩ := aBase.back (l a)
    obtain ⟨y,v⟩ := bBase.back (r a)
    have col : d x = e y := by
      rw [h.left.swap (h.left.sym (la _ _ u)),h.right.swap (h.right.sym (lb _ _ v)),h.compatible]
    obtain ⟨b,hb,kb⟩ := h.mix x y col
    exact ⟨b,by unfold L;rw [hb,kb];exact ⟨u,v⟩⟩
  · intro a b
    obtain ⟨f,hf,sf,pf⟩ := cycle_function aBase da (l a)
    obtain ⟨g,hg,sg,pg⟩ := cycle_function bBase db (r a)
    obtain ⟨i,hi⟩ := sf (l b)
    obtain ⟨j,hj⟩ := sg (r b)
    have eq : i ≡ j [MOD (Nat.card X).gcd (Nat.card Y)] := by
      rw [h.gcd_card vx vy (l a) (r a)]
      have col := h.compatible b
      rw [← hi,← hj,iterate_color h.left (fun v => la _ _ (hf v)),
        iterate_color h.right (fun v => lb _ _ (hg v)),h.compatible] at col
      exact parity col
    obtain ⟨k,ki,kj⟩ := Nat.chineseRemainder' eq
    have walk (n : ℕ) : ∃ v, l v = f^[n] (l a) ∧ r v = g^[n] (r a) ∧ EqvGen L a v := by
      induction n with
      | zero => exact ⟨a,rfl,rfl,.refl _⟩
      | succ n ih =>
        obtain ⟨v,hv,kv,path⟩ := ih
        have col : d (f (l v)) = e (g (r v)) := by
          rw [h.left.swap (la _ _ (hf _)),h.right.swap (lb _ _ (hg _)),h.compatible]
        obtain ⟨w,hw,kw⟩ := h.mix _ _ col
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← hv,← kv]
        exact ⟨w,hw,kw,.trans _ _ _ path (.rel _ _
          (by unfold L;rw [hw,kw];exact ⟨hf _,hg _⟩))⟩
    obtain ⟨v,hv,kv,path⟩ := walk k
    have vb : v = b := h.injective (Prod.ext (hv.trans ((iterate_mod pf ki).trans hi))
      (kv.trans ((iterate_mod pg kj).trans hj)))
    exact vb ▸ path
  · intro a b z t u
    exact h.injective (Prod.ext (da t.1 u.1) (db t.2 u.2))

end Tensor
end Gillibert.Two.Product
end

section
open scoped Classical
open MulAction Relation Subgroup
namespace Gillibert.Two.Product

open Layer

variable {V G : Type} [Group G] [MulAction G V]

/-- A Hall subgroup of a nilpotent finite group is normal. -/
theorem hall_normal [Group.IsNilpotent G] (H : Subgroup G)
    (cop : (Nat.card H).Coprime H.index) : H.Normal := by
  let N := normalizer (H : Set G)
  have le : H ≤ N := le_normalizer
  let K := H.subgroupOf N
  have nrm : K.Normal := normal_in_normalizer
  have cp : (Nat.card H).Coprime (Nat.card (N ⧸ K)) := by
    rw [← index_eq_card]
    exact cop.of_dvd_right (relIndex_dvd_index_of_le le)
  have all (g : G) (hg : g ∈ normalizer (N : Set G)) (x : G) (hx : x ∈ H) :
      g * x * g⁻¹ ∈ H := by
    let y : N := ⟨g * x * g⁻¹,(mem_normalizer_iff.mp hg x).mp (le hx)⟩
    have py : y ^ Nat.card H = 1 := by
      apply Subtype.ext
      change (g * x * g⁻¹) ^ Nat.card H = 1
      rw [conj_pow,orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx),mul_one,mul_inv_cancel]
    change y ∈ K
    rw [← QuotientGroup.eq_one_iff]
    have z : (y : N ⧸ K) ^ (Nat.card H).gcd (Nat.card (N ⧸ K)) = 1 :=
      pow_gcd_eq_one.mpr ⟨by rw [← QuotientGroup.mk_pow,py];rfl,pow_card_eq_one'⟩
    rwa [cp.gcd_eq_one,pow_one] at z
  apply normalizer_eq_top_iff.mp
  apply (normalizerCondition_iff_only_full_group_self_normalizing.mp
    Group.normalizerCondition_of_isNilpotent) N
  refine le_antisymm ?_ le_normalizer
  intro g hg
  rw [show N = normalizer (H : Set G) from rfl,mem_normalizer_iff]
  intro x
  refine ⟨all g hg x,fun hx => ?_⟩
  simpa [mul_assoc] using all g⁻¹ ((normalizer (N : Set G)).inv_mem hg) _ hx

/-- Either a prime power order, or a decomposition into proper direct
factors of coprime orders. -/
theorem split_nilpotent (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    (∃ p n : ℕ, p.Prime ∧ Nat.card G = p ^ n) ∨
    (∃ P Q : Subgroup G, P.Normal ∧ Q.Normal ∧ P.IsComplement' Q ∧
      (Nat.card P).Coprime (Nat.card Q) ∧ Nat.card P < Nat.card G ∧
      Nat.card Q < Nat.card G) := by
  by_cases one : Nat.card G = 1
  · exact Or.inl ⟨2,0,Nat.prime_two,one⟩
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd one
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  let A := (P : Subgroup G)
  have nor : A.Normal := inferInstanceAs (P : Subgroup G).Normal
  have hpA : Nat.card A = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
  obtain ⟨B,hb⟩ := exists_left_complement'_of_coprime P.card_coprime_index
  have cmp : A.IsComplement' B := hb.symm
  have cop : (Nat.card A).Coprime (Nat.card B) := by
    rw [← hb.index_eq_card]
    exact P.card_coprime_index
  have bn : B.Normal := hall_normal _ (by rw [cmp.index_eq_card];exact cop.symm)
  by_cases b : Nat.card B = 1
  · exact Or.inl ⟨p,_,hp,by rw [← cmp.card_mul_card,b,mul_one,hpA]⟩
  have a : Nat.card A ≠ 1 := fun e => P.ne_bot_of_dvd_card dvd (Subgroup.card_eq_one.mp e)
  have pa : 0 < Nat.card A := Nat.card_pos
  have pb : 0 < Nat.card B := Nat.card_pos
  refine Or.inr ⟨A,B,nor,bn,cmp,cop,?_,?_⟩
  · rw [← cmp.card_mul_card]
    exact (mul_one (Nat.card A)).symm.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) pa)
  · rw [← cmp.card_mul_card]
    exact (one_mul (Nat.card B)).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) pb)

variable {P Q : Subgroup G}

theorem split_action (cmp : P.IsComplement' Q) (g : G) :
    ∃ (p : P) (q : Q), g = (p : G) * (q : G) := by
  obtain ⟨⟨p,q⟩,eq⟩ := (isComplement_iff_bijective P Q).mp cmp |>.2 g
  exact ⟨p,q,eq.symm⟩

theorem independent [P.Normal] [Q.Normal] (cmp : P.IsComplement' Q)
    (cop : (Nat.card P).Coprime (Nat.card Q)) (a : V)
    (p : P) (q : Q) (eq : p • a = q • a) : p • a = a := by
  have com := commute_of_normal_of_disjoint P Q inferInstance inferInstance
    cmp.disjoint _ _ p.2 q.2
  have same (n : ℕ) : (p : G)^n • a = (q : G)^n • a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_smul,ih,← mul_smul,(com.pow_right n).eq,mul_smul]
      change (q : G)^n • (p • a) = _
      rw [eq,pow_succ,mul_smul]
      rfl
  obtain ⟨n,hp,hq⟩ := Nat.chineseRemainder cop 1 0
  have pp := pow_eq_pow_of_modEq hp (orderOf_dvd_iff_pow_eq_one.mp (P.orderOf_dvd_natCard p.2))
  have qq := pow_eq_pow_of_modEq hq (orderOf_dvd_iff_pow_eq_one.mp (Q.orderOf_dvd_natCard q.2))
  change (p : G) • a = a
  simpa [pp,qq] using same n

end Gillibert.Two.Product
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V X Y G : Type} [Group G] [MulAction G V] [MulAction G X] [MulAction G Y]
    {P Q : Subgroup G} {R : V → V → Prop}
    {c : V → Bool} {l : V → X} {r : V → Y}

namespace Incidence

theorem color_factor (h : Incidence G R c) (proj : Projection Q l) :
    ∃ d : X → Bool, ∀ v, d (l v) = c v := by
  choose t ht using proj.onto
  refine ⟨fun x => c (t x),fun v => ?_⟩
  obtain ⟨g,e⟩ := (proj.fibers _ _).mp (ht (l v))
  exact (congrArg c e.symm).trans (h.color g v)

theorem proj_action (proj : Projection Q l) (p : P) (q : Q) (v : V) :
    l (((p : G) * (q : G)) • v) = p • l v := by
  rw [mul_smul,proj.act]
  change (p : G) • l (q • v) = _
  rw [proj.quot_eq]
  rfl

theorem factor (h : Incidence G R c) (cmp : P.IsComplement' Q) (proj : Projection Q l)
    {d : X → Bool} (hd : ∀ v, d (l v) = c v) :
    Incidence P (imageRel l R) d where
  base := proj.image_base h.base
  sym := by
    rintro _ _ ⟨a,b,rfl,rfl,ab⟩
    exact ⟨b,a,rfl,rfl,h.sym ab⟩
  swap := by
    rintro _ _ ⟨a,b,rfl,rfl,ab⟩
    rw [hd,hd,h.swap ab]
  stable := fun g => proj.image_stable h.stable g.1
  color p x := by
    obtain ⟨v,rfl⟩ := proj.onto x
    change d ((p : G) • l v) = d (l v)
    rw [← proj.act,hd,hd,h.color]
  arcs := by
    rintro _ _ _ _ ⟨a,b,rfl,rfl,ab⟩ ⟨x,y,rfl,rfl,xy⟩ eq
    rw [hd,hd] at eq
    obtain ⟨g,rfl,rfl⟩ := h.arcs ab xy eq
    obtain ⟨p,q,rfl⟩ := split_action cmp g
    exact ⟨p,(proj_action proj p q _).symm,(proj_action proj p q _).symm⟩

theorem decompose [P.Normal] [Q.Normal] (h : Incidence G R c) (cmp : P.IsComplement' Q)
    (cop : (Nat.card P).Coprime (Nat.card Q)) (lp : Projection Q l) (rp : Projection P r) :
    ∃ (d : X → Bool) (e : Y → Bool),
      Tensor P Q R (imageRel l R) (imageRel r R) c d e l r := by
  obtain ⟨d,hd⟩ := h.color_factor lp
  obtain ⟨e,he⟩ := h.color_factor rp
  have inj : Function.Injective (fun v => (l v,r v)) := by
    intro a b eq
    obtain ⟨p,ph⟩ := (rp.fibers _ _).mp (congrArg Prod.snd eq)
    obtain ⟨q,qh⟩ := (lp.fibers _ _).mp (congrArg Prod.fst eq)
    exact ph.symm.trans (independent cmp cop b p q (ph.trans qh.symm))
  refine ⟨d,e,h.factor cmp lp hd,h.factor cmp.symm rp he,cop,hd,he,lp.onto,rp.onto,inj,?_,?_⟩
  · intro x y col
    obtain ⟨a,rfl⟩ := lp.onto x
    obtain ⟨b,rfl⟩ := rp.onto y
    rw [hd,he] at col
    obtain ⟨g,rfl⟩ := (show a ∈ orbit G b by rw [h.orbit_eq];exact col)
    obtain ⟨p,q,rfl⟩ := split_action cmp g
    refine ⟨p • b,?_,rp.quot_eq p b⟩
    rw [proj_action lp p q]
    exact lp.act p _
  · intro a b
    refine ⟨fun ab => ⟨⟨a,b,rfl,rfl,ab⟩,⟨a,b,rfl,rfl,ab⟩⟩,?_⟩
    rintro ⟨u,v⟩
    obtain ⟨z,az,hz⟩ := lp.preimage_out h.stable u
    obtain ⟨w,aw,hw⟩ := rp.preimage_out h.stable v
    obtain ⟨g,ga,gw⟩ := h.arcs aw az rfl
    obtain ⟨p,q,rfl⟩ := split_action cmp g
    have left (x : V) : l (p • x) = l (((p : G) * (q : G)) • x) :=
      (lp.act p _).trans (proj_action lp p q _).symm
    have pa : p • a = a := inj (Prod.ext ((left a).trans (congrArg l ga)) (rp.quot_eq p a))
    have pw : p • w = b := inj (Prod.ext ((left w).trans ((congrArg l gw).trans hz))
      ((rp.quot_eq p w).trans hw))
    have aim : R (p • a) (p • w) := h.stable p aw
    rwa [pa,pw] at aim

/-- Vertex-transitive bipartite incidence graphs admitting a finite
nilpotent edge-transitive action have a tour. -/
theorem nilpotent_tour {V G : Type} [Group G] [MulAction G V] {R : V → V → Prop}
    {c : V → Bool} [Finite V] [Nonempty V] [Finite G] [Group.IsNilpotent G]
    (h : Incidence G R c) (vt : VT R) : Tour R := by
  rcases split_nilpotent G with ⟨p,n,hp,size⟩|⟨A,B,ha,hb,cmp,cop,la,lb⟩
  · let a : V := Classical.arbitrary _
    obtain ⟨k,_,sz⟩ := (Nat.dvd_prime_pow hp).mp (show {v | c v = c a}.ncard ∣ p ^ n by rw [← size];exact h.layer_dvd a)
    exact h.power_tour vt hp a sz
  · obtain ⟨U,actU,l,lp⟩ := exists_projection V B
    obtain ⟨T,actT,r,rp⟩ := exists_projection V A
    have : Finite U := Finite.of_surjective l lp.onto
    have : Finite T := Finite.of_surjective r rp.onto
    have : Nonempty U := Nonempty.map l inferInstance
    have : Nonempty T := Nonempty.map r inferInstance
    obtain ⟨d,e,t⟩ := h.decompose cmp cop lp rp
    have vx := t.left_vt h vt
    have vy := t.flip.left_vt h vt
    exact t.tour vx vy (nilpotent_tour t.left vx) (nilpotent_tour t.right vy)
termination_by Nat.card G
decreasing_by
  · exact la
  · exact lb


end Incidence
end Gillibert.Two.Product
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G}

/-- Two tags with a finite nilpotent ambient group. -/
theorem path_of_two_nilpotent [Finite G] [Group.IsNilpotent G]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let : MulAction G (Vertex G S) := Product.rightAction
  have : Finite (Vertex G S) := finite_vertex
  have : Nonempty (Vertex G S) := hc.nonempty
  have h := Product.incidence_of_pair hc s t ne all
  exact (h.nilpotent_tour (Product.vt_of_graph vt)).path (point s 1)


end Gillibert.Two
end

section
/-!
Orient the quotient cycle of four equal orbits.  All edges lie over that
cycle, so passing to the directed relation preserves connectivity.
-/

open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product
open Layer

variable {V G : Type} [Group G] [MulAction G V] {P : Subgroup G}
    {R : V → V → Prop} {c : V → Bool} {m : ℕ}

namespace Incidence

def arrows (R : V → V → Prop) (A : Set V) := {e : V × V | e.1 ∈ A ∧ R e.1 e.2}

theorem arrows_card [Finite V] (vt : VT R) (A : Set V) (x : V) :
    (arrows R A).ncard = A.ncard * deg R x := by
  let f : (Σ a : A, nb R a) → arrows R A :=
    fun z => ⟨(z.1,z.2),z.1.2,z.2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨v,hv⟩,⟨w,hw⟩⟩ t
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (v,w) from congrArg Subtype.val t)
      rfl
    · rintro ⟨⟨a,b⟩,ha,hb⟩
      exact ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,rfl⟩
  let _ := Fintype.ofFinite A
  have reg (a : A) : Nat.card (nb R a) = deg R x := by
    obtain ⟨u,t⟩ := vt x a
    rw [Nat.card_coe_set_eq,← t]
    exact deg_map u x
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sigma]
  simp_rw [reg]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem equal_neighbors [Finite V] (h : Incidence G R c) (vt : VT R)
    {A B : Set V} (eq : A.ncard = B.ncard) (closed : ∀ a ∈ A, ∀ b, R a b → b ∈ B)
    {x y : V} (bx : x ∈ B) (xy : R x y) : y ∈ A := by
  let f := Prod.swap (α := V) (β := V)
  have incl : f '' arrows R A ⊆ arrows R B := by
    rintro _ ⟨⟨a,b⟩,⟨ha,e⟩,rfl⟩
    exact ⟨closed a ha b e,h.sym e⟩
  have full : f '' arrows R A = arrows R B := by
    apply Set.eq_of_subset_of_ncard_le incl
    have inj : Function.Injective f := fun _ _ he => by simpa [f] using congrArg Prod.swap he
    rw [Set.ncard_image_of_injective _ inj,arrows_card vt A x,arrows_card vt B x,eq]
  obtain ⟨⟨a,b⟩,⟨ha,_⟩,e⟩ := (show (x,y) ∈ f '' arrows R A by rw [full];exact ⟨bx,xy⟩)
  exact (show a = y from congrArg Prod.snd e) ▸ ha

theorem color_orbit (h : Incidence G R c) {a b : V} (m : b ∈ orbit P a) : c b = c a := by
  obtain ⟨g,rfl⟩ := m
  exact h.color g a

theorem fork [Finite V] (h : Incidence G R c) (vt : VT R)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x y : V) (xy : R x y) :
    ∃ z, R x z ∧ z ∉ orbit P y := by
  by_contra! no
  let A := orbit P x
  let B := orbit P y
  have closed (a : V) (ha : a ∈ A) (b : V) (ab : R a b) : b ∈ B := by
    obtain ⟨g,rfl⟩ := ha
    have t : R x ((g:G)⁻¹ • b) := by simpa [Subgroup.smul_def] using h.stable (g:G)⁻¹ ab
    obtain ⟨k,e⟩ := no _ t
    change k • y = _ at e
    exact ⟨g*k,(mul_smul g k y).trans ((congrArg (g • ·) e).trans (smul_inv_smul (g:G) b))⟩
  have eq : A.ncard = B.ncard := (size x).trans (size y).symm
  let U := fun a => a ∈ A ∨ a ∈ B
  have go {a b : V} (ab : R a b) : U a → U b := by
    rintro (ha|ha)
    · exact Or.inr (closed a ha b ab)
    · exact Or.inl (h.equal_neighbors vt eq closed ha ab)
  have incl : {v | c v = c x} ⊆ A := by
    intro v hv
    rcases (fix_iff U (fun {_ _} e => ⟨go e,go (h.sym e)⟩) (h.base.linked x v)).mp
      (.inl (mem_orbit_self _)) with t|t
    · exact t
    · have bad : c x = !(c x) := hv.symm.trans ((h.color_orbit t).trans (h.swap xy))
      exact (show ∀ z : Bool, z ≠ !z by decide) (c x) bad |>.elim
  have pos : 0 < (orbit P x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  have le := Set.ncard_mono incl
  rw [layer,show A = orbit P x from rfl,size] at le
  rw [size] at pos
  omega

theorem split_layer [Finite V] (h : Incidence G R c)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m)
    {x y : V} (col : c x = c y) (ne : y ∉ orbit P x) :
    orbit P x ∪ orbit P y = {v | c v = c x} := by
  have disj : Disjoint (orbit P x) (orbit P y) := by
    refine Set.disjoint_left.mpr ?_
    intro z zx zy
    exact ne (orbit_eq_iff.mp ((orbit_eq_iff.mpr zy).symm.trans (orbit_eq_iff.mpr zx)))
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro a (ax|ay)
    · exact h.color_orbit ax
    · exact (h.color_orbit ay).trans col.symm
  · rw [layer,Set.ncard_union_eq disj,size,size,two_mul]

theorem label [Finite V] (h : Incidence G R c)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x : V) :
    ∃ b : V → Bool, ∀ a z, c a = c z → (b a = b z ↔ z ∈ orbit P a) := by
  obtain ⟨y,e⟩ := h.base.out x
  have repr (i : Bool) : ∃ v, c v = i := by
    by_cases q : c x = i
    · exact ⟨x,q⟩
    · refine ⟨y,(h.swap e).trans ?_⟩
      revert q
      cases c x <;> cases i <;> decide
  choose r hr using repr
  refine ⟨fun a => decide (a ∈ orbit P (r (c a))),?_⟩
  intro a z col
  rw [decide_eq_decide,← col]
  constructor
  · intro equiv
    by_cases m : a ∈ orbit P (r (c a))
    · exact orbit_eq_iff.mp ((orbit_eq_iff.mpr (equiv.mp m)).trans (orbit_eq_iff.mpr m).symm)
    have full := h.split_layer layer size (hr (c a)) m
    have mem : z ∈ orbit P (r (c a)) ∪ orbit P a := by
      rw [full]
      exact col.symm.trans (hr _).symm
    exact mem.resolve_left (fun e => m (equiv.mpr e))
  · intro za
    exact ⟨fun ha => orbit_eq_iff.mp ((orbit_eq_iff.mpr za).trans (orbit_eq_iff.mpr ha)),
      fun hz => orbit_eq_iff.mp ((orbit_eq_iff.mpr za).symm.trans (orbit_eq_iff.mpr hz))⟩

theorem four_layers [Finite V] (h : Incidence G R c) (vt : VT R)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x : V) :
    ∃ L, L ≤ R ∧ Layers P L := by
  obtain ⟨b,hb⟩ := h.label layer size x
  let L := fun a z => R a z ∧ b z = (b a ^^ c a)
  have orient {a z : V} (e : R a z) : L z a ↔ ¬ L a z := by
    simp only [L,e,h.sym e,true_and,h.swap e]
    cases c a <;> cases b a <;> cases b z <;> decide
  have both (a : V) : (∃ z, L a z) ∧ (∃ z, L z a) := by
    obtain ⟨u,eu⟩ := h.base.out a
    obtain ⟨v,ev,no⟩ := h.fork vt layer size a u eu
    have diff : b u ≠ b v := fun eq => no ((hb u v
      ((h.swap eu).trans (h.swap ev).symm)).mp eq)
    by_cases q : b u = (b a ^^ c a)
    · exact ⟨⟨u,eu,q⟩,v,(orient ev).mpr (fun t => diff (q.trans t.2.symm))⟩
    · refine ⟨⟨v,ev,?_⟩,u,(orient eu).mpr (fun t => q t.2)⟩
      revert q diff
      cases b u <;> cases b v <;> cases b a ^^ c a <;> decide
  refine ⟨L,fun _ _ e => e.1,⟨fun a => (both a).1,fun a => (both a).2,?_⟩,?_,?_⟩
  · intro a z
    have go {u v : V} (e : R u v) : EqvGen L u v := by
      by_cases eo : L u v
      · exact .rel _ _ eo
      · exact .symm _ _ (.rel _ _ ((orient e).mpr eo))
    exact equiv_of_arcs id go (h.base.linked a z)
  · intro g a z e
    have gc (w : V) : c (g • w) = c w := h.color g w
    have gb (w : V) : b (g • w) = b w := (hb _ _ (gc w)).mpr (mem_orbit_smul _ _)
    exact ⟨h.stable g e.1,by rw [gb,gb,gc];exact e.2⟩
  · intro a u v e f
    exact mem_orbit_iff.mp ((hb u v ((h.swap e.1).trans (h.swap f.1).symm)).mp
      (e.2.trans f.2.symm))

theorem four_tour [Finite V] [Finite G] (h : Incidence G R c) (vt : VT R)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x : V)
    {p : ℕ} [Fact p.Prime] (gp : IsPGroup p P) (free : Semiregular P V) : Tour R := by
  obtain ⟨L,le,hl⟩ := h.four_layers vt layer size x
  exact (cyclic_layers gp hl free).mono le

end Incidence
end Gillibert.Two.Product
end

section
open scoped Classical
open MulAction Relation
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

open Layer

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {S : Set G}

theorem Product.Incidence.double_tour [Finite V] [Finite G]
    (h : Product.Incidence G R c) (vt : Product.VT R) (x : V)
    {p n d : ℕ} (hp : p.Prime) (cop : ¬ p ∣ d)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*p^n)
    (size : Nat.card G = 2*p^n*d) : Tour R := by
  have : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  have dvd : p^n ∣ Nat.card G := by rw [size]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨P,cp⟩ := Sylow.exists_subgroup_card_pow_prime p dvd
  have stab (a : V) : Nat.card (stabilizer G a) = d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*p^n by positivity)
    rw [← size,← layer a,← h.orbit_eq,orbit_card,Subgroup.index_mul_card]
  have bot (a : V) : stabilizer P a = ⊥ := by
    have disj : Disjoint P (stabilizer G a) := Subgroup.disjoint_of_coprime_natCard
      (by rw [cp,stab];exact (hp.coprime_pow_of_not_dvd cop).symm)
    apply bot_unique
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    have t : g.val ∈ P ⊓ stabilizer G a := ⟨g.2,hg⟩
    rwa [disjoint_iff.mp disj,Subgroup.mem_bot] at t
  have free : Semiregular P V := by
    intro g a fix b
    have t : g ∈ stabilizer P a := fix
    rw [bot,Subgroup.mem_bot] at t
    rw [t,one_smul]
  have small (a : V) : (orbit P a).ncard = p^n := by
    rw [orbit_card,bot,Subgroup.index_bot,cp]
  exact h.four_tour vt layer small x (IsPGroup.of_card cp) free

theorem path_of_two_double_classes [Finite G]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = 2*p^n)
    (cop : ¬ p ∣ orderOf (s:G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let : MulAction G (Vertex G S) := Product.rightAction
  have : Finite (Vertex G S) := finite_vertex
  have h := Product.incidence_of_pair hc s t ne all
  have layers (a : Vertex G S) :
      {v : Vertex G S | decide (v.1 = s) = decide (a.1 = s)}.ncard = 2*p^n := by
    let A := {v : Vertex G S | v.1 = a.1}
    have eq : {v : Vertex G S | decide (v.1 = s) = decide (a.1 = s)} = A := by
      ext v
      change decide (v.1 = s) = decide (a.1 = s) ↔ v.1 = a.1
      rcases all v.1 with h|h <;> rcases all a.1 with k|k <;> simp [h,k,ne,ne.symm]
    let f : Cycles (a.1:G) → A := fun u => ⟨⟨a.1,u⟩,rfl⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G)) (congrArg Subtype.val h),?_⟩
      rintro ⟨⟨u,v⟩,h⟩
      change u = a.1 at h
      subst u
      exact ⟨v,rfl⟩
    rw [eq,← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),
      ← General.equal_classes vt s a.1,card]
  have size := (General.classes_mul_order (s:G)).symm
  rw [card] at size
  exact (h.double_tour (Product.vt_of_graph vt) (point s 1) hp cop layers size).path (point s 1)


end Gillibert.Two
end

section
namespace Gillibert.Core
variable {G : Type} [Group G]

/-- Arcs of the left Cayley digraph. -/
def Step (C : Set G) (x y : G) : Prop := ∃ c ∈ C, y = c * x

def Lists (C U : Set G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Step C) ∧ ∀ x, x ∈ l ↔ x ∈ U

/-- In a finite group a forward invariant set is invariant under the inverse too. -/
theorem inverse_closed [Finite G] {U : Set G} {h : G}
    (hu : ∀ x ∈ U, h * x ∈ U) (x : G) (hx : x ∈ U) : h⁻¹ * x ∈ U := by
  let f : U → U := fun y => ⟨h * y.1,hu y.1 y.2⟩
  have inj : Function.Injective f := fun y z e =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have eq : h * y.val = x := congrArg Subtype.val e
  rw [← eq, inv_mul_cancel_left]
  exact y.2

theorem cover_of_closed [Finite G] {U : Set G} {H : Subgroup G} {h : G}
    (one : (1:G) ∈ U)
    (left : ∀ y ∈ H, ∀ x ∈ U, y * x ∈ U)
    (step : ∀ x ∈ U, h * x ∈ U) :
    (↑(H ⊔ Subgroup.zpowers h) : Set G) ⊆ U := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : H ⊔ Subgroup.zpowers h ≤ L := sup_le (fun _ hx => left _ hx)
    (Subgroup.zpowers_le.mpr step)
  intro x hx
  simpa using (show x * 1 ∈ U from (le hx : x ∈ L) _ one)

/-- Repeat a path in H in successive cosets, joining its last vertex to the next
first by c. Normalization ensures that the translated blocks exhaust the product. -/
theorem extend_lists [Finite G] {C : Set G} {H : Subgroup G}
    (path : Lists C H) {c : G} (hc : c ∈ C) (hn : c ∈ Subgroup.normalizer (H : Set G)) :
    Lists C (H ⊔ Subgroup.zpowers c : Subgroup G) := by
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Step C) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch,mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq])⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact ⟨k,hk,mul_assoc _ _ _⟩)
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      exact ⟨c,hc,by change a*w = c*(b*z); unfold w d; group⟩
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx

theorem lists_of_chain [Finite G] (K : Subgroup G) (C : Set G) (sub : C ⊆ K)
    (chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ C, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G)) : Lists C K := by
  let P (H : Subgroup G) : Prop := H ≤ K ∧ Lists C H
  have init : P ⊥ := ⟨bot_le,[1],by simp,by simp,by simp⟩
  obtain ⟨H,_,⟨hk,path⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  by_cases h : H = K
  · exact h ▸ path
  obtain ⟨c,hc,outside,norm⟩ := chain H (lt_of_le_of_ne hk h)
  have le := max (y := H ⊔ Subgroup.zpowers c)
    ⟨sup_le hk (Subgroup.zpowers_le.mpr (sub hc)),extend_lists path hc norm⟩ le_sup_left
  exact (outside (le ((show Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c from le_sup_right) (Subgroup.mem_zpowers c)))).elim

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

/-- A common transversal. Every tagged coset has one point of K. -/
structure Transversal (S : Set G) (K : Set G) : Prop where
  cover (s : S) (x : G) : ∃ k ∈ K, point s k = point s x
  unique (s : S) {x y : G} : x ∈ K → y ∈ K → point s x = point s y → x = y

theorem order_tags {T : Type} [Finite T] {a b : T} (ne : a ≠ b) :
    ∃ l : List T, l.Nodup ∧ (∀ t, t ∈ l) ∧ l.head? = some a ∧ l.getLast? = some b := by
  let _ := Fintype.ofFinite T
  let m := ((Finset.univ.erase a).erase b).toList
  have hm : ∀ t, t ∈ m ↔ t ≠ b ∧ t ≠ a := by simp [m]
  refine ⟨a :: (m ++ [b]),?_,?_,rfl,?_⟩
  · have nd : m.Nodup := Finset.nodup_toList _
    simp [hm,ne,List.nodup_append,nd]
    exact fun _ h _ => h
  · intro t
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm]
    by_cases h : t = a
    · exact Or.inl h
    · by_cases k : t = b
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl ⟨k,h⟩)
  · change ((a::m) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem clique_block [Finite S] (x : G) (a b : S) (ne : a ≠ b) :
    ∃ l : List (Vertex G S), l.Nodup ∧ l.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ l ↔ ∃ s : S, point s x = v) ∧
      l.head? = some (point a x) ∧ l.getLast? = some (point b x) := by
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags ne
  let f := fun t : S => point t x
  refine ⟨l.map f, nd.map (fun _ _ h => congrArg Sigma.fst h), ?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact (show List.Pairwise (· ≠ ·) l from nd).isChain.imp
      (fun {_ _} h => adj_point _ _ _ h)
  · simp [f,all]
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

def CanJoin (a : S) (x y : G) : Prop :=
  ∃ t : S, a ≠ t ∧ (gGraph G S).Adj (point t x) (point a y)

theorem expand_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (x : G) (l : List G) (uniq : (x::l).Nodup) (chain : (x::l).IsChain (CanJoin a))
    (inside : ∀ y ∈ x::l, y ∈ K) :
    ∃ p : List (Vertex G S), p.Nodup ∧ p.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ p ↔ ∃ y ∈ x::l, ∃ t : S, point t y = v) ∧ p.head? = some (point a x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨p,hp,ch,mem,hd,_⟩ := clique_block x a b hb.symm
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons y l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨t,ne,edge⟩ := chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih y tail chain.of_cons (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := clique_block x a t ne
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu v hv e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨z,hz,r,rfl⟩ := (qm v).mp hv
      have rs : s = r := congrArg Sigma.fst e
      subst r
      exact notmem ((tr.unique s (inside x (by simp))
        (inside z (List.mem_cons_of_mem _ hz)) e).symm ▸ hz)
    · intro u hu v hv
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact edge
    · intro v
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨z,hz,w⟩)
        · exact ⟨x,by simp,h⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
      · rintro ⟨z,hz,w⟩
        rcases List.mem_cons.mp hz with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨z,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem lift_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (l : List G) (nd : l.Nodup) (ch : l.IsChain (CanJoin a)) (mem : ∀ x, x ∈ l ↔ x ∈ K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  cases l with
  | nil =>
    obtain ⟨k,hk,_⟩ := tr.cover a 1
    exact (List.not_mem_nil ((mem k).mpr hk)).elim
  | cons x l =>
    obtain ⟨p,pd,pc,pm,ph⟩ := expand_blocks a tr x l nd ch (fun y => (mem y).mp)
    refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
    intro v
    obtain ⟨g,hg⟩ := covers v
    obtain ⟨k,hk,h⟩ := tr.cover v.1 g
    exact (pm v).mpr ⟨k,(mem k).mpr hk,v.1,h.trans hg⟩

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

/-- A transition from a tag t at the old representative into a at the new one. -/
def moves (a : S) (K : Subgroup G) : Set G :=
  {z | z ∈ K ∧ ∃ t : S, a ≠ t ∧
       z ∈ (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)}

theorem move_joins (a : S) {x y : G} (step : Step (moves a K) x y) : CanJoin a x y := by
  obtain ⟨z,⟨_,t,hne,h⟩,rfl⟩ := step
  exact ⟨t,hne,(adj_product _ _ _ _).mpr ⟨hne.symm, by rwa [mul_inv_cancel_right]⟩⟩

theorem transversal_mul (tr : Transversal S K) (s : S) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s : G), ∃ k ∈ K, h*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover s x
  exact ⟨x*k⁻¹,(pt_eq s _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

/-- All of K can be reached using the transition elements and their inverses. -/
theorem moves_generate (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (a : S) (H : Subgroup G) (hk : H ≤ K) (incl : moves a K ⊆ H) : K ≤ H := by
  let A := Subgroup.zpowers (a : G)
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  have keep : ∀ t : S, ∀ h ∈ Subgroup.zpowers (t : G), ∀ x ∈ U, h*x ∈ U := by
    rintro t h ht x ⟨r,hr,l,hl,rfl⟩
    by_cases ne : a = t
    · subst t
      exact ⟨h*r,A.mul_mem ht hr,l,hl,mul_assoc _ _ _⟩
    let T := Subgroup.zpowers (t : G)
    obtain ⟨v,hv,k,hk',eq⟩ := transversal_mul tr t r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl
      refine ⟨K.inv_mem hk', t,ne,r⁻¹,A.inv_mem hr,v,hv,?_⟩
      rw [← eq]; group
    obtain ⟨u,hu,j,hj,ej⟩ := transversal_mul tr a (h*v)
    have memj : j ∈ H := by
      apply incl
      refine ⟨hj,t,ne,u⁻¹,A.inv_mem hu,h*v,T.mul_mem ht hv,?_⟩
      rw [← ej]; exact inv_mul_cancel_left _ _
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = h * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  obtain ⟨r,hr,k,h,e⟩ := mem_of_connected hc U base keep x
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact tr.unique a (hk h) hx same ▸ h

theorem path_of_transversal [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Transversal S K) (a : S)
    (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ moves a K, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G) := by
    intro H h
    have bad : ¬moves a K ⊆ H := fun sub => h.not_ge (moves_generate hc tr a H h.le sub)
    obtain ⟨c,hc',out⟩ := Set.not_subset.mp bad
    refine ⟨c,hc',out,Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      rw [comm c hc'.1 y (h.le hy),mul_inv_cancel_right]
      exact hy
    · intro hy
      have hyk : y ∈ K := by
        have := K.mul_mem (K.mul_mem (K.inv_mem hc'.1) (h.le hy)) hc'.1
        simpa [mul_assoc] using this
      rwa [comm c hc'.1 y hyk,mul_inv_cancel_right] at hy
  obtain ⟨l,nd,ch,mem⟩ := lists_of_chain K (moves a K) (fun _ hx => hx.1) chain
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) mem


end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G}

/-- Subgroup contained in every vertex stabilizer. -/
def common (S : Set G) : Subgroup G := ⨅ s : S, Subgroup.zpowers (s : G)

theorem common_le (s : S) : common S ≤ Subgroup.zpowers (s : G) :=
  iInf_le (fun u : S => Subgroup.zpowers (u : G)) s

theorem common_central (hc : (gGraph G S).Connected) : common S ≤ Subgroup.center G := by
  intro k hk
  let C := Subgroup.centralizer ({k} : Set G)
  have incl : Subgroup.closure S ≤ C := by
    apply (Subgroup.closure_le C).mpr
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain rfl : y = k := hy
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (common_le (⟨x,hx⟩ : S) hk)
    change x ^ (i : ℤ) = y at hi
    rw [← hi]
    exact (Commute.refl x).zpow_left i
  rw [Core.generates hc] at incl
  exact Subgroup.mem_center_iff.mpr fun x =>
    (Subgroup.mem_centralizer_iff.mp (incl (show x ∈ (⊤ : Subgroup G) by trivial)) k rfl).symm

theorem common_normal (hc : (gGraph G S).Connected) : (common S).Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_center_iff.mp (common_central hc hn) g, mul_inv_cancel_right]
  exact hn

variable {f : G →* H}

theorem image_zpowers (a x : G) (hk : f.ker ≤ Subgroup.zpowers a) :
    f x ∈ Subgroup.zpowers (f a) ↔ x ∈ Subgroup.zpowers a := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hx
    have mem : x * (a^i)⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hi, mul_inv_cancel]
    simpa using (Subgroup.zpowers a).mul_mem (hk mem)
      ((Subgroup.zpowers a).zpow_mem (Subgroup.mem_zpowers a) i)
  · intro hx
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, (map_zpow f _ _).symm⟩

theorem common_image_bot (surj : Function.Surjective f) (ker : f.ker = common S) :
    common (f '' S) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨y,rfl⟩ := surj x
  apply MonoidHom.mem_ker.mp
  rw [ker]
  apply Subgroup.mem_iInf.mpr
  intro s
  apply (image_zpowers _ _ (ker.le.trans (common_le s))).mp
  exact common_le (⟨f s, Set.mem_image_of_mem f s.2⟩ : f '' S) hx

def tagMap (f : G →* H) (s : S) : f '' S := ⟨f s, Set.mem_image_of_mem f s.2⟩

noncomputable def vertexMap (f : G →* H) (v : Vertex G S) : Vertex H (f '' S) :=
  point (tagMap f v.1) (f (covers v).choose)

theorem point_image_iff (ker : f.ker ≤ common S) (s : S) (x y : G) :
    point (tagMap f s) (f x) = point (tagMap f s) (f y) ↔ point s x = point s y := by
  rw [pt_eq, pt_eq, ← map_inv, ← map_mul]
  exact image_zpowers _ _ (ker.trans (common_le s))

theorem vertexMap_point (ker : f.ker ≤ common S) (s : S) (x : G) :
    vertexMap f (point s x) = point (tagMap f s) (f x) :=
  (point_image_iff ker _ _ _).mpr (covers (point s x)).choose_spec

theorem vertex_as_point (v : Vertex G S) : ∃ s : S, ∃ x, point s x = v := ⟨v.1,covers v⟩

theorem vertexMap_bijective (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) : Function.Bijective (vertexMap (S := S) f) := by
  constructor
  · intro v w h
    obtain ⟨s,x,rfl⟩ := vertex_as_point v
    obtain ⟨t,y,rfl⟩ := vertex_as_point w
    rw [vertexMap_point ker, vertexMap_point ker] at h
    have eq : s = t := Subtype.ext (inj s.2 t.2
      (congrArg (fun z : Vertex H (f '' S) => z.1.val) h))
    subst t
    exact (point_image_iff ker _ _ _).mp h
  · intro v
    obtain ⟨⟨_,u,hu,rfl⟩,x,rfl⟩ := vertex_as_point v
    obtain ⟨y,rfl⟩ := surj x
    exact ⟨point (⟨u,hu⟩ : S) y,vertexMap_point ker _ _⟩

theorem adj_iff_points (v w : Vertex G S) :
    (gGraph G S).Adj v w ↔
      v.1 ≠ w.1 ∧ ∃ x, point v.1 x = v ∧ point w.1 x = w := by
  change (_ ∧ ∃ _, _ ∧ _) ↔ _
  simp only [Core.pt_rep_iff]

theorem vertexMap_adj (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) (v w : Vertex G S) :
    (gGraph H (f '' S)).Adj (vertexMap f v) (vertexMap f w) ↔ (gGraph G S).Adj v w := by
  rw [adj_iff_points, adj_iff_points]
  change (tagMap f v.1 ≠ tagMap f w.1 ∧ ∃ x, point (tagMap f v.1) x = vertexMap f v ∧
    point (tagMap f w.1) x = vertexMap f w) ↔ _
  have b := vertexMap_bijective ker surj inj
  constructor
  · rintro ⟨hne,x,hv,hw⟩
    obtain ⟨y,rfl⟩ := surj x
    rw [← vertexMap_point ker] at hv hw
    exact ⟨fun h => hne (congrArg (tagMap f) h),y,b.1 hv,b.1 hw⟩
  · rintro ⟨hne,x,hv,hw⟩
    refine ⟨fun h => hne (Subtype.ext (inj v.1.2 w.1.2 (congrArg Subtype.val h))),f x,?_⟩
    rw [← vertexMap_point ker, ← vertexMap_point ker, hv, hw]
    simp

noncomputable def imageIso (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) : gGraph G S ≃g gGraph H (f '' S) :=
  ⟨Equiv.ofBijective _ (vertexMap_bijective ker surj inj), fun {_ _} => vertexMap_adj ker surj inj _ _⟩

theorem vt_transport {V W : Type} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (iso : Γ ≃g Δ) (vt : IsVertexTransitive Γ) : IsVertexTransitive Δ := by
  intro x y
  obtain ⟨φ,h⟩ := vt (iso.symm x) (iso.symm y)
  exact ⟨(iso.symm.trans φ).trans iso, by simpa using congrArg iso h⟩

theorem trace_transport {V W : Type} [DecidableEq V] [DecidableEq W]
    {Γ : SimpleGraph V} {Δ : SimpleGraph W} (iso : Γ ≃g Δ)
    (ht : ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ (u v : W) (p : Δ.Walk u v), p.IsHamiltonian := by
  obtain ⟨u,v,p,hp⟩ := ht
  exact ⟨iso u, iso v,p.map iso.toHom,hp.map _ iso.toEquiv.bijective⟩





end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G}

/-- A choice of generator for each of the two order-three cyclic subgroups.
The orientation may change without changing the graph. -/
structure Pair (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s : G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t : G) = Subgroup.zpowers b
  acube : a ^ 3 = 1
  bcube : b ^ 3 = 1

variable {s t : S}
theorem Pair.flip (p : Pair s t a b) : Pair t s b a :=
  ⟨p.ne.symm,fun u => (p.all u).symm,p.right,p.left,p.bcube,p.acube⟩

theorem Pair.left_inv (p : Pair s t a b) : Pair s t a⁻¹ b :=
  ⟨p.ne,p.all,by rw [Subgroup.zpowers_inv,p.left],p.right,
    by rw [inv_pow,p.acube,inv_one],p.bcube⟩

theorem Pair.right_inv (p : Pair s t a b) : Pair s t a b⁻¹ :=
  ⟨p.ne,p.all,p.left,by rw [Subgroup.zpowers_inv,p.right],
    p.acube,by rw [inv_pow,p.bcube,inv_one]⟩

theorem cube_mul (h : a ^ 3 = 1) : a*a = a⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left (show (a*a)*a = 1 by simpa [pow_succ] using h)).symm

theorem mem_three {x : G} (h : a ^ 3 = 1) (hx : x ∈ Subgroup.zpowers a) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [zpow_eq_zpow_emod i (show a ^ (3 : ℤ) = 1 by simpa using h)]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e|e|e
  · exact Or.inl (by rw [e,zpow_zero])
  · exact Or.inr (Or.inl (by rw [e,zpow_one]))
  · exact Or.inr (Or.inr (by rw [e,zpow_ofNat,pow_two,cube_mul h]))

theorem Pair.ambient (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc, Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases p.all ⟨x,hx⟩ with e|e
  · rw [e, ← Subgroup.zpowers_le,p.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e, ← Subgroup.zpowers_le,p.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Pair.trace_comm [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (comm : a*b = b*a) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply Core.path_of_two_permuting hc vt s t p.ne p.all
  rw [p.left,p.right]
  have commute (x : G) (hx : x ∈ Subgroup.zpowers a) (y : G)
      (hy : y ∈ Subgroup.zpowers b) : x*y=y*x := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from comm).zpow_left i).zpow_right j
  ext g
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact ⟨x,hx,y,hy,commute x hx y hy⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(commute x hx y hy).symm⟩

def kernelPair (a b : G) := Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)

theorem left_step : a*b⁻¹ ∈ kernelPair a b :=
  (show Subgroup.zpowers (a*b⁻¹) ≤ kernelPair a b from le_sup_left) (Subgroup.mem_zpowers _)
theorem right_step : a⁻¹*b ∈ kernelPair a b :=
  (show Subgroup.zpowers (a⁻¹*b) ≤ kernelPair a b from le_sup_right) (Subgroup.mem_zpowers _)

theorem Pair.left_conj (p : Pair s t a b) :
    a * (a*b⁻¹) * a⁻¹ = (a⁻¹*b) * (a*b⁻¹)⁻¹ := by
  rw [← mul_assoc, cube_mul p.acube, mul_inv_rev, inv_inv,
    ← mul_assoc (a⁻¹*b), mul_assoc a⁻¹ b, cube_mul p.bcube]

theorem Pair.right_conj (_p : Pair s t a b) :
    a * (a⁻¹*b) * a⁻¹ = (a*b⁻¹)⁻¹ := by group

theorem Pair.kernel_normal (p : Pair s t a b) (hc : (gGraph G S).Connected) :
    (kernelPair a b).Normal := by
  let K := kernelPair a b
  have ha : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map (MulAut.conj a).toMonoidHom
      (Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)) = K
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    change Subgroup.zpowers (a*(a*b⁻¹)*a⁻¹) ⊔ Subgroup.zpowers (a*(a⁻¹*b)*a⁻¹) = K
    rw [p.left_conj,p.right_conj,Subgroup.zpowers_inv]
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (K.mul_mem right_step (K.inv_mem left_step)))
        le_sup_left
    · refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
      let L := Subgroup.zpowers (a⁻¹*b * (a*b⁻¹)⁻¹) ⊔ Subgroup.zpowers (a*b⁻¹)
      have lh : a⁻¹*b * (a*b⁻¹)⁻¹ ∈ L := (show _ ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
      have rh : a*b⁻¹ ∈ L := (show _ ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
      simpa only [inv_mul_cancel_right] using L.mul_mem lh rh
  have hb : b ∈ Subgroup.normalizer (K : Set G) := by
    simpa using (Subgroup.normalizer (K : Set G)).mul_mem ha
      (Subgroup.le_normalizer (show a⁻¹*b ∈ K from right_step))
  exact Subgroup.normalizer_eq_top_iff.mp (p.ambient hc _ ha hb)

theorem Pair.transversal (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (outside : a ∉ kernelPair a b) :
    Core.Transversal S (kernelPair a b) := by
  let K := kernelPair a b
  have normal : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have eq : q a = q b := by
    have h : q (a*b⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have outb : b ∉ K := by
    intro hb
    exact outside (by simpa using K.mul_mem left_step hb)
  constructor
  · intro r x
    let L := Subgroup.comap q (Subgroup.zpowers (q r))
    have same : Subgroup.zpowers (q r) = Subgroup.zpowers (q a) := by
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
      rcases p.all r with e|e
      · rw [e,p.left]
      · rw [e,p.right,MonoidHom.map_zpowers,MonoidHom.map_zpowers,eq]
    have top : L = ⊤ := by
      apply p.ambient hc
      · exact Subgroup.mem_comap.mpr (by rw [same]; exact Subgroup.mem_zpowers _)
      · exact Subgroup.mem_comap.mpr (by rw [same,eq]; exact Subgroup.mem_zpowers _)
    have hx : q x ∈ Subgroup.zpowers (q r) := Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro r x y hx hy e
    have h := (pt_eq _ _ _).mp e
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases p.all r with he|he
    · rw [he,p.left] at h
      rcases mem_three p.acube h with h'|h'|h'
      · exact h'
      · exact (outside (show a ∈ K by rwa [← h'])).elim
      · exact (outside (K.inv_mem_iff.mp (h' ▸ hK))).elim
    · rw [he,p.right] at h
      rcases mem_three p.bcube h with h'|h'|h'
      · exact h'
      · exact (outb (h' ▸ hK)).elim
      · exact (outb (K.inv_mem_iff.mp (h' ▸ hK))).elim

theorem Pair.trace_normal [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (norm : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let X := Subgroup.zpowers (a*b⁻¹)
  let Y := Subgroup.zpowers (a⁻¹*b)
  let K := kernelPair a b
  by_cases inside : a ∈ K
  · have kl : K ≤ Subgroup.normalizer (X : Set G) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr norm)
    have yx : a⁻¹*b ∈ X := (Subgroup.mem_normalizer_iff.mp (kl inside) _).mpr
      (by rw [p.right_conj]; exact X.inv_mem (Subgroup.mem_zpowers _))
    have ax : a ∈ X := (show K ≤ X from sup_le le_rfl (Subgroup.zpowers_le.mpr yx)) inside
    have bx : b ∈ X := by simpa using X.mul_mem ax yx
    exact p.trace_comm hc vt (setLike_mul_comm ax bx)
  · have nt : Nontrivial S := ⟨s,t,p.ne⟩
    let C := Core.moves s K
    have x : a*b⁻¹ ∈ C := by
      refine ⟨left_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    have y : a⁻¹*b ∈ C := by
      refine ⟨right_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
    have base : Core.Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
    have first : Core.Lists C X := by
      simpa only [bot_sup_eq] using Core.extend_lists base x (by rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_bot])
    obtain ⟨l,nd,ch,mem⟩ := Core.extend_lists first y norm
    exact Core.lift_blocks s (p.transversal hc inside) l nd
      (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem

theorem Pair.trace_short [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (rel : a⁻¹*b * (a*b⁻¹) = (a*b⁻¹) * (a⁻¹*b) ∨
      a⁻¹*b * (a*b⁻¹) = (a*b⁻¹)⁻¹ * (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply p.trace_normal hc vt
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((a⁻¹*b) * (a*b⁻¹) * (a⁻¹*b)⁻¹) = _
  rcases rel with h|h
  · rw [h,mul_inv_cancel_right]
  · rw [h,mul_inv_cancel_right,Subgroup.zpowers_inv]


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G} {s t : S}

def HasPath (S : Set G) : Prop :=
  ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian

private theorem rotate_eq {x y : G} (h : x*y=1) : y*x=1 := by
  rw [← inv_eq_of_mul_eq_one_right h, inv_mul_cancel]

theorem Pair.hex_normal (p : Pair s t a b)
    (h : a*b*a*b*a*b=1) :
    (a⁻¹*b)*(a*b⁻¹) = (a*b⁻¹)*(a⁻¹*b) := by
  have ba : (b*a) ^ 3 = 1 := by
    calc
      _ = b * (a*b*a*b*a*b) * b⁻¹ := by rw [pow_succ,pow_two];group
      _ = 1 := by rw [h]; simp
  have inv : ((b*a)⁻¹)^3 = 1 := by rw [inv_pow,ba,inv_one]
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := b)
  calc
    _ = b*a := by group
    _ = ((b*a)⁻¹)*((b*a)⁻¹) := by rw [cube_mul inv,inv_inv]
    _ = _ := by
      rw [mul_inv_rev]
      conv_lhs =>
        lhs
        lhs
        rw [← cube_mul p.acube]
      conv_lhs =>
        rhs
        rhs
        rw [← cube_mul p.bcube]
      group

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_hex (p : Pair s t a b) (h : a*b*a*b*a*b = 1) : HasPath S :=
  p.trace_short hc vt (Or.inl (p.hex_normal h))

theorem Pair.trace_4 (p : Pair s t a b) (h : a*b*a*b=1) : HasPath S := by
  have hx : b*a*b = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  apply p.right_inv.trace_hex hc vt
  calc
    _ = a*b*(b*a*b)*(b*a*b)*b := by
      rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = a*b*a*b := by rw [hx,mul_assoc (a*b),cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]
    _ = 1 := h

theorem Pair.trace_4a (p : Pair s t a b) (h : a*b*a*b⁻¹=1) : HasPath S := by
  have e : b*a*b⁻¹ = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  have e' : b*a⁻¹*b⁻¹ = a := by
    calc
      _ = (b*a*b⁻¹)⁻¹ := by group
      _ = a := by rw [e,inv_inv]
  have e'' : a = a⁻¹ := by
    calc
      _ = b^3*a*(b^3)⁻¹ := by rw [p.bcube];simp
      _ = b*(b*(b*a*b⁻¹)*b⁻¹)*b⁻¹ := by rw [pow_succ,pow_two];group
      _ = a⁻¹ := by rw [e,e',e]
  apply p.trace_comm hc vt
  calc
    _ = (b*a*b⁻¹)*b := by rw [e,← e'']
    _ = _ := by group

theorem Pair.trace_4b (p : Pair s t a b) (h : a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  apply p.trace_comm hc vt
  apply mul_inv_eq_one.mp
  rw [mul_inv_rev, ← mul_assoc, h]

theorem Pair.trace_mixed (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^3 = b⁻¹ := by
    calc
      _ = (a*b*a*b*a*b⁻¹)*(b*b) := by rw [pow_succ,pow_two];group
      _ = _ := by rw [h,cube_mul p.bcube,one_mul]
  have c : Commute (a*b) b := by
    have d := (Commute.refl (a*b)).pow_right 3
    rw [rel] at d
    simpa only [inv_inv] using d.inv_right
  apply p.trace_comm hc vt
  exact mul_right_cancel (b := b) (by rw [c.eq, ← mul_assoc])

theorem Pair.trace_conj (p : Pair s t a b) (h : a*b*a*b*a⁻¹*b⁻¹ = 1) : HasPath S := by
  have rel : (a*b)^2 = b*a := by
    apply mul_inv_eq_one.mp
    rw [mul_inv_rev]; simpa only [pow_two,mul_assoc] using h
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv, show a⁻¹*b⁻¹=(b*a)⁻¹ by group, ← rel]
  exact ((Commute.refl (a*b)).pow_left 2).inv_left

theorem Pair.trace_braid (p : Pair s t a b) (h : a*b*a = b*a*b) : HasPath S := by
  apply p.trace_short hc vt
  right
  calc
    _ = a⁻¹*(b*a*b)*b := by rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = b*a*b := by rw [← h];group;exact h.symm
    _ = _ := by
      rw [mul_inv_rev, inv_inv, ← mul_assoc (b*a⁻¹),mul_assoc b a⁻¹,
        cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]

theorem Pair.trace_opposite (p : Pair s t a b) (h : a*b*a⁻¹*b*a*b⁻¹=1) : HasPath S := by
  apply p.right_inv.trace_braid hc vt
  apply mul_inv_eq_one.mp
  calc
    _ = (a*b⁻¹) * (a*b*a⁻¹*b*a*b⁻¹) * (a*b⁻¹)⁻¹ := by group
    _ = _ := by rw [h];simp

end
section
variable [Finite G] (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include conn vt

theorem Pair.trace_word4 (p : Pair s t a b) (c d : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (rel : a*b*c*d = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rw [hc,hd] at rel
  · apply p.trace_4 conn vt
    exact rel
  · apply p.trace_4a conn vt
    exact rel
  · apply p.flip.trace_4a conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_4b conn vt
    exact rel

theorem Pair.trace_word6 (p : Pair s t a b) (c d e f : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (rel : a*b*c*d*e*f = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rw [hc,hd,he,hf] at rel
  · apply p.trace_hex conn vt
    exact rel
  · apply p.trace_mixed conn vt
    exact rel
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    exact rel
  · apply p.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_opposite conn vt
    exact rel
  · apply p.flip.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.left_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)



end
end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S}

def Turn (u : S) (x : G) : Prop := x ≠ 1 ∧ x ∈ Subgroup.zpowers (u : G)

theorem turn_choice {u : S} {x : G} (cube : ∀ r : S, (r : G)^3 = 1)
    (hx : Turn u x) : x = (u : G) ∨ x = (u : G)⁻¹ :=
  (mem_three (cube u) hx.2).resolve_left hx.1

theorem turn_related {u : S} {x y : G} (cube : ∀ r : S, (r : G)^3 = 1)
    (hx : Turn u x) (hy : Turn u y) : x = y ∨ x = y⁻¹ := by
  rcases turn_choice cube hx with a|a <;> rcases turn_choice cube hy with b|b <;> simp [a,b]

theorem turn_pair {u v : S} {x y : G} (all : ∀ r : S, r = s ∨ r = t)
    (cube : ∀ r : S, (r : G)^3 = 1) (hne : u ≠ v)
    (hx : Turn u x) (hy : Turn v y) : Pair u v x y := by
  have p : Pair u v (u : G) (v : G) := by
    refine ⟨hne,?_,rfl,rfl,cube u,cube v⟩
    intro w
    rcases all u with a|a <;> rcases all v with b|b <;>
      rcases all w with c|c <;> exact (by grind)
  rcases turn_choice cube hx with a|a <;> rcases turn_choice cube hy with b|b <;> rw [a,b]
  · exact p
  · exact p.right_inv
  · exact p.left_inv
  · exact p.left_inv.right_inv

theorem repeat_tag (all : ∀ r : S, r = s ∨ r = t)
    {u v w : Vertex G S} (e : (gGraph G S).Adj u v) (f : (gGraph G S).Adj v w) : u.1 = w.1 := by
  have h := e.1
  have k := f.1
  rcases all u.1 with a|a <;> rcases all v.1 with b|b <;>
    rcases all w.1 with c|c <;> exact (by grind)

theorem turn_of_adj (all : ∀ r : S, r = s ∨ r = t)
    {u v w : Vertex G S} {x y : G} (e : (gGraph G S).Adj u v) (f : (gGraph G S).Adj v w)
    (ne : u ≠ w)
    (hx : point u.1 x = u ∧ point v.1 x = v) (hy : point v.1 y = v ∧ point w.1 y = w) :
    Turn v.1 (x*y⁻¹) := by
  refine ⟨fun h => ne ?_, (pt_eq v.1 y x).mp (hy.1.trans hx.2.symm)⟩
  exact hx.1.symm.trans (by rw [mul_inv_eq_one.mp h,repeat_tag all e f]; exact hy.2)

private theorem edge_label {v w : Vertex G S} (e : (gGraph G S).Adj v w) :
    ∃ x : G, point v.1 x = v ∧ point w.1 x = w := ((adj_iff_points _ _).mp e).2

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (all : ∀ r : S, r = s ∨ r = t) (cube : ∀ r : S, (r : G)^3 = 1)
include hc vt all cube

theorem trace_square {v0 v1 v2 v3 : Vertex G S}
    (e0 : (gGraph G S).Adj v0 v1) (e1 : (gGraph G S).Adj v1 v2)
    (e2 : (gGraph G S).Adj v2 v3) (e3 : (gGraph G S).Adj v3 v0)
    (n0 : v0 ≠ v2) (n1 : v1 ≠ v3) : HasPath S := by
  obtain ⟨x0,h0⟩ := edge_label e0
  obtain ⟨x1,h1⟩ := edge_label e1
  obtain ⟨x2,h2⟩ := edge_label e2
  obtain ⟨x3,h3⟩ := edge_label e3
  have a := turn_of_adj all e0 e1 n0 h0 h1
  have b := turn_of_adj all e1 e2 n1 h1 h2
  have c := turn_of_adj all e2 e3 n0.symm h2 h3
  have d := turn_of_adj all e3 e0 n1.symm h3 h0
  rw [← repeat_tag all e1 e2] at c
  rw [← repeat_tag all e2 e3] at d
  exact (turn_pair all cube e1.1 a b).trace_word4 hc vt _ _
    (turn_related cube c a) (turn_related cube d b) (by group)

theorem trace_hexagon {v0 v1 v2 v3 v4 v5 : Vertex G S}
    (e0 : (gGraph G S).Adj v0 v1) (e1 : (gGraph G S).Adj v1 v2)
    (e2 : (gGraph G S).Adj v2 v3) (e3 : (gGraph G S).Adj v3 v4)
    (e4 : (gGraph G S).Adj v4 v5) (e5 : (gGraph G S).Adj v5 v0)
    (n0 : v0 ≠ v2) (n1 : v1 ≠ v3) (n2 : v2 ≠ v4)
    (n3 : v3 ≠ v5) (n4 : v4 ≠ v0) (n5 : v5 ≠ v1) : HasPath S := by
  obtain ⟨x0,h0⟩ := edge_label e0
  obtain ⟨x1,h1⟩ := edge_label e1
  obtain ⟨x2,h2⟩ := edge_label e2
  obtain ⟨x3,h3⟩ := edge_label e3
  obtain ⟨x4,h4⟩ := edge_label e4
  obtain ⟨x5,h5⟩ := edge_label e5
  have a := turn_of_adj all e0 e1 n0 h0 h1
  have b := turn_of_adj all e1 e2 n1 h1 h2
  have c := turn_of_adj all e2 e3 n2 h2 h3
  have d := turn_of_adj all e3 e4 n3 h3 h4
  have e := turn_of_adj all e4 e5 n4 h4 h5
  have f := turn_of_adj all e5 e0 n5 h5 h0
  rw [← repeat_tag all e1 e2] at c
  rw [← repeat_tag all e2 e3] at d
  rw [repeat_tag all e5 e0] at e
  rw [repeat_tag all e0 e1] at f
  exact (turn_pair all cube e1.1 a b).trace_word6 hc vt _ _ _ _
    (turn_related cube c a) (turn_related cube d b) (turn_related cube e a)
    (turn_related cube f b) (by group)

theorem trace_short_cycle (ne : s ≠ t) {u : Vertex G S}
    (p : (gGraph G S).Walk u u) (cy : p.IsCycle) (bound : p.length ≤ 7) : HasPath S := by
  have lower := cy.three_le_length
  obtain ⟨k,hk⟩ := SimpleGraph.two_colorable_iff_forall_loop_even.mp
    (two_tags s t ne all).isBipartite u p
  have adj (i : ℕ) (hi : i < p.length) := p.adj_getVert_succ hi
  have last (i : ℕ) (hi : i+1 = p.length) :
      (gGraph G S).Adj (p.getVert i) (p.getVert 0) := by
    simpa only [hi,p.getVert_zero,p.getVert_length] using adj i (by omega)
  have different (i j : ℕ) (hi : i < p.length) (hj : j < p.length) (neq : i ≠ j) :
      p.getVert i ≠ p.getVert j :=
    fun h => neq (cy.getVert_injOn' (by simp; omega) (by simp; omega) h)
  rcases (show p.length = 4 ∨ p.length = 6 by omega) with len|len
  · exact trace_square hc vt all cube (adj 0 (by omega)) (adj 1 (by omega)) (adj 2 (by omega))
      (last 3 (by omega)) (different 0 2 (by omega) (by omega) (by decide))
      (different 1 3 (by omega) (by omega) (by decide))
  · exact trace_hexagon hc vt all cube (adj 0 (by omega)) (adj 1 (by omega)) (adj 2 (by omega))
      (adj 3 (by omega)) (adj 4 (by omega)) (last 5 (by omega))
      (different 0 2 (by omega) (by omega) (by decide))
      (different 1 3 (by omega) (by omega) (by decide))
      (different 2 4 (by omega) (by omega) (by decide))
      (different 3 5 (by omega) (by omega) (by decide))
      (different 4 0 (by omega) (by omega) (by decide))
      (different 5 1 (by omega) (by omega) (by decide))

theorem path_of_short_girth (ne : s ≠ t) (small : (gGraph G S).egirth < 8) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have hna : ¬ (gGraph G S).IsAcyclic := by
    intro ha
    rw [ha.egirth_eq_top] at small
    exact (not_lt_of_ge le_top) small
  obtain ⟨u,p,cy,len⟩ := SimpleGraph.exists_egirth_eq_length.mpr hna
  rw [len] at small
  have hn : p.length < 8 := by exact_mod_cast small
  exact trace_short_cycle hc vt all cube ne p cy (by omega)

end

end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1.H2 := by
  intro G grp fin S hc vt s t ne all easy
  rcases easy with nil|⟨p,n,hp,power|⟨double,cop⟩⟩|rest
  · exact path_of_two_nilpotent hc vt s t ne all
  · exact path_of_two_power_classes hc vt s t ne all hp power
  · exact path_of_two_double_classes hc vt s t ne all hp double cop
  rcases rest with ⟨K,comm,hk⟩|⟨three,short|⟨a,b,ha,hb,ca,cb,norm⟩⟩
  · have : Nontrivial S := ⟨s,t,ne⟩
    refine Core.path_of_transversal (K := K) hc ?_ s comm
    constructor
    · intro u x
      obtain ⟨k,hk',_⟩ := hk u x
      exact ⟨k,k.2,(pt_eq _ _ _).mpr hk'⟩
    · intro u x y hx hy e
      have eq := (hk u y).unique (y₁ := (⟨x,hx⟩ : K)) (y₂ := (⟨y,hy⟩ : K))
        ((pt_eq _ _ _).mp e) ((pt_eq u y y).mp rfl)
      exact congrArg Subtype.val eq
  · have cube (r : S) : (r : G)^3 = 1 := by
      rw [← three,General.equal_orders vt s r,pow_orderOf_eq_one]
    exact path_of_short_girth hc vt all cube ne short
  · have pair : Pair s t a b := ⟨ne,all,ha,hb,ca,cb⟩
    exact pair.trace_normal hc vt norm
end
