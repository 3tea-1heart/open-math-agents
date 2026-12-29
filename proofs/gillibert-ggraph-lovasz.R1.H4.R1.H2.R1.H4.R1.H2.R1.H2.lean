import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- Cyclic layers and p-group reductions inspired by Maghsoudi, Marušič, Miraftab,
https://arxiv.org/abs/2611.13415v1. -/
/- Directed Cayley circuits after D. Witte, JCTB 40 (1986), 107–112,
and D. Witte Morris https://arxiv.org/abs/1103.5293v3. -/
open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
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
/-! # A common semiregular subgroup for at most p layers

The two-layer construction extends to p layers because p proper subgroups
cannot cover a group of exponent p. This uses the central sections and
the semiregular lifting method of `Two.Common`.
-/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G : Type} [Group G] [MulAction G V] {P W N D : Subgroup G} {p : ℕ}

def Few (P : Subgroup G) (V : Type) [MulAction G V] (p : ℕ) :=
  ∃ x : Fin p → V, ∀ z, ∃ i, z ∈ orbit P (x i)

theorem one_hit (hp : p.Prime) {U : Subgroup G} {x y : G} (out : x ∉ U)
    (pow : x ^ p ∈ U) (i j : Fin p) (a : y * x ^ (i : ℕ) ∈ U)
    (b : y * x ^ (j : ℕ) ∈ U) : i = j := by
  by_contra ne
  wlog lt : i < j generalizing i j
  · exact this j i b a (Ne.symm ne) (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm ne))
  let d := j.val - i.val
  have pos : 0 < d := Nat.sub_pos_of_lt lt
  have small : d < p := (Nat.sub_le _ _).trans_lt j.isLt
  have mem : x ^ d ∈ U := by
    have e : y * x ^ j.val = (y * x ^ i.val) * x ^ d := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le (show i.val ≤ j.val from lt.le)]
    rw [e] at b
    exact (U.mul_mem_cancel_left a).mp b
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)
  have e : (1:ℤ) = p * p.gcdA d + d * p.gcdB d := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  apply out
  have t := U.mul_mem (U.zpow_mem pow (p.gcdA d)) (U.zpow_mem mem (p.gcdB d))
  rwa [← zpow_natCast x p,← zpow_natCast x d,← zpow_mul,← zpow_mul,← zpow_add,← e,zpow_one] at t

theorem outside (hp : p.Prime) (pow : ∀ w ∈ W, w^p ∈ D)
    {I : Type} (U : I → Subgroup G) (bad : ∀ i, ¬ W ≤ U i) (sub : ∀ i, D ≤ U i)
    (S : Finset I) (small : S.card ≤ p) : ∃ w ∈ W, ∀ i ∈ S, w ∉ U i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,W.one_mem,by simp⟩
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at small
    obtain ⟨x,hx,out⟩ := ih (by omega)
    obtain ⟨y,hy,yo⟩ := Set.not_subset.mp (bad i)
    by_cases xi : x ∈ U i
    · by_contra! h
      have each (k : Fin p) : ∃ j : ↥S, y*x^k.val ∈ U j.val := by
        obtain ⟨j,hj,hk⟩ := h _ (W.mul_mem hy (W.pow_mem hx k.val))
        rcases Finset.mem_insert.mp hj with rfl|hs
        · exact (yo (((U _).mul_mem_cancel_right ((U _).pow_mem xi _)).mp hk)).elim
        exact ⟨⟨j,hs⟩,hk⟩
      choose f hf using each
      obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
        (by rw [Fintype.card_fin,Fintype.card_coe];omega)
      have v := hf a
      rw [eq] at v
      exact ne (one_hit hp (out _ (f b).property) (sub _ (pow x hx)) a b v (hf b))
    refine ⟨x,hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact xi
    exact out j hs

theorem common [Finite G] [Finite V] [W.Normal] (hp : p.Prime)
    (uniform : ∀ x y : V, (orbit W x).ncard = (orbit W y).ncard) (few : Few P V p) (wp : W ≤ P)
    (dw : D ≤ W) (sd : Semiregular D V) (comm : ⁅W,P⁆ ≤ D) (pow : ∀ w ∈ W, w^p ∈ D) :
    ∃ N : Subgroup G, N ≤ W ∧ Semiregular N V ∧ ∀ x : V, orbit N x = orbit W x := by
  let Good := fun A : Subgroup G => A ≤ W ∧ Semiregular A V
  have base : Good D := ⟨dw,sd⟩
  obtain ⟨N,dn,⟨nw,sn⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have cn := comm.trans dn
  have norm : W ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.le_normalizer_iff_commutator_le_left.mpr ((Subgroup.commutator_mono nw wp).trans cn)
  obtain ⟨x,cover⟩ := few
  have one : ∃ v : V, W ≤ fiber N W v := by
    by_contra! h
    obtain ⟨w,hw,hx⟩ := outside hp pow (fun i => fiber N W (x i))
      (fun i => h _) (fun _ => dn.trans le_sup_left) Finset.univ (by simp)
    have out (z : V) : w ∉ fiber N W z := by
      obtain ⟨i,g,rfl⟩ := cover z
      exact fun hz => hx i (Finset.mem_univ _) (fiber_smul cn _ g hz)
    have j : Good (N ⊔ Subgroup.zpowers w) :=
      ⟨sup_le nw (Subgroup.zpowers_le.mpr hw),enlarge_semi hp sn nw norm hw out (dn (pow w hw))⟩
    have le := max j le_sup_left
    exact hx ⟨0,hp.pos⟩ (Finset.mem_univ _)
      ((show N ≤ fiber N W _ from le_sup_left) (Subgroup.zpowers_le.mp (le_sup_right.trans le)))
  obtain ⟨v,hv⟩ := one
  refine ⟨N,nw,sn,fun z => Set.eq_of_subset_of_ncard_le (orbit_sub nw z) ?_⟩
  rw [sn.card z v,uniform z v,orbit_of_fiber nw norm hv]


end
end Gillibert.General.ManyPower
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
/-! # At most p cyclic layers moved by a normal p-group

Only the p-group needs to preserve the arcs. The action of the larger
transitive group keeps the orbit sizes uniform during the induction.
-/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W N : Subgroup G} {R : V → V → Prop} {q : V → Y} {p n : ℕ}

theorem smaller_orbit (wp : W ≤ P) (x : V) : orbit (W.subgroupOf P) x = orbit W x := by
  rw [← mapped_orbit (W.subgroupOf P) x,Subgroup.map_subgroupOf_eq_of_le wp]

theorem smaller_projection (wp : W ≤ P) (proj : Projection W q) :
    Projection (W.subgroupOf P) q := by
  refine ⟨proj.onto,fun g => proj.act g.val,fun x y => ?_⟩
  rw [smaller_orbit wp,proj.fibers]

theorem smaller_fixed (wp : W ≤ P) (gen : FixGenerated W V) :
    FixGenerated (W.subgroupOf P) V := by
  intro L h
  have sub : W ≤ L.map P.subtype := by
    refine gen _ ?_
    intro g hg x fix
    exact Subgroup.mem_map.mpr ⟨⟨g,wp hg⟩,h _ hg x fix,rfl⟩
  intro g hg
  obtain ⟨w,hw,e⟩ := Subgroup.mem_map.mp (sub hg)
  exact (show w = g from Subtype.ext e) ▸ hw

theorem smaller_lift [Finite V] [Finite G] [Fact p.Prime] (gp : IsPGroup p P)
    (wp : W ≤ P) (proj : Projection W q) (stable : Stable P R)
    (gen : FixGenerated W V) (nw : N ≤ W) (semi : Semiregular N V)
    (same : ∀ x : V, orbit N x = orbit W x) (tour : Tour (imageRel q R)) : Tour R := by
  have sub : N.subgroupOf P ≤ W.subgroupOf P := fun _ h => nw h
  have sn : Semiregular (N.subgroupOf P) V := fun g x e => semi ⟨g.val.val,g.property⟩ x e
  have eq (x : V) : orbit (N.subgroupOf P) x = orbit (W.subgroupOf P) x := by
    rw [smaller_orbit (nw.trans wp),smaller_orbit wp,same]
  exact (smaller_projection wp proj).lift_tour stable (gp.to_subgroup _)
    (smaller_fixed wp gen) sub sn eq tour

theorem project_layers (wp : W ≤ P) (proj : Projection W q) (h : Layers P R) :
    Layers P (imageRel q R) := by
  have pr := smaller_projection wp proj
  refine ⟨proj.image_base h.toBase,pr.image_stable h.stable,?_⟩
  intro x y z xy xz
  obtain ⟨a,rfl⟩ := proj.onto x
  obtain ⟨b,e,rfl⟩ := pr.preimage_out h.stable xy
  obtain ⟨c,f,rfl⟩ := pr.preimage_out h.stable xz
  obtain ⟨g,rfl⟩ := h.follows e f
  exact ⟨g,(proj.act g _).symm⟩

theorem project_few (proj : Projection W q) (few : Few P V p) : Few P Y p := by
  obtain ⟨x,hx⟩ := few
  refine ⟨q ∘ x,?_⟩
  intro y
  obtain ⟨v,rfl⟩ := proj.onto y
  obtain ⟨i,g,rfl⟩ := hx v
  exact ⟨i,g,(proj.act g _).symm⟩

theorem layers {V : Type} [Finite V] [MulAction G V] {R : V → V → Prop}
    [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (tr : Transitive G V) (few : Few P V p) (h : Layers P R) : Tour R := by
  by_cases free : Semiregular P V
  · exact cyclic_layers gp h free
  obtain ⟨W,D,norm,wp,bad,gen,dw,sd,comm,pow⟩ := exists_section gp free
  obtain ⟨N,nw,semi,same⟩ := common (Fact.out : p.Prime) (normal_card tr) few wp dw sd comm pow
  obtain ⟨Y,act,q,proj⟩ := exists_projection V W
  have : Finite Y := Finite.of_surjective q proj.onto
  have tour := layers (V := Y) (R := imageRel q R) gp (proj.transitive tr)
    (project_few proj few) (project_layers wp proj h)
  exact smaller_lift gp wp proj h.stable gen nw semi same tour
termination_by Nat.card V
decreasing_by exact proj.card_lt bad

theorem power_orbits [Finite V] [Finite G] [W.Normal] [Fact p.Prime]
    (tr : Transitive G V) (few : Few W V p) (h : Layers W R)
    (card : ∀ x : V, (orbit W x).ncard = p^n) : Tour R := by
  let Q : Sylow p W := Classical.choice inferInstance
  let H := (Q : Subgroup W).map W.subtype
  let M := Subgroup.normalizer (H : Set G)
  let A := H.subgroupOf M
  have hm : H ≤ M := Subgroup.le_normalizer
  have : A.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (show M ≤ M from le_rfl)
  have gp : IsPGroup p A := (Q.isPGroup'.map W.subtype).comap_subtype
  have same (x : V) : orbit H x = orbit W x :=
    (mapped_orbit (Q : Subgroup W) x).trans (sylow_orbit Q x (card x))
  have an (x : V) : orbit A x = orbit W x := (smaller_orbit hm x).trans (same x)
  have few' : Few A V p := by
    obtain ⟨x,hx⟩ := few
    exact ⟨x,fun z => by simpa only [an] using hx z⟩
  have incl : H ≤ W := by
    intro g hg
    obtain ⟨u,_,rfl⟩ := Subgroup.mem_map.mp hg
    exact u.property
  have hn : Layers A R := by
    refine ⟨h.toBase,fun g => h.stable ⟨g.val.val,incl g.property⟩,?_⟩
    intro x y z e d
    apply mem_orbit_iff.mp
    rw [an]
    exact mem_orbit_iff.mpr (h.follows e d)
  exact layers gp (transitive_normalizer tr same Q.normalizer_sup_eq_top) few' hn


end
end Gillibert.General.ManyPower
end

section
/-! # The next characteristic central section of exponent p -/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {p : ℕ}

def first (G : Type) [Group G] (p : ℕ) : Subgroup G where
  carrier := {g | g ∈ Subgroup.center G ∧ g ^ p = 1}
  one_mem' := ⟨(Subgroup.center G).one_mem,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    refine ⟨(Subgroup.center G).mul_mem hx hy,?_⟩
    have comm : Commute x y := (Subgroup.mem_center_iff.mp hy x)
    rw [comm.mul_pow,px,py,mul_one]
  inv_mem' := by
    rintro x ⟨hx,px⟩
    exact ⟨(Subgroup.center G).inv_mem hx,by rw [inv_pow,px,inv_one]⟩

instance : (first G p).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro f x hx
  obtain ⟨g,⟨hg,hp⟩,rfl⟩ := Subgroup.mem_map.mp hx
  have hc : (Subgroup.center G).Characteristic := inferInstance
  refine ⟨Subgroup.characteristic_iff_map_le.mp hc f (Subgroup.mem_map_of_mem _ hg),?_⟩
  rw [← map_pow,hp,map_one]

theorem exists_basic [Finite G] [Nontrivial G] [Fact p.Prime] (gp : IsPGroup p G) :
    ∃ x ∈ first G p, x ≠ 1 := by
  have : Nontrivial (Subgroup.center G) := gp.center_nontrivial
  obtain ⟨z,ne⟩ := exists_ne (1 : Subgroup.center G)
  have out : (z : G) ≠ 1 := fun e => ne (Subtype.ext e)
  obtain ⟨m,h⟩ := gp z.val
  suffices ∀ (k : ℕ) (g : G), g ∈ Subgroup.center G → g ≠ 1 → g^(p^k) = 1 →
      ∃ x ∈ first G p, x ≠ 1 from this m z z.property out h
  intro k
  induction k with
  | zero => intro g hg ne e; exact (ne (by simpa using e)).elim
  | succ k ih =>
    intro g hg ne e
    by_cases pow : g ^ p = 1
    · exact ⟨g,⟨hg,pow⟩,ne⟩
    rw [pow_succ',pow_mul] at e
    exact ih _ ((Subgroup.center G).pow_mem hg _) pow e

theorem next_section [Finite G] [Fact p.Prime] (gp : IsPGroup p G)
    {D : Subgroup G} [D.Characteristic] (small : D ≠ ⊤) :
    ∃ C : Subgroup G, C.Characteristic ∧ D < C ∧ ⁅C, (⊤ : Subgroup G)⁆ ≤ D ∧
      ∀ c ∈ C, c^p ∈ D := by
  have : Nontrivial (G ⧸ D) := QuotientGroup.nontrivial_iff.mpr small
  let q := QuotientGroup.mk' D
  let C := (first (G ⧸ D) p).comap q
  have ch : C.Characteristic := Subgroup.Characteristic.comap_quotient_mk inferInstance
  refine ⟨C,ch,lt_iff_le_not_ge.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    apply Subgroup.mem_comap.mpr
    change (x : G ⧸ D) ∈ first _ _
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact Subgroup.one_mem _
  · intro le
    obtain ⟨x,hx,ne⟩ := exists_basic (gp.to_quotient D)
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact ne ((QuotientGroup.eq_one_iff g).mpr (le hx))
  · apply Subgroup.commutator_le.mpr
    intro x hx y _
    have mem : x ∈ D.upperCentralSeriesStep := by
      rw [Subgroup.upperCentralSeriesStep_eq_comap_center]
      exact (Subgroup.mem_comap.mp hx).1
    exact (Subgroup.mem_upperCentralSeriesStep D x).mp mem y
  · intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact (Subgroup.mem_comap.mp hx).2


end
end Gillibert.General.ManyPower
end

section
/-! # Equal orbit sizes along a characteristic series -/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {W C : Subgroup G} {q : V → Y}

def Uniform (W : Subgroup G) (V : Type) [MulAction G V] :=
  ∀ x y : V, (orbit W x).ncard = (orbit W y).ncard

def Aligned (D : Subgroup G) (V : Type) [MulAction G V] :=
  ∀ U : Subgroup G, U.Characteristic → D ≤ U → Uniform U V

theorem product (J : Subgroup G) (x : V) :
    (orbit J x).ncard * Nat.card ↥(J ⊓ stabilizer G x : Subgroup G) = Nat.card J := by
  let f : stabilizer J x ≃ ↥(J ⊓ stabilizer G x : Subgroup G) :=
    { toFun := fun g => ⟨g.val.val,g.val.property,g.property⟩
      invFun := fun g => ⟨⟨g.val,g.property.1⟩,g.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr f,← Nat.card_coe_set_eq,← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup J x)

variable [Finite G] [Finite V]

omit [Finite V] in
theorem uniform_of_stabilizers
    (same : ∀ x y : V, Nat.card ↥(W ⊓ stabilizer G x : Subgroup G) =
      Nat.card ↥(W ⊓ stabilizer G y : Subgroup G)) : Uniform W V := by
  intro x y
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(W ⊓ stabilizer G x : Subgroup G)))
  rw [product,same x y,product]

omit [Finite G] in
theorem Uniform.stabilizers (reg : Uniform W V) (x y : V) :
    Nat.card ↥(W ⊓ stabilizer G x : Subgroup G) =
      Nat.card ↥(W ⊓ stabilizer G y : Subgroup G) := by
  have pos : 0 < (orbit W x).ncard := by
    rw [← Nat.card_coe_set_eq]
    have : Nonempty (orbit W x) := ⟨x,mem_orbit_self _⟩
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [product,reg x y,product]

omit [Finite G] in
theorem orbit_mul [Finite Y] (proj : Projection W q) (wc : W ≤ C) (reg : Uniform W V)
    (x : V) : (orbit C (q x)).ncard * (orbit W x).ncard = (orbit C x).ncard := by
  let A := orbit C x
  let B := orbit C (q x)
  let f : A → B := fun a => ⟨q a.val,by
    obtain ⟨v,hv⟩ := a
    obtain ⟨g,rfl⟩ := hv
    exact ⟨g,(proj.act g _).symm⟩⟩
  have card (b : B) : Nat.card {a // f a = b} = (orbit W x).ncard := by
    obtain ⟨g,eg⟩ := b.property
    have e : q (g • x) = b.val := (proj.act g _).trans eg
    let m : {a // f a = b} → orbit W (g • x) := fun a => ⟨a.val.val,
      (proj.fibers _ _).mp ((congrArg Subtype.val a.property).trans e.symm)⟩
    have bij : Function.Bijective m := by
      refine ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : orbit W (g • x) => z.val) h)),?_⟩
      rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := hv
      have inC : w • g • x ∈ A := ⟨(⟨w,wc w.property⟩ : C)*g,mul_smul _ _ _⟩
      exact ⟨⟨⟨_,inC⟩,Subtype.ext ((proj.quot_eq w _).trans e)⟩,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective m bij)).trans
      ((Nat.card_coe_set_eq _).trans (reg _ _))
  let _ := Fintype.ofFinite B
  have eq := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at eq
  simp only [card,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at eq
  exact eq

omit [Finite G] in
theorem aligned_image [Finite Y] (proj : Projection W q) (wc : W ≤ C)
    (reg : Uniform W V) (h : Aligned C V) : Aligned C Y := by
  intro U ch cu a b
  obtain ⟨x,rfl⟩ := proj.onto a
  obtain ⟨y,rfl⟩ := proj.onto b
  have pos : 0 < (orbit W x).ncard := by
    rw [← Nat.card_coe_set_eq]
    have : Nonempty (orbit W x) := ⟨x,mem_orbit_self _⟩
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [orbit_mul proj (wc.trans cu) reg,reg x y,orbit_mul proj (wc.trans cu) reg,h U ch cu x y]


end
end Gillibert.General.ManyPower
end

section
/-! # A p-group with equal orbit sizes for characteristic subgroups

Choose a maximal characteristic subgroup acting semiregularly. In the next
central section generate W by all elements fixing a point. Passing to W-orbits
makes the whole next section semiregular, while all larger characteristic
subgroups retain equal orbit sizes. The ambient action need not be transitive.
-/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {W C : Subgroup G} {q : V → Y} {p : ℕ}

theorem obstruction [Finite G] [Finite V] [C.Normal] (bad : ¬ Semiregular C V)
    (reg : Uniform C V) :
    ∃ W : Subgroup G, W.Normal ∧ W ≤ C ∧ ¬ Semiregular W V ∧ Uniform W V ∧
      FixGenerated W V ∧ ∀ g ∈ C, ∀ v : V, g • v = v → g ∈ W := by
  let U := {g : G | g ∈ C ∧ ∃ x : V, g • x = x}
  let W := Subgroup.normalClosure U
  have wc : W ≤ C := Subgroup.normalClosure_le_normal (fun _ h => h.1)
  have incl (g : G) (hg : g ∈ C) (v : V) (e : g • v = v) : g ∈ W :=
    Subgroup.subset_normalClosure ⟨hg,v,e⟩
  refine ⟨W,inferInstance,wc,?_,?_,?_,incl⟩
  · intro semi
    exact bad (fun g v e => semi ⟨g,incl g g.property v e⟩ v e)
  · have eq (x : V) : W ⊓ stabilizer G x = C ⊓ stabilizer G x := by
      exact le_antisymm (inf_le_inf_right _ wc)
        (fun g hg => ⟨incl g hg.1 x hg.2,hg.2⟩)
    apply uniform_of_stabilizers
    intro x y
    rw [eq,eq,reg.stabilizers x y]
  · intro K k
    unfold W
    apply (Subgroup.closure_le _).mpr
    intro a ha
    have aw : a ∈ W := Subgroup.conjugatesOfSet_subset_normalClosure ha
    obtain ⟨b,⟨_,x,hx⟩,e⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨g,rfl⟩ := isConj_iff.mp e
    apply k _ aw (g • x)
    simp only [mul_smul,inv_smul_smul,hx]

theorem semi_after (proj : Projection W q) (wc : W ≤ C)
    (incl : ∀ g ∈ C, ∀ v : V, g • v = v → g ∈ W) :
    Semiregular C Y := by
  intro g y e z
  obtain ⟨x,rfl⟩ := proj.onto y
  obtain ⟨u,rfl⟩ := proj.onto z
  have eq : q (g • x) = q x := (proj.act g _).trans e
  obtain ⟨w,hw⟩ := (proj.fibers _ _).mp eq
  have mem : (w:G)⁻¹*(g:G) ∈ W := by
    refine incl _ (C.mul_mem (C.inv_mem (wc w.property)) g.property) x ?_
    change (w:G) • x = (g:G) • x at hw
    rw [mul_smul,← hw,inv_smul_smul]
  have gw : (g:G) ∈ W := (W.mul_mem_cancel_left (W.inv_mem w.property)).mp mem
  exact (proj.act g u).symm.trans (proj.quot_eq ⟨g,gw⟩ u)

theorem aligned_tour [Finite G] [Fact p.Prime] (gp : IsPGroup p G)
    {V : Type} [Finite V] [MulAction G V] {R : V → V → Prop}
    (few : Few (⊤ : Subgroup G) V p) (h : Layers (⊤ : Subgroup G) R)
    {B : Subgroup G} (bc : B.Characteristic) (bs : Semiregular B V) (align : Aligned B V) :
    Tour R := by
  let P := (⊤ : Subgroup G)
  have pg := gp.to_subgroup P
  by_cases free : Semiregular P V
  · exact cyclic_layers pg h free
  let Good := fun D : Subgroup G => D.Characteristic ∧ Semiregular D V
  have base : Good B := ⟨bc,bs⟩
  obtain ⟨D,bd,⟨dc,ds⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have small : D ≠ ⊤ := fun e => free (show Semiregular (⊤ : Subgroup G) V from e ▸ ds)
  obtain ⟨C,cc,lt,comm,pow⟩ := next_section gp small
  have bad : ¬Semiregular C V := fun ok => lt.not_ge (max ⟨cc,ok⟩ lt.le)
  obtain ⟨W,wn,wc,fail,reg,gen,inc⟩ := obstruction bad (align C cc (bd.trans lt.le))
  have sw : Semiregular (W ⊓ D : Subgroup G) V := ds.mono inf_le_right
  have cen : ⁅W,P⁆ ≤ W ⊓ D := le_inf (Subgroup.commutator_le_left _ _)
    ((Subgroup.commutator_mono wc le_rfl).trans comm)
  have pw : ∀ w ∈ W, w^p ∈ W ⊓ D := fun w hw => ⟨W.pow_mem hw _,pow _ (wc hw)⟩
  obtain ⟨N,nw,semi,same⟩ := common (Fact.out : p.Prime) reg few (show W ≤ P from le_top)
    inf_le_left sw cen pw
  obtain ⟨Y,act,q,proj⟩ := exists_projection V W
  have : Finite Y := Finite.of_surjective q proj.onto
  have ac : Aligned C V := fun U hu le => align U hu (bd.trans (lt.le.trans le))
  have tour := aligned_tour (V := Y) gp (project_few proj few) (project_layers le_top proj h)
    cc (semi_after proj wc inc) (aligned_image proj wc reg ac)
  exact smaller_lift pg le_top proj h.stable gen nw semi same tour
termination_by Nat.card V
decreasing_by exact proj.card_lt fail


end
end Gillibert.General.ManyPower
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
    obtain ⟨x,hx⟩ := pt_covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_pt u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_pt u.1 s x (h ▸ ne.symm)⟩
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
/- Equal cyclic orders give a matching between any two layers by Hall's theorem. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
open Finset
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem count_coset [Fintype G] (s : S) (c : Cycles (s : G)) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) = c).card =
      orderOf (s : G) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  rw [← Nat.card_zpowers]
  let A := Subgroup.zpowers (s : G)
  let _ := Fintype.ofFinite A
  change _ = Nat.card A
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have h (x : G) : (Quotient.mk _ x : Cycles (s:G)) = Quotient.mk _ z ↔ x*z⁻¹ ∈ A :=
    by rw [eq_comm,Quotient.eq,QuotientGroup.rightRel_apply]
  refine card_bij' (fun x hx => (⟨x*z⁻¹,(h x).mp (mem_filter.mp hx).2⟩ : A))
    (fun a _ => a.val*z) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (by rw [mul_inv_cancel_right]; exact a.2)⟩
  · intro x _
    exact inv_mul_cancel_right _ _
  · intro a _
    exact Subtype.ext (mul_inv_cancel_right _ _)

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  let _ := Fintype.ofFinite (Cycles (s : G))
  let p := fun x : G => (Quotient.mk _ x : Cycles (s:G))
  rw [card_filter,← sum_fiberwise _ p]
  calc
    _ = ∑ c : Cycles (s : G), if c ∈ D then orderOf (s : G) else 0 := by
      apply sum_congr rfl
      intro c _
      have h : ∑ x ∈ univ.filter (fun x => p x = c), (if p x ∈ D then 1 else 0) =
          ∑ _x ∈ univ.filter (fun x => p x = c), (if c ∈ D then (1:ℕ) else 0) :=
        sum_congr rfl fun x hx => if_congr (by rw [(mem_filter.mp hx).2]) rfl rfl
      rw [h,sum_const,show (univ.filter fun x => p x = c).card = _ from count_coset s c]
      split <;> simp
    _ = _ := by rw [← sum_filter]; simp

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) ≃ Cycles (t : G), ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t:G))
  let R (c : Cycles (s:G)) (d : Cycles (t:G)) :=
    ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d
  have pos := orderOf_pos (s : G)
  have hc : Nat.card (Cycles (s:G)) = Nat.card (Cycles (t:G)) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [General.classes_mul_order,eq,General.classes_mul_order]
  suffices ∃ f, Function.Injective f ∧ ∀ x, R x (f x) by
    obtain ⟨f,inj,hf⟩ := this
    exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,hc⟩),hf⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro D
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← count_layer s D,eq,← count_layer t]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Quotient.mk _ x,(mem_filter.mp hx).2,x,rfl,rfl⟩⟩

theorem layer_permutation [Finite G] (σ : Equiv.Perm S)
    (ord : ∀ s : S, orderOf (s:G) = orderOf (σ s:G)) (ne : ∀ s, σ s ≠ s) :
    ∃ f : Equiv.Perm (Vertex G S), ∀ v, (f v).1 = σ v.1 ∧ (gGraph G S).Adj v (f v) := by
  choose e he using fun s : S => layer_matching s (σ s) (ord s)
  refine ⟨Equiv.sigmaCongr σ e,?_⟩
  rintro ⟨s,c⟩
  exact ⟨rfl,(ne s).symm,he s c⟩


end Gillibert.Core
end

section
/- A directed version of the maximal-trail argument, allowing multiple edges and loops.
   Labels E have tails l, and the head map is a permutation of the tail map. -/
namespace Gillibert.Core.Directed
open scoped Classical
open Finset
variable {E A : Type} {l r : E → A} {x y z : A} {e : E} {s t : List E}

inductive Trail (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trail l r x x []
  | cons (e : E) {y : A} {s : List E} :
      Trail l r (r e) y s → Trail l r (l e) y (e :: s)

theorem Trail.append (p : Trail l r x y s) (q : Trail l r y z t) :
    Trail l r x z (s ++ t) := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Trail.split (p : Trail l r x y s) (h : e ∈ s) :
    ∃ a b, s = a ++ e::b ∧ Trail l r x (l e) a ∧ Trail l r (r e) y b := by
  induction p with
  | nil => simp at h
  | @cons i y s step ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact ⟨[],s,rfl,.nil _,step⟩
    · obtain ⟨a,b,eq,h₁,h₂⟩ := ih hs
      exact ⟨i::a,b,by rw [eq]; rfl,.cons _ h₁,h₂⟩

theorem Trail.boundary [DecidableEq E] (p : Trail l r x y s)
    (nd : s.Nodup) (f : A → ℤ) :
    ∑ e ∈ s.toFinset, (f (l e) - f (r e)) = f x - f y := by
  induction p with
  | nil => simp
  | @cons i y s _ ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),ih hs]
    abel

theorem Trail.first (h : Trail l r x y (e :: s)) : x = l e := by
  cases h
  rfl

theorem Trail.chain (p : Trail l r x y s) :
    s.IsChain (fun i j => r i = l j) := by
  induction p with
  | nil => simp
  | @cons i y s step ih =>
    cases s with
    | nil => simp
    | cons j u =>
      apply List.isChain_cons_cons.mpr
      exact ⟨step.first,ih⟩

theorem euler [Finite E] [Nonempty E] (l r : E → A)
    (balanced : ∃ f : Equiv.Perm E, ∀ e, l (f e) = r e)
    (linked : ∀ U : Set A, (∃ i, r i ∈ U) →
      (∀ i, r i ∈ U → l i ∈ U) → ∀ i, r i ∈ U) :
    ∃ s : List E, s.Nodup ∧ (∀ i, i ∈ s) ∧ s.IsChain (fun i j => r i = l j) := by
  let _ := Fintype.ofFinite E
  let T := {t : Finset E // ∃ x y s, Trail l r x y s ∧ s.Nodup ∧ s.toFinset = t}
  let i₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l i₀,l i₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨t,mt⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,tr,nd,eq⟩ := t.property
  have incoming : ∀ {a b u}, Trail l r a b u → s.Perm u →
      ∀ i, r i = a → i ∈ s := by
    intro a b u p perm i h
    subst a
    by_contra miss
    have nd' := List.nodup_cons.mpr ⟨show i ∉ u from fun h => miss (perm.mem_iff.mpr h),
      perm.nodup_iff.mp nd⟩
    have le := mt ⟨_,_,_,_,.cons i p,nd',rfl⟩
    change (i::u).toFinset.card ≤ t.val.card at le
    rw [← eq,List.toFinset_card_of_nodup nd',List.toFinset_card_of_nodup nd,
        List.length_cons,perm.length_eq] at le
    omega
  have closes : x = y := by
    by_contra ne
    let f : A → ℤ := fun a => if a=x then 1 else 0
    have le : ∑ i ∈ s.toFinset, (f (l i) - f (r i)) ≤
        ∑ i, (f (l i) - f (r i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ h
      have hn : r i ≠ x := fun e => h (List.mem_toFinset.mpr (incoming tr (.refl _) i e))
      simp [f,hn]; split <;> decide
    obtain ⟨σ,hσ⟩ := balanced
    have same := Equiv.sum_comp σ (fun i => f (l i))
    simp only [hσ] at same
    rw [tr.boundary nd,Finset.sum_sub_distrib,same,sub_self] at le
    simp [f,Ne.symm ne] at le
  subst y
  let U := {a | ∃ u, Trail l r a a u ∧ s.Perm u}
  have back (i : E) (h : r i ∈ U) : i ∈ s := by
    obtain ⟨u,p,perm⟩ := h
    exact incoming p perm i rfl
  have stable (i : E) (h : r i ∈ U) : l i ∈ U := by
    obtain ⟨a,b,e,p,q⟩ := tr.split (back i h)
    exact ⟨(i::b) ++ a,(Trail.cons i q).append p,by rw [e]; exact List.perm_append_comm⟩
  have seed : ∃ i, r i ∈ U := by
    cases s with
    | nil =>
      have le := mt ⟨_,_,_,[i₀],.cons i₀ (.nil _),by simp,rfl⟩
      change [i₀].toFinset.card ≤ t.val.card at le
      simp [← eq] at le
    | cons i p =>
      obtain ⟨σ,hσ⟩ := balanced
      refine ⟨σ.symm i,?_⟩
      rw [← hσ, σ.apply_symm_apply]
      rw [← tr.first]
      exact ⟨_,tr,.refl _⟩
  exact ⟨s,nd,fun i => back i (linked U seed stable i),tr.chain⟩

end Gillibert.Core.Directed
end

section
/- An interchangeable class of departures forms a complete bipartite graph
with its set of matched arrivals. Collapse each such class to a node,
then use the vertices of the original graph as arcs of a directed tour. -/
open scoped Classical
namespace Gillibert.Core
variable {V : Type} [Finite V]

theorem stable_iff (f : Equiv.Perm V) (P : V → Prop)
    (step : ∀ v, P (f v) → P v) (v : V) : P v ↔ P (f v) := by
  refine ⟨fun h => ?_,step v⟩
  let g : Subtype P → Subtype P := fun u => ⟨f.symm u.1, step _ (by simpa using u.2)⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.symm.injective
    (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective inj ⟨v,h⟩
  have e : f.symm w = v := congrArg Subtype.val hw
  rw [← e,f.apply_symm_apply]
  exact w.property

theorem switch_path [DecidableEq V] {A : Type} [Nonempty V] {Γ : SimpleGraph V}
    (f : Equiv.Perm V) (c : V → A)
    (edge : ∀ i j, c i = c j → Γ.Adj i (f j))
    (linked : ∀ P : V → Prop, (∀ v, P v ↔ P (f v)) →
      (∀ i j, c i = c j → (P i ↔ P j)) → ∀ i j, P i → P j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let l := fun v => c (f.symm v)
  have link : ∀ U : Set A, (∃ i, c i ∈ U) →
      (∀ i, c i ∈ U → l i ∈ U) → ∀ i, c i ∈ U := by
    rintro U ⟨i,hi⟩ back j
    let P := fun k => c k ∈ U
    refine linked P (stable_iff f P ?_) (fun x y e => by simp [P,e]) i j hi
    intro k hk
    simpa [l] using back (f k) hk
  obtain ⟨s,nd,all,chain⟩ := Directed.euler l c ⟨f,fun v => by simp [l]⟩ link
  refine path_of_order s ?_ (chain.imp ?_) nd all
  · intro e
    simpa [e] using all (Classical.arbitrary V)
  · intro i j h
    simpa using edge i (f.symm j) h


end Gillibert.Core
end

section
/- A cyclic schedule of layers works if all transitions but possibly one
are unions of complete bipartite components. The final arbitrary matching
does not break connectivity. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem square_of_permute {v w u q : Vertex G S} (e : v.1 = u.1) (e' : w.1 = q.1)
    (perm : (Subgroup.zpowers (v.1 : G) : Set G) * (Subgroup.zpowers (w.1 : G) : Set G) =
      (Subgroup.zpowers (w.1 : G) : Set G) * (Subgroup.zpowers (v.1 : G) : Set G))
    (vw : (gGraph G S).Adj v w) (uw : (gGraph G S).Adj u w) (uq : (gGraph G S).Adj u q) :
    (gGraph G S).Adj v q := by
  obtain ⟨ne,x,hvx,hwx⟩ := vw
  obtain ⟨_,y,huy,hwy⟩ := uw
  obtain ⟨_,z,huz,hqz⟩ := uq
  have a : z*y⁻¹ ∈ Subgroup.zpowers (v.1:G) := by
    rw [e]
    exact (pt_eq _ _ _).mp (((pt_rep_iff u _).mpr huy).trans
      ((pt_rep_iff u _).mpr huz).symm)
  have b : y*x⁻¹ ∈ Subgroup.zpowers (w.1:G) := (pt_eq _ _ _).mp
    (((pt_rep_iff w _).mpr hwx).trans ((pt_rep_iff w _).mpr hwy).symm)
  have ab : z*x⁻¹ ∈ (Subgroup.zpowers (q.1:G) : Set G) * (Subgroup.zpowers (v.1:G) : Set G) := by
    rw [← e',← perm]
    exact ⟨_,a,_,b,by group⟩
  have h := (adj_product v.1 q.1 x z).mpr ⟨e' ▸ ne,ab⟩
  rwa [(pt_rep_iff v _).mpr hvx,(pt_rep_iff q _).mpr hqz] at h

theorem ignore_one {T : Type} [Finite T] {σ : Equiv.Perm T}
    (cyc : σ.IsCycleOn Set.univ) (b : T) (P : T → Prop)
    (step : ∀ t, t ≠ b → (P t ↔ P (σ t))) (s t : T) : P s ↔ P t := by
  have all (r : T) : P r ↔ P (σ r) := by
    by_cases h : P b
    · exact stable_iff σ P (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).mpr hx) r
    · apply not_iff_not.mp
      exact stable_iff σ (fun v => ¬P v) (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).not.mpr hx) r
  obtain ⟨n,rfl⟩ := cyc.exists_pow_eq' (Set.toFinite _) (Set.mem_univ s) (Set.mem_univ t)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (all _)

theorem at_witness (P : Vertex G S → Prop)
    (same : ∀ x : G, ∀ s t : S, P (point s x) ↔ P (point t x))
    (hc : (gGraph G S).Connected) (v w : Vertex G S) (hv : P v) : P w := by
  have h := hc.preconnected v w
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hv
  | @tail a b _ adj ih =>
    obtain ⟨_,x,ha,hb⟩ := adj
    have e := same x a.1 b.1
    rw [(pt_rep_iff a _).mpr ha,(pt_rep_iff b _).mpr hb] at e
    exact e.mp ih

theorem path_of_schedule [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) (b : S)
    (perm : ∀ s : S, s ≠ b →
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) =
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  obtain ⟨f,hf⟩ := layer_permutation σ (fun s => General.equal_orders vt s (σ s)) ne
  let c (v : Vertex G S) := {w | w.1 = σ v.1 ∧ (gGraph G S).Adj v w}
  have sub (v u w : Vertex G S) (e : v.1 = u.1) (good : v.1 ≠ b) (h : w ∈ c v) (k : w ∈ c u) :
      c u ⊆ c v := by
    intro q hq
    refine ⟨e.symm ▸ hq.1,square_of_permute e (h.1.trans (by rw [e]; exact hq.1.symm))
      ?_ h.2 k.2 hq.2⟩
    rw [h.1]
    exact perm _ good
  refine switch_path f c (fun i j e => (show f j ∈ c i from e.symm ▸ hf j).2) ?_
  intro P matchP color
  refine at_witness P ?_ hc
  intro x
  apply ignore_one cyc b
  intro s good
  let v := point s x
  let w := point (σ s) x
  let u := f.symm w
  have hw : w ∈ c v := ⟨rfl,adj_pt s (σ s) x (ne s).symm⟩
  have hw' : w ∈ c u := by
    have hu : f u ∈ c u := hf _
    rwa [show f u = w from f.apply_symm_apply w] at hu
  have e : v.1 = u.1 := σ.injective (hw.1.symm.trans hw'.1)
  have eq := Set.Subset.antisymm (sub u v w e.symm (e ▸ good) hw' hw) (sub v u w e good hw hw')
  have := (color v u eq).trans (matchP u)
  rwa [show f u = w from f.apply_symm_apply w] at this

theorem path_of_permute [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (perm : ∀ s t : S, (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) =
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact path_of_schedule hc vt σ cyc (Classical.arbitrary _) fun s _ => perm s _

theorem path_of_comm [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (comm : ∀ x y : G, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_permute hc vt
  intro s t
  ext x
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,comm _ _⟩


end Gillibert.Core
end

section
/-! # A cyclic orientation through all tag classes -/
namespace Gillibert.General.ManyPower
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p n : ℕ}

def arcs (σ : Equiv.Perm S) (x y : Vertex G S) :=
  (gGraph G S).Adj x y ∧ σ x.1 = y.1

theorem orientation [Nontrivial S] (hc : (gGraph G S).Connected)
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) : Base (arcs σ) := by
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  have step (x : G) (s : S) : arcs σ (point s x) (point (σ s) x) :=
    ⟨adj_pt s (σ s) x (ne s).symm,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := pt_covers a
    exact ⟨point (σ a.1) x,hx ▸ step x a.1⟩
  · intro a
    obtain ⟨x,hx⟩ := pt_covers a
    have := step x (σ.symm a.1)
    rw [σ.apply_symm_apply,hx] at this
    exact ⟨_,this⟩
  · intro a b
    refine Core.at_witness (EqvGen (arcs σ) a) ?_ hc a b (.refl a)
    intro x
    apply Core.ignore_one cyc (Classical.arbitrary S)
    intro s _
    have rel := EqvGen.rel _ _ (step x s)
    exact ⟨fun h => .trans _ _ _ h rel,fun h => .trans _ _ _ h (.symm _ _ rel)⟩

omit [Finite G] in
theorem tag_count (s : S) :
    {v : Vertex G S | v.1 = s}.ncard = Nat.card (Cycles (s:G)) := by
  let A := {v : Vertex G S | v.1 = s}
  let f : Cycles (s:G) → A := fun u => ⟨⟨s,u⟩,rfl⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G))
      (congrArg Subtype.val h),?_⟩
    rintro ⟨⟨u,c⟩,h⟩
    change u = s at h
    subst u
    exact ⟨c,rfl⟩
  exact (Nat.card_coe_set_eq A).symm.trans (Nat.card_congr (Equiv.ofBijective f bij)).symm

variable {H : Type} [Group H] [MulAction H (Vertex G S)]

theorem tag_layers [Nontrivial S] (hc : (gGraph G S).Connected)
    (fiber : ∀ x : Vertex G S, orbit H x = {y | y.1 = x.1})
    (s : Stable H (gGraph G S).Adj) (σ : Equiv.Perm S)
    (cyc : σ.IsCycleOn Set.univ) : Layers H (arcs σ) := by
  have same (g : H) (x : Vertex G S) : (g • x).1 = x.1 := by
    change g • x ∈ {y : Vertex G S | y.1 = x.1}
    rw [← fiber]
    exact ⟨g,rfl⟩
  refine ⟨orientation hc σ cyc,?_,?_⟩
  · intro g x y h
    exact ⟨s g h.1,by rw [same,same,h.2]⟩
  · intro x y z hy hz
    apply mem_orbit_iff.mp
    rw [fiber]
    exact hz.2.symm.trans hy.2

theorem tag_few {K : Subgroup H} (small : Nat.card S ≤ p) [Nonempty S]
    (fiber : ∀ x : Vertex G S, orbit K x = {y | y.1 = x.1}) :
    Few K (Vertex G S) p := by
  let i : S ↪ Fin p := (Finite.equivFin S).toEmbedding.trans (Fin.castLEEmb small)
  let f := Function.invFun i
  refine ⟨fun j => point (f j) 1,fun v => ⟨i v.1,?_⟩⟩
  rw [fiber]
  exact (Function.leftInverse_invFun i.injective v.1).symm

theorem by_group [Finite H] [Nontrivial S] [Fact p.Prime] {K : Subgroup H} [K.Normal]
    (hc : (gGraph G S).Connected) (tr : Transitive H (Vertex G S))
    (small : Nat.card S ≤ p) (a : S) (card : Nat.card (Cycles (a:G)) = p^n)
    (fiber : ∀ x : Vertex G S, orbit K x = {y | y.1 = x.1})
    (s : Stable K (gGraph G S).Adj) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have tour := power_orbits (n := n) tr (tag_few small fiber)
    (tag_layers hc fiber s σ cyc) (fun x => by
      rw [normal_card (W := K) tr x (point a 1),fiber,tag_count]
      exact card)
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path (point a 1)


end
end Gillibert.General.ManyPower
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
    obtain ⟨x,hx⟩ := pt_covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_pt u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_pt u.1 s x (h ▸ ne.symm)⟩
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
    exact adj_pt _ _ _ d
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
/-! # The right translation action and its Sylow p-subgroups -/
namespace Gillibert.General.ManyPower
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer Gillibert.Two.Product MulAction
open scoped Classical Pointwise
noncomputable section

local instance actionPowerRight {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {p n : ℕ}

theorem right_orbit (v : Vertex G S) : orbit G v = {w | w.1 = v.1} := by
  ext w
  constructor
  · rintro ⟨g,rfl⟩
    rfl
  · intro h
    obtain ⟨x,hx⟩ := pt_covers v
    obtain ⟨y,hy⟩ := pt_covers w
    refine ⟨y⁻¹*x,right_of_tag ((Core.pt_rep_iff _ _).mp hx)
      ((Core.pt_rep_iff _ _).mp hy) (Eq.symm h) ?_⟩
    group

theorem right_stable : Stable G (gGraph G S).Adj := by
  rintro g a b ⟨d,x,hx,kx⟩
  have move (v : Vertex G S) (e : Quotient.mk _ x = v.2) :
      g • v = point v.1 (x*g⁻¹) :=
    (congrArg (g • ·) ((Core.pt_rep_iff v x).mpr e).symm).trans (point_right _ _ _)
  rw [move a hx,move b kx]
  exact adj_pt _ _ _ d

variable [Finite G] [Fact p.Prime] (P : Sylow p G)

theorem sylow_tag (vt : IsVertexTransitive (gGraph G S)) (a : S) (card : Nat.card (Cycles (a:G)) = p^n)
    (v : Vertex G S) : orbit P v = {w | w.1 = v.1} := by
  have : Finite (Vertex G S) := finite_vertex
  exact (sylow_orbit P v (n := n) (by rw [right_orbit,tag_count,equal_classes vt _ a,card])).trans
    (right_orbit v)

theorem by_sylow [Nontrivial S] (hc : (gGraph G S).Connected)
    (small : Nat.card S ≤ p) (fiber : ∀ v : Vertex G S, orbit P v = {w | w.1 = v.1})
    (align : Aligned (⊥ : Subgroup P) (Vertex G S)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have eq (v : Vertex G S) : orbit (⊤ : Subgroup P) v = {w | w.1 = v.1} := by
    rw [← fiber]
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g.val,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨⟨g,Subgroup.mem_top _⟩,rfl⟩
  have tour := aligned_tour P.isPGroup' (tag_few small eq)
    (tag_layers hc eq (fun g => right_stable g.val.val) σ cyc)
    (B := ⊥) inferInstance semi_bot align
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path
    (point (Classical.arbitrary S) 1)

theorem adjust (φ : MulAut G) :
    ∃ (g : G) (f : MulAut P), ∀ x : P, (f x : G) = g * φ x * g⁻¹ := by
  obtain ⟨g,hg⟩ := exists_smul_eq G (φ • P) P
  let ψ : MulAut G := MulAut.conj g * φ
  have eq : ψ • P = P := by
    rw [show ψ = MulAut.conj g * φ from rfl,mul_smul,← Sylow.smul_def,hg]
  have lift (Q : Sylow p G) (h : ψ • P = Q) : ∃ f : P ≃* Q, ∀ x : P, (f x : G) = ψ x := by
    subst Q
    exact ⟨Subgroup.equivSMul ψ (P : Subgroup G),fun _ => rfl⟩
  obtain ⟨f,hf⟩ := lift P eq
  exact ⟨g,f,hf⟩


end
end Gillibert.General.ManyPower
end

section
/-! # Prime-power layers with automorphic p-parts of their stabilizers

Different pairs may use unrelated group automorphisms. No automorphism
of the whole tagged family is required.
-/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer Gillibert.Two.Product MulAction
open scoped Classical Pointwise
noncomputable section

local instance actionPowerAuto {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
namespace ManyPower
variable {G : Type} [Group G] {S : Set G} {p : ℕ}

theorem fix_iff (s : S) (x g : G) :
    g • point s x = point s x ↔ x * g * x⁻¹ ∈ Subgroup.zpowers (s:G) := by
  rw [point_right,pt_eq,mul_inv_rev,inv_inv,mul_assoc]

variable [Finite G] [Fact p.Prime] (P : Sylow p G)
    (fiber : ∀ v : Vertex G S, orbit P v = {w | w.1 = v.1})

include fiber in
omit [Finite G] [Fact p.Prime] in
theorem same_tag (U : Subgroup P) [U.Normal] (x y : Vertex G S) (e : x.1 = y.1) :
    (orbit U x).ncard = (orbit U y).ncard := by
  have h : y ∈ orbit P x := by rw [fiber];exact e.symm
  obtain ⟨g,rfl⟩ := h
  rw [← normal_orbit]
  exact (Set.ncard_image_of_injective _ (fun _ _ h => smul_left_cancel g h)).symm

theorem one_pair (U : Subgroup P) (ch : U.Characteristic)
    (a b : S) (φ : MulAut G)
    (h : ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
      (x ∈ Subgroup.zpowers (a:G) ↔ φ x ∈ Subgroup.zpowers (b:G))) :
    ∃ z, (orbit U (point a 1)).ncard = (orbit U (point b z)).ncard := by
  obtain ⟨g,f,hf⟩ := adjust P φ
  let x := point a 1
  let y := point b g⁻¹
  have rel (u : P) : u ∈ U ⊓ stabilizer P x ↔ f u ∈ U ⊓ stabilizer P y := by
    refine and_congr ?_ ?_
    · change u ∈ U ↔ u ∈ U.comap f.toMonoidHom
      rw [ch.fixed]
    · change (u:G) • point a 1 = point a 1 ↔ (f u:G) • point b g⁻¹ = point b g⁻¹
      rw [fix_iff,fix_iff,hf]
      obtain ⟨i,hi⟩ := P.isPGroup' u
      simpa [mul_assoc] using h (u:G) ⟨i,congrArg (fun v : P => (v:G)) hi⟩
  have card : Nat.card ↥(U ⊓ stabilizer P x : Subgroup P) =
      Nat.card ↥(U ⊓ stabilizer P y : Subgroup P) :=
    Nat.card_congr (Equiv.subtypeEquiv f.toEquiv rel)
  refine ⟨g⁻¹,?_⟩
  change (orbit U x).ncard = (orbit U y).ncard
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(U ⊓ stabilizer P x : Subgroup P)))
  rw [product,card,product]

include fiber in
theorem aligned_auto
    (aut : ∀ a b : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
      (x ∈ Subgroup.zpowers (a:G) ↔ φ x ∈ Subgroup.zpowers (b:G))) :
    Aligned (⊥ : Subgroup P) (Vertex G S) := by
  intro U ch _ x y
  obtain ⟨φ,h⟩ := aut x.1 y.1
  obtain ⟨z,eq⟩ := one_pair P U ch _ _ φ h
  exact (same_tag P fiber U x (point x.1 1) rfl).trans
    (eq.trans (same_tag P fiber U (point y.1 z) y rfl))

end ManyPower

theorem power_auto {G : Type} [Group G] [Finite G] {S : Set G} [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    {p n : ℕ} (hp : p.Prime) (small : Nat.card S ≤ p)
    (a : S) (card : Nat.card (Cycles (a:G)) = p^n)
    (aut : ∀ s t : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
      (x ∈ Subgroup.zpowers (s:G) ↔ φ x ∈ Subgroup.zpowers (t:G))) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  have f := ManyPower.sylow_tag P vt a card
  exact ManyPower.by_sylow P hc small f (ManyPower.aligned_auto P f aut)


end
end Gillibert.General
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
/-! # A transitive family of successive tag pairs

Extend the bipartite tensor argument in Two.Decompose to a cyclic list
of any finite number of colors. Only arcs from one color to its
successor are used. The order of the colors stays fixed under projection.
-/
namespace Gillibert.General.Rotation
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G I X : Type} [Group G] [MulAction G V] [MulAction G X]
    {R : V → V → Prop} {c : V → I} {σ : Equiv.Perm I}

structure System (G : Type) [Group G] [MulAction G V] (R : V → V → Prop)
    (c : V → I) (σ : Equiv.Perm I) : Prop where
  onto : Function.Surjective c
  base : Base R
  stable : Stable G R
  keep (g : G) (v : V) : c (g • v) = c v
  next {v w : V} : R v w → c w = σ (c v)
  action {a b x y : V} : R a b → R x y → c a = c x → ∃ g : G, g • a = x ∧ g • b = y

theorem System.orbit_eq (h : System G R c σ) (v : V) :
    orbit G v = {w | c w = c v} := by
  ext w
  constructor
  · rintro ⟨g,rfl⟩
    exact h.keep _ _
  · intro eq
    obtain ⟨b,vb⟩ := h.base.out v
    obtain ⟨y,wy⟩ := h.base.out w
    obtain ⟨g,e,_⟩ := h.action vb wy (Eq.symm eq)
    exact ⟨g,e⟩

theorem System.top_orbit (h : System G R c σ) (v : V) :
    orbit (⊤ : Subgroup G) v = {w | c w = c v} := by
  rw [← h.orbit_eq]
  ext w
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨g,Subgroup.mem_top _⟩,rfl⟩

theorem System.layers (h : System G R c σ) : Layers (⊤ : Subgroup G) R := by
  refine ⟨h.base,fun g => h.stable g.val,?_⟩
  intro x y z xy xz
  apply mem_orbit_iff.mp
  rw [h.top_orbit]
  exact (h.next xz).trans (h.next xy).symm

theorem System.iterate (h : System G R c σ) {f : V → V}
    (arcs : ∀ v, R v (f v)) (v : V) (n : ℕ) :
    c (f^[n] v) = (σ^n) (c v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',h.next (arcs _),ih,pow_succ'];rfl

theorem same_power [Finite I] (cycle : σ.IsCycleOn Set.univ)
    {i j : ℕ} (a : I) (eq : (σ^i) a = (σ^j) a) : i ≡ j [MOD Nat.card I] := by
  let _ := Fintype.ofFinite I
  have cyc : σ.IsCycleOn (↑(Finset.univ : Finset I) : Set I) := by simpa
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact (cyc.pow_apply_eq_pow_apply (Finset.mem_univ _)).mp eq

theorem System.size [Finite V] [Finite I] (h : System G R c σ)
    (uniform : ManyPower.Uniform (⊤ : Subgroup G) V) (v : V) :
    Nat.card V = Nat.card I * (stabilizer G v).index := by
  let _ := Fintype.ofFinite I
  have fiber (i : I) : Nat.card {x : V // c x = i} = (stabilizer G v).index := by
    obtain ⟨x,rfl⟩ := h.onto i
    change Nat.card ↥{z | c z = c x} = _
    rw [Nat.card_coe_set_eq,← h.top_orbit,uniform x v,h.top_orbit,← h.orbit_eq,orbit_card]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv c),Nat.card_sigma]
  simp [fiber,Nat.card_eq_fintype_card]

variable {P Q : Subgroup G} {q : V → X}

theorem System.factor (h : System G R c σ) (cmp : P.IsComplement' Q)
    (proj : Projection Q q) : ∃ d : X → I, (∀ v, d (q v) = c v) ∧
      System P (imageRel q R) d σ := by
  choose t ht using proj.onto
  let d := fun x => c (t x)
  have link (v : V) : d (q v) = c v := by
    obtain ⟨g,hg⟩ := (proj.fibers _ _).mp (ht (q v))
    exact (congrArg c hg.symm).trans (h.keep _ _)
  refine ⟨d,link,?_,proj.image_base h.base,fun g => proj.image_stable h.stable g.val,?_,?_,?_⟩
  · intro i
    obtain ⟨v,rfl⟩ := h.onto i
    exact ⟨q v,link _⟩
  · intro g x
    obtain ⟨v,rfl⟩ := proj.onto x
    change d (g.val • q v) = d (q v)
    rw [← proj.act,link,link,h.keep]
  · rintro _ _ ⟨a,b,rfl,rfl,ab⟩
    rw [link,link,h.next ab]
  · rintro _ _ _ _ ⟨a,b,rfl,rfl,ab⟩ ⟨x,y,rfl,rfl,xy⟩ eq
    rw [link,link] at eq
    obtain ⟨g,rfl,rfl⟩ := h.action ab xy eq
    obtain ⟨p,u,rfl⟩ := split_action cmp g
    exact ⟨p,(Incidence.proj_action proj p u _).symm,(Incidence.proj_action proj p u _).symm⟩


end
end Gillibert.General.Rotation
end

section
/-! # Splicing cycles across a complete bipartite graph of allowed transitions -/
namespace Gillibert.General.Rotation
open Gillibert.Two.Layer Relation
open scoped Classical
noncomputable section

variable {V : Type} [Finite V] {R : V → V → Prop}

def Exchange (R : V → V → Prop) (x y : V) : Prop :=
  R x y ∧ ∀ z w, R x w → R z y → R z w

def arc (f : Equiv.Perm V) (x y : V) := f x = y
def pairs (f : Equiv.Perm V) := {u : V × V | EqvGen (arc f) u.1 u.2}

omit [Finite V] in
theorem step (f : Equiv.Perm V) (x : V) : EqvGen (arc f) x (f x) := .rel _ _ rfl

theorem splice (f : Equiv.Perm V) (x z : V) (apart : ¬ EqvGen (arc f) x z) :
    pairs f ⊂ pairs (f * Equiv.swap x z) := by
  let g := f * Equiv.swap x z
  have xg : g x = f z := by simp [g]
  have zg : g z = f x := by simp [g]
  have agree (u : V) (ux : u ≠ x) (uz : u ≠ z) : g u = f u := by
    simp [g,Equiv.swap_apply_of_ne_of_ne ux uz]
  have joined : EqvGen (arc g) x z := by
    by_contra fail
    let P := fun u => EqvGen (arc f) z u ∧ EqvGen (arc g) x u
    have forward (u : V) (h : P u) : P (f u) := by
      have ux : u ≠ x := fun e => apart (.symm _ _ (e ▸ h.1))
      have uz : u ≠ z := fun e => fail (e ▸ h.2)
      exact ⟨.trans _ _ _ h.1 (step f _),
        .trans _ _ _ h.2 (.rel _ _ (agree _ ux uz))⟩
    have start : P (f z) := ⟨step f _,.rel _ _ xg⟩
    have back (u : V) (h : P (f.symm u)) : P u := by simpa using forward (f.symm u) h
    have endp := (Core.stable_iff f.symm P back (f z)).mp start
    rw [f.symm_apply_apply] at endp
    exact fail endp.2
  refine ⟨?_,fun sub => apart (sub (show (x,z) ∈ pairs g from joined))⟩
  rintro ⟨a,b⟩ h
  refine equiv_of_arcs (R := arc f) (S := arc g) id ?_ (show EqvGen (arc f) a b from h)
  intro u v e
  change f u = v at e
  subst v
  by_cases ux : u = x
  · subst u; exact .trans _ _ _ joined (.rel _ _ zg)
  by_cases uz : u = z
  · subst u; exact .trans _ _ _ (.symm _ _ joined) (.rel _ _ xg)
  exact .rel _ _ (agree _ ux uz)

theorem switch (linked : ∀ x y, EqvGen (Exchange R) x y)
    (exists_perm : ∃ f : Equiv.Perm V, ∀ u, R u (f u)) : Tour R := by
  let F := {f : Equiv.Perm V // ∀ u, R u (f u)}
  obtain ⟨f,h⟩ := exists_perm
  have : Nonempty F := ⟨f,h⟩
  obtain ⟨p,max⟩ := Finite.exists_max (fun r : F => (pairs r.val).ncard)
  let d := p.val
  have path {x z : V} (e : Exchange R x (d z)) : EqvGen (arc d) x z := by
    by_contra bad
    let g := d * Equiv.swap x z
    have ok (u : V) : R u (g u) := by
      by_cases ux : u = x
      · subst u;simpa [g] using e.1
      by_cases uz : u = z
      · subst u
        have sq := e.2 z (d x) (p.property x) (p.property z)
        simpa [g]
      simpa [g,d,Equiv.swap_apply_of_ne_of_ne ux uz] using p.property u
    exact (max ⟨g,ok⟩).not_gt (Set.ncard_lt_ncard (splice d x z bad))
  refine ⟨arc d,fun x _ e => e ▸ p.property x,⟨fun x => ⟨d x,rfl⟩,
    fun x => ⟨d.symm x,d.apply_symm_apply x⟩,?_⟩,fun {_ _ _} e h => Eq.trans (Eq.symm e) h⟩
  intro a b
  refine equiv_of_arcs (R := Exchange R) (S := arc d) id ?_ (linked a b)
  intro x y e
  exact .trans _ _ _ (path (z := d.symm y) (by rwa [d.apply_symm_apply]))
    (.rel _ _ (d.apply_symm_apply _))


end
end Gillibert.General.Rotation
end

section
/-! # A permutation of vertices following the specified rotation

First choose a permutation of representatives on the group times the set
of colors, then project it by Hall's theorem. The fibers have cardinality
equal to the common order of a stabilizer.
-/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G I : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → I} {σ : Equiv.Perm I} (h : System G R c σ)
include h

theorem fiber (u : I → V) (col : ∀ i, c (u i) = i) (v : V) :
    {z : G × I | z.1 • u z.2 = v}.ncard = Nat.card (stabilizer G v) := by
  obtain ⟨g,e⟩ := (show v ∈ orbit G (u (c v)) by rw [h.orbit_eq];exact (col _).symm)
  change g • u (c v) = v at e
  let A := {z : G × I | z.1 • u z.2 = v}
  let f (k : stabilizer G v) : A := ⟨(k.val*g,c v),by
    change (k.val*g) • u (c v) = v
    rw [mul_smul,e];exact k.property⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ he => Subtype.ext (mul_right_cancel (congrArg (fun z : A => z.1.1) he)),?_⟩
    rintro ⟨⟨k,i⟩,he⟩
    change k • u i = v at he
    have eq : i = c v := by rw [← he,h.keep,col]
    subst i
    refine ⟨⟨k*g⁻¹,?_⟩,Subtype.ext (Prod.ext (inv_mul_cancel_right _ _) rfl)⟩
    rw [mem_stabilizer_iff,mul_smul,← (smul_eq_iff_eq_inv_smul _).mp e]
    exact he
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

theorem perm [Finite G] [Finite V] [Finite I] [Nonempty I]
    (uniform : ManyPower.Uniform (⊤ : Subgroup G) V) :
    ∃ f : Equiv.Perm V, ∀ u, R u (f u) := by
  choose u col using h.onto
  have lift (i : I) : ∃ g : G, R (u i) (g • u (σ i)) := by
    obtain ⟨b,ab⟩ := h.base.out (u i)
    obtain ⟨g,rfl⟩ := (show b ∈ orbit G (u (σ i)) by
      rw [h.orbit_eq];change c b = _;rw [h.next ab,col,col])
    exact ⟨g,ab⟩
  choose g eg using lift
  let f : Equiv.Perm (G × I) := {
    toFun z := (z.1*g z.2,σ z.2)
    invFun z := (z.1*(g (σ.symm z.2))⁻¹,σ.symm z.2)
    left_inv := by intro z;simp
    right_inv := by intro z;simp }
  let q (z : G × I) := z.1 • u z.2
  have arcs (z : G × I) : R (q z) (q (f z)) := by
    change R (z.1 • u z.2) ((z.1*g z.2) • u (σ z.2))
    rw [mul_smul]
    exact h.stable _ (eg _)
  let z := Classical.arbitrary (G × I)
  have size (v : V) :
      {a | q a = v}.ncard = {a | q a = q z}.ncard := by
    unfold q
    rw [fiber h u col,fiber h u col]
    have eq := ManyPower.Uniform.stabilizers uniform v (q z)
    rwa [top_inf_eq,top_inf_eq] at eq
  obtain ⟨d,hd⟩ := Tensor.project_perm (l := q) f z size
  refine ⟨d,?_⟩
  intro v
  obtain ⟨a,rfl,e⟩ := hd v
  rw [← e]
  exact arcs a


end
end Gillibert.General.Rotation
end

section
/-! # Splitting the action over two direct factors of coprime order -/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G I X Y : Type} [Group G] [MulAction G V] [MulAction G X] [MulAction G Y]
    {R : V → V → Prop} {U : X → X → Prop} {T : Y → Y → Prop}
    {c : V → I} {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    {l : V → X} {r : V → Y} {P Q : Subgroup G}

structure Pair (R : V → V → Prop) (U : X → X → Prop) (T : Y → Y → Prop)
    (d : X → I) (e : Y → I) (l : V → X) (r : V → Y) : Prop where
  compatible (a : V) : d (l a) = e (r a)
  injective : Function.Injective (fun a => (l a,r a))
  mix (x : X) (y : Y) : d x = e y → ∃ a : V, l a = x ∧ r a = y
  arcs (a b : V) : R a b ↔ U (l a) (l b) ∧ T (r a) (r b)

theorem System.split [P.Normal] [Q.Normal] (h : System G R c σ)
    (cmp : P.IsComplement' Q) (cop : (Nat.card P).Coprime (Nat.card Q))
    (lp : Projection Q l) (rp : Projection P r)
    (ld : ∀ a, d (l a) = c a) (re : ∀ a, e (r a) = c a) :
    Pair R (imageRel l R) (imageRel r R) d e l r := by
  have inj : Function.Injective (fun a => (l a,r a)) := by
    intro a b eq
    obtain ⟨p,hp⟩ := (rp.fibers _ _).mp (congrArg Prod.snd eq)
    obtain ⟨q,hq⟩ := (lp.fibers _ _).mp (congrArg Prod.fst eq)
    exact hp.symm.trans (independent cmp cop b p q (hp.trans hq.symm))
  refine ⟨fun a => (ld a).trans (re a).symm,inj,?_,?_⟩
  · intro x y col
    obtain ⟨a,rfl⟩ := lp.onto x
    obtain ⟨b,rfl⟩ := rp.onto y
    rw [ld,re] at col
    obtain ⟨g,rfl⟩ := (show a ∈ orbit G b by rw [h.orbit_eq];exact col)
    obtain ⟨p,q,rfl⟩ := split_action cmp g
    refine ⟨p • b,?_,rp.quot_eq p b⟩
    rw [Incidence.proj_action lp p q]
    exact lp.act p _
  · intro a b
    refine ⟨fun ab => ⟨⟨a,b,rfl,rfl,ab⟩,⟨a,b,rfl,rfl,ab⟩⟩,?_⟩
    rintro ⟨u,v⟩
    obtain ⟨z,az,hz⟩ := lp.preimage_out h.stable u
    obtain ⟨w,aw,hw⟩ := rp.preimage_out h.stable v
    obtain ⟨g,ga,gw⟩ := h.action aw az rfl
    obtain ⟨p,q,rfl⟩ := split_action cmp g
    have left (x : V) : l (p • x) = l (((p:G)*(q:G)) • x) :=
      (lp.act p _).trans (Incidence.proj_action lp p q _).symm
    have pa : p • a = a :=
      inj (Prod.ext ((left a).trans (congrArg l ga)) (rp.quot_eq p a))
    have pw : p • w = b :=
      inj (Prod.ext ((left w).trans ((congrArg l gw).trans hz)) ((rp.quot_eq p w).trans hw))
    have aim : R (p • a) (p • w) := h.stable p aw
    rwa [pa,pw] at aim

end
end Gillibert.General.Rotation
end

section
/-! # Characteristic subgroups in coprime direct factors -/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G X : Type} [Group G] [MulAction G V] [MulAction G X]
    {l : V → X} {P Q : Subgroup G}

theorem restrict_auto (ch : P.Characteristic) (f : MulAut G) :
    ∃ g : MulAut P, ∀ x : P, (g x : G) = f x := by
  let e : P.map (↑f : G →* G) = P := Subgroup.characteristic_iff_map_eq.mp ch f
  refine ⟨(f.subgroupMap P).trans (MulEquiv.subgroupCongr e),?_⟩
  intro x
  rw [MulEquiv.trans_apply,MulEquiv.subgroupCongr_apply]
  rfl

theorem char_image (ch : P.Characteristic) {D : Subgroup P}
    (cd : D.Characteristic) : (D.map P.subtype).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro f z hz
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hz
  obtain ⟨u,hu,rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨g,e⟩ := restrict_auto ch f
  have gu : g u ∈ D := Subgroup.characteristic_iff_map_le.mp cd g
    (Subgroup.mem_map_of_mem _ hu)
  exact Subgroup.mem_map.mpr ⟨_,gu,e u⟩

theorem char_direct [P.Normal] (cmp : P.IsComplement' Q)
    (cop : (Nat.card P).Coprime (Nat.card Q)) : P.Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro f z hz
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hz
  have eq : f x ^ Nat.card P = 1 := by
    rw [← map_pow,orderOf_dvd_iff_pow_eq_one.mp (P.orderOf_dvd_natCard hx),map_one]
  apply (QuotientGroup.eq_one_iff _).mp
  have a : ((f x : G) : G ⧸ P) ^ Nat.card P = 1 := by rw [← QuotientGroup.mk_pow,eq];rfl
  have b : ((f x : G) : G ⧸ P) ^ Nat.card Q = 1 := by
    rw [← cmp.symm.index_eq_card,Subgroup.index_eq_card]
    exact pow_card_eq_one'
  have k := pow_gcd_eq_one.mpr ⟨a,b⟩
  rw [cop.gcd_eq_one,pow_one] at k
  exact k

variable [P.Normal] [Q.Normal] (cmp : P.IsComplement' Q)
    (cop : (Nat.card P).Coprime (Nat.card Q)) (lp : Projection Q l)
include cmp cop lp

theorem fix_iff (p : P) (v : V) : p • l v = l v ↔ p • v = v := by
  change p.val • l v = l v ↔ _
  rw [← lp.act,lp.fibers]
  constructor
  · rintro ⟨q,hq⟩
    exact independent cmp cop v p q hq.symm
  · intro h
    exact ⟨1,(one_smul Q v).trans h.symm⟩

theorem image_card [Finite V] (D : Subgroup P) (v : V) :
    (orbit D (l v)).ncard = (orbit (D.map P.subtype) v).ncard := by
  rw [mapped_orbit D]
  have eq : l '' orbit D v = orbit D (l v) := by
    ext x
    constructor
    · rintro ⟨_,⟨d,rfl⟩,rfl⟩
      exact ⟨d,(lp.act d.val.val _).symm⟩
    · rintro ⟨d,rfl⟩
      exact ⟨_,⟨d,rfl⟩,lp.act d.val.val _⟩
  rw [← eq]
  apply Set.InjOn.ncard_image
  rintro _ ⟨u,rfl⟩ _ ⟨w,rfl⟩ e
  have f : u.val • l v = w.val • l v :=
    (lp.act u.val.val _).symm.trans (e.trans (lp.act w.val.val _))
  have g : (w.val⁻¹*u.val) • v = v :=
    (fix_iff cmp cop lp _ _).mp (by rw [mul_smul,f,inv_smul_smul])
  exact (smul_left_cancel w.val⁻¹ (show w.val⁻¹ • u.val • v = w.val⁻¹ • w.val • v by
    rw [inv_smul_smul,← mul_smul,g]))

theorem aligned [Finite V] (a : ManyPower.Aligned (⊥ : Subgroup G) V) :
    ManyPower.Aligned (⊥ : Subgroup P) X := by
  intro D ch _ x y
  obtain ⟨u,rfl⟩ := lp.onto x
  obtain ⟨v,rfl⟩ := lp.onto y
  rw [image_card cmp cop lp,image_card cmp cop lp]
  exact a _ (char_image (char_direct cmp cop) ch) bot_le u v


end
end Gillibert.General.Rotation
end

section
/-! # Small primes and exchangeable arcs

A prime below the number of tags needs a different argument. It suffices
to retain a connected set of links at which p-parts of the two stabilizers
admit every crossing. This condition descends through a coprime projection.
-/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G X I : Type} [Group G] [MulAction G V] [MulAction G X]
    {l : V → X} {P Q : Subgroup G} {R : V → V → Prop} {p k : ℕ}
    {c : V → I} {σ : Equiv.Perm I}

def Possible (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) (p : ℕ)
    (x y : V) : Prop :=
  R x y ∧ ∀ g h : G, (∃ i : ℕ, g^(p^i) = 1) → (∃ i : ℕ, h^(p^i) = 1) →
    g • x = x → h • y = y → R (h • x) (g • y)

def Small (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) (k : ℕ) :=
  ∀ p : ℕ, p.Prime → p < k → ∀ x y, EqvGen (Possible G R p) x y

theorem project_small [P.Normal] [Q.Normal] (cmp : P.IsComplement' Q)
    (cop : (Nat.card P).Coprime (Nat.card Q)) (lp : Projection Q l)
    (small : Small G R k) : Small P (imageRel l R) k := by
  intro p hp lt x y
  obtain ⟨a,rfl⟩ := lp.onto x
  obtain ⟨b,rfl⟩ := lp.onto y
  refine equiv_of_arcs l ?_ (small p hp lt a b)
  rintro u v ⟨e,good⟩
  apply EqvGen.rel
  refine ⟨⟨u,v,rfl,rfl,e⟩,?_⟩
  rintro g h ⟨i,gi⟩ ⟨j,hj⟩ gu hv
  have gv := good g.val h.val ⟨i,congrArg (fun z : P => z.val) gi⟩
    ⟨j,congrArg (fun z : P => z.val) hj⟩ ((fix_iff cmp cop lp _ _).mp gu)
    ((fix_iff cmp cop lp _ _).mp hv)
  exact ⟨_,_,lp.act _ _,lp.act _ _,gv⟩

theorem exchange (sys : System G R c σ) (gp : IsPGroup p G)
    {x y : V} (good : Possible G R p x y) : Exchange R x y := by
  refine ⟨good.1,?_⟩
  intro z w xw zy
  obtain ⟨g,gx,gy⟩ := sys.action good.1 xw rfl
  have eq : c x = c z := σ.injective ((sys.next good.1).symm.trans (sys.next zy))
  obtain ⟨h,hx,hy⟩ := sys.action good.1 zy eq
  have edge := good.2 g h (gp g) (gp h) gx hy
  rwa [hx,gy] at edge

theorem small_tour [Finite V] [Finite G] [Finite I] [Nonempty I]
    (sys : System G R c σ) (gp : IsPGroup p G)
    (unif : ManyPower.Uniform (⊤ : Subgroup G) V)
    (small : ∀ x y, EqvGen (Possible G R p) x y) : Tour R := by
  apply switch _ (perm sys unif)
  intro x y
  exact equiv_of_arcs id (fun {_ _} e => .rel _ _ (exchange sys gp e)) (small x y)


end
end Gillibert.General.Rotation
end

section
/-! # Synchronization of two complete tours

Both lengths are multiples of the number of tags. Removing this factor
leaves coprime lengths, so any two positions with a common color have a
simultaneous lift by the Chinese remainder theorem.
-/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V P Q I X Y : Type} [Group P] [MulAction P X] [Group Q] [MulAction Q Y]
    {R : V → V → Prop} {U : X → X → Prop} {T : Y → Y → Prop}
    {d : X → I} {e : Y → I} {σ : Equiv.Perm I} {l : V → X} {r : V → Y}
    [Finite X] [Finite Y] [Finite I]
    (hl : System P U d σ) (hr : System Q T e σ)

include hl hr

theorem gcd_card (cop : (Nat.card P).Coprime (Nat.card Q))
    (ul : ManyPower.Uniform (⊤ : Subgroup P) X)
    (ur : ManyPower.Uniform (⊤ : Subgroup Q) Y) (x : X) (y : Y) :
    (Nat.card X).gcd (Nat.card Y) = Nat.card I := by
  have div := cop.of_dvd (stabilizer P x).index_dvd_card (stabilizer Q y).index_dvd_card
  rw [hl.size ul x,hr.size ur y,Nat.gcd_mul_left,div.gcd_eq_one,mul_one]

theorem synchronize (h : Pair R U T d e l r)
    (cycle : σ.IsCycleOn Set.univ) (cop : (Nat.card P).Coprime (Nat.card Q))
    (ul : ManyPower.Uniform (⊤ : Subgroup P) X)
    (ur : ManyPower.Uniform (⊤ : Subgroup Q) Y)
    (left : Tour U) (right : Tour T) : Tour R := by
  obtain ⟨A,la,aBase,da⟩ := left
  obtain ⟨B,lb,bBase,db⟩ := right
  let L := fun a b => A (l a) (l b) ∧ B (r a) (r b)
  refine ⟨L,fun a b t => (h.arcs a b).mpr ⟨la _ _ t.1,lb _ _ t.2⟩,⟨?_,?_,?_⟩,?_⟩
  · intro a
    obtain ⟨x,u⟩ := aBase.out (l a)
    obtain ⟨y,v⟩ := bBase.out (r a)
    have col : d x = e y := by rw [hl.next (la _ _ u),hr.next (lb _ _ v),h.compatible]
    obtain ⟨b,hb,kb⟩ := h.mix x y col
    exact ⟨b,by unfold L;rw [hb,kb];exact ⟨u,v⟩⟩
  · intro a
    obtain ⟨x,u⟩ := aBase.back (l a)
    obtain ⟨y,v⟩ := bBase.back (r a)
    have col : d x = e y := σ.injective (by
      rw [← hl.next (la _ _ u),← hr.next (lb _ _ v),h.compatible])
    obtain ⟨b,hb,kb⟩ := h.mix x y col
    exact ⟨b,by unfold L;rw [hb,kb];exact ⟨u,v⟩⟩
  · intro a b
    obtain ⟨f,hf,sf,pf⟩ := cycle_function aBase da (l a)
    obtain ⟨g,hg,sg,pg⟩ := cycle_function bBase db (r a)
    obtain ⟨i,hi⟩ := sf (l b)
    obtain ⟨j,hj⟩ := sg (r b)
    have eq : i ≡ j [MOD (Nat.card X).gcd (Nat.card Y)] := by
      rw [gcd_card hl hr cop ul ur (l a) (r a)]
      have col := h.compatible b
      rw [← hi,← hj,hl.iterate (fun v => la _ _ (hf v)),
        hr.iterate (fun v => lb _ _ (hg v)),h.compatible] at col
      exact same_power cycle _ col
    obtain ⟨k,ki,kj⟩ := Nat.chineseRemainder' eq
    have walk (n : ℕ) : ∃ v, l v = f^[n] (l a) ∧ r v = g^[n] (r a) ∧ EqvGen L a v := by
      induction n with
      | zero => exact ⟨a,rfl,rfl,.refl _⟩
      | succ n ih =>
        obtain ⟨v,hv,kv,path⟩ := ih
        have col : d (f (l v)) = e (g (r v)) := by
          rw [hl.next (la _ _ (hf _)),hr.next (lb _ _ (hg _)),h.compatible]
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


end
end Gillibert.General.Rotation
end

section
/-! # Directed tours for aligned nilpotent actions -/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

theorem few {V G I : Type} [Group G] [MulAction G V] [Finite I] [Nonempty I]
    {R : V → V → Prop} {c : V → I} {σ : Equiv.Perm I}
    {p : ℕ} (sys : System G R c σ) (small : Nat.card I ≤ p) :
    ManyPower.Few (⊤ : Subgroup G) V p := by
  let i : I ↪ Fin p := (Finite.equivFin I).toEmbedding.trans (Fin.castLEEmb small)
  let f := Function.invFun i
  choose v col using sys.onto
  refine ⟨fun j => v (f j),fun x => ⟨i (c x),?_⟩⟩
  rw [sys.top_orbit]
  change c x = _
  rw [col]
  exact (Function.leftInverse_invFun i.injective _).symm

theorem nil_tour {V G I : Type} [Group G] [MulAction G V] [Finite V] [Finite G]
    [Finite I] [Nonempty I] [Group.IsNilpotent G] {R : V → V → Prop}
    {c : V → I} {σ : Equiv.Perm I} (sys : System G R c σ)
    (cycle : σ.IsCycleOn Set.univ) (align : ManyPower.Aligned (⊥ : Subgroup G) V)
    (low : Small G R (Nat.card I)) : Tour R := by
  rcases split_nilpotent G with ⟨p,n,hp,size⟩|⟨P,Q,pn,qn,cmp,cop,lt,lt'⟩
  · have : Fact p.Prime := ⟨hp⟩
    have gp : IsPGroup p G := IsPGroup.of_card size
    by_cases large : Nat.card I ≤ p
    · exact ManyPower.aligned_tour gp (few sys large) sys.layers (B := ⊥)
        inferInstance semi_bot align
    exact small_tour sys gp (align ⊤ inferInstance bot_le) (low p hp (lt_of_not_ge large))
  obtain ⟨X,actX,l,lp⟩ := exists_projection V Q
  obtain ⟨Y,actY,r,rp⟩ := exists_projection V P
  have : Finite X := Finite.of_surjective l lp.onto
  have : Finite Y := Finite.of_surjective r rp.onto
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have aP := aligned cmp cop lp align
  have aQ := aligned cmp.symm cop.symm rp align
  exact synchronize left right (sys.split cmp cop lp rp hd he) cycle cop
    (aP ⊤ inferInstance bot_le) (aQ ⊤ inferInstance bot_le)
    (nil_tour left cycle aP (project_small cmp cop lp low))
    (nil_tour right cycle aQ (project_small cmp.symm cop.symm rp low))
termination_by Nat.card G
decreasing_by
  · exact lt
  · exact lt'


end
end Gillibert.General.Rotation
end

section
/-! # The right translation system for a nilpotent group -/
namespace Gillibert.General.Rotation
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionNilRight {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {σ : Equiv.Perm S}

def aligned_tags (S : Set G) : Prop :=
  ∀ C : Subgroup G, C.Characteristic → ∀ s t : S,
    Nat.card ↥(C ⊓ Subgroup.zpowers (s:G)) = Nat.card ↥(C ⊓ Subgroup.zpowers (t:G))

theorem aligned_auto (aut : ∀ s t : S, ∃ f : MulAut G, ∀ x : G,
    x ∈ Subgroup.zpowers (s:G) ↔ f x ∈ Subgroup.zpowers (t:G)) : aligned_tags S := by
  intro C ch s t
  obtain ⟨f,h⟩ := aut s t
  have iff (x : G) : x ∈ C ⊓ Subgroup.zpowers (s:G) ↔ f x ∈ C ⊓ Subgroup.zpowers (t:G) := by
    refine and_congr ?_ (h x)
    change x ∈ C ↔ x ∈ C.comap f.toMonoidHom
    rw [ch.fixed]
  exact Nat.card_congr (Equiv.subtypeEquiv f.toEquiv iff)

theorem at_one (C : Subgroup G) (s : S) :
    (orbit C (point s 1)).ncard * Nat.card ↥(C ⊓ Subgroup.zpowers (s:G)) = Nat.card C := by
  have eq : Subgroup.zpowers (s:G) = stabilizer G (point s 1) := by
    ext x
    rw [mem_stabilizer_iff,ManyPower.fix_iff];simp
  rw [eq,ManyPower.product]

theorem same_tag [Finite G] (C : Subgroup G) [C.Normal] (v : Vertex G S) :
    (orbit C v).ncard = (orbit C (point v.1 1)).ncard := by
  obtain ⟨s,x,rfl⟩ := (show ∃ s x, point s x = v from ⟨v.1,pt_covers v⟩)
  have e : point s x = x⁻¹ • point s 1 := by rw [point_right,inv_inv,one_mul]
  change (orbit C (point s x)).ncard = (orbit C (point s 1)).ncard
  rw [e,← normal_orbit]
  exact Set.ncard_image_of_injective _ (fun _ _ h => smul_left_cancel x⁻¹ h)

theorem right_aligned [Finite G] (good : aligned_tags S) :
    ManyPower.Aligned (⊥ : Subgroup G) (Vertex G S) := by
  intro C ch _ x y
  rw [same_tag C x,same_tag C y]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(C ⊓ Subgroup.zpowers (x.1:G))))
  rw [at_one,good C ch x.1 y.1,at_one]

theorem system [Finite G] [Nontrivial S] (hc : (gGraph G S).Connected)
    (cycle : σ.IsCycleOn Set.univ) :
    System G (ManyPower.arcs σ) (fun v => v.1) σ := by
  refine ⟨fun s => ⟨point s 1,rfl⟩,ManyPower.orientation hc σ cycle,?_,
    fun _ _ => rfl,fun {_ _} e => e.2.symm,?_⟩
  · intro g _ _ e
    exact ⟨ManyPower.right_stable g e.1,e.2⟩
  · rintro a b u v ⟨⟨_,x,hx,kx⟩,ab⟩ ⟨⟨_,y,hy,ky⟩,uv⟩ eq
    have e : b.1 = v.1 := ab.symm.trans ((congrArg σ eq).trans uv)
    have move : x*(y⁻¹*x)⁻¹ = y := by group
    exact ⟨y⁻¹*x,right_of_tag hx hy eq move,right_of_tag kx ky e move⟩


end
end Gillibert.General.Rotation
end

section
/-! # Prime parts of pairs of cyclic subgroups -/
namespace Gillibert.General.Rotation
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionNilPerm {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {σ : Equiv.Perm S} {p : ℕ}

def interchange (p : ℕ) (s t : S) : Prop :=
  ∀ x ∈ Subgroup.zpowers (s:G), ∀ y ∈ Subgroup.zpowers (t:G),
    (∃ i : ℕ, x^(p^i) = 1) → (∃ i : ℕ, y^(p^i) = 1) →
    x*y ∈ (Subgroup.zpowers (t:G) : Set G) * (Subgroup.zpowers (s:G) : Set G)

theorem interchange_of_coprime (hp : p.Prime) (s t : S) (cop : ¬ p ∣ orderOf (s:G)) :
    interchange p s t := by
  rintro x hx y hy ⟨i,pow⟩ _
  have div := (Subgroup.zpowers (s:G)).orderOf_dvd_natCard hx
  rw [Nat.card_zpowers] at div
  have one : x = 1 := by
    have e := pow_gcd_eq_one.mpr ⟨pow,orderOf_dvd_iff_pow_eq_one.mp div⟩
    rw [((hp.coprime_iff_not_dvd.mpr cop).pow_left i).gcd_eq_one,pow_one] at e
    exact e
  rw [one,one_mul]
  exact ⟨y,hy,1,Subgroup.one_mem _,mul_one _⟩

theorem point_possible (s : S) (ne : σ s ≠ s)
    (good : interchange p s (σ s)) (x : G) :
    Possible G (ManyPower.arcs σ) p (point s x) (point (σ s) x) := by
  refine ⟨⟨adj_pt _ _ _ ne.symm,rfl⟩,?_⟩
  rintro g h ⟨i,pow⟩ ⟨j,pow'⟩ gx hx
  refine ⟨?_,rfl⟩
  rw [point_right,point_right,Core.adj_product]
  have first : x*g⁻¹*x⁻¹ ∈ Subgroup.zpowers (s:G) := by
    simpa [mul_assoc] using (Subgroup.zpowers (s:G)).inv_mem ((ManyPower.fix_iff _ _ _).mp gx)
  have last := (ManyPower.fix_iff _ _ _).mp hx
  have m := good _ first _ last
    ⟨i,by rw [conj_pow,inv_pow,pow,inv_one,mul_one,mul_inv_cancel]⟩
    ⟨j,by rw [conj_pow,pow',mul_one,mul_inv_cancel]⟩
  exact ⟨ne.symm,by simpa [mul_assoc] using m⟩

theorem small_of_pairs [Finite G] [Nontrivial S] (hc : (gGraph G S).Connected)
    (cycle : σ.IsCycleOn Set.univ)
    (low : ∀ p : ℕ, p.Prime → p < Nat.card S →
      ∃ b : S, ∀ s : S, s ≠ b → interchange p s (σ s)) :
    Small G (ManyPower.arcs σ) (Nat.card S) := by
  intro p hp small u v
  obtain ⟨b,hb⟩ := low p hp small
  refine Core.at_witness (EqvGen (Possible G (ManyPower.arcs σ) p) u) ?_ hc u v (.refl u)
  intro x
  apply Core.ignore_one cycle b
  intro s ne
  have step := point_possible s (cycle.apply_ne Set.nontrivial_univ (Set.mem_univ _))
    (hb s ne) x
  exact ⟨fun h => .trans _ _ _ h (.rel _ _ step),
    fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ step))⟩


end
end Gillibert.General.Rotation
end

section
/-! # Hamiltonian paths from a nilpotent action with compatible stabilizers -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionNilResult {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] {S : Set G} [Nontrivial S]

theorem nil_aligned (hc : (gGraph G S).Connected)
    (align : Rotation.aligned_tags S) (σ : Equiv.Perm S)
    (cycle : σ.IsCycleOn Set.univ)
    (low : ∀ p : ℕ, p.Prime → p < Nat.card S →
      ∃ b : S, ∀ s : S, s ≠ b → Rotation.interchange p s (σ s)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have h := Rotation.nil_tour (Rotation.system hc cycle) cycle
    (Rotation.right_aligned align) (Rotation.small_of_pairs hc cycle low)
  exact (h.mono (R := (gGraph G S).Adj) (fun _ _ e => e.1)).path
    (point (Classical.arbitrary S) 1)

theorem nil_large (hc : (gGraph G S).Connected)
    (align : Rotation.aligned_tags S)
    (least : ∀ (s : S) (p : ℕ), p.Prime → p ∣ orderOf (s:G) → Nat.card S ≤ p) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact nil_aligned hc align σ cyc (fun p hp small =>
    ⟨Classical.arbitrary S,fun s _ => Rotation.interchange_of_coprime hp s _
      (fun h => small.not_ge (least s p hp h))⟩)

theorem nil_auto (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (a : S) (least : ∀ p : ℕ, p.Prime → p ∣ orderOf (a:G) → Nat.card S ≤ p)
    (aut : ∀ s t : S, ∃ f : MulAut G, ∀ x : G,
      x ∈ Subgroup.zpowers (s:G) ↔ f x ∈ Subgroup.zpowers (t:G)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian :=
  nil_large hc (Rotation.aligned_auto aut) (fun s p hp div =>
    least p hp (by rwa [equal_orders vt a s]))



end
end Gillibert.General
end

section
/-! # Reducing to all Hall quotients of prime power order

The ambient graph is retained when proving facts about each quotient.
This allows the same original automorphisms to be used for every prime.
-/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G X Y : Type} [Group G] [MulAction G V] [MulAction G X]
    {l : V → X} {P Q : Subgroup G} {R : V → V → Prop}

def towers (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop :=
  ∀ (K : Subgroup G), (Nat.card K).Coprime K.index →
    ∀ p n : ℕ, p.Prime → K.index = p^n →
    ∀ (Z : Type) (q : V → Z), Function.Surjective q →
    (∀ v w, q v = q w ↔ v ∈ orbit K w) → Tour (imageRel q R)

theorem top_tower {p n : ℕ} (hp : p.Prime) (card : Nat.card G = p^n)
    (all : towers G R) : Tour R := by
  have cop : (Nat.card ↥(⊥ : Subgroup G)).Coprime (⊥ : Subgroup G).index := by simp
  have size : (⊥ : Subgroup G).index = p^n := by rwa [Subgroup.index_bot]
  have h := all ⊥ cop p n hp size V id Function.surjective_id (by
    intro x y
    constructor
    · intro e;change x = y at e;subst x;exact mem_orbit_self _
    · rintro ⟨g,rfl⟩
      change g.val • y = y
      rw [Subgroup.mem_bot.mp g.property,one_smul])
  refine h.mono ?_
  rintro _ _ ⟨a,b,rfl,rfl,ab⟩
  exact ab

def join (D : Subgroup P) (Q : Subgroup G) := D.map P.subtype ⊔ Q

theorem mem_join [Q.Normal] (D : Subgroup P) (x : G) :
    x ∈ join D Q ↔ ∃ (d : D) (q : Q), (d.val.val*q.val) = x := by
  rw [join,Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨d,hd,rfl⟩ := Subgroup.mem_map.mp hu
    exact ⟨⟨d,hd⟩,⟨v,hv⟩,rfl⟩
  · rintro ⟨d,q,rfl⟩
    exact ⟨_,Subgroup.mem_map_of_mem _ d.property,_,q.property,rfl⟩

theorem card_join [Q.Normal] (cmp : P.IsComplement' Q) (D : Subgroup P) :
    Nat.card ↥(join D Q) = Nat.card D * Nat.card Q := by
  let f (z : D × Q) : join D Q :=
    ⟨_,(mem_join D _).mpr ⟨z.1,z.2,rfl⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨?_,?_⟩
    · intro a b eq
      have e : (a.1.val,a.2) = (b.1.val,b.2) :=
        (Subgroup.isComplement_iff_bijective P Q).mp cmp |>.1 (congrArg Subtype.val eq)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : P × Q => z.2) e)
    · intro x
      obtain ⟨d,q,h⟩ := (mem_join _ _).mp x.property
      exact ⟨(d,q),Subtype.ext h⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod]

theorem index_join [Finite G] [Q.Normal] (cmp : P.IsComplement' Q)
    (D : Subgroup P) : (join D Q).index = D.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(join D Q)))
  rw [Subgroup.index_mul_card,card_join cmp,← mul_assoc,Subgroup.index_mul_card,cmp.card_mul_card]

theorem project_towers [Finite G] [Q.Normal] (cmp : P.IsComplement' Q)
    (cop : (Nat.card P).Coprime (Nat.card Q)) (lp : Projection Q l)
    (all : towers G R) : towers P (imageRel l R) := by
  intro D dc p n hp order Z q surj fiber
  have co : (Nat.card ↥(join D Q)).Coprime (join D Q).index := by
    rw [card_join cmp,index_join cmp]
    exact dc.mul_left (cop.symm.of_dvd_right D.index_dvd_card)
  have link (a b : V) : (q ∘ l) a = (q ∘ l) b ↔ a ∈ orbit (join D Q) b := by
    rw [Function.comp_apply,Function.comp_apply,fiber]
    constructor
    · rintro ⟨d,hd⟩
      have m : l a = l (d.val.val • b) := hd.symm.trans (lp.act _ _).symm
      obtain ⟨z,hz⟩ := (lp.fibers _ _).mp m
      have mem : z.val*d.val.val ∈ join D Q :=
        (join D Q).mul_mem ((show Q ≤ join D Q from le_sup_right) z.property)
          ((show D.map P.subtype ≤ join D Q from le_sup_left) (Subgroup.mem_map_of_mem _ d.property))
      refine ⟨⟨_,mem⟩,?_⟩
      change (z.val*d.val.val) • b = a
      rw [mul_smul];exact hz
    · rintro ⟨g,rfl⟩
      obtain ⟨d,z,hg⟩ := (mem_join _ _).mp g.property
      refine ⟨d,?_⟩
      change d.val.val • l b = l (g.val • b)
      rw [← hg,Incidence.proj_action lp d.val z]
      rfl
  have tour := all _ co p n hp ((index_join cmp D).trans order)
    Z (q ∘ l) (surj.comp lp.onto) link
  refine tour.mono ?_
  rintro _ _ ⟨a,b,rfl,rfl,ab⟩
  exact ⟨l a,l b,rfl,rfl,a,b,rfl,rfl,ab⟩


end
end Gillibert.General.Rotation
end

section
/-! # Reassembling the prime-power quotients -/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

section
variable {V G I X Y : Type} [Group G] [MulAction G V] [MulAction G X] [MulAction G Y]
    {l : V → X} {r : V → Y} {P Q : Subgroup G} {R : V → V → Prop}
    {c : V → I} {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    {U : X → X → Prop} {T : Y → Y → Prop}

theorem Pair.flip (h : Pair R U T d e l r) : Pair R T U e d r l where
  compatible a := (h.compatible a).symm
  injective := by
    intro x y he
    exact h.injective (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  mix y x t := by obtain ⟨v,a,b⟩ := h.mix x y t.symm;exact ⟨v,b,a⟩
  arcs a b := (h.arcs a b).trans and_comm

theorem sizes (h : Pair R U T d e l r) (sys : System G R c σ)
    (left : System P U d σ) (right : System Q T e σ)
    (ld : ∀ a, d (l a) = c a) (re : ∀ a, e (r a) = c a) (v : V) :
    (orbit (⊤ : Subgroup G) v).ncard =
      (stabilizer P (l v)).index * (stabilizer Q (r v)).index := by
  let f := fun a => (l a,r a)
  have eq : f '' {a | c a = c v} =
      {x | d x = d (l v)} ×ˢ {y | e y = e (r v)} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨a,ha,t⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      exact ⟨(ld a).trans (ha.trans (ld v).symm),(re a).trans (ha.trans (re v).symm)⟩
    · rintro ⟨i,j⟩
      obtain ⟨a,hx,hy⟩ := h.mix x y (i.trans ((h.compatible v).trans j.symm))
      exact ⟨a,(ld a).symm.trans ((congrArg d hx).trans (i.trans (ld v))),Prod.ext hx hy⟩
  rw [sys.top_orbit,← Set.ncard_image_of_injective _ h.injective,eq,Set.ncard_prod,
    ← left.orbit_eq,← right.orbit_eq,orbit_card,orbit_card]

theorem uniform (h : Pair R U T d e l r) (sys : System G R c σ)
    (left : System P U d σ) (right : System Q T e σ)
    (ld : ∀ a, d (l a) = c a) (re : ∀ a, e (r a) = c a)
    (onto : Function.Surjective l) (cop : (Nat.card P).Coprime (Nat.card Q))
    (unif : ManyPower.Uniform (⊤ : Subgroup G) V) :
    ManyPower.Uniform (⊤ : Subgroup P) X := by
  intro x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  rw [left.top_orbit,left.top_orbit,← left.orbit_eq,← left.orbit_eq,orbit_card,orbit_card]
  have eq := unif a b
  rw [sizes h sys left right ld re,sizes h sys left right ld re] at eq
  have co (u v : V) := cop.of_dvd (stabilizer P (l u)).index_dvd_card
    (stabilizer Q (r v)).index_dvd_card
  exact Nat.dvd_antisymm
    ((co a b).dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_right _ _))
    ((co b a).dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right _ _))

end

theorem merge {V G I : Type} [Group G] [MulAction G V] [Finite V] [Finite G]
    [Finite I] [Group.IsNilpotent G] {R : V → V → Prop}
    {c : V → I} {σ : Equiv.Perm I} (sys : System G R c σ)
    (cycle : σ.IsCycleOn Set.univ) (unif : ManyPower.Uniform (⊤ : Subgroup G) V)
    (all : towers G R) : Tour R := by
  rcases split_nilpotent G with ⟨p,n,hp,size⟩|⟨P,Q,pn,qn,cmp,cop,lt,lt'⟩
  · exact top_tower hp size all
  obtain ⟨X,actX,l,lp⟩ := exists_projection V Q
  obtain ⟨Y,actY,r,rp⟩ := exists_projection V P
  have : Finite X := Finite.of_surjective l lp.onto
  have : Finite Y := Finite.of_surjective r rp.onto
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp cop lp rp hd he
  have ul := uniform pair sys left right hd he lp.onto cop unif
  have ur := uniform pair.flip sys right left he hd rp.onto cop.symm unif
  exact synchronize left right pair cycle cop ul ur
    (merge left cycle ul (project_towers cmp cop lp all))
    (merge right cycle ur (project_towers cmp.symm cop.symm rp all))
termination_by Nat.card G
decreasing_by
  · exact lt
  · exact lt'


end
end Gillibert.General.Rotation
end

section
/-! # Directed neighborhoods in the factors

Generalize the neighborhood and overlap calculations in Two.Incidence
and Two.Tensor to a cyclic list of colors.
-/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {V G I X Y : Type} [Group G] [MulAction G V]
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {c : V → I} {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    {U : X → X → Prop} {T : Y → Y → Prop}

def rev (R : V → V → Prop) (x y : V) := R y x

def rev_iso (f : R ≃r R) : rev R ≃r rev R where
  toEquiv := f.toEquiv
  map_rel_iff' := f.map_rel_iff

theorem rev_vt (vt : VT R) : VT (rev R) := by
  intro x y
  obtain ⟨f,h⟩ := vt x y
  exact ⟨rev_iso f,h⟩

theorem System.reverse (h : System G R c σ) : System G (rev R) c σ⁻¹ := by
  refine ⟨h.onto,⟨h.base.back,h.base.out,?_⟩,fun g => h.stable g,h.keep,?_,?_⟩
  · intro x y
    exact equiv_of_arcs id (fun {_ _} a => .symm _ _ (.rel _ _ a)) (h.base.linked x y)
  · intro a b e
    simpa only [Equiv.Perm.coe_inv,Equiv.symm_apply_apply] using
      (congrArg σ.symm (h.next e)).symm
  · intro a b x y ab xy col
    obtain ⟨g,u,v⟩ := h.action ab xy
      (σ.injective ((h.next ab).symm.trans (col.trans (h.next xy))))
    exact ⟨g,v,u⟩

theorem Pair.reverse (h : Pair R U T d e l r) : Pair (rev R) (rev U) (rev T) d e l r :=
  ⟨h.compatible,h.injective,h.mix,fun a b => h.arcs b a⟩

theorem System.act (h : System G R c σ) (g : G) : ∀ {a b}, R (g • a) (g • b) ↔ R a b :=
  fun {_ _} => ⟨fun e => by simpa using h.stable g⁻¹ e,h.stable g⟩

def System.iso (h : System G R c σ) (g : G) : R ≃r R where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := h.act g

theorem System.nb_smul (h : System G R c σ) (g : G) (v : V) :
    nb R (g • v) = g • nb R v := by
  ext x
  constructor
  · intro e
    refine Set.mem_smul_set.mpr ⟨g⁻¹ • x,?_,smul_inv_smul _ _⟩
    change R v _
    exact (h.act g).mp (by rwa [smul_inv_smul])
  · intro e
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp e
    exact h.stable _ hy

theorem System.nb_orbit (h : System G R c σ) {x y : V} (xy : R x y) :
    nb R x = orbit (stabilizer G x) y := by
  ext z
  constructor
  · intro t
    obtain ⟨g,a,b⟩ := h.action xy t rfl
    exact ⟨⟨g,a⟩,b⟩
  · rintro ⟨g,rfl⟩
    have fix : (g:G) • x = x := g.2
    have m := h.stable g.1 xy
    rw [fix] at m
    exact m

theorem System.stab_dvd (h : System G R c σ) (x : V) :
    deg R x ∣ Nat.card (stabilizer G x) := by
  obtain ⟨_,e⟩ := h.base.out x
  rw [deg,h.nb_orbit e,orbit_card]
  exact Subgroup.index_dvd_card _

theorem System.deg_dvd (h : System G R c σ) (x : V) : deg R x ∣ Nat.card G :=
  (h.stab_dvd x).trans (stabilizer G x).card_subgroup_dvd_card

theorem System.deg_eq (h : System G R c σ) {x y : V} (e : c x = c y) :
    deg R x = deg R y := by
  obtain ⟨g,rfl⟩ := (show y ∈ orbit G x by rw [h.orbit_eq];exact e.symm)
  exact (deg_map (h.iso g) x).symm

theorem System.overlap_color [Finite V] (h : System G R c σ)
    {x y : V} (pos : 0 < overlap R x y) : c x = c y := by
  obtain ⟨z,hx,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  exact σ.injective ((h.next hx).symm.trans (h.next hy))

theorem System.deg_pos [Finite V] (h : System G R c σ) (x : V) : 0 < deg R x :=
  (Set.ncard_pos (Set.toFinite _)).mpr (h.base.out x)

theorem System.overlap_eq [Finite V] (h : System G R c σ)
    {x y : V} (eq : overlap R x y = deg R x) : nb R x = nb R y := by
  have same := h.overlap_color (eq.symm ▸ h.deg_pos x)
  have incl : nb R x ∩ nb R y = nb R x :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left eq.ge
  exact Set.eq_of_subset_of_ncard_le
    (by rw [← incl];exact Set.inter_subset_right) (h.deg_eq same).ge

variable {P Q : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]

structure Product (P Q : Type) [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    (R : V → V → Prop) (U : X → X → Prop) (T : Y → Y → Prop) (d : X → I) (e : Y → I)
    (l : V → X) (r : V → Y) (σ : Equiv.Perm I) : Prop extends Pair R U T d e l r where
  left : System P U d σ
  right : System Q T e σ
  cop : (Nat.card P).Coprime (Nat.card Q)
  onto : Function.Surjective l

theorem Product.reverse (h : Product P Q R U T d e l r σ) :
    Product P Q (rev R) (rev U) (rev T) d e l r σ⁻¹ :=
  ⟨h.toPair.reverse,h.left.reverse,h.right.reverse,h.cop,h.onto⟩

theorem Product.overlap_mul (h : Product P Q R U T d e l r σ) (a b : V) :
    overlap R a b = overlap U (l a) (l b) * overlap T (r a) (r b) := by
  have m : (fun v => (l v,r v)) '' (nb R a ∩ nb R b) =
      (nb U (l a) ∩ nb U (l b)) ×ˢ (nb T (r a) ∩ nb T (r b)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨v,⟨av,bv⟩,eq⟩
      change (l v,r v) = (x,y) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨i,j⟩ := (h.arcs _ _).mp av
      obtain ⟨k,w⟩ := (h.arcs _ _).mp bv
      exact ⟨⟨i,k⟩,⟨j,w⟩⟩
    · rintro ⟨⟨i,k⟩,⟨j,w⟩⟩
      obtain ⟨v,rfl,rfl⟩ := h.mix x y
        ((h.left.next i).trans ((congrArg σ (h.compatible a)).trans (h.right.next j).symm))
      exact ⟨v,⟨(h.arcs _ _).mpr ⟨i,j⟩,(h.arcs _ _).mpr ⟨k,w⟩⟩,rfl⟩
  unfold overlap
  rw [← Set.ncard_image_of_injective _ h.injective,m,Set.ncard_prod]

theorem Product.deg_mul (h : Product P Q R U T d e l r σ) (v : V) :
    deg R v = deg U (l v) * deg T (r v) := by
  simpa only [overlap_self] using h.overlap_mul v v

theorem Product.deg_left_eq (h : Product P Q R U T d e l r σ) (f : R ≃r R) (a : V) :
    deg U (l (f a)) = deg U (l a) := by
  have cop (x y : V) : (deg U (l x)).Coprime (deg T (r y)) :=
    h.cop.of_dvd (h.left.deg_dvd _) (h.right.deg_dvd _)
  have t := deg_map f a
  rw [h.deg_mul,h.deg_mul] at t
  exact Nat.dvd_antisymm
    ((cop (f a) a).dvd_of_dvd_mul_right (by rw [← t]; exact dvd_mul_right _ _))
    ((cop a (f a)).dvd_of_dvd_mul_right (by rw [t]; exact dvd_mul_right _ _))

end
end Gillibert.General.Rotation
end

section
/-! # Recognition of a single common-neighbor step

Use the overlap method of Two.Intrinsic on one directed pair of colors.
Unlike a two-color graph, the graph between this pair need not be connected.
-/
namespace Gillibert.General.Rotation.Product
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V I X Y P Q : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    {U : X → X → Prop} {T : Y → Y → Prop}
    [Finite X] [Finite Y]

theorem atomic_pure (h : Product P Q R U T d e l r σ)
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

theorem right_step_eq (h : Product P Q R U T d e l r σ)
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

theorem common_image [Finite V] (h : Product P Q R U T d e l r σ) (f : R ≃r R)
    (a b : V) (eq : l a = l b) (pos : 0 < overlap R a b) :
    nb U (l (f a)) = nb U (l (f b)) := by
  by_cases atomic : Atomic R a b
  · apply h.right_step_eq
    refine ⟨⟨by rwa [overlap_map],?_⟩,?_⟩
    · rintro ⟨v,lx,ly⟩
      obtain ⟨w,rfl⟩ := f.surjective v
      rw [overlap_map,overlap_map] at lx ly
      exact atomic.2 ⟨w,lx,ly⟩
    · rw [h.deg_left_eq,overlap_map,h.overlap_mul,← eq,overlap_self]
      exact dvd_mul_right _ _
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
  exact (h.common_image f a w wx.symm (pos.trans aw)).trans
    (h.common_image f w b (wx.trans eq) (pos.trans wb))
termination_by Nat.card V - overlap R a b
decreasing_by
  · have le : overlap R a w ≤ Nat.card V :=
      (Set.ncard_mono (Set.subset_univ _)).trans_eq (Set.ncard_univ V)
    omega
  · have le : overlap R w b ≤ Nat.card V :=
      (Set.ncard_mono (Set.subset_univ _)).trans_eq (Set.ncard_univ V)
    omega


end
end Gillibert.General.Rotation.Product
end

section
/-! # A single pair of twins forces complete components

For prime degree a nontrivial twin class in the incoming neighbors of
a vertex is the whole neighborhood. Divisibility of overlap sizes in
the product then transfers this property to all colors.
-/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {V G I X Y : Type} [Group G] [MulAction G V]
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {c : V → I} {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    {U : X → X → Prop} {T : Y → Y → Prop}

def Closed (R : V → V → Prop) : Prop := ∀ x y, R x y → Exchange R x y

theorem Closed.rev (h : Closed (rev R)) : Closed R := by
  intro x y xy
  exact ⟨xy,fun z w xw zy => (h y x xy).2 w z zy xw⟩

theorem Closed.tour [Finite V] [Finite G] [Finite I] [Nonempty I]
    (closed : Closed R) (sys : System G R c σ)
    (unif : ManyPower.Uniform (⊤ : Subgroup G) V) : Tour R := by
  apply switch _ (perm sys unif)
  intro x y
  exact equiv_of_arcs id (fun {_ _} a => .rel _ _ (closed _ _ a)) (sys.base.linked x y)

theorem index_step [Finite G] (A B : Subgroup G) (lt : A < B)
    (order : A.index = 1 ∨ A.index.Prime) : B = ⊤ := by
  have div := Subgroup.index_dvd_of_le lt.le
  apply Subgroup.index_eq_one.mp
  rcases order with e|pr
  · rw [e] at div; exact Nat.eq_one_of_dvd_one div
  rcases (Nat.dvd_prime pr).mp div with h|h
  · exact h
  have pos : 0 < A.index := pr.pos
  have card : Nat.card A = Nat.card B :=
    Nat.eq_of_mul_eq_mul_left pos (by rw [A.index_mul_card,← h,B.index_mul_card])
  exact (lt.ne (Subgroup.eq_of_le_of_card_ge lt.le card.ge)).elim

theorem System.collapse [Finite G] (sys : System G R c σ) {x z : V}
    (ne : x ≠ z) (twins : nb R x = nb R z)
    (prime : ∀ y, deg (rev R) y = 1 ∨ (deg (rev R) y).Prime)
    (y a : V) (xy : R x y) (ay : R a y) : nb R x = nb R a := by
  let L := stabilizer G y
  let A := stabilizer L x
  let B := stabilizer L (nb R x)
  have size := prime y
  rw [deg,sys.reverse.nb_orbit (show rev R y x from xy),orbit_card] at size
  have sub : A ≤ B := by
    intro g hg
    change g.val • nb R x = nb R x
    rw [← sys.nb_smul,show g.val • x = x from hg]
  have lt : A < B := by
    refine lt_iff_le_not_ge.mpr ⟨sub,?_⟩
    intro le
    have zy : y ∈ nb R z := twins ▸ (show y ∈ nb R x from xy)
    obtain ⟨g,gy,gx⟩ := sys.reverse.action (show rev R y x from xy) zy rfl
    have inside : (⟨g,gy⟩ : L) ∈ B := by
      change g • nb R x = nb R x
      rw [← sys.nb_smul,gx,twins]
    exact ne ((show g • x = x from le inside).symm.trans gx)
  have top := index_step A B lt size
  obtain ⟨g,gy,gx⟩ := sys.reverse.action (show rev R y x from xy) ay rfl
  have inside : (⟨g,gy⟩ : L) ∈ B := by rw [top];trivial
  have e : g • nb R x = nb R x := inside
  rw [← sys.nb_smul,gx] at e
  exact e.symm

variable {P Q : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    [Finite P] [Finite X]

theorem Product.dichotomy (h : Product P Q R U T d e l r σ) (vt : VT R)
    (prime : ∀ y, deg (rev U) y = 1 ∨ (deg (rev U) y).Prime) :
    Function.Injective (nb U) ∨ Closed U := by
  by_cases inj : Function.Injective (nb U)
  · exact Or.inl inj
  right
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨x,z,twins,ne⟩ := inj
  obtain ⟨a,rfl⟩ := h.onto x
  have all (v : V) : deg U (l a) ∣ overlap R a v := by
    rw [h.overlap_mul]
    by_cases zero : overlap U (l a) (l v) = 0
    · simp [zero]
    obtain ⟨y,xy,vy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero zero)
    have eq := h.left.collapse ne twins prime y (l v) xy vy
    have val : overlap U (l a) (l v) = deg U (l a) := by
      unfold overlap;rw [← eq,Set.inter_self];rfl
    rw [val]
    exact dvd_mul_right _ _
  have div (b v : V) : deg U (l b) ∣ overlap R b v := by
    obtain ⟨f,rfl⟩ := vt a b
    obtain ⟨w,rfl⟩ := f.surjective v
    rw [h.deg_left_eq,overlap_map]
    exact all w
  intro x y xy
  refine ⟨xy,?_⟩
  intro z w xw zy
  obtain ⟨b,rfl⟩ := h.onto x
  have pos : 0 < overlap U (l b) z :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,xy,zy⟩
  obtain ⟨v,hv,kv⟩ := h.mix z (r b)
    ((h.left.overlap_color pos).symm.trans (h.compatible b))
  have dvd := div b v
  rw [h.overlap_mul,hv,kv,overlap_self] at dvd
  have cop := h.cop.of_dvd (h.left.deg_dvd (l b)) (h.right.deg_dvd (r b))
  have eq := h.left.overlap_eq (le_antisymm (overlap_le _ _ _)
    (Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_right dvd)))
  change w ∈ nb U z
  exact eq ▸ (show w ∈ nb U (l b) from xw)


end
end Gillibert.General.Rotation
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
  point (tagMap f v.1) (f (pt_covers v).choose)

theorem point_image_iff (ker : f.ker ≤ common S) (s : S) (x y : G) :
    point (tagMap f s) (f x) = point (tagMap f s) (f y) ↔ point s x = point s y := by
  rw [pt_eq, pt_eq, ← map_inv, ← map_mul]
  exact image_zpowers _ _ (ker.trans (common_le s))

theorem vertexMap_point (ker : f.ker ≤ common S) (s : S) (x : G) :
    vertexMap f (point s x) = point (tagMap f s) (f x) :=
  (point_image_iff ker _ _ _).mpr (pt_covers (point s x)).choose_spec

theorem vertex_as_point (v : Vertex G S) : ∃ s : S, ∃ x, point s x = v := ⟨v.1,pt_covers v⟩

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

variable {G H : Type} [Group G] [Group H] {S : Set G} {f : G →* H}

theorem powers_eq_of_image_eq (ker : f.ker ≤ common S) (s t : S)
    (h : f s = f t) :
    Subgroup.zpowers (s : G) = Subgroup.zpowers (t : G) := by
  ext x
  rw [← image_zpowers _ _ (ker.trans (common_le s)),
    ← image_zpowers _ _ (ker.trans (common_le t)), h]

theorem injOn_tags (ker : f.ker ≤ common S)
    (distinct : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) : Set.InjOn f S := by
  intro a ha b hb h
  exact congrArg Subtype.val (distinct (powers_eq_of_image_eq ker ⟨a,ha⟩ ⟨b,hb⟩ h))

/-- Quotient transfer when tags stay distinct. The graph on their image has trivial common core. -/
theorem reduced_transfer (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ker : f.ker = common S)
    (surj : Function.Surjective f) (inj : Set.InjOn f S)
    (solve : (gGraph H (f '' S)).Connected → IsVertexTransitive (gGraph H (f '' S)) →
      common (f '' S) = ⊥ →
      ∃ (u v : Vertex H (f '' S)) (p : (gGraph H (f '' S)).Walk u v), p.IsHamiltonian) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let e := imageIso ker.le surj inj
  exact trace_transport e.symm (solve (e.connected_iff.mp hc)
    (vt_transport e vt) (common_image_bot surj ker))

theorem common_two_eq (s t : S) (all : ∀ u : S, u = s ∨ u = t) :
    common S = Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) := by
  refine le_antisymm (le_inf (common_le s) (common_le t)) ?_
  apply le_iInf
  intro u
  rcases all u with h|h
  · rw [h]; exact inf_le_left
  · rw [h]; exact inf_le_right

/-- The non-complete two-tag case reduces to edge-regular cyclic stabilizers. -/
def DisjointPairs : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ u : S, u = s ∨ u = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem path_of_disjoint_pairs [Finite G] (solve : DisjointPairs)
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (hne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := common_normal hc
  let q := QuotientGroup.mk' (common S)
  have ker : q.ker = common S := QuotientGroup.ker_mk' _
  by_cases same : q s = q t
  · have eq := powers_eq_of_image_eq ker.le s t same
    exact Core.path_of_two_permuting hc vt s t hne all (by rw [eq])
  have inj : Set.InjOn q S := by
    intro x hx y hy h
    have hu := all (⟨x,hx⟩ : S)
    have hv := all (⟨y,hy⟩ : S)
    change q (⟨x,hx⟩ : S).val = q (⟨y,hy⟩ : S).val at h
    rcases hu with hs|hs <;> rcases hv with ht|ht <;> rw [hs,ht] at h
    · exact congrArg Subtype.val (hs.trans ht.symm)
    · exact (same h).elim
    · exact (same h.symm).elim
    · exact congrArg Subtype.val (hs.trans ht.symm)
  apply reduced_transfer hc vt ker (QuotientGroup.mk'_surjective _) inj
  intro hc' vt' bot
  let u := tagMap q s
  let v := tagMap q t
  have ne : u ≠ v := fun e => same (congrArg Subtype.val e)
  have all' : ∀ a : q '' S, a = u ∨ a = v := by
    rintro ⟨_,x,hx,rfl⟩
    rcases all ⟨x,hx⟩ with e|e
    · exact Or.inl (congrArg (tagMap q) e)
    · exact Or.inr (congrArg (tagMap q) e)
  rw [common_two_eq u v all'] at bot
  exact solve _ _ hc' vt' u v ne all' bot



end Gillibert.Two
end

section
/-! # The common core of a three-tag system

For three tags, regularity forces the orders of the pairwise intersections
to agree. Since each pair lies in a fixed cyclic subgroup, the intersections
themselves agree. Thus factoring out the common central subgroup makes
the underlying triple system linear. -/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def shell (a b : S) : Set (Vertex G S) :=
  Set.range fun x : Subgroup.zpowers (a : G) => point b x

theorem shell_size (a b : S) :
    Nat.card ↥(Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (b : G)) * (shell a b).ncard =
      orderOf (a : G) := by
  let A := Subgroup.zpowers (a : G)
  let B := Subgroup.zpowers (b : G)
  let K := A ⊓ B
  let r (v : shell a b) : A := v.property.choose
  have rep (v : shell a b) : point b (r v) = v.val := v.property.choose_spec
  let f (z : K × shell a b) : A := ⟨z.1.val * (r z.2).val,A.mul_mem z.1.property.1 (r z.2).2⟩
  have tag (z : K × shell a b) : point b (f z) = z.2.val := by
    rw [← rep z.2,eq_comm,pt_eq]
    change z.1.val * (r z.2).val * (r z.2).val⁻¹ ∈ B
    rw [mul_inv_cancel_right]
    exact z.1.property.2
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,v⟩ ⟨y,w⟩ h
      have eq : v = w := Subtype.ext ((tag (x,v)).symm.trans
        ((congrArg (fun z : A => point b z.val) h).trans (tag (y,w))))
      subst w
      exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val h))) rfl
    · intro x
      let v : shell a b := ⟨point b x,⟨x,rfl⟩⟩
      have hx : x.val * (r v).val⁻¹ ∈ K :=
        ⟨A.mul_mem x.property (A.inv_mem (r v).property),(pt_eq b _ _).mp (rep v)⟩
      exact ⟨(⟨_,hx⟩,v),Subtype.ext (inv_mul_cancel_right _ _)⟩
  have eq := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_prod] at eq
  exact eq.trans (Nat.card_zpowers _)

variable [Finite G]

theorem shell_swap (vt : IsVertexTransitive (gGraph G S)) (a b : S) :
    (shell a b).ncard = (shell b a).ncard := by
  have eq := shell_size b a
  rw [inf_comm] at eq
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((shell_size a b).trans ((equal_orders vt a b).trans eq.symm))

theorem shell_sum (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c) :
    ((gGraph G S).neighborSet (point a 1)).ncard = (shell a b).ncard + (shell a c).ncard := by
  have := finite_vertex (S := S)
  have incl (u : S) (hne : a ≠ u) : shell a u ⊆ (gGraph G S).neighborSet (point a 1) := by
    rintro _ ⟨x,rfl⟩
    have eq : point a 1 = point a x := (pt_eq _ _ _).mpr (by simp)
    rw [eq]
    exact adj_pt a u x hne
  have eq : (gGraph G S).neighborSet (point a 1) = shell a b ∪ shell a c := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (incl b ab) (incl c ac))
    intro v hv
    obtain ⟨hne,x,hx,hv⟩ := (adj_iff_points _ _).mp hv
    have h : x ∈ Subgroup.zpowers (a : G) := by
      have h := (pt_eq a 1 x).mp hx.symm
      simpa using h
    rcases all v.1 with h'|h'|h'
    · exact (hne h'.symm).elim
    · exact Or.inl ⟨⟨x,h⟩,by rw [← h']; exact hv⟩
    · exact Or.inr ⟨⟨x,h⟩,by rw [← h']; exact hv⟩
  have dis : Disjoint (shell a b) (shell a c) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact bc (congrArg Sigma.fst h.symm)
  rw [eq,Set.ncard_union_eq dis]

theorem shell_same (vt : IsVertexTransitive (gGraph G S)) (a b c : S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (all : ∀ s : S, s = a ∨ s = b ∨ s = c) :
    (shell a b).ncard = (shell a c).ncard := by
  have e := shell_sum b a c ab.symm bc ac (by intro s; specialize all s; tauto)
  have f := shell_sum c a b ac.symm bc.symm ab (by intro s; specialize all s; tauto)
  rw [shell_swap vt b a] at e
  rw [shell_swap vt c a,shell_swap vt c b] at f
  obtain ⟨g,hg⟩ := vt (point b 1) (point c 1)
  have same := Nat.card_congr (g.mapNeighborSet (point b 1))
  rw [hg,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at same
  omega

end
end Gillibert.General.Tri
end

section
/-! # Reduction of three tags to disjoint cyclic subgroups -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

theorem unique_subgroup {A H K : Subgroup G} [IsCyclic A]
    (ha : H ≤ A) (ka : K ≤ A) (size : Nat.card H = Nat.card K) : H = K := by
  let _ := Fintype.ofFinite A
  let R := Finset.univ.filter (fun x : A => x ^ Nat.card K = 1)
  have incl (Q : Subgroup G) (h : Q ≤ A) (e : Nat.card Q = Nat.card K)
      (x : Q) : (⟨x.val,h x.property⟩ : A) ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext ?_⟩
    rw [← e]
    exact congrArg (fun q : Q => q.val) (pow_card_eq_one' (x := x))
  let f (z : K) : ↥R := ⟨_,incl K ka rfl z⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥R => z.val.val) h)
  have le : Nat.card ↥R ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective f inj) le⟩).2
  apply Subgroup.eq_of_le_of_card_ge _ size.ge
  intro x hx
  obtain ⟨y,hy⟩ := surj ⟨_,incl H ha size ⟨x,hx⟩⟩
  have eq : y.val = x := congrArg (fun z : ↥R => z.val.val) hy
  exact eq ▸ y.property

theorem third {T : Type} [Finite T] (three : Nat.card T = 3) (a b : T) (ab : a ≠ b) :
    ∃ c : T, a ≠ c ∧ b ≠ c ∧ ∀ s : T, s = a ∨ s = b ∨ s = c := by
  let _ := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at three
  have pair : ({a,b} : Finset T).card = 2 := by simp [ab]
  have h : ∃ c : T, c ∉ ({a,b} : Finset T) := by
    by_contra! h
    have := Finset.card_le_card (show Finset.univ ⊆ ({a,b} : Finset T) from fun i _ => h i)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨c,hc⟩ := h
  have all := Finset.eq_of_subset_of_card_le (Finset.subset_univ (insert c ({a,b} : Finset T)))
    (by rw [Finset.card_univ,Finset.card_insert_of_notMem hc,pair,three])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  refine ⟨c,Ne.symm hc.1,Ne.symm hc.2,?_⟩
  intro s
  have h := Finset.mem_univ s
  rw [← all] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  tauto

theorem intersection (vt : IsVertexTransitive (gGraph G S)) (three : Nat.card S = 3)
    (a b : S) (ab : a ≠ b) :
    Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (b : G) = common S := by
  obtain ⟨c,ac,bc,all⟩ := third three a b ab
  have eq := shell_size a c
  rw [← shell_same vt a b c ab ac bc all] at eq
  have : Nonempty (shell a b) := ⟨⟨point b 1,⟨1,rfl⟩⟩⟩
  have h := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(shell a b)))
    ((shell_size a b).trans eq.symm)
  have same := unique_subgroup inf_le_left inf_le_left h
  refine le_antisymm (le_iInf ?_) (le_inf (common_le a) (common_le b))
  intro t
  rcases all t with rfl|rfl|rfl
  · exact inf_le_left
  · exact inf_le_right
  · rw [same]
    exact inf_le_right

theorem reduced (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (T : Set H),
      Nat.card T = 3 ∧
      (∀ a b : T, a ≠ b → Subgroup.zpowers (a : H) ⊓ Subgroup.zpowers (b : H) = ⊥) ∧
      Nonempty (gGraph G S ≃g gGraph H T) := by
  have := common_normal hc
  let q := QuotientGroup.mk' (common S)
  have ker : q.ker = common S := QuotientGroup.ker_mk' _
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have qi := injOn_tags ker.le inj
  let e := imageIso ker.le surj qi
  have h : Nat.card (q '' S) = 3 := qi.ncard_image.trans three
  exact ⟨_,inferInstance,inferInstance,q '' S,h,
    fun a b ne => (intersection (vt_transport e vt) h a b ne).trans (common_image_bot surj ker),
    ⟨e⟩⟩


end
end Gillibert.General.Tri
end

section
/- A representative selection argument via uncrossing subspaces over F₂.
The labels may each have many possible linear constraints.  We choose one
per label, preserving an upper bound on the common nullity. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Space (V : Type) [AddCommGroup V] [Module Bit V] := Submodule Bit V

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
  (κ : E → I → Space V) (P : E → Set I)

/-- A label sees U if one of its possible constraints fails somewhere on U. -/
def seen (U : Space V) : Finset E :=
  univ.filter (fun e => ∃ i ∈ P e, ¬ U ≤ κ e i)

@[simp] theorem mem_seen {U : Space V} {e : E} :
    e ∈ seen κ P U ↔ ∃ i ∈ P e, ¬ U ≤ κ e i := by
  simp [seen]

theorem seen_mono {U W : Space V} (h : U ≤ W) : seen κ P U ⊆ seen κ P W := by
  intro e he
  obtain ⟨i,hi,hu⟩ := (mem_seen κ P).mp he
  exact (mem_seen κ P).mpr ⟨i,hi,fun hw => hu (h.trans hw)⟩

theorem seen_sup (U W : Space V) :
    seen κ P (U ⊔ W) = seen κ P U ∪ seen κ P W := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi,h⟩ := (mem_seen κ P).mp he
    rw [sup_le_iff,not_and_or] at h
    exact mem_union.mpr (h.imp (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩)
      (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩))
  · exact union_subset (seen_mono κ P le_sup_left) (seen_mono κ P le_sup_right)

def Bound (m : ℕ) : Prop := ∀ U : Space V, finrank Bit U ≤ (seen κ P U).card + m
def Tight (m : ℕ) (U : Space V) : Prop := finrank Bit U = (seen κ P U).card + m

variable [Finite V]

/-- At equality the intersection sees every label seen by both inputs. -/
theorem uncross {m : ℕ} (h : Bound κ P m) {U W : Space V}
    (hu : Tight κ P m U) (hw : Tight κ P m W) :
    Tight κ P m (U ⊔ W) ∧ Tight κ P m (U ⊓ W) ∧
    seen κ P (U ⊓ W) = seen κ P U ∩ seen κ P W := by
  have bi : seen κ P (U ⊓ W) ⊆ seen κ P U ∩ seen κ P W :=
    subset_inter (seen_mono κ P inf_le_left) (seen_mono κ P inf_le_right)
  have a := h (U ⊔ W)
  have b := h (U ⊓ W)
  have c := card_le_card bi
  have d := card_union_add_card_inter (seen κ P U) (seen κ P W)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← seen_sup] at d
  unfold Tight at *
  exact ⟨by omega,by omega,eq_of_subset_of_card_le bi (by omega)⟩

/-- It suffices to check a largest tight space for a worst possible deficit. -/
theorem bound_of_max (k : ℕ)
    (test : ∀ m U, Bound κ P m → Tight κ P m U →
      (∀ W, Tight κ P m W → W ≤ U) → m ≤ k) :
    Bound κ P k := by
  let d := fun U : Space V => finrank Bit U - (seen κ P U).card
  obtain ⟨U,hU⟩ := Finite.exists_max d
  let m := d U
  have hb : Bound κ P m := by
    intro W
    have := hU W
    change finrank Bit W - _ ≤ m at this
    omega
  by_cases hk : m ≤ k
  · exact fun W => le_trans (hb W) (Nat.add_le_add_left hk _)
  have hu : Tight κ P m U := by
    have e : m = finrank Bit U - (seen κ P U).card := rfl
    unfold Tight
    omega
  let T := {W : Space V // Tight κ P m W}
  have : Nonempty T := ⟨⟨U,hu⟩⟩
  obtain ⟨W,hw⟩ := Finite.exists_max (fun W : T => finrank Bit W.val)
  refine (hk (test m W.val hb W.property ?_)).elim
  intro A ha
  have hsup := (uncross κ P hb W.property ha).1
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W.val ≤ W.val ⊔ A)
    (hw ⟨_,hsup⟩)
  exact le_sup_right.trans heq.ge

/-- Fix one label without spoiling the bound. -/
theorem fix_label {m : ℕ} (h : Bound κ P m) (e : E) (he : (P e).Nonempty) :
    ∃ i ∈ P e, Bound κ (Function.update P e {i}) m := by
  have hchoose : ∃ i ∈ P e, ∀ U, Tight κ P m U → e ∈ seen κ P U → ¬ U ≤ κ e i := by
    let T := {U : Space V // Tight κ P m U ∧ e ∈ seen κ P U}
    by_cases hT : Nonempty T
    · obtain ⟨W,hw⟩ := Finite.exists_min (fun W : T => finrank Bit W.val)
      obtain ⟨i,hi,hwi⟩ := (mem_seen κ P).mp W.property.2
      refine ⟨i,hi,?_⟩
      intro U hu hu' hle
      obtain ⟨_,ha,hb⟩ := uncross κ P h W.property.1 hu
      have hh : e ∈ seen κ P (W.val ⊓ U) := hb.symm ▸ mem_inter.mpr ⟨W.property.2,hu'⟩
      have heq := Submodule.eq_of_le_of_finrank_le (inf_le_left : W.val ⊓ U ≤ W.val)
        (hw ⟨_,ha,hh⟩)
      exact hwi (heq.ge.trans (inf_le_right.trans hle))
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,fun U hu hu' => (hT ⟨⟨U,hu,hu'⟩⟩).elim⟩
  obtain ⟨i,hi,ht⟩ := hchoose
  refine ⟨i,hi,?_⟩
  intro U
  let R := seen κ (Function.update P e {i}) U
  have embed : ∀ a ∈ seen κ P U, a ≠ e → a ∈ R := by
    intro a ha hne
    unfold R
    rw [mem_seen,Function.update_of_ne hne]
    exact (mem_seen κ P).mp ha
  have bound := h U
  by_cases htight : Tight κ P m U
  · have sub : seen κ P U ⊆ R := by
      intro a ha
      by_cases hae : a = e
      · subst a
        unfold R
        rw [mem_seen,Function.update_self]
        exact ⟨i,rfl,ht U htight ha⟩
      · exact embed a ha hae
    exact le_trans bound (Nat.add_le_add_right (card_le_card sub) m)
  · have sub : seen κ P U ⊆ insert e R := by
      intro a ha
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (embed a ha)
    have hle := (card_le_card sub).trans (card_insert_le e R)
    unfold Tight at htight
    change finrank Bit U ≤ R.card + m
    omega

theorem select {m : ℕ} (h : Bound κ P m) (hne : ∀ e, (P e).Nonempty) :
    ∃ i : E → I, (∀ e, i e ∈ P e) ∧ finrank Bit (↥(⨅ e, κ e (i e) : Space V)) ≤ m := by
  have step : ∀ F : Finset E, ∃ Q : E → Set I,
      Bound κ Q m ∧ (∀ e, Q e ⊆ P e) ∧ (∀ e, (Q e).Nonempty) ∧
      ∀ e ∈ F, ∃ i, Q e = {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨P,h,fun _ => Set.Subset.rfl,hne,by simp⟩
    | @insert e F hmem ih =>
      obtain ⟨R,hr,hrs,hrn,hrf⟩ := ih
      obtain ⟨i,hi,hb⟩ := fix_label κ R hr e (hrn e)
      refine ⟨Function.update R e {i},hb,?_,?_,?_⟩
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_subset_iff.mpr (hrs e hi)
        · rw [Function.update_of_ne ha]
          exact hrs a
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_nonempty _
        · rw [Function.update_of_ne ha]
          exact hrn a
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨i,Function.update_self _ _ _⟩
        · have hne' : a ≠ e := fun h' => hmem (h' ▸ ha)
          rw [Function.update_of_ne hne']
          exact hrf a ha
  obtain ⟨Q,hb,hs,_,hf⟩ := step univ
  choose i hi using fun e => hf e (mem_univ _)
  refine ⟨i,fun e => hs e (by rw [hi]; exact rfl),?_⟩
  have empty : seen κ Q (⨅ e, κ e (i e)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨j,hj,hne'⟩ := (mem_seen κ Q).mp he
    rw [hi,Set.mem_singleton_iff] at hj
    exact hne' (hj.symm ▸ iInf_le _ e)
  simpa only [empty,card_empty,zero_add] using hb (⨅ e, κ e (i e))

end
end Gillibert.Clique
end

section
/- A representative is an edge between two points sharing a label,
chosen for one of two independent colors. We allow a loop. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev ChoiceEdge (A : Type) := Bool × A × A
abbrev Signals (A : Type) := A → Bool → Bit

variable {A E : Type}

def kernels (_ : E) (i : ChoiceEdge A) : Space (Signals A) where
  carrier := {f | f i.2.1 i.1 = f i.2.2 i.1}
  add_mem' := by
    intro f g hf hg
    change f _ _ + g _ _ = f _ _ + g _ _
    exact congrArg₂ (· + ·) hf hg
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    exact congrArg (c • ·) (show f i.2.1 i.1 = f i.2.2 i.1 from hf)

def admissible (H : E → A → Prop) (e : E) : Set (ChoiceEdge A) :=
  {i | H e i.2.1 ∧ H e i.2.2}

/-- A cut cannot avoid every chosen representative. -/
def Linked (l r : E → A) : Prop :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ x y, f x = f y

def Balanced [Fintype E] (l r : E → A) : Prop :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = 0

def LinkedBy (c : E → Bool) (l r : E → A) (b : Bool) : Prop :=
  ∀ f : A → Bit, (∀ e, c e = b → f (l e) = f (r e)) → ∀ x y, f x = f y

theorem linked_of_dim [Finite A] [Nonempty A] (p : E → ChoiceEdge A)
    (h : finrank Bit (↥(⨅ e, kernels e (p e) : Space (Signals A))) ≤ 2) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  have sub : k.range ≤ ⨅ e, kernels e (p e) := by
    apply le_iInf
    rintro e _ ⟨f,rfl⟩
    exact rfl
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.trans dim.ge)
  intro f hf x y
  let g : Signals A := fun a i => if i = b then f a else 0
  have hg : g ∈ ⨅ e, kernels e (p e) := by
    rw [Submodule.mem_iInf]
    intro e
    change g (p e).2.1 (p e).1 = g (p e).2.2 (p e).1
    by_cases hbe : (p e).1 = b
    · simp [g,hbe,hf e hbe]
    · simp [g,hbe]
  obtain ⟨a,ha⟩ := eq.ge hg
  have he : g x b = g y b := by rw [← ha]; rfl
  simpa [g] using he

theorem bit_add (a : Bit) : a + a = 0 := by
  exact (by decide : ∀ a : Bit, a + a = 0) a

theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ a : Bit, a ≠ 0 → a = 1) a ha

variable [Fintype E]

/-- Every linear combination of endpoint sums lies in the span of those
from any one connected color. The separation argument works in the full
space of functions, so no choice of basis is required. -/
theorem parity_correction (c : E → Bool) (l r : E → A)
    (h : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ g : A → Bit,
      ∑ e, ((if c e then 0 else (g (l e) + g (r e))) +
        a e * (if c e then (g (l e) + g (r e)) else 0)) = 0 := by
  let R : A → (A → Bit) → Bit := fun x g => g x
  let u := fun e => if c e then 0 else R (l e) + R (r e)
  let t := fun e => if c e then R (l e) + R (r e) else 0
  let m := ∑ e, u e
  let L : (E → Bit) →ₗ[Bit] ((A → Bit) → Bit) :=
    { toFun := fun a => ∑ e, a e • t e
      map_add' := by intro a d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro x a; simp [Finset.smul_sum,mul_smul] }
  have ht : ∀ e, t e ∈ L.range := by
    intro e
    refine ⟨Pi.single e 1,?_⟩
    change ∑ j, (Pi.single e (1 : Bit) : E → Bit) j • t j = t e
    simp [Pi.single_apply,ite_smul]
  have hm : -m ∈ L.range := by
    by_contra hn
    obtain ⟨f,hf,hfn⟩ := LinearMap.exists_extend_of_notMem
      (0 : L.range →ₗ[Bit] Bit) hn 1
    have hf' : ∀ e, f (t e) = 0 := by
      intro e
      exact LinearMap.congr_fun hf ⟨t e,ht e⟩
    have hf'' : ∀ x y, f (R x) = f (R y) := by
      apply h (fun x => f (R x))
      intro e he
      have hh := hf' e
      simp only [t,he,if_true,map_add] at hh
      exact add_right_cancel (hh.trans (bit_add _).symm)
    have hfu : ∀ e, f (u e) = 0 := by
      intro e
      by_cases he : c e = true
      · simp [u,he]
      · simp [u,he,hf'' (l e) (r e),bit_add]
    simp [m,hfu] at hfn
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,?_⟩
  have heq : m + L a = 0 := by rw [ha,add_neg_cancel]
  intro g
  have he := congrFun heq g
  change (∑ e, u e) g + (∑ e, a e • t e) g = 0 at he
  rw [Finset.sum_add_distrib]
  simpa [Finset.sum_apply,u,t,R,ite_apply,mul_add] using he

theorem corrected (c : E → Bool) (l r : E → A)
    (h0 : LinkedBy c l r false) (h1 : LinkedBy c l r true) :
    ∃ r' : E → A, Linked l r' ∧ Balanced l r' ∧ ∀ e, r' e = l e ∨ r' e = r e := by
  obtain ⟨a,ha⟩ := parity_correction c l r h1
  let r' := fun e => if c e ∧ a e = 0 then l e else r e
  refine ⟨r',?_,?_,?_⟩
  · intro f hf
    apply h0 f
    intro e he
    simpa [r',he] using hf e
  · intro f
    rw [← ha f]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [r',he,hz,bit_add]
      · simp [r',he,bit_nonzero _ hz]
    · simp [r',he]
  · intro e
    unfold r'
    split <;> simp

theorem representatives [Finite A] [Nonempty A] (H : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2) :
    ∃ l r : E → A, Linked l r ∧ Balanced l r ∧ ∀ e, H e (l e) ∧ H e (r e) := by
  have hne : ∀ e, (admissible H e).Nonempty := by
    intro e
    obtain ⟨x,hx⟩ := hn e
    exact ⟨(false,x,x),hx,hx⟩
  obtain ⟨p,hp,hd⟩ := select kernels _ hb hne
  obtain ⟨r,hl,hr,he⟩ := corrected _ _ _ (linked_of_dim p hd false) (linked_of_dim p hd true)
  refine ⟨_,r,hl,hr,?_⟩
  intro e
  exact ⟨(hp e).1,(he e).elim (fun h => h.symm ▸ (hp e).1) (fun h => h.symm ▸ (hp e).2)⟩

end
end Gillibert.Clique
end

section
/- Right translation preserves the coset incidence structure.  A canonical
worst obstruction in the linear selection theorem is therefore invariant. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def hit (v : Vertex G S) (x : G) : Prop := point v.1 x = v

theorem hit_iff {v : Vertex G S} {x : G} :
    hit v x ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,a⟩ := v
  simp [hit,point]

theorem hit_adj (x : G) (v w : Vertex G S) (hv : hit v x) (hw : hit w x) (h : v ≠ w) :
    (gGraph G S).Adj v w := by
  refine ⟨?_,x,hit_iff.mp hv,hit_iff.mp hw⟩
  exact fun eq => h ((show point v.1 x = v from hv).symm.trans
    ((congrArg (fun s : S => point s x) eq).trans hw))

theorem point_translate {s : S} {x y : G} (g : G) (hxy : point s x = point s y) :
    point s (x*g) = point s (y*g) := by
  rw [pt_eq] at hxy ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hxy

def translate (g : G) (v : Vertex G S) : Vertex G S :=
  point v.1 ((pt_covers v).choose * g)

theorem translate_hit (g : G) {v : Vertex G S} {x : G} (hx : hit v x) :
    hit (translate g v) (x*g) := by
  exact point_translate g ((show point v.1 x = v from hx).trans (pt_covers v).choose_spec.symm)

theorem translate_injective (g : G) :
    Function.Injective (translate g : Vertex G S → Vertex G S) := by
  have inv : Function.LeftInverse (translate g⁻¹) (translate g : Vertex G S → Vertex G S) := by
    intro v
    obtain ⟨x,hx⟩ := pt_covers v
    have hu := translate_hit g⁻¹ (translate_hit g (v := v) (x := x) hx)
    change point v.1 (x*g*g⁻¹) = translate g⁻¹ (translate g v) at hu
    rw [mul_inv_cancel_right,hx] at hu
    exact hu.symm
  exact inv.injective

def shift (g : G) : Signals G ≃ₗ[Bit] Signals G :=
  LinearEquiv.funCongrLeft Bit (Bool → Bit) (Equiv.mulRight g)

theorem crossed [Fintype (Vertex G S)] {U : Space (Signals G)} {v : Vertex G S} :
    v ∈ seen kernels (admissible hit) U ↔
      ∃ x y, hit v x ∧ hit v y ∧ ∃ f ∈ U, ∃ b, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,⟨hx,hy⟩,hu⟩
    refine ⟨x,y,hx,hy,?_⟩
    by_contra hn
    apply hu
    intro f hf
    exact Classical.byContradiction fun h => hn ⟨f,hf,b,h⟩
  · rintro ⟨x,y,hx,hy,f,hf,b,hb⟩
    exact ⟨(b,x,y),⟨hx,hy⟩,fun h => hb (h hf)⟩

def Stable (U : Space (Signals G)) : Prop :=
  ∀ (g : G) (f : Signals G), f ∈ U → (fun x => f (x*g)) ∈ U

theorem stable_of_max [Fintype (Vertex G S)]
    {m : ℕ} {U : Space (Signals G)}
    (hb : Bound kernels (admissible (hit (G := G) (S := S))) m)
    (hu : Tight kernels (admissible (hit (G := G) (S := S))) m U)
    (hc : ∀ W, Tight kernels (admissible (hit (G := G) (S := S))) m W → W ≤ U) :
    Stable U := by
  intro g f hf
  let W := U.map (shift g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (shift g).toLinearMap (shift g).injective U).finrank_eq
  have le : (seen kernels (admissible (hit (G := G) (S := S))) W).card ≤
            (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
    apply Finset.card_le_card_of_injOn (translate g) _ (translate_injective g).injOn
    intro v hv
    obtain ⟨x,y,hx,hy,_,⟨p,hp,rfl⟩,b,hn⟩ := crossed.mp hv
    exact crossed.mpr ⟨_,_,translate_hit g hx,translate_hit g hy,p,hp,b,hn⟩
  have hw : Tight kernels (admissible (hit (G := G) (S := S))) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)

def constGroup {U : Space (Signals G)} (hs : Stable U) : Subgroup G where
  carrier := {x | ∀ f ∈ U, f x = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy f hf
    have h := hx _ (hs y f hf)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hy f hf)
  inv_mem' := by
    intro x hx f hf
    have h := hx _ (hs x⁻¹ f hf)
    simpa only [one_mul,mul_inv_cancel] using h.symm

theorem const_right {U : Space (Signals G)} (hs : Stable U)
    {x y : G} (h : y * x⁻¹ ∈ constGroup hs) {f : Signals G} (hf : f ∈ U) :
    f y = f x := by
  have hh := h _ (hs x f hf)
  simpa only [one_mul,inv_mul_cancel_right] using hh

theorem crossing_outside [Fintype (Vertex G S)]
    {U : Space (Signals G)} (hs : Stable U) (v : Vertex G S)
    (hv : (v.1 : G) ∉ constGroup hs) :
    v ∈ seen kernels (admissible hit) U := by
  apply crossed.mpr
  obtain ⟨x,hx⟩ := pt_covers v
  let s : G := v.1
  have hx' : hit v (s*x) := by
    refine Eq.trans ?_ hx
    apply Eq.symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  refine ⟨s*x,x,hx',hx,?_⟩
  by_contra hn
  apply hv
  intro f hf
  ext b
  have he : (fun y => f (y*x⁻¹)) (s*x) b = (fun y => f (y*x⁻¹)) x b :=
    Classical.byContradiction fun ne => hn ⟨_,hs x⁻¹ f hf,b,ne⟩
  simpa only [mul_inv_cancel_right,mul_inv_cancel] using he

/-- Connectivity forces every subgroup containing S to be the full group. -/
theorem generated_by (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hsub : S ⊆ H) : H = ⊤ := by
  let good := fun v : Vertex G S => ∀ x, hit v x → x ∈ H
  have extend : ∀ v x, hit v x → x ∈ H → good v := by
    intro v x hx hx' y hy
    have hxy := (pt_eq v.1 x y).mp
      ((show point v.1 x = v from hx).trans (show point v.1 y = v from hy).symm)
    have h' : y * x⁻¹ ∈ H := (Subgroup.zpowers_le.mpr (hsub v.1.property)) hxy
    simpa using H.mul_mem h' hx'
  have walk : ∀ {u v}, (gGraph G S).Walk u v → good u → good v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h _ ih =>
      intro hu
      obtain ⟨_,x,hx,hy⟩ := h
      exact ih (extend w x (hit_iff.mpr hy) (hu x (hit_iff.mpr hx)))
  let s : S := ⟨hs.choose,hs.choose_spec⟩
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected (point s 1) (point s x)
  exact walk p (extend _ 1 rfl H.one_mem) x rfl

end
end Gillibert.Clique
end

section
/-! # Right translations and the sizes of the two parts of a neighborhood -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def nbr (b : S) (x : Vertex G S) : Set (Vertex G S) :=
  {y | y.1 = b ∧ (gGraph G S).Adj x y}

def Permute (a b : S) : Prop :=
  (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
  (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)

theorem Permute.symm {a b : S} (p : Permute a b) : Permute b a := Eq.symm p

theorem translate_point (g : G) (s : S) (x : G) :
    Clique.translate g (point s x) = point s (x*g) :=
  (Clique.translate_hit g (v := point s x) (x := x) rfl).symm

theorem translate_adj (g : G) (x y : Vertex G S) :
    (gGraph G S).Adj (Clique.translate g x) (Clique.translate g y) ↔ (gGraph G S).Adj x y := by
  obtain ⟨s,u,rfl⟩ := vertex_as_point x
  obtain ⟨t,v,rfl⟩ := vertex_as_point y
  rw [translate_point,translate_point,Core.adj_product,Core.adj_product]
  simp only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

def move (g : G) : gGraph G S ≃g gGraph G S where
  toFun := Clique.translate g
  invFun := Clique.translate g⁻¹
  left_inv := by
    intro x
    obtain ⟨s,u,rfl⟩ := vertex_as_point x
    rw [translate_point,translate_point,mul_inv_cancel_right]
  right_inv := by
    intro x
    obtain ⟨s,u,rfl⟩ := vertex_as_point x
    rw [translate_point,translate_point,inv_mul_cancel_right]
  map_rel_iff' := translate_adj g _ _

theorem move_point (g : G) (s : S) (x : G) :
    move g (point s x) = point s (x*g) := translate_point _ _ _

theorem move_tag (g : G) (x : Vertex G S) : (move g x).1 = x.1 := rfl

theorem move_to (x y : Vertex G S) (eq : x.1 = y.1) : ∃ g : G, move g x = y := by
  obtain ⟨u,hu⟩ := pt_covers x
  obtain ⟨v,hv⟩ := pt_covers y
  exact ⟨u⁻¹*v,by rw [← hu,move_point,mul_inv_cancel_left,eq,hv]⟩

theorem move_nbr (g : G) (x : Vertex G S) (b : S) :
    nbr b (move g x) = move g '' (nbr b x) := by
  ext y
  obtain ⟨v,rfl⟩ := (move g).surjective y
  simp only [Set.mem_image,(move g).injective.eq_iff,exists_eq_right]
  exact and_congr Iff.rfl (move g).map_adj_iff

theorem shell_eq (a b : S) (ab : a ≠ b) : shell a b = nbr b (point a 1) := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    have eq : point a 1 = point a x := (pt_eq _ _ _).mpr (by simp)
    exact ⟨rfl,eq.symm ▸ adj_pt a b x ab⟩
  · rintro ⟨tag,h⟩
    obtain ⟨_,x,hx,hv⟩ := (adj_iff_points _ _).mp h
    have h : x ∈ Subgroup.zpowers (a : G) := by simpa using (pt_eq a 1 x).mp hx.symm
    exact ⟨⟨x,h⟩,by rw [← tag]; exact hv⟩

structure Frame (a b c : S) (r : ℕ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  all : ∀ s : S, s = a ∨ s = b ∨ s = c
  size : ∀ (t : S) (v : Vertex G S), v.1 ≠ t → (nbr t v).ncard = r

variable [Finite G]

theorem frame (vt : IsVertexTransitive (gGraph G S)) (three : Nat.card S = 3)
    (a b : S) (ab : a ≠ b) : ∃ c r, Frame a b c r := by
  obtain ⟨c,ac,bc,all⟩ := third three a b ab
  refine ⟨c,(shell a b).ncard,ab,ac,bc,all,?_⟩
  intro t v ne
  obtain ⟨g,hg⟩ := move_to (point v.1 1) v rfl
  have eq : nbr t v = move g '' shell v.1 t := by rw [shell_eq _ _ ne,← move_nbr,hg]
  rw [eq,(move g).injective.injOn.ncard_image]
  have h := shell_size v.1 t
  have k := shell_size a b
  rw [intersection vt three v.1 t ne] at h
  rw [intersection vt three a b ab] at k
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans ((equal_orders vt v.1 a).trans k.symm))

theorem Frame.degree {a b c : S} {r : ℕ} (f : Frame a b c r) (v : Vertex G S) (tag : v.1 = c) :
    ((gGraph G S).neighborSet v).ncard = r + r := by
  have := finite_vertex (S := S)
  have eq : (gGraph G S).neighborSet v = nbr a v ∪ nbr b v := by
    ext w
    constructor
    · intro hw
      have adj : (gGraph G S).Adj v w := hw
      rcases f.all w.1 with h|h|h
      · exact .inl ⟨h,adj⟩
      · exact .inr ⟨h,adj⟩
      exact (adj.1 (tag.trans h.symm)).elim
    · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
  have dis : Disjoint (nbr a v) (nbr b v) := Set.disjoint_left.mpr
    fun _ h k => f.ab (h.1.symm.trans k.1)
  rw [eq,Set.ncard_union_eq dis,f.size a v (tag.symm ▸ f.ac.symm),f.size b v (tag.symm ▸ f.bc.symm)]

end
end Gillibert.General.Tri
end

section
/-! # Prime-power class sizes when some transitive subgroup respects the tags -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

namespace ManyPower
variable {V A : Type} (H : Type) [Group H] [MulAction H V] (c : V → A)

def palette : Subgroup H where
  carrier := {g | ∀ x y : V, c x = c y ↔ c (g • x) = c (g • y)}
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk x y
    rw [mul_smul,mul_smul]
    exact (hk x y).trans (hg _ _)
  inv_mem' := by
    intro g hg x y
    simpa using (hg (g⁻¹ • x) (g⁻¹ • y)).symm

theorem normal : (Preservers (palette H c) c).Normal := by
  constructor
  intro k hk g v
  rw [mul_smul,mul_smul]
  have e := (g.property _ _).mp (hk (g⁻¹ • v))
  exact e.trans (congrArg c (smul_inv_smul g v))

end ManyPower

theorem power_palette {G : Type} [Group G] [Finite G] {S : Set G} [Nontrivial S]
    (hc : (gGraph G S).Connected)
    (tr : ∀ u v : Vertex G S, ∃ g : gGraph G S ≃g gGraph G S, g u = v ∧
      ∀ x y, x.1 = y.1 ↔ (g x).1 = (g y).1)
    {p n : ℕ} (hp : p.Prime) (small : Nat.card S ≤ p)
    (a : S) (card : Nat.card (Cycles (a:G)) = p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Vertex G S) := finite_vertex
  let H := gGraph G S ≃g gGraph G S
  have : Finite H := DFunLike.finite _
  let c := fun x : Vertex G S => x.1
  let P := ManyPower.palette H c
  let K := Preservers P c
  have : K.Normal := ManyPower.normal H c
  have move : Transitive P (Vertex G S) := by
    intro u v
    obtain ⟨g,e,h⟩ := tr u v
    exact ⟨⟨g,h⟩,e⟩
  have fiber (x : Vertex G S) : orbit K x = {y | y.1 = x.1} := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact g.property x
    · intro he
      obtain ⟨r,h⟩ := Tri.move_to x y (Eq.symm he)
      let g : P := ⟨Tri.move r,fun _ _ => Iff.rfl⟩
      exact ⟨⟨g,fun _ => rfl⟩,h⟩
  exact ManyPower.by_group (K := K) hc move small a card fiber
    (fun g {_ _} h => g.val.val.map_adj_iff.mpr h)


end
end Gillibert.General
end

section
/-! # Rigidity of the tag coloring

A graph automorphism induces a permutation of the colors at each point.
For three tags, two point cliques sharing one vertex and joined by one
cross-edge must have the same permutation. Every non-point triangle
gives three displacements with that property, also at all translates.
-/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def fixed (S : Set G) : Subgroup G where
  carrier := {z | ∀ (f : gGraph G S ≃g gGraph G S) (x : G) (s : S),
    (f (point s (z*x))).1 = (f (point s x)).1}
  one_mem' := by intro f x s; rw [one_mul]
  mul_mem' := by
    intro g h hg hh f x s
    rw [mul_assoc,hg,hh]
  inv_mem' := by
    intro g hg f x s
    simpa using (hg f (g⁻¹*x) s).symm

theorem fixed_of_pair (x z : G)
    (pair : ∀ (f : gGraph G S ≃g gGraph G S) (s : S),
      (f (point s x)).1 = (f (point s z)).1) :
    x*z⁻¹ ∈ fixed S := by
  intro f y s
  have eq := pair ((move (z⁻¹*y)).trans f) s
  simpa only [RelIso.trans_apply,move_point,mul_inv_cancel_left,mul_assoc] using eq

theorem palette_of_fixed (top : fixed S = ⊤)
    (f : gGraph G S ≃g gGraph G S) (x y : Vertex G S) :
    x.1 = y.1 ↔ (f x).1 = (f y).1 := by
  obtain ⟨s,u,rfl⟩ := vertex_as_point x
  obtain ⟨t,v,rfl⟩ := vertex_as_point y
  have h : u * v⁻¹ ∈ fixed S := top.symm ▸ Subgroup.mem_top _
  have eq := h f v s
  rw [inv_mul_cancel_right] at eq
  rw [eq]
  exact (point_tags_injective f v).eq_iff.symm

variable [Finite G] (three : Nat.card S = 3)
include three

omit [Group G] in
theorem last_color (a b c d : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) : c = d := by
  obtain ⟨e,_,_,all⟩ := third three a b ab
  exact (((all c).resolve_left ac.symm).resolve_left bc.symm).trans
    (((all d).resolve_left ad.symm).resolve_left bd.symm).symm

theorem two_edges (u v w : Vertex G S)
    (uv : (gGraph G S).Adj u v) (vw : (gGraph G S).Adj v w) (wu : (gGraph G S).Adj w u)
    (x : G) (xu : point u.1 x = u) (xv : point v.1 x = v)
    (f : gGraph G S ≃g gGraph G S) :
    (f (point w.1 x)).1 = (f w).1 := by
  apply last_color three (f u).1 (f v).1 _ _ (f.map_adj_iff.mpr uv).1
  · have h := adj_pt u.1 w.1 x wu.1.symm
    rw [xu] at h
    exact (f.map_adj_iff.mpr h).1
  · have h := adj_pt v.1 w.1 x vw.1
    rw [xv] at h
    exact (f.map_adj_iff.mpr h).1
  · exact (f.map_adj_iff.mpr wu.symm).1
  · exact (f.map_adj_iff.mpr vw).1

theorem displacement (u v w : Vertex G S)
    (uv : (gGraph G S).Adj u v) (vw : (gGraph G S).Adj v w) (wu : (gGraph G S).Adj w u)
    (x : G) (xu : point u.1 x = u) (xv : point v.1 x = v)
    (z : G) (zw : point w.1 z = w) (zu : point u.1 z = u) :
    x*z⁻¹ ∈ fixed S := by
  apply fixed_of_pair
  intro f s
  by_cases a : u.1 = s
  · rw [← a,xu,zu]
  by_cases b : v.1 = s
  · rw [← b,xv,two_edges three w u v wu uv vw z zw zu]
  have c := last_color three u.1 v.1 w.1 s uv.1 wu.1.symm vw.1 a b
  rw [← c,zw,two_edges three u v w uv vw wu x xu xv]

end
end Gillibert.General.Tri
end

section
/-! # A transitive cyclic orientation on three colors -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

section
variable {I : Type} [Finite I] (three : Nat.card I = 3)
include three

theorem color_eq (a b c d : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) : c = d := by
  obtain ⟨e,_,_,all⟩ := third three a b ab
  exact (((all c).resolve_left ac.symm).resolve_left bc.symm).trans
    (((all d).resolve_left ad.symm).resolve_left bd.symm).symm

theorem agree (f g : I → I) (fi : Function.Injective f) (gi : Function.Injective g)
    {a b : I} (ab : a ≠ b) (fa : f a = g a) (fb : f b = g b) : ∀ s, f s = g s := by
  intro s
  by_cases x : a = s
  · exact x ▸ fa
  by_cases y : b = s
  · exact y ▸ fb
  exact color_eq three (f a) (f b) _ _ (fi.ne ab) (fi.ne x) (fi.ne y)
    (fa ▸ gi.ne x) (fb ▸ gi.ne y)

theorem swap_third (f : I → I) (fi : Function.Injective f) {a b c : I}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (fa : f a = b) (fb : f b = a) : f c = c :=
  color_eq three a b _ _ ab (fb ▸ fi.ne bc) (fa ▸ fi.ne ac) ac bc

theorem frame_cycle (σ : Equiv.Perm I) (cycle : σ.IsCycleOn Set.univ) (a : I) :
    a ≠ σ a ∧ a ≠ σ (σ a) ∧ σ a ≠ σ (σ a) := by
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have ab := (cycle.apply_ne Set.nontrivial_univ (Set.mem_univ a)).symm
  obtain ⟨c,ac,bc,_⟩ := third three a (σ a) ab
  refine ⟨ab,?_,σ.injective.ne ab⟩
  intro e
  exact cycle.apply_ne Set.nontrivial_univ (Set.mem_univ c)
    (swap_third three σ σ.injective ab ac bc rfl e.symm)

theorem orient_pair (σ : Equiv.Perm I) (cycle : σ.IsCycleOn Set.univ)
    (a b : I) (ne : a ≠ b) : σ a = b ∨ σ b = a := by
  by_cases e : σ a = b
  · exact Or.inl e
  right
  have h := frame_cycle three σ cycle a
  exact color_eq three (σ a) b _ _ e (σ.injective.ne ne)
    ((frame_cycle three σ cycle b).1) h.1.symm ne.symm

end

local instance actionTriOrientation {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G}

def palette (S : Set G) : Prop :=
  ∀ u v : Vertex G S, ∃ f : gGraph G S ≃g gGraph G S, f u = v ∧
    ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1

theorem color_move (tr : palette (G:=G) (S:=S)) (a b : S) :
    ∃ (f : gGraph G S ≃g gGraph G S) (c : S → S),
      Function.Injective c ∧ c a = b ∧ ∀ x : Vertex G S, (f x).1 = c x.1 := by
  obtain ⟨f,e,h⟩ := tr (point a 1) (point b 1)
  exact ⟨f,fun s => (f (point s 1)).1,point_tags_injective f 1,
    congrArg Sigma.fst e,fun x => (h _ _).mp rfl⟩

variable [Finite G] [Nontrivial S] (three : Nat.card S = 3)
    {σ : Equiv.Perm S} (cycle : σ.IsCycleOn Set.univ)
include three cycle

theorem shift (tr : palette (G:=G) (S:=S)) :
    ∃ f : gGraph G S ≃g gGraph G S, ∀ x, (f x).1 = σ x.1 := by
  let a := Classical.arbitrary S
  let b := σ a
  let c := σ b
  obtain ⟨ab,ac,bc⟩ := frame_cycle three σ cycle a
  obtain ⟨f,u,ui,ua,uf⟩ := color_move tr a b
  by_cases ub : u b = c
  · exact ⟨f,fun x => (uf x).trans (agree three u σ ui σ.injective ab ua ub _)⟩
  have ub' := color_eq three b c (u b) a bc (fun h => ui.ne ab (ua.trans h)) (Ne.symm ub) ab.symm ac.symm
  have uc : u c = c := swap_third three u ui ab ac bc ua ub'
  obtain ⟨g,v,vi,vb,vg⟩ := color_move tr b c
  by_cases vc : v c = σ c
  · exact ⟨g,fun x => (vg x).trans (agree three v σ vi σ.injective bc vb vc _)⟩
  have k := frame_cycle three σ cycle b
  have vc' := color_eq three c (σ c) (v c) b k.2.2 (fun h => vi.ne bc (vb.trans h))
    (Ne.symm vc) bc.symm k.2.1.symm
  have va := swap_third three v vi bc ab.symm ac.symm vb vc'
  refine ⟨g.trans f,?_⟩
  intro x
  rw [RelIso.trans_apply,uf,vg]
  exact agree three (u ∘ v) σ (ui.comp vi) σ.injective ab
    (by rw [Function.comp_apply,va,ua]) (by rw [Function.comp_apply,vb,uc]) x.1

theorem vt_arcs (hc : (gGraph G S).Connected) (tr : palette (G:=G) (S:=S)) :
    VT (ManyPower.arcs σ) := by
  obtain ⟨f,h⟩ := shift three cycle tr
  let d : ManyPower.arcs σ ≃r ManyPower.arcs σ := {
    toEquiv := f.toEquiv
    map_rel_iff' := by
      intro x y
      change ((gGraph G S).Adj (f x) (f y) ∧ σ (f x).1 = (f y).1) ↔ _
      rw [f.map_adj_iff,h,h,σ.injective.eq_iff]
      rfl }
  have sys := Rotation.system hc cycle
  intro u v
  induction sys.base.linked u v with
  | refl x => exact ⟨RelIso.refl _,rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨g,rfl⟩ := ih
    exact ⟨g.symm,g.symm_apply_apply _⟩
  | trans _ _ _ _ _ i j =>
    obtain ⟨g,rfl⟩ := i
    obtain ⟨k,rfl⟩ := j
    exact ⟨g.trans k,rfl⟩
  | rel x y e =>
    obtain ⟨g,hg⟩ := (show y ∈ orbit G (d x) by
      rw [sys.orbit_eq];exact e.2.symm.trans (h x).symm)
    exact ⟨d.trans (sys.iso g),hg⟩


end
end Gillibert.General.Tri
end

section
/-! # Vertex transitivity of a directed system with prime-power color classes -/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G I : Type} [Group G] [MulAction G V] [Finite I]
    {R : V → V → Prop} {c : V → I} {σ : Equiv.Perm I} (sys : System G R c σ)
    (cycle : σ.IsCycleOn Set.univ)

include sys cycle

theorem color_shift (f : R ≃r R) (a : V) :
    ∃ n : ℕ, ∀ v, c (f v) = (σ^n) (c v) := by
  obtain ⟨n,h⟩ := Equiv.Perm.IsCycleOn.exists_pow_eq' (Set.toFinite _) cycle
    (Set.mem_univ (c a)) (Set.mem_univ (c (f a)))
  let P := fun u => c (f u) = (σ^n) (c u)
  have every {v w : V} (vw : R v w) : P v ↔ P w := by
    have e : (σ^n) (σ (c v)) = σ ((σ^n) (c v)) :=
      DFunLike.congr_fun (Commute.self_pow σ n).eq.symm _
    unfold P
    rw [sys.next vw,sys.next (f.map_rel_iff.mpr vw),e,σ.injective.eq_iff]
  exact ⟨n,fun v => (Two.Layer.fix_iff P every (sys.base.linked a v)).mp h.symm⟩

theorem preserve_normal : (Preservers (R ≃r R) c).Normal := by
  constructor
  intro k hk g v
  obtain ⟨n,e⟩ := color_shift sys cycle g v
  rw [mul_smul,mul_smul]
  change c (g (k • g⁻¹ • v)) = c v
  rw [e,hk,← e]
  exact congrArg c (smul_inv_smul g v)

theorem power_tour [Finite V] [Finite G] [Nonempty I]
    (vt : VT R) {p n : ℕ} (hp : p.Prime) (size : Nat.card G = p^n)
    (small : Nat.card I ≤ p) : Tour R := by
  have : Fact p.Prime := ⟨hp⟩
  let H := R ≃r R
  let W := Preservers H c
  have : Finite H := DFunLike.finite _
  have : W.Normal := preserve_normal sys cycle
  have tr : Transitive H V := vt
  have same (x : V) : orbit W x = orbit (⊤ : Subgroup G) x := by
    rw [sys.top_orbit]
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact g.property x
    · intro h
      obtain ⟨g,rfl⟩ := (show y ∈ orbit G x by rw [sys.orbit_eq];exact h)
      exact ⟨⟨sys.iso g,sys.keep g⟩,rfl⟩
  have low : ManyPower.Few W V p := by
    obtain ⟨a,ma⟩ := few sys small
    exact ⟨a,fun z => by simpa only [same] using ma z⟩
  have lay : Layers W R := by
    refine ⟨sys.base,fun g {_ _} e => g.val.map_rel_iff.mpr e,?_⟩
    intro x y z xy xz
    apply mem_orbit_iff.mp
    rw [same]
    exact mem_orbit_iff.mpr (sys.layers.follows xy xz)
  let a := Classical.arbitrary I
  obtain ⟨v,_⟩ := sys.onto a
  obtain ⟨m,_,d⟩ := (Nat.dvd_prime_pow hp).mp
    (show (stabilizer G v).index ∣ p^n by rw [← size];exact Subgroup.index_dvd_card _)
  exact ManyPower.power_orbits tr low lay (n := m) (fun x => by
    rw [normal_card (W := W) tr x v,same,sys.top_orbit,← sys.orbit_eq,orbit_card,d])


end
end Gillibert.General.Rotation
end

section
/-! # Descending directed automorphisms to a factor without local twins

Along a change of complementary coordinate by a tag, the two vertices
have a common neighbor of that tag. In a three-color rotation this is a
common successor or a common predecessor. Thus the local overlap argument
suffices, even if a two-color subgraph is disconnected.
-/
namespace Gillibert.General.Rotation.Product
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V I X Y P Q : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    [Finite X] [Finite Y] {U : X → X → Prop} {T : Y → Y → Prop}

section
variable [Finite V] {l : V → X} {r : V → Y} {R : V → V → Prop}
    {d : X → I} {e : Y → I} {σ : Equiv.Perm I}

theorem one_step (h : Product P Q R U T d e l r σ) (thin : Function.Injective (nb U))
    (f : R ≃r R) {v w : V} (eq : l v = l w) {y : Y} (vy : T (r v) y) (wy : T (r w) y) :
    l (f v) = l (f w) := by
  obtain ⟨x,vx⟩ := h.left.base.out (l v)
  obtain ⟨u,ux,uy⟩ := h.mix x y
    ((h.left.next vx).trans ((congrArg σ (h.compatible v)).trans (h.right.next vy).symm))
  have vu := (h.arcs v u).mpr (by rw [ux,uy];exact ⟨vx,vy⟩)
  have wu := (h.arcs w u).mpr (by rw [ux,uy,← eq];exact ⟨vx,wy⟩)
  exact thin (h.common_image f v w eq ((Set.ncard_pos (Set.toFinite _)).mpr ⟨u,vu,wu⟩))

end

variable {G : Type} [Group G] [Finite G] {S : Set G}
    {l : Vertex G S → X} {r : Vertex G S → Y}
    {d : X → S} {e : Y → S} {σ : Equiv.Perm S}
    (h : Product P Q (ManyPower.arcs σ) U T d e l r σ)
    (thin : Function.Injective (nb U)) (back : Function.Injective (nb (rev U)))
    (ld : ∀ a, d (l a) = a.1) (re : ∀ a, e (r a) = a.1)
    (hc : (gGraph G S).Connected) (three : Nat.card S = 3)
    (cycle : σ.IsCycleOn Set.univ)

include h thin back ld re hc three cycle

theorem descended (f : ManyPower.arcs σ ≃r ManyPower.arcs σ)
    (a b : Vertex G S) (same : l a = l b) : l (f a) = l (f b) := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨s,x,rfl⟩ := Two.vertex_as_point a
  let a := point s x
  let U₀ := {u : G | ∀ w, l a = l w → r (point s (u*x)) = r w → l (f a) = l (f w)}
  have start : (1:G) ∈ U₀ := by
    intro w hw ew
    rw [one_mul] at ew
    exact congrArg (fun z => l (f z)) (h.injective (Prod.ext hw ew))
  have grow (t : S) (g : G) (hg : g ∈ Subgroup.zpowers (t:G))
      (u : G) (hu : u ∈ U₀) : g*u ∈ U₀ := by
    intro w hw ew
    let i := point s (u*x)
    let j := point s (g*u*x)
    let k := point t (u*x)
    have ek : k = point t (g*u*x) := by
      rw [mul_assoc]
      exact (pt_eq _ _ _).mpr (by rw [mul_inv_cancel_right];exact hg)
    by_cases st : s = t
    · subst t
      exact hu w hw ((congrArg r ek).trans ew)
    obtain ⟨v,hv,ev⟩ := h.mix (l a) (r i) (by rw [ld,re];rfl)
    refine (hu v hv.symm ev.symm).trans ?_
    have vr : r v = r i := ev
    have wr : r w = r j := ew.symm
    have vw := hv.trans hw
    rcases Tri.orient_pair three σ cycle s t st with o|o
    · have ik : ManyPower.arcs σ i k := ⟨adj_pt _ _ _ st,o⟩
      have jk : ManyPower.arcs σ j k := by rw [ek];exact ⟨adj_pt _ _ _ st,o⟩
      exact h.one_step thin f vw (y := r k)
        (by rw [vr];exact ((h.arcs _ _).mp ik).2)
        (by rw [wr];exact ((h.arcs _ _).mp jk).2)
    · have ki : ManyPower.arcs σ k i := ⟨adj_pt _ _ _ (Ne.symm st),o⟩
      have kj : ManyPower.arcs σ k j := by rw [ek];exact ⟨adj_pt _ _ _ (Ne.symm st),o⟩
      exact h.reverse.one_step back (rev_iso f) vw (y := r k)
        (by rw [vr];exact ((h.arcs _ _).mp ki).2)
        (by rw [wr];exact ((h.arcs _ _).mp kj).2)
  obtain ⟨y,hy⟩ := pt_covers b
  have color : s = b.1 := (ld a).symm.trans ((congrArg d same).trans (ld b))
  exact Core.mem_of_connected hc U₀ start grow (y*x⁻¹) b same
    (by rw [inv_mul_cancel_right,color,hy])


end
end Gillibert.General.Rotation.Product
end

section
/-! # Automorphisms and actions on an orbit quotient -/
namespace Gillibert.General.Rotation
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G X : Type} [Group G] [MulAction G V] {l : V → X}
    {Q : Subgroup G} {R : V → V → Prop}

theorem projection [Q.Normal] (onto : Function.Surjective l)
    (fibers : ∀ a b, l a = l b ↔ a ∈ orbit Q b) :
    ∃ _ : MulAction G X, Projection Q l := by
  choose v hv using (show Function.Surjective l from onto)
  let act (g : G) (x : X) := l (g • v x)
  have link (g : G) (x : V) : act g (l x) = l (g • x) := by
    apply (fibers _ _).mpr
    rw [← normal_orbit]
    exact ⟨_,(fibers _ _).mp (hv _),rfl⟩
  let A : MulAction G X := {
    smul := act
    one_smul := by intro x;change act 1 x = x;unfold act;rw [one_smul,hv]
    mul_smul := by
      intro g h x
      change act (g*h) x = act g (act h x)
      obtain ⟨w,rfl⟩ := onto x
      rw [link (g*h) w,link h w,link g (h • w),mul_smul] }
  exact ⟨A,onto,fun g x => (link g x).symm,fibers⟩

theorem vt_image (onto : Function.Surjective l) (vt : VT R)
    (desc : ∀ (f : R ≃r R) (a b : V), l a = l b → l (f a) = l (f b)) :
    VT (imageRel l R) := by
  choose v hv using (show Function.Surjective l from onto)
  let proj (f : R ≃r R) (x : X) := l (f (v x))
  have link (f : R ≃r R) (a : V) : proj f (l a) = l (f a) := desc f _ _ (hv _)
  have inv (f : R ≃r R) (x : X) : proj f.symm (proj f x) = x := by
    obtain ⟨a,rfl⟩ := onto x
    rw [link f a,link f.symm (f a),f.symm_apply_apply]
  have preserves (f : R ≃r R) (x y : X) (e : imageRel l R x y) :
      imageRel l R (proj f x) (proj f y) := by
    obtain ⟨a,b,rfl,rfl,ab⟩ := e
    exact ⟨f a,f b,(link f _).symm,(link f _).symm,f.map_rel_iff.mpr ab⟩
  intro x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  obtain ⟨f,rfl⟩ := vt a b
  let g : imageRel l R ≃r imageRel l R := {
    toFun := proj f
    invFun := proj f.symm
    left_inv := inv f
    right_inv := inv f.symm
    map_rel_iff' := by
      intro x y
      exact ⟨fun e => by simpa only [inv] using preserves f.symm (proj f x) (proj f y) e,preserves f x y⟩ }
  exact ⟨g,link _ _⟩


end
end Gillibert.General.Rotation
end

section
/-! # Prime-degree projections of a three-tag system -/
namespace Gillibert.General.Rotation.Product
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V G I X Y P Q : Type} [Group G] [MulAction G V]
    [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {d : X → I} {e : Y → I} {c : V → I} {σ : Equiv.Perm I}
    {U : X → X → Prop} {T : Y → Y → Prop} {p n : ℕ}

theorem prime_degree (h : Product P Q R U T d e l r σ)
    (sys : System G R c σ) (hp : p.Prime) (size : Nat.card P = p^n)
    (square : ∀ a : V, Squarefree (Nat.card (stabilizer G a)))
    (x : X) : deg U x = 1 ∨ (deg U x).Prime := by
  obtain ⟨a,rfl⟩ := h.onto x
  have div : deg U (l a) ∣ deg R a := by rw [h.deg_mul];exact dvd_mul_right _ _
  have sf := (square a).squarefree_of_dvd (div.trans (sys.stab_dvd a))
  have pdiv := h.left.deg_dvd (l a)
  rw [size] at pdiv
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow hp).mp pdiv
  rw [eq] at sf ⊢
  by_cases z : k = 0
  · simp [z]
  rw [(Nat.squarefree_pow_iff hp.ne_one z).mp sf |>.2,pow_one]
  exact Or.inr hp

theorem projected_tour {G : Type} [Group G] [Finite G] {S : Set G} [Nontrivial S]
    {σ : Equiv.Perm S} {d : X → S} {e : Y → S}
    {l : Vertex G S → X} {r : Vertex G S → Y}
    [Finite X] [Finite Y] [Finite P] [MulAction G (Vertex G S)]
    (h : Product P Q (ManyPower.arcs σ) (imageRel l (ManyPower.arcs σ)) T d e l r σ)
    (sys : System G (ManyPower.arcs σ) (fun v => v.1) σ)
    (hc : (gGraph G S).Connected) (three : Nat.card S = 3) (cycle : σ.IsCycleOn Set.univ)
    (vt : VT (ManyPower.arcs σ)) (hp : p.Prime) (size : Nat.card P = p^n)
    (bound : Nat.card S ≤ p)
    (square : ∀ a : Vertex G S, Squarefree (Nat.card (stabilizer G a)))
    (ld : ∀ a, d (l a) = a.1) (re : ∀ a, e (r a) = a.1)
    (uniform : ManyPower.Uniform (⊤ : Subgroup P) X) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  rcases h.dichotomy vt (h.reverse.prime_degree sys.reverse hp size square) with out|done
  · rcases h.reverse.dichotomy (rev_vt vt)
      (h.prime_degree sys hp size square) with back|done
    · have projected := vt_image h.onto vt (h.descended out back ld re hc three cycle)
      exact power_tour h.left cycle projected hp size bound
    exact done.rev.tour h.left uniform
  exact done.tour h.left uniform


end
end Gillibert.General.Rotation.Product
end

section
/-! # The prime-power factor argument for three tags -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

local instance actionTriFact {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] [Finite G] {S : Set G} [Nontrivial S]
    {σ : Equiv.Perm S} (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (cycle : σ.IsCycleOn Set.univ)

include hc vt cycle in
theorem uniform : ManyPower.Uniform (⊤ : Subgroup G) (Vertex G S) := by
  intro x y
  have sys := Rotation.system hc cycle
  rw [sys.top_orbit,sys.top_orbit,ManyPower.tag_count,ManyPower.tag_count]
  exact equal_classes vt _ _

omit [Nontrivial S] in
theorem stab_size (v : Vertex G S) : Nat.card (stabilizer G v) = orderOf (v.1:G) := by
  have : Nonempty (Cycles (v.1:G)) := ⟨v.2⟩
  have pos : 0 < Nat.card (Cycles (v.1:G)) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [classes_mul_order,← ManyPower.tag_count v.1,← ManyPower.right_orbit,orbit_card,
    Subgroup.index_mul_card]

omit [Nontrivial S] [Finite G] in
theorem complement [Group.IsNilpotent G] (Q : Subgroup G)
    (cop : (Nat.card Q).Coprime Q.index) :
    ∃ P : Subgroup G, P.Normal ∧ P.IsComplement' Q ∧ Nat.card P = Q.index ∧
      (Nat.card P).Coprime (Nat.card Q) := by
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,cmp⟩ := Subgroup.exists_left_complement'_of_coprime cop
  have co : (Nat.card P).Coprime (Nat.card Q) := by rw [← cmp.index_eq_card];exact cop.symm
  exact ⟨P,hall_normal _ (by rw [cmp.symm.index_eq_card];exact co),
    cmp,cmp.index_eq_card.symm,co⟩

variable [Group.IsNilpotent G] (three : Nat.card S = 3)
    (tr : palette S) (square : ∀ s : S, Squarefree (orderOf (s:G)))
    {p n : ℕ} (Q : Subgroup G)
    (cop : (Nat.card Q).Coprime Q.index) (hp : p.Prime) (size : Q.index = p^n)
    (l : Vertex G S → X) (onto : Function.Surjective l)
    (fibers : ∀ x y, l x = l y ↔ x ∈ orbit Q y)

include hc vt cycle cop hp size onto fibers

theorem large_factor (bound : Nat.card S ≤ p) (three : Nat.card S = 3)
    (tr : palette S) (square : ∀ s : S, Squarefree (orderOf (s:G))) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
  have : Finite Y := Finite.of_surjective r rp.onto
  have sys := Rotation.system hc cycle
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp co lp rp hd he
  have h : Rotation.Product P Q (ManyPower.arcs σ) (imageRel l (ManyPower.arcs σ))
      (imageRel r (ManyPower.arcs σ)) d e l r σ := ⟨pair,left,right,co,onto⟩
  have ul := Rotation.uniform pair sys left right hd he onto co (uniform hc vt cycle)
  exact h.projected_tour sys hc three cycle (vt_arcs three cycle hc tr) hp (card.trans size)
    bound (fun v => by rw [stab_size];exact square v.1) hd he ul

theorem small_factor (lt : p < Nat.card S)
    (good : Rotation.Small G (ManyPower.arcs σ) (Nat.card S)) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
  have sys := Rotation.system hc cycle
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp co lp rp hd he
  have ul := Rotation.uniform pair sys left right hd he onto co (uniform hc vt cycle)
  have : Fact p.Prime := ⟨hp⟩
  exact Rotation.small_tour left (IsPGroup.of_card (card.trans size)) ul
    (Rotation.project_small cmp co lp good p hp lt)



end
end Gillibert.General.Tri
end

section
/-! # Counting fixed copies modulo the characteristic

Let a normal p-subgroup P act on a collection of copies of an object A,
with fixed copies exactly the orbit of A under a group of order prime
to p modulo P. Every other equinumerous P-set then has a fixed point.
-/
namespace Gillibert.General.Residue
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {V G : Type} [Group G] [Finite G] [MulAction G V] [Finite V]
    {P : Subgroup G} {p : ℕ}

theorem count [Fact p.Prime] (gp : IsPGroup p P)
    (cop : (Nat.card P).Coprime P.index) (A : V) (fixed : P ≤ stabilizer G A)
    (B C : SubMulAction P V) (card : Nat.card B = Nat.card C)
    (desc : ∀ b : V, b ∈ B → (∀ g : P, g.val • b = b) → b ∈ orbit G A)
    (asc : ∀ b ∈ orbit G A, b ∈ B ∧ ∀ g : P, g.val • b = b) :
    ∃ b : V, b ∈ C ∧ ∀ g : P, g.val • b = b := by
  let f : fixedPoints P B → orbit G A := fun b =>
    ⟨b.val.val,desc _ b.val.property (fun g => congrArg Subtype.val (b.property g))⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : orbit G A => z.val) h)),?_⟩
    rintro ⟨b,hb⟩
    have inB := asc b hb
    exact ⟨⟨⟨b,inB.1⟩,fun g => Subtype.ext (inB.2 g)⟩,rfl⟩
  have mod := gp.card_modEq_card_fixedPoints B
  rw [card,Nat.card_congr (Equiv.ofBijective f bij)] at mod
  have pos : 0 < Nat.card C := by
    rw [← card]
    have : Nonempty B := ⟨A,(asc _ (mem_orbit_self _)).1⟩
    exact Nat.card_pos
  by_cases small : Subsingleton P
  · obtain ⟨b⟩ := Finite.card_pos_iff.mp pos
    refine ⟨b.val,b.property,?_⟩
    intro g
    rw [Subsingleton.elim g 1,Subgroup.coe_one,one_smul]
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp small
  have nd : ¬ p ∣ Nat.card C := by
    intro div
    have d := Nat.modEq_zero_iff_dvd.mp (mod.symm.trans div.modEq_zero_nat)
    rw [Nat.card_congr (orbitEquivQuotientStabilizer G A)] at d
    obtain ⟨n,hn,e⟩ := gp.nontrivial_iff_card.mp this
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (cop.of_dvd_left (by rw [e];exact dvd_pow_self p hn.ne'))
      (d.trans (Subgroup.index_dvd_of_le fixed))
  obtain ⟨b,hb⟩ := gp.nonempty_fixed_point_of_prime_not_dvd_card C nd
  exact ⟨b.val,b.property,fun g => congrArg Subtype.val (hb g)⟩


end
end Gillibert.General.Residue
end

section
/-! # Permutations carrying point cliques to point cliques -/
namespace Gillibert.General.Residue
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionFrame {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G}
    {σ τ : Equiv.Perm S} {f g : Equiv.Perm (Vertex G S)}

def Frame (σ : Equiv.Perm S) (f : Equiv.Perm (Vertex G S)) : Prop :=
  ∀ x : G, ∃ y : G, ∀ s : S, f (point s x) = point (σ s) y

theorem Frame.color (h : Frame σ f) (v : Vertex G S) : (f v).1 = σ v.1 := by
  obtain ⟨x,hx⟩ := pt_covers v
  obtain ⟨y,hy⟩ := h x
  exact congrArg Sigma.fst ((congrArg f hx.symm).trans (hy v.1))

theorem Frame.comp (h : Frame σ f) (k : Frame τ g) : Frame (σ * τ) (f * g) := by
  intro x
  obtain ⟨y,hy⟩ := k x
  obtain ⟨z,hz⟩ := h y
  exact ⟨z,fun s => (congrArg f (hy s)).trans (hz _)⟩

theorem frame_one : Frame (1 : Equiv.Perm S) 1 :=
  fun x => ⟨x,fun _ => rfl⟩

theorem Frame.pow (h : Frame σ f) (n : ℕ) : Frame (σ^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact frame_one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.comp h

theorem Frame.inv [Finite G] (h : Frame σ f) : Frame σ⁻¹ f⁻¹ := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨n,hn⟩ := (IsOfFinOrder.exists_pow_eq_one (isOfFinOrder_of_finite (σ,f)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1.ne'
  have a : σ^m * σ = 1 := by
    rw [← pow_succ]
    exact congrArg Prod.fst hn.2
  have b : f^m * f = 1 := by
    rw [← pow_succ]
    exact congrArg Prod.snd hn.2
  rw [← eq_inv_of_mul_eq_one_left a,← eq_inv_of_mul_eq_one_left b]
  exact h.pow m

theorem Frame.adj (h : Frame σ f) {u v : Vertex G S} (e : (gGraph G S).Adj u v) :
    (gGraph G S).Adj (f u) (f v) := by
  obtain ⟨ne,x,hu,hv⟩ := (Two.adj_iff_points _ _).mp e
  obtain ⟨y,hy⟩ := h x
  have a := (congrArg f hu.symm).trans (hy u.1)
  have b := (congrArg f hv.symm).trans (hy v.1)
  rw [a,b]
  exact adj_pt _ _ _ (σ.injective.ne ne)

theorem Frame.arcs [Finite G] (h : Frame σ f) (x y : Vertex G S) :
    ManyPower.arcs σ (f x) (f y) ↔ ManyPower.arcs σ x y := by
  have e : (gGraph G S).Adj (f x) (f y) ↔ (gGraph G S).Adj x y :=
    ⟨fun hxy => by simpa using h.inv.adj hxy,h.adj⟩
  unfold ManyPower.arcs
  rw [e,h.color,h.color,σ.injective.eq_iff]

theorem frame_translate (z : G) : Frame (1 : Equiv.Perm S)
    (MulAction.toPerm z) := fun x => ⟨x*z⁻¹,fun _ => rfl⟩


end
end Gillibert.General.Residue
end

section
/-! # The copies of a Sylow slice in the point configuration -/
namespace Gillibert.General.Residue
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSlice {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G}
    {P : Subgroup G} {σ : Equiv.Perm S} {f : Equiv.Perm (Vertex G S)}

def slice (P : Subgroup G) (S : Set G) : Set (Vertex G S) :=
  {v | ∃ (s : S) (p : P), p.val • point s 1 = v}

theorem start (P : Subgroup G) (s : S) : point s 1 ∈ slice P S :=
  ⟨s,1,one_smul _ _⟩

theorem fixed (P : Subgroup G) (S : Set G) : P ≤ stabilizer G (slice P S) := by
  intro g hg
  rw [mem_stabilizer_iff]
  ext v
  constructor
  · rintro ⟨_,⟨s,p,rfl⟩,rfl⟩
    exact ⟨s,⟨g*p,P.mul_mem hg p.property⟩,mul_smul _ _ _⟩
  rintro ⟨s,p,rfl⟩
  exact ⟨_,⟨s,⟨g⁻¹*p,P.mul_mem (P.inv_mem hg) p.property⟩,mul_smul _ _ _⟩,smul_inv_smul _ _⟩

def copies (P : Subgroup G) (σ : Equiv.Perm S) :
    SubMulAction P (Set (Vertex G S)) where
  carrier := {U | ∃ f, Frame σ f ∧ f '' (slice P S) = U}
  smul_mem' := by
    rintro g _ ⟨f,hf,rfl⟩
    have h := (frame_translate (S:=S) g.val).comp hf
    rw [one_mul] at h
    exact ⟨_,h,(Set.image_image (f := f) (g := MulAction.toPerm g.val) (slice P S)).symm⟩

theorem base_mem (z : G) : z • slice P S ∈ copies P 1 :=
  ⟨_,frame_translate z,rfl⟩

theorem shifted [P.Normal] (z : G) (p : P) :
    p.val • z • slice P S = z • slice P S := by
  have h : z⁻¹*p.val*z ∈ P := by
    simpa using Subgroup.Normal.conj_mem (inferInstance : P.Normal) _ p.property z⁻¹
  have e : (z⁻¹*p.val*z) • slice P S = slice P S := fixed P S h
  rw [mul_smul,mul_smul] at e
  exact (inv_smul_eq_iff.mp e)

theorem desc [Finite G] [P.Normal] {U : Set (Vertex G S)} (mem : U ∈ copies P σ)
    (fix : ∀ g : P, g.val • U = U) : U ∈ orbit G (slice P S) := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨f,hf,rfl⟩ := mem
  obtain ⟨y,hy⟩ := hf 1
  refine ⟨y⁻¹,Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · rintro _ ⟨_,⟨s,p,rfl⟩,rfl⟩
    obtain ⟨r,rfl⟩ := σ.surjective s
    have mem : y⁻¹ • point (σ r) 1 ∈ f '' (slice P S) := by
      exact ⟨point r 1,start P r,by rw [hy,point_right,inv_inv,one_mul]⟩
    have h : y⁻¹*p.val*y ∈ P := by
      simpa using Subgroup.Normal.conj_mem (inferInstance : P.Normal) _ p.property y⁻¹
    have inc := Set.smul_mem_smul_set (a:=y⁻¹*p.val*y) mem
    rw [fix ⟨_,h⟩,mul_smul,mul_smul,smul_inv_smul] at inc
    exact inc
  · rw [Set.ncard_image_of_injective _ f.injective]
    exact (Set.ncard_image_of_injective (slice P S)
      (show Function.Injective (y⁻¹ • ·) from fun _ _ h => smul_left_cancel _ h)).symm.le


end
end Gillibert.General.Residue
end

section
/-! # Restricting arbitrary point-clique symmetries to a Sylow slice -/
namespace Gillibert.General.Residue
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionFixedSlice {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] [Finite G] {S : Set G}
    {P : Subgroup G} {σ : Equiv.Perm S} {f : Equiv.Perm (Vertex G S)}

theorem equal (h : Frame σ f) : Nat.card (copies P (1 : Equiv.Perm S)) =
    Nat.card (copies P σ) := by
  let shift (b : copies P (1 : Equiv.Perm S)) : copies P σ := ⟨f '' b.val,by
    obtain ⟨_,g,hg,rfl⟩ := b
    have e := h.comp hg
    rw [mul_one] at e
    exact ⟨_,e,(Set.image_image (f := g) (g := f) (slice P S)).symm⟩⟩
  apply Nat.card_congr
  refine Equiv.ofBijective shift ⟨?_,?_⟩
  · intro b c eq
    exact Subtype.ext (Set.image_injective.mpr f.injective
      (congrArg (fun u : copies P σ => u.val) eq))
  rintro ⟨_,g,hg,rfl⟩
  have e := h.inv.comp hg
  rw [inv_mul_cancel] at e
  refine ⟨⟨_,_,e,rfl⟩,Subtype.ext ?_⟩
  change f '' ((f⁻¹*g) '' (slice P S)) = g '' slice P S
  rw [Set.image_image]
  exact congrArg (· '' slice P S) (show f ∘ (f⁻¹*g) = g from funext fun v =>
    f.apply_symm_apply (g v))

theorem restrict {p : ℕ} [Fact p.Prime] [P.Normal] (gp : IsPGroup p P)
    (cop : (Nat.card P).Coprime P.index) (h : Frame σ f) :
    ∃ k : Equiv.Perm (Vertex G S), Frame σ k ∧ k '' slice P S = slice P S := by
  have : Finite (Vertex G S) := finite_vertex
  have asc (U : Set (Vertex G S)) (m : U ∈ orbit G (slice P S)) :
      U ∈ copies P 1 ∧ ∀ g : P, g.val • U = U := by
    obtain ⟨z,rfl⟩ := m
    exact ⟨base_mem _,shifted _⟩
  obtain ⟨U,mem,fix⟩ := count gp cop _ (fixed P S) _ _ (equal h)
    (fun _ m e => desc m e) asc
  obtain ⟨z,rfl⟩ := desc mem fix
  obtain ⟨g,hg,e⟩ := mem
  have k := (frame_translate (S:=S) z⁻¹).comp hg
  rw [one_mul] at k
  refine ⟨_,k,?_⟩
  change (fun v => MulAction.toPerm z⁻¹ (g v)) '' slice P S = _
  rw [← Set.image_image (f := g) (g := MulAction.toPerm z⁻¹),e]
  exact inv_smul_smul z _


end
end Gillibert.General.Residue
end

section
/-! # The subgraph induced by a Sylow slice is the projection onto that factor -/
namespace Gillibert.General.Residue
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionModel {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] {S : Set G} {P : Subgroup G}
    {σ : Equiv.Perm S} {l : Vertex G S → X} {r : Vertex G S → Y}
    {d : X → S} {e : Y → S} {U : X → X → Prop} {T : Y → Y → Prop}
    [MulAction G X] [MulAction G Y]

theorem model [Nontrivial S] (cycle : σ.IsCycleOn Set.univ)
    (pair : Rotation.Pair (ManyPower.arcs σ) U T d e l r)
    (rp : Projection P r) (ld : ∀ a, d (l a) = a.1) (re : ∀ a, e (r a) = a.1)
    (sys : Rotation.System P U d σ) :
    ∃ k : slice P S ≃ X, (∀ a, d (k a) = a.val.1) ∧
      ∀ a b, U (k a) (k b) ↔ ManyPower.arcs σ a.val b.val := by
  let k := fun a : slice P S => l a.val
  have base (a : slice P S) : r a.val = r (point a.val.1 1) := by
    obtain ⟨_,s,p,rfl⟩ := a
    exact rp.quot_eq p _
  have bij : Function.Bijective k := by
    constructor
    · intro a b eq
      have tag : a.val.1 = b.val.1 :=
        (ld _).symm.trans ((congrArg d eq).trans (ld _))
      exact Subtype.ext (pair.injective (Prod.ext eq (by change r a.val = r b.val; rw [base,base,tag])))
    intro x
    obtain ⟨v,hv,kv⟩ := pair.mix x (r (point (d x) 1)) (re (point (d x) 1)).symm
    obtain ⟨p,hp⟩ := (rp.fibers _ _).mp kv
    exact ⟨⟨v,d x,p,hp⟩,hv⟩
  refine ⟨Equiv.ofBijective k bij,fun a => ld _,?_⟩
  intro a b
  rw [pair.arcs]
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  have tag : b.val.1 = σ a.val.1 := by
    rw [← ld,← ld]
    exact sys.next h
  rw [base,base,tag]
  have ne := cycle.apply_ne Set.nontrivial_univ (Set.mem_univ a.val.1)
  exact ((pair.arcs _ _).mp ⟨adj_pt _ _ _ ne.symm,rfl⟩).2


end
end Gillibert.General.Residue
end

section
/-! # A transitive action on a palette need not contain the chosen cyclic ordering -/
namespace Gillibert.General.Residue
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {V G I : Type} [Group G] [MulAction G V] [Finite I] [Nonempty I]
    [Finite V] {R : V → V → Prop} {c : V → I} {σ : Equiv.Perm I}

theorem power_fiber (sys : Rotation.System G R c σ)
    (T : V → V → Prop) (edges : ∀ a b, R a b ↔ T a b ∧ σ (c a) = c b)
    (tr : ∀ x y, ∃ (f : T ≃r T) (τ : Equiv.Perm I), f x = y ∧
      (∀ a, c (f a) = τ (c a)) ∧ (c x = c y → τ = 1))
    {p n : ℕ} (hp : p.Prime) (size : Nat.card G = p^n) (small : Nat.card I ≤ p) :
    Tour R := by
  have : Fact p.Prime := ⟨hp⟩
  let H := T ≃r T
  have : Finite H := DFunLike.finite _
  let M := ManyPower.palette H c
  let W := Preservers M c
  have : W.Normal := ManyPower.normal H c
  have lift (x y : V) : ∃ f : M, f • x = y ∧ (c x = c y → f ∈ W) := by
    obtain ⟨f,τ,e,h,eq⟩ := tr x y
    have mem : f ∈ M := by
      intro a b
      change c a = c b ↔ c (f a) = c (f b)
      rw [h,h,τ.injective.eq_iff]
    refine ⟨⟨f,mem⟩,e,?_⟩
    intro same v
    exact (h v).trans (by rw [eq same];rfl)
  have trans : Transitive M V := fun x y => (lift x y).imp fun _ h => h.1
  have same (x : V) : orbit W x = orbit (⊤ : Subgroup G) x := by
    rw [sys.top_orbit]
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact g.property x
    · intro h
      obtain ⟨f,e,m⟩ := lift x y
      exact ⟨⟨f,m (Eq.symm h)⟩,e⟩
  have low : ManyPower.Few W V p := by
    obtain ⟨a,ma⟩ := Rotation.few sys small
    exact ⟨a,fun z => by simpa only [same] using ma z⟩
  have lay : Layers W R := by
    refine ⟨sys.base,?_,?_⟩
    · intro g x y xy
      obtain ⟨t,e⟩ := (edges x y).mp xy
      exact (edges _ _).mpr ⟨g.val.val.map_rel_iff.mpr t,by
        rw [show c (g • x) = c x from g.property x,show c (g • y) = c y from g.property y,e]⟩
    intro x y z xy xz
    apply mem_orbit_iff.mp
    rw [same]
    exact mem_orbit_iff.mpr (sys.layers.follows xy xz)
  obtain ⟨v,_⟩ := sys.onto (Classical.arbitrary I)
  obtain ⟨m,_,d⟩ := (Nat.dvd_prime_pow hp).mp
    (show (stabilizer G v).index ∣ p^n by rw [← size];exact Subgroup.index_dvd_card _)
  exact ManyPower.power_orbits trans low lay (n := m) (fun x => by
    rw [normal_card (W := W) trans x v,same,sys.top_orbit,← sys.orbit_eq,orbit_card,d])


end
end Gillibert.General.Residue
end

section
/-! # Transitivity of the point-clique action on the projected system -/
namespace Gillibert.General.Residue
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSliceMove {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] {S : Set G} {P : Subgroup G} {p n : ℕ}

def Symmetry (S : Set G) : Prop :=
  ∀ s t : S, ∃ (τ : Equiv.Perm S) (f : Equiv.Perm (Vertex G S)), τ s = t ∧ Frame τ f

theorem same_layer (x y : Vertex G S) (hx : x ∈ slice P S) (hy : y ∈ slice P S)
    (same : x.1 = y.1) : ∃ g : P, g.val • x = y := by
  obtain ⟨s,a,rfl⟩ := hx
  obtain ⟨t,b,rfl⟩ := hy
  change s = t at same
  subst t
  exact ⟨b*a⁻¹,by rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]⟩

variable [Finite G] [P.Normal] (gp : IsPGroup p P)
    (cop : (Nat.card P).Coprime P.index) (tr : Symmetry S)
include gp cop tr

theorem move [Fact p.Prime] (x y : slice P S) :
    ∃ (τ : Equiv.Perm S) (f : Equiv.Perm (Vertex G S)),
      Frame τ f ∧ f '' slice P S = slice P S ∧ f x.val = y.val ∧
        (x.val.1 = y.val.1 → τ = 1) := by
  obtain ⟨τ,f,e,h,k⟩ : ∃ (τ : Equiv.Perm S) (f : Equiv.Perm (Vertex G S)),
      τ x.val.1 = y.val.1 ∧ Frame τ f ∧ (x.val.1 = y.val.1 → τ = 1) := by
    by_cases same : x.val.1 = y.val.1
    · exact ⟨1,1,same,frame_one,fun _ => rfl⟩
    obtain ⟨τ,f,e,h⟩ := tr x.val.1 y.val.1
    exact ⟨τ,f,e,h,fun u => (same u).elim⟩
  obtain ⟨r,hr,img⟩ := restrict gp cop h
  have inside : r x.val ∈ slice P S := by
    exact img.subset (Set.mem_image_of_mem r x.property)
  obtain ⟨g,eg⟩ := same_layer _ _ inside y.property ((hr.color _).trans e)
  have link := (frame_translate (S:=S) g.val).comp hr
  rw [one_mul] at link
  refine ⟨τ,_,link,?_,eg,k⟩
  change (fun v => MulAction.toPerm g.val (r v)) '' slice P S = _
  rw [← Set.image_image (f := r) (g := MulAction.toPerm g.val),img]
  exact fixed P S g.property

theorem projected [Fact p.Prime] {d : X → S} (e : slice P S ≃ X)
    (ld : ∀ a, d (e a) = a.val.1)
    (T : X → X → Prop)
    (edges : ∀ a b, T (e a) (e b) ↔ (gGraph G S).Adj a.val b.val)
    (x y : X) :
    ∃ (f : T ≃r T) (τ : Equiv.Perm S), f x = y ∧
      (∀ a, d (f a) = τ (d a)) ∧ (d x = d y → τ = 1) := by
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  obtain ⟨τ,f,h,img,eq,k⟩ := move gp cop tr a b
  have iff (v : Vertex G S) : v ∈ slice P S ↔ f v ∈ slice P S := by
    conv_rhs => rw [← img]
    refine ⟨Set.mem_image_of_mem f,?_⟩
    rintro ⟨u,hu,eq⟩
    exact (f.injective eq) ▸ hu
  let r := Equiv.subtypeEquiv f iff
  let g := e.symm.trans (r.trans e)
  have rule (z : slice P S) : g (e z) = e (r z) := by simp [g]
  have preserve (x y : X) : T (g x) (g y) ↔ T x y := by
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [rule,rule,edges,edges]
    change (gGraph G S).Adj (f u.val) (f v.val) ↔ _
    exact ⟨fun uv => by simpa using h.inv.adj uv,h.adj⟩
  refine ⟨⟨g,fun {_ _} => preserve _ _⟩,τ,?_,?_,?_⟩
  · exact (rule a).trans (congrArg e (Subtype.ext eq))
  · intro x
    obtain ⟨u,rfl⟩ := e.surjective x
    change d (g (e u)) = _
    rw [rule,ld,ld]
    exact h.color _
  rw [ld,ld]
  exact k


end
end Gillibert.General.Residue
end

section
/-! # Nilpotent groups with tag-transitive automorphisms preserving point cliques -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionFrameResult {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] [Finite G] [Group.IsNilpotent G] {S : Set G} [Nontrivial S]
    {σ : Equiv.Perm S} (hc : (gGraph G S).Connected)
    (tr : Residue.Symmetry S) (cycle : σ.IsCycleOn Set.univ)
include hc tr cycle

theorem Residue.factor {p n : ℕ} (Q : Subgroup G)
    (cop : (Nat.card Q).Coprime Q.index) (hp : p.Prime) (size : Q.index = p^n)
    (l : Vertex G S → X) (onto : Function.Surjective l)
    (fibers : ∀ x y, l x = l y ↔ x ∈ orbit Q y) (bound : Nat.card S ≤ p) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Fact p.Prime := ⟨hp⟩
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := Tri.complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
  have sys := Rotation.system hc cycle
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp co lp rp hd he
  obtain ⟨k,col,link⟩ := model cycle pair rp hd he left
  let T (a b : X) := (gGraph G S).Adj (k.symm a).val (k.symm b).val
  have ed (a b : slice P S) : T (k a) (k b) ↔ (gGraph G S).Adj a.val b.val := by simp [T]
  have GP : IsPGroup p P := IsPGroup.of_card (card.trans size)
  have cp : (Nat.card P).Coprime P.index := by rw [cmp.symm.index_eq_card];exact co
  refine power_fiber left T ?_ (projected GP cp tr k col T ed) hp (card.trans size) bound
  intro x y
  obtain ⟨a,rfl⟩ := k.surjective x
  obtain ⟨b,rfl⟩ := k.surjective y
  rw [link,col,col,ed]
  rfl

theorem nil_framed_ordered (vt : IsVertexTransitive (gGraph G S))
    (low : ∀ p : ℕ, p.Prime → p < Nat.card S →
      ∃ b : S, ∀ s : S, s ≠ b → Rotation.interchange p s (σ s)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have all : Rotation.towers G (ManyPower.arcs σ) := by
    intro Q co p n hp size X l onto fibers
    rcases lt_or_ge p (Nat.card S) with lt|le
    · exact Tri.small_factor hc vt cycle Q co hp size l onto fibers lt
        (Rotation.small_of_pairs hc cycle low)
    exact Residue.factor hc tr cycle Q co hp size l onto fibers le
  have tour := Rotation.merge (Rotation.system hc cycle) cycle (Tri.uniform hc vt cycle) all
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path
    (point (Classical.arbitrary S) 1)

omit cycle in
theorem nil_framed (vt : IsVertexTransitive (gGraph G S))
    (a : S) (least : ∀ p : ℕ, p.Prime → p ∣ orderOf (a:G) → Nat.card S ≤ p) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact nil_framed_ordered hc tr cyc vt (fun p hp small =>
    ⟨a,fun s _ => Rotation.interchange_of_coprime hp s _ (fun h =>
      small.not_ge (least p hp (by rwa [equal_orders vt a s])))⟩)


end
end Gillibert.General
end

section
/-! # Enlarging a slice by changes which keep a predecessor and a successor

For three tags, any image of a point clique can be changed to a point
clique by replacing its third vertex while retaining the other two.
The two retained vertices give precisely the overlaps needed in each
direction of the projected graph.
-/
namespace Gillibert.General.Slab
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

section
variable {V X : Type} {R : V → V → Prop} {U : X → X → Prop}

def bridge (R : V → V → Prop) (x y : V) :=
  (∃ z, R x z ∧ R y z) ∧ ∃ z, R z x ∧ R z y

def chain (R : V → V → Prop) := EqvGen (bridge R)

theorem chain_map (f : V → X) (act : ∀ {x y}, R x y → U (f x) (f y))
    {x y : V} (h : chain R x y) : chain U (f x) (f y) := by
  refine equiv_of_arcs f ?_ h
  rintro a b ⟨⟨z,az,bz⟩,⟨w,wa,wb⟩⟩
  exact .rel _ _ ⟨⟨f z,act az,act bz⟩,⟨f w,act wa,act wb⟩⟩

theorem chain_iso (f : R ≃r R) {x y : V} (h : chain R x y) :
    chain R (f x) (f y) := chain_map f (fun {_ _} a => f.map_rel_iff.mpr a) h

end

local instance actionSlab {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {P : Subgroup G} {σ : Equiv.Perm S}

def room (P : Subgroup G) (σ : Equiv.Perm S) : Set (Vertex G S) :=
  {v | ∃ u ∈ Residue.slice P S, chain (ManyPower.arcs σ) v u}

theorem point_mem (P : Subgroup G) (σ : Equiv.Perm S) (s : S) :
    point s 1 ∈ room P σ := ⟨_,Residue.start P s,.refl _⟩

theorem translate (σ : Equiv.Perm S) : Stable G (ManyPower.arcs σ) :=
  fun k {_ _} e => ⟨ManyPower.right_stable k e.1,e.2⟩

def shift (σ : Equiv.Perm S) (g : G) : ManyPower.arcs σ ≃r ManyPower.arcs σ where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    change ManyPower.arcs σ (g • x) (g • y) ↔ _
    exact ⟨fun h => by simpa using translate σ g⁻¹ h,translate σ g⟩

theorem fixed (P : Subgroup G) (σ : Equiv.Perm S) :
    P ≤ stabilizer G (room P σ) := by
  have act (g : G) (hg : g ∈ P) {v : Vertex G S} (hv : v ∈ room P σ) :
      g • v ∈ room P σ := by
    obtain ⟨u,hu,h⟩ := hv
    have e : g • Residue.slice P S = Residue.slice P S := Residue.fixed P S hg
    exact ⟨g • u,e.subset (Set.smul_mem_smul_set (a:=g) hu),
      chain_iso (shift σ g) h⟩
  intro g hg
  rw [mem_stabilizer_iff]
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact act g hg hu
  intro hv
  exact ⟨_,act g⁻¹ (P.inv_mem hg) hv,smul_inv_smul _ _⟩

theorem closed (f : ManyPower.arcs σ ≃r ManyPower.arcs σ) {x y : Vertex G S}
    (mem : x ∈ f '' room P σ) (h : chain (ManyPower.arcs σ) y x) :
    y ∈ f '' room P σ := by
  obtain ⟨a,⟨u,hu,e⟩,rfl⟩ := mem
  have k := chain_iso f.symm h
  rw [f.symm_apply_apply] at k
  exact ⟨_,⟨u,hu,.trans _ _ _ k e⟩,f.apply_symm_apply _⟩


end
end Gillibert.General.Slab
end

section
/-! # Along the enlarged slice one-step overlap arguments work in both directions -/
namespace Gillibert.General.Slab
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V X Y P Q I : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    [Finite X] [Finite Y] {U : X → X → Prop} {T : Y → Y → Prop}
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    (h : Rotation.Product P Q R U T d e l r σ)
include h

omit [Finite X] [Finite Y] in
theorem chain_color {a b : Y} (edge : chain T a b) : e a = e b := by
  induction edge with
  | rel x y m =>
    obtain ⟨z,xz,yz⟩ := m.1
    exact σ.injective ((h.right.next xz).symm.trans (h.right.next yz))
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

variable [Finite V]

theorem transport (f : R ≃r R) {v w : V} (eq : l v = l w)
    (connected : chain T (r v) (r w)) :
    nb U (l (f v)) = nb U (l (f w)) := by
  have aux {a b : Y} (path : chain T a b) : ∀ i j,
      r i = a → r j = b → l i = l j → nb U (l (f i)) = nb U (l (f j)) := by
    induction path with
    | rel a b m =>
      intro i j fi fj ij
      obtain ⟨z,az,bz⟩ := m.1
      obtain ⟨x,ix⟩ := h.left.base.out (l i)
      obtain ⟨u,hx,hz⟩ := h.mix x z (by rw [h.left.next ix,h.right.next az,h.compatible,fi])
      have iu := (h.arcs i u).mpr (by rw [fi,hx,hz];exact ⟨ix,az⟩)
      have ju := (h.arcs j u).mpr (by rw [fj,hx,hz,← ij];exact ⟨ix,bz⟩)
      exact h.common_image f i j ij ((Set.ncard_pos (Set.toFinite _)).mpr ⟨u,iu,ju⟩)
    | refl a =>
      intro i j fi fj ij
      rw [h.injective (Prod.ext ij (fi.trans fj.symm))]
    | symm a b _ ih =>
      intro i j fi fj ij
      exact (ih j i fj fi ij.symm).symm
    | trans a b c ab _ first last =>
      intro i j fi fj ij
      obtain ⟨z,hz,kz⟩ := h.mix (l i) b (by rw [h.compatible,fi,chain_color h ab])
      exact (first i z fi kz hz.symm).trans (last z j kz fj (hz.trans ij))
  exact aux connected v w rfl rfl eq

theorem transport_back (f : R ≃r R) {v w : V} (eq : l v = l w)
    (connected : chain T (r v) (r w)) :
    nb (Rotation.rev U) (l (f v)) = nb (Rotation.rev U) (l (f w)) := by
  have path : chain (Rotation.rev T) (r v) (r w) := by
    apply equiv_of_arcs id _ connected
    exact fun {_ _} a => .rel _ _ ⟨a.2,a.1⟩
  exact transport h.reverse (Rotation.rev_iso f) eq path


end
end Gillibert.General.Slab
end

section
/-! # The fixed enlarged slices are precisely the translates -/
namespace Gillibert.General.Slab
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSlabCone {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] [Finite G] {S : Set G} {P : Subgroup G} {σ : Equiv.Perm S}
    (three : Nat.card S = 3) (cycle : σ.IsCycleOn Set.univ)
include three cycle

theorem triangle (P : Subgroup G) (f : ManyPower.arcs σ ≃r ManyPower.arcs σ) :
    ∃ z : G, ∀ t : S, point t z ∈ f '' room P σ := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let a := Classical.arbitrary S
  have step (i : S) : ManyPower.arcs σ (point i 1) (point (σ i) 1) :=
    ⟨adj_pt _ _ _ (Tri.frame_cycle three σ cycle i).1,rfl⟩
  let u := f (point a 1)
  let v := f (point (σ a) 1)
  let w := f (point (σ (σ a)) 1)
  have uv : ManyPower.arcs σ u v := f.map_rel_iff.mpr (step _)
  have vw : ManyPower.arcs σ v w := f.map_rel_iff.mpr (step _)
  have k := Tri.frame_cycle three σ cycle a
  have last : σ (σ (σ a)) = a :=
    (Tri.orient_pair three σ cycle a _ k.2.1).resolve_left k.2.2
  have wu : ManyPower.arcs σ w u := f.map_rel_iff.mpr (by
    have := step (σ (σ a))
    rwa [last] at this)
  obtain ⟨_,z,zu,zv⟩ := (Two.adj_iff_points _ _).mp uv.1
  have mem (s : S) : f (point s 1) ∈ f '' room P σ :=
    Set.mem_image_of_mem _ (point_mem _ _ _)
  refine ⟨z,?_⟩
  intro t
  by_cases ut : u.1 = t
  · rw [← ut,zu];exact mem _
  by_cases vt : v.1 = t
  · rw [← vt,zv];exact mem _
  have eq := Tri.color_eq three u.1 v.1 w.1 t uv.1.1 wu.1.1.symm vw.1.1 ut vt
  rw [← eq]
  have first : ManyPower.arcs σ (point w.1 z) u :=
    ⟨by simpa only [zu] using adj_pt _ _ z wu.1.1,wu.2⟩
  have back : ManyPower.arcs σ v (point w.1 z) :=
    ⟨by simpa only [zv] using adj_pt _ _ z vw.1.1,vw.2⟩
  exact closed f (mem _) (.rel _ _ ⟨⟨u,first,wu⟩,⟨v,back,vw⟩⟩)

theorem desc [P.Normal] (f : ManyPower.arcs σ ≃r ManyPower.arcs σ)
    (fix : ∀ g : P, g.val • (f '' room P σ) = f '' room P σ) :
    f '' room P σ ∈ orbit G (room P σ) := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨z,hz⟩ := triangle three cycle P f
  refine ⟨z⁻¹,Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · rintro _ ⟨_,⟨_,⟨s,p,rfl⟩,edge⟩,rfl⟩
    have mem : z⁻¹ • point s 1 ∈ f '' room P σ := by rw [point_right,inv_inv,one_mul];exact hz _
    have h : z⁻¹*p.val*z ∈ P := by
      simpa using Subgroup.Normal.conj_mem (inferInstance : P.Normal) _ p.property z⁻¹
    have inc := Set.smul_mem_smul_set (a:=z⁻¹*p.val*z) mem
    rw [fix ⟨_,h⟩,mul_smul,mul_smul,smul_inv_smul] at inc
    exact closed f inc (chain_iso (shift σ z⁻¹) edge)
  · rw [Set.ncard_image_of_injective _ f.injective]
    exact (Set.ncard_image_of_injective (room P σ)
      (show Function.Injective (z⁻¹ • ·) from fun _ _ h => smul_left_cancel _ h)).symm.le


end
end Gillibert.General.Slab
end

section
/-! # A rotation of the three colors can be chosen to stabilize the enlarged slice -/
namespace Gillibert.General.Slab
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSlabCount {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {P : Subgroup G} {σ : Equiv.Perm S}

def copies (P : Subgroup G) (σ τ : Equiv.Perm S) :
    SubMulAction P (Set (Vertex G S)) where
  carrier := {U | ∃ f : ManyPower.arcs σ ≃r ManyPower.arcs σ,
    (∀ x, (f x).1 = τ x.1) ∧ f '' room P σ = U}
  smul_mem' := by
    rintro g _ ⟨f,hf,rfl⟩
    exact ⟨f.trans (shift σ g.val),hf,(Set.image_image (f := f) (g := shift σ g.val)
      (room P σ)).symm⟩

theorem equal (f : ManyPower.arcs σ ≃r ManyPower.arcs σ) (h : ∀ x, (f x).1 = σ x.1) :
    Nat.card (copies P σ 1) = Nat.card (copies P σ σ) := by
  let next (b : copies P σ 1) : copies P σ σ := ⟨f '' b.val,by
    obtain ⟨_,g,hg,rfl⟩ := b
    exact ⟨g.trans f,fun x => (h _).trans (congrArg σ (hg x)),
      (Set.image_image (f:=g) (g:=f) _).symm⟩⟩
  apply Nat.card_congr
  refine Equiv.ofBijective next ⟨?_,?_⟩
  · intro b c eq
    exact Subtype.ext (Set.image_injective.mpr f.injective
      (congrArg (fun u : copies P σ σ => u.val) eq))
  rintro ⟨_,g,hg,rfl⟩
  have inv (x : Vertex G S) : (f.symm (g x)).1 = x.1 := by
    apply σ.injective
    rw [← h,f.apply_symm_apply,hg]
  refine ⟨⟨_,g.trans f.symm,inv,rfl⟩,Subtype.ext ?_⟩
  change f '' ((g.trans f.symm) '' room P σ) = g '' room P σ
  rw [Set.image_image]
  exact congrArg (· '' room P σ) (show (fun v => f ((g.trans f.symm) v)) = g
    from funext fun v => f.apply_symm_apply (g v))

theorem restrict [Finite G] {p : ℕ} [Fact p.Prime] [P.Normal] (gp : IsPGroup p P)
    (cop : (Nat.card P).Coprime P.index) (three : Nat.card S = 3)
    (cycle : σ.IsCycleOn Set.univ) (tr : Tri.palette S) :
    ∃ k : ManyPower.arcs σ ≃r ManyPower.arcs σ,
      (∀ x, (k x).1 = σ x.1) ∧ k '' room P σ = room P σ := by
  have : Finite (Vertex G S) := finite_vertex
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u,hu⟩ := Tri.shift three cycle tr
  let f : ManyPower.arcs σ ≃r ManyPower.arcs σ := {
    toEquiv := u.toEquiv
    map_rel_iff' := by
      intro x y
      change ((gGraph G S).Adj (u x) (u y) ∧ σ (u x).1 = (u y).1) ↔ _
      rw [u.map_adj_iff,hu,hu,σ.injective.eq_iff]
      rfl }
  have asc (U : Set (Vertex G S)) (m : U ∈ orbit G (room P σ)) :
      U ∈ copies P σ 1 ∧ ∀ g : P, g.val • U = U := by
    obtain ⟨z,rfl⟩ := m
    refine ⟨⟨shift σ z,fun _ => rfl,rfl⟩,?_⟩
    intro g
    have h : z⁻¹*g.val*z ∈ P := by
      simpa using Subgroup.Normal.conj_mem (inferInstance : P.Normal) _ g.property z⁻¹
    have e : (z⁻¹*g.val*z) • room P σ = room P σ := fixed P σ h
    rw [mul_smul,mul_smul] at e
    exact inv_smul_eq_iff.mp e
  have dn (U : Set (Vertex G S)) (m : U ∈ copies P σ 1)
      (fix : ∀ g : P, g.val • U = U) : U ∈ orbit G (room P σ) := by
    obtain ⟨g,_,rfl⟩ := m
    exact desc three cycle g fix
  obtain ⟨U,⟨g,hg,rfl⟩,fix⟩ := Residue.count gp cop _ (fixed P σ) _ _ (equal f hu) dn asc
  obtain ⟨z,hz⟩ := desc three cycle g fix
  refine ⟨g.trans (shift σ z⁻¹),hg,?_⟩
  change (fun v => shift σ z⁻¹ (g v)) '' room P σ = _
  rw [← Set.image_image (f:=g) (g:=shift σ z⁻¹),← hz]
  exact inv_smul_smul z _


end
end Gillibert.General.Slab
end

section
/-! # Equal sizes of the fibers on an invariant union of classes -/
namespace Gillibert.General.Slab
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {V X I : Type} {σ : Equiv.Perm I} {d : X → I} {l : V → X}

theorem bundle (move : ∀ x y, d y = d x →
    ∃ g : Equiv.Perm V, ∀ u, l u = x ↔ l (g u) = y) (x : X) :
    {u : V | d (l u) = d x}.ncard =
      {y : X | d y = d x}.ncard * {u : V | l u = x}.ncard := by
  let L := {y : X | d y = d x}
  let A := {u : V | l u = x}
  let B := {u : V | d (l u) = d x}
  choose g hg using fun y : L => move x y.val y.property
  let f (z : L × A) : B := ⟨g z.1 z.2.val,by
    change d (l _) = d x
    rw [(hg z.1 _).mp z.2.property];exact z.1.property⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨y,u⟩ ⟨z,w⟩ e
      have eq : g y u.val = g z w.val := congrArg Subtype.val e
      have a : y = z := Subtype.ext (((hg _ _).mp u.property).symm.trans
        ((congrArg l eq).trans ((hg _ _).mp w.property)))
      subst z
      exact Prod.ext rfl (Subtype.ext ((g y).injective eq))
    rintro ⟨u,hu⟩
    let y : L := ⟨l u,hu⟩
    refine ⟨(y,⟨(g y).symm u,(hg y _).mpr ?_⟩),Subtype.ext ((g y).apply_symm_apply _)⟩
    rw [Equiv.apply_symm_apply]
  have e := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at e
  exact e.symm

theorem uniform [Finite I] [Finite X] (cycle : σ.IsCycleOn Set.univ)
    (size : ∀ x y : X, {z | d z = d x}.ncard = {z | d z = d y}.ncard)
    (move : ∀ x y, d y = d x → ∃ g : Equiv.Perm V, ∀ u, l u = x ↔ l (g u) = y)
    (f : Equiv.Perm V) (col : ∀ x, d (l (f x)) = σ (d (l x))) (x y : X) :
    {u | l u = x}.ncard = {u | l u = y}.ncard := by
  obtain ⟨n,hn⟩ := Equiv.Perm.IsCycleOn.exists_pow_eq' (Set.toFinite _) cycle
    (Set.mem_univ (d x)) (Set.mem_univ (d y))
  have lift (v : V) (k : ℕ) : d (l ((f^k) v)) = (σ^k) (d (l v)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,col,ih]
  have eq : {u | d (l u) = d y} = (f^n) '' {u | d (l u) = d x} := by
    ext z
    constructor
    · intro hz
      obtain ⟨v,rfl⟩ := (f^n).surjective z
      exact ⟨v,(σ^n).injective ((lift _ _).symm.trans (hz.trans hn.symm)),rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact (lift _ _).trans ((congrArg (σ^n) hu).trans hn)
  have e := congrArg Set.ncard eq
  rw [Set.ncard_image_of_injective _ (f^n).injective,bundle move,bundle move,size y x] at e
  exact Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (Set.toFinite {z | d z = d x})).mpr ⟨x,rfl⟩) e.symm


end
end Gillibert.General.Slab
end

section
/-! # Projecting a palette rotation which stabilizes the enlarged slice -/
namespace Gillibert.General.Slab
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V X Y P Q I : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    [Finite X] [Finite Y] [Finite V] [Finite I]
    {U : X → X → Prop} {T : Y → Y → Prop}
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    (h : Rotation.Product P Q R U T d e l r σ)
include h

theorem projected (A : Set V) (ne : A.Nonempty)
    (edges : ∀ x y, U x y → ∃ a ∈ A, ∃ b ∈ A, l a = x ∧ l b = y ∧ R a b)
    (links : ∀ a ∈ A, ∀ b ∈ A, l a = l b → chain T (r a) (r b))
    (move : ∀ x y, d y = d x →
      ∃ g : Equiv.Perm A, ∀ u, l u.val = x ↔ l (g u).val = y)
    (unif : ManyPower.Uniform (⊤ : Subgroup P) X)
    (cycle : σ.IsCycleOn Set.univ)
    (f : R ≃r R) (act : ∀ v, d (l (f v)) = σ (d (l v))) (stay : f '' A = A) :
    ∃ k : U ≃r U, ∀ x, d (k x) = σ (d x) := by
  let L := fun a : A => l a.val
  have within (v : V) : v ∈ A ↔ f v ∈ A := by
    conv_rhs => rw [← stay]
    refine ⟨Set.mem_image_of_mem f,?_⟩
    rintro ⟨u,hu,eq⟩
    exact (f.injective eq) ▸ hu
  let F : Equiv.Perm A := Equiv.subtypeEquiv f.toEquiv within
  have size (a b : X) : {z | d z = d a}.ncard = {z | d z = d b}.ncard := by
    rw [← h.left.top_orbit,← h.left.top_orbit,unif]
  obtain ⟨a,ha⟩ := ne
  obtain ⟨g,hg⟩ := Tensor.project_perm (l := L) F ⟨a,ha⟩
    (fun x => uniform (l:=L) cycle size move F (fun a => act a.val) x _)
  have pick (x : X) : ∃ v ∈ A, l v = x ∧ l (f v) = g x := by
    obtain ⟨v,hv,kv⟩ := hg x
    exact ⟨v.val,v.property,hv,kv⟩
  have preserve {x y : X} (xy : U x y) : U (g x) (g y) := by
    obtain ⟨u,hu,v,hv,ux,vy,uv⟩ := edges x y xy
    obtain ⟨b,hb,bx,gx⟩ := pick x
    obtain ⟨c,hc,cy,gy⟩ := pick y
    have ub := ux.trans bx.symm
    have vc := vy.trans cy.symm
    have out := transport h f ub (links u hu b hb ub)
    have back := transport_back h f vc (links v hv c hc vc)
    have e := ((h.arcs _ _).mp (f.map_rel_iff.mpr uv)).1
    rw [← gx,← gy]
    exact (Set.ext_iff.mp back _).mp ((Set.ext_iff.mp out _).mp e)
  have iff (x y : X) : U (g x) (g y) ↔ U x y := by
    let j := Equiv.prodCongr g g
    have step (z : X × X) : U (j.symm z).1 (j.symm z).2 → U z.1 z.2 := by
      intro e
      simpa [j] using preserve e
    simpa [j] using Core.stable_iff j.symm (fun z => U z.1 z.2) step (g x,g y)
  refine ⟨⟨g,fun {_ _} => iff _ _⟩,?_⟩
  intro x
  obtain ⟨v,_,rfl,eq⟩ := pick x
  change d (g _) = _
  rw [← eq,act]

omit [Finite X] [Finite Y] [Finite V] [Finite I] h in
theorem transitive (sys : Rotation.System P U d σ) (f : U ≃r U)
    (color : ∀ x, d (f x) = σ (d x)) : VT U := by
  intro u v
  induction sys.base.linked u v with
  | refl x => exact ⟨RelIso.refl _,rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨g,rfl⟩ := ih
    exact ⟨g.symm,g.symm_apply_apply _⟩
  | trans _ _ _ _ _ i j =>
    obtain ⟨g,rfl⟩ := i
    obtain ⟨k,rfl⟩ := j
    exact ⟨g.trans k,rfl⟩
  | rel x y e =>
    obtain ⟨g,hg⟩ := (show y ∈ orbit P (f x) by
      rw [sys.orbit_eq];exact (sys.next e).trans (color x).symm)
    exact ⟨f.trans (sys.iso g),hg⟩


end
end Gillibert.General.Slab
end

section
/-! # The hypotheses of the projection argument for Sylow factors -/
namespace Gillibert.General.Slab
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSlabModel {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] {S : Set G} {P Q : Subgroup G}
    {σ : Equiv.Perm S} {l : Vertex G S → X} {r : Vertex G S → Y}
    {d : X → S} {e : Y → S} {U : X → X → Prop} {T : Y → Y → Prop}
    [MulAction G X] [MulAction G Y]
    (h : Rotation.Product P Q (ManyPower.arcs σ) U T d e l r σ)
    (lp : Projection Q l) (rp : Projection P r)
    (ld : ∀ a, d (l a) = a.1) (re : ∀ a, e (r a) = a.1)
include h

include rp re in
theorem right (a : Vertex G S) (ma : a ∈ room P σ) :
    chain T (r a) (r (point a.1 1)) := by
  obtain ⟨_,⟨s,g,rfl⟩,m⟩ := ma
  have t := chain_map r (fun {_ _} k => ((h.arcs _ _).mp k).2) m
  change chain T (r a) (r (g • point s 1)) at t
  rw [rp.quot_eq] at t
  have eq : a.1 = s := (re _).symm.trans ((chain_color h t).trans (re _))
  rwa [eq]

include rp re ld in
theorem links (a : Vertex G S) (ma : a ∈ room P σ)
    (b : Vertex G S) (mb : b ∈ room P σ) (same : l a = l b) : chain T (r a) (r b) := by
  have eq : a.1 = b.1 := (ld _).symm.trans ((congrArg d same).trans (ld _))
  have k := right h rp re a ma
  rw [eq] at k
  exact .trans _ _ _ k (.symm _ _ (right h rp re b mb))

include rp re in
theorem edges [Nontrivial S] (cycle : σ.IsCycleOn Set.univ)
    (x y : X) (xy : U x y) :
    ∃ a ∈ room P σ, ∃ b ∈ room P σ, l a = x ∧ l b = y ∧ ManyPower.arcs σ a b := by
  have rep (z : X) : ∃ v ∈ room P σ, l v = z ∧ r v = r (point (d z) 1) := by
    obtain ⟨v,hv,kv⟩ := h.mix z (r (point (d z) 1)) (re (point (d z) 1)).symm
    obtain ⟨p,hp⟩ := (rp.fibers _ _).mp kv
    exact ⟨v,⟨v,⟨d z,p,hp⟩,.refl _⟩,hv,kv⟩
  obtain ⟨a,ma,ha,ka⟩ := rep x
  obtain ⟨b,mb,hb,kb⟩ := rep y
  refine ⟨a,ma,b,mb,ha,hb,(h.arcs _ _).mpr ?_⟩
  rw [ha,hb,ka,kb,h.left.next xy]
  have ne := cycle.apply_ne Set.nontrivial_univ (Set.mem_univ (d x))
  exact ⟨xy,((h.arcs _ _).mp ⟨adj_pt _ _ _ ne.symm,rfl⟩).2⟩

include lp in
theorem move (x y : X) (same : d y = d x) :
    ∃ f : Equiv.Perm (room P σ), ∀ u, l u.val = x ↔ l (f u).val = y := by
  obtain ⟨g,gy⟩ := (show y ∈ orbit P x by rw [h.left.orbit_eq];exact same)
  have pres : g.val • room P σ = room P σ := fixed P σ g.property
  have inside (v : Vertex G S) : v ∈ room P σ ↔ g.val • v ∈ room P σ := by
    constructor
    · exact fun m => pres.subset (Set.smul_mem_smul_set (a:=g.val) m)
    intro m
    obtain ⟨w,hw,eq⟩ := Set.mem_smul_set.mp (pres.symm.subset m)
    exact (smul_left_cancel _ eq) ▸ hw
  refine ⟨Equiv.subtypeEquiv (MulAction.toPerm g.val) inside,?_⟩
  intro u
  change l u.val = x ↔ l (g.val • u.val) = y
  change g.val • x = y at gy
  rw [lp.act,← gy]
  exact ⟨fun h => h ▸ rfl,smul_left_cancel _⟩




end
end Gillibert.General.Slab
end

section
/-! # The group projection and the stabilizers at a point in one factor -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionTriShadow {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] {S : Set G} {P Q : Subgroup G} [Q.Normal]
    (cmp : P.IsComplement' Q)

def shadow : G →* P := cmp.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' Q)

theorem shadow_in (p : P) : shadow cmp p = p := cmp.QuotientMulEquiv.apply_symm_apply p

theorem shadow_out (q : Q) : shadow cmp q = 1 := by
  change cmp.QuotientMulEquiv (q.val : G ⧸ Q) = 1
  rw [(QuotientGroup.eq_one_iff _).mpr q.property,map_one]

theorem shadow_gen (hc : (gGraph G S).Connected) :
    ⊤ ≤ Subgroup.closure (Set.range (fun s : S => shadow cmp (s:G))) := by
  let K := Subgroup.closure (Set.range (fun s : S => shadow cmp (s:G)))
  have incl : ⊤ ≤ K.comap (shadow cmp) := by
    rw [← Core.generates hc,Subgroup.closure_le]
    exact fun x hx => Subgroup.subset_closure (Set.mem_range_self (⟨x,hx⟩ : S))
  intro p _
  rw [← shadow_in cmp p]
  exact incl (Subgroup.mem_top p.val)

variable [MulAction G X] {l : Vertex G S → X} (lp : Projection Q l)
include lp

theorem shadow_action (g : G) (v : Vertex G S) :
    shadow cmp g • l v = l (g • v) := by
  obtain ⟨p,q,rfl⟩ := split_action cmp g
  rw [map_mul,shadow_in,shadow_out,mul_one,Incidence.proj_action lp p q]

theorem shadow_fix [P.Normal] (cop : (Nat.card P).Coprime (Nat.card Q))
    (s : S) : stabilizer P (l (point s 1)) = Subgroup.zpowers (shadow cmp (s:G)) := by
  apply le_antisymm
  · intro p h
    have e := (Rotation.fix_iff cmp cop lp _ _).mp h
    have m : p.val ∈ Subgroup.zpowers (s:G) := by
      simpa using (ManyPower.fix_iff s 1 p.val).mp e
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp m
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,by rw [← map_zpow,hk,shadow_in]⟩
  · rw [Subgroup.zpowers_le,mem_stabilizer_iff,shadow_action cmp lp]
    have e : (s:G) • point s 1 = point s 1 := (ManyPower.fix_iff _ _ _).mpr
      (by simp)
    rw [e]


end
end Gillibert.General.Tri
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
      (fun {_ _} h => adj_pt _ _ _ h)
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
    obtain ⟨g,hg⟩ := pt_covers v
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
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {C X : Set G} {H J : Subgroup G} {l w : List G}

/-- A list of representatives for distinct left cosets of H in X. -/
structure Rows (X : Set G) (H : Subgroup G) (l : List G) : Prop where
  separate : l.Pairwise (fun x y => x⁻¹*y ∉ H)
  inside : ∀ x ∈ l, x ∈ X
  cover : ∀ x ∈ X, ∃ y ∈ l, y⁻¹*x ∈ H

theorem Rows.nodup (r : Rows X H l) : l.Nodup := by
  apply r.separate.imp
  intro x y he e
  apply he
  simp [e]

theorem Rows.mem (r : Rows X ⊥ l) (x : G) : x ∈ l ↔ x ∈ X := by
  refine ⟨r.inside x,fun hx => ?_⟩
  obtain ⟨y,hy,h⟩ := r.cover x hx
  rwa [← inv_mul_eq_one.mp (Subgroup.mem_bot.mp h)]

/-- Concatenation of the translates of l by successive entries in w. -/
def repeatRows (l w : List G) : List G := w.flatMap (fun x => l.map (· * x))

theorem mem_repeatRows {x : G} :
    x ∈ repeatRows l w ↔ ∃ z ∈ w, ∃ y ∈ l, y*z = x := by
  simp [repeatRows]

theorem Rows.repeatRows (r : Rows X H l) (s : Rows (H : Set G) J w)
    (jk : J ≤ H) (stable : ∀ x ∈ X, ∀ h ∈ H, x*h ∈ X) :
    Rows X J (Two.repeatRows l w) where
  separate := by
    refine List.pairwise_flatMap.mpr ⟨?_,s.separate.imp_of_mem ?_⟩
    · intro z hz
      have zh : z ∈ H := s.inside _ hz
      apply List.pairwise_map.mpr
      refine r.separate.imp ?_
      intro x y h e
      apply h
      simpa [mul_assoc] using H.mul_mem (H.mul_mem zh (jk e)) (H.inv_mem zh)
    · intro a b ha hb h x hx y hy he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have ah : a ∈ H := s.inside _ ha
      have bh : b ∈ H := s.inside _ hb
      have e : u⁻¹*v ∈ H := by
        simpa [mul_assoc] using H.mul_mem (H.mul_mem ah (jk he)) (H.inv_mem bh)
      have eq : u = v := by
        let : Std.Symm (fun x y : G => x⁻¹*y ∉ H) :=
          ⟨fun _ _ h t => h (by simpa using H.inv_mem t)⟩
        by_contra ne
        exact r.separate.forall hu hv ne e
      subst v
      exact h (by simpa [mul_assoc] using he)
  inside := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := mem_repeatRows.mp hx
    exact stable y (r.inside y hy) z (s.inside z hz)
  cover := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := r.cover x hx
    obtain ⟨z,hz,hzy⟩ := s.cover _ hyx
    exact ⟨y*z,mem_repeatRows.mpr ⟨z,hz,y,hy,rfl⟩,by simpa [mul_assoc] using hzy⟩

theorem repeat_head {a u : G} (ha : l.head? = some a) (hu : w.head? = some u) :
    (repeatRows l w).head? = some (a*u) := by
  cases w with
  | nil => simp at hu
  | cons z zs =>
    simp at hu
    subst z
    rw [repeatRows,List.flatMap_cons,List.head?_append,List.head?_map,ha]
    rfl

theorem repeat_last {b v : G} (hb : l.getLast? = some b) (hv : w.getLast? = some v) :
    (repeatRows l w).getLast? = some (b*v) := by
  rw [← List.head?_reverse] at hv
  rw [repeatRows,List.getLast?_flatMap]
  cases h : w.reverse with
  | nil => simp [h] at hv
  | cons z zs =>
    simp [h] at hv
    subst z
    simp [hb]

theorem repeat_chain {R : G → G → Prop}
    (act : ∀ {x y}, R x y → ∀ z, R (x*z) (y*z))
    (chain : l.IsChain R) {a b : G} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (links : ∀ c ∈ C, R b (a*c)) (steps : w.IsChain (Core.Step C)) :
    (repeatRows l w).IsChain R := by
  induction w with
  | nil => simp [repeatRows]
  | cons x w ih =>
    change ((l.map (· * x)) ++ repeatRows l w).IsChain R
    apply List.isChain_append.mpr
    refine ⟨?_,ih steps.of_cons,?_⟩
    · rw [List.isChain_map]
      exact chain.imp (fun {_ _} h => act h x)
    intro p hp q hq
    cases w with
    | nil => simp [repeatRows] at hq
    | cons y w =>
      simp only [List.getLast?_map,hb,Option.map_some,Option.mem_def,Option.some.injEq] at hp
      have h := repeat_head ha (show (y::w).head? = some y from rfl)
      simp only [h,Option.mem_def,Option.some.injEq] at hq
      subst p q
      obtain ⟨c,hc,rfl⟩ := steps.rel
      rw [← mul_assoc]
      exact act (links c hc) x

theorem step_action {x y : G} (h : Core.Step C x y) (z : G) : Core.Step C (x*z) (y*z) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c,hc,mul_assoc _ _ _⟩

theorem join_action {S : Set G} {s : S} {x y : G} (h : Core.CanJoin s x y) (z : G) :
    Core.CanJoin s (x*z) (y*z) := by
  obtain ⟨t,ne,e⟩ := h
  refine ⟨t,ne,(Core.adj_product _ _ _ _).mpr ⟨ne.symm,?_⟩⟩
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact ((Core.adj_product _ _ _ _).mp e).2

/-- A directed Cayley path in H can order the translates of a common seed. -/
theorem path_of_seed {S : Set G} [Finite S] [Nontrivial S]
    (s : S) (tr : Core.Transversal S X)
    (stable : ∀ x ∈ X, ∀ h ∈ H, x*h ∈ X) (r : Rows X H l)
    (chain : l.IsChain (Core.CanJoin s))
    {a b : G} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (links : ∀ c ∈ C, Core.CanJoin s b (a*c)) (path : Core.Lists C H) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨w,nd,ch,m⟩ := path
  have rw : Rows (H : Set G) ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (m x).mp,fun x hx => ⟨x,(m x).mpr hx,by simp⟩⟩
    intro x y ne eq
    exact ne (inv_mul_eq_one.mp (Subgroup.mem_bot.mp eq))
  have p := r.repeatRows rw bot_le stable
  exact Core.lift_blocks s tr _ p.nodup (repeat_chain join_action chain ha hb links ch) p.mem

end Gillibert.Two
end

section
open scoped Pointwise Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Set G} {K H J : Subgroup G} {l w : List G}

def CircuitAt (C : Set G) (K H : Subgroup G) (a : G) : Prop :=
  ∃ (l : List G) (b c : G), Rows K H l ∧ l.IsChain (Core.Step C) ∧
    l.head? = some a ∧ l.getLast? = some b ∧ c ∈ C ∧ a⁻¹*(c*b) ∈ H

def Circuit (C : Set G) (K H : Subgroup G) : Prop :=
  ∃ a, CircuitAt C K H a

theorem CircuitAt.lists {a : G} (p : CircuitAt C K ⊥ a) : Core.Lists C K := by
  obtain ⟨l,_,_,r,ch,_⟩ := p
  exact ⟨l,r.nodup,ch,r.mem⟩

theorem Circuit.lists (p : Circuit C K ⊥) : Core.Lists C K := by
  obtain ⟨a,ha⟩ := p
  exact ha.lists

theorem Circuit.mono {D : Set G} (p : Circuit C K H) (sub : C ⊆ D) : Circuit D K H := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  exact ⟨a,l,b,c,r,ch.imp (fun {_ _} ⟨x,hx,e⟩ => ⟨x,sub hx,e⟩),hd,tl,sub hc,h⟩

theorem separate_map {m : G} (hm : m ∈ H)
    (sep : l.Pairwise (fun x y => x⁻¹*y ∉ H)) :
    (l.map (· * m)).Pairwise (fun x y => x⁻¹*y ∉ H) := by
  refine List.pairwise_map.mpr (sep.imp ?_)
  intro x y he e
  apply he
  simpa [mul_assoc] using H.mul_mem (H.mul_mem hm e) (H.inv_mem hm)

theorem Rows.shift (r : Rows K H l) (hk : H ≤ K) {m : G} (hm : m ∈ H) :
    Rows K H (l.map (· * m)) where
  separate := separate_map hm r.separate
  inside := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact K.mul_mem (r.inside y hy) (hk hm)
  cover := by
    intro x hx
    obtain ⟨y,hy,h⟩ := r.cover x hx
    exact ⟨y*m,List.mem_map.mpr ⟨y,hy,rfl⟩,by simpa [mul_assoc] using H.mul_mem (H.inv_mem hm) h⟩

theorem CircuitAt.shift (hk : H ≤ K) {a m : G} (p : CircuitAt C K H a) (hm : m ∈ H) :
    CircuitAt C K H (a*m) := by
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ := p
  refine ⟨l.map (· * m),b*m,c,r.shift hk hm,?_,?_,?_,hc,?_⟩
  · rw [List.isChain_map]
    exact ch.imp (fun {_ _} e => step_action e m)
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl
  · simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hm) h) hm

theorem Rows.rotate (r : Rows K H (l ++ w)) (hk : H ≤ K) {m : G} (hm : m ∈ H) :
    Rows K H (w ++ l.map (· * m)) where
  separate := by
    obtain ⟨hl,hw,h⟩ := List.pairwise_append.mp r.separate
    refine List.pairwise_append.mpr ⟨hw,separate_map hm hl,?_⟩
    intro x hx y hy e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    apply h z hz x hx
    simpa [mul_assoc] using H.inv_mem (H.mul_mem e (H.inv_mem hm))
  inside := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact r.inside x (List.mem_append_right _ hx)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact K.mul_mem (r.inside z (List.mem_append_left _ hz)) (hk hm)
  cover := by
    intro x hx
    obtain ⟨y,hy,h⟩ := r.cover x hx
    rcases List.mem_append.mp hy with hy|hy
    · exact ⟨y*m,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩),
        by simpa [mul_assoc] using H.mul_mem (H.inv_mem hm) h⟩
    · exact ⟨y,List.mem_append_left _ hy,h⟩

/-- Cut a directed circuit of cosets at an arbitrary point. The prefix after
the cut must be translated by the original seam element. -/
theorem Circuit.start (p : Circuit C K H) (hk : H ≤ K) {x : G} (hx : x ∈ K) :
    CircuitAt C K H x := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  obtain ⟨y,hy,e⟩ := r.cover x hx
  suffices q : CircuitAt C K H y by simpa using q.shift hk e
  obtain ⟨u,v,rfl,_⟩ := List.eq_append_cons_of_mem hy
  by_cases hu : u = []
  · subst u
    simp at hd
    subst a
    exact ⟨_,b,c,r,ch,rfl,tl,hc,h⟩
  let m := a⁻¹*(c*b)
  let d := u.getLast hu
  have ud : u.getLast? = some d := List.getLast?_eq_some_getLast hu
  have ua : u.head? = some a := by
    rw [List.head?_append,List.head?_eq_some_head hu] at hd
    rw [List.head?_eq_some_head hu]
    exact hd
  have vb : (y::v).getLast? = some b := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil y v)] at tl
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y v)]
    exact tl
  obtain ⟨p,q,z⟩ := List.isChain_append.mp ch
  obtain ⟨f,hf,ef⟩ := z d ud y rfl
  refine ⟨(y::v) ++ u.map (· * m),d*m,f,r.rotate hk h,?_,?_,?_,hf,?_⟩
  · apply q.append
    · rw [List.isChain_map]
      exact p.imp (fun {_ _} e => step_action e m)
    · intro i hi j hj
      simp only [vb,List.head?_map,ua,Option.map_some,Option.mem_def,Option.some.injEq] at hi hj
      subst i j
      exact ⟨c,hc,mul_inv_cancel_left _ _⟩
  · rw [List.head?_append]; rfl
  · rw [List.getLast?_append,List.getLast?_map,ud]; rfl
  · rw [← mul_assoc f,← ef,inv_mul_cancel_left]
    exact h

end Gillibert.Two

namespace Gillibert.Two

variable {G : Type} [Group G] {C : Set G} {K H J : Subgroup G}

/-- A conjugate of the arc-forcing subgroup, with left multiplication as our arc convention. -/
def arc (C : Set G) (g : G) : Subgroup G :=
  Subgroup.closure {z | ∃ c ∈ C, ∃ d ∈ C, z = g*(c*d⁻¹)*g⁻¹}

theorem arc_mem {g c d : G} (hc : c ∈ C) (hd : d ∈ C) :
    g*(c*d⁻¹)*g⁻¹ ∈ arc C g :=
  Subgroup.subset_closure ⟨c,hc,d,hd,rfl⟩

theorem arc_le {g : G} :
    arc C g ≤ H ↔ ∀ c ∈ C, ∀ d ∈ C, g*(c*d⁻¹)*g⁻¹ ∈ H := by
  refine ⟨fun h _ hc _ hd => h (arc_mem hc hd),fun h => (Subgroup.closure_le _).mpr ?_⟩
  rintro _ ⟨c,hc,d,hd,rfl⟩
  exact h c hc d hd

/-- All connected directed Cayley graphs on this section have a Hamilton circuit. -/
def EveryCircuit (K H : Subgroup G) : Prop :=
  ∀ C : Set G, C.Nonempty → C ⊆ K → K ≤ H ⊔ Subgroup.closure C → Circuit C K H

theorem Circuit.lift (p : Circuit C K H) (hk : H ≤ K) (jk : J ≤ H) {g : G} (hg : g ∈ K)
    (gen : H = J ⊔ arc C g) (solve : EveryCircuit H J) : Circuit C K J := by
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ := p.start hk (K.inv_mem hg)
  rw [inv_inv] at h
  let D := {x | ∃ d ∈ C, x = g*(d*b)}
  have dh : D ⊆ H := by
    rintro _ ⟨d,hdr,rfl⟩
    have le : arc C g ≤ H := gen ▸ le_sup_right
    have w := H.mul_mem (le (arc_mem hdr hc)) h
    simpa [mul_assoc] using w
  have gen' : H ≤ J ⊔ Subgroup.closure D := by
    rw [gen]
    apply sup_le_sup_left
    apply arc_le.mpr
    intro x hx y hy
    have e (u : G) (hu : u ∈ C) : g*(u*b) ∈ Subgroup.closure D :=
      Subgroup.subset_closure ⟨u,hu,rfl⟩
    simpa [mul_assoc] using (Subgroup.closure D).mul_mem (e x hx)
      ((Subgroup.closure D).inv_mem (e y hy))
  obtain ⟨u,w,v,z,s,sw,wh,wt,⟨d,hdr,rfl⟩,endw⟩ := solve D ⟨g*(c*b),c,hc,rfl⟩ dh gen'
  have links : ∀ t ∈ D, Core.Step C b (g⁻¹*t) := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,inv_mul_cancel_left _ _⟩
  refine ⟨g⁻¹*u,repeatRows l w,b*v,d,
    r.repeatRows s jk (fun _ hx _ hy => K.mul_mem hx (hk hy)),
    repeat_chain step_action ch hd tl links sw,repeat_head hd wh,repeat_last tl wt,hdr,?_⟩
  simpa [mul_assoc] using endw

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G V : Type} [Group G] [Group V] {K H : Subgroup G} {C : Set G}

theorem lift_chain (f : G →* V) {a : G} {w : List V}
    (p : (f a::w).IsChain (Core.Step (f '' C))) :
    ∃ l : List G, (a::l).IsChain (Core.Step C) ∧ l.map f = w := by
  induction w generalizing a with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y w ih =>
    obtain ⟨_,⟨c,hc,rfl⟩,e⟩ := p.rel
    rw [← map_mul] at e
    subst y
    obtain ⟨l,ch,m⟩ := ih p.of_cons
    exact ⟨c*a::l,List.isChain_cons_cons.mpr ⟨⟨c,hc,rfl⟩,ch⟩,by rw [List.map_cons,m]⟩

theorem Circuit.comap {f : G →* V}
    (p : Circuit (f '' C) ⊤ ⊥) (sur : Function.Surjective f) :
    Circuit C ⊤ f.ker := by
  obtain ⟨a,w,b,_,r,ch,hd,tl,⟨c,hc,rfl⟩,h⟩ := p
  obtain ⟨x,rfl⟩ := sur a
  obtain ⟨y,rfl⟩ := sur b
  cases w with
  | nil => simp at hd
  | cons z w =>
    simp at hd
    subst z
    obtain ⟨l,cl,m⟩ := lift_chain f ch
    let u := x::l
    let d := u.getLast (List.cons_ne_nil x l)
    have ud : u.getLast? = some d := List.getLast?_eq_some_getLast _
    have mapu : u.map f = f x::w := by rw [show u = x::l from rfl,List.map_cons,m]
    have fd : f d = f y := by
      rw [← mapu,List.getLast?_map,ud] at tl
      exact Option.some.inj tl
    refine ⟨x,u,d,c,?_,cl,rfl,ud,hc,?_⟩
    · have nd := r.nodup
      rw [← mapu] at nd
      refine ⟨?_,fun _ _ => Subgroup.mem_top _,?_⟩
      · change List.Pairwise (· ≠ ·) (u.map f) at nd
        refine (List.pairwise_map.mp nd).imp ?_
        intro a b ne e
        apply ne
        exact inv_mul_eq_one.mp (by simpa using MonoidHom.mem_ker.mp e)
      · intro a _
        have hm : f a ∈ u.map f := by
          rw [mapu,r.mem]
          exact Subgroup.mem_top _
        obtain ⟨b,hb,e⟩ := List.mem_map.mp hm
        exact ⟨b,hb,MonoidHom.mem_ker.mpr (by simp [e])⟩
    · apply MonoidHom.mem_ker.mpr
      simpa [fd] using Subgroup.mem_bot.mp h

theorem EveryCircuit.comap {f : G →* V}
    (p : EveryCircuit (⊤ : Subgroup V) ⊥) (sur : Function.Surjective f) :
    EveryCircuit ⊤ f.ker := by
  intro C ne _ gen
  apply Circuit.comap _ sur
  refine p _ (ne.image f) (fun _ _ => Subgroup.mem_top _) ?_
  rw [bot_sup_eq]
  let L := Subgroup.closure (f '' C)
  have le : f.ker ⊔ Subgroup.closure C ≤ L.comap f := by
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · intro x hx
      change f x ∈ L
      rw [MonoidHom.mem_ker.mp hx]
      exact L.one_mem
    · intro x hx
      exact Subgroup.subset_closure (show f x ∈ f '' C from ⟨x,hx,rfl⟩)
  intro x _
  obtain ⟨y,rfl⟩ := sur x
  exact le (gen (Subgroup.mem_top y))

theorem Circuit.subgroup {D : Set K} (p : Circuit D ⊤ (H.subgroupOf K))
    (sub : ∀ x ∈ D, (x:G) ∈ C) : Circuit C K H := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  refine ⟨a,l.map K.subtype,b,c,?_,?_,?_,?_,sub c hc,h⟩
  · refine ⟨List.pairwise_map.mpr r.separate,?_,?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.2
    · intro x hx
      obtain ⟨y,hy,e⟩ := r.cover ⟨x,hx⟩ (Subgroup.mem_top _)
      exact ⟨y,List.mem_map.mpr ⟨y,hy,rfl⟩,e⟩
  · rw [List.isChain_map]
    refine ch.imp ?_
    rintro x y ⟨d,hdr,rfl⟩
    exact ⟨d,sub d hdr,rfl⟩
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

theorem EveryCircuit.subgroup (p : EveryCircuit ⊤ (H.subgroupOf K)) (hk : H ≤ K) :
    EveryCircuit K H := by
  intro C ne sub gen
  let D := K.subtype ⁻¹' C
  have ne' : D.Nonempty := by
    obtain ⟨c,hc⟩ := ne
    exact ⟨⟨c,sub hc⟩,hc⟩
  let U := H.subgroupOf K ⊔ Subgroup.closure D
  have ku : K ≤ U.map K.subtype := by
    refine gen.trans (sup_le ?_ ((Subgroup.closure_le _).mpr ?_))
    · intro x hx
      exact Subgroup.mem_map.mpr ⟨⟨x,hk hx⟩,(show H.subgroupOf K ≤ U from le_sup_left) hx,rfl⟩
    · intro x hx
      exact Subgroup.mem_map.mpr ⟨⟨x,sub hx⟩,(show Subgroup.closure D ≤ U from le_sup_right)
        (Subgroup.subset_closure hx),rfl⟩
  have ut : ⊤ ≤ U := by
    intro x _
    obtain ⟨y,hy,h⟩ := Subgroup.mem_map.mp (ku x.2)
    exact (show y = x from Subtype.ext h) ▸ hy
  exact (p D ne' (fun _ _ => Subgroup.mem_top _) ut).subgroup (fun _ hx => hx)

theorem EveryCircuit.section (hk : H ≤ K) [(H.subgroupOf K).Normal]
    (p : EveryCircuit (⊤ : Subgroup (K ⧸ H.subgroupOf K)) ⊥) :
    EveryCircuit K H := by
  have h := p.comap (QuotientGroup.mk'_surjective (H.subgroupOf K))
  rw [QuotientGroup.ker_mk'] at h
  exact h.subgroup hk

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {K H : Subgroup G} {C : Set G}

/-- A generator of a finite cyclic group spells out a directed circuit. -/
theorem circuit_of_generator [Finite G] {c : G} (hc : c ∈ C)
    (gen : ∀ x : G, x ∈ Subgroup.zpowers c) : Circuit C ⊤ ⊥ := by
  let n := orderOf c - 1
  have hn : n + 1 = orderOf c := Nat.sub_add_cancel (orderOf_pos c)
  let l := (List.range (n+1)).map (c ^ ·)
  refine ⟨1,l,c^n,c,?_,?_,?_,?_,hc,?_⟩
  · refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem ?_),
      fun _ _ => Subgroup.mem_top _,?_⟩
    · intro i j hi hj lt e
      rw [List.mem_range,hn] at hi hj
      exact lt.ne (pow_injOn_Iio_orderOf (x := c) hi hj (inv_mul_eq_one.mp (Subgroup.mem_bot.mp e)))
    · intro x _
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (gen x))
      exact ⟨x,List.mem_map.mpr ⟨i,List.mem_range.mpr (hn.symm ▸ Finset.mem_range.mp hi),e⟩,
        by simp⟩
  · unfold l
    rw [List.isChain_map]
    exact (List.isChain_range _ _).mpr (fun i _ => ⟨c,hc,pow_succ' _ _⟩)
  · simp [l,List.head?_range]
  · simp [l,List.getLast?_range]
  · rw [← pow_succ',hn,pow_orderOf_eq_one]
    simp

theorem quotient_generated [H.Normal] (gen : ⊤ ≤ Subgroup.closure C) {c : G}
    (incl : ∀ x ∈ C, (QuotientGroup.mk' H) x ∈ Subgroup.zpowers ((QuotientGroup.mk' H) c)) :
    ∀ x : G ⧸ H, x ∈ Subgroup.zpowers ((QuotientGroup.mk' H) c) := by
  let f := QuotientGroup.mk' H
  have le : Subgroup.closure C ≤ (Subgroup.zpowers (f c)).comap f :=
    (Subgroup.closure_le _).mpr (fun x hx => incl x hx)
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective H x
  exact le (gen (Subgroup.mem_top y))

/-- If every arc has the same image, the quotient is cyclic. -/
theorem circuit_normal [Finite G] [H.Normal] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C) (le : arc C 1 ≤ H) : Circuit C ⊤ H := by
  obtain ⟨c,hc⟩ := ne
  let f := QuotientGroup.mk' H
  have incl (x : G) (hx : x ∈ C) : f x ∈ Subgroup.zpowers (f c) := by
    have d : x*c⁻¹ ∈ H := by simpa using arc_le.mp le x hx c hc
    have e : f x = f c := mul_inv_eq_one.mp (by rw [← map_inv,← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr d)
    rw [e]
    exact Subgroup.mem_zpowers _
  have p := circuit_of_generator (C := f '' C) (show f c ∈ f '' C from ⟨c,hc,rfl⟩)
    (quotient_generated gen incl)
  have q := p.comap (QuotientGroup.mk'_surjective H)
  rwa [QuotientGroup.ker_mk'] at q

variable {p : ℕ} [Fact p.Prime] [Finite G]

theorem indicator_hom (gp : IsPGroup p G) (gen : ⊤ ≤ Subgroup.closure C)
    (c : G) (essential : Subgroup.closure (C \ {c}) ≠ ⊤) :
    ∃ f : G →* Multiplicative (ZMod p),
      f c = Multiplicative.ofAdd 1 ∧ ∀ x ∈ C, x ≠ c → f x = 1 := by
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left essential
  have : Group.IsNilpotent G := gp.isNilpotent
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  let q := QuotientGroup.mk' M
  have others (x : G) (hx : x ∈ C) (ne : x ≠ c) : x ∈ M :=
    le (Subgroup.subset_closure (show x ∈ C \ {c} from ⟨hx,ne⟩))
  have outside : c ∉ M := by
    intro inside
    apply co.1
    apply top_unique
    refine gen.trans ((Subgroup.closure_le _).mpr ?_)
    intro x hx
    by_cases ne : x = c
    · exact ne.symm ▸ inside
    · exact others x hx ne
  have non : q c ≠ 1 := fun e => outside ((QuotientGroup.eq_one_iff _).mp e)
  have oth (x : G) (hx : x ∈ C) (ne : x ≠ c) : q x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (others x hx ne)
  have all : ∀ x : G ⧸ M, x ∈ Subgroup.zpowers (q c) := by
    apply quotient_generated gen
    intro x hx
    by_cases h : x = c
    · subst x
      exact Subgroup.mem_zpowers _
    · change q x ∈ Subgroup.zpowers (q c)
      rw [oth x hx h]
      exact Subgroup.one_mem _
  have dvd : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣ orderOf (q c) := by
    change addOrderOf (1 : ZMod p) ∣ orderOf (q c)
    rw [ZMod.addOrderOf_one]
    exact (gp.to_quotient M).dvd_orderOf non
  let f := monoidHomOfForallMemZpowers all dvd
  exact ⟨f.comp q,monoidHomOfForallMemZpowers_apply_gen all dvd,
    fun x hx ne => by simp [oth x hx ne]⟩

/-- A minimal generating family of a p-group admits a common nontrivial image
in a cyclic group of order p. In particular its arc subgroup is proper. -/
theorem proper_arc (gp : IsPGroup p G) (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C)
    (ess : ∀ c ∈ C, Subgroup.closure (C \ {c}) ≠ ⊤) :
    arc C 1 < ⊤ := by
  let _ := Fintype.ofFinite C
  have h (c : C) := indicator_hom gp gen c (ess c c.2)
  choose f fc fo using h
  let g := ∏ c : C, f c
  have hg (x : G) (hx : x ∈ C) : g x = Multiplicative.ofAdd 1 := by
    unfold g
    rw [MonoidHom.finsetProd_apply,Finset.prod_eq_single_of_mem (⟨x,hx⟩ : C) (Finset.mem_univ _)]
    · exact fc ⟨x,hx⟩
    · intro y _ hne
      exact fo y x hx (fun e => hne (Subtype.ext e.symm))
  have le : arc C 1 ≤ g.ker := by
    refine arc_le.mpr ?_
    intro x hx y hy
    apply MonoidHom.mem_ker.mpr
    simp [hg x hx,hg y hy]
  refine lt_top_iff_ne_top.mpr ?_
  intro htop
  obtain ⟨c,hc⟩ := ne
  have h1 := MonoidHom.mem_ker.mp (le (show c ∈ arc C 1 from htop ▸ Subgroup.mem_top c))
  have bad : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective ((hg c hc).symm.trans h1)
  exact one_ne_zero bad

end Gillibert.Two
end

section
/-! # Three involutions in a 2-group

Either all three can be sent to the same nonidentity value modulo 2,
or one commutes with the other two. Indeed a redundant generator lies in
a dihedral group. An involution in its rotation subgroup is central.
-/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {P : Type} [Group P]

theorem sign_minimal [Finite P] (gp : IsPGroup 2 P)
    (C : Set P) (gen : ⊤ ≤ Subgroup.closure C)
    (ess : ∀ c ∈ C, Subgroup.closure (C \ {c}) ≠ ⊤) :
    ∃ f : P →* Multiplicative (ZMod 2), ∀ c ∈ C, f c ≠ 1 := by
  let _ := Fintype.ofFinite C
  have h (c : C) := indicator_hom gp gen c (ess c c.2)
  choose f fc fo using h
  refine ⟨∏ c : C, f c,?_⟩
  intro x hx
  rw [MonoidHom.finsetProd_apply,Finset.prod_eq_single_of_mem (⟨x,hx⟩ : C) (Finset.mem_univ _)]
  · rw [fc]
    exact fun e => one_ne_zero (Multiplicative.ofAdd.injective e)
  intro y _ hne
  exact fo y x hx (fun e => hne (Subtype.ext e.symm))

theorem dihedral {y z : P} (yy : y⁻¹ = y) (zz : z⁻¹ = z)
    (gen : ⊤ ≤ Subgroup.closure ({y,z} : Set P)) (x : P) :
    x ∈ Subgroup.zpowers (y*z) ∨ x*y ∈ Subgroup.zpowers (y*z) := by
  let H := Subgroup.zpowers (y*z)
  have sq : y*y = 1 := by simpa [yy] using inv_mul_cancel y
  have both : z*y ∈ H := by simpa [yy,zz] using H.inv_mem (Subgroup.mem_zpowers (y*z))
  have keep (u : P) (h : u ∈ H ∨ u*y ∈ H)
      (a : P) (ha : a ∈ ({y,z} : Set P)) : u*a ∈ H ∨ u*a*y ∈ H := by
    rcases h with m|m
    · right
      rw [mul_assoc]
      apply H.mul_mem m
      rcases Set.mem_insert_iff.mp ha with rfl|e
      · rw [sq];exact H.one_mem
      · exact (show a = z from e).symm ▸ both
    left
    have e : u*a = (u*y)*(y*a) := by rw [← mul_assoc,mul_assoc u y y,sq,mul_one]
    rw [e]
    apply H.mul_mem m
    rcases Set.mem_insert_iff.mp ha with rfl|e
    · rw [sq];exact H.one_mem
    · exact (show a = z from e).symm ▸ Subgroup.mem_zpowers (y*z)
  refine Subgroup.closure_induction_right (s := ({y,z} : Set P))
    (p := fun u _ => u ∈ H ∨ u*y ∈ H) (.inl H.one_mem)
    (fun u _ a ha h => keep u h a ha) ?_ (gen (Subgroup.mem_top x))
  intro u _ a ha h
  have e : a⁻¹ = a := by
    rcases Set.mem_insert_iff.mp ha with rfl|e
    · exact yy
    · rw [show a = z from e,zz]
  rw [e];exact keep _ h a ha

theorem central_rotation {x y z : P} (xx : x⁻¹ = x) (yy : y⁻¹ = y)
    (zz : z⁻¹ = z) (m : x ∈ Subgroup.zpowers (y*z)) :
    Commute x y ∧ Commute x z := by
  have e (a : P) (inv : a*(y*z)*a⁻¹ = (y*z)⁻¹) : Commute x a := by
    have eq : a*x*a⁻¹ = x⁻¹ := by
      obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp m
      rw [← conj_zpow,inv,inv_zpow]
    rw [xx] at eq
    exact (mul_inv_eq_iff_eq_mul.mp eq).symm
  refine ⟨e y ?_,e z ?_⟩
  · rw [mul_inv_rev,zz,yy]
    have h : y*y = 1 := by simpa [yy] using inv_mul_cancel y
    rw [← mul_assoc,h,one_mul]
  · rw [mul_inv_rev,zz,yy]
    have h : z*z = 1 := by simpa [zz] using inv_mul_cancel z
    rw [mul_assoc,mul_assoc,h,mul_one]



end
end Gillibert.General.Tri
end

section
/-! # A common character or a commuting center for three involutions -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {P I : Type} [Group P]

theorem two_sign [Finite P] (gp : IsPGroup 2 P) {y z : P}
    (gen : ⊤ ≤ Subgroup.closure ({y,z} : Set P)) (ne : ¬ Commute y z) :
    ∃ f : P →* Multiplicative (ZMod 2), f y ≠ 1 ∧ f z ≠ 1 := by
  have ess (c : P) (hc : c ∈ ({y,z} : Set P)) :
      Subgroup.closure (({y,z} : Set P) \ {c}) ≠ ⊤ := by
    intro e
    apply ne
    rcases Set.mem_insert_iff.mp hc with rfl|hc
    · have le : ⊤ ≤ Subgroup.zpowers z := by
        rw [← e,Subgroup.closure_le]
        intro v hv
        have h : v = z := (Set.mem_insert_iff.mp hv.1).resolve_left hv.2
        rw [h];exact Subgroup.mem_zpowers _
      exact setLike_mul_comm (le (Subgroup.mem_top _)) (Subgroup.mem_zpowers _)
    · have le : ⊤ ≤ Subgroup.zpowers y := by
        rw [← e,Subgroup.closure_le]
        intro v hv
        have h : v = y := (Set.mem_insert_iff.mp hv.1).resolve_right (by
          rw [show c = z from hc] at hv;exact hv.2)
        rw [h];exact Subgroup.mem_zpowers _
      exact setLike_mul_comm (Subgroup.mem_zpowers _) (le (Subgroup.mem_top _))
  obtain ⟨f,ok⟩ := sign_minimal gp _ gen ess
  exact ⟨f,ok y (by simp),ok z (by simp)⟩

theorem two_mul (a b : Multiplicative (ZMod 2)) (ha : a ≠ 1) (hb : b ≠ 1) : a*b = 1 := by
  revert a b
  decide

theorem dichotomy [Finite P] [Finite I] (gp : IsPGroup 2 P) (three : Nat.card I = 3)
    (u : I → P) (inv : ∀ i, (u i)⁻¹ = u i) (gen : ⊤ ≤ Subgroup.closure (Set.range u)) :
    (∃ f : P →* Multiplicative (ZMod 2), ∀ i, f (u i) ≠ 1) ∨
      ∃ i : I, ∀ j : I, Commute (u i) (u j) := by
  by_cases ess : ∀ x ∈ Set.range u, Subgroup.closure (Set.range u \ {x}) ≠ ⊤
  · obtain ⟨f,h⟩ := sign_minimal gp _ gen ess
    exact .inl ⟨f,fun i => h _ ⟨i,rfl⟩⟩
  push Not at ess
  obtain ⟨_,⟨a,rfl⟩,e⟩ := ess
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,ba⟩ := exists_ne a
  obtain ⟨c,ac,bc,all⟩ := third three a b ba.symm
  have pair : ⊤ ≤ Subgroup.closure ({u b,u c} : Set P) := by
    rw [← e]
    apply Subgroup.closure_mono
    rintro _ ⟨⟨i,rfl⟩,ne⟩
    rcases all i with rfl|rfl|rfl
    · exact (ne rfl).elim
    · simp
    · simp
  by_cases comm : Commute (u b) (u c)
  · right
    refine ⟨b,fun j => ?_⟩
    have le : ⊤ ≤ Subgroup.centralizer ({u b} : Set P) := by
      refine pair.trans ((Subgroup.closure_le _).mpr ?_)
      intro y hy
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      obtain rfl : z = u b := hz
      rcases Set.mem_insert_iff.mp hy with rfl|h
      · rfl
      rw [show y = u c from h,comm.eq]
    exact Subgroup.mem_centralizer_iff.mp (le (Subgroup.mem_top (u j))) (u b) rfl
  rcases dihedral (inv b) (inv c) pair (u a) with ua|ua
  · right
    obtain ⟨ab,ac⟩ := central_rotation (inv a) (inv b) (inv c) ua
    refine ⟨a,?_⟩
    intro j
    rcases all j with rfl|rfl|rfl
    · exact Commute.refl _
    · exact ab
    · exact ac
  obtain ⟨f,fb,fc⟩ := two_sign gp pair comm
  have inside : Subgroup.zpowers (u b*u c) ≤ f.ker :=
    Subgroup.zpowers_le.mpr (by rw [MonoidHom.mem_ker,map_mul];exact two_mul _ _ fb fc)
  have fa : f (u a) ≠ 1 := by
    have eq := MonoidHom.mem_ker.mp (inside ua)
    intro e
    rw [map_mul,e,one_mul] at eq
    exact fb eq
  left
  refine ⟨f,?_⟩
  intro i
  rcases all i with rfl|rfl|rfl
  · exact fa
  · exact fb
  · exact fc


end
end Gillibert.General.Tri
end

section
/-! # Prime-power layers linked by triangles -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

theorem generate_prime {s y : G} (prime : Nat.Prime (orderOf s))
    (h : y ∈ Subgroup.zpowers s) (ne : y ≠ 1) : Subgroup.zpowers y = Subgroup.zpowers s := by
  have : Fact (orderOf s).Prime := ⟨prime⟩
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h)
  rw [Nat.card_zpowers,Nat.card_zpowers]
  have dvd := (Subgroup.zpowers s).orderOf_dvd_natCard h
  rw [Nat.card_zpowers] at dvd
  exact (orderOf_eq_prime (orderOf_dvd_iff_pow_eq_one.mp dvd) ne).ge

variable (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3)
include hc three

theorem fixed_extra (prime : ∀ s : S, Nat.Prime (orderOf (s : G)))
    (u v w : Vertex G S) (uv : (gGraph G S).Adj u v) (vw : (gGraph G S).Adj v w)
    (wu : (gGraph G S).Adj w u)
    (absent : ¬∃ x : G, point u.1 x = u ∧ point v.1 x = v ∧ point w.1 x = w) :
    fixed S = ⊤ := by
  obtain ⟨_,x,xu,xv⟩ := (adj_iff_points _ _).mp uv
  obtain ⟨_,y,yv,yw⟩ := (adj_iff_points _ _).mp vw
  obtain ⟨_,z,zw,zu⟩ := (adj_iff_points _ _).mp wu
  have gen (s : S) (a b : G) (eq : point s b = point s a) (ne : a ≠ b)
      (h : a*b⁻¹ ∈ fixed S) : (s : G) ∈ fixed S := by
    rw [← Subgroup.zpowers_le,← generate_prime (prime s) ((pt_eq _ _ _).mp eq)
      (fun e => ne (mul_inv_eq_one.mp e))]
    exact Subgroup.zpowers_le.mpr h
  apply top_unique
  rw [← Core.generates hc,Subgroup.closure_le]
  intro s hs
  by_cases a : u.1 = ⟨s,hs⟩
  · change (⟨s,hs⟩ : S).val ∈ fixed S
    rw [← a]
    exact gen u.1 x z (zu.trans xu.symm) (fun e => absent ⟨x,xu,xv,e.symm ▸ zw⟩)
      (displacement three u v w uv vw wu x xu xv z zw zu)
  by_cases b : v.1 = ⟨s,hs⟩
  · change (⟨s,hs⟩ : S).val ∈ fixed S
    rw [← b]
    exact gen v.1 y x (xv.trans yv.symm) (fun e => absent ⟨y,e.symm ▸ xu,yv,yw⟩)
      (displacement three v w u vw wu uv y yv yw x xu xv)
  have c := last_color three u.1 v.1 w.1 _ uv.1 wu.1.symm vw.1 a b
  change (⟨s,hs⟩ : S).val ∈ fixed S
  rw [← c]
  exact gen w.1 z y (yw.trans zw.symm) (fun e => absent ⟨z,zu,e.symm ▸ yv,zw⟩)
    (displacement three w u v wu uv vw z zw zu y yv yw)

include vt

theorem power_fixed {p n : ℕ} (hp : p.Prime) (big : 3 ≤ p)
    (a : S) (card : Nat.card (Cycles (a:G)) = p^n) (lock : fixed S = ⊤) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  apply power_palette hc _ hp (three ▸ big) a card
  intro u v
  obtain ⟨f,h⟩ := vt u v
  exact ⟨f,h,palette_of_fixed lock f⟩

theorem power_extra {p n : ℕ} (hp : p.Prime) (big : 3 ≤ p)
    (a : S) (card : Nat.card (Cycles (a:G)) = p^n)
    (prime : Nat.Prime (orderOf (a : G)))
    (u v w : Vertex G S) (uv : (gGraph G S).Adj u v) (vw : (gGraph G S).Adj v w)
    (wu : (gGraph G S).Adj w u)
    (absent : ¬∃ x : G, point u.1 x = u ∧ point v.1 x = v ∧ point w.1 x = w) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian :=
  power_fixed hc vt three hp big a card (fixed_extra hc three
    (fun s => by rw [equal_orders vt s a]; exact prime) u v w uv vw wu absent)


end
end Gillibert.General.Tri
end

section
/-! # A common index two subgroup gives cyclic layers -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {P X I : Type} [Group P] [Finite P] [Finite X] [MulAction P X]
  {R : X → X → Prop} {d : X → I} {σ : Equiv.Perm I}
  (sys : Rotation.System P R d σ)
  (u : I → X) (tag : ∀ s, d (u s) = s)
  (a : I → P) (stab : ∀ s, stabilizer P (u s) = Subgroup.zpowers (a s))
  (inv : ∀ s, (a s)⁻¹ = a s) (f : P →* Multiplicative (ZMod 2))
  (nz : ∀ s, f (a s) ≠ 1)
include sys tag stab inv nz

theorem sign_tour (gp : IsPGroup 2 P) : Tour R := by
  have move (x : X) : ∃ k : f.ker, k • u (d x) = x := by
    have mem : x ∈ orbit P (u (d x)) := by rw [sys.orbit_eq];exact (tag _).symm
    obtain ⟨g,e⟩ := mem
    by_cases h : f g = 1
    · exact ⟨⟨g,h⟩,e⟩
    have k : g * a (d x) ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul]
      exact two_mul _ _ h (nz _)
    have h' : a (d x) • u (d x) = u (d x) := by
      rw [← mem_stabilizer_iff,stab];exact Subgroup.mem_zpowers _
    exact ⟨⟨_,k⟩,(mul_smul g (a (d x)) _).trans ((congrArg (g • ·) h').trans e)⟩
  apply cyclic_layers (gp.to_subgroup f.ker)
  · refine ⟨sys.base,fun g => sys.stable g.val,?_⟩
    intro x y z xy xz
    obtain ⟨j,hj⟩ := move y
    obtain ⟨k,hk⟩ := move z
    rw [sys.next xy] at hj
    rw [sys.next xz] at hk
    exact ⟨k*j⁻¹,by rw [mul_smul,← hj,inv_smul_smul,hk]⟩
  intro k x fix y
  obtain ⟨g,hg⟩ := move x
  have mem : (g⁻¹*k*g).val ∈ Subgroup.zpowers (a (d x)) := by
    rw [← stab,mem_stabilizer_iff]
    change (g⁻¹*k*g) • u (d x) = u (d x)
    rw [mul_smul,hg,mul_smul,fix,← hg,inv_smul_smul]
    rw [hg]
  have e : (g⁻¹*k*g).val = 1 := by
    by_contra ne
    have prime : Nat.Prime (orderOf (a (d x))) := by
      have pow : (a (d x))^2 = 1 := by rw [sq];simpa [inv] using inv_mul_cancel (a (d x))
      rw [orderOf_eq_prime pow (fun h => nz _ (by rw [h,map_one]))]
      exact Nat.prime_two
    have incl : Subgroup.zpowers (a (d x)) ≤ f.ker := by
      rw [← generate_prime prime mem ne,Subgroup.zpowers_le]
      exact (g⁻¹*k*g).property
    exact nz (d x) (incl (Subgroup.mem_zpowers _))
  have eq : g⁻¹*k*g = 1 := Subtype.ext e
  have h : k = 1 := by
    have := congrArg (fun z => g*z*g⁻¹) eq
    simpa [mul_assoc] using this
  rw [h,one_smul]


end
end Gillibert.General.Tri
end

section
/-! # Two exchangeable links through a common tag -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {P X I : Type} [Group P] [MulAction P X] {R : X → X → Prop}
    {d : X → I} {σ : Equiv.Perm I}

theorem shift_exchange (sys : Rotation.System P R d σ)
    {x y u v : X} (good : Rotation.Exchange R x y) (uv : R u v) (eq : d x = d u) :
    Rotation.Exchange R u v := by
  obtain ⟨g,rfl,rfl⟩ := sys.action good.1 uv eq
  refine ⟨uv,?_⟩
  intro z w xw zy
  have a := sys.stable g⁻¹ xw
  have b := sys.stable g⁻¹ zy
  rw [inv_smul_smul] at a b
  simpa using sys.stable g (good.2 _ _ a b)

theorem exchange (sys : Rotation.System P R d σ)
    {x y : X} {a b : P} (xy : R x y)
    (sx : stabilizer P x = Subgroup.zpowers a)
    (sy : stabilizer P y = Subgroup.zpowers b) (comm : Commute a b) :
    Rotation.Exchange R x y := by
  refine ⟨xy,?_⟩
  intro z w xw zy
  obtain ⟨g,gx,rfl⟩ := sys.action xy xw rfl
  have eq : d x = d z := σ.injective ((sys.next xy).symm.trans (sys.next zy))
  obtain ⟨h,rfl,hy⟩ := sys.action xy zy eq
  obtain ⟨i,ei⟩ := Subgroup.mem_zpowers_iff.mp
    (show g ∈ Subgroup.zpowers a by rw [← sx,mem_stabilizer_iff];exact gx)
  obtain ⟨j,ej⟩ := Subgroup.mem_zpowers_iff.mp
    (show h ∈ Subgroup.zpowers b by rw [← sy,mem_stabilizer_iff];exact hy)
  have gh : g*h = h*g := by rw [← ei,← ej];exact (comm.zpow_zpow i j).eq
  have step := sys.stable (g*h) xy
  rwa [mul_smul,mul_smul,hy,← mul_smul,gh,mul_smul,gx] at step

variable {G : Type} [Group G] [Finite G] {S : Set G} [Nontrivial S]
    {d : X → S} {σ : Equiv.Perm S}
    [Finite X] [Finite P] (hc : (gGraph G S).Connected)
    (three : Nat.card S = 3) (cycle : σ.IsCycleOn Set.univ)
    {l : Vertex G S → X} (onto : Function.Surjective l) (hd : ∀ v, d (l v) = v.1)
    (sys : Rotation.System P (imageRel l (ManyPower.arcs σ)) d σ)
    (ul : ManyPower.Uniform (⊤ : Subgroup P) X)
include hc three cycle onto hd sys ul

theorem star (a : S → P) (stab : ∀ s, stabilizer P (l (point s 1)) = Subgroup.zpowers (a s))
    (i : S) (mid : ∀ j, Commute (a i) (a j)) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  let T := imageRel l (ManyPower.arcs σ)
  have step (s : S) (x : G) : T (l (point s x)) (l (point (σ s) x)) :=
    ⟨_,_,rfl,rfl,adj_pt _ _ _ (frame_cycle three σ cycle s).1,rfl⟩
  apply Rotation.switch _ (Rotation.perm sys ul)
  intro x y
  obtain ⟨v,rfl⟩ := onto x
  obtain ⟨w,rfl⟩ := onto y
  refine Core.at_witness (fun z => EqvGen (Rotation.Exchange T) (l v) (l z))
    ?_ hc v w (.refl _)
  intro g
  apply Core.ignore_one cycle (σ i)
  intro s ne
  have comm : Commute (a s) (a (σ s)) := by
    by_cases e : i = s
    · subst s; exact mid _
    rw [(orient_pair three σ cycle i s e).resolve_left ne.symm]
    exact (mid _).symm
  have link := shift_exchange sys (exchange sys (step s 1) (stab _) (stab _) comm)
    (step s g) ((hd _).trans (hd (point s g)).symm)
  exact ⟨fun h => .trans _ _ _ h (.rel _ _ link),
    fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ link))⟩


end
end Gillibert.General.Tri
end

section
/-! # Tag orders not divisible by four in a nilpotent group with three tags

The Sylow 2-subgroup has three involutory generators. Either they all
have negative sign for one character, or one commutes with the other
two. Both options suffice to construct the required directed tour.
-/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {P G X : Type} [Group P] [Group G]

theorem no_four_inv [Finite P] {n : ℕ} (size : Nat.card P = 2^n)
    (f : G →* P) (s : G) (sq : ¬ 4 ∣ orderOf s) : (f s)⁻¹ = f s := by
  have div : orderOf (f s) ∣ 2^n := size ▸ orderOf_dvd_natCard (f s)
  have sf : ¬4 ∣ orderOf (f s) := fun h => sq (h.trans (orderOf_map_dvd f s))
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  rw [eq] at sf
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_two,← orderOf_dvd_iff_pow_eq_one,eq]
  by_cases z : k = 0
  · simp [z]
  have small : k < 2 := by
    by_contra! h
    exact sf (show 2^2 ∣ 2^k from pow_dvd_pow 2 h)
  rw [show k = 1 by omega,pow_one]

local instance actionTriLow {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable [Finite G] [Group.IsNilpotent G] {S : Set G}
    (hc : (gGraph G S).Connected) (three : Nat.card S = 3)
    (low : ∀ s : S, ¬4 ∣ orderOf (s:G))
include hc three low

theorem no_four_factor [Nontrivial S] (vt : IsVertexTransitive (gGraph G S))
    {σ : Equiv.Perm S} (cycle : σ.IsCycleOn Set.univ)
    {n : ℕ} (Q : Subgroup G) (cop : (Nat.card Q).Coprime Q.index)
    (size : Q.index = 2^n)
    (l : Vertex G S → X) (onto : Function.Surjective l)
    (fibers : ∀ x y, l x = l y ↔ x ∈ orbit Q y) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
  have sys := Rotation.system hc cycle
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp co lp rp hd he
  have ul := Rotation.uniform pair sys left right hd he onto co (uniform hc vt cycle)
  let a := fun s : S => shadow cmp (s:G)
  have gp : IsPGroup 2 P := IsPGroup.of_card (card.trans size)
  have inv : ∀ s, (a s)⁻¹ = a s :=
    fun s => no_four_inv (card.trans size) (shadow cmp) _ (low s)
  rcases dichotomy gp three a inv (shadow_gen cmp hc) with ⟨f,nz⟩|⟨i,mid⟩
  · exact sign_tour left (fun s => l (point s 1)) (fun s => hd _) a
      (shadow_fix cmp lp co) inv f nz gp
  exact star hc three cycle onto hd left ul a (shadow_fix cmp lp co) i mid


end
end Gillibert.General.Tri
end

section
/-! # Three palette-transitive tags of arbitrary odd or twice-odd order -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSlabResult {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] [Finite G] [Group.IsNilpotent G] {S : Set G}
    (hc : (gGraph G S).Connected) (three : Nat.card S = 3) (tr : palette S)
include hc three tr

theorem projected_transitive [Nontrivial S] (vt : IsVertexTransitive (gGraph G S))
    {σ : Equiv.Perm S} (cycle : σ.IsCycleOn Set.univ)
    {p n : ℕ} (Q : Subgroup G)
    (cop : (Nat.card Q).Coprime Q.index) (hp : p.Prime) (size : Q.index = p^n)
    (l : Vertex G S → X) (onto : Function.Surjective l)
    (fibers : ∀ x y, l x = l y ↔ x ∈ orbit Q y) :
    VT (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Fact p.Prime := ⟨hp⟩
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
  have : Finite Y := Finite.of_surjective r rp.onto
  have sys := Rotation.system hc cycle
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp co lp rp hd he
  let U := imageRel l (ManyPower.arcs σ)
  have h : Rotation.Product P Q (ManyPower.arcs σ) U
      (imageRel r (ManyPower.arcs σ)) d e l r σ := ⟨pair,left,right,co,onto⟩
  have ul := Rotation.uniform pair sys left right hd he onto co (uniform hc vt cycle)
  have gp : IsPGroup p P := IsPGroup.of_card (card.trans size)
  have cp : (Nat.card P).Coprime P.index := by rw [cmp.symm.index_eq_card];exact co
  obtain ⟨f,col,stay⟩ := Slab.restrict gp cp three cycle tr
  obtain ⟨k,move⟩ := Slab.projected h (Slab.room P σ)
    ⟨_,Slab.point_mem P σ (Classical.arbitrary S)⟩ (Slab.edges h rp he cycle)
    (Slab.links h rp hd he) (Slab.move h lp) ul cycle f
    (fun v => by rw [hd,hd,col]) stay
  exact Slab.transitive left k move

theorem slab_factor [Nontrivial S] (vt : IsVertexTransitive (gGraph G S))
    {σ : Equiv.Perm S} (cycle : σ.IsCycleOn Set.univ)
    {p n : ℕ} (Q : Subgroup G)
    (cop : (Nat.card Q).Coprime Q.index) (hp : p.Prime) (size : Q.index = p^n)
    (l : Vertex G S → X) (onto : Function.Surjective l)
    (fibers : ∀ x y, l x = l y ↔ x ∈ orbit Q y) (bound : Nat.card S ≤ p) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨d,hd,left⟩ := (Rotation.system hc cycle).factor cmp lp
  have turn := projected_transitive hc three tr vt cycle Q cop hp size l onto fibers
  exact Rotation.power_tour left cycle turn hp (card.trans size) bound

theorem nil_palette (low : ∀ s : S, ¬4 ∣ orderOf (s:G)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨σ,cycle,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have vt : IsVertexTransitive (gGraph G S) := fun x y =>
    (tr x y).imp fun _ h => h.1
  have all : Rotation.towers G (ManyPower.arcs σ) := by
    intro Q co p n hp size X l onto fibers
    by_cases two : p = 2
    · subst p
      exact no_four_factor hc three low vt cycle Q co size l onto fibers
    have := hp.two_le
    exact slab_factor hc three tr vt cycle Q co hp size l onto fibers (by omega)
  have tour := Rotation.merge (Rotation.system hc cycle) cycle (uniform hc vt cycle) all
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path
    (point (Classical.arbitrary S) 1)


end
end Gillibert.General.Tri
end

section
/-! # The common refinement of the components of two-color subgraphs -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionHull {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {P : Subgroup G} {τ : Equiv.Perm S}

def share (s t : S) (x y : Vertex G S) : Prop :=
  x.1 = s ∧ y.1 = s ∧ ∃ z, z.1 = t ∧ (gGraph G S).Adj x z ∧ (gGraph G S).Adj y z

def Together (x y : Vertex G S) : Prop :=
  x.1 = y.1 ∧ ∀ t : S, x.1 ≠ t → EqvGen (share x.1 t) x y

theorem Together.refl (x : Vertex G S) : Together x x :=
  ⟨rfl,fun _ _ => .refl _⟩

theorem Together.symm {x y : Vertex G S} (h : Together x y) : Together y x := by
  refine ⟨h.1.symm,?_⟩
  rw [← h.1]
  exact fun t ne => .symm _ _ (h.2 t ne)

theorem Together.trans {x y z : Vertex G S} (h : Together x y) (k : Together y z) :
    Together x z := by
  refine ⟨h.1.trans k.1,fun t ne => .trans _ _ _ (h.2 t ne) ?_⟩
  rw [h.1]
  exact k.2 t (h.1 ▸ ne)

theorem Together.image {x y : Vertex G S} (h : Together x y)
    (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1) :
    Together (f x) (f y) := by
  refine ⟨by rw [tag,tag,h.1],?_⟩
  rw [tag]
  intro t
  obtain ⟨b,rfl⟩ := τ.surjective t
  intro ne
  refine equiv_of_arcs f ?_ (h.2 b (fun e => ne (congrArg τ e)))
  rintro a c ⟨ea,ec,z,ez,az,cz⟩
  exact .rel _ _ ⟨by rw [tag,ea],by rw [tag,ec],f z,by rw [tag,ez],
    f.map_adj_iff.mpr az,f.map_adj_iff.mpr cz⟩

def Compatible (S : Set G) : Prop :=
  ∀ u : S → Vertex G S, (∀ i, (u i).1 = i) →
    (∀ i j, i ≠ j → (gGraph G S).Adj (u i) (u j)) →
    ∃ z : G, ∀ i, Together (u i) (point i z)

def room (P : Subgroup G) (S : Set G) : Set (Vertex G S) :=
  {v | ∃ u ∈ Residue.slice P S, Together v u}

theorem point_mem (P : Subgroup G) (s : S) :
    point s 1 ∈ room P S := ⟨_,Residue.start P s,.refl _⟩

def shift (S : Set G) (g : G) : gGraph G S ≃g gGraph G S where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    change (gGraph G S).Adj (g • x) (g • y) ↔ _
    exact ⟨fun h => by simpa using ManyPower.right_stable g⁻¹ h,ManyPower.right_stable g⟩

theorem fixed (P : Subgroup G) (S : Set G) :
    P ≤ stabilizer G (room P S) := by
  have act (g : G) (hg : g ∈ P) {v : Vertex G S} (hv : v ∈ room P S) :
      g • v ∈ room P S := by
    obtain ⟨u,hu,h⟩ := hv
    have e : g • Residue.slice P S = Residue.slice P S := Residue.fixed P S hg
    exact ⟨g • u,e.subset (Set.smul_mem_smul_set (a:=g) hu),
      h.image (τ:=1) (shift S g) (fun _ => rfl)⟩
  intro g hg
  rw [mem_stabilizer_iff]
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact act g hg hu
  intro hv
  exact ⟨_,act g⁻¹ (P.inv_mem hg) hv,smul_inv_smul _ _⟩

theorem closed (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1)
    {x y : Vertex G S} (mem : x ∈ f '' room P S) (h : Together y x) :
    y ∈ f '' room P S := by
  obtain ⟨a,⟨u,hu,e⟩,rfl⟩ := mem
  have inv (v : Vertex G S) : (f.symm v).1 = τ.symm v.1 := by
    rw [Equiv.eq_symm_apply,← tag,f.apply_symm_apply]
  have k := h.image f.symm inv
  rw [f.symm_apply_apply] at k
  exact ⟨_,⟨u,hu,k.trans e⟩,f.apply_symm_apply _⟩


end
end Gillibert.General.Hull
end

section
/-! # The translated hulls exhaust the fixed images -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionHullCone {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {P : Subgroup G} {τ : Equiv.Perm S}
    (good : Compatible S) (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1)
include good tag

theorem clique (P : Subgroup G) :
    ∃ z : G, ∀ t : S, point t z ∈ f '' room P S := by
  let u := fun t => f (point (τ.symm t) 1)
  have col (t : S) : (u t).1 = t := (tag _).trans (τ.apply_symm_apply _)
  have adj (i j : S) (ne : i ≠ j) : (gGraph G S).Adj (u i) (u j) :=
    f.map_adj_iff.mpr (adj_pt _ _ _ (τ.symm.injective.ne ne))
  obtain ⟨z,hz⟩ := good u col adj
  exact ⟨z,fun t => closed f tag (Set.mem_image_of_mem _ (point_mem P _)) (hz t).symm⟩

theorem desc [Finite G] [P.Normal]
    (fix : ∀ g : P, g.val • (f '' room P S) = f '' room P S) :
    f '' room P S ∈ orbit G (room P S) := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨z,hz⟩ := clique good f tag P
  refine ⟨z⁻¹,Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · rintro _ ⟨_,⟨_,⟨s,p,rfl⟩,edge⟩,rfl⟩
    have mem : z⁻¹ • point s 1 ∈ f '' room P S := by rw [point_right,inv_inv,one_mul];exact hz _
    have h : z⁻¹*p.val*z ∈ P := by
      simpa using Subgroup.Normal.conj_mem (inferInstance : P.Normal) _ p.property z⁻¹
    have inc := Set.smul_mem_smul_set (a:=z⁻¹*p.val*z) mem
    rw [fix ⟨_,h⟩,mul_smul,mul_smul,smul_inv_smul] at inc
    exact closed f tag inc (edge.image (τ:=1) (shift S z⁻¹) (fun _ => rfl))
  · rw [Set.ncard_image_of_injective _ f.injective]
    exact (Set.ncard_image_of_injective (room P S)
      (show Function.Injective (z⁻¹ • ·) from fun _ _ h => smul_left_cancel _ h)).symm.le


end
end Gillibert.General.Hull
end

section
/-! # Every realized palette permutation stabilizes some choice of representatives -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionHullCount {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {P : Subgroup G} {τ : Equiv.Perm S}

def copies (P : Subgroup G) (τ : Equiv.Perm S) :
    SubMulAction P (Set (Vertex G S)) where
  carrier := {U | ∃ f : gGraph G S ≃g gGraph G S,
    (∀ x, (f x).1 = τ x.1) ∧ f '' room P S = U}
  smul_mem' := by
    rintro g _ ⟨f,hf,rfl⟩
    exact ⟨f.trans (shift S g.val),hf,(Set.image_image (f := f) (g := shift S g.val)
      (room P S)).symm⟩

theorem equal (f : gGraph G S ≃g gGraph G S) (h : ∀ x, (f x).1 = τ x.1) :
    Nat.card (copies (S:=S) P 1) = Nat.card (copies P τ) := by
  let next (b : copies (S:=S) P 1) : copies P τ := ⟨f '' b.val,by
    obtain ⟨_,g,hg,rfl⟩ := b
    exact ⟨g.trans f,fun x => (h _).trans (congrArg τ (hg x)),
      (Set.image_image (f:=g) (g:=f) _).symm⟩⟩
  apply Nat.card_congr
  refine Equiv.ofBijective next ⟨?_,?_⟩
  · intro b c eq
    exact Subtype.ext (Set.image_injective.mpr f.injective
      (congrArg (fun u : copies P τ => u.val) eq))
  rintro ⟨_,g,hg,rfl⟩
  have inv (x : Vertex G S) : (f.symm (g x)).1 = x.1 := by
    apply τ.injective
    rw [← h,f.apply_symm_apply,hg]
  refine ⟨⟨_,g.trans f.symm,inv,rfl⟩,Subtype.ext ?_⟩
  change f '' ((g.trans f.symm) '' room P S) = g '' room P S
  rw [Set.image_image]
  exact congrArg (· '' room P S) (show (fun v => f ((g.trans f.symm) v)) = g
    from funext fun v => f.apply_symm_apply (g v))

theorem restrict [Finite G] {p : ℕ} [Fact p.Prime] [P.Normal] (gp : IsPGroup p P)
    (cop : (Nat.card P).Coprime P.index) (good : Compatible S) (tr : Tri.palette S)
    (a b : S) :
    ∃ (k : gGraph G S ≃g gGraph G S) (τ : Equiv.Perm S),
      τ a = b ∧ (∀ x, (k x).1 = τ x.1) ∧ k '' room P S = room P S := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨f,c,ci,ca,hu⟩ := Tri.color_move tr a b
  let τ : Equiv.Perm S := Equiv.ofBijective c ⟨ci,Finite.injective_iff_surjective.mp ci⟩
  have col (v : Vertex G S) : (f v).1 = τ v.1 := hu _
  have asc (U : Set (Vertex G S)) (m : U ∈ orbit G (room P S)) :
      U ∈ copies (S:=S) P 1 ∧ ∀ g : P, g.val • U = U := by
    obtain ⟨z,rfl⟩ := m
    refine ⟨⟨shift S z,fun _ => rfl,rfl⟩,?_⟩
    intro g
    have h : z⁻¹*g.val*z ∈ P := by
      simpa using Subgroup.Normal.conj_mem (inferInstance : P.Normal) _ g.property z⁻¹
    have e : (z⁻¹*g.val*z) • room P S = room P S := fixed P S h
    rw [mul_smul,mul_smul] at e
    exact inv_smul_eq_iff.mp e
  have dn (U : Set (Vertex G S)) (m : U ∈ copies (S:=S) P 1)
      (fix : ∀ g : P, g.val • U = U) : U ∈ orbit G (room P S) := by
    obtain ⟨g,hg,rfl⟩ := m
    exact desc good g hg fix
  obtain ⟨U,⟨g,hg,rfl⟩,fix⟩ := Residue.count gp cop _ (fixed P S) _ _ (equal f col) dn asc
  obtain ⟨z,hz⟩ := desc good g hg fix
  refine ⟨g.trans (shift S z⁻¹),τ,ca,hg,?_⟩
  change (fun v => shift S z⁻¹ (g v)) '' room P S = _
  rw [← Set.image_image (f:=g) (g:=shift S z⁻¹),← hz]
  exact inv_smul_smul z _


end
end Gillibert.General.Hull
end

section
/-! # Transport of a projected adjacency under a change of cyclic order

The proof of Rotation.Product.common_image works for a relation
isomorphism between two different cyclic orders. -/
namespace Gillibert.General.Rotation.Product
open Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {V I X Y P Q : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    {U : X → X → Prop} {T : Y → Y → Prop}
    [Finite X] [Finite Y]

variable {R' : V → V → Prop} {U' : X → X → Prop} {T' : Y → Y → Prop}
    {d' : X → I} {e' : Y → I} {σ' : Equiv.Perm I}

theorem map_overlap (f : R ≃r R') (x y : V) :
    overlap R' (f x) (f y) = overlap R x y := by
  have eq : nb R' (f x) ∩ nb R' (f y) = f '' (nb R x ∩ nb R y) := by
    ext z
    obtain ⟨a,rfl⟩ := f.surjective z
    constructor
    · exact fun ⟨u,v⟩ => ⟨a,⟨f.map_rel_iff.mp u,f.map_rel_iff.mp v⟩,rfl⟩
    · rintro ⟨b,⟨u,v⟩,e⟩
      have ba := f.injective e
      subst b
      exact ⟨f.map_rel_iff.mpr u,f.map_rel_iff.mpr v⟩
  exact congrArg Set.ncard eq |>.trans (Set.ncard_image_of_injective _ f.injective)

omit [Finite X] [Finite Y] in
theorem map_degree (h : Product P Q R U T d e l r σ)
    (k : Product P Q R' U' T' d' e' l r σ') (f : R ≃r R') (v : V) :
    deg U' (l (f v)) = deg U (l v) := by
  have eq := map_overlap f v v
  rw [overlap_self,overlap_self,k.deg_mul,h.deg_mul] at eq
  have a := h.cop.of_dvd (k.left.deg_dvd (l (f v))) (h.right.deg_dvd (r v))
  have b := h.cop.of_dvd (h.left.deg_dvd (l v)) (k.right.deg_dvd (r (f v)))
  exact Nat.dvd_antisymm (a.dvd_of_dvd_mul_right (by rw [← eq];exact dvd_mul_right _ _))
    (b.dvd_of_dvd_mul_right (by rw [eq];exact dvd_mul_right _ _))

theorem image_across [Finite V] (h : Product P Q R U T d e l r σ)
    (k : Product P Q R' U' T' d' e' l r σ') (f : R ≃r R')
    (a b : V) (eq : l a = l b) (pos : 0 < overlap R a b) :
    nb U' (l (f a)) = nb U' (l (f b)) := by
  by_cases atomic : Atomic R a b
  · apply k.right_step_eq
    refine ⟨⟨by rwa [map_overlap],?_⟩,?_⟩
    · rintro ⟨v,lx,ly⟩
      obtain ⟨w,rfl⟩ := f.surjective v
      rw [map_overlap,map_overlap] at lx ly
      exact atomic.2 ⟨w,lx,ly⟩
    · rw [h.map_degree k,map_overlap,h.overlap_mul,← eq,overlap_self]
      exact dvd_mul_right _ _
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
  exact (h.image_across k f a w wx.symm (pos.trans aw)).trans
    (h.image_across k f w b (wx.trans eq) (pos.trans wb))
termination_by Nat.card V - overlap R a b
decreasing_by
  · have le : overlap R a w ≤ Nat.card V :=
      (Set.ncard_mono (Set.subset_univ _)).trans_eq (Set.ncard_univ V)
    omega
  · have le : overlap R w b ≤ Nat.card V :=
      (Set.ncard_mono (Set.subset_univ _)).trans_eq (Set.ncard_univ V)
    omega


end
end Gillibert.General.Rotation.Product
end

section
/-! # Along the enlarged slice one-step overlap arguments work in both directions -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

def trace {A : Type} (R : A → A → Prop) := EqvGen fun a b => ∃ c, R a c ∧ R b c

variable {V X Y P Q I : Type} [Group P] [Group Q] [MulAction P X] [MulAction Q Y]
    [Finite X] [Finite Y] {U : X → X → Prop} {T : Y → Y → Prop}
    {l : V → X} {r : V → Y} {R : V → V → Prop}
    {d : X → I} {e : Y → I} {σ : Equiv.Perm I}
    (h : Rotation.Product P Q R U T d e l r σ)
include h

omit [Finite X] [Finite Y] in
theorem chain_color {a b : Y} (edge : trace T a b) : e a = e b := by
  induction edge with
  | rel x y m =>
    obtain ⟨z,xz,yz⟩ := m
    exact σ.injective ((h.right.next xz).symm.trans (h.right.next yz))
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

variable [Finite V]

theorem transport {R' : V → V → Prop} {U' : X → X → Prop} {T' : Y → Y → Prop}
    {d' : X → I} {e' : Y → I} {σ' : Equiv.Perm I}
    (k : Rotation.Product P Q R' U' T' d' e' l r σ') (f : R ≃r R') {v w : V} (eq : l v = l w)
    (connected : trace T (r v) (r w)) :
    nb U' (l (f v)) = nb U' (l (f w)) := by
  have aux {a b : Y} (path : trace T a b) : ∀ i j,
      r i = a → r j = b → l i = l j → nb U' (l (f i)) = nb U' (l (f j)) := by
    induction path with
    | rel a b m =>
      intro i j fi fj ij
      obtain ⟨z,az,bz⟩ := m
      obtain ⟨x,ix⟩ := h.left.base.out (l i)
      obtain ⟨u,hx,hz⟩ := h.mix x z (by rw [h.left.next ix,h.right.next az,h.compatible,fi])
      have iu := (h.arcs i u).mpr (by rw [fi,hx,hz];exact ⟨ix,az⟩)
      have ju := (h.arcs j u).mpr (by rw [fj,hx,hz,← ij];exact ⟨ix,bz⟩)
      exact h.image_across k f i j ij ((Set.ncard_pos (Set.toFinite _)).mpr ⟨u,iu,ju⟩)
    | refl a =>
      intro i j fi fj ij
      rw [h.injective (Prod.ext ij (fi.trans fj.symm))]
    | symm a b _ ih =>
      intro i j fi fj ij
      exact (ih j i fj fi ij.symm).symm
    | trans a b c ab _ first last =>
      intro i j fi fj ij
      obtain ⟨z,hz,kz⟩ := h.mix (l i) b (by rw [h.compatible,fi,chain_color h ab])
      exact (first i z fi kz hz.symm).trans (last z j kz fj (hz.trans ij))
  exact aux connected v w rfl rfl eq


end
end Gillibert.General.Hull
end

section
/-! # The coprime product structure holds in every cyclic ordering -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

section
variable {I : Type} {σ : Equiv.Perm I}

theorem conjugate (cy : σ.IsCycleOn Set.univ) (τ : Equiv.Perm I) :
    (τ * σ * τ⁻¹).IsCycleOn Set.univ := by
  have e := cy.conj (g := τ)
  rwa [Set.image_univ,Equiv.range_eq_univ] at e

theorem ordering [Finite I] [Nontrivial I] (s t : I) (ne : s ≠ t) :
    ∃ σ : Equiv.Perm I, σ.IsCycleOn Set.univ ∧ σ s = t := by
  obtain ⟨σ,cy,_⟩ := (Set.countable_univ (α := I)).exists_cycleOn
  have sn := cy.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  let τ := Equiv.swap (σ s) t
  refine ⟨_,conjugate cy τ,?_⟩
  have eq : τ⁻¹ s = s := by
    change τ.symm s = s
    apply τ.injective
    rw [Equiv.apply_symm_apply]
    exact (Equiv.swap_apply_of_ne_of_ne sn.symm ne).symm
  rw [Equiv.Perm.mul_apply,eq,Equiv.Perm.mul_apply]
  exact Equiv.swap_apply_left _ _

end

local instance actionHullSystems {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] {S : Set G} {P Q : Subgroup G}
    {σ τ : Equiv.Perm S} {l : Vertex G S → X} {r : Vertex G S → Y}
    [MulAction G X] [MulAction G Y]

def turn (σ : Equiv.Perm S) (f : gGraph G S ≃g gGraph G S)
    (col : ∀ a, (f a).1 = τ a.1) :
    ManyPower.arcs σ ≃r ManyPower.arcs (τ * σ * τ⁻¹) where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro x y
    change ((gGraph G S).Adj (f x) (f y) ∧ (τ * σ * τ⁻¹) (f x).1 = (f y).1) ↔ _
    rw [f.map_adj_iff,col,col,Equiv.Perm.mul_apply,Equiv.Perm.coe_inv,Equiv.symm_apply_apply,
      Equiv.Perm.mul_apply,τ.injective.eq_iff]
    rfl

def Systems (P Q : Subgroup G) (l : Vertex G S → X) (r : Vertex G S → Y) : Prop :=
  ∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ →
    ∃ (d : X → S) (e : Y → S), (∀ a, d (l a) = a.1) ∧ (∀ a, e (r a) = a.1) ∧
      Rotation.Product P Q (ManyPower.arcs σ) (imageRel l (ManyPower.arcs σ))
        (imageRel r (ManyPower.arcs σ)) d e l r σ

theorem systems [Finite G] [P.Normal] [Q.Normal] [Nontrivial S]
    (hc : (gGraph G S).Connected) (cmp : P.IsComplement' Q)
    (cop : (Nat.card P).Coprime (Nat.card Q))
    (lp : Projection Q l) (rp : Projection P r) :
    Systems P Q l r := by
  intro σ cyc
  have sys := Rotation.system hc cyc
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  exact ⟨d,e,hd,he,sys.split cmp cop lp rp hd he,left,right,cop,lp.onto⟩

theorem right [Nontrivial S] (rp : Projection P r) (cycle : σ.IsCycleOn Set.univ)
    (a : Vertex G S) (ma : a ∈ room P S) :
    trace (imageRel r (ManyPower.arcs σ)) (r a) (r (point a.1 1)) := by
  obtain ⟨_,⟨s,g,rfl⟩,m⟩ := ma
  have ne := cycle.apply_ne Set.nontrivial_univ (Set.mem_univ a.1)
  have path : trace (imageRel r (ManyPower.arcs σ)) (r a) (r (g • point s 1)) := by
    refine equiv_of_arcs r ?_ (m.2 _ ne.symm)
    rintro u v ⟨iu,iv,z,iz,uz,vz⟩
    exact .rel _ _ ⟨r z,⟨u,z,rfl,rfl,uz,by rw [iu,iz]⟩,⟨v,z,rfl,rfl,vz,by rw [iv,iz]⟩⟩
  rw [rp.quot_eq] at path
  rwa [show a.1 = s from m.1]


end
end Gillibert.General.Hull
end

section
/-! # Transport of full adjacency via a suitable cyclic ordering -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionHullEdges {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] {S : Set G} {P Q : Subgroup G}
    {σ τ : Equiv.Perm S} {l : Vertex G S → X} {r : Vertex G S → Y}
    [MulAction G X] [MulAction G Y] [Finite G] [Nontrivial S]
    (sys : Systems P Q l r) (lp : Projection Q l) (rp : Projection P r)
include sys rp

theorem edges (x y : X) (xy : imageRel l (gGraph G S).Adj x y) :
    ∃ a ∈ room P S, ∃ b ∈ room P S, l a = x ∧ l b = y ∧ (gGraph G S).Adj a b := by
  obtain ⟨u,v,rfl,rfl,uv⟩ := xy
  obtain ⟨σ,cy,eq⟩ := ordering u.1 v.1 uv.1
  obtain ⟨d,e,hd,he,h⟩ := sys σ cy
  have rep (z : X) : ∃ v ∈ room P S, l v = z ∧ r v = r (point (d z) 1) := by
    obtain ⟨v,hv,kv⟩ := h.mix z (r (point (d z) 1)) (he (point (d z) 1)).symm
    obtain ⟨p,hp⟩ := (rp.fibers _ _).mp kv
    exact ⟨v,⟨v,⟨d z,p,hp⟩,.refl _⟩,hv,kv⟩
  obtain ⟨a,ma,ha,ka⟩ := rep (l u)
  obtain ⟨b,mb,hb,kb⟩ := rep (l v)
  refine ⟨a,ma,b,mb,ha,hb,((h.arcs _ _).mpr ?_).1⟩
  rw [ha,hb,ka,kb,hd,hd]
  exact ⟨⟨u,v,rfl,rfl,uv,eq⟩,((h.arcs _ _).mp ⟨adj_pt _ _ _ uv.1,eq⟩).2⟩

include lp in
theorem preserve (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1)
    {a b : Vertex G S} (ha : a ∈ room P S) (hb : b ∈ room P S) (ab : l a = l b)
    {y : X} (ay : imageRel l (gGraph G S).Adj (l (f a)) y) :
    imageRel l (gGraph G S).Adj (l (f b)) y := by
  have : Finite X := Finite.of_surjective l lp.onto
  have : Finite Y := Finite.of_surjective r rp.onto
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨w,aw,rfl⟩ := lp.preimage_out ManyPower.right_stable ay
  obtain ⟨v,rfl⟩ := f.surjective w
  have av := f.map_adj_iff.mp aw
  obtain ⟨σ,cy,eq⟩ := ordering a.1 v.1 av.1
  obtain ⟨d,e,hd,he,h⟩ := sys σ cy
  obtain ⟨_,_,_,_,k⟩ := sys _ (conjugate cy τ)
  have link : trace (imageRel r (ManyPower.arcs σ)) (r a) (r b) := by
    have z := right rp cy a ha
    rw [show a.1 = b.1 from (hd _).symm.trans ((congrArg d ab).trans (hd _))] at z
    exact .trans _ _ _ z (.symm _ _ (right rp cy b hb))
  let g := turn σ f tag
  have e := transport h k g ab link
  have inc := ((k.arcs _ _).mp (g.map_rel_iff.mpr ⟨av,eq⟩)).1
  obtain ⟨u,w,hu,hw,uw⟩ := (Set.ext_iff.mp e _).mp inc
  exact ⟨u,w,hu,hw,uw.1⟩


end
end Gillibert.General.Hull
end

section
/-! # The restriction of the projection to the hull has constant fiber size -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionHullFiber {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] {S : Set G} {P Q : Subgroup G}
    {σ τ : Equiv.Perm S} {l : Vertex G S → X} {d : X → S}
    [MulAction G X]

theorem within {A : Set (Vertex G S)} (f : gGraph G S ≃g gGraph G S) (stay : f '' A = A)
    (v : Vertex G S) : v ∈ A ↔ f v ∈ A := by
  conv_rhs => rw [← stay]
  refine ⟨Set.mem_image_of_mem f,?_⟩
  rintro ⟨u,hu,eq⟩
  exact (f.injective eq) ▸ hu

variable (left : Rotation.System P (imageRel l (ManyPower.arcs σ)) d σ)
    (lp : Projection Q l)
include left lp

theorem move (x y : X) (same : d y = d x) :
    ∃ f : Equiv.Perm (room P S), ∀ u, l u.val = x ↔ l (f u).val = y := by
  obtain ⟨g,gy⟩ := (show y ∈ orbit P x by rw [left.orbit_eq];exact same)
  have pres : shift S g.val '' room P S = room P S := fixed P S g.property
  refine ⟨Equiv.subtypeEquiv (MulAction.toPerm g.val) (within _ pres),?_⟩
  intro u
  change l u.val = x ↔ l (g.val • u.val) = y
  change g.val • x = y at gy
  rw [lp.act,← gy]
  exact ⟨fun h => h ▸ rfl,smul_left_cancel _⟩

theorem uniform [Finite G] {p : ℕ} [Fact p.Prime] [P.Normal] (gp : IsPGroup p P)
    (cop : (Nat.card P).Coprime P.index) (good : Compatible S) (tr : Tri.palette S)
    (unif : ManyPower.Uniform (⊤ : Subgroup P) X)
    (ld : ∀ a, d (l a) = a.1) (x y : X) :
    {u : room P S | l u.val = x}.ncard = {u : room P S | l u.val = y}.ncard := by
  have : Finite X := Finite.of_surjective l lp.onto
  let L := fun u : room P S => l u.val
  obtain ⟨g,τ,xy,tag,stay⟩ := restrict gp cop good tr (d x) (d y)
  let f : Equiv.Perm (room P S) := Equiv.subtypeEquiv g.toEquiv (within _ stay)
  have lift (v : room P S) : d (L (f v)) = τ (d (L v)) := by
    change d (l (g v.val)) = τ (d (l v.val))
    rw [ld,ld,tag]
  have eq : {u | d (L u) = d y} = f '' {u | d (L u) = d x} := by
    ext z
    constructor
    · intro hz
      obtain ⟨v,rfl⟩ := f.surjective z
      exact ⟨v,τ.injective ((lift _).symm.trans (hz.trans xy.symm)),rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact (lift _).trans ((congrArg τ hu).trans xy)
  have size : {z | d z = d y}.ncard = {z | d z = d x}.ncard := by
    rw [← left.top_orbit,← left.top_orbit,unif]
  have e := congrArg Set.ncard eq
  have bundle := Slab.bundle (l:=L) (move left lp)
  rw [Set.ncard_image_of_injective _ f.injective,bundle,bundle,size] at e
  exact Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (Set.toFinite {z | d z = d x})).mpr ⟨x,rfl⟩) e.symm


end
end Gillibert.General.Hull
end

section
/-! # Projecting a transitive palette action to a Sylow factor -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionHullLift {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] {S : Set G} {P Q : Subgroup G}
    {σ τ : Equiv.Perm S} {l : Vertex G S → X} {r : Vertex G S → Y} {d : X → S}
    [MulAction G X] [MulAction G Y] [Finite G] [Nontrivial S]
    (sys : Systems P Q l r) (lp : Projection Q l) (rp : Projection P r)
    (ld : ∀ a, d (l a) = a.1)
include sys lp rp ld

theorem projected (equal : ∀ x y, {u : room P S | l u.val = x}.ncard =
      {u : room P S | l u.val = y}.ncard)
    (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1)
    (stay : f '' room P S = room P S) :
    ∃ k : imageRel l (gGraph G S).Adj ≃r imageRel l (gGraph G S).Adj,
      ∀ x, d (k x) = τ (d x) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l lp.onto
  let L := fun a : room P S => l a.val
  let F : Equiv.Perm (room P S) := Equiv.subtypeEquiv f.toEquiv (within _ stay)
  let a : room P S := ⟨_,point_mem P (Classical.arbitrary S)⟩
  obtain ⟨g,hg⟩ := Tensor.project_perm (l:=L) F a (fun x => equal x _)
  have pick (x : X) : ∃ v ∈ room P S, l v = x ∧ l (f v) = g x := by
    obtain ⟨v,hv,kv⟩ := hg x
    exact ⟨v.val,v.property,hv,kv⟩
  let T := imageRel l (gGraph G S).Adj
  have sym {x y : X} : T x y → T y x := by
    rintro ⟨u,v,rfl,rfl,uv⟩
    exact ⟨v,u,rfl,rfl,uv.symm⟩
  have map {x y : X} (xy : T x y) : T (g x) (g y) := by
    obtain ⟨u,hu,v,hv,ux,vy,uv⟩ := edges sys rp x y xy
    obtain ⟨b,hb,bx,gx⟩ := pick x
    obtain ⟨c,hc,cy,gy⟩ := pick y
    have e : T (l (f u)) (l (f v)) := ⟨_,_,rfl,rfl,f.map_adj_iff.mpr uv⟩
    have e' := preserve sys lp rp f tag hu hb (ux.trans bx.symm) e
    rw [← gx,← gy]
    exact sym (preserve sys lp rp f tag hv hc (vy.trans cy.symm) (sym e'))
  have iff (x y : X) : T (g x) (g y) ↔ T x y := by
    let j := Equiv.prodCongr g g
    have step (z : X × X) : T (j.symm z).1 (j.symm z).2 → T z.1 z.2 := by
      intro e
      simpa [j] using map e
    simpa [j] using Core.stable_iff j.symm (fun z => T z.1 z.2) step (g x,g y)
  refine ⟨⟨g,fun {_ _} => iff _ _⟩,?_⟩
  intro x
  obtain ⟨v,_,rfl,eq⟩ := pick x
  change d (g _) = _
  rw [← eq,ld,ld,tag]

theorem transitive {p : ℕ} [Fact p.Prime] [P.Normal] (gp : IsPGroup p P)
    (cop : (Nat.card P).Coprime P.index) (good : Compatible S) (tr : Tri.palette S)
    (left : Rotation.System P (imageRel l (ManyPower.arcs σ)) d σ)
    (unif : ManyPower.Uniform (⊤ : Subgroup P) X) (x y : X) :
    ∃ (f : imageRel l (gGraph G S).Adj ≃r imageRel l (gGraph G S).Adj)
      (τ : Equiv.Perm S), f x = y ∧
        (∀ a, d (f a) = τ (d a)) ∧ (d x = d y → τ = 1) := by
  let T := imageRel l (gGraph G S).Adj
  obtain ⟨f,τ,col,eq,k⟩ : ∃ (f : T ≃r T) (τ : Equiv.Perm S),
      (∀ a, d (f a) = τ (d a)) ∧ τ (d x) = d y ∧ (d x = d y → τ = 1) := by
    by_cases same : d x = d y
    · exact ⟨RelIso.refl _,1,fun _ => rfl,same,fun _ => rfl⟩
    obtain ⟨g,τ,e,h,img⟩ := restrict gp cop good tr (d x) (d y)
    obtain ⟨f,col⟩ := projected sys lp rp ld (uniform left lp gp cop good tr unif ld) g h img
    exact ⟨f,τ,col,e,fun a => (same a).elim⟩
  obtain ⟨g,hg⟩ := (show y ∈ orbit P (f x) by rw [left.orbit_eq];exact ((col _).trans eq).symm)
  have stable := lp.image_stable ManyPower.right_stable
  let shift : T ≃r T := {
    toEquiv := MulAction.toPerm g.val
    map_rel_iff' := by
      intro a b
      change T (g.val • a) (g.val • b) ↔ _
      exact ⟨fun h => by simpa using stable g.val⁻¹ h,stable g.val⟩ }
  exact ⟨f.trans shift,τ,hg,fun a => (left.keep g _).trans (col a),k⟩


end
end Gillibert.General.Hull
end

section
/-! # A common point of the three pairwise cyclic cosets

Inside one cyclic coset, any three points admit a common representative
in the three cosets spanned by pairs. Normalize the first point to 1.
For the other two exponents m and m+k write m=a g, k=b g in lowest terms.
An exponent h divisible by m and m+k and congruent to m modulo k
can be found by the Chinese remainder theorem on a(a+b) and b.
-/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

theorem median_number (m k : ℕ) :
    ∃ h : ℕ, m ∣ h ∧ m + k ∣ h ∧ h ≡ m [MOD k] := by
  obtain ⟨a,b,c,am,bk⟩ := Nat.exists_coprime m k
  obtain ⟨n,d,e⟩ := Nat.chineseRemainder (c.mul_left (Nat.coprime_add_self_left.mpr c)) 0 a
  have div := Nat.modEq_zero_iff_dvd.mp d
  refine ⟨n * m.gcd k,?_,?_,?_⟩
  · conv_lhs => rw [am]
    exact (mul_dvd_mul ((dvd_mul_right a (a+b)).trans div) (dvd_refl _))
  · have eq : m + k = (a+b) * m.gcd k := by rw [add_mul,← am,← bk]
    exact eq.symm ▸ (mul_dvd_mul ((dvd_mul_left (a+b) a).trans div) (dvd_refl _))
  · have h := e.mul_right' (m.gcd k)
    rwa [← am,← bk] at h

variable {G : Type} [Group G] {S : Set G}

def segment (x y z : G) : Prop := z*x⁻¹ ∈ Subgroup.zpowers (y*x⁻¹)

theorem segment.symm {x y z : G} (h : segment x y z) : segment y x z := by
  unfold segment at *
  rw [show x*y⁻¹ = (y*x⁻¹)⁻¹ by simp,Subgroup.zpowers_inv]
  simpa [mul_assoc] using (Subgroup.zpowers (y*x⁻¹)).mul_mem h
    ((Subgroup.zpowers (y*x⁻¹)).inv_mem (Subgroup.mem_zpowers _))

theorem median_norm (a x : G) (m k : ℕ) :
    ∃ z, segment x (a^m*x) z ∧ segment x (a^(m+k)*x) z ∧
        segment (a^m*x) (a^(m+k)*x) z := by
  obtain ⟨h,hm,hk,eq⟩ := median_number m k
  refine ⟨a^h*x,?_,?_,?_⟩
  · obtain ⟨i,rfl⟩ := hm
    simp only [segment,mul_inv_cancel_right,pow_mul]
    exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _
  · obtain ⟨i,rfl⟩ := hk
    simp only [segment,mul_inv_cancel_right,pow_mul]
    exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _
  · have z : a^(m+k)*(a^m)⁻¹ = a^k := by rw [add_comm,pow_add,mul_inv_cancel_right]
    change a^h*x*(a^m*x)⁻¹ ∈ Subgroup.zpowers (a^(m+k)*x*(a^m*x)⁻¹)
    simp only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,z]
    obtain ⟨i,hi⟩ := eq.symm.dvd
    refine Subgroup.mem_zpowers_iff.mpr ⟨i,?_⟩
    rw [← zpow_natCast a k,← zpow_mul,← hi,zpow_sub,zpow_natCast,zpow_natCast]

theorem median [Finite G] (s : S) (x y w : G)
    (xy : point s x = point s y) (xw : point s x = point s w) :
    ∃ z, segment x y z ∧ segment x w z ∧ segment y w z := by
  have rep (t : G) (e : point s x = point s t) : ∃ n : ℕ, (s:G)^n * x = t := by
    obtain ⟨n,h⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr ((pt_eq _ _ _).mp e))
    exact ⟨n,by rw [h,inv_mul_cancel_right]⟩
  obtain ⟨m,rfl⟩ := rep y xy
  obtain ⟨n,rfl⟩ := rep w xw
  rcases le_total m n with le|le
  · simpa only [Nat.add_sub_of_le le] using median_norm (s:G) x m (n-m)
  obtain ⟨z,a,b,c⟩ := median_norm (s:G) x n (m-n)
  rw [Nat.add_sub_of_le le] at b c
  exact ⟨z,b,a,c.symm⟩


end
end Gillibert.General.Hull
end

section
/-! # Sufficient conditions for a clique to meet the required components -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {s t : S} {x y z : G}

def pair (s t : S) := Subgroup.zpowers (s:G) ⊔ Subgroup.zpowers (t:G)

theorem travel (ne : s ≠ t) (h : z*x⁻¹ ∈ pair s t) :
    EqvGen (share s t) (point s x) (point s z) := by
  let A : Subgroup G := {
    carrier := {g | ∀ w, EqvGen (share s t) (point s w) (point s (g*w))}
    one_mem' := by intro w;rw [one_mul];exact .refl _
    mul_mem' := by
      intro a b ha hb w
      rw [mul_assoc];exact .trans _ _ _ (hb w) (ha _)
    inv_mem' := by
      intro a ha w
      have e := ha (a⁻¹*w)
      rw [mul_inv_cancel_left] at e
      exact .symm _ _ e }
  have le : pair s t ≤ A := by
    refine sup_le ?_ ?_
    · intro a ha w
      have eq : point s w = point s (a*w) := (pt_eq _ _ _).mpr (by rwa [mul_inv_cancel_right])
      rw [← eq];exact .refl _
    intro a ha w
    have eq : point t w = point t (a*w) := (pt_eq _ _ _).mpr (by rwa [mul_inv_cancel_right])
    exact .rel _ _ ⟨rfl,rfl,point t w,rfl,adj_pt _ _ _ ne,by rw [eq];exact adj_pt _ _ _ ne⟩
  have e := le h x
  rwa [inv_mul_cancel_right] at e

theorem segment.mem (h : segment x y z) (adj : (gGraph G S).Adj (point s x) (point t y)) :
    z*x⁻¹ ∈ pair s t := by
  obtain ⟨_,w,hx,hy⟩ := (Two.adj_iff_points _ _).mp adj
  have sx : w*x⁻¹ ∈ Subgroup.zpowers (s:G) := (pt_eq s _ _).mp hx.symm
  have ty : y*w⁻¹ ∈ Subgroup.zpowers (t:G) := (pt_eq t _ _).mp hy
  have step : y*x⁻¹ ∈ pair s t := by
    have rt : Subgroup.zpowers (t:G) ≤ pair s t := le_sup_right
    have ls : Subgroup.zpowers (s:G) ≤ pair s t := le_sup_left
    have e := (pair s t).mul_mem (rt ty) (ls sx)
    rwa [← mul_assoc,inv_mul_cancel_right] at e
  exact Subgroup.zpowers_le.mpr step h

theorem segment.preserve (h : segment x y z) (eq : point s x = point s y) :
    point s x = point s z :=
  (pt_eq _ _ _).mpr (Subgroup.zpowers_le.mpr ((pt_eq _ _ _).mp eq) h)

variable {u : S → Vertex G S} (col : ∀ i, (u i).1 = i)
    (adj : ∀ i j, i ≠ j → (gGraph G S).Adj (u i) (u j))
include col adj

theorem witness (ne : s ≠ t) : ∃ w, point s w = u s ∧ point t w = u t := by
  obtain ⟨_,w,e,f⟩ := (Two.adj_iff_points _ _).mp (adj s t ne)
  rw [col] at e f
  exact ⟨w,e,f⟩

omit col in
theorem matching (ne : s ≠ t) (eq : point t z = u t) (color : (u s).1 = s) :
    EqvGen (share s t) (u s) (point s z) :=
  .rel _ _ ⟨color,rfl,point t z,rfl,by rw [eq];exact adj _ _ ne,adj_pt _ _ _ ne⟩


end
end Gillibert.General.Hull
end

section
/-! # Four-color cliques always have compatible components -/
namespace Gillibert.General.Hull
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem only_three [Finite G] (a b c d : S)
    (hard : ∀ i j : S, a ≠ i → a ≠ j → i ≠ j → pair i j ≠ ⊤ → i = b ∨ i = c ∨ i = d) :
    Compatible S := by
  intro u col adj
  have rep (i : S) : ∃ w, point a w = u a ∧ point i w = u i := by
    by_cases ne : a = i
    · subst i
      obtain ⟨w,hw⟩ := pt_covers (u a)
      rw [col] at hw
      exact ⟨w,hw,hw⟩
    exact witness col adj ne
  choose w A B using rep
  obtain ⟨z,bc,bd,cd⟩ := median a (w b) (w c) (w d)
    ((A b).trans (A c).symm) ((A b).trans (A d).symm)
  have az : point a z = u a := (bc.preserve ((A b).trans (A c).symm)).symm.trans (A b)
  refine ⟨z,?_⟩
  intro i
  by_cases ai : a = i
  · subst i
    rw [az];exact .refl _
  refine ⟨col i,?_⟩
  rw [col]
  intro j ij
  by_cases aj : a = j
  · subst j
    exact matching adj ij az (col i)
  rw [← B i]
  apply travel ij
  by_cases full : pair i j = ⊤
  · rw [full];trivial
  have s : segment (w i) (w j) z := by
    have si := hard i j ai aj ij full
    have sj := hard j i aj ai ij.symm (by simpa only [pair,sup_comm] using full)
    rcases si with rfl|rfl|rfl <;> rcases sj with rfl|rfl|rfl <;>
      first | contradiction | exact bc | exact bd | exact cd | exact bc.symm |
        exact bd.symm | exact cd.symm
  exact s.mem (by rw [B,B];exact adj _ _ ij)

theorem four [Finite G] (card : Nat.card S = 4) : Compatible S := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let a := Classical.arbitrary S
  let I := Set.univ \ {a}
  have three : Nat.card I = 3 := by
    rw [Nat.card_coe_set_eq,show I = Set.univ \ {a} from rfl,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,card]
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,c,bc⟩ := exists_pair_ne I
  obtain ⟨d,_,_,all⟩ := Tri.third three b c bc
  refine only_three a b.val c.val d.val ?_
  intro i _ hi _ _ _
  rcases all ⟨i,Set.mem_univ _,hi.symm⟩ with e|e|e
  · exact Or.inl (congrArg Subtype.val e)
  · exact Or.inr (Or.inl (congrArg Subtype.val e))
  exact Or.inr (Or.inr (congrArg Subtype.val e))


end
end Gillibert.General.Hull
end

section
/-! # Palette-transitive nilpotent systems with compatible cliques -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionHullResult {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] [Finite G] [Group.IsNilpotent G] {S : Set G}
    {σ : Equiv.Perm S} (hc : (gGraph G S).Connected)
    (tr : Tri.palette S)
include hc tr

section
variable [Nontrivial S] (good : Hull.Compatible S) (cycle : σ.IsCycleOn Set.univ)
include good cycle

theorem Hull.factor (vt : IsVertexTransitive (gGraph G S)) {p n : ℕ} (Q : Subgroup G)
    (cop : (Nat.card Q).Coprime Q.index) (hp : p.Prime) (size : Q.index = p^n)
    (l : Vertex G S → X) (onto : Function.Surjective l)
    (fibers : ∀ x y, l x = l y ↔ x ∈ orbit Q y) (bound : Nat.card S ≤ p) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Fact p.Prime := ⟨hp⟩
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := Tri.complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
  have : Finite Y := Finite.of_surjective r rp.onto
  have sys := Rotation.system hc cycle
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp co lp rp hd he
  have unif := Rotation.uniform pair sys left right hd he onto co (Tri.uniform hc vt cycle)
  have gp : IsPGroup p P := IsPGroup.of_card (card.trans size)
  have cp : (Nat.card P).Coprime P.index := by rw [cmp.symm.index_eq_card];exact co
  have turn := Hull.transitive (Hull.systems hc cmp co lp rp) lp rp hd gp cp good tr left unif
  refine Residue.power_fiber left (imageRel l (gGraph G S).Adj) ?_ turn hp (card.trans size) bound
  intro x y
  constructor
  · rintro ⟨a,b,rfl,rfl,ab,e⟩
    exact ⟨⟨a,b,rfl,rfl,ab⟩,by rw [hd,hd,e]⟩
  rintro ⟨⟨a,b,rfl,rfl,ab⟩,e⟩
  exact ⟨a,b,rfl,rfl,ab,by rwa [hd,hd] at e⟩

theorem nil_compatible_ordered (low : ∀ p : ℕ, p.Prime → p < Nat.card S →
      ∃ b : S, ∀ s : S, s ≠ b → Rotation.interchange p s (σ s)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have vt : IsVertexTransitive (gGraph G S) := fun x y => (tr x y).imp fun _ h => h.1
  have all : Rotation.towers G (ManyPower.arcs σ) := by
    intro Q co p n hp size X l onto fibers
    rcases lt_or_ge p (Nat.card S) with lt|le
    · exact Tri.small_factor hc vt cycle Q co hp size l onto fibers lt
        (Rotation.small_of_pairs hc cycle low)
    exact Hull.factor hc tr good cycle vt Q co hp size l onto fibers le
  have tour := Rotation.merge (Rotation.system hc cycle) cycle (Tri.uniform hc vt cycle) all
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path
    (point (Classical.arbitrary S) 1)

omit cycle in
theorem nil_compatible (a : S) (least : ∀ p : ℕ, p.Prime → p ∣ orderOf (a:G) → Nat.card S ≤ p) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have vt : IsVertexTransitive (gGraph G S) := fun x y => (tr x y).imp fun _ h => h.1
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact nil_compatible_ordered hc tr good cyc (fun p hp small =>
    ⟨a,fun s _ => Rotation.interchange_of_coprime hp s _ (fun h =>
      small.not_ge (least p hp (by rwa [equal_orders vt a s])))⟩)

end

theorem nil_four (four : Nat.card S = 4) (a : S)
    (least : ∀ p : ℕ, p.Prime → p ∣ orderOf (a:G) → 4 ≤ p) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact nil_compatible hc tr (Hull.four four) a (by rwa [four])


end
end Gillibert.General
end

section
/-! # The subgroups spanned by pairwise witnesses on a cyclic coset -/
namespace Gillibert.General.Hull.Five
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G I : Type} [Group G] {a : I → G} {x : I → I → G}

def spread (x : I → I → G) (i : I) := Subgroup.closure
  {u | ∃ j k, j ≠ i ∧ k ≠ i ∧ x i j * (x i k)⁻¹ = u}

theorem ratio {i j k : I} (ji : j ≠ i) (ki : k ≠ i) :
    x i j * (x i k)⁻¹ ∈ spread x i :=
  Subgroup.subset_closure ⟨j,k,ji,ki,rfl⟩

theorem spread_le {i : I} {K : Subgroup G}
    (h : ∀ j k, j ≠ i → k ≠ i → x i j * (x i k)⁻¹ ∈ K) : spread x i ≤ K := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j,k,hj,hk,rfl⟩
  exact h j k hj hk

def spanPair (a : I → G) (i j : I) := Subgroup.zpowers (a i) ⊔ Subgroup.zpowers (a j)

def solved (a : I → G) (x : I → I → G) : Prop :=
  ∃ z, ∀ i j, i ≠ j → z * (x i j)⁻¹ ∈ spanPair a i j

structure Data (a : I → G) (x : I → I → G) : Prop where
  sym : ∀ i j, x i j = x j i
  line : ∀ i j k, j ≠ i → k ≠ i → x i j * (x i k)⁻¹ ∈ Subgroup.zpowers (a i)

variable (d : Data a x)
include d

theorem Data.le (i : I) : spread x i ≤ Subgroup.zpowers (a i) :=
  spread_le (d.line i)

theorem Data.chord {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    x i j * (x i k)⁻¹ ∈ spread x j ⊔ spread x k := by
  have l : spread x j ≤ spread x j ⊔ spread x k := le_sup_left
  have r : spread x k ≤ spread x j ⊔ spread x k := le_sup_right
  have u := l (ratio ij jk.symm)
  have v := r (ratio jk ik)
  have e := (spread x j ⊔ spread x k).mul_mem u v
  rwa [d.sym j i,d.sym k i,d.sym k j,← mul_assoc,inv_mul_cancel_right] at e

theorem Data.join {i j k : I} (ij : i ≠ j) (jk : j ≠ k)
    {z : G} (h : z * (x i j)⁻¹ ∈ spread x j ⊔ spread x k) :
    z * (x j k)⁻¹ ∈ spanPair a j k := by
  have l : spread x j ≤ spread x j ⊔ spread x k := le_sup_left
  have e := (spread x j ⊔ spread x k).mul_mem h (l (ratio ij jk.symm))
  rw [d.sym j i,← mul_assoc,inv_mul_cancel_right] at e
  exact (show spread x j ⊔ spread x k ≤ spanPair a j k from
    sup_le_sup (d.le j) (d.le k)) e

theorem Data.segment {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {z : G} (h : Hull.segment (x i j) (x i k) z) :
    z * (x j k)⁻¹ ∈ spanPair a j k := by
  apply d.join ij jk
  have e := d.chord ik ij jk.symm
  rw [sup_comm] at e
  exact Subgroup.zpowers_le.mpr e h


end
end Gillibert.General.Hull.Five
end

section
/-! # Compatibility descends and ascends through coprime direct factors -/
namespace Gillibert.General.Hull.Five
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G F I : Type} [Group G] [Group F] {a : I → G} {x : I → I → G}
    {P Q : Subgroup G} [P.Normal] [Q.Normal]

theorem Data.map (q : Data a x) (f : G →* F) :
    Data (fun i => f (a i)) (fun i j => f (x i j)) := by
  refine ⟨fun i j => congrArg f (q.sym i j),?_⟩
  intro i j k ji ki
  rw [← map_inv,← map_mul,← f.map_zpowers]
  exact Subgroup.mem_map_of_mem _ (q.line i j k ji ki)

theorem aligned (cmp : P.IsComplement' Q) (v : G ⧸ P) (w : G ⧸ Q) :
    ∃ z : G, (z : G ⧸ P) = v ∧ (z : G ⧸ Q) = w := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨p,q,h⟩ := split_action cmp (u*y⁻¹)
  refine ⟨p.val⁻¹ * u,?_,?_⟩
  · rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,
      (QuotientGroup.eq_one_iff _).mpr p.property,inv_one,one_mul]
  have e : p.val⁻¹ * u = q.val * y := by
    have := congrArg (fun z => p.val⁻¹ * z * y) h
    simpa [mul_assoc] using this
  rw [e,QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff _).mpr q.property,one_mul]

theorem part {z : G} {H : Subgroup G}
    (m : (z : G ⧸ P) ∈ H.map (QuotientGroup.mk' P)) :
    ∃ p : P, p • ((1:G) : G ⧸ H) = (z : G ⧸ H) := by
  obtain ⟨u,hu,eq⟩ := Subgroup.mem_map.mp m
  have pm : z*u⁻¹ ∈ P := by
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp eq.symm
  refine ⟨⟨_,pm⟩,?_⟩
  change ((z*u⁻¹*1 : G) : G ⧸ H) = (z : G ⧸ H)
  rw [mul_one,QuotientGroup.mk_mul_of_mem z (H.inv_mem hu)]

theorem member (cmp : P.IsComplement' Q) (cop : (Nat.card P).Coprime (Nat.card Q))
    {z : G} {H : Subgroup G} (m : (z : G ⧸ P) ∈ H.map (QuotientGroup.mk' P))
    (n : (z : G ⧸ Q) ∈ H.map (QuotientGroup.mk' Q)) : z ∈ H := by
  obtain ⟨p,hp⟩ := part m
  obtain ⟨q,hq⟩ := part n
  have e := independent cmp cop ((1:G) : G ⧸ H) p q (hp.trans hq.symm)
  simpa using QuotientGroup.eq.mp (e.symm.trans hp)

theorem solved.lift (cmp : P.IsComplement' Q) (cop : (Nat.card P).Coprime (Nat.card Q))
    (u : solved (fun i => (a i : G ⧸ P)) (fun i j => (x i j : G ⧸ P)))
    (v : solved (fun i => (a i : G ⧸ Q)) (fun i j => (x i j : G ⧸ Q))) : solved a x := by
  obtain ⟨y,hy⟩ := u
  obtain ⟨w,hw⟩ := v
  obtain ⟨z,rfl,rfl⟩ := aligned cmp y w
  refine ⟨z,?_⟩
  intro i j ij
  apply member cmp cop
  · rw [spanPair,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,
      QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    exact hy _ _ ij
  rw [spanPair,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,
    QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  exact hw _ _ ij


end
end Gillibert.General.Hull.Five
end

section
/-! # A matching obstruction for five subgroups

If every subgroup had exactly one partner to avoid with each second
subgroup, choose a maximal pairwise join. The partners of an endpoint
force that same join along all its incident pairs except one. At that
missing vertex, all four remaining vertices must support a partner,
which is impossible.
-/
namespace Gillibert.General.Hull.Five
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {I : Type} [Finite I] (card : Nat.card I = 5)
include card

theorem others (a b : I) (ab : a ≠ b) :
    ∃ c d e : I, a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ a ≠ e ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ ∀ x : I, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  let J := (Set.univ \ {a}) \ {b}
  have three : Nat.card J = 3 := by
    have mem : b ∈ Set.univ \ {a} := ⟨Set.mem_univ _,ab.symm⟩
    rw [Nat.card_coe_set_eq,show J = _ from rfl,Set.ncard_sdiff_singleton_of_mem mem,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,card]
  have : Nontrivial J := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,d,cd⟩ := exists_pair_ne J
  obtain ⟨e,ce,de,all⟩ := Tri.third three c d cd
  have a_ne (x : J) : a ≠ x.val := fun h => x.property.1.2 h.symm
  have b_ne (x : J) : b ≠ x.val := fun h => x.property.2 h.symm
  refine ⟨c.val,d.val,e.val,a_ne c,b_ne c,a_ne d,b_ne d,a_ne e,b_ne e,
    Subtype.val_injective.ne cd,Subtype.val_injective.ne ce,Subtype.val_injective.ne de,?_⟩
  intro x
  by_cases xa : x = a
  · exact Or.inl xa
  by_cases xb : x = b
  · exact Or.inr (Or.inl xb)
  right;right
  rcases all ⟨x,⟨Set.mem_univ _,xa⟩,xb⟩ with h|h|h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (Or.inl (congrArg Subtype.val h))
  exact Or.inr (Or.inr (congrArg Subtype.val h))

theorem outside (a b c d : I) : ∃ e : I, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  let _ := Fintype.ofFinite I
  have le : ({a,b,c,d} : Finset I).card ≤ 4 := by
    have := Finset.card_insert_le a ({b,c,d} : Finset I)
    have := Finset.card_insert_le b ({c,d} : Finset I)
    have := Finset.card_insert_le c ({d} : Finset I)
    have := Finset.card_singleton d
    omega
  by_contra! h
  have bad : Finset.univ ⊆ ({a,b,c,d} : Finset I) := by
    intro x _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra! n
    exact n.2.2.2 (h x n.1 n.2.1 n.2.2.1)
  have := Finset.card_le_card bad
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,card] at this
  omega

variable {G : Type} [Group G]

theorem obstruction (D : I → Subgroup G)
    (partner : ∀ a b, a ≠ b → ∃! c, c ≠ a ∧ c ≠ b ∧ ¬ D a ≤ D b ⊔ D c) :
    False := by
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u,v,ne⟩ := exists_pair_ne I
  obtain ⟨⟨a,b⟩,ab,max⟩ := Set.Finite.exists_maximalFor
    (fun p : I × I => D p.1 ⊔ D p.2) {p | p.1 ≠ p.2} (Set.toFinite _) ⟨(u,v),ne⟩
  change a ≠ b at ab
  obtain ⟨c,⟨ca,cb,_⟩,only⟩ := partner a b ab
  have join (t : I) (tb : t ≠ b) (tc : t ≠ c) : D b ⊔ D t = D a ⊔ D b := by
    have le : D a ⊔ D b ≤ D b ⊔ D t := by
      refine sup_le ?_ le_sup_left
      by_cases ta : t = a
      · rw [ta];exact le_sup_right
      exact not_not.mp fun n => tc (only t ⟨ta,tb,n⟩)
    have high := @max (b,t) tb.symm le
    exact le_antisymm high le
  obtain ⟨y,⟨yc,yb,bad⟩,unique⟩ := partner c b cb
  obtain ⟨z,zb,zc,zy,_⟩ := outside card b c y y
  have good : D c ≤ D b ⊔ D z := not_not.mp fun n => zy (unique z ⟨zc,zb,n⟩)
  rw [join z zb zc] at good
  rw [join y yb yc] at bad
  exact bad good


end
end Gillibert.General.Hull.Five
end

section
/-! # Every pair of indices would need a third obstruction

The three witnesses away from a chosen pair admit a median in the first
cyclic coset. Every failure of that median must use the second index.
-/
namespace Gillibert.General.Hull.Five
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G I : Type} [Group G] {a : I → G} {x : I → I → G} (d : Data a x)
include d

theorem Data.solve_at (i : I) (z : G)
    (line : ∀ j, i ≠ j → z * (x i j)⁻¹ ∈ spread x i)
    (rest : ∀ j k, i ≠ j → i ≠ k → j ≠ k → z * (x j k)⁻¹ ∈ spanPair a j k) :
    solved a x := by
  refine ⟨z,?_⟩
  intro j k jk
  by_cases ij : i = j
  · subst j
    exact (show spread x i ≤ spanPair a i k from (d.le i).trans le_sup_left) (line k jk)
  by_cases ik : i = k
  · subst k
    rw [d.sym j i]
    exact (show spread x i ≤ spanPair a j i from (d.le i).trans le_sup_right) (line j ij)
  exact rest j k ij ik jk

variable [Finite G] [Finite I] (card : Nat.card I = 5)
include card

theorem Data.partner (fail : ¬ solved a x) (i b : I) (ib : i ≠ b) :
    ∃ c, c ≠ i ∧ c ≠ b ∧ ¬ spread x i ≤ spread x b ⊔ spread x c := by
  obtain ⟨c,e,f,ic,bc,ie,be,iff',bf,ce,cf,ef,all⟩ := others card i b ib
  let s : (Set.univ : Set G) := ⟨a i,Set.mem_univ _⟩
  have eq (j : I) (ij : i ≠ j) : point s (x i c) = point s (x i j) :=
    (pt_eq _ _ _).mpr (d.line _ _ _ ij.symm ic.symm)
  obtain ⟨z,u,v,w⟩ := median s _ _ _ (eq e ie) (eq f iff')
  have line (j : I) (ij : i ≠ j) : z * (x i j)⁻¹ ∈ spread x i := by
    have m : z * (x i c)⁻¹ ∈ spread x i := Subgroup.zpowers_le.mpr (ratio ie.symm ic.symm) u
    have h := (spread x i).mul_mem m (ratio ic.symm ij.symm)
    rwa [← mul_assoc,inv_mul_cancel_right] at h
  by_contra! no
  apply fail
  refine d.solve_at i z line ?_
  intro j k ij ik jk
  by_cases jb : j = b
  · subst j
    exact d.join ib jk (no k ik.symm jk.symm (line _ ib))
  by_cases kb : k = b
  · subst k
    apply d.join ij jk
    rw [sup_comm]
    exact no j ij.symm jb (line _ ij)
  apply d.segment ij ik jk
  have sj := ((all j).resolve_left ij.symm).resolve_left jb
  have sk := ((all k).resolve_left ik.symm).resolve_left kb
  rcases sj with rfl|rfl|rfl <;> rcases sk with rfl|rfl|rfl <;>
    first | contradiction | exact u | exact v | exact w | exact u.symm | exact v.symm | exact w.symm


end
end Gillibert.General.Hull.Five
end

section
/-! # Subgroups of a cyclic prime-power group form a chain -/
namespace Gillibert.General.Hull.Five
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {A H K : Subgroup G} [IsCyclic A]
    {p n : ℕ}

theorem cyclic_le (ha : H ≤ A) (ka : K ≤ A) (size : Nat.card H ∣ Nat.card K) : H ≤ K := by
  let _ := Fintype.ofFinite A
  let R := Finset.univ.filter (fun x : A => x ^ Nat.card K = 1)
  have incl (Q : Subgroup G) (h : Q ≤ A) (e : Nat.card Q ∣ Nat.card K)
      (x : Q) : (⟨x.val,h x.property⟩ : A) ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext ?_⟩
    exact orderOf_dvd_iff_pow_eq_one.mp ((Q.orderOf_dvd_natCard x.property).trans e)
  let f (z : K) : ↥R := ⟨_,incl K ka (dvd_refl _) z⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥R => z.val.val) h)
  have le : Nat.card ↥R ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective f inj) le⟩).2
  intro x hx
  obtain ⟨y,hy⟩ := surj ⟨_,incl H ha size ⟨x,hx⟩⟩
  have eq : y.val = x := congrArg (fun z : ↥R => z.val.val) hy
  exact eq ▸ y.property

theorem comparable (hp : p.Prime) (pow : Nat.card G = p^n)
    (ha : H ≤ A) (ka : K ≤ A) : H ≤ K ∨ K ≤ H := by
  have prime (U : Subgroup G) : ∃ t, Nat.card U = p^t := by
    obtain ⟨t,_,e⟩ := (Nat.dvd_prime_pow hp).mp (pow ▸ U.card_subgroup_dvd_card)
    exact ⟨t,e⟩
  obtain ⟨m,hm⟩ := prime H
  obtain ⟨r,hr⟩ := prime K
  rcases le_total m r with h|h
  · exact Or.inl (cyclic_le ha ka (by rw [hm,hr];exact Nat.pow_dvd_pow p h))
  exact Or.inr (cyclic_le ka ha (by rw [hm,hr];exact Nat.pow_dvd_pow p h))

theorem largest (hp : p.Prime) (pow : Nat.card G = p^n)
    (ha : H ≤ A) (kh : K < H) :
    ∃ B : Subgroup G, B < H ∧ ∀ L : Subgroup G, L < H → L ≤ B := by
  obtain ⟨B,hB,max⟩ := Set.Finite.exists_maximalFor id {L | L < H} (Set.toFinite _) ⟨K,kh⟩
  refine ⟨B,hB,?_⟩
  intro L hL
  exact (comparable hp pow ((show B < H from hB).le.trans ha) (hL.le.trans ha)).elim
    (fun le => max hL le) id


end
end Gillibert.General.Hull.Five
end

section
/-! # Compatibility of five cyclic cosets in a finite p-group -/
namespace Gillibert.General.Hull.Five
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G I : Type} [Group G] {a : I → G} {x : I → I → G} {p n : ℕ}

theorem smaller {H K : Subgroup G} (bad : ¬ H ≤ K) : H ⊓ K < H :=
  lt_of_le_not_ge inf_le_left (fun le => bad (le.trans inf_le_right))

variable [Finite I] (card : Nat.card I = 5)
include card

theorem last {i b c d e f : I} (ib : i ≠ b) (ci : c ≠ i) (cb : c ≠ b)
    (di : d ≠ i) (db : d ≠ b) (dc : d ≠ c) (ei : e ≠ i) (eb : e ≠ b) (ec : e ≠ c)
    (ed : e ≠ d) (fi : f ≠ i) (fe : f ≠ e) : f = b ∨ f = c ∨ f = d := by
  let _ := Fintype.ofFinite I
  have five : ({e,d,c,b,i} : Finset I).card = 5 := by
    simp [ei,eb,ec,ed,di,db,dc,ci,cb,ib.symm]
  have all := Finset.eq_of_subset_of_card_le (Finset.subset_univ ({e,d,c,b,i} : Finset I))
    (by rw [Finset.card_univ,← Nat.card_eq_fintype_card,five,card])
  have h := Finset.mem_univ f
  rw [← all] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  tauto

variable (q : Data a x) [Finite G] (hp : p.Prime) (pow : Nat.card G = p^n)
include q hp pow

theorem Data.unique (fail : ¬ solved a x)
    {i b c d : I} (ib : i ≠ b) (ci : c ≠ i) (cb : c ≠ b)
    (di : d ≠ i) (db : d ≠ b)
    (bc : ¬ spread x i ≤ spread x b ⊔ spread x c)
    (bd : ¬ spread x i ≤ spread x b ⊔ spread x d) :
    d = c := by
  by_contra dc
  obtain ⟨B,hB,max⟩ := largest hp pow (q.le i) (smaller bc)
  have near (j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (bad : ¬ spread x i ≤ spread x j ⊔ spread x k) :
      x i j * (x i k)⁻¹ ∈ B :=
    max _ (smaller bad) ⟨ratio ij.symm ik.symm,q.chord ij ik jk⟩
  have base (j : I) (h : j = b ∨ j = c ∨ j = d) : x i j * (x i b)⁻¹ ∈ B := by
    rcases h with rfl|rfl|rfl
    · simp
    · simpa using B.inv_mem (near b j ib ci.symm cb.symm bc)
    simpa using B.inv_mem (near b j ib di.symm db.symm bd)
  have all (e : I) (ei : e ≠ i) : x i e * (x i b)⁻¹ ∈ B := by
    by_cases h : e = b ∨ e = c ∨ e = d
    · exact base e h
    obtain ⟨f,fi,fe,bad⟩ := q.partner card fail i e ei.symm
    push Not at h
    have e := B.mul_mem (near e f ei.symm fi.symm fe.symm bad)
      (base f (last card ib ci cb di db dc ei h.1 h.2.1 h.2.2 fi fe))
    rwa [← mul_assoc,inv_mul_cancel_right] at e
  apply hB.not_ge
  refine spread_le ?_
  intro j k ji ki
  have h := B.mul_mem (all j ji) (B.inv_mem (all k ki))
  rwa [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at h

theorem Data.power : solved a x := by
  by_contra fail
  apply obstruction card (spread x)
  intro i b ib
  obtain ⟨c,ci,cb,bc⟩ := q.partner card fail i b ib
  refine ⟨c,⟨ci,cb,bc⟩,?_⟩
  rintro d ⟨di,db,bd⟩
  exact q.unique card hp pow fail ib ci cb di db bc bd


end
end Gillibert.General.Hull.Five
end

section
/-! # Five palette-transitive tags of a finite nilpotent group -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

namespace Hull

theorem Five.Data.nilpotent {I G : Type} [Finite I] [Group G] [Finite G] [Group.IsNilpotent G]
    {a : I → G} {x : I → I → G} (d : Data a x) (card : Nat.card I = 5) : solved a x := by
  rcases split_nilpotent G with ⟨p,n,hp,size⟩|⟨P,Q,pn,qn,cmp,cop,lt,lt'⟩
  · exact d.power card hp size
  exact solved.lift cmp cop ((d.map (QuotientGroup.mk' P)).nilpotent card)
    ((d.map (QuotientGroup.mk' Q)).nilpotent card)
termination_by Nat.card G
decreasing_by
  · rw [← Subgroup.index_eq_card,cmp.symm.index_eq_card];exact lt'
  · rw [← Subgroup.index_eq_card,cmp.index_eq_card];exact lt

variable {G : Type} [Group G] [Finite G] {S : Set G}

theorem symmetric (u : S → Vertex G S) (col : ∀ i, (u i).1 = i)
    (adj : ∀ i j, i ≠ j → (gGraph G S).Adj (u i) (u j)) :
    ∃ x : S → S → G, (∀ i j, point i (x i j) = u i) ∧ Five.Data (fun i : S => (i:G)) x := by
  have rep (i j : S) : ∃ w, point i w = u i ∧ point j w = u j := by
    by_cases ne : i = j
    · subst j
      obtain ⟨w,hw⟩ := pt_covers (u i)
      rw [col] at hw
      exact ⟨w,hw,hw⟩
    exact witness col adj ne
  choose v h k using rep
  let _ := Fintype.ofFinite S
  let _ := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  let x (i j : S) := if i ≤ j then v i j else v j i
  have e (i j : S) : point i (x i j) = u i := by
    unfold x
    split
    · exact h _ _
    exact k _ _
  refine ⟨x,e,?_,?_⟩
  · intro i j
    rcases lt_trichotomy i j with ij|rfl|ji
    · simp [x,ij.le,ij.not_ge]
    · rfl
    simp [x,ji.le,ji.not_ge]
  intro i j k _ _
  exact (pt_eq _ _ _).mp ((e i k).trans (e i j).symm)

theorem five [Group.IsNilpotent G] (card : Nat.card S = 5) : Compatible S := by
  intro u col adj
  obtain ⟨x,rep,d⟩ := symmetric u col adj
  obtain ⟨z,hz⟩ := d.nilpotent card
  refine ⟨z,fun i => ⟨col i,?_⟩⟩
  rw [col]
  intro j ij
  rw [← rep i j]
  exact travel ij (hz i j ij)

end Hull

theorem nil_five {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] {S : Set G}
    (hc : (gGraph G S).Connected) (tr : Tri.palette S)
    (five : Nat.card S = 5) (a : S) (least : ∀ p : ℕ, p.Prime → p ∣ orderOf (a:G) → 5 ≤ p) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact nil_compatible hc tr (Hull.five five) a (by rwa [five])


end
end Gillibert.General
end

section
/-! # A tag whose incoming links are complete in every cyclic orientation

The condition propagates to all tags by means of the palette action
and the coprime factorization of overlap sizes.
-/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G X Y : Type} [Group G] {S : Set G} {P Q : Subgroup G}
    {σ τ : Equiv.Perm S} {l : Vertex G S → X} {r : Vertex G S → Y}
    [MulAction G X] [MulAction G Y]

def Locked (l : Vertex G S → X) (j : S) : Prop :=
  ∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ →
    ∀ a b c, c.1 = j →
      imageRel l (ManyPower.arcs σ) (l a) (l c) →
      imageRel l (ManyPower.arcs σ) (l b) (l c) →
      nb (imageRel l (ManyPower.arcs σ)) (l a) = nb (imageRel l (ManyPower.arcs σ)) (l b)

theorem closed [Finite G] [Finite X] (sys : Hull.Systems P Q l r) (tr : Tri.palette S)
    {j : S} (all : Locked l j) (cycle : σ.IsCycleOn Set.univ) :
    Rotation.Closed (imageRel l (ManyPower.arcs σ)) := by
  obtain ⟨d,e,ld,_,h⟩ := sys σ cycle
  let U := imageRel l (ManyPower.arcs σ)
  intro x y xy
  refine ⟨xy,?_⟩
  intro z w xw zy
  obtain ⟨a,rfl⟩ := h.onto x
  have pos : 0 < overlap U (l a) z :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,xy,zy⟩
  obtain ⟨b,hb,kb⟩ := h.mix z (r a)
    ((h.left.overlap_color pos).symm.trans (h.compatible a))
  obtain ⟨v,av⟩ := h.right.base.out (r a)
  obtain ⟨c,hc,kc⟩ := h.mix y v (by rw [h.left.next xy,h.right.next av,h.compatible])
  have ac := (h.arcs a c).mpr (by rw [hc,kc];exact ⟨xy,av⟩)
  have bc := (h.arcs b c).mpr (by rw [hb,kb,hc,kc];exact ⟨zy,av⟩)
  obtain ⟨f,t,inj,tj,tag⟩ := Tri.color_move tr c.1 j
  let τ : Equiv.Perm S := Equiv.ofBijective t ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let g := Hull.turn (τ:=τ) σ f tag
  have cy := Hull.conjugate cycle τ
  obtain ⟨_,_,_,_,k⟩ := sys _ cy
  have ce : (g c).1 = j := (tag _).trans tj
  have eq := all _ cy (g a) (g b) (g c) ce
    ((k.arcs _ _).mp (g.map_rel_iff.mpr ac)).1
    ((k.arcs _ _).mp (g.map_rel_iff.mpr bc)).1
  have div : deg U (l a) ∣ overlap (ManyPower.arcs σ) a b := by
    change deg (imageRel l (ManyPower.arcs σ)) _ ∣ _
    rw [← h.map_degree k g,← Rotation.Product.map_overlap g,k.overlap_mul]
    apply dvd_mul_of_dvd_left
    unfold overlap
    rw [← eq,Set.inter_self]
    exact dvd_refl _
  rw [h.overlap_mul,hb,kb,overlap_self] at div
  have cop := h.cop.of_dvd (h.left.deg_dvd (l a)) (h.right.deg_dvd (r a))
  have same := h.left.overlap_eq (le_antisymm (overlap_le _ _ _)
    (Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_right div)))
  exact (Set.ext_iff.mp same w).mp xw


end
end Gillibert.General.Square
end

section
/-! # A deep generator and a second independent cyclic subgroup

Inside a nilpotent group a proper subgroup is contained in a normal
maximal subgroup whose quotient is cyclic.
-/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {P I : Type} [Group P]

theorem derived_small [Finite P] [Group.IsNilpotent P] {A : Subgroup P} (small : A ≠ ⊤) :
    ∃ M : Subgroup P, M ≠ ⊤ ∧ A ≤ M ∧ commutator P ≤ M := by
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left small
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  have miss : ∃ t, t ∉ M := by
    by_contra! h
    exact co.1 (top_unique fun g _ => h g)
  obtain ⟨t,tm⟩ := miss
  let f := QuotientGroup.mk' M
  let H := Subgroup.zpowers (f t)
  have incl : M ≤ H.comap f := by
    intro g hg
    change (g : P ⧸ M) ∈ H
    rw [(QuotientGroup.eq_one_iff _).mpr hg]
    exact H.one_mem
  have top := co.2 _ (lt_iff_le_not_ge.mpr ⟨incl,fun h => tm (h (Subgroup.mem_zpowers (f t)))⟩)
  have : IsCyclic (P ⧸ M) := by
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    refine ⟨f t,top_unique ?_⟩
    intro y _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M y
    exact (show x ∈ H.comap f by rw [top];trivial)
  let _ := IsCyclic.commGroup (α:=P ⧸ M)
  have h := Abelianization.commutator_subset_ker f
  rw [show f = _ from rfl,QuotientGroup.ker_mk'] at h
  exact ⟨M,co.1,le,h⟩

theorem proper_of_deep {g : P} (ne : g ≠ 1) (deep : g ∈ commutator P) (t : P) :
    Subgroup.zpowers t ≠ ⊤ := by
  intro eq
  have : IsCyclic P := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨t,eq⟩
  let _ := IsCyclic.commGroup (α:=P)
  exact ne (Abelianization.commutator_subset_ker (MonoidHom.id P) deep)

variable {a : I → P} {i : I} (gen : ⊤ ≤ Subgroup.closure (Set.range a))
include gen

theorem outside {M : Subgroup P} (small : M ≠ ⊤) : ∃ t, a t ∉ M := by
  by_contra! h
  refine small (top_unique (gen.trans ((Subgroup.closure_le _).mpr ?_)))
  rintro _ ⟨j,rfl⟩
  exact h j

theorem two_lines [Finite P] [Group.IsNilpotent P] (ne : a i ≠ 1)
    (deep : a i ∈ commutator P) :
    ∃ (M : Subgroup P) (b : I), M ≠ ⊤ ∧ a i ∈ M ∧ a b ∈ M ∧ a b ∉ Subgroup.zpowers (a i) := by
  obtain ⟨b,hb⟩ := outside gen (proper_of_deep ne deep (a i))
  obtain ⟨M,small,le,h⟩ := derived_small (proper_of_deep ne deep (a b))
  exact ⟨M,b,small,h deep,le (Subgroup.mem_zpowers _),hb⟩


end
end Gillibert.General.Square
end

section
/-! # A clique with a deep generator is a point clique

Take two distinct cyclic subgroups in a proper subgroup M. Every cyclic
coset from outside M intersects their common M-coset just once. The two
chosen cyclic cosets determine the same point for all outside cosets.
-/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {P I : Type} [Group P] [Finite P] {x : I → I → P} {a : I → P} {i j b t : I}
    {M : Subgroup P}

def Simple (a : I → P) := ∀ i, a i ≠ 1 → (orderOf (a i)).Prime

theorem Simple.rigid (simple : Simple a) (out : a t ∉ M) {u : P}
    (mem : u ∈ Subgroup.zpowers (a t)) (inside : u ∈ M) : u = 1 := by
  by_contra ne
  have n : a t ≠ 1 := fun e => out (by rw [e];exact M.one_mem)
  apply out
  rw [← Subgroup.zpowers_le,← Tri.generate_prime (simple t n) mem ne]
  exact Subgroup.zpowers_le.mpr inside

variable (simple : Simple a) (q : Hull.Five.Data a x)
include simple q

theorem same (it : a i ∈ M) (jt : a j ∈ M) (out : a t ∉ M) :
    x t i = x t j := by
  by_cases ij : i = j
  · rw [ij]
  have ti : t ≠ i := fun e => out (e.symm ▸ it)
  have tj : t ≠ j := fun e => out (e.symm ▸ jt)
  have le : Hull.Five.spread x i ⊔ Hull.Five.spread x j ≤ M :=
    sup_le ((q.le i).trans (Subgroup.zpowers_le.mpr it))
      ((q.le j).trans (Subgroup.zpowers_le.mpr jt))
  exact mul_inv_eq_one.mp (simple.rigid out (q.line _ _ _ ti.symm tj.symm)
    (le (q.chord ti tj ij)))

theorem across (it : a i ∈ M) (bt : a b ∈ M) (diff : a b ∉ Subgroup.zpowers (a i))
    {u : I} (outside : a t ∉ M) (other : a u ∉ M) : x t i = x u i := by
  have inc (j : I) (m : a j ∈ M) : x t j * (x u j)⁻¹ ∈ Subgroup.zpowers (a j) := by
    rw [q.sym t j,q.sym u j]
    exact q.line _ _ _ (fun h => outside (h.symm ▸ m)) (fun h => other (h.symm ▸ m))
  apply mul_inv_eq_one.mp
  apply simple.rigid diff _ (inc i it)
  rw [same simple q it bt outside,same simple q it bt other]
  exact inc b bt

theorem concur [Group.IsNilpotent P] (gen : ⊤ ≤ Subgroup.closure (Set.range a))
    (ne : a i ≠ 1) (deep : a i ∈ commutator P) :
    ∃ z, ∀ j k, k ≠ j → z * (x j k)⁻¹ ∈ Subgroup.zpowers (a j) := by
  obtain ⟨M,b,small,mi,mb,diff⟩ := two_lines gen ne deep
  obtain ⟨t,out⟩ := outside gen small
  refine ⟨x t i,?_⟩
  intro j k kj
  by_cases inside : a j ∈ M
  · rw [same simple q mi inside out,q.sym t j]
    exact q.line _ _ _ (fun e => out (e.symm ▸ inside)) kj
  rw [across simple q mi mb diff out inside]
  exact q.line _ _ _ (fun e => inside (e ▸ mi)) kj


end
end Gillibert.General.Square
end

section
/-! # Projecting a transversal clique in the presence of a deep generator -/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSquareSeed {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] {S : Set G} {P Q : Subgroup G} [Q.Normal]
    [MulAction G X] {l : Vertex G S → X} {τ : Equiv.Perm S}
    (cmp : P.IsComplement' Q) (cop : (Nat.card P).Coprime (Nat.card Q))
    (lp : Projection Q l)
include cmp lp

def project (cmp : P.IsComplement' Q) (s : S) := Tri.shadow cmp (s:G)

theorem at_point (s : S) (x : G) :
    l (point s x) = (Tri.shadow cmp x)⁻¹ • l (point s 1) := by
  rw [← map_inv,Tri.shadow_action cmp lp,point_right,inv_inv,one_mul]

variable [P.Normal]
include cop

theorem projected_fix (s : S) (x z : P) :
    x⁻¹ • l (point s 1) = z⁻¹ • l (point s 1) ↔
      z*x⁻¹ ∈ Subgroup.zpowers (project cmp s) := by
  rw [project,← Tri.shadow_fix cmp lp cop,mem_stabilizer_iff,mul_smul]
  exact ⟨fun h => by rw [h,smul_inv_smul],fun h => smul_left_cancel z (by rw [smul_inv_smul,h])⟩

variable [Finite G] [Nontrivial S] [Group.IsNilpotent P]
    (hc : (gGraph G S).Connected)
    (simple : Simple (project cmp (S:=S))) {i : S}
    (ne : project cmp i ≠ 1) (deep : project cmp i ∈ commutator P)
include hc simple ne deep

theorem seed (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1) (x : G) :
    ∃ z : P, ∀ s : S, l (f (point s x)) = z⁻¹ • l (point (τ s) 1) := by
  let u := fun t => f (point (τ.symm t) x)
  have col (t : S) : (u t).1 = t := (tag _).trans (τ.apply_symm_apply _)
  have adj (i j : S) (ne : i ≠ j) : (gGraph G S).Adj (u i) (u j) :=
    f.map_adj_iff.mpr (adj_pt _ _ _ (τ.symm.injective.ne ne))
  obtain ⟨v,hv,d⟩ := Hull.symmetric u col adj
  obtain ⟨z,hz⟩ := concur simple (d.map (Tri.shadow cmp)) (Tri.shadow_gen cmp hc) ne deep
  refine ⟨z,?_⟩
  intro s
  obtain ⟨t,nt⟩ := exists_ne (τ s)
  have e := (projected_fix cmp cop lp (τ s) _ _).mpr (hz _ t nt)
  rw [← at_point cmp lp,hv] at e
  simpa only [u,Equiv.symm_apply_apply] using e


end
end Gillibert.General.Square
end

section
/-! # A nontrivial change fixing a tag forces every incoming link to be complete -/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

section
variable {P X I : Type} [Group P] [Finite P] [MulAction P X]
    {U : X → X → Prop} {d : X → I} {θ : Equiv.Perm I}

theorem pivot (sys : Rotation.System P U d θ) {s t : X} (st : U s t)
    {w z a : P} (diff : w ≠ z) (fix : z⁻¹ • t = w⁻¹ • t)
    (stab : stabilizer P t = Subgroup.zpowers a) (prime : a ≠ 1 → (orderOf a).Prime)
    (eq : nb U (z⁻¹ • s) = nb U (w⁻¹ • s))
    {u v c : X} (col : d c = d t) (uc : U u c) (vc : U v c) : nb U u = nb U v := by
  have ne : w*z⁻¹ ≠ 1 := fun e => diff (mul_inv_eq_one.mp e)
  have gen : w*z⁻¹ ∈ Subgroup.zpowers a := by
    rw [← stab,mem_stabilizer_iff,mul_smul,fix,smul_inv_smul]
  have active : a ≠ 1 := by
    intro e
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp gen
    exact ne (by rw [← hi,e,one_zpow])
  have le : stabilizer P t ≤ stabilizer P (nb U s) := by
    rw [stab,← Tri.generate_prime (prime active) gen ne,Subgroup.zpowers_le,
      mem_stabilizer_iff,mul_smul,← sys.nb_smul,eq,sys.nb_smul,smul_inv_smul]
  obtain ⟨g,gt,gs⟩ := sys.reverse.action st uc col.symm
  obtain ⟨h,ht,hs⟩ := sys.reverse.action st vc col.symm
  have mem : h⁻¹*g ∈ stabilizer P t := by rw [mem_stabilizer_iff,mul_smul,gt,← ht,inv_smul_smul]
  have agree : (h⁻¹*g) • nb U s = nb U s := le mem
  rw [← gs,← hs,sys.nb_smul,sys.nb_smul]
  rw [mul_smul] at agree
  exact inv_smul_eq_iff.mp agree

end

local instance actionSquarePivot {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] [Finite G] {S : Set G} [Nontrivial S]
    {P Q : Subgroup G} [P.Normal] [Q.Normal] {τ : Equiv.Perm S}
    {l : Vertex G S → X} {r : Vertex G S → Y} [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y]
    (cmp : P.IsComplement' Q) (cop : (Nat.card P).Coprime (Nat.card Q))
    (lp : Projection Q l) (sys : Hull.Systems P Q l r)
    (simple : Simple (project cmp (S:=S)))
include cmp cop lp sys simple

theorem locked (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1)
    {j : S} {x y : G} (same : ∀ s, l (point s x) = l (point s y))
    (joint : point j x = point j y)
    {z w : P} (first : ∀ s, l (f (point s x)) = z⁻¹ • l (point (τ s) 1))
    (last : ∀ s, l (f (point s y)) = w⁻¹ • l (point (τ s) 1))
    (diff : w ≠ z) : Locked l (τ j) := by
  have : Finite (Vertex G S) := finite_vertex
  intro θ cy a b c cj ac bc
  let σ := τ⁻¹ * θ * τ
  have cycle : σ.IsCycleOn Set.univ := by simpa [σ] using Hull.conjugate cy τ⁻¹
  have e : τ * σ * τ⁻¹ = θ := by unfold σ;group
  obtain ⟨_,_,_,_,h⟩ := sys σ cycle
  obtain ⟨d,_,hd,_,k⟩ := sys _ (Hull.conjugate cycle τ)
  let i := σ.symm j
  have ij : i ≠ j := by
    intro q
    exact cycle.apply_ne Set.nontrivial_univ (Set.mem_univ j)
      ((congrArg σ q).symm.trans (σ.apply_symm_apply _))
  have link (v : G) : ManyPower.arcs σ (point i v) (point j v) :=
    ⟨adj_pt _ _ _ ij,σ.apply_symm_apply _⟩
  let g := Hull.turn σ f tag
  have eq := h.image_across k g _ _ (same i)
    ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,link x,by rw [joint];exact link y⟩)
  let U := imageRel l (ManyPower.arcs (τ * σ * τ⁻¹))
  change nb U (l (f (point i x))) = nb U (l (f (point i y))) at eq
  rw [first,last] at eq
  have fix := (first j).symm.trans ((congrArg (fun v => l (f v)) joint).trans (last j))
  have st : U (l (point (τ i) 1)) (l (point (τ j) 1)) := by
    refine ⟨_,_,rfl,rfl,adj_pt _ _ _ (τ.injective.ne ij),?_⟩
    change (τ * σ * τ⁻¹) (τ i) = τ j
    rw [Equiv.Perm.mul_apply,Equiv.Perm.coe_inv,Equiv.symm_apply_apply,Equiv.Perm.mul_apply]
    exact congrArg τ (σ.apply_symm_apply _)
  rw [← e] at ac bc ⊢
  exact pivot k.left st diff fix (Tri.shadow_fix cmp lp cop _) (simple _) eq
    (by rw [hd,hd,cj];rfl) ac bc


end
end Gillibert.General.Square
end

section
/-! # Descending the palette action in the non-complete case -/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSquareDescend {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X Y : Type} [Group G] {S : Set G} {P Q : Subgroup G}
    [P.Normal] [Q.Normal] {τ : Equiv.Perm S}
    (cmp : P.IsComplement' Q) (cop : (Nat.card P).Coprime (Nat.card Q))
include cmp cop

theorem part_mem (a : G) : (Tri.shadow cmp.symm a).val ∈ Subgroup.zpowers a := by
  apply Hull.Five.member cmp cop
  · have eq : ((Tri.shadow cmp.symm a).val : G ⧸ P) = (a : G ⧸ P) :=
      cmp.symm.QuotientMulEquiv.injective (Tri.shadow_in cmp.symm _)
    rw [eq]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers _)
  rw [(QuotientGroup.eq_one_iff _).mpr (Tri.shadow cmp.symm a).property]
  exact Subgroup.one_mem _

variable [Finite G] [Nontrivial S] [Group.IsNilpotent P]
    {l : Vertex G S → X} {r : Vertex G S → Y} [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y]
    (lp : Projection Q l) (sys : Hull.Systems P Q l r)
    (hc : (gGraph G S).Connected)
    (simple : Simple (project cmp (S:=S))) {i : S}
    (ne : project cmp i ≠ 1) (deep : project cmp i ∈ commutator P)
    (open_tag : ∀ j, ¬ Locked l j)
    (f : gGraph G S ≃g gGraph G S) (tag : ∀ a, (f a).1 = τ a.1)
include lp sys hc simple ne deep open_tag tag

theorem slide (u : Q) (x : G) (s : S) :
    l (f (point s x)) = l (f (point s (u.val*x))) := by
  let K : Subgroup Q := {
    carrier := {g | ∀ (y : G) (t : S), l (f (point t y)) = l (f (point t (g.val*y)))}
    one_mem' := by intro y t;rw [Subgroup.coe_one,one_mul]
    mul_mem' := by
      intro g h hg hh y t
      rw [Subgroup.coe_mul,mul_assoc]
      exact (hh y t).trans (hg _ _)
    inv_mem' := by
      intro g hg y t
      have e := hg (g.val⁻¹*y) t
      rw [mul_inv_cancel_left] at e
      exact e.symm }
  have le : ⊤ ≤ K := by
    refine (Tri.shadow_gen cmp.symm hc).trans ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨j,rfl⟩
    let q := Tri.shadow cmp.symm (j:G)
    intro y t
    have same (a : S) : l (point a y) = l (point a (q.val*y)) := by
      rw [at_point cmp lp a y,at_point cmp lp a (q.val*y),map_mul,Tri.shadow_out,one_mul]
    have joint : point j y = point j (q.val*y) := by
      rw [pt_eq,mul_inv_cancel_right]
      exact part_mem cmp cop _
    obtain ⟨z,hz⟩ := seed cmp cop lp hc simple ne deep f tag y
    obtain ⟨w,hw⟩ := seed cmp cop lp hc simple ne deep f tag (q.val*y)
    have eq : w = z := not_not.mp fun diff =>
      open_tag _ (locked cmp cop lp sys simple f tag same joint hz hw diff)
    exact (hz _).trans (eq ▸ (hw t).symm)
  exact le (Subgroup.mem_top u) x s

theorem descend (v w : Vertex G S) (eq : l v = l w) : l (f v) = l (f w) := by
  obtain ⟨u,rfl⟩ := (lp.fibers _ _).mp eq.symm
  obtain ⟨s,x,rfl⟩ := Two.vertex_as_point v
  have h : x*u.val⁻¹*x⁻¹ ∈ Q :=
    Subgroup.Normal.conj_mem inferInstance _ (Q.inv_mem u.property) _
  have e := slide cmp cop lp sys hc simple ne deep open_tag f tag ⟨_,h⟩ x s
  change _ = l (f (u.val • point s x))
  rw [point_right]
  rwa [inv_mul_cancel_right] at e


end
end Gillibert.General.Square
end

section
/-! # The palette action induced on a projected graph -/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {G X : Type} [Group G] [Finite G] {S : Set G}
    {l : Vertex G S → X} {d : X → S}

theorem palette_move (tr : Tri.palette S) (a b : Vertex G S) :
    ∃ (f : gGraph G S ≃g gGraph G S) (τ : Equiv.Perm S), f a = b ∧
      (∀ v, (f v).1 = τ v.1) ∧ (a.1 = b.1 → τ = 1) := by
  by_cases same : a.1 = b.1
  · obtain ⟨g,e⟩ := Tri.move_to a b same
    exact ⟨Tri.move g,1,e,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨g,t,inj,e,col⟩ := Tri.color_move tr a.1 b.1
  let τ : Equiv.Perm S := Equiv.ofBijective t ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  obtain ⟨k,h⟩ := Tri.move_to (g a) b ((col _).trans e)
  exact ⟨g.trans (Tri.move k),τ,h,col,fun z => (same z).elim⟩

theorem projected (tr : Tri.palette S) (onto : Function.Surjective l)
    (ld : ∀ a, d (l a) = a.1)
    (desc : ∀ {τ : Equiv.Perm S} (f : gGraph G S ≃g gGraph G S), (∀ a, (f a).1 = τ a.1) →
      ∀ a b, l a = l b → l (f a) = l (f b)) (x y : X) :
    ∃ (f : imageRel l (gGraph G S).Adj ≃r imageRel l (gGraph G S).Adj)
      (τ : Equiv.Perm S), f x = y ∧
        (∀ a, d (f a) = τ (d a)) ∧ (d x = d y → τ = 1) := by
  choose v hv using (show Function.Surjective l from onto)
  let proj (f : gGraph G S ≃g gGraph G S) (x : X) := l (f (v x))
  have link {τ : Equiv.Perm S} {f : gGraph G S ≃g gGraph G S}
      (tag : ∀ a, (f a).1 = τ a.1) (a : Vertex G S) :
      proj f (l a) = l (f a) := desc f tag _ _ (hv _)
  have inv {τ : Equiv.Perm S} {f : gGraph G S ≃g gGraph G S}
      (tag : ∀ a, (f a).1 = τ a.1) (it : ∀ a, (f.symm a).1 = τ.symm a.1)
      (x : X) : proj f.symm (proj f x) = x := by
    obtain ⟨a,rfl⟩ := onto x
    rw [link tag,link it,f.symm_apply_apply]
  let T := imageRel l (gGraph G S).Adj
  have act {τ : Equiv.Perm S} {f : gGraph G S ≃g gGraph G S}
      (tag : ∀ a, (f a).1 = τ a.1) {x y : X} (e : T x y) :
      T (proj f x) (proj f y) := by
    obtain ⟨a,b,rfl,rfl,ab⟩ := e
    exact ⟨f a,f b,(link tag _).symm,(link tag _).symm,f.map_adj_iff.mpr ab⟩
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  obtain ⟨f,τ,rfl,tag,same⟩ := palette_move tr a b
  have it (u : Vertex G S) : (f.symm u).1 = τ.symm u.1 := by
    rw [Equiv.eq_symm_apply,← tag,f.apply_symm_apply]
  let g : T ≃r T := {
    toFun := proj f
    invFun := proj f.symm
    left_inv := inv tag it
    right_inv := inv it tag
    map_rel_iff' := by
      intro x y
      change T (proj f x) (proj f y) ↔ T x y
      exact ⟨fun e => by simpa only [inv tag it] using act it e,act tag⟩ }
  refine ⟨g,τ,link tag a,?_,?_⟩
  · intro x
    obtain ⟨u,rfl⟩ := onto x
    change d (proj f _) = _
    rw [link tag,ld,ld,tag]
  rw [ld,ld]
  exact same


end
end Gillibert.General.Square
end

section
/-! # The factors without deep generators admit a common regular subgroup -/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

variable {P X I : Type} [Group P] [Finite P] [MulAction P X]
    {U : X → X → Prop} {d : X → I} {θ : Equiv.Perm I} {p : ℕ}
    (sys : Rotation.System P U d θ) (u : I → X) (label : ∀ i, d (u i) = i)
    (a : I → P) (stab : ∀ i, stabilizer P (u i) = Subgroup.zpowers (a i))

omit [Finite P] in
theorem powers (gen : ⊤ ≤ Subgroup.closure (Set.range a))
    (ord : ∀ i, a i^p = 1) (x : P) : x^p ∈ commutator P := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
  have hx := gen (Subgroup.mem_top x)
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [← map_pow,ord,map_one]
  | one => rw [map_one,one_pow]
  | mul y z _ _ b c => rw [map_mul,mul_pow,b,c,mul_one]
  | inv y _ b => rw [map_inv,inv_pow,b,inv_one]

include sys label stab

theorem primitive (simple : Simple a) (free : ∀ i, a i ≠ 1 → a i ∉ commutator P) :
    Semiregular (commutator P) X := by
  intro g x fix y
  obtain ⟨k,hk⟩ := (show x ∈ orbit P (u (d x)) by rw [sys.orbit_eq];exact (label _).symm)
  change k • u (d x) = x at hk
  have m : k⁻¹*g.val*k ∈ Subgroup.zpowers (a (d x)) := by
    rw [← stab,mem_stabilizer_iff,mul_smul,hk,mul_smul,
      show g.val • x = x from fix]
    exact inv_smul_eq_iff.mpr hk.symm
  have e : k⁻¹*g.val*k = 1 := by
    by_cases ne : a (d x) = 1
    · obtain ⟨n,h⟩ := Subgroup.mem_zpowers_iff.mp m
      rw [← h,ne,one_zpow]
    apply simple.rigid (free _ ne) m
    simpa using Subgroup.Normal.conj_mem (inferInstance : (commutator P).Normal) _
      g.property k⁻¹
  have one : g = 1 := by
    apply Subtype.ext
    have := congrArg (fun z => k*z*k⁻¹) e
    simpa [mul_assoc] using this
  rw [one,one_smul]

theorem primitive_tour [Finite I] [Nonempty I] [Finite X] (simple : Simple a)
    (gen : ⊤ ≤ Subgroup.closure (Set.range a))
    (hp : p.Prime) (gp : IsPGroup p P) (bound : Nat.card I ≤ p) (ord : ∀ i, a i^p = 1)
    (unif : ManyPower.Uniform (⊤ : Subgroup P) X)
    (free : ∀ i, a i ≠ 1 → a i ∉ commutator P) :
    Tour U := by
  have : Fact p.Prime := ⟨hp⟩
  have semi := primitive sys u label a stab simple free
  obtain ⟨K,_,sk,eq⟩ := ManyPower.common hp unif (Rotation.few sys bound)
    le_rfl le_top semi le_rfl (fun x _ => powers a gen ord x)
  apply cyclic_layers (gp.to_subgroup K) _ sk
  refine ⟨sys.base,fun g => sys.stable g.val,?_⟩
  intro x y z xy xz
  apply mem_orbit_iff.mp
  rw [eq]
  exact mem_orbit_iff.mpr (sys.layers.follows xy xz)


end
end Gillibert.General.Square
end

section
/-! # Prime stabilizers in a Sylow projection with arbitrary many tags -/
namespace Gillibert.General.Square
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSquareFactor {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G X : Type} [Group G] [Finite G] [Group.IsNilpotent G] {S : Set G} [Nontrivial S]
    {σ : Equiv.Perm S} (hc : (gGraph G S).Connected)
    (tr : Tri.palette S) (cycle : σ.IsCycleOn Set.univ)

include hc tr cycle in
theorem factor (vt : IsVertexTransitive (gGraph G S)) {p n : ℕ} (Q : Subgroup G)
    (cop : (Nat.card Q).Coprime Q.index) (hp : p.Prime) (size : Q.index = p^n)
    (l : Vertex G S → X) (onto : Function.Surjective l)
    (fibers : ∀ x y, l x = l y ↔ x ∈ orbit Q y) (bound : Nat.card S ≤ p)
    (square : ∀ s : S, ¬ p^2 ∣ orderOf (s:G)) :
    Tour (imageRel l (ManyPower.arcs σ)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite X := Finite.of_surjective l onto
  have : Fact p.Prime := ⟨hp⟩
  have : Q.Normal := hall_normal _ cop
  obtain ⟨P,pn,cmp,card,co⟩ := Tri.complement Q cop
  obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
  obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
  have : Finite Y := Finite.of_surjective r rp.onto
  have sys := Rotation.system hc cycle
  obtain ⟨d,hd,left⟩ := sys.factor cmp lp
  obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
  have pair := sys.split cmp co lp rp hd he
  have unif := Rotation.uniform pair sys left right hd he onto co (Tri.uniform hc vt cycle)
  have gp : IsPGroup p P := IsPGroup.of_card (card.trans size)
  let a := fun s : S => project cmp s
  have ord (s : S) : a s ^ p = 1 := by
    obtain ⟨m,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (show orderOf (a s) ∣ p^n by
      rw [← size,← card];exact orderOf_dvd_natCard _)
    have small : m ≤ 1 := by
      by_contra! h
      apply square s
      apply dvd_trans _ (orderOf_map_dvd (Tri.shadow cmp) (s:G))
      change p^2 ∣ orderOf (a s)
      rw [eq];exact Nat.pow_dvd_pow p h
    rw [← orderOf_dvd_iff_pow_eq_one,eq]
    simpa using Nat.pow_dvd_pow p small
  have simple : Simple a := fun s ne => by rw [orderOf_eq_prime (ord s) ne];exact hp
  by_cases free : ∀ i, a i ≠ 1 → a i ∉ commutator P
  · exact primitive_tour left (fun i => l (point i 1)) (fun i => hd _)
      a (Tri.shadow_fix cmp lp co) simple (Tri.shadow_gen cmp hc) hp gp bound ord unif free
  push Not at free
  obtain ⟨i,ne,deep⟩ := free
  have all := Hull.systems hc cmp co lp rp
  by_cases lock : ∃ j, Locked l j
  · obtain ⟨j,hj⟩ := lock
    exact (closed all tr hj cycle).tour left unif
  push Not at lock
  have act := projected tr onto hd (fun {_} =>
    descend cmp co lp all hc simple ne deep lock)
  refine Residue.power_fiber left (imageRel l (gGraph G S).Adj) ?_ act hp (card.trans size) bound
  intro x y
  constructor
  · rintro ⟨a,b,rfl,rfl,ab,e⟩
    exact ⟨⟨a,b,rfl,rfl,ab⟩,by rw [hd,hd,e]⟩
  rintro ⟨⟨a,b,rfl,rfl,ab⟩,e⟩
  exact ⟨a,b,rfl,rfl,ab,by rwa [hd,hd] at e⟩


end
end Gillibert.General.Square
end

section
/-! # Palette-transitive systems with squarefree generator orders -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Product Gillibert.Two.Layer MulAction Relation
open scoped Classical Pointwise
noncomputable section

local instance actionSquareResult {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] {S : Set G} [Nontrivial S]
    {σ : Equiv.Perm S} (hc : (gGraph G S).Connected)
    (tr : Tri.palette S)
include hc tr

theorem nil_square_ordered (cycle : σ.IsCycleOn Set.univ) (a : S)
    (parts : ∀ p : ℕ, p.Prime →
      (Nat.card S ≤ p ∧ ¬ p^2 ∣ orderOf (a:G)) ∨
      ∃ b : S, ∀ s : S, s ≠ b → Rotation.interchange p s (σ s)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have vt : IsVertexTransitive (gGraph G S) := fun x y => (tr x y).imp fun _ h => h.1
  have all : Rotation.towers G (ManyPower.arcs σ) := by
    intro Q co p n hp size X l onto fibers
    rcases parts p hp with ⟨le,sq⟩|good
    · exact Square.factor hc tr cycle vt Q co hp size l onto fibers le
        (fun s => by rw [← equal_orders vt a s];exact sq)
    have : Finite X := Finite.of_surjective l onto
    have : Q.Normal := hall_normal _ co
    obtain ⟨P,pn,cmp,card,cop⟩ := Tri.complement Q co
    obtain ⟨actX,lp⟩ := Rotation.projection onto fibers
    obtain ⟨Y,actY,r,rp⟩ := exists_projection (Vertex G S) P
    have sys := Rotation.system hc cycle
    obtain ⟨d,hd,left⟩ := sys.factor cmp lp
    obtain ⟨e,he,right⟩ := sys.factor cmp.symm rp
    have pair := sys.split cmp cop lp rp hd he
    have unif := Rotation.uniform pair sys left right hd he onto cop (Tri.uniform hc vt cycle)
    have : Fact p.Prime := ⟨hp⟩
    apply Rotation.small_tour left (p:=p) (IsPGroup.of_card (card.trans size)) unif
    obtain ⟨b,hb⟩ := good
    intro x y
    obtain ⟨v,rfl⟩ := onto x
    obtain ⟨w,rfl⟩ := onto y
    let T := Rotation.Possible P (imageRel l (ManyPower.arcs σ)) p
    refine Core.at_witness (fun z => EqvGen T (l v) (l z)) ?_ hc v w (.refl _)
    intro z
    apply Core.ignore_one cycle b
    intro t ne
    have event := Rotation.point_possible t
      (cycle.apply_ne Set.nontrivial_univ (Set.mem_univ _)) (hb t ne) z
    have edge : T (l (point t z)) (l (point (σ t) z)) := by
      refine ⟨⟨_,_,rfl,rfl,event.1⟩,?_⟩
      rintro g h ⟨i,gi⟩ ⟨j,hj⟩ gu hv
      have m := event.2 g.val h.val ⟨i,congrArg (fun u : P => u.val) gi⟩
        ⟨j,congrArg (fun u : P => u.val) hj⟩
        ((Rotation.fix_iff cmp cop lp _ _).mp gu)
        ((Rotation.fix_iff cmp cop lp _ _).mp hv)
      exact ⟨_,_,lp.act _ _,lp.act _ _,m⟩
    exact ⟨fun h => .trans _ _ _ h (.rel _ _ edge),
      fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ edge))⟩
  have tour := Rotation.merge (Rotation.system hc cycle) cycle (Tri.uniform hc vt cycle) all
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path
    (point (Classical.arbitrary S) 1)

theorem nil_squarefree (a : S) (sf : Squarefree (orderOf (a:G)))
    (least : ∀ p : ℕ, p.Prime → p ∣ orderOf (a:G) → Nat.card S ≤ p) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have vt : IsVertexTransitive (gGraph G S) := fun x y => (tr x y).imp fun _ h => h.1
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  apply nil_square_ordered hc tr cyc a
  intro p hp
  rcases le_or_gt (Nat.card S) p with le|lt
  · left
    refine ⟨le,fun bad => ?_⟩
    have := ((Nat.squarefree_pow_iff hp.ne_one (by decide : 2 ≠ 0)).mp
      (sf.squarefree_of_dvd bad)).2
    omega
  right
  exact ⟨a,fun s _ => Rotation.interchange_of_coprime hp s _ (fun h =>
    lt.not_ge (least p hp (by rwa [equal_orders vt a s])))⟩


end
end Gillibert.General
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General
open scoped Classical

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro G grp fin S r hc vt ord k arg
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let a := Classical.arbitrary S
  obtain ⟨nil,h⟩ := arg
  have small (pal : Tri.palette S) (three : Nat.card S = 3) (low : ¬4 ∣ r) :=
    Tri.nil_palette hc three pal (fun s => by rw [ord];exact low)
  rcases h with ⟨three,low,pal⟩|⟨least,al|fr|⟨pal,sq⟩⟩
  · exact small pal three low
  · exact nil_large hc al (fun s => by rw [ord];exact least)
  · exact nil_framed hc fr vt a (by rw [ord];exact least)
  · rcases sq with few|sq
    · rcases (show Nat.card S = 3 ∨ Nat.card S = 4 ∨ Nat.card S = 5 by omega) with z|z|z
      · exact small pal z (fun div => by
          have := least 2 Nat.prime_two (dvd_trans (by decide : 2 ∣ 4) div)
          omega)
      · exact nil_four hc pal z a (by rw [ord,← z];exact least)
      · exact nil_five hc pal z a (by rw [ord,← z];exact least)
    · exact nil_squarefree hc pal a (by rw [ord];exact sq) (by rw [ord];exact least)
end
