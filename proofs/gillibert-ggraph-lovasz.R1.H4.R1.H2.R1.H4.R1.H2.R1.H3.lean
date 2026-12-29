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
namespace Gillibert.Core
open scoped Classical
variable {E T V : Type} {adj : V → V → Prop} {step : E → E → Prop}

/-- Splice a family of paths together in a fixed order. The entry may depend on
the previous block. Only the last vertex is prescribed independently. -/
theorem splice (v : E → T → V) (inj : ∀ i j x y, v i x = v j y → i = j)
    (last : T) (ok : T → Prop)
    (block : ∀ i t, ok t → ∃ w : List V, w.Nodup ∧ w.IsChain adj ∧
      (∀ u, u ∈ w ↔ ∃ x, v i x = u) ∧ w.head? = some (v i t) ∧ w.getLast? = some (v i last))
    (join : ∀ i j, step i j → ∃ t, ok t ∧ adj (v i last) (v j t))
    (i : E) (l : List E) (nd : (i::l).Nodup) (chain : (i::l).IsChain step)
    (t : T) (ht : ok t) :
    ∃ p : List V, p.Nodup ∧ p.IsChain adj ∧ (∀ u, u ∈ p ↔ ∃ j ∈ i::l, ∃ x, v j x = u) ∧
      p.head? = some (v i t) := by
  induction l generalizing i t with
  | nil =>
    obtain ⟨p,hp,ch,mem,hd,_⟩ := block i t ht
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons j l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨r,hr,edge⟩ := join i j chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih j tail chain.of_cons r hr
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := block i t ht
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu w hw e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨k,hk,y,rfl⟩ := (qm w).mp hw
      exact notmem ((inj i k s y e).symm ▸ hk)
    · intro u hu w hw
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hw
      subst u w
      exact edge
    · intro u
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨k,hk,w⟩)
        · exact ⟨i,by simp,h⟩
        · exact ⟨k,List.mem_cons_of_mem _ hk,w⟩
      · rintro ⟨k,hk,w⟩
        rcases List.mem_cons.mp hk with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨k,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem order_ending_pair [Finite T] {a b t : T} (ab : a ≠ b) (ta : t ≠ a) (tb : t ≠ b) :
    ∃ w : List T, w.Nodup ∧ (∀ x, x ∈ w) ∧ w.head? = some t ∧ w.getLast? = some b ∧
      w.IsChain (fun x y => x ≠ y ∧ x ≠ b ∧ (y = b → x = a)) := by
  let F := {s : T // s ≠ b}
  let a' : F := ⟨a,ab⟩
  let t' : F := ⟨t,tb⟩
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags (show t' ≠ a' from fun e => ta (congrArg Subtype.val e))
  let p := l.map (fun x : F => x.val)
  have miss : b ∉ p := by
    intro h
    obtain ⟨u,_,e⟩ := List.mem_map.mp h
    exact u.property e
  have phd : p.head? = some t := by unfold p; rw [List.head?_map,hd]; rfl
  have ptl : p.getLast? = some a := by unfold p; rw [List.getLast?_map,tl]; rfl
  refine ⟨p ++ [b],List.nodup_append.mpr ⟨nd.map Subtype.val_injective,by simp,?_⟩,?_,?_,?_,?_⟩
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact fun h => miss (h ▸ hx)
  · intro x
    by_cases h : x = b
    · simp [h]
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨x,h⟩,all _,rfl⟩))
  · rw [List.head?_append,phd]; rfl
  · rw [List.getLast?_append]; rfl
  · apply List.IsChain.append
    · unfold p
      rw [List.isChain_map]
      refine (show List.Pairwise (· ≠ ·) l from nd).isChain.imp ?_
      exact fun {x y} h => ⟨fun e => h (Subtype.ext e),x.property,fun e => (y.property e).elim⟩
    · simp
    · intro x hx y hy
      simp [ptl] at hx
      simp at hy
      subst x y
      exact ⟨ab,ab,fun _ => rfl⟩

/-- Each row contains a clique and a final vertex linked to a specified
exit a. An Eulerian order on rows suffices if each next clique admits an entry. -/
theorem exceptional [Finite T] [Nonempty E] [DecidableEq V] (Γ : SimpleGraph V)
    (v : E → T → V) (inj : ∀ i j x y, v i x = v j y → i = j ∧ x = y)
    (cover : ∀ u, ∃ i x, v i x = u) (a b : T) (ab : a ≠ b)
    (third : ∃ t, t ≠ a ∧ t ≠ b)
    (clique : ∀ i x y, x ≠ b → y ≠ b → x ≠ y → Γ.Adj (v i x) (v i y))
    (exit : ∀ i, Γ.Adj (v i a) (v i b))
    (join : ∀ i j, step i j → ∃ t, t ≠ a ∧ t ≠ b ∧ Γ.Adj (v i b) (v j t))
    (ord : ∃ l : List E, l.Nodup ∧ (∀ i, i ∈ l) ∧ l.IsChain step) :
    ∃ (u w : V) (p : Γ.Walk u w), p.IsHamiltonian := by
  let ok (t : T) := t ≠ a ∧ t ≠ b
  have block (i : E) (t : T) (ht : ok t) :
      ∃ w : List V, w.Nodup ∧ w.IsChain Γ.Adj ∧ (∀ u, u ∈ w ↔ ∃ x, v i x = u) ∧
        w.head? = some (v i t) ∧ w.getLast? = some (v i b) := by
    obtain ⟨l,nd,all,hd,tl,ch⟩ := order_ending_pair ab ht.1 ht.2
    refine ⟨l.map (v i),nd.map (fun x y e => (inj i i x y e).2),?_,?_,?_,?_⟩
    · rw [List.isChain_map]
      apply ch.imp
      rintro x y ⟨xy,xb,link⟩
      by_cases h : y = b
      · rw [link h,h]
        exact exit i
      exact clique _ _ _ xb h xy
    · simp [all]
    · rw [List.head?_map,hd]; rfl
    · rw [List.getLast?_map,tl]; rfl
  obtain ⟨t,ta,tb⟩ := third
  obtain ⟨_|⟨i,l⟩,nd,all,ch⟩ := ord
  · exact (List.not_mem_nil (all (Classical.arbitrary E))).elim
  obtain ⟨p,pd,pc,pm,ph⟩ := splice (step := step) v (fun _ _ _ _ h => (inj _ _ _ _ h).1)
    b ok block (fun i j h => by
      obtain ⟨s,sa,sb,adj⟩ := join i j h
      exact ⟨s,⟨sa,sb⟩,adj⟩) i l nd ch t ⟨ta,tb⟩
  refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
  intro u
  obtain ⟨j,x,h⟩ := cover u
  exact (pm u).mpr ⟨j,all _,x,h⟩

end Gillibert.Core
end

section
namespace Gillibert.Core
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {b : S}
    {I Q : Type}

/-- Normality of the exceptional cyclic subgroup makes its right-coset
partition invariant under left translations. -/
theorem point_left (norm : (Subgroup.zpowers (b : G)).Normal)
    {x y : G} (h : point b x = point b y) (z : G) : point b (z*x) = point b (z*y) := by
  apply (pt_eq _ _ _).mpr
  rw [mul_inv_rev,← mul_assoc, mul_assoc z y]
  exact norm.conj_mem _ ((pt_eq _ _ _).mp h) z

theorem point_shift (norm : (Subgroup.zpowers (b : G)).Normal)
    {x y z : G} (h : point b (z*x) = point b (z*y)) : point b x = point b y := by
  simpa using point_left norm h z⁻¹

/-- Each action i has exactly one arc out of each coset of the exceptional
tag b. The actions generate K modulo b, so these arcs have an Euler circuit. -/
theorem action_order [Finite G] [Finite Q] [Finite I] [Nonempty Q] [Nonempty I]
    (norm : (Subgroup.zpowers (b : G)).Normal) (bk : Subgroup.zpowers (b : G) ≤ K)
    (p : Q → G) (pk : ∀ q, p q ∈ K) (cov : ∀ x ∈ K, ∃ q, point b (p q) = point b x)
    (uniq : Function.Injective (fun q => point b (p q)))
    (d : I → G) (dk : ∀ i, d i ∈ K)
    (gen : ∀ L : Subgroup G, Subgroup.zpowers (b : G) ≤ L → (∀ i, d i ∈ L) → K ≤ L) :
    ∃ l : List (I × Q), l.Nodup ∧ (∀ i, i ∈ l) ∧
      l.IsChain (fun i j => point b (d i.1 * p i.2) = point b (p j.2)) := by
  let src (i : I × Q) := point b (p i.2)
  let dst (i : I × Q) := point b (d i.1 * p i.2)
  apply Directed.euler src dst
  · choose shift hshift using fun i : I => fun q : Q => cov _ (K.mul_mem (dk i) (pk q))
    let σ := fun e : I × Q => (e.1,shift e.1 e.2)
    have inj : Function.Injective σ := by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      have e : i = j := congrArg Prod.fst h
      subst j
      have eq : shift i u = shift i v := congrArg Prod.snd h
      have same := (hshift i u).symm.trans ((congrArg (fun q => point b (p q)) eq).trans (hshift i v))
      exact congrArg (Prod.mk i) (uniq (point_shift norm same))
    exact ⟨Equiv.ofBijective σ ⟨inj,Finite.surjective_of_injective inj⟩,
      fun i => hshift i.1 i.2⟩
  intro U start back i
  obtain ⟨j,hj⟩ := start
  let W := {x : G | x ∈ K ∧ point b x ∈ U}
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ W, g*x ∈ W}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : K ≤ L := by
    apply gen
    · intro a ha x hx
      have e : point b x = point b (a*x) := (pt_eq _ _ _).mpr
        (by rwa [mul_inv_cancel_right])
      exact ⟨K.mul_mem (bk ha) hx.1,e ▸ hx.2⟩
    · intro a
      apply L.inv_mem_iff.mp
      intro x hx
      have inK := K.mul_mem (K.inv_mem (dk a)) hx.1
      obtain ⟨q,hq⟩ := cov _ inK
      have eq : dst (a,q) = point b x := by simpa [dst] using point_left norm hq (d a)
      have := back (a,q) (eq.symm ▸ hx.2)
      exact ⟨inK,hq ▸ (show point b (p q) ∈ U from this)⟩
  have act : d i.1 * p i.2 * (p j.2)⁻¹ ∈ L :=
    le (K.mul_mem (K.mul_mem (dk _) (pk _)) (K.inv_mem (pk _)))
  have hz : p j.2 ∈ W := ⟨pk _,back j hj⟩
  have h : (d i.1 * p i.2 * (p j.2)⁻¹) * p j.2 ∈ W := act _ hz
  rw [inv_mul_cancel_right] at h
  exact h.2

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {a b : S}

/-- All layers except b are indexed by K, and b itself belongs to K. -/
structure Except (b : S) (K : Subgroup G) : Prop where
  inside : (b : G) ∈ K
  cover (s : S) : s ≠ b → ∀ x : G, ∃ k ∈ K, point s k = point s x
  unique (s : S) : s ≠ b → ∀ x ∈ K, ∀ y ∈ K, point s x = point s y → x = y

theorem Except.decomp (tr : Except b K) (ab : a ≠ b) (x : G) :
    ∃ c ∈ Subgroup.zpowers (a : G), ∃ k ∈ K, c*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover _ ab x
  exact ⟨x*k⁻¹,(pt_eq _ _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

theorem Except.split (tr : Except b K) (ab : a ≠ b)
    {c d k l : G} (hc : c ∈ Subgroup.zpowers (a : G))
    (hd : d ∈ Subgroup.zpowers (a : G)) (hk : k ∈ K) (hl : l ∈ K)
    (e : c*k = d*l) : c = d ∧ k = l := by
  have eq : k = l := tr.unique a ab k hk l hl (by
    calc
      point a k = point a (c*k) := (pt_eq _ _ _).mpr (by rwa [mul_inv_cancel_right])
      _ = point a (d*l) := by rw [e]
      _ = point a l := ((pt_eq _ _ _).mpr (by rwa [mul_inv_cancel_right])).symm)
  subst l
  exact ⟨mul_right_cancel e,rfl⟩

/-- Traversal with one exceptional tag. For each c in the group of the exit
tag a, the move d(c) is made by exiting to b, then entering the next clique
through some tag other than a,b. -/
theorem one_tag [Finite G] (vt : IsVertexTransitive (gGraph G S))
    (ab : a ≠ b) (tr : Except b K) (norm : (Subgroup.zpowers (b : G)).Normal)
    (d : Subgroup.zpowers (a : G) → G) (dk : ∀ i, d i ∈ K)
    (edge : ∀ i, ∃ t : S, t ≠ a ∧ t ≠ b ∧ d i * (i : G)⁻¹ ∈ Subgroup.zpowers (t : G))
    (gen : ∀ L : Subgroup G, Subgroup.zpowers (b : G) ≤ L → (∀ i, d i ∈ L) → K ≤ L) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let A := Subgroup.zpowers (a : G)
  let B := Subgroup.zpowers (b : G)
  have bk : B ≤ K := Subgroup.zpowers_le.mpr tr.inside
  have eq : Nat.card A = Nat.card B := by
    unfold A B
    rw [Nat.card_zpowers,Nat.card_zpowers,General.equal_orders vt a b]
  obtain ⟨f⟩ := Finite.card_eq.mp eq
  let Q := ↥(point b '' (K : Set G))
  have : Finite (Vertex G S) := finite_vertex
  have : Nonempty Q := ⟨⟨point b 1,1,K.one_mem,rfl⟩⟩
  choose p pk hp using (fun q : Q => q.property)
  have cov (x : G) (hx : x ∈ K) : ∃ q, point b (p q) = point b x :=
    ⟨⟨point b x,x,hx,rfl⟩,hp _⟩
  have uniq : Function.Injective (fun q => point b (p q)) := by
    intro q r e
    exact Subtype.ext ((hp q).symm.trans (e.trans (hp r)))
  let E := A × Q
  let k (i : E) := (f i.1 : G) * p i.2
  have kin (i : E) : k i ∈ K := K.mul_mem (bk (f i.1).2) (pk _)
  have keq (i : E) : point b (p i.2) = point b (k i) :=
    (pt_eq _ _ _).mpr (by unfold k; rw [mul_inv_cancel_right]; exact (f i.1).2)
  have ki : Function.Injective k := by
    intro i j e
    have q : i.2 = j.2 := uniq ((keq i).trans ((congrArg (point b) e).trans (keq j).symm))
    unfold k at e
    rw [q] at e
    exact Prod.ext (f.injective (Subtype.ext (mul_right_cancel e))) q
  have ks (x : G) (hx : x ∈ K) : ∃ i, k i = x := by
    obtain ⟨q,hq⟩ := cov x hx
    let l : B := ⟨x*(p q)⁻¹,(pt_eq _ _ _).mp hq⟩
    refine ⟨(f.symm l,q),?_⟩
    change (f (f.symm l) : G) * p q = x
    rw [f.apply_symm_apply]
    exact inv_mul_cancel_right _ _
  let u (i : E) := (i.1 : G) * p i.2
  have ui {i j : E} (h : point b (u i) = point b (u j)) : i = j := by
    have diff : (i.1 : G)⁻¹ * u j * (p i.2)⁻¹ ∈ B := by
      have hh := (pt_eq _ _ _).mp (point_left norm h (i.1 : G)⁻¹)
      simpa [u] using hh
    have inn : (i.1 : G)⁻¹ * u j ∈ K := (K.mul_mem_cancel_right (K.inv_mem (pk _))).mp (bk diff)
    have it := tr.split ab i.1.2 j.1.2 inn (pk j.2)
      (show (i.1 : G) * ((i.1 : G)⁻¹ * u j) = (j.1 : G)*p j.2 from mul_inv_cancel_left _ _)
    have eq1 : i.1 = j.1 := Subtype.ext it.1
    unfold u at h
    rw [eq1] at h
    exact Prod.ext eq1 (uniq (point_shift norm h))
  let v (i : E) (s : S) := point s (if s = b then u i else k i)
  have vb (i : E) : v i b = point b (u i) := by simp [v]
  have vo (i : E) (s : S) (h : s ≠ b) : v i s = point s (k i) := by simp [v,h]
  have ord := action_order norm bk p pk cov uniq d dk gen
  obtain ⟨t,ta,tb,_⟩ := edge 1
  refine exceptional (gGraph G S) v ?_ ?_ a b ab ⟨t,ta,tb⟩ ?_ ?_ ?_ ord
  · intro i j s r e
    have eq' : s = r := congrArg Sigma.fst e
    subst r
    refine ⟨?_,rfl⟩
    by_cases h : s = b
    · subst s; rw [vb,vb] at e; exact ui e
    rw [vo i s h,vo j s h] at e
    exact ki (tr.unique _ h _ (kin i) _ (kin j) e)
  · intro w
    obtain ⟨x,hx⟩ := pt_covers w
    by_cases h : w.1 = b
    · obtain ⟨c,hc,y,hy,rfl⟩ := tr.decomp ab x
      obtain ⟨q,hq⟩ := cov y hy
      refine ⟨(⟨c,hc⟩,q),b,?_⟩
      rw [vb]
      rw [h] at hx
      exact (point_left norm hq c).trans hx
    obtain ⟨y,hy,ey⟩ := tr.cover w.1 h x
    obtain ⟨i,rfl⟩ := ks y hy
    exact ⟨i,w.1,(vo i _ h).trans (ey.trans hx)⟩
  · intro i s r sb rb sr
    rw [vo _ _ sb,vo _ _ rb]
    exact adj_pt _ _ _ sr
  · intro i
    rw [vo _ _ ab,vb]
    have hb : point b (u i) = point b ((i.1 : G)*k i) := point_left norm (keq i) _
    have ha : point a (k i) = point a ((i.1 : G)*k i) :=
      (pt_eq _ _ _).mpr (by rw [mul_inv_cancel_right]; exact i.1.2)
    rw [hb,ha]
    exact adj_pt _ _ _ ab
  · intro i j ij
    obtain ⟨r,ra,rb,m⟩ := edge i.1
    refine ⟨r,ra,rb,?_⟩
    rw [vb,vo _ _ rb]
    have adj := adj_pt b r (k j) rb.symm
    let z := (i.1 : G)*(d i.1)⁻¹*k j
    have hz : point b (u i) = point b z := by
      have := point_left norm (ij.trans (keq j)) ((i.1 : G)*(d i.1)⁻¹)
      simpa [mul_assoc,u,z] using this
    have hr : point r z = point r (k j) := by
      apply (pt_eq _ _ _).mpr
      convert m using 1
      unfold z; group
    rw [hz,← hr]
    exact adj_pt _ _ _ rb.symm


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
namespace Gillibert.Abelian
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
variable {G C : Type} [Group G] [Group C] {S : Set G} {p : ℕ} [Fact p.Prime]

theorem prime_generator {x y : G} (order : orderOf x = p) (h : y ∈ Subgroup.zpowers x)
    (hy : y ≠ 1) : Subgroup.zpowers y = Subgroup.zpowers x := by
  have pow : y^p = 1 := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,← order,pow_orderOf_eq_one,one_zpow]
  have finite : Finite (Subgroup.zpowers x) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers,order]; exact Nat.Prime.ne_zero (Fact.out))
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h) (by
    rw [Nat.card_zpowers,Nat.card_zpowers,order,orderOf_eq_prime pow hy])

/-- A nonzero value of a prime-order character identifies the cyclic subgroup
bijectively with the whole target of the character. -/
theorem char_rep (c : Nat.card C = p) (φ : G →* C) {s : S}
    (order : orderOf (s : G) = p) (nz : φ s ≠ 1) :
    (∀ x : G, ∃ k ∈ φ.ker, point s k = point s x) ∧
    (∀ x ∈ φ.ker, ∀ y ∈ φ.ker, point s x = point s y → x = y) := by
  have disjoint {z : G} (hz : z ∈ Subgroup.zpowers (s : G)) (hk : z ∈ φ.ker) : z = 1 := by
    by_contra ne
    have le : Subgroup.zpowers (s : G) ≤ φ.ker :=
      (prime_generator order hz ne) ▸ Subgroup.zpowers_le.mpr hk
    exact nz (le (Subgroup.mem_zpowers _))
  constructor
  · intro x
    have hx : φ x ∈ Subgroup.zpowers (φ s) := by rw [zpowers_eq_top_of_prime_card c nz]; trivial
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨((s:G)^j)⁻¹*x,?_,(pt_eq s _ _).mpr ?_⟩
    · rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hj,inv_mul_cancel]
    · rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
      exact Subgroup.zpow_mem_zpowers _ _
  · intro x hx y hy eq
    exact (mul_inv_eq_one.mp (disjoint ((pt_eq _ _ _).mp eq)
      (φ.ker.mul_mem hy (φ.ker.inv_mem hx)))).symm

theorem char_move (c : Nat.card C = p) (φ : G →* C) {s : S}
    (nz : φ s ≠ 1) (u : G) : ∃ t ∈ Subgroup.zpowers (s : G), t*u ∈ φ.ker := by
  have hx : (φ u)⁻¹ ∈ Subgroup.zpowers (φ s) := by rw [zpowers_eq_top_of_prime_card c nz]; trivial
  obtain ⟨i,h⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact ⟨(s:G)^i,Subgroup.zpow_mem_zpowers _ _,by rw [MonoidHom.mem_ker,map_mul,map_zpow,h,inv_mul_cancel]⟩

end Gillibert.Abelian
end

section
/-! # A common complement containing a prescribed subgroup -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p : ℕ} {K : Subgroup G}

theorem powers (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (x : G) : x^p ∈ commutator G := by
  let f : G →* Abelianization G := Abelianization.of
  let H : Subgroup G :=
    { carrier := {g | f g ^ p = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change f a ^ p = 1 at ha
        change f b ^ p = 1 at hb
        change f (a*b) ^ p = 1
        rw [map_mul,mul_pow,ha,hb,one_mul]
      inv_mem' := fun {a} ha => by
        change f a ^ p = 1 at ha
        change f a⁻¹ ^ p = 1
        rw [map_inv,inv_pow,ha,inv_one] }
  have le : Subgroup.closure S ≤ H := by
    refine (Subgroup.closure_le _).mpr ?_
    intro s hs
    change f s ^ p = 1
    rw [← map_pow,← ord ⟨s,hs⟩,pow_orderOf_eq_one,map_one]
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
  exact le (gen ▸ Subgroup.mem_top x)

theorem normal (le : commutator G ≤ K) : K.Normal := by
  constructor
  intro x hx g
  have h : g*x*g⁻¹*x⁻¹ ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker]
    simp only [map_mul,map_inv]
    rw [mul_comm (Abelianization.of g),mul_inv_cancel_right,mul_inv_cancel]
  simpa using K.mul_mem (le h) hx

variable [Finite G] [Fact p.Prime]

theorem avoid [Nonempty S] (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (pick : Finset S) (few : pick.card ≤ p) (L : Subgroup G) (derived : commutator G ≤ L)
    (out : ∀ s : S, (s:G) ∉ L)
    (collapse : ∀ s : S, ∃ t ∈ pick, (s:G) ∈ Subgroup.zpowers (t:G) ⊔ L) :
    ∃ K : Subgroup G, L ≤ K ∧ ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K := by
  let Good := fun A : Subgroup G => ∀ s : S, (s:G) ∉ A
  obtain ⟨K,lk,hk,max⟩ := Finite.exists_le_maximal (p := Good) out
  have dk := derived.trans lk
  have : K.Normal := normal dk
  let F := fun s : S => Subgroup.zpowers (s:G) ⊔ K
  have full : ∃ s, F s = ⊤ := by
    by_contra! h
    obtain ⟨x,_,miss'⟩ := ManyPower.outside (D := K) (W := ⊤) (Fact.out : p.Prime)
      (fun x _ => dk (powers gen ord x)) F (fun i le => h i (top_unique le))
      (fun _ => le_sup_right) pick few
    have miss (s : S) : x ∉ F s := by
      obtain ⟨t,ht,m⟩ := collapse s
      have sub : F s ≤ F t :=
        sup_le (Subgroup.zpowers_le.mpr ((sup_le_sup_left lk _) m)) le_sup_right
      exact fun e => miss' _ ht (sub e)
    have xk : x ∉ K := fun hx => miss (Classical.arbitrary S)
      (Subgroup.mem_sup_right hx)
    have bad : ¬ Good (Subgroup.zpowers x ⊔ K) := fun ok => xk
      (max ok le_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))
    unfold Good at bad
    push Not at bad
    obtain ⟨s,hs⟩ := bad
    obtain ⟨u,hu,k,kk,e⟩ := Subgroup.mem_sup_of_normal_right.mp hs
    let q := QuotientGroup.mk' K
    have ns : q s ≠ 1 := fun e => hk s ((QuotientGroup.eq_one_iff _).mp e)
    have nx : q x ≠ 1 := fun e => xk ((QuotientGroup.eq_one_iff _).mp e)
    have order : orderOf (q x) = p := orderOf_eq_prime
      (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (dk (powers gen ord x))) nx
    have sub : q s ∈ Subgroup.zpowers (q x) := by
      rw [← e,map_mul,show q k = 1 from (QuotientGroup.eq_one_iff _).mpr kk,mul_one]
      rw [← MonoidHom.map_zpowers]
      exact Subgroup.mem_map.mpr ⟨u,hu,rfl⟩
    have sup : q x ∈ Subgroup.zpowers (q s) := by
      rw [Abelian.prime_generator order sub ns]
      exact Subgroup.mem_zpowers _
    rw [← MonoidHom.map_zpowers] at sup
    obtain ⟨v,hv,eq⟩ := Subgroup.mem_map.mp sup
    apply miss s
    exact Subgroup.mem_sup_of_normal_right.mpr ⟨v,hv,v⁻¹*x,
      QuotientGroup.eq.mp eq, mul_inv_cancel_left _ _⟩
  obtain ⟨s,hs⟩ := full
  have dj (t : S) : Disjoint (Subgroup.zpowers (t:G)) K := by
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rintro u ⟨hu,km⟩
    rw [Subgroup.mem_bot]
    by_contra ne
    have sub := Subgroup.zpowers_le.mpr km
    rw [Abelian.prime_generator (ord t) hu ne] at sub
    exact hk t (sub (Subgroup.mem_zpowers _))
  have ok : (Subgroup.zpowers (s:G)).IsComplement' K := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (dj s) ?_
    ext x
    exact iff_of_true (Subgroup.mem_sup_of_normal_right.mp (show x ∈ F s from hs ▸ Subgroup.mem_top x)) (Set.mem_univ x)
  refine ⟨K,lk,fun t => Subgroup.isComplement'_of_card_mul_and_disjoint ?_ (dj t)⟩
  have size := ok.card_mul_card
  rw [Nat.card_zpowers,ord,← ord s,← Nat.card_zpowers]; exact size

theorem find [Nonempty S] (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (few : Nat.card S ≤ p) (L : Subgroup G) (derived : commutator G ≤ L)
    (out : ∀ s : S, (s:G) ∉ L) :
    ∃ K : Subgroup G, L ≤ K ∧ ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K := by
  let _ := Fintype.ofFinite S
  exact avoid gen ord Finset.univ (by rw [Finset.card_univ,← Nat.card_eq_fintype_card]; exact few)
    L derived out (fun s => ⟨s,Finset.mem_univ _,Subgroup.mem_sup_left (Subgroup.mem_zpowers _)⟩)


end
end Gillibert.General.Beam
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
/-! # Directed paths starting from a subgroup containing the commutator -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K H N : Subgroup G} {C : Set G} {x d e : G}

theorem cyclic (hx : x ∈ C) : Lists C (Subgroup.zpowers x) := by
  have empty : Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
  have norm : x ∈ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.normalizer_eq_top]; trivial
  simpa using extend_lists empty hx norm

theorem grow (sub : C ⊆ K) (gen : K ≤ Subgroup.closure C)
    (derived : commutator G ≤ H) (hk : H ≤ K) (row : Lists C H) : Lists C K := by
  let Good := fun A : Subgroup G => A ≤ K ∧ Lists C A
  obtain ⟨A,ha,⟨ak,path⟩,max⟩ := Finite.exists_le_maximal (p := Good) ⟨hk,row⟩
  have : A.Normal := normal (derived.trans ha)
  by_cases eq : A = K
  · exact eq ▸ path
  have no : ¬ C ⊆ A := fun h => eq (le_antisymm ak (gen.trans ((Subgroup.closure_le _).mpr h)))
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp no
  have nn : x ∈ Subgroup.normalizer (A : Set G) := by rw [Subgroup.normalizer_eq_top];trivial
  have le := max (y := A ⊔ Subgroup.zpowers x)
    ⟨sup_le ak (Subgroup.zpowers_le.mpr (sub hx)),extend_lists path hx nn⟩ le_sup_left
  exact (out (le (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))).elim

theorem shift [N.Normal] (he : e ∈ C) (hd : d ∈ C)
    (dj : Disjoint (Subgroup.zpowers e) N) (gen : N = Subgroup.zpowers (e⁻¹*d)) :
    Lists C (Subgroup.zpowers e ⊔ N : Subgroup G) := by
  let Z := Subgroup.zpowers e
  let H := Z ⊔ N
  let n := orderOf e - 1
  have hn : n + 1 = orderOf e := Nat.sub_add_cancel (orderOf_pos _)
  let l := (List.range (n+1)).map (fun i => (e^i)*e)
  have row : Rows H N l := by
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem ?_),?_,?_⟩
    · intro i j hi hj lt h
      rw [List.mem_range,hn] at hi hj
      have inside (m : ℕ) : e^m*e ∈ Z :=
        Z.mul_mem (Z.pow_mem (Subgroup.mem_zpowers _) _) (Subgroup.mem_zpowers _)
      have z := Z.mul_mem (Z.inv_mem (inside i)) (inside j)
      have eq := inv_mul_eq_one.mp (Subgroup.mem_bot.mp (dj.le_bot ⟨z,h⟩))
      exact lt.ne (pow_injOn_Iio_orderOf (x := e) hi hj (mul_right_cancel eq))
    · intro u hu
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact Subgroup.mem_sup_left (Z.mul_mem (Z.pow_mem (Subgroup.mem_zpowers _) _)
        (Subgroup.mem_zpowers _))
    intro u hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
      (Z.mul_mem hv (Z.inv_mem (Subgroup.mem_zpowers _))))
    refine ⟨v,List.mem_map.mpr ⟨i,?_,by rw [eq,inv_mul_cancel_right]⟩,?_⟩
    · rwa [List.mem_range,hn,← Finset.mem_range]
    simpa
  have chain : l.IsChain (Step C) := by
    rw [show l = _ from rfl, List.isChain_map]
    exact (List.isChain_range _ _).mpr (fun i _ => ⟨e,he,by rw [pow_succ',mul_assoc]⟩)
  have first : l.head? = some e := by simp [l,List.head?_range]
  have last : l.getLast? = some 1 := by
    simp [l,List.getLast?_range]
    rw [← pow_succ,hn,pow_orderOf_eq_one]
  let D : Set G := {e⁻¹*d}
  have inner : Lists D N := gen.symm ▸ cyclic (Set.mem_singleton _)
  obtain ⟨w,nd,ch,m⟩ := inner
  have r : Rows N ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (m x).mp,fun x hx => ⟨x,(m x).mpr hx,by simp⟩⟩
    intro x y ne bad
    exact ne (inv_mul_eq_one.mp (Subgroup.mem_bot.mp bad))
  have p := row.repeatRows r bot_le (fun _ hx _ hy => H.mul_mem hx (Subgroup.mem_sup_right hy))
  have links : ∀ c ∈ D, Step C 1 (e*c) := by
    rintro c hc
    exact ⟨d,hd,by rw [Set.mem_singleton_iff.mp hc,mul_inv_cancel_left,mul_one]⟩
  exact ⟨_,p.nodup,repeat_chain step_action chain first last links ch,p.mem⟩


end
end Gillibert.General.Beam
end

section
/-! # Lifting a cyclic row ordering with prescribed voltage -/
namespace Gillibert.General.Dash
open Gillibert Gillibert.Core Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {x v : G} {C : Set G} {n : ℕ}

def Lane (C : Set G) (x : G) (n : ℕ) (v : G) : Prop :=
  Abelianization.of v = (Abelianization.of x)^n ∧
  ∃ l : List G, l.head? = some 1 ∧ (l ++ [v]).IsChain (Step C) ∧
    (l.map Abelianization.of).Perm ((List.range n).map ((Abelianization.of x)^·))

theorem Lane.one (hx : x ∈ C) : Lane C x 1 x := by
  refine ⟨(pow_one _).symm,[1],rfl,?_,?_⟩
  · exact List.isChain_cons_cons.mpr ⟨⟨x,hx,(mul_one _).symm⟩,List.isChain_singleton _⟩
  simp [List.range_succ]

theorem Lane.more (h : Lane C x n v) (hx : x ∈ C) : Lane C x (n+1) (x*v) := by
  obtain ⟨eq,l,hd,ch,perm⟩ := h
  refine ⟨by rw [map_mul,eq,pow_succ'],l++[v],?_,ch.append (List.isChain_singleton _) ?_,?_⟩
  · rw [List.head?_append,hd];rfl
  · intro a ha b hb
    simp only [List.getLast?_append,List.getLast?_singleton,List.head?_singleton,Option.mem_def,
      Option.some.injEq] at ha hb
    have va : v = a := Option.some.inj ha
    subst a b
    exact ⟨x,hx,rfl⟩
  rw [List.map_append,List.range_succ,List.map_append,List.map_singleton,List.map_singleton,eq]
  exact perm.append_right _

theorem Lane.run (h : Lane C x n v) (hx : x ∈ C) (k : ℕ) :
    Lane C x (k+n) (x^k*v) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Nat.succ_add,pow_succ',mul_assoc];exact ih.more hx

variable [Finite G]

theorem Lane.rows (h : Lane C x n v) (ord : orderOf (Abelianization.of x) = n) :
    ∃ l : List G, Rows (Subgroup.zpowers x ⊔ commutator G : Subgroup G) (commutator G) l ∧
      l.head? = some 1 ∧ (l ++ [v]).IsChain (Step C) := by
  obtain ⟨_,l,hd,ch,perm⟩ := h
  let f : G →* Abelianization G := Abelianization.of
  have nd : (l.map f).Nodup := by
    refine perm.nodup_iff.mpr (List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem ?_))
    intro i j hi hj lt e
    rw [List.mem_range,← ord] at hi hj
    exact lt.ne (pow_injOn_Iio_orderOf hi hj e)
  have incl (a : G) : f a ∈ l.map f ↔ f a ∈ Subgroup.zpowers (f x) := by
    change f a ∈ l.map Abelianization.of ↔
      f a ∈ Subgroup.zpowers (Abelianization.of x)
    rw [perm.mem_iff,mem_zpowers_iff_mem_range_orderOf,ord]
    simp
  have line (a : G) : f a ∈ Subgroup.zpowers (f x) ↔
      a ∈ Subgroup.zpowers x ⊔ commutator G := by
    rw [← MonoidHom.map_zpowers,Subgroup.mem_sup_of_normal_right]
    constructor
    · intro m
      obtain ⟨y,hy,e⟩ := Subgroup.mem_map.mp m
      exact ⟨y,hy,y⁻¹*a,by rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,
        show Abelianization.of y = Abelianization.of a from e,inv_mul_cancel],mul_inv_cancel_left _ _⟩
    rintro ⟨y,hy,k,hk,rfl⟩
    rw [← Abelianization.ker_of,MonoidHom.mem_ker] at hk
    exact Subgroup.mem_map.mpr ⟨y,hy,by rw [map_mul,show f k = 1 from hk,mul_one]⟩
  refine ⟨l,⟨?_,?_,?_⟩,hd,ch⟩
  · change (l.map f).Pairwise (· ≠ ·) at nd
    refine (List.pairwise_map.mp nd).imp ?_
    intro a b ne bad
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at bad
    exact ne bad
  · intro a ha
    exact (line a).mp ((incl a).mp (List.mem_map_of_mem ha))
  intro a ha
  obtain ⟨b,hb,e⟩ := List.mem_map.mp ((incl a).mpr ((line a).mpr ha))
  exact ⟨b,hb,by rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,
    inv_mul_eq_one];exact e⟩

theorem Lane.lift (h : Lane C x n v) (ord : orderOf (Abelianization.of x) = n)
    (gen : commutator G ≤ Subgroup.zpowers v) :
    Lists C (Subgroup.zpowers x ⊔ commutator G : Subgroup G) := by
  have vn : v ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,h.1,← ord,pow_orderOf_eq_one]
  have eq := le_antisymm gen (Subgroup.zpowers_le.mpr vn)
  obtain ⟨l,r,hd,ch⟩ := h.rows ord
  have ne : l ≠ [] := fun e => by simp [e] at hd
  obtain ⟨c,_,seam⟩ := List.isChain_append.mp ch
  let b := l.getLast ne
  have tl : l.getLast? = some b := List.getLast?_eq_some_getLast _
  let D : Set G := {v}
  have inner : Lists D (commutator G) := eq.symm ▸ Beam.cyclic (Set.mem_singleton _)
  obtain ⟨w,nd,sw,m⟩ := inner
  have sub : Rows (commutator G) ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (m x).mp,fun x hx => ⟨x,(m x).mpr hx,by simp⟩⟩
    intro x y he e
    exact he (inv_mul_eq_one.mp (Subgroup.mem_bot.mp e))
  let J := Subgroup.zpowers x ⊔ commutator G
  have p := r.repeatRows sub bot_le (fun _ hx _ hy => J.mul_mem hx (Subgroup.mem_sup_right hy))
  have links : ∀ d ∈ D, Step C b (1*d) := by
    intro d dh
    rw [one_mul,Set.mem_singleton_iff.mp dh]
    exact seam b tl _ rfl
  exact ⟨_,p.nodup,repeat_chain step_action c hd tl links sw,p.mem⟩


end
end Gillibert.General.Dash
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
instance rightAction : MulAction G (Vertex G S) where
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
/-!
Run around a doubled cyclic coset in either direction. Starting at
L z, one exits at R z or R (x⁻¹ z). These are the two incident edges
one may omit from the cycle.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G]

def fiber (x z : G) : Cycles x := Quotient.mk _ z

theorem fiber_eq (x z t : G) :
    fiber x z = fiber x t ↔ t*z⁻¹ ∈ Subgroup.zpowers x := by
  rw [fiber,fiber,Quotient.eq,QuotientGroup.rightRel_apply]

theorem fiber_move {x g h : G} (t : G) (eq : fiber x g = fiber x h) :
    fiber x (g*t) = fiber x (h*t) := by
  rw [fiber_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (fiber_eq _ _ _).mp eq

theorem fiber_cancel {x g h t : G} (eq : fiber x (g*t) = fiber x (h*t)) :
    fiber x g = fiber x h := by
  simpa only [mul_inv_cancel_right] using fiber_move t⁻¹ eq

theorem fiber_step (x z : G) : fiber x (x*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem fiber_power (x z : G) (i : ℕ) : fiber x (x^i*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) i

def Segment (Γ : SimpleGraph V) (x y : V) (P : V → Prop) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ l.head? = some x ∧ l.getLast? = some y ∧
    ∀ v, v ∈ l ↔ P v

private theorem indices_segment (a b : ℕ → V) (n : ℕ) (pos : 0 < n)
    (pairs : ∀ i, i < n → Γ.Adj (a i) (b i))
    (steps : ∀ i, i+1 < n → Γ.Adj (b i) (a (i+1)))
    (ha : Function.Injective (fun i : Fin n => a i))
    (hb : Function.Injective (fun i : Fin n => b i))
    (disj : ∀ i j, a i ≠ b j) :
    Segment Γ (a 0) (b (n-1)) (fun v => ∃ i : Fin n, v = a i ∨ v = b i) := by
  let f := fun i : ℕ => [a i, b i]
  let l := (List.range n).flatMap f
  refine ⟨l,?_,?_,?_,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [f, disj], List.pairwise_lt_range.imp_of_mem ?_⟩
    intro i j hi hj hij
    have ha' : a i ≠ a j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (ha (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    have hb' : b i ≠ b j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (hb (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    apply List.disjoint_left.mpr
    intro x hx
    change x ∈ [a i,b i] at hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      simp [f, ha', disj]
    · have he := List.mem_singleton.mp hx
      subst x
      simp [f, hb', (disj j i).symm]
  · have aux (w : List ℕ) (inside : ∀ i ∈ w, i < n)
        (ch : w.IsChain (fun i j => Γ.Adj (b i) (a j))) :
        (w.flatMap f).IsChain Γ.Adj := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.flatMap_cons]
        change (a i :: b i :: w.flatMap f).IsChain Γ.Adj
        refine List.isChain_cons_cons.mpr ⟨pairs i (inside i (by simp)),?_⟩
        cases w with
        | nil => simp
        | cons j w =>
          exact List.isChain_cons_cons.mpr ⟨ch.rel,
            ih (fun t ht => inside _ (List.mem_cons_of_mem _ ht)) ch.of_cons⟩
    exact aux _ (fun _ => List.mem_range.mp)
      ((List.isChain_range _ n).mpr fun i hi => steps i (by omega))
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ_eq_map]
    rfl
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ,List.flatMap_append,List.getLast?_append]
    rfl
  · intro v
    constructor
    · intro h
      obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp h
      exact ⟨⟨i,List.mem_range.mp hi⟩,by simpa [f] using t⟩
    · rintro ⟨i,h⟩
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,by simpa [f] using h⟩

def FiberPair (L R : G → V) (x z : G) (v : V) : Prop :=
  ∃ t, fiber x t = fiber x z ∧ (v = L t ∨ v = R t)

variable [Finite G] {K : Subgroup G} {x z : G}

theorem fiber_surj (x z t : G) (e : fiber x t = fiber x z) :
    ∃ i : Fin (orderOf x), x^i.val*z = t := by
  have m := (fiber_eq _ _ _).mp e.symm
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr m)
  exact ⟨⟨j % orderOf x,Nat.mod_lt _ (orderOf_pos _)⟩,by
    simp only [pow_mod_orderOf x j,hj,inv_mul_cancel_right]⟩

omit [Finite G] in
theorem fiber_inside (hx : x ∈ K) (hz : z ∈ K) {t : G} (e : fiber x t = fiber x z) :
    t ∈ K := by
  have m : t*z⁻¹ ∈ K := Subgroup.zpowers_le.mpr hx ((fiber_eq _ _ _).mp e.symm)
  simpa only [inv_mul_cancel_right] using K.mul_mem m hz

theorem fiber_segment {L R : G → V} (left : Set.InjOn L K) (right : Set.InjOn R K)
    (disj : ∀ u v, L u ≠ R v) (hx : x ∈ K) (hz : z ∈ K)
    (d : G) (hd : d ∈ Subgroup.zpowers x)
    (pairs : ∀ u ∈ K, Γ.Adj (L u) (R (d*u)))
    (steps : ∀ u ∈ K, Γ.Adj (R (d*u)) (L (x*u))) :
    Segment Γ (L z) (R (d*(x⁻¹*z))) (FiberPair L R x z) := by
  let a := fun i : ℕ => x^i*z
  have inside (i : ℕ) : a i ∈ K := K.mul_mem (K.pow_mem hx _) hz
  have din : d ∈ K := Subgroup.zpowers_le.mpr hx hd
  have inj : Function.Injective (fun i : Fin (orderOf x) => a i) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (show i.val < _ from i.isLt)
      (show j.val < _ from j.isLt) (mul_right_cancel e))
  have ln : Function.Injective (fun i : Fin (orderOf x) => L (a i)) :=
    fun i j e => inj (left (inside _) (inside _) e)
  have rn : Function.Injective (fun i : Fin (orderOf x) => R (d*a i)) :=
    fun i j e => inj (mul_left_cancel (right (K.mul_mem din (inside _)) (K.mul_mem din (inside _)) e))
  have st (i : ℕ) (_ : i+1 < orderOf x) : Γ.Adj (R (d*a i)) (L (a (i+1))) := by
    simpa only [a,pow_succ',mul_assoc] using steps _ (inside i)
  have eq : x^(orderOf x-1) = x⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ',Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one]
  have sg := indices_segment (fun i => L (a i)) (fun i => R (d*a i)) _ (orderOf_pos x)
    (fun i _ => pairs _ (inside i)) st ln rn (fun _ _ => disj _ _)
  have az : a 0 = z := by simp [a]
  have ae : a (orderOf x - 1) = x⁻¹*z := by unfold a; rw [eq]
  rw [az,ae] at sg
  obtain ⟨l,nd,ch,h,t,m⟩ := sg
  refine ⟨l,nd,ch,h,t,fun v => (m v).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,e|e⟩
    · exact ⟨a i,fiber_power _ _ _,.inl e⟩
    · have e' : fiber x (a i) = fiber x (d*a i) := by
        rw [fiber_eq,mul_inv_cancel_right];exact hd
      exact ⟨d*a i,e'.symm.trans (fiber_power _ _ _),.inr e⟩
  · rintro ⟨u,eu,e|e⟩
    · obtain ⟨i,hi⟩ := fiber_surj _ _ _ eu
      exact ⟨i,.inl (e.trans (congrArg L hi.symm))⟩
    · have e' : fiber x (d⁻¹*u) = fiber x u := by
        symm; rw [fiber_eq,mul_inv_cancel_right];exact (Subgroup.zpowers x).inv_mem hd
      obtain ⟨i,hi⟩ := fiber_surj _ _ _ (e'.trans eu)
      exact ⟨i,.inr (e.trans (congrArg R (show d*a i = u by unfold a; rw [hi,mul_inv_cancel_left]).symm))⟩

end Gillibert.Two
end

section
/-!
Orbit classes of inverse right translations, retaining original tags
even when their images coincide in the quotient group.
-/
open scoped Classical
open MulAction OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {q : G →* H}



abbrev Bundle (S : Set G) (C : Subgroup G) := orbitRel.Quotient C (Vertex G S)
def bundle (C : Subgroup G) : Vertex G S → Bundle S C := Quotient.mk _

theorem bundle_eq (C : Subgroup G) (x y : Vertex G S) :
    bundle C x = bundle C y ↔ ∃ z : C, z • x = y := by
  rw [eq_comm]
  exact Quotient.eq.trans orbitRel_apply

theorem bundle_tag {x y : G} (e : bundle C (point s x) = bundle C (point t y)) :
    s = t := by
  obtain ⟨z,hz⟩ := (bundle_eq _ _ _).mp e
  exact congrArg Sigma.fst hz

theorem bundle_fiber (ker : q.ker = C) (s : S) (x y : G) :
    bundle C (point s x) = bundle C (point s y) ↔
      fiber (q s) (q x) = fiber (q s) (q y) := by
  rw [bundle_eq,fiber_eq]
  constructor
  · rintro ⟨z,hz⟩
    change point s (x*(z:G)⁻¹) = point s y at hz
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp ((pt_eq _ _ _).mp hz)
    have h : q z = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact z.2)
    exact Subgroup.mem_zpowers_iff.mpr ⟨i,by rw [← map_zpow,hi,map_mul,map_inv,
      map_mul,map_inv,h,inv_one,mul_one]⟩
  · intro hm
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hm
    let z := y⁻¹*(s:G)^i*x
    have hz : z ∈ C := by
      rw [← ker]
      apply MonoidHom.mem_ker.mpr
      simp [z,hi,mul_assoc]
    refine ⟨⟨z,hz⟩,?_⟩
    change point s (x*z⁻¹) = point s y
    rw [pt_eq,show y*(x*z⁻¹)⁻¹ = (s:G)^i by unfold z;group]
    exact (Subgroup.zpowers (s:G)).zpow_mem (Subgroup.mem_zpowers _) i

theorem bundle_free [C.Normal] (disj : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (z : C) (v : Vertex G S) (fix : z • v = v) : z = 1 := by
  obtain ⟨x,hx⟩ := pt_covers v
  have st : point v.1 (x * (z:G)⁻¹) = point v.1 x :=
    (congrArg (z • ·) hx).trans (fix.trans hx.symm)
  have he : x * (z:G)⁻¹ * x⁻¹ ∈ Subgroup.zpowers (v.1:G) ⊓ C :=
    ⟨(pt_eq _ _ _).mp st.symm,
      (Subgroup.Normal.conj_mem (inferInstance : C.Normal) _ (C.inv_mem z.2) _)⟩
  rw [disj,Subgroup.mem_bot] at he
  apply Subtype.ext
  simpa [mul_assoc] using congrArg (fun u => (x⁻¹*u*x)⁻¹) he

end Gillibert.Two
end

section
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b : G} {q : G →* H}

structure Frame (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s:G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t:G) = Subgroup.zpowers b

theorem Frame.flip (r : Frame s t a b) : Frame t s b a :=
  ⟨r.ne.symm,fun u => (r.all u).symm,r.right,r.left⟩

theorem Frame.rev (r : Frame s t a b) : Frame s t a b⁻¹ :=
  ⟨r.ne,r.all,r.left,by rw [Subgroup.zpowers_inv,r.right]⟩

theorem Frame.generate (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc,Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases r.all ⟨x,hx⟩ with e|e
  · rw [e,← Subgroup.zpowers_le,r.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e,← Subgroup.zpowers_le,r.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Frame.project (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (L : Subgroup H) (ha : q a ∈ L) (hb : q b ∈ L) : L = ⊤ := by
  have eq := r.generate hc (L.comap q) ha hb
  apply top_unique
  intro u _
  obtain ⟨z,rfl⟩ := sur u
  exact (show z ∈ L.comap q by rw [eq];trivial)

theorem Frame.rung [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (comm : q a*q b = q b*q a)
    {n : ℕ} (size : n = Nat.card (Cycles (q s))) :
    Function.Bijective (fun i : Fin n => fiber (q s) ((q a*q b)^i.val)) := by
  let h := q a*q b
  apply orbit_bijective (fun i => fiber (q s) (h^i)) _ _ size
  · let A := Subgroup.zpowers (q s)
    have ea : A = Subgroup.zpowers (q a) := by
      unfold A
      rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers,r.left]
    have norm : Subgroup.zpowers h ≤ Subgroup.normalizer (A : Set H) := by
      rw [Subgroup.zpowers_le,ea,Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
      change Subgroup.zpowers (h*q a*h⁻¹) = Subgroup.zpowers (q a)
      rw [show h*q a = q a*h by unfold h;rw [mul_assoc,comm],mul_inv_cancel_right]
    let L := A ⊔ Subgroup.zpowers h
    have la : q a ∈ L := (show A ≤ L from le_sup_left)
      (by rw [ea];exact Subgroup.mem_zpowers _)
    have lh : h ∈ L := (show Subgroup.zpowers h ≤ L from le_sup_right)
      (Subgroup.mem_zpowers _)
    have lb : q b ∈ L := by simpa [h] using L.mul_mem (L.inv_mem la) lh
    have eq := r.project hc sur L la lb
    intro u
    obtain ⟨z,rfl⟩ := Quotient.exists_rep u
    have mem : z ∈ (↑(A ⊔ Subgroup.zpowers h : Subgroup H) : Set H) := by
      change z ∈ L
      rw [eq];trivial
    rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ norm] at mem
    obtain ⟨v,hv,w,hw,e⟩ := mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hw)
    change v*h^i = z at e
    refine ⟨i,?_⟩
    change fiber (q s) (h^i) = fiber (q s) z
    rw [fiber_eq,← e,mul_inv_cancel_right]
    exact hv
  · intro i j k e
    rw [pow_add,pow_add]
    exact fiber_move _ e

theorem order_of_free (ker : q.ker = C) (x : G) (disj : Subgroup.zpowers x ⊓ C = ⊥) :
    orderOf (q x) = orderOf x := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow,pow_orderOf_eq_one,map_one])
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subgroup.mem_bot.mp
    rw [← disj]
    exact ⟨(Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _,by
      rw [← ker]
      exact MonoidHom.mem_ker.mpr (by rw [map_pow,pow_orderOf_eq_one])⟩

theorem projected_size [Finite H] (ker : q.ker = C)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (eq : orderOf (s:G) = orderOf (t:G)) :
    Nat.card (Cycles (q s)) = Nat.card (Cycles (q t)) := by
  have ord : orderOf (q s) = orderOf (q t) := by
    rw [order_of_free ker _ (free s),order_of_free ker _ (free t),eq]
  apply Nat.eq_of_mul_eq_mul_right (orderOf_pos (q t))
  rw [General.classes_mul_order,← ord,General.classes_mul_order]

end Gillibert.Two
end

section
/-!
A lift of a quotient path through cyclic orbits. Two possible
connections from the last orbit to the first, differing by a
generator, suffice even when neither voltage itself generates.
-/

open scoped Classical
open MulAction
open Gillibert
namespace Gillibert.Two.Layer

variable {V Y G : Type} [Group G] [MulAction G V] {Γ : SimpleGraph V}
    {R : V → V → Prop} {q : V → Y} {a b : V}

def Spanning (q : V → Y) (R : V → V → Prop) (a b : V) : Prop :=
  ∃ l : List Y, l.Nodup ∧ l.IsChain (imageRel q R) ∧
    l.head? = some (q a) ∧ l.getLast? = some (q b) ∧ ∀ x, x ∈ l

theorem lift_chain (stable : Stable G R)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y)
    (l : List Y) (a : V) (ch : (q a :: l).IsChain (imageRel q R)) :
    ∃ r : List V, r.map q = l ∧ (a :: r).IsChain R := by
  induction l generalizing a with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons y l ih =>
    obtain ⟨u,v,hu,hv,e⟩ := (show imageRel q R (q a) y from ch.rel)
    obtain ⟨g,hg⟩ := (fib u a).mp hu
    have eq : q (g • v) = y := ((fib _ _).mpr ⟨g,rfl⟩).symm.trans hv
    have arc : R a (g • v) := hg ▸ stable g e
    obtain ⟨r,m,t⟩ := ih (g • v) (by rw [eq]; exact ch.of_cons)
    exact ⟨g • v :: r,by rw [List.map_cons,eq,m], List.isChain_cons_cons.mpr ⟨arc,t⟩⟩

theorem Spanning.lift (span : Spanning q R a b) (stable : Stable G R)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) :
    ∃ (l : List V) (z : G), (l.map q).Nodup ∧ l.IsChain R ∧
      l.head? = some a ∧ l.getLast? = some (z • b) ∧ ∀ y, y ∈ l.map q := by
  obtain ⟨l,nd,ch,h,t,m⟩ := span
  cases l with
  | nil => simp at h
  | cons y l =>
    simp only [List.head?_cons,Option.some.injEq] at h
    subst y
    obtain ⟨r,eq,c⟩ := lift_chain stable fib l a ch
    rw [← eq,← List.map_cons] at nd t m
    let u := (a :: r).getLast (by simp)
    have hu : (a :: r).getLast? = some u := List.getLast?_eq_some_getLast _
    rw [List.getLast?_map,hu,Option.map_some,Option.some.injEq] at t
    obtain ⟨z,hz⟩ := (fib _ _).mp t.symm
    exact ⟨a :: r,z,nd,c,rfl,hu.trans (congrArg some hz.symm),m⟩

def strips (l : List V) (w : List G) : List V := w.flatMap (fun g => l.map (g • ·))

theorem strip_chain {l : List V} (stable : Stable G R)
    (comm : ∀ g h : G, g*h=h*g)
    (hd : l.head? = some a) (tl : l.getLast? = some b)
    (ch : l.IsChain R) {C : Set G} (link : ∀ g ∈ C, R b (g • a))
    {w : List G} (path : w.IsChain (Core.Step C)) :
    (strips l w).IsChain R := by
  induction w with
  | nil => simp [strips]
  | cons g w ih =>
    change ((l.map (g • ·)) ++ strips l w).IsChain R
    apply List.isChain_append.mpr
    refine ⟨?_,ih path.of_cons,?_⟩
    · rw [List.isChain_map];exact ch.imp (fun {_ _} e => stable g e)
    intro x hx y hy
    cases w with
    | nil => simp [strips] at hy
    | cons h w =>
      have he : (strips l (h :: w)).head? = some (h • a) := by
        rw [strips,List.flatMap_cons,List.head?_append,List.head?_map,hd];rfl
      simp only [List.getLast?_map,tl,Option.map_some,Option.mem_def,Option.some.injEq] at hx
      simp only [he,Option.mem_def,Option.some.injEq] at hy
      subst x y
      obtain ⟨c,hc,rfl⟩ := path.rel
      rw [comm c g,mul_smul]
      exact stable _ (link c hc)

theorem strip_lift [DecidableEq V] (stable : Stable G Γ.Adj)
    (comm : ∀ g h : G, g*h=h*g)
    (free : ∀ g : G, ∀ x : V, g • x = x → g = 1)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) {l : List V}
    (nd : (l.map q).Nodup) (span : ∀ y, y ∈ l.map q)
    (ch : l.IsChain Γ.Adj) (hd : l.head? = some a) (tl : l.getLast? = some b)
    {C : Set G} (link : ∀ g ∈ C, Γ.Adj b (g • a)) (path : Core.Lists C Set.univ) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨w,wd,wc,wm⟩ := path
  have all (v : V) : v ∈ strips l w := by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (span (q v))
    obtain ⟨g,t⟩ := (fib _ _).mp e
    exact List.mem_flatMap.mpr ⟨g,(wm _).mpr trivial,List.mem_map.mpr ⟨x,hx,t⟩⟩
  refine path_of_order _ (List.ne_nil_of_mem (all a)) (strip_chain stable comm hd tl ch link wc) ?_ all
  apply List.nodup_flatMap.mpr
  refine ⟨fun g _ => (nd.of_map _).map (MulAction.injective g),List.Pairwise.imp ?_ wd⟩
  intro g h ne
  apply List.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp hv
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp hw
  have e : (h⁻¹*g) • x = y := by rw [mul_smul,ex,← ey,inv_smul_smul]
  have eq := (List.nodup_map_iff_inj_on (nd.of_map _)).mp nd x hx y hy
    ((fib _ _).mpr ⟨_,e⟩)
  exact ne (inv_mul_eq_one.mp (free _ _ (e.trans eq.symm))).symm

theorem spanning_lift [Finite G] [DecidableEq V] (stable : Stable G Γ.Adj)
    (comm : ∀ g h : G, g*h=h*g)
    (free : ∀ g : G, ∀ x : V, g • x = x → g = 1)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y)
    (edges : ∀ J : Subgroup G, (∀ g : G, Γ.Adj b (g • a) → g ∈ J) → J = ⊤)
    (base : Γ.Adj b a) (span : Spanning q Γ.Adj a b) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,z,nd,ch,hd,tl,m⟩ := span.lift stable fib
  let C := {g : G | Γ.Adj (z • b) (g • a)}
  have ze : z ∈ C := stable z base
  apply strip_lift stable comm free fib nd m ch hd tl (C := C) (fun _ e => e)
  change Core.Lists C (⊤ : Subgroup G)
  refine Core.lists_of_chain _ _ (fun _ _ => trivial) ?_
  intro J lt
  have missing : ∃ t ∈ C, t ∉ J := by
    by_contra! no
    apply lt.ne
    apply edges
    intro g e
    have t : z*g ∈ C := by
      change Γ.Adj (z • b) ((z*g) • a)
      rw [mul_smul]
      exact stable z e
    simpa using J.mul_mem (J.inv_mem (no z ze)) (no _ t)
  obtain ⟨t,ct,out⟩ := missing
  refine ⟨t,ct,out,Subgroup.mem_normalizer_iff.mpr (fun k => ?_)⟩
  rw [comm t k,mul_inv_cancel_right]

end Gillibert.Two.Layer
end

section
/-!
A ladder of bipartite layers with two diagonal matchings. Take both
diagonals at each step, walking the next interval in reverse. This
gives a spanning strip through the quotient layers.
-/

open scoped Classical
namespace Gillibert.Two

variable {V Y G : Type} [Group G] {Γ : SimpleGraph V} {q : V → Y}
    {C : Subgroup G} {h c : G} {n : ℕ} {f : Bool → ℕ → G → V}

def zig (h c : G) : ℕ → G
  | 0 => 1
  | n+1 => (h⁻¹ * zig h c n * h)⁻¹ * c

def shift (h : G) (i : ℕ) (u : G) : G := (h^i)⁻¹*u*h^i

theorem shift_next (h c : G) (i n : ℕ) :
    shift h i (zig h c (n+1)) =
      (shift h (i+1) (zig h c n))⁻¹ * shift h i c := by
  rw [zig,shift,shift,shift,pow_succ']
  group

theorem shift_mem [C.Normal] {u : G} (hu : u ∈ C) (h : G) (i : ℕ) :
    shift h i u ∈ C := by
  simpa [shift] using (Subgroup.Normal.conj_mem (inferInstance : C.Normal) u hu (h^i)⁻¹)

theorem zig_mem [C.Normal] (hc : c ∈ C) (h : G) (n : ℕ) : zig h c n ∈ C := by
  induction n with
  | zero => exact C.one_mem
  | succ n ih =>
    rw [zig]
    exact C.mul_mem (C.inv_mem (by simpa [shift] using shift_mem ih h 1)) hc

structure Ladder (Γ : SimpleGraph V) (q : V → Y) (f : Bool → ℕ → G → V)
    (C : Subgroup G) (h c : G) (n : ℕ) : Prop where
  base (i : ℕ) (u : G) : Γ.Adj (f false i u) (f true i u)
  up (i : ℕ) (u : G) : Γ.Adj (f false i u) (f true (i+1) (shift h i c * u))
  down (i : ℕ) (u : G) : Γ.Adj (f false (i+1) u) (f true i u)
  same (b : Bool) (i : ℕ) (u : G) : u ∈ C → q (f b i u) = q (f b i 1)
  separate (b d : Bool) (i j : ℕ) : i ≤ n → j ≤ n →
    q (f b i 1) = q (f d j 1) → b = d ∧ i = j

theorem Ladder.strip [C.Normal] (lad : Ladder Γ q f C h c n) (hc : c ∈ C)
    (k i : ℕ) (le : i+k ≤ n) {u : G} (hu : u ∈ C) :
    ∃ l : List V, l.IsChain Γ.Adj ∧ l.head? = some (f false i u) ∧
      l.getLast? = some (f true i (shift h i (zig h c k) * u)) ∧ (l.map q).Nodup ∧
      ∀ y, y ∈ l.map q ↔ ∃ b j, i ≤ j ∧ j ≤ i+k ∧ y = q (f b j 1) := by
  induction k generalizing i u with
  | zero =>
    have diff : q (f false i 1) ≠ q (f true i 1) :=
      fun e => Bool.false_ne_true (lad.separate _ _ i i le le e).1
    refine ⟨[f false i u,f true i u],by simp [lad.base],rfl,by simp [zig,shift],?_,?_⟩
    · simp [lad.same _ _ _ hu,diff]
    · intro y
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
        lad.same _ _ _ hu]
      constructor
      · rintro (e|e)
        · exact ⟨false,i,le_rfl,le_rfl,e⟩
        · exact ⟨true,i,le_rfl,le_rfl,e⟩
      · rintro ⟨b,j,hj,hk,e⟩
        have : j = i := by omega
        subst j
        cases b with
        | false => exact Or.inl e
        | true => exact Or.inr e
  | succ k ih =>
    let w := shift h i (zig h c (k+1)) * u
    have hw : w ∈ C := C.mul_mem (shift_mem (zig_mem hc _ _) _ _) hu
    obtain ⟨l,ch,hd,tl,nd,span⟩ := ih (i+1) (by omega) hw
    have endpt : shift h (i+1) (zig h c k) * w = shift h i c * u := by
      unfold w
      rw [shift_next]
      group
    rw [endpt] at tl
    have lt : i ≤ n := by omega
    have out (b : Bool) : q (f b i 1) ∉ l.map q := by
      intro hi
      obtain ⟨d,j,hj,hk,e⟩ := (span _).mp hi
      have := (lad.separate _ _ _ _ lt (by omega) e).2
      omega
    have diff : q (f false i 1) ≠ q (f true i 1) :=
      fun e => Bool.false_ne_true (lad.separate _ _ i i lt lt e).1
    refine ⟨f false i u :: (l.reverse ++ [f true i w]),?_,rfl,?_,?_,?_⟩
    · have r : l.reverse.IsChain Γ.Adj := List.isChain_reverse.mpr
        (ch.imp (fun {_ _} a => a.symm))
      change ([f false i u] ++ l.reverse ++ [f true i w]).IsChain Γ.Adj
      rw [List.append_assoc]
      refine List.isChain_append.mpr ⟨by simp,List.isChain_append.mpr ⟨r,by simp,?_⟩,?_⟩
      · simpa [hd] using lad.down i w
      · simpa [List.head?_append,tl] using lad.up i u
    · change ((f false i u :: l.reverse) ++ [f true i w]).getLast? = _
      rw [List.getLast?_append];rfl
    · rw [List.map_cons,List.map_append,List.map_reverse,List.map_singleton,
        lad.same _ _ _ hu,lad.same _ _ _ hw]
      simp [List.nodup_append,nd,diff,out]
      exact fun a ha e => out true (List.mem_map.mpr ⟨a,ha,e⟩)
    · intro y
      rw [List.map_cons,List.map_append,List.map_reverse,List.map_singleton,
        lad.same _ _ _ hu,lad.same _ _ _ hw]
      simp only [List.mem_cons,List.mem_append,List.mem_reverse,List.not_mem_nil,or_false,span]
      constructor
      · rintro (e|⟨b,j,hj,hk,e⟩|e)
        · exact ⟨false,i,le_rfl,by omega,e⟩
        · exact ⟨b,j,by omega,by omega,e⟩
        · exact ⟨true,i,le_rfl,by omega,e⟩
      · rintro ⟨b,j,hj,hk,e⟩
        by_cases eq : j = i
        · subst j
          cases b with
          | false => exact Or.inl e
          | true => exact Or.inr (Or.inr e)
        · exact Or.inr (Or.inl ⟨b,j,by omega,by omega,e⟩)

end Gillibert.Two
end

section
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b h c : G} {q : G →* H} {n : ℕ}



def post (s t : S) (h : G) (d : Bool) (i : ℕ) (u : G) : Vertex G S :=
  point (if d then t else s) (h^i*u)

theorem Frame.post_order [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (comm : q a*q b = q b*q a)
    (sizes : ∀ u : S, n+1 = Nat.card (Cycles (q u))) (d : Bool) :
    Function.Bijective (fun i : Fin (n+1) =>
      fiber (q ((if d then t else s) : S)) (q ((a*b)^i.val*1))) := by
  cases d
  · change Function.Bijective (fun i : Fin (n+1) => fiber (q s) (q ((a*b)^i.val*1)))
    simpa only [mul_one,map_pow,map_mul] using
      r.rung hc sur comm (sizes s)
  · change Function.Bijective (fun i : Fin (n+1) => fiber (q t) (q ((a*b)^i.val*1)))
    simpa only [mul_one,map_pow,map_mul,comm] using
      r.flip.rung hc sur comm.symm (sizes t)

theorem Frame.ladder [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (comm : q a*q b = q b*q a) (sizes : ∀ u : S, n+1 = Nat.card (Cycles (q u)))
    (eq : c = (a*b)⁻¹*(b*a)) :
    Ladder (gGraph G S) (bundle C) (post s t (a*b)) C (a*b) c n := by
  refine ⟨fun i u => adj_pt s t _ r.ne,?_,?_,?_,?_⟩
  · intro i u
    change (gGraph G S).Adj (point s ((a*b)^i*u))
      (point t ((a*b)^(i+1)*(shift (a*b) i c*u)))
    rw [Core.adj_product,r.left,r.right]
    refine ⟨r.ne,b,Subgroup.mem_zpowers _,a,Subgroup.mem_zpowers _,?_⟩
    change b*a = (a*b)^(i+1)*(shift (a*b) i c*u)*((a*b)^i*u)⁻¹
    rw [shift,eq,pow_succ']
    group
  · intro i u
    apply SimpleGraph.Adj.symm
    change (gGraph G S).Adj (point t ((a*b)^i*u)) (point s ((a*b)^(i+1)*u))
    rw [Core.adj_product,r.left,r.right,pow_succ',mul_assoc (a*b),mul_inv_cancel_right]
    exact ⟨r.ne.symm,a,Subgroup.mem_zpowers _,b,Subgroup.mem_zpowers _,rfl⟩
  · intro d i u hu
    unfold post
    rw [bundle_fiber ker,mul_one,map_mul,MonoidHom.mem_ker.mp (show u ∈ q.ker by
      rw [ker]; exact hu),mul_one]
  · intro d e i j hi hj he
    have same := bundle_tag he
    have de : d = e := by
      cases d <;> cases e <;> simp [r.ne,r.ne.symm] at same ⊢
    subst e
    unfold post at he
    rw [bundle_fiber ker] at he
    exact ⟨rfl,congrArg Fin.val ((r.post_order hc sur comm sizes d).1
      (a₁ := ⟨i,by omega⟩) (a₂ := ⟨j,by omega⟩) he)⟩

theorem Frame.post_cover [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (comm : q a*q b = q b*q a) (sizes : ∀ u : S, n+1 = Nat.card (Cycles (q u)))
    (v : Bundle S C) :
    ∃ d i, 0 ≤ i ∧ i ≤ 0+n ∧ v = bundle C (post s t (a*b) d i 1) := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep v
  obtain ⟨x,hx⟩ := pt_covers w
  have side : ∃ d : Bool, (if d then t else s) = w.1 := by
    rcases r.all w.1 with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  obtain ⟨d,hd⟩ := side
  obtain ⟨i,hi⟩ := (r.post_order hc sur comm sizes d).2
    (fiber (q ((if d then t else s) : S)) (q x))
  refine ⟨d,i,by omega,by omega,?_⟩
  change bundle C w = _
  unfold post
  rw [← hx,← hd,bundle_fiber ker]
  exact hi.symm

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
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b h c w : G} {q : G →* H} {n : ℕ}



def Seam (C : Subgroup G) (a b w : G) : Prop :=
  ∀ J : Subgroup G, J < C → w ∈ J →
    ∃ d ∈ C, d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G) ∧ d ∉ J

theorem Frame.seam [Finite G] [IsMulCommutative C] (r : Frame s t a b)
    (hw : w ∈ C) (ok : Seam C a b w) :
    Core.Lists {z : C | (gGraph G S).Adj (point t w) (z • point s 1)} Set.univ := by
  let D := {z : C | (gGraph G S).Adj (point t w) (z • point s 1)}
  change Core.Lists D (⊤ : Subgroup C)
  refine Core.lists_of_chain _ _ (fun _ _ => trivial) ?_
  intro J lt
  have adj (d : G) (hd : d ∈ C)
      (e : d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G)) :
      (⟨(d*w)⁻¹,C.inv_mem (C.mul_mem hd hw)⟩ : C) ∈ D := by
    change (gGraph G S).Adj (point t w) (point s (1*((d*w)⁻¹)⁻¹))
    rw [one_mul,inv_inv,Core.adj_product,r.left,r.right,mul_inv_cancel_right]
    exact ⟨r.ne.symm,e⟩
  let L := J.map C.subtype
  have strict : L < C := by
    refine lt_of_le_of_ne (fun _ ⟨x,_,e⟩ => e ▸ x.2) ?_
    intro eq
    apply lt.ne
    apply top_unique
    intro x _
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp (show (x:G) ∈ L by rw [eq]; exact x.2)
    exact (show y = x from Subtype.ext ey) ▸ hy
  have miss : ∃ z ∈ D, z ∉ J := by
    by_contra! h
    have incl (d : G) (hd : d ∈ C)
        (e : d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G)) : d*w ∈ L := by
      have g : (d*w)⁻¹ ∈ L := Subgroup.mem_map.mpr ⟨_,h _ (adj _ hd e),rfl⟩
      exact L.inv_mem_iff.mp g
    have lw : w ∈ L := by
      simpa using incl 1 C.one_mem ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,one_mul _⟩
    obtain ⟨u,hu,e,no⟩ := ok L strict lw
    exact no ((L.mul_mem_cancel_right lw).mp (incl u hu e))
  obtain ⟨z,hz,out⟩ := miss
  refine ⟨z,hz,out,Subgroup.mem_normalizer_iff.mpr (fun k => ?_)⟩
  rw [show z*k=k*z from Subtype.ext (setLike_mul_comm z.2 k.2),mul_inv_cancel_right]

theorem Frame.zig_path [Finite G] [Finite H] [C.Normal] [IsMulCommutative C]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (eq : orderOf (s:G) = orderOf (t:G))
    (size : n+1 = Nat.card (Cycles (q s)))
    (cross : c = (a*b)⁻¹*(b*a)) (mem : c ∈ C)
    (ok : Seam C a b (zig (a*b) c n)) : HasPath S := by
  have comm : q a*q b = q b*q a := by
    rw [cross,← ker,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,inv_mul_eq_one] at mem
    exact mem
  have sizes (u : S) : n+1 = Nat.card (Cycles (q u)) := by
    rcases r.all u with h|h
    · exact h ▸ size
    · exact h ▸ size.trans (projected_size ker free eq)
  have lad := r.ladder hc sur ker comm sizes cross
  obtain ⟨l,ch,hd,tl,nd,span⟩ := lad.strip mem n 0 (by omega) C.one_mem
  simp only [post,shift,pow_zero,inv_one,mul_one,one_mul,Bool.false_eq_true,if_false,if_true] at hd tl
  have stable : Layer.Stable C (gGraph G S).Adj :=
    fun z => (Product.incidence_of_pair hc s t r.ne r.all).stable z.1
  exact Layer.strip_lift stable (fun g k => Subtype.ext (setLike_mul_comm g.2 k.2))
    (bundle_free free) (bundle_eq C) nd
    (fun v => (span v).mpr (r.post_cover hc sur ker comm sizes v))
    ch hd tl (fun _ e => e) (r.seam (zig_mem mem _ _) ok)


end Gillibert.Two
end

section
/-!
For a vanishing zigzag voltage, conjugation by h must act either
trivially or by inversion on the cyclic subgroup generated by c.
-/

open scoped Classical
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {C : Subgroup G} {h c : G}

def turn (g : G) : MulAut G := MulAut.conj g⁻¹

theorem turn_def (g x : G) : turn g x = g⁻¹*x*g := by simp [turn]

theorem turn_mem [C.Normal] {x : G} (g : G) (hx : x ∈ C) : turn g x ∈ C :=
  (inferInstance : C.Normal).conj_mem _ hx _

theorem turn_mul (g k x : G) : turn (g*k) x = turn k (turn g x) := by
  simp only [turn_def]
  group

theorem map_zig (q : G →* H) (h c : G) (n : ℕ) :
    q (zig h c n) = zig (q h) (q c) n := by
  induction n with
  | zero => simp [zig]
  | succ n ih => simp only [zig,map_mul,map_inv,ih]

theorem zig_turn (h c : G) (n : ℕ) :
    zig h c (n+1) = (turn h (zig h c n))⁻¹ * c := by rw [zig,turn_def]

theorem zig_ratio [C.Normal] [IsMulCommutative C] (hc : c ∈ C) (h : G) (n : ℕ) :
    zig h c (n+1) * (zig h c n)⁻¹ =
      if n%2 = 0 then turn (h^n) c else (turn (h^n) c)⁻¹ := by
  induction n with
  | zero => simp [zig,turn_def]
  | succ n ih =>
    have step : zig h c (n+1+1) * (zig h c (n+1))⁻¹ =
        (turn h (zig h c (n+1) * (zig h c n)⁻¹))⁻¹ := by
      conv_rhs => rw [setLike_mul_comm (zig_mem hc _ _) (C.inv_mem (zig_mem hc _ _))]
      rw [zig_turn h c (n+1),map_mul,map_inv,zig_turn h c n]
      group
    rw [step,ih,pow_succ,turn_mul]
    by_cases e : n%2 = 0
    · rw [if_pos e,if_neg (show (n+1)%2 ≠ 0 by omega)]
    · rw [if_neg e,if_pos (show (n+1)%2 = 0 by omega),map_inv,inv_inv]

theorem zig_reversed (rev : turn h c = c⁻¹) (n : ℕ) : zig h c n = c^n := by
  induction n with
  | zero => simp [zig]
  | succ n ih => rw [zig_turn,ih,map_pow,rev,inv_pow,inv_inv,pow_succ]

theorem zig_vanish [C.Normal] [IsMulCommutative C] (hc : c ∈ C) {n : ℕ}
    (period : turn (h^(n+1)) c = c) (bad : zig h c n = 1) :
    if n%2 = 0 then turn h c = c else turn h c = c⁻¹ ∧ c^n = 1 := by
  have eq := zig_ratio hc h n
  rw [zig_turn,bad,map_one,inv_one,one_mul,mul_one] at eq
  rw [pow_succ,turn_mul] at period
  split_ifs at eq ⊢ with e
  · exact (congrArg (turn h) eq).trans period
  · have inv : turn h c = c⁻¹ := by
      calc
        _ = turn h (turn (h^n) c)⁻¹ := congrArg (turn h) eq
        _ = _ := by rw [map_inv,period]
    exact ⟨inv,(zig_reversed inv n).symm.trans bad⟩

end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {C : Subgroup G} {a b c : G}

def twist (a b : G) : G := (a*b)⁻¹*(b*a)

theorem map_twist (q : G →* H) (a b : G) : q (twist a b) = twist (q a) (q b) := by
  simp only [twist,map_mul,map_inv]

theorem twist_rev [C.Normal] (e : C = Subgroup.zpowers (twist a b)) :
    C = Subgroup.zpowers (twist a b⁻¹) := by
  have eq : twist a b⁻¹ = (MulAut.conj b).toMonoidHom (twist a b)⁻¹ := by
    change twist a b⁻¹ = b*(twist a b)⁻¹*b⁻¹
    rw [twist,twist]
    group
  rw [eq,← MonoidHom.map_zpowers,Subgroup.zpowers_inv,← e]
  exact (Subgroup.mem_normalizer_iff_map_conj_eq.mp
    (Subgroup.le_normalizer_of_normal (Subgroup.mem_top b))).symm

theorem turn_fixed : turn b c = c ↔ Commute b c := by
  rw [turn_def,mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]
  rfl

theorem turn_period [C.Normal] [IsMulCommutative C] {m : ℕ}
    (mem : twist a b ∈ C) (ab : Commute (a^m) b) (ba : Commute (b^m) a) :
    turn ((a*b)^m) (twist a b) = twist a b := by
  let q := QuotientGroup.mk' C
  have comm : Commute (q a) (q b) := by
    have eq : q (twist a b) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
    rw [map_twist,twist,inv_mul_eq_one] at eq
    exact eq
  have left : Commute (a^m) (twist a b) := by
    have aa := Commute.refl a |>.pow_left m
    exact (aa.mul_right ab).inv_right.mul_right (ab.mul_right aa)
  have right : Commute (b^m) (twist a b) := by
    have bb := Commute.refl b |>.pow_left m
    exact (ba.mul_right bb).inv_right.mul_right (bb.mul_right ba)
  let d := (a^m*b^m)⁻¹*(a*b)^m
  have hd : d ∈ C := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q d = 1
    unfold d
    rw [map_mul,map_inv,map_mul,map_pow,map_pow,map_pow,map_mul,
      comm.mul_pow,inv_mul_cancel]
  have z : Commute d (twist a b) := setLike_mul_comm hd mem
  rw [show (a*b)^m = a^m*b^m*d by unfold d; group,turn_fixed]
  exact (left.mul_left right).mul_left z

theorem turn_double (fixed : turn (b^2) c = c) : turn (b^2) (turn b c) = turn b c := by
  rw [← turn_mul,show b*b^2 = b^2*b from (Commute.refl b).pow_right 2,turn_mul,fixed]

theorem turn_unit [C.Normal] [IsMulCommutative C] (hc : c ∈ C) {n : ℕ}
    (fixed : turn (b^2) c = c) (ord : c^n = 1) (odd : n%2 ≠ 0)
    (norm : (b*c)^(n+1) = b^(n+1)) : turn b c = c⁻¹ := by
  let k := (n+1)/2
  have eq : n+1 = 2*k := by unfold k;omega
  let d := turn b c * c
  have comm : Commute (b^2) d :=
    (turn_fixed.mp (turn_double fixed)).mul_right (turn_fixed.mp fixed)
  have dk : d^k = 1 := by
    rw [eq,pow_mul,pow_mul,show (b*c)^2=b^2*d by unfold d;rw [turn_def,pow_two,pow_two];group,
      comm.mul_pow] at norm
    exact mul_left_cancel (norm.trans (mul_one _).symm)
  have dn : d^n = 1 := by
    have h : Commute (turn b c) c := setLike_mul_comm (turn_mem _ hc) hc
    unfold d
    rw [h.mul_pow,← map_pow,ord,map_one,mul_one]
  have dm : d^(n+1) = 1 := by rw [eq,mul_comm,pow_mul,dk,one_pow]
  rw [pow_succ,dn,one_mul] at dm
  exact eq_inv_of_mul_eq_one_left dm

end Gillibert.Two
end

section
/-!
The two orientations cannot both give trivial voltage unless the
commutator is central. No primality or coprimality is needed.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Subgroup G} {a b c : G}

theorem zig_both [C.Normal] [IsMulCommutative C] {n : ℕ}
    (gen : C = Subgroup.zpowers (twist a b))
    (ab : Commute (a^(n+1)) b) (ba : Commute (b^(n+1)) a)
    (bad : zig (a*b) (twist a b) n = 1)
    (rev : zig (a*b⁻¹) (twist a b⁻¹) n = 1) :
    Commute a (twist a b) ∧ Commute b (twist a b) := by
  let c := twist a b
  let d := twist a b⁻¹
  have hc : c ∈ C := by rw [gen]; exact Subgroup.mem_zpowers _
  have hd : d ∈ C := by rw [twist_rev gen]; exact Subgroup.mem_zpowers _
  have cd : c ∈ Subgroup.zpowers d := by rw [← show C = Subgroup.zpowers d from twist_rev gen]; exact hc
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp cd
  have base := zig_vanish hc (turn_period hc ab ba) bad
  have bp : Commute ((b⁻¹)^(n+1)) a := by rw [inv_pow]; exact ba.inv_left
  have inv := zig_vanish hd (turn_period hd ab.inv_right bp) rev
  have pp : a*b = (a*b⁻¹)*b^2 := by rw [pow_two];group
  by_cases even : n%2 = 0
  · rw [if_pos even] at base inv
    have e : turn (a*b⁻¹) c = c := by rw [← hi,map_zpow,inv]
    have fixed : turn (b^2) c = c := by
      change turn (a*b) c = c at base
      rwa [pp,turn_mul,e] at base
    have ca : Commute (b^(n+1)) c := by
      have bb := Commute.refl b |>.pow_left (n+1)
      exact (ba.mul_right bb).inv_right.mul_right (bb.mul_right ba)
    have cb : Commute b c := by
      have bn : Commute (b^n) c := by
        have h := (turn_fixed.mp fixed).pow_left (n/2)
        rw [← pow_mul,show 2*(n/2)=n by omega] at h
        exact h
      rw [pow_succ] at ca
      simpa using bn.inv_left.mul_left ca
    exact ⟨by simpa using (turn_fixed.mp base).mul_left cb.inv_left,cb⟩
  · rw [if_neg even] at base inv
    have e : turn (a*b⁻¹) c = c⁻¹ := by rw [← hi,map_zpow,inv.1,inv_zpow]
    have fixed : turn (b^2) c = c := by
      have r : turn (a*b) c = c⁻¹ := base.1
      rwa [pp,turn_mul,e,map_inv,inv_inj] at r
    have norm : (b*c)^(n+1) = b^(n+1) := by
      rw [show b*c = turn a b by rw [turn_def]; unfold c twist;group,← map_pow]
      exact (turn_fixed.mpr ba.symm)
    have ib := turn_unit hc fixed base.2 even norm
    have central : Commute a c := by
      apply turn_fixed.mp
      apply (turn b).injective
      rw [← turn_mul,base.1,ib]
    have cm : c^(n+1) = 1 := by
      have power : (a*c⁻¹)^(n+1) = a^(n+1) := by
        rw [show a*c⁻¹ = turn b a by rw [turn_def]; unfold c twist;group,← map_pow]
        exact (turn_fixed.mpr ab.symm)
      rw [central.inv_right.mul_pow,inv_pow] at power
      exact inv_eq_one.mp (mul_left_cancel (power.trans (mul_one _).symm))
    rw [pow_succ,base.2,one_mul] at cm
    change Commute a c ∧ Commute b c
    rw [cm]
    exact ⟨Commute.one_right _,Commute.one_right _⟩

end Gillibert.Two
end

section
/-!
If the commutator subgroup has a single maximal proper subgroup,
a failure of the construction makes its top quotient central.
-/
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H Q : Type} [Group G] [Group H] [Group Q] {S : Set G}
    {C : Subgroup G} {s t : S} {a b w : G} {f : G →* H}

theorem trivial_seam (kill : ∀ J : Subgroup G, J < C → J ≤ f.ker)
    (bad : ¬ Seam C a b w) :
    f w = 1 ∧ ∀ d ∈ C, d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G) →
      f d = 1 := by
  unfold Seam at bad
  push Not at bad
  obtain ⟨J,lt,hw,all⟩ := bad
  exact ⟨MonoidHom.mem_ker.mp (kill _ lt hw),fun d hd h =>
    MonoidHom.mem_ker.mp (kill _ lt (all _ hd h))⟩

theorem Frame.power_falls (r : Frame s t a b) (hc : (gGraph G S).Connected)
    {q : G →* Q} (sur : Function.Surjective q) (comm : q a*q b = q b*q a)
    {m : ℕ} (size : m = Nat.card (Cycles (q s))) :
    q b ^ m ∈ Subgroup.zpowers (q a) := by
  have hn : (Subgroup.zpowers (q a)).Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply r.project hc sur
    · exact Subgroup.le_normalizer (Subgroup.mem_zpowers _)
    · rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
      change Subgroup.zpowers (q b*q a*(q b)⁻¹) = Subgroup.zpowers (q a)
      rw [← comm,mul_inv_cancel_right]
  have eq : Subgroup.zpowers (q s) = Subgroup.zpowers (q a) := by
    rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers,r.left]
  rw [size,Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel
    (Subgroup.zpowers (q s))),← Subgroup.index_eq_card,eq]
  exact Subgroup.pow_index_mem _ _

theorem Frame.halted [Finite G] [C.Normal] [IsMulCommutative C]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (eq : orderOf (s:G) = orderOf (t:G))
    (gen : C = Subgroup.zpowers (twist a b))
    (fsur : Function.Surjective f) (kill : ∀ J : Subgroup G, J < C → J ≤ f.ker)
    (no : ¬ HasPath S) :
    Commute (f a) (f (twist a b)) ∧ Commute (f b) (f (twist a b)) := by
  let q := QuotientGroup.mk' C
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective C
  have ker : q.ker = C := QuotientGroup.ker_mk' _
  obtain ⟨n,size⟩ : ∃ n, n+1 = Nat.card (Cycles (q s)) :=
    ⟨_,Nat.sub_add_cancel Nat.card_pos⟩
  have cp : twist a b ∈ C := by rw [gen]; exact Subgroup.mem_zpowers _
  have cm : twist a b⁻¹ ∈ C := by rw [twist_rev gen]; exact Subgroup.mem_zpowers _
  have p := trivial_seam kill (mt (r.zig_path hc sur ker free eq size rfl cp) no)
  have m := trivial_seam kill (mt (r.rev.zig_path hc sur ker free eq size rfl cm) no)
  have comm : q a*q b = q b*q a := by
    have e : q (twist a b) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact cp)
    rwa [map_twist,twist,inv_mul_eq_one] at e
  have z (x : G) (hx : x ∈ Subgroup.zpowers a)
      (y : G) (hy : y ∈ Subgroup.zpowers b) (e : q x = q y) : f x = f y := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    exact p.2 _ (by rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel])
      ⟨x,hx,y⁻¹,(Subgroup.zpowers b).inv_mem hy,rfl⟩
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (r.power_falls hc sur comm size)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp
    (r.flip.power_falls hc sur comm.symm (size.trans (projected_size ker free eq)))
  have ab : Commute ((f a)^(n+1)) (f b) := by
    have e := z _ ((Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers _) (n+1))
      _ ((Subgroup.zpowers b).zpow_mem (Subgroup.mem_zpowers _) j)
      (by rw [map_pow,map_zpow,hj])
    rw [← map_pow,e,map_zpow]
    exact (Commute.refl _).zpow_left _
  have ba : Commute ((f b)^(n+1)) (f a) := by
    have e := z _ ((Subgroup.zpowers a).zpow_mem (Subgroup.mem_zpowers _) i)
      _ ((Subgroup.zpowers b).pow_mem (Subgroup.mem_zpowers _) (n+1))
      (by rw [map_zpow,map_pow,hi])
    rw [← map_pow,← e,map_zpow]
    exact (Commute.refl _).zpow_left _
  have norm : (Subgroup.zpowers (twist (f a) (f b))).Normal := by
    rw [← map_twist,← MonoidHom.map_zpowers,← gen]
    exact Subgroup.Normal.map inferInstance f fsur
  rw [map_twist]
  refine zig_both (C := Subgroup.zpowers _) rfl ab ba ?_ ?_
  · simpa only [map_zig,map_mul,map_inv,twist] using p.1
  · simpa only [map_zig,map_mul,map_inv,twist] using m.1


end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G}
    {C : Subgroup G} {s t : S} {a b c : G} {f : G →* H} {p n : ℕ}

theorem power_normal [C.Normal] (e : C = Subgroup.zpowers c) (k : ℕ) :
    (Subgroup.zpowers (c^k)).Normal := by
  constructor
  intro u hu g
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hc : MulAut.conj g c ∈ Subgroup.zpowers c := by
    rw [← e]
    exact (inferInstance : C.Normal).conj_mem _ (by rw [e]; exact Subgroup.mem_zpowers _) _
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hc
  change MulAut.conj g ((c^k)^i) ∈ _
  rw [map_zpow,map_pow,← hj,← zpow_natCast (c^j) k,← zpow_mul c j,mul_comm j,zpow_mul c (↑k),zpow_natCast]
  exact ((Subgroup.zpowers (c^k)).zpow_mem ((Subgroup.zpowers (c^k)).zpow_mem
    (Subgroup.mem_zpowers _) j) i)

theorem power_gap [Finite G] (hp : p.Prime) (card : orderOf c = p^n)
    (J : Subgroup G) (lt : J < Subgroup.zpowers c) : J ≤ Subgroup.zpowers (c^p) := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (lt.le hu))
  have div : p ∣ i := by
    by_contra no
    have cop : (orderOf c).Coprime i := by
      rw [card];exact (hp.coprime_iff_not_dvd.mpr no).pow_left _
    have le := Nat.le_of_dvd Nat.card_pos (J.orderOf_dvd_natCard hu)
    rw [cop.orderOf_pow] at le
    have strict := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr lt)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at strict
    change Nat.card J < Nat.card (Subgroup.zpowers c) at strict
    rw [Nat.card_zpowers] at strict
    exact strict.not_ge le
  obtain ⟨k,rfl⟩ := div
  rw [pow_mul]
  exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _

theorem Frame.comm_all (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective f) {u : H} (ha : Commute (f a) u) (hb : Commute (f b) u) (v : H) :
    Commute v u := by
  let L := Subgroup.centralizer ({u} : Set H)
  have eq := r.project hc sur L (Subgroup.mem_centralizer_singleton_iff.mpr ha)
    (Subgroup.mem_centralizer_singleton_iff.mpr hb)
  exact Subgroup.mem_centralizer_singleton_iff.mp (show v ∈ L by rw [eq];trivial)

theorem Frame.comm_mem [C.Normal] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (mem : twist a b ∈ C) (u v : G) : u*v*u⁻¹*v⁻¹ ∈ C := by
  let q := QuotientGroup.mk' C
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective C
  have ab : Commute (q a) (q b) := by
    have e : q (twist a b) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
    rw [map_twist,twist,inv_mul_eq_one] at e
    exact e
  have eq := r.comm_all hc sur (r.comm_all hc sur (Commute.refl _) ab.symm (q v)).symm
    (r.comm_all hc sur ab (Commute.refl _) (q v)).symm (q u)
  apply (QuotientGroup.eq_one_iff _).mp
  change q _ = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,eq.eq,mul_inv_cancel_right,mul_inv_cancel]

theorem Frame.cyclic_normal [C.Normal] [IsCyclic C] (r : Frame s t a b)
    (hc : (gGraph G S).Connected) (mem : twist a b ∈ C)
    (incl : ∀ L : Subgroup G, L.Normal → (∀ u v : G, u*v*u⁻¹*v⁻¹ ∈ L) → C ≤ L) :
    C = Subgroup.zpowers (twist a b) := by
  obtain ⟨d,hd⟩ := IsCyclic.exists_generator (α := C)
  have gen : C = Subgroup.zpowers (d:G) := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr d.2)
    intro x hx
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hd ⟨x,hx⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨i,by
      simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hi⟩
  have norm : (Subgroup.zpowers (twist a b)).Normal := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (gen ▸ mem)
    rw [← hi]
    have nd : (Subgroup.zpowers (d:G)).Normal := gen ▸ (inferInstance : C.Normal)
    constructor
    intro x hx g
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp
      (nd.conj_mem _ (Subgroup.mem_zpowers _) g)
    change MulAut.conj g (((d:G)^i)^j) ∈ _
    rw [map_zpow,map_zpow,MulAut.conj_apply,← hk,← zpow_mul (d:G) k i,mul_comm k,zpow_mul (d:G) i k]
    exact (Subgroup.zpowers _).zpow_mem ((Subgroup.zpowers _).zpow_mem
      (Subgroup.mem_zpowers _) k) j
  exact le_antisymm (incl _ norm (r.comm_mem hc (Subgroup.mem_zpowers _)))
    (Subgroup.zpowers_le.mpr mem)

end Gillibert.Two
end

section
/-!
For p odd an order-p conjugation on a normal cyclic p-group has
a norm whose kernel has exponent dividing p.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Subgroup G} {u b c : G} {p n : ℕ}

theorem turn_fixes [Finite G] [C.Normal] (gen : C = Subgroup.zpowers c)
    (hp : p.Prime) (hb : b^p = 1) (hu : u ∈ C) (ord : u^p = 1) : turn b u = u := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (show u ∈ Subgroup.zpowers c from gen ▸ hu))
  have : (Subgroup.zpowers u).Normal := hj ▸ power_normal gen j
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (turn_mem b (Subgroup.mem_zpowers u)))
  have iter (m : ℕ) : turn (b^m) u = u^(k^m) := by
    induction m with
    | zero => simp [turn_def]
    | succ m ih => rw [pow_succ b,turn_mul,ih,map_pow,← hk,← pow_mul,pow_succ' k]
  have : Fact p.Prime := ⟨hp⟩
  have congr : k^p ≡ k [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.pow_card]
  have e := iter p
  rw [hb,pow_eq_pow_of_modEq congr ord,hk] at e
  simpa [turn_def] using e.symm

def drift (b u : G) (m : ℕ) := (b^m)⁻¹*(b*u)^m

theorem drift_step (b u : G) (m : ℕ) : drift b u (m+1) = turn b (drift b u m)*u := by
  rw [turn_def,drift,drift,pow_succ,pow_succ]
  group

theorem drift_pow [C.Normal] [IsMulCommutative C] (hu : u ∈ C) (b : G) (m k : ℕ) :
    drift b u m ∈ C ∧ drift b (u^k) m = (drift b u m)^k := by
  induction m with
  | zero => simp [drift]
  | succ m ih =>
    have h := turn_mem b ih.1
    have comm : Commute (turn b (drift b u m)) u := setLike_mul_comm h hu
    rw [drift_step,drift_step,ih.2,map_pow,comm.mul_pow]
    exact ⟨C.mul_mem h hu,rfl⟩

theorem drift_central [C.Normal] [IsMulCommutative C] (hu : u ∈ C)
    (fixed : turn b (turn b u*u⁻¹) = turn b u*u⁻¹) (m : ℕ) :
    drift b u m = (turn b u*u⁻¹)^(∑ i ∈ Finset.range m, i) * u^m := by
  let d := turn b u*u⁻¹
  have h : Commute d u := setLike_mul_comm (C.mul_mem (turn_mem b hu) (C.inv_mem hu)) hu
  induction m with
  | zero => simp [drift]
  | succ m ih =>
    have e : (turn b u)^m = d^m*u^m := by rw [← h.mul_pow];simp [d]
    rw [drift_step,ih,map_mul,map_pow,map_pow,fixed,e,Finset.sum_range_succ,pow_add,pow_succ u]
    simp only [d,mul_assoc]

theorem norm_kernel [Finite G] [C.Normal] [IsMulCommutative C]
    (gen : C = Subgroup.zpowers c) (hp : p.Prime) (odd : p ≠ 2)
    (hb : b^p = 1) (hu : u ∈ C) (ord : u^(p^n) = 1)
    (norm : drift b u p = 1) : u^p = 1 := by
  induction n generalizing u with
  | zero => simp at ord; rw [ord,one_pow]
  | succ n ih =>
    rw [pow_succ',pow_mul] at ord
    have sub := ih (C.pow_mem hu p) ord (by rw [(drift_pow hu b p p).2,norm,one_pow])
    let d := turn b u*u⁻¹
    have hd := turn_mem b hu
    have md : d ∈ C := C.mul_mem hd (C.inv_mem hu)
    have dp : d^p = 1 := by
      have h : Commute (turn b u) u⁻¹ := setLike_mul_comm hd (C.inv_mem hu)
      unfold d
      rw [h.mul_pow,← map_pow,turn_fixes gen hp hb (C.pow_mem hu p) sub,inv_pow,mul_inv_cancel]
    have div : p ∣ ∑ i ∈ Finset.range p, i := by
      have pair : p ∣ (∑ i ∈ Finset.range p, i)*2 := by
        rw [Finset.sum_range_id_mul_two]
        exact dvd_mul_right _ _
      exact (hp.dvd_mul.mp pair).resolve_right (fun h => odd ((Nat.prime_dvd_prime_iff_eq
        hp Nat.prime_two).mp h))
    have van : d^(∑ i ∈ Finset.range p, i) = 1 := by
      obtain ⟨k,hk⟩ := div
      rw [hk,pow_mul,dp,one_pow]
    rwa [drift_central hu (turn_fixes gen hp hb md dp),van,one_mul] at norm

end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {a b c u : G} {p n : ℕ}

noncomputable def peak (a : G) (p : ℕ) := a^(orderOf a / p)

omit [Finite G] in
theorem peak_mem (a : G) (p : ℕ) : peak a p ∈ Subgroup.zpowers a :=
  (Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers _) _

theorem peak_order (dvd : p ∣ orderOf a) : orderOf (peak a p) = p :=
  orderOf_pow_orderOf_div (orderOf_pos _).ne' dvd

theorem peak_covers (dvd : p ∣ orderOf a) (hu : u ∈ Subgroup.zpowers a) (ord : u^p = 1) :
    u ∈ Subgroup.zpowers (peak a p) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hu)
  rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one] at ord
  have pos : 0 < p := Nat.pos_of_dvd_of_pos dvd (orderOf_pos _)
  have div : orderOf a / p ∣ i := by
    exact Nat.dvd_of_mul_dvd_mul_right pos (by rwa [Nat.div_mul_cancel dvd])
  obtain ⟨j,rfl⟩ := div
  rw [pow_mul]
  exact (Subgroup.zpowers (peak a p)).pow_mem (Subgroup.mem_zpowers _) _

theorem peak_eq (hu : u ∈ Subgroup.zpowers a) (ord : orderOf u = p) :
    Subgroup.zpowers (peak a p) = Subgroup.zpowers u := by
  have div : p ∣ orderOf a := by
    rw [← ord,← Nat.card_zpowers a]
    exact (Subgroup.zpowers a).orderOf_dvd_natCard hu
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    (peak_covers div hu (by rw [← ord,pow_orderOf_eq_one])))
  rw [Nat.card_zpowers,Nat.card_zpowers,peak_order div,ord]

theorem shared_peak (hp : p.Prime) (card : orderOf c = p^n)
    (hit : Subgroup.zpowers a ⊓ Subgroup.zpowers c ≠ ⊥) :
    p ∣ orderOf a ∧ p ∣ orderOf c ∧
      Subgroup.zpowers (peak a p) = Subgroup.zpowers (peak c p) := by
  obtain ⟨u,hu,ne⟩ := Set.not_subset.mp (show ¬ Subgroup.zpowers a ⊓ Subgroup.zpowers c ≤ ⊥
    from fun h => hit (le_bot_iff.mp h))
  have da := (Subgroup.zpowers a).orderOf_dvd_natCard hu.1
  have dc := (Subgroup.zpowers c).orderOf_dvd_natCard hu.2
  rw [Nat.card_zpowers] at da dc
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (dc.trans (dvd_of_eq card))
  have pos : i ≠ 0 := by
    intro e
    rw [e,pow_zero,orderOf_eq_one_iff] at hi
    exact ne (Subgroup.mem_bot.mpr hi)
  have div : p ∣ orderOf u := by rw [hi];exact dvd_pow_self _ pos
  have ma : peak u p ∈ Subgroup.zpowers a :=
    (Subgroup.zpowers a).pow_mem hu.1 _
  have mc : peak u p ∈ Subgroup.zpowers c :=
    (Subgroup.zpowers c).pow_mem hu.2 _
  exact ⟨div.trans da,div.trans dc,(peak_eq ma (peak_order div)).trans
    (peak_eq mc (peak_order div)).symm⟩

theorem shared_disjoint (hp : p.Prime) (card : orderOf c = p^n)
    (hit : Subgroup.zpowers a ⊓ Subgroup.zpowers c ≠ ⊥)
    (disj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    Subgroup.zpowers b ⊓ Subgroup.zpowers c = ⊥ := by
  by_contra hb
  obtain ⟨_,div,xa⟩ := shared_peak hp card hit
  obtain ⟨_,_,xb⟩ := shared_peak hp card hb
  have mem : peak c p ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b := by
    have le (d : G) (e : Subgroup.zpowers (peak d p) = Subgroup.zpowers (peak c p)) :
        peak c p ∈ Subgroup.zpowers d :=
      (Subgroup.zpowers_le.mpr (peak_mem d p)) (by rw [e];exact Subgroup.mem_zpowers _)
    exact ⟨le a xa,le b xb⟩
  rw [disj,Subgroup.mem_bot] at mem
  exact hp.ne_one ((peak_order div).symm.trans (orderOf_eq_one_iff.mpr mem))

end Gillibert.Two
end

section
/-!
For a norm under an automorphism of prime period, prime factors
strictly below the period cannot occur in the kernel of the norm on
a normal cyclic group.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Subgroup G} {a b c u : G} {p q : ℕ}

def Below (p : ℕ) (u : G) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ orderOf u → q ≤ p

theorem cyclic_sub_normal [Finite G] [C.Normal] (gen : C = Subgroup.zpowers c)
    (hu : u ∈ C) : (Subgroup.zpowers u).Normal := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (show u ∈ Subgroup.zpowers c from gen ▸ hu))
  rw [← show c^i=u from e]
  exact power_normal gen i

theorem turn_power [Finite G] [(Subgroup.zpowers u).Normal] (b : G) :
    ∃ k : ℕ, ∀ i : ℕ, turn (b^i) u = u^(k^i) := by
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (turn_mem b (Subgroup.mem_zpowers u)))
  refine ⟨k,fun i => ?_⟩
  induction i with
  | zero => simp [turn_def]
  | succ i ih => rw [pow_succ b,turn_mul,ih,map_pow,← hk,← pow_mul,pow_succ' k]

theorem smaller_fixed [Finite G] [(Subgroup.zpowers u).Normal]
    (hp : p.Prime) (hq : q.Prime) (lt : q < p) (ord : orderOf u=q)
    (pow : b^p = 1) : turn b u = u := by
  obtain ⟨k,h⟩ := turn_power (u := u) b
  have : Fact q.Prime := ⟨hq⟩
  have v : (k : ZMod q)^p = 1 := by
    have e : u^(k^p)=u^1 := by rw [← h,pow,turn_def,inv_one,one_mul,mul_one,pow_one]
    rw [pow_eq_pow_iff_modEq,ord,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at e
    exact e
  have nz : (k : ZMod q) ≠ 0 := by
    intro eq
    rw [eq,zero_pow hp.ne_zero] at v
    exact zero_ne_one v
  have short : (k : ZMod q)^(q-1)=1 := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ,Nat.sub_add_cancel hq.pos,ZMod.pow_card,one_mul]
  have e := (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr v)
  have one : orderOf (k : ZMod q)=1 := by
    refine e.resolve_right ?_
    intro d
    have div := orderOf_dvd_iff_pow_eq_one.mpr short
    rw [d] at div
    have := Nat.le_of_dvd (show 0<q-1 by have := hq.one_lt;omega) div
    omega
  have eq : u^k=u^1 := by
    rw [pow_eq_pow_iff_modEq,ord,← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    exact orderOf_eq_one_iff.mp one
  simpa only [pow_one] using (h 1).trans (by simpa only [pow_one] using eq : u^(k^1)=u^1)

theorem norm_order [Finite G] [C.Normal] [IsMulCommutative C]
    (gen : C = Subgroup.zpowers c) (hp : p.Prime) (pow : b^p=1)
    (mem : u ∈ C) (low : Below p u) (norm : drift b u p=1) :
    ∃ n : ℕ, orderOf u = p^n := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos u).ne' ?_⟩
  intro q hq div
  by_contra ne
  have lt := lt_of_le_of_ne (low q hq div) ne
  let w := peak u q
  have mw : w ∈ C := C.pow_mem mem _
  have : (Subgroup.zpowers w).Normal := cyclic_sub_normal gen mw
  have ow : orderOf w=q := peak_order div
  have fixed := smaller_fixed hp hq lt ow pow
  have dw : drift b w p=1 := by
    unfold w peak
    rw [(drift_pow mem _ _ _).2,norm,one_pow]
  rw [drift,(turn_fixed.mp fixed).mul_pow,inv_mul_cancel_left] at dw
  have d := orderOf_dvd_iff_pow_eq_one.mpr dw
  rw [ow] at d
  exact ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)

theorem below_norm [Finite G] [C.Normal] [IsMulCommutative C]
    (gen : C = Subgroup.zpowers c) (hp : p.Prime) (odd : p ≠ 2) (pow : b^p=1)
    (mem : u ∈ C) (low : Below p u) (norm : drift b u p=1) : u^p=1 := by
  obtain ⟨n,h⟩ := norm_order gen hp pow mem low norm
  exact norm_kernel gen hp odd pow mem (by rw [← h,pow_orderOf_eq_one]) norm

end Gillibert.Two
end

section
/-! # A pair whose commutator generates the derived subgroup -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {N L : Subgroup G} {x y c : G} {p q n : ℕ}

def bracket (x y : G) := x*y*x⁻¹*y⁻¹

theorem mem (x y : G) : bracket x y ∈ commutator G := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,bracket]
  simp only [map_mul,map_inv]
  rw [mul_comm (Abelianization.of x),mul_inv_cancel_right,mul_inv_cancel]

theorem maps [L.Normal] (x y : G) :
    bracket x y ∈ L ↔ Commute ((QuotientGroup.mk' L) x) ((QuotientGroup.mk' L) y) := by
  rw [← QuotientGroup.eq_one_iff,bracket]
  let f := QuotientGroup.mk' L
  change f (x*y*x⁻¹*y⁻¹) = 1 ↔ f x * f y = f y * f x
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_assoc _ (f x)⁻¹,← mul_inv_rev,mul_inv_eq_one]

theorem all_commute {T : Type} [Group T] (f : G →* T) (gen : Subgroup.closure S = ⊤)
    (u : T) (h : ∀ s : S, Commute (f s) u) (x : G) : Commute (f x) u := by
  let M := (Subgroup.centralizer ({u} : Set T)).comap f
  have le : Subgroup.closure S ≤ M :=
    (Subgroup.closure_le _).mpr (fun s hs => Subgroup.mem_centralizer_singleton_iff.mpr (h ⟨s,hs⟩))
  exact Subgroup.mem_centralizer_singleton_iff.mp
    (Subgroup.mem_comap.mp (le (gen ▸ Subgroup.mem_top x)))

theorem derived [L.Normal] (gen : Subgroup.closure S = ⊤)
    (pairs : ∀ s t : S, bracket (s:G) (t:G) ∈ L) : commutator G ≤ L := by
  rw [commutator_def,Subgroup.commutator_le]
  intro u _ v _
  let f := QuotientGroup.mk' L
  refine (maps u v).mpr (all_commute f gen (f v) ?_ u)
  intro s
  exact (all_commute f gen (f s) (fun t => (maps _ _).mp (pairs t s)) v).symm

variable [Finite G]

omit [Finite G] in
theorem generator [IsCyclic N] : ∃ c : G, N = Subgroup.zpowers c := by
  obtain ⟨d,hd⟩ := IsCyclic.exists_generator (α := N)
  refine ⟨d,le_antisymm ?_ (Subgroup.zpowers_le.mpr d.2)⟩
  intro x hx
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hd ⟨x,hx⟩)
  exact Subgroup.mem_zpowers_iff.mpr ⟨i,by
    simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hi⟩

theorem pair [IsCyclic (commutator G)] (gen : Subgroup.closure S = ⊤)
    (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (non : commutator G ≠ ⊥) :
    ∃ a t : S, commutator G = Subgroup.zpowers (bracket (a:G) (t:G)) := by
  obtain ⟨c,hc⟩ := generator (N := commutator G)
  have size := card
  rw [hc,Nat.card_zpowers] at size
  have div : q ∣ orderOf c := by
    have h : n ≠ 0 := by
      intro e
      rw [e,pow_zero,orderOf_eq_one_iff] at size
      exact non (by rw [hc,size,Subgroup.zpowers_one_eq_bot])
    rw [size]; exact dvd_pow_self q h
  let L := Subgroup.zpowers (c^q)
  have : L.Normal := power_normal hc _
  by_contra! no
  have all : ∀ a t : S, bracket (a:G) (t:G) ∈ L := by
    intro a t
    have incl := Subgroup.zpowers_le.mpr (mem (a:G) (t:G))
    have strict := lt_of_le_of_ne incl (Ne.symm (no a t))
    rw [hc] at strict
    exact power_gap hq size _ strict (Subgroup.mem_zpowers _)
  have cL := derived gen all (show c ∈ commutator G from hc ▸ Subgroup.mem_zpowers _)
  have bound := Nat.le_of_dvd Nat.card_pos (L.orderOf_dvd_natCard cL)
  change orderOf c ≤ Nat.card (Subgroup.zpowers (c^q)) at bound
  rw [Nat.card_zpowers,orderOf_pow',Nat.gcd_eq_right div] at bound
  swap; · exact hq.ne_zero
  exact (Nat.div_lt_self (orderOf_pos _) hq.one_lt).not_ge bound


end
end Gillibert.General.Beam
end

section
/-! # Two short cycle rearrangements detect a nontrivial commutator

For steps X = a b, Y = a² b², Z = a⁻¹ b⁻¹ and V = a³ b³, compare
an uninterrupted run of X's with Y,Z,Y and V,Z,Z,V respectively.
-/
namespace Gillibert.General.Dash
open Gillibert.General.Beam
open scoped Classical
noncomputable section

variable {G : Type} [Group G]

def two (a b : G) := a^2*b^2
def back (a b : G) := a⁻¹*b⁻¹
def three (a b : G) := a^3*b^3

def skip (a b : G) := two a b * back a b * two a b
def stretch (a b : G) := three a b * back a b * back a b * three a b

theorem moved {c : G} (m : c ∈ commutator G) (a : G) :
    MulAut.conj a c ∈ commutator G :=
  (inferInstance : (commutator G).Normal).conj_mem _ m _

theorem exchange [IsMulCommutative (commutator G)] {c : G} (m : c ∈ commutator G) (x a : G) :
    MulAut.conj x (MulAut.conj a c) = MulAut.conj a (MulAut.conj x c) := by
  have e := setLike_mul_comm (mem x⁻¹ a⁻¹) m
  calc
    _ = a*x*(bracket x⁻¹ a⁻¹*c)*(bracket x⁻¹ a⁻¹)⁻¹*(a*x)⁻¹ := by
      simp only [MulAut.conj_apply,bracket];group
    _ = _ := by rw [e];simp only [MulAut.conj_apply,bracket];group

theorem detect [IsMulCommutative (commutator G)] (a b : G)
    (first : skip a b = (a*b)^3) (second : stretch a b = (a*b)^4) : Commute a b := by
  let x := a*b
  let y := two a b
  let z := back a b
  let v := three a b
  let A := MulAut.conj a
  let R := MulAut.conj x
  let c := y*(x^2)⁻¹
  let d := z*x
  let t := v*(x^3)⁻¹
  have cm : c ∈ commutator G := by
    have e : c = A (bracket a b) := by
      unfold c y x two A bracket;simp only [MulAut.conj_apply,pow_succ,pow_zero,one_mul];group
    rw [e];exact moved (mem _ _) _
  have dm : d ∈ commutator G := by
    have e : d = bracket a⁻¹ b⁻¹ := by unfold d z x back bracket;group
    rw [e];exact mem _ _
  have e : t = A c * (c * R c) := by
    unfold t v three c y two A R x
    simp only [MulAut.conj_apply,pow_succ,pow_zero,one_mul];group
  have tm : t ∈ commutator G := by
    rw [e];exact Subgroup.mul_mem _ (moved cm _) (Subgroup.mul_mem _ cm (moved cm _))
  have p := moved (moved dm x) x
  have one : c * (R c) * (R (R d)) = 1 := by
    calc
      _ = c * (R (R d)) * (R c) := by
        rw [mul_assoc,setLike_mul_comm (moved cm x) p,← mul_assoc]
      _ = skip a b * ((a*b)^3)⁻¹ := by
        unfold c d R y z x skip
        simp only [MulAut.conj_apply,pow_succ,pow_zero,one_mul];group
      _ = 1 := by rw [first,mul_inv_cancel]
  have two' : (t * R (R d)) * R (t * R (R d)) = 1 := by
    let u := R (R d)
    have um : u ∈ commutator G := p
    calc
      _ = t * (u * R t) * R u := by rw [map_mul R t (R (R d))];simp only [mul_assoc,u]
      _ = t * R u * u * R t := by
        rw [mul_assoc,setLike_mul_comm (Subgroup.mul_mem _ um (moved tm x)) (moved um x)]
        simp only [mul_assoc,R]
      _ = stretch a b * ((a*b)^4)⁻¹ := by
        unfold u t d R v z x stretch
        simp only [MulAut.conj_apply,pow_succ,pow_zero,one_mul];group
      _ = 1 := by rw [second,mul_inv_cancel]
  have eq : t * R (R d) = A c := by rw [e,mul_assoc,one,mul_one]
  rw [eq,show R (A c) = A (R c) from exchange cm x a,← map_mul] at two'
  have inv : c * R c = 1 := A.injective (two'.trans (map_one A).symm)
  rw [inv,one_mul] at one
  have done : d = 1 := R.injective (R.injective (by rw [one,map_one,map_one]))
  change a*b = b*a
  calc
    _ = b*a*d := by unfold d z x back;group
    _ = _ := by rw [done,mul_one]


end
end Gillibert.General.Dash
end

section
/-! # One of the three quotient cycles has generating voltage -/
namespace Gillibert.General.Dash
open Gillibert.General.Beam Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G V : Type} [Group G] [Group V] {a b c : G} {q n m : ℕ}

theorem maps_two (f : G →* V) (a b : G) : f (two a b) = two (f a) (f b) := by
  rw [two,two,map_mul,map_pow,map_pow]

theorem maps_back (f : G →* V) (a b : G) : f (back a b) = back (f a) (f b) := by
  rw [back,back,map_mul,map_inv,map_inv]

theorem maps_three (f : G →* V) (a b : G) : f (three a b) = three (f a) (f b) := by
  rw [three,three,map_mul,map_pow,map_pow]

theorem maps_skip (f : G →* V) (a b : G) : f (skip a b) = skip (f a) (f b) := by
  rw [skip,skip,map_mul,map_mul,maps_two,maps_back]

theorem maps_stretch (f : G →* V) (a b : G) : f (stretch a b) = stretch (f a) (f b) := by
  rw [stretch,stretch,map_mul,map_mul,map_mul,maps_three,maps_back]

theorem eq_two (co : Commute a b) : two a b = (a*b)^2 := (co.mul_pow _).symm

theorem eq_back (co : Commute a b) : back a b = (a*b)⁻¹ := by rw [back,co.eq,mul_inv_rev]

theorem eq_three (co : Commute a b) : three a b = (a*b)^3 := (co.mul_pow _).symm

theorem eq_skip (co : Commute a b) : skip a b = (a*b)^3 := by
  rw [skip,eq_two co,eq_back co];simp only [pow_succ,pow_zero,one_mul];group

theorem eq_stretch (co : Commute a b) : stretch a b = (a*b)^4 := by
  rw [stretch,eq_three co,eq_back co];simp only [pow_succ,pow_zero,one_mul];group

theorem skip_mem (h : (a*b)^(m+3) ∈ commutator G) :
    (a*b)^m * skip a b ∈ commutator G := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow,map_mul,pow_add] at h
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_pow,map_mul,maps_skip,
    eq_skip (Commute.all _ _)]
  exact h

theorem stretch_mem (h : (a*b)^(m+4) ∈ commutator G) :
    (a*b)^m * stretch a b ∈ commutator G := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow,map_mul,pow_add] at h
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_pow,map_mul,maps_stretch,
    eq_stretch (Commute.all _ _)]
  exact h

variable [Finite G]

theorem gap (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers c) {u : G} (m : u ∈ commutator G)
    (no : ¬ commutator G ≤ Subgroup.zpowers u) : u ∈ Subgroup.zpowers (c^q) := by
  have size : orderOf c = q^n := by rwa [gen,Nat.card_zpowers] at card
  have lt := lt_iff_le_not_ge.mpr ⟨Subgroup.zpowers_le.mpr m,no⟩
  rw [gen] at lt
  exact power_gap hq size _ lt (Subgroup.mem_zpowers _)

theorem missing (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers c) (non : commutator G ≠ ⊥) :
    c ∉ Subgroup.zpowers (c^q) := by
  have size : orderOf c = q^n := by rwa [gen,Nat.card_zpowers] at card
  have pos : n ≠ 0 := by
    intro e
    rw [e,pow_zero,orderOf_eq_one_iff] at size
    exact non (by rw [gen,size,Subgroup.zpowers_one_eq_bot])
  have div : q ∣ orderOf c := by rw [size]; exact dvd_pow_self q pos
  intro hit
  have bound := Nat.le_of_dvd Nat.card_pos ((Subgroup.zpowers (c^q)).orderOf_dvd_natCard hit)
  rw [Nat.card_zpowers,orderOf_pow',Nat.gcd_eq_right div] at bound
  swap; · exact hq.ne_zero
  exact (Nat.div_lt_self (orderOf_pos _) hq.one_lt).not_ge bound

theorem voltage (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (h : (a*b)^(m+4) ∈ commutator G) :
    commutator G ≤ Subgroup.zpowers ((a*b)^(m+4)) ∨
    commutator G ≤ Subgroup.zpowers ((a*b)^(m+1) * skip a b) ∨
    commutator G ≤ Subgroup.zpowers ((a*b)^m * stretch a b) := by
  by_contra! no
  obtain ⟨one,two,three⟩ := no
  have non : commutator G ≠ ⊥ := fun e => one (e ▸ bot_le)
  let L := Subgroup.zpowers (bracket a b ^ q)
  have : L.Normal := power_normal gen _
  let f := QuotientGroup.mk' L
  have : IsCyclic (commutator G) := by rw [gen];infer_instance
  have : IsCyclic (commutator (G ⧸ L)) := by
    have e := map_commutator_eq G f
    rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective L),← commutator_def] at e
    rw [← e]
    exact isCyclic_of_surjective _ (f.subgroupMap_surjective _)
  have base : f ((a*b)^(m+4)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (gap hq card gen h one)
  have one' : f ((a*b)^(m+1) * skip a b) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (gap hq card gen (skip_mem h) two)
  have two' : f ((a*b)^m * stretch a b) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (gap hq card gen (stretch_mem h) three)
  apply missing hq card gen non
  apply (maps (L := L) _ _).mpr
  apply detect
  · have eq := one'.trans base.symm
    rw [show m+4=m+1+3 from rfl, pow_add _ (m+1) 3,map_mul,map_mul] at eq
    have e := mul_left_cancel eq
    rwa [maps_skip,map_pow,map_mul] at e
  have eq := two'.trans base.symm
  rw [pow_add _ m 4,map_mul,map_mul] at eq
  have e := mul_left_cancel eq
  rwa [maps_stretch,map_pow,map_mul] at e


end
end Gillibert.General.Dash
end

section
/-! # The short alternative cycles and their lifts -/
namespace Gillibert.General.Dash
open Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {a b : G} {C : Set G} {m q n : ℕ}

theorem lane_skip (y : two a b ∈ C) (z : back a b ∈ C) :
    Lane C (a*b) 3 (skip a b) := by
  let f : G →* Abelianization G := Abelianization.of
  let w := f (a*b)
  have co : Commute (f a) (f b) := Commute.all _ _
  have yv : f (two a b) = w^2 := by rw [maps_two,eq_two co,← map_mul]
  have zv : f (back a b) = w⁻¹ := by rw [maps_back,eq_back co,← map_mul]
  have sv : f (skip a b) = w^3 := by rw [maps_skip,eq_skip co,← map_mul]
  refine ⟨sv,[1,two a b,back a b * two a b],rfl,?_,?_⟩
  · exact List.isChain_cons_cons.mpr ⟨⟨_,y,(mul_one _).symm⟩,List.isChain_cons_cons.mpr
      ⟨⟨_,z,rfl⟩,List.isChain_cons_cons.mpr ⟨⟨_,y,mul_assoc _ _ _⟩,List.isChain_singleton _⟩⟩⟩
  change ([1,two a b,back a b * two a b].map f).Perm ([0,1,2].map (w^·))
  have undo : w⁻¹ * w^2 = w := by group
  simp only [List.map_cons,List.map_nil,map_mul,map_one,yv,zv,pow_zero,pow_one,undo]
  exact List.Perm.cons _ (List.Perm.swap _ _ _)

theorem lane_stretch (v : three a b ∈ C) (z : back a b ∈ C) :
    Lane C (a*b) 4 (stretch a b) := by
  let f : G →* Abelianization G := Abelianization.of
  let w := f (a*b)
  have co : Commute (f a) (f b) := Commute.all _ _
  have yv : f (three a b) = w^3 := by rw [maps_three,eq_three co,← map_mul]
  have zv : f (back a b) = w⁻¹ := by rw [maps_back,eq_back co,← map_mul]
  have sv : f (stretch a b) = w^4 := by rw [maps_stretch,eq_stretch co,← map_mul]
  refine ⟨sv,[1,three a b,back a b * three a b,back a b * (back a b * three a b)],rfl,?_,?_⟩
  · exact List.isChain_cons_cons.mpr ⟨⟨_,v,(mul_one _).symm⟩,List.isChain_cons_cons.mpr
      ⟨⟨_,z,rfl⟩,List.isChain_cons_cons.mpr ⟨⟨_,z,rfl⟩,List.isChain_cons_cons.mpr
        ⟨⟨_,v,by simp [stretch,mul_assoc]⟩,List.isChain_singleton _⟩⟩⟩⟩
  change ([1,three a b,back a b * three a b,back a b * (back a b * three a b)].map f).Perm
    ([0,1,2,3].map (w^·))
  have two : w⁻¹ * w^3 = w^2 := by group
  have one : w⁻¹ * w^2 = w := by group
  simp only [List.map_cons,List.map_nil,map_mul,map_one,yv,zv,pow_zero,pow_one,two,one]
  exact List.Perm.cons _ (List.reverse_perm [w,w^2,w^3])

theorem long [Finite G] (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (ord : orderOf (Abelianization.of (a*b)) = m+4)
    (x : a*b ∈ C) (y : two a b ∈ C) (z : back a b ∈ C) (v : three a b ∈ C) :
    Lists C (Subgroup.zpowers (a*b) ⊔ commutator G : Subgroup G) := by
  have h : (a*b)^(m+4) ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow,← ord,pow_orderOf_eq_one]
  rcases voltage (m := m) hq card gen h with good|good|good
  · have l := (Lane.one x).run x (m+3)
    rw [← pow_succ] at l
    exact l.lift ord good
  · exact ((lane_skip y z).run x (m+1)).lift ord good
  exact ((lane_stretch v z).run x m).lift ord good


end
end Gillibert.General.Dash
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
/-!
The lifting argument follows D. Witte Morris, "2-generated Cayley digraphs on
nilpotent groups have hamiltonian paths", arXiv:1103.5293v3, Lemmas 2.3 and
2.5 and Proposition 3.1. Our cycles multiply on the left. To obtain the
prime-power step we choose a Sylow subgroup inside the larger normalizer.
-/

open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K H : Subgroup G} {C : Set G}

theorem sylow_outside (strict : H < K) :
    ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G) (x : G), x ∈ P ∧ x ∈ K ∧ x ∉ H := by
  have ne : (H.subgroupOf K).index ≠ 1 :=
    fun e => strict.not_ge (Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp e))
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p K := Classical.choice inferInstance
  have bad : ¬ (Q : Subgroup K) ≤ H.subgroupOf K :=
    fun le => Q.not_dvd_index (dvd.trans (Subgroup.index_dvd_of_le le))
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp bad
  obtain ⟨P,hP⟩ := (Q.isPGroup'.map K.subtype).exists_le_sylow
  exact ⟨p,hp,P,x,hP (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩),x.2,he⟩

omit [Finite G] in
theorem section_pgroup {p : ℕ} {P : Subgroup G} [P.Normal] (gp : IsPGroup p P)
    (hk : H ≤ K) [(H.subgroupOf K).Normal] (le : K ≤ H ⊔ P) :
    IsPGroup p (K ⧸ H.subgroupOf K) := by
  let f := QuotientGroup.mk' (H.subgroupOf K)
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf K) x
  obtain ⟨h,hh,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp (le y.2)
  have zk : z ∈ K := (K.mul_mem_cancel_left (hk hh)).mp (by rw [e]; exact y.2)
  let t : K := ⟨z,zk⟩
  let u : K := ⟨h,hk hh⟩
  have m : y = u*t := Subtype.ext e.symm
  have fu : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hh
  obtain ⟨n,hn⟩ := gp ⟨z,hz⟩
  have ht : t^(p^n) = 1 := Subtype.ext (congrArg P.subtype hn)
  refine ⟨n,?_⟩
  change f y ^ (p^n) = 1
  rw [m,map_mul,fu,one_mul,← map_pow,ht,map_one]

/-- Every generator of H can be taken from an arc subgroup contained in H. -/
def FromArcs (C : Set G) (H : Subgroup G) : Prop :=
  ∀ L : Subgroup G, (∀ g : G, arc C g ≤ H → arc C g ≤ L) → H ≤ L

omit [Finite G] in
theorem FromArcs.sup (h : FromArcs C H) (g : G) : FromArcs C (H ⊔ arc C g) := by
  intro L hL
  exact sup_le (h L (fun x hx => hL x (hx.trans le_sup_left))) (hL g le_sup_right)

theorem FromArcs.outside (h : FromArcs C H) {x : G}
    (outside : x ∉ Subgroup.normalizer (H : Set G)) :
    ∃ g : G, arc C g ≤ H ∧ ¬ arc C (x*g) ≤ H := by
  by_contra! hbad
  have le : H ≤ H.comap (MulAut.conj x).toMonoidHom := by
    refine h _ (fun g hg => arc_le.mpr ?_)
    intro c hc d hd
    change x * (g*(c*d⁻¹)*g⁻¹) * x⁻¹ ∈ H
    simpa [mul_assoc] using arc_le.mp (hbad g hg) c hc d hd
  let f : H → H := fun y => ⟨x*y*x⁻¹,le y.2⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))
  apply outside
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  refine ⟨fun hy => le hy,fun hy => ?_⟩
  obtain ⟨z,e⟩ := Finite.surjective_of_injective inj ⟨_,hy⟩
  have zy : (z:G) = y := mul_left_cancel (mul_right_cancel (congrArg Subtype.val e))
  exact zy ▸ z.2

theorem FromArcs.extend [Group.IsNilpotent G] (h : FromArcs C H) (hn : ¬H.Normal) :
    ∃ (g : G) (K : Subgroup G), H < K ∧ K = H ⊔ arc C g ∧
      ∃ (_ : (H.subgroupOf K).Normal) (p : ℕ), p.Prime ∧ IsPGroup p (K ⧸ H.subgroupOf K) := by
  let N := Subgroup.normalizer (H : Set G)
  have n : N < ⊤ := lt_top_iff_ne_top.mpr (fun e => hn (Subgroup.normalizer_eq_top_iff.mp e))
  obtain ⟨p,hp,P,x,hx,hnn,out⟩ :=
    sylow_outside (Group.normalizerCondition_of_isNilpotent N n)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg,bad⟩ := h.outside out
  let K := H ⊔ arc C (x*g)
  have hk : H < K := lt_of_le_of_ne le_sup_left (fun e => bad (e.symm ▸ le_sup_right))
  have kn : K ≤ N := by
    refine sup_le Subgroup.le_normalizer (arc_le.mpr ?_)
    intro c hc d hd
    have mem : g*(c*d⁻¹)*g⁻¹ ∈ N := Subgroup.le_normalizer (arc_le.mp hg c hc d hd)
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hnn _).mp mem
  have norm : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer kn
  refine ⟨x*g,K,hk,rfl,norm,p,hp,section_pgroup P.isPGroup' hk.le ?_⟩
  let U := H ⊔ (P : Subgroup G)
  have pu : (P : Subgroup G) ≤ U := le_sup_right
  have hu : H ≤ U := le_sup_left
  refine sup_le hu (arc_le.mpr ?_)
  intro c hc d hd
  have u := U.mul_mem (U.mul_mem (pu hx) (hu (arc_le.mp hg c hc d hd))) (U.inv_mem (pu hx))
  simpa [mul_assoc] using u

theorem section_card_lt (hk : H ≤ K) (ne : H ≠ ⊥) :
    Nat.card (K ⧸ H.subgroupOf K) < Nat.card G := by
  have pos : 1 < Nat.card (H.subgroupOf K) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk).toEquiv]
    have lt := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr (bot_lt_iff_ne_bot.mpr ne))
    simpa [← Nat.card_coe_set_eq] using lt
  have bound : Nat.card K ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card
  apply lt_of_lt_of_le _ bound
  rw [← Subgroup.index_eq_card,← (H.subgroupOf K).card_mul_index]
  exact lt_mul_of_one_lt_left (by rw [Subgroup.index_eq_card]; exact Nat.card_pos) pos

end Gillibert.Two
end

section
/-!
Directed Hamilton circuits in p-groups, after D. Witte, JCTB 40 (1986),
107–112, via D. Witte Morris, arXiv:1103.5293v3, Proposition 3.1 and Remark.
-/

open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K H : Subgroup G} {C : Set G}

def SmallPGroups (n : ℕ) : Prop :=
  ∀ (V : Type) [Group V] [Finite V], Nat.card V < n →
    ∀ p : ℕ, p.Prime → IsPGroup p V → EveryCircuit (⊤ : Subgroup V) ⊥

theorem circuit_arc [Group.IsNilpotent G] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C) (ind : SmallPGroups (Nat.card G)) :
    Circuit C ⊤ (arc C 1) := by
  by_contra fail
  let Bad := fun H : Subgroup G => arc C 1 ≤ H ∧ FromArcs C H ∧ ¬ Circuit C ⊤ H
  have b : Bad (arc C 1) := ⟨le_rfl,fun _ h => h 1 le_rfl,fail⟩
  obtain ⟨H,_,⟨le,fr,f⟩,max⟩ := Finite.exists_le_maximal (p := Bad) b
  have nn : ¬ H.Normal := fun _ => f (circuit_normal ne gen le)
  obtain ⟨g,K,lt,e,norm,p,hp,gp⟩ := fr.extend nn
  have cyc : Circuit C ⊤ K := by
    by_contra bad
    exact lt.not_ge (max (y := K) ⟨le.trans lt.le,e.symm ▸ fr.sup g,bad⟩ lt.le)
  have nb : H ≠ ⊥ := fun h => nn (h.symm ▸ Subgroup.normal_bot)
  have small := section_card_lt lt.le nb
  exact f (cyc.lift le_top lt.le (Subgroup.mem_top g) e
    (EveryCircuit.section lt.le (ind _ small p hp gp)))

theorem p_circuit_step {p : ℕ} (hp : p.Prime) (gp : IsPGroup p G)
    (ind : SmallPGroups (Nat.card G)) : EveryCircuit (⊤ : Subgroup G) ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := gp.isNilpotent
  intro C ne _ gen
  rw [bot_sup_eq] at gen
  rcases subsingleton_or_nontrivial G with sub|non
  · obtain ⟨c,hc⟩ := ne
    exact circuit_of_generator hc (fun x => by rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _)
  let family := {D : Set G | D ⊆ C ∧ ⊤ ≤ Subgroup.closure D}
  obtain ⟨D,⟨dc,dg⟩,min⟩ := (Set.toFinite family).exists_minimal
    (show family.Nonempty from ⟨C,Set.Subset.rfl,gen⟩)
  have dn : D.Nonempty := by
    by_contra! h
    rw [h,Subgroup.closure_empty] at dg
    exact top_ne_bot (le_antisymm dg bot_le)
  have ess (d : G) (hd : d ∈ D) : Subgroup.closure (D \ {d}) ≠ ⊤ := by
    intro e
    have le := min (y := D \ {d}) ⟨Set.sdiff_subset.trans dc,e.ge⟩ Set.sdiff_subset
    exact (le hd).2 rfl
  have strict := proper_arc gp dn dg ess
  have lt : Nat.card (arc D 1) < Nat.card G := by
    have h := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr strict)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at h
    exact lt_of_lt_of_eq (show Nat.card (arc D 1) < Nat.card (⊤ : Subgroup G) from h) Subgroup.card_top
  have all : EveryCircuit (arc D 1) ⊥ := by
    have t := ind _ lt p hp (gp.to_subgroup (arc D 1))
    have e : (⊥ : Subgroup G).subgroupOf (arc D 1) = ⊥ :=
      Subgroup.subgroupOf_eq_bot.mpr disjoint_bot_left
    exact EveryCircuit.subgroup (by rw [e]; exact t) bot_le
  have path := circuit_arc dn dg ind
  exact (path.lift le_top bot_le (Subgroup.mem_top 1) (bot_sup_eq _).symm all).mono dc

theorem smaller_p_circuits (n : ℕ) : SmallPGroups n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ lt p hp gp
    exact p_circuit_step hp gp (ih _ lt)

/-- Every nonempty generating set of a finite p-group gives a directed tour. -/
theorem p_circuits {p : ℕ} (hp : p.Prime) (gp : IsPGroup p G) :
    EveryCircuit (⊤ : Subgroup G) ⊥ :=
  p_circuit_step hp gp (smaller_p_circuits _)


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G}

theorem p_subgroup_circuits {p : ℕ} (hp : p.Prime) (gp : IsPGroup p K) :
    EveryCircuit K ⊥ := by
  have e : (⊥ : Subgroup G).subgroupOf K = ⊥ :=
    Subgroup.subgroupOf_eq_bot.mpr disjoint_bot_left
  exact EveryCircuit.subgroup (by rw [e]; exact p_circuits hp gp) bot_le

theorem path_of_p_transversal [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Core.Transversal S K) (s : S)
    {p : ℕ} (hp : p.Prime) (gp : IsPGroup p K) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let C := Core.moves s K
  obtain ⟨t,nt⟩ := exists_ne s
  have ne : C.Nonempty :=
    ⟨1,K.one_mem,t,nt.symm,1,Subgroup.one_mem _,1,Subgroup.one_mem _,one_mul _⟩
  have sub : C ⊆ K := fun _ h => h.1
  have gen : K ≤ ⊥ ⊔ Subgroup.closure C := by
    rw [bot_sup_eq]
    exact Core.moves_generate hc tr s _ ((Subgroup.closure_le _).mpr sub) Subgroup.subset_closure
  obtain ⟨l,nd,ch,m⟩ := (p_subgroup_circuits hp gp C ne sub gen).lists
  exact Core.lift_blocks s tr l nd (ch.imp (fun {_ _} e => Core.move_joins _ e)) m

theorem transversal_of_card
    (card : ∀ s : S, Nat.card K = Nat.card (Cycles (s:G)))
    (disj : ∀ s : S, Disjoint K (Subgroup.zpowers (s:G))) :
    Core.Transversal S K := by
  have uniq (s : S) {x y : G} (hx : x ∈ K) (hy : y ∈ K)
      (e : point s x = point s y) : x = y := by
    have d : y*x⁻¹ ∈ K ⊓ Subgroup.zpowers (s:G) :=
      ⟨K.mul_mem hy (K.inv_mem hx),(pt_eq s _ _).mp e⟩
    rw [disjoint_iff.mp (disj s),Subgroup.mem_bot] at d
    exact (mul_inv_eq_one.mp d).symm
  refine ⟨?_,uniq⟩
  intro s x
  let f : K → Cycles (s:G) := fun y => Quotient.mk _ y.1
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (uniq s a.2 b.2 (congrArg (fun z => (⟨s,z⟩ : Vertex G S)) e))
  obtain ⟨a,ha⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,card s⟩).2 (Quotient.mk _ x)
  exact ⟨a,a.2,congrArg (fun z => (⟨s,z⟩ : Vertex G S)) ha⟩

/-- Prime-power size of each layer suffices when it is coprime to the tag order. -/
theorem path_of_prime_power_classes [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S)) (s : S)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = p^n)
    (cop : ¬ p ∣ orderOf (s:G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  have dvd : p^n ∣ Nat.card G := by
    rw [← General.classes_mul_order (s:G),card]
    exact dvd_mul_right _ _
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime p dvd
  refine path_of_p_transversal hc (transversal_of_card ?_ ?_) s hp (IsPGroup.of_card hK)
  · intro t
    rw [hK,← General.equal_classes vt s t,card]
  · intro t
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hK,Nat.card_zpowers,← General.equal_orders vt s t]
    exact (hp.coprime_iff_not_dvd.mpr cop).pow_left _


end Gillibert.Two
end

section
/-! # The short quotient periods -/
namespace Gillibert.General.Dash
open Gillibert Gillibert.Core Gillibert.General.Beam Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {a b : G} {C : Set G} {m q n : ℕ}

theorem shift (a b : G) : bracket a b = a⁻¹*(two a b*((a*b)^2)⁻¹)*a⁻¹⁻¹ := by
  simp only [bracket,two,pow_two];group

variable [Finite G]

theorem tiny (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (ord : (Abelianization.of (a*b))^2 = 1)
    (x : a*b ∈ C) (y : two a b ∈ C) :
    ∃ c ∈ C, commutator G ≤ Subgroup.zpowers c := by
  by_contra! no
  have non : commutator G ≠ ⊥ := fun e => no _ x (e ▸ bot_le)
  let L := Subgroup.zpowers ((bracket a b)^q)
  have : L.Normal := power_normal gen _
  have xh : (a*b)^2 ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow,ord]
  have x2 : (a*b)^2 ∈ L := by
    refine gap hq card gen xh ?_
    exact fun h => no _ x (h.trans (Subgroup.zpowers_le.mpr
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)))
  have yh : two a b ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,maps_two,eq_two (Commute.all _ _),
      ← map_mul,ord]
  have y2 : two a b ∈ L := gap hq card gen yh (no _ y)
  apply missing hq card gen non
  change bracket a b ∈ L
  rw [shift]
  exact (inferInstance : L.Normal).conj_mem _ (L.mul_mem y2 (L.inv_mem x2)) _

theorem a_power (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (ord : (Abelianization.of (a*b))^(q^m) = 1)
    (x : a*b ∈ C) (y : two a b ∈ C) :
    Lists C (Subgroup.zpowers (a*b) ⊔ commutator G : Subgroup G) := by
  let J := Subgroup.zpowers (a*b) ⊔ commutator G
  let f : G →* Abelianization G := Abelianization.of
  have gp : IsPGroup q J := by
    intro u
    have j : f u ∈ Subgroup.zpowers (f (a*b)) := by
      obtain ⟨v,hv,w,hw,e⟩ := Subgroup.mem_sup_of_normal_right.mp u.2
      have fw : f w = 1 := MonoidHom.mem_ker.mp (by rw [show f.ker = _ from Abelianization.ker_of G];exact hw)
      rw [← e,map_mul f v w,fw,mul_one,← MonoidHom.map_zpowers]
      exact Subgroup.mem_map.mpr ⟨v,hv,rfl⟩
    have up : f u ^ (q^m) = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers j).trans (orderOf_dvd_iff_pow_eq_one.mpr ord))
    have m' : (u:G)^(q^m) ∈ commutator G := by
      rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow];exact up
    refine ⟨m+n,Subtype.ext ?_⟩
    change (u:G)^(q^(m+n))=1
    rw [pow_add,pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (((commutator G).orderOf_dvd_natCard m').trans (dvd_of_eq card))
  let D : Set G := {a*b,two a b}
  have xj : a*b ∈ J := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have shifted : two a b * ((a*b)^2)⁻¹ ∈ commutator G := by
    have h := (inferInstance : (commutator G).Normal).conj_mem _ (mem a b) a
    rw [shift] at h
    simpa [mul_assoc] using h
  have yj : two a b ∈ J := by
    simpa using J.mul_mem (Subgroup.mem_sup_right shifted) (J.pow_mem xj 2)
  have dj : D ⊆ J := Set.insert_subset_iff.mpr ⟨xj,Set.singleton_subset_iff.mpr yj⟩
  have dc : D ⊆ C := Set.insert_subset_iff.mpr ⟨x,Set.singleton_subset_iff.mpr y⟩
  have dg : J ≤ ⊥ ⊔ Subgroup.closure D := by
    let H := Subgroup.closure D
    have xh : a*b ∈ H := Subgroup.subset_closure (by simp [D])
    have yh : two a b ∈ H := Subgroup.subset_closure (by simp [D])
    have co : (Subgroup.zpowers (two a b*((a*b)^2)⁻¹)).Normal := cyclic_sub_normal gen shifted
    have le : Subgroup.zpowers (two a b*((a*b)^2)⁻¹) ≤ H :=
      Subgroup.zpowers_le.mpr (H.mul_mem yh (H.inv_mem (H.pow_mem xh 2)))
    rw [bot_sup_eq]
    refine sup_le (Subgroup.zpowers_le.mpr xh) ?_
    rw [gen]
    apply Subgroup.zpowers_le.mpr
    rw [shift]
    exact le (co.conj_mem _ (Subgroup.mem_zpowers _) _)
  exact ((p_subgroup_circuits hq gp D ⟨_,Set.mem_insert _ _⟩ dj dg).mono dc).lists



end
end Gillibert.General.Dash
end

section
/-! # The commutator is forced by one cyclic move -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {x a b : G} {p j : ℕ}

theorem extract {u : G} (cop : (Nat.card (commutator G)).Coprime p)
    (hu : u ∈ commutator G) (pow : u^p ∈ L) : u ∈ L := by
  have cc := cop.coprime_dvd_left ((commutator G).orderOf_dvd_natCard hu)
  have e : Subgroup.zpowers (u^p) = Subgroup.zpowers u := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)) ?_
    rw [Nat.card_zpowers,Nat.card_zpowers,cc.orderOf_pow]
  exact (Subgroup.zpowers_le.mpr pow) (e ▸ Subgroup.mem_zpowers _)

theorem power_bracket [L.Normal] (cop : (Nat.card (commutator G)).Coprime p)
    (pow : x^p ∈ L) (cx : ∀ u ∈ commutator G, Commute x u)
    (a : G) : bracket a x ∈ L := by
  have co := cx _ (mem a x)
  have eq : bracket a x * x = MulAut.conj a x := by simp [bracket,MulAut.conj_apply]
  apply extract cop (mem a x)
  have h := L.mul_mem ((inferInstance : L.Normal).conj_mem _ pow a) (L.inv_mem pow)
  change MulAut.conj a (x^p)*(x^p)⁻¹ ∈ L at h
  rwa [map_pow,← eq,co.symm.mul_pow,mul_inv_cancel_right] at h

theorem central (cop : (Nat.card (commutator G)).Coprime p)
    (pow : x^p = 1) (cx : ∀ u ∈ commutator G, Commute x u)
    (a : G) : Commute a x := by
  have h := power_bracket (L := ⊥) cop (Subgroup.mem_bot.mpr pow) cx a
  change a*x = x*a
  rw [← mul_inv_eq_one,mul_inv_rev,← mul_assoc]
  exact Subgroup.mem_bot.mp h

theorem grow_power (cop : (Nat.card (commutator G)).Coprime p)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (eq : x = a^j * b⁻¹) (pow : x^p ∈ commutator G)
    (cx : ∀ u ∈ commutator G, Commute x u) :
    commutator G = Subgroup.zpowers (x^p) := by
  let L := Subgroup.zpowers (x^p)
  have : L.Normal := cyclic_sub_normal gen pow
  have h := (maps a x).mp (power_bracket (L := L) cop (Subgroup.mem_zpowers _) cx a)
  let f := QuotientGroup.mk' L
  have ca : Commute (f a) (f b) := by
    have e : f a*f x = f x*f a := h
    rw [eq,map_mul,map_pow,map_inv,← mul_assoc,(Commute.refl (f a)).pow_right j |>.eq,
      mul_assoc,mul_assoc] at e
    have c : Commute (f a) (f b)⁻¹ := mul_left_cancel e
    simpa using c.inv_right
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr pow)
  rw [gen]
  exact Subgroup.zpowers_le.mpr ((maps _ _).mpr ca)


end
end Gillibert.General.Beam
end

section
/-! # Comparing order-p conjugations of a cyclic q-group -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {N : Subgroup G} {a b c u : G} {p q n : ℕ}

theorem roots (hp : p.Prime) (hq : q.Prime) {k l : ℕ}
    (eq : (k : ZMod q)^p = 1) (pwr : (l : ZMod q)^p = 1) (ne : (k : ZMod q) ≠ 1) :
    ∃ i : ℕ, (k : ZMod q)^i = (l : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have kz : (k : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at eq
    exact zero_ne_one eq
  have lz : (l : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at pwr
    exact zero_ne_one pwr
  let x := Units.mk0 _ kz
  let y := Units.mk0 _ lz
  have px : x^p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq)
  have py : y^p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact pwr)
  have ox : orderOf x = p := orderOf_eq_prime px (fun e => ne (congrArg Units.val e))
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have div : p ∣ orderOf z := ox ▸ orderOf_dvd_of_mem_zpowers (hz x)
  have m : y ∈ Subgroup.zpowers x :=
    (peak_eq (hz x) ox) ▸ peak_covers div (hz y) py
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp m)
  exact ⟨i,by simpa [x,y] using congrArg Units.val e⟩

theorem same [Fact p.Prime] [(Subgroup.zpowers u).Normal] (hq : q.Prime)
    (ord : orderOf u = q) (ap : a^p = 1) (bp : b^p = 1)
    (moved : turn a u ≠ u) : ∃ i : ℕ, turn (a^i) u = turn b u := by
  obtain ⟨k,hk⟩ := turn_power (u := u) a
  obtain ⟨l,hl⟩ := turn_power (u := u) b
  have conv (i j : ℕ) : u^i = u^j ↔ (i : ZMod q) = j := by
    rw [pow_eq_pow_iff_modEq,ord,ZMod.natCast_eq_natCast_iff]
  have kp : (k : ZMod q)^p = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one,← conv,← hk,ap];simp [turn_def]
  have lp : (l : ZMod q)^p = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one,← conv,← hl,bp];simp [turn_def]
  have ne : (k : ZMod q) ≠ 1 := by
    intro e
    rw [← Nat.cast_one,← conv] at e
    apply moved
    simpa [e] using hk 1
  obtain ⟨i,hi⟩ := roots (Fact.out : p.Prime) hq kp lp ne
  exact ⟨i,by rw [hk,← pow_one b,hl,pow_one,conv,Nat.cast_pow,hi]⟩

theorem fixed_peak_coprime [N.Normal] [IsMulCommutative N]
    (hq : q.Prime) (cop : q.Coprime p) (gen : N = Subgroup.zpowers c)
    (card : orderOf c = q^n) (power : a^p ∈ N)
    (fix : turn a (peak c q) = peak c q) : turn a c = c := by
  let u := turn a c * c⁻¹
  have cm : c ∈ N := gen ▸ Subgroup.mem_zpowers _
  have um : u ∈ N := N.mul_mem (turn_mem a cm) (N.inv_mem cm)
  have norm : drift a u p = 1 := by
    have e : a*u = MulAut.conj c a := by
      simp [u,turn_def,MulAut.conj_apply]; group
    have cc : Commute c (a^p) := setLike_mul_comm cm power
    rw [drift,e,← map_pow,MulAut.conj_apply,cc.eq,mul_inv_cancel_right,inv_mul_cancel]
  by_contra no
  have non : u ≠ 1 := fun e => no (mul_inv_eq_one.mp e)
  have div : q ∣ orderOf u := by
    obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow hq).mp
      ((orderOf_dvd_of_mem_zpowers (show u ∈ Subgroup.zpowers c from gen ▸ um)).trans
        (dvd_of_eq card))
    have pos : i ≠ 0 := fun h => non (orderOf_eq_one_iff.mp
      (by rw [ei,h,pow_zero]))
    rw [ei]; exact dvd_pow_self q pos
  let w := peak u q
  have wo : orderOf w = q := peak_order div
  have wm : w ∈ N := N.pow_mem um _
  have wc : w ∈ Subgroup.zpowers (peak c q) := by
    rw [peak_eq (show w ∈ Subgroup.zpowers c from gen ▸ wm) wo]
    exact Subgroup.mem_zpowers _
  have aw : Commute a w := by
    obtain ⟨j,e⟩ := Subgroup.mem_zpowers_iff.mp wc
    rw [← e]
    exact (turn_fixed.mp fix).zpow_right _
  have dw : drift a w p = 1 := by
    unfold w peak
    rw [(drift_pow um _ _ _).2,norm,one_pow]
  rw [drift,aw.mul_pow,inv_mul_cancel_left] at dw
  have qd := orderOf_dvd_iff_pow_eq_one.mpr dw
  rw [wo] at qd
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes cop dvd_rfl qd)

theorem fixed_peak [N.Normal] [IsMulCommutative N]
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (gen : N = Subgroup.zpowers c)
    (card : orderOf c = q^n) (power : a^p ∈ N)
    (fix : turn a (peak c q) = peak c q) : turn a c = c := by
  exact fixed_peak_coprime hq ((Nat.coprime_primes hq hp).mpr ne.symm) gen card power fix



end
end Gillibert.General.Beam
end

section
/-! # An alternating product carrying a generator of the derived subgroup -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p q n : ℕ} {a t : S} {c x : G}

structure Seed (a t : S) (x : G) (p : ℕ) : Prop where
  ne : a ≠ t
  force : ¬ Commute (t:G) (a:G)
  prod : x ∈ (Subgroup.zpowers (a:G) : Set G) * (Subgroup.zpowers (t:G) : Set G)
  big : commutator G = Subgroup.zpowers (x^p)

variable [Finite G] [Fact p.Prime] [IsCyclic (commutator G)]

theorem seed (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (hq : q.Prime) (diff : p ≠ q) (card : Nat.card (commutator G) = q^n)
    (non : commutator G ≠ ⊥) : ∃ (a t : S) (x : G), Seed a t x p := by
  obtain ⟨a,t,h⟩ := pair gen hq card non
  have hp := (Fact.out : p.Prime)
  have cop : (Nat.card (commutator G)).Coprime p := by
    rw [card]; exact ((Nat.coprime_primes hq hp).mpr diff.symm).pow_left _
  let c := bracket (a:G) (t:G)
  have nc : ¬ Commute (t:G) (a:G) := by
    intro co
    apply non
    rw [h,bracket,co.symm.eq,mul_inv_cancel_right,mul_inv_cancel,Subgroup.zpowers_one_eq_bot]
  have size : orderOf c = q^n := by rwa [h,Nat.card_zpowers] at card
  have div : q ∣ orderOf c := by
    have pos : n ≠ 0 := by
      intro e
      rw [e,pow_zero,orderOf_eq_one_iff] at size
      exact non (h.trans (by rw [show bracket (a:G) t = 1 from size,Subgroup.zpowers_one_eq_bot]))
    rw [size]; exact dvd_pow_self q pos
  let z := peak c q
  have zm : z ∈ commutator G := (commutator G).pow_mem (mem _ _) _
  have : (Subgroup.zpowers z).Normal := cyclic_sub_normal h zm
  have cp (b : S) : (b:G)^p = 1 := by rw [← ord b,pow_orderOf_eq_one]
  have throughout (y : G) (e : turn y z = z) : ∀ u ∈ commutator G, Commute y u := by
    have fix := fixed_peak hp hq diff h size (powers gen ord y) e
    intro u hu
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (show u ∈ Subgroup.zpowers c from h ▸ hu)
    exact (turn_fixed.mp fix).zpow_right _
  have moved : turn (a:G) z ≠ z :=
    fun e => nc (central cop (cp a) (throughout _ e) t)
  obtain ⟨j,eq⟩ := same hq (peak_order div) (cp a) (cp t) moved
  let x := (a:G)^j * (t:G)⁻¹
  have fix : turn x z = z := by
    rw [show x = _ from rfl,turn_mul,eq,← turn_mul,mul_inv_cancel]
    simp [turn_def,z]
  exact ⟨a,t,x,fun e => nc (e ▸ Commute.refl _),nc,
    ⟨_,Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j,_,
      Subgroup.inv_mem _ (Subgroup.mem_zpowers _),rfl⟩,
    grow_power cop h rfl (powers gen ord x) (throughout _ fix)⟩


end
end Gillibert.General.Beam
end

section
/-! # One move or two moves suffice to seed a directed path -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {K : Subgroup G} {S : Set G} {p : ℕ} {a t b : S} {x : G}

theorem trans (ok : ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K) :
    Transversal S K := by
  have h (s : S) (x : G) : ∃! k : K, point s k = point s x := by
    simp_rw [pt_eq]
    exact Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp (ok s) x
  constructor
  · intro s x
    obtain ⟨k,eq,_⟩ := h s x
    exact ⟨k,k.2,eq⟩
  intro s u v hu hv e
  exact congrArg Subtype.val ((h s v).unique
    (show point s (⟨u,hu⟩ : K) = point s v from e)
    (show point s (⟨v,hv⟩ : K) = point s v from rfl))

theorem Seed.inside (h : Seed a t x p) : commutator G ≤ Subgroup.zpowers x := by
  rw [h.big]
  exact Subgroup.zpowers_le.mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _)

theorem power_of_tag (ord : ∀ s : S, orderOf (s:G) = p) {s : S} {u : G}
    (m : u ∈ Subgroup.zpowers (s:G)) : u^p = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers m).trans (dvd_of_eq (ord s)))

variable [Finite G] [Fact p.Prime]

omit [Finite G] in
theorem outside (cop : (Nat.card (commutator G)).Coprime p)
    (ord : ∀ s : S, orderOf (s:G) = p) (b : S) : (b:G) ∉ commutator G := by
  intro hb
  have d := (commutator G).orderOf_dvd_natCard hb
  rw [ord] at d
  exact (Fact.out : p.Prime).ne_one (Nat.eq_one_of_dvd_coprimes cop d dvd_rfl)

omit [Finite G] in
theorem Seed.aligned (h : Seed a t x p) (cop : (Nat.card (commutator G)).Coprime p)
    (ord : ∀ s : S, orderOf (s:G) = p) (bx : (b:G) ∈ Subgroup.zpowers x) :
    ∃ z ∈ Subgroup.zpowers (b:G), commutator G = Subgroup.zpowers (z⁻¹*x) := by
  let f := QuotientGroup.mk' (commutator G)
  have bn : f b ≠ 1 := fun e => outside cop ord b ((QuotientGroup.eq_one_iff _).mp e)
  have bm : f b ∈ Subgroup.zpowers (f x) := by
    rw [← MonoidHom.map_zpowers]
    exact Subgroup.mem_map.mpr ⟨b,bx,rfl⟩
  have xn : f x ≠ 1 := fun e => bn (by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp bm
    rw [← hi,e,one_zpow])
  have xp : x^p ∈ commutator G := h.big ▸ Subgroup.mem_zpowers _
  have o : orderOf (f x) = p := orderOf_eq_prime
    (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr xp) xn
  have m : f x ∈ Subgroup.zpowers (f b) := by
    rw [Abelian.prime_generator o bm bn]
    exact Subgroup.mem_zpowers _
  rw [← MonoidHom.map_zpowers] at m
  obtain ⟨z,hz,e⟩ := Subgroup.mem_map.mp m
  refine ⟨z,hz,le_antisymm ?_ (Subgroup.zpowers_le.mpr (QuotientGroup.eq.mp e))⟩
  have zc : Commute z x := setLike_mul_comm ((Subgroup.zpowers_le.mpr bx) hz)
    (Subgroup.mem_zpowers _)
  have pow : (z⁻¹*x)^p = x^p := by
    rw [zc.inv_left.mul_pow,inv_pow,power_of_tag ord hz,inv_one,one_mul]
  rw [h.big,← pow]
  exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)

theorem Seed.start (h : Seed a t x p) (cop : (Nat.card (commutator G)).Coprime p)
    (ord : ∀ s : S, orderOf (s:G) = p) (bx : (b:G) ∈ Subgroup.zpowers x)
    (tr : Transversal S K) (sub : commutator G ≤ K) :
    ∃ H : Subgroup G, commutator G ≤ H ∧ H ≤ K ∧ Lists (moves a K) H := by
  obtain ⟨z,hz,eq⟩ := h.aligned cop ord bx
  have cc (u : G) : Commute u (b:G) :=
    central cop (power_of_tag ord (Subgroup.mem_zpowers (b:G)))
      (fun v hv => setLike_mul_comm bx (h.inside hv)) u
  have ab : a ≠ b := fun e => h.force (e ▸ cc t)
  obtain ⟨r,hr,d,hd,rd⟩ := transversal_mul tr a x
  have dm : d ∈ moves a K := by
    obtain ⟨u,hu,v,hv,uv⟩ := h.prod
    change u*v = x at uv
    exact ⟨hd,t,h.ne,r⁻¹*u,(Subgroup.zpowers (a:G)).mul_mem
      (Subgroup.inv_mem _ hr) hu,v,hv,by change r⁻¹*u*v = d; rw [mul_assoc,uv,← rd,inv_mul_cancel_left]⟩
  let e := r⁻¹*z
  have nz : z⁻¹*x ∈ commutator G := eq ▸ Subgroup.mem_zpowers _
  have relation : e⁻¹*d = z⁻¹*x := by rw [← rd];unfold e;group
  have ek : e ∈ K := by
    rw [← relation] at nz
    simpa using K.inv_mem (K.mul_mem (sub nz) (K.inv_mem hd))
  have em : e ∈ moves a K := ⟨ek,b,ab,_,Subgroup.inv_mem _ hr,_,hz,rfl⟩
  have rz : Commute r⁻¹ z := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [← hi]
    exact (cc _).zpow_right i
  have ep : e^p = 1 := by
    unfold e
    rw [rz.mul_pow,inv_pow,power_of_tag ord hr,power_of_tag ord hz,inv_one,one_mul]
  have dj : Disjoint (Subgroup.zpowers e) (commutator G) := by
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rintro u ⟨m,n⟩
    exact extract cop n (Subgroup.mem_bot.mpr (orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers m).trans (orderOf_dvd_iff_pow_eq_one.mpr ep))))
  exact ⟨_,le_sup_right,sup_le (Subgroup.zpowers_le.mpr ek) sub,shift em dm dj
    (by rw [relation,← eq])⟩


end
end Gillibert.General.Beam
end

section
/-! # Prime-order systems with a cyclic derived subgroup of coprime prime-power order -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} [Nontrivial S]
  {p q : ℕ} {a t : S} {x : G}

theorem extend (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (start : ∃ H : Subgroup G, commutator G ≤ H ∧ H ≤ K ∧ Lists (moves a K) H) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨H,d,hk,r⟩ := start
  have sub : moves a K ⊆ K := fun _ h => h.1
  have gen : K ≤ Subgroup.closure (moves a K) :=
    moves_generate hc tr a _ ((Subgroup.closure_le _).mpr sub) Subgroup.subset_closure
  obtain ⟨l,nd,ch,m⟩ := grow sub gen d hk r
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) m

theorem of_seed [Fact p.Prime] (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s:G) = p) (few : Nat.card S ≤ p)
    (cop : (Nat.card (commutator G)).Coprime p) (h : Seed a t x p) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  by_cases out : ∀ s : S, (s:G) ∉ Subgroup.zpowers x
  · obtain ⟨K,xk,ok⟩ := find (generates hc) ord few _ h.inside out
    have m : x ∈ moves a K := ⟨xk (Subgroup.mem_zpowers _),t,h.ne,h.prod⟩
    exact extend (a := a) hc (trans ok) ⟨_,h.inside,xk,cyclic m⟩
  push Not at out
  obtain ⟨b,hb⟩ := out
  obtain ⟨K,dk,ok⟩ := find (generates hc) ord few _ le_rfl (outside cop ord)
  exact extend hc (trans ok) (h.start cop ord hb (trans ok) dk)

theorem cyclic_prime (hc : (gGraph G S).Connected)
    (hp : p.Prime) (hq : q.Prime) (diff : p ≠ q) (ord : ∀ s : S, orderOf (s:G) = p)
    (few : Nat.card S ≤ p) (cyclic : IsCyclic (commutator G))
    (power : IsPGroup q (commutator G)) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n,card⟩ := power.exists_card_eq
  have cop : (Nat.card (commutator G)).Coprime p := by
    rw [card]; exact ((Nat.coprime_primes hq hp).mpr diff.symm).pow_left _
  by_cases ab : commutator G = ⊥
  · obtain ⟨K,_,ok⟩ := find (generates hc) ord few _ le_rfl (outside cop ord)
    have comm := isMulCommutative_iff.mp ((commutator_eq_bot_iff G).mp ab)
    exact path_of_transversal hc (trans ok) (Classical.arbitrary S)
      (fun x _ y _ => comm x y)
  obtain ⟨a,t,x,h⟩ := seed (generates hc) ord hq diff card ab
  exact of_seed hc ord few cop h


end
end Gillibert.General.Beam
end

section
/-! # Aligning two cyclic directions across the complement -/
namespace Gillibert.General.Dash
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {K : Subgroup G} {S : Set G} {s t : S} {a b : G}

theorem axis_mem [K.Normal] (st : s ≠ t)
    (am : a ∈ Subgroup.zpowers (s:G)) (bm : b ∈ Subgroup.zpowers (t:G))
    (h : a*b ∈ K) (i : ℤ) : a^i * b^i ∈ moves s K := by
  let f := QuotientGroup.mk' K
  have inv : f a = (f b)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← map_mul];exact (QuotientGroup.eq_one_iff _).mpr h)
  refine ⟨?_,t,st,_,Subgroup.zpow_mem _ am i,_,Subgroup.zpow_mem _ bm i,rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change f (a^i*b^i) = 1
  rw [map_mul,map_zpow,map_zpow,inv,inv_zpow,inv_mul_cancel]

theorem four_moves [K.Normal] (st : s ≠ t)
    (am : a ∈ Subgroup.zpowers (s:G)) (bm : b ∈ Subgroup.zpowers (t:G))
    (h : a*b ∈ K) :
    a*b ∈ moves s K ∧ two a b ∈ moves s K ∧ back a b ∈ moves s K ∧ three a b ∈ moves s K := by
  have u := axis_mem st am bm h
  exact ⟨by simpa using u 1,by simpa [two] using u 2,
    by simpa [back] using u (-1),by simpa [three] using u 3⟩

variable [Finite G]

theorem normalize [K.Normal]
    (ok : ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K)
    (s t : S) (ord : orderOf (s:G) = orderOf (t:G)) :
    ∃ b : G, b ∈ Subgroup.zpowers (t:G) ∧ (s:G)*b ∈ K ∧
      Subgroup.zpowers b = Subgroup.zpowers (t:G) ∧ orderOf b = orderOf (s:G) := by
  let f := QuotientGroup.mk' K
  have ker : f.ker = K := QuotientGroup.ker_mk' _
  obtain ⟨b,hb,k,hk,e⟩ := transversal_mul (trans ok) t (s:G)⁻¹
  have m : (s:G)*b ∈ K := by
    have eq : (s:G)*b=k⁻¹ := by rw [← inv_inv (s:G),← e];group
    rw [eq]; exact K.inv_mem hk
  have fbe : f b = (f s)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← map_mul];exact (QuotientGroup.eq_one_iff _).mpr m)
  have size := Two.order_of_free ker (s:G) (disjoint_iff.mp (ok s).disjoint)
  have dj := (ok t).disjoint.mono_left (Subgroup.zpowers_le.mpr hb)
  have bo := Two.order_of_free ker b (disjoint_iff.mp dj)
  rw [fbe,orderOf_inv,size] at bo
  refine ⟨b,hb,m,Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hb) ?_,bo.symm⟩
  rw [Nat.card_zpowers,Nat.card_zpowers,← bo,ord]

theorem scale (gen : commutator G = Subgroup.zpowers (bracket (s:G) (t:G)))
    (eq : Subgroup.zpowers b = Subgroup.zpowers (t:G)) :
    commutator G = Subgroup.zpowers (bracket (s:G) b) := by
  let L := Subgroup.zpowers (bracket (s:G) b)
  have : L.Normal := Two.cyclic_sub_normal gen (mem _ _)
  have co := (maps (L := L) (s:G) b).mp (Subgroup.mem_zpowers _)
  have tm : (t:G) ∈ Subgroup.zpowers b := by rw [eq];exact Subgroup.mem_zpowers _
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (mem _ _))
  rw [gen]
  apply Subgroup.zpowers_le.mpr
  apply (maps (L := L) _ _).mpr
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp tm
  rw [← hj,map_zpow]
  exact co.zpow_right j


end
end Gillibert.General.Dash
end

section
/-! # Simultaneous disjointness in a finite abelian group -/
namespace Gillibert.General.Dash
open Gillibert
open scoped Classical Pointwise
noncomputable section

variable {V : Type} [CommGroup V] [Finite V] {a : V} {p r : ℕ}

theorem prime_out (hp : p.Prime) (div : p ∣ (Subgroup.zpowers a).index)
    (ord : orderOf a = r) (ex : ∀ v : V, v^r = 1) :
    p ∣ r ∧ ∃ x : V, x^p = 1 ∧ x ∉ Subgroup.zpowers a := by
  let A := Subgroup.zpowers a
  let f := QuotientGroup.mk' A
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := V ⧸ A) p (hp := ⟨hp⟩) div
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective A z
  have wr : f w^r = 1 := by rw [← map_pow,ex,map_one]
  have dvd : p ∣ r := by rw [← hz];exact orderOf_dvd_iff_pow_eq_one.mpr wr
  have wp : w^p ∈ Subgroup.zpowers a := by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [← hz,QuotientGroup.mk_pow];exact pow_orderOf_eq_one _
  obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr wp)
  have size : 0 < r / p := Nat.div_pos (Nat.le_of_dvd (ord ▸ orderOf_pos _) dvd) hp.pos
  have mult : p ∣ i := by
    have d : orderOf a ∣ i*(r / p) := by
      rw [orderOf_dvd_iff_pow_eq_one,pow_mul,hi,← pow_mul,Nat.mul_div_cancel' dvd,ex]
    exact Nat.dvd_of_mul_dvd_mul_right size (by rw [Nat.mul_div_cancel' dvd]; rwa [ord] at d)
  obtain ⟨j,rfl⟩ := mult
  have x : w * (a^j)⁻¹ ∉ Subgroup.zpowers a := by
    intro m
    have h := (Subgroup.zpowers a).mul_mem m
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j)
    rw [inv_mul_cancel_right] at h
    have e : f w = 1 := (QuotientGroup.eq_one_iff _).mpr h
    exact hp.ne_one (hz.symm.trans (orderOf_eq_one_iff.mpr e))
  exact ⟨dvd,_,by rw [mul_pow,inv_pow,← pow_mul,Nat.mul_comm j,hi,mul_inv_cancel],x⟩

theorem choose_free {I : Type} [Finite I] [Nonempty I] (a : I → V)
    (ord : ∀ i, orderOf (a i) = r) (ex : ∀ v : V, v^r = 1)
    (least : ∀ p : ℕ, p.Prime → p ∣ r → Nat.card I ≤ p) :
    (∀ i, Subgroup.zpowers (a i) = ⊤) ∨
      ∃ w : V, w ≠ 1 ∧ ∀ i, Disjoint (Subgroup.zpowers (a i)) (Subgroup.zpowers w) := by
  by_cases full : ∀ i, Subgroup.zpowers (a i) = ⊤
  · exact Or.inl full
  push Not at full
  obtain ⟨b,hb⟩ := full
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd
    (show (Subgroup.zpowers (a b)).index ≠ 1 from mt Subgroup.index_eq_one.mp hb)
  have : Fact p.Prime := ⟨hp⟩
  let W := (powMonoidHom (α := V) p).ker
  let A : I → Subgroup V := fun i => Subgroup.zpowers (a i)
  have eq (i : I) : (A i).index = (A b).index := by
    have pos : 0 < r := (ord i) ▸ orderOf_pos _
    apply Nat.eq_of_mul_eq_mul_right pos
    have size (i : I) : (A i).index * r = Nat.card V := by
      rw [← ord i,← Nat.card_zpowers]; exact Subgroup.index_mul_card _
    rw [size,size]
  have miss (i : I) : ¬ W ≤ A i := by
    obtain ⟨x,hx,m⟩ := (prime_out hp (show p ∣ (A i).index from (eq i).symm ▸ pd)
      (ord i) ex).2
    exact fun le => m (le hx)
  let _ := Fintype.ofFinite I
  have small := least p hp (prime_out hp pd (ord b) ex).1
  obtain ⟨w,hw,avoid⟩ := ManyPower.outside (D := ⊥) hp
    (fun w h => Subgroup.mem_bot.mpr h) A miss (fun _ => bot_le) Finset.univ
    (by rw [Finset.card_univ,← Nat.card_eq_fintype_card]; exact small)
  have ne : w ≠ 1 := fun e => avoid b (Finset.mem_univ _) (e ▸ (A b).one_mem)
  have wo : orderOf w = p := orderOf_eq_prime hw ne
  refine Or.inr ⟨w,ne,fun i => disjoint_iff.mpr (bot_unique ?_)⟩
  rintro x ⟨m,n⟩
  by_contra no
  have le := Subgroup.zpowers_le.mpr m
  rw [Abelian.prime_generator wo n (fun e => no (Subgroup.mem_bot.mpr e))] at le
  exact avoid i (Finset.mem_univ _) (le (Subgroup.mem_zpowers _))


end
end Gillibert.General.Dash
end

section
/-! # Common complements for a family of freely projected generators -/
namespace Gillibert.General.Dash
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} {r : ℕ}

theorem complement [Nonempty S] (gen : Subgroup.closure S = ⊤)
    (ord : ∀ s : S, orderOf (s:G) = r)
    (least : ∀ p : ℕ, p.Prime → p ∣ r → Nat.card S ≤ p)
    (D : Subgroup G) (nk : commutator G ≤ D)
    (free : ∀ s : S, Disjoint (Subgroup.zpowers (s:G)) D) :
    ∃ K : Subgroup G, D ≤ K ∧ ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K := by
  let Good := fun A : Subgroup G => ∀ s : S, Disjoint (Subgroup.zpowers (s:G)) A
  obtain ⟨K,dk,hk,max⟩ := Finite.exists_le_maximal (p := Good) free
  have n := nk.trans dk
  have : K.Normal := normal n
  let f := QuotientGroup.mk' K
  let _ : CommGroup (G ⧸ K) := { (inferInstance : Group (G ⧸ K)) with
    mul_comm := fun x y => by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective K y
      exact ((maps (L := K) a b).mp (n (mem a b))).eq }
  have ker : f.ker = K := QuotientGroup.ker_mk' _
  have order (s : S) : orderOf (f s) = r :=
    (Two.order_of_free ker (s:G) (disjoint_iff.mp (hk s))).trans (ord s)
  have ex (x : G ⧸ K) : x^r = 1 := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (n (powers gen ord a))
  rcases choose_free (fun s : S => f s) order ex least with full|⟨w,ne,avoid⟩
  · refine ⟨K,dk,fun s => Subgroup.isComplement'_of_card_mul_and_disjoint ?_ (hk s)⟩
    rw [Nat.card_zpowers,ord,← order s,← Nat.card_zpowers,full,Subgroup.card_top]
    exact K.index_mul_card
  have enlarge : Good ((Subgroup.zpowers w).comap f) := by
    intro s
    apply disjoint_iff.mpr
    apply bot_unique
    rintro x ⟨hx,hw⟩
    have m : f x ∈ Subgroup.zpowers (f s) := by
      rw [← MonoidHom.map_zpowers]
      exact Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
    have one : f x = 1 := Subgroup.mem_bot.mp
      ((le_of_eq (disjoint_iff.mp (avoid s))) (show f x ∈ _ ⊓ _ from ⟨m,hw⟩))
    exact (le_of_eq (disjoint_iff.mp (hk s))) ⟨hx,(QuotientGroup.eq_one_iff _).mp one⟩
  have le : K ≤ (Subgroup.zpowers w).comap f := by
    intro x hx
    change f x ∈ Subgroup.zpowers w
    rw [show f x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact Subgroup.one_mem _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K w
  exact (ne ((QuotientGroup.eq_one_iff _).mpr (max enlarge le
    (show f x ∈ Subgroup.zpowers (f x) from Subgroup.mem_zpowers _)))).elim


end
end Gillibert.General.Dash
end

section
/-! # Contracting two coordinates of a nondegenerate alternating form

Write a form as a sum of alternating pairs of linear functionals. An
identity for the trace shows that one pair can be set to zero with the
remaining form still nondegenerate on the smaller space. -/
namespace Gillibert.General.Skew
open Module
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [AddCommGroup E] [Module ℚ E]
    {u v : I → Dual ℚ E}

def form (u v : I → Dual ℚ E) : E →ₗ[ℚ] Dual ℚ E :=
  ∑ i, ((u i).smulRight (v i) - (v i).smulRight (u i))

theorem form_apply (f g : E) :
    form u v f g = ∑ i, (u i f * v i g - v i f * u i g) := by
  simp only [form,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem skew (f g : E) : form u v f g = - form u v g f := by
  rw [form_apply,form_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_self (f : E) : form u v f f = 0 := by
  rw [form_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

def Regular (u v : I → Dual ℚ E) : Prop :=
  ∀ f, (∀ g, form u v f g = 0) → f = 0

structure Pivot (u v : I → Dual ℚ E) (i : I) (a b : E) : Prop where
  left : form u v a = u i
  right : form u v b = v i
  open_pair : u i b ≠ 0

variable {i : I} {a b : E}

theorem Pivot.first (h : Pivot u v i a b) : u i a = 0 := by
  rw [← h.left];exact form_self _

theorem Pivot.second (h : Pivot u v i a b) : v i b = 0 := by
  rw [← h.right];exact form_self _

theorem Pivot.cross (h : Pivot u v i a b) : v i a = -u i b := by
  rw [← h.right,← h.left];exact skew _ _

theorem Pivot.restrict (h : Pivot u v i a b) (reg : Regular u v) (f : E)
    (fu : u i f = 0) (fv : v i f = 0)
    (test : ∀ g, u i g = 0 → v i g = 0 → form u v f g = 0) : f = 0 := by
  apply reg
  intro g
  let x := u i g / u i b
  let y := v i g / u i b
  have ea : form u v f a = 0 := by rw [skew,h.left,fu,neg_zero]
  have eb : form u v f b = 0 := by rw [skew,h.right,fv,neg_zero]
  have one : u i (g - x • b + y • a) = 0 := by
    rw [map_add,map_sub,map_smul,map_smul,h.first,smul_zero,add_zero,smul_eq_mul,
      div_mul_cancel₀ _ h.open_pair,sub_self]
  have two : v i (g - x • b + y • a) = 0 := by
    rw [map_add,map_sub,map_smul,map_smul,h.second,smul_zero,sub_zero,h.cross,
      smul_eq_mul,mul_neg,div_mul_cancel₀ _ h.open_pair,add_neg_cancel]
  have m := test _ one two
  rwa [map_add,map_sub,map_smul,map_smul,ea,eb,smul_zero,smul_zero,add_zero,sub_zero] at m

theorem pivot [FiniteDimensional ℚ E] [Nontrivial E] (reg : Regular u v) :
    ∃ i a b, Pivot u v i a b := by
  have inj : Function.Injective (form u v) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr (fun f h => reg f ?_)
    intro g
    rw [h];rfl
  have sur : Function.Surjective (form u v) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  choose a ha using fun i => sur (u i)
  choose b hb using fun i => sur (v i)
  have decomposition : LinearMap.id (R := ℚ) (M := E) =
      ∑ i, ((u i).smulRight (b i) - (v i).smulRight (a i)) := by
    apply LinearMap.ext
    intro x
    apply inj
    rw [LinearMap.id_apply,LinearMap.sum_apply,map_sum]
    simp only [LinearMap.sub_apply,LinearMap.smulRight_apply,map_sub,map_smul,ha,hb]
    simp only [form,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smulRight_apply]
  have tr := congrArg (LinearMap.trace ℚ E) decomposition
  simp only [LinearMap.trace_id,map_sum,map_sub,LinearMap.trace_smulRight] at tr
  have nz : (∑ i, (u i (b i) - v i (a i))) ≠ 0 := by
    rw [← tr]
    exact_mod_cast (finrank_pos (R := ℚ) (M := E)).ne'
  obtain ⟨i,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  refine ⟨i,a i,b i,ha i,hb i,fun e => ne ?_⟩
  have alt : v i (a i) = -u i (b i) := by rw [← hb,← ha];exact skew _ _
  rw [alt,e,neg_zero,sub_self]



end
end Gillibert.General.Skew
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
/-! # Signals constant on cycles of a permutation -/
namespace Gillibert.General.Skew
open Module Relation Gillibert.Two.Layer Gillibert.General.Rotation
open scoped Classical
noncomputable section

variable {V : Type} {p q h : Equiv.Perm V} {o x y z : V}

def Signals (p : Equiv.Perm V) (o : V) : Submodule ℚ (V → ℚ) where
  carrier := {f | f o = 0 ∧ ∀ x, f (p x) = f x}
  zero_mem' := ⟨rfl,fun _ => rfl⟩
  add_mem' := fun {f g} a b => ⟨by simp [a.1,b.1],fun x => by simp [a.2,b.2]⟩
  smul_mem' := fun r f a => ⟨by simp [a.1],fun x => by simp [a.2]⟩

theorem same (f : Signals p o) (e : EqvGen (arc p) x y) : f.val x = f.val y := by
  induction e with
  | rel x y e => exact (f.property.2 x).symm.trans (congrArg _ e)
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

theorem apart (f : Signals p o) (ne : f.val x ≠ f.val y) : ¬ EqvGen (arc p) x y :=
  fun e => ne (same f e)

theorem one_cycle (h : Subsingleton (Signals p o)) (x y : V) :
    EqvGen (arc p) x y := by
  have all (x : V) : EqvGen (arc p) o x := by
    let f : V → ℚ := fun u => if EqvGen (arc p) o u then 0 else 1
    have m : f ∈ Signals p o := by
      refine ⟨if_pos (.refl _),fun u => ?_⟩
      have e : EqvGen (arc p) o (p u) ↔ EqvGen (arc p) o u :=
        ⟨fun a => .trans _ _ _ a (.symm _ _ (step p u)),fun a => .trans _ _ _ a (step p u)⟩
      simp only [f,e]
    have zero : f x = 0 := congrArg (fun g : Signals p o => g.val x) (h.elim ⟨f,m⟩ 0)
    by_contra no
    simp [f,no] at zero
  exact .trans _ _ _ (.symm _ _ (all x)) (all y)

theorem of_join (f : Signals q o) (le : pairs p ⊆ pairs q) : f.val ∈ Signals p o :=
  ⟨f.property.1,fun u => same f (le (show (p u,u) ∈ pairs p from .symm _ _ (step p u)))⟩

theorem of_swap (f : Signals p o) (eq : f.val x = f.val y) :
    f.val ∈ Signals (p * Equiv.swap x y) o := by
  refine ⟨f.property.1,fun u => ?_⟩
  rw [Equiv.Perm.mul_apply,f.property.2]
  by_cases a : u = x
  · rw [a,Equiv.swap_apply_left,eq]
  by_cases b : u = y
  · rw [b,Equiv.swap_apply_right,eq]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

def edge (p h : Equiv.Perm V) (o x : V) : Dual ℚ (Signals p o) :=
  ((LinearMap.proj x : Dual ℚ (V → ℚ)) - LinearMap.proj (h x)).comp (Signals p o).subtype

theorem edge_apply (f : Signals p o) : edge p h o x f = f.val x - f.val (h x) := rfl

variable [Fintype V]

def clear (p h : Equiv.Perm V) (o : V) : Prop :=
  Regular (edge p h o) (fun x => edge p h o (h x))

def total (h : Equiv.Perm V) (f g : V → ℚ) : ℚ :=
  ∑ x, ((f x - f (h x))*(g (h x) - g (h (h x))) -
    (f (h x) - f (h (h x)))*(g x - g (h x)))

theorem clear_iff : clear p h o ↔
    ∀ f : Signals p o, (∀ g : Signals p o, total h f g = 0) → f = 0 := by
  simp only [clear,Regular,form_apply,edge_apply,total]


end
end Gillibert.General.Skew
end

section
/-! # Joining three cycles across a triangle of switches -/
namespace Gillibert.General.Skew
open Module Relation Gillibert.Two.Layer Gillibert.General.Rotation
open scoped Classical
noncomputable section

variable {V : Type} {p q h : Equiv.Perm V} {o x y z : V} {R : V → V → Prop}

structure Open (p h : Equiv.Perm V) (R : V → V → Prop) : Prop where
  ok (x : V) : R x (p x)
  next (x : V) : ¬ EqvGen (arc p) x (h x) → R x (p (h x))

def slide (p : Equiv.Perm V) (x y z : V) := p * Equiv.swap x y * Equiv.swap y z

structure Join (p : Equiv.Perm V) (x y z : V) : Prop where
  separated : ¬ EqvGen (arc p) x y
  diff : ¬ EqvGen (arc p) y z
  last : ¬ EqvGen (arc p) z x
  more : pairs p ⊂ pairs (slide p x y z)

theorem Join.first (j : Join p x y z) : slide p x y z x = p y := by
  have a : x ≠ y := fun e => j.separated (e ▸ .refl _)
  have b : x ≠ z := fun e => j.last (e ▸ .refl _)
  simp [slide,Equiv.swap_apply_of_ne_of_ne a b]

theorem Join.second (j : Join p x y z) : slide p x y z y = p z := by
  have a : z ≠ x := fun e => j.last (e ▸ .refl _)
  have b : z ≠ y := fun e => j.diff (e ▸ .refl _)
  simp [slide,Equiv.swap_apply_of_ne_of_ne a b]

theorem third (p : Equiv.Perm V) (x y z : V) : slide p x y z z = p x := by simp [slide]

theorem agree (u : V) (a : u ≠ x) (b : u ≠ y) (c : u ≠ z) :
    slide p x y z u = p u := by
  simp [slide,Equiv.swap_apply_of_ne_of_ne b c,Equiv.swap_apply_of_ne_of_ne a b]

theorem Join.close (j : Join p x y z) {u v : V} (e : slide p x y z u = p v) :
    EqvGen (arc (slide p x y z)) u v :=
  .trans _ _ _ (.rel _ _ e) (j.more.1 (show (p v,v) ∈ pairs p from .symm _ _ (step p v)))

theorem Join.open (j : Join p x y z) (m : Open p h R)
    (a : h x = y) (b : h y = z) (c : h z = x) : Open (slide p x y z) h R := by
  constructor
  · intro u
    by_cases ux : u = x
    · rw [ux,j.first,← a]
      exact m.next _ (by rw [a];exact j.separated)
    by_cases uy : u = y
    · rw [uy,j.second,← b]
      exact m.next _ (by rw [b];exact j.diff)
    by_cases uz : u = z
    · rw [uz,third,← c]
      exact m.next _ (by rw [c];exact j.last)
    rw [agree _ ux uy uz]
    exact m.ok _
  intro u ne
  have ux : h u ≠ x := by
    intro e
    have := h.injective (e.trans c.symm)
    exact ne (by rw [e,this];exact j.close (third _ _ _ _))
  have uy : h u ≠ y := by
    intro e
    have := h.injective (e.trans a.symm)
    exact ne (by rw [e,this];exact j.close j.first)
  have uz : h u ≠ z := by
    intro e
    have := h.injective (e.trans b.symm)
    exact ne (by rw [e,this];exact j.close j.second)
  rw [agree _ ux uy uz]
  exact m.next u (fun e => ne (j.more.1 (show (u,h u) ∈ pairs p from e)))

theorem Join.signals (j : Join p x y z) (f : Signals (slide p x y z) o) :
    f.val ∈ Signals p o ∧ f.val x = f.val y ∧ f.val y = f.val z :=
  ⟨of_join f j.more.1,same f (j.close j.first),same f (j.close j.second)⟩

theorem on_slide (f : Signals p o) (a : f.val x = f.val y) (b : f.val y = f.val z) :
    f.val ∈ Signals (slide p x y z) o := of_swap ⟨f.val,of_swap f a⟩ b

variable [Finite V]

theorem join (a b : Signals p o) (ux : a.val x = a.val y)
    (uz : a.val y ≠ a.val z) (vx : b.val x ≠ b.val y) (vz : b.val y = b.val z) :
    Join p x y z := by
  have ne := apart b vx
  have atz := apart (show Signals (p * Equiv.swap x y) o from ⟨a.val,of_swap a ux⟩)
    (x := y) (y := z) uz
  exact ⟨ne,apart a uz,apart b (fun e => vx (e.symm.trans vz.symm)),
    (splice p x y ne).trans (splice _ _ _ atz)⟩


end
end Gillibert.General.Skew
end

section
/-! # A criterion for a spanning directed cycle via skew adjacency -/
namespace Gillibert.General.Skew
open Module Relation Gillibert.Two.Layer Gillibert.General.Rotation
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {p h : Equiv.Perm V} {o : V} {R : V → V → Prop}

theorem advance (three : ∀ x, h (h (h x)) = x) (ok : Open p h R)
    (reg : clear p h o) [Nontrivial (Signals p o)] :
    ∃ q : Equiv.Perm V, pairs p ⊂ pairs q ∧ Open q h R ∧ clear q h o := by
  obtain ⟨x,a,b,hit⟩ := pivot reg
  have j := join (x := x) (y := h x) (z := h (h x)) a b (sub_eq_zero.mp hit.first)
    (fun e => hit.open_pair (neg_eq_zero.mp (hit.cross.symm.trans (sub_eq_zero.mpr e))))
    (fun e => hit.open_pair (sub_eq_zero.mpr e)) (sub_eq_zero.mp hit.second)
  refine ⟨_,j.more,j.open ok rfl rfl (three x),clear_iff.mpr ?_⟩
  intro f hf
  obtain ⟨m,xy,yz⟩ := j.signals f
  let g : Signals p o := ⟨f.val,m⟩
  have gz : g = 0 := by
    refine hit.restrict reg g (sub_eq_zero.mpr xy) (sub_eq_zero.mpr yz) ?_
    intro z zx zy
    rw [form_apply]
    exact hf ⟨z.val,on_slide (x := x) (y := h x) (z := h (h x)) z
      (sub_eq_zero.mp zx) (sub_eq_zero.mp zy)⟩
  exact Subtype.ext (congrArg (fun z : Signals p o => z.val) gz)

theorem switch (three : ∀ x, h (h (h x)) = x) (ok : Open p h R)
    (reg : clear p h o) : Tour R := by
  let F := {q : Equiv.Perm V // Open q h R ∧ clear q h o}
  have : Nonempty F := ⟨p,ok,reg⟩
  obtain ⟨q,best⟩ := Finite.exists_max (fun r : F => (pairs r.val).ncard)
  have ss : Subsingleton (Signals q.val o) := by
    by_contra! h
    obtain ⟨d,more,good,valid⟩ := advance three q.property.1 q.property.2
    exact (best ⟨d,good,valid⟩).not_gt (Set.ncard_lt_ncard more)
  exact ⟨arc q.val,fun x _ e => e ▸ q.property.1.ok x,⟨fun x => ⟨q.val x,rfl⟩,
    fun x => ⟨q.val.symm x,q.val.apply_symm_apply x⟩,one_cycle ss⟩,
    fun {_ _ _} e h => Eq.trans (Eq.symm e) h⟩


end
end Gillibert.General.Skew
end

section
/-! # The kernel criterion for two permutations of order three -/
namespace Gillibert.General.Skew
open Module Relation Gillibert.Two.Layer Gillibert.General.Rotation
open scoped Classical
noncomputable section

variable {V : Type} {p h : Equiv.Perm V} {o : V} {R : V → V → Prop}

def around (p : Equiv.Perm V) (f : V → ℚ) (x : V) := f x + f (p x) + f (p (p x))
def diff (h : Equiv.Perm V) (f : V → ℚ) (x : V) := f (h (h x)) - f (h x)

theorem around_fixed (three : ∀ x, p (p (p x)) = x) (f : V → ℚ) (x : V) :
    around p f (p x) = around p f x := by simp only [around,three];ring

variable [Fintype V]

theorem sum_around (p : Equiv.Perm V) (f : V → ℚ) :
    ∑ x, around p f x = 3 * ∑ x, f x := by
  have one := Equiv.sum_comp p f
  have two := Equiv.sum_comp p (fun x => f (p x))
  simp only [around,Finset.sum_add_distrib]
  rw [two,one];ring

theorem adjoint (three : ∀ x, p (p (p x)) = x) (f g : V → ℚ) :
    ∑ x, f x * around p g x = ∑ x, around p f x * g x := by
  have first := sum_around p (fun x => f x * around p g x)
  have last := sum_around p (fun x => around p f x * g x)
  apply mul_left_cancel₀ (show (3:ℚ) ≠ 0 by decide)
  rw [← first,← last]
  apply Finset.sum_congr rfl
  intro x _
  change f x * around p g x + f (p x) * around p g (p x) +
    f (p (p x)) * around p g (p (p x)) = around p f x * g x +
      around p f (p x) * g (p x) + around p f (p (p x)) * g (p (p x))
  simp only [around,three]
  ring

theorem total_eq (three : ∀ x, h (h (h x)) = x) (f g : V → ℚ) :
    total h f g = 3 * ∑ x, diff h f x * g x := by
  rw [← sum_around h (fun x => diff h f x * g x)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [around,diff,three]
  ring

theorem annihilator (three : ∀ x, h (h (h x)) = x)
    (period : ∀ x, p (p (p x)) = x)
    (f : Signals p o) (hf : ∀ g : Signals p o, total h f g = 0) (x : V) :
    around p (diff h f) x = 0 := by
  let g : V → ℚ := fun y => if y = x then 1 else 0
  let k := around p g
  let z : Signals p o := ⟨fun y => k y - k o,sub_self _,
    fun y => congrArg (· - k o) (around_fixed period g y)⟩
  have test : total h f k = 0 := by
    rw [← hf z]
    apply Finset.sum_congr rfl
    intro y _
    simp only [z]
    ring
  rw [total_eq three] at test
  have eq := (mul_eq_zero.mp test).resolve_left (by decide)
  change ∑ y, diff h f y * around p g y = 0 at eq
  rw [adjoint period] at eq
  simpa [g] using eq

theorem kernel (o : V) (three : ∀ x, h (h (h x)) = x)
    (period : ∀ x, p (p (p x)) = x) (ok : Open p h R)
    (nondeg : ∀ f : V → ℚ, (∀ x, f (p x) = f x) →
      (∀ x, around p (diff h f) x = 0) → ∀ x y, f x = f y) :
    Tour R := by
  apply switch (o := o) three ok
  apply clear_iff.mpr
  intro f hf
  exact Subtype.ext (funext fun x => (nondeg _ f.property.2
    (annihilator three period f hf) x o).trans f.property.1)


end
end Gillibert.General.Skew
end

section
/-! # Finite differences along a single cyclic subgroup -/
namespace Gillibert.General.Skew
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {a b c : G} {f : G → ℚ}

def fixed (f : G → ℚ) : Subgroup G where
  carrier := {a | ∀ x, f (a*x) = f x}
  one_mem' := fun x => by rw [one_mul]
  mul_mem' := fun {a b} h k x => by rw [mul_assoc,h,k]
  inv_mem' := fun {a} h x => by rw [← h (a⁻¹*x),mul_inv_cancel_left]

def delta (a : G) (f : G → ℚ) (x : G) := f (a*x) - f x

theorem delta_pow (h : a ∈ fixed (delta a f)) (x : G) (n : ℕ) :
    f (a^n*x) = f x + n * delta a f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : delta a f (a^n*x) = delta a f x := (fixed (delta a f)).pow_mem h n x
    unfold delta at *
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    linarith

variable [Finite G]

theorem delta_fixed (h : a ∈ fixed (delta a f)) : a ∈ fixed f := by
  intro x
  have e := delta_pow h x (orderOf a)
  rw [pow_orderOf_eq_one,one_mul] at e
  have z : ((orderOf a : ℕ) : ℚ) * delta a f x = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by exact_mod_cast (orderOf_pos a).ne'))

omit [Finite G] in
theorem delta_three (abc : a*b*c = 1) (bc : Commute b c) (x : G) :
    delta c (delta b (delta a f)) x =
      f (a*x) + f (b*x) + f (c*x) - f (a⁻¹*x) - f (b⁻¹*x) - f (c⁻¹*x) := by
  have ca : a*c = b⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_assoc,bc.symm.eq,← mul_assoc,abc])
  have ba : a*b = c⁻¹ := eq_inv_of_mul_eq_one_left abc
  have cb : b*c = a⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← mul_assoc,abc])
  unfold delta
  simp only [← mul_assoc,mul_inv_cancel,one_mul,ca,ba,cb]
  ring

theorem fixed_three (abc : a*b*c=1)
    (ab : Subgroup.zpowers a = Subgroup.zpowers b)
    (bc : Subgroup.zpowers b = Subgroup.zpowers c)
    (eq : ∀ x, f (a*x) + f (b*x) + f (c*x) - f (a⁻¹*x) - f (b⁻¹*x) - f (c⁻¹*x) = 0) :
    a ∈ fixed f := by
  have cp : Commute b c := setLike_mul_comm (Subgroup.mem_zpowers b)
    (show c ∈ Subgroup.zpowers b by rw [bc];exact Subgroup.mem_zpowers _)
  have m : c ∈ fixed (delta b (delta a f)) :=
    fun x => sub_eq_zero.mp ((delta_three abc cp x).trans (eq x))
  have n : b ∈ fixed (delta a f) := by
    apply delta_fixed
    rw [← Subgroup.zpowers_le,bc,Subgroup.zpowers_le]
    exact m
  apply delta_fixed
  rw [← Subgroup.zpowers_le,ab,Subgroup.zpowers_le]
  exact n


end
end Gillibert.General.Skew
end

section
/-! # A directed cycle for two moves with a cyclic normal subgroup -/
namespace Gillibert.General.Skew
open Gillibert.Two.Layer
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {x a : G} {R : G → G → Prop}

theorem square_inv (p : x^3 = 1) : x*x = x⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_two,← pow_succ,p])

theorem conjugate [(Subgroup.zpowers a).Normal] (x : G) :
    Subgroup.zpowers (x*a*x⁻¹) = Subgroup.zpowers a := by
  apply le_antisymm (Subgroup.zpowers_le.mpr
    ((inferInstance : (Subgroup.zpowers a).Normal).conj_mem _ (Subgroup.mem_zpowers _) _))
  apply Subgroup.zpowers_le.mpr
  have m := (inferInstance : (Subgroup.zpowers a).Normal).conj_mem _
    (Subgroup.mem_zpowers a) x⁻¹
  obtain ⟨i,e⟩ := Subgroup.mem_zpowers_iff.mp m
  refine Subgroup.mem_zpowers_iff.mpr ⟨i,?_⟩
  change (MulAut.conj x a)^i = a
  rw [← map_zpow,e,MulAut.conj_apply]
  group

theorem formula (p : x^3 = 1) (k : (x*a)^3 = 1)
    (f : G → ℚ) (fx : ∀ g, f (x*g) = f g)
    (h : ∀ g, around (Equiv.mulLeft x) (diff (Equiv.mulLeft (x*a)) f) g = 0)
    (g : G) :
    f ((x*a*x⁻¹)*g) + f ((x⁻¹*a*x)*g) + f (a*g) -
    f ((x*a*x⁻¹)⁻¹*g) - f ((x⁻¹*a*x)⁻¹*g) - f (a⁻¹*g) = 0 := by
  have iv (u : G) : f (x⁻¹*u) = f u := by rw [← fx (x⁻¹*u),mul_inv_cancel_left]
  have one (u : G) : diff (Equiv.mulLeft (x*a)) f u =
      f ((x*a*x⁻¹)⁻¹*u) - f (a*u) := by
    change f (x*a*(x*a*u)) - f (x*a*u) = _
    rw [← mul_assoc,square_inv k,mul_assoc x a u,fx]
    have eq : (x*a*x⁻¹)⁻¹*u = x*((x*a)⁻¹*u) := by group
    rw [eq,fx]
  have e := h g
  unfold around at e
  simp only [one,show ∀ u, Equiv.mulLeft x u = x*u from fun _ => rfl] at e
  have l : f ((x*a*x⁻¹)⁻¹*(x*g)) = f (a⁻¹*g) := by
    rw [show (x*a*x⁻¹)⁻¹*(x*g) = x*(a⁻¹*g) by group,fx]
  have m : f (a*(x*g)) = f ((x⁻¹*a*x)*g) := by
    rw [show (x⁻¹*a*x)*g = x⁻¹*(a*(x*g)) by group,iv]
  have n : f ((x*a*x⁻¹)⁻¹*(x*(x*g))) = f ((x⁻¹*a*x)⁻¹*g) := by
    rw [show (x*a*x⁻¹)⁻¹*(x*(x*g)) = x*(a⁻¹*(x*g)) by group,fx,
      show (x⁻¹*a*x)⁻¹*g = x⁻¹*(a⁻¹*(x*g)) by group,iv]
  have j : f (a*(x*(x*g))) = f ((x*a*x⁻¹)*g) := by
    rw [← mul_assoc x x g,square_inv p,show (x*a*x⁻¹)*g = x*(a*(x⁻¹*g)) by group,fx]
  rw [l,m,n,j] at e
  linarith

variable [Finite G]

theorem cyclic [(Subgroup.zpowers a).Normal]
    (p : x^3 = 1) (k : (x*a)^3 = 1)
    (gen : Subgroup.zpowers x ⊔ Subgroup.zpowers a = ⊤)
    (left : ∀ g, R g (x*g)) (right : ∀ g, R g (x*(x*a*g))) : Tour R := by
  let _ := Fintype.ofFinite G
  have three (d : G) (hd : d^3 = 1) (g : G) : d*(d*(d*g)) = g := by
    rw [← mul_assoc d d (d*g),square_inv hd,inv_mul_cancel_left]
  apply kernel (p := Equiv.mulLeft x) (h := Equiv.mulLeft (x*a)) 1
    (three _ k) (three _ p) ⟨left,fun g _ => right g⟩
  intro f fx h
  have inv : x⁻¹*x⁻¹ = x := by rw [← mul_inv_rev,square_inv p,inv_inv]
  have prod : (x*a*x⁻¹)*(x⁻¹*a*x)*a = 1 := by
    rw [show (x*a*x⁻¹)*(x⁻¹*a*x)*a = x*a*(x⁻¹*x⁻¹)*a*(x*a) by group,
      inv,show x*a*x*a*(x*a) = (x*a)^3 by simp only [pow_succ,pow_zero,one_mul,mul_assoc],k]
  have fc := fixed_three prod ((conjugate x).trans
    (show Subgroup.zpowers (x⁻¹*a*x) = Subgroup.zpowers a by simpa using conjugate (a := a) x⁻¹).symm)
    (by simpa using conjugate (a := a) x⁻¹) (formula p k f fx h)
  have full : ⊤ ≤ fixed f := by
    rw [← gen,← conjugate (a := a) x]
    exact sup_le (Subgroup.zpowers_le.mpr fx) (Subgroup.zpowers_le.mpr fc)
  intro u v
  have e : f ((u*v⁻¹)*v) = f v := full (Subgroup.mem_top _) v
  rwa [inv_mul_cancel_right] at e


end
end Gillibert.General.Skew
end

section
/-! # A directed path inside the subgroup generated by two steps -/
namespace Gillibert.General.Skew
open Gillibert.Core Gillibert.Two Gillibert.Two.Layer
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {x y : G} {C : Set G} {J : Subgroup G}

theorem powers {x z : J} : z ∈ Subgroup.zpowers x ↔ z.val ∈ Subgroup.zpowers x.val := by
  simp only [Subgroup.mem_zpowers_iff,Subtype.ext_iff,Subgroup.coe_zpow]

theorem on_subgroup {x : J} (h : (Subgroup.zpowers x.val).Normal) :
    (Subgroup.zpowers x).Normal := by
  constructor
  intro u hu v
  exact powers.mpr (h.conj_mem u.val (powers.mp hu) v.val)

theorem generate {x a : J} [(Subgroup.zpowers a.val).Normal]
    (eq : J = Subgroup.zpowers x.val ⊔ Subgroup.zpowers a.val) :
    Subgroup.zpowers x ⊔ Subgroup.zpowers a = ⊤ := by
  apply top_unique
  intro z _
  have m : z.val ∈ Subgroup.zpowers x.val ⊔ Subgroup.zpowers a.val := eq ▸ z.2
  obtain ⟨u,hu,v,hv,e⟩ := Subgroup.mem_sup_of_normal_right.mp m
  let i : J := ⟨u,by rw [eq];exact Subgroup.mem_sup_left hu⟩
  let j : J := ⟨v,by rw [eq];exact Subgroup.mem_sup_right hv⟩
  have prod : i*j=z := Subtype.ext e
  rw [← prod]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (powers.mpr hu))
    (Subgroup.mem_sup_right (powers.mpr hv))

variable [Finite G]

theorem cycle_lists (tour : Tour (fun a b : J => Step C a.val b.val)) : Lists C J := by
  obtain ⟨f,arcs,sur⟩ := tour.permutation 1
  let e := fun i : ℕ => f^[i] 1
  have bij := orbit_bijective e sur (fun i j k h => by
    unfold e at *
    rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply,h]) rfl
  refine ⟨(List.range (Nat.card J)).map (fun i => (e i).val),?_,?_,?_⟩
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj eq
    exact congrArg Fin.val (bij.1 (a₁ := ⟨i,List.mem_range.mp hi⟩)
      (a₂ := ⟨j,List.mem_range.mp hj⟩) (Subtype.ext eq))
  · rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i _
    change Step C (f^[i] 1).val (f^[i+1] 1).val
    rw [Function.iterate_succ_apply']
    exact arcs _
  intro v
  rw [List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).2
  intro hv
  obtain ⟨i,hi⟩ := bij.2 ⟨v,hv⟩
  exact ⟨i,List.mem_range.mpr i.isLt,congrArg Subtype.val hi⟩

theorem lists (p : x^3 = 1) (k : (x*(x*y))^3 = 1)
    (norm : (Subgroup.zpowers (x*y)).Normal) (left : x ∈ C) (right : y ∈ C) :
    Lists C (Subgroup.zpowers x ⊔ Subgroup.zpowers (x*y) : Subgroup G) := by
  let J := Subgroup.zpowers x ⊔ Subgroup.zpowers (x*y)
  let u : J := ⟨x,Subgroup.mem_sup_left (Subgroup.mem_zpowers _)⟩
  let v : J := ⟨x*y,Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
  have : (Subgroup.zpowers v).Normal := on_subgroup norm
  have gen : Subgroup.zpowers u ⊔ Subgroup.zpowers v = ⊤ := generate rfl
  refine cycle_lists (cyclic (x := u) (a := v) (Subtype.ext p) (Subtype.ext k) gen
    (fun g => ⟨x,left,rfl⟩) (fun g => ⟨y,right,?_⟩))
  change x*(x*(x*y)*g.val) = y * g.val
  rw [← mul_assoc,← mul_assoc x x (x*y),← mul_assoc (x*x) x y,← pow_two,← pow_succ,p,one_mul]


end
end Gillibert.General.Skew
end

section
/-! # The obstruction of quotient period three

Either the first move generates a subgroup containing the commutator
subgroup or it acts without fixed points on that subgroup. In the latter
case both permutations in the skew adjacency criterion have order three. -/
namespace Gillibert.General.Dash
open Gillibert.Core Gillibert.Two Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {a b c x u : G} {q n : ℕ} {C : Set G}

theorem no_fixed (hq : q.Prime) (ne : q ≠ 3)
    (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers c)
    (xm : x^3 ∈ commutator G) (non : ¬ Commute x c)
    (um : u ∈ commutator G) (co : Commute x u) : u = 1 := by
  have : IsMulCommutative (commutator G) := by rw [gen];infer_instance
  by_contra hu
  have size : orderOf c = q^n := by rwa [gen,Nat.card_zpowers] at card
  have hit : Subgroup.zpowers u ⊓ Subgroup.zpowers c ≠ ⊥ := by
    intro e
    have m : u ∈ Subgroup.zpowers u ⊓ Subgroup.zpowers c :=
      ⟨Subgroup.mem_zpowers _,gen ▸ um⟩
    exact hu (Subgroup.mem_bot.mp (e ▸ m))
  obtain ⟨_,_,eq⟩ := shared_peak hq size hit
  apply non
  apply turn_fixed.mp
  apply fixed_peak Nat.prime_three hq ne.symm gen size xm
  apply turn_fixed.mpr
  have m : peak c q ∈ Subgroup.zpowers u :=
    (Subgroup.zpowers_le.mpr (peak_mem u q)) (by rw [eq];exact Subgroup.mem_zpowers _)
  obtain ⟨i,e⟩ := Subgroup.mem_zpowers_iff.mp m
  rw [← e]
  exact co.zpow_right _

theorem cube (hq : q.Prime) (ne : q ≠ 3)
    (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (p : (Abelianization.of (a*b))^3 = 1)
    (left : a*b ∈ C) (right : back a b ∈ C) :
    commutator G ≤ Subgroup.zpowers (a*b) ∨
    Lists C (Subgroup.zpowers (a*b) ⊔ commutator G : Subgroup G) := by
  by_cases big : commutator G ≤ Subgroup.zpowers (a*b)
  · exact Or.inl big
  let c := bracket a b
  let x := a*b
  have : IsMulCommutative (commutator G) := by rw [gen];infer_instance
  have cm : c ∈ commutator G := mem a b
  have xm : x^3 ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
    exact p
  have non : ¬ Commute x c := by
    intro e
    let L := Subgroup.zpowers (x^3)
    have : L.Normal := cyclic_sub_normal gen xm
    have cop : (Nat.card (commutator G)).Coprime 3 := by
      rw [card];exact ((Nat.coprime_primes hq Nat.prime_three).mpr ne).pow_left _
    have cx (w : G) (hw : w ∈ commutator G) : Commute x w := by
      rw [gen] at hw
      obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hw
      rw [← hi];exact e.zpow_right _
    have m := L.inv_mem (power_bracket cop (Subgroup.mem_zpowers _) cx b)
    have eq : (bracket b x)⁻¹ = bracket a b := by unfold bracket x;group
    rw [eq] at m
    apply big
    rw [gen]
    exact (Subgroup.zpowers_le.mpr m).trans
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
  have x3 : x^3 = 1 :=
    no_fixed hq ne card gen xm non xm ((Commute.refl _).pow_right _)
  have xc : (x*c)^3 ∈ commutator G := by
    have m : Abelianization.of c = 1 := MonoidHom.mem_ker.mp (by
      rw [Abelianization.ker_of];exact cm)
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow,map_mul,m,mul_one]
    exact p
  have both : Commute x ((x*c)^3) := by
    have one : Commute c ((x*c)^3) := setLike_mul_comm cm xc
    have two := ((Commute.refl (x*c)).pow_right 3).mul_left one.inv_left
    simpa [mul_assoc] using two
  have xc3 := no_fixed hq ne card gen xm non xc both
  have eq : a*b*back a b = c := by unfold back c bracket;group
  have norm : (Subgroup.zpowers (a*b*back a b)).Normal := by
    rw [eq,show c = bracket a b from rfl,← gen];infer_instance
  right
  rw [gen,← show a*b*back a b = bracket a b from eq]
  exact Skew.lists x3 (by rw [eq];exact xc3) norm left right


end
end Gillibert.General.Dash
end

section
/-! # Directed paths for metabelian groups using a common complement -/
namespace Gillibert.General.Dash
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} {s t : S} {a b : G}
  {q r n : ℕ} {C : Set G}

theorem branch (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (nk : commutator G ≤ K) (sub : C ⊆ K)
    (x : a*b ∈ C) (y : two a b ∈ C) (z : back a b ∈ C) (v : three a b ∈ C) :
    ∃ H : Subgroup G, commutator G ≤ H ∧ H ≤ K ∧ Lists C H := by
  have one (c : G) (h : c ∈ C) (d : commutator G ≤ Subgroup.zpowers c) :
      ∃ H : Subgroup G, commutator G ≤ H ∧ H ≤ K ∧ Lists C H :=
    ⟨_,d,Subgroup.zpowers_le.mpr (sub h),cyclic h⟩
  let w := Abelianization.of (a*b)
  have pos := orderOf_pos w
  by_cases small : orderOf w ≤ 2
  · have pow : w^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
      interval_cases e : orderOf w <;> simp)
    obtain ⟨c,hc,d⟩ := tiny hq card gen pow x y
    exact one c hc d
  have joint (l : Lists C (Subgroup.zpowers (a*b) ⊔ commutator G : Subgroup G)) :
      ∃ H : Subgroup G, commutator G ≤ H ∧ H ≤ K ∧ Lists C H :=
    ⟨_,le_sup_right,sup_le (Subgroup.zpowers_le.mpr (sub x)) nk,l⟩
  by_cases eq : orderOf w = 3
  · have pow : w^3 = 1 := by rw [← eq,pow_orderOf_eq_one]
    by_cases three : q = 3
    · subst q
      exact joint (a_power (m := 1) hq card gen (by rw [pow_one];exact pow) x y)
    rcases cube hq three card gen pow x z with good|good
    · exact one _ x good
    exact joint good
  exact joint (long (m := orderOf w - 4) hq card gen (Nat.sub_add_cancel (show 4 ≤ orderOf w by omega)).symm x y z v)

theorem common_all [Nontrivial S] (hc : (gGraph G S).Connected)
    (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (nk : commutator G ≤ K) (ok : ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n,card⟩ := power.exists_card_eq
  by_cases ab : commutator G = ⊥
  · have comm := isMulCommutative_iff.mp ((commutator_eq_bot_iff G).mp ab)
    exact path_of_transversal hc (trans ok) (Classical.arbitrary S)
      (fun x _ y _ => comm x y)
  obtain ⟨s,t,gen⟩ := pair (generates hc) hq card ab
  have st : s ≠ t := by
    rintro rfl
    apply ab
    rw [gen,show bracket (s:G) (s:G) = 1 by unfold bracket;group,Subgroup.zpowers_one_eq_bot]
  have : K.Normal := normal nk
  have ord : orderOf (s:G) = orderOf (t:G) := by
    rw [← Nat.card_zpowers,← Nat.card_zpowers]
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K))
      ((ok s).card_mul_card.trans (ok t).card_mul_card.symm)
  obtain ⟨b,hb,hx,eq,_⟩ := normalize ok s t ord
  obtain ⟨x,y,z,v⟩ := four_moves st (Subgroup.mem_zpowers _) hb hx
  exact extend (a := s) hc (trans ok) (branch hq card (scale gen eq) nk
    (fun _ m => m.1) x y z v)


end
end Gillibert.General.Dash
end

section
/-! # A Hamiltonian path from free projection to the abelianization -/
namespace Gillibert.General.Dash
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} {q r : ℕ}

theorem free_all [Nontrivial S] (hc : (gGraph G S).Connected)
    (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (ord : ∀ s : S, orderOf (s:G) = r)
    (least : ∀ p : ℕ, p.Prime → p ∣ r → Nat.card S ≤ p)
    (fr : ∀ s : S, Disjoint (Subgroup.zpowers (s:G)) (commutator G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨K,n,ok⟩ := complement (generates hc) ord least _ le_rfl fr
  exact common_all hc hq cy power n ok

theorem coprime_all [Nontrivial S] (hc : (gGraph G S).Connected)
    (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (ord : ∀ s : S, orderOf (s:G) = r)
    (least : ∀ p : ℕ, p.Prime → p ∣ r → Nat.card S ≤ p) (cop : ¬ q ∣ r) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n,h⟩ := power.exists_card_eq
  refine free_all hc hq cy power ord least (fun s => ?_)
  apply Subgroup.disjoint_of_coprime_natCard
  rw [Nat.card_zpowers,ord,h]
  exact ((hq.coprime_iff_not_dvd.mpr cop).pow_left _).symm

theorem odd_three (hc : (gGraph G S).Connected)
    (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (ord : ∀ s : S, orderOf (s:G) = r)
    (size : Nat.card S = 3) (odd : ¬ 2 ∣ r) (cop : ¬ q ∣ r) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine coprime_all hc hq cy power ord ?_ cop
  intro p hp pd
  have ne : p ≠ 2 := fun eq => odd (eq ▸ pd)
  have := hp.two_le
  omega



end
end Gillibert.General.Dash
end

section
/-! # Preserving the orders of several generators in one cyclic quotient

The projected tags may have different orders. We only require one
projected tag of maximum order. All other projected tags stay injective. -/
namespace Gillibert.General.Fan
open Gillibert Gillibert.Two Gillibert.General.Dash
open scoped Classical
noncomputable section

variable {V : Type} [CommGroup V] [Finite V] {a b : V} {p r : ℕ}

theorem peak_space (pd : p ∣ orderOf a)
    (inside : ∀ x : V, x^p = 1 → x ∈ Subgroup.zpowers b) :
    ∀ x : V, x^p = 1 → x ∈ Subgroup.zpowers a := by
  have pm : peak a p ∈ Subgroup.zpowers b := inside _ (by
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (peak_order pd)))
  have db := orderOf_dvd_of_mem_zpowers pm
  rw [peak_order pd] at db
  intro x hx
  have m := peak_covers db (inside x hx) hx
  rw [peak_eq pm (peak_order pd)] at m
  exact (Subgroup.zpowers_le.mpr (peak_mem a p)) m

theorem choose {I : Type} [Finite I] (v : I → V) (b : I)
    (ord : orderOf (v b) = r) (ex : ∀ x : V, x^r = 1)
    (least : ∀ p : ℕ, p.Prime → p ∣ r → Nat.card I ≤ p) :
    Subgroup.zpowers (v b) = ⊤ ∨
      ∃ w : V, w ≠ 1 ∧ ∀ i, Disjoint (Subgroup.zpowers (v i)) (Subgroup.zpowers w) := by
  by_cases full : Subgroup.zpowers (v b) = ⊤
  · exact Or.inl full
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.index_eq_one.mp full)
  have : Fact p.Prime := ⟨hp⟩
  let W := (powMonoidHom (α := V) p).ker
  let A : I → Subgroup V := fun i => Subgroup.zpowers (v i)
  obtain ⟨div,x,hx,m⟩ := prime_out hp pd ord ex
  have miss (i : I) : ¬ W ≤ A i := by
    intro le
    exact m (peak_space (ord.symm ▸ div : p ∣ orderOf (v b))
      (b := v i) (fun _ hw => le hw) x hx)
  let _ := Fintype.ofFinite I
  obtain ⟨w,hw,avoid⟩ := ManyPower.outside (D := ⊥) hp
    (fun w h => Subgroup.mem_bot.mpr h) A miss (fun _ => bot_le) Finset.univ
    (by rw [Finset.card_univ,← Nat.card_eq_fintype_card]; exact least p hp div)
  have ne : w ≠ 1 := fun e => avoid b (Finset.mem_univ _) (e ▸ (A b).one_mem)
  have wo : orderOf w = p := orderOf_eq_prime hw ne
  refine Or.inr ⟨w,ne,fun i => disjoint_iff.mpr (bot_unique ?_)⟩
  rintro x ⟨u,n⟩
  by_contra no
  have le := Subgroup.zpowers_le.mpr u
  rw [Abelian.prime_generator wo n (fun e => no (Subgroup.mem_bot.mpr e))] at le
  exact avoid i (Finset.mem_univ _) (le (Subgroup.mem_zpowers _))


end
end Gillibert.General.Fan
end

section
/-! # A cyclic quotient consistent with the orders in the abelianization -/
namespace Gillibert.General.Fan
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} {r : ℕ}

theorem get_kernel (gen : Subgroup.closure S = ⊤)
    (ord : ∀ s : S, orderOf (s:G) = r)
    (least : ∀ p : ℕ, p.Prime → p ∣ r → Nat.card S ≤ p)
    (a : S) (free : Disjoint (Subgroup.zpowers (a:G)) (commutator G)) :
    ∃ K : Subgroup G, commutator G ≤ K ∧ K.index = r ∧
      ∀ s : S, Subgroup.zpowers (s:G) ⊓ K = Subgroup.zpowers (s:G) ⊓ commutator G := by
  let Good := fun A : Subgroup G => ∀ s : S, Subgroup.zpowers (s:G) ⊓ A ≤ commutator G
  obtain ⟨K,n,hk,max⟩ := Finite.exists_le_maximal (p := Good)
    (show Good (commutator G) from fun _ => inf_le_right)
  have cut (s : S) : Subgroup.zpowers (s:G) ⊓ K = Subgroup.zpowers (s:G) ⊓ commutator G :=
    le_antisymm (le_inf inf_le_left (hk s)) (inf_le_inf_left _ n)
  have : K.Normal := normal n
  let f := QuotientGroup.mk' K
  let _ : CommGroup (G ⧸ K) := { (inferInstance : Group (G ⧸ K)) with
    mul_comm := fun x y => by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective K y
      exact ((maps (L := K) a b).mp (n (mem a b))).eq }
  have ker : f.ker = K := QuotientGroup.ker_mk' _
  have order : orderOf (f a) = r :=
    (Two.order_of_free ker (a:G) ((cut a).trans (disjoint_iff.mp free))).trans (ord a)
  have ex (x : G ⧸ K) : x^r = 1 := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (n (powers gen ord a))
  rcases choose (fun s : S => f s) a order ex least with full|⟨w,ne,avoid⟩
  · refine ⟨K,n,?_,cut⟩
    rw [← order,← Nat.card_zpowers,full,Subgroup.card_top]
    rfl
  have enlarge : Good ((Subgroup.zpowers w).comap f) := by
    intro s
    rintro x ⟨hx,hw⟩
    have m : f x ∈ Subgroup.zpowers (f s) := by
      rw [← MonoidHom.map_zpowers]
      exact Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
    have one : f x = 1 := Subgroup.mem_bot.mp
      ((le_of_eq (disjoint_iff.mp (avoid s))) (show f x ∈ _ ⊓ _ from ⟨m,hw⟩))
    exact hk s ⟨hx,(QuotientGroup.eq_one_iff _).mp one⟩
  have le : K ≤ (Subgroup.zpowers w).comap f := by
    intro x hx
    change f x ∈ Subgroup.zpowers w
    rw [show f x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact Subgroup.one_mem _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K w
  exact (ne ((QuotientGroup.eq_one_iff _).mpr (max enlarge le
    (show f x ∈ Subgroup.zpowers (f x) from Subgroup.mem_zpowers _)))).elim


end
end Gillibert.General.Fan
end

section
/-! # One of each color in every fiber of a quotient -/
namespace Gillibert.General.Fan
open Gillibert
open scoped Classical
noncomputable section

variable {G Y I : Type} [Group G] [Group Y] {D K H : Subgroup G} {q : G →* Y}

theorem size [Finite G] [K.Normal] (index : K.index = Nat.card H) :
    (H ⊔ K : Subgroup G).index = Nat.card (H ⊓ K : Subgroup G) := by
  have a := Subgroup.relIndex_mul_index (show K ≤ H ⊔ K from le_sup_right)
  rw [Subgroup.relIndex_sup_right,index] at a
  have b := Subgroup.relIndex_mul_relIndex ⊥ (H ⊓ K) H
    (show (⊥ : Subgroup G) ≤ H ⊓ K from bot_le) (show H ⊓ K ≤ H from inf_le_left)
  rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,Subgroup.inf_relIndex_left,
    mul_comm] at b
  have pos : 0 < K.relIndex H := Nat.pos_of_dvd_of_pos (K.relIndex_dvd_card H) Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left pos (a.trans b.symm)

def Dye (q : G →* Y) (f : K → I) : Prop :=
  ∀ x : K, ∀ i : I, ∃! y : K, f y = i ∧ q y = q x

theorem Dye.unique {f : K → I} (d : Dye q f) {x y : K}
    (i : f x = f y) (e : q x = q y) : x = y := (d y (f y)).unique ⟨i,e⟩ ⟨rfl,rfl⟩

theorem dye [Finite G] [Finite I] (sur : Function.Surjective q) (ker : q.ker = D)
    (dk : D ≤ K) (card : Nat.card D = Nat.card I) : ∃ f : K → I, Dye q f := by
  choose r hr using sur
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite D
  let c : D ≃ I := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)
  let tag (u : K) : D := ⟨(r (q u))⁻¹*u,by
    rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,hr,inv_mul_cancel]⟩
  let f (u : K) := c (tag u)
  refine ⟨f,fun x i => ?_⟩
  have one : q (c.symm i) = 1 := MonoidHom.mem_ker.mp (by rw [ker];exact (c.symm i).property)
  have known : r (q x) ∈ K := by
    have m := K.mul_mem x.2 (K.inv_mem (dk (tag x).2))
    simpa [tag,mul_assoc] using m
  let y : K := ⟨r (q x) * c.symm i,K.mul_mem known (dk (c.symm i).property)⟩
  have yq : q y = q x := by change q (r _ * _) = _;rw [map_mul,one,mul_one,hr]
  have fy : f y = i := by
    apply c.eq_symm_apply.mp
    apply Subtype.ext
    change (r (q y))⁻¹*(r (q x) * c.symm i) = _
    rw [yq,inv_mul_cancel_left]
  refine ⟨y,⟨fy,yq⟩,fun z hz => ?_⟩
  have e : (r (q z))⁻¹*z = (r (q y))⁻¹*y :=
    congrArg Subtype.val (c.injective (hz.1.trans fy.symm))
  rw [hz.2,yq] at e
  exact Subtype.ext (mul_left_cancel e)


end
end Gillibert.General.Fan
end

section
/-! # A directed Euler tour of the colored quotient -/
namespace Gillibert.General.Fan
open Gillibert Gillibert.Core
open scoped Classical
noncomputable section

variable {G Y I : Type} [Group G] [Finite G] [Group Y] {K : Subgroup G} {q : G →* Y}
    {f : K → I} {m : I → G}

theorem Dye.balance (d : Dye q f) (inside : ∀ i, m i ∈ K) :
    ∃ σ : Equiv.Perm K, ∀ k : K, q (σ k) = q (m (f k)*k) := by
  choose σ hit using (fun k : K => (d ⟨m (f k)*k,K.mul_mem (inside _) k.2⟩ (f k)).exists)
  have val (k : K) : f (σ k) = f k ∧ q (σ k) = q (m (f k)*k) := hit k
  have inj : Function.Injective σ := by
    intro x y e
    have eq := (val x).1.symm.trans ((congrArg f e).trans (val y).1)
    have h := (val x).2.symm.trans ((congrArg (fun z : K => q z) e).trans (val y).2)
    rw [eq,map_mul,map_mul] at h
    exact d.unique eq (mul_left_cancel h)
  exact ⟨Equiv.ofBijective σ ⟨inj,Finite.surjective_of_injective inj⟩,fun k => (val k).2⟩

theorem Dye.euler (d : Dye q f) (inside : ∀ i, m i ∈ K)
    (gen : K ≤ Subgroup.closure (Set.range m)) :
    ∃ l : List K, l.Nodup ∧ (∀ k, k ∈ l) ∧
      l.IsChain (fun k j : K => q (m (f k)*k) = q j) := by
  let r (k : K) := q (m (f k)*k)
  apply Directed.euler (fun k : K => q k) r (d.balance inside)
  rintro U ⟨x,hx⟩ back
  have stable (i : I) (y : K) : q (m i * y) ∈ U → q y ∈ U := by
    intro e
    obtain ⟨z,⟨fi,eq⟩,_⟩ := d y i
    rw [← eq]
    apply back
    unfold r
    rw [fi,map_mul,eq,← map_mul]
    exact e
  let L : Subgroup G :=
    { carrier := {u | u ∈ K ∧ ∀ z ∈ K, q z ∈ U ↔ q (u*z) ∈ U}
      one_mem' := ⟨K.one_mem,fun z _ => by rw [one_mul]⟩
      mul_mem' := fun {u v} a b => ⟨K.mul_mem a.1 b.1,fun z m => by
        rw [mul_assoc,← a.2 (v*z) (K.mul_mem b.1 m),← b.2 _ m]⟩
      inv_mem' := fun {u} a => ⟨K.inv_mem a.1,fun z m => by
        have h := a.2 (u⁻¹*z) (K.mul_mem (K.inv_mem a.1) m)
        rwa [mul_inv_cancel_left,iff_comm] at h⟩ }
  have le : K ≤ L := by
    refine gen.trans ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨inside i,fun z hz => stable_iff (Equiv.mulLeft (⟨m i,inside i⟩ : K))
      (fun z : K => q z ∈ U) (stable i) ⟨z,hz⟩⟩
  have start : q x ∈ U := back _ hx
  intro y
  have h := (show m (f y)*y*x.val⁻¹ ∈ L from
    le (K.mul_mem (K.mul_mem (inside _) y.2) (K.inv_mem x.2))).2 _ x.2
  rw [inv_mul_cancel_right] at h
  exact h.mp start


end
end Gillibert.General.Fan
end

section
/-! # Visiting a clique of ordinary tags followed by one exceptional tag -/
namespace Gillibert.General.Fan
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {K : Subgroup G} {S : Set G} {s a b : S} {k w : G}

def Uses (s : S) (k w : G) (v : Vertex G S) : Prop :=
  point s w = v ∨ ∃ t : S, t ≠ s ∧ point t k = v

theorem block [Finite S] (bs : b ≠ s) (as' : a ≠ s) (ba : b ≠ a)
    (link : point a k = point a w) :
    ∃ r : List (Vertex G S), r.Nodup ∧ r.IsChain (gGraph G S).Adj ∧
      r.head? = some (point b k) ∧ r.getLast? = some (point s w) ∧
      ∀ v, v ∈ r ↔ Uses s k w v := by
  let T := {t : S // t ≠ s}
  let l : T := ⟨b,bs⟩
  let t : T := ⟨a,as'⟩
  obtain ⟨q,nd,all,hd,tl⟩ := order_tags (show l ≠ t from fun e => ba (congrArg Subtype.val e))
  let p : T → Vertex G S := fun u => point u.val k
  have pm (v : Vertex G S) : v ∈ q.map p ↔ ∃ z : S, z ≠ s ∧ point z k = v := by
    rw [List.mem_map]
    exact ⟨fun ⟨z,_,e⟩ => ⟨z,z.2,e⟩,fun ⟨z,zs,e⟩ => ⟨⟨z,zs⟩,all _,e⟩⟩
  refine ⟨q.map p ++ [point s w],?_,?_,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨nd.map (fun _ _ e => Subtype.ext (congrArg Sigma.fst e)),by simp,?_⟩
    rintro v m _ n rfl
    exact show False from by
      obtain ⟨z,zs,rfl⟩ := (pm v).mp m
      exact zs (congrArg Sigma.fst (List.mem_singleton.mp n))
  · have ch : (q.map p).IsChain (gGraph G S).Adj := by
      rw [List.isChain_map]
      exact (show List.Pairwise (· ≠ ·) q from nd).isChain.imp
        (fun {_ _} ne => adj_pt _ _ _ (fun e => ne (Subtype.ext e)))
    apply ch.append (List.isChain_singleton _)
    intro x hx y hy
    simp only [List.getLast?_map,tl,Option.map_some,Option.mem_def,Option.some.injEq,
      List.head?_cons] at hx hy
    subst x y
    change (gGraph G S).Adj (point a k) (point s w)
    rw [link]
    exact adj_pt a s _ as'
  · rw [List.head?_append,List.head?_map,hd];rfl
  · rw [List.getLast?_append];rfl
  intro v
  rw [List.mem_append,pm,List.mem_singleton,or_comm,eq_comm]
  rfl

variable {X V : Type} {Γ : SimpleGraph V} {U : X → V → Prop} {u v : X → V}

theorem flatten (blocks : ∀ x, ∃ r : List V, r.Nodup ∧ r.IsChain Γ.Adj ∧
      r.head? = some (u x) ∧ r.getLast? = some (v x) ∧ ∀ z, z ∈ r ↔ U x z)
    (unique : ∀ x y z, U x z → U y z → x = y)
    (x : X) (l : List X) (nd : (x::l).Nodup)
    (ch : (x::l).IsChain (fun i j => Γ.Adj (v i) (u j))) :
    ∃ r : List V, r.Nodup ∧ r.IsChain Γ.Adj ∧ r.head? = some (u x) ∧
      ∀ z, z ∈ r ↔ ∃ i ∈ x::l, U i z := by
  induction l generalizing x with
  | nil =>
    obtain ⟨r,n,c,h,_,m⟩ := blocks x
    exact ⟨r,n,c,h,by simpa using m⟩
  | cons y l ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨q,n,c,h,m⟩ := ih y tail ch.of_cons
    obtain ⟨r,rn,rc,rh,rt,rm⟩ := blocks x
    refine ⟨r++q,List.nodup_append.mpr ⟨rn,n,?_⟩,rc.append c ?_,?_,?_⟩
    · rintro z a _ b rfl
      exact show False from by
        obtain ⟨i,hi,ui⟩ := (m z).mp b
        exact off ((unique x i z ((rm z).mp a) ui).symm ▸ hi)
    · intro a ha b hb
      simp only [rt,h,Option.mem_def,Option.some.injEq] at ha hb
      subst a b
      exact ch.rel
    · rw [List.head?_append,rh];rfl
    intro z
    rw [List.mem_append,rm,m]
    simp



end
end Gillibert.General.Fan
end

section
/-! # A Hamiltonian path from the ordered blocks -/
namespace Gillibert.General.Fan
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} {s b : S}
    {w : K → G}

theorem cover (index : K.index = orderOf (s:G))
    (inj : Function.Injective (fun k : K => point s (w k))) (c : Cycles (s:G)) :
    ∃ k : K, point s (w k) = ⟨s,c⟩ := by
  let f (k : K) : Cycles (s:G) := Quotient.mk _ (w k)
  have size : Nat.card K = Nat.card (Cycles (s:G)) := by
    apply Nat.eq_of_mul_eq_mul_right (orderOf_pos (s:G))
    rw [classes_mul_order,← index,K.card_mul_index]
  have fi : Function.Injective f := fun _ _ e => inj
    (congrArg (fun z : Cycles (s:G) => (⟨s,z⟩ : Vertex G S)) e)
  obtain ⟨k,rfl⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨fi,size⟩).2 c
  exact ⟨k,rfl⟩

theorem walk (bs : b ≠ s)
    (link : ∀ k : K, ∃ a : S, a ≠ s ∧ b ≠ a ∧ point a k = point a (w k))
    (l : List K) (nd : l.Nodup) (all : ∀ k, k ∈ l)
    (ch : l.IsChain (fun k j : K => (gGraph G S).Adj (point s (w k)) (point b j)))
    (index : ∀ t : S, K.index = orderOf (t:G))
    (dj : ∀ t : S, t ≠ s → Disjoint (Subgroup.zpowers (t:G)) K)
    (inj : Function.Injective (fun k : K => point s (w k))) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have uniq (t : S) (ne : t ≠ s) : Function.Injective (fun k : K => point t k) := by
    intro x y e
    have d := (dj t ne).le_bot ⟨(pt_eq _ _ _).mp e,K.mul_mem y.2 (K.inv_mem x.2)⟩
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.mem_bot.mp d)).symm
  have full (v : Vertex G S) : ∃ k : K, Uses s k (w k) v := by
    obtain ⟨t,c⟩ := v
    by_cases ne : t = s
    · subst t
      obtain ⟨k,h⟩ := cover (index s) inj c
      exact ⟨k,Or.inl h⟩
    obtain ⟨k,h⟩ := cover (w := Subtype.val) (index t) (uniq t ne) c
    exact ⟨k,Or.inr ⟨t,ne,h⟩⟩
  have once (x y : K) (z : Vertex G S) :
      Uses s x (w x) z → Uses s y (w y) z → x = y := by
    rintro (rfl|⟨t,ts,rfl⟩)
    · rintro (e|⟨t,ts,e⟩)
      · exact inj e.symm
      exact (ts (congrArg Sigma.fst e)).elim
    rintro (e|⟨u,_,e⟩)
    · exact (ts (congrArg Sigma.fst e.symm)).elim
    have ut : u = t := congrArg Sigma.fst e
    subst u
    exact uniq t ts e.symm
  cases l with
  | nil => exact (List.not_mem_nil (all 1)).elim
  | cons x l =>
    obtain ⟨r,n,c,h,m⟩ := flatten (Γ := gGraph G S) (u := fun k : K => point b k)
      (v := fun k : K => point s (w k)) (U := fun k : K => Uses s k (w k))
      (fun k => by obtain ⟨a,hs,hb,eq⟩ := link k; exact block bs hs hb eq) once x l nd ch
    refine path_of_order r (by intro e;simp [e] at h) c n (fun v => (m v).mpr ?_)
    obtain ⟨k,hk⟩ := full v
    exact ⟨k,all k,hk⟩


end
end Gillibert.General.Fan
end

section
/-! # Reduction to a generating set chosen one move per row -/
namespace Gillibert.General.Fan
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical
noncomputable section

variable {G Y I : Type} [Group G] [Group Y] [Group I] {K : Subgroup G} {S : Set G}
    {s b : S} {u m : I → G} {q : G →* Y} {f : K → I}

theorem Dye.inject [K.Normal] (d : Dye q f)
    (ker : q.ker = Subgroup.zpowers (s:G) ⊓ K)
    (t : G →* I) (kill : Subgroup.zpowers (s:G) ⊔ K ≤ t.ker) (row : ∀ i, t (u i) = i) :
    Function.Injective (fun k : K => point s (u (f k)*k)) := by
  intro x y e
  have m := (pt_eq _ _ _).mp e
  have zero (x : K) : t x = 1 := MonoidHom.mem_ker.mp (kill (Subgroup.mem_sup_right x.2))
  have eq : f y = f x := by
    have h := MonoidHom.mem_ker.mp (kill (Subgroup.mem_sup_left m))
    rwa [map_mul,map_inv,map_mul,map_mul,row,row,zero,zero,mul_one,mul_one,mul_inv_eq_one] at h
  have n : u (f y)*y*(u (f x)*x)⁻¹ ∈ K := by
    rw [eq,mul_inv_rev,← mul_assoc,mul_assoc _ y.val]
    exact (inferInstance : K.Normal).conj_mem _ (K.mul_mem y.2 (K.inv_mem x.2)) _
  have j := MonoidHom.mem_ker.mp (show _ ∈ q.ker from by rw [ker]; exact ⟨m,n⟩)
  rw [map_mul,map_inv,map_mul,map_mul,eq,mul_inv_eq_one] at j
  exact d.unique eq.symm (mul_left_cancel j).symm

omit [Group I] in
theorem link (bs : b ≠ s)
    (ker : q.ker ≤ Subgroup.zpowers (s:G)) {k y : G} {i : I}
    (leg : ∃ w ∈ Subgroup.zpowers (b:G), ∃ e ∈ Subgroup.zpowers (s:G), m i = w*e*u i)
    (h : q (m i*k) = q y) : (gGraph G S).Adj (point s (u i*k)) (point b y) := by
  obtain ⟨w,hw,e,he,eq⟩ := leg
  have lifted : w⁻¹*y*(e*(u i*k))⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,map_mul,← h,eq]
    simp [mul_assoc]
  have se : point s (u i*k) = point s (w⁻¹*y) := by
    apply (pt_eq _ _ _).mpr
    simpa [mul_assoc] using (Subgroup.zpowers (s:G)).mul_mem (ker lifted) he
  have be : point b (w⁻¹*y) = point b y := (pt_eq _ _ _).mpr (by simpa using hw)
  rw [se,← be]
  exact adj_pt s b _ bs.symm

theorem plan [Finite G] [Finite I] [K.Normal]
    (bs : b ≠ s) (index : ∀ t : S, K.index = orderOf (t:G))
    (dj : ∀ t : S, t ≠ s → Disjoint (Subgroup.zpowers (t:G)) K)
    (norm : (Subgroup.zpowers (s:G) ⊓ K : Subgroup G).Normal)
    (t : G →* I) (kill : Subgroup.zpowers (s:G) ⊔ K ≤ t.ker)
    (card : Nat.card (Subgroup.zpowers (s:G) ⊓ K : Subgroup G) = Nat.card I)
    (row : ∀ i, t (u i) = i)
    (enter : ∀ i, ∃ a : S, a ≠ s ∧ b ≠ a ∧ u i ∈ Subgroup.zpowers (a:G))
    (leg : ∀ i, ∃ w ∈ Subgroup.zpowers (b:G), ∃ e ∈ Subgroup.zpowers (s:G), m i = w*e*u i)
    (inside : ∀ i, m i ∈ K) (gen : K ≤ Subgroup.closure (Set.range m)) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  let D := Subgroup.zpowers (s:G) ⊓ K
  let q := QuotientGroup.mk' D
  have ker : q.ker = D := QuotientGroup.ker_mk' _
  obtain ⟨f,d⟩ := dye (QuotientGroup.mk'_surjective D) ker inf_le_right card
  obtain ⟨l,nd,all,ch⟩ := d.euler inside gen
  refine walk (w := fun k : K => u (f k)*k) bs ?_ l nd all ?_ index dj
    (d.inject ker t kill row)
  · intro k
    obtain ⟨a,hs,hb,hm⟩ := enter (f k)
    exact ⟨a,hs,hb,(pt_eq _ _ _).mpr (by simpa using hm)⟩
  exact ch.imp (fun {_ _} h => link bs (ker.le.trans inf_le_left) (leg _) h)


end
end Gillibert.General.Fan
end

section
/-! # Three quotient moves suffice to generate the complement -/
namespace Gillibert.General.Fan
open Gillibert Gillibert.General.Beam Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {K L M : Subgroup G} {a b s : G} {i j q n : ℕ}

def move (a b s : G) (j i : ℕ) := b^(i+j) * s * a^i

def Spans (a b s : G) : Prop := ∀ H : Subgroup G, a ∈ H → b ∈ H → s ∈ H → H = ⊤

theorem Spans.moves (h : Spans a b s) (j i : ℕ) :
    Spans a (b*a) (move a b s j i) := by
  intro H ha hd he
  have hb : b ∈ H := by simpa using H.mul_mem hd (H.inv_mem ha)
  apply h _ ha hb
  have m := H.mul_mem (H.inv_mem (H.pow_mem hb (i+j))) (H.mul_mem he (H.inv_mem (H.pow_mem ha i)))
  simpa [move] using m

theorem Spans.gen (h : Spans a b s) : Subgroup.closure ({a,b,s} : Set G) = ⊤ := by
  apply h <;> exact Subgroup.subset_closure (by simp)

theorem Spans.derived [M.Normal] (h : Spans a b s)
    (ab : Commute (QuotientGroup.mk' M a) (QuotientGroup.mk' M b))
    (as' : Commute (QuotientGroup.mk' M a) (QuotientGroup.mk' M s))
    (bs : Commute (QuotientGroup.mk' M b) (QuotientGroup.mk' M s)) : commutator G ≤ M := by
  apply Beam.derived h.gen
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  apply (maps _ _).mpr
  change Commute (QuotientGroup.mk' M x) (QuotientGroup.mk' M y)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact Commute.refl _ | exact ab | exact ab.symm | exact as' | exact as'.symm |
      exact bs | exact bs.symm

theorem move_next : move a b s j (i+1) = b * move a b s j i * a := by
  rw [move,move,show i+1+j = (i+j)+1 by omega,pow_succ',pow_succ a]
  simp only [mul_assoc]

theorem move_part :
    move a b s j (i+1) * ((b*a) * move a b s j i)⁻¹ ∈ commutator G := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,move_next]
  simp only [map_mul,map_inv,mul_inv_eq_one]
  ac_rfl

theorem force [M.Normal] (h : Spans a b s) (sub : L ⊓ commutator G ≤ M)
    (pass : bracket b a ∈ M) (d : b*a ∈ L)
    (r : move a b s j i ∈ L) (t : move a b s j (i+1) ∈ L) : commutator G ≤ M := by
  let f := QuotientGroup.mk' M
  have e : f (move a b s j (i+1) * ((b*a)*move a b s j i)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (sub ⟨L.mul_mem t (L.inv_mem (L.mul_mem d r)),move_part⟩)
  rw [move_next,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_mul,map_mul,mul_assoc,mul_assoc] at e
  have c : Commute (f (move a b s j i)) (f a) := mul_left_cancel e
  apply (h.moves j i).derived
  · rw [map_mul]
    exact ((maps _ _).mp pass).symm.mul_right (Commute.refl _)
  · exact c.symm
  exact (maps _ _).mp (sub ⟨L.mul_mem (L.mul_mem (L.mul_mem d r) (L.inv_mem d))
    (L.inv_mem r),mem _ _⟩)

theorem lift_moves (h : Spans a b s) (nk : commutator G ≤ L)
    (lk : L ≤ K) (dj : Disjoint (Subgroup.zpowers a) K)
    (d : b*a ∈ L) (t : move a b s j i ∈ L) : K ≤ L := by
  have : L.Normal := normal nk
  have full : Subgroup.zpowers a ⊔ L = ⊤ := (h.moves j i) _
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_right d)
    (Subgroup.mem_sup_right t)
  intro x hx
  obtain ⟨u,hu,v,hv,e⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show x ∈ Subgroup.zpowers a ⊔ L from full ▸ Subgroup.mem_top x)
  have uk : u ∈ K := by simpa using K.mul_mem (show u*v ∈ K from e ▸ hx) (K.inv_mem (lk hv))
  rw [Subgroup.mem_bot.mp (dj.le_bot ⟨hu,uk⟩),one_mul] at e
  exact e ▸ hv


end
end Gillibert.General.Fan
end

section
/-! # The choice of the second row -/
namespace Gillibert.General.Fan
open Gillibert Gillibert.General.Beam Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K L : Subgroup G} {a b s : G} {j q n : ℕ}

def middle (a b s : G) (j : ℕ) :=
  if commutator G ≤ Subgroup.zpowers (bracket b a) then b^2 * a^2 else move a b s j 2

theorem sufficient (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (h : Spans a b s) (lk : L ≤ K) (dj : Disjoint (Subgroup.zpowers a) K)
    (d : b*a ∈ L) (mid : middle a b s j ∈ L) (t : move a b s j 3 ∈ L) : K ≤ L := by
  apply lift_moves h _ lk dj d t
  unfold middle at mid
  split_ifs at mid with yes
  · have eq := le_antisymm yes (Subgroup.zpowers_le.mpr (mem _ _))
    let c := Dash.two b a * ((b*a)^2)⁻¹
    have cl : c ∈ L := L.mul_mem mid (L.inv_mem (L.pow_mem d 2))
    have cm : c ∈ commutator G := by
      unfold c
      rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,Dash.maps_two,
        Dash.eq_two (Commute.all _ _),← map_mul,← map_pow,mul_inv_cancel]
    have norm := cyclic_sub_normal eq cm
    rw [eq]
    apply Subgroup.zpowers_le.mpr
    rw [Dash.shift]
    exact (Subgroup.zpowers_le.mpr cl) (norm.conj_mem _ (Subgroup.mem_zpowers _) _)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n,card⟩ := power.exists_card_eq
  obtain ⟨c,gen⟩ := generator (N := commutator G)
  have no : commutator G ≠ ⊥ := fun e => yes (e ▸ bot_le)
  let M := Subgroup.zpowers (c^q)
  have : M.Normal := power_normal gen _
  by_contra fail
  have sub : L ⊓ commutator G ≤ M := by
    intro x hx
    exact Dash.gap hq card gen hx.2 (fun le => fail (le.trans (Subgroup.zpowers_le.mpr hx.1)))
  have all := force h sub (Dash.gap hq card gen (mem _ _) yes) d mid t
  exact Dash.missing hq card gen no (all (gen ▸ Subgroup.mem_zpowers _))


end
end Gillibert.General.Fan
end

section
/-! # Representatives of the exceptional rows -/
namespace Gillibert.General.Fan
open Gillibert Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G Y I : Type} [Group G] [Group Y] [Group I] {K : Subgroup G}
    {a b s : G} {j : ℕ} {f : G →* Y}

theorem powers [Finite I] {x : I} (gen : Subgroup.zpowers x = ⊤)
    (large : 3 ≤ Nat.card I) : ∃ r : I → ℕ, (∀ i, x^(r i) = i) ∧ r (x^1) = 1 ∧
      r (x^2) = 2 ∧ r (x^3) = 3 := by
  have ord : 3 ≤ orderOf x := by rw [← Nat.card_zpowers,gen,Subgroup.card_top];exact large
  have ne (i j : ℕ) (lt : i < j) (small : j < i+3) : x^j ≠ x^i := by
    intro e
    have d : x^(j-i) = 1 := by
      refine mul_right_cancel (b := x^i) ?_
      rw [← pow_add,Nat.sub_add_cancel lt.le,e,one_mul]
    have := Nat.le_of_dvd (show 0 < j-i by omega) (orderOf_dvd_iff_pow_eq_one.mpr d)
    omega
  choose r hr using fun i : I => (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (show i ∈ Subgroup.zpowers x by rw [gen];trivial))
  let p (i : I) := if i=x^1 then 1 else if i=x^2 then 2 else if i=x^3 then 3 else r i
  have e21 := ne 1 2 (by decide) (by decide)
  have e31 := ne 1 3 (by decide) (by decide)
  have e32 := ne 2 3 (by decide) (by decide)
  refine ⟨p,?_,if_pos rfl,?_,?_⟩
  · intro i
    unfold p
    split_ifs with h h h <;> first | exact h.symm | exact hr _
  · unfold p
    rw [if_neg e21,if_pos rfl]
  unfold p
  rw [if_neg e31,if_neg e32,if_pos rfl]

def pick (a b s : G) (j i : ℕ) :=
  if i = 2 then middle a b s j else if i = 3 then move a b s j i else b^i*a^i

theorem pick_leg (a b s : G) (j i : ℕ) :
    ∃ w ∈ Subgroup.zpowers b, ∃ e ∈ Subgroup.zpowers s, pick a b s j i = w*e*a^i := by
  have one (i : ℕ) : ∃ w ∈ Subgroup.zpowers b, ∃ e ∈ Subgroup.zpowers s,
      b^i*a^i = w*e*a^i :=
    ⟨_,Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i,1,Subgroup.one_mem _,by simp⟩
  have two (i : ℕ) : ∃ w ∈ Subgroup.zpowers b, ∃ e ∈ Subgroup.zpowers s,
      move a b s j i = w*e*a^i :=
    ⟨_,Subgroup.pow_mem _ (Subgroup.mem_zpowers _) (i+j),s,Subgroup.mem_zpowers _,rfl⟩
  unfold pick
  split_ifs with h
  · subst i
    unfold middle
    split <;> first | exact one _ | exact two _
  · exact two _
  exact one _

theorem pick_inside (ker : f.ker = K) (inv : f b = (f a)⁻¹)
    (ord : f s = (f a)^j) (i : ℕ) : pick a b s j i ∈ K := by
  have one (i : ℕ) : b^i * a^i ∈ K := by
    rw [← ker,MonoidHom.mem_ker,map_mul,map_pow,map_pow,inv,inv_pow,inv_mul_cancel]
  have two (i : ℕ) : move a b s j i ∈ K := by
    rw [← ker,MonoidHom.mem_ker,move,map_mul,map_mul,map_pow,map_pow,inv,ord,
      inv_pow,Nat.add_comm,pow_add,mul_assoc,inv_mul_cancel]
  unfold pick
  split_ifs with h
  · unfold middle
    split <;> first | exact one _ | exact two _
  · exact two _
  exact one _



end
end Gillibert.General.Fan
end

section
/-! # A single exceptional layer with at least three rows -/
namespace Gillibert.General.Fan
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G Y : Type} [Group G] [Finite G] [Group Y] {K : Subgroup G} {S : Set G}
    {s a b : S} {q : ℕ}

theorem projected [K.Normal] (f : G →* Y) (sur : Function.Surjective f) (le : K ≤ f.ker)
    {x : G} (index : K.index = orderOf x) (dj : Disjoint (Subgroup.zpowers x) K) :
    Subgroup.zpowers (f x) = ⊤ := by
  have cmp : (Subgroup.zpowers x).IsComplement' K :=
    Subgroup.isComplement'_of_card_mul_and_disjoint
      (by rw [Nat.card_zpowers,← index];exact K.index_mul_card) dj
  apply top_unique
  intro y _
  obtain ⟨z,rfl⟩ := sur y
  obtain ⟨u,hu,v,hv,e⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show z ∈ Subgroup.zpowers x ⊔ K from cmp.sup_eq_top ▸ Subgroup.mem_top z)
  rw [← e,map_mul,MonoidHom.mem_ker.mp (le hv),mul_one,← MonoidHom.map_zpowers]
  exact Subgroup.mem_map.mpr ⟨u,hu,rfl⟩

theorem single (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (bs : b ≠ s) (as' : a ≠ s) (ba : b ≠ a) (sp : Spans (a:G) (b:G) (s:G))
    (nk : commutator G ≤ K) (index : ∀ t : S, K.index = orderOf (t:G))
    (dj : ∀ t : S, t ≠ s → Disjoint (Subgroup.zpowers (t:G)) K)
    (norm : (Subgroup.zpowers (s:G) ⊓ K : Subgroup G).Normal)
    (large : 3 ≤ Nat.card (Subgroup.zpowers (s:G) ⊓ K : Subgroup G)) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  have : K.Normal := normal nk
  let f := QuotientGroup.mk' K
  have ker : f.ker = K := QuotientGroup.ker_mk' _
  have top (x : S) (ne : x ≠ s) := projected f (QuotientGroup.mk'_surjective K)
    ker.ge (index x) (dj x ne)
  have bin : (f a)⁻¹ ∈ (Subgroup.zpowers (b:G)).map f := by
    rw [MonoidHom.map_zpowers,top b bs]
    trivial
  obtain ⟨z,hz,inv⟩ := Subgroup.mem_map.mp bin
  have zm := (dj b bs).mono_left (Subgroup.zpowers_le.mpr hz)
  have eq : Subgroup.zpowers z = Subgroup.zpowers (b:G) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz)
    rw [Nat.card_zpowers,Nat.card_zpowers,← Two.order_of_free ker z (disjoint_iff.mp zm),
      inv,orderOf_inv,Two.order_of_free ker (a:G) (disjoint_iff.mp (dj a as')),← index a,← index b]
  have sp' : Spans (a:G) z (s:G) := by
    intro L ha h hs
    apply sp L ha _ hs
    exact (Subgroup.zpowers_le.mpr h) (by rw [eq];exact Subgroup.mem_zpowers _)
  have sm : f s ∈ Subgroup.zpowers (f a) := by rw [top a as'];trivial
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr sm)
  let H := Subgroup.zpowers (s:G) ⊔ K
  have : H.Normal := normal (nk.trans le_sup_right)
  let t := QuotientGroup.mk' H
  have th : t.ker = H := QuotientGroup.ker_mk' _
  have ta := projected t (QuotientGroup.mk'_surjective H) (le_sup_right.trans th.ge)
    (index a) (dj a as')
  have card : Nat.card (Subgroup.zpowers (s:G) ⊓ K : Subgroup G) = Nat.card (G ⧸ H) :=
    (size (K := K) (H := Subgroup.zpowers (s:G)) (by rw [Nat.card_zpowers,index])).symm
  obtain ⟨r,row,one,two,three⟩ := powers ta (card ▸ large)
  let u := fun i : G ⧸ H => (a:G)^(r i)
  let m := fun i : G ⧸ H => pick (a:G) z (s:G) j (r i)
  have inside (i) : m i ∈ K := pick_inside ker inv hj.symm _
  refine plan (u := u) bs index dj norm t th.ge card
    (fun i => by rw [show t (u i) = (t a)^(r i) from map_pow _ _ _,row])
    (fun i => ⟨a,as',ba,Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩)
    (fun i => by rw [← eq]; exact pick_leg _ _ _ _ _) inside ?_
  have closure (i) : m i ∈ Subgroup.closure (Set.range m) := Subgroup.subset_closure ⟨_,rfl⟩
  apply sufficient (j := j) hq cy power sp'
    ((Subgroup.closure_le _).mpr (by rintro _ ⟨i,rfl⟩;exact inside i)) (dj a as')
  · have e := closure ((t a)^1)
    change pick (a:G) z (s:G) j (r ((t a)^1)) ∈ _ at e
    change r ((t a)^1) = 1 at one
    rw [one] at e
    simpa [pick] using e
  · have e := closure ((t a)^2)
    change pick (a:G) z (s:G) j (r ((t a)^2)) ∈ _ at e
    change r ((t a)^2) = 2 at two
    rw [two] at e
    simpa [pick] using e
  · have e := closure ((t a)^3)
    change pick (a:G) z (s:G) j (r ((t a)^3)) ∈ _ at e
    change r ((t a)^3) = 3 at three
    rw [three] at e
    simpa [pick] using e


end
end Gillibert.General.Fan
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
/-! # Rectangles and permuting pairs of layers -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {x y : Vertex G S}

theorem rectangular (p : Permute a b) (hx : x.1 = a) (hy : y.1 = b)
    (adj : (gGraph G S).Adj x y) (u : Vertex G S) (hu : u ∈ nbr a y)
    (v : Vertex G S) (hv : v ∈ nbr b x) : (gGraph G S).Adj u v := by
  apply Core.square_of_permute (hu.1.trans hx.symm) (hy.trans hv.1.symm) _ hu.2.symm adj hv.2
  rw [hu.1,hy]
  exact p

theorem permute_of_rect (hx : x.1 = a) (hy : y.1 = b) (adj : (gGraph G S).Adj x y)
    (rect : ∀ u ∈ nbr a y, ∀ v ∈ nbr b x, (gGraph G S).Adj u v) : Permute a b := by
  obtain ⟨hne,t,ht,hv⟩ := (adj_iff_points _ _).mp adj
  rw [hx,hy] at hne
  rw [hx] at ht
  rw [hy] at hv
  let A := Subgroup.zpowers (a : G)
  let B := Subgroup.zpowers (b : G)
  have incl (u : G) (hu : u ∈ A) (v : G) (h : v ∈ B) :
      u*v ∈ (B : Set G) * (A : Set G) := by
    have e : y = point b (v⁻¹*t) := by
      rw [← hv,pt_eq,mul_inv_cancel_right]
      exact B.inv_mem h
    have f : x = point a (u*t) := by rw [← ht,pt_eq,mul_inv_cancel_right]; exact hu
    have p := rect (point a (v⁻¹*t)) ⟨rfl,by rw [e]; exact adj_pt _ _ _ hne.symm⟩
      (point b (u*t)) ⟨rfl,by rw [f]; exact adj_pt _ _ _ hne⟩
    have k := ((Core.adj_product _ _ _ _).mp p).2
    rwa [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at k
  apply Set.Subset.antisymm
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    exact incl _ hu _ hv
  · rintro _ ⟨v,hv,u,hu,rfl⟩
    obtain ⟨v',hv',u',hu',e⟩ := incl _ (A.inv_mem hu) _ (B.inv_mem hv)
    exact ⟨u'⁻¹,A.inv_mem hu',v'⁻¹,B.inv_mem hv',by simpa only [mul_inv_rev,inv_inv] using congrArg Inv.inv e⟩

theorem neighbor_other (hx : x.1 ≠ b) : ∃ y, y ∈ nbr b x := by
  obtain ⟨t,ht⟩ := pt_covers x
  exact ⟨point b t,rfl,ht ▸ adj_pt _ _ _ hx⟩

theorem matching_nbr {x' : Vertex G S} (e : x.1 = x'.1)
    (same : nbr c x = nbr c y) : ∃ y', y'.1 = y.1 ∧ nbr c x' = nbr c y' := by
  obtain ⟨g,rfl⟩ := move_to _ _ e
  exact ⟨move g y,move_tag _ _,by rw [move_nbr,move_nbr,same]⟩

theorem Permute.transfer (p : Permute a b) (ne : c ≠ b)
    (hx : x.1 = a) (hy : y.1 = c) (same : nbr b x = nbr b y) : Permute c b := by
  obtain ⟨w,hw⟩ := neighbor_other (x := y) (b := b) (by rwa [hy])
  apply permute_of_rect hy hw.1 hw.2
  intro u hu v hv
  obtain ⟨z,hz,hz'⟩ := matching_nbr (hy.trans hu.1.symm) same.symm
  have hw' : w ∈ nbr b z := by rw [← hz']; exact ⟨hw.1,hu.2.symm⟩
  have hxw : w ∈ nbr b x := same.symm ▸ hw
  have sub : z ∈ nbr a w := ⟨hz.trans hx,hw'.2.symm⟩
  have h : v ∈ nbr b z := ⟨hv.1,rectangular p hx hw.1 hxw.2 z sub v (same.symm ▸ hv)⟩
  rw [← hz'] at h
  exact h.2

variable [Finite G] {r : ℕ}

theorem Frame.full (f : Frame a b c r) (t : S) (v : Vertex G S) (ne : v.1 ≠ t)
    {D : Set (Vertex G S)} (size : D.ncard = r) (incl : D ⊆ nbr t v) : nbr t v = D := by
  have := finite_vertex (S := S)
  exact (Set.eq_of_subset_of_ncard_le incl (by rw [size,f.size t v ne])).symm

theorem Frame.other (f : Frame a b c r) (p : Permute a b) (hx : x.1 = a) (hy : y.1 = b)
    (adj : (gGraph G S).Adj x y) (same : nbr c x = nbr c y) : Permute c a := by
  obtain ⟨_,u,ux,uy⟩ := (adj_iff_points _ _).mp adj
  rw [hx] at ux
  rw [hy] at uy
  have eq (z : G) : nbr c (point a z) = nbr c (point b z) := by
    have h : nbr c (move (u⁻¹*z) x) = nbr c (move (u⁻¹*z) y) := by
      rw [move_nbr,move_nbr,same]
    rwa [← ux,← uy,move_point,move_point,mul_inv_cancel_left] at h
  obtain ⟨w,hw⟩ := neighbor_other (x := y) (b := c) (by rw [hy];exact f.bc)
  apply p.symm.transfer f.ac.symm hy hw.1
  apply Eq.symm
  apply f.full a w (by rw [hw.1];exact f.ac.symm) (f.size a y (by rw [hy];exact f.ab.symm))
  intro z hz
  obtain ⟨_,t,hz',hy'⟩ := (adj_iff_points z y).mp hz.2.symm
  rw [hz.1] at hz'
  rw [hy] at hy'
  have h := eq t
  rw [hz',hy'] at h
  exact ⟨hz.1, (show w ∈ nbr c z by rwa [h]).2.symm⟩

end
end Gillibert.General.Tri
end

section
/-! # The shape of a translated complete bipartite graph

Place a vertex of the third layer on the left of the rectangle supplied
by the first two layers. Unless another pair permutes, the left side must
be monochromatic and the right side must use both remaining colors. -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}

def Rectangle (L R : Set (Vertex G S)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ R, (gGraph G S).Adj x y

theorem Frame.block (f : Frame a b c r) (p : Permute a b)
    (vt : IsVertexTransitive (gGraph G S)) :
    ∃ L R : Set (Vertex G S), point c 1 ∈ L ∧ L.ncard = r ∧ R.ncard = r ∧ R.Nonempty ∧
      Rectangle L R := by
  let x := point a 1
  let y := point b 1
  have adj : (gGraph G S).Adj x y := adj_pt _ _ _ f.ab
  obtain ⟨g,hg⟩ := vt x (point c 1)
  refine ⟨g '' (nbr a y),g '' (nbr b x),⟨x,⟨rfl,adj.symm⟩,hg⟩,?_,?_,
    ⟨g y,y,⟨rfl,adj⟩,rfl⟩,?_⟩
  · rw [g.injective.injOn.ncard_image,f.size _ y f.ab.symm]
  · rw [g.injective.injOn.ncard_image,f.size _ x f.ab]
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    exact g.map_adj_iff.mpr (rectangular p rfl rfl adj v hv w hw)

variable [Finite G]

theorem Frame.mono {L R : Set (Vertex G S)} (f : Frame a b c r) {s t : S}
    (l : L.ncard = r) (k : R.ncard = r) (left : ∀ x ∈ L, x.1 = s) (right : ∀ y ∈ R, y.1 = t)
    (ne : L.Nonempty) (ne' : R.Nonempty) (rect : Rectangle L R) : Permute s t := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := ne'
  have adj := rect _ hx _ hy
  apply permute_of_rect (left _ hx) (right _ hy) adj
  have hl := f.full s y (by rw [← left _ hx]; exact adj.1.symm) l
    fun u hu => ⟨left _ hu,(rect _ hu _ hy).symm⟩
  have hr := f.full t x (by rw [← right _ hy]; exact adj.1) k
    fun v hv => ⟨right _ hv,rect _ hx _ hv⟩
  rwa [hl,hr]

theorem Frame.mixed (f : Frame a b c r) (p : Permute a b)
    (vt : IsVertexTransitive (gGraph G S)) (ca : ¬Permute c a) (cb : ¬Permute c b) :
    ∃ R : Set (Vertex G S), R.ncard = r ∧ (∃ x ∈ R, x.1 = a) ∧ (∃ y ∈ R, y.1 = b) ∧
      (∀ x ∈ R, x.1 ≠ c) ∧ ∀ x ∈ R, ∀ y ∈ R, nbr c x = nbr c y := by
  obtain ⟨L,R,hc,l,k,ne,rect⟩ := f.block p vt
  have no (x : Vertex G S) (hx : x ∈ R) : x.1 ≠ c := (rect _ hc _ hx).1.symm
  have two (x : Vertex G S) (hx : x ∈ R) : x.1 = a ∨ x.1 = b := by
    rcases f.all x.1 with h|h|h
    · exact .inl h
    · exact .inr h
    exact (no _ hx h).elim
  have all' {t : S} (tag : ∀ v ∈ R, v.1 = t) (u : Vertex G S) (hu : u ∈ L) :
      nbr t u = R := by
    obtain ⟨v,hv⟩ := ne
    exact f.full _ _ (by rw [← tag _ hv];exact (rect _ hu _ hv).1) k
      fun w hw => ⟨tag _ hw,rect _ hu _ hw⟩
  have left (u : Vertex G S) (hu : u ∈ L) : u.1 = c := by
    rcases f.all u.1 with h|h|h
    · have tag : ∀ v ∈ R, v.1 = b :=
        fun v hv => (two _ hv).resolve_left (fun e => (rect _ hu _ hv).1 (h.trans e.symm))
      exact (cb (p.transfer f.bc.symm h (y := point c 1) rfl
        ((all' tag _ hu).trans (all' tag _ hc).symm))).elim
    · have tag : ∀ v ∈ R, v.1 = a :=
        fun v hv => (two _ hv).resolve_right (fun e => (rect _ hu _ hv).1 (h.trans e.symm))
      exact (ca (p.symm.transfer f.ac.symm h (y := point c 1) rfl
        ((all' tag _ hu).trans (all' tag _ hc).symm))).elim
    · exact h
  have fixed (v : Vertex G S) (hv : v ∈ R) : nbr c v = L :=
    f.full _ _ (no _ hv) l fun u hu => ⟨left _ hu,(rect _ hu _ hv).symm⟩
  refine ⟨R,k,?_,?_,no,fun x hx y hy => (fixed _ hx).trans (fixed _ hy).symm⟩
  · by_contra! h
    exact cb (f.mono l k left (fun v hv => (two _ hv).resolve_left (h _ hv)) ⟨_,hc⟩ ne rect)
  · by_contra! h
    exact ca (f.mono l k left (fun v hv => (two _ hv).resolve_right (h _ hv)) ⟨_,hc⟩ ne rect)


end
end Gillibert.General.Tri
end

section
/-! # Matching two layers within classes with equal neighborhoods

A single pair with equal third neighborhoods gives a matching of the
two layers within those classes, by applying Hall's theorem to their
simultaneous translates. -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
open Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}

structure Tour (a b c : S) (p : Equiv.Perm (Vertex G S)) : Prop where
  first : ∀ x : Vertex G S, x.1 = a → (p x).1 = c
  second : ∀ x : Vertex G S, x.1 = c → (p x).1 = b
  third : ∀ x : Vertex G S, x.1 = b → (p x).1 = a
  adj : ∀ x, (gGraph G S).Adj x (p x)
  same : ∀ x : Vertex G S, x.1 = a → nbr c x = nbr c (p (p x))

variable [Finite G]

theorem match_layers (vt : IsVertexTransitive (gGraph G S))
    {x y : Vertex G S} (ha : x.1 = a) (hb : y.1 = b) (same : nbr c x = nbr c y) :
    ∃ J : Vertex G S → Vertex G S, Set.InjOn J {u | u.1 = a} ∧
      ∀ u : Vertex G S, u.1 = a → (J u).1 = b ∧ nbr c u = nbr c (J u) := by
  obtain ⟨m,hm⟩ := pt_covers x
  obtain ⟨n,hn⟩ := pt_covers y
  rw [ha] at hm
  rw [hb] at hn
  let k := n*m⁻¹
  have shift (z : G) : nbr c (point a z) = nbr c (point b (k*z)) := by
    have h : nbr c (move (m⁻¹*z) x) = nbr c (move (m⁻¹*z) y) := by
      rw [move_nbr,move_nbr,same]
    rwa [← hm,← hn,move_point,move_point,mul_inv_cancel_left,← mul_assoc] at h
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (b:G))
  let R (i : Cycles (a:G)) (j : Cycles (b:G)) := nbr c ⟨a,i⟩ = nbr c ⟨b,j⟩
  have hall : ∃ e, Function.Injective e ∧ ∀ i, R i (e i) := by
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
    intro D
    apply Nat.le_of_mul_le_mul_right _ (orderOf_pos (a : G))
    rw [← Core.count_layer a D,equal_orders vt a b,← Core.count_layer b]
    apply card_le_card_of_injOn (k * ·) _ (mul_right_injective k).injOn
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,Quotient.mk _ z,(mem_filter.mp hz).2,shift z⟩⟩
  obtain ⟨e,inj,he⟩ := hall
  let i (u : Vertex G S) : Cycles (a : G) := Quotient.mk _ (pt_covers u).choose
  have eq (u : Vertex G S) (h : u.1 = a) : (⟨a,i u⟩ : Vertex G S) = u := by
    have h' := (pt_covers u).choose_spec
    exact (congrArg (fun t : S => point t (pt_covers u).choose) h.symm).trans h'
  refine ⟨fun u => ⟨b,e (i u)⟩,?_,?_⟩
  · intro u hu v hv h
    have h' := inj (sigma_mk_injective (β := fun s : S => Cycles (s : G)) h)
    exact (eq _ hu).symm.trans ((congrArg (fun j => (⟨a,j⟩ : Vertex G S)) h').trans (eq _ hv))
  · intro u hu
    exact ⟨rfl,(congrArg (nbr c) (eq u hu).symm).trans (he (i u))⟩

theorem Frame.tour (f : Frame a b c r) (vt : IsVertexTransitive (gGraph G S))
    {x y : Vertex G S} (ha : x.1 = a) (hb : y.1 = b) (same : nbr c x = nbr c y) :
    ∃ p, Tour a b c p := by
  have := finite_vertex (S := S)
  obtain ⟨J,inj,hJ⟩ := match_layers vt ha hb same
  let σ := Equiv.swap a c * Equiv.swap c b
  have aa : σ a = c := by simp [σ,Equiv.swap_apply_def,f.ac,f.ab]
  have cc : σ c = b := by simp [σ,Equiv.swap_apply_def,f.ab.symm,f.bc]
  have bb : σ b = a := by simp [σ]
  have ne (s : S) : σ s ≠ s := by
    rcases f.all s with rfl|rfl|rfl
    · rw [aa]; exact f.ac.symm
    · rw [bb]; exact f.ab
    · rw [cc]; exact f.bc
  obtain ⟨g,hg⟩ := Core.layer_permutation σ (fun s => equal_orders vt _ _) ne
  have pre (v : Vertex G S) (h : v.1 = c) : (g.symm v).1 = a :=
    σ.injective (by rw [← (hg (g.symm v)).1,g.apply_symm_apply,h,aa])
  let p := fun u : Vertex G S => if u.1 = c then J (g.symm u) else g u
  have tag (u : Vertex G S) : (p u).1 = σ u.1 := by
    by_cases h : u.1 = c
    · rw [show p u = J (g.symm u) from if_pos h,(hJ _ (pre u h)).1,h,cc]
    · rw [show p u = g u from if_neg h,(hg _).1]
  have pinj : Function.Injective p := by
    intro u v eq
    have same := σ.injective ((tag u).symm.trans ((congrArg Sigma.fst eq).trans (tag v)))
    by_cases h : v.1 = c
    · rw [show p u = J (g.symm u) from if_pos (same.trans h),
        show p v = J (g.symm v) from if_pos h] at eq
      exact g.symm.injective (inj (pre _ (same.trans h)) (pre v h) eq)
    · rw [show p u = g u from if_neg (fun e => h (same.symm.trans e)),
        show p v = g v from if_neg h] at eq
      exact g.injective eq
  refine ⟨Equiv.ofBijective p ⟨pinj,Finite.surjective_of_injective pinj⟩,
    fun u hu => (tag u).trans (by rw [hu,aa]),
    fun u hu => (tag u).trans (by rw [hu,cc]),
    fun u hu => (tag u).trans (by rw [hu,bb]),?_,?_⟩
  · intro u
    change (gGraph G S).Adj u (p u)
    by_cases h : u.1 = c
    · have h' : u ∈ nbr c (g.symm u) := ⟨h,by simpa using (hg (g.symm u)).2⟩
      rw [(hJ _ (pre _ h)).2] at h'
      rw [show p u = J (g.symm u) from if_pos h]
      exact h'.2.symm
    · rw [show p u = g u from if_neg h]
      exact (hg u).2
  · intro u h
    change nbr c u = nbr c (p (p u))
    have tag' : (g u).1 = c := (hg u).1.trans (by rw [h,aa])
    rw [show p u = g u from if_neg (by rw [h];exact f.ac),
      show p (g u) = J (g.symm (g u)) from if_pos tag',g.symm_apply_apply]
    exact (hJ _ h).2


end
end Gillibert.General.Tri
end

section
/-! # The mixed classes cover each third-layer neighborhood -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}

def Split (a b c : S) : Prop :=
  ∀ (z : G) (v : Vertex G S), (gGraph G S).Adj (point c z) v →
    nbr c v = nbr c (point a z) ∨ nbr c v = nbr c (point b z)

variable [Finite G]

theorem Frame.classes (f : Frame a b c r) (p : Permute a b)
    (vt : IsVertexTransitive (gGraph G S)) (ca : ¬Permute c a) (cb : ¬Permute c b) :
    Split a b c ∧ ∃ q, Tour a b c q := by
  have := finite_vertex (S := S)
  obtain ⟨R,k,⟨x,hx,tx⟩,⟨y,hy,ty⟩,_,eq⟩ := f.mixed p vt ca cb
  refine ⟨?_,f.tour vt tx ty (eq _ hx _ hy)⟩
  intro z v hv
  let N := (gGraph G S).neighborSet (point c z)
  have construct (t : S) (ne : t ≠ c) (u : Vertex G S) (hu : u ∈ R) (tu : u.1 = t) :
      ∃ D : Set (Vertex G S), D ⊆ N ∧ D.ncard = r ∧ ∀ w ∈ D, nbr c w = nbr c (point t z) := by
    obtain ⟨g,hg⟩ := move_to u (point t z) tu
    have same (w : Vertex G S) (hw : w ∈ move g '' R) : nbr c w = nbr c (point t z) := by
      obtain ⟨s,hs,rfl⟩ := hw
      rw [← hg,move_nbr,move_nbr,eq _ hs _ hu]
    refine ⟨move g '' R,?_,(move g).injective.injOn.ncard_image.trans k,same⟩
    intro w hw
    have h : point c z ∈ nbr c w := by rw [same _ hw]; exact ⟨rfl,adj_pt _ _ _ ne⟩
    exact h.2.symm
  obtain ⟨D,d,dk,hd⟩ := construct _ f.ac x hx tx
  obtain ⟨E,e,ek,he⟩ := construct _ f.bc y hy ty
  have dis : Disjoint D E := Set.disjoint_left.mpr fun w hw hw' =>
    ca (f.other p rfl rfl (adj_pt a b z f.ab) ((hd _ hw).symm.trans (he _ hw')))
  have all : D ∪ E = N := by
    apply Set.eq_of_subset_of_ncard_le (Set.union_subset d e)
    rw [Set.ncard_union_eq dis,dk,ek]
    exact (f.degree (point c z) rfl).le
  have h : v ∈ D ∪ E := all.symm ▸ (show v ∈ N from hv)
  exact h.imp (hd v) (he v)


end
end Gillibert.General.Tri
end

section
/-! # The mixed classes give interchangeable departures -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}
    {q : Equiv.Perm (Vertex G S)}

theorem Tour.back (t : Tour a b c q) (f : Frame a b c r) (u : Vertex G S) :
    (u.1 = a → (q.symm u).1 = b) ∧ (u.1 = b → (q.symm u).1 = c) ∧
    (u.1 = c → (q.symm u).1 = a) := by
  obtain ⟨v,rfl⟩ := q.surjective u
  rw [q.symm_apply_apply]
  rcases f.all v.1 with h|h|h
  · simp [t.first _ h,h,f.ac.symm,f.bc.symm]
  · simp [t.third _ h,h,f.ab,f.ac]
  · simp [t.second _ h,h,f.ab.symm,f.bc]

def code (a b c : S) (q : Equiv.Perm (Vertex G S)) (u : Vertex G S) :=
  (u.1, if u.1 = c then nbr c (q u) else if u.1 = b then nbr a u else nbr c u)

theorem Tour.edge (t : Tour a b c q) (f : Frame a b c r)
    (u v : Vertex G S) (same : code a b c q u = code a b c q v) :
    (gGraph G S).Adj u (q v) := by
  have tag : u.1 = v.1 := congrArg Prod.fst same
  rcases f.all v.1 with h|h|h
  · have eq : nbr c u = nbr c v := by
      simpa [code,tag,h,f.ac,f.ab] using same
    have mem : q v ∈ nbr c u := by rw [eq]; exact ⟨t.first _ h,t.adj _⟩
    exact mem.2
  · have eq : nbr a u = nbr a v := by
      simpa [code,tag,h,f.bc] using same
    have mem : q v ∈ nbr a u := by rw [eq]; exact ⟨t.third _ h,t.adj _⟩
    exact mem.2
  · have eq : nbr c (q u) = nbr c (q v) := by
      simpa [code,tag,h] using same
    have mem : u ∈ nbr c (q v) := by rw [← eq]; exact ⟨tag.trans h,(t.adj _).symm⟩
    exact mem.2.symm

theorem Tour.uniform (t : Tour a b c q) (f : Frame a b c r) (P : Vertex G S → Prop)
    (step : ∀ u, P u ↔ P (q u))
    (same : ∀ u v, code a b c q u = code a b c q v → (P u ↔ P v))
    (x y : Vertex G S) (hx : x.1 ≠ c) (hy : y.1 ≠ c)
    (equiv : nbr c x = nbr c y) : P x ↔ P y := by
  have reduce (u : Vertex G S) (hu : u.1 ≠ c) :
      ∃ v, code a b c q v = (a,nbr c u) ∧ (P u ↔ P v) := by
    rcases f.all u.1 with h|h|h
    · exact ⟨u,by simp [code,h,f.ac,f.ab],Iff.rfl⟩
    · let v := q.symm (q.symm u)
      have tv := (t.back f u).2.1 h
      have tag : v.1 = a := (t.back f _).2.2 tv
      have eq : q (q v) = u := by simp [v]
      have ne := t.same v tag
      rw [eq] at ne
      refine ⟨v,by simp [code,tag,f.ac,f.ab,ne],?_⟩
      exact ((step _).trans ((step (q v)).trans (by rw [eq]))).symm
    · exact (hu h).elim
  obtain ⟨s,hs,us⟩ := reduce _ hx
  obtain ⟨v,hv,yv⟩ := reduce _ hy
  exact us.trans ((same _ _ (by rw [hs,hv,equiv])).trans yv.symm)

theorem Tour.pair (t : Tour a b c q) (f : Frame a b c r) (p : Permute a b)
    (P : Vertex G S → Prop) (step : ∀ u, P u ↔ P (q u))
    (same : ∀ u v, code a b c q u = code a b c q v → (P u ↔ P v))
    (z : G) : P (point a z) ↔ P (point b z) := by
  let x := point a z
  let y := point b z
  let v := q.symm x
  have h : v.1 = b := (t.back f x).1 rfl
  have eq : q v = x := q.apply_symm_apply x
  have e : (gGraph G S).Adj v x := eq ▸ t.adj v
  have d : (gGraph G S).Adj y x := adj_pt _ _ _ f.ab.symm
  have sub (j k : Vertex G S) (hj : j.1 = b) (hk : k.1 = b)
      (jx : (gGraph G S).Adj j x) (kx : (gGraph G S).Adj k x) : nbr a j ⊆ nbr a k := by
    intro w hw
    exact ⟨hw.1,rectangular p.symm hj rfl jx k ⟨hk,kx.symm⟩ w hw⟩
  have cov : nbr a v = nbr a y :=
    Set.Subset.antisymm (sub _ _ h rfl e d) (sub _ _ rfl h d e)
  have he : code a b c q v = code a b c q y := by
    have hy : y.1 = b := rfl
    simp [code,h,hy,f.bc,cov]
  exact ((step v).trans (by rw [eq])).symm.trans (same _ _ he)

theorem Tour.path [Finite G] (t : Tour a b c q) (f : Frame a b c r) (p : Permute a b)
    (split : Split a b c) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  apply Core.switch_path q (code a b c q) (t.edge f)
  intro P step same
  refine Core.at_witness P ?_ hc
  intro z s u
  have ab := t.pair f p P step same z
  have ca : P (point c z) ↔ P (point a z) := by
    have tag : (q (point c z)).1 ≠ c := by rw [t.second _ rfl]; exact f.bc
    apply (step _).trans
    rcases split z _ (t.adj _) with h|h
    · exact t.uniform f P step same _ _ tag f.ac h
    · exact (t.uniform f P step same _ _ tag f.bc h).trans ab.symm
  have each (s : S) : P (point s z) ↔ P (point a z) := by
    rcases f.all s with h|h|h
    · rw [h]
    · rw [h]; exact ab.symm
    · rw [h]; exact ca
  exact (each _).trans (each _).symm


end
end Gillibert.General.Tri
end

section
/-! # One permuting pair suffices for three tags -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Finite G] {a b c : S} {r : ℕ}

theorem two_perm (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : Permute a b) (q : Permute a c) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  have : Nontrivial S := ⟨a,b,ab⟩
  obtain ⟨d,_,_,all⟩ := third three a b ab
  have e := ((all c).resolve_left ac.symm).resolve_left bc.symm
  subst d
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  apply Core.path_of_schedule hc vt σ cyc (σ a)
  intro s hs
  have out : s = a ∨ σ s = a := by
    by_cases h : s = a
    · exact .inl h
    have d := σ.injective.ne h
    have t := all s
    have u := all (σ s)
    have v := all (σ a)
    have := ne a
    have := ne s
    grind
  have both (t : S) (nt : t ≠ a) : Permute a t := by
    rcases (all t).resolve_left nt with h|h
    · rw [h]; exact p
    · rw [h]; exact q
  rcases out with h|h
  · subst s; exact both _ (ne _)
  · rw [h]
    exact (both _ (fun e => ne s (h.trans e.symm))).symm

theorem one_perm (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (a b : S) (ab : a ≠ b)
    (p : (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
      (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  obtain ⟨c,r,f⟩ := frame vt three a b ab
  change Permute a b at p
  by_cases ca : Permute c a
  · exact two_perm hc vt three ab f.ac f.bc p ca.symm
  by_cases cb : Permute c b
  · exact two_perm hc vt three ab.symm f.bc f.ac p.symm cb.symm
  obtain ⟨split,q,t⟩ := f.classes p vt ca cb
  exact t.path f p split hc


end
end Gillibert.General.Tri
end

section
/-!
For the descent by equal independent blow-ups only equality of
the sizes of open-neighborhood classes is needed. It passes to the
smaller graph even when its automorphisms are not specified.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V Y : Type} {Γ : SimpleGraph V} {Δ : SimpleGraph Y} {p : ℕ}

abbrev TwinSet (Γ : SimpleGraph V) (x : V) :=
  {y : V // Γ.neighborSet y = Γ.neighborSet x}

def EqualTwins (Γ : SimpleGraph V) : Prop :=
  ∀ x y, Nat.card (TwinSet Γ x) = Nat.card (TwinSet Γ y)

theorem equal_twins (vt : IsVertexTransitive Γ) : EqualTwins Γ := by
  intro x y
  obtain ⟨f,rfl⟩ := vt x y
  have move (g : Γ ≃g Γ) (u v : V) (e : Γ.neighborSet u = Γ.neighborSet v) :
      Γ.neighborSet (g u) = Γ.neighborSet (g v) := by
    ext z
    obtain ⟨a,rfl⟩ := g.surjective z
    simp only [SimpleGraph.mem_neighborSet,g.map_adj_iff]
    exact Set.ext_iff.mp e a
  let h : TwinSet Γ x ≃ TwinSet Γ (f x) := {
    toFun := fun u => ⟨f u,move f _ _ u.2⟩
    invFun := fun u => ⟨f.symm u,by simpa using move f.symm _ _ u.2⟩
    left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  exact Nat.card_congr h

theorem twin_size [Finite V] [Finite Y] (q : V → Y) (sur : Function.Surjective q)
    (pull : ∀ a b, Γ.Adj a b ↔ Δ.Adj (q a) (q b))
    (size : ∀ z, Nat.card {u // q u = z} = p) (x : V) :
    Nat.card (TwinSet Γ x) = Nat.card (TwinSet Δ (q x))*p := by
  have iff (y : V) : Γ.neighborSet y = Γ.neighborSet x ↔
      Δ.neighborSet (q y) = Δ.neighborSet (q x) := by
    constructor
    · intro e
      ext z
      obtain ⟨u,rfl⟩ := sur z
      simp only [SimpleGraph.mem_neighborSet,← pull]
      exact Set.ext_iff.mp e u
    · intro e
      ext z
      simp only [SimpleGraph.mem_neighborSet,pull]
      exact Set.ext_iff.mp e (q z)
  let h : TwinSet Γ x ≃ Σ z : TwinSet Δ (q x), {u // q u = z.val} := {
    toFun := fun y => ⟨⟨q y,(iff y).mp y.2⟩,⟨y,rfl⟩⟩
    invFun := fun z => ⟨z.2.1,(iff z.2.1).mpr (by rw [z.2.2];exact z.1.2)⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨y,hy⟩,⟨u,hu⟩⟩
      change q u=y at hu
      subst y
      rfl }
  let _ := Fintype.ofFinite (TwinSet Δ (q x))
  rw [Nat.card_congr h,Nat.card_sigma]
  simp [size,Nat.card_eq_fintype_card]

theorem EqualTwins.project [Finite V] [Finite Y] (eq : EqualTwins Γ)
    (q : V → Y) (sur : Function.Surjective q)
    (pull : ∀ a b, Γ.Adj a b ↔ Δ.Adj (q a) (q b))
    (size : ∀ z, Nat.card {u // q u = z} = p) (pos : 0 < p) : EqualTwins Δ := by
  intro x y
  obtain ⟨a,rfl⟩ := sur x
  obtain ⟨b,rfl⟩ := sur y
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [← twin_size q sur pull size,← twin_size q sur pull size,eq a b]

end Gillibert.Two
end

section
/-!
A nontrivial intersection of one cyclic stabilizer with the cyclic
commutator subgroup produces a complete bipartite block of size p by p.
The corresponding group of order p² is normal.
-/

open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {K A B X Y C : Subgroup G} {a b c : G}
    {p n : ℕ} {S : Set G} {s t : S}

structure Peel (A B X Y K : Subgroup G) (p : ℕ) : Prop where
  disj : A ⊓ B = ⊥
  left : X ≤ A
  right : Y ≤ B
  lc : Nat.card X = p
  rc : Nat.card Y = p
  prod : (K : Set G) = (X : Set G) * (Y : Set G)
  norm : K.Normal

theorem sub_normalize [Finite G] (K : Subgroup G) (g : G) (le : ∀ u ∈ K, g*u*g⁻¹ ∈ K) :
    g ∈ Subgroup.normalizer (K : Set G) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Subgroup.mem_map.mp hx
    exact le u hu
  · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]

theorem Frame.peel [Finite G] [C.Normal] [IsMulCommutative C]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (disj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥)
    (eq : orderOf a = orderOf b)
    (gen : C = Subgroup.zpowers c) (mem : twist a b ∈ C)
    (hp : p.Prime) (odd : p ≠ 2) (card : orderOf c = p^n)
    (hit : Subgroup.zpowers a ⊓ C ≠ ⊥) (outside : ¬ C ≤ Subgroup.zpowers a) :
    ∃ (X Y K : Subgroup G), Peel (Subgroup.zpowers a) (Subgroup.zpowers b) X Y K p ∧
      K ⊓ C ≤ Subgroup.zpowers (c^p) := by
  have int : Subgroup.zpowers a ⊓ Subgroup.zpowers c ≠ ⊥ := by rw [← gen]; exact hit
  obtain ⟨da,dc,ex⟩ := shared_peak hp card int
  have db : p ∣ orderOf b := eq ▸ da
  have bc : Subgroup.zpowers b ⊓ C = ⊥ := by
    rw [gen]; exact shared_disjoint hp card int disj
  let X := Subgroup.zpowers (peak a p)
  let y := peak b p
  let Y := Subgroup.zpowers y
  let K := X ⊔ Y
  have nx : X.Normal := by
    unfold X
    rw [ex]
    exact power_normal gen _
  have xa : X ≤ Subgroup.zpowers a := Subgroup.zpowers_le.mpr (peak_mem _ _)
  have xc : X ≤ C := by
    unfold X
    rw [ex,gen]
    exact Subgroup.zpowers_le.mpr (peak_mem _ _)
  have yb : Y ≤ Subgroup.zpowers b := Subgroup.zpowers_le.mpr (peak_mem _ _)
  have ky : y ∈ K := (show Y ≤ K from le_sup_right) (Subgroup.mem_zpowers _)
  have prod : (K : Set G) = (X : Set G) * (Y : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ Subgroup.le_normalizer_of_normal
  have turn_y : a⁻¹*y*a ∈ K := by
    let u := y⁻¹*(a⁻¹*y*a)
    have hu : u ∈ C := by
      simpa only [u,mul_assoc,inv_inv] using r.comm_mem hc mem y⁻¹ a⁻¹
    have py : y^p = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (peak_order db))
    have pu : u^(p^n) = 1 := by
      rw [← card,← Nat.card_zpowers,← gen]
      exact orderOf_dvd_iff_pow_eq_one.mp (C.orderOf_dvd_natCard hu)
    have drift0 : drift y u p = 1 := by
      rw [drift,show y*u = turn a y by unfold u; rw [turn_def, mul_inv_cancel_left],
        ← map_pow,py,map_one,inv_one,mul_one]
    have up := norm_kernel gen hp odd py hu pu drift0
    have ux : u ∈ X := by
      unfold X
      rw [ex]
      exact peak_covers dc (gen ▸ hu) up
    have uk : u ∈ K := (show X ≤ K from le_sup_left) ux
    simpa [u] using K.mul_mem ky uk
  have na : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [← (Subgroup.normalizer (K : Set G)).inv_mem_iff]
    apply sub_normalize
    intro u hu
    have le : K ≤ K.comap (MulAut.conj a⁻¹).toMonoidHom := by
      refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
      · intro w hw
        exact (show X ≤ K from le_sup_left) (nx.conj_mem _ hw _)
      · change a⁻¹*y*(a⁻¹)⁻¹ ∈ K
        rwa [inv_inv]
    exact le hu
  have nb : b ∈ Subgroup.normalizer (K : Set G) := by
    refine Subgroup.normalizer_inf_normalizer_le_normalizer_sup X Y
      ⟨Subgroup.le_normalizer_of_normal (Subgroup.mem_top b),?_⟩
    change b ∈ Subgroup.normalizer (Y : Set G)
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    unfold Y
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (b*y*b⁻¹) = Subgroup.zpowers y
    rw [setLike_mul_comm (Subgroup.mem_zpowers b) (show y ∈ Subgroup.zpowers b from
      peak_mem _ _),mul_inv_cancel_right]
  refine ⟨X,Y,K,⟨disj,xa,yb,(Nat.card_zpowers _).trans (peak_order da),
    (Nat.card_zpowers _).trans (peak_order db),prod,
    Subgroup.normalizer_eq_top_iff.mp (r.generate hc _ na nb)⟩,?_⟩
  have strict : X < Subgroup.zpowers c := by
    rw [← gen]
    exact lt_of_le_of_ne xc (fun e => outside (e ▸ xa))
  refine le_trans ?_ (power_gap hp card X strict)
  rintro z ⟨zk,zc⟩
  change z ∈ (K : Set G) at zk
  rw [prod] at zk
  obtain ⟨u,hu,v,hv,e⟩ := zk
  change u*v = z at e
  have vb : v ∈ Subgroup.zpowers b ⊓ C :=
    ⟨yb hv,(C.mul_mem_cancel_left (xc hu)).mp (by rwa [e])⟩
  rw [bc,Subgroup.mem_bot] at vb
  rw [← e,vb,mul_one]
  exact hu

end Gillibert.Two
end

section
/-!
Projecting by a rectangular subgroup yields two cyclic stabilizers
of the same order with trivial intersection again.
-/

open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {K A B X Y : Subgroup G} {a b : G}
    {p : ℕ} {S : Set G} {s t : S} {q : G →* H}

namespace Peel

theorem flip (h : Peel A B X Y K p) : Peel B A Y X K p := by
  refine ⟨(inf_comm B A).trans h.disj,h.right,h.left,h.rc,h.lc,?_,h.norm⟩
  ext u
  constructor
  · intro hu
    have e : u⁻¹ ∈ (X : Set G) * (Y : Set G) := h.prod ▸ K.inv_mem hu
    obtain ⟨x,hx,y,hy,eq⟩ := e
    exact ⟨y⁻¹,Y.inv_mem hy,x⁻¹,X.inv_mem hx,by
      change y⁻¹*x⁻¹ = u
      rw [← mul_inv_rev,show x*y = u⁻¹ from eq,inv_inv]⟩
  · rintro ⟨y,hy,x,hx,rfl⟩
    apply K.mul_mem
    · change y ∈ (K : Set G)
      rw [h.prod]
      exact ⟨1,X.one_mem,y,hy,one_mul _⟩
    · change x ∈ (K : Set G)
      rw [h.prod]
      exact ⟨x,hx,1,Y.one_mem,mul_one _⟩

theorem sub (h : Peel A B X Y K p) : X ≤ K := by
  intro x hx
  change x ∈ (K : Set G)
  rw [h.prod]
  exact ⟨x,hx,1,Y.one_mem,mul_one _⟩

theorem exact (h : Peel A B X Y K p) {x y : G} (hx : x ∈ A) (hy : y ∈ B)
    (e : x*y⁻¹ ∈ K) : x ∈ X := by
  change x*y⁻¹ ∈ (K : Set G) at e
  rw [h.prod] at e
  obtain ⟨u,hu,v,hv,eq⟩ := e
  have t : x = u*(v*y) := by
    rw [← mul_assoc,show u*v=x*y⁻¹ from eq,inv_mul_cancel_right]
  have z : v*y ∈ A ⊓ B := ⟨(A.mul_mem_cancel_left (h.left hu)).mp
    (by rw [← t]; exact hx),B.mul_mem (h.right hv) hy⟩
  rw [h.disj,Subgroup.mem_bot] at z
  rw [t,z,mul_one]
  exact hu

theorem intersection (h : Peel A B X Y K p) : K ⊓ A = X := by
  refine le_antisymm ?_ (le_inf h.sub h.left)
  rintro x ⟨hx,ha⟩
  exact h.exact ha B.one_mem (by simpa)

theorem disjoint (h : Peel A B X Y K p) (ker : q.ker = K) :
    A.map q ⊓ B.map q = ⊥ := by
  apply bot_unique
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hz.1
  obtain ⟨y,hy,e⟩ := Subgroup.mem_map.mp hz.2
  have t : x*y⁻¹ ∈ K := by rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp (by rw [ker]; exact h.sub (h.exact hx hy t)))

theorem projected_card (h : Peel A B X Y K p) (ker : q.ker = K) :
    p * Nat.card (A.map q) = Nat.card A := by
  let g := q.comp A.subtype
  have eq : g.ker = X.subgroupOf A := by
    ext x
    change q (x:G) = 1 ↔ (x:G) ∈ X
    rw [← MonoidHom.mem_ker,ker,← h.intersection,Subgroup.mem_inf]
    exact ⟨fun hx => ⟨hx,x.2⟩,And.left⟩
  have ck : Nat.card g.ker = p := by
    rw [eq,Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.left).toEquiv,h.lc]
  have rg : g.range = A.map q := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have e := g.ker.card_mul_index
  rwa [ck,Subgroup.index_eq_card,Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv,
    rg] at e

theorem projected_order (h : Peel (Subgroup.zpowers a) (Subgroup.zpowers b) X Y K p)
    (ker : q.ker = K) (hp : 0 < p) (ord : orderOf a = orderOf b) :
    orderOf (q a) = orderOf (q b) := by
  have l := h.projected_card ker
  have r := h.flip.projected_card ker
  rw [MonoidHom.map_zpowers,Nat.card_zpowers,Nat.card_zpowers,ord] at l
  rw [MonoidHom.map_zpowers,Nat.card_zpowers,Nat.card_zpowers] at r
  exact Nat.eq_of_mul_eq_mul_left hp (l.trans r.symm)

end Peel
end Gillibert.Two
end

section
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {K A B X Y : Subgroup G}
    {p : ℕ} {S : Set G} {s t : S} {q : G →* H}

theorem projected_point (q : G →* H) (s : S) (x : G) :
    vertexMap q (point s x) = point (tagMap q s) (q x) := by
  let y := (pt_covers (point s x)).choose
  have e : point s y = point s x := (pt_covers (point s x)).choose_spec
  change point (tagMap q s) (q y) = _
  rw [pt_eq,← map_inv,← map_mul]
  change q _ ∈ Subgroup.zpowers (q s)
  rw [← MonoidHom.map_zpowers]
  exact ⟨_,(pt_eq _ _ _).mp e,rfl⟩

theorem projected_surjective (q : G →* H) (sur : Function.Surjective q) :
    Function.Surjective (vertexMap (S := S) q) := by
  intro v
  obtain ⟨⟨_,u,hu,rfl⟩,x,rfl⟩ := vertex_as_point v
  obtain ⟨y,rfl⟩ := sur x
  exact ⟨point (⟨u,hu⟩ : S) y,projected_point _ _ _⟩

theorem projected_connected (q : G →* H) (sur : Function.Surjective q)
    (inj : Function.Injective (tagMap (S := S) q)) (hc : (gGraph G S).Connected) :
    (gGraph H (q '' S)).Connected := by
  let f : gGraph G S →g gGraph H (q '' S) := {
    toFun := vertexMap q
    map_rel' := by
      intro v w e
      obtain ⟨ne,u,h,k⟩ := (adj_iff_points _ _).mp e
      have a : vertexMap q v = point (tagMap q v.1) (q u) :=
        (congrArg (vertexMap q) h.symm).trans (projected_point _ _ _)
      have b : vertexMap q w = point (tagMap q w.1) (q u) :=
        (congrArg (vertexMap q) k.symm).trans (projected_point _ _ _)
      rw [a,b]
      exact adj_pt _ _ _ (fun eq => ne (inj eq)) }
  exact hc.map f (projected_surjective q sur)

namespace Peel

theorem lift_vertex (h : Peel (Subgroup.zpowers (s:G)) B X Y K p) (ker : q.ker = K)
    (inj : Function.Injective (tagMap (S := S) q))
    {v : Vertex G S} {u : G} (e : vertexMap q v = point (tagMap q s) (q u)) :
    ∃ y ∈ Y, point s (y*u) = v := by
  obtain ⟨r,x,rfl⟩ := vertex_as_point v
  rw [projected_point] at e
  have rs : r = s := inj (congrArg Sigma.fst e)
  subst r
  have em := (pt_eq _ _ _).mp e.symm
  change q x*(q u)⁻¹ ∈ Subgroup.zpowers (q s) at em
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp em
  have mk : ((s:G)^i)⁻¹*x*u⁻¹ ∈ K := by
    rw [← ker,MonoidHom.mem_ker,map_mul,map_mul,map_inv,map_inv,map_zpow,hi]
    group
  change ((s:G)^i)⁻¹*x*u⁻¹ ∈ (K : Set G) at mk
  rw [h.prod] at mk
  obtain ⟨a,ha,y,hy,eq⟩ := mk
  change a*y=((s:G)^i)⁻¹*x*u⁻¹ at eq
  refine ⟨y,hy,?_⟩
  rw [pt_eq,show x*(y*u)⁻¹ = (s:G)^i*a by
    calc
      _ = (s:G)^i*(((s:G)^i)⁻¹*x*u⁻¹)*y⁻¹ := by group
      _ = _ := by rw [← eq];group]
  exact (Subgroup.zpowers _).mul_mem
    ((Subgroup.zpowers _).zpow_mem (Subgroup.mem_zpowers _) _) (h.left ha)

theorem vertex_size (h : Peel (Subgroup.zpowers (s:G)) B X Y K p) (ker : q.ker = K)
    (inj : Function.Injective (tagMap (S := S) q)) (u : G) :
    Nat.card {v // vertexMap q v = point (tagMap q s) (q u)} = p := by
  let f : Y → {v // vertexMap q v = point (tagMap q s) (q u)} := fun y =>
    ⟨point s (y*u),by
      have ey : q y = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact h.flip.sub y.2)
      rw [projected_point,map_mul,ey,one_mul]⟩
  have bij : Function.Bijective f := by
    constructor
    · intro y z e
      have eq := (pt_eq s (y*u) (z*u)).mp (congrArg Subtype.val e)
      rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at eq
      have m : (z:G)*(y:G)⁻¹ ∈ Subgroup.zpowers (s:G) ⊓ B :=
        ⟨eq,h.right (Y.mul_mem z.2 (Y.inv_mem y.2))⟩
      rw [h.disj,Subgroup.mem_bot,mul_inv_eq_one] at m
      exact Subtype.ext m.symm
    · rintro ⟨v,e⟩
      obtain ⟨y,hy,t⟩ := h.lift_vertex ker inj e
      exact ⟨⟨y,hy⟩,Subtype.ext t⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans h.rc

theorem pull (h : Peel (Subgroup.zpowers (s:G)) (Subgroup.zpowers (t:G)) X Y K p)
    (ker : q.ker = K) (inj : Function.Injective (tagMap (S := S) q))
    (ne : s ≠ t) {v w : Vertex G S} {u : G}
    (l : vertexMap q v = point (tagMap q s) (q u))
    (r : vertexMap q w = point (tagMap q t) (q u)) :
    (gGraph G S).Adj v w := by
  obtain ⟨y,hy,rfl⟩ := h.lift_vertex ker inj l
  obtain ⟨x,hx,rfl⟩ := h.flip.lift_vertex ker inj r
  rw [Core.adj_product,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  refine ⟨ne,?_⟩
  have m : x*y⁻¹ ∈ K := K.mul_mem (h.sub hx) (K.inv_mem (h.flip.sub hy))
  change x*y⁻¹ ∈ (K : Set G) at m
  rw [h.flip.prod] at m
  obtain ⟨b,hb,a,ha,e⟩ := m
  exact ⟨b,h.right hb,a,h.left ha,e⟩

end Peel
end Gillibert.Two
end

section
/-!
A uniform independent blow-up of a graph with a Hamilton path on an
even number of vertices has a Hamilton path. Replace each consecutive
pair by an alternating list through its two fibres.
-/

open scoped Classical
namespace Gillibert.Two

variable {V Y : Type} {Γ : SimpleGraph V} {Δ : SimpleGraph Y} {q : V → Y} {p : ℕ}

private theorem repeated (A B : Fin p → V) (w : List (Fin p))
    (cross : ∀ i j, Γ.Adj (A i) (B j)) :
    let l := w.flatMap (fun i => [A i,B i])
    l.IsChain Γ.Adj ∧ (∀ u ∈ l.head?, ∃ i, A i = u) ∧ (∀ v ∈ l.getLast?, ∃ i, B i = v) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    let l := w.flatMap (fun j => [A j,B j])
    change ([A i,B i] ++ l).IsChain Γ.Adj ∧ _
    refine ⟨List.isChain_append.mpr ⟨by simp [cross],ih.1,?_⟩,?_,?_⟩
    · intro u hu v hv
      obtain ⟨j,rfl⟩ := ih.2.1 v hv
      simp only [List.getLast?_cons_cons,List.getLast?_singleton,Option.mem_def,
        Option.some.injEq] at hu
      subst u
      exact (cross _ _).symm
    · intro u hu
      exact ⟨i,Option.some.inj hu⟩
    · intro v hv
      change v ∈ ([A i,B i] ++ l).getLast? at hv
      by_cases e : l = []
      · rw [e,List.append_nil] at hv
        exact ⟨i,Option.some.inj hv⟩
      · rw [List.getLast?_append,List.getLast?_eq_some_getLast e] at hv
        exact ih.2.2 _ (by rw [show w.flatMap _ = l from rfl,List.getLast?_eq_some_getLast e];exact hv)

private theorem repeated_pair [Finite V] (size : ∀ y, Nat.card {v // q v = y} = p)
    (pos : 0 < p) (pull : ∀ u v, Δ.Adj (q u) (q v) → Γ.Adj u v)
    {a b : Y} (edge : Δ.Adj a b) :
    ∃ (l : List V) (u v : V), l.Nodup ∧ l.IsChain Γ.Adj ∧
      l.head? = some u ∧ l.getLast? = some v ∧ q u = a ∧ q v = b ∧
      ∀ x, x ∈ l ↔ q x = a ∨ q x = b := by
  let e (y : Y) : Fin p ≃ {v // q v = y} := (Finite.equivFinOfCardEq (size y)).symm
  let A (i : Fin p) := (e a i).val
  let B (i : Fin p) := (e b i).val
  have ha (i : Fin p) : q (A i) = a := (e a i).property
  have hb (i : Fin p) : q (B i) = b := (e b i).property
  have ab (i j : Fin p) : A i ≠ B j := fun t => edge.ne
    ((ha i).symm.trans ((congrArg q t).trans (hb j)))
  let l := (List.finRange p).flatMap (fun i => [A i,B i])
  have ne : l ≠ [] := List.ne_nil_of_mem (show A ⟨0,pos⟩ ∈ l from
    List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_cons_self⟩)
  obtain ⟨ch,h,t⟩ := repeated A B (List.finRange p)
    (fun i j => pull _ _ (by rw [ha,hb];exact edge))
  have hd := List.head?_eq_some_head ne
  have tl := List.getLast?_eq_some_getLast ne
  obtain ⟨i,hi⟩ := h _ hd
  obtain ⟨j,hj⟩ := t _ tl
  refine ⟨l,_,_,?_,ch,hd,tl,hi ▸ ha i,hj ▸ hb j,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [ab],List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
    intro i j ne
    apply List.disjoint_left.mpr
    intro u hu hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with he|he
    · exact ne ((e a).injective (Subtype.ext he))
    · exact ab _ _ he
    · exact ab _ _ he.symm
    · exact ne ((e b).injective (Subtype.ext he))
  · intro x
    constructor
    · intro hx
      obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact Or.inl (ha _)
      · exact Or.inr (hb _)
    · rintro (h|h)
      · obtain ⟨i,hi⟩ := (e a).surjective ⟨x,h⟩
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons.mpr (Or.inl (congrArg Subtype.val hi).symm)⟩
      · obtain ⟨i,hi⟩ := (e b).surjective ⟨x,h⟩
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (congrArg Subtype.val hi).symm))⟩

private theorem duplicate_list [Finite V] (size : ∀ y, Nat.card {v // q v = y} = p)
    (pos : 0 < p) (pull : ∀ u v, Δ.Adj (q u) (q v) → Γ.Adj u v)
    {w : List Y} (nd : w.Nodup) (ch : w.IsChain Δ.Adj) (even : w.length%2=0) :
    ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ (∀ u ∈ l.head?, w.head? = some (q u)) ∧
      ∀ x, x ∈ l ↔ q x ∈ w := by
  induction w using List.twoStepInduction with
  | nil => exact ⟨[],by simp⟩
  | singleton a => simp at even
  | cons_cons a b w ih _ =>
    have cc := ch.of_cons
    simp only [List.nodup_cons] at nd
    obtain ⟨l,ld,lc,lh,lm⟩ := ih nd.2.2 cc.of_cons (by simp only [List.length_cons] at even;omega)
    obtain ⟨u,i,j,ud,uc,hd,tl,hi,hj,um⟩ := repeated_pair size pos pull ch.rel
    refine ⟨u++l,List.nodup_append.mpr ⟨ud,ld,?_⟩,
      List.isChain_append.mpr ⟨uc,lc,?_⟩,?_,?_⟩
    · intro x hx z hy e
      subst z
      rcases (um x).mp hx with h|h
      · exact nd.1 (List.mem_cons_of_mem _ (h ▸ (lm x).mp hy))
      · exact nd.2.1 (h ▸ (lm x).mp hy)
    · intro x hx y hy
      simp only [tl,Option.mem_def,Option.some.injEq] at hx
      subst x
      have e := lh y hy
      apply pull
      rw [hj]
      cases w with
      | nil => simp at e
      | cons z w =>
        simp only [List.head?_cons,Option.some.injEq] at e
        rw [← e]
        exact cc.rel
    · intro x hx
      rw [List.head?_append,hd] at hx
      exact congrArg some (hi.symm.trans (congrArg q (Option.some.inj hx)))
    · intro x
      simp [um,lm,or_assoc]

theorem duplicate_path [Finite V] [Finite Y] [DecidableEq V] [DecidableEq Y]
    (size : ∀ y, Nat.card {v // q v = y} = p) (pos : 0 < p)
    (pull : ∀ u v, Δ.Adj (q u) (q v) → Γ.Adj u v)
    (even : Nat.card Y % 2 = 0)
    {x y : Y} {w : Δ.Walk x y} (hp : w.IsHamiltonian) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite Y
  obtain ⟨l,nd,ch,_,mem⟩ := duplicate_list size pos pull (w.isPath_def.mp hp.isPath)
    w.isChain_adj_support (by rw [hp.length_support,← Nat.card_eq_fintype_card]; exact even)
  have non : Nonempty {v // q v = x} := Nat.card_pos_iff.mp ((size x).symm ▸ pos) |>.1
  obtain ⟨⟨u,_⟩⟩ := non
  have all (v : V) : v ∈ l := (mem v).mpr (hp.mem_support _)
  exact path_of_order _ (List.ne_nil_of_mem (all u)) ch nd all

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {K X Y : Subgroup G}
    {p : ℕ} {S : Set G} {s t : S} {q : G →* H}

theorem even_layers [Finite G] (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    (ord : orderOf (s:G) = orderOf (t:G)) : Nat.card (Vertex G S) % 2 = 0 := by
  let f : Bool → S := fun d => if d then t else s
  have bij : Function.Bijective f := by
    constructor
    · intro d e h
      cases d <;> cases e <;> simp [f,ne,ne.symm] at h ⊢
    · intro u
      rcases all u with h|h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
  have size (u : S) : Nat.card (Cycles (s:G)) = Nat.card (Cycles (u:G)) := by
    rcases all u with e|e
    · rw [e]
    · rw [e]
      apply Nat.eq_of_mul_eq_mul_right (orderOf_pos (t:G))
      rw [General.classes_mul_order,← ord,General.classes_mul_order]
  let g (u : S) : Cycles (s:G) ≃ Cycles (u:G) :=
    (Finite.equivFin _).trans (Finite.equivFinOfCardEq (size u).symm).symm
  let h : Vertex G S ≃ S × Cycles (s:G) :=
    (Equiv.sigmaCongrRight g).symm.trans (Equiv.sigmaEquivProd _ _)
  rw [Nat.card_congr h,Nat.card_prod,← Nat.card_congr (Equiv.ofBijective f bij)]
  simp

theorem image_two (q : G →* H) (all : ∀ u : S, u = s ∨ u = t) :
    ∀ v : q '' S, v = tagMap q s ∨ v = tagMap q t := by
  rintro ⟨_,u,h,rfl⟩
  exact (all ⟨u,h⟩).imp (congrArg (tagMap q)) (congrArg (tagMap q))

theorem Peel.path [Finite G] [Finite H]
    (h : Peel (Subgroup.zpowers (s:G)) (Subgroup.zpowers (t:G)) X Y K p)
    (ker : q.ker = K) (sur : Function.Surjective q)
    (inj : Function.Injective (tagMap (S := S) q))
    (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    (ord : orderOf (s:G) = orderOf (t:G)) (hp : 0 < p)
    (path : HasPath (q '' S)) : HasPath S := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite (Vertex H (q '' S)) := finite_vertex
  obtain ⟨x,y,w,hw⟩ := path
  have neq : tagMap q s ≠ tagMap q t := fun e => ne (inj e)
  have size (u : Vertex H (q '' S)) : Nat.card {v // vertexMap q v = u} = p := by
    obtain ⟨d,z,rfl⟩ := vertex_as_point u
    obtain ⟨u,rfl⟩ := sur z
    rcases image_two q all d with e|e
    · rw [e];exact h.vertex_size ker inj u
    · rw [e];exact h.flip.vertex_size ker inj u
  refine duplicate_path size hp ?_ (even_layers neq (image_two q all)
    (h.projected_order ker hp ord)) hw
  intro u v e
  obtain ⟨diff,z,eu,ev⟩ := (adj_iff_points _ _).mp e
  obtain ⟨w,rfl⟩ := sur z
  rcases image_two q all (vertexMap q u).1 with l|l
  · have r := (image_two q all (vertexMap q v).1).resolve_left (fun eq => diff (l.trans eq.symm))
    rw [l] at eu
    rw [r] at ev
    exact h.pull ker inj ne eu.symm ev.symm
  · have r := (image_two q all (vertexMap q v).1).resolve_right (fun eq => diff (l.trans eq.symm))
    rw [l] at eu
    rw [r] at ev
    exact h.flip.pull ker inj ne.symm eu.symm ev.symm


end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {K X Y : Subgroup G}
    {p : ℕ} {S : Set G} {s t : S} {q : G →* H}

theorem Peel.equal_twins [Finite G] [Finite H]
    (h : Peel (Subgroup.zpowers (s:G)) (Subgroup.zpowers (t:G)) X Y K p)
    (ker : q.ker = K) (sur : Function.Surjective q)
    (inj : Function.Injective (tagMap (S := S) q))
    (ne : s ≠ t) (all : ∀ u : S, u=s ∨ u=t)
    (hp : 0 < p) (eq : EqualTwins (gGraph G S)) : EqualTwins (gGraph H (q '' S)) := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite (Vertex H (q '' S)) := finite_vertex
  refine eq.project (vertexMap q) (projected_surjective q sur) ?_ ?_ hp
  · intro u v
    constructor
    · intro e
      obtain ⟨neq,x,hu,hv⟩ := (adj_iff_points _ _).mp e
      have l : vertexMap q u = point (tagMap q u.1) (q x) :=
        (congrArg (vertexMap q) hu.symm).trans (projected_point _ _ _)
      have r : vertexMap q v = point (tagMap q v.1) (q x) :=
        (congrArg (vertexMap q) hv.symm).trans (projected_point _ _ _)
      rw [l,r]
      exact adj_pt _ _ _ (fun t => neq (inj t))
    · intro e
      obtain ⟨diff,z,eu,ev⟩ := (adj_iff_points _ _).mp e
      obtain ⟨w,rfl⟩ := sur z
      rcases image_two q all (vertexMap q u).1 with l|l
      · have r := (image_two q all (vertexMap q v).1).resolve_left (fun v => diff (l.trans v.symm))
        rw [l] at eu
        rw [r] at ev
        exact h.pull ker inj ne eu.symm ev.symm
      · have r := (image_two q all (vertexMap q v).1).resolve_right (fun v => diff (l.trans v.symm))
        rw [l] at eu
        rw [r] at ev
        exact h.flip.pull ker inj ne.symm eu.symm ev.symm
  · intro v
    obtain ⟨d,z,rfl⟩ := vertex_as_point v
    obtain ⟨u,rfl⟩ := sur z
    rcases image_two q all d with e|e
    · rw [e];exact h.vertex_size ker inj u
    · rw [e];exact h.flip.vertex_size ker inj u

end Gillibert.Two
end

section
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {s t : S}
    {A B X Y K : Subgroup G} {p : ℕ} {q : G →* H}

theorem Peel.size (h : Peel A B X Y K p) : Nat.card K=p^2 := by
  let f : X × Y → K := fun z => ⟨z.1*z.2,K.mul_mem (h.sub z.1.2) (h.flip.sub z.2.2)⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨u,v⟩ e
      have eq : (x:G)*y=(u:G)*v := congrArg Subtype.val e
      have mem : (u:G)⁻¹*x ∈ A ⊓ B := by
        refine ⟨h.left (X.mul_mem (X.inv_mem u.2) x.2),?_⟩
        change (u:G)⁻¹*x ∈ B
        rw [show (u:G)⁻¹*x=v*(y:G)⁻¹ by
          calc
            _ = (u:G)⁻¹*((x:G)*y)*(y:G)⁻¹ := by group
            _ = _ := by rw [eq,inv_mul_cancel_left]]
        exact h.right (Y.mul_mem v.2 (Y.inv_mem y.2))
      rw [h.disj,Subgroup.mem_bot,inv_mul_eq_one] at mem
      rw [mem] at eq
      exact Prod.ext (Subtype.ext mem.symm) (Subtype.ext (mul_left_cancel eq))
    · intro z
      have mem : (z:G) ∈ (X : Set G)*(Y : Set G) := h.prod ▸ z.2
      obtain ⟨x,hx,y,hy,e⟩ := mem
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext e⟩
  rw [← Nat.card_eq_of_bijective f bij,Nat.card_prod,h.lc,h.rc,pow_two]

theorem Peel.smaller [Finite G] (h : Peel A B X Y K p) (hp : p.Prime) :
    Nat.card (G ⧸ K) < Nat.card G := by
  rw [← Subgroup.index_eq_card,← K.card_mul_index,h.size]
  exact lt_mul_of_one_lt_left (by rw [Subgroup.index_eq_card];exact Nat.card_pos)
    (one_lt_pow₀ hp.one_lt (by decide))

theorem Peel.separate
    (h : Peel (Subgroup.zpowers (s:G)) (Subgroup.zpowers (t:G)) X Y K p)
    (r : Frame s t (s:G) (t:G)) (hc : (gGraph G S).Connected)
    (hp : p.Prime) (ker : q.ker=K)
    (non : commutator G ≠ ⊥) : Function.Injective (tagMap (S := S) q) := by
  have ne : tagMap q s ≠ tagMap q t := by
    intro same
    have e : q s=q t := congrArg Subtype.val same
    have dis := h.disjoint ker
    rw [MonoidHom.map_zpowers,MonoidHom.map_zpowers,e,inf_idem] at dis
    have tk : (t:G) ∈ K := by
      rw [← ker,MonoidHom.mem_ker,← Subgroup.mem_bot,← dis]
      exact Subgroup.mem_zpowers _
    have sk : (s:G) ∈ K := by
      rw [← ker,MonoidHom.mem_ker,e,← MonoidHom.mem_ker,ker]
      exact tk
    have size := h.size
    rw [r.generate hc _ sk tk,Subgroup.card_top] at size
    have : Fact p.Prime := ⟨hp⟩
    have : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq size
    exact non (commutator_eq_bot G)
  intro x y e
  rcases r.all x with hx|hx <;> rcases r.all y with hy|hy <;> rw [hx,hy] at e ⊢
  · exact (ne e).elim
  · exact (ne e.symm).elim

theorem cyclic_project (q : G →* H) (sur : Function.Surjective q)
    (cy : IsCyclic (commutator G)) : IsCyclic (commutator H) := by
  have e := map_commutator_eq G q
  rw [MonoidHom.range_eq_top.mpr sur,← commutator_def] at e
  rw [← e]
  exact isCyclic_of_surjective _ (q.subgroupMap_surjective _)

end Gillibert.Two
end

section
/-! # The three-tag case for cyclic derived subgroup of prime-power order -/
namespace Gillibert.General.Fan
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.General.Beam
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} {q r : ℕ}

theorem reduced (hc : (gGraph G S).Connected)
    (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (ord : ∀ s : S, orderOf (s:G) = r)
    (size : Nat.card S = 3) (odd : ¬ 2 ∣ r)
    (dj : ∀ s t : S, s ≠ t → Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have least (p : ℕ) (hp : p.Prime) (pd : p ∣ r) : Nat.card S ≤ p := by
    have ne : p ≠ 2 := fun eq => odd (eq ▸ pd)
    have := hp.two_le
    omega
  by_cases fr : ∀ s : S, Subgroup.zpowers (s:G) ⊓ commutator G = ⊥
  · exact Dash.free_all hc hq cy power ord least (fun s => disjoint_iff.mpr (fr s))
  push Not at fr
  obtain ⟨s,hs⟩ := fr
  obtain ⟨a,as'⟩ := exists_ne s
  obtain ⟨b,ab,sb,all⟩ := Tri.third size a s as'
  obtain ⟨c,gen⟩ := generator (N := commutator G)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n,card⟩ := power.exists_card_eq
  have ordc : orderOf c = q^n := by rwa [gen,Nat.card_zpowers] at card
  have clean (t : S) (ne : t ≠ s) : Disjoint (Subgroup.zpowers (t:G)) (commutator G) := by
    rw [gen]
    exact disjoint_iff.mpr (Two.shared_disjoint hq ordc (by rwa [← gen]) (dj s t ne.symm))
  obtain ⟨K,nk,idx,cut⟩ := get_kernel (generates hc) ord least a (clean a as')
  have sp : Spans (a:G) (b:G) (s:G) := by
    intro H ha hb h
    apply top_unique
    rw [← generates hc,Subgroup.closure_le]
    intro x hx
    rcases all ⟨x,hx⟩ with e|e|e
    · rw [show x = (a:G) from congrArg Subtype.val e];exact ha
    · rw [show x = (s:G) from congrArg Subtype.val e];exact h
    rw [show x = (b:G) from congrArg Subtype.val e];exact hb
  let D := Subgroup.zpowers (s:G) ⊓ commutator G
  have sub : D ≤ commutator G := inf_le_right
  have : IsCyclic D := Subgroup.isCyclic_of_le sub
  obtain ⟨d,hd⟩ := generator (N := D)
  have dm : d ∈ D := hd ▸ Subgroup.mem_zpowers _
  have norm : D.Normal := by rw [hd];exact Two.cyclic_sub_normal gen (sub dm)
  have large : 3 ≤ Nat.card D := by
    have nz : 0 < orderOf d := orderOf_pos _
    have ne : orderOf d ≠ 1 := fun e => hs (hd.trans (by
      rw [orderOf_eq_one_iff.mp e,Subgroup.zpowers_one_eq_bot]))
    have nd : orderOf d ≠ 2 := by
      intro e
      exact odd ((dvd_of_eq e.symm).trans
        ((orderOf_dvd_of_mem_zpowers dm.1).trans (dvd_of_eq (ord s))))
    rw [hd,Nat.card_zpowers]
    omega
  exact single hq cy power sb.symm as' ab.symm sp nk (fun t => idx.trans (ord t).symm)
    (fun t ne => disjoint_iff.mpr ((cut t).trans (disjoint_iff.mp (clean t ne))))
    (by rw [cut];exact norm) (by rw [cut];exact large)

theorem odd_three (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (hq : q.Prime) (cy : IsCyclic (commutator G)) (power : IsPGroup q (commutator G))
    (size : Nat.card S = 3) (a : S) (odd : ¬ 2 ∣ orderOf (a:G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  by_cases inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))
  · have := Two.common_normal hc
    let f := QuotientGroup.mk' (Two.common S)
    have ker : f.ker = Two.common S := QuotientGroup.ker_mk' _
    have surj : Function.Surjective f := QuotientGroup.mk'_surjective _
    have fi := Two.injOn_tags ker.le inj
    apply Two.reduced_transfer hc vt ker surj fi
    intro hc' v bot
    have h : Nat.card (f '' S) = 3 := fi.ncard_image.trans size
    have proj : IsPGroup q (commutator (G ⧸ Two.common S)) := by
      have m := map_commutator_eq G f
      rw [MonoidHom.range_eq_top.mpr surj,← commutator_def] at m
      rw [← m]
      exact power.map _
    have d := orderOf_map_dvd f (a:G)
    exact reduced hc' hq (Two.cyclic_project f surj cy) proj (fun t => equal_orders v t (Two.tagMap f a))
      h (fun u => odd (u.trans d)) (fun s t ne => (Tri.intersection v h s t ne).trans bot)
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨s,t,eq,ne⟩ := inj
  exact Tri.one_perm hc vt size s t ne (by rw [eq])


end
end Gillibert.General.Fan
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General
open scoped Classical

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro G grp fin S r hc vt ord k arg
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let a := Classical.arbitrary S
  obtain ⟨q,hq,cy,power,h⟩ := arg
  rcases h with ⟨three,odd⟩|⟨least,fr⟩
  · exact Fan.odd_three hc vt hq cy power three a (by rw [ord];exact odd)
  · exact Dash.free_all hc hq cy power ord least fr
end
