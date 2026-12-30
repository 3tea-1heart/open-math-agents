import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H1_R1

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
/-! # The action on point cliques

A prime-order permutation of a set of size less than p fixes every point.
For an action on coset vertices preserving the point cliques this local
observation propagates through the entire connected incidence structure.
-/
namespace Gillibert.General.Cones
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction
open scoped Classical Pointwise
noncomputable section

variable {G A X : Type} [Group G] [Group A] {S : Set G} {p : ℕ}

theorem fix_small [MulAction A X] (hp : p.Prime) {g : A} (pow : g^p = 1)
    (x : X) (U : Set X) (small : U.ncard < p) (fin : U.Finite)
    (closed : ∀ i : ℕ, (g^i) • x ∈ U) : g • x = x := by
  by_contra ne
  let f (i : Fin p) : U := ⟨_,closed i.val⟩
  have inj : Function.Injective f := by
    intro i j e
    let H := stabilizer A x
    have out : g ∉ H := fun h => ne h
    have mem : g^p ∈ H := by rw [pow];exact H.one_mem
    apply ManyPower.one_hit hp out mem (y := (g^i.val)⁻¹) i j
    · simp
    · rw [mem_stabilizer_iff,mul_smul]
      have eq : g^i.val • x = g^j.val • x := congrArg Subtype.val e
      rw [← eq,inv_smul_smul]
  have : Finite U := fin
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at le
  exact small.not_ge le

def cone (S : Set G) (x : G) : Set (Vertex G S) := Set.range fun s => point s x

def pencil (v : Vertex G S) : Set (Set (Vertex G S)) :=
  {C | v ∈ C ∧ ∃ x : G, C = cone S x}

theorem mem_cone (s : S) (x : G) : point s x ∈ cone S x := ⟨s,rfl⟩

theorem point_of_mem {v : Vertex G S} {x : G} (h : v ∈ cone S x) :
    point v.1 x = v := by
  obtain ⟨s,rfl⟩ := h
  rfl

theorem cone_size [Finite G] (S : Set G) (x : G) : (cone S x).ncard ≤ Nat.card S := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_surjective (fun s : S => (⟨_,mem_cone s x⟩ : cone S x)) ?_
  rintro ⟨_,s,rfl⟩
  exact ⟨s,rfl⟩

theorem pencil_size [Finite G] (v : Vertex G S) : (pencil v).ncard ≤ orderOf (v.1:G) := by
  obtain ⟨x,hx⟩ := pt_covers v
  let H := Subgroup.zpowers (v.1:G)
  have incl (t : H) : cone S (t.val*x) ∈ pencil v := by
    refine ⟨⟨v.1,?_⟩,_,rfl⟩
    exact (pt_eq _ _ _).mpr (show (t.val*x)*x⁻¹ ∈ H by
      rw [mul_inv_cancel_right];exact t.property) |>.symm.trans hx
  rw [← Nat.card_coe_set_eq,← Nat.card_zpowers]
  refine Nat.card_le_card_of_surjective (fun t : H => (⟨_,incl t⟩ : pencil v)) ?_
  rintro ⟨_,h,y,rfl⟩
  have hy := point_of_mem h
  refine ⟨⟨y*x⁻¹,(pt_eq _ _ _).mp (hx.trans hy.symm)⟩,Subtype.ext ?_⟩
  change cone S (y*x⁻¹*x) = cone S y
  rw [inv_mul_cancel_right]

variable [MulAction A (Vertex G S)]

def preserves (A : Type) [Group A] (S : Set G) [MulAction A (Vertex G S)] :=
  ∀ (f : A) (x : G), ∃ y : G, f • cone S x = cone S y

theorem fixed_vertices [Finite G] (hp : p.Prime) (small : Nat.card S < p)
    {f : A} (pow : f^p = 1) {x : G} (eq : f • cone S x = cone S x)
    (v : Vertex G S) (hv : v ∈ cone S x) : f • v = v := by
  have : Finite (Vertex G S) := finite_vertex
  apply fix_small hp pow v (cone S x) ((cone_size S x).trans_lt small) (Set.toFinite _)
  intro i
  have he : f^i • cone S x = cone S x :=
    (stabilizer A (cone S x)).pow_mem eq i
  exact he ▸ Set.smul_mem_smul_set (a := f^i) hv

theorem fixed_pencil [Finite G] (hp : p.Prime) (ord : ∀ s : S, orderOf (s:G) = p)
    (pr : preserves A S) {f : A} (pow : f^p = 1) {v : Vertex G S} (fv : f • v = v)
    {x : G} (eq : f • cone S x = cone S x) (vx : v ∈ cone S x)
    (y : G) (vy : v ∈ cone S y) : f • cone S y = cone S y := by
  by_cases e : cone S y = cone S x
  · rw [e,eq]
  have : Finite (Vertex G S) := finite_vertex
  let U := pencil v \ {cone S x}
  have small : U.ncard < p := by
    have le := pencil_size v
    rw [ord] at le
    rw [show U = _ from rfl,Set.ncard_sdiff_singleton_of_mem
      (show cone S x ∈ pencil v from ⟨vx,_,rfl⟩)]
    have := hp.pos
    omega
  apply fix_small hp pow (cone S y) U small (Set.toFinite _)
  intro i
  have h : f^i • v = v := (stabilizer A v).pow_mem fv i
  have k : f^i • cone S x = cone S x := (stabilizer A (cone S x)).pow_mem eq i
  refine ⟨⟨h ▸ Set.smul_mem_smul_set (a := f^i) vy,pr _ _⟩,?_⟩
  exact fun he => e (smul_left_cancel (f^i) (Eq.trans he k.symm))

end
end Gillibert.General.Cones
end

section
/-! # Prime-to-p order of every setwise point stabilizer -/
namespace Gillibert.General.Cones
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction
open scoped Classical Pointwise
noncomputable section

variable {G A : Type} [Group G] [Finite G] {S : Set G} {p : ℕ}
    [Group A] [MulAction A (Vertex G S)]
    (hc : (gGraph G S).Connected) (hp : p.Prime) (small : Nat.card S < p)
    (ord : ∀ s : S, orderOf (s:G) = p) (pr : preserves A S)
    (faithful : ∀ f : A, (∀ v : Vertex G S, f • v = v) → f = 1)
include hc hp small ord pr faithful

theorem trivial (f : A) (pow : f^p = 1) (eq : f • cone S 1 = cone S 1) :
    f = 1 := by
  let U := {x : G | f • cone S x = cone S x}
  have grow (s : S) (h : G) (hh : h ∈ Subgroup.zpowers (s:G))
      (x : G) (hx : x ∈ U) : h*x ∈ U := by
    have vx := mem_cone s x
    have vy : point s x ∈ cone S (h*x) := by
      have e : point s x = point s (h*x) :=
        (pt_eq _ _ _).mpr (by rw [mul_inv_cancel_right];exact hh)
      rw [e]
      exact mem_cone _ _
    have fv := fixed_vertices hp small pow hx _ vx
    exact fixed_pencil hp ord pr pow fv hx vx _ vy
  apply faithful
  intro v
  obtain ⟨x,hx⟩ := pt_covers v
  have vmem : v ∈ cone S x := ⟨v.1,hx⟩
  exact fixed_vertices hp small pow (Core.mem_of_connected hc U eq grow x) v vmem

theorem prime_to [Finite A] (f : A) (eq : f • cone S 1 = cone S 1) :
    Nat.Coprime p (orderOf f) := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨d,hd⟩
  have pos := orderOf_pos f
  rw [hd] at pos
  have posd : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have pow : (f^d)^p = 1 := by rw [← pow_mul,mul_comm,← hd,pow_orderOf_eq_one]
  have e := trivial hc hp small ord pr faithful _ pow ((stabilizer A (cone S 1)).pow_mem eq d)
  have le := Nat.le_of_dvd posd (orderOf_dvd_iff_pow_eq_one.mpr e)
  rw [hd] at le
  exact le.not_gt (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt posd)

theorem power_member [Finite A] {D : Subgroup A} (f : A)
    (eq : f • cone S 1 = cone S 1) (pow : f^p ∈ D) : f ∈ D := by
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (prime_to hc hp small ord pr faithful f eq)
  exact hm ▸ D.pow_mem pow m


end
end Gillibert.General.Cones
end

section
/-! # A normal subgroup containing one tag contains them all

Move the first label to the second. Its subgroup acts transitively on the
incident point cliques at the second label. Matching this action on one
clique leaves an element of order prime to p, hence trivial modulo the
normal subgroup.
-/
namespace Gillibert.General.Cones
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction
open scoped Classical Pointwise
noncomputable section

variable {G A : Type} [Group G] {S : Set G} {p : ℕ} [Group A]

structure Blend (S : Set G) (A : Type) [Group A] [MulAction A (Vertex G S)] where
  right : G →* A
  acts (g x : G) : right g • cone S x = cone S (x*g⁻¹)
  pr : preserves A S
  tr (a b : S) : ∃ f : A, f • point a 1 = point b 1
  faithful : ∀ f : A, (∀ v : Vertex G S, f • v = v) → f = 1

variable [MulAction A (Vertex G S)] (B : Blend S A)

theorem through (s : S) (x : G) :
    point s 1 ∈ cone S x ↔ x ∈ Subgroup.zpowers (s:G) := by
  constructor
  · intro h
    have e : point s x = point s 1 := point_of_mem h
    simpa using (pt_eq _ _ _).mp e.symm
  · intro h
    have e : point s 1 = point s x := (pt_eq _ _ _).mpr (by simpa)
    rw [e]
    exact mem_cone _ _

include B

theorem pullback {s t : S} {f : A} (h : f • point s 1 = point t 1) (x : G)
    (hx : x ∈ Subgroup.zpowers (t:G)) :
    ∃ y ∈ Subgroup.zpowers (s:G), f⁻¹ • cone S x = cone S y := by
  obtain ⟨y,hy⟩ := B.pr f⁻¹ x
  refine ⟨y,(through s y).mp ?_,hy⟩
  have e : f⁻¹ • point t 1 = point s 1 := by rw [← h,inv_smul_smul]
  rw [← hy]
  exact e ▸ Set.smul_mem_smul_set (a:=f⁻¹) ((through _ _).mpr hx)

theorem match_one {D : Subgroup A} [D.Normal] (s t : S) (inside : B.right s ∈ D) :
    ∃ d ∈ D, d • cone S 1 = B.right t • cone S 1 := by
  obtain ⟨f,h⟩ := B.tr s t
  obtain ⟨x,hx,ex⟩ := pullback B h 1 (Subgroup.one_mem _)
  obtain ⟨z,hz,ez⟩ := pullback B h (t:G)⁻¹
    (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
  have mem : B.right (z⁻¹*x) ∈ D :=
    (Subgroup.zpowers_le.mpr (show (s:G) ∈ D.comap B.right from inside))
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hz) hx)
  refine ⟨f * B.right (z⁻¹*x) * f⁻¹,Subgroup.Normal.conj_mem inferInstance _ mem f,?_⟩
  rw [mul_smul,mul_smul,ex,B.acts,mul_inv_rev,inv_inv,mul_inv_cancel_left,
    ← ez,smul_inv_smul,B.acts,one_mul]

variable [Finite G] [Finite A]
    (hc : (gGraph G S).Connected) (hp : p.Prime) (small : Nat.card S < p)
    (ord : ∀ s : S, orderOf (s:G) = p)
include hc hp small ord

theorem transfer {D : Subgroup A} [D.Normal] (s t : S) (inside : B.right s ∈ D) :
    B.right t ∈ D := by
  obtain ⟨d,hd,e⟩ := match_one B s t inside
  have eq : (d⁻¹ * B.right t) • cone S 1 = cone S 1 := by
    rw [mul_smul,← e,inv_smul_smul]
  refine (D.mul_mem_cancel_left (D.inv_mem hd)).mp
    (power_member hc hp small ord B.pr B.faithful _ eq ?_)
  apply (QuotientGroup.eq_one_iff _).mp
  rw [QuotientGroup.mk_pow,QuotientGroup.mk_mul,QuotientGroup.mk_inv,
    (QuotientGroup.eq_one_iff d).mpr hd,inv_one,one_mul,
    ← QuotientGroup.mk_pow,← map_pow,← ord t,pow_orderOf_eq_one,map_one,QuotientGroup.mk_one]


end
end Gillibert.General.Cones
end

section
/-! # A solvable point action forces the commutator subgroup to be semiregular

If a tag lies in the commutator subgroup, induction down the derived series
of the point action puts every right translation in every term.
-/
namespace Gillibert.General.Cones
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer Gillibert.Two.Product MulAction
open scoped Classical Pointwise
noncomputable section

local instance actionPowerDerived {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G A : Type} [Group G] [Finite G] {S : Set G} {p : ℕ}
    [Group A] [Finite A] [MulAction A (Vertex G S)] (B : Blend S A)
    (hc : (gGraph G S).Connected) (hp : p.Prime) (small : Nat.card S < p)
    (ord : ∀ s : S, orderOf (s:G) = p)
include B hc hp small ord

theorem derived (s : S) (bad : (s:G) ∈ commutator G) (n : ℕ) :
    (⊤ : Subgroup G).map B.right ≤ derivedSeries A n := by
  induction n with
  | zero => rw [derivedSeries_zero];exact le_top
  | succ n ih =>
    have inside : B.right s ∈ derivedSeries A (n+1) := by
      have m := Subgroup.mem_map_of_mem B.right bad
      rw [commutator,Subgroup.map_commutator] at m
      exact Subgroup.commutator_mono ih ih m
    rw [Subgroup.map_le_iff_le_comap,← Core.generates hc,Subgroup.closure_le]
    exact fun x hx => transfer B hc hp small ord s ⟨x,hx⟩ inside

theorem trivial_right [Group.IsSolvable A] (s : S) (bad : (s:G) ∈ commutator G)
    (g : G) : B.right g = 1 := by
  obtain ⟨n,h⟩ := Group.IsSolvable.solvable (G := A)
  have he := derived B hc hp small ord s bad n
  rw [h] at he
  exact he (Subgroup.mem_map_of_mem _ (Subgroup.mem_top g))

theorem semiregular [Group.IsSolvable A] : Semiregular (commutator G) (Vertex G S) := by
  intro g u fix v
  obtain ⟨s,x,rfl⟩ := Two.vertex_as_point u
  by_cases ne : (g:G) = 1
  · rw [Subgroup.smul_def,ne,one_smul]
  have fx := (ManyPower.fix_iff s x g.val).mp fix
  have neq : x * (g:G) * x⁻¹ ≠ 1 := by
    intro e
    have := congrArg (fun z => x⁻¹*z*x) e
    apply ne
    simpa [mul_assoc] using this
  have rel := Tri.generate_prime (by rw [ord s];exact hp) fx neq
  have bad : (s:G) ∈ commutator G := by
    rw [← Subgroup.zpowers_le,← rel,Subgroup.zpowers_le]
    exact Subgroup.Normal.conj_mem inferInstance _ g.property x
  obtain ⟨t,y,rfl⟩ := Two.vertex_as_point v
  have h := B.acts g y
  rw [trivial_right B hc hp small ord s bad,one_smul] at h
  have site : point t y ∈ cone S (y*(g:G)⁻¹) := h ▸ mem_cone _ _
  exact point_of_mem site


end
end Gillibert.General.Cones
end

section
/-! # Prime-order generators with a solvable group on the point cliques -/
namespace Gillibert.General.Cones
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer Gillibert.Two.Product MulAction
open scoped Classical Pointwise
noncomputable section

local instance actionPowerPrime {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G A : Type} [Group G] {S : Set G} {p : ℕ}

theorem powers (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s:G) = p) (x : G) : x^p ∈ commutator G := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
  have hx : x ∈ Subgroup.closure S := (Core.generates hc).symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy => rw [← map_pow,← ord ⟨y,hy⟩,pow_orderOf_eq_one,map_one]
  | one => rw [map_one,one_pow]
  | mul y z _ _ a b => rw [map_mul,mul_pow,a,b,mul_one]
  | inv y _ a => rw [map_inv,inv_pow,a,inv_one]

variable [Finite G] [Nontrivial S]

theorem common (hc : (gGraph G S).Connected) (hp : p.Prime) (small : Nat.card S ≤ p)
    (ord : ∀ s : S, orderOf (s:G) = p)
    (semi : Semiregular (commutator G) (Vertex G S)) :
    ∃ U : Subgroup G, Semiregular U (Vertex G S) ∧
      ∀ v : Vertex G S, orbit U v = {w | w.1 = v.1} := by
  have : Finite (Vertex G S) := finite_vertex
  have eq (v : Vertex G S) : orbit (⊤ : Subgroup G) v = {w | w.1 = v.1} := by
    rw [← ManyPower.right_orbit]
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g.val,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨⟨g,Subgroup.mem_top _⟩,rfl⟩
  have uniform : ManyPower.Uniform (⊤ : Subgroup G) (Vertex G S) := by
    intro x y
    rw [eq,eq,ManyPower.tag_count,ManyPower.tag_count]
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    calc
      _ = Nat.card G := by rw [← ord x.1,classes_mul_order]
      _ = _ := by rw [← ord y.1,classes_mul_order]
  obtain ⟨U,_,su,same⟩ := ManyPower.common hp uniform (ManyPower.tag_few small eq)
    le_rfl le_top semi le_rfl (fun x _ => powers hc ord x)
  exact ⟨U,su,fun x => (same x).trans (eq x)⟩

theorem p_semiregular (hc : (gGraph G S).Connected) (hp : p.Prime) (gp : IsPGroup p G)
    (small : Nat.card S ≤ p) (ord : ∀ s : S, orderOf (s:G) = p)
    (semi : Semiregular (commutator G) (Vertex G S)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨U,su,eq⟩ := common hc hp small ord semi
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have tour := cyclic_layers (gp.to_subgroup U)
    (ManyPower.tag_layers hc eq (fun u => ManyPower.right_stable u.val) σ cyc) su
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path
    (point (Classical.arbitrary S) 1)

theorem p_blend [Group A] [Finite A] [MulAction A (Vertex G S)] [Group.IsSolvable A]
    (hc : (gGraph G S).Connected) (hp : p.Prime) (gp : IsPGroup p G)
    (small : Nat.card S < p) (ord : ∀ s : S, orderOf (s:G) = p)
    (B : Blend S A) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian :=
  p_semiregular hc hp gp small.le ord (semiregular B hc hp small ord)


end
end Gillibert.General.Cones
end

section
/-! # Applying the point action to the original graph -/
namespace Gillibert.General.Cones
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p : ℕ}

def shift (S : Set G) : G →* (gGraph G S ≃g gGraph G S) where
  toFun g := Tri.move g⁻¹
  map_one' := by
    apply RelIso.ext
    intro v
    obtain ⟨s,x,rfl⟩ := Two.vertex_as_point v
    rw [inv_one,Tri.move_point,mul_one]
    rfl
  map_mul' := by
    intro g h
    apply RelIso.ext
    intro v
    obtain ⟨s,x,rfl⟩ := Two.vertex_as_point v
    rw [mul_inv_rev,RelIso.mul_apply,Tri.move_point,Tri.move_point,Tri.move_point,mul_assoc]

theorem shift_cone (g x : G) : shift S g • cone S x = cone S (x*g⁻¹) := by
  ext v
  constructor
  · intro h
    obtain ⟨_,⟨s,rfl⟩,rfl⟩ := Set.mem_smul_set.mp h
    exact ⟨s,(Tri.move_point _ _ _).symm⟩
  · rintro ⟨s,rfl⟩
    exact Set.mem_smul_set.mpr ⟨_,mem_cone s x,Tri.move_point _ _ _⟩

def of_group (L : Subgroup (gGraph G S ≃g gGraph G S))
    (right : ∀ g, shift S g ∈ L) (pr : preserves L S)
    (tr : ∀ u v : Vertex G S, ∃ f ∈ L, f u = v) : Blend S L where
  right := (shift S).codRestrict L right
  acts := shift_cone
  pr := pr
  tr a b := by
    obtain ⟨f,h,e⟩ := tr (point a 1) (point b 1)
    exact ⟨⟨f,h⟩,e⟩
  faithful _ h := Subtype.ext (RelIso.ext h)

def of_graph (vt : IsVertexTransitive (gGraph G S))
    (pr : preserves (gGraph G S ≃g gGraph G S) S) :
    Blend S (gGraph G S ≃g gGraph G S) where
  right := shift S
  acts := shift_cone
  pr := pr
  tr a b := vt (point a 1) (point b 1)
  faithful _ h := RelIso.ext h

variable [Finite G] [Nontrivial S]

theorem solvable (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (hp : p.Prime) (gp : IsPGroup p G) (small : Nat.card S < p)
    (ord : ∀ s : S, orderOf (s:G) = p)
    (pr : preserves (gGraph G S ≃g gGraph G S) S)
    (sol : Group.IsSolvable (gGraph G S ≃g gGraph G S)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have : Finite (gGraph G S ≃g gGraph G S) := DFunLike.finite _
  exact p_blend hc hp gp small ord (of_graph vt pr)


end
end Gillibert.General.Cones
end

section
/-! # Recognition of point cliques using triangles -/
namespace Gillibert.General.Cones
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two MulAction
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p : ℕ}

def triangles (S : Set G) :=
  ∀ u v w : Vertex G S, (gGraph G S).Adj u v → (gGraph G S).Adj v w →
    (gGraph G S).Adj w u → ∃ x : G, point u.1 x = u ∧ point v.1 x = v ∧ point w.1 x = w

theorem recognizable (tri : triangles S)
    (a b : S) (ne : a ≠ b)
    (clean : Subgroup.zpowers (a:G) ⊓ Subgroup.zpowers (b:G) ≤ Two.common S) :
    preserves (gGraph G S ≃g gGraph G S) S := by
  intro f x
  have tags := Finite.surjective_of_injective (point_tags_injective f x)
  obtain ⟨s,hs⟩ := tags a
  obtain ⟨t,ht⟩ := tags b
  let u := f (point s x)
  let v := f (point t x)
  have st : s ≠ t := fun e => ne (hs.symm.trans (e.symm ▸ ht))
  have uv : (gGraph G S).Adj u v := f.map_adj_iff.mpr (adj_pt _ _ _ st)
  obtain ⟨_,z,zu,zv⟩ := (adj_iff_points _ _).mp uv
  have all (r : S) : point (f (point r x)).1 z = f (point r x) := by
    by_cases rs : r = s
    · subst r; exact zu
    by_cases rt : r = t
    · subst r; exact zv
    let w := f (point r x)
    obtain ⟨y,yu,yv,yw⟩ := tri u v w uv
      (f.map_adj_iff.mpr (adj_pt _ _ _ (Ne.symm rt))) (f.map_adj_iff.mpr (adj_pt _ _ _ rs))
    have yz : y*z⁻¹ ∈ Two.common S := by
      change u.1 = a at hs
      change v.1 = b at ht
      apply clean
      rw [← hs,← ht]
      exact ⟨(pt_eq _ _ _).mp (zu.trans yu.symm),(pt_eq _ _ _).mp (zv.trans yv.symm)⟩
    exact ((pt_eq _ _ _).mpr (common_le w.1 yz)).trans yw
  refine ⟨z,Set.ext ?_⟩
  intro w
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_,⟨r,rfl⟩,rfl⟩
    exact ⟨_,all r⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨q,hq⟩ := tags r
    change (f (point q x)).1 = r at hq
    refine ⟨point q x,mem_cone _ _,?_⟩
    rw [← hq]
    exact (all q).symm

theorem clean_pair [Nontrivial S] (hp : p.Prime) (ord : ∀ s : S, orderOf (s:G) = p) :
    ∃ a b : S, a ≠ b ∧ Subgroup.zpowers (a:G) ⊓ Subgroup.zpowers (b:G) ≤ Two.common S := by
  let a := Classical.arbitrary S
  by_cases same : ∀ b : S, Subgroup.zpowers (a:G) = Subgroup.zpowers (b:G)
  · obtain ⟨b,ne⟩ := exists_ne a
    refine ⟨a,b,ne.symm,le_iInf ?_⟩
    intro s
    exact inf_le_left.trans (same s).le
  push Not at same
  obtain ⟨b,diff⟩ := same
  refine ⟨a,b,fun e => diff (by rw [e]),?_⟩
  intro y h
  by_cases e : y = 1
  · rw [e];exact Subgroup.one_mem _
  exact (diff ((Tri.generate_prime (by rw [ord a];exact hp) h.1 e).symm.trans
    (Tri.generate_prime (by rw [ord b];exact hp) h.2 e))).elim

theorem no_extra [Nontrivial S] (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (hp : p.Prime) (gp : IsPGroup p G)
    (small : Nat.card S < p) (ord : ∀ s : S, orderOf (s:G) = p)
    (tri : triangles S) (sol : Group.IsSolvable (gGraph G S ≃g gGraph G S)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  obtain ⟨a,b,ne,le⟩ := clean_pair hp ord
  exact solvable hc vt hp gp small ord (recognizable tri a b ne le) sol


end
end Gillibert.General.Cones
end

section
/-! # The single-orbit case of the prime-power theorem -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

theorem power_order {V : Type} [Finite V] [DecidableEq V] {Γ : SimpleGraph V}
    (hc : Γ.Connected) (vt : IsVertexTransitive Γ)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card V = p^n) :
    ∃ (u v : V) (q : Γ.Walk u v), q.IsHamiltonian := by
  let G := Γ ≃g Γ
  let K := (⊤ : Subgroup G)
  have : Finite G := DFunLike.finite _
  have : Fact p.Prime := ⟨hp⟩
  have : Nonempty V := hc.nonempty
  let a := Classical.arbitrary V
  have all (x y : V) : y ∈ orbit K x := by
    obtain ⟨g,e⟩ := vt x y
    exact ⟨⟨g,Subgroup.mem_top _⟩,e⟩
  have order (x : V) : (orbit K x).ncard = p^n := by
    have eq : orbit K x = Set.univ := Set.eq_univ_of_forall (all x)
    rw [eq,Set.ncard_univ,card]
  rcases subsingleton_or_nontrivial V with sub|nt
  · refine ⟨a,a,.nil,?_⟩
    intro w
    rw [Subsingleton.elim w a]
    simp
  have out (x : V) : ∃ y, Γ.Adj x y := by
    obtain ⟨y,ne⟩ := exists_ne x
    obtain ⟨u⟩ := hc.preconnected x y
    cases u with
    | nil => contradiction
    | cons h _ => exact ⟨_,h⟩
  have stable : Stable G Γ.Adj := fun g {_ _} h => g.map_adj_iff.mpr h
  have h : Layers K Γ.Adj :=
    ⟨graph_base hc out,fun g => stable g.val,fun {_ y z} _ _ => mem_orbit_iff.mp (all y z)⟩
  have : K.Normal := inferInstanceAs (⊤ : Subgroup G).Normal
  have tour := two_power_orbits (H := K) (G := G) vt
    ⟨a,a,fun z => .inl (all a z)⟩ stable h order
  exact tour.path a

theorem power_system {G : Type} [Group G] [Finite G] {S : Set G}
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    {p n m : ℕ} (hp : p.Prime) (tags : Nat.card S = p^m)
    (a : S) (card : Nat.card (Cycles (a:G)) = p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  let _ := Fintype.ofFinite S
  apply power_order hc vt hp (n := m+n)
  unfold Vertex
  rw [Nat.card_sigma]
  simp_rw [fun b : S => (equal_classes vt b a).trans card]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,tags,pow_add]


end
end Gillibert.General
end

section
/-! # The solvable automorphism case with three prime order tags -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p n : ℕ}

theorem power_solvable (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (three : Nat.card S = 3)
    (hp : p.Prime) (big : 3 ≤ p) (a : S) (card : Nat.card (Cycles (a:G)) = p^n)
    (order : orderOf (a:G) = p) (sol : Group.IsSolvable (gGraph G S ≃g gGraph G S)) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases big.eq_or_lt with e|lt
  · exact power_system hc vt hp (m:=1) (by rwa [pow_one,← e]) a card
  by_cases all : Cones.triangles S
  · have : Fact p.Prime := ⟨hp⟩
    have gp : IsPGroup p G := IsPGroup.iff_card.mpr
      ⟨n+1,by rw [← classes_mul_order (a:G),order,card,pow_succ]⟩
    exact Cones.no_extra hc vt hp gp (by omega)
      (fun s => (equal_orders vt s a).trans order) all sol
  unfold Cones.triangles at all
  push Not at all
  obtain ⟨u,v,w,uv,vw,wu,absent⟩ := all
  exact power_extra hc vt three hp big a card (order ▸ hp) u v w uv vw wu
    (by rintro ⟨x,h,k,l⟩;exact absent x h k l)


end
end Gillibert.General.Tri
end

section
/-! # Preserving tags when the graph is not arc-transitive

The stabilizer of a vertex acts transitively on the neighbors of any
specific tag, by the right action. With three tags, blending two such
orbits forces full arc transitivity.
-/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def turn (x y z : Vertex G S) : Prop :=
  ∃ g : gGraph G S ≃g gGraph G S, g x = x ∧ g y = z

theorem turn.symm {x y z : Vertex G S} (h : turn x y z) : turn x z y := by
  obtain ⟨g,f,rfl⟩ := h
  exact ⟨g.symm,g.symm_apply_eq.mpr f.symm,g.symm_apply_apply _⟩

theorem turn.trans {x y z w : Vertex G S} (h : turn x y z) (k : turn x z w) :
    turn x y w := by
  obtain ⟨g,f,rfl⟩ := h
  obtain ⟨u,v,rfl⟩ := k
  exact ⟨g.trans u,by rw [RelIso.trans_apply,f,v],rfl⟩

theorem turn.map {x y z : Vertex G S} (h : turn x y z) (f : gGraph G S ≃g gGraph G S) :
    turn (f x) (f y) (f z) := by
  obtain ⟨g,e,rfl⟩ := h
  exact ⟨(f.symm.trans g).trans f,by simp [e],by simp⟩

theorem turn_tag {x y z : Vertex G S} (xy : (gGraph G S).Adj x y)
    (xz : (gGraph G S).Adj x z) (h : y.1 = z.1) : turn x y z := by
  obtain ⟨_,u,xu,yu⟩ := (adj_iff_points _ _).mp xy
  obtain ⟨_,v,xv,zv⟩ := (adj_iff_points _ _).mp xz
  refine ⟨move (u⁻¹*v),?_,?_⟩
  · have eq := move_point (u⁻¹*v) x.1 u
    rwa [mul_inv_cancel_left,xu,xv] at eq
  · have eq := move_point (u⁻¹*v) y.1 u
    rwa [mul_inv_cancel_left,yu,h,zv] at eq

def separated (S : Set G) : Prop :=
  ∀ x y z : Vertex G S, (gGraph G S).Adj x y → (gGraph G S).Adj x z →
    turn x y z → y.1 = z.1

theorem fixed_of_separated (hc : (gGraph G S).Connected)
    (h : separated S) : fixed S = ⊤ := by
  apply top_unique
  rw [← Core.generates hc,Subgroup.closure_le]
  intro s hs
  have eq (x : G) : point (⟨s,hs⟩ : S) (s*x) = point ⟨s,hs⟩ x := by
    rw [eq_comm,pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  intro f x t
  by_cases e : (⟨s,hs⟩ : S) = t
  · rw [← e,eq]
  have u := adj_pt (⟨s,hs⟩ : S) t (s*x) e
  have v := adj_pt (⟨s,hs⟩ : S) t x e
  rw [eq] at u
  exact h _ _ _ (f.map_adj_iff.mpr u) (f.map_adj_iff.mpr v) ((turn_tag u v rfl).map f)

def arcs (S : Set G) : Prop :=
  ∀ x y u v : Vertex G S, (gGraph G S).Adj x y → (gGraph G S).Adj u v →
    ∃ f : gGraph G S ≃g gGraph G S, f x = u ∧ f y = v

variable [Finite G] (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3)
include vt three

theorem separated_of_no_arcs (no : ¬arcs S) : separated S := by
  intro x y z xy xz move
  by_contra ne
  have reach (a : Vertex G S) (xa : (gGraph G S).Adj x a) : turn x a z := by
    by_cases c : y.1 = a.1
    · exact (turn_tag xa xy c.symm).trans move
    exact turn_tag xa xz (last_color three x.1 y.1 a.1 z.1 xy.1 xa.1 c xz.1 ne)
  apply no
  intro i j k l ij kl
  obtain ⟨f,fi⟩ := vt i x
  obtain ⟨g,gk⟩ := vt k x
  obtain ⟨d,dx,dj⟩ := (reach (f j) (fi ▸ f.map_adj_iff.mpr ij)).trans
    (reach (g l) (gk ▸ g.map_adj_iff.mpr kl)).symm
  exact ⟨(f.trans d).trans g.symm,by rw [RelIso.trans_apply,RelIso.trans_apply,fi,dx,← gk,g.symm_apply_apply],by simp [dj]⟩

theorem power_nondirected (hc : (gGraph G S).Connected)
    {p n : ℕ} (hp : p.Prime) (big : 3 ≤ p)
    (a : S) (card : Nat.card (Cycles (a:G)) = p^n) (no : ¬arcs S) :
    ∃ (x y : Vertex G S) (q : (gGraph G S).Walk x y), q.IsHamiltonian :=
  power_fixed hc vt three hp big a card (fixed_of_separated hc
    (separated_of_no_arcs vt three no))


end
end Gillibert.General.Tri
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General
open scoped Classical

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro G grp fin S r hc vt ord k _ exceptional
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra no
  apply exceptional
  intro a p n hp card
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨m,hm⟩
    exact no (power_system hc vt hp hm a card)
  · intro small
    exact ⟨fun h => no (power_palette hc h hp small a card),
      fun h => no (power_auto hc vt hp small a card h)⟩
  · intro three big
    refine ⟨?_,?_,?_⟩
    · by_contra bad
      exact no (Tri.power_nondirected vt three hc hp big a card bad)
    · intro e sol
      exact no (Tri.power_solvable hc vt three hp big a card ((ord a).trans e) sol)
    · intro prime u v w uv vw wu
      by_contra bad
      apply no
      apply Tri.power_extra hc vt three hp big a card (by rw [ord]; exact prime) u v w uv vw wu
      rintro ⟨x,h,g,l⟩
      exact bad ⟨x,(Core.pt_rep_iff u x).mp h,(Core.pt_rep_iff v x).mp g,
        (Core.pt_rep_iff w x).mp l⟩
  · intro small e sol tri
    have : Fact p.Prime := ⟨hp⟩
    have gp : IsPGroup p G := IsPGroup.iff_card.mpr
      ⟨n+1,by rw [← classes_mul_order (a:G),ord,e,card,pow_succ]⟩
    apply no
    apply Cones.no_extra hc vt hp gp small (fun s => (ord s).trans e) _ sol
    intro u v w uv vw wu
    obtain ⟨x,h,g,l⟩ := tri u v w uv vw wu
    exact ⟨x,(Core.pt_rep_iff u x).mpr h,(Core.pt_rep_iff v x).mpr g,
      (Core.pt_rep_iff w x).mpr l⟩
end
