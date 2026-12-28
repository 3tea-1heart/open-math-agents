import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1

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
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S}

theorem twist_derived (a b : G) : twist a b ∈ commutator G := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker, map_twist,twist,inv_mul_eq_one,mul_comm]

theorem Frame.derived [IsCyclic (commutator G)] {a b : G}
    (r : Frame s t a b) (hc : (gGraph G S).Connected) :
    commutator G = Subgroup.zpowers (twist a b) := by
  apply r.cyclic_normal hc (twist_derived a b)
  intro L _ mem
  rw [commutator_def,Subgroup.commutator_le]
  exact fun u _ v _ => mem u v

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G] {K : Subgroup G}
    {L R : G → V} {x y z : G}

def Switch (x y z w : G) : Prop := w = y*z ∨ w = y*(x⁻¹*z)

structure DoubleCycle (Γ : SimpleGraph V) (K : Subgroup G) (L R : G → V) (x y : G) : Prop where
  left : Set.InjOn L K
  right : Set.InjOn R K
  disj : ∀ u v, L u ≠ R v
  base : ∀ u ∈ K, Γ.Adj (L u) (R u)
  step : ∀ u ∈ K, Γ.Adj (R u) (L (x*u))
  link : ∀ u ∈ K, Γ.Adj (R u) (L (y*u))
  gen : x ∈ K

theorem DoubleCycle.disjoint (d : DoubleCycle Γ K L R x y) (hz : z ∈ K)
    {w : G} (hw : w ∈ K) {v : V} (a : FiberPair L R x z v) (b : FiberPair L R x w v) :
    fiber x z = fiber x w := by
  obtain ⟨i,hi,e⟩ := a
  obtain ⟨j,hj,f⟩ := b
  have ik := fiber_inside d.gen hz hi
  have jk := fiber_inside d.gen hw hj
  have eq : i = j := by
    rcases e with e|e <;> rcases f with f|f
    · exact d.left ik jk (e.symm.trans f)
    · exact (d.disj _ _ (e.symm.trans f)).elim
    · exact (d.disj _ _ (f.symm.trans e)).elim
    · exact d.right ik jk (e.symm.trans f)
  exact (hi.symm.trans (congrArg (fiber x) eq)).trans hj

variable [Finite G]

theorem DoubleCycle.forward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R (x⁻¹*z)) (FiberPair L R x z) := by
  simpa only [one_mul] using fiber_segment d.left d.right d.disj d.gen hz 1
    ((Subgroup.zpowers x).one_mem) (by simpa using d.base) (by simpa using d.step)

theorem DoubleCycle.backward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R z) (FiberPair L R x z) := by
  have a : ∀ u ∈ K, Γ.Adj (L u) (R (x⁻¹*u)) := by
    intro u hu
    simpa using (d.step _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have b : ∀ u ∈ K, Γ.Adj (R (x⁻¹*u)) (L (x⁻¹*u)) :=
    fun u hu => (d.base _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have h := fiber_segment d.left d.right d.disj (K.inv_mem d.gen) hz x⁻¹
    (Subgroup.mem_zpowers _) a b
  have eq : FiberPair L R x⁻¹ z = FiberPair L R x z := by
    ext v
    simp only [FiberPair,fiber_eq,Subgroup.zpowers_inv]
  simpa only [inv_inv,inv_mul_cancel_left,eq] using h

theorem DoubleCycle.expand (d : DoubleCycle Γ K L R x y) (z : G) (w : List G)
    (inside : ∀ u ∈ z :: w, u ∈ K)
    (nd : ((z :: w).map (fiber x)).Nodup)
    (ch : (z :: w).IsChain (Switch x y)) :
    ∃ a : V, Segment Γ (L z) a (fun v => ∃ u ∈ z :: w, FiberPair L R x u v) := by
  induction w generalizing z with
  | nil =>
    have hz := inside z (by simp)
    exact ⟨_,by simpa using d.forward hz⟩
  | cons u w ih =>
    have hz := inside z (by simp)
    have hw : ∀ t ∈ u :: w, t ∈ K := fun t h => inside t (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨a,r,rn,rc,rh,rt,rm⟩ := ih _ hw nd.2 ch.of_cons
    have link : ∃ b, Γ.Adj b (L u) ∧ Segment Γ (L z) b (FiberPair L R x z) := by
      rcases (show Switch x y z u from ch.rel) with e|e
      · exact ⟨_,e.symm ▸ d.link _ hz,d.backward hz⟩
      · exact ⟨_,e.symm ▸ d.link _ (K.mul_mem (K.inv_mem d.gen) hz),d.forward hz⟩
    obtain ⟨b,e,l,ln,lc,lh,lt,lm⟩ := link
    refine ⟨a,l ++ r,?_,?_,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨ln,rn,?_⟩
      intro i hi j hj eq
      subst j
      obtain ⟨t,ht,tf⟩ := (rm i).mp hj
      exact nd.1 (List.mem_map.mpr ⟨t,ht,(d.disjoint hz (hw t ht) ((lm i).mp hi) tf).symm⟩)
    · refine List.isChain_append.mpr ⟨lc,rc,?_⟩
      simpa [lt,rh] using e
    · rw [List.head?_append,lh];rfl
    · rw [List.getLast?_append,rt];rfl
    · intro v
      simp only [List.mem_append,lm,rm,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem DoubleCycle.path [DecidableEq V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ v, ∃ t ∈ K, v = L t ∨ v = R t) (w : List G)
    (inside : ∀ u ∈ w, u ∈ K) (nd : (w.map (fiber x)).Nodup)
    (ch : w.IsChain (Switch x y))
    (span : ∀ t ∈ K, fiber x t ∈ w.map (fiber x)) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  cases w with
  | nil => exact (List.not_mem_nil (span 1 K.one_mem)).elim
  | cons z w =>
    obtain ⟨a,l,ld,lc,_,_,lm⟩ := d.expand _ _ inside nd ch
    have all (v : V) : v ∈ l := by
      obtain ⟨t,tk,e⟩ := cover v
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp (span t tk)
      exact (lm v).mpr ⟨u,hu,t,eq.symm,e⟩
    exact path_of_order _ (List.ne_nil_of_mem (all a)) lc ld all


end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G V : Type} [Group G] {K : Subgroup G} {Γ : SimpleGraph V} {x y : G}
    {L R : G → V}

structure Row (Γ : SimpleGraph V) (l r : List V) (s t u v : V) (P : V → Prop) : Prop where
  left : l.IsChain Γ.Adj
  right : r.IsChain Γ.Adj
  both : (l ++ r).Nodup
  start : l.head? = some s
  last : l.getLast? = some t
  start' : r.head? = some u
  last' : r.getLast? = some v
  span : ∀ a, a ∈ l ++ r ↔ P a

variable [Finite G] (D : DoubleCycle Γ K L R x y)
include D

theorem single_row {u z : G} (hz : z ∈ K) (same : fiber x u = fiber x z) :
    ∃ l r, Row Γ l r (L z) (L u) (R (x⁻¹*z)) (R u) (FiberPair L R x z) := by
  let a := fun i : ℕ => x^i*z
  let n := orderOf x
  have pos := orderOf_pos x
  let p := fun i : ℕ => [L (a i),R (a i)]
  let w := List.range n
  have inside (i : ℕ) : a i ∈ K := K.mul_mem (K.pow_mem D.gen _) hz
  have inj : Function.Injective (fun i : Fin n => a i) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (show i.val < _ from i.isLt)
      (show j.val < _ from j.isLt) (mul_right_cancel e))
  have nd : (w.flatMap p).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [p,D.disj], List.pairwise_lt_range.imp_of_mem ?_⟩
    intro i j hi hj hij
    have ne : a i ≠ a j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (inj (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    have l : L (a i) ≠ L (a j) := fun h => ne (D.left (inside _) (inside _) h)
    have r : R (a i) ≠ R (a j) := fun h => ne (D.right (inside _) (inside _) h)
    apply List.disjoint_left.mpr
    intro b hb he
    rcases (show b = L (a i) ∨ b = R (a i) by simpa [p] using hb) with rfl|rfl
    · simp [p,l,D.disj] at he
    · simp [p,r,Ne.symm (D.disj _ _)] at he
  have aux (q : List ℕ) (ch : q.IsChain (fun i j => Γ.Adj (R (a i)) (L (a j)))) :
      (q.flatMap p).IsChain Γ.Adj := by
    induction q with
    | nil => simp
    | cons i q ih =>
      rw [List.flatMap_cons]
      change (L (a i) :: R (a i) :: q.flatMap p).IsChain Γ.Adj
      refine List.isChain_cons_cons.mpr ⟨D.base _ (inside _),?_⟩
      cases q with
      | nil => simp
      | cons j q => exact List.isChain_cons_cons.mpr ⟨ch.rel,ih ch.of_cons⟩
  have ch : (w.flatMap p).IsChain Γ.Adj := by
    apply aux
    apply (List.isChain_range _ n).mpr
    intro i _
    simpa only [a,pow_succ',mul_assoc] using D.step _ (inside i)
  have span (b : V) : b ∈ w.flatMap p ↔ FiberPair L R x z b := by
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp h
      exact ⟨a i,fiber_power _ _ _,by simpa [p] using e⟩
    · rintro ⟨v,hv,e⟩
      obtain ⟨i,rfl⟩ := fiber_surj _ _ _ hv
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,by simpa [p,a] using e⟩
  have start : (w.flatMap p).head? = some (L z) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold w n
    rw [hm,List.range_succ_eq_map]
    simp [p,a]
  have stop : (w.flatMap p).getLast? = some (R (x⁻¹*z)) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have em : x^m = x⁻¹ := by
      apply (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← pow_succ',← Nat.succ_eq_add_one,← hm,pow_orderOf_eq_one]
    unfold w n
    rw [hm,List.range_succ,List.flatMap_append,List.getLast?_append]
    simp [p,a,em]
  obtain ⟨i,hi⟩ := fiber_surj _ _ _ same
  obtain ⟨l,r,hr⟩ := List.append_of_mem (show i.val ∈ w from List.mem_range.mpr i.isLt)
  let A := l.flatMap p ++ [L u]
  let B := R u :: r.flatMap p
  have eq : w.flatMap p = A ++ B := by
    have e : p i.val = [L u,R u] := by simp [p,a,hi]
    rw [hr,List.flatMap_append,List.flatMap_cons,e]
    simp [A,B]
  rw [eq] at nd ch start stop
  have nh : A.head? ≠ none := by simp [A]
  have nt : B.getLast? ≠ none := by simp [B]
  have hh : ∀ a b : Option V, a ≠ none → a.or b = a := by
    rintro (_|a) b h
    · exact (h rfl).elim
    · rfl
  rw [List.head?_append,hh _ _ nh] at start
  rw [List.getLast?_append,hh _ _ nt] at stop
  have link := List.isChain_append.mp ch
  refine ⟨A,B.reverse,link.1,?_,?_,start,?_,?_,?_,?_⟩
  · rw [List.isChain_reverse]
    exact link.2.1.imp (fun _ _ h => h.symm)
  · simpa only [List.nodup_append,List.nodup_reverse,List.mem_reverse] using nd
  · simp [A,List.getLast?_append]
  · simpa using stop
  · simp [B]
  · intro b
    simpa [eq] using span b

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A : Type} [AddCommGroup A] [Finite A] {g : A}

def Fills (g : A) := ∀ w : A, ∃ i : ℕ, i • g = w

namespace Fills
variable (h : Fills g)
include h

theorem bounded (w : A) : ∃ i : ℕ, i < addOrderOf g ∧ i • g = w := by
  obtain ⟨i,rfl⟩ := h w
  exact ⟨i % addOrderOf g,Nat.mod_lt _ (addOrderOf_pos _),by simp⟩

def index (w : A) : ℕ := (h.bounded w).choose

theorem pos (w : A) : h.index w < addOrderOf g := (h.bounded w).choose_spec.1
theorem hit (w : A) : h.index w • g = w := (h.bounded w).choose_spec.2

theorem step (w : A) (nz : w+g ≠ 0) : h.index (w+g) = h.index w + 1 := by
  have eq : h.index (w+g) • g = (h.index w + 1) • g := by rw [succ_nsmul,h.hit,h.hit]
  have lt : h.index w + 1 < addOrderOf g := by
    have le := h.pos w
    have e : h.index w + 1 ≠ addOrderOf g := fun e => nz (by
      rw [← h.hit (w+g),eq,e,addOrderOf_nsmul_eq_zero])
    omega
  rwa [nsmul_inj_mod,Nat.mod_eq_of_lt (h.pos _),Nat.mod_eq_of_lt lt] at eq

theorem tour : ∃ r : List A, r.Nodup ∧ (∀ w, w ∈ r) ∧
    r.IsChain (fun w z => z = w + g ∧ z ≠ 0) := by
  refine ⟨(List.range (addOrderOf g)).map (fun i => i • g),?_,?_,?_⟩
  · apply List.nodup_range.map_on
    intro i hi j hj eq
    rwa [nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.mod_eq_of_lt (List.mem_range.mp hj)] at eq
  · exact fun w => List.mem_map.mpr ⟨h.index w,List.mem_range.mpr (h.pos w),h.hit w⟩
  · rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i hi
    refine ⟨succ_nsmul _ _,?_⟩
    intro n
    have := Nat.le_of_dvd (Nat.succ_pos _) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr n)
    omega

end Fills

variable {V : Type} {Γ : SimpleGraph V} {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b)
include rows sep
omit [AddCommGroup A] [Finite A] in
theorem different {a b : A} {z : V} (ha : z ∈ l a) (hb : z ∈ r b) : False := by
  have e := sep a b z ((rows a).span z |>.mp (List.mem_append_left _ ha))
    ((rows b).span z |>.mp (List.mem_append_right _ hb))
  subst b
  exact (List.nodup_append.mp (rows a).both).2.2 z ha z hb rfl

omit [AddCommGroup A] [Finite A] in
theorem pieces_unique (p : A → A) (inj : Function.Injective p)
    (w : List A) (nd : w.Nodup) :
    (w.flatMap (fun a => l a ++ r (p a))).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp (rows a).both).1,
      (List.nodup_append.mp (rows (p a)).both).2.1,fun z hz c hc e =>
        different rows sep hz (e.symm ▸ hc)⟩
  · apply nd.imp_of_mem
    intro a b _ _ ne
    apply List.disjoint_left.mpr
    intro z h k
    rcases List.mem_append.mp h with ha|ha <;> rcases List.mem_append.mp k with hb|hb
    · exact ne (sep a b z (((rows a).span z).mp (List.mem_append_left _ ha))
        (((rows b).span z).mp (List.mem_append_left _ hb)))
    · exact different rows sep ha hb
    · exact different rows sep hb ha
    · exact ne (inj (sep _ _ z (((rows (p a)).span z).mp (List.mem_append_right _ ha))
        (((rows (p b)).span z).mp (List.mem_append_right _ hb))))

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A V : Type} {Γ : SimpleGraph V} {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

theorem order_parts {w : List A} {rel : A → A → Prop} (order : w.IsChain rel)
    (lists : A → List V) (chains : ∀ a, (lists a).IsChain Γ.Adj)
    (start stop : A → V) (first : ∀ a, (lists a).head? = some (start a))
    (last : ∀ a, (lists a).getLast? = some (stop a))
    (connect : ∀ a b, rel a b → Γ.Adj (stop a) (start b)) :
    (w.flatMap lists).IsChain Γ.Adj := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons]
    apply (chains a).append (ih order.of_cons)
    intro x hx y hy
    rw [last,Option.mem_def,Option.some.injEq] at hx
    subst x
    cases w with
    | nil => simp at hy
    | cons b w =>
      rw [List.flatMap_cons,List.head?_append,first] at hy
      have e : start b = y := Option.some.inj hy
      exact e ▸ connect a b order.rel

variable [AddCommGroup A] [Finite A] [DecidableEq V]
theorem connect {g : A} (gen : Fills g)
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b) (cover : ∀ z, ∃ a, P a z)
    (p : A ≃ A) (first : ∀ a, Γ.Adj (t a) (u (p a)))
    (second : ∀ a, a+g ≠ 0 → Γ.Adj (v (p a)) (s (a+g))) :
    ∃ (x y : V) (q : Γ.Walk x y), q.IsHamiltonian := by
  obtain ⟨w,nd,all,ch⟩ := gen.tour
  let lists := fun a => l a ++ r (p a)
  have chains (a) : (lists a).IsChain Γ.Adj := by
    apply (rows a).left.append (rows (p a)).right
    simpa [(rows a).last,(rows (p a)).start'] using first a
  have line : (w.flatMap lists).IsChain Γ.Adj := by
    apply order_parts ch lists chains s (fun a => v (p a))
    · intro a
      rw [show lists a = _ from rfl, List.head?_append,(rows a).start]
      rfl
    · intro a
      dsimp only [lists]
      rw [List.getLast?_append,(rows (p a)).last']
      rfl
    · rintro a b ⟨rfl,z⟩
      exact second _ z
  have span (z : V) : z ∈ w.flatMap lists := by
    obtain ⟨a,ha⟩ := cover z
    rcases List.mem_append.mp (((rows a).span z).mpr ha) with z|z
    · exact List.mem_flatMap.mpr ⟨a,all _,List.mem_append_left _ z⟩
    · exact List.mem_flatMap.mpr ⟨p.symm a,all _,List.mem_append_right _ (by simpa using z)⟩
  exact path_of_order _ (List.ne_nil_of_mem (span (s 0))) line
    (pieces_unique rows sep p p.injective w nd) span

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section

abbrev Color := Fin 3
variable {A : Type} [AddCommGroup A] (d : Color → A)

def total := d 0 + d 1 + d 2
def cost (l : List Color) : A := (l.map d).sum

structure Good (l : List Color) : Prop where
  start : l.head? = some 2
  stop : l.getLast? = some 2
  next : l.IsChain (· ≠ ·)

def Spell (m : ℕ) (u : A) :=
  ∃ l : List Color, Good l ∧ l.length + 1 = m ∧ cost d l = u

theorem extend {m : ℕ} {u : A} (h : Spell d m u) :
    Spell d (m+3) (u + total d) := by
  obtain ⟨l,g,e,rfl⟩ := h
  refine ⟨l ++ [0,1,2], ⟨?_,?_,?_⟩, ?_, ?_⟩
  · rw [List.head?_append,g.start]; rfl
  · rw [List.getLast?_append]; rfl
  · apply g.next.append (by decide)
    simp [g.stop]
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · simp [cost,total,add_assoc]

theorem two (k : ℕ) : Spell d (3*k+2) (k • total d + d 2) := by
  induction k with
  | zero =>
    exact ⟨[2],⟨rfl,rfl,by decide⟩,rfl,by simp [cost]⟩
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [succ_nsmul]; abel

theorem one (k : ℕ) : Spell d (3*(k+2)+1) ((k+2) • total d) := by
  induction k with
  | zero =>
    refine ⟨[2,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
    simp [cost,two_nsmul,total]
    abel
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [show k.succ+2=k+2+1 by omega,succ_nsmul]

def rules (m : ℕ) := m % 3 = 2 ∨ (m % 3 = 1 ∧ 7 ≤ m)

theorem spelling {m : ℕ} (possible : rules m) (zero : m • total d = 0) :
    ∃ (l : List Color), Good l ∧ l.length+1 = m ∧
      (3 • (cost d l + d 0) = d 2 + d 0 - 2 • d 1 ∨
       3 • (cost d l + d 0) = 2 • d 0 - d 1 - d 2) := by
  rcases possible with h | h
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*k+2 := ⟨m/3,by omega⟩
    obtain ⟨l,g,e,r⟩ := two d k
    refine ⟨l,g,e,.inl ?_⟩
    rw [add_smul,mul_smul] at zero
    rw [r,smul_add,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*(k+2)+1 := ⟨m/3-2,by omega⟩
    obtain ⟨l,g,e,r⟩ := one d k
    refine ⟨l,g,e,.inr ?_⟩
    rw [add_smul,mul_smul,one_smul] at zero
    rw [r,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

structure Rotates : Prop where
  spans : ∀ H : AddSubgroup A, (∀ i, d i ∈ H) → H = ⊤
  turn : ∃ f : A →+ A, f (d 0) = d 1 ∧ f (d 1) = d 2 ∧ f (d 2) = d 0

def base : AddSubgroup A := AddSubgroup.closure {d 0 - d 1, d 1 - d 2}
def layer := QuotientAddGroup.mk' (base d)
def width := addOrderOf (layer d (d 0))

theorem kill (x : A) : layer d x = 0 ↔ x ∈ base d :=
  QuotientAddGroup.eq_zero_iff _

theorem equal (i : Color) : layer d (d i) = layer d (d 0) := by
  have f : layer d (d 0) = layer d (d 1) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  have g : layer d (d 1) = layer d (d 2) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  fin_cases i
  · rfl
  · exact f.symm
  · exact (f.trans g).symm

theorem period_sum (h : Rotates d) : width d • total d = 0 := by
  obtain ⟨f,r,s,t⟩ := h.turn
  let g : A →+ A := AddMonoidHom.id A + f + f.comp f
  have g0 : g (d 0) = total d := by simp [g,r,s,total]
  have sub : base d ≤ g.ker := by
    rw [base,AddSubgroup.closure_le]
    intro x hx
    change x ∈ g.ker
    rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl <;>
      rw [AddMonoidHom.mem_ker,map_sub] <;> simp [g,r,s,t] <;> abel
  have mem : width d • d 0 ∈ base d := by
    rw [← kill,map_nsmul,width,addOrderOf_nsmul_eq_zero]
  rw [← g0,← map_nsmul]
  exact sub mem

theorem residue_cost (l : List Color) :
    layer d (cost d l) = l.length • layer d (d 0) := by
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    rw [show cost d (i::l) = d i + cost d l by simp [cost],
      map_add,equal d i,ih,List.length_cons,succ_nsmul,add_comm]

def Moves (u v x y : A) : Prop := y = x + u ∨ y = x + v

theorem march [Finite A] (N : AddSubgroup A) (u v : A) (hu : u ∈ N) (hv : v ∈ N)
    (gen : ∀ H : AddSubgroup A, u ∈ H → v ∈ H → N ≤ H) :
    ∃ r : List A, r.Nodup ∧ r.IsChain (Moves u v) ∧ ∀ x, x ∈ r ↔ x ∈ N := by
  let K := AddSubgroup.toSubgroup N
  let C := ({Multiplicative.ofAdd u, Multiplicative.ofAdd v} : Set (Multiplicative A))
  have sub : C ⊆ K := by
    rintro x (rfl|rfl)
    · exact hu
    · exact hv
  obtain ⟨l,nd,ch,h⟩ := Core.lists_of_chain K C sub (by
    intro L lt
    have le : ∃ c ∈ C, c ∉ L := by
      by_contra! e
      exact lt.not_ge (show N ≤ AddSubgroup.toSubgroup.symm L from
        gen _ (e (Multiplicative.ofAdd u) (by simp [C])) (e (Multiplicative.ofAdd v) (by simp [C])))
    obtain ⟨c,hc,cn⟩ := le
    exact ⟨c,hc,cn,Subgroup.mem_normalizer_iff.mpr (fun z => by
      rw [mul_comm c z,mul_inv_cancel_right])⟩)
  refine ⟨l.map Multiplicative.toAdd,nd.map Multiplicative.toAdd.injective,?_,?_⟩
  · rw [List.isChain_map]
    apply ch.imp
    rintro x y ⟨c,hc,rfl⟩
    rcases (show c = Multiplicative.ofAdd u ∨ c = Multiplicative.ofAdd v by simpa [C] using hc)
      with rfl | rfl
    · exact .inl (add_comm _ _)
    · exact .inr (add_comm _ _)
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (h z).mp hz
    · intro hx
      exact ⟨Multiplicative.ofAdd x,(h _).mpr hx,rfl⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def offsets : List Color → List A
  | [] => [0]
  | i::l => 0 :: (offsets l).map (d i + ·)

theorem progression (l : List Color) :
    (offsets d l).map (layer d) =
      (List.range (l.length+1)).map fun i : ℕ => i • layer d (d 0) := by
  induction l with
  | nil => simp [offsets]
  | cons i l ih =>
    rw [offsets,List.map_cons,List.map_map,map_zero,List.length_cons,
      List.range_succ_eq_map,List.map_cons,List.map_map,zero_smul]
    have e : layer d ∘ (d i + ·) = (layer d (d 0) + ·) ∘ layer d := by
      ext x
      simp only [Function.comp_apply,map_add,equal d i]
    rw [e,← List.map_map,ih,List.map_map]
    congr 2
    ext x
    simp [succ_nsmul,add_comm]

theorem fresh (l : List Color) (len : l.length+1 = width d) :
    ((offsets d l).map (layer d)).Nodup := by
  rw [progression,len]
  apply List.nodup_range.map_on
  intro i hi j hj eq
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hj
  unfold width at a b
  simpa only [nsmul_inj_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using eq

theorem reach [Finite A] (h : Rotates d) (x : A) :
    ∃ k : ℕ, k < width d ∧ k • layer d (d 0) = layer d x := by
  let L := (AddSubgroup.zmultiples (layer d (d 0))).comap (layer d)
  have gen : L = ⊤ := by
    apply h.spans
    intro i
    change layer d (d i) ∈ AddSubgroup.zmultiples (layer d (d 0))
    rw [equal d i]
    exact AddSubgroup.mem_zmultiples _
  have hx : x ∈ L := by rw [gen]; trivial
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (show layer d x ∈ AddSubgroup.zmultiples (layer d (d 0)) from hx)
  have pos : 0 < (width d : ℤ) := by exact_mod_cast addOrderOf_pos (layer d (d 0))
  have low := Int.emod_nonneg i (ne_of_gt pos)
  have high := Int.emod_lt_of_pos i pos
  refine ⟨(i % width d).toNat,by omega,?_⟩
  rw [← hi,← natCast_zsmul,Int.toNat_of_nonneg low]
  have e : (width d : ℤ) • layer d (d 0) = 0 := by
    rw [natCast_zsmul,width,addOrderOf_nsmul_eq_zero]
  symm
  calc
    i • layer d (d 0) =
      (i % width d + (width d : ℤ) * (i / width d)) • layer d (d 0) := by
        rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [add_smul,Int.mul_comm,mul_smul,e,smul_zero,add_zero]

theorem cover [Finite A] (h : Rotates d) (l : List Color) (len : l.length+1 = width d)
    (x : A) : ∃ t ∈ offsets d l, x - t ∈ base d := by
  obtain ⟨k,hk,e⟩ := reach d h x
  have hx : layer d x ∈ (offsets d l).map (layer d) := by
    rw [progression,len]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,e⟩
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
  exact ⟨t,ht,by rw [← kill,map_sub,et,sub_self]⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem gains {z : A} (triple :
    3 • (z + d 0) = d 2 + d 0 - 2 • d 1 ∨
    3 • (z + d 0) = 2 • d 0 - d 1 - d 2)
    (H : AddSubgroup A) (a : z + d 0 ∈ H) (b : z + d 1 ∈ H) :
    base d ≤ H := by
  have diff : d 0 - d 1 ∈ H := by simpa using H.sub_mem a b
  have m := H.nsmul_mem a 3
  have e : d 1 - d 2 ∈ H := by
    rcases triple with t | t
    · convert H.sub_mem diff m using 1
      rw [t]; abel
    · convert H.sub_mem m (H.nsmul_mem diff 2) using 1
      rw [t]; abel
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact diff
  · exact e

def Guide (l : List Color) (r : List A) : Prop :=
  r.Nodup ∧ r.IsChain (Moves (cost d l + d 0) (cost d l + d 1)) ∧ ∀ x, x ∈ r ↔ x ∈ base d

theorem guides [Finite A] (h : Rotates d) (possible : rules (width d)) :
    ∃ (l : List Color) (r : List A), Good l ∧ l.length+1 = width d ∧ Guide d l r := by
  obtain ⟨l,g,e,t⟩ := spelling d possible (period_sum d h)
  have inBase (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,nd,ch,span⟩ := march (base d) _ _ (inBase 0) (inBase 1) (gains d t)
  exact ⟨l,r,g,e,nd,ch,span⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def Link (a b : Color × A) : Prop := a.1 ≠ b.1 ∧ b.2 = a.2 + d b.1

def part : List Color → Color → A → List (Color × A)
  | [], i, x => [(i,x)]
  | j::l, i, x => (i,x) :: part l j (x+d j)

theorem part_first (l : List Color) (i : Color) (x : A) :
    (part d l i x).head? = some (i,x) := by cases l <;> rfl

theorem part_last (l : List Color) (i : Color) (x : A) :
    (part d l i x).getLast? = some ((i::l).getLast (by simp), x + cost d l) := by
  induction l generalizing i x with
  | nil => simp [part,cost]
  | cons j l ih =>
    rw [part,List.getLast?_cons,ih]
    simp [cost,add_assoc]

theorem part_values (l : List Color) (i : Color) (x : A) :
    (part d l i x).map Prod.snd = (offsets d l).map (x + ·) := by
  induction l generalizing i x with
  | nil => simp [part,offsets]
  | cons j l ih =>
    simp [part,offsets,ih,Function.comp_def,add_assoc]

theorem part_chain (l : List Color) (i : Color) (x : A)
    (ch : (i::l).IsChain (· ≠ ·)) : (part d l i x).IsChain (Link d) := by
  induction l generalizing i x with
  | nil => simp [part]
  | cons j l ih =>
    rw [part]
    apply List.isChain_cons.mpr
    refine ⟨?_,ih _ _ ch.of_cons⟩
    intro w hw
    rw [part_first,Option.mem_def,Option.some.injEq] at hw
    subst w
    exact ⟨ch.rel,rfl⟩

theorem Good.prepend {l : List Color} (g : Good l) {i : Color} (n : i ≠ 2) :
    (i::l).IsChain (· ≠ ·) := by
  apply List.isChain_cons.mpr
  simpa [g.start] using And.intro n g.next

theorem stop {l : List Color} (g : Good l) (i : Color) (x : A) :
    (part d l i x).getLast? = some (2, x + cost d l) := by
  rw [part_last]
  suffices (i::l).getLast (by simp) = 2 by simp [this]
  apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast]
  simp [List.getLast?_cons,g.stop]

def values (l : List Color) (r : List A) : List A :=
  r.flatMap fun x => (offsets d l).map (x+·)

theorem visit {l : List Color} (g : Good l)
    (x : A) (r : List A) (ch : (x::r).IsChain (Moves (cost d l + d 0) (cost d l + d 1)))
    (i : Color) (start : i ≠ 2) :
    ∃ w : List (Color × A), w.head? = some (i,x) ∧
      w.IsChain (Link d) ∧ w.map Prod.snd = values d l (x::r) := by
  induction r generalizing i x with
  | nil =>
    exact ⟨part d l i x,part_first _ _ _ _,part_chain _ _ _ _ (g.prepend start),
      by simp [values,part_values]⟩
  | cons y r ih =>
    obtain ⟨j,n,e⟩ : ∃ j : Color, j ≠ 2 ∧ y = x + (cost d l + d j) := by
      rcases (show Moves _ _ _ _ from ch.rel) with h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
    obtain ⟨z,head,tail,eq⟩ := ih _ ch.of_cons j n
    refine ⟨part d l i x ++ z,?_,?_,?_⟩
    · rw [List.head?_append,part_first]; rfl
    · apply (part_chain d _ _ _ (g.prepend start)).append tail
      intro a ha b hb
      rw [stop _ g,Option.mem_def,Option.some.injEq] at ha
      rw [head,Option.mem_def,Option.some.injEq] at hb
      subst a b
      exact ⟨Ne.symm n,e.trans (add_assoc _ _ _).symm⟩
    · rw [List.map_append,part_values,eq]
      rfl

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem no_repeat {l : List Color} {r : List A} (len : l.length+1 = width d)
    (m : Guide d l r) : (values d l r).Nodup := by
  obtain ⟨nd,_,mem⟩ := m
  have n := fresh d l len
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (List.Nodup.of_map _ n).map (fun _ _ h => add_left_cancel h),?_⟩
  apply nd.imp_of_mem
  intro x y hx hy ne
  apply List.disjoint_left.mpr
  intro z a b
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp b
  have t := congrArg (layer d) eq
  have kx := (kill d x).mpr ((mem x).mp hx)
  have ky := (kill d y).mpr ((mem y).mp hy)
  simp only [map_add,kx,ky,zero_add] at t
  have e := List.inj_on_of_nodup_map n hv hu t
  subst v
  exact ne (add_right_cancel eq.symm)

def Trace : Prop :=
  ∃ w : List (Color × A), w.IsChain (Link d) ∧ (w.map Prod.snd).Nodup ∧
    ∀ x : A, x ∈ w.map Prod.snd

theorem following [Finite A] (h : Rotates d) {l : List Color} {r : List A} (g : Good l)
    (len : l.length+1 = width d) (m : Guide d l r) : Trace d := by
  have n := no_repeat d len m
  obtain ⟨_,ch,mem⟩ := m
  cases r with
  | nil => exact (List.not_mem_nil ((mem 0).mpr (base d).zero_mem)).elim
  | cons u r =>
    obtain ⟨w,_,step,eq⟩ := visit d g u r ch 0 (by decide)
    refine ⟨w,step,eq.symm ▸ n,?_⟩
    intro x
    obtain ⟨t,ht,inside⟩ := cover d h l len x
    rw [eq,values,List.mem_flatMap]
    exact ⟨x-t,(mem _).mpr inside,List.mem_map.mpr ⟨t,ht,sub_add_cancel _ _⟩⟩

theorem order [Finite A] (h : Rotates d) (possible : rules (width d)) : Trace d := by
  obtain ⟨_,_,g,len,m⟩ := guides d h possible
  exact following d h g len m


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G]

def raw (x y : G) (i : Color) : G := (x^i.val)⁻¹ * (y*x) * x^i.val
def domain (x y : G) : Subgroup G :=
  Subgroup.closure (insert (x^3) (Set.range (raw x y)))
def inner (x y : G) : Subgroup G :=
  Subgroup.closure {x^3, raw x y 0 * (raw x y 1)⁻¹, raw x y 1 * (raw x y 2)⁻¹}

variable (x y : G)

theorem raw_zero : raw x y 0 = y*x := by simp [raw]
theorem cube : x^3 ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert _ _)
theorem inside (i : Color) : raw x y i ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self _))
theorem start : y*x ∈ domain x y := raw_zero x y ▸ inside x y 0

def pivot (i : Color) : domain x y := ⟨_,inside x y i⟩
def root : domain x y := ⟨_,cube x y⟩

theorem domain_sub {H : Subgroup G} (hx : x ∈ H) (hy : y ∈ H) : domain x y ≤ H := by
  rw [domain,Subgroup.closure_le]
  rintro a (rfl|⟨i,rfl⟩)
  · exact H.pow_mem hx 3
  · exact H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hx _)) (H.mul_mem hy hx)) (H.pow_mem hx _)

theorem norm : x⁻¹ ∈ Subgroup.normalizer (domain x y : Set G) := by
  have inv : ∀ a ∈ domain x y, x⁻¹ * a * x ∈ domain x y := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      rcases h with rfl|⟨i,rfl⟩
      · convert cube x y using 1; group
      · fin_cases i
        · convert inside x y 1 using 1; simp [raw,mul_assoc]
        · convert inside x y 2 using 1; simp [raw,pow_two,mul_assoc]
        · have e := (domain x y).mul_mem
            ((domain x y).mul_mem ((domain x y).inv_mem (cube x y)) (start x y)) (cube x y)
          convert e using 1
          simp [raw,pow_succ,mul_assoc]
    | one => simp
    | mul a b _ _ ha hb => simpa [mul_assoc] using (domain x y).mul_mem ha hb
    | inv a _ ha => simpa [mul_assoc] using (domain x y).inv_mem ha
  rw [Subgroup.mem_normalizer_iff,inv_inv]
  intro a
  refine ⟨inv a,fun h => ?_⟩
  have r := inv _ (inv _ h)
  have e := (domain x y).mul_mem ((domain x y).mul_mem (cube x y) r)
    ((domain x y).inv_mem (cube x y))
  convert e using 1
  group

theorem x_norm : x ∈ Subgroup.normalizer (domain x y : Set G) := by
  simpa using (Subgroup.normalizer (domain x y : Set G)).inv_mem (norm x y)

abbrev kernel := (Subgroup.zpowers x).subgroupOf (domain x y)
variable [IsMulCommutative (domain x y)]
abbrev Coord := Additive ((domain x y) ⧸ kernel x y)

def val (z : domain x y) : Coord x y :=
  Additive.ofMul (QuotientGroup.mk' (kernel x y) z)

theorem val_onto : Function.Surjective (val x y) :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

theorem val_zero (z : domain x y) : val x y z = 0 ↔ (z:G) ∈ Subgroup.zpowers x :=
  QuotientGroup.eq_one_iff _

theorem val_mul (z t : domain x y) :
    val x y (z*t) = val x y z + val x y t :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' (kernel x y)) z t)

theorem val_inv (z : domain x y) : val x y z⁻¹ = -val x y z :=
  congrArg Additive.ofMul (map_inv (QuotientGroup.mk' (kernel x y)) z)

theorem val_fiber (u v : domain x y) :
    fiber x u.val = fiber x v.val ↔ val x y u = val x y v := by
  rw [fiber_eq]
  change ((v*u⁻¹ : domain x y) : G) ∈ Subgroup.zpowers x ↔ _
  rw [← val_zero x y (v*u⁻¹),val_mul,val_inv,← sub_eq_add_neg,sub_eq_zero,eq_comm]

def dir (i : Color) : Coord x y := val x y (pivot x y i)
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem val_cube : val x y (root x y) = 0 :=
  (val_zero x y _).mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) 3)

theorem spans (H : AddSubgroup (Coord x y)) (sub : ∀ i, dir x y i ∈ H) : H = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨⟨z,hz⟩,rfl⟩ := val_onto x y t
  have aux (a : G) (ha : a ∈ domain x y) : ∀ k : a ∈ domain x y, val x y ⟨a,k⟩ ∈ H := by
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      intro k
      rcases h with rfl|⟨i,rfl⟩
      · change val x y (root x y) ∈ H
        rw [val_cube]; exact H.zero_mem
      · exact sub i
    | one =>
      intro k
      exact (val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _) |>.symm ▸ H.zero_mem
    | mul a b ha hb ia ib =>
      intro k
      change val x y (⟨a,ha⟩ * ⟨b,hb⟩) ∈ H
      rw [val_mul]; exact H.add_mem (ia ha) (ib hb)
    | inv a ha ia =>
      intro k
      change val x y (⟨a,ha⟩⁻¹) ∈ H
      rw [val_inv]; exact H.neg_mem (ia ha)
  exact aux z hz hz

def rotation : domain x y →* domain x y :=
  ((domain x y).normalizerMonoidHom ⟨x⁻¹,norm x y⟩).toMonoidHom

omit [IsMulCommutative (domain x y)] in
theorem rotated (v : domain x y) :
    (rotation x y v : G) = x⁻¹ * v * x := by
  change x⁻¹ * v.val * (x⁻¹)⁻¹ = _
  rw [inv_inv]

theorem rotation_ok : kernel x y ≤ (kernel x y).comap (rotation x y) := by
  intro v hv
  change (rotation x y v : G) ∈ Subgroup.zpowers x
  rw [rotated]
  exact (Subgroup.zpowers x).mul_mem
    ((Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers _)) hv)
    (Subgroup.mem_zpowers _)

def turn : Coord x y →+ Coord x y :=
  MonoidHom.toAdditive (QuotientGroup.map _ _ _ (rotation_ok x y))

theorem turn_val (u : domain x y) :
    turn x y (val x y u) = val x y (rotation x y u) := rfl

theorem turns : turn x y (dir x y 0) = dir x y 1 ∧ turn x y (dir x y 1) = dir x y 2 ∧
    turn x y (dir x y 2) = dir x y 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,mul_assoc]
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,pow_two,mul_assoc]
  · have eq : rotation x y (pivot x y 2) = (root x y)⁻¹ * (pivot x y 0) * root x y := by
      apply Subtype.ext
      rw [rotated]
      simp [pivot,root,raw,pow_succ,mul_assoc]
    rw [dir,turn_val,eq,mul_comm _ (pivot _ _ _),mul_assoc,inv_mul_cancel, mul_one]
    rfl

theorem rotates : Rotates (dir x y) :=
  ⟨spans x y,turn x y,turns x y⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem choices (i j : Color) (ne : i ≠ j) :
    ∃ h : domain x y, (h = 1 ∨ h = (root x y)⁻¹) ∧
      (x^i.val = x * x^j.val * (h : G) ∨ x⁻¹ * x^i.val = x * x^j.val * (h : G)) := by
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inr rfl,.inl (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp)⟩
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inr (by simp; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp [pow_two])⟩
  · exact (ne rfl).elim

variable [IsMulCommutative (domain x y)]

def Place (a : Color × Coord x y) (z : G) : Prop :=
  ∃ u : domain x y, val x y u = a.2 ∧ z = x^a.1.val * (u:G)

theorem occurs (a : Color × Coord x y) : ∃ z, Place x y a z := by
  obtain ⟨w,h⟩ := val_onto x y a.2
  exact ⟨_,w,h,rfl⟩

theorem jump {a b : Color × Coord x y} (step : Link (dir x y) a b)
    {z : G} (p : Place x y a z) : ∃ w, Switch x y z w ∧ Place x y b w := by
  obtain ⟨u,vu,rfl⟩ := p
  obtain ⟨h,kh,e⟩ := choices x y _ _ step.1
  have zero : val x y h = 0 := by
    rcases kh with rfl|rfl
    · exact (val_zero _ _ _).mpr (Subgroup.one_mem _)
    · rw [val_inv,val_cube,neg_zero]
  let v := pivot x y b.1 * h * u
  have hv : val x y v = b.2 := by
    rw [step.2,dir]
    simp only [v,val_mul,zero,add_zero,vu]
    rw [add_comm]
  refine ⟨x^b.1.val * (v:G),?_,v,hv,rfl⟩
  have eq : x^b.1.val * (v:G) = y * ((x * x^b.1.val * (h:G)) * (u:G)) := by
    simp [v,pivot,raw,mul_assoc]
  rw [eq]
  rcases e with e|e
  · exact .inl (by rw [e])
  · exact .inr (by rw [← mul_assoc x⁻¹,e])

theorem same {a b : Color × Coord x y} {z w : G}
    (az : Place x y a z) (bw : Place x y b w) :
    fiber x z = fiber x w ↔ a.2 = b.2 := by
  obtain ⟨u,vu,rfl⟩ := az
  obtain ⟨v,vv,rfl⟩ := bw
  rw [fiber_power,fiber_power,val_fiber,vu,vv]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative Pointwise
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem factors {z : G} (hz : z ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) :
    ∃ u : domain x y, fiber x u.val = fiber x z := by
  let X := Subgroup.zpowers x
  let D := domain x y
  have xn : X ≤ Subgroup.normalizer (D : Set G) := Subgroup.zpowers_le.mpr (x_norm _ _)
  let H : Subgroup G := {
    carrier := (X : Set G) * (D : Set G)
    one_mem' := ⟨1,X.one_mem,1,D.one_mem,one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn (X.inv_mem hc)) b).mp hb
      rw [inv_inv] at m
      exact ⟨a*c,X.mul_mem ha hc,_,D.mul_mem m hd,by group⟩
    inv_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn ha) _).mp (D.inv_mem hb)
      exact ⟨_,X.inv_mem ha,_,m,by group⟩ }
  have top : X ⊔ Subgroup.zpowers y ≤ H := by
    refine sup_le (fun z hz => ⟨z,hz,1,D.one_mem,mul_one _⟩) (Subgroup.zpowers_le.mpr ?_)
    have m := (Subgroup.mem_normalizer_iff.mp (xn (Subgroup.mem_zpowers x)) _).mp
      (start x y)
    exact ⟨_,X.inv_mem (Subgroup.mem_zpowers x),_,m,by group⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := top hz
  exact ⟨⟨b,hb⟩,(fiber_eq _ _ _).mpr (by simpa using ha)⟩

variable [IsMulCommutative (domain x y)]
abbrev Site := Color × Coord x y

theorem lift_chain (w : List (Site x y)) {a : Site x y} {z : G} (az : Place x y a z)
    (ch : (a::w).IsChain (Link (dir x y))) (nd : ((a::w).map Prod.snd).Nodup) :
    ∃ r : List G, (z::r).IsChain (Switch x y) ∧ ((z::r).map (fiber x)).Nodup ∧
      (∀ u ∈ z::r, ∃ b ∈ a::w, Place x y b u) ∧
      (∀ b ∈ a::w, ∃ u ∈ z::r, Place x y b u) := by
  induction w generalizing a z with
  | nil => exact ⟨[],by simp,by simp,by simpa using az,by simpa using az⟩
  | cons b w ih =>
    obtain ⟨v,e,q⟩ := jump x y ch.rel az
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨r,st,n,belongs,covered⟩ := ih q ch.of_cons nd.2
    refine ⟨v::r,List.isChain_cons_cons.mpr ⟨e,st⟩,?_,?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,n⟩
      intro m
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp m
      obtain ⟨c,hc,cq⟩ := belongs _ hu
      exact nd.1 (List.mem_map.mpr ⟨c,hc,(same x y cq az).mp eq⟩)
    · intro u h
      rcases List.mem_cons.mp h with rfl|hu
      · exact ⟨a,List.mem_cons_self,az⟩
      obtain ⟨c,hc,t⟩ := belongs _ hu
      exact ⟨c,List.mem_cons_of_mem _ hc,t⟩
    · intro c h
      rcases List.mem_cons.mp h with rfl|hc
      · exact ⟨z,List.mem_cons_self,az⟩
      obtain ⟨u,hu,t⟩ := covered _ hc
      exact ⟨u,List.mem_cons_of_mem _ hu,t⟩

theorem route_of_trace (t : Trace (dir x y)) :
    ∃ w : List G, (∀ a ∈ w, a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) ∧
      (w.map (fiber x)).Nodup ∧ w.IsChain (Switch x y) ∧
      ∀ a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, fiber x a ∈ w.map (fiber x) := by
  obtain ⟨w,step,n,span⟩ := t
  cases w with
  | nil => exact (List.not_mem_nil (span 0)).elim
  | cons a w =>
    obtain ⟨z,az⟩ := occurs x y a
    obtain ⟨r,ch,nd,bel,all⟩ := lift_chain x y w az step n
    refine ⟨z::r,?_,nd,ch,?_⟩
    · intro u hu
      obtain ⟨b,_,v,_,rfl⟩ := bel _ hu
      let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
      have h : x ∈ K := (Subgroup.zpowers_le.mp le_sup_left)
      exact K.mul_mem (K.pow_mem h _) (domain_sub x y h (Subgroup.zpowers_le.mp le_sup_right) v.2)
    · intro u hu
      obtain ⟨v,hv⟩ := factors x y hu
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp (span (val x y v))
      obtain ⟨r,hr,l,le,rfl⟩ := all _ hb
      exact List.mem_map.mpr ⟨_,hr,by
        rw [fiber_power,← hv,val_fiber,le,eq]⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
namespace Cuts
variable {G : Type} [Group G] (x y : G)

def delta : domain x y := pivot x y 2 * (root x y)⁻¹ * pivot x y 0

theorem delta_mul : x^2 * (delta x y : G) = y * (y*x) := by
  simp [delta,root,pivot,raw]
  group

variable [IsMulCommutative (domain x y)]

theorem delta_value : val x y (delta x y) = dir x y 2 + dir x y 0 := by
  rw [delta,val_mul,val_mul,val_inv,val_cube,neg_zero,add_zero]; rfl

variable [Finite G] (h : Fills (dir x y 2 + dir x y 0))

def v (w : Coord x y) : domain x y := (delta x y) ^ (h.index w)
def u (w : Coord x y) : domain x y := pivot x y 0 * v x y h (w - dir x y 0)
def z (w : Coord x y) : G := x^2 * (v x y h w : G)

theorem v_val (w : Coord x y) : val x y (v x y h w) = w := by
  have n (k : ℕ) : val x y (delta x y ^ k) = k • (dir x y 2 + dir x y 0) := by
    induction k with
    | zero =>
      rw [pow_zero,zero_smul]
      exact (val_zero x y _).mpr (Subgroup.one_mem _)
    | succ k ih => rw [pow_succ,val_mul,ih,delta_value,succ_nsmul]
  exact (n _).trans (h.hit w)

theorem u_val (w : Coord x y) : val x y (u x y h w) = w := by
  rw [u,val_mul,v_val]
  change dir x y 0 + (w - dir x y 0) = w
  abel

theorem together (w : Coord x y) : fiber x (u x y h w) = fiber x (z x y h w) := by
  rw [z,fiber_power,val_fiber,u_val,v_val]

theorem initial (w : Coord x y) :
    (u x y h w : G) = y * (x⁻¹ * z x y h (w - dir x y 0)) := by
  simp [u,pivot,raw_zero,z]
  group

theorem final (w : Coord x y) (nz : w + dir x y 2 ≠ 0) :
    z x y h (w + dir x y 2) = y * (u x y h w : G) := by
  have e : w + dir x y 2 = (w - dir x y 0) + (dir x y 2 + dir x y 0) := by abel
  have f : v x y h (w + dir x y 2) = delta x y * v x y h (w - dir x y 0) := by
    unfold v
    rw [e,h.step _ (e ▸ nz),pow_succ']
  rw [z,f,Subgroup.coe_mul,← mul_assoc,delta_mul]
  simp [u,pivot,raw_zero,mul_assoc]

end Cuts
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third.Cuts
open Gillibert.Two
noncomputable section
variable {G V : Type} [Group G] [Finite G] {Γ : SimpleGraph V} [DecidableEq V]
    {x y : G} [IsMulCommutative (domain x y)] {L R : G → V}

theorem path
    (D : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (all : ∀ a, ∃ t ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L t ∨ a = R t)
    (h : Fills (dir x y 2 + dir x y 0)) (gen : Fills (dir x y 2 - dir x y 0)) :
    ∃ (s t : V) (q : Γ.Walk s t), q.IsHamiltonian := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have sub : domain x y ≤ K :=
    domain_sub _ _ D.gen (Subgroup.zpowers_le.mp le_sup_right)
  have inz (w) : z x y h w ∈ K := K.mul_mem (K.pow_mem D.gen 2) (sub (v x y h w).2)
  choose l r rows using fun w => single_row D (inz w) (together x y h w)
  let p : Coord x y ≃ Coord x y := Equiv.subRight (dir x y 0)
  apply connect gen rows _ _ p
  · intro w
    change Γ.Adj (L (u x y h w)) (R (x⁻¹ * z x y h (w - dir x y 0)))
    rw [initial]
    exact (D.link _ (K.mul_mem (K.inv_mem D.gen) (inz _))).symm
  · intro w nz
    change Γ.Adj (R (u x y h (w - dir x y 0))) (L (z x y h (w + (dir x y 2 - dir x y 0))))
    have e : w + (dir x y 2 - dir x y 0) = w - dir x y 0 + dir x y 2 := by abel
    rw [e,final x y h _ (e ▸ nz)]
    exact D.link _ (sub (u x y h _).2)
  · intro a b q qa qb
    have e := D.disjoint (inz a) (inz b) qa qb
    rw [z,z,fiber_power,fiber_power,val_fiber,v_val,v_val] at e
    exact e
  · intro a
    obtain ⟨t,kt,pair⟩ := all a
    obtain ⟨b,hb⟩ := factors x y kt
    refine ⟨val x y b,t,?_,pair⟩
    rw [z,fiber_power,← hb,val_fiber,v_val]


end
end Gillibert.Third.Cuts
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
namespace Weave
variable {A V : Type} [AddCommGroup A] [Finite A] {Γ : SimpleGraph V}
    {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

structure Arc (Γ : SimpleGraph V) (w : List V) (x y : V) (J : V → Prop) : Prop where
  start : w.head? = some x
  stop : w.getLast? = some y
  line : w.IsChain Γ.Adj
  nd : w.Nodup
  span : ∀ a, a ∈ w ↔ J a

abbrev q (e : A) := QuotientAddGroup.mk' (AddSubgroup.zmultiples e)

def line (e x : A) := (List.range (addOrderOf e)).map (fun i => x + i • e)

theorem line_data (e x : A) :
    (line e x).head? = some x ∧ (line e x).getLast? = some (x-e) ∧
    (line e x).Nodup ∧ (line e x).IsChain (fun a b => b = a+e ∧ b ≠ x) ∧
    ∀ z, z ∈ line e x ↔ q e z = q e x := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (addOrderOf_pos e).ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [line,h,List.range_succ_eq_map]
  · have last : k • e = -e := eq_neg_of_add_eq_zero_left
      (by rw [← succ_nsmul,← Nat.succ_eq_add_one,← h,addOrderOf_nsmul_eq_zero])
    simp [line,h,List.range_succ,last,sub_eq_add_neg]
  · apply List.nodup_range.map_on
    intro i hi j hj eq
    simpa only [add_right_inj,nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.mod_eq_of_lt (List.mem_range.mp hj)] using eq
  · rw [line,List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i hi
    refine ⟨by rw [succ_nsmul,add_assoc],?_⟩
    intro z
    have d := Nat.le_of_dvd (Nat.succ_pos i) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show (i+1) • e = 0 by simpa using z))
    omega
  · intro z
    have ker (w : A) : q e w = 0 ↔ w ∈ AddSubgroup.zmultiples e := QuotientAddGroup.eq_zero_iff _
    rw [line,List.mem_map,← sub_eq_zero,← map_sub,ker,
      ← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨i,by abel⟩
    · rintro ⟨i,h⟩
      exact ⟨i % addOrderOf e,List.mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos _)),
        by simp [h]⟩

theorem stripe (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b)
    (e b x : A)
    (first : ∀ a, q e a = q e x → Γ.Adj (t a) (u (a-b)))
    (second : ∀ a, q e a = q e x → a+e ≠ x → Γ.Adj (v (a-b)) (s (a+e))) :
    ∃ w, Arc Γ w (s x) (v (x-e-b))
      (fun z => ∃ a, q e a = q e x ∧ (z ∈ l a ∨ z ∈ r (a-b))) := by
  let p := Equiv.subRight b
  let f := fun a => l a ++ r (a-b)
  obtain ⟨head,last,nd,ch,span⟩ := line_data e x
  refine ⟨(line e x).flatMap f,⟨?_,?_,?_,pieces_unique rows sep p p.injective _ nd,?_⟩⟩
  · cases h : line e x with
    | nil => simp [h] at head
    | cons a xs =>
      simp [h] at head
      subst a
      rw [List.flatMap_cons,List.head?_append]
      simp [f,(rows _).start]
  · obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp last
    rw [hy,List.flatMap_append,List.getLast?_append]
    simp [f,(rows _).last']
  · have step (a) (ha : a ∈ line e x) : (f a).IsChain Γ.Adj := by
      apply (rows a).left.append (rows (a-b)).right
      simpa [(rows a).last,(rows (a-b)).start'] using first a ((span _).mp ha)
    have aux (w : List A) (inside : ∀ z ∈ w, z ∈ line e x)
        (hs : w.IsChain (fun a b => b=a+e ∧ b ≠ x)) : (w.flatMap f).IsChain Γ.Adj := by
      induction w with
      | nil => simp
      | cons a w ih =>
        rw [List.flatMap_cons]
        apply (step a (inside _ List.mem_cons_self)).append
          (ih (fun z h => inside _ (List.mem_cons_of_mem _ h)) hs.of_cons)
        intro c hc d hd
        simp [f,(rows _).last'] at hc
        subst c
        cases w with
        | nil => simp at hd
        | cons z w =>
          simp [f,(rows _).start] at hd
          subst d
          obtain ⟨rfl,n⟩ := hs.rel
          exact second a ((span _).mp (inside _ List.mem_cons_self)) n
    exact aux _ (fun z h => h) ch
  · intro z
    simp only [List.mem_flatMap,span,f,List.mem_append]

end Weave
end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third.Weave
noncomputable section
variable {A V : Type} [AddCommGroup A] {Γ : SimpleGraph V}
    {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

theorem negative (e a b : A) : q (-e) a = q (-e) b ↔ q e a = q e b := by
  have eq (c) : q c a = q c b ↔ a-b ∈ AddSubgroup.zmultiples c := by
    rw [← sub_eq_zero,← map_sub]; exact QuotientAddGroup.eq_zero_iff _
  rw [eq,eq,AddSubgroup.zmultiples_neg]

theorem same (b c : A) : q (c-b) c = q (c-b) b := by
  rw [← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)

abbrev Grouping (l r : A → List V) (b c : A) (i : A ⧸ AddSubgroup.zmultiples (c-b))
    (z : V) := ∃ a, q (c-b) a = i ∧ (z ∈ l a ∨ z ∈ r (a-b))

def Initial (s t : A → V) (rev : Bool) (x : A) := if rev then t x else s x

variable (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b)
    (b c : A)

include rows sep in
theorem disjoint {i j} {z : V} (hi : Grouping l r b c i z) (hj : Grouping l r b c j z) : i=j := by
  obtain ⟨x,rfl,hx⟩ := hi
  obtain ⟨y,rfl,hy⟩ := hj
  rcases hx with a|a <;> rcases hy with d|d
  · exact congrArg (q _) (sep x y z ((rows x).span z |>.mp (List.mem_append_left _ a))
      ((rows y).span z |>.mp (List.mem_append_left _ d)))
  · exact (different rows sep a d).elim
  · exact (different rows sep d a).elim
  · exact congrArg (q _) (sub_left_inj.mp (sep _ _ z
      ((rows _).span z |>.mp (List.mem_append_right _ a))
      ((rows _).span z |>.mp (List.mem_append_right _ d))))

variable [Finite A] (first : ∀ a, Γ.Adj (t a) (u (a-b)))
    (second : ∀ a, a+c ≠ 0 → Γ.Adj (v a) (s (a+c)))
    (restoreL : ∀ a, Γ.Adj (u a) (s a)) (restoreR : ∀ a, Γ.Adj (v a) (t a))

include rows sep first second restoreL restoreR in
theorem strip_path (rev : Bool) (x : A)
    (start : q (c-b) x = 0 → x=0 ∧ rev=false) :
    ∃ (y : A) (w : List V) (j : V), q (c-b) y = q (c-b) x - q (c-b) b ∧
      Arc Γ w (Initial s t rev x) j (Grouping l r b c (q (c-b) x)) ∧
      Γ.Adj j (Initial s t (!rev) y) := by
  let e := c-b
  cases rev with
  | false =>
    have step (a) (h : q e a = q e x) (m : a+e ≠ x) :
        Γ.Adj (v (a-b)) (s (a+e)) := by
      have n : a+e ≠ 0 := by
        intro z
        have h' : q e x = 0 := by rw [← h,← show q e (a+e) = q e a by rw [map_add,
          show q e e = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples e),
          add_zero],z,map_zero]
        exact m (z.trans (start h').1.symm)
      rw [show a+e=a-b+c by unfold e;abel] at n ⊢
      exact second _ n
    obtain ⟨w,hn⟩ := stripe rows sep e b x (fun a _ => first a) step
    refine ⟨x-e-b,w,_,?_,hn,restoreR _⟩
    rw [map_sub,map_sub,show q (c-b) e = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _),sub_zero]
  | true =>
    have flip (a) : Row Γ (l a).reverse (r a).reverse (t a) (s a) (v a) (u a) (P a) := by
      have h := rows a
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [List.isChain_reverse]; exact h.left.imp (fun {_ _} x => x.symm)
      · rw [List.isChain_reverse]; exact h.right.imp (fun {_ _} x => x.symm)
      · simpa only [List.nodup_append,List.nodup_reverse,List.mem_reverse] using h.both
      · simpa using h.last
      · simpa using h.start
      · simpa using h.last'
      · simpa using h.start'
      · intro z; simpa using h.span z
    have front (a) (h : q (-e) a = q (-e) x) : Γ.Adj (s a) (v (a-c)) := by
      have n : a ≠ 0 := by
        intro z
        rw [z] at h
        have k : q e x = 0 := by rw [(negative _ _ _).mp h.symm,map_zero]
        cases (start k).2
      simpa using (second (a-c) (by simpa using n)).symm
    have back (a) (_ : q (-e) a = q (-e) x) (_ : a + -e ≠ x) :
        Γ.Adj (u (a-c)) (t (a + -e)) := by
      have h := (first (a + -e)).symm
      rwa [show a + -e - b = a-c by unfold e;abel] at h
    obtain ⟨w,hn⟩ := stripe flip sep (-e) c x front back
    refine ⟨x- -e-c,w,_,?_,⟨hn.start,hn.stop,hn.line,hn.nd,?_⟩,restoreL _⟩
    · rw [show x- -e-c = x-b by unfold e;abel,map_sub]
    intro z
    rw [hn.span]
    simp only [negative,List.mem_reverse]
    constructor
    · rintro ⟨a,h,m|m⟩
      · exact ⟨a,h,.inl m⟩
      · refine ⟨a-c+b,?_,.inr (by simpa using m)⟩
        rw [map_add,map_sub,same,sub_add_cancel]; exact h
    · rintro ⟨a,h,m|m⟩
      · exact ⟨a,h,.inl m⟩
      · refine ⟨a-b+c,?_,.inr (by simpa using m)⟩
        rw [map_add,map_sub,show q e c = q e b from same _ _,sub_add_cancel]; exact h

end
end Gillibert.Third.Weave
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem signs (k : ℕ) :
    Spell d (3*(k+3)) ((k+3) • total d + (d 0 - d 2) - d 0) ∧
    Spell d (3*(k+3)) ((k+3) • total d - (d 0 - d 2) - d 0) := by
  induction k with
  | zero =>
    constructor
    · refine ⟨[2,0,1,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
    · refine ⟨[2,1,2,1,2,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
  | succ k h =>
    constructor
    · convert extend d h.1 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel
    · convert extend d h.2 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel

theorem basis (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : d 0 - d 2 ∈ H) :
    base d ≤ H := by
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact f
  · exact (show d 1 - d 2 ∈ H by
      convert H.sub_mem g f using 1; abel)

def small : AddSubgroup A := AddSubgroup.closure {d 0 - d 1,3 • (d 0 - d 2)}

theorem small_le (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : 3 • (d 0 - d 2) ∈ H) :
    small d ≤ H := by
  rw [small,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=3 • (d 0 - d 2) by simpa using hx) with rfl|rfl
  · exact f
  · exact g

theorem residues {t : A} (h : t ∈ base d) :
    t ∈ small d ∨ t - (d 0 - d 2) ∈ small d ∨ t + (d 0 - d 2) ∈ small d := by
  let e := d 0 - d 2
  let M := small d
  have g : 3 • e ∈ M := AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let H : AddSubgroup A := {
    carrier := {x | x ∈ M ∨ x-e ∈ M ∨ x+e ∈ M}
    zero_mem' := .inl M.zero_mem
    neg_mem' := by
      rintro x (a|a|a)
      · exact .inl (M.neg_mem a)
      · right; right
        convert M.neg_mem a using 1; abel
      · right; left
        convert M.neg_mem a using 1; abel
    add_mem' := by
      rintro x y (a|a|a) (b|b|b)
      · exact .inl (M.add_mem a b)
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem (M.add_mem a b) g using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.sub_mem (M.add_mem a b) g using 1; abel }
  have le : base d ≤ H :=
    basis d H (.inl (AddSubgroup.subset_closure (Set.mem_insert _ _)))
      (.inr (.inl (show e - e ∈ M by rw [sub_self]; exact M.zero_mem)))
  exact le h

def Able (u : A) := ∀ H : AddSubgroup A, u ∈ H → d 0 - d 1 ∈ H → base d ≤ H

theorem viable {t : A} (h : t ∈ base d) (low : 3 • t = 0) :
    Able d (t + (d 0 - d 2)) ∨ Able d (t - (d 0 - d 2)) := by
  let e := d 0 - d 2
  rcases residues d h with z|z|z
  · left
    intro H a f
    have le : small d ≤ H := small_le d H f (by simpa [smul_add,low] using H.nsmul_mem a 3)
    refine basis d H f ?_
    convert H.sub_mem a (le z) using 1; abel
  · left
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_add,low,e] using H.nsmul_mem a 3
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem a (le z)) using 1
    unfold e; abel
  · right
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_sub,low,e] using H.neg_mem (H.nsmul_mem a 3)
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem (le z) a) using 1
    unfold e; abel

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem at_base (k : ℕ) (e : width d = 3*k) : k • total d ∈ base d := by
  rw [← kill,map_nsmul,total,map_add,map_add,equal d 1,equal d 2]
  have z : (3*k) • layer d (d 0) = 0 := by
    rw [← e,width,addOrderOf_nsmul_eq_zero]
  rw [Nat.mul_comm,mul_smul] at z
  convert z using 1
  abel

theorem from_able [Finite A] (h : Rotates d) {u : A}
    (p : Spell d (width d) (u-d 0)) (gen : Able d u) : Trace d := by
  obtain ⟨l,g,e,price⟩ := p
  have inside (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,n,c,m⟩ := march (base d) _ _ (inside 0) (inside 1) (by
    intro H a b
    apply gen
    · simpa only [price,sub_add_cancel] using a
    · simpa using H.sub_mem a b)
  exact following d h g e (r := r) ⟨n,c,m⟩

theorem long_threes [Finite A] (h : Rotates d) (k : ℕ) (e : width d = 3*(k+3)) :
    Trace d := by
  have t := period_sum d h
  rw [e,mul_smul] at t
  obtain ⟨p,q⟩ := signs d k
  rw [← e] at p q
  exact (viable d (at_base d _ e) t).elim (from_able d h p) (from_able d h q)

theorem trace [Finite A] (h : Rotates d) (ok : width d = 2 ∨ width d = 5 ∨ 7 ≤ width d) :
    Trace d := by
  by_cases r : rules (width d)
  · exact order d h r
  unfold rules at r
  exact long_threes d h (width d / 3 - 3) (by omega)


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem core (out : x ∉ domain x y) (u : domain x y)
    (h : (u:G) ∈ Subgroup.zpowers x) : (u:G) ∈ inner x y := by
  obtain ⟨k,e⟩ := Subgroup.mem_zpowers_iff.mp h
  have E : x ^ (k % 3) * (x^3) ^ (k/3) = (u:G) := by
    rw [← e,← zpow_ofNat (n := 3),← zpow_mul,← zpow_add]
    norm_num
    rw [Int.emod_add_mul_ediv]
  have i : (x^3) ^ (k/3) ∈ domain x y := (domain x y).zpow_mem (cube x y) _
  have j : x ^ (k % 3) ∈ domain x y :=
    ((domain x y).mul_mem_cancel_right i).mp (E.symm ▸ u.2)
  have zero : k%3 = 0 := by
    by_contra n
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with a|a
    · rw [a,zpow_one] at j
      exact out j
    · rw [a,zpow_ofNat] at j
      have m := (domain x y).mul_mem (cube x y) ((domain x y).inv_mem j)
      apply out
      convert m using 1
      group
  rw [zero,zpow_zero,one_mul] at E
  rw [← E]
  exact (inner x y).zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _

variable [IsMulCommutative (domain x y)]

theorem in_base (a : domain x y) (h : (a:G) ∈ inner x y) :
    val x y a ∈ base (dir x y) := by
  have aux (b : G) (hb : b ∈ inner x y) :
      ∀ k : b ∈ domain x y, val x y ⟨b,k⟩ ∈ base (dir x y) := by
    induction hb using Subgroup.closure_induction with
    | mem b m =>
      intro k
      rcases (show b = x^3 ∨ b = raw x y 0 * (raw x y 1)⁻¹ ∨
          b = raw x y 1 * (raw x y 2)⁻¹ from m) with rfl|rfl|rfl
      · change val x y (root x y) ∈ _
        rw [val_cube]; exact AddSubgroup.zero_mem _
      · change val x y (pivot x y 0 * (pivot x y 1)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert _ _)
      · change val x y (pivot x y 1 * (pivot x y 2)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    | one =>
      intro k
      rw [(val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _)]
      exact AddSubgroup.zero_mem _
    | mul a b ha hb ia ib =>
      intro k
      have sub : inner x y ≤ domain x y := by
        rw [inner,Subgroup.closure_le]
        rintro t (rfl|rfl|rfl)
        · exact cube x y
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
      change val x y (⟨a,sub ha⟩ * ⟨b,sub hb⟩) ∈ _
      rw [val_mul]
      exact AddSubgroup.add_mem _ (ia _) (ib _)
    | inv a _ ia =>
      intro k
      have ka := (domain x y).inv_mem_iff.mp k
      change val x y (⟨a,ka⟩⁻¹) ∈ _
      rw [val_inv]
      exact AddSubgroup.neg_mem _ (ia _)
  exact aux a h a.2

theorem from_base (out : x ∉ domain x y) (a : domain x y)
    (m : val x y a ∈ base (dir x y)) : (a:G) ∈ inner x y := by
  let L : AddSubgroup (Coord x y) := {
    carrier := {t | ∃ b : domain x y, (b:G) ∈ inner x y ∧ val x y b = t}
    zero_mem' := ⟨1,(inner x y).one_mem,(val_zero x y _).mpr (Subgroup.one_mem _)⟩
    add_mem' := by
      rintro _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
      exact ⟨b*c,(inner x y).mul_mem hb hc,val_mul _ _ _ _⟩
    neg_mem' := by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨b⁻¹,(inner x y).inv_mem hb,val_inv _ _ _⟩ }
  have le : base (dir x y) ≤ L := by
    rw [base,AddSubgroup.closure_le]
    intro t h
    rcases (show t = dir x y 0 - dir x y 1 ∨ t = dir x y 1 - dir x y 2 from h) with rfl|rfl
    · exact ⟨pivot x y 0 * (pivot x y 1)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
    · exact ⟨pivot x y 1 * (pivot x y 2)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
  obtain ⟨b,hb,e⟩ := le m
  have inside := core x y out (a*b⁻¹) ((val_zero x y _).mp (by rw [val_mul,val_inv,e,add_neg_cancel]))
  simpa using (inner x y).mul_mem inside hb

theorem measure (out : x ∉ domain x y) (k : ℕ) :
    width (dir x y) ∣ k ↔ (y*x)^k ∈ inner x y := by
  have e : val x y (pivot x y 0 ^ k) = k • dir x y 0 := by
    induction k with
    | zero =>
      rw [pow_zero,zero_smul]
      exact (val_zero x y _).mpr (Subgroup.one_mem _)
    | succ k ih => rw [pow_succ,val_mul,ih,succ_nsmul]; rfl
  rw [width,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,kill,← e]
  have eq : ((pivot x y 0 ^ k : domain x y) : G) = (y*x)^k := by
    rw [Subgroup.coe_pow]; simp [pivot,raw_zero]
  rw [← eq]
  exact ⟨from_base x y out _,in_base x y _⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical IsMulCommutative
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G]

def Wide (x y : G) : Prop :=
  y*x ∉ inner x y ∧
  ((y*x)^2 ∈ inner x y ∨ ((y*x)^4 ∉ inner x y ∧ (y*x)^6 ∉ inner x y))

theorem enough (x y : G) [IsMulCommutative (domain x y)] (out : x ∉ domain x y)
    (wide : Wide x y) : Trace (dir x y) := by
  apply trace _ (rotates x y)
  have f := measure x y out
  have pos : 0 < width (dir x y) := addOrderOf_pos _
  have bad : ¬ width (dir x y) ∣ 1 := fun h =>
    wide.1 (by simpa only [pow_one] using (f 1).mp h)
  rcases wide.2 with m|⟨m,n⟩
  · have le := Nat.le_of_dvd (by decide : 0 < 2) ((f 2).mpr m)
    have ne : width (dir x y) ≠ 1 := fun e => bad (e.symm ▸ dvd_refl _)
    omega
  · have a : width (dir x y) ≠ 1 := fun e => bad (by rw [e])
    have b : width (dir x y) ≠ 3 := fun e => n ((f 6).mp (by rw [e];decide))
    have c : width (dir x y) ≠ 4 := fun e => m ((f 4).mp (by rw [e]))
    have d : width (dir x y) ≠ 6 := fun e => n ((f 6).mp (by rw [e]))
    omega

variable {S : Set G} {s t : S} {a b : G}

omit [Finite G] in
theorem present (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b) :
    DoubleCycle (gGraph G S) (kernelPair a b) (point s) (point t) (a*b⁻¹) (a⁻¹*b) ∧
    ∀ v, ∃ z ∈ kernelPair a b, v = point s z ∨ v = point t z := by
  let K := kernelPair a b
  have tr := p.transversal hc out
  have d : DoubleCycle (gGraph G S) K (point s) (point t) (a*b⁻¹) (a⁻¹*b) := by
    refine ⟨fun _ hi _ hj => tr.unique s hi hj,fun _ hi _ hj => tr.unique t hi hj,
      fun _ _ e => p.ne (congrArg Sigma.fst e),fun z _ => adj_pt _ _ _ p.ne,
      ?_,?_,left_step⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
  refine ⟨d,?_⟩
  intro v
  obtain ⟨z,hz⟩ := pt_covers v
  obtain ⟨k,hk,e⟩ := tr.cover v.1 z
  have ev := hz.symm.trans e.symm
  refine ⟨k,hk,?_⟩
  rcases p.all v.1 with h|h
  · exact .inl (h ▸ ev)
  · exact .inr (h ▸ ev)

/-- A Hamilton path from a large cyclic quotient of the abelian part of the transversal. -/
theorem path (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (ab : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)))
    (proper : a*b⁻¹ ∉ domain (a*b⁻¹) (a⁻¹*b))
    (wide : Wide (a*b⁻¹) (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨d,all⟩ := present p hc out
  obtain ⟨w,inside,nd,ch,span⟩ := route_of_trace _ _ (enough _ _ proper wide)
  exact d.path all w inside nd ch span


end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical IsMulCommutative
noncomputable section
variable {A : Type} [AddCommGroup A] [Finite A] (d : Color → A)

omit [Finite A] in
theorem carries (cy : IsAddCyclic A) (f : A →+ A) (H : AddSubgroup A) {x : A}
    (m : x ∈ H) : f x ∈ H := by
  obtain ⟨z,hz⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cy
  have step (x : A) : ∃ k : ℤ, k • z = x :=
    AddSubgroup.mem_zmultiples_iff.mp (by rw [hz];trivial)
  obtain ⟨k,rfl⟩ := step x
  obtain ⟨i,e⟩ := step (f z)
  rw [map_zsmul,← e,smul_comm]
  exact H.zsmul_mem m _

theorem sufficient (g : A) (top : ∀ H : AddSubgroup A, g ∈ H → H = ⊤) : Fills g := by
  intro w
  rw [← AddSubmonoid.mem_multiples_iff,mem_multiples_iff_mem_zmultiples,
    top (AddSubgroup.zmultiples g) (AddSubgroup.mem_zmultiples _)]
  trivial

omit [Finite A] in
theorem base_full (h : Rotates d) (thin : width d = 1) : base d = ⊤ := by
  apply h.spans
  intro i
  rw [← kill,equal d i]
  have e : width d • layer d (d 0) = 0 := addOrderOf_nsmul_eq_zero _
  rwa [thin,one_smul] at e

theorem first_fill (h : Rotates d) (thin : width d = 1) (cy : IsAddCyclic A) :
    Fills (d 2 + d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  have e := period_sum d h
  rw [thin,one_smul,total] at e
  apply sufficient
  intro H m
  have y : d 1 ∈ H := by
    have e' : d 1 + (d 2 + d 0) = 0 := by
      convert e using 1; abel
    rw [eq_neg_of_add_eq_zero_left e']; exact H.neg_mem m
  have z : d 2 ∈ H := t ▸ carries cy f H y
  have x : d 0 ∈ H := u ▸ carries cy f H z
  apply h.spans
  intro i
  fin_cases i
  · exact x
  · exact y
  · exact z

theorem second_fill (h : Rotates d) (thin : width d = 1) (cy : IsAddCyclic A) :
    Fills (d 2 - d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  apply sufficient
  intro H m
  have r := carries cy f H m
  rw [map_sub,u,s] at r
  have le := basis d H r (by simpa using H.neg_mem m)
  exact top_unique ((base_full d h thin) ▸ le)

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third.Weave
noncomputable section
variable {A V : Type} [AddCommGroup A] [Finite A] {Γ : SimpleGraph V}
    {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

theorem generator {b c : A} (h : Fills (c+b)) : Fills (-q (c-b) b) := by
  apply sufficient
  intro H m
  apply top_unique
  intro i _
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (c-b)) i
  obtain ⟨k,rfl⟩ := h z
  change q (c-b) (k • (c+b)) ∈ H
  rw [map_nsmul,map_add,same]
  exact H.nsmul_mem (H.add_mem (H.neg_mem_iff.mp m) (H.neg_mem_iff.mp m)) _

theorem weave [DecidableEq V]
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b) (cover : ∀ z, ∃ a, P a z)
    (b c : A) (gen : Fills (c+b))
    (first : ∀ a, Γ.Adj (t a) (u (a-b)))
    (second : ∀ a, a+c ≠ 0 → Γ.Adj (v a) (s (a+c)))
    (restoreL : ∀ a, Γ.Adj (u a) (s a)) (restoreR : ∀ a, Γ.Adj (v a) (t a)) :
    ∃ (x y : V) (w : Γ.Walk x y), w.IsHamiltonian := by
  let Q := A ⧸ AddSubgroup.zmultiples (c-b)
  let f := q (c-b)
  let G := Grouping l r b c
  have aux (w : List Q) (rev : Bool) (x : A) (start : f x = 0 → x=0 ∧ rev=false)
      (ch : (f x :: w).IsChain (fun i j => j=i+ -f b ∧ j ≠ 0)) (nd : (f x :: w).Nodup) :
      ∃ (z : List V) (j : V), Arc Γ z (Initial s t rev x) j (fun a => ∃ i ∈ f x :: w, G i a) := by
    induction w generalizing rev x with
    | nil =>
      obtain ⟨y,z,j,_,arc,_⟩ := strip_path rows sep b c first second restoreL restoreR rev x start
      exact ⟨z,j,by simpa [f,G] using arc⟩
    | cons i w ih =>
      obtain ⟨y,z,j,ey,arc,adj⟩ := strip_path rows sep b c first second restoreL restoreR rev x start
      obtain ⟨e,n⟩ := ch.rel
      have eq : i = f y := e.trans ((sub_eq_add_neg (f x) (f b)).symm.trans ey.symm)
      clear e
      subst i
      obtain ⟨a,d,rest⟩ := ih (!rev) y (fun h => (n h).elim) ch.of_cons (List.nodup_cons.mp nd).2
      refine ⟨z ++ a,d,⟨by rw [List.head?_append,arc.start]; rfl,
        by rw [List.getLast?_append,rest.stop];rfl,
        arc.line.append rest.line ?_,List.nodup_append.mpr ⟨arc.nd,rest.nd,?_⟩,?_⟩⟩
      · simpa [arc.stop,rest.start] using adj
      · rintro p hp q' hq rfl
        obtain ⟨u,hu,h⟩ := (rest.span _).mp hq
        have k : f x = u := disjoint rows sep b c ((arc.span _).mp hp) h
        exact (List.nodup_cons.mp nd).1 (k.symm ▸ hu)
      · intro w'
        rw [List.mem_append,arc.span,rest.span]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,G,f]
  have h := generator gen
  obtain ⟨w,nd,all,ch⟩ := h.tour
  have k : w.head? = some (f 0) := by
    rw [map_zero]
    cases w with
    | nil => exact (List.not_mem_nil (all 0)).elim
    | cons i w =>
      suffices i = 0 by simp [this]
      have m (i : Q) (v : List Q) (r : (i::v).IsChain (fun i j => j=i+ -f b ∧ j ≠ 0)) : 0 ∉ v := by
        induction v generalizing i with
        | nil => simp
        | cons j v ih =>
          exact fun t => (List.mem_cons.mp t).elim (fun e => r.rel.2 e.symm)
            (ih j r.of_cons)
      exact ((List.mem_cons.mp (all 0)).resolve_right (m i w ch)).symm
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp k
  obtain ⟨z,j,arc⟩ := aux tail false 0 (fun _ => ⟨rfl,rfl⟩) ch nd
  have span (v' : V) : v' ∈ z := by
    obtain ⟨a,hs⟩ := cover v'
    rcases List.mem_append.mp ((rows _).span _ |>.mpr hs) with k|k
    · exact (arc.span _).mpr ⟨_,all _,a,rfl,.inl k⟩
    · exact (arc.span _).mpr ⟨_,all _,a+b,rfl,.inr (by simpa using k)⟩
  exact path_of_order _ (List.ne_nil_of_mem (span j)) arc.line arc.nd span

end
end Gillibert.Third.Weave
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section

theorem single_fill {A : Type} [AddCommGroup A] [Finite A]
    (d : Color → A) (h : Rotates d) (odd : ¬2 ∣ width d) (cy : IsAddCyclic A) :
    Fills (d 2 + d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  apply sufficient
  intro H m
  have v := carries cy f H m
  rw [map_add,u,s] at v
  have w := carries cy f H v
  rw [map_add,s,t] at w
  have le : base d ≤ H := basis d H (by convert H.sub_mem m w using 1;abel)
    (by convert H.sub_mem v w using 1;abel)
  have p := le (show width d • d 0 ∈ base d by rw [← kill,map_nsmul,width,addOrderOf_nsmul_eq_zero])
  have two : 2 • d 0 ∈ H := by convert H.sub_mem (H.add_mem v m) w using 1; abel
  have e : width d = width d / 2 * 2 + 1 := by omega
  have z : d 0 ∈ H := by
    rw [e] at p
    rw [add_smul,mul_smul,one_smul] at p
    exact (H.add_mem_cancel_left (H.nsmul_mem two _)).mp p
  have y : d 1 ∈ H := s ▸ carries cy f H z
  have x : d 2 ∈ H := t ▸ carries cy f H y
  apply h.spans
  intro i
  fin_cases i
  · exact z
  · exact y
  · exact x

namespace Cuts
variable {G V : Type} [Group G] [Finite G] {Γ : SimpleGraph V} [DecidableEq V]
    {x y : G} [IsMulCommutative (domain x y)] {L R : G → V}

theorem extended
    (D : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (all : ∀ a, ∃ t ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L t ∨ a = R t)
    (h : Fills (dir x y 2 + dir x y 0)) :
    ∃ (s t : V) (q : Γ.Walk s t), q.IsHamiltonian := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have sub : domain x y ≤ K :=
    domain_sub _ _ D.gen (Subgroup.zpowers_le.mp le_sup_right)
  have inz (w) : z x y h w ∈ K := K.mul_mem (K.pow_mem D.gen 2) (sub (v x y h w).2)
  choose l r rows using fun w => single_row D (inz w) (together x y h w)
  refine Weave.weave rows ?_ ?_ (dir x y 0) (dir x y 2) h ?_ ?_ ?_ ?_
  · intro a b q qa qb
    have e := D.disjoint (inz a) (inz b) qa qb
    rw [z,z,fiber_power,fiber_power,val_fiber,v_val,v_val] at e
    exact e
  · intro a
    obtain ⟨t,kt,pair⟩ := all a
    obtain ⟨b,hb⟩ := factors x y kt
    refine ⟨val x y b,t,?_,pair⟩
    rw [z,fiber_power,← hb,val_fiber,v_val]
  · intro w
    rw [initial]
    exact (D.link _ (K.mul_mem (K.inv_mem D.gen) (inz _))).symm
  · intro w nz
    rw [final x y h _ nz]
    exact D.link _ (sub (u x y h _).2)
  · intro w
    simpa using D.step _ (K.mul_mem (K.inv_mem D.gen) (inz w))
  · intro w
    exact (D.base _ (sub (u x y h _).2)).symm


end Cuts
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] {S : Set G} {s t : S} {a b : G}
variable (p : Pair s t a b)

theorem ab_eq (z : G) : z ∈ commutator G ↔ Abelianization.of z = 1 := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]

include p in
theorem derived_below (hc : (gGraph G S).Connected) : commutator G ≤ kernelPair a b := by
  let K := kernelPair a b
  have n : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ab : q a = q b := by
    have e : q (a*b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr left_step
    rwa [map_mul,map_inv,mul_inv_eq_one] at e
  have all := p.ambient hc ((Subgroup.zpowers (q a)).comap q)
    (Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _))
    (Subgroup.mem_comap.mpr (by rw [ab]; exact Subgroup.mem_zpowers _))
  have cy : IsCyclic (G ⧸ K) := by
    refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q a,top_unique ?_⟩
    intro w _
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective K w
    exact (show u ∈ (Subgroup.zpowers (q a)).comap q by rw [all]; trivial)
  let _ := IsCyclic.commGroup (α := G ⧸ K)
  exact (Abelianization.commutator_subset_ker q).trans (QuotientGroup.ker_mk' K).le

theorem raw_derived (a b : G) (i : Color) : raw (a*b⁻¹) (a⁻¹*b) i ∈ commutator G := by
  have e : Abelianization.of (a⁻¹*b) = (Abelianization.of (a*b⁻¹))⁻¹ := by simp [mul_comm]
  rw [ab_eq,raw,map_mul,map_mul,map_inv,map_mul (Abelianization.of) (a⁻¹*b),e,inv_mul_cancel,
    mul_one,inv_mul_cancel]

include p in
theorem cube_derived : (a*b⁻¹)^3 ∈ commutator G := by
  rw [ab_eq,map_pow,map_mul,map_inv,mul_pow,inv_pow,← map_pow,← map_pow,p.acube,p.bcube]
  simp

include p in
theorem domain_le : domain (a*b⁻¹) (a⁻¹*b) ≤ commutator G := by
  rw [domain,Subgroup.closure_le]
  rintro _ (rfl|⟨i,rfl⟩)
  · exact cube_derived p
  · exact raw_derived _ _ _

theorem cubes_only {D : Subgroup G} {x z : G} (cube : x^3 ∈ D)
    (out : x ∉ D) (hz : z ∈ D) (h : z ∈ Subgroup.zpowers x) :
    z ∈ Subgroup.zpowers (x^3) := by
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  have E : x ^ (k % 3) * (x^3) ^ (k/3) = x ^ k := by
    rw [← zpow_ofNat (n := 3),← zpow_mul,← zpow_add]
    norm_num
    rw [Int.emod_add_mul_ediv]
  have i : (x^3) ^ (k/3) ∈ D := D.zpow_mem cube _
  have j : x ^ (k % 3) ∈ D := (D.mul_mem_cancel_right i).mp (E.symm ▸ hz)
  have zero : k%3 = 0 := by
    by_contra n
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with a|a
    · rw [a,zpow_one] at j
      exact out j
    · rw [a,zpow_ofNat] at j
      have m := D.mul_mem cube (D.inv_mem j)
      apply out
      convert m using 1
      group
  rw [zero,zpow_zero,one_mul] at E
  exact Subgroup.mem_zpowers_iff.mpr ⟨_,E⟩

include p in
theorem domain_exact (hc : (gGraph G S).Connected) (out : a*b⁻¹ ∉ commutator G) :
    domain (a*b⁻¹) (a⁻¹*b) = commutator G := by
  apply le_antisymm (domain_le p)
  intro z hz
  obtain ⟨u,hu⟩ := factors (a*b⁻¹) (a⁻¹*b) (derived_below p hc hz)
  have m := cubes_only (cube_derived p) out
    ((commutator G).mul_mem hz ((commutator G).inv_mem (domain_le p u.2))) ((fiber_eq _ _ _).mp hu)
  exact ((domain _ _).mul_mem_cancel_right ((domain _ _).inv_mem u.2)).mp
    (Subgroup.zpowers_le.mpr (cube _ _) m)

include p in
theorem ab_orbit (hz : a ∈ kernelPair a b) :
    a ∈ commutator G ∨ b ∈ commutator G ∨ a*b ∈ commutator G := by
  let q := Abelianization.of (G := G)
  have m : kernelPair a b ≤ (Subgroup.zpowers (q (a*b⁻¹))).comap q := by
    refine sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _))
      (Subgroup.zpowers_le.mpr ?_)
    change q (a⁻¹*b) ∈ Subgroup.zpowers (q (a*b⁻¹))
    have inv : q (a⁻¹*b) = (q (a*b⁻¹))⁻¹ := by simp [mul_comm]
    rw [inv]
    exact (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  have c : q (a*b⁻¹)^3 = 1 := (ab_eq _).mp (cube_derived p)
  rcases mem_three c (show q a ∈ Subgroup.zpowers _ from m hz) with h|h|h
  · exact .inl ((ab_eq _).mpr h)
  · right; left
    rw [ab_eq]
    rw [map_mul,map_inv] at h
    exact inv_eq_one.mp ((mul_left_cancel (a := q a) (by rwa [mul_one]) : 1 = (q b)⁻¹).symm)
  · right; right
    rw [map_mul,map_inv,mul_inv_rev,inv_inv] at h
    have r : q b = q a * q a := (mul_inv_eq_iff_eq_mul.mp h.symm)
    rw [ab_eq,map_mul]
    change q a * q b = 1
    rw [r,← mul_assoc,← pow_two,← pow_succ,← map_pow,p.acube,map_one]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] [IsMulCommutative (commutator G)]

def act (g : G) : commutator G →* commutator G :=
  (MulAut.conjNormal (H := commutator G) g⁻¹).toMonoidHom

omit [IsMulCommutative (commutator G)] in
theorem act_coe (g : G) (z : commutator G) :
    (act g z : G) = g⁻¹ * (z:G) * g := by
  change g⁻¹ * z.val * (g⁻¹)⁻¹ = _
  rw [inv_inv]

omit [IsMulCommutative (commutator G)] in
theorem act_mul (g h : G) (z : commutator G) :
    act (g*h) z = act h (act g z) := by
  apply Subtype.ext
  rw [act_coe,act_coe,act_coe]
  group

theorem act_eq {g h : G} (e : Abelianization.of g = Abelianization.of h) (z : commutator G) :
    act g z = act h z := by
  have m : g*h⁻¹ ∈ commutator G := by rw [ab_eq,map_mul,map_inv,e,mul_inv_cancel]
  have c := setLike_mul_comm m z.2
  apply Subtype.ext
  rw [act_coe,act_coe]
  calc
    _ = g⁻¹ * ((z:G) * (g*h⁻¹)) * h := by group
    _ = _ := by rw [← c]; group

theorem act_comm (g h : G) (z : commutator G) :
    act h (act g z) = act g (act h z) := by
  rw [← act_mul,← act_mul]
  apply act_eq
  simp [mul_comm]

def elem (a b : G) : commutator G :=
  ⟨a⁻¹ * b⁻¹ * (a*b),by
    simp only [ab_eq,map_mul,map_inv]
    rw [mul_comm _ ((Abelianization.of b)⁻¹),← mul_inv_rev,inv_mul_cancel]⟩

omit [IsMulCommutative (commutator G)] in
theorem normA {a : G} (b : G) (ha : a^3 = 1) :
    act (a*a) (elem a b) * act a (elem a b) * elem a b = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,Subgroup.coe_one,act_coe,elem]
  calc
    _ = (a^3)⁻¹ * b⁻¹ * a^3 * b := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by simp [ha]

omit [IsMulCommutative (commutator G)] in
theorem normB {b : G} (a : G) (hb : b^3 = 1) :
    elem a b * act b (elem a b) * act (b*b) (elem a b) = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,Subgroup.coe_one,act_coe,elem]
  calc
    _ = a⁻¹ * (b^3)⁻¹ * a * b^3 := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by simp [hb]

theorem fixed {a b : G} (ha : a^3 = 1) (hb : b^3 = 1) :
    act (a*b⁻¹) (elem a b * (act (a*b) (elem a b))⁻¹) =
      elem a b * (act (a*b) (elem a b))⁻¹ := by
  let d := elem a b
  let x := a*b⁻¹
  let z := a*b
  have xz : act x (act z d) = act (a*a) d := by
    rw [← act_mul]
    apply act_eq
    simp [x,z,mul_comm,mul_left_comm,mul_assoc]
  have l : d * act (a*a) d * act a d = 1 := by
    rw [mul_comm d,mul_right_comm]
    exact normA b ha
  have r : act z d * act x d * act a d = 1 := by
    have e := congrArg (act a) (normB a hb)
    rw [map_mul,map_mul,map_one,cube_mul hb,act_comm b a,act_comm b⁻¹ a] at e
    rw [mul_comm _ (act a d),← mul_assoc,show z = a*b from rfl,show x = a*b⁻¹ from rfl,act_mul,act_mul a b⁻¹]
    exact e
  change act x (d * (act z d)⁻¹) = d * (act z d)⁻¹
  rw [map_mul,map_inv,xz,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff_mul_eq_mul]
  rw [mul_comm (act x d)]
  exact mul_right_cancel (r.trans l.symm)

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G]

theorem fixed_raw [IsMulCommutative (commutator G)] {a b : G}
    (ha : a^3 = 1) (hb : b^3 = 1) :
    let x := a*b⁻¹
    let d := raw (a*b) (a⁻¹*b⁻¹)
    x⁻¹ * (d 0 * (d 1)⁻¹) * x = d 0 * (d 1)⁻¹ ∧
    x⁻¹ * (d 1 * (d 2)⁻¹) * x = d 1 * (d 2)⁻¹ := by
  let z := a*b
  let x := a*b⁻¹
  let d := raw z (a⁻¹*b⁻¹)
  have f := fixed ha hb
  let m := elem a b * (act z (elem a b))⁻¹
  have g : act x (act z m) = act z m := by rw [act_comm z x]; exact congrArg (act z) f
  have p : (m:G) = d 0 * (d 1)⁻¹ := by
    rw [show m = _ from rfl,Subgroup.coe_mul,Subgroup.coe_inv,act_coe]
    simp [elem,d,z,raw]
  have q : (act z m : G) = d 1 * (d 2)⁻¹ := by
    rw [act_coe,p]
    simp [d,raw,pow_two,mul_assoc]
  constructor
  · have e := congrArg Subtype.val (show act x m = m from f)
    rw [act_coe,p] at e
    exact e
  · have e := congrArg Subtype.val g
    rw [act_coe,q] at e
    exact e

variable (x y : G) [IsMulCommutative (domain x y)]

theorem full_range (thin : width (dir x y) = 1) :
    Function.Surjective (AddMonoidHom.id (Coord x y) - turn x y) := by
  let d := dir x y
  let g := AddMonoidHom.id (Coord x y) - turn x y
  apply AddMonoidHom.range_eq_top.mp
  apply top_unique
  rw [← base_full _ (rotates x y) thin,base,AddSubgroup.closure_le]
  intro z hz
  obtain ⟨f,s,_⟩ := turns x y
  rcases (show z = d 0 - d 1 ∨ z = d 1 - d 2 by simpa [d] using hz) with rfl|rfl
  · exact ⟨d 0,show d 0 - turn x y (d 0) = d 0 - d 1 from congrArg (d 0 - ·) f⟩
  · exact ⟨d 1,show d 1 - turn x y (d 1) = d 1 - d 2 from congrArg (d 1 - ·) s⟩

theorem fixed_zero [Finite G] (thin : width (dir x y) = 1)
    (u : domain x y) (f : x⁻¹ * (u:G) * x = (u:G)) :
    val x y u = 0 := by
  have j := Finite.injective_iff_surjective.mpr (full_range x y thin)
  apply j
  rw [map_zero,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,turn_val]
  have r : rotation x y u = u := Subtype.ext ((rotated x y u).trans f)
  rw [r,sub_self]

theorem full_inner (out : x ∉ domain x y) (thin : width (dir x y) = 1) :
    domain x y ≤ inner x y := by
  intro u hu
  exact from_base x y out ⟨u,hu⟩ (by rw [base_full _ (rotates x y) thin]; trivial)

theorem image_of_fixed (f : Coord x y →+ Coord x y)
    (kills : ∀ u : domain x y, x⁻¹ * (u:G) * x = (u:G) → f (val x y u) = 0)
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹) :
    ∃ t, ∀ u, f u ∈ AddSubgroup.zmultiples (f t) := by
  let c : domain x y := ⟨z^3,eq ▸ cube z w⟩
  let T := AddSubgroup.zmultiples (f (val x y c))
  let H : Subgroup G := {
    carrier := {t | ∃ u : domain x y, (u:G) = t ∧ f (val x y u) ∈ T}
    one_mem' := ⟨1,rfl,by rw [(val_zero x y _).mpr (Subgroup.one_mem _),map_zero]; exact T.zero_mem⟩
    mul_mem' := by
      rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
      exact ⟨u*v,rfl,by rw [val_mul,map_add]; exact T.add_mem hu hv⟩
    inv_mem' := by
      rintro _ ⟨u,rfl,hu⟩
      exact ⟨u⁻¹,rfl,by rw [val_inv,map_neg]; exact T.neg_mem hu⟩ }
  have m (i j : Color) (e : x⁻¹ * (raw z w i * (raw z w j)⁻¹) * x =
      raw z w i * (raw z w j)⁻¹) : raw z w i * (raw z w j)⁻¹ ∈ H := by
    have mem : raw z w i * (raw z w j)⁻¹ ∈ domain x y :=
      eq ▸ (domain z w).mul_mem (inside z w i) ((domain z w).inv_mem (inside z w j))
    exact ⟨⟨_,mem⟩,rfl,by rw [kills _ e]; exact T.zero_mem⟩
  have le : inner z w ≤ H := by
    rw [inner,Subgroup.closure_le]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨c,rfl,AddSubgroup.mem_zmultiples _⟩
    · exact m _ _ fix.1
    · exact m _ _ fix.2
  refine ⟨val x y c,?_⟩
  intro u
  obtain ⟨v,rfl⟩ := val_onto x y u
  obtain ⟨s,e,h⟩ := le (span (show (v:G) ∈ domain z w by rw [eq]; exact v.2))
  rwa [← show s = v from Subtype.ext e]

theorem cyclic_of_fixed [Finite G] (thin : width (dir x y) = 1)
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹) :
    IsAddCyclic (Coord x y) := by
  obtain ⟨t,h⟩ := image_of_fixed x y (AddMonoidHom.id _) (fixed_zero x y thin) z w eq span fix
  exact isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨t,top_unique (fun z _ => h z)⟩

theorem able_of_fixed
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹)
    (u : Coord x y) : Able (dir x y) u := by
  let d := dir x y
  let f := turn x y
  let g := AddMonoidHom.id (Coord x y) - f
  have kills (t : domain x y) (h : x⁻¹ * (t:G) * x = (t:G)) : g (val x y t) = 0 := by
    have e : rotation x y t = t := Subtype.ext ((rotated x y t).trans h)
    change val x y t - turn x y (val x y t) = 0
    rw [turn_val,e,sub_self]
  obtain ⟨t,h⟩ := image_of_fixed x y g kills z w eq span fix
  obtain ⟨i,p⟩ := AddSubgroup.mem_zmultiples_iff.mp (h (d 0))
  obtain ⟨j,q⟩ := AddSubgroup.mem_zmultiples_iff.mp (h (f t))
  have ft : f (g t) = g (f t) := map_sub f _ _
  have s : j • g (d 0) = g (d 1) := by
    calc
      _ = i • (j • g t) := by rw [← p,smul_comm]
      _ = f (g (d 0)) := by rw [q,← ft,← map_zsmul,p]
      _ = g (d 1) := by
        have h : f (g (d 0)) = g (f (d 0)) := map_sub f _ _
        rw [h,show f (d 0) = d 1 from (turns x y).1]
  obtain ⟨a,b,_⟩ := turns x y
  change j • (d 0 - turn x y (d 0)) = d 1 - turn x y (d 1) at s
  rw [show turn x y (d 0) = d 1 from a,show turn x y (d 1) = d 2 from b] at s
  intro H _ m
  rw [base,AddSubgroup.closure_le]
  rintro v (rfl|rfl)
  · exact m
  · exact s ▸ H.zsmul_mem m j

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem val_pow (u : domain x y) (k : ℕ) :
    val x y (u^k) = k • val x y u := by
  induction k with
  | zero =>
    rw [pow_zero,zero_smul]
    exact (val_zero x y _).mpr (Subgroup.one_mem _)
  | succ k ih => rw [pow_succ,val_mul,ih,succ_nsmul]

theorem layer_turn (w : Coord x y) :
    layer (dir x y) (turn x y w) = layer (dir x y) w := by
  let d := dir x y
  let f := (layer d).comp (turn x y) - layer d
  have t : f.ker = ⊤ := by
    apply spans x y
    intro i
    rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,sub_eq_zero]
    obtain ⟨a,b,c⟩ := turns x y
    fin_cases i
    · exact (congrArg (layer d) a).trans (equal d 1)
    · exact (congrArg (layer d) b).trans ((equal d 2).trans (equal d 1).symm)
    · exact (congrArg (layer d) c).trans (equal d 2).symm
  exact sub_eq_zero.mp (show f w = 0 by rw [← AddMonoidHom.mem_ker,t];trivial)

abbrev Zone := Coord x y ⧸ base (dir x y)

variable (e : domain x y = commutator G)
def scale (u : commutator G) : Zone x y :=
  layer (dir x y) (val x y ⟨u,e.symm ▸ u.2⟩)

theorem scale_mul (u v : commutator G) :
    scale x y e (u*v) = scale x y e u + scale x y e v := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  let q : domain x y := ⟨v,e.symm ▸ v.2⟩
  change layer (dir x y) (val x y (p*q)) = _
  rw [val_mul,map_add]
  rfl

theorem scale_inv (u : commutator G) :
    scale x y e (u⁻¹) = -scale x y e u := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  change layer (dir x y) (val x y p⁻¹) = _
  rw [val_inv,map_neg]
  rfl

theorem scale_one : scale x y e 1 = 0 := by
  have v := scale_mul x y e 1 1
  simpa using v

theorem scale_act (u : commutator G) :
    scale x y e (act x u) = scale x y e u := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  have s : (⟨act x u,e.symm ▸ (act x u).2⟩ : domain x y) = rotation x y p :=
    Subtype.ext ((act_coe _ _).trans (rotated x y p).symm)
  unfold scale
  rw [s,← turn_val,layer_turn]

theorem scale_pow (u : commutator G) (k : ℕ) :
    scale x y e (u^k) = k • scale x y e u := by
  induction k with
  | zero => rw [pow_zero,scale_one,zero_smul]
  | succ k ih => rw [pow_succ,scale_mul,ih,succ_nsmul]

theorem scale_order (u : commutator G) (h : (u:G) = y*x) :
    addOrderOf (scale x y e u) = width (dir x y) := by
  have eq : (⟨u,e.symm ▸ u.2⟩ : domain x y) = pivot x y 0 :=
    Subtype.ext (h.trans (raw_zero _ _).symm)
  unfold scale
  rw [eq]
  rfl

theorem fixed_raw_power (u : commutator G) (h : (u:G) = y*x)
    (k : ℕ) (n : k • (dir x y 0 - dir x y 1) = 0) :
    act x ((u * (act x u)⁻¹)^k) = (u * (act x u)⁻¹)^k := by
  have m : (pivot x y 0 : G) = (u:G) := (raw_zero _ _).trans h.symm
  have l : (pivot x y 1 : G) = (act x u : G) := by
    rw [act_coe,h]
    simp [pivot,raw]
  have z : (((u * (act x u)⁻¹)^k : commutator G) : G) ∈ Subgroup.zpowers x := by
    have r := (val_zero x y ((pivot x y 0 * (pivot x y 1)⁻¹)^k)).mp (by
      rw [val_pow,val_mul,val_inv,← sub_eq_add_neg]
      exact n)
    rw [Subgroup.coe_pow,Subgroup.coe_mul,Subgroup.coe_inv,m,l] at r
    exact r
  apply Subtype.ext
  rw [act_coe]
  have c := setLike_mul_comm z (Subgroup.mem_zpowers x)
  rw [mul_assoc,c,inv_mul_cancel_left]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] [IsMulCommutative (commutator G)]

theorem act_x {a b : G} (hb : b^3=1) (u : commutator G) :
    act (a*b⁻¹) u = act (a*b) (act b u) := by
  rw [← cube_mul hb,← mul_assoc,act_mul (a*b) b,act_comm]

theorem scale_x {a b w : G} [IsMulCommutative (domain (a*b) w)]
    (e : domain (a*b) w = commutator G) (hb : b^3=1) (u : commutator G) :
    scale _ _ e (act (a*b⁻¹) u) = scale _ _ e (act b u) := by
  rw [act_x hb,scale_act]

theorem turn_elt {a b w : G} [IsMulCommutative (domain (a*b) w)]
    (e : domain (a*b) w = commutator G) (hb : b^3=1)
    (u : commutator G) (hu : act b u = (elem a b)⁻¹) :
    let f := scale _ _ e
    let x := a*b⁻¹
    f u + f (act x u) + f (act x (act x u)) = 0 := by
  let f := scale _ _ e
  have n := congrArg f (normB a hb)
  dsimp only [f] at n
  rw [scale_one,scale_mul,scale_mul] at n
  have q : u = (act (b*b) (elem a b))⁻¹ := by
    have r := congrArg (act (b*b)) hu
    rw [← act_mul,← mul_assoc,← pow_two,← pow_succ,hb,map_inv] at r
    have k : act (1:G) u = u := by apply Subtype.ext; simp [act_coe]
    rw [pow_two] at r
    exact k.symm.trans r
  dsimp only
  rw [scale_x e hb,scale_x e hb,act_comm (a*b⁻¹) b,scale_x e hb,hu,map_inv,scale_inv,scale_inv,q,scale_inv]
  convert congrArg Neg.neg n using 1 <;> abel

theorem locked {a b : G} (hb : b^3 = 1)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*b) (a⁻¹*b⁻¹))]
    (e : domain (a*b) (a⁻¹*b⁻¹) = commutator G)
    (n : width (dir (a*b) (a⁻¹*b⁻¹)) = 4) :
    4 ∣ addOrderOf (dir (a*b⁻¹) (a⁻¹*b) 0 - dir (a*b⁻¹) (a⁻¹*b) 1) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let u := elem a b⁻¹
  have co : (u:G) = y*x := by simp [u,elem,y,x]
  have hu : act b u = (elem a b)⁻¹ := by
    apply Subtype.ext
    rw [act_coe,co,Subgroup.coe_inv]
    simp [elem,x,y,mul_assoc]
  let k := addOrderOf (dir x y 0 - dir x y 1)
  have r := congrArg (scale _ _ e) (fixed_raw_power x y u co k (addOrderOf_nsmul_eq_zero _))
  rw [map_pow,map_mul,map_inv,scale_pow,scale_mul,scale_inv,scale_pow,scale_mul,scale_inv] at r
  have s := turn_elt e hb u hu
  dsimp only at s
  change _ + scale _ _ e (act x u) + scale _ _ e (act x (act x u)) = 0 at s
  have w : (3*k) • scale _ _ e (act x u) = 0 := by
    rw [mul_smul]
    have t := congrArg (k • ·) s
    simp only [smul_add,smul_neg,smul_zero] at t r
    calc
      _ = k • scale _ _ e u + k • scale _ _ e (act x u) + k • scale _ _ e (act x (act x u)) +
          (k • scale _ _ e (act x u) + -(k • scale _ _ e (act x (act x u))) -
          (k • scale _ _ e u + -(k • scale _ _ e (act x u)))) := by abel
      _ = _ := by rw [t,r];abel
  rw [show x = _ from rfl,scale_x e hb,hu,scale_inv,smul_neg,neg_eq_zero] at w
  have m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr w
  rw [scale_order _ _ e _ rfl,n] at m
  change 4 ∣ k
  omega

end
end Gillibert.Third
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] (d : Color → A)

def teeth (i j : Color) (g x : A) (k : ℕ) : List (Color × A) :=
  [(if k=0 then 2 else j, x+k • g),(i,x+k • g + d i)]

def band (i j : Color) (g x : A) : List (Color × A) :=
  (List.range (addOrderOf g)).flatMap (teeth d i j g x)

theorem teeth_links {i j : Color} (p : i ≠ 2) (q : i ≠ j) {g : A} (e : g=d i+d j)
    (x : A) (w : List ℕ) (ch : w.IsChain (fun k l => l=k+1)) :
    (w.flatMap (teeth d i j g x)).IsChain (Link d) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [List.flatMap_cons]
    refine List.IsChain.append ?_ (ih ch.of_cons) ?_
    · apply List.isChain_cons_cons.mpr
      refine ⟨⟨?_,rfl⟩,by simp⟩
      change (if k=0 then 2 else j) ≠ i
      split
      · exact p.symm
      · exact q.symm
    intro a ha b hb
    cases w with
    | nil => simp at hb
    | cons l w =>
      have t : l=k+1 := ch.rel
      subst l
      simp [teeth] at ha hb
      subst a b
      exact ⟨q,by simp [succ_nsmul,e,add_assoc]; abel⟩

theorem band_values [Finite A] (i j : Color) (g x : A) (y : A) :
    y ∈ (band d i j g x).map Prod.snd ↔
      y-x ∈ AddSubgroup.zmultiples g ∨ y-(x+d i) ∈ AddSubgroup.zmultiples g := by
  have move (t : A) : t ∈ AddSubgroup.zmultiples g ↔
      ∃ k ∈ List.range (addOrderOf g), t=k • g := by
    rw [← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff]
    refine ⟨?_,?_⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k % addOrderOf g,List.mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos _)),by simp⟩
    · rintro ⟨k,_,rfl⟩
      exact ⟨k,rfl⟩
  rw [move,move]
  simp only [band,List.map_flatMap,teeth,List.map_cons,List.map_nil,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨k,h,rfl|rfl⟩
    · exact .inl ⟨k,h,by abel⟩
    · exact .inr ⟨k,h,by abel⟩
  · rintro (⟨k,h,e⟩|⟨k,h,e⟩)
    · exact ⟨k,h,.inl (by rw [← e];abel)⟩
    · exact ⟨k,h,.inr (by rw [← e];abel)⟩

theorem band_unique (i j : Color) (g x : A) (n : d i ∉ AddSubgroup.zmultiples g) :
    ((band d i j g x).map Prod.snd).Nodup := by
  have diff (k l : ℕ) : x+k • g ≠ x+l • g+d i := by
    intro e
    have r : d i = k • g-l • g := by
      calc
        _ = (x+k • g)-(x+l • g) := by rw [e]; abel
        _ = _ := by abel
    exact n (r ▸ (AddSubgroup.zmultiples g).sub_mem
      ((AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples _) _)
      ((AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples _) _))
  rw [band,List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun k _ => ?_,List.nodup_range.imp_of_mem ?_⟩
  · simp only [teeth,List.map_cons,List.map_nil,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_false_eq_true,and_true]
    exact diff _ _
  · intro k l hk hl ne
    have notEq : x+k • g ≠ x+l • g := by
      intro e
      have t := add_left_cancel e
      rw [nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hk),
        Nat.mod_eq_of_lt (List.mem_range.mp hl)] at t
      exact ne t
    apply List.disjoint_left.mpr
    intro t ht hm
    simp only [teeth,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at ht hm
    rcases ht with rfl|rfl
    · exact hm.elim notEq (diff _ _)
    · exact hm.elim (diff _ _).symm (fun s => notEq (add_right_cancel s))

theorem band_ends [Finite A] (i j : Color) (g x : A) :
    (band d i j g x).head? = some (2,x) ∧
    ∃ k : ℕ, (band d i j g x).getLast? = some (i,x+k • g + d i) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (addOrderOf_pos g).ne'
  constructor
  · simp [band,e,List.range_succ_eq_map,teeth]
  · exact ⟨k,by simp [band,e,List.range_succ,teeth]⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q]

def pair (e : Color → Q) (t : Color × Q) : List Q := [t.2,t.2+e t.1]
def Join (e : Color → Q) (t s : Color × Q) : Prop := s.2 = t.2 + e t.1 + e 2
def Plan (e : Color → Q) :=
  ∃ w : List (Color × Q), (∀ t ∈ w, t.1 ≠ 2) ∧ w.IsChain (Join e) ∧
    (w.flatMap (pair e)).Nodup ∧ ∀ z, z ∈ w.flatMap (pair e)

variable [Finite A] (d : Color → A) (f : A →+ Q)
    (ker : ∀ u, f u = 0 ↔ u ∈ AddSubgroup.zmultiples (d 0 + d 1))
include ker

theorem single (x : A) (i : Color) (ne : i ≠ 2) (p : f x ≠ f x + f (d i)) :
    ∃ (l : List (Color × A)) (z : A),
      l.IsChain (Link d) ∧ (l.map Prod.snd).Nodup ∧
      l.head? = some (2,x) ∧ l.getLast? = some (i,z) ∧ f z = f x + f (d i) ∧
      ∀ y, y ∈ l.map Prod.snd ↔ f y ∈ pair (f ∘ d) (i,f x) := by
  let g := d 0 + d 1
  obtain ⟨j,q,e⟩ : ∃ j, i ≠ j ∧ g = d i + d j := by
    fin_cases i
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨0,by decide,add_comm _ _⟩
    · exact (ne rfl).elim
  have n : d i ∉ AddSubgroup.zmultiples g := fun m => p (by rw [(ker _).mpr m,add_zero])
  obtain ⟨h,k,last⟩ := band_ends d i j g x
  refine ⟨band d i j g x,_,teeth_links d ne q e x _ ((List.isChain_range _ _).mpr
    (fun _ _ => rfl)),band_unique d _ _ _ _ n,h,last,?_,?_⟩
  · have z : f g = 0 := (ker _).mpr (AddSubgroup.mem_zmultiples _)
    rw [map_add,map_add,map_nsmul,z,smul_zero,add_zero]
  · intro y
    rw [band_values,show g = _ from rfl,← ker,← ker,map_sub,map_sub,map_add,
      sub_eq_zero,sub_eq_zero]
    simp [pair]

theorem inflate (t : Color × Q) (w : List (Color × Q)) (x : A) (e : f x = t.2)
    (ok : ∀ r ∈ t::w, r.1 ≠ 2)
    (ch : (t::w).IsChain (Join (f ∘ d))) (nd : ((t::w).flatMap (pair (f ∘ d))).Nodup) :
    ∃ l : List (Color × A), l.head? = some (2,x) ∧ l.IsChain (Link d) ∧
      (l.map Prod.snd).Nodup ∧ ∀ z, z ∈ l.map Prod.snd ↔ f z ∈ (t::w).flatMap (pair (f ∘ d)) := by
  induction w generalizing t x
  all_goals
    rw [List.flatMap_cons] at nd
    obtain ⟨n,m,dis⟩ := List.nodup_append.mp nd
    have p : f x ≠ f x + f (d t.1) := by simpa [pair,e] using n
    obtain ⟨l,z,c,a,h,g,b,span⟩ := single d f ker x t.1 (ok _ List.mem_cons_self) p
    have lmem (y) : y ∈ l.map Prod.snd ↔ f y ∈ pair (f ∘ d) t := by
      rw [span,e]
  case nil => exact ⟨l,h,c,a,by simpa using lmem⟩
  case cons u w ih =>
      have eq : f (z + d 2) = u.2 := by rw [map_add,b,e]; exact Eq.symm ch.rel
      obtain ⟨r,rh,rc,rn,rs⟩ := ih u _ eq (fun v hv => ok _ (List.mem_cons_of_mem _ hv)) ch.of_cons m
      refine ⟨l ++ r,by rw [List.head?_append,h];rfl,c.append rc ?_,?_,?_⟩
      · simpa [g,rh] using (show Link d (t.1,z) (2,z + d 2) from ⟨ok _ List.mem_cons_self,rfl⟩)
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨a,rn,?_⟩
        exact fun y hy y' hy' n => dis _ ((lmem _).mp hy) _ ((rs _).mp hy') (congrArg f n)
      · intro y
        simp only [List.map_append,List.mem_append,lmem,rs,List.flatMap_cons]

theorem lift (onto : Function.Surjective f) (p : Plan (f ∘ d)) : Trace d := by
  obtain ⟨w,ok,ch,nd,cover⟩ := p
  cases w with
  | nil => exact (List.not_mem_nil (cover 0)).elim
  | cons t w =>
    obtain ⟨x,e⟩ := onto t.2
    obtain ⟨l,_,s,n,m⟩ := inflate d f ker t w x e ok ch nd
    exact ⟨l,s,n,fun z => (m z).mpr (cover _)⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A]

def form (r s k : ℤ) := r*r + s*s + k*k - r*s - s*k - k*r

theorem parity {r s k : ℤ} (e : 2 ∣ r+s+k) (f : 2 ∣ form r s k) :
    2 ∣ r ∧ 2 ∣ s ∧ 2 ∣ k := by
  have t : ∀ a b c : ZMod 2, a+b+c = 0 →
      a*a+b*b+c*c-a*b-b*c-c*a = 0 → a=0 ∧ b=0 ∧ c=0 := by decide
  have u := t (r:ZMod 2) s k
  have p (x : ℤ) : (x : ZMod 2) = 0 ↔ 2 ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  rw [← p] at e f
  simp only [form,Int.cast_add,Int.cast_sub,Int.cast_mul] at e f
  rw [← p,← p,← p]
  exact u e f

theorem eliminate {a b c : A} {r s k : ℤ}
    (e : r • a + s • b + k • c = 0) (f : r • b + s • c + k • a = 0)
    (g : r • c + s • a + k • b = 0) : form r s k • (a-b) = 0 := by
  calc
    _ = (r - s) • (r • a + s • b + k • c) + (k-r) • (r • b + s • c + k • a) +
        (s-k) • (r • c + s • a + k • b) := by unfold form; module
    _ = 0 := by simp [e,f,g]

theorem force {a b c : A} {r s k : ℤ}
    (e : r • a + s • b + k • c = 0) (f : r • b + s • c + k • a = 0)
    (g : r • c + s • a + k • b = 0)
    (sum : 4 ∣ r+s+k) (order : 4 ∣ addOrderOf (a-b)) : 4 ∣ r ∧ 4 ∣ s ∧ 4 ∣ k := by
  have d : ∀ n : ℤ, n • (a-b) = 0 → 4 ∣ n := fun n h =>
    dvd_trans (show (4:ℤ) ∣ (addOrderOf (a-b) : ℤ) by exact_mod_cast order)
      (addOrderOf_dvd_iff_zsmul_eq_zero.mpr h)
  have w := d _ (eliminate e f g)
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩,⟨k,rfl⟩⟩ := parity (show 2 ∣ r+s+k by omega)
    (show 2 ∣ form r s k by omega)
  have v := eliminate (a := (2:ℤ) • a) (b := (2:ℤ) • b) (c := (2:ℤ) • c)
    (r := r) (s := s) (k := k) (by convert e using 1;module)
    (by convert f using 1;module) (by convert g using 1;module)
  rw [← smul_sub,← mul_smul] at v
  have low := d _ v
  obtain ⟨o,p,q⟩ := parity (show 2 ∣ r+s+k by omega) (show 2 ∣ form r s k by omega)
  omega

variable (d : Color → A)

theorem independent (h : Rotates d) (m : width d = 4) (order : 4 ∣ addOrderOf (d 0 - d 1))
    (r s k : ℤ) (e : r • d 0 + s • d 1 + k • d 2 = 0) : 4 ∣ r ∧ 4 ∣ s ∧ 4 ∣ k := by
  have sum : 4 ∣ r+s+k := by
    have z := congrArg (layer d) e
    simp only [map_zero,map_add,map_zsmul,equal d 1,equal d 2,← add_smul] at z
    have t := addOrderOf_dvd_iff_zsmul_eq_zero.mpr z
    change (↑(width d) : ℤ) ∣ _ at t
    rw [m] at t
    exact t
  obtain ⟨f,x,y,z⟩ := h.turn
  have u := congrArg f e
  simp only [map_zero,map_add,map_zsmul,x,y,z] at u
  have v := congrArg f u
  simp only [map_zero,map_add,map_zsmul,x,y,z] at v
  exact force e u v sum order

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

def coords : List (ℤ × ℤ) := [(0,0),(1,0),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3)]
def vec (u v : P) (i : ℤ × ℤ) : P := i.1 • u + i.2 • v

structure Grid (u v : P) : Prop where
  two : (2:ℤ) • u = 0
  four : (4:ℤ) • v = 0
  uniq : ∀ i j : ℤ, i • u + j • v = 0 → 2 ∣ i ∧ 4 ∣ j
  full : ∀ t : P, ∃ i j : ℤ, i • u + j • v = t

theorem Grid.distinct {u v : P} (g : Grid u v) : (coords.map (vec u v)).Nodup := by
  apply (show coords.Nodup by decide).map_on
  have sm : ∀ q ∈ coords, 0 ≤ q.1 ∧ q.1 < 2 ∧ 0 ≤ q.2 ∧ q.2 < 4 := by decide
  rintro ⟨i,j⟩ h ⟨k,l⟩ m eq
  have x := sm _ h
  have y := sm _ m
  have z := g.uniq (i-k) (j-l) (by
    change i • u + j • v = k • u + l • v at eq
    convert sub_eq_zero.mpr eq using 1
    rw [sub_smul,sub_smul];abel)
  exact Prod.ext (by dsimp at *; omega) (by dsimp at *; omega)

theorem Grid.cover {u v : P} (g : Grid u v) (t : P) : t ∈ coords.map (vec u v) := by
  obtain ⟨i,j,rfl⟩ := g.full t
  have mod (x m : ℤ) (w : P) (e : m • w = 0) : (x%m) • w = x • w := by
    conv => rhs; rw [← Int.emod_add_mul_ediv x m]
    rw [add_smul,Int.mul_comm,mul_smul,e,smul_zero,add_zero]
  refine List.mem_map.mpr ⟨(i%2,j%4),?_,?_⟩
  · have a : i%2 = 0 ∨ i%2 = 1 := by omega
    have b : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
    rcases a with h|h <;> rcases b with k|k|k|k <;> rw [h,k] <;> decide
  · exact congrArg₂ (· + ·) (mod i 2 u g.two) (mod j 4 v g.four)

def block (e : Color → Q) (x : Q) : List (Color × Q) :=
  let t := e 0 + e 2
  [(0,x),(0,x+t),(0,x+2 • t),(1,x+3 • t)]

theorem locations (e : Color → Q) (p : Q →+ P) (n : e 1 = -e 0)
    (g : Grid (p (e 0)) (p (e 0 + e 2))) :
    (((block e 0).flatMap (pair e)).map p) = coords.map (vec (p (e 0)) (p (e 0 + e 2))) := by
  have h : -(p (e 0)) = p (e 0) := (neg_eq_iff_add_eq_zero.mpr (by
    simpa [two_smul] using g.two))
  simp [block,pair,n,coords,vec,h,add_comm]
  abel_nf
  simp

theorem position (e : Color → Q) (x : Q) :
    (block e x).flatMap (pair e) = ((block e 0).flatMap (pair e)).map (x+·) := by
  simp [block,pair,add_assoc]

theorem chain (e : Color → Q) (n : e 1 = -e 0) (t : 4 • e 2 = 0)
    (r : List Q) (ch : r.IsChain (fun x y => y = x + 2 • e 0)) :
    (r.flatMap (block e)).IsChain (Join e) := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.flatMap_cons]
    refine List.IsChain.append ?_ (ih ch.of_cons) ?_
    · simp [block,List.isChain_cons_cons,Join]
      constructor <;> abel_nf
      simp
    intro a ha b hb
    cases r with
    | nil => simp at hb
    | cons y r =>
      have k : y=x + 2 • e 0 := ch.rel
      simp [block] at ha hb
      subst a b y
      simp only [Join,n]
      calc
        _ = x + 2 • e 0 + 4 • e 2 := by rw [t,add_zero]
        _ = _ := by abel

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

theorem plan [Finite Q] (e : Color → Q) (p : Q →+ P)
    (ker : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • e 0))
    (n : e 1 = -e 0) (t : 4 • e 2 = 0)
    (g : Grid (p (e 0)) (p (e 0 + e 2))) : Plan e := by
  let H := AddSubgroup.zmultiples (2 • e 0)
  have m : 2 • e 0 ∈ H := AddSubgroup.mem_zmultiples _
  obtain ⟨r,nd,ch,span⟩ := march H _ _ m m (fun L l _ => AddSubgroup.zmultiples_le.mpr l)
  have line := chain e n t r (ch.imp (fun {_ _} h => h.elim id id))
  let v := (block e 0).flatMap (pair e)
  have loc : v.map p = _ := locations e p n g
  have vn : (v.map p).Nodup := loc.symm ▸ g.distinct
  have order : ((r.flatMap (block e)).flatMap (pair e)) =
      r.flatMap (fun x => v.map (x+·)) := by
    rw [List.flatMap_assoc]
    exact congrArg (fun f => r.flatMap f) (funext (position e))
  refine ⟨r.flatMap (block e),?_,line,?_,?_⟩
  · intro s hs
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hs
    simp [block] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> dsimp <;> decide
  · rw [order]
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => (List.Nodup.of_map _ vn).map (fun _ _ h => add_left_cancel h),?_⟩
    apply nd.imp_of_mem
    intro x y hx hy ne
    apply List.disjoint_left.mpr
    intro z a b
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
    obtain ⟨v',hv,eq⟩ := List.mem_map.mp b
    have q := congrArg p eq
    rw [map_add,map_add,(ker x).mpr ((span _).mp hx),(ker y).mpr ((span _).mp hy),
      zero_add,zero_add] at q
    have em := List.inj_on_of_nodup_map vn hv hu q
    subst v'
    exact ne (add_right_cancel eq.symm)
  · intro z
    have w : p z ∈ v.map p := by rw [loc]; exact g.cover _
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp w
    rw [order,List.mem_flatMap]
    exact ⟨z-y,(span _).mpr ((ker _).mp (by rw [map_sub,eq,sub_self])),
      List.mem_map.mpr ⟨y,hy,sub_add_cancel _ _⟩⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

theorem spanning (d : Color → A) (h : Rotates d) (q : A →+ P) (sur : Function.Surjective q)
    (n : q (d 1) = -q (d 0)) (t : P) :
    ∃ i j : ℤ, i • q (d 0) + j • (q (d 0) + q (d 2)) = t := by
  let u := q (d 0)
  let v := q (d 0) + q (d 2)
  let H : AddSubgroup P := {
    carrier := {t | ∃ i j : ℤ, i • u + j • v = t}
    zero_mem' := ⟨0,0,by simp⟩
    add_mem' := by
      rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
      exact ⟨i+k,j+l,by rw [add_smul,add_smul];abel⟩
    neg_mem' := by
      rintro _ ⟨i,j,rfl⟩
      exact ⟨-i,-j,by simp [add_comm]⟩ }
  have le : H.comap q = ⊤ := by
    apply h.spans
    intro i
    fin_cases i
    · exact ⟨1,0,by simp [u]⟩
    · exact ⟨-1,0,by simp [u,n]⟩
    · exact ⟨-1,1,by simp [u,v]⟩
  obtain ⟨z,rfl⟩ := sur t
  exact (show z ∈ H.comap q by rw [le];trivial)

theorem grid_of_order (d : Color → A) (h : Rotates d) (m : width d = 4)
    (ord : 4 ∣ addOrderOf (d 0 - d 1))
    (f : A →+ Q) (p : Q →+ P)
    (k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1))
    (l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0)))
    (sur : Function.Surjective (p.comp f)) (n : f (d 1) = -f (d 0))
    (z : 4 • f (d 2) = 0) :
    Grid (p (f (d 0))) (p (f (d 0) + f (d 2))) := by
  have two : (2:ℤ) • p (f (d 0)) = 0 := by
    simpa [two_smul] using (l _).mpr (AddSubgroup.mem_zmultiples (2 • f (d 0)))
  refine ⟨two,?_,?_,?_⟩
  · have a : (4:ℤ) • p (f (d 0)) = 0 := by
      rw [show (4:ℤ) = 2*2 by decide,mul_smul,two,smul_zero]
    have b : (4:ℤ) • p (f (d 2)) = 0 := by
      rw [show (4:ℤ) = ↑(4:ℕ) from rfl,natCast_zsmul]; simpa using congrArg p z
    rw [map_add,smul_add,a,b,add_zero]
  · intro i j rel
    rw [← map_zsmul p,← map_zsmul p,← map_add p,l] at rel
    obtain ⟨r,e⟩ := AddSubgroup.mem_zmultiples_iff.mp rel
    have mem : i • d 0 + j • (d 0 + d 2) - r • (2 • d 0) ∈ AddSubgroup.zmultiples (d 0+d 1) := by
      rw [← k,map_sub,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_nsmul,e,sub_self]
    obtain ⟨s,w⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
    have u := independent d h m ord (i+j-2*r-s) (-s) j (by
      convert sub_eq_zero.mpr w.symm using 1
      module)
    omega
  · intro t
    rw [map_add]
    exact spanning d h _ sur (by simp [n]) t

theorem four [Finite A] (d : Color → A) (h : Rotates d) (m : width d = 4)
    (ord : 4 ∣ addOrderOf (d 0 - d 1)) : Trace d := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (d 0+d 1))
  let p := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 • f (d 0)))
  have k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0)) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have n : f (d 1) = -f (d 0) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← map_add]
    exact (k _).mpr (AddSubgroup.mem_zmultiples _)
  have z : 4 • f (d 2) = 0 := by
    have s := period_sum d h
    rw [m,total] at s
    have v := congrArg f s
    rwa [map_nsmul,map_add,map_add,n,add_neg_cancel,zero_add,map_zero] at v
  have sur : Function.Surjective (p.comp f) :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
  apply lift d f k (QuotientAddGroup.mk'_surjective _)
  exact plan _ p l n z (grid_of_order d h m ord f p k l sur n z)


end
end Gillibert.Third.Domino
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}

theorem path_of_trace (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (q : Trace (dir (a*b⁻¹) (a⁻¹*b))) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨d,all⟩ := present p hc out
  obtain ⟨w,inside,nd,ch,span⟩ := route_of_trace _ _ q
  exact d.path all w inside nd ch span

theorem thin_or_trace (p : Pair s t a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (out : a*b⁻¹ ∉ commutator G)
    (two : ¬2 ∣ Nat.card (commutator G)) (three : ¬3 ∣ Nat.card (commutator G)) :
    width (dir (a*b⁻¹) (a⁻¹*b)) = 1 ∨ Trace (dir (a*b⁻¹) (a⁻¹*b)) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let d := dir x y
  have pos : 0 < width d := addOrderOf_pos _
  have divides : width d ∣ Nat.card (commutator G) := by
    refine dvd_trans ((measure x y (fun h => out (domain_le p h)) (orderOf (y*x))).mpr ?_)
      ((commutator G).orderOf_dvd_natCard (domain_le p (start x y)))
    rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _
  have t : ¬2 ∣ width d := fun v => two (dvd_trans v divides)
  have f : ¬3 ∣ width d := fun v => three (dvd_trans v divides)
  by_cases e : width d = 1
  · exact .inl e
  exact .inr (trace d (rotates x y) (by omega))

variable [IsMulCommutative (commutator G)]

theorem path_small (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (m : a*b⁻¹ ∈ commutator G) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have n : a⁻¹*b ∈ commutator G := by
    rw [ab_eq,map_mul,map_inv,mul_inv_eq_one] at m
    rw [ab_eq,map_mul,map_inv,m,inv_mul_cancel]
  exact p.trace_short hc vt (.inl (setLike_mul_comm n m))

theorem both_thin (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹))]
    (m : width (dir (a*b⁻¹) (a⁻¹*b)) = 1)
    (n : width (dir (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have q := domain_exact p.right_inv hc z
  have e := q.trans (domain_exact p hc xx).symm
  have k := full_inner _ _ (fun h => z (domain_le p.right_inv h)) n
  have cy := cyclic_of_fixed _ _ m _ _ e k (by rw [inv_inv]; exact fixed_raw p.acube p.bcube)
  have r := rotates (a*b⁻¹) (a⁻¹*b)
  obtain ⟨u,v⟩ := present p hc out
  exact Cuts.path u v (first_fill _ r m cy) (second_fill _ r m cy)

/-- Two cyclic subgroups of order three with abelian derived group of order prime to six. -/
theorem prime_six (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ha : orderOf a = 3) (hb : orderOf b = 3)
    (two : ¬2 ∣ Nat.card (commutator G)) (three : ¬3 ∣ Nat.card (commutator G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have oa : a ∉ commutator G := fun h =>
    three (ha ▸ (commutator G).orderOf_dvd_natCard h)
  have ob : b ∉ commutator G := fun h =>
    three (hb ▸ (commutator G).orderOf_dvd_natCard h)
  by_cases xx : a*b⁻¹ ∈ commutator G
  · exact path_small p hc vt xx
  by_cases z : a*(b⁻¹)⁻¹ ∈ commutator G
  · exact path_small p.right_inv hc vt z
  have zz : a*b ∉ commutator G := by simpa using z
  have out : a ∉ kernelPair a b := fun u => (ab_orbit p u).elim oa (fun h => h.elim ob zz)
  have other : a ∉ kernelPair a b⁻¹ := fun u => (ab_orbit p.right_inv u).elim oa
    (fun h => h.elim (fun v => ob ((commutator G).inv_mem_iff.mp v)) xx)
  have i : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [domain_exact p hc xx]; infer_instance
  have j : IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) := by
    rw [domain_exact p.right_inv hc z]; infer_instance
  rcases thin_or_trace p xx two three with h|h
  · rcases thin_or_trace p.right_inv z two three with k|k
    · exact both_thin p hc out xx zz h k
    · exact path_of_trace p.right_inv hc other k
  · exact path_of_trace p hc out h


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}

theorem narrow_or_trace (p : Pair s t a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (out : a*b⁻¹ ∉ commutator G) (three : ¬3 ∣ Nat.card (commutator G)) :
    width (dir (a*b⁻¹) (a⁻¹*b)) = 1 ∨ width (dir (a*b⁻¹) (a⁻¹*b)) = 4 ∨
    Trace (dir (a*b⁻¹) (a⁻¹*b)) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let d := dir x y
  have pos : 0 < width d := addOrderOf_pos _
  have divides : width d ∣ Nat.card (commutator G) := by
    refine dvd_trans ((measure x y (fun h => out (domain_le p h)) (orderOf (y*x))).mpr ?_)
      ((commutator G).orderOf_dvd_natCard (domain_le p (start x y)))
    rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _
  have f : ¬3 ∣ width d := fun v => three (dvd_trans v divides)
  by_cases e : width d = 1
  · exact .inl e
  by_cases q : width d = 4
  · exact .inr (.inl q)
  exact .inr (.inr (trace d (rotates x y) (by omega)))

variable [IsMulCommutative (commutator G)]

theorem help_thin {c : G} (p : Pair s t a b) (hc' : c = b⁻¹) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*c⁻¹) (a⁻¹*c))]
    (m : width (dir (a*b⁻¹) (a⁻¹*b)) = 4)
    (n : width (dir (a*c⁻¹) (a⁻¹*c)) = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  subst c
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have q := domain_exact p.right_inv hc z
  have e := q.trans (domain_exact p hc xx).symm
  have k := full_inner _ _ (fun h => z (domain_le p.right_inv h)) n
  let d := dir (a*b⁻¹) (a⁻¹*b)
  let u := cost d [2,0,2] + d 0
  have ok := able_of_fixed _ _ _ _ e k (by rw [inv_inv]; exact fixed_raw p.acube p.bcube) u
  have l : Spell d (width d) (u-d 0) := by
    refine ⟨[2,0,2],⟨rfl,rfl,by decide⟩,m.symm,?_⟩
    rw [show u = _ from rfl,add_sub_cancel_right]
  exact path_of_trace p hc out (from_able _ (rotates _ _) l ok)

omit [Finite G] in
theorem pin {v : G} (hv : v = a*b) (hb : b^3=1)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain v (a⁻¹*b⁻¹))]
    (e : domain v (a⁻¹*b⁻¹) = commutator G)
    (n : width (dir v (a⁻¹*b⁻¹)) = 4) :
    4 ∣ addOrderOf (dir (a*b⁻¹) (a⁻¹*b) 0 - dir (a*b⁻¹) (a⁻¹*b) 1) := by
  subst v
  exact locked hb e n

/-- Two cyclic subgroups of order three with abelian derived group of order prime to three. -/
theorem metabelian (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ha : orderOf a = 3) (hb : orderOf b = 3)
    (three : ¬3 ∣ Nat.card (commutator G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have oa : a ∉ commutator G := fun h =>
    three (ha ▸ (commutator G).orderOf_dvd_natCard h)
  have ob : b ∉ commutator G := fun h =>
    three (hb ▸ (commutator G).orderOf_dvd_natCard h)
  by_cases xx : a*b⁻¹ ∈ commutator G
  · exact path_small p hc vt xx
  by_cases z : a*(b⁻¹)⁻¹ ∈ commutator G
  · exact path_small p.right_inv hc vt z
  have zz : a*b ∉ commutator G := by simpa using z
  have out : a ∉ kernelPair a b := fun u => (ab_orbit p u).elim oa (fun h => h.elim ob zz)
  have other : a ∉ kernelPair a b⁻¹ := fun u => (ab_orbit p.right_inv u).elim oa
    (fun h => h.elim (fun v => ob ((commutator G).inv_mem_iff.mp v)) xx)
  have i : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [domain_exact p hc xx]; infer_instance
  have j : IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) := by
    rw [domain_exact p.right_inv hc z]; infer_instance
  rcases narrow_or_trace p xx three with h|h|h
  · rcases narrow_or_trace p.right_inv z three with k|k|k
    · exact both_thin p hc out xx zz h k
    · exact help_thin p.right_inv (inv_inv b).symm hc other z xx k h
    · exact path_of_trace p.right_inv hc other k
  · rcases narrow_or_trace p.right_inv z three with k|k|k
    · exact help_thin p rfl hc out xx zz h k
    · have r := pin (show a*(b⁻¹)⁻¹ = a*b by rw [inv_inv]) p.bcube
        (domain_exact p.right_inv hc z) k
      exact path_of_trace p hc out (Domino.four _ (rotates _ _) h r)
    · exact path_of_trace p.right_inv hc other k
  · exact path_of_trace p hc out h


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {A : Type} [AddCommGroup A]

theorem cyclic_able (d : Color → A) (h : Rotates d) (cy : IsAddCyclic A) (u : A) :
    Able d u := by
  obtain ⟨f,s,t,_⟩ := h.turn
  intro H _ v
  have w := carries cy f H v
  rw [map_sub,s,t] at w
  rw [base,AddSubgroup.closure_le]
  rintro z (rfl|rfl)
  · exact v
  · exact w

theorem six_or_four [Finite A] (d : Color → A) (h : Rotates d)
    (tiny : width d = 4 ∨ width d = 6) (ok : ∀ u, Able d u) : Trace d := by
  obtain ⟨l,g,e⟩ : ∃ l, Good l ∧ l.length+1 = width d := by
    rcases tiny with v|v
    · exact ⟨[2,0,2],⟨rfl,rfl,by decide⟩,v.symm⟩
    · exact ⟨[2,0,2,0,2],⟨rfl,rfl,by decide⟩,v.symm⟩
  apply from_able d h _ (ok (cost d l + d 0))
  exact ⟨l,g,e,(add_sub_cancel_right _ _).symm⟩

theorem cyclic_case [Finite A] (d : Color → A) (h : Rotates d)
    (cy : IsAddCyclic A) : Fills (d 2 + d 0) ∨ Trace d := by
  by_cases odd : 2 ∣ width d
  · right
    have pos : 0 < width d := addOrderOf_pos _
    by_cases v : width d = 4 ∨ width d = 6
    · exact six_or_four d h v (cyclic_able d h cy)
    exact trace d h (by omega)
  · exact .inl (single_fill d h odd cy)

variable {G : Type} [Group G] {S : Set G} {s t : S} {a b : G}
variable (x y : G) [IsMulCommutative (domain x y)]

theorem of_generator (c : G) (mc : c ∈ domain x y)
    (span : domain x y ≤ Subgroup.zpowers (x^3) ⊔ Subgroup.zpowers c) :
    IsAddCyclic (Coord x y) := by
  let t : domain x y := ⟨c,mc⟩
  let Q := AddSubgroup.zmultiples (val x y t)
  let H : Subgroup G := {
    carrier := {z | ∃ u : domain x y, (u:G) = z ∧ val x y u ∈ Q}
    one_mem' := ⟨1,rfl,by rw [(val_zero x y _).mpr (Subgroup.one_mem _)]; exact Q.zero_mem⟩
    mul_mem' := by
      rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
      exact ⟨u*v,rfl,by rw [val_mul]; exact Q.add_mem hu hv⟩
    inv_mem' := by
      rintro _ ⟨u,rfl,hu⟩
      exact ⟨u⁻¹,rfl,by rw [val_inv]; exact Q.neg_mem hu⟩ }
  have le : domain x y ≤ H := span.trans (sup_le
    (Subgroup.zpowers_le.mpr ⟨root x y,rfl,by rw [val_cube]; exact Q.zero_mem⟩)
    (Subgroup.zpowers_le.mpr ⟨t,rfl,AddSubgroup.mem_zmultiples _⟩))
  apply isAddCyclic_iff_exists_zmultiples_eq_top.mpr
  refine ⟨val x y t,top_unique ?_⟩
  intro w _
  obtain ⟨v,rfl⟩ := val_onto x y w
  obtain ⟨s,e,h⟩ := le v.2
  rwa [← show s = v from Subtype.ext e]

theorem cyclic_path [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (cy : IsAddCyclic (Coord (a*b⁻¹) (a⁻¹*b))) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  rcases cyclic_case _ (rotates _ _) cy with h|h
  · obtain ⟨d,k⟩ := present p hc out
    exact Cuts.extended d k h
  · exact path_of_trace p hc out h

theorem generated_by_two [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    [IsMulCommutative (commutator G)]
    (proper : a*b⁻¹ ∉ commutator G)
    (c : G) (mc : c ∈ commutator G)
    (span : commutator G ≤ Subgroup.zpowers ((a*b⁻¹)^3) ⊔ Subgroup.zpowers c) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have e := domain_exact p hc proper
  have co : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [e]; infer_instance
  exact cyclic_path p hc out (of_generator _ _ c (e.symm ▸ mc) (e.le.trans span))


end
end Gillibert.Third
end

section
/-!
For two cyclic stabilizers of equal orders projecting faithfully to
the abelianization, orient their generators so that the product has
precisely the period of the projected rows.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b : G} {q : G →* H} {m : ℕ}

theorem gcd_power [Finite G] (b : G) (m : ℕ) :
    Subgroup.zpowers (b^m) = Subgroup.zpowers (b^(Nat.gcd (orderOf b) m)) := by
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.zpowers_le]
    generalize he : Nat.gcd (orderOf b) m = g
    obtain ⟨k,e⟩ := (show g ∣ m by rw [← he]; exact Nat.gcd_dvd_right _ _)
    rw [e,pow_mul]
    exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _
  · rw [Nat.card_zpowers,Nat.card_zpowers,orderOf_pow,orderOf_pow,
      Nat.gcd_eq_right (Nat.gcd_dvd_left _ _)]

theorem common_power [Finite G] (b u : G) (hu : u ∈ Subgroup.zpowers b)
    (ord : orderOf u = orderOf (b^m)) :
    Subgroup.zpowers u = Subgroup.zpowers (b^m) := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hu)
  have e : Nat.gcd (orderOf b) j = Nat.gcd (orderOf b) m := by
    apply Nat.eq_of_mul_eq_mul_left (orderOf_pos (b^j))
    conv_rhs => rw [ord]
    rw [orderOf_pow,orderOf_pow,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rw [gcd_power b j,gcd_power b m,e]

theorem lift_unit {n d i : ℕ} [NeZero d] (div : n ∣ d) (cop : i.Coprime n) :
    ∃ j : ℕ, j.Coprime d ∧ j ≡ i [MOD n] := by
  obtain ⟨u,h⟩ := ZMod.unitsMap_surjective div (ZMod.unitOfCoprime i cop)
  refine ⟨(u : ZMod d).val,ZMod.val_coe_unit_coprime u,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← ZMod.cast_eq_val,← ZMod.unitsMap_val div u,h,ZMod.coe_unitOfCoprime]

theorem lift_generator [Finite G] [Finite H] (q : G →* H) (b : G) (m : ℕ)
    (u : H) (gen : Subgroup.zpowers u = Subgroup.zpowers ((q b)^m)) :
    ∃ y : G, Subgroup.zpowers b = Subgroup.zpowers y ∧ (q y)^m = u := by
  let v := (q b)^m
  have div : orderOf v ∣ orderOf b := orderOf_dvd_iff_pow_eq_one.mpr (by
    unfold v
    rw [← pow_mul,mul_comm,pow_mul,← map_pow,pow_orderOf_eq_one,map_one,one_pow])
  have mem : u ∈ Subgroup.zpowers v := by rw [← show Subgroup.zpowers u = Subgroup.zpowers v from gen]
                                          exact Subgroup.mem_zpowers _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
  change v^i=u at hi
  have cop : i.Coprime (orderOf v) := mem_zpowers_pow_iff.mp
    (by rw [hi,gen];exact Subgroup.mem_zpowers _)
  have : NeZero (orderOf b) := ⟨(orderOf_pos b).ne'⟩
  obtain ⟨j,hj,e⟩ := lift_unit div cop
  refine ⟨b^j,le_antisymm (Subgroup.zpowers_le.mpr (mem_zpowers_pow_iff.mpr hj))
    (Subgroup.zpowers_le.mpr ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _)),?_⟩
  rw [map_pow,← pow_mul,mul_comm,pow_mul]
  exact (pow_eq_pow_iff_modEq.mpr e : v^j=v^i).trans hi

theorem Frame.rescale [Finite G] [Finite H]
    (r : Frame s t (s:G) (t:G)) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (comm : q s*q t=q t*q s)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (ord : orderOf (s:G) = orderOf (t:G))
    (size : m = Nat.card (Cycles (q s))) :
    ∃ b : G, Frame s t (s:G) b ∧ ((s:G)*b)^m ∈ C := by
  have fall := r.flip.power_falls hc sur comm.symm (size.trans (projected_size ker free ord))
  have eq : orderOf ((q s)^m) = orderOf ((q t)^m) := by
    rw [orderOf_pow,orderOf_pow,order_of_free ker _ (free s),
      order_of_free ker _ (free t),ord]
  obtain ⟨b,hb,e⟩ := lift_generator q t m ((q s)^m)⁻¹
    (Subgroup.zpowers_inv.trans (common_power _ _ fall eq))
  have bymem : q b ∈ Subgroup.zpowers (q t) := by
    rw [← MonoidHom.map_zpowers,hb,MonoidHom.map_zpowers]
    exact Subgroup.mem_zpowers _
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp bymem
  have cp : Commute (q s) (q b) := by
    rw [← hi];exact (show Commute (q s) (q t) from comm).zpow_right i
  exact ⟨b,⟨r.ne,r.all,rfl,hb⟩,by
    rw [← ker,MonoidHom.mem_ker,map_pow,map_mul,cp.mul_pow,e,mul_inv_cancel]⟩


end Gillibert.Two
end

section
/-!
When the quotient has one or three rows, the two-gap and trace
methods apply to a three-matching spanning subgraph.
-/

open scoped Classical IsMulCommutative
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b x y : G} {q : G →* H} {n : ℕ}

theorem DoubleCycle.small_band [Finite G] [DecidableEq V] [C.Normal]
    {Γ : SimpleGraph V} {L R : G → V}
    (d : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (all : ∀ a, ∃ t ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L t ∨ a = R t)
    (gen : C = Subgroup.zpowers (y*x)) (pow : x^3 ∈ C) :
    ∃ (s t : V) (q : Γ.Walk s t), q.IsHamiltonian := by
  have eq : Third.domain x y = C := by
    refine le_antisymm ?_ (by rw [gen]; exact Subgroup.zpowers_le.mpr (Third.start _ _))
    rw [Third.domain,Subgroup.closure_le]
    rintro u (rfl|⟨i,rfl⟩)
    · exact pow
    · exact shift_mem (show y*x ∈ C by rw [gen];exact Subgroup.mem_zpowers _) _ _
  have : IsMulCommutative (Third.domain x y) := by rw [eq,gen]; infer_instance
  have cy := Third.of_generator x y (y*x) (Third.start _ _)
    (by rw [eq,gen]; exact le_sup_right)
  rcases Third.cyclic_case _ (Third.rotates x y) cy with h|h
  · exact Third.Cuts.extended d all h
  · obtain ⟨w,inside,nd,ch,span⟩ := Third.route_of_trace x y h
    exact d.path all w inside nd ch span

theorem Frame.unique_rungs [Finite H]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (free : Subgroup.zpowers (s:G) ⊓ C = ⊥)
    (comm : q a*q b = q b*q a)
    (size : n+1 = Nat.card (Cycles (q s))) (period : (a*b)^(n+1) ∈ C)
    {u : G} (mem : u ∈ Subgroup.zpowers (a*b) ⊔ Subgroup.zpowers (a⁻¹*b⁻¹))
    (us : u ∈ Subgroup.zpowers (s:G)) : u = 1 := by
  let x := q a*q b
  have per : x^(n+1) = 1 := by
    rw [← ker,MonoidHom.mem_ker,map_pow,map_mul] at period
    exact period
  have le : Subgroup.zpowers (a*b) ⊔ Subgroup.zpowers (a⁻¹*b⁻¹) ≤
      (Subgroup.zpowers x).comap q := by
    refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
    · rw [Subgroup.mem_comap,map_mul];exact Subgroup.mem_zpowers _
    · rw [Subgroup.mem_comap,map_mul,map_inv,map_inv,← mul_inv_rev,← comm]
      exact (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  have su : q u ∈ Subgroup.zpowers (q s) := by
    rw [← MonoidHom.map_zpowers]; exact ⟨_,us,rfl⟩
  have eq : q u=1 := by
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
      (show q u ∈ Subgroup.zpowers x from le mem))
    have lt := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_dvd (Nat.succ_pos n)
      (orderOf_dvd_iff_pow_eq_one.mpr per))
    have fi : fiber (q s) (x^0) = fiber (q s) (x^i) := by
      rw [fiber_eq,pow_zero,inv_one,mul_one,show x^i=q u from e]
      exact su
    have iz := (r.rung hc sur comm size).1 (a₁ := ⟨0,Nat.succ_pos n⟩) (a₂ := ⟨i,lt⟩) fi
    rw [← show x^i=q u from e,← show 0=i from congrArg Fin.val iz,pow_zero]
  apply Subgroup.mem_bot.mp
  rw [← free]
  exact ⟨us,show u ∈ C by rw [← ker,MonoidHom.mem_ker,eq]⟩

end Gillibert.Two
end

section
/-!
Length and coverage witnesses for chains of consecutive strips.
A final count implies that the vertices are distinct.
-/

open scoped Classical
open Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {a b c d : V} {m n : ℕ} {P Q : V → Prop}

def Ribbon (Γ : SimpleGraph V) (a b : V) (n : ℕ) (P : V → Prop) : Prop :=
  ∃ l : List V, l.IsChain Γ.Adj ∧ l.head? = some a ∧ l.getLast? = some b ∧
    l.length = n ∧ ∀ v, P v → v ∈ l

namespace Ribbon

theorem single (Γ : SimpleGraph V) (a : V) :
    Ribbon Γ a a 1 (fun v => v = a) :=
  ⟨[a],by simp,rfl,rfl,rfl,by simp⟩

theorem rev (r : Ribbon Γ a b n P) : Ribbon Γ b a n P := by
  obtain ⟨l,h,u,v,e,m⟩ := r
  exact ⟨l.reverse,List.isChain_reverse.mpr (h.imp (fun {_ _} k => k.symm)),
    by simpa,by simpa,by simpa,by simpa using m⟩

theorem mono (r : Ribbon Γ a b n P) (h : ∀ v, Q v → P v) : Ribbon Γ a b n Q := by
  obtain ⟨l,s,u,v,e,m⟩ := r
  exact ⟨l,s,u,v,e,fun x k => m x (h x k)⟩

theorem link (r : Ribbon Γ a b n P) (s : Ribbon Γ c d m Q) (e : Γ.Adj b c) :
    Ribbon Γ a d (n+m) (fun v => P v ∨ Q v) := by
  obtain ⟨l,p,u,v,len,h⟩ := r
  obtain ⟨k,q,w,z,size,g⟩ := s
  refine ⟨l++k,List.isChain_append.mpr ⟨p,q,?_⟩,?_,?_,?_,?_⟩
  · simpa [v,w] using e
  · rw [List.head?_append,u];rfl
  · rw [List.getLast?_append,z];rfl
  · rw [List.length_append,len,size]
  · intro x hx
    exact List.mem_append.mpr (hx.imp (h _) (g _))

theorem enough [Finite V] [DecidableEq V] (r : Ribbon Γ a b n P) (size : n ≤ Nat.card V)
    (all : ∀ v, P v) : ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,ch,hd,_,len,h⟩ := r
  have hit : ∀ v, v ∈ l := fun v => h v (all v)
  have card : Nat.card V = l.toFinset.card := by
    let _ := Fintype.ofFinite V
    have e : l.toFinset = Finset.univ := by ext v; simp [hit]
    rw [e,Finset.card_univ,Nat.card_eq_fintype_card]
  refine path_of_order _ (List.ne_nil_of_mem (hit a)) ch ?_ hit
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset V))).mp
  exact le_antisymm (List.toFinset_card_le l) (show l.length ≤ l.toFinset.card by rw [len,← card];exact size)

theorem odd_sequence {p q : ℕ} (a b c d : ℕ → V) (P Q : ℕ → V → Prop)
    (first : ∀ i, Ribbon Γ (a i) (b i) p (P i))
    (second : ∀ i, Ribbon Γ (c i) (d i) q (Q i))
    (one : ∀ i, Γ.Adj (b i) (c i)) (two : ∀ i, Γ.Adj (d i) (a (i+1))) (k : ℕ) :
    Ribbon Γ (a 0) (b k) ((k+1)*p+k*q)
      (fun v => (∃ i ≤ k, P i v) ∨ ∃ i < k, Q i v) := by
  induction k with
  | zero => simpa using first 0
  | succ k ih =>
    rw [show (k+1+1)*p+(k+1)*q = (k+1)*p+k*q+q+p by ring]
    apply ((ih.link (second k) (one k)).link (first (k+1)) (two k)).mono
    rintro v (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · by_cases eq : i = k+1
      · exact .inr (eq ▸ h)
      · exact .inl (.inl (.inl ⟨i,by omega,h⟩))
    · by_cases eq : i = k
      · exact .inl (.inr (eq ▸ h))
      · exact .inl (.inl (.inr ⟨i,by omega,h⟩))

/-- Open a cycle of 2n strips by cutting the entries of P₀ and Qₖ
and joining the two exposed exits. -/
theorem chord {p q : ℕ} (a b c d : ℕ → V) (P Q : ℕ → V → Prop)
    (first : ∀ i, Ribbon Γ (a i) (b i) p (P i))
    (second : ∀ i, Ribbon Γ (c i) (d i) q (Q i))
    (one : ∀ i, Γ.Adj (b i) (c i)) (two : ∀ i, Γ.Adj (d i) (a (i+1)))
    (k r : ℕ) (cut : Γ.Adj (b k) (d (k+r))) :
    Ribbon Γ (a 0) (c k) ((k+r+1)*(p+q))
      (fun v => ∃ i ≤ k+r, P i v ∨ Q i v) := by
  have f := odd_sequence a b c d P Q first second one two k
  have g := odd_sequence (fun i => c (k+i)) (fun i => d (k+i))
    (fun i => a (k+i+1)) (fun i => b (k+i+1))
    (fun i => Q (k+i)) (fun i => P (k+i+1))
    (fun _ => second _) (fun _ => first _) (fun _ => two _) (fun _ => one _) r
  rw [show (k+r+1)*(p+q) = ((k+1)*p+k*q)+((r+1)*q+r*p) by ring]
  apply (f.link g.rev cut).mono
  rintro v ⟨i,hi,h|h⟩
  · by_cases lo : i ≤ k
    · exact .inl (.inl ⟨i,lo,h⟩)
    · exact .inr (.inr ⟨i-k-1,by omega,by rwa [show k+(i-k-1)+1=i by omega]⟩)
  · by_cases lo : i < k
    · exact .inl (.inr ⟨i,lo,h⟩)
    · exact .inr (.inl ⟨i-k,by omega,by rwa [show k+(i-k)=i by omega]⟩)

end Ribbon
end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Two

variable {V Y G : Type} [Group G] {Γ : SimpleGraph V} {q : V → Y}
    {C : Subgroup G} {h c : G} {m : ℕ} {f : Bool → ℕ → G → V}

def stretch (f : Bool → ℕ → G → V) (h c : G) (i : ℕ) : ℕ → G → V → Prop
  | 0, z, v => v=f false i z ∨ v=f true i z
  | k+1, z, v =>
    let w := shift h i (zig h c (k+1))*z
    v=f false i z ∨ stretch f h c (i+1) k w v ∨ v=f true i w

theorem Ladder.run (lad : Ladder Γ q f C h c m) (i k : ℕ) (z : G) :
    Ribbon Γ (f false i z) (f true i (shift h i (zig h c k)*z)) (2*(k+1))
      (stretch f h c i k z) := by
  induction k generalizing i z with
  | zero =>
    simpa [zig,shift,stretch] using
      (Ribbon.single Γ (f false i z)).link (Ribbon.single _ _) (lad.base i z)
  | succ k ih =>
    let w := shift h i (zig h c (k+1))*z
    have r := (ih (i+1) w).rev
    have e : shift h (i+1) (zig h c k) * w = shift h i c * z := by
      unfold w
      rw [shift_next]
      group
    rw [e] at r
    rw [show 2*(k+1+1)=1+(2*(k+1)+1) by omega]
    exact (Ribbon.single Γ (f false i z)).link
      (r.link (Ribbon.single _ _) (lad.down _ w)) (lad.up _ _)

theorem stretch_cover [C.Normal] (f : Bool → ℕ → G → V) (h : G)
    (mem : c ∈ C) (i k j : ℕ) (lo : i ≤ j) (hi : j ≤ i+k)
    (d : Bool) (z : G) (hz : z ∈ C) :
    ∃ t ∈ C, stretch f h c i k t (f d j z) := by
  induction k generalizing i with
  | zero =>
    have : j=i := by omega
    subst j
    exact ⟨z,hz,by cases d <;> simp [stretch]⟩
  | succ k ih =>
    let a := shift h i (zig h c (k+1))
    have ha : a ∈ C := shift_mem (zig_mem mem _ _) _ _
    by_cases e : j=i
    · subst j
      cases d
      · exact ⟨z,hz,.inl rfl⟩
      · exact ⟨a⁻¹*z,C.mul_mem (C.inv_mem ha) hz,.inr (.inr (by
          change f true i z = f true i (a*(a⁻¹*z));rw [mul_inv_cancel_left]))⟩
    obtain ⟨t,ht,eq⟩ := ih (i+1) (by omega) (by omega)
    exact ⟨a⁻¹*t,C.mul_mem (C.inv_mem ha) ht,.inr (.inl (by
      change stretch f h c (i+1) k (a*(a⁻¹*t)) _
      rwa [mul_inv_cancel_left]))⟩

end Gillibert.Two
end

section
/-!
Two lanes joined by a pair of middle layers. The ordinary cycles of
the ladder can each be opened along one internal middle rung. Either
orientation gives a path starting in one lane and finishing in the other.
-/

open scoped Classical
namespace Gillibert.Two

variable {V G H : Type} [Group G] [Group H] {Γ : SimpleGraph V}
    {A B : G → V} {I O : Bool → G → V} {g : Bool → G}
    {n : Bool → ℕ} {P : Bool → G → V → Prop} {q : G →* H}

structure Lanes (Γ : SimpleGraph V) (A B : G → V) (I O : Bool → G → V)
    (g : Bool → G) (n : Bool → ℕ) (P : Bool → G → V → Prop) : Prop where
  strip (d : Bool) (z : G) : Ribbon Γ (I d z) (O d (g d*z)) (n d) (P d z)
  enter (d : Bool) (z : G) : Γ.Adj (B z) (I d z)
  exit (d : Bool) (z : G) : Γ.Adj (O d z) (A z)
  rung (z : G) : Γ.Adj (A z) (B z)

def panels (A B : G → V) (P : Bool → G → V → Prop) (z : G) (v : V) : Prop :=
  v = A z ∨ v = B z ∨ ∃ d, P d z v

theorem fiber_numbers [Finite G] {f : G} (ker : q.ker = Subgroup.zpowers f)
    {z t : G} (e : q t = q z) : ∃ i < orderOf f, f^i*z = t := by
  have m : t*z⁻¹ ∈ Subgroup.zpowers f := by
    rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp m)
  exact ⟨i,Finset.mem_range.mp hi,by rw [show f^i=t*z⁻¹ from eq,inv_mul_cancel_right]⟩

theorem Lanes.cut [Finite G] (lan : Lanes Γ A B I O g n P)
    (d : Bool) (z : G) {f : G} (e : f = (g (!d))⁻¹*g d)
    (ker : q.ker = Subgroup.zpowers f) (zero : q (g d) = 1) :
    Ribbon Γ (I d z) (O (!d) z) (orderOf f*(n d+1+(n (!d)+1)))
      (fun v => ∃ t, q t = q z ∧ panels A B P t v) := by
  let T (i : ℕ) := f^i*z
  let U (i : ℕ) := g d*T i
  have sf : q f = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact Subgroup.mem_zpowers _)
  have succ (i : ℕ) : g (!d)*T (i+1) = U i := by
    unfold U T
    rw [pow_succ',mul_assoc,← mul_assoc (g (!d)),e,mul_inv_cancel_left]
  let left (i : ℕ) (v : V) := P d (T i) v ∨ v = A (U i)
  let right (i : ℕ) (v : V) := P (!d) (T (i+1)) v ∨ v = B (T (i+1))
  have p (i : ℕ) : Ribbon Γ (I d (T i)) (A (U i)) (n d+1) (left i) :=
    (lan.strip d _).link (Ribbon.single _ _) (lan.exit _ _)
  have r (i : ℕ) : Ribbon Γ (O (!d) (U i)) (B (T (i+1))) (n (!d)+1) (right i) := by
    rw [← succ i]
    exact (lan.strip (!d) _).rev.link (Ribbon.single _ _) (lan.enter _ _).symm
  obtain ⟨k,lt,ke⟩ := fiber_numbers ker (t := (g d)⁻¹*z) (z := z)
    (by rw [map_mul,map_inv,zero,inv_one,one_mul])
  have ku : U k = z := by unfold U T; rw [ke,mul_inv_cancel_left]
  let m := orderOf f - k - 1
  have size : k+m+1 = orderOf f := by unfold m;omega
  have top : T (k+m+1) = z := by unfold T;rw [size,pow_orderOf_eq_one,one_mul]
  have result := Ribbon.chord (fun i => I d (T i)) (fun i => A (U i))
    (fun i => O (!d) (U i)) (fun i => B (T (i+1))) left right p r
    (fun _ => (lan.exit _ _).symm) (fun _ => lan.enter _ _) k m
    (by rw [ku,top]; exact lan.rung z)
  rw [ku,show T 0 = z by simp [T],size] at result
  have left_all (t : G) (he : q t = q z) : ∃ i ≤ k+m, T i = t := by
    obtain ⟨i,hi,eq⟩ := fiber_numbers ker he
    exact ⟨i,by omega,eq⟩
  have right_all (t : G) (he : q t = q z) : ∃ i ≤ k+m, T (i+1) = t := by
    obtain ⟨i,hi,eq⟩ := left_all (f⁻¹*t) (by rw [map_mul,map_inv,sf,inv_one,one_mul,he])
    exact ⟨i,hi,by rw [show T (i+1)=f*T i by unfold T;rw [pow_succ',mul_assoc],
      eq,mul_inv_cancel_left]⟩
  apply result.mono
  rintro v ⟨t,he,eq|eq|⟨b,hb⟩⟩
  · obtain ⟨i,hi,eq'⟩ := left_all ((g d)⁻¹*t)
      (by rw [map_mul,map_inv,zero,inv_one,one_mul,he])
    exact ⟨i,hi,.inl (.inr (by unfold U;rw [eq',mul_inv_cancel_left,eq]))⟩
  · obtain ⟨i,hi,rfl⟩ := right_all t he
    exact ⟨i,hi,.inr (.inr eq)⟩
  · by_cases eq : b = d
    · obtain ⟨i,hi,rfl⟩ := left_all t he
      exact ⟨i,hi,.inl (.inl (eq ▸ hb))⟩
    · have eq' : b = !d := by cases b <;> cases d <;> simp_all
      obtain ⟨i,hi,rfl⟩ := right_all t he
      exact ⟨i,hi,.inr (.inl (eq' ▸ hb))⟩


end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Two

variable {V G H : Type} [Group G] [Group H] {Γ : SimpleGraph V}
    {A B : G → V} {I O : Bool → G → V} {g : Bool → G}
    {n : Bool → ℕ} {P : Bool → G → V → Prop} {q : G →* H}
    {c f : G}

theorem Lanes.run [Finite G] (lan : Lanes Γ A B I O g n P)
    (e : f = (g true)⁻¹*g false)
    (ker : q.ker = Subgroup.zpowers f) (zero : ∀ d, q (g d) = 1)
    (step : ∀ d z, ∃ t, q t = q c*q z ∧ Γ.Adj (O d z) (I d t))
    (d : Bool) (z : G) (k : ℕ) :
    ∃ b, Ribbon Γ (I d z) b ((k+1)*(orderOf f*(n false+n true+2)))
      (fun v => ∃ t, (∃ i ≤ k, q t=(q c)^i*q z) ∧ panels A B P t v) := by
  have cut (d : Bool) (z : G) : Ribbon Γ (I d z) (O (!d) z) (orderOf f*(n false+n true+2))
        (fun v => ∃ t, q t = q z ∧ panels A B P t v) := by
      cases d
      · simpa only [show n false+1+(n true+1)=n false+n true+2 by omega,Bool.not_false]
          using lan.cut false z e ker (zero false)
      · have rev : f⁻¹ = (g false)⁻¹*g true := by rw [e,mul_inv_rev,inv_inv]
        simpa only [orderOf_inv,show n true+1+(n false+1)=n false+n true+2 by omega,Bool.not_true]
          using lan.cut true z rev (ker.trans Subgroup.zpowers_inv.symm) (zero true)
  induction k generalizing d z with
  | zero => exact ⟨_,by simpa using cut d z⟩
  | succ k ih =>
      obtain ⟨t,tq,edge⟩ := step (!d) z
      obtain ⟨b,hb⟩ := ih (!d) t
      refine ⟨b,?_⟩
      rw [Nat.succ_mul,add_comm ((k+1)*_)]
      apply ((cut d z).link hb edge).mono
      rintro v ⟨u,⟨i,hi,eq⟩,hu⟩
      cases i with
      | zero => exact .inl ⟨u,by simpa using eq,hu⟩
      | succ i =>
        exact .inr ⟨u,⟨i,by omega,by rw [tq,← mul_assoc,← pow_succ];exact eq⟩,hu⟩

theorem order_factor [Finite G] (ker : q.ker = Subgroup.zpowers f)
    (sub : f ∈ Subgroup.zpowers c) : orderOf (q c)*orderOf f = orderOf c := by
  let C := Subgroup.zpowers c
  let F := Subgroup.zpowers f
  let w := q.comp C.subtype
  have eq : w.ker = F.subgroupOf C := by
    ext x
    change q (x:G) = 1 ↔ (x:G) ∈ F
    rw [← MonoidHom.mem_ker,ker]
  have ck : Nat.card w.ker = orderOf f := by
    rw [eq,Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show F ≤ C from Subgroup.zpowers_le.mpr sub)).toEquiv]
    exact Nat.card_zpowers _
  have rg : w.range = C.map q := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have h := w.ker.card_mul_index
  rw [ck,Subgroup.index_eq_card,Nat.card_congr (QuotientGroup.quotientKerEquivRange w).toEquiv,
    rg] at h
  unfold C at h
  rwa [MonoidHom.map_zpowers,Nat.card_zpowers,Nat.card_zpowers,mul_comm] at h

theorem Lanes.path [Finite G] [Finite H] [Finite V] [DecidableEq V]
    (lan : Lanes Γ A B I O g n P)
    (e : f = (g true)⁻¹*g false)
    (ker : q.ker = Subgroup.zpowers f) (zero : ∀ d, q (g d) = 1)
    (step : ∀ d z, ∃ t, q t = q c*q z ∧ Γ.Adj (O d z) (I d t))
    (sub : f ∈ Subgroup.zpowers c)
    (size : orderOf c*(n false+n true+2) ≤ Nat.card V)
    (span : ∀ v, ∃ t ∈ Subgroup.zpowers c, panels A B P t v) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let k := orderOf (q c) - 1
  obtain ⟨b,hb⟩ := lan.run e ker zero step false 1 k
  apply hb.enough
  · rw [show k+1=orderOf (q c) from Nat.sub_add_cancel (orderOf_pos _),← mul_assoc,
      order_factor ker sub]
    exact size
  intro v
  obtain ⟨t,ht,m⟩ := span v
  have mem : q t ∈ Subgroup.zpowers (q c) := by
    rw [← MonoidHom.map_zpowers]
    exact ⟨_,ht,rfl⟩
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
  exact ⟨t,⟨i,by have := Finset.mem_range.mp hi; unfold k;omega,
    by rw [map_one,mul_one];exact eq.symm⟩,m⟩


end Gillibert.Two
end

section
/-!
Expose the row of index two in the zigzag ladder. The lower lane uses
rows zero and one and the upper lane is the remaining zigzag.
-/

open scoped Classical
namespace Gillibert.Two

variable {V Y G : Type} [Group G] {Γ : SimpleGraph V} {q : V → Y}
    {C : Subgroup G} {h c : G} {m : ℕ} {f : Bool → ℕ → G → V}

def laneIn (f : Bool → ℕ → G → V) (h c : G) : Bool → G → V
  | false, z => f false 1 ((shift h 1 c)⁻¹*z)
  | true, z => f false 3 z

def laneOut (f : Bool → ℕ → G → V) (h c : G) : Bool → G → V
  | false, z => f true 1 z
  | true, z => f true 3 (shift h 2 c*z)

def laneStep (h c : G) (k : ℕ) : Bool → G
  | false => c*(shift h 1 c)⁻¹
  | true => (shift h 2 c)⁻¹*shift h 3 (zig h c k)

def laneSize (k : ℕ) : Bool → ℕ
  | false => 4
  | true => 2*(k+1)

def laneArea (f : Bool → ℕ → G → V) (h c : G) (k : ℕ) : Bool → G → V → Prop
  | false, z, v =>
    let u := (shift h 1 c)⁻¹*z
    v=f false 1 u ∨ v=f true 0 u ∨ v=f false 0 u ∨ v=f true 1 (c*u)
  | true, z, v => stretch f h c 3 k z v

theorem Ladder.lanes (lad : Ladder Γ q f C h c m) (k : ℕ) :
    Lanes Γ (f false 2) (f true 2) (laneIn f h c) (laneOut f h c)
      (laneStep h c k) (laneSize k) (laneArea f h c k) := by
  constructor
  · intro d z
    cases d
    · let u := (shift h 1 c)⁻¹*z
      have up : Γ.Adj (f false 0 u) (f true 1 (c*u)) := by
        simpa [shift] using lad.up 0 u
      rw [laneOut,laneStep,mul_assoc]
      exact (Ribbon.single _ _).link
        ((Ribbon.single _ _).link
          ((Ribbon.single _ _).link (Ribbon.single _ _) up)
          (lad.base 0 u).symm)
        (lad.down 0 u)
    · rw [laneOut,laneStep,mul_assoc,mul_inv_cancel_left]
      exact lad.run 3 k z
  · intro d z
    cases d
    · simpa only [laneIn,mul_inv_cancel_left] using
        (lad.up 1 ((shift h 1 c)⁻¹*z)).symm
    · exact (lad.down 2 z).symm
  · intro d z
    cases d
    · exact (lad.down 1 z).symm
    · exact (lad.up 2 z).symm
  · exact lad.base 2

def AllRows (f : Bool → ℕ → G → V) (C : Subgroup G) (n : ℕ) : Prop :=
  ∀ v, ∃ d i, i ≤ n ∧ ∃ z ∈ C, v = f d i z

theorem lane_cover [C.Normal] (f : Bool → ℕ → G → V) (h : G)
    (mem : c ∈ C) (k : ℕ) (rows : AllRows f C (k+3)) (v : V) :
    ∃ t ∈ C, panels (f false 2) (f true 2) (laneArea f h c k) t v := by
  obtain ⟨d,i,hi,z,hz,rfl⟩ := rows v
  have hc : shift h 1 c ∈ C := shift_mem mem _ _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|lo
  · refine ⟨shift h 1 c*z,C.mul_mem hc hz,.inr (.inr ⟨false,?_⟩)⟩
    cases d <;> simp [laneArea]
  · cases d
    · exact ⟨shift h 1 c*z,C.mul_mem hc hz,.inr (.inr ⟨false,by simp [laneArea]⟩)⟩
    · exact ⟨shift h 1 c*(c⁻¹*z),C.mul_mem hc (C.mul_mem (C.inv_mem mem) hz),
        .inr (.inr ⟨false,by simp [laneArea]⟩)⟩
  · cases d
    · exact ⟨z,hz,.inl rfl⟩
    · exact ⟨z,hz,.inr (.inl rfl)⟩
  · obtain ⟨u,hu,t⟩ := stretch_cover f h mem 3 k i lo (by omega) d z hz
    exact ⟨u,hu,.inr (.inr ⟨true,t⟩)⟩

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b : G} {q : G →* H} {n : ℕ}



theorem Frame.row_cover [Finite H] (r : Frame s t a b)
    (hc : (gGraph G S).Connected) (sur : Function.Surjective q) (ker : q.ker = C)
    (comm : q a*q b=q b*q a)
    (sizes : ∀ u : S, n+1=Nat.card (Cycles (q u))) :
    AllRows (post s t (a*b)) C n := by
  intro v
  obtain ⟨d,i,_,hi,e⟩ := r.post_cover hc sur ker comm sizes (bundle C v)
  obtain ⟨z,hz⟩ := (bundle_eq _ _ _).mp e.symm
  refine ⟨d,i,by omega,(z:G)⁻¹,C.inv_mem z.2,?_⟩
  let u : S := if d then t else s
  change point u ((a*b)^i*1*(z:G)⁻¹) = v at hz
  rw [mul_one] at hz
  exact hz.symm

theorem Frame.row_count [Finite G] [Finite H] (r : Frame s t a b)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (sizes : ∀ u : S, n=Nat.card (Cycles (q u))) :
    Nat.card (Vertex G S) = Nat.card C*(2*n) := by
  let f : Bool → S := fun d => if d then t else s
  have bij : Function.Bijective f := by
    constructor
    · intro d e h
      cases d <;> cases e <;> simp [f,r.ne,r.ne.symm] at h ⊢
    · intro u
      rcases r.all u with h|h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
  have card : Nat.card C * Nat.card H = Nat.card G := by
    have e := q.ker.card_mul_index
    rwa [Subgroup.index_eq_card,Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective q sur).toEquiv,ker] at e
  have counts (u : S) : Nat.card (Cycles (u:G)) = Nat.card C*n := by
    apply Nat.eq_of_mul_eq_mul_right (orderOf_pos (u:G))
    rw [General.classes_mul_order,mul_assoc,← order_of_free ker _ (free u),sizes u,
      General.classes_mul_order,card]
  let _ := Fintype.ofFinite S
  change Nat.card (Σ u : S, Cycles (u:G)) = _
  rw [Nat.card_sigma]
  simp_rw [counts]
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.ofBijective f bij),nsmul_eq_mul]
  simp
  ring

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b : G} {q : G →* H} {n : ℕ}

theorem Frame.small_rows [Finite G] [Finite H] [C.Normal]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (comm : q a*q b = q b*q a)
    (sizes : ∀ u : S, n+1=Nat.card (Cycles (q u))) (period : (a*b)^(n+1) ∈ C)
    (gen : C = Subgroup.zpowers (twist a b))
    (cube : (a*b)^3 ∈ C) : HasPath S := by
  let x := a*b
  let y := a⁻¹*b⁻¹
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have inv : y*x=(twist a b)⁻¹ := by simp [x,y,twist,mul_inv_rev]
  have ge : C = Subgroup.zpowers (y*x) := by rw [inv,Subgroup.zpowers_inv,gen]
  have hx : x ∈ K := Subgroup.zpowers_le.mp le_sup_left
  have hy : y ∈ K := Subgroup.zpowers_le.mp le_sup_right
  have sub : C ≤ K := by rw [ge];exact Subgroup.zpowers_le.mpr (K.mul_mem hy hx)
  have rev : (b*a)^(n+1) ∈ C := by
    rw [← ker,MonoidHom.mem_ker,map_pow,map_mul] at period ⊢
    rw [comm] at period
    exact period
  have flip : K = Subgroup.zpowers (b*a) ⊔ Subgroup.zpowers (b⁻¹*a⁻¹) := by
    unfold K x y
    rw [← mul_inv_rev,← mul_inv_rev,Subgroup.zpowers_inv,Subgroup.zpowers_inv,sup_comm]
  have d : DoubleCycle (gGraph G S) K (point s) (point t) x y := by
    refine ⟨?_,?_,fun _ _ h => r.ne (congrArg Sigma.fst h),
      fun _ _ => adj_pt _ _ _ r.ne,?_,?_,hx⟩
    · intro u hu v hv e
      exact (mul_inv_eq_one.mp (r.unique_rungs hc sur ker (free s) comm (sizes s) period
        (K.mul_mem hv (K.inv_mem hu)) ((pt_eq _ _ _).mp e))).symm
    · intro u hu v hv e
      exact (mul_inv_eq_one.mp (r.flip.unique_rungs hc sur ker (free t) comm.symm (sizes t) rev
        (flip ▸ K.mul_mem hv (K.inv_mem hu)) ((pt_eq _ _ _).mp e))).symm
    · intro z _
      rw [Core.adj_product,r.left,r.right,mul_inv_cancel_right]
      exact ⟨r.ne.symm,a,Subgroup.mem_zpowers _,b,Subgroup.mem_zpowers _,rfl⟩
    · intro z _
      rw [Core.adj_product,r.left,r.right,mul_inv_cancel_right]
      exact ⟨r.ne.symm,a⁻¹,(Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _),
        b⁻¹,(Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _),rfl⟩
  apply d.small_band _ ge cube
  intro v
  obtain ⟨i,j,_,z,hz,e⟩ := r.row_cover hc sur ker comm sizes v
  refine ⟨_,K.mul_mem (K.pow_mem hx j) (sub hz),?_⟩
  cases i
  · exact .inl e
  · exact .inr e


end Gillibert.Two
end

section
/-!
For an odd number of rows at least five, each cycle of the lifted
zigzag ladder has an internal middle rung. Once opened with this rung
the cycles chain up in order through the other two adjacent rungs.
-/

open scoped Classical
namespace Gillibert.Two

variable {V Y G H : Type} [Group G] [Group H] {Γ : SimpleGraph V} {q : V → Y}
    {C : Subgroup G} {h c : G} {m : ℕ} {f : Bool → ℕ → G → V}
    {p : G →* H}

theorem lane_voltage [C.Normal] [IsMulCommutative C] (hc : c ∈ C) (h : G) (k : ℕ) :
    zig h c (k+3) = (laneStep h c k true)⁻¹*laneStep h c k false := by
  have e := shift_next h c 0 (k+2)
  rw [shift_next h c 1 (k+1),shift_next h c 2 k] at e
  have e0 (x : G) : shift h 0 x = x := by simp [shift]
  rw [e0,e0,mul_inv_rev,inv_inv] at e
  rw [e,laneStep,laneStep,mul_inv_rev,inv_inv]
  have z : (shift h 3 (zig h c k))⁻¹*shift h 2 c ∈ C :=
    C.mul_mem (C.inv_mem (shift_mem (zig_mem hc _ _) _ _)) (shift_mem hc _ _)
  have t := C.inv_mem (shift_mem hc h 1)
  rw [mul_assoc, setLike_mul_comm t (C.mul_mem z hc),mul_assoc]

theorem lane_fixed [C.Normal] [IsMulCommutative C] (hc : c ∈ C)
    (period : turn (h^(m+1)) c = c) (even : m%2=0)
    (sur : Function.Surjective p) (ker : p.ker = Subgroup.zpowers (zig h c m)) (i : ℕ) :
    p (shift h i c) = p c := by
  have norm : (C.map p).Normal := Subgroup.Normal.map inferInstance p sur
  have comm : IsMulCommutative (C.map p) := by
    refine ⟨⟨fun x y => Subtype.ext ?_⟩⟩
    obtain ⟨u,hu,eu⟩ := Subgroup.mem_map.mp x.2
    obtain ⟨v,hv,ev⟩ := Subgroup.mem_map.mp y.2
    change (x:H)*(y:H)=(y:H)*(x:H)
    rw [← eu,← ev,← map_mul,← map_mul,setLike_mul_comm hu hv]
  have pw : turn ((p h)^(m+1)) (p c) = p c := by
    simpa only [turn_def,map_mul,map_inv,map_pow] using congrArg p period
  have bad : zig (p h) (p c) m = 1 := by
    rw [← map_zig,← MonoidHom.mem_ker,ker]
    exact Subgroup.mem_zpowers _
  have t := zig_vanish (show p c ∈ C.map p from ⟨_,hc,rfl⟩) pw bad
  rw [if_pos even] at t
  change p ((h^i)⁻¹*c*h^i) = p c
  rw [map_mul,map_mul,map_inv,map_pow]
  exact turn_def ((p h)^i) (p c) ▸ (turn_fixed.mpr ((turn_fixed.mp t).pow_left i))

theorem Ladder.odd [Finite G] [Finite V] [DecidableEq V] [C.Normal]
    (lad : Ladder Γ q f C h c m) (gen : C = Subgroup.zpowers c)
    (k : ℕ) (rows : AllRows f C (k+3))
    (size : orderOf c*(2*(k+4)) ≤ Nat.card V)
    (even : (k+3)%2=0) (period : turn (h^(k+4)) c = c) :
    ∃ (u v : V) (w : Γ.Walk u v), w.IsHamiltonian := by
  have : IsMulCommutative C := by rw [gen];infer_instance
  have hc : c ∈ C := by rw [gen];exact Subgroup.mem_zpowers _
  let w := zig h c (k+3)
  have hw : w ∈ Subgroup.zpowers c := by rw [← gen];exact zig_mem hc _ _
  let D := Subgroup.zpowers w
  have : D.Normal := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hw)
    unfold D
    rw [← show c^i=w from e]
    exact power_normal gen i
  let p := QuotientGroup.mk' D
  have ker : p.ker = Subgroup.zpowers w := QuotientGroup.ker_mk' D
  have fix := lane_fixed hc period even (show Function.Surjective p from
    QuotientGroup.mk'_surjective D) ker
  have eq := lane_voltage hc h k
  have zero : ∀ d, p (laneStep h c k d) = 1 := by
    have lo : p (laneStep h c k false) = 1 := by
      rw [laneStep,map_mul,map_inv,fix,mul_inv_cancel]
    have hi : p w = 1 := MonoidHom.mem_ker.mp (by rw [ker];exact Subgroup.mem_zpowers _)
    unfold w at hi
    rw [eq,map_mul,map_inv,inv_mul_eq_one,lo] at hi
    rintro (_|_) <;> assumption
  apply (lad.lanes k).path eq ker zero (c := c) _ hw
  · rw [laneSize,laneSize,show 4+2*(k+1)+2=2*(k+4) by omega]
    exact size
  · rw [← gen]
    exact lane_cover f h hc k rows
  · rintro (_|_) z
    · exact ⟨shift h 1 c*z,by rw [map_mul,fix],by
        rw [laneOut,laneIn,inv_mul_cancel_left]
        exact (lad.base 1 z).symm⟩
    · exact ⟨shift h 2 c*z,by rw [map_mul,fix],(lad.base 3 _).symm⟩


end Gillibert.Two
end

section
/-!
Two consecutive rows lift to a single cycle because their voltage
generates the whole cyclic group. Open at the diagonal.
-/

open scoped Classical
namespace Gillibert.Two

variable {V Y G : Type} [Group G] {Γ : SimpleGraph V} {q : V → Y}
    {C : Subgroup G} {h c : G} {m : ℕ} {f : Bool → ℕ → G → V}

theorem Ribbon.repeat_strip {d : ℕ} (a b : G → V) (x : G) (P : G → V → Prop)
    (strip : ∀ z, Ribbon Γ (a z) (b z) d (P z))
    (edge : ∀ z, Γ.Adj (b z) (a (x*z))) (z : G) (k : ℕ) :
    Ribbon Γ (a z) (b (x^k*z)) ((k+1)*d)
      (fun v => ∃ i ≤ k, P (x^i*z) v) := by
  induction k with
  | zero => simpa using strip z
  | succ k ih =>
    rw [Nat.succ_mul]
    apply (ih.link (strip (x^(k+1)*z)) (by rw [pow_succ',mul_assoc];exact edge _)).mono
    rintro v ⟨i,hi,t⟩
    by_cases e : i = k+1
    · exact .inr (e ▸ t)
    · exact .inl ⟨i,by omega,t⟩

theorem Ribbon.round [Finite G] {d : ℕ} (a b : G → V) (x : G) (P : G → V → Prop)
    (strip : ∀ z, Ribbon Γ (a z) (b z) d (P z))
    (edge : ∀ z, Γ.Adj (b z) (a (x*z))) (gen : C = Subgroup.zpowers x)
    {z : G} (hz : z ∈ C) :
    ∃ t ∈ C, Ribbon Γ (a z) (b t) (Nat.card C*d)
      (fun v => ∃ u ∈ C, P u v) := by
  let k := orderOf x - 1
  have r := Ribbon.repeat_strip a b x P strip edge z k
  have hx : x ∈ C := by rw [gen]; exact Subgroup.mem_zpowers _
  have size : k+1=Nat.card C := by
    rw [gen,Nat.card_zpowers]
    exact Nat.sub_add_cancel (orderOf_pos x)
  rw [size] at r
  refine ⟨_,C.mul_mem (C.pow_mem hx k) hz,r.mono ?_⟩
  rintro v ⟨u,hu,t⟩
  have e : u*z⁻¹ ∈ Subgroup.zpowers x := gen ▸ C.mul_mem hu (C.inv_mem hz)
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp e)
  exact ⟨i,by have := Finset.mem_range.mp hi;unfold k;omega,
    by rw [show x^i=u*z⁻¹ from eq,inv_mul_cancel_right];exact t⟩

def slab (f : Bool → ℕ → G → V) (C : Subgroup G) (i j : ℕ) (v : V) : Prop :=
  ∃ d k, i ≤ k ∧ k ≤ j ∧ ∃ z ∈ C, v = f d k z

theorem Ladder.rectangle [Finite G] [C.Normal] (lad : Ladder Γ q f C h c m)
    (gen : C = Subgroup.zpowers c) (i : ℕ) {z : G} (hz : z ∈ C) :
    ∃ t ∈ C, Ribbon Γ (f false i z) (f true (i+1) t) (Nat.card C*4)
      (slab f C i (i+1)) := by
  let x := (shift h i c)⁻¹
  have e : C = Subgroup.zpowers x := by
    unfold x
    rw [Subgroup.zpowers_inv]
    rw [show shift h i c = (MulAut.conj (h^i)⁻¹).toMonoidHom c by
      change _ = (h^i)⁻¹*c*((h^i)⁻¹)⁻¹;rw [inv_inv];rfl]
    rw [← MonoidHom.map_zpowers,← gen]
    exact (Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (Subgroup.le_normalizer_of_normal (Subgroup.mem_top _))).symm
  let P (u : G) (v : V) := v=f false i u ∨ v=f true i u ∨
    v=f false (i+1) u ∨ v=f true (i+1) u
  have strip (u : G) : Ribbon Γ (f false i u) (f true (i+1) u) 4 (P u) :=
    (Ribbon.single _ _).link
      ((Ribbon.single _ _).link
        ((Ribbon.single _ _).link (Ribbon.single _ _) (lad.base (i+1) u))
        (lad.down _ _).symm)
      (lad.base _ _)
  have edge (u : G) : Γ.Adj (f true (i+1) u) (f false i (x*u)) := by
    simpa [x] using (lad.up i (x*u)).symm
  obtain ⟨t,ht,r⟩ := Ribbon.round _ _ x P strip edge e hz
  refine ⟨t,ht,r.mono ?_⟩
  rintro v ⟨d,k,ki,kj,u,hu,rfl⟩
  exact ⟨u,hu,by rcases (show k=i ∨ k=i+1 by omega) with rfl|rfl <;> cases d <;> simp [P]⟩

theorem Ladder.rectangles [Finite G] [C.Normal] (lad : Ladder Γ q f C h c m)
    (gen : C = Subgroup.zpowers c) (k : ℕ) :
    ∃ t ∈ C, Ribbon Γ (f false 0 1) (f true (2*k+1) t) (Nat.card C*(2*(2*k+2)))
      (slab f C 0 (2*k+1)) := by
  induction k with
  | zero => exact lad.rectangle gen 0 C.one_mem
  | succ k ih =>
    obtain ⟨u,hu,r⟩ := ih
    obtain ⟨t,ht,s⟩ := lad.rectangle gen (2*k+2) hu
    refine ⟨t,ht,?_⟩
    rw [show 2*(k+1)+1=2*k+2+1 by omega,
      show Nat.card C*(2*(2*(k+1)+2))=Nat.card C*(2*(2*k+2))+Nat.card C*4 by ring]
    apply (r.link s (lad.down _ _).symm).mono
    rintro v ⟨d,i,lo,hi,z,hz,e⟩
    by_cases b : i ≤ 2*k+1
    · exact .inl ⟨d,i,lo,b,z,hz,e⟩
    · exact .inr ⟨d,i,by omega,hi,z,hz,e⟩

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b : G} {q : G →* H} {n : ℕ}

theorem Frame.ladder_path [Finite G] [Finite H] [C.Normal]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (sizes : ∀ u : S, n+1=Nat.card (Cycles (q u))) (period : (a*b)^(n+1) ∈ C)
    (gen : C = Subgroup.zpowers (twist a b)) : HasPath S := by
  have : Finite (Vertex G S) := finite_vertex
  have : IsMulCommutative C := by rw [gen];infer_instance
  have mem : twist a b ∈ C := by rw [gen]; exact Subgroup.mem_zpowers _
  have comm : q a*q b = q b*q a := by
    have e : q (twist a b) = 1 := MonoidHom.mem_ker.mp (by rw [ker];exact mem)
    rwa [map_twist,twist,inv_mul_eq_one] at e
  have lad := r.ladder hc sur ker comm sizes (c := twist a b) rfl
  have rows := r.row_cover hc sur ker comm sizes
  have card := r.row_count sur ker free sizes
  by_cases odd : n%2=1
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
    obtain ⟨u,_,h⟩ := lad.rectangles gen k
    apply h.enough (by rw [card])
    intro v
    obtain ⟨d,i,hi,m⟩ := rows v
    exact ⟨d,i,Nat.zero_le _,hi,m⟩
  by_cases small : n=0 ∨ n=2
  · apply r.small_rows hc sur ker free comm sizes period gen
    rcases small with rfl|rfl
    · rw [pow_one] at period
      exact C.pow_mem period 3
    · exact period
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  apply lad.odd gen k rows _ (by omega) (turn_fixed.mpr (setLike_mul_comm period mem))
  rw [card,gen,Nat.card_zpowers]


end Gillibert.Two
end

section
/-!
Arbitrary common degree and arbitrary cyclic derived subgroup,
assuming its action on vertices is free.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

theorem path_of_cyclic_free {G : Type} [Group G] [Finite G] {S : Set G}
    (hc : (gGraph G S).Connected)
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u=s ∨ u=t)
    (ord : orderOf (s:G) = orderOf (t:G)) (cyclic : IsCyclic (commutator G))
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ commutator G = ⊥) :
    HasPath S := by
  let C := commutator G
  let q := QuotientGroup.mk' C
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective C
  have ker : q.ker = C := QuotientGroup.ker_mk' _
  have comm : q s*q t=q t*q s := by
    have e : q (twist (s:G) (t:G)) = 1 :=
      MonoidHom.mem_ker.mp (by rw [ker]; exact twist_derived _ _)
    rwa [map_twist,twist,inv_mul_eq_one] at e
  have r : Frame s t (s:G) (t:G) := ⟨ne,all,rfl,rfl⟩
  obtain ⟨n,size⟩ : ∃ n, n+1=Nat.card (Cycles (q s)) := ⟨_,Nat.sub_add_cancel Nat.card_pos⟩
  obtain ⟨b,rb,period⟩ := r.rescale hc sur ker comm free ord size
  refine rb.ladder_path hc sur ker free ?_ period (rb.derived hc)
  intro u
  rcases all u with e|e
  · rw [e];exact size
  · rw [e];exact size.trans (projected_size ker free ord)


end Gillibert.Two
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
The stabilizer of the neighborhood of a vertex lies in the product
of the two cyclic subgroups. Its intersection with the opposite subgroup
parametrizes the vertices having this same neighborhood.
-/

open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {X : Subgroup G} {x y : G}

theorem shift_twin (s : S) (e : (gGraph G S).neighborSet (point s x) =
    (gGraph G S).neighborSet (point s y)) (u : G) :
    (gGraph G S).neighborSet (point s (x*u)) = (gGraph G S).neighborSet (point s (y*u)) := by
  ext v
  obtain ⟨r,z,rfl⟩ := vertex_as_point v
  have h := Set.ext_iff.mp e (point r (z*u⁻¹))
  simp only [SimpleGraph.mem_neighborSet,Core.adj_product,mul_inv_rev,mul_assoc] at h ⊢
  exact h

def nStab (s : S) : Subgroup G where
  carrier := {u | (gGraph G S).neighborSet (point s u) = (gGraph G S).neighborSet (point s 1)}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    exact (shift_twin s (x := x) (y := 1) hx y).trans
      (by rw [one_mul]; exact hy)
  inv_mem' := by
    intro x hx
    simpa using (shift_twin s (x := x) (y := 1) hx x⁻¹).symm

theorem nStab_self (s : S) : Subgroup.zpowers (s:G) ≤ nStab s := by
  intro u hu
  have e : point s 1=point s u := (pt_eq _ _ _).mpr (by simpa)
  exact congrArg (gGraph G S).neighborSet e.symm

theorem nStab_sub (ne : s ≠ t) :
    (nStab s : Set G) ⊆ (Subgroup.zpowers (s:G) : Set G) * (Subgroup.zpowers (t:G) : Set G) := by
  intro u hu
  have e : (gGraph G S).neighborSet (point s u) = (gGraph G S).neighborSet (point s 1) := hu
  have adj : (gGraph G S).Adj (point s u) (point t 1) := by
    change point t 1 ∈ (gGraph G S).neighborSet (point s u)
    rw [e];exact adj_pt _ _ _ ne
  simpa using ((Core.adj_product _ _ _ _).mp adj.symm).2

theorem nStab_normal [X.Normal] (all : ∀ u : S, u=s ∨ u=t)
    (le : X ≤ Subgroup.zpowers (s:G)) : X ≤ nStab t := by
  intro u hu
  change (gGraph G S).neighborSet (point t u) = (gGraph G S).neighborSet (point t 1)
  ext v
  obtain ⟨r,z,rfl⟩ := vertex_as_point v
  rcases all r with h|h
  · subst r
    have e : point s z = point s (z*u⁻¹) := (pt_eq _ _ _).mpr
      (le ((inferInstance : X.Normal).conj_mem _ (X.inv_mem hu) _))
    have same : (gGraph G S).Adj (point t u) (point s z) ↔
        (gGraph G S).Adj (point t 1) (point s (z*u⁻¹)) := by
      simp only [Core.adj_product,inv_one,mul_one]
    rw [← e] at same
    exact same
  · subst r
    simp [Core.adj_product]

theorem Frame.twin_card (r : Frame s t (s:G) (t:G))
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥) :
    Nat.card (nStab s ⊓ Subgroup.zpowers (t:G) : Subgroup G) =
      Nat.card (TwinSet (gGraph G S) (point s 1)) := by
  let T := nStab s ⊓ Subgroup.zpowers (t:G)
  let f : T → TwinSet (gGraph G S) (point s 1) := fun b => ⟨point s b,b.2.1⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · intro b c e
    have m : (c:G)*(b:G)⁻¹ ∈ Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) :=
      ⟨(pt_eq _ _ _).mp (congrArg Subtype.val e),
        (Subgroup.zpowers _).mul_mem c.2.2 ((Subgroup.zpowers _).inv_mem b.2.2)⟩
    rw [disj,Subgroup.mem_bot,mul_inv_eq_one] at m
    exact Subtype.ext m.symm
  · rintro ⟨v,hv⟩
    have edge : (gGraph G S).Adj v (point t 1) := by
      change point t 1 ∈ (gGraph G S).neighborSet v
      rw [hv];exact adj_pt _ _ _ r.ne
    obtain ⟨d,x,rfl⟩ := vertex_as_point v
    have ds : d=s := (r.all d).resolve_right edge.1
    subst d
    obtain ⟨a,ha,b,hb,e⟩ := nStab_sub r.ne (show x ∈ nStab s from hv)
    have pt : point s b=point s x := (pt_eq _ _ _).mpr
      (by rw [← show a*b=x from e,mul_inv_cancel_right];exact ha)
    have mb : b ∈ nStab s := by
      change (gGraph G S).neighborSet (point s b) = _
      rw [pt]; exact hv
    exact ⟨⟨b,mb,hb⟩,Subtype.ext pt⟩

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
A normal subgroup lying in the product of two disjoint stabilizers
can be factored on either side. Its two projections are subgroups.
-/

open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {A B U C : Subgroup G} {a b c u : G} {p : ℕ}

theorem prime_element [Finite G] (hp : p.Prime) (div : p ∣ Nat.card U) :
    ∃ x ∈ U, orderOf x=p := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (hp := ⟨hp⟩) div
  exact ⟨x,x.2,(Subgroup.orderOf_coe x).trans hx⟩

theorem peak_of_div [Finite G] (hp : p.Prime) (le : U ≤ Subgroup.zpowers a)
    (div : p ∣ Nat.card U) : p ∣ orderOf a ∧ peak a p ∈ U := by
  obtain ⟨x,hx,ord⟩ := prime_element hp div
  have eq := peak_eq (le hx) ord
  exact ⟨ord ▸ orderOf_dvd_of_mem_zpowers (le hx),
    (Subgroup.zpowers_le.mpr hx) (by rw [← eq];exact Subgroup.mem_zpowers _)⟩

theorem prime_disjoint [Finite G] (hp : p.Prime) (card : Nat.card U = p)
    (outside : ¬ U ≤ A) : U ⊓ A = ⊥ := by
  apply bot_unique
  intro x hx
  by_contra no
  have ne : orderOf x ≠ 1 := fun e => no (Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp e))
  have ord := (Nat.dvd_prime hp).mp (show orderOf x ∣ p by
    rw [← card];exact U.orderOf_dvd_natCard hx.1)
  have gen : Subgroup.zpowers x=U :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx.1) (by
      rw [Nat.card_zpowers,ord.resolve_left ne,card])
  exact outside (by rw [← gen]; exact Subgroup.zpowers_le.mpr hx.2)

theorem reverse_product (sub : (U : Set G) ⊆ (A : Set G)*(B : Set G)) :
    (U : Set G) ⊆ (B : Set G)*(A : Set G) := by
  intro u hu
  obtain ⟨a,ha,b,hb,e⟩ := sub (U.inv_mem hu)
  exact ⟨b⁻¹,B.inv_mem hb,a⁻¹,A.inv_mem ha,by
    change b⁻¹*a⁻¹=u
    rw [← mul_inv_rev,show a*b=u⁻¹ from e,inv_inv]⟩

theorem hinge_card [U.Normal] (disj : A ⊓ B = ⊥)
    (sub : (U : Set G) ⊆ (A : Set G)*(B : Set G))
    (free : U ⊓ A = ⊥) : Nat.card (B ⊓ (A ⊔ U) : Subgroup G) = Nat.card U := by
  have prod : (↑(A ⊔ U : Subgroup G) : Set G) = (A : Set G)*(U : Set G) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ Subgroup.le_normalizer_of_normal
  have split (u : U) : ∃ a ∈ A, ∃ b ∈ B, a*b=(u:G) := sub u.2
  choose x hx y hy eq using split
  have inter (u : U) : y u ∈ A ⊔ U := by
    have e : y u = (x u)⁻¹*u := by rw [← eq,inv_mul_cancel_left]
    rw [e]
    exact (A ⊔ U : Subgroup G).mul_mem
      ((show A ≤ A ⊔ U from le_sup_left) (A.inv_mem (hx _)))
      ((show U ≤ A ⊔ U from le_sup_right) u.2)
  let f : U → (B ⊓ (A ⊔ U) : Subgroup G) := fun u => ⟨y u,hy u,inter u⟩
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro u v e
    have same : y u=y v := congrArg Subtype.val e
    have m : (u:G)*(v:G)⁻¹ ∈ U ⊓ A := by
      refine ⟨U.mul_mem u.2 (U.inv_mem v.2),?_⟩
      change (u:G)*(v:G)⁻¹ ∈ A
      rw [← eq,← eq,same,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
      exact A.mul_mem (hx _) (A.inv_mem (hx _))
    rw [free,Subgroup.mem_bot,mul_inv_eq_one] at m
    exact Subtype.ext m
  · intro t
    have ht : (t:G) ∈ (↑(A ⊔ U : Subgroup G) : Set G) := t.2.2
    rw [prod] at ht
    obtain ⟨a,ha,u,hu,e⟩ := ht
    let w : U := ⟨u,hu⟩
    have m : (t:G)*(y w)⁻¹ ∈ A ⊓ B := by
      refine ⟨?_,B.mul_mem t.2.1 (B.inv_mem (hy _))⟩
      change (t:G)*(y w)⁻¹ ∈ A
      rw [← show a*(w:G)=t from e,← eq,← mul_assoc,mul_inv_cancel_right]
      exact A.mul_mem ha (hx _)
    rw [disj,Subgroup.mem_bot,mul_inv_eq_one] at m
    exact ⟨w,Subtype.ext m.symm⟩

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {A B U C : Subgroup G} {a b c u : G} {p : ℕ}

theorem prime_peak [Finite G] (hp : p.Prime) (card : Nat.card U = p)
    (le : U ≤ Subgroup.zpowers a) : U = Subgroup.zpowers (peak a p) := by
  obtain ⟨div,mem⟩ := peak_of_div hp le (dvd_of_eq card.symm)
  symm
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr mem)
    (by rw [Nat.card_zpowers,peak_order div,card])

theorem hinge_product [U.Normal] (X Y : Subgroup G)
    (xl : X = A ⊓ (B ⊔ U)) (yl : Y = B ⊓ (A ⊔ U))
    (sub : (U : Set G) ⊆ (A : Set G)*(B : Set G)) :
    U ≤ X ⊔ Y ∧ (↑(X ⊔ Y : Subgroup G) : Set G) = (X : Set G)*(Y : Set G) := by
  have within : (U : Set G) ⊆ (X : Set G)*(Y : Set G) := by
    intro u hu
    obtain ⟨a,ha,b,hb,e⟩ := sub hu
    change a*b=u at e
    refine ⟨a,?_,b,?_,e⟩
    · change a ∈ X
      rw [xl]
      refine ⟨ha,?_⟩
      change a ∈ B ⊔ U
      rw [show a=u*b⁻¹ by rw [← e,mul_inv_cancel_right]]
      exact (B ⊔ U : Subgroup G).mul_mem
        ((show U ≤ B ⊔ U from le_sup_right) hu)
        ((show B ≤ B ⊔ U from le_sup_left) (B.inv_mem hb))
    · change b ∈ Y
      rw [yl]
      refine ⟨hb,?_⟩
      change b ∈ A ⊔ U
      rw [show b=a⁻¹*u by rw [← e,inv_mul_cancel_left]]
      exact (A ⊔ U : Subgroup G).mul_mem
        ((show A ≤ A ⊔ U from le_sup_left) (A.inv_mem ha))
        ((show U ≤ A ⊔ U from le_sup_right) hu)
  have sup : (X : Set G)*(Y : Set G) ⊆ (↑(X ⊔ Y : Subgroup G) : Set G) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (X ⊔ Y : Subgroup G).mul_mem ((show X ≤ X ⊔ Y from le_sup_left) hx)
      ((show Y ≤ X ⊔ Y from le_sup_right) hy)
  refine ⟨fun _ h => sup (within h),Set.Subset.antisymm ?_ sup⟩
  have left : X ≤ U ⊔ Y := by
    intro a ha
    rw [xl] at ha
    have hu : a ∈ (↑(B ⊔ U : Subgroup G) : Set G) := ha.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ Subgroup.le_normalizer_of_normal] at hu
    obtain ⟨b,hb,u,mu,e⟩ := hu
    change b*u=a at e
    have by' : b ∈ Y := by
      rw [yl]
      refine ⟨hb,?_⟩
      change b ∈ A ⊔ U
      rw [show b=a*u⁻¹ by rw [← e,mul_inv_cancel_right]]
      exact (A ⊔ U : Subgroup G).mul_mem
        ((show A ≤ A ⊔ U from le_sup_left) ha.1)
        ((show U ≤ A ⊔ U from le_sup_right) (U.inv_mem mu))
    rw [← e]
    exact (U ⊔ Y : Subgroup G).mul_mem
      ((show Y ≤ U ⊔ Y from le_sup_right) by')
      ((show U ≤ U ⊔ Y from le_sup_left) mu)
  intro w hw
  have m : w ∈ (↑(U ⊔ Y : Subgroup G) : Set G) := (sup_le left le_sup_right) hw
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ Subgroup.le_normalizer_of_normal] at m
  obtain ⟨u,hu,y,hy,rfl⟩ := m
  obtain ⟨x,hx,b,hb,rfl⟩ := within hu
  exact ⟨x,hx,b*y,Y.mul_mem hb hy,(mul_assoc _ _ _).symm⟩

theorem peak_product [Finite G] [U.Normal] (hp : p.Prime) (card : Nat.card U=p)
    (disj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥)
    (sub : (U : Set G) ⊆ (Subgroup.zpowers a : Set G)*(Subgroup.zpowers b : Set G)) :
    let X := Subgroup.zpowers (peak a p)
    let Y := Subgroup.zpowers (peak b p)
    U ≤ X ⊔ Y ∧ (↑(X ⊔ Y : Subgroup G) : Set G) = (X : Set G)*(Y : Set G) := by
  dsimp only
  by_cases l : U ≤ Subgroup.zpowers a
  · rw [← prime_peak hp card l]
    exact ⟨le_sup_left,Subgroup.coe_mul_of_right_le_normalizer_left _ _
      Subgroup.le_normalizer_of_normal⟩
  by_cases r : U ≤ Subgroup.zpowers b
  · rw [← prime_peak hp card r]
    exact ⟨le_sup_right,Subgroup.coe_mul_of_left_le_normalizer_right _ _
      Subgroup.le_normalizer_of_normal⟩
  refine hinge_product _ _ ?_ ?_ sub
  · exact (prime_peak hp ((hinge_card ((inf_comm _ _).trans disj) (reverse_product sub)
      (prime_disjoint hp card r)).trans card) inf_le_left).symm
  · exact (prime_peak hp ((hinge_card disj sub
      (prime_disjoint hp card l)).trans card) inf_le_left).symm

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
/-!
When two is the largest possible prime, one involution belongs
to the cyclic derived subgroup and is central. A square conjugation
cannot invert an element of order four in a normal cyclic subgroup.
For odd half-orders the central involution instead gives a second norm.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Subgroup G} {a b c u : G} {n m : ℕ}

theorem fix_involution [Finite G] [(Subgroup.zpowers u).Normal]
    (two : u^2=1) (b : G) : turn b u=u := by
  obtain ⟨k,h⟩ := turn_power (u := u) b
  have t := h 1
  rw [pow_one,pow_one] at t
  rcases Nat.even_or_odd k with even|odd
  · obtain ⟨j,e⟩ := even
    rw [e,← two_mul,pow_mul,two,one_pow] at t
    exact t.trans ((turn b).injective (t.trans (map_one _).symm)).symm
  · obtain ⟨j,e⟩ := odd
    rwa [e,pow_succ,pow_mul,two,one_pow,one_mul] at t

theorem no_four (k : ℕ) : ¬4 ∣ k^2+1 := by
  obtain ⟨j,e⟩ := (show ∃ j, k=2*j ∨ k=2*j+1 by exact ⟨k/2,by omega⟩)
  rcases e with rfl|rfl
  · rw [show (2*j)^2+1=4*j^2+1 by ring];omega
  · rw [show (2*j+1)^2+1=4*(j^2+j)+2 by ring];omega

theorem inverse_square [Finite G] [(Subgroup.zpowers u).Normal] (size : orderOf u=2^n)
    (inv : turn (b^2) u=u⁻¹) : u^2=1 := by
  obtain ⟨k,h⟩ := turn_power (u := u) b
  have div : orderOf u ∣ k^2+1 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [pow_succ,← h,inv,inv_mul_cancel])
  rw [size] at div
  have lt : n < 2 := by
    by_contra! no
    exact no_four k ((show 4 ∣ 2^n from pow_dvd_pow _ no).trans div)
  rw [← orderOf_dvd_iff_pow_eq_one,size]
  interval_cases n <;> decide

theorem drift_commutes (a b : G) (n : ℕ) :
    drift a (a⁻¹*turn b a) n=1 ↔ Commute b (a^n) := by
  rw [drift,mul_inv_cancel_left,← map_pow,inv_mul_eq_one,eq_comm,turn_fixed]

theorem even_norm [Finite G] [C.Normal] [IsMulCommutative C]
    (gen : C = Subgroup.zpowers c) (x : a^m ∈ C) (xx : (a^m)^2=1)
    (yy : (b^m)^2=1) (e : u=(b^m)⁻¹*turn a (b^m)) (mem : u ∈ C)
    (low : Below 2 u) : u^2=1 := by
  have norm : drift (b^m) u 2 = 1 := by
    rw [e,drift_commutes,yy];exact Commute.one_right _
  obtain ⟨n,size⟩ := norm_order gen Nat.prime_two yy mem low norm
  by_cases even : 2 ∣ m
  · have : (Subgroup.zpowers u).Normal := cyclic_sub_normal gen mem
    obtain ⟨k,hk⟩ := even
    have inv : turn (b^m) u=u⁻¹ := by
      rw [drift_step,show drift (b^m) u 1=u by simp [drift],mul_eq_one_iff_eq_inv] at norm
      exact norm
    rw [hk,mul_comm,pow_mul] at inv
    exact inverse_square size inv
  by_cases triv : n=0
  · rw [triv,pow_zero,orderOf_eq_one_iff] at size
    rw [size,one_pow]
  have div : 2 ∣ orderOf u⁻¹ := by rw [orderOf_inv,size]; exact dvd_pow_self _ triv
  let w := peak u⁻¹ 2
  have mw : w ∈ C := C.pow_mem (C.inv_mem mem) _
  have ow : orderOf w=2 := peak_order div
  have : (Subgroup.zpowers w).Normal := cyclic_sub_normal gen mw
  have : (Subgroup.zpowers (a^m)).Normal := cyclic_sub_normal gen x
  have other : drift a u⁻¹ m=1 := by
    rw [show u⁻¹=a⁻¹*turn (b^m) a by rw [e,turn_def,turn_def];group,drift_commutes]
    exact turn_fixed.mp (fix_involution xx _)
  have dw : drift a w m=1 := by
    unfold w peak
    rw [(drift_pow (C.inv_mem mem) _ _ _).2,other,one_pow]
  have fixed := fix_involution (show w^2=1 by rw [← ow,pow_orderOf_eq_one]) a
  rw [drift,(turn_fixed.mp fixed).mul_pow,inv_mul_cancel_left] at dw
  exact (even (ow ▸ orderOf_dvd_iff_pow_eq_one.mpr dw)).elim

end Gillibert.Two
end

section
/-!
Select the largest prime visible in the intersection of the cyclic
derived subgroup and a stabilizer of an open neighborhood. In the
two-primary case select the actual involution in a vertex stabilizer.
-/

open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {C U : Subgroup G} {c : G} {p : ℕ}

structure TwinPrime (s t : S) (C U : Subgroup G) (p : ℕ) : Prop where
  prime : p.Prime
  card : Nat.card U=p
  sub : U ≤ C
  stab : U ≤ nStab s
  even : p=2 → U ≤ Subgroup.zpowers (s:G)
  low : ∀ u ∈ C, u ∈ nStab s ∨ u ∈ nStab t → Below p u

theorem twin_prime [Finite G] (hit : Subgroup.zpowers (s:G) ⊓ C ≠ ⊥) (t : S) :
    ∃ U p, TwinPrime s t C U p ∨ TwinPrime t s C U p := by
  obtain ⟨x,hx,ne⟩ := Set.not_subset.mp (show ¬ Subgroup.zpowers (s:G) ⊓ C ≤ ⊥
    from fun h => hit (le_bot_iff.mp h))
  have nx : orderOf x ≠ 1 := fun e => ne (Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp e))
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd nx
  let Tracked (j : ℕ) := j.Prime ∧ ∃ u ∈ C, orderOf u=j ∧ (u ∈ nStab s ∨ u ∈ nStab t)
  let F := (Finset.range (Nat.card G+1)).filter Tracked
  have inside {j : ℕ} (hj : j.Prime) {w : G} (hw : w ∈ C)
      (seen : w ∈ nStab s ∨ w ∈ nStab t) (dvd : j ∣ orderOf w) : j ∈ F := by
    have le := Nat.le_of_dvd Nat.card_pos (dvd.trans (orderOf_dvd_natCard w))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hj,peak w j,C.pow_mem hw _,peak_order dvd,
      seen.imp (fun h => (nStab s).pow_mem h _) (fun h => (nStab t).pow_mem h _)⟩
  have qin := inside hq hx.2 (.inl (nStab_self s hx.1)) dq
  have pos : F.Nonempty := ⟨q,qin⟩
  let p := F.max' pos
  obtain ⟨hp,u,hu,ord,mem⟩ := (show Tracked p from (Finset.mem_filter.mp (F.max'_mem pos)).2)
  have low : ∀ u ∈ C, u ∈ nStab s ∨ u ∈ nStab t → Below p u :=
    fun _ e f _ hj dv => Finset.le_max' F _ (inside hj e f dv)
  by_cases two : p=2
  · have eq : q=p := by
      have := Finset.le_max' F q qin
      have := hq.two_le
      unfold p at *
      omega
    refine ⟨Subgroup.zpowers (peak x q),p,.inl ⟨hp,?_,?_,?_,?_,low⟩⟩
    · rw [Nat.card_zpowers,peak_order dq,eq]
    · exact Subgroup.zpowers_le.mpr (C.pow_mem hx.2 _)
    · exact (Subgroup.zpowers_le.mpr ((Subgroup.zpowers _).pow_mem hx.1 _)).trans (nStab_self s)
    · exact fun _ => Subgroup.zpowers_le.mpr ((Subgroup.zpowers _).pow_mem hx.1 _)
  have card : Nat.card (Subgroup.zpowers u)=p := (Nat.card_zpowers u).trans ord
  refine ⟨Subgroup.zpowers u,p,?_⟩
  rcases mem with e|e
  · exact .inl ⟨hp,card,Subgroup.zpowers_le.mpr hu,Subgroup.zpowers_le.mpr e,
      fun h => (two h).elim,low⟩
  · exact .inr ⟨hp,card,Subgroup.zpowers_le.mpr hu,Subgroup.zpowers_le.mpr e,
      fun h => (two h).elim,fun u hu m => low u hu m.symm⟩

theorem TwinPrime.normal [Finite G] [C.Normal] (h : TwinPrime s t C U p)
    (gen : C = Subgroup.zpowers c) : U.Normal := by
  have e : U=Subgroup.zpowers (peak c p) := prime_peak h.prime h.card (h.sub.trans gen.le)
  rw [e]
  exact power_normal gen _

theorem TwinPrime.kill [Finite G] (h : TwinPrime s t C U p)
    (gen : C = Subgroup.zpowers c) {u : G} (mem : u ∈ C) (pow : u^p=1) : u ∈ U := by
  have le : U ≤ Subgroup.zpowers c := h.sub.trans gen.le
  obtain ⟨div,_⟩ := peak_of_div h.prime le (dvd_of_eq h.card.symm)
  rw [prime_peak h.prime h.card le]
  exact peak_covers div (gen ▸ mem) pow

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
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {C U : Subgroup G}
    {a b c x y : G} {p : ℕ}

theorem TwinPrime.peaks [Finite G] [U.Normal] (h : TwinPrime s t C U p)
    (r : Frame s t (s:G) (t:G)) (uniform : EqualTwins (gGraph G S))
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥) :
    (p ∣ orderOf (s:G) ∧ peak (s:G) p ∈ nStab t) ∧
    (p ∣ orderOf (t:G) ∧ peak (t:G) p ∈ nStab s) := by
  let A := Subgroup.zpowers (s:G)
  let B := Subgroup.zpowers (t:G)
  let TA := nStab t ⊓ A
  let TB := nStab s ⊓ B
  have bal : Nat.card TA = Nat.card TB :=
    (r.flip.twin_card ((inf_comm _ _).trans disj)).trans
      ((uniform _ _).trans (r.twin_card disj).symm)
  have div : p ∣ Nat.card TB := by
    by_cases incl : U ≤ A
    · have le : U ≤ TA := le_inf (nStab_normal r.all incl) incl
      rw [← bal,← h.card]
      exact Subgroup.card_dvd_of_le le
    · have sub : (U : Set G) ⊆ (A : Set G)*(B : Set G) :=
        fun _ m => nStab_sub r.ne (h.stab m)
      have hd := hinge_card disj sub (prime_disjoint h.prime h.card incl)
      have le : B ⊓ (A ⊔ U) ≤ TB :=
        le_inf (inf_le_right.trans (sup_le (nStab_self s) h.stab)) inf_le_left
      rw [← h.card,← hd]
      exact Subgroup.card_dvd_of_le le
  have l := peak_of_div h.prime (show TA ≤ A from inf_le_right) (by rwa [bal])
  have rt := peak_of_div h.prime (show TB ≤ B from inf_le_right) div
  exact ⟨⟨l.1,l.2.1⟩,⟨rt.1,rt.2.1⟩⟩

theorem peak_norm [Finite G] (a : G) (belongs : turn a y ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y)
    (one : Commute a x) :
    a ∈ Subgroup.normalizer (↑(Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup G) : Set G) := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  rw [← (Subgroup.normalizer (K : Set G)).inv_mem_iff]
  apply sub_normalize
  intro u hu
  have le : K ≤ K.comap (turn a).toMonoidHom := by
    refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr belongs)
    change turn a x ∈ K
    rw [turn_fixed.mpr one]
    exact Subgroup.zpowers_le.mp le_sup_left
  simpa only [turn_def,inv_inv] using (show turn a u ∈ K from le hu)

theorem Frame.peak_normal [Finite G]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (l : Commute a x) (rt : Commute b y)
    (left : turn a y ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y)
    (right : turn b x ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) :
    (Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup G).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply r.generate hc
  · exact peak_norm a left l
  · rw [sup_comm] at right ⊢
    exact peak_norm b right rt

theorem Frame.drift_in [C.Normal] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (gen : C = Subgroup.zpowers (twist a b)) (u v : G) : u⁻¹*turn v u ∈ C := by
  have mem : twist a b ∈ C := by rw [gen]; exact Subgroup.mem_zpowers _
  simpa only [turn_def,mul_assoc,inv_inv] using r.comm_mem hc mem u⁻¹ v⁻¹

theorem drift_in_sub (U : Subgroup G) (hu : x ∈ U) (hv : a ∈ U) : x⁻¹*turn a x ∈ U := by
  rw [turn_def]
  exact U.mul_mem (U.inv_mem hu) (U.mul_mem (U.mul_mem (U.inv_mem hv) hu) hv)

end Gillibert.Two
end

section
/-!
For equal twin multiplicities and a cyclic derived subgroup,
every nonfree action admits a normal complete bipartite block of
prime size on each side.
-/

open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {C U : Subgroup G}
    {a b c x y : G} {p : ℕ}

theorem TwinPrime.peel [Finite G] [C.Normal] (h : TwinPrime s t C U p)
    (r : Frame s t (s:G) (t:G)) (hc : (gGraph G S).Connected)
    (uniform : EqualTwins (gGraph G S))
    (ord : orderOf (s:G) = orderOf (t:G))
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥)
    (gen : C = Subgroup.zpowers (twist (s:G) (t:G))) :
    ∃ X Y K, Peel (Subgroup.zpowers (s:G)) (Subgroup.zpowers (t:G)) X Y K p := by
  have : U.Normal := h.normal gen
  have : IsMulCommutative C := by rw [gen];infer_instance
  let a := (s:G)
  let b := (t:G)
  let x := peak a p
  let y := peak b p
  let X := Subgroup.zpowers x
  let Y := Subgroup.zpowers y
  let K := X ⊔ Y
  obtain ⟨⟨da,ma⟩,⟨db,mb⟩⟩ := h.peaks r uniform disj
  have sub : (U : Set G) ⊆ (Subgroup.zpowers a : Set G)*(Subgroup.zpowers b : Set G) :=
    fun _ m => nStab_sub r.ne (h.stab m)
  obtain ⟨uk,prod⟩ := peak_product h.prime h.card disj sub
  have px : orderOf x=p := peak_order da
  have py : orderOf y=p := peak_order db
  have xp : x^p=1 := by rw [← px,pow_orderOf_eq_one]
  have yp : y^p=1 := by rw [← py,pow_orderOf_eq_one]
  have left : x ∈ K := Subgroup.zpowers_le.mp le_sup_left
  have right : y ∈ K := Subgroup.zpowers_le.mp le_sup_right
  have two_mem (e : p=2) : x ∈ C := by
    have eq : U=X := prime_peak h.prime h.card (h.even e)
    exact h.sub (by rw [eq]; exact Subgroup.mem_zpowers _)
  have xc : Commute a x := (Commute.refl a).pow_right _
  have yc : Commute b y := (Commute.refl b).pow_right _
  refine ⟨X,Y,K,⟨disj,Subgroup.zpowers_le.mpr (peak_mem _ _),
    Subgroup.zpowers_le.mpr (peak_mem _ _),(Nat.card_zpowers _).trans px,
    (Nat.card_zpowers _).trans py,prod,r.peak_normal hc xc yc ?_ ?_⟩⟩
  · have mem := r.drift_in hc gen y a
    have inS := drift_in_sub (nStab s) mb (nStab_self s (Subgroup.mem_zpowers _))
    have low := h.low _ mem (.inl inS)
    have pow : (y⁻¹*turn a y)^p=1 := by
      by_cases even : p=2
      · have m := two_mem even
        let j := orderOf (t:G)/p
        have xe : x = a^j := by unfold x peak a j;rw [ord]
        rw [xe] at m xp
        rw [even] at xp yp low ⊢
        exact even_norm gen m xp yp rfl mem low
      · exact below_norm gen h.prime even yp mem low
          ((drift_commutes _ _ _).mpr (by rw [yp];exact Commute.one_right _))
    simpa using K.mul_mem right (uk (h.kill gen mem pow))
  · by_cases even : p=2
    · have mem := two_mem even
      have : (Subgroup.zpowers x).Normal := cyclic_sub_normal gen mem
      rw [fix_involution (show x^2=1 by rw [← even];exact xp) b]
      exact left
    have mem := r.drift_in hc gen x b
    have inT := drift_in_sub (nStab t) ma (nStab_self t (Subgroup.mem_zpowers _))
    have low := h.low _ mem (.inr inT)
    have pow := below_norm gen h.prime even xp mem low
      ((drift_commutes _ _ _).mpr (by rw [xp]; exact Commute.one_right _))
    simpa using K.mul_mem left (uk (h.kill gen mem pow))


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
/-!
For cyclic derived subgroups it suffices to solve the free case
on two layers of equal size. The nonfree case reduces by induction
on the group order, preserving equality of the twin sizes.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

def CyclicFreeCases : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → ∀ s t : S, s ≠ t → (∀ u : S, u=s ∨ u=t) →
    orderOf (s:G) = orderOf (t:G) → IsCyclic (commutator G) →
    (∀ u : S, Subgroup.zpowers (u:G) ⊓ commutator G = ⊥) → HasPath S

def PriorCyclic (d : ℕ) : Prop :=
  ∀ (V : Type) [Group V] [Finite V], Nat.card V < d →
    ∀ {T : Set V} {u v : T}, Frame u v (u:V) (v:V) → (gGraph V T).Connected →
      EqualTwins (gGraph V T) → orderOf (u:V) = orderOf (v:V) →
      Subgroup.zpowers (u:V) ⊓ Subgroup.zpowers (v:V) = ⊥ →
      IsCyclic (commutator V) → HasPath T

variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S}

theorem TwinPrime.descend {U : Subgroup G} {p : ℕ}
    (h : TwinPrime s t (commutator G) U p)
    (r : Frame s t (s:G) (t:G)) (hc : (gGraph G S).Connected)
    (uniform : EqualTwins (gGraph G S))
    (ord : orderOf (s:G) = orderOf (t:G))
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥)
    (cyclic : IsCyclic (commutator G)) (non : commutator G ≠ ⊥)
    (ih : PriorCyclic (Nat.card G)) : HasPath S := by
  obtain ⟨X,Y,K,l⟩ := h.peel r hc uniform ord disj (r.derived hc)
  have : K.Normal := l.norm
  let q := QuotientGroup.mk' K
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective K
  have ker : q.ker=K := QuotientGroup.ker_mk' _
  have inj := l.separate r hc h.prime ker non
  have dis := l.disjoint ker
  rw [MonoidHom.map_zpowers,MonoidHom.map_zpowers] at dis
  have frame : Frame (tagMap q s) (tagMap q t) (q s) (q t) :=
    ⟨fun e => r.ne (inj e),image_two q r.all,rfl,rfl⟩
  apply l.path ker sur inj r.ne r.all ord h.prime.pos
  exact ih _ (l.smaller h.prime) frame (projected_connected q sur inj hc)
    (l.equal_twins ker sur inj r.ne r.all h.prime.pos uniform)
    (l.projected_order ker h.prime.pos ord) dis (cyclic_project q sur cyclic)

theorem Frame.cyclic_step (r : Frame s t (s:G) (t:G))
    (hc : (gGraph G S).Connected) (uniform : EqualTwins (gGraph G S))
    (ord : orderOf (s:G) = orderOf (t:G))
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥)
    (cyclic : IsCyclic (commutator G))
    (free : CyclicFreeCases) (ih : PriorCyclic (Nat.card G)) : HasPath S := by
  by_cases f : ∀ u : S, Subgroup.zpowers (u:G) ⊓ commutator G = ⊥
  · exact free G S hc s t r.ne r.all ord cyclic f
  have non : commutator G ≠ ⊥ := by
    intro e
    exact f (fun u => by rw [e,inf_bot_eq])
  push Not at f
  obtain ⟨u,hit⟩ := f
  have cases : ∃ U p, TwinPrime s t (commutator G) U p ∨ TwinPrime t s (commutator G) U p := by
    rcases r.all u with e|e <;> subst u
    · exact twin_prime hit t
    · obtain ⟨U,p,h⟩ := twin_prime hit s
      exact ⟨U,p,h.symm⟩
  obtain ⟨U,p,h|h⟩ := cases
  · exact h.descend r hc uniform ord disj cyclic non ih
  · exact h.descend r.flip hc uniform ord.symm ((inf_comm _ _).trans disj) cyclic non ih

theorem prior_cyclic (free : CyclicFreeCases) (d : ℕ) : PriorCyclic d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ lt T u v r hc uniform ord disj cy
    exact r.cyclic_step hc uniform ord disj cy free (ih _ lt)

theorem cyclic_reduce (free : CyclicFreeCases)
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u=s ∨ u=t)
    (ord : orderOf (s:G) = orderOf (t:G))
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥)
    (cyclic : IsCyclic (commutator G)) : HasPath S := by
  have r : Frame s t (s:G) (t:G) := ⟨ne,all,rfl,rfl⟩
  exact r.cyclic_step hc (equal_twins vt) ord disj cyclic free (prior_cyclic free _)


end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

/-- Two disjoint cyclic subgroups of arbitrary equal order and
an arbitrary cyclic derived subgroup. -/
theorem path_of_cyclic_derived {G : Type} [Group G] [Finite G] {S : Set G}
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u=s ∨ u=t)
    (ord : orderOf (s:G) = orderOf (t:G))
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥)
    (cyclic : IsCyclic (commutator G)) : HasPath S :=
  cyclic_reduce (fun _ _ _ _ => path_of_cyclic_free) hc vt s t ne all ord disj cyclic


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
/-! A left Cayley path in a quotient of an abelian subgroup can be
lifted to an ordered system of coset representatives. -/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {K D : Subgroup G} {S : Set G} {l w : List G}

theorem Rows.inner (r : Rows K D w) (dk : D ≤ K)
    (norm : K ≤ Subgroup.normalizer (D : Set G))
    (nd : l.Nodup) (span : ∀ x, x ∈ l ↔ x ∈ D) :
    (Two.repeatRows l w).Nodup ∧ ∀ x, x ∈ Two.repeatRows l w ↔ x ∈ K := by
  constructor
  · apply List.nodup_flatMap.mpr
    refine ⟨fun z _ => nd.map (Equiv.mulRight z).injective,r.separate.imp_of_mem ?_⟩
    intro x y hx _ h z hz hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨b,hb,e⟩ := List.mem_map.mp hu
    apply h
    apply (Subgroup.mem_normalizer_iff.mp (norm (r.inside _ hx)) _).mpr
    have eq : x * (x⁻¹*y) * x⁻¹ = b⁻¹*a := by
      have ey : y = b⁻¹*(a*x) := eq_inv_mul_iff_mul_eq.mpr e
      rw [ey]
      group
    rw [eq]
    exact D.mul_mem (D.inv_mem ((span _).mp hb)) ((span _).mp ha)
  intro x
  rw [mem_repeatRows]
  constructor
  · rintro ⟨z,hz,y,hy,rfl⟩
    exact K.mul_mem (dk ((span _).mp hy)) (r.inside z hz)
  · intro hx
    obtain ⟨y,hy,h⟩ := r.cover x hx
    have e := (Subgroup.mem_normalizer_iff.mp (norm (r.inside _ hy)) _).mp h
    exact ⟨y,hy,x*y⁻¹,(span _).mpr (by simpa using e),inv_mul_cancel_right _ _⟩

theorem directed_abelian [Finite G] [IsMulCommutative K] (sub : S ⊆ K)
    (gen : ∀ H : Subgroup G, H ≤ K → S ⊆ H → K ≤ H) : Core.Lists S K := by
  apply Core.lists_of_chain _ _ sub
  intro H h
  have bad : ¬ S ⊆ H := fun hs => h.not_ge (gen H h.le hs)
  obtain ⟨c,hc,out⟩ := Set.not_subset.mp bad
  refine ⟨c,hc,out,Subgroup.mem_normalizer_iff.mpr (fun x => ?_)⟩
  have comm {u : G} (hu : u ∈ K) : c*u = u*c := setLike_mul_comm (sub hc) hu
  constructor
  · intro hx
    rwa [comm (h.le hx),mul_inv_cancel_right]
  · intro hx
    have hk : x ∈ K := by
      have := K.mul_mem (K.mul_mem (K.inv_mem (sub hc)) (h.le hx)) (sub hc)
      simpa [mul_assoc] using this
    rwa [comm hk,mul_inv_cancel_right] at hx

theorem abelian_rows [Finite G] [IsMulCommutative K] (dk : D ≤ K)
    (sub : S ⊆ K) (gen : ∀ H : Subgroup G, D ≤ H → S ⊆ H → K ≤ H) :
    ∃ l : List G, Rows K D l ∧ l.IsChain (Core.Step S) := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.2 y.2) }
  let Q := K ⧸ D.subgroupOf K
  let f := QuotientGroup.mk' (D.subgroupOf K)
  let T := K.subtype ⁻¹' S
  have top : ∀ L : Subgroup Q, L ≤ ⊤ → f '' T ⊆ L → (⊤ : Subgroup Q) ≤ L := by
    intro L _ hl
    have incl : K ≤ (L.comap f).map K.subtype := by
      apply gen
      · intro x hx
        refine Subgroup.mem_map.mpr ⟨⟨x,dk hx⟩,?_,rfl⟩
        have h : f ⟨x,dk hx⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hx
        rw [Subgroup.mem_comap,h]
        exact L.one_mem
      · intro x hx
        exact Subgroup.mem_map.mpr ⟨⟨x,sub hx⟩,hl ⟨_,hx,rfl⟩,rfl⟩
    intro x _
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (D.subgroupOf K) x
    obtain ⟨z,hz,e⟩ := Subgroup.mem_map.mp (incl y.2)
    exact (show z = y from Subtype.ext e) ▸ hz
  obtain ⟨q,nd,ch,m⟩ := directed_abelian (S := f '' T) (fun _ _ => Subgroup.mem_top _) top
  obtain ⟨x,t,hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((m 1).mpr
    (Subgroup.mem_top _)))
  subst q
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (D.subgroupOf K) x
  obtain ⟨s,cs,ms⟩ := lift_chain f ch
  let p := a::s
  have eq : p.map f = f a::t := by rw [show p = a::s from rfl,List.map_cons,ms]
  refine ⟨p.map K.subtype,⟨?_,?_,?_⟩,?_⟩
  · rw [← eq] at nd
    change List.Pairwise (· ≠ ·) (p.map f) at nd
    apply List.pairwise_map.mpr
    refine (List.pairwise_map.mp nd).imp ?_
    intro x y h e
    exact h (QuotientGroup.eq.mpr e)
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.2
  · intro x hx
    have hm : f ⟨x,hx⟩ ∈ p.map f := by rw [eq,m]; exact Subgroup.mem_top _
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hm
    have h : y⁻¹ * (⟨x,hx⟩ : K) ∈ D.subgroupOf K := QuotientGroup.eq.mp e
    exact ⟨y,List.mem_map.mpr ⟨y,hy,rfl⟩,h⟩
  · rw [List.isChain_map]
    refine cs.imp ?_
    rintro x y ⟨z,hz,rfl⟩
    exact ⟨z,hz,rfl⟩


end Gillibert.Two
end

section
/-!
For an abelian lift, assume the edges of a connected subsystem provide a
path with any prescribed initial and final layer in each component.
Each remaining edge translates components by a group element.
Order the components by the abelian directed path theorem.
-/

open scoped Classical
namespace Gillibert.Two

variable {V G I : Type} [Group G] {C D : Subgroup G} {l : List G}
    {Γ : SimpleGraph V} {f : Bool → I → G → V} {d : ℕ}

theorem Rows.length [Finite G] (r : Rows C D l) (dc : D ≤ C) :
    l.length * Nat.card D = Nat.card C := by
  let F : Fin l.length × D → C := fun p =>
    ⟨l.get p.1 * (p.2:G),C.mul_mem (r.inside _ (List.get_mem _ _)) (dc p.2.2)⟩
  have bi : Function.Bijective F := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have e : l.get i * (x:G) = l.get j * (y:G) := congrArg Subtype.val eq
      have h : l.get i = l.get j := by
        let : Std.Symm (fun x y : G => x⁻¹*y ∉ D) :=
          ⟨fun _ _ h t => h (by simpa using D.inv_mem t)⟩
        by_contra ne
        apply r.separate.forall (List.get_mem l i) (List.get_mem l j) ne
        have m : (l.get i)⁻¹ * l.get j = (x:G) * (y:G)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq.mpr e.symm];group
        rw [m]
        exact D.mul_mem x.2 (D.inv_mem y.2)
      have ij : i = j := (List.nodup_iff_injective_get.mp r.nodup) h
      subst j
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
    · intro x
      obtain ⟨y,hy,h⟩ := r.cover x x.2
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
      exact ⟨(i,⟨_,h⟩),Subtype.ext (mul_inv_cancel_left _ _)⟩
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_congr (Equiv.ofBijective F bi)

namespace BundlePath

def reaches (f : Bool → I → G → V) (D : Subgroup G) (z : G) (v : V) : Prop :=
  ∃ b i u, u ∈ D ∧ v = f b i (u*z)

def Open (Γ : SimpleGraph V) (f : Bool → I → G → V) (D : Subgroup G) (d : ℕ) : Prop :=
  ∀ i j z, ∃ u ∈ D, Ribbon Γ (f false i z) (f true j (u*z))
    (Nat.card D*d) (reaches f D z)

def steps (Γ : SimpleGraph V) (f : Bool → I → G → V) (C : Subgroup G) : Set G :=
  {g | g ∈ C ∧ ∃ i j, ∀ z, Γ.Adj (f true j z) (f false i (g*z))}

theorem Open.join [IsMulCommutative C] (o : Open Γ f D d) (dc : D ≤ C)
    (i j : I) (x : G) (l : List G) (ch : (x::l).IsChain (Core.Step (steps Γ f C)))
    (u : G) (hu : u ∈ D) :
    ∃ b, Ribbon Γ (f false i (u*x)) (f true j b) ((x::l).length*(Nat.card D*d))
      (fun v => ∃ a ∈ x::l, reaches f D a v) := by
  induction l generalizing i x u with
  | nil =>
    obtain ⟨v,_,r⟩ := o i j (u*x)
    refine ⟨v*(u*x),?_⟩
    rw [List.length_singleton,one_mul]
    apply r.mono
    rintro a ⟨b,hb,h⟩
    simp only [List.mem_singleton] at hb
    subst b
    obtain ⟨s,t,y,hy,rfl⟩ := h
    exact ⟨s,t,y*u⁻¹,D.mul_mem hy (D.inv_mem hu),by simp [mul_assoc]⟩
  | cons y l ih =>
    obtain ⟨g,⟨gc,a,b,ed⟩,rfl⟩ := ch.rel
    obtain ⟨v,hv,r⟩ := o i b (u*x)
    obtain ⟨w,t⟩ := ih a (g*x) ch.of_cons (v*u) (D.mul_mem hv hu)
    have e : Γ.Adj (f true b (v*(u*x))) (f false a (v*u*(g*x))) := by
      rw [← mul_assoc (v*u) g,setLike_mul_comm (dc (D.mul_mem hv hu)) gc,
        mul_assoc g, mul_assoc v]
      exact ed _
    refine ⟨w,?_⟩
    rw [List.length_cons,add_mul,one_mul,add_comm]
    apply (r.link t e).mono
    rintro z ⟨p,hp,h⟩
    rcases List.mem_cons.mp hp with rfl|hp
    · obtain ⟨s,t,y,hy,rfl⟩ := h
      exact .inl ⟨s,t,y*u⁻¹,D.mul_mem hy (D.inv_mem hu),by simp [mul_assoc]⟩
    · exact .inr ⟨p,hp,h⟩

theorem Open.path [Finite G] [Finite V] [DecidableEq V] [Nonempty I]
    [IsMulCommutative C] (o : Open Γ f D d) (dc : D ≤ C)
    (gen : ∀ H : Subgroup G, D ≤ H → steps Γ f C ⊆ H → C ≤ H)
    (span : ∀ v, reaches f C 1 v) (size : Nat.card C*d ≤ Nat.card V) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  obtain ⟨l,r,ch⟩ := abelian_rows dc (fun _ h => h.1) gen
  obtain ⟨x,hx,_⟩ := r.cover 1 C.one_mem
  cases l with
  | nil => simp at hx
  | cons y l =>
    let i := Classical.arbitrary I
    obtain ⟨b,w⟩ := o.join dc i i y l ch 1 D.one_mem
    apply w.enough
    · rw [← mul_assoc,r.length dc]; exact size
    intro v
    obtain ⟨s,t,u,hu,rfl⟩ := span v
    obtain ⟨a,ha,h⟩ := r.cover u hu
    exact ⟨a,ha,s,t,a⁻¹*u,h,by rw [mul_one,← setLike_mul_comm (r.inside _ ha) (dc h),
      mul_inv_cancel_left]⟩


end BundlePath
end Gillibert.Two
end

section
/-! A lifted four-cycle gives all four endpoint choices by cutting
the cycle at one of its four kinds of edges. -/

open scoped Classical
namespace Gillibert.Two.BundlePath

variable {V G : Type} [Group G] {Γ : SimpleGraph V} {f : Bool → Bool → G → V}
    {c : G}

def weight (c : G) (i j : Bool) : G := if (!i && j) then c else 1

theorem weight_mem (c : G) (i j : Bool) : weight c i j ∈ Subgroup.zpowers c := by
  unfold weight
  split
  · exact Subgroup.mem_zpowers _
  · exact Subgroup.one_mem _

def Square (Γ : SimpleGraph V) (f : Bool → Bool → G → V) (c : G) : Prop :=
  ∀ i j z, Γ.Adj (f false i z) (f true j (weight c i j * z))

theorem Square.opened [Finite G] (r : Square Γ f c) : Open Γ f (Subgroup.zpowers c) 4 := by
  intro i j z
  let D := Subgroup.zpowers c
  let a := weight c i (!j)
  let b := (weight c (!i) (!j))⁻¹*a
  let t := weight c (!i) j*b
  let x := (weight c i j)⁻¹*t
  have ha : a ∈ D := weight_mem _ _ _
  have hb : b ∈ D := D.mul_mem (D.inv_mem (weight_mem _ _ _)) ha
  have ht : t ∈ D := D.mul_mem (weight_mem _ _ _) hb
  have gen : D = Subgroup.zpowers x := by
    cases i <;> cases j <;> simp [x,t,b,a,D,weight,Subgroup.zpowers_inv]
  let L := fun u => f false i (u*z)
  let M := fun u => f true (!j) (a*(u*z))
  let N := fun u => f false (!i) (b*(u*z))
  let R := fun u => f true j (t*(u*z))
  let P := fun u v => v = L u ∨ v = M u ∨ v = N u ∨ v = R u
  have strip (u : G) : Ribbon Γ (L u) (R u) 4 (P u) := by
    have e₁ : Γ.Adj (L u) (M u) := r i (!j) (u*z)
    have e₂ : Γ.Adj (M u) (N u) := by
      simpa only [M,N,b,mul_assoc,mul_inv_cancel_left] using
        (r (!i) (!j) (b*(u*z))).symm
    have e₃ : Γ.Adj (N u) (R u) := by
      simpa only [N,R,t,mul_assoc] using r (!i) j (b*(u*z))
    exact (Ribbon.single _ _).link
      ((Ribbon.single _ _).link
        ((Ribbon.single _ _).link (Ribbon.single _ _) e₃) e₂) e₁
  have seam (u : G) : Γ.Adj (R u) (L (x*u)) := by
    simpa only [R,L,x,mul_assoc,mul_inv_cancel_left] using (r i j (x*u*z)).symm
  obtain ⟨v,hv,w⟩ := Ribbon.round L R x P strip seam gen D.one_mem
  refine ⟨t*v,D.mul_mem ht hv,?_⟩
  have p := w.mono (Q := reaches f D z) (by
    rintro y ⟨d,k,u,hu,rfl⟩
    have pi : k = i ∨ k = !i := by cases i <;> cases k <;> simp
    have pj : k = j ∨ k = !j := by cases j <;> cases k <;> simp
    cases d
    · rcases pi with h|h
      · exact ⟨u,hu,.inl (by rw [h])⟩
      · exact ⟨b⁻¹*u,D.mul_mem (D.inv_mem hb) hu,.inr (.inr (.inl
          (by simp [N,h,mul_assoc])))⟩
    · rcases pj with h|h
      · exact ⟨t⁻¹*u,D.mul_mem (D.inv_mem ht) hu,.inr (.inr (.inr
          (by simp [R,h,mul_assoc])))⟩
      · exact ⟨a⁻¹*u,D.mul_mem (D.inv_mem ha) hu,.inr (.inl
          (by simp [M,h,mul_assoc]))⟩)
  simpa only [L,R,one_mul,mul_assoc] using p


end Gillibert.Two.BundlePath
end

section
/-! Any connected abelian lift of a four-cycle, allowing arbitrary bundles
of parallel edges, has a Hamilton path. -/

open scoped Classical
namespace Gillibert.Two.BundlePath

variable {V G I : Type} [Group G] {C H : Subgroup G}
    {Γ : SimpleGraph V} {f : Bool → I → G → V}

structure Cover (Γ : SimpleGraph V) (f : Bool → I → G → V) (C : Subgroup G) : Prop where
  size : Nat.card C*(2*Nat.card I)=Nat.card V
  span : ∀ v, reaches f C 1 v
  apart (b : Bool) (i j : I) (x y : G) : ¬ Γ.Adj (f b i x) (f b j y)
  shift (i j : I) (x y : G) : Γ.Adj (f true i x) (f false j y) →
    ∀ z, Γ.Adj (f true i (x*z)) (f false j (y*z))

theorem Cover.diff (r : Cover Γ f C) (sub : steps Γ f C ⊆ H)
    {i j : I} {x y : G} (hx : x ∈ C) (hy : y ∈ C)
    (e : Γ.Adj (f true i x) (f false j y)) : y*x⁻¹ ∈ H := by
  apply sub
  refine ⟨C.mul_mem hy (C.inv_mem hx),j,i,fun z => ?_⟩
  simpa [mul_assoc] using r.shift i j x y e (x⁻¹*z)

theorem Cover.generate [Finite G] [Finite V] [Finite I] [Nonempty I]
    (r : Cover Γ f C) (hc : Γ.Connected) (sub : steps Γ f C ⊆ H) : C ≤ H := by
  let F : C × Bool × I → V := fun p => f p.2.1 p.2.2 p.1
  have bi : Function.Bijective F := by
    apply (Nat.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by simpa using r.size⟩
    intro v
    obtain ⟨b,i,u,hu,e⟩ := r.span v
    rw [mul_one] at e
    exact ⟨(⟨u,hu⟩,b,i),e.symm⟩
  let ok := fun v : V => ∃ a : C × Bool × I, F a = v ∧ (a.1:G) ∈ H
  have closed (v w : V) (e : Γ.Adj v w) (h : ok v) : ok w := by
    obtain ⟨⟨x,b,i⟩,rfl,hx⟩ := h
    obtain ⟨⟨y,d,j⟩,rfl⟩ := bi.2 w
    refine ⟨(y,d,j),rfl,?_⟩
    change (y:G) ∈ H
    change (x:G) ∈ H at hx
    apply (H.mul_mem_cancel_right (H.inv_mem hx)).mp
    cases b <;> cases d
    · exact (r.apart _ _ _ _ _ e).elim
    · simpa using H.inv_mem (r.diff sub y.2 x.2 e.symm)
    · exact r.diff sub x.2 y.2 e
    · exact (r.apart _ _ _ _ _ e).elim
  let i := Classical.arbitrary I
  have all (v : V) : ok v := by
    have path := hc.preconnected (F (1,false,i)) v
    rw [SimpleGraph.reachable_eq_reflTransGen] at path
    induction path with
    | refl => exact ⟨(1,false,i),rfl,H.one_mem⟩
    | tail _ e ih => exact closed _ _ e ih
  intro u hu
  obtain ⟨p,hp,h⟩ := all (F (⟨u,hu⟩,false,i))
  rw [bi.1 hp] at h
  exact h

theorem square_path [Finite G] [Finite V] [DecidableEq V] [IsMulCommutative C]
    {f : Bool → Bool → G → V} (r : Cover Γ f C) (hc : Γ.Connected)
    {c : G} (mem : c ∈ C) (sq : Square Γ f c) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian :=
  sq.opened.path (Subgroup.zpowers_le.mpr mem) (fun _ _ h => r.generate hc h) r.span
    (by simpa using r.size.le)


end Gillibert.Two.BundlePath
end

section
/-! A semiregular abelian subgroup with two orbits in each part
gives a four-cycle quotient. -/

open scoped Classical
open MulAction
namespace Gillibert.Two.Product.Incidence
open BundlePath

variable {V G : Type} [Group G] [MulAction G V] {P : Subgroup G}
    {Γ : SimpleGraph V} {c : V → Bool}

theorem four_abelian [Finite V] [Finite G] [DecidableEq V] [IsMulCommutative P]
    (h : Incidence G Γ.Adj c) (vt : VT Γ.Adj) (hc : Γ.Connected)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*Nat.card P)
    (size : ∀ a : V, (orbit P a).ncard = Nat.card P) (a : V) :
    ∃ (s t : V) (w : Γ.Walk s t), w.IsHamiltonian := by
  obtain ⟨b,ab⟩ := h.base.out a
  obtain ⟨u,bu,ua⟩ := h.fork vt layer size b a ab.symm
  obtain ⟨v,uv,vb⟩ := h.fork vt layer size u b bu.symm
  obtain ⟨w,aw,wb⟩ := h.fork vt layer size a b ab
  have au : c a = c u := (h.swap ab.symm).trans (h.swap bu).symm
  have bv : c b = c v := (h.swap bu.symm).trans (h.swap uv).symm
  have left := h.split_layer layer size au ua
  have right := h.split_layer layer size bv vb
  obtain ⟨k,kw⟩ := mem_orbit_iff.mp
    ((show w ∈ orbit P b ∪ orbit P v by
      rw [right];exact (h.swap aw).trans (h.swap ab).symm).resolve_left wb)
  let r := fun d i : Bool => if d then (if i then v else b) else (if i then u else a)
  let f := fun d i (x : P) => x • r d i
  have comm (x y : P) : x*y=y*x := Subtype.ext (setLike_mul_comm x.2 y.2)
  have st (z : P) {i j : V} (e : Γ.Adj i j) : Γ.Adj (z • i) (z • j) := h.stable z.1 e
  have col (d i : Bool) (x : P) : c (f d i x) = if d then c b else c a := by
    have e : c (f d i x) = c (r d i) := h.color x.1 _
    rw [e]
    cases d <;> cases i <;> simp [r,au,bv]
  have sq : Square Γ f k := by
    intro i j z
    cases i <;> cases j
    · simpa [f,r,weight] using st z ab
    · have e := st z aw
      rw [← kw,← mul_smul,comm z k] at e
      exact e
    · simpa [f,r,weight] using st z bu.symm
    · simpa [f,r,weight] using st z uv
  have : IsMulCommutative (⊤ : Subgroup P) :=
    ⟨⟨fun x y => Subtype.ext (comm x.1 y.1)⟩⟩
  apply square_path _ hc (Subgroup.mem_top k) sq
  refine ⟨?_,?_,?_,?_⟩
  · have ne : c a ≠ c b := by rw [h.swap ab];cases c a <;> decide
    have both : {x | c x=c a} ∪ {x | c x=c b} = (Set.univ : Set V) := by
      ext x
      simp only [Set.mem_union,Set.mem_ofPred,Set.mem_univ,iff_true]
      rw [h.swap ab]
      cases c a <;> cases c x <;> decide
    have disj : Disjoint {x | c x=c a} {x | c x=c b} :=
      Set.disjoint_left.mpr (fun _ hx hy => ne (Eq.trans (Eq.symm hx) hy))
    have e := Set.ncard_union_eq disj
    rw [both,layer,layer,Set.ncard_univ] at e
    rw [Subgroup.card_top,e,show Nat.card Bool = 2 by simp]
    ring
  · intro x
    have t : x ∈ orbit P a ∪ orbit P u ∨ x ∈ orbit P b ∪ orbit P v := by
      rw [left,right,h.swap ab]
      simp only [Set.mem_ofPred_eq]
      cases c a <;> cases c x <;> decide
    rcases t with (⟨z,rfl⟩|⟨z,rfl⟩)|(⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨false,false,z,Subgroup.mem_top _,by rw [mul_one];rfl⟩
    · exact ⟨false,true,z,Subgroup.mem_top _,by rw [mul_one];rfl⟩
    · exact ⟨true,false,z,Subgroup.mem_top _,by rw [mul_one];rfl⟩
    · exact ⟨true,true,z,Subgroup.mem_top _,by rw [mul_one];rfl⟩
  · intro d i j x y e
    have bad := h.swap e
    rw [col,col] at bad
    exact (show ∀ z : Bool, z ≠ !z by decide) _ bad
  · intro i j x y e z
    unfold f
    rw [comm x z,comm y z,mul_smul,mul_smul]
    exact st z e


end Gillibert.Two.Product.Incidence
end

section
/-! Any common transversal subgroup with an index-two abelian subgroup
suffices in the two-tag case. -/

open scoped Classical
open MulAction OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {K P : Subgroup G} {S : Set G}

theorem path_of_four_orbits [Finite G] [IsMulCommutative P]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u=s ∨ u=t)
    (card : Nat.card (Cycles (s:G)) = 2*Nat.card P)
    (free : ∀ u : S, ∀ x : G, ∀ z ∈ P, point u (x*z) = point u x → z = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let : MulAction G (Vertex G S) := Product.rightAction
  have : Finite (Vertex G S) := finite_vertex
  have h := Product.incidence_of_pair hc s t ne all
  have layers (a : Vertex G S) :
      {v : Vertex G S | decide (v.1 = s) = decide (a.1 = s)}.ncard = 2*Nat.card P := by
    let A := {v : Vertex G S | v.1 = a.1}
    have eq : {v : Vertex G S | decide (v.1 = s) = decide (a.1 = s)} = A := by
      ext v
      change decide (v.1 = s) = decide (a.1 = s) ↔ v.1 = a.1
      rcases all v.1 with h|h <;> rcases all a.1 with k|k <;> simp [h,k,ne,ne.symm]
    let f : Cycles (a.1:G) → A := fun u => ⟨⟨a.1,u⟩,rfl⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G))
        (congrArg Subtype.val h),?_⟩
      rintro ⟨⟨u,v⟩,h⟩
      change u = a.1 at h
      subst u
      exact ⟨v,rfl⟩
    rw [eq,← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),
      ← General.equal_classes vt s a.1,card]
  have size (a : Vertex G S) : (orbit P a).ncard = Nat.card P := by
    have bot : stabilizer P a = ⊥ := by
      apply bot_unique
      intro g hg
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      obtain ⟨x,hx⟩ := pt_covers a
      have e : point a.1 (x*(g:G)⁻¹) = point a.1 x :=
        (congrArg (g • ·) hx).trans ((show g • a = a from hg).trans hx.symm)
      exact inv_eq_one.mp (free _ _ _ (P.inv_mem g.2) e)
    rw [Layer.orbit_card,bot,Subgroup.index_bot]
  exact h.four_abelian (Product.vt_of_graph vt) hc layers size (point s 1)

theorem path_of_index_two_transversal [Finite G] [IsMulCommutative P]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u=s ∨ u=t)
    (tr : Core.Transversal S K) (pk : P ≤ K) (card : Nat.card K = 2*Nat.card P) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have ct : Nat.card (Cycles (s:G))=Nat.card K := by
    let f : K → Cycles (s:G) := fun x => Quotient.mk _ x.val
    have bij : Function.Bijective f := by
      constructor
      · intro x y e
        exact Subtype.ext (tr.unique s x.2 y.2 (congrArg (Sigma.mk s) e))
      · intro v
        obtain ⟨x,rfl⟩ := Quotient.exists_rep v
        obtain ⟨y,hy,e⟩ := tr.cover s x
        exact ⟨⟨y,hy⟩,sigma_mk_injective (β := fun u : S => Cycles (u:G)) e⟩
    exact (Nat.card_eq_of_bijective f bij).symm
  apply path_of_four_orbits hc vt s t ne all (ct.trans card)
  intro u x z hz e
  obtain ⟨y,hy,h⟩ := tr.cover u x
  have eq : point u (y*z) = point u (x*z) := by
    rw [pt_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact (pt_eq _ _ _).mp h
  exact mul_eq_left.mp (tr.unique u (K.mul_mem hy (pk hz)) hy (eq.trans (e.trans h.symm)))


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1.H2 := by
  intro G grp fin S hc vt s t ne all eq disj cyc
  rcases cyc with cyc|⟨P,abel,size,free⟩
  · exact Two.path_of_cyclic_derived hc vt s t ne all eq disj cyc
  · apply Two.path_of_four_orbits hc vt s t ne all size
    intro u x z hz e
    exact free u x z hz (sigma_mk_injective (β := fun u : S => Cycles (u:G)) e)
end
