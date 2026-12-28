import OMAStatements.S_neural_code_convexity_decidable

-- Credit: @holy-liu
-- Neural-code convexity in unrestricted finite dimension is not computably enumerable.
-- The six-line argument and the calibration use ideas of I. D'Ambrosio,
-- Hexagon 2612.05265v1. The proofs of the required geometric lemmas are included.
-- The last step reduces the complement of the halting problem to a search
-- over finite exact codes. The upstream definitions are imported unchanged.

/-! ## GridCone -/
section
/-!
# Open cones for the word construction

Homogenization, addition of a vector from the closure, and the two
successive zero tests effecting a coordinate update.
-/

namespace GridCode
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure OpenCone (A : Set E) : Prop where
  op : IsOpen A
  add : ∀ {x y}, x ∈ A → y ∈ A → x + y ∈ A
  mul : ∀ {x : E} {r : ℝ}, x ∈ A → 0 < r → r • x ∈ A

def hom (A : Set E) : Set (E × ℝ) :=
  {p | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ A}

theorem mk_hom {A : Set E} (x : E) : (x, (1 : ℝ)) ∈ hom A ↔ x ∈ A := by
  simp [hom]

theorem cone_hom {A : Set E} (op : IsOpen A) (cv : Convex ℝ A) :
    OpenCone (hom A) where
  op := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,ha⟩
    have hd : ContinuousAt (fun y : E × ℝ => y.2⁻¹ • y.1) x :=
      (continuous_snd.continuousAt.inv₀ hx.ne').smul continuous_fst.continuousAt
    have hp : ∀ᶠ y : E × ℝ in 𝓝 x, 0 < y.2 :=
      (continuous_snd.tendsto x).eventually (lt_mem_nhds hx)
    exact Filter.inter_mem hp (hd (op.mem_nhds ha))
  add := by
    rintro ⟨x,r⟩ ⟨y,s⟩ ⟨(hr : 0 < r),(hx : r⁻¹ • x ∈ A)⟩
      ⟨(hs : 0 < s),(hy : s⁻¹ • y ∈ A)⟩
    have h := add_pos hr hs
    refine ⟨h,?_⟩
    have t := cv hx hy (div_nonneg hr.le h.le) (div_nonneg hs.le h.le)
      (show r / (r+s) + s / (r+s) = 1 by rw [← add_div, div_self h.ne'])
    rw [smul_smul, smul_smul, show r/(r+s) * r⁻¹ = (r+s)⁻¹ by field_simp,
      show s/(r+s) * s⁻¹ = (r+s)⁻¹ by field_simp, ← smul_add] at t
    exact t
  mul := by
    rintro ⟨x,r⟩ s ⟨(hr : 0 < r),(hx : r⁻¹ • x ∈ A)⟩ hs
    refine ⟨mul_pos hs hr,?_⟩
    change (s*r)⁻¹ • s • x ∈ A
    rwa [smul_smul, show (s*r)⁻¹*s = r⁻¹ by field_simp]

theorem OpenCone.add_closure {A : Set E} (c : OpenCone A)
    {x y : E} (hx : x ∈ A) (hy : y ∈ closure A) : x+y ∈ A := by
  have op : IsOpen ((fun p : E => x+y-p) ⁻¹' A) :=
    c.op.preimage (by fun_prop)
  have t : y ∈ (fun p : E => x+y-p) ⁻¹' A := by simpa using hx
  obtain ⟨z,hz,hza⟩ := mem_closure_iff.mp hy _ op t
  change x+y-z ∈ A at hz
  simpa using c.add hz hza

theorem OpenCone.inc {A : Set E} (c : OpenCone A)
    {x y : E} {r : ℝ} (hx : x ∈ A) (hy : y ∈ closure A)
    (hr : 0 ≤ r) : x+r • y ∈ A := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,hx]
  apply c.add_closure hx
  have cont : Continuous (fun p : E => r • p) := by fun_prop
  exact (show Set.MapsTo (fun p : E => r • p) A A from fun _ hu => c.mul hu h).closure cont hy

/-- The actual coordinates of a homogenized realization. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E →ₗ[ℝ] ℝ
  y : E →ₗ[ℝ] ℝ
  w : E →ₗ[ℝ] ℝ
  z : E →ₗ[ℝ] ℝ
  a : E
  bx : E
  byy : E
  bw : E
  za : z a = 1
  xa : x a = 0
  ya : y a = 0
  wa : w a = 0
  zbx : z bx = -1
  xbx : x bx = 1
  ybx : y bx = 0
  wbx : w bx = 0
  zby : z byy = -1
  xby : x byy = 0
  yby : y byy = 1
  wby : w byy = 0
  zbw : z bw = -1
  xbw : x bw = 0
  ybw : y bw = 0
  wbw : w bw = 1

namespace Frame
def vx (f : Frame E) := f.a + f.bx
def vy (f : Frame E) := f.a + f.byy
def vw (f : Frame E) := f.a + f.bw
variable (f : Frame E)
@[simp] theorem x_vx : f.x f.vx = 1 := by simp [vx,f.xa,f.xbx]
@[simp] theorem y_vx : f.y f.vx = 0 := by simp [vx,f.ya,f.ybx]
@[simp] theorem w_vx : f.w f.vx = 0 := by simp [vx,f.wa,f.wbx]
@[simp] theorem z_vx : f.z f.vx = 0 := by simp [vx,f.za,f.zbx]
@[simp] theorem x_vy : f.x f.vy = 0 := by simp [vy,f.xa,f.xby]
@[simp] theorem y_vy : f.y f.vy = 1 := by simp [vy,f.ya,f.yby]
@[simp] theorem w_vy : f.w f.vy = 0 := by simp [vy,f.wa,f.wby]
@[simp] theorem z_vy : f.z f.vy = 0 := by simp [vy,f.za,f.zby]
@[simp] theorem x_vw : f.x f.vw = 0 := by simp [vw,f.xa,f.xbw]
@[simp] theorem y_vw : f.y f.vw = 0 := by simp [vw,f.ya,f.ybw]
@[simp] theorem w_vw : f.w f.vw = 1 := by simp [vw,f.wa,f.wbw]
@[simp] theorem z_vw : f.z f.vw = 0 := by simp [vw,f.za,f.zbw]
end Frame

/-- A pair of implications on two zero slices, with the prescribed centers. -/
structure Pass (f : Frame E) (A B : Set E) (b : E) (L : ℝ → ℝ → ℝ → ℝ) where
  middle : Set E
  src : OpenCone A
  mid : OpenCone middle
  sourceCenter : f.a ∈ closure A
  targetCenter : b ∈ closure middle
  first : ∀ p ∈ A, f.z p = L (f.x p) (f.y p) (f.w p) → p ∈ middle
  second : ∀ p ∈ middle, f.z p = 0 → p ∈ B

theorem Pass.run {f : Frame E} {A B : Set E} {b : E} {L : ℝ → ℝ → ℝ → ℝ}
    (e : Pass f A B b L) (hb : f.z b = -1) {p : E} {t : ℝ}
    (hp : p ∈ A) (hz : f.z p = 0) (ht : 0 ≤ t)
    (hc : t = L (f.x p) (f.y p) (f.w p)) :
    p + t • (f.a + b) ∈ B := by
  have h1 : p + t • f.a ∈ e.middle := by
    apply e.first _ (e.src.inc hp e.sourceCenter ht)
    simp [f.za,f.xa,f.ya,f.wa,hz,hc]
  rw [smul_add,← add_assoc]
  apply e.second _ (e.mid.inc h1 e.targetCenter ht)
  simp [hb,f.za,hz]
end GridCode
end

/-! ## GridTrace -/
section
/-!
# Arithmetic along the homogeneous parabola

The same three displacement vectors work for every step.
Both orders of the two dilations give literally the same point.
-/
namespace GridCode
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Seed (f : Frame E) (G : Set E) where
  p : E
  start : p ∈ G
  x : f.x p = 1
  y : f.y p = 1
  w : f.w p = 1
  z : f.z p = 0

namespace Seed
variable {f : Frame E} {G : Set E} (s : Seed f G)

def X (n : ℝ) := s.p + (n-1) • f.vx + (n^2-1) • f.vy
@[simp] theorem xX (n : ℝ) : f.x (s.X n) = n := by simp [X,s.x]
@[simp] theorem yX (n : ℝ) : f.y (s.X n) = n^2 := by simp [X,s.y]
@[simp] theorem wX (n : ℝ) : f.w (s.X n) = 1 := by simp [X,s.w]
@[simp] theorem zX (n : ℝ) : f.z (s.X n) = 0 := by simp [X,s.z]
@[simp] theorem X1 : s.X 1 = s.p := by simp [X]

theorem translation {M : Set E} (fy : Pass f G M f.byy (fun x _ w => 2*x+w))
    (fx : Pass f M G f.bx (fun _ _ w => w))
    (n : ℝ) (hn : 0 ≤ n) (hp : s.X n ∈ G) : s.X (n+1) ∈ G := by
  have h1 := fy.run f.zby hp (s.zX n) (show 0 ≤ 2*n+1 by positivity) (by simp)
  rw [← Frame.vy] at h1
  have h2 := fx.run f.zbx h1 (by simp) (show (0:ℝ) ≤ 1 by norm_num) (by simp)
  rw [show s.X (n+1) = s.X n + (2*n+1) • (f.a + f.byy) + (1:ℝ) • (f.a + f.bx) by
    unfold X Frame.vx Frame.vy; module]
  exact h2

theorem walk {M : Set E} (fy : Pass f G M f.byy (fun x _ w => 2*x+w))
    (fx : Pass f M G f.bx (fun _ _ w => w))
    (n : ℕ) (hn : 0 < n) : s.X n ∈ G := by
  induction n, hn using Nat.le_induction with
  | base => simpa using s.start
  | succ n _ ih =>
    rw [Nat.cast_succ]
    exact s.translation fy fx n (by positivity) ih

theorem dilation {A M P : Set E} {k : ℝ}
    (fy : Pass f A M f.byy (fun _ y _ => (k^2-1)*y))
    (fx : Pass f M P f.bx (fun x _ _ => (k-1)*x))
    (hk : 1 ≤ k) (n : ℝ) (hn : 0 ≤ n) (hp : s.X n ∈ A) :
    s.X (k*n) ∈ P := by
  have h1 := fy.run f.zby hp (s.zX n)
    (mul_nonneg (show 0 ≤ k^2-1 by nlinarith) (sq_nonneg n)) (by simp)
  rw [← Frame.vy] at h1
  have h2 := fx.run f.zbx h1 (by simp)
    (mul_nonneg (sub_nonneg.mpr hk) hn) (by simp)
  rw [show s.X (k*n) = s.X n + ((k^2-1)*n^2) • (f.a + f.byy) +
      ((k-1)*n) • (f.a + f.bx) by
    unfold X Frame.vx Frame.vy; module]
  exact h2

theorem limit : Tendsto (fun n : ℕ => ((1 : ℝ) / n)^2 • s.X n) atTop (𝓝 f.vy) := by
  have tr := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have tp := ((tr.pow 2).smul (tendsto_const_nhds (x := s.p))).add
    (((tr.sub (tr.pow 2)).smul (tendsto_const_nhds (x := f.vx))).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (tr.pow 2)).smul
      (tendsto_const_nhds (x := f.vy))))
  have e : (fun n : ℕ => ((1 : ℝ) / n)^2 • s.X n) =ᶠ[atTop]
      fun n => ((1 : ℝ) / n)^2 • s.p + (((1 : ℝ)/n-((1 : ℝ)/n)^2) • f.vx +
        (1-((1 : ℝ)/n)^2) • f.vy) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h : (n : ℝ) ≠ 0 := by positivity
    simp only [X, smul_add, smul_smul, add_assoc]
    rw [show ((1 : ℝ)/n)^2*((n : ℝ)-1)=1/(n : ℝ)-(1/(n : ℝ))^2 by field_simp,
      show ((1 : ℝ)/n)^2*((n : ℝ)^2-1)=1-(1/(n : ℝ))^2 by field_simp]
  apply Tendsto.congr' e.symm
  simpa using tp

theorem tail {H : Set E} (hc : OpenCone H) (hv : f.vy ∈ H) :
    ∀ᶠ n : ℕ in atTop, s.X n ∈ H := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), s.limit.eventually (hc.op.mem_nhds hv)] with n hn hx
  have nz : ((1 : ℝ) / n)^2 ≠ 0 := by positivity
  have ht := hc.mul hx (show 0 < (((1 : ℝ) / n)^2)⁻¹ by positivity)
  change (((1 : ℝ) / n)^2)⁻¹ • ((1 : ℝ) / n)^2 • s.X n ∈ H at ht
  rwa [inv_smul_smul₀ nz] at ht

end Seed

end GridCode
end

/-! ## GridPull -/
section
/-! # The inverse updates exclude the exceptional label on the selected grid. -/

namespace GridCode
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Frame E} {B : Set E}

structure Back (f : Frame E) (B : Set E) (k : ℝ) where
  mid : Set E
  fx : Pass f B mid f.bx (fun x _ _ => (k-1)*x)
  fw : Pass f mid B f.bw (fun _ _ w => (k^2-1)*w)

theorem Back.push {k : ℝ} (b : Back f B k)
    (hk : 1 ≤ k) {n r : ℝ} (hn : 0 ≤ n) (hr : 0 < r)
    {p : E} (hp : p ∈ B)
    (hx : f.x p = r*(k*n)) (hy : f.y p = r*(k*n)^2) (hw : f.w p = r) (hz : f.z p = 0) :
    ∃ q ∈ B, f.x q = (r*k^2)*n ∧ f.y q = (r*k^2)*n^2 ∧ f.w q = r*k^2 ∧ f.z q = 0 := by
  have kp : 0 < k := by linarith
  have h1 := b.fx.run f.zbx hp hz
    (mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ r*(k*n) by positivity)) (by rw [hx])
  rw [← Frame.vx] at h1
  have h2 := b.fw.run f.zbw h1 (by simp [hz])
    (mul_nonneg (show (0 : ℝ) ≤ k^2-1 by nlinarith) hr.le) (by simp [hw])
  rw [← Frame.vw] at h2
  exact ⟨_,h2,by simp [hx];ring, by simp [hy];ring,by simp [hw];ring,by simp [hz]⟩

def Avoid (f : Frame E) (B : Set E) (n : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ p ∈ B, f.x p = r*n → f.y p = r*n^2 → f.w p = r → f.z p = 0 → False

theorem Avoid.step {k n : ℝ} (hn : 0 ≤ n) (hk : 1 ≤ k)
    (b : Back f B k) (h : Avoid f B n) : Avoid f B (k*n) := by
  intro r hr p hp hx hy hw hz
  obtain ⟨q,hq,ax,ay,aw,az⟩ := b.push hk hn hr hp hx hy hw hz
  have : 0 < k := by linarith
  exact h (r*k^2) (by positivity) q hq ax ay aw az

theorem Avoid.grid
    (side : ∀ p ∈ B, 0 < f.y p + f.w p - 2 * f.x p)
    (b2 : Back f B 2) (b3 : Back f B 3) (i j : ℕ) :
    Avoid f B (2^i * 3^j) := by
  induction i with
  | zero =>
    simp only [pow_zero,one_mul]
    induction j with
    | zero =>
      rw [pow_zero]
      intro r _ p hp hx hy hw _
      have t := side p hp
      rw [hy,hw,hx] at t
      linarith
    | succ j ih =>
      rw [pow_succ']
      exact Avoid.step (by positivity) (by norm_num) b3 ih
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact Avoid.step (by positivity) (by norm_num) b2 ih

end GridCode
end

/-! ## GridTile -/
section
/-!
# Tiling extraction from the calibrated implications

The input consists of open cone states, a common frame, the seed, and
the precise zero-slice rules. The result includes the finite exception test.
-/
namespace GridCode
open Set Filter Topology
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Instance (T : Type*) where
  I : Set T
  J : Set T
  east : T → T → Prop
  north : T → T → Prop

structure Tiling (r : Instance T) where
  c : ℕ → ℕ → T
  origin : c 0 0 ∈ r.I
  east : ∀ i j, r.east (c i j) (c (i+1) j)
  north : ∀ i j, r.north (c i j) (c i (j+1))
  exceptions : {p : ℕ × ℕ | c p.1 p.2 ∈ r.J}.Finite

structure Forward (f : Frame E) (A P : Set E) (k : ℝ) where
  mid : Set E
  fy : Pass f A mid f.byy (fun _ y _ => (k^2-1)*y)
  fx : Pass f mid P f.bx (fun x _ _ => (k-1)*x)

structure Extract (f : Frame E) (r : Instance T) where
  G : Set E
  M : Set E
  B : Set E
  H : Set E
  C : T → Set E
  P : T → Set E
  Q : T → Set E
  s : Seed f G
  plusY : Pass f G M f.byy (fun x _ w => 2*x+w)
  plusX : Pass f M G f.bx (fun _ _ w => w)
  de : ∀ a, Forward f (C a) (P a) 2
  dn : ∀ a, Forward f (C a) (Q a) 3
  b2 : Back f B 2
  b3 : Back f B 3
  side : ∀ p ∈ B, 0 < f.y p + f.w p - 2 * f.x p
  choose : ∀ p ∈ G, f.z p = 0 → p ∉ B → ∃! a, p ∈ C a
  test : ∀ p ∈ G, f.z p = 0 → p ∉ B → ∀ a, p ∈ C a →
    (f.x p = f.w p → f.y p = f.w p → a ∈ r.I) ∧
    (∀ b, p ∈ P b → r.east b a) ∧ (∀ b, p ∈ Q b → r.north b a) ∧
    (p ∈ H → a ∉ r.J)
  openH : OpenCone H
  axis : f.vy ∈ H

def ind (i j : ℕ) := 2^i * 3^j
theorem ind_pos (i j : ℕ) : 0 < ind i j := by unfold ind; positivity

@[simp] theorem ind_cast (i j : ℕ) : (ind i j : ℝ) = 2^i * 3^j := by unfold ind; norm_cast

@[simp] theorem ind_east (i j : ℕ) : ind (i+1) j = 2*ind i j := by
  simp [ind,pow_succ',mul_assoc]
@[simp] theorem ind_north (i j : ℕ) : ind i (j+1) = 3*ind i j := by
  simp [ind,pow_succ',mul_left_comm]

theorem ind_bound (i j : ℕ) : i < ind i j ∧ j < ind i j := by
  have a : i < 2^i := Nat.lt_two_pow_self
  have b : j < 3^j := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) j)
  exact ⟨lt_of_lt_of_le a (Nat.le_mul_of_pos_right _ (by positivity)),
    lt_of_lt_of_le b (Nat.le_mul_of_pos_left _ (by positivity))⟩

variable {f : Frame E} {r : Instance T}

namespace Extract

variable (e : Extract f r)
def site (i j : ℕ) : E := e.s.X (ind i j)
theorem inside (i j : ℕ) : e.site i j ∈ e.G :=
  e.s.walk e.plusY e.plusX _ (ind_pos i j)
theorem outside (i j : ℕ) : e.site i j ∉ e.B := by
  intro hb
  apply Avoid.grid e.side e.b2 e.b3 i j 1 one_pos (e.site i j) hb <;> simp [site]

theorem pick (i j : ℕ) : ∃! a, e.site i j ∈ e.C a :=
  e.choose _ (e.inside i j) (e.s.zX _) (e.outside i j)

noncomputable def tile (i j : ℕ) : T := Classical.choose (e.pick i j)
theorem carries (i j : ℕ) : e.site i j ∈ e.C (e.tile i j) :=
  (Classical.choose_spec (e.pick i j)).1

theorem here (i j : ℕ) :
    (f.x (e.site i j) = f.w (e.site i j) → f.y (e.site i j) = f.w (e.site i j) →
       e.tile i j ∈ r.I) ∧
    (∀ b, e.site i j ∈ e.P b → r.east b (e.tile i j)) ∧
    (∀ b, e.site i j ∈ e.Q b → r.north b (e.tile i j)) ∧
    (e.site i j ∈ e.H → e.tile i j ∉ r.J) :=
  e.test _ (e.inside i j) (e.s.zX _) (e.outside i j) _ (e.carries i j)

noncomputable def tiling : Tiling r where
  c := e.tile
  origin := (e.here 0 0).1 (by simp [site,e.s.x,e.s.w]) (by simp [site,e.s.y,e.s.w])
  east i j := by
    apply (e.here (i+1) j).2.1
    have a := e.de (e.tile i j)
    have h := e.s.dilation a.fy a.fx (by norm_num) (ind i j)
      (by positivity) (e.carries i j)
    unfold site
    rw [ind_east,Nat.cast_mul,Nat.cast_ofNat]
    exact h
  north i j := by
    apply (e.here i (j+1)).2.2.1
    have a := e.dn (e.tile i j)
    have h := e.s.dilation a.fy a.fx (by norm_num) (ind i j)
      (by positivity) (e.carries i j)
    unfold site
    rw [ind_north,Nat.cast_mul,Nat.cast_ofNat]
    exact h
  exceptions := by
    obtain ⟨N,hn⟩ := eventually_atTop.1 (e.s.tail e.openH e.axis)
    apply ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset
    rintro ⟨i,j⟩ (hij : e.tile i j ∈ r.J)
    have lt : ind i j < N := by
      by_contra! h
      exact (e.here i j).2.2.2 (hn _ h) hij
    exact ⟨(ind_bound i j).1.trans lt,(ind_bound i j).2.trans lt⟩

end Extract
end GridCode
end

/-! ## GridModel -/
section
/-!
# Convex interpolation on normalized coordinates

The linear function 'chord n' joins consecutive integer points on y=x^2.
The other cuts are raised tangent lines. The open conditions include all
boundary cases required by the exact-word test.
-/
namespace GridCode.Model
open Set Filter Topology

noncomputable def chord (n : ℕ) (x : ℝ) := (2*(n:ℝ)+1)*x-(n:ℝ)*(n+1)-1/100
noncomputable def tangent (n : ℕ) (x : ℝ) := 2*(n:ℝ)*x-(n:ℝ)^2+1/10
def Carrier (x y : ℝ) : Prop := 1/2 < x ∧ ∀ n : ℕ, chord n x < y
def Exceptional (x y : ℝ) : Prop := 0 < x ∧ x^2 < y

variable {T : Type*}
def Color (a : ℕ → T) (s : T) (x y : ℝ) : Prop :=
  Carrier x y ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ s → tangent n x < y

theorem seed : Carrier 1 1 := by
  refine ⟨by norm_num,?_⟩
  rintro (_|n) <;> simp only [chord,Nat.cast_succ,Nat.cast_zero] <;> nlinarith

theorem pos {x y} (h : Carrier x y) : 0 < x ∧ 0 < y := by
  have hp := h.2 0
  simp [chord] at hp
  constructor <;> linarith [h.1]

theorem translate {x y} (h : Carrier x y) : Carrier (x+1) (y+2*x+1) := by
  refine ⟨by linarith [h.1],?_⟩
  rintro (_|n)
  · have := (pos h).2
    simp [chord]
    linarith [h.1]
  · have t := h.2 n
    simp only [chord,Nat.cast_succ] at *
    linarith

theorem reroute {x y k : ℝ} (hx : Exceptional x y) (hk : 0 < k) :
    Exceptional (x/k) (y/k^2) :=
  ⟨div_pos hx.1 hk, by rw [div_pow]; exact div_lt_div_of_pos_right hx.2 (sq_pos_of_pos hk)⟩

theorem exclude {x y} (h : Exceptional x y) : 0 < y + 1 - 2*x := by
  nlinarith [sq_nonneg (x-1),h.2]

theorem bow {x y : ℝ} (h : Carrier x y) (e : ¬ Exceptional x y) :
    ∃ n : ℕ, 1 ≤ n ∧ |x-(n:ℝ)| < 1/50 ∧ x^2-1/100 < y ∧ y ≤ x^2 := by
  have hx := (pos h).1
  have hy : y ≤ x^2 := le_of_not_gt (fun u => e ⟨hx,u⟩)
  let n := ⌊x⌋₊
  have hn : (n:ℝ) ≤ x := Nat.floor_le hx.le
  have hj : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hp := h.2 n
  rw [chord] at hp
  have lo : x^2-1/100 < y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hj.le)]
  by_cases mid : x ≤ (n:ℝ)+1/2
  · have near : x-(n:ℝ) < 1/50 := by
      by_contra! ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr mid),ht]
    refine ⟨n,?_,by rw [abs_of_nonneg (sub_nonneg.mpr hn)];exact near,lo,hy⟩
    by_contra! h0
    rw [show n = 0 by omega,Nat.cast_zero] at mid
    linarith [h.1]
  · have near : (n:ℝ)+1-x < 1/50 := by
      by_contra! ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge mid)),ht]
    refine ⟨n+1,by omega,?_,lo,hy⟩
    rw [Nat.cast_succ,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hj.le)]
    exact near

theorem gap {x y : ℝ} {m n : ℕ}
    (near : |x-(n:ℝ)| < 1/50) (lo : x^2-1/100 < y) (hi : y ≤ x^2) :
    tangent m x < y ↔ m ≠ n := by
  rcases abs_lt.mp near with ⟨ha,hb⟩
  unfold tangent
  constructor
  · rintro h rfl
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  · intro h
    rcases lt_or_gt_of_ne h with hm | hm
    · have q : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hm
      have p : 49/50 < x - (m:ℝ) := by linarith
      nlinarith [mul_pos (sub_pos.mpr p) (show 0 < x-(m:ℝ)+49/50 by linarith)]
    · have q : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hm
      have p : 49/50 < (m:ℝ) - x := by linarith
      nlinarith [mul_pos (sub_pos.mpr p) (show 0 < (m:ℝ)-x+49/50 by linarith)]

theorem one_color (a : ℕ → T) {x y : ℝ}
    (h : Carrier x y) (e : ¬ Exceptional x y) :
    ∃ n : ℕ, 1 ≤ n ∧ |x-(n:ℝ)| < 1/50 ∧
      ∀ s : T, Color a s x y ↔ s = a n := by
  obtain ⟨n,hn,b,l,t⟩ := bow h e
  refine ⟨n,hn,b,fun s => ⟨?_,?_⟩⟩
  · intro u
    by_contra c
    exact ((gap b l t).mp (u.2 n hn (Ne.symm c))) rfl
  · rintro rfl
    exact ⟨h,fun _ _ q => (gap b l t).mpr (fun hmn => q (congrArg a hmn))⟩

theorem relay {a : ℕ → T} {R : T → T → Prop} {x y : ℝ} {k : ℕ}
    (hk : k = 2 ∨ k = 3) (edge : ∀ n, 1 ≤ n → R (a n) (a (k*n)))
    {b c : T} (h : Color a c x y) (e : ¬ Exceptional x y)
    (v : Color a b (x/k) (y/(k:ℝ)^2)) : R b c := by
  have kp : (0 : ℝ) < k := by rcases hk with rfl|rfl <;> norm_num
  obtain ⟨n,_,hn,Hn⟩ := one_color a h.1 e
  have eb : ¬ Exceptional (x/k) (y/(k:ℝ)^2) := by
    intro p
    have hl := p.2
    rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos kp)] at hl
    exact e ⟨(pos h.1).1,hl⟩
  obtain ⟨m,hm,near,Hm⟩ := one_color a v.1 eb
  have key : n = k*m := by
    rcases abs_lt.mp hn with ⟨u,l⟩
    rcases abs_lt.mp near with ⟨q,t⟩
    rw [lt_sub_iff_add_lt, lt_div_iff₀ kp] at q
    rw [sub_lt_iff_lt_add, div_lt_iff₀ kp] at t
    have kl : (k:ℝ) ≤ 3 := by rcases hk with rfl|rfl <;> norm_num
    by_contra ne
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · have p : (n:ℝ)+1 ≤ ↑(k*m) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      nlinarith
    · have p : (↑(k*m):ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      nlinarith
  rw [(Hm b).mp v,(Hn c).mp h,key]
  exact edge m hm

end GridCode.Model
end

/-! ## GridOpen -/
section
/-! # Openness and convexity of the normalized source regions. -/

namespace GridCode.Model
open Set Filter Topology

variable {T : Type*}

private theorem locally {P : ℕ → ℝ × ℝ → Prop}
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2)
    (h : ∀ n, ∀ᶠ u in 𝓝 p, P n u)
    (large : ∀ (n : ℕ) (u : ℝ × ℝ), 0 < u.1 → 0 < u.2 → 2*u.1+3 < (n:ℝ) → P n u) :
    ∀ᶠ u in 𝓝 p, ∀ n, P n u := by
  obtain ⟨N,lt⟩ := exists_nat_gt (2*p.1+3)
  have r : ∀ᶠ u in 𝓝 p, 2*u.1+3 < (N:ℝ) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds lt
  have a : ∀ᶠ u in 𝓝 p, 0 < u.1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hp
  have b : ∀ᶠ u in 𝓝 p, 0 < u.2 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hq
  have fin : ∀ᶠ u in 𝓝 p, ∀ n ∈ Set.Iio N, P n u :=
    (eventually_all_finite (Set.finite_Iio N)).mpr fun i _ => h i
  filter_upwards [a,b,r,fin] with u hu hv hl hf n
  rcases lt_or_ge n N with l|l
  · exact hf n l
  exact large n u hu hv (hl.trans_le (by exact_mod_cast l))

theorem openG : IsOpen {p : ℝ × ℝ | Carrier p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hx,hy⟩ := pos hp
  have a : ∀ᶠ u in 𝓝 p, 1/2 < u.1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hp.1
  refine a.and (locally (P:=fun n u => chord n u.1 < u.2) hx hy ?_ ?_)
  · intro n
    exact (isOpen_lt (f := fun u : ℝ × ℝ => chord n u.1)
      (g := fun u => u.2) (by unfold chord;fun_prop) continuous_snd).mem_nhds (hp.2 n)
  · intro n u hu hv h
    unfold chord
    nlinarith [mul_pos (show 0 < (n:ℝ) by linarith)
      (show 0 < (n:ℝ)-(2*u.1+3) by linarith)]

theorem openColor (a : ℕ → T) (s : T) : IsOpen {p : ℝ × ℝ | Color a s p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hx,hy⟩ := pos hp.1
  refine Filter.inter_mem (openG.mem_nhds hp.1)
    (locally (P:=fun n u => 1 ≤ n → a n ≠ s → tangent n u.1 < u.2) hx hy ?_ ?_)
  · intro n
    by_cases hn : 1 ≤ n ∧ a n ≠ s
    · have q : ∀ᶠ u in 𝓝 p, tangent n u.1 < u.2 :=
        (isOpen_lt (by unfold tangent;fun_prop) (by fun_prop)).mem_nhds
          (hp.2 n hn.1 hn.2)
      exact q.mono (fun _ h _ _ => h)
    exact Eventually.of_forall (fun _ g h => (hn ⟨g,h⟩).elim)
  · intro n u hu hv h _ _
    unfold tangent
    nlinarith [mul_pos (show 0 < (n:ℝ) by linarith)
      (show 0 < (n:ℝ)-(2*u.1+3) by linarith)]

theorem openE : IsOpen {p : ℝ × ℝ | Exceptional p.1 p.2} :=
  (isOpen_lt (f:=fun _ : ℝ × ℝ => (0:ℝ)) (g:=Prod.fst)
    continuous_const continuous_fst).inter
    (isOpen_lt (f:=fun p : ℝ × ℝ => p.1^2) (g:=Prod.snd) (by fun_prop) continuous_snd)

private theorem avg {a b u v s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : a+b = 1) (h : u < v) (g : s < t) :
    a*u + b*s < a*v + b*t := by
  rcases ha.eq_or_lt with w|w
  · have := mul_lt_mul_of_pos_left g (show 0 < b by linarith)
    rwa [← w,zero_mul,zero_mul,zero_add,zero_add]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h w) (mul_le_mul_of_nonneg_left g.le hb)

theorem convexG : Convex ℝ {p : ℝ × ℝ | Carrier p.1 p.2} := by
  rintro ⟨x,y⟩ hx ⟨r,s⟩ hr a b ha hb e
  change Carrier (a*x+b*r) (a*y+b*s)
  constructor
  · have h := avg ha hb e hx.1 hr.1
    change a*(1/2)+b*(1/2) < a*x+b*r at h
    rwa [← add_mul,e,one_mul] at h
  intro n
  have h := avg ha hb e (hx.2 n) (hr.2 n)
  change a*chord n x + b*chord n r < a*y+b*s at h
  unfold chord at *
  linarith only [h,congrArg (fun t : ℝ => t*((n:ℝ)*(n+1)+1/100)) e]

theorem convexColor (t : ℕ → T) (c : T) :
    Convex ℝ {p : ℝ × ℝ | Color t c p.1 p.2} := by
  rintro ⟨x,y⟩ hx ⟨r,s⟩ hr a b ha hb e
  change Color t c (a*x+b*r) (a*y+b*s)
  refine ⟨convexG (x:=(x,y)) (y:=(r,s)) hx.1 hr.1 ha hb e,?_⟩
  intro n hn q
  have h := avg ha hb e (hx.2 n hn q) (hr.2 n hn q)
  change a*tangent n x + b*tangent n r < a*y+b*s at h
  unfold tangent at *
  linarith only [h,congrArg (fun u : ℝ => u*((n:ℝ)^2-1/10)) e]

theorem convexE : Convex ℝ {p : ℝ × ℝ | Exceptional p.1 p.2} := by
  rintro ⟨x,y⟩ hx ⟨r,s⟩ hr a b ha hb e
  change Exceptional (a*x+b*r) (a*y+b*s)
  constructor
  · have h := avg ha hb e hx.1 hr.1
    simpa using h
  have h := avg ha hb e hx.2 hr.2
  change a*x^2+b*r^2 < a*y+b*s at h
  linarith only [h, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-r)),
    congrArg (fun t : ℝ => t*(a*x^2+b*r^2)) e]

end GridCode.Model
end

/-! ## PenBase -/
section
/-!
# A six-line certificate for a pencil

The planar proof uses the two endpoints of a diameter of the zero sets on
six compact chords. A sign region contains one selected ray together
with suitable rays of any two other lines of equal index parity.
-/
namespace GridCode.Pen
open Set

abbrev I := Fin 6

def Same (j k : I) : Prop := j.val % 2 = k.val % 2
instance (j k : I) : Decidable (Same j k) := inferInstanceAs (Decidable (j.val % 2 = k.val % 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem on_segment {x y p : E} {f : E →ₗ[ℝ] ℝ} (hx : f x = 0) (hy : f y = 0)
    (hp : p ∈ segment ℝ x y) : f p = 0 := by
  obtain ⟨a,b,_,_,_,rfl⟩ := hp
  simp [hx,hy]

theorem crossing {x y : E} (f : E →ₗ[ℝ] ℝ) (h : f x * f y < 0) :
    ∃ p ∈ segment ℝ x y, f p = 0 := by
  have hh : f y - f x ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at h; nlinarith [sq_nonneg (f x)])
  refine ⟨(f y / (f y - f x)) • x + (-f x / (f y - f x)) • y, ?_, ?_⟩
  · refine ⟨_,_,?_,?_,?_,rfl⟩
    · rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
      · exact div_nonneg_of_nonpos b.le (by linarith)
      · exact div_nonneg b.le (by linarith)
    · rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    · field_simp
      ring
  · simp only [map_add,map_smul,smul_eq_mul]
    field_simp
    ring

theorem toward {x y p : E} {f : E →ₗ[ℝ] ℝ}
    (hx : f x = 0) (hy : f y ≠ 0) (hp : p ∈ segment ℝ x y) (ne : p ≠ x) :
    0 < f p * f y := by
  obtain ⟨a,b,_,hb,hab,rfl⟩ := hp
  have bp : 0 < b := hb.lt_of_ne (by rintro rfl; simp at hab; simp [hab] at ne)
  simp only [map_add,map_smul,smul_eq_mul,hx]
  nlinarith [mul_pos bp (sq_pos_of_ne_zero hy)]

theorem lower_open {x y p : E} {f : E →ₗ[ℝ] ℝ}
    (h : f x < f y) (hp : p ∈ openSegment ℝ x y) : f p < f y := by
  obtain ⟨a,b,ha,_,hab,rfl⟩ := hp
  simp only [map_add,map_smul,smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_left h ha,congrArg (fun t => t * f y) hab]

theorem in_between {x y z : E} {f : E →ₗ[ℝ] ℝ}
    (col : ∃ t : ℝ, z = (1-t) • x + t • y)
    (h : f x < f z) (h' : f z < f y) : z ∈ segment ℝ x y := by
  obtain ⟨t,rfl⟩ := col
  have hh := h.trans h'
  simp only [map_add,map_smul,smul_eq_mul] at h h'
  refine ⟨_,_,?_,?_,by ring,rfl⟩
  · by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr hh)]
  · by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr hh)]

theorem above {x y z q : E} {f : E →ₗ[ℝ] ℝ}
    (g : z ∈ segment ℝ x y) (gx : z ≠ x) (gy : z ≠ y)
    (h : q ∈ segment ℝ x y) (hl : f q < f z) : f z < f x ∨ f z < f y := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := g
  have ap : 0 < a := ha.lt_of_ne (by rintro rfl; simp at he; simp [he] at gy)
  have bp : 0 < b := hb.lt_of_ne (by rintro rfl; simp at he; simp [he] at gx)
  obtain ⟨c,d,hc,hd,he',rfl⟩ := h
  simp only [map_add,map_smul,smul_eq_mul] at *
  rcases lt_trichotomy (f x) (f y) with xy|xy|xy
  · right
    nlinarith [mul_lt_mul_of_pos_left xy ap,congrArg (fun t => t * f y) he]
  · rw [xy] at hl
    nlinarith [congrArg (fun t => t * f y) he,congrArg (fun t => t * f y) he']
  · left
    nlinarith [mul_lt_mul_of_pos_left xy bp,congrArg (fun t => t * f x) he]

end GridCode.Pen
end

/-! ## PenLines -/
section
namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All fields concern only a single triangle and six linear separators.
    The sets R indicate ray words on the corresponding separator. -/
structure Lines (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : Set E
  cv : Convex ℝ P
  f : I → E →ₗ[ℝ] ℝ
  Z : Set E
  cl : IsClosed Z
  R : I → Bool → Set E
  pt : I → Bool → E
  mem : ∀ i b, pt i b ∈ R i b
  data : ∀ {i b x}, x ∈ R i b → x ∈ P ∧ f i x = 0 ∧ x ∉ Z
  ray : ∀ {i x}, x ∈ P → f i x = 0 → x ∉ Z → ∃ b, x ∈ R i b
  opposite : ∀ {i j b c x y}, i ≠ j → b ≠ c → x ∈ R i b → y ∈ R i c → f j x * f j y < 0
  bridge : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → Same j k → ∀ b, ∃ c d, ∃ W : Set E,
    Convex ℝ W ∧ Disjoint W Z ∧ R i b ⊆ W ∧ R j c ⊆ W ∧ R k d ⊆ W ∧
      ∀ x ∈ R j c, ∀ y ∈ R k d, f i x * f i y < 0
  pin : ∀ {i j x y}, i ≠ j → x ∈ P → y ∈ P → f i x = f i y → f j x = f j y → x = y
  col : ∀ {i x y z}, x ∈ P → y ∈ P → z ∈ P → f i x = 0 → f i y = 0 →
    f i z = 0 → x ≠ y → ∃ t : ℝ, z = (1-t) • x + t • y

namespace Lines
variable (L : Lines E)

def track (i : I) := segment ℝ (L.pt i false) (L.pt i true)
def K : Set E := ⋃ i, L.track i ∩ L.Z

theorem compact : IsCompact L.K := by
  apply isCompact_iUnion
  intro i
  refine IsCompact.inter_right ?_ L.cl
  rw [track,segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem point (i : I) (b : Bool) : L.pt i b ∈ L.track i := by
  cases b
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

theorem trace {i : I} {x : E} (h : x ∈ L.track i) : x ∈ L.P ∧ L.f i x = 0 := by
  have a := L.data (L.mem i false)
  have b := L.data (L.mem i true)
  exact ⟨L.cv.segment_subset a.1 b.1 h,on_segment a.2.1 b.2.1 h⟩

theorem inside {x : E} (hx : x ∈ L.K) : x ∈ L.P ∧ x ∈ L.Z := by
  obtain ⟨_,g,h⟩ := mem_iUnion.mp hx
  exact ⟨(L.trace g).1,h⟩

theorem ray_ne {i j : I} (ij : i ≠ j) {x : E} {b : Bool} (h : x ∈ L.R i b) :
    L.f j x ≠ 0 :=
  (mul_ne_zero_iff.mp (L.opposite ij (by cases b <;> decide : b ≠ !b) h
    (L.mem i (!b))).ne).1

theorem both {i j : I} {x : E} (ij : i ≠ j) (p : x ∈ L.P)
    (hi : L.f i x = 0) (hj : L.f j x = 0) : x ∈ L.Z := by
  by_contra e
  obtain ⟨b,r⟩ := L.ray p hi e
  exact L.ray_ne ij r hj

theorem cross {i j : I} (ij : i ≠ j) :
    ∃ z ∈ L.track i, z ∈ L.K ∧ L.f j z = 0 := by
  obtain ⟨z,h,hj⟩ := crossing (L.f j)
    (L.opposite ij (by decide : false ≠ true) (L.mem i false) (L.mem i true))
  have g := L.trace (i := i) h
  exact ⟨z,h,mem_iUnion.mpr ⟨i,h,L.both ij g.1 g.2 hj⟩,hj⟩

theorem ne : L.K.Nonempty := by
  obtain ⟨z,_,hz,_⟩ := L.cross (by decide : (0:I) ≠ 1)
  exact ⟨z,hz⟩

theorem side {i j : I} (ij : i ≠ j) {b : Bool} {x z : E}
    (zx : z ∈ L.track i) (jz : L.f j z = 0)
    (hx : x ∈ segment ℝ z (L.pt i b)) (hn : x ∉ L.Z) : x ∈ L.R i b := by
  have g := L.trace ((convex_segment (L.pt i false) (L.pt i true)).segment_subset
    zx (L.point i b) hx)
  obtain ⟨c,hc⟩ := L.ray g.1 g.2 hn
  by_cases e : c = b
  · exact e ▸ hc
  exact False.elim ((L.opposite ij e hc (L.mem i b)).not_ge
    (toward jz (L.ray_ne ij (L.mem i b)) hx (by rintro rfl; exact L.ray_ne ij hc jz)).le)

variable [FiniteDimensional ℝ E]

theorem low {i : I} {a : E} {g : E →ₗ[ℝ] ℝ}
    (max : ∀ q ∈ L.K, q ≠ a → g q < g a)
    (hi : L.f i a ≠ 0) (b : Bool) : ∃ p ∈ L.R i b, g p < g a := by
  obtain ⟨j,hj⟩ : ∃ j : I, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,by rw [e]; decide⟩
    exact ⟨0,e⟩
  obtain ⟨z,hz,kz,jz⟩ := L.cross hj
  have below : ∀ q ∈ L.track i, q ∈ L.Z → g q < g a := by
    intro q tq d
    exact max q (mem_iUnion.mpr ⟨i,tq,d⟩) (by rintro rfl; exact hi (L.trace tq).2)
  have gz := below z hz (L.inside kz).2
  by_cases e : g (L.pt i b) < g a
  · exact ⟨_,L.mem i b,e⟩
  obtain ⟨y,sy,gy⟩ := (convex_segment z (L.pt i b)).isPreconnected.intermediate_value
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    g.continuous_of_finiteDimensional.continuousOn
    (show g a ∈ Icc _ _ from ⟨gz.le,le_of_not_gt e⟩)
  have cy := (convex_segment (L.pt i false) (L.pt i true)).segment_subset hz (L.point i b) sy
  have nz : y ∉ L.Z := fun h => (below y cy h).ne gy
  have yy : y ∈ closure (openSegment ℝ z y) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ z y)
  obtain ⟨q,nq,sq⟩ := mem_closure_iff.mp yy _ L.cl.isOpen_compl nz
  have hq := (convex_segment z (L.pt i b)).segment_subset (left_mem_segment ℝ _ _) sy
    (openSegment_subset_segment _ _ _ sq)
  exact ⟨q,L.side hj hz jz hq nq,gy ▸ lower_open (gy.symm ▸ gz) sq⟩

end Lines
end GridCode.Pen
end

/-! ## PenExtrema -/
section
namespace GridCode.Pen.Lines
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (L : Lines E)

/-- A uniquely exposed point lies on at least two lines in each parity class. -/
theorem many {a : E} {g : E →ₗ[ℝ] ℝ}
    (ha : a ∈ L.K) (max : ∀ q ∈ L.K, q ≠ a → g q < g a) :
    ∀ j k : I, j ≠ k → Same j k → L.f j a = 0 ∨ L.f k a = 0 := by
  intro j k jk parity
  by_contra! miss
  obtain ⟨i,hi,za⟩ := mem_iUnion.mp ha
  obtain ⟨pa,fa⟩ := L.trace hi
  have ij : i ≠ j := by rintro rfl; exact miss.1 fa
  have ik : i ≠ k := by rintro rfl; exact miss.2 fa
  obtain ⟨q,hq,hK,fq⟩ := L.cross ij
  have lq := max q hK (by rintro rfl;exact miss.1 fq)
  have diff : ∀ b, a ≠ L.pt i b := by
    rintro b rfl
    exact (L.data (L.mem i b)).2.2 za
  obtain ⟨b,hb⟩ : ∃ b, g a < g (L.pt i b) := by
    rcases above hi (diff false) (diff true) hq lq with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨c,d,W,cv,dis,ri,rj,rk,op⟩ := L.bridge ij ik jk parity b
  obtain ⟨x,hx,gx⟩ := L.low max miss.1 c
  obtain ⟨y,hy,gy⟩ := L.low max miss.2 d
  obtain ⟨z,hz,fz⟩ := crossing (L.f i) (op x hx y hy)
  have pz := L.cv.segment_subset (L.data hx).1 (L.data hy).1 hz
  have wz := cv.segment_subset (rj hx) (rk hy) hz
  have gz : g z < g a := by
    obtain ⟨r,s,hr,hs,he,rfl⟩ := hz
    simp only [map_add,map_smul,smul_eq_mul]
    rcases hr.eq_or_lt with h|h
    · subst r
      simp at he
      simpa [he] using gy
    nlinarith [mul_lt_mul_of_pos_left gx h,mul_le_mul_of_nonneg_left gy.le hs,
      congrArg (fun t => t * g a) he]
  have high := L.data (L.mem i b)
  have nz : z ≠ L.pt i b := fun h => (gz.trans hb).ne (congrArg g h)
  have s := in_between (L.col pz high.1 pa fz high.2.1 fa nz) gz hb
  exact Set.disjoint_left.mp dis (cv.segment_subset wz (ri (L.mem i b)) s) za

private theorem overlap {p q : I → Prop}
    (hp : ∀ i j, i ≠ j → Same i j → p i ∨ p j) (hq : ∀ i j, i ≠ j → Same i j → q i ∨ q j) :
    ∃ i j, i ≠ j ∧ p i ∧ p j ∧ q i ∧ q j := by
  have ok (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
      (a : Same i j) (b : Same j k) (c : Same i k) :
      ∃ u, (u = i ∨ u = j ∨ u = k) ∧ p u ∧ q u := by
    rcases hp i j ij a with pi|pj
    · rcases hq i j ij a with qi|qj
      · exact ⟨i,.inl rfl,pi,qi⟩
      rcases hp j k jk b with pj|pk
      · exact ⟨j,.inr (.inl rfl),pj,qj⟩
      rcases hq i k ik c with qi|qk
      · exact ⟨i,.inl rfl,pi,qi⟩
      exact ⟨k,.inr (.inr rfl),pk,qk⟩
    rcases hq i j ij a with qi|qj
    · rcases hp i k ik c with pi|pk
      · exact ⟨i,.inl rfl,pi,qi⟩
      rcases hq j k jk b with qj|qk
      · exact ⟨j,.inr (.inl rfl),pj,qj⟩
      exact ⟨k,.inr (.inr rfl),pk,qk⟩
    exact ⟨j,.inr (.inl rfl),pj,qj⟩
  obtain ⟨i,e,pi,qi⟩ := ok 0 2 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨j,h,pj,qj⟩ := ok 1 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have ne : i ≠ j := by rcases e with rfl|rfl|rfl <;> rcases h with rfl|rfl|rfl <;> decide
  exact ⟨i,j,ne,pi,pj,qi,qj⟩

noncomputable def dist2 (a b : E) : ℝ :=
  (L.f 0 a - L.f 0 b)^2 + (L.f 1 a - L.f 1 b)^2

noncomputable def height (a b : E) : E →ₗ[ℝ] ℝ :=
  (L.f 0 a - L.f 0 b) • L.f 0 + (L.f 1 a - L.f 1 b) • L.f 1

omit [FiniteDimensional ℝ E] in
theorem strict_height {a b x : E} (ap : a ∈ L.P) (xp : x ∈ L.P)
    (hx : x ≠ a) (h : L.dist2 x b ≤ L.dist2 a b) :
    L.height a b x < L.height a b a := by
  have hpos : 0 < L.dist2 x a := by
    unfold dist2
    by_cases e : L.f 0 x = L.f 0 a
    · have ne : L.f 1 x ≠ L.f 1 a := fun q => hx (L.pin (by decide : (0:I) ≠ 1) xp ap e q)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)
  simp only [height,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  unfold dist2 at *
  linarith only [h,hpos]

theorem unique : L.K.Subsingleton := by
  have cont : Continuous (fun p : E × E => L.dist2 p.1 p.2) := by
    have c := (L.f 0).continuous_of_finiteDimensional
    have d := (L.f 1).continuous_of_finiteDimensional
    exact (((c.comp continuous_fst).sub (c.comp continuous_snd)).pow 2).add
      (((d.comp continuous_fst).sub (d.comp continuous_snd)).pow 2)
  obtain ⟨⟨a,b⟩,⟨ka,kb⟩,md⟩ := (L.compact.prod L.compact).exists_isMaxOn
    (L.ne.prod L.ne) cont.continuousOn
  have ea := L.many (g := L.height a b) ka (by
    intro x kx h
    exact L.strict_height (L.inside ka).1 (L.inside kx).1 h
      (md (show (x,b) ∈ L.K ×ˢ L.K from ⟨kx,kb⟩)))
  have symm (x y : E) : L.dist2 x y = L.dist2 y x := by unfold dist2; ring
  have eb := L.many (g := L.height b a) kb (by
    intro x kx h
    apply L.strict_height (L.inside kb).1 (L.inside kx).1 h
    rw [symm x a,symm b a]
    exact md (show (a,x) ∈ L.K ×ˢ L.K from ⟨ka,kx⟩))
  obtain ⟨i,j,ij,ai,aj,bi,bj⟩ := overlap (p := fun i => L.f i a = 0)
    (q := fun i => L.f i b = 0) ea eb
  have e : a = b := L.pin ij (L.inside ka).1 (L.inside kb).1 (ai.trans bi.symm) (aj.trans bj.symm)
  have all (x : E) (hx : x ∈ L.K) : x = a := by
    by_contra ne
    have h := L.strict_height (L.inside ka).1 (L.inside hx).1 ne
      (show L.dist2 x b ≤ L.dist2 a b from md (show (x,b) ∈ L.K ×ˢ L.K from ⟨hx,kb⟩))
    simp [e,height] at h
  intro x hx y hy
  exact (all x hx).trans (all y hy).symm


/-- All six lines occur at a common point of the triangle, approached along
    each of the twelve prescribed ray words. -/
theorem pencil : ∃ a ∈ L.P, (∀ i, L.f i a = 0) ∧ ∀ i b, a ∈ closure (L.R i b) := by
  obtain ⟨a,ha⟩ := L.ne
  have ht (i : I) : a ∈ L.track i := by
    obtain ⟨j,hj⟩ : ∃ j : I, i ≠ j := by
      by_cases e : i = 0
      · exact ⟨1,by rw [e]; decide⟩
      exact ⟨0,e⟩
    obtain ⟨q,t,k,_⟩ := L.cross hj
    exact L.unique k ha ▸ t
  have z (i : I) := (L.trace (ht i)).2
  refine ⟨a,(L.inside ha).1,z,?_⟩
  intro i b
  have l : a ∈ closure (openSegment ℝ a (L.pt i b)) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  apply closure_mono _ l
  intro q sq
  obtain ⟨j,hj⟩ : ∃ j : I, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,by rw [e]; decide⟩
    exact ⟨0,e⟩
  have ts := openSegment_subset_segment _ _ _ sq
  apply L.side hj (ht i) (z j) ts
  intro qz
  have qt := (convex_segment (L.pt i false) (L.pt i true)).segment_subset (ht i) (L.point i b) ts
  have e : q = a := L.unique (mem_iUnion.mpr ⟨i,qt,qz⟩) ha
  obtain ⟨u,v,_,hv,_,he⟩ := sq
  have h := congrArg (L.f j) (he.trans e)
  simp only [map_add,map_smul,smul_eq_mul,z,mul_zero,zero_add] at h
  exact (mul_ne_zero hv.ne' (L.ray_ne hj (L.mem i b))) h


end GridCode.Pen.Lines
end

/-! ## PenFlat -/
section
namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flat (x y z : E) : Submodule ℝ E := Submodule.span ℝ ({x-z,y-z} : Set E)

theorem small (x y z : E) : Module.finrank ℝ (flat x y z) ≤ 2 := by
  classical
  refine (finrank_span_le_card (R := ℝ) ({x-z,y-z} : Set E)).trans ?_
  simp only [Set.toFinset_insert,Set.toFinset_singleton]
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem span2 {S : Submodule ℝ E}
    {a b : E →ₗ[ℝ] ℝ}
    (u : ∃ x ∈ S, a x = 0 ∧ b x ≠ 0) (v : ∃ x ∈ S, b x = 0 ∧ a x ≠ 0) :
    Function.Surjective ((a.prod b).domRestrict S) := by
  obtain ⟨x,hx,ax,bx⟩ := u
  obtain ⟨y,hy,byy,ay⟩ := v
  rintro ⟨p,q⟩
  refine ⟨⟨(p/a y) • y + (q/b x) • x, S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hx)⟩,?_⟩
  apply Prod.ext
  · change a (_ + _) = p
    simp [ax,ay]
  · change b (_ + _) = q
    simp [byy,bx]

theorem plane_ker [FiniteDimensional ℝ E] {S : Submodule ℝ E}
    (dim : Module.finrank ℝ S ≤ 2) {a b : E →ₗ[ℝ] ℝ}
    (u : ∃ x ∈ S, a x = 0 ∧ b x ≠ 0) (v : ∃ x ∈ S, b x = 0 ∧ a x ≠ 0)
    (x : E) (hx : x ∈ S) (ha : a x = 0) (hb : b x = 0) : x = 0 := by
  let f := (a.prod b).domRestrict S
  have surj : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (span2 u v)
  have eq := f.finrank_range_add_finrank_ker
  rw [surj] at eq
  simp [Module.finrank_prod] at eq
  have t : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
  have hh := LinearMap.ker_eq_bot'.mp (Submodule.finrank_eq_zero.mp t)
    ⟨x,hx⟩ (show (a x,b x) = (0,0) by simp [ha,hb])
  exact congrArg Subtype.val hh

/-- A two-dimensional patch with four or more transversals. -/
structure Patch (P : Set E) (S : Submodule ℝ E) (f : I → E →ₗ[ℝ] ℝ) : Prop where
  small : Module.finrank ℝ S ≤ 2
  diff : ∀ {x y}, x ∈ P → y ∈ P → x-y ∈ S
  axes : ∀ {i j}, i ≠ j → ∃ x ∈ S, f i x = 0 ∧ f j x ≠ 0

namespace Patch
variable [FiniteDimensional ℝ E] {P : Set E} {S : Submodule ℝ E}
  {f : I → E →ₗ[ℝ] ℝ} (H : Patch P S f)
include H

theorem ker {i j : I} (ij : i ≠ j) {x : E} (hx : x ∈ S)
    (hi : f i x = 0) (hj : f j x = 0) : x = 0 :=
  plane_ker H.small (H.axes ij) (H.axes ij.symm) x hx hi hj

theorem pin {i j : I} {x y : E} (ij : i ≠ j) (hx : x ∈ P) (hy : y ∈ P)
    (hi : f i x = f i y) (hj : f j x = f j y) : x = y :=
  sub_eq_zero.mp (H.ker ij (H.diff hx hy) (by simp [hi]) (by simp [hj]))

theorem col {i : I} {x y z : E} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (xi : f i x = 0) (yi : f i y = 0) (zi : f i z = 0) (ne : x ≠ y) :
    ∃ t : ℝ, z = (1-t) • x + t • y := by
  obtain ⟨j,ij⟩ : ∃ j : I, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,by rw [e]; decide⟩
    exact ⟨0,e⟩
  have nj : f j y - f j x ≠ 0 :=
    sub_ne_zero.mpr (fun e => ne (H.pin ij hx hy (xi.trans yi.symm) e.symm))
  let t := (f j z - f j x) / (f j y - f j x)
  have e : z-x-t • (y-x) = 0 := by
    apply H.ker ij (S.sub_mem (H.diff hz hx) (S.smul_mem _ (H.diff hy hx)))
    · simp [xi,yi,zi]
    · simp only [map_sub,map_smul,smul_eq_mul,t,div_mul_cancel₀ _ nj,sub_self]
  exact ⟨t,by rw [show z = t • (y-x)+x by rw [← sub_eq_zero.mp e]; abel]; module⟩
end Patch

end GridCode.Pen
end

/-! ## PenSigns -/
section
namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Label b on a side of a separator. -/
def Sign (b : Bool) (u : ℝ) : Prop := if b then 0 < u else u < 0

def mark (i j : I) (b : Bool) := if i < j then b else !b

theorem oppose {a b : Bool} {x y : ℝ} (ne : a ≠ b) (sx : Sign a x) (sy : Sign b y) :
    x*y < 0 := by
  cases a <;> cases b <;> simp [Sign] at *
  · exact mul_neg_of_neg_of_pos sx sy
  · exact mul_neg_of_pos_of_neg sx sy

theorem swap {i j : I} {b c : Bool} (e : mark i j b = mark i j c) : b = c := by
  unfold mark at e
  split at e <;> simpa using e

set_option maxHeartbeats 1200000 in
private theorem halfCircle : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → Same j k →
    ∀ b : Bool, ∃ c d : Bool, ∃ l : I,
      l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ mark i l b = mark j l c ∧ mark i l b = mark k l d ∧
      mark j i c ≠ mark k i d := by
  decide +kernel

def Dark (U : I → Bool → Set E) : Set E := {x | ∀ j b, x ∉ U j b}

def Law (D : Set E) (U : I → Bool → Set E) : Prop :=
  ∀ p ∈ D, ∀ i, p ∉ U i true → p ∉ U i false →
    p ∈ Dark U ∨ ∃ b, ∀ j, i ≠ j → p ∈ U j (mark i j b)

structure Signs (D : Set E) (U : I → Bool → Set E) (f : I → E →ₗ[ℝ] ℝ) : Prop where
  cv : Convex ℝ D
  opens : ∀ i b, IsOpen (U i b)
  sides : ∀ i b, Convex ℝ (U i b)
  strict : ∀ {i b x}, x ∈ U i b → Sign b (f i x)
  law : Law D U

def Ray (P : Set E) (U : I → Bool → Set E) (f : I → E →ₗ[ℝ] ℝ) (i : I) (b : Bool) : Set E :=
  {x | x ∈ P ∧ f i x = 0 ∧ ∀ j, i ≠ j → x ∈ U j (mark i j b)}

namespace Signs
variable {D P : Set E} {U : I → Bool → Set E} {f : I → E →ₗ[ℝ] ℝ}
  (l : Signs D U f)
include l

theorem closed : IsClosed (Dark U) := by
  have eq : Dark U = ⋂ i, ⋂ b, (U i b)ᶜ := by ext; simp [Dark]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun b => (l.opens i b).isClosed_compl

theorem ray {i : I} {x : E} (sub : P ⊆ D)
    (px : x ∈ P) (fi : f i x = 0) (nz : x ∉ Dark U) : ∃ b, x ∈ Ray P U f i b := by
  have miss (b) : x ∉ U i b := by
    intro t
    have h := l.strict t
    cases b <;> simp [Sign,fi] at h
  obtain ⟨b,g⟩ := (l.law x (sub px) i (miss _) (miss _)).resolve_left nz
  exact ⟨b,px,fi,g⟩

theorem opposite {i j : I} {b c : Bool} {x y : E} (ij : i ≠ j) (bc : b ≠ c)
    (hx : x ∈ Ray P U f i b) (hy : y ∈ Ray P U f i c) : f j x * f j y < 0 :=
  oppose (fun e => bc (swap e)) (l.strict (hx.2.2 _ ij)) (l.strict (hy.2.2 _ ij))

theorem bridge {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (parity : Same j k)
    (b : Bool) : ∃ c d, ∃ W : Set E, Convex ℝ W ∧ Disjoint W (Dark U) ∧
      Ray P U f i b ⊆ W ∧ Ray P U f j c ⊆ W ∧ Ray P U f k d ⊆ W ∧
      ∀ x ∈ Ray P U f j c, ∀ y ∈ Ray P U f k d, f i x * f i y < 0 := by
  obtain ⟨c,d,r,ri,rj,rk,ej,ek,op⟩ := halfCircle i j k ij ik jk parity b
  refine ⟨c,d,U r (mark i r b),l.sides _ _,Set.disjoint_left.mpr
    (fun _ h hz => hz _ _ h),fun _ h => h.2.2 _ ri.symm,?_,?_,?_⟩
  · rw [ej]
    exact fun _ h => h.2.2 _ rj.symm
  · rw [ek]
    exact fun _ h => h.2.2 _ rk.symm
  · exact fun _ hx _ hy => oppose op (l.strict (hx.2.2 _ ij.symm)) (l.strict (hy.2.2 _ ik.symm))

end Signs

end GridCode.Pen
end

/-! ## PenTriangle -/
section
namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev V := Fin 3

def corner (v : V) (i : I) : Bool :=
  if v = 0 then true else if v = 1 then decide (4 ≤ i.val) else decide (i.val < 2)

def Witness (D : Set E) (U : I → Bool → Set E) (q : V → E) : Prop :=
  ∀ v, q v ∈ D ∧ ∀ i, q v ∈ U i (corner v i)

private theorem hitCorner : ∀ i : I, ∀ b : Bool, ∃ v w : V, ∃ j : I,
    corner v i ≠ corner w i ∧ i ≠ j ∧
    corner v j = mark i j b ∧ corner w j = mark i j b := by
  decide +kernel

def through (D : Set E) (q : V → E) : Set E :=
  {x | x ∈ D ∧ x-q 2 ∈ flat (q 0) (q 1) (q 2)}

theorem through_cv {D : Set E} (h : Convex ℝ D) (q : V → E) :
    Convex ℝ (through D q) := by
  rintro x ⟨dx,px⟩ y ⟨dy,py⟩ a b ha hb hab
  refine ⟨h dx dy ha hb hab,?_⟩
  let S := flat (q 0) (q 1) (q 2)
  rw [show a • x + b • y - q 2 = a • (x-q 2) + b • (y-q 2) by
    rw [smul_sub,smul_sub]
    have t : a • q 2 + b • q 2 = q 2 := by rw [← add_smul,hab,one_smul]
    exact (show ∀ u v w d : E, v + d = q 2 → u+w-q 2 = (u-v)+(w-d) from
      fun u v w d e => by rw [← e]; abel) _ _ _ _ t]
  exact S.add_mem (S.smul_mem _ px) (S.smul_mem _ py)

theorem along {D : Set E} {q : V → E} {x y : E}
    (hx : x ∈ through D q) (hy : y ∈ through D q) : x-y ∈ flat (q 0) (q 1) (q 2) := by
  simpa only [sub_sub_sub_cancel_right] using
    (flat (q 0) (q 1) (q 2)).sub_mem hx.2 hy.2

theorem thru {D : Set E} {U : I → Bool → Set E} {q : V → E} (w : Witness D U q) :
    Witness (through D q) U q := by
  intro v
  refine ⟨⟨(w v).1,?_⟩,(w v).2⟩
  fin_cases v
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · simp

namespace Signs
variable {D P : Set E} {U : I → Bool → Set E} {f : I → E →ₗ[ℝ] ℝ}
  {q : V → E} (l : Signs D U f)
include l

theorem point (cv : Convex ℝ P) (sub : P ⊆ D) (w : Witness P U q) (i : I) (b : Bool) :
    (Ray P U f i b).Nonempty := by
  obtain ⟨v,r,j,op,ij,ej,ej'⟩ := hitCorner i b
  obtain ⟨x,hx,fx⟩ := crossing (f i) (oppose op
    (l.strict ((w v).2 i)) (l.strict ((w r).2 i)))
  have mem := cv.segment_subset (w v).1 (w r).1 hx
  have sj := (l.sides j (mark i j b)).segment_subset (show q v ∈ _ from ej ▸ (w v).2 j)
    (show q r ∈ _ from ej' ▸ (w r).2 j) hx
  obtain ⟨c,hc⟩ := l.ray sub mem fx (fun nz => nz _ _ sj)
  have cb : c = b := by
    apply swap (i := i) (j := j)
    by_contra ne
    have h := oppose ne (l.strict (hc.2.2 _ ij)) (l.strict sj)
    exact (not_lt_of_ge (mul_self_nonneg _)) h
  exact ⟨x,cb ▸ hc⟩

theorem patch (w : Witness D U q) :
    Patch (through D q) (flat (q 0) (q 1) (q 2)) f := by
  refine ⟨small _ _ _,fun hx hy => along hx hy,?_⟩
  intro i j ij
  obtain ⟨x,hx⟩ := l.point (through_cv l.cv q) (fun _ h => h.1) (thru w) i false
  obtain ⟨y,hy⟩ := l.point (through_cv l.cv q) (fun _ h => h.1) (thru w) i true
  have neg := l.opposite ij (by decide : false ≠ true) hx hy
  refine ⟨x-y,along hx.1 hy.1,by simp [hx.2.1,hy.2.1],?_⟩
  rw [map_sub]
  rintro eq
  rw [sub_eq_zero.mp eq] at neg
  exact (not_lt_of_ge (mul_self_nonneg _)) neg

variable [FiniteDimensional ℝ E]

theorem triangle (w : Witness D U q) :
    ∃ x ∈ through D q, (∀ i, f i x = 0) ∧ ∀ i b, x ∈ closure (Ray (through D q) U f i b) := by
  have h := l.patch w
  have cv := through_cv l.cv q
  have sub : through D q ⊆ D := fun _ hx => hx.1
  choose p hp using fun i b => l.point cv sub (thru w) i b
  let L : Lines E := {
    P := through D q
    cv := cv
    f := f
    Z := Dark U
    cl := l.closed
    R := Ray (through D q) U f
    pt := p
    mem := hp
    data := by
      intro i b y hy
      obtain ⟨j,ij⟩ : ∃ j : I, i ≠ j := by
        by_cases e : i = 0
        · exact ⟨1,by rw [e]; decide⟩
        exact ⟨0,e⟩
      exact ⟨hy.1,hy.2.1,fun dark => dark _ _ (hy.2.2 _ ij)⟩
    ray := l.ray sub
    opposite := l.opposite
    bridge := l.bridge
    pin := h.pin
    col := h.col }
  exact L.pencil
end Signs


end GridCode.Pen
end

/-! ## PenRank -/
section
namespace GridCode.Pen
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Set E} {U : I → Bool → Set E} {f : I → E →ₗ[ℝ] ℝ} {q : V → E}

namespace Signs
variable (l : Signs D U f)
include l

/-- Translate the three chosen points by a small multiple of an arbitrary
    vector in the common kernel. The translated flat has the same directions. -/
theorem rank (op : IsOpen D) (w : Witness D U q) {i j : I} (ij : i ≠ j)
    {v : E} (hi : f i v = 0) (hj : f j v = 0) : ∀ k, f k v = 0 := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, Witness D U (fun r => q r + t • v) := by
    unfold Witness
    apply eventually_all.mpr
    intro r
    have ct : Continuous (fun t : ℝ => q r + t • v) := by fun_prop
    apply Eventually.and
    · exact (ct.continuousAt (x := 0)).eventually (op.eventually_mem (by simpa using (w r).1))
    apply eventually_all.mpr
    intro k
    exact (ct.continuousAt (x := 0)).eventually ((l.opens _ _).eventually_mem (by simpa using (w r).2 k))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hp,wt⟩ := (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,hx,fx,_⟩ := l.triangle w
  obtain ⟨y,hy,fy,_⟩ := l.triangle wt
  have sub : y - x - t • v ∈ flat (q 0) (q 1) (q 2) := by
    have ht := hy.2
    simp only [flat,add_sub_add_right_eq_sub] at ht
    rw [show y - x - t • v = (y - (q 2 + t • v)) - (x-q 2) by abel]
    exact (flat (q 0) (q 1) (q 2)).sub_mem ht hx.2
  have ze := (l.patch w).ker ij sub (by simp [fx,fy,hi]) (by simp [fx,fy,hj])
  intro k
  have r := congrArg (f k) (sub_eq_zero.mp ze)
  simp only [map_sub,fx,fy,sub_self,map_smul,smul_eq_mul] at r
  exact (mul_eq_zero.mp r.symm).resolve_left hp.ne'

/-- The oriented triple consisting of X, Y and Y-X. -/
theorem relation (op : IsOpen D) (w : Witness D U q) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ f 1 = a • f 0 + b • f 2 := by
  obtain ⟨x,hx⟩ := l.point l.cv (Subset.refl D) w 0 true
  obtain ⟨y,hy⟩ := l.point l.cv (Subset.refl D) w 2 true
  have x1 : 0 < f 1 x := l.strict (hx.2.2 1 (by decide))
  have x2 : 0 < f 2 x := l.strict (hx.2.2 2 (by decide))
  have y0 : f 0 y < 0 := l.strict (hy.2.2 0 (by decide))
  have y1 : f 1 y < 0 := l.strict (hy.2.2 1 (by decide))
  refine ⟨f 1 y / f 0 y,f 1 x / f 2 x,div_pos_of_neg_of_neg y1 y0,div_pos x1 x2,?_⟩
  apply LinearMap.ext
  intro p
  have h := l.rank op w (by decide : (0:I) ≠ 2)
    (v := p - (f 0 p / f 0 y) • y - (f 2 p / f 2 x) • x)
    (by simp [hx.2.1,y0.ne]) (by simp [hy.2.1,x2.ne']) 1
  simp only [map_sub,map_smul,smul_eq_mul] at h
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [show f 1 y / f 0 y * f 0 p = f 0 p / f 0 y * f 1 y by ring,
    show f 1 x / f 2 x * f 2 p = f 2 p / f 2 x * f 1 x by ring]
  linarith

end Signs


end GridCode.Pen
end

/-! ## PenSource -/
section
namespace GridCode.Pen
open Set

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The ordered pencil with rows H, H+K, K, K-H, K-2H, K-3H. -/
noncomputable def row (h k : A →ₗ[ℝ] ℝ) (i : I) : A →ₗ[ℝ] ℝ :=
  if i = 0 then h else k + (2-(i.val:ℝ)) • h

def Pair (h k : A →ₗ[ℝ] ℝ) : Prop := ∀ x y : ℝ, ∃ v, h v = x ∧ k v = y

theorem row_at (h k : A →ₗ[ℝ] ℝ) (i : I) (p : A) :
    row h k i p = if i = 0 then h p else k p + (2-(i.val:ℝ))*h p := by
  unfold row
  split <;> simp

@[simp] theorem row0 (h k : A →ₗ[ℝ] ℝ) : row h k 0 = h := by simp [row]
@[simp] theorem row1 (h k : A →ₗ[ℝ] ℝ) : row h k 1 = h+k := by
  norm_num [row,show (1 : I).val = 1 by rfl,add_comm]
@[simp] theorem row2 (h k : A →ₗ[ℝ] ℝ) : row h k 2 = k := by
  norm_num [row,show (2 : I).val = 2 by rfl,show (2:I) ≠ 0 by decide]

theorem only_dark (x : ℝ) (hp : ¬ Sign true x) (hn : ¬ Sign false x) : x = 0 := by
  simp [Sign] at *
  linarith

theorem radial {h k : A →ₗ[ℝ] ℝ} {v : A} {i : I} (e : row h k i v = 0) :
    (∀ j, row h k j v = 0) ∨ ∃ b, ∀ j, i ≠ j → Sign (mark i j b) (row h k j v) := by
  rw [row_at] at e
  by_cases s : h v = 0
  · by_cases z : k v = 0
    · left; intro j; simp [row_at,s,z]
    have hz : i = 0 := by split at e <;> simp_all
    subst i
    right
    refine ⟨decide (0 < k v),?_⟩
    intro j hj
    have hj' : (0:I) < j := Fin.pos_of_ne_zero hj.symm
    simp only [row_at,if_neg hj.symm,s,mul_zero,add_zero,mark,if_pos hj',Sign,decide_eq_true_eq]
    split <;> rcases lt_or_gt_of_ne z with h|h <;> linarith
  have ni : i ≠ 0 := by rintro rfl; simp [s] at e
  rw [if_neg ni] at e
  right
  refine ⟨decide (h v < 0),?_⟩
  intro j ij
  by_cases z : j = 0
  · subst j
    simp [mark,Sign]
    split <;> rcases lt_or_gt_of_ne s with h|h <;> linarith
  rw [row_at,if_neg z]
  have r : k v + (2-(j.val:ℝ))*h v = ((i.val:ℝ)-j.val)*h v := by linarith
  rw [r]
  rcases lt_or_gt_of_ne ij with lt|lt
  · have a : (i.val:ℝ) < j.val := by exact_mod_cast lt
    simp [mark,lt,Sign]
    split
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr a) (by assumption)
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr a) (by rcases lt_or_gt_of_ne s with h|h <;> linarith)
  · have a : (j.val:ℝ) < i.val := by exact_mod_cast lt
    simp [mark,lt.not_gt,Sign]
    split
    · exact mul_pos (sub_pos.mpr a) (by rcases lt_or_gt_of_ne s with h|h <;> linarith)
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr a) (by linarith)

noncomputable def cx (v : V) : ℝ := if v = 1 then -1 else 1
noncomputable def cy (v : V) : ℝ := if v = 0 then 4 else if v = 1 then -3/2 else -1/2

theorem samples {h k : A →ₗ[ℝ] ℝ} {p : A} {v : V} (a : h p = cx v) (b : k p = cy v) :
    ∀ i, Sign (corner v i) (row h k i p) := by
  intro i
  rw [row_at,a,b]
  fin_cases v <;> fin_cases i <;> norm_num [cx,cy,Sign,corner,I,V]

theorem row_ne {h k : A →ₗ[ℝ] ℝ} (g : Pair h k) (i : I) : row h k i ≠ 0 := by
  obtain ⟨p,hp,kp⟩ := g (cx 0) (cy 0)
  have z := samples hp kp i
  intro e
  rw [e] at z
  simp [Sign,corner] at z

end GridCode.Pen
end

/-! ## PenProfiles -/
section
/-! # Finite sign profiles force positively oriented dependence. -/
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

abbrev Dual (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] := A →ₗ[ℝ] ℝ

structure Device (A E : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Set E
  dom : IsOpen D
  cd : Convex ℝ D
  U : Dual A → Bool → Set E
  f : Dual A → Dual E
  opens : ∀ j b, IsOpen (U j b)
  sides : ∀ j b, Convex ℝ (U j b)
  sign : ∀ {j b x}, x ∈ U j b → Sign b (f j x)

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem listed (h : Dual A) : ∀ᶠ S : Finset (Dual A) in atTop, h ∈ S := by
  filter_upwards [eventually_ge_atTop ({h} : Finset (Dual A))] with _ hs using
    hs (Finset.mem_singleton_self h)

theorem listedFamily {J : Type} [Finite J] (h : J → Dual A) :
    ∀ᶠ S : Finset (Dual A) in atTop, ∀ j, h j ∈ S :=
  eventually_all.mpr fun i => listed (h i)

namespace Device

variable (d : Device A E)

def Matches (S : Finset (Dual A)) (x : E) (v : A) : Prop :=
  ∀ h ∈ S, ∀ b, x ∈ d.U h b ↔ Sign b (h v)

structure Profiles (S : Finset (Dual A)) : Prop where
  back : ∀ x ∈ d.D, ∃ v, d.Matches S x v
  forth : ∀ v, ∃ x ∈ d.D, d.Matches S x v

theorem miss {x : E} {h : Dual A} (hx : d.f h x = 0) (b : Bool) : x ∉ d.U h b := by
  intro m
  have e := d.sign m
  cases b <;> simp [Sign,hx] at e

theorem Matches.zero {S : Finset (Dual A)} {x : E} {v : A} (m : d.Matches S x v)
    {h : Dual A} (hs : h ∈ S) (hx : d.f h x = 0) : h v = 0 :=
  only_dark _ (fun p => d.miss hx true ((m h hs true).mpr p))
    (fun p => d.miss hx false ((m h hs false).mpr p))

theorem pencil {h k : Dual A} {S : Finset (Dual A)} (pr : d.Profiles S)
    (listed : ∀ i, row h k i ∈ S) :
    Signs d.D (d.U ∘ row h k) (d.f ∘ row h k) := by
  refine ⟨d.cd,fun _ _ => d.opens _ _,fun _ _ => d.sides _ _,fun p => d.sign p,?_⟩
  intro x hx i pt nt
  obtain ⟨v,m⟩ := pr.back x hx
  have mi (i : I) := m _ (listed i)
  have z := only_dark _ (fun p => pt ((mi i true).mpr p)) (fun p => nt ((mi i false).mpr p))
  rcases radial z with dark|⟨b,ray⟩
  · left
    intro j b t
    have e := (mi j b).mp t
    cases b <;> simp [Sign,dark] at e
  exact Or.inr ⟨b,fun j ne => (mi j _).mpr (ray j ne)⟩

theorem corners {h k : Dual A} {S : Finset (Dual A)} (pr : d.Profiles S)
    (listed : ∀ i, row h k i ∈ S) (hk : Pair h k) :
    ∃ q, Witness d.D (d.U ∘ row h k) q := by
  have g (r : V) : ∃ p ∈ d.D, ∀ i, p ∈ d.U (row h k i) (corner r i) := by
    obtain ⟨v,hx,ky⟩ := hk (cx r) (cy r)
    obtain ⟨x,hx',m⟩ := pr.forth v
    exact ⟨x,hx',fun i => (m _ (listed i) _).mpr (samples hx ky i)⟩
  choose q a b using g
  exact ⟨q,fun r => ⟨a r,b r⟩⟩

variable [FiniteDimensional ℝ E]

theorem combine {h k : Dual A} {S : Finset (Dual A)} (pr : d.Profiles S)
    (listed : ∀ i, row h k i ∈ S) (hk : Pair h k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ d.f (h+k) = a • d.f h + b • d.f k := by
  obtain ⟨q,w⟩ := d.corners pr listed hk
  simpa only [Function.comp_apply,row0,row1,row2] using (d.pencil pr listed).relation d.dom w

end Device
end GridCode.Pen
end

/-! ## PenScale -/
section
/-!
# An auxiliary coordinate for calibrating addition

Given a form h on A, take the two oriented points h and h+s, where s
is the last coordinate on A × ℝ. The image of h is scaled to add
to the image of s. This eliminates projective rational constructions.
-/

namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def up (h : Dual A) : Dual (A × ℝ) :=
  h.comp (LinearMap.fst ℝ A ℝ)

noncomputable def axis (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : Dual (A × ℝ) :=
  LinearMap.snd ℝ A ℝ

@[simp] theorem up_at (h : Dual A) (p : A × ℝ) : up h p = h p.1 := rfl
@[simp] theorem axis_at (p : A × ℝ) : axis A p = p.2 := rfl
@[simp] theorem up_add (h k : Dual A) : up (h+k) = up h + up k := rfl

theorem Pair.left {h k : Dual A} (hk : Pair h k) : h ≠ 0 := by
  obtain ⟨x,hx,_⟩ := hk 1 0
  rintro rfl
  simp at hx

theorem Pair.symm {h k : Dual A} (hk : Pair h k) : Pair k h := by
  intro x y
  obtain ⟨v,e,d⟩ := hk y x
  exact ⟨v,d,e⟩

theorem Pair.plus {h k : Dual A} (hk : Pair h k) : h+k ≠ 0 := by
  obtain ⟨x,hx,kx⟩ := hk 1 0
  intro e
  have := DFunLike.congr_fun e x
  simp [hx,kx] at this

theorem Pair.lift {h k : Dual A} (hk : Pair h k) : Pair (up h) (up k) := by
  intro x y
  obtain ⟨v,e,d⟩ := hk x y
  exact ⟨(v,0),e,d⟩

theorem Pair.shift {h k : Dual A} (hk : Pair h k) : Pair (up h + axis A) (up k) := by
  intro x y
  obtain ⟨v,e,d⟩ := hk x y
  exact ⟨(v,0),by simp [e],d⟩

theorem probe {h : Dual A} (ne : h ≠ 0) (x : ℝ) : ∃ u, h u = x := by
  have h0 : ∃ v, h v ≠ 0 := by
    by_contra! no
    exact ne (LinearMap.ext no)
  obtain ⟨v,hv⟩ := h0
  exact ⟨(x/h v) • v,by simp [hv]⟩

theorem pair_axis {h : Dual A} (ne : h ≠ 0) : Pair (up h) (axis A) := by
  intro x y
  obtain ⟨v,hv⟩ := probe ne x
  exact ⟨(v,y),hv,rfl⟩

def Parallel (g h : Dual E) : Prop := ∃ a : ℝ, 0 < a ∧ g = a • h

theorem Parallel.self (g : Dual E) : Parallel g g := ⟨1,one_pos,by simp⟩

theorem Parallel.symm {g h : Dual E} (p : Parallel g h) : Parallel h g := by
  obtain ⟨a,ha,rfl⟩ := p
  exact ⟨a⁻¹,inv_pos.mpr ha,(inv_smul_smul₀ ha.ne' _).symm⟩

theorem Parallel.sign {g h : Dual E} (p : Parallel g h) (b : Bool) {x : E}
    (s : Sign b (h x)) : Sign b (g x) := by
  obtain ⟨a,ha,rfl⟩ := p
  cases b
  · exact mul_neg_of_pos_of_neg ha s
  · exact mul_pos ha s

theorem Parallel.zeros {g h : Dual E} (p : Parallel g h) {x : E} :
    g x = 0 ↔ h x = 0 := by
  obtain ⟨a,ha,rfl⟩ := p
  simp [ha.ne']

namespace Device
variable (d : Device (A × ℝ) E)

def NormedImage (h : Dual A) (u : Dual E) : Prop :=
  Parallel u (d.f (up h)) ∧ Parallel (u+d.f (axis A)) (d.f (up h + axis A))

noncomputable def image (h : Dual A) : Dual E :=
  if h = 0 then 0 else if e : ∃ u, d.NormedImage h u then e.choose else d.f (up h)

@[simp] theorem image_zero : d.image 0 = 0 := by simp [image]

theorem image_pos {h : Dual A} (n : h ≠ 0) : Parallel (d.image h) (d.f (up h)) := by
  rw [image,if_neg n]
  split
  · next p => exact p.choose_spec.1
  exact Parallel.self _

variable [FiniteDimensional ℝ E]

theorem image_plus {h : Dual A} (n : h ≠ 0)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S)
    (got : ∀ i, row (up h) (axis A) i ∈ S) :
    Parallel (d.image h + d.f (axis A)) (d.f (up h + axis A)) := by
  obtain ⟨a,b,ha,hb,e⟩ := d.combine pr got (pair_axis n)
  have g : ∃ u, d.NormedImage h u := by
    refine ⟨(a/b) • d.f (up h),⟨_,div_pos ha hb,rfl⟩,?_⟩
    apply Parallel.symm
    exact ⟨b,hb,by rw [e,smul_add,smul_smul,mul_div_cancel₀ _ hb.ne']⟩
  rw [image,if_neg n,dif_pos g]
  exact g.choose_spec.2

theorem add_shape {h k : Dual (A × ℝ)} {a b c : Dual E} (hk : Pair h k)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S) (got : ∀ i, row h k i ∈ S)
    (pa : Parallel a (d.f h)) (pb : Parallel b (d.f k)) (pc : Parallel c (d.f (h+k))) :
    ∃ x y : ℝ, c = x • a + y • b := by
  obtain ⟨u,v,_,_,e⟩ := d.combine pr got hk
  obtain ⟨i,hi,rfl⟩ := pa
  obtain ⟨j,hj,rfl⟩ := pb
  obtain ⟨l,_,rfl⟩ := pc
  exact ⟨l*u/i,l*v/j,by rw [e,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    div_mul_cancel₀ _ hi.ne',div_mul_cancel₀ _ hj.ne']⟩

end Device
end GridCode.Pen
end

/-! ## PenAdd -/
section
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def unitSide (a : ℝ) : ℝ := if a < 0 then -1 else 1

theorem testSide (a : ℝ) : Sign (decide (0 ≤ a)) (unitSide a) := by
  rcases lt_or_ge a 0 with h|h
  · simp [Sign,unitSide,h,h.not_ge]
  simp [Sign,unitSide,h,h.not_gt]

theorem nonnegative {a x : ℝ} (h : Sign (decide (0 ≤ a)) x) : 0 ≤ a*x := by
  rcases lt_or_ge a 0 with g|g
  · simp [Sign,g.not_ge] at h
    exact mul_nonneg_of_nonpos_of_nonpos g.le h.le
  simp [Sign,g] at h
  exact mul_nonneg g h.le

theorem vanish {a x : ℝ} (h : Sign (decide (0 ≤ a)) x) (le : a*x ≤ 0) : a = 0 := by
  have nz : x ≠ 0 := by
    by_cases s : 0 ≤ a <;> simp [Sign,s] at h <;> linarith
  exact (mul_eq_zero.mp (le.antisymm (nonnegative h))).resolve_right nz

namespace Device
variable (d : Device (A × ℝ) E)

theorem unitCoeff {h k : Dual A} (hk : Pair h k)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S)
    (ls : axis A ∈ S) (lh : up h ∈ S) (lk : up k ∈ S)
    {x y a b : ℝ}
    (eq : (x • d.image h + y • d.image k) + d.f (axis A) =
      a • (d.image h + d.f (axis A)) + b • d.image k) : x = 1 := by
  obtain ⟨p,hp,kp⟩ := hk (unitSide (x-a)) (unitSide (y-b))
  obtain ⟨v,_,m⟩ := pr.forth (p,unitSide (1-a))
  have sh := (d.image_pos hk.left).sign _ (d.sign
    ((m _ lh _).mpr (show Sign (decide (0 ≤ x-a)) _ from by simpa [hp] using testSide (x-a))))
  have sk := (d.image_pos hk.symm.left).sign _ (d.sign
    ((m _ lk _).mpr (show Sign (decide (0 ≤ y-b)) _ from by simpa [kp] using testSide (y-b))))
  have ss := d.sign ((m _ ls _).mpr (testSide (1-a)))
  have w := DFunLike.congr_fun eq v
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at w
  have u := nonnegative sh
  have v := nonnegative sk
  have s := nonnegative ss
  have ex := vanish sh (by linarith only [w,v,s])
  have ea := vanish ss (by linarith only [w,u,v])
  linarith

variable [FiniteDimensional ℝ E]

theorem compare_left {h k : Dual A} (hk : Pair h k)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S)
    (a1 : ∀ i, row (up h) (axis A) i ∈ S)
    (a2 : ∀ i, row (up (h+k)) (axis A) i ∈ S)
    (a3 : ∀ i, row (up h + axis A) (up k) i ∈ S)
    {x y : ℝ} (e : d.image (h+k) = x • d.image h + y • d.image k) :
    x = 1 := by
  have p := d.image_plus hk.plus pr a2
  rw [up_add,add_right_comm (up h) (up k)] at p
  obtain ⟨a,b,t⟩ := d.add_shape hk.shift pr a3 (d.image_plus hk.left pr a1)
    (d.image_pos hk.symm.left) p
  rw [e] at t
  exact d.unitCoeff hk pr (by simpa using a1 2) (by simpa using a1 0)
    (by simpa using a3 2) t

end Device

def Addition (S : Finset (Dual (A × ℝ))) (h k : Dual A) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Device (A × ℝ) E), d.Profiles S → d.image (h+k) = d.image h + d.image k

theorem calibratePair {h k : Dual A} (hk : Pair h k) :
    ∀ᶠ S in atTop, Addition S h k := by
  filter_upwards [listedFamily (row (up h) (axis A)),listedFamily (row (up k) (axis A)),
    listedFamily (row (up (h+k)) (axis A)),listedFamily (row (up h + axis A) (up k)),
    listedFamily (row (up k + axis A) (up h)),listedFamily (row (up h) (up k))]
    with S a1 b1 a2 a3 b3 c
  intro E _ _ _ d pr
  obtain ⟨x,y,e⟩ := d.add_shape hk.lift pr c (d.image_pos hk.left) (d.image_pos hk.symm.left)
    (show Parallel (d.image (h+k)) (d.f (up h + up k)) from d.image_pos hk.plus)
  have hx := d.compare_left hk pr a1 a2 a3 e
  have hy := d.compare_left hk.symm pr b1 (by rw [add_comm]; exact a2) b3
    (show d.image (k+h) = y • d.image k + x • d.image h by rw [add_comm k h,e,add_comm])
  simpa [hx,hy] using e


end GridCode.Pen
end

/-! ## PenCalibrate -/
section
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Source (A : Type) := (A × ℝ) × ℝ
abbrev Tests (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] := Finset (Dual (Source A))

noncomputable def test (h : Dual A) : Dual (Source A) := up (up h)

@[simp] theorem test_at (h : Dual A) (p : Source A) : test h p = h p.1.1 := rfl

namespace Device
variable (d : Device (Source A) E)

noncomputable def read (h : Dual A) : Dual E := d.image (up h)

theorem parallel_read {h : Dual A} (n : h ≠ 0) : Parallel (d.read h) (d.f (test h)) :=
  d.image_pos (pair_axis n).left

@[simp] theorem read_zero : d.read (0 : Dual A) = 0 := d.image_zero

theorem sign_read {h : Dual A} (n : h ≠ 0) {x : E} {b : Bool} (p : x ∈ d.U (test h) b) :
    Sign b (d.read h x) :=
  (d.parallel_read n).sign _ (d.sign p)

theorem calc_zero {h : Dual A} {x : E} {p : Source A} {S : Tests A}
    (m : d.Matches S x p) (hs : test h ∈ S) (hx : d.read h x = 0) : h p.1.1 = 0 := by
  by_cases n : h = 0
  · simp [n]
  exact Matches.zero d m hs ((d.parallel_read n).zeros.mp hx)

end Device

/-- Every prescribed addition is respected once finitely many tests are included.
    A spare coordinate lets us handle dependent pairs without division. -/
theorem calibrate (h k : Dual A) : ∀ᶠ S : Tests A in atTop, Addition S (up h) (up k) := by
  by_cases gh : h = 0
  · subst h
    filter_upwards with S
    intro E _ _ _ d pr
    change d.image (0+up k) = d.image 0 + d.image (up k)
    simp
  by_cases gk : k = 0
  · subst k
    filter_upwards with S
    intro E _ _ _ d pr
    change d.image (up h+0) = d.image (up h) + d.image 0
    simp
  have comp : Pair (up h) (up k + axis A) := by
    intro x y
    obtain ⟨u,hx⟩ := probe gh x
    exact ⟨(u,y-k u),hx,by simp⟩
  have rest : ∀ᶠ S : Tests A in atTop, Addition S (up (h+k)) (axis A) := by
    by_cases g : h+k = 0
    · rw [g]
      filter_upwards with S
      intro E _ _ _ d pr
      change d.image (0+axis A) = d.image 0 + d.image (axis A)
      simp
    exact calibratePair (pair_axis g)
  filter_upwards [calibratePair comp,calibratePair (pair_axis gk),rest] with S s t r
  intro E _ _ _ d pr
  have e := s E d pr
  rw [t E d pr,← add_assoc,← up_add,r E d pr,up_add,← add_assoc] at e
  exact add_right_cancel e

theorem calibrateNeg (h : Dual A) : ∀ᶠ S : Tests A in atTop,
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (d : Device (Source A) E), d.Profiles S → d.read (-h) = -d.read h := by
  filter_upwards [calibrate (-h) h] with S p
  intro E _ _ _ d pr
  have e : d.read (-h+h) = d.read (-h) + d.read h := p E d pr
  rw [neg_add_cancel,Device.read_zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

end GridCode.Pen
end

/-! ## PenCoordinates -/
section
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

abbrev Space := ℝ × ℝ × ℝ × ℝ
abbrev Coord := Dual Space
abbrev Large := Source Space
abbrev TestSet := Tests Space
abbrev Instrument (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Device Large E

noncomputable def X : Coord := LinearMap.fst _ _ _
noncomputable def Y : Coord := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
noncomputable def W : Coord := (LinearMap.fst _ _ _).comp
  ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
noncomputable def Z : Coord := (LinearMap.snd _ _ _).comp
  ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

@[simp] theorem Xat (p : Space) : X p = p.1 := rfl
@[simp] theorem Yat (p : Space) : Y p = p.2.1 := rfl
@[simp] theorem Wat (p : Space) : W p = p.2.2.1 := rfl
@[simp] theorem Zat (p : Space) : Z p = p.2.2.2 := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def project (d : Instrument E) (x : E) : Space :=
  (d.read X x,d.read Y x,d.read W x,d.read Z x)

def Cal (S : TestSet) (h : Coord) : Prop :=
  test h ∈ S ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Instrument E), d.Profiles S → ∀ x, d.read h x = h (project d x)

def Exact (h : Coord) : Prop := ∀ᶠ S in atTop, Cal S h

theorem exactX : Exact X := (listed (test X)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩
theorem exactY : Exact Y := (listed (test Y)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩
theorem exactW : Exact W := (listed (test W)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩
theorem exactZ : Exact Z := (listed (test Z)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩

theorem exactZero : Exact 0 := by
  unfold Exact
  filter_upwards [listed (test (0 : Coord))] with S hs
  exact ⟨hs,fun _ _ _ _ _ _ _ => by simp⟩

theorem Exact.add {h k : Coord} (hh : Exact h) (hk : Exact k) : Exact (h+k) := by
  unfold Exact at *
  filter_upwards [hh,hk,calibrate h k,listed (test (h+k))] with S ah ak c l
  refine ⟨l,?_⟩
  intro E _ _ _ d pr x
  have t : d.read (h+k) = d.read h + d.read k := c E d pr
  rw [t,LinearMap.add_apply,ah.2 E d pr,ak.2 E d pr]
  rfl

theorem Exact.neg {h : Coord} (hh : Exact h) : Exact (-h) := by
  unfold Exact at *
  filter_upwards [hh,calibrateNeg h,listed (test (-h))] with S a c l
  refine ⟨l,?_⟩
  intro E _ _ _ d pr x
  rw [c E d pr,LinearMap.neg_apply,a.2 E d pr]
  rfl

theorem Exact.sub {h k : Coord} (hh : Exact h) (hk : Exact k) : Exact (h-k) := by
  rw [sub_eq_add_neg]
  exact hh.add hk.neg

theorem Exact.times {h : Coord} (hh : Exact h) (n : ℕ) : Exact ((n : ℝ) • h) := by
  induction n with
  | zero => simpa using exactZero
  | succ n ih => simpa [Nat.cast_succ,add_smul] using ih.add hh

variable [FiniteDimensional ℝ E]
theorem Cal.zero {S : TestSet} {h : Coord} (c : Cal S h) {d : Instrument E}
    (pr : d.Profiles S) {p : Large} {x : E} (m : d.Matches S x p)
    (z : h (project d x) = 0) : h p.1.1 = 0 :=
  d.calc_zero m c.1 ((c.2 E d pr x).trans z)

theorem Cal.positive {S : TestSet} {h : Coord} (c : Cal S h) {d : Instrument E}
    (pr : d.Profiles S) {p : Large} {x : E} (m : d.Matches S x p)
    (hpos : 0 < h p.1.1) : 0 < h (project d x) := by
  have hn : h ≠ 0 := by rintro rfl; simp at hpos
  rw [← c.2 E d pr x]
  exact d.sign_read hn ((m _ c.1 true).mpr hpos)

omit [FiniteDimensional ℝ E] in
theorem Cal.strict {S : TestSet} {h : Coord} (c : Cal S h) {d : Instrument E}
    {p : Large} {x : E} (m : d.Matches S x p)
    {b : Bool} (hpos : Sign b (h p.1.1)) : Sign b (d.read h x) := by
  have hn : h ≠ 0 := by rintro rfl; cases b <;> simp [Sign] at hpos
  exact d.sign_read hn ((m _ c.1 b).mpr hpos)

end GridCode.Pen
end

/-! ## PenFocus -/
section
/-! # Recovering many closure conditions from a single calibrated ray. -/
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Capture (d : Instrument E) (S : TestSet) (P : Space → Prop) : Set E :=
  {x | x ∈ d.D ∧ ∀ v, d.Matches S x v → P v.1.1}

def Near (d : Instrument E) (S : TestSet) (P : Space → Prop) (x : E) : Prop :=
  ∀ A : Set E, OpenCone A → Capture d S P ⊆ A → x ∈ closure A

theorem Near.scale {d : Instrument E} {S : TestSet} {P : Space → Prop} {x : E}
    (h : Near d S P x) {t : ℝ} (ht : 0 < t) : Near d S P (t • x) := by
  intro A op incl
  have m : MapsTo (fun p => t • p) A A := fun _ p => op.mul p ht
  exact m.closure (by fun_prop) (h A op incl)

theorem step_cross (f : E →ₗ[ℝ] ℝ) {x y : E} (l : Sign false (f x))
    (r : Sign true (f y)) : ∃ p ∈ segment ℝ x y, f p = 0 :=
  crossing f (oppose (by decide : false ≠ true) l r)

theorem stay_zero (f : E →ₗ[ℝ] ℝ) : Convex ℝ {p | f p = 0} :=
  fun _ hx _ hy _ _ ha hb e => on_segment hx hy ⟨_,_,ha,hb,e,rfl⟩

def Focused (S : TestSet) (t s r q : Coord) : Prop :=
  Cal S t ∧ Cal S s ∧ Cal S r ∧ Cal S q ∧
    ∀ i, row (test r) (test s) i ∈ S

theorem focus_tests {s t r q : Coord} (et : Exact t)
    (es : Exact s) (er : Exact r) (eq : Exact q) :
    ∀ᶠ S in atTop, Focused S t s r q := by
  unfold Exact at *
  filter_upwards [et,es,er,eq,listedFamily (row (test r) (test s))] with S at' as' ar aq hs
  exact ⟨at',as',ar,aq,hs⟩

variable [FiniteDimensional ℝ E]

theorem focus {S : TestSet} {t s r q : Coord} (tests : Focused S t s r q)
    (onto : ∀ a b c : ℝ, ∃ p, t p = 1 ∧ r p = a ∧ s p = b ∧ q p = c)
    {d : Instrument E} (pr : d.Profiles S) :
    ∃ x, 0 < t (project d x) ∧ r (project d x) = 0 ∧ s (project d x) = 0 ∧
      q (project d x) = 0 ∧ Near d S (fun p => r p = 0 ∧ q p = 0 ∧ 0 < s p) x := by
  obtain ⟨ct,cs,cr,cq,hs⟩ := tests
  let rows := row (test r) (test s)
  have pen := d.pencil pr hs
  let T := d.D ∩ d.U (test t) true
  let B := T ∩ {x | d.f (test q) x = 0}
  have sub : B ⊆ d.D := fun _ h => h.1.1
  have cvT : Convex ℝ T := d.cd.inter (d.sides _ _)
  have slice : Signs B (d.U ∘ rows) (d.f ∘ rows) :=
    ⟨cvT.inter (stay_zero _),pen.opens,pen.sides,pen.strict,fun x hx => pen.law x (sub hx)⟩
  have both (v : V) (b : Bool) : ∃ x ∈ T, Sign b (d.f (test q) x) ∧
      ∀ j, x ∈ d.U (rows j) (corner v j) := by
    obtain ⟨p,tp,rp,sp,qp⟩ := onto (cx v) (cy v) (if b then 1 else -1)
    obtain ⟨x,dx,m⟩ := pr.forth ((p,0),0)
    refine ⟨x,⟨dx,(m _ ct.1 _).mpr (show Sign true (t p) from by simp [Sign,tp])⟩,
      d.sign ((m _ cq.1 _).mpr ?_),?_⟩
    · cases b <;> simp [Sign,qp]
    · have a : test r ((p,0),0) = cx v := rp
      have z : test s ((p,0),0) = cy v := sp
      exact fun j => (m _ (hs j) _).mpr (samples a z j)
  have obtainW (v : V) : ∃ x ∈ B, ∀ j, x ∈ d.U (rows j) (corner v j) := by
    obtain ⟨x,tx,qx,hx⟩ := both v false
    obtain ⟨y,ty,qy,hy⟩ := both v true
    obtain ⟨p,g,z⟩ := step_cross _ qx qy
    exact ⟨p,⟨cvT.segment_subset tx ty g,z⟩,fun j =>
      (d.sides _ _).segment_subset (hx j) (hy j) g⟩
  choose pt pm pc using obtainW
  obtain ⟨x,hx,zero,cl⟩ := slice.triangle (q := pt) (fun v => ⟨pm v,pc v⟩)
  have bx := hx.1
  have rn : r ≠ 0 := by
    obtain ⟨u,_,iu,_⟩ := onto 1 1 1
    intro e
    simp [e] at iu
  have sn : s ≠ 0 := by
    obtain ⟨u,_,_,iu,_⟩ := onto 1 1 1
    intro e
    simp [e] at iu
  have qn : q ≠ 0 := by
    obtain ⟨u,_,_,_,iu⟩ := onto 1 1 1
    intro e
    simp [e] at iu
  obtain ⟨p,m⟩ := pr.back x (sub bx)
  refine ⟨x,ct.positive pr m ((m _ ct.1 true).mp bx.1.2),?_,?_,?_,?_⟩
  · rw [← cr.2 E d pr,(d.parallel_read rn).zeros]
    simpa [rows] using zero 0
  · rw [← cs.2 E d pr,(d.parallel_read sn).zeros]
    simpa [rows] using zero 2
  · rw [← cq.2 E d pr,(d.parallel_read qn).zeros]
    exact bx.2
  intro A _ inc
  apply closure_mono _ (cl 0 true)
  intro y ry
  have by' := ry.1.1
  apply inc
  refine ⟨sub by',?_⟩
  intro v mv
  have zr : d.f (test r) y = 0 := by simpa [rows] using ry.2.1
  have sy : y ∈ d.U (test s) true := by
    simpa [rows,mark] using ry.2.2 2 (by decide)
  exact ⟨Device.Matches.zero d mv cr.1 zr, Device.Matches.zero d mv cq.1 by'.2,
    (mv _ cs.1 true).mp sy⟩


end GridCode.Pen
end

/-! ## PenLift -/
section
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

inductive Shift where
  | base | sx | sy | sw
deriving DecidableEq

instance : Fintype Shift := ⟨{.base,.sx,.sy,.sw},by intro i; cases i <;> simp⟩

namespace Shift
noncomputable def xx : Shift → Coord
  | sx => X+Z
  | _ => X
noncomputable def yy : Shift → Coord
  | sy => Y+Z
  | _ => Y
noncomputable def ww : Shift → Coord
  | sw => W+Z
  | _ => W
noncomputable def tt : Shift → Coord
  | base => Z
  | _ => -Z

noncomputable def point : Shift → Space
  | base => (0,0,0,1)
  | sx => (1,0,0,-1)
  | sy => (0,1,0,-1)
  | sw => (0,0,1,-1)

def Beam (i : Shift) (m n : ℕ) (p : Space) : Prop :=
  0 < i.ww p ∧ i.xx p = (m:ℝ)*i.ww p ∧ i.yy p = (n:ℝ)*i.ww p

noncomputable def rr (i : Shift) (m : ℕ) : Coord := i.xx - (m:ℝ) • i.ww
noncomputable def qq (i : Shift) (n : ℕ) : Coord := i.yy - (n:ℝ) • i.ww

theorem focusList (i : Shift) (m n : ℕ) :
    ∀ᶠ S in atTop, Focused S i.tt i.ww (i.rr m) (i.qq n) := by
  have ht : Exact i.tt := by cases i <;> first | exact exactZ | exact exactZ.neg
  have hx : Exact i.xx := by cases i <;> first | exact exactX | exact exactX.add exactZ
  have hy : Exact i.yy := by cases i <;> first | exact exactY | exact exactY.add exactZ
  have hw : Exact i.ww := by cases i <;> first | exact exactW | exact exactW.add exactZ
  exact focus_tests ht hw (hx.sub (hw.times m)) (hy.sub (hw.times n))

theorem onto (i : Shift) (m n : ℕ) (a b c : ℝ) :
    ∃ p, i.tt p = 1 ∧ i.rr m p = a ∧ i.ww p = b ∧ i.qq n p = c := by
  refine ⟨i.point + ((a+m*b,c+n*b,b,0) : Space),?_⟩
  cases i <;> simp [point,tt,rr,qq,xx,yy,ww]
  constructor <;> ring

theorem focused_point {i : Shift} {p : Space} {m n : ℕ} (hr : i.rr m p = 0)
    (hs : i.ww p = 0) (hq : i.qq n p = 0) : p = i.tt p • i.point := by
  have hx : i.xx p = 0 := by simpa [rr,hs] using hr
  have hy : i.yy p = 0 := by simpa [qq,hs] using hq
  rcases p with ⟨x,y,w,z⟩
  cases i <;> simp [xx,yy,ww,tt,point] at hx hy hs ⊢ <;> grind

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem lift {i : Shift} {m n : ℕ} {S : TestSet} (g : Focused S i.tt i.ww (i.rr m) (i.qq n))
    {d : Instrument E} (pr : d.Profiles S) :
    ∃ x, project d x = i.point ∧ Near d S (i.Beam m n) x := by
  obtain ⟨x,hx,hr,hs,hq,cap⟩ := focus g (i.onto m n) pr
  refine ⟨(i.tt (project d x))⁻¹ • x,?_,?_⟩
  · rw [show project d ((i.tt (project d x))⁻¹ • x) =
        (i.tt (project d x))⁻¹ • project d x by simp [project]]
    exact (congrArg (fun u : Space => (i.tt (project d x))⁻¹ • u)
      (focused_point hr hs hq)).trans (inv_smul_smul₀ hx.ne' _)
  intro A ca inc
  apply cap.scale (inv_pos.mpr hx) A ca
  intro y hy
  apply inc
  refine ⟨hy.1,?_⟩
  intro p match'
  obtain ⟨r,s,w⟩ := hy.2 p match'
  simp only [rr,qq,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero] at r s
  exact ⟨w,r,s⟩

end Shift

end GridCode.Pen
end

/-! ## PenFrame -/
section
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : TestSet} {m n : ℕ} {d : Instrument E}

structure Lifts (d : Instrument E) (S : TestSet) (m n : ℕ) where
  site : Shift → E
  exact_site : ∀ i, project d (site i) = i.point
  near : ∀ i, Near d S (i.Beam m n) (site i)

theorem common (m n : ℕ) : ∀ᶠ S : TestSet in atTop,
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (d : Instrument E), d.Profiles S → Nonempty (Lifts d S m n) := by
  filter_upwards [eventually_all.mpr (fun i => Shift.focusList i m n)] with S h
  intro E _ _ _ d pr
  choose p k c using fun i => Shift.lift (h i) pr
  exact ⟨⟨p,k,c⟩⟩

noncomputable def Lifts.frame (p : Lifts d S m n) : Frame E where
  x := d.read X
  y := d.read Y
  w := d.read W
  z := d.read Z
  a := p.site .base
  bx := p.site .sx
  byy := p.site .sy
  bw := p.site .sw
  za := congrArg Z (p.exact_site .base)
  xa := congrArg X (p.exact_site .base)
  ya := congrArg Y (p.exact_site .base)
  wa := congrArg W (p.exact_site .base)
  zbx := congrArg Z (p.exact_site .sx)
  xbx := congrArg X (p.exact_site .sx)
  ybx := congrArg Y (p.exact_site .sx)
  wbx := congrArg W (p.exact_site .sx)
  zby := congrArg Z (p.exact_site .sy)
  xby := congrArg X (p.exact_site .sy)
  yby := congrArg Y (p.exact_site .sy)
  wby := congrArg W (p.exact_site .sy)
  zbw := congrArg Z (p.exact_site .sw)
  xbw := congrArg X (p.exact_site .sw)
  ybw := congrArg Y (p.exact_site .sw)
  wbw := congrArg W (p.exact_site .sw)

/-- A prescribed seed is obtained by successively crossing three separators,
    retaining every common active label along each joining segment. -/
theorem trim {A : Set E} {h : Dual Large} (cv : Convex ℝ A)
    (pos : ∀ b, ∃ x ∈ A, x ∈ d.U h b) : ∃ x ∈ A, d.f h x = 0 := by
  obtain ⟨x,hx,fx⟩ := pos false
  obtain ⟨y,hy,fy⟩ := pos true
  obtain ⟨p,k,e⟩ := step_cross (d.f h) (d.sign fx) (d.sign fy)
  exact ⟨p,cv.segment_subset hx hy k,e⟩

theorem three {A : Set E} {r s u : Dual Large} (cv : Convex ℝ A)
    (pos : ∀ a b c, ∃ x ∈ A, x ∈ d.U r a ∧ x ∈ d.U s b ∧ x ∈ d.U u c) :
    ∃ x ∈ A, d.f r x = 0 ∧ d.f s x = 0 ∧ d.f u x = 0 := by
  have first (a b : Bool) : ∃ x ∈ A ∩ d.U r a ∩ d.U s b, d.f u x = 0 := by
    apply trim ((cv.inter (d.sides _ _)).inter (d.sides _ _))
    intro c
    obtain ⟨x,h,ha,hb,hc⟩ := pos a b c
    exact ⟨x,⟨⟨h,ha⟩,hb⟩,hc⟩
  have second (a : Bool) : ∃ x ∈ A ∩ d.U r a ∩ {x | d.f u x = 0}, d.f s x = 0 := by
    apply trim ((cv.inter (d.sides _ _)).inter (stay_zero _))
    intro b
    obtain ⟨x,⟨h,hb⟩,z⟩ := first a b
    exact ⟨x,⟨h,z⟩,hb⟩
  have last : ∃ x ∈ A ∩ {x | d.f u x = 0} ∩ {x | d.f s x = 0}, d.f r x = 0 := by
    apply trim ((cv.inter (stay_zero _)).inter (stay_zero _))
    intro a
    obtain ⟨x,⟨⟨h,ha⟩,z⟩,e⟩ := second a
    exact ⟨x,⟨⟨h,z⟩,e⟩,ha⟩
  obtain ⟨x,⟨⟨h,z⟩,s⟩,r⟩ := last
  exact ⟨x,h,r,s,z⟩

def SeedSigns (d : Instrument E) (G : Set E) : Prop :=
  ∀ a b c, ∃ x ∈ G ∩ d.U (test W) true,
    x ∈ d.U (test (X-W)) a ∧ x ∈ d.U (test (Y-W)) b ∧ x ∈ d.U (test Z) c

theorem open_convex {A : Set E} (h : OpenCone A) : Convex ℝ A := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with az|ap
  · subst a; simp at hab; simpa [hab] using hy
  rcases hb.eq_or_lt with bz|bp
  · subst b; simp at hab; simpa [hab] using hx
  exact h.add (h.mul hx ap) (h.mul hy bp)

variable [FiniteDimensional ℝ E]

theorem seed (pr : d.Profiles S) (sx : Cal S (X-W)) (sy : Cal S (Y-W))
    (sz : Cal S Z) (p : Lifts d S m n) {G : Set E} (cone : OpenCone G)
    (pos : SeedSigns d G) : Nonempty (GridCode.Seed p.frame G) := by
  obtain ⟨x,⟨g,w⟩,a,b,c⟩ := three ((open_convex cone).inter (d.sides _ _)) pos
  have wn : W ≠ 0 := by
    intro e
    have := DFunLike.congr_fun e (0,0,1,0)
    simp at this
  have wp : 0 < d.read W x := d.sign_read wn w
  have lin {h : Coord} (c : Cal S h) (z : d.f (test h) x = 0) : h (project d x) = 0 := by
    by_cases hn : h = 0
    · simp [hn]
    rw [← c.2 E d pr x]
    exact (d.parallel_read hn).zeros.mpr z
  have ex : d.read X x = d.read W x := sub_eq_zero.mp (lin sx a)
  have ey : d.read Y x = d.read W x := sub_eq_zero.mp (lin sy b)
  have ez : d.read Z x = 0 := lin sz c
  exact ⟨⟨(d.read W x)⁻¹ • x,cone.mul g (inv_pos.mpr wp),
    by simp [Lifts.frame,ex,wp.ne'],by simp [Lifts.frame,ey,wp.ne'],
    by simp [Lifts.frame,wp.ne'],by simp [Lifts.frame,ez]⟩⟩

end GridCode.Pen
end

/-! ## WideModel -/
section
/-! # Carriers for finitely many positive integer dilations of any size. -/
namespace GridCode.Model
open Set

structure Width where
  e : ℝ
  pos : 0 < e
  small : e ≤ 1/100

variable {T : Type*} (d : Width)

def Thin (x y : ℝ) : Prop := Carrier x (y-1/100+d.e)
def Hue (a : ℕ → T) (s : T) (x y : ℝ) : Prop := Color a s x (y-1/100+d.e)

theorem thin_seed : Thin d 1 1 := by
  refine ⟨by norm_num,?_⟩
  rintro (_|n) <;> simp only [chord,Nat.cast_succ,Nat.cast_zero] <;> nlinarith [d.pos]

theorem thin_above {x y : ℝ} (hx : 1/2 < x) (hy : x^2+1 < y) : Thin d x y := by
  refine ⟨hx,?_⟩
  intro n
  unfold chord
  nlinarith [sq_nonneg (x-((n:ℝ)+1/2)),d.pos]

theorem hue_above (a : ℕ → T) (s : T) {x y : ℝ} (hx : 1/2 < x) (hy : x^2+1 < y) :
    Hue d a s x y := by
  refine ⟨thin_above d hx hy,?_⟩
  intro n _ _
  unfold tangent
  nlinarith [sq_nonneg (x-(n:ℝ)),d.pos]

theorem thin_step {x y : ℝ} (h : Thin d x y) : Thin d (x+1) (y+2*x+1) := by
  unfold Thin
  rw [show y+2*x+1-1/100+d.e = y-1/100+d.e + 2*x+1 by ring]
  exact translate h

theorem thin_center {x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : Thin d x y)
    (e : ¬ Exceptional x y) (near : |x-(n:ℝ)| < 1/50) :
    |x-(n:ℝ)| < 2*d.e := by
  have hy : y ≤ x^2 := le_of_not_gt (fun p => e ⟨(pos h).1,p⟩)
  rcases abs_lt.mp near with ⟨l,r⟩
  apply abs_lt.mpr
  constructor
  · have g := h.2 (n-1)
    rw [chord,Nat.cast_sub hn,Nat.cast_one] at g
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-x by linarith [d.pos])
      (show 0 ≤ x-(n:ℝ)+1/2 by linarith)]
  · have g := h.2 n
    rw [chord] at g
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ x-(n:ℝ) by linarith [d.pos])
      (show 0 ≤ (n:ℝ)-x+1/2 by linarith)]

theorem thin_color (a : ℕ → T) {x y : ℝ}
    (h : Thin d x y) (e : ¬ Exceptional x y) :
    ∃ n : ℕ, 1 ≤ n ∧ |x-(n:ℝ)| < 2*d.e ∧
      ∀ s : T, Hue d a s x y ↔ s = a n := by
  have no : ¬ Exceptional x (y-1/100+d.e) :=
    fun q => e ⟨q.1,by linarith [q.2,d.small]⟩
  obtain ⟨n,hn,b,c⟩ := one_color a h no
  exact ⟨n,hn,thin_center d hn h e b,c⟩

theorem thin_relay {a : ℕ → T} {R : T → T → Prop} {x y : ℝ} {k : ℕ}
    (kk : 1 ≤ k) (hk : (1+(k:ℝ))*(2*d.e) < 1) (edge : ∀ n, 1 ≤ n → R (a n) (a (k*n)))
    {b c : T} (h : Hue d a c x y) (e : ¬ Exceptional x y)
    (v : Hue d a b (x/k) (y/(k:ℝ)^2)) : R b c := by
  have kp : (0 : ℝ) < k := by exact_mod_cast kk
  obtain ⟨n,_,hn,Hn⟩ := thin_color d a h.1 e
  have eb : ¬ Exceptional (x/k) (y/(k:ℝ)^2) := by
    intro p
    have hl := p.2
    rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos kp)] at hl
    exact e ⟨(pos h.1).1,hl⟩
  obtain ⟨m,hm,near,Hm⟩ := thin_color d a v.1 eb
  have key : n = k*m := by
    rcases abs_lt.mp hn with ⟨u,l⟩
    rcases abs_lt.mp near with ⟨q,t⟩
    rw [lt_sub_iff_add_lt, lt_div_iff₀ kp] at q
    rw [sub_lt_iff_lt_add, div_lt_iff₀ kp] at t
    by_contra ne
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · have p : (n:ℝ)+1 ≤ ↑(k*m) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      linarith
    · have p : (↑(k*m):ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      linarith
  rw [(Hm b).mp v,(Hn c).mp h,key]
  exact edge m hm

def Two (P : ℝ → ℝ → Prop) : Prop :=
  IsOpen {p : ℝ × ℝ | P p.1 p.2} ∧ Convex ℝ {p : ℝ × ℝ | P p.1 p.2}

theorem shift {P : ℝ → ℝ → Prop} (h : Two P) : Two (fun x y => P x (y-1/100+d.e)) := by
  refine ⟨h.1.preimage (f := fun v : ℝ × ℝ => (v.1,v.2-1/100+d.e)) (by fun_prop),?_⟩
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu a b ha hb eq
  change P (a*x + b*u) (a*y + b*v-1/100+d.e)
  rw [show a*y + b*v-1/100+d.e = a*(y-1/100+d.e) + b*(v-1/100+d.e) by
    linarith only [eq,congrArg (fun t => t * d.e) eq]]
  exact h.2 (x := (x,y-1/100+d.e)) (y := (u,v-1/100+d.e)) hx hu ha hb eq

theorem twoThin : Two (Thin d) := shift d ⟨openG,convexG⟩
theorem twoHue (a : ℕ → T) (s : T) : Two (Hue d a s) :=
  shift d ⟨openColor a s,convexColor a s⟩
theorem twoExc : Two Exceptional := ⟨openE,convexE⟩

end GridCode.Model
end

/-! ## WidePlane -/
section
namespace GridCode.Board
open Set Filter Topology Pen Model
open scoped Classical

abbrev Field := ℝ → ℝ → Prop

def shade (Q : Field) (u : Shift) (p : Space) : Prop :=
  0 < u.ww p ∧ Q (u.xx p / u.ww p) (u.yy p / u.ww p)

def Region {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E → Prop) : Prop :=
  IsOpen {x | P x} ∧ Convex ℝ {x | P x}

theorem Region.pull {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P : F → Prop}
    (h : Region P) (f : E →ₗ[ℝ] F) : Region (fun x => P (f x)) :=
  ⟨h.1.preimage f.continuous_of_finiteDimensional,h.2.linear_preimage f⟩

theorem shade_geom {Q : Field} (h : Two Q) (u : Shift) : Region (shade Q u) := by
  let f := (u.xx.prod u.yy).prod u.ww
  have c := cone_hom h.1 h.2
  have s : Region (fun p => p ∈ hom {v : ℝ × ℝ | Q v.1 v.2}) := ⟨c.op,open_convex c⟩
  have e : shade Q u = fun p => f p ∈ hom {v : ℝ × ℝ | Q v.1 v.2} := by
    funext p
    change (0 < u.ww p ∧ Q _ _) =
      (0 < u.ww p ∧ Q ((u.ww p)⁻¹ * u.xx p) ((u.ww p)⁻¹ * u.yy p))
    rw [div_eq_inv_mul,div_eq_inv_mul]
  rw [e]
  exact s.pull f

def Tmid (d : Width) (x y : ℝ) : Prop := Thin d x (y-2*x-1)
def Emid (k x y : ℝ) : Prop := Exceptional (x/k) y
def rise (k : ℝ) (Q : Field) (x y : ℝ) : Prop := Q x (y/k^2)
def arrive (k : ℝ) (Q : Field) (x y : ℝ) : Prop := Q (x/k) (y/k^2)

theorem twoT (d : Width) : Two (Tmid d) := by
  refine ⟨(twoThin d).1.preimage (f := fun v : ℝ × ℝ => (v.1,v.2-2*v.1-1)) (by fun_prop),?_⟩
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu a b ha hb eq
  change Thin d (a*x+b*u) (a*y+b*v-2*(a*x+b*u)-1)
  rw [show a*y+b*v-2*(a*x+b*u)-1 = a*(y-2*x-1)+b*(v-2*u-1) by linarith only [eq]]
  exact (twoThin d).2 (x := (x,y-2*x-1)) (y := (u,v-2*u-1)) hx hu ha hb eq

theorem twoXY {Q : Field} (h : Two Q) (k l : ℝ) : Two (fun x y => Q (x/k) (y/l)) := by
  refine ⟨h.1.preimage (f := fun v : ℝ × ℝ => (v.1/k,v.2/l)) (by fun_prop),?_⟩
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu a b ha hb eq
  change Q ((a*x+b*u)/k) ((a*y+b*v)/l)
  rw [show (a*x+b*u)/k = a*(x/k)+b*(u/k) by ring,
      show (a*y+b*v)/l = a*(y/l)+b*(v/l) by ring]
  exact h.2 (x := (x/k,y/l)) (y := (u/k,v/l)) hx hu ha hb eq

theorem twoE (k : ℝ) : Two (Emid k) := by simpa [Emid] using! twoXY twoExc k 1
theorem twoRise {Q : Field} (h : Two Q) (k : ℝ) : Two (rise k Q) := by
  simpa [rise] using! twoXY h 1 (k^2)
theorem twoArrive {Q : Field} (h : Two Q) (k : ℝ) : Two (arrive k Q) :=
  twoXY h k (k^2)

variable {J T : Type}

/-- A common slope, height and tolerance for a finite family of dilations. -/
structure Size (k : J → ℕ) where
  d : Width
  m : ℕ
  n : ℕ
  floor : 1 ≤ (m:ℝ)
  base : (m:ℝ)^2 + 2*m+2 < n
  fine : ∀ j, (1+(k j:ℝ))*(2*d.e) < 1
  left : ∀ j, 1/2 < (m:ℝ)/k j
  high : ∀ j, (m:ℝ)^2+1 < (n:ℝ)/(k j:ℝ)^2
  lo : ∀ j, 1 ≤ (k j:ℝ)

theorem size_exists [Finite J] (k : J → ℕ) (hk : ∀ j, 1 ≤ k j) :
    Nonempty (Size k) := by
  let _ := Fintype.ofFinite J
  let m := Finset.univ.sup k + 1
  have h (j : J) : (k j:ℝ) ≤ (m:ℝ) := by
    have v : k j ≤ m := (Finset.le_sup (f := k) (Finset.mem_univ j)).trans (Nat.le_succ _)
    exact_mod_cast v
  have kl (j : J) : (1:ℝ) ≤ k j := by exact_mod_cast hk j
  have km : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_pos (Finset.univ.sup k))
  obtain ⟨n,hn⟩ := exists_nat_gt (((m:ℝ)^2+1)*(m:ℝ)^2 + ((m:ℝ)^2 +2*m + 2))
  let d : Width := ⟨1/(100*(1+(m:ℝ))),by positivity,
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))⟩
  refine ⟨⟨d,m,n,km,?_,?_,?_,?_,kl⟩⟩
  · linarith [show 0 ≤ ((m:ℝ)^2+1)*(m:ℝ)^2 by positivity]
  · intro j
    change (1+(k j:ℝ))*(2*(1/(100*(1+(m:ℝ))))) < 1
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [h j]
  · intro j
    rw [lt_div_iff₀ (by linarith [kl j])]
    linarith [h j]
  · intro j
    rw [lt_div_iff₀ (sq_pos_of_pos (by linarith [kl j]))]
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (h j) 2)
      (show 0 ≤ (m:ℝ)^2 + 1 by positivity)
    linarith [sq_nonneg (m:ℝ)]

namespace Size
variable {k : J → ℕ} (s : Size k)

include s
theorem pos (j : J) : (0:ℝ) < k j := by linarith [s.lo j]

theorem short (j : J) : (s.m:ℝ)/(k j) ≤ s.m := by
  rw [div_le_iff₀ (s.pos j)]
  nlinarith [s.floor,s.lo j]

theorem commonX {Q : Field} (h : ∀ x y : ℝ, 1/2 < x → x^2+1 < y → Q x y)
    (j : J) : arrive (k j) Q s.m s.n := by
  apply h _ _ (s.left j)
  have a := pow_le_pow_left₀ (show 0 ≤ (s.m:ℝ)/k j by positivity) (s.short j) 2
  linarith [s.high j]
end Size
end GridCode.Board
end

/-! ## WideStep -/
section
namespace GridCode.Board
open Set Filter Topology Pen Model
open scoped Classical

def Step (P Q : Field) (i : Shift) (H : Coord) : Prop :=
  ∀ p, shade P .base p → (Z - H) p = 0 → shade Q i p

theorem from_beam {P : Field} {m n : ℕ} (h : P m n) {p : Space} {i : Shift}
    (b : i.Beam m n p) : shade P i p := by
  refine ⟨b.1,?_⟩
  rwa [b.2.1,b.2.2,mul_div_cancel_right₀ _ b.1.ne',mul_div_cancel_right₀ _ b.1.ne']

theorem base_of_zero {p : Space} {i : Shift} {P : Field} (h : shade P i p)
    (e : Z p = 0) : shade P .base p := by
  cases i <;> simpa [shade,Shift.ww,Shift.xx,Shift.yy,show p.2.2.2 = 0 from e] using h

noncomputable def plus : Coord := (2:ℝ) • X + W
noncomputable def moveX (k : ℕ) : Coord := ((k : ℝ)-1) • X
noncomputable def moveY (k : ℕ) : Coord := ((k : ℝ)^2-1) • Y
noncomputable def moveW (k : ℕ) : Coord := ((k : ℝ)^2-1) • W
noncomputable def bound : Coord := Y + W - (2:ℝ) • X

theorem exactPlus : Exact plus := by
  have h := (exactX.times 2).add exactW
  norm_num at h
  exact h

theorem exactBound : Exact bound := by
  have h := (exactY.add exactW).sub (exactX.times 2)
  norm_num at h
  exact h

theorem exactTimes {u : Coord} (h : Exact u) (k : ℕ) : Exact (((k:ℝ)^2-1) • u) := by
  rw [sub_smul ((k:ℝ)^2) 1 u,one_smul,← Nat.cast_pow]
  exact (h.times (k^2)).sub h
theorem exactMoveX (k : ℕ) : Exact (moveX k) := by
  rw [moveX,sub_smul (k:ℝ) 1 X,one_smul]
  exact (exactX.times k).sub exactX

theorem plus_step (d : Width) : Step (Thin d) (Tmid d) .sy plus := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Thin d (x/w) (y/w) at h
  simp only [LinearMap.sub_apply,plus,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Xat,Wat,Zat,sub_eq_zero] at e
  refine ⟨hw,?_⟩
  change Thin d (x/w) ((y+z)/w-2*(x/w)-1)
  rwa [show (y+z)/w-2*(x/w)-1 = y/w by rw [e];field_simp;ring]

theorem next_step (d : Width) : Step (Tmid d) (Thin d) .sx W := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Thin d (x/w) (y/w-2*(x/w)-1) at h
  have ez : z = w := sub_eq_zero.mp e
  refine ⟨hw,?_⟩
  change Thin d ((x+z)/w) (y/w)
  have t := thin_step d h
  rwa [show y/w-2*(x/w)-1 + 2*(x/w)+1 = y/w by ring,
    show x/w+1 = (x+z)/w by rw [ez]; field_simp] at t

theorem rise_step (Q : Field) (k : ℕ) (kp : (0 : ℝ) < k) :
    Step Q (rise k Q) .sy (moveY k) := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Q (x/w) (y/w) at h
  have ez : z = ((k:ℝ)^2-1)*y := sub_eq_zero.mp e
  refine ⟨hw,?_⟩
  change Q (x/w) (((y+z)/w)/(k:ℝ)^2)
  rwa [show ((y+z)/w)/(k:ℝ)^2 = y/w by rw [ez];field_simp;ring]

theorem across {P Q : Field} (k : ℕ)
    (incl : ∀ x y, P x y → Q ((x*k)/k) y) :
    Step P (fun x y => Q (x/k) y) .sx (moveX k) := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change P (x/w) (y/w) at h
  have ez : z = ((k:ℝ)-1)*x := sub_eq_zero.mp e
  refine ⟨hw,?_⟩
  change Q (((x+z)/w)/k) (y/w)
  rw [show (x+z)/w = x/w*k by rw [ez]; ring]
  exact incl _ _ h

theorem across_self (P : Field) (k : ℕ) (kp : (0:ℝ) < k) :
    Step P (fun x y => P (x/k) y) .sx (moveX k) :=
  across k (fun x y h => by rwa [mul_div_cancel_right₀ _ kp.ne'])

theorem drop_step (k : ℕ) (kp : (0:ℝ) < k) :
    Step (Emid k) Exceptional .sw (moveW k) := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Exceptional (x/w/k) (y/w) at h
  have ez : z = ((k:ℝ)^2-1)*w := sub_eq_zero.mp e
  have t := reroute h kp
  change 0 < w+z ∧ Exceptional (x/(w+z)) (y/(w+z))
  rw [show w+z = w*(k:ℝ)^2 by rw [ez];ring]
  refine ⟨by positivity,?_⟩
  rwa [show x/w/k/k = x/(w*(k:ℝ)^2) by field_simp,
      show y/w/(k:ℝ)^2 = y/(w*(k:ℝ)^2) by field_simp] at t

end GridCode.Board
end

/-! ## WidePanel -/
section
namespace GridCode.Board
open Set Filter Topology Pen Model
open scoped Classical

variable {J B A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : Instrument E} {k : J → ℕ} {s : Size k} {S : TestSet}

structure Ready (s : Size k) (S : TestSet) : Prop where
  lifts : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (d : Instrument E), d.Profiles S → Nonempty (Lifts d S s.m s.n)
  z : Cal S Z
  xw : Cal S (X-W)
  yw : Cal S (Y-W)
  w : Cal S W
  ex : Cal S bound
  p : Cal S (Z-plus)
  u : Cal S (Z-W)
  dx : ∀ i, Cal S (Z-moveX (k i))
  dy : ∀ i, Cal S (Z-moveY (k i))
  dw : ∀ i, Cal S (Z-moveW (k i))

theorem ready [Finite J] (s : Size k) : ∀ᶠ S in atTop, Ready s S := by
  have rx : ∀ᶠ S in atTop, ∀ i, Cal S (Z-moveX (k i)) :=
    eventually_all.mpr fun i => exactZ.sub (exactMoveX (k i))
  have ry : ∀ᶠ S in atTop, ∀ i, Cal S (Z-moveY (k i)) :=
    eventually_all.mpr fun i => exactZ.sub (exactTimes exactY (k i))
  have rw : ∀ᶠ S in atTop, ∀ i, Cal S (Z-moveW (k i)) :=
    eventually_all.mpr fun i => exactZ.sub (exactTimes exactW (k i))
  have a := exactZ
  have b := exactX.sub exactW
  have c := exactY.sub exactW
  have e := exactW
  have f := exactBound
  have g := exactZ.sub exactPlus
  have h := exactZ.sub exactW
  unfold Exact at a b c e f g h
  filter_upwards [common s.m s.n,a,b,c,e,f,g,h,rx,ry,rw] with S l a b c e f g h i j r
  exact ⟨l,a,b,c,e,f,g,h,i,j,r⟩

abbrev Panel (B E : Type) := B → Shift → Set E

/-- A single point has a simultaneous source explanation for these labels.
    The choice of source parameters is allowed to change with the point. -/
structure Models (s : Size k) (S : TestSet) (d : Instrument E)
    (Q : A → B → Field) (U : Panel B E) : Prop where
  pr : d.Profiles S
  cone : ∀ b u, OpenCone (U b u)
  inside : ∀ b u, U b u ⊆ d.D
  covers : ∀ a b, Q a b s.m s.n
  matchAt : ∀ x ∈ d.D, ∃ p, d.Matches S x p ∧ ∃ a,
    ∀ b i, x ∈ U b i ↔ shade (Q a b) i p.1.1

namespace Models
variable {Q : A → B → Field} {U : Panel B E}
    (v : Models s S d Q U) (r : Ready s S) (l : Lifts d S s.m s.n)

include v in
theorem near (l : Lifts d S s.m s.n) (b : B) (u : Shift) :
    l.site u ∈ closure (U b u) := by
  apply l.near u _ (v.cone b u)
  intro x hx
  obtain ⟨p,m,a,e⟩ := v.matchAt x hx.1
  exact (e b u).mpr (from_beam (v.covers a b) (hx.2 p m))

variable [FiniteDimensional ℝ E]

noncomputable def pass (v : Models s S d Q U) (r : Ready s S) (l : Lifts d S s.m s.n)
    {b c : B} {i : Shift} {H : Coord} {g : ℝ → ℝ → ℝ → ℝ}
    (ch : Cal S (Z-H)) (step : ∀ a, Step (Q a b) (Q a c) i H)
    (form : ∀ x y w z, H (x,y,w,z) = g x y w) :
    Pass l.frame (U b .base) (U c .base) (l.site i) g where
  middle := U c i
  src := v.cone _ _
  mid := v.cone _ _
  sourceCenter := v.near l b .base
  targetCenter := v.near l c i
  first := by
    intro x h e
    obtain ⟨p,m,a,t⟩ := v.matchAt x (v.inside _ _ h)
    have z : (Z-H) (project d x) = 0 := by
      rw [LinearMap.sub_apply,sub_eq_zero]
      exact e.trans (form _ _ _ _).symm
    exact (t c i).mpr (step a _ ((t b .base).mp h) (ch.zero v.pr m z))
  second := by
    intro x h e
    obtain ⟨p,m,a,t⟩ := v.matchAt x (v.inside _ _ h)
    exact (t _ _).mpr (base_of_zero ((t _ _).mp h) (r.z.zero v.pr m e))

noncomputable def forward (v : Models s S d Q U) (r : Ready s S) (l : Lifts d S s.m s.n)
    {b c e : B} (i : J) (fr : ∀ a, Q a c = rise (k i) (Q a b))
    (arr : ∀ a, Q a e = arrive (k i) (Q a b)) :
    Forward l.frame (U b .base) (U e .base) (k i) where
  mid := U c .base
  fy := v.pass r l (b := b) (c := c) (i := .sy) (r.dy i) (fun a => by
    rw [fr]; exact rise_step _ _ (s.pos i)) (fun _ _ _ _ => rfl)
  fx := v.pass r l (b := c) (c := e) (i := .sx) (r.dx i) (fun a => by
    rw [fr,arr]; exact across_self _ _ (s.pos i)) (fun _ _ _ _ => rfl)

end Models
end GridCode.Board
end

/-! ## BoardState -/
section
/-!
# Finite types of labels for arithmetic on a fixed list of dilations
-/
namespace GridCode.Board
open Pen Model Set
open scoped Classical

variable {J T : Type} {k : J → ℕ}

structure Rules (J T : Type) where
  start : T → Prop
  edge : J → T → T → Prop
  goal : T → Prop

inductive Reach (k : J → ℕ) : ℕ → Prop where
  | start : Reach k 1
  | step (i : J) {n : ℕ} : Reach k n → Reach k (k i * n)

theorem Reach.pos (s : Size k) {n : ℕ} (h : Reach k n) : 0 < n := by
  induction h with
  | start => exact Nat.one_pos
  | step i _ a =>
    have kp : 0 < k i := by exact_mod_cast s.pos i
    exact Nat.mul_pos kp a

theorem Reach.pow (i : J) (e : ℕ) : Reach k (k i ^ e) := by
  induction e with
  | zero => simp [Reach.start]
  | succ n ih => rw [pow_succ']; exact .step i ih

structure Run (k : J → ℕ) (r : Rules J T) where
  val : ℕ → T
  init : r.start (val 1)
  next : ∀ i n, 1 ≤ n → r.edge i (val n) (val (k i*n))

structure PartialRun (k : J → ℕ) (r : Rules J T) where
  val : ℕ → T
  init : r.start (val 1)
  next : ∀ i n, Reach k n → r.edge i (val n) (val (k i*n))

def Good (k : J → ℕ) (r : Rules J T) (i : J) (e : ℕ) : Prop :=
  ∃ a : Run k r, r.goal (a.val (k i ^ e))
def Weak (k : J → ℕ) (r : Rules J T) (i : J) (e : ℕ) : Prop :=
  ∃ a : PartialRun k r, r.goal (a.val (k i ^ e))

/-- Carrier, its translate, exceptional set, inverse intermediates,
    colors and their two transport steps. -/
abbrev Name (J T : Type) := (Bool ⊕ Option J) ⊕ (T × Option (J × Bool))

def carrier : Name J T := .inl (.inl false)
def plusMid : Name J T := .inl (.inl true)
def exceptional : Name J T := .inl (.inr none)
def invMid (j : J) : Name J T := .inl (.inr (some j))
def color (t : T) : Name J T := .inr (t,none)
def colorMid (t : T) (j : J) : Name J T := .inr (t,some (j,false))
def incoming (t : T) (j : J) : Name J T := .inr (t,some (j,true))

variable {r : Rules J T}

def mainField (s : Size k) (a : Run k r) : Name J T → Field
  | .inl (.inl false) => Thin s.d
  | .inl (.inl true) => Tmid s.d
  | .inl (.inr none) => Exceptional
  | .inl (.inr (some j)) => Emid (k j)
  | .inr (t,none) => Hue s.d a.val t
  | .inr (t,some (j,false)) => rise (k j) (Hue s.d a.val t)
  | .inr (t,some (j,true)) => arrive (k j) (Hue s.d a.val t)

theorem main_geom (s : Size k) (a : Run k r) : ∀ l, Two (mainField s a l)
  | .inl (.inl false) => twoThin _
  | .inl (.inl true) => twoT _
  | .inl (.inr none) => twoExc
  | .inl (.inr (some _)) => twoE _
  | .inr (_,none) => twoHue _ _ _
  | .inr (_,some (_,false)) => twoRise (twoHue _ _ _) _
  | .inr (_,some (_,true)) => twoArrive (twoHue _ _ _) _

namespace Size
variable (s : Size k)
theorem mpos : 1/2 < (s.m:ℝ) := by linarith [s.floor]
theorem npos : (s.m:ℝ)^2+1 < s.n := by linarith [s.floor,s.base]
theorem points (a : Run k r) : ∀ b, mainField s a b s.m s.n
  | .inl (.inl false) => thin_above _ s.mpos s.npos
  | .inl (.inl true) => thin_above _ s.mpos (by linarith [s.base])
  | .inl (.inr none) => ⟨by linarith [s.mpos],by linarith [s.npos]⟩
  | .inl (.inr (some j)) => by
    have e := pow_le_pow_left₀ (show 0 ≤ (s.m:ℝ)/k j by positivity) (s.short j) 2
    exact ⟨by linarith [s.left j],by linarith [s.npos]⟩
  | .inr (_,none) => hue_above _ _ _ s.mpos s.npos
  | .inr (_,some (j,false)) => hue_above _ _ _ s.mpos (s.high j)
  | .inr (_,some (j,true)) =>
    s.commonX (Q := Hue s.d a.val _) (fun _ _ => hue_above _ _ _) j
end Size

def flag (k : J → ℕ) (i : J) (e n : ℕ) : Bool := decide (n = k i ^ e)

def slotField (s : Size k) (i : J) (e : ℕ) : Option Bool → Field
  | none => Hue s.d (flag k i e) true
  | some false => rise (k i) (Hue s.d (flag k i e) true)
  | some true => arrive (k i) (Hue s.d (flag k i e) true)

theorem slot_geom (s : Size k) (i : J) (e : ℕ) : ∀ l, Two (slotField s i e l)
  | none => twoHue _ _ _
  | some false => twoRise (twoHue _ _ _) _
  | some true => twoArrive (twoHue _ _ _) _

theorem slot_points (s : Size k) (i : J) (e : ℕ) : ∀ b, slotField s i e b s.m s.n
  | none => hue_above _ _ _ s.mpos s.npos
  | some false => hue_above _ _ _ s.mpos (s.high i)
  | some true => s.commonX (Q := Hue s.d (flag k i e) true) (fun _ _ => hue_above _ _ _) i

end GridCode.Board
end

/-! ## BoardLogic -/
section
namespace GridCode.Board
open Pen Model Set
open scoped Classical

variable {J T B : Type} {k : J → ℕ} {r : Rules J T} {s : Size k}

theorem thin_mixed (d : Width) {a : ℕ → T} {a' : ℕ → B} {R : T → B → Prop} {x y : ℝ} {k : ℕ}
    (kk : 1 ≤ k) (hk : (1+(k:ℝ))*(2*d.e) < 1) (edge : ∀ n, 1 ≤ n → R (a n) (a' (k*n)))
    {b : T} {c : B} (h : Hue d a' c x y) (e : ¬ Exceptional x y)
    (v : Hue d a b (x/k) (y/(k:ℝ)^2)) : R b c := by
  have kp : (0 : ℝ) < k := by exact_mod_cast kk
  obtain ⟨n,_,hn,Hn⟩ := thin_color d a' h.1 e
  have eb : ¬ Exceptional (x/k) (y/(k:ℝ)^2) := by
    intro p
    have hl := p.2
    rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos kp)] at hl
    exact e ⟨(pos h.1).1,hl⟩
  obtain ⟨m,hm,near,Hm⟩ := thin_color d a v.1 eb
  have key : n = k*m := by
    rcases abs_lt.mp hn with ⟨u,l⟩
    rcases abs_lt.mp near with ⟨q,t⟩
    rw [lt_sub_iff_add_lt, lt_div_iff₀ kp] at q
    rw [sub_lt_iff_lt_add, div_lt_iff₀ kp] at t
    by_contra ne
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · have p : (n:ℝ)+1 ≤ ↑(k*m) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      linarith
    · have p : (↑(k*m):ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      linarith
  rw [(Hm b).mp v,(Hn c).mp h,key]
  exact edge m hm


variable {p : Space} {a : Run k r}

structure Clean (s : Size k) (p : Space) : Prop where
  active : shade (Thin s.d) .base p
  clear : ¬ shade Exceptional .base p

namespace Clean
variable (h : Clean s p)

include h in
theorem safe : ¬ Exceptional (X p / W p) (Y p / W p) :=
  fun g => h.clear ⟨h.active.1,g⟩

include h in
theorem unique (a : ℕ → T) : ∃ t, ∀ b, shade (Hue s.d a b) .base p ↔ b = t := by
  obtain ⟨n,_,_,c⟩ := thin_color s.d a h.active.2 h.safe
  exact ⟨a n,fun b => ⟨fun q => (c b).mp q.2, fun q => ⟨h.active.1,(c b).mpr q⟩⟩⟩

include h in
theorem one (a : ℕ → T) (e : (X-W) p = 0) (b : T) :
    shade (Hue s.d a b) .base p ↔ b = a 1 := by
  obtain ⟨n,hn,hx,c⟩ := thin_color s.d a h.active.2 h.safe
  change |X p / W p - (n:ℝ)| < _ at hx
  rw [show X p = W p from sub_eq_zero.mp e,div_self (show 0 < W p from h.active.1).ne'] at hx
  have n1 : n = 1 := by
    by_contra bad
    have big : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith [(abs_lt.mp hx).1,s.d.small]
  subst n
  exact ⟨fun q => (c b).mp q.2, fun q => ⟨h.active.1,(c b).mpr q⟩⟩

include h in
theorem edge (a : Run k r) (j : J) (b c : T)
    (arr : shade (mainField s a (incoming b j)) .base p)
    (col : shade (mainField s a (color c)) .base p) : r.edge j b c :=
  thin_relay s.d (by exact_mod_cast s.lo j) (s.fine j) (a.next j) col.2 h.safe arr.2

include h in
theorem succ (i : J) (e : ℕ) (arr : shade (slotField s i e (some true)) .base p) :
    shade (slotField s i (e+1) none) .base p := by
  obtain ⟨n,_,_,c⟩ := thin_color s.d (flag k i (e+1)) h.active.2 h.safe
  have H (n : ℕ) (_ : 1 ≤ n) : flag k i e n = true → flag k i (e+1) (k i*n) = true := by
    simp only [flag,decide_eq_true_eq,pow_succ']
    intro eq
    rw [eq]
  have q := thin_mixed s.d (R := fun x y => x = true → y = true)
    (b := true) (c := flag k i (e+1) n) (by exact_mod_cast s.lo i) (s.fine i) H
    ((c _).mpr rfl) h.safe arr.2 rfl
  exact ⟨h.active.1,(c _).mpr q.symm⟩

include h in
theorem last (i : J) (e : ℕ) (a : Run k r) (goal : r.goal (a.val (k i ^ e)))
    (b : T) (on : shade (slotField s i e none) .base p)
    (col : shade (mainField s a (color b)) .base p) : r.goal b := by
  have H (n : ℕ) (_ : 1 ≤ n) : flag k i e n = true → r.goal (a.val (1*n)) := by
    simp only [flag,decide_eq_true_eq,one_mul]
    rintro rfl
    exact goal
  have q : Hue s.d (flag k i e) true ((X p/W p)/1) ((Y p/W p)/(1:ℝ)^2) := by
    rw [one_pow,div_one,div_one]
    exact on.2
  exact thin_mixed s.d (R := fun v t => v = true → r.goal t) (k := 1) (b := true)
    (by decide) (by norm_num;linarith [s.d.small]) H col.2 h.safe (by simpa [Shift.xx,Shift.yy,Shift.ww] using q) rfl

end Clean
end GridCode.Board
end

/-! ## BoardWorld -/
section
namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

structure World (s : Size k) (S : TestSet) (r : Rules J T) (d : Instrument E)
    (U : Panel (Name J T) E) where
  R : Ready s S
  v : Models s S d (mainField s (r := r)) U
  l : Lifts d S s.m s.n
  a : Seed l.frame (U carrier .base)

def Reads (s : Size k) (U : Panel (Name J T) E) (x : E)
    (p : Large) (b : Run k r) : Prop :=
  ∀ t u, x ∈ U t u ↔ shade (mainField s b t) u p.1.1

namespace World
variable [FiniteDimensional ℝ E] (w : World s S r d U)
noncomputable def back (j : J) : Back w.l.frame (U exceptional .base) (k j) where
  mid := U (invMid j) .base
  fx := w.v.pass w.R w.l (b := exceptional) (c := invMid j) (i := .sx) (w.R.dx j)
    (fun _ => across_self Exceptional (k j) (s.pos j)) (fun _ _ _ _ => rfl)
  fw := w.v.pass w.R w.l (b := invMid j) (c := exceptional) (i := .sw) (w.R.dw j)
    (fun _ => drop_step (k j) (s.pos j)) (fun _ _ _ _ => rfl)

include w in
theorem inside {n : ℕ} (h : Reach k n) : w.a.X n ∈ U carrier .base :=
  w.a.walk (M := U plusMid .base)
    (w.v.pass w.R w.l (b := carrier) (c := plusMid) (i := .sy) w.R.p
      (fun _ => plus_step s.d) (fun _ _ _ _ => rfl))
    (w.v.pass w.R w.l (b := plusMid) (c := carrier) (i := .sx) w.R.u
      (fun _ => next_step s.d) (fun _ _ _ _ => rfl)) n (h.pos s)

include w in
theorem side {x : E} (h : x ∈ U exceptional .base) :
    0 < w.l.frame.y x + w.l.frame.w x - 2*w.l.frame.x x := by
  obtain ⟨p,m,b,c⟩ := w.v.matchAt x (w.v.inside _ _ h)
  have u : shade Exceptional .base p.1.1 := (c _ _).mp h
  apply w.R.ex.positive w.v.pr m
  have hw : 0 < W p.1.1 := u.1
  have v : 0 < Y p.1.1/W p.1.1 + 1 - 2*(X p.1.1/W p.1.1) := exclude u.2
  change 0 < Y p.1.1 + W p.1.1 - 2*X p.1.1
  field_simp at v
  linarith

include w in
theorem avoid {n : ℕ} (h : Reach k n) : Avoid w.l.frame (U exceptional .base) n := by
  induction h with
  | start =>
    rw [Nat.cast_one]
    intro _ _ p hp hx hy hw _
    have t := w.side hp
    rw [hy,hw,hx] at t
    linarith
  | step i _ ih =>
    rw [Nat.cast_mul]
    exact Avoid.step (by positivity) (s.lo i) (w.back i) ih

include w in
theorem clean {n : ℕ} (h : Reach k n) {p : Large} {b : Run k r}
    (c : Reads s U (w.a.X n) p b) : Clean s p.1.1 := by
  refine ⟨(c carrier .base).mp (w.inside h),fun t => ?_⟩
  apply w.avoid h 1 one_pos _ ((c exceptional .base).mpr t) <;> simp

include w in
theorem atOne {p : Large} (m : d.Matches S (w.a.X 1) p) : (X-W) p.1.1 = 0 := by
  apply w.R.xw.zero w.v.pr m
  change w.l.frame.x (w.a.X 1) - w.l.frame.w (w.a.X 1) = 0
  rw [w.a.xX,w.a.wX,sub_self]

include w in
theorem pick {n : ℕ} (h : Reach k n) : ∃ t, w.a.X n ∈ U (color t) .base := by
  obtain ⟨p,_,b,c⟩ := w.v.matchAt _ (w.v.inside _ _ (w.inside h))
  obtain ⟨t,e⟩ := (w.clean h (b := b) (p := p) c).unique b.val
  exact ⟨t,(c _ _).mpr ((e t).mpr rfl)⟩

noncomputable def tile (n : ℕ) : T :=
  if h : Reach k n then (w.pick h).choose else (w.pick .start).choose

theorem carries {n : ℕ} (h : Reach k n) : w.a.X n ∈ U (color (w.tile n)) .base := by
  rw [tile,dif_pos h]
  exact (w.pick h).choose_spec

noncomputable def partialRun : PartialRun k r where
  val := w.tile
  init := by
    obtain ⟨p,m,b,c⟩ := w.v.matchAt _ (w.v.inside _ _ (w.inside .start))
    have q := (w.clean .start (b := b) (p := p) c).one b.val
      (w.atOne (by simpa only [Nat.cast_one] using m)) (w.tile 1)
    rw [q.mp ((c _ _).mp (w.carries .start))]
    exact b.init
  next := by
    intro j n h
    have g := Reach.step j h
    obtain ⟨p,m,b,c⟩ := w.v.matchAt _ (w.v.inside _ _ (w.inside g))
    apply (w.clean g (b := b) (p := p) c).edge b j _ _ _ ((c _ _).mp (w.carries g))
    apply (c (incoming (w.tile n) j) .base).mp
    have u := w.v.forward w.R w.l (b := color (w.tile n)) (c := colorMid (w.tile n) j)
      (e := incoming (w.tile n) j) j (fun _ => rfl) (fun _ => rfl)
    rw [Nat.cast_mul]
    exact w.a.dilation u.fy u.fx (s.lo j) n (by positivity) (w.carries h)

end World
end GridCode.Board
end

/-! ## BoardSpec -/
section
/-! # Finite word constraints shared by all input lengths -/
namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

abbrev Word (B : Type) := B → Prop

def blank (B : Type) : Word B := fun _ => False

structure Template (B H : Type) where
  first : Word B → Word H → Prop
  follows : Word B → Word H → Word H → Prop
  last : Word B → Word H → Prop
  cover : Set (Word B) → Prop

variable {B H : Type} {e : ℕ}

def Template.Legal (A : Template B H) (e : ℕ) (b : Word B)
    (g : Fin (e+1) → Word H) : Prop :=
  A.first b (g 0) ∧ (∀ i : Fin e, A.follows b (g i.castSucc) (g i.succ)) ∧
    A.last b (g (Fin.last e))

structure Drawing (A : Template B H) (e : ℕ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : E → Word B
  g : E → Fin (e+1) → Word H
  reg : ∀ t, Region (fun x => b x t)
  reg' : ∀ j t, Region (fun x => g x j t)
  outside : ∃ x, b x = blank B ∧ g x = fun _ => blank H
  legal : ∀ x, A.Legal e (b x) (g x)
  all : A.cover (Set.range b)

abbrev Base (J T : Type) (S : TestSet) := (↥S × Bool) ⊕ (Name J T × Shift)
abbrev Slot := Option Bool × Shift

def mainWord (s : Size k) (S : TestSet) (a : Run k r) (p : Large) : Word (Base J T S)
  | .inl (h,u) => Sign u (h.val p)
  | .inr (l,u) => shade (mainField s a l) u p.1.1

def slotWord (s : Size k) (i : J) (j : ℕ) (p : Large) : Word Slot :=
  fun l => shade (slotField s i j l.1) l.2 p.1.1

def covers (s : Size k) (S : TestSet) (bs : Set (Word (Base J T S))) : Prop :=
  ∀ p : Large, ∃ b ∈ bs, (∀ h : ↥S, ∀ u, b (.inl (h,u)) ↔ Sign u (h.val p)) ∧
    (b (.inr (carrier,.base)) ↔ shade (Thin s.d) .base p.1.1)

def spec (s : Size k) (S : TestSet) (r : Rules J T) (i : J) : Template (Base J T S) Slot where
  first b u := ∃ (p : Large) (a : Run k r), b = mainWord s S a p ∧ u = slotWord s i 0 p
  follows b u v := ∃ (p : Large) (a : Run k r) (j : ℕ), b = mainWord s S a p ∧
    u = slotWord s i j p ∧ v = slotWord s i (j+1) p
  last b u := ∃ (p : Large) (a : Run k r) (j : ℕ), b = mainWord s S a p ∧
    u = slotWord s i j p ∧ r.goal (a.val (k i ^ j))
  cover := covers s S

theorem Template.Legal.slot {i : J} {b : Word (Base J T S)} {g : Fin (e+1) → Word Slot}
    (h : (spec s S r i).Legal e b g) (l : Fin (e+1)) :
    ∃ (p : Large) (a : Run k r) (j : ℕ), b = mainWord s S a p ∧ g l = slotWord s i j p := by
  induction l using Fin.cases with
  | zero =>
    obtain ⟨v,a,c,d⟩ := h.1
    exact ⟨v,a,0,c,d⟩
  | succ t =>
    obtain ⟨v,a,j,c,_,d⟩ := h.2.1 t
    exact ⟨v,a,j+1,c,d⟩

theorem region_sign (h : Dual Large) (b : Bool) : Region (fun p => Sign b (h p)) := by
  have c := h.continuous_of_finiteDimensional
  cases b
  · exact ⟨isOpen_lt c continuous_const,convex_halfSpace_lt h.isLinear _⟩
  · exact ⟨isOpen_lt continuous_const c,convex_halfSpace_gt h.isLinear _⟩

noncomputable def root : Large →ₗ[ℝ] Space :=
  (LinearMap.fst ℝ Space ℝ).comp (LinearMap.fst ℝ (Space × ℝ) ℝ)

theorem shade_zero (Q : Field) (u : Shift) : ¬ shade Q u 0 := by
  intro a
  have g := a.1
  rw [map_zero] at g
  exact lt_irrefl _ g

theorem draw {i : J} (h : Good k r i e) (s : Size k) (S : TestSet) :
    Nonempty (Drawing (spec s S r i) e Large) := by
  obtain ⟨a,ok⟩ := h
  refine ⟨⟨mainWord s S a,fun p t => slotWord s i t.val p,?_,?_,?_,?_,?_⟩⟩
  · rintro (⟨h,b⟩|⟨t,u⟩)
    · exact region_sign h.val b
    · exact (shade_geom (main_geom s a t) u).pull root
  · rintro l ⟨b,t⟩
    exact (shade_geom (slot_geom s i l b) t).pull root
  · refine ⟨0,?_,?_⟩
    · funext t
      apply eq_false
      rcases t with ⟨h,b⟩|⟨l,u⟩
      · cases b <;> simp [mainWord,Sign]
      · exact shade_zero _ _
    · funext t l
      exact eq_false (shade_zero _ _)
  · intro p
    exact ⟨⟨p,a,rfl,rfl⟩,fun t => ⟨p,a,t.val,rfl,rfl,rfl⟩,⟨p,a,e,rfl,rfl,ok⟩⟩
  · intro p
    exact ⟨_,⟨p,rfl⟩,fun _ _ => Iff.rfl,Iff.rfl⟩

end GridCode.Board
end

/-! ## BoardDecode -/
section
namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

theorem sep {A : Bool → Set E} (reg : ∀ b, IsOpen (A b) ∧ Convex ℝ (A b))
    (dis : Disjoint (A false) (A true)) :
    ∃ f : Dual (E × ℝ), ∀ (b : Bool) (x : E × ℝ), x ∈ hom (A b) → Sign b (f x) := by
  obtain ⟨f,t,neg,pos⟩ := geometric_hahn_banach_open_open (reg false).2 (reg false).1
    (reg true).2 (reg true).1 dis
  let g : Dual (E × ℝ) := f.toLinearMap.comp (LinearMap.fst ℝ E ℝ) -
    t • (LinearMap.snd ℝ E ℝ)
  refine ⟨g,?_⟩
  rintro b ⟨u,w⟩ ⟨(wp : 0 < w),a⟩
  change w⁻¹ • u ∈ A b at a
  change Sign b (f u - t * w)
  cases b
  · have y := neg _ a
    rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ wp] at y
    exact sub_neg.mpr (by rwa [mul_comm])
  · have y := pos _ a
    rw [map_smul,smul_eq_mul,lt_inv_mul_iff₀ wp] at y
    exact sub_pos.mpr (by rwa [mul_comm])

namespace Drawing
variable {i : J} {e : ℕ} (u : Drawing (spec s S r i) e E)

def signSet (h : Dual Large) (b : Bool) : Set E :=
  if v : h ∈ S then {x | u.b x (.inl (⟨h,v⟩,b))} else ∅

theorem signReg (h : Dual Large) (b : Bool) : IsOpen (u.signSet h b) ∧ Convex ℝ (u.signSet h b) := by
  rw [signSet]
  split
  · exact u.reg _
  · exact ⟨isOpen_empty,convex_empty⟩

theorem apart (h : Dual Large) : Disjoint (u.signSet h false) (u.signSet h true) := by
  apply disjoint_left.mpr
  intro x n p
  obtain ⟨v,a,hb,_⟩ := (u.legal x).1
  by_cases hs : h ∈ S
  · simp only [signSet,dif_pos hs,mem_ofPred_eq,hb,mainWord,Sign] at n p
    exact lt_asymm n p
  · simp [signSet,hs] at n

noncomputable def dev : Instrument (E × ℝ) where
  D := hom (univ : Set E)
  dom := (cone_hom isOpen_univ convex_univ).op
  cd := open_convex (cone_hom isOpen_univ convex_univ)
  U := fun h b => hom (u.signSet h b)
  f := fun h => (sep (u.signReg h) (u.apart h)).choose
  opens := fun h b => (cone_hom (u.signReg h b).1 (u.signReg h b).2).op
  sides := fun h b => open_convex (cone_hom (u.signReg h b).1 (u.signReg h b).2)
  sign := fun {h b x} m => (sep (u.signReg h) (u.apart h)).choose_spec b x m

def pane : Panel (Name J T) (E × ℝ) :=
  fun b l => hom {x | u.b x (.inr (b,l))}

def flagPane (j : Fin (e+1)) : Panel (Option Bool) (E × ℝ) :=
  fun b l => hom {x | u.g x j (b,l)}

noncomputable def down (x : E × ℝ) : E := x.2⁻¹ • x.1

theorem matchWord {x : E × ℝ} (hx : x ∈ u.dev.D) {p : Large} {a : Run k r}
    (hb : u.b (down x) = mainWord s S a p) : u.dev.Matches S x p := by
  intro h hs b
  change (0 < x.2 ∧ down x ∈ u.signSet h b) ↔ _
  simp only [signSet,dif_pos hs,mem_ofPred_eq,hb,mainWord,and_iff_right hx.1]

theorem reads {x : E × ℝ} (hx : x ∈ u.dev.D) {p : Large} {a : Run k r}
    (hb : u.b (down x) = mainWord s S a p) : Reads s u.pane x p a := by
  intro t l
  change (0 < x.2 ∧ u.b (down x) (.inr (t,l))) ↔ _
  rw [and_iff_right hx.1,hb]
  rfl

theorem flags {x : E × ℝ} (hx : x ∈ u.dev.D) {p : Large} {j : ℕ} {l : Fin (e+1)}
    (g : u.g (down x) l = slotWord s i j p) (t : Option Bool) (z : Shift) :
    x ∈ u.flagPane l t z ↔ shade (slotField s i j t) z p.1.1 := by
  change (0 < x.2 ∧ u.g (down x) l (t,z)) ↔ _
  rw [and_iff_right hx.1,g]
  rfl

theorem allPoints (p : Large) :
    ∃ x ∈ u.dev.D, u.dev.Matches S x p ∧
      (x ∈ u.pane carrier .base ↔ shade (Thin s.d) .base p.1.1) := by
  obtain ⟨_,⟨x,rfl⟩,h,c⟩ := u.all p
  refine ⟨(x,1), (mk_hom x).mpr (mem_univ _),?_,(mk_hom x).trans c⟩
  intro v hv b
  apply (mk_hom x).trans
  rw [signSet,dif_pos hv]
  exact h ⟨v,hv⟩ b

theorem profiles : u.dev.Profiles S where
  back x hx := by
    obtain ⟨p,a,b,_⟩ := (u.legal (down x)).1
    exact ⟨p,u.matchWord hx b⟩
  forth p := (u.allPoints p).imp fun _ h => ⟨h.1,h.2.1⟩

theorem present : Models s S u.dev (mainField s (r := r)) u.pane where
  pr := u.profiles
  cone t l := cone_hom (u.reg (.inr (t,l))).1 (u.reg (.inr (t,l))).2
  inside _ _ _ h := ⟨h.1,mem_univ _⟩
  covers := s.points
  matchAt x hx := by
    obtain ⟨p,a,b,_⟩ := (u.legal (down x)).1
    exact ⟨p,u.matchWord hx b,a,u.reads hx b⟩

theorem marked (l : Fin (e+1)) : Models s S u.dev (slotField s i) (u.flagPane l) where
  pr := u.profiles
  cone t z := cone_hom (u.reg' l (t,z)).1 (u.reg' l (t,z)).2
  inside _ _ _ h := ⟨h.1,mem_univ _⟩
  covers := slot_points s i
  matchAt x hx := by
    obtain ⟨p,a,j,b,g⟩ := (u.legal (down x)).slot l
    exact ⟨p,u.matchWord hx b,j,u.flags hx g⟩

end Drawing
end GridCode.Board
end

/-! ## BoardRead -/
section
namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

open Filter Topology

theorem corners (d : Width) (a b : Bool) :
    ∃ x y, Thin d x y ∧ Sign a (x-1) ∧ Sign b (y-1) := by
  let f (v : Bool) (u : ℝ) := 1 + if v then u else -u
  have cont (v : Bool) : Continuous (f v) := by cases v <;> simp [f] <;> fun_prop
  have h0 : Thin d (f a 0) (f b 0) := by simpa [f] using thin_seed d
  have c := (twoThin d).1.preimage ((cont a).prodMk (cont b))
  have ev : ∀ᶠ u in 𝓝[>] (0:ℝ), Thin d (f a u) (f b u) :=
    mem_nhdsWithin_of_mem_nhds (c.mem_nhds h0)
  obtain ⟨u,hu,h⟩ := (Eventually.and (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin) ev).exists
  have v (t : Bool) : Sign t (f t u - 1) := by
    have : 0 < u := hu
    cases t <;> simp [Sign,f,this]
  exact ⟨_,_,h,v a,v b⟩

namespace Drawing
variable {i : J} {e : ℕ} (u : Drawing (spec s S r i) e E)

theorem signs (R : Ready s S) : SeedSigns u.dev (u.pane carrier .base) := by
  intro a b c
  obtain ⟨x,y,g,h,l⟩ := corners s.d a b
  let z : ℝ := if c then 1 else -1
  let p : Large := (((x,y,1,z),0),0)
  obtain ⟨v,_,m,q⟩ := u.allPoints p
  refine ⟨v,⟨q.mpr ⟨one_pos,?_⟩,(m _ R.w.1 true).mpr one_pos⟩,
    (m _ R.xw.1 a).mpr h,(m _ R.yw.1 b).mpr l,(m _ R.z.1 c).mpr ?_⟩
  · change Thin s.d (x/1) (y/1)
    rwa [div_one,div_one]
  · change Sign c z
    cases c <;> simp [Sign,z]

variable [FiniteDimensional ℝ E]
theorem world (R : Ready s S) : Nonempty (World s S r u.dev u.pane) := by
  obtain ⟨l⟩ := R.lifts _ u.dev u.profiles
  obtain ⟨a⟩ := Pen.seed u.profiles R.xw R.yw R.z l (u.present.cone carrier .base) (u.signs R)
  exact ⟨⟨R,u.present,l,a⟩⟩

theorem hit (w : World s S r u.dev u.pane) (t : Fin (e+1)) :
    w.a.X (↑(k i ^ t.val : ℕ)) ∈ u.flagPane t none .base := by
  induction t using Fin.induction with
  | zero =>
    rw [Fin.val_zero,pow_zero]
    have hx := u.present.inside _ _ (w.inside .start)
    obtain ⟨p,b,h,g⟩ := (u.legal (down (w.a.X ↑(1:ℕ)))).1
    have m := u.matchWord hx h
    have c := w.clean .start (u.reads hx h)
    apply (u.flags hx g none .base).mpr
    apply (c.one (flag k i 0) (w.atOne (by simpa only [Nat.cast_one] using m)) true).mpr
    simp [flag]
  | succ t ih =>
    have n := Reach.pow (k := k) i t.succ.val
    have hx := u.present.inside _ _ (w.inside n)
    obtain ⟨p,b,j,h,g,g'⟩ := (u.legal (down (w.a.X (↑(k i ^ t.succ.val : ℕ))))).2.1 t
    have c := w.clean n (u.reads hx h)
    apply (u.flags hx g' none .base).mpr
    apply c.succ
    apply (u.flags hx g (some true) .base).mp
    have v := (u.marked t.castSucc).forward w.R w.l (b := none) (c := some false)
      (e := some true) i (fun _ => rfl) (fun _ => rfl)
    rw [Fin.val_succ,pow_succ',Nat.cast_mul]
    exact w.a.dilation v.fy v.fx (s.lo i) _ (by positivity) ih

theorem weak (R : Ready s S) (u : Drawing (spec s S r i) e E) : Weak k r i e := by
  obtain ⟨w⟩ := u.world R
  have n := Reach.pow (k := k) i e
  have hx := u.present.inside _ _ (w.inside n)
  obtain ⟨p,b,j,h,g,g'⟩ := (u.legal (down (w.a.X (↑(k i ^ e : ℕ))))).2.2
  have l := u.reads hx h
  have c := w.clean n l
  exact ⟨w.partialRun,c.last i j b g' (w.tile _)
    ((u.flags hx g none .base).mp (u.hit w (Fin.last e))) ((l _ _).mp (w.carries n))⟩

end Drawing
end GridCode.Board
end

/-! ## BoardCode -/
section


namespace GridCode.Board
open OMA.S_neural_code_convexity_decidable
open Set
open scoped Classical

abbrev Lists := List (List ℕ)
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

def target (p : ℕ × Lists) := IsConvexCode (codeOf p.1 p.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {L : Lists}

def decode (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val ∈ l)

noncomputable def write (s : Finset (Fin n)) : List ℕ := s.toList.map Fin.val

@[simp] theorem mem_decode {l : List ℕ} {i : Fin n} : i ∈ decode n l ↔ i.val ∈ l := by
  simp [decode]

@[simp] theorem decode_write (s : Finset (Fin n)) : decode n (write s) = s := by
  ext i
  simp [write,Fin.ext_iff.symm]

theorem of_lists (s : Finset (Fin n)) :
    s ∈ codeOf n L ↔ ∃ l ∈ ([] :: L), s = decode n l := by
  have nil : decode n [] = ∅ := by ext; simp
  change (s = ∅ ∨ ∃ l ∈ L, s = decode n l) ↔ _
  simp [nil]

def ListsMatch {E : Type} (f : E → Fin n → Prop) (L : Lists) : Prop :=
  (∀ x, ∃ l ∈ ([] :: L), ∀ j, f x j ↔ j.val ∈ l) ∧
  (∀ l ∈ ([] :: L), ∃ x, ∀ j, f x j ↔ j.val ∈ l)

theorem list_model (f : E → Fin n → Prop) (reg : ∀ t, Region (fun x => f x t))
    (h : ListsMatch f L) : IsConvexCode (codeOf n L) := by
  let d := Module.finrank ℝ E
  let g : Eu d ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let U (i : Fin n) : Set (Eu d) := {x | f (g x) i}
  refine ⟨d,U,⟨fun i => (reg i).1.preimage g.continuous,?_⟩,
    fun i => (reg i).2.linear_preimage g.toLinearEquiv.toLinearMap⟩
  intro σ
  rw [of_lists]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨x,hx⟩ := h.2 l hl
    obtain ⟨p,rfl⟩ := g.surjective x
    exact ⟨p,fun i => (hx i).trans mem_decode.symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨l,hl,a⟩ := h.1 (g x)
    exact ⟨l,hl,Finset.ext fun i => (hx i).symm.trans ((a i).trans mem_decode.symm)⟩

theorem model_list (a : IsConvexCode (codeOf n L)) :
    ∃ (d : ℕ) (f : Eu d → Fin n → Prop), (∀ t, Region (fun x => f x t)) ∧ ListsMatch f L := by
  obtain ⟨d,U,⟨op,eq⟩,cv⟩ := a
  refine ⟨d,fun x i => x ∈ U i,fun i => ⟨op i,cv i⟩,?_,?_⟩
  · intro x
    let σ := Finset.univ.filter (fun i => x ∈ U i)
    have c (i : Fin n) : x ∈ U i ↔ i ∈ σ := by simp [σ]
    obtain ⟨l,h,e⟩ := (of_lists σ).mp ((eq σ).mpr ⟨x,c⟩)
    exact ⟨l,h,fun i => (c i).trans (by rw [e,mem_decode])⟩
  · intro l h
    obtain ⟨x,hx⟩ := (eq (decode n l)).mp ((of_lists _).mpr ⟨l,h,rfl⟩)
    exact ⟨x,fun i => (hx i).trans mem_decode⟩

theorem make_list {D : Type} (f : D → Fin n → Prop) (emp : ∃ x, ∀ i, ¬f x i) :
    ∃ L, ListsMatch f L := by
  let code (x : D) := Finset.univ.filter (fun i => f x i)
  have valid (x : D) (i : Fin n) : f x i ↔ i.val ∈ write (code x) := by
    rw [← mem_decode,decode_write]
    simp [code]
  let C := Finset.univ.filter (fun s : Finset (Fin n) => ∃ x, code x = s)
  refine ⟨C.toList.map write,?_,?_⟩
  · intro x
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨code x,
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩),rfl⟩),valid x⟩
  · intro l h
    rcases List.mem_cons.mp h with rfl|v
    · obtain ⟨x,hx⟩ := emp
      exact ⟨x,fun i => by simp [hx i]⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp v
    obtain ⟨x,rfl⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2
    exact ⟨x,valid x⟩

end GridCode.Board
end

/-! ## BoardSerial -/
section
namespace GridCode.Board
open OMA.S_neural_code_convexity_decidable
open Set
open scoped Classical

variable {B H : Type} [Fintype B] [Fintype H] {A : Template B H} {e : ℕ} {L : Lists}


def width (B H : Type) [Fintype B] [Fintype H] (e : ℕ) :=
  Fintype.card B + (e+1) * Fintype.card H

noncomputable def ord (B H : Type) [Fintype B] [Fintype H] (e : ℕ) :
    B ⊕ (Fin (e+1) × H) ≃ Fin (width B H e) :=
  (Equiv.sumCongr (Fintype.equivFin B)
    (((Equiv.refl _).prodCongr (Fintype.equivFin H)).trans finProdFinEquiv)).trans finSumFinEquiv

def baseList (B : Type) [Fintype B] (l : List ℕ) : Word B :=
  fun b => (Fintype.equivFin B b).val ∈ l
def unitList (B H : Type) [Fintype B] [Fintype H] (j : ℕ) (l : List ℕ) : Word H :=
  fun h => Fintype.card B + ((Fintype.equivFin H h).val + Fintype.card H * j) ∈ l

theorem base_mem (l : List ℕ) (b : B) :
    (ord B H e (.inl b)).val ∈ l ↔ baseList B l b := Iff.rfl
theorem unit_mem (l : List ℕ) (i : Fin (e+1)) (h : H) :
    (ord B H e (.inr (i,h))).val ∈ l ↔ unitList B H i.val l h := Iff.rfl

def Template.Valid (A : Template B H) (e : ℕ) (L : Lists) : Prop :=
  (∀ l ∈ ([] :: L), A.Legal e (baseList B l) (fun j => unitList B H j.val l)) ∧
  A.cover {b | ∃ l ∈ ([] :: L), baseList B l = b}

def compliant (A : Template B H) (e : ℕ) : Prop :=
  ∃ L, A.Valid e L ∧ target (width B H e,L)

def unpack (e : ℕ) (b : Word B) (u : Fin (e+1) → Word H) : Fin (width B H e) → Prop :=
  fun j => Sum.elim b (fun p => u p.1 p.2) ((ord B H e).symm j)

theorem read_back (b : Word B) (u : Fin (e+1) → Word H) {l : List ℕ}
    (h : ∀ j, unpack e b u j ↔ j.val ∈ l) :
    b = baseList B l ∧ u = fun j => unitList B H j.val l := by
  constructor
  · funext t
    have p := h (ord B H e (.inl t))
    rw [unpack,Equiv.symm_apply_apply] at p
    exact propext p
  · funext j t
    have p := h (ord B H e (.inr (j,t)))
    rw [unpack,Equiv.symm_apply_apply] at p
    exact propext p

theorem Drawing.output {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (u : Drawing A e D) : compliant A e := by
  let f := fun x => unpack e (u.b x) (u.g x)
  have reg (t : Fin (width B H e)) : Region (fun x => f x t) := by
    unfold f unpack
    rcases (ord B H e).symm t with a|⟨j,a⟩
    · exact u.reg a
    · exact u.reg' j a
  obtain ⟨x,c,d⟩ := u.outside
  have emp : ∀ i, ¬ f x i := by
    intro i
    unfold f unpack
    rw [c,d]
    cases (ord B H e).symm i <;> exact id
  obtain ⟨L,m⟩ := make_list f ⟨_,emp⟩
  refine ⟨L,⟨?_,?_⟩,list_model f reg m⟩
  · intro l h
    obtain ⟨y,p⟩ := m.2 l h
    obtain ⟨b,g⟩ := read_back (u.b y) (u.g y) p
    rw [← b,← g]
    exact u.legal y
  · suffices {b | ∃ l ∈ ([] :: L), baseList B l = b} = range u.b from this.symm ▸ u.all
    ext b
    constructor
    · rintro ⟨l,h,rfl⟩
      obtain ⟨y,p⟩ := m.2 l h
      exact ⟨_,(read_back (u.b y) (u.g y) p).1⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨l,h,p⟩ := m.1 y
      exact ⟨_,h,(read_back (u.b y) (u.g y) p).1.symm⟩

theorem compliant.model (w : compliant A e) : ∃ d, Nonempty (Drawing A e (Eu d)) := by
  obtain ⟨L,⟨h,t⟩,c⟩ := w
  obtain ⟨d,f,reg,m⟩ := model_list (L := L) (n := width B H e) c
  let b (x : Eu d) (a : B) := f x (ord B H e (.inl a))
  let g (x : Eu d) (j : Fin (e+1)) (a : H) := f x (ord B H e (.inr (j,a)))
  have rd {x l} (v : ∀ j, f x j ↔ j.val ∈ l) :
      b x = baseList B l ∧ g x = fun j => unitList B H j.val l :=
    ⟨funext fun a => propext (v _),funext fun j => funext fun a => propext (v _)⟩
  refine ⟨d,⟨⟨b,g,fun _ => reg _,fun _ _ => reg _,?_,?_,?_⟩⟩⟩
  · obtain ⟨x,p⟩ := m.2 [] (List.mem_cons_self ..)
    obtain ⟨bx,gx⟩ := rd p
    refine ⟨x,?_,?_⟩
    · funext a; simp [bx,baseList,blank]
    · funext j a; simp [gx,unitList,blank]
  · intro x
    obtain ⟨l,hl,v⟩ := m.1 x
    rw [(rd v).1,(rd v).2]
    exact h l hl
  · suffices range b = {y | ∃ l ∈ ([] :: L), baseList B l = y} from this.symm ▸ t
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨l,hl,v⟩ := m.1 x
      exact ⟨l,hl,(rd v).1.symm⟩
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨x,v⟩ := m.2 l hl
      exact ⟨x,(rd v).1⟩

end GridCode.Board
end

/-! ## BoardCheck -/
section
/-! # Fixed finite tests are primitive recursive, without a uniform synthesis claim -/
namespace GridCode.Board
open Set
open scoped Classical

namespace Check
variable {D E F : Type} [Primcodable D]

theorem fix (p : Prop) : PrimrecPred (fun _ : D => p) := by
  by_cases h : p
  · exact ⟨fun _ => isTrue h, Primrec.const true⟩
  · exact ⟨fun _ => isFalse h, Primrec.const false⟩

theorem all [Finite E] (P : E → D → Prop) (h : ∀ a, PrimrecPred (P a)) :
    PrimrecPred (fun x => ∀ a, P a x) := by
  let _ := Fintype.ofFinite E
  suffices ∀ s : Finset E, PrimrecPred (fun x => ∀ a ∈ s, P a x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (fix (D := D) True)
  | insert a s _ ih => simpa using (h a).and ih

theorem someOf [Finite E] (P : E → D → Prop) (h : ∀ a, PrimrecPred (P a)) :
    PrimrecPred (fun x => ∃ a, P a x) :=
  (all (fun a x => ¬ P a x) (fun a => (h a).not)).not.of_eq (by simp)

theorem mem {f : D → List ℕ} {g : D → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun x => g x ∈ f x) :=
  (Primrec.eq.exists_mem_list.comp hf hg).of_eq (by simp)

theorem overList [Primcodable E] (P : E → D → Prop) {f : D → List E}
    (hf : Primrec f) (h : PrimrecRel P) :
    PrimrecPred (fun x => ∀ y ∈ f x, P y x) :=
  h.forall_mem_list.comp hf Primrec.id

theorem below (P : ℕ → D → Prop) {f : D → ℕ}
    (hf : Primrec f) (h : PrimrecRel P) :
    PrimrecPred (fun x => ∀ y < f x, P y x) :=
  (overList P (Primrec.list_range.comp hf) h).of_eq (by simp)

def Test (f : D → E) : Prop := ∀ y, PrimrecPred (fun x => f x = y)

theorem Test.eval [Finite E] {f : D → E} (h : Test f) (P : E → Prop) :
    PrimrecPred (fun x => P (f x)) :=
  (someOf (fun y x => f x = y ∧ P y) (fun y => (h y).and (fix _))).of_eq (by simp)

theorem Test.prod {f : D → E} {g : D → F} (h : Test f) (v : Test g) :
    Test (fun x => (f x,g x)) := by
  rintro ⟨a,b⟩
  exact ((h a).and (v b)).of_eq (by simp)

theorem word [Finite E] {f : D → E → Prop} (h : ∀ a, PrimrecPred (fun x => f x a)) :
    Test f := by
  intro y
  apply (all (fun a x => f x a ↔ y a) _).of_eq
  · intro x
    exact ⟨fun p => funext fun a => propext (p a),fun q a => by rw [q]⟩
  · intro a
    by_cases p : y a
    · exact (h a).of_eq (by simp [p])
    · exact (h a).not.of_eq (by simp [p])

theorem set [Finite E] {f : D → Set E} (h : ∀ a, PrimrecPred (fun x => a ∈ f x)) :
    Test f := word h

variable (B H : Type) [Fintype B] [Fintype H]

theorem base {f : D → List ℕ} (hf : Primrec f) : Test (fun x => baseList B (f x)) :=
  word fun _ => mem hf (Primrec.const _)

theorem unit {f : D → List ℕ} {g : D → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Test (fun x => unitList B H (g x) (f x)) :=
  word fun _ => mem hf (Primrec.nat_add.comp (Primrec.const _)
    (Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const _) hg)))

theorem width_pr : Primrec (width B H) :=
  Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp Primrec.succ (Primrec.const _))

variable {B H} (A : Template B H)

theorem legal :
    PrimrecPred (fun x : List ℕ × ℕ =>
      A.Legal x.2 (baseList B x.1) (fun j => unitList B H j.val x.1)) := by
  have b := base B (D := List ℕ × ℕ) Primrec.fst
  have i := unit B H (D := List ℕ × ℕ) Primrec.fst (Primrec.const 0)
  have l := unit B H (D := List ℕ × ℕ) Primrec.fst Primrec.snd
  refine PrimrecPred.and ((b.prod i).eval (fun z => A.first z.1 z.2)) (PrimrecPred.and ?_
    ((b.prod l).eval (fun z => A.last z.1 z.2)))
  let P := fun (j : ℕ) (x : List ℕ × ℕ) => A.follows (baseList B x.1)
    (unitList B H j x.1) (unitList B H (j+1) x.1)
  have h : PrimrecRel P := by
    have g := (Primrec.fst (α := List ℕ) (β := ℕ)).comp
      (Primrec.snd (α := ℕ) (β := List ℕ × ℕ))
    exact ((base B g).prod ((unit B H g Primrec.fst).prod
      (unit B H g (Primrec.succ.comp Primrec.fst)))).eval
      (fun z => A.follows z.1 z.2.1 z.2.2)
  apply (below P Primrec.snd h).of_eq
  exact fun _ => ⟨fun t j => t j.val j.isLt,fun t j hj => t ⟨j,hj⟩⟩

omit [Fintype H] in
theorem cover :
    PrimrecPred (fun L : Lists => A.cover {b | ∃ l ∈ L, baseList B l = b}) := by
  apply Test.eval (f := fun L : Lists => {b | ∃ l ∈ L, baseList B l = b}) _ A.cover
  apply set
  intro b
  exact (base B Primrec.id b).exists_mem_list

theorem valid : PrimrecPred (fun x : ℕ × Lists => A.Valid x.1 x.2) := by
  have lc : Primrec (fun x : ℕ × Lists => [] :: x.2) :=
    Primrec.list_cons.comp (Primrec.const []) Primrec.snd
  have h : PrimrecRel (fun (l : List ℕ) (e : ℕ) =>
    A.Legal e (baseList B l) (fun j => unitList B H j.val l)) := legal A
  exact (h.forall_mem_list.comp lc Primrec.fst).and ((cover A).comp lc)

end Check
end GridCode.Board
end

/-! ## BoardEnumerate -/
section
namespace GridCode.Board
open OMA.S_neural_code_convexity_decidable
open Set
open scoped Classical

variable {B H : Type} [Fintype B] [Fintype H] {A : Template B H} {e : ℕ} {L : Lists}

namespace Check
open Nat.Partrec.Code
open Encodable

variable {D : Type} [Primcodable D]

theorem approx {p : D → Prop} (h : REPred p) :
    ∃ q : D → ℕ → Prop, PrimrecRel q ∧ ∀ x, p x ↔ ∃ n, q x n := by
  unfold REPred Partrec at h
  obtain ⟨c,eq⟩ := exists_code.mp h
  refine ⟨fun x k => (evaln k c (Encodable.encode x)).isSome = true,?_,?_⟩
  · exact Primrec.eq.comp (Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))) (Primrec.const true)
  intro x
  have d : (c.eval (Encodable.encode x)).Dom ↔ p x := by
    rw [eq]
    simp [Part.assert]
  rw [← d,Part.dom_iff_mem]
  simp only [evaln_complete,Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

theorem enumerate {q : D → ℕ → Prop} (h : PrimrecRel q) :
    REPred (fun x => ∃ n, q x n) := by
  have r : Computable₂ (fun x n => decide (q x n)) :=
    (PrimrecPred.decide h).to_comp
  have u : Partrec₂ (fun x n => Part.some (decide (q x n))) := r
  apply (Partrec.rfind u).dom_re.of_eq
  intro x
  apply Nat.rfind_dom.trans
  constructor
  · rintro ⟨n,h,_⟩
    exact ⟨n,of_decide_eq_true (Part.mem_some_iff.mp h).symm⟩
  · rintro ⟨n,h⟩
    exact ⟨n,Part.mem_some_iff.mpr (decide_eq_true h).symm,fun _ => trivial⟩

theorem exists_list {p : D → Lists → Prop} (h : REPred (fun x : D × Lists => p x.1 x.2)) :
    REPred (fun x => ∃ L, p x L) := by
  obtain ⟨q,hq,g⟩ := approx h
  let readL := fun m : ℕ => (Encodable.decode (α := Lists) m).getD []
  have rd : Primrec readL := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  let test := fun (x : D) (n : ℕ) => q (x,readL n.unpair.1) n.unpair.2
  have pt : PrimrecRel test := by
    have u := Primrec.unpair.comp (Primrec.snd (α := D) (β := ℕ))
    exact hq.comp (Primrec.fst.pair (rd.comp (Primrec.fst.comp u))) (Primrec.snd.comp u)
  apply (enumerate pt).of_eq
  intro x
  constructor
  · rintro ⟨n,v⟩
    exact ⟨_,(g (x,_)).mpr ⟨_,v⟩⟩
  · rintro ⟨l,v⟩
    obtain ⟨k,a⟩ := (g (x,l)).mp v
    exact ⟨Nat.pair (Encodable.encode l) k,by simpa [test,readL] using a⟩

theorem accepts (A : Template B H) (h : REPred target) : REPred (compliant A) := by
  obtain ⟨q,hq,g⟩ := approx h
  apply exists_list (p := fun e L => A.Valid e L ∧ target (width B H e,L))
  let p := fun (x : ℕ × Lists) (n : ℕ) =>
    A.Valid x.1 x.2 ∧ q (width B H x.1,x.2) n
  have hp : PrimrecRel p := by
    exact ((valid A).comp Primrec.fst).and
      (hq.comp (((width_pr B H).comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  apply (enumerate hp).of_eq
  intro x
  simp only [p,g,exists_and_left]

end Check

theorem transfer {J T : Type} [Fintype J] [Fintype T]
    {k : J → ℕ} (hk : ∀ j, 1 ≤ k j) (r : Rules J T) (i : J)
    {p : ℕ → Prop} (yes : ∀ e, p e → Good k r i e)
    (no : ∀ e, Weak k r i e → p e) (h : REPred target) : REPred p := by
  obtain ⟨s⟩ := size_exists k hk
  obtain ⟨S,R⟩ := (ready s).exists
  apply (Check.accepts (spec s S r i) h).of_eq
  intro e
  constructor
  · intro c
    obtain ⟨d,⟨u⟩⟩ := c.model
    exact no e (u.weak R)
  · intro a
    obtain ⟨v⟩ := draw (yes e a) s S
    exact v.output

end GridCode.Board
end

/-! ## TapeBasic -/
section
/-!
# Positive forcing by finite neighbor rules

The alphabet is finite. The reference labeling determines the origin
and the allowed pairs. A copy may contain more marked sites.
-/
namespace GridCode.Tape
open Filter
open scoped Classical

abbrev Point := ℕ →₀ ℕ
abbrev Event := Point → Prop

noncomputable def bump (i : ℕ) (x : Point) : Point := x + Finsupp.single i 1

@[simp] theorem here (i : ℕ) (x : Point) : bump i x i = x i + 1 := by simp [bump]
theorem away {i j : ℕ} (ne : j ≠ i) (x : Point) : bump i x j = x j := by
  simp [bump,Finsupp.single_eq_of_ne ne]

theorem walk (P : Point → Prop) (o : P 0) (s : ∀ i x, P x → P (bump i x)) (x : Point) :
    P x := by
  induction x using Finsupp.induction₂ with
  | zero => exact o
  | add_single i n x _ _ ih =>
    clear * - i n x ih s
    induction n with
    | zero => simpa using ih
    | succ n hyp =>
      rw [Finsupp.single_add,← add_assoc]
      exact s _ _ hyp

variable {A B : Type} {r a : Point → A} {t b : Point → B}

def Small (r : Point → A) : Prop :=
  ∀ᶠ i in atTop, ∀ x, r (bump i x) = r x

structure Copy (r a : Point → A) : Prop where
  start : a 0 = r 0
  pair : ∀ i x, ∃ y, a x = r y ∧ a (bump i x) = r (bump i y)

def Force (P : Event) : Prop :=
  ∃ (A : Type) (_ : Finite A) (r : Point → A) (o : A → Prop), Small r ∧
    (∀ x, o (r x) ↔ P x) ∧ (∀ a, Copy r a → ∀ x, P x → o (a x))

theorem Small.map (h : Small r) (f : A → B) : Small (fun x => f (r x)) :=
  h.mono fun _ e x => congrArg f (e x)

theorem Small.prod (h : Small r) (g : Small t) : Small (fun x => (r x,t x)) :=
  (h.and g).mono fun _ v x => Prod.ext (v.1 x) (v.2 x)

theorem Copy.map (h : Copy r a) (f : A → B) : Copy (fun x => f (r x)) (fun x => f (a x)) where
  start := congrArg f h.start
  pair i x := by
    obtain ⟨y,p,q⟩ := h.pair i x
    exact ⟨y,congrArg f p,congrArg f q⟩

theorem Copy.at (h : Copy r a) (x : Point) : ∃ y, a x = r y := by
  obtain ⟨y,v,_⟩ := h.pair 0 x
  exact ⟨y,v⟩

theorem Copy.independent (h : Copy r a) {i : ℕ} (f : A → B)
    (eq : ∀ x, f (r (bump i x)) = f (r x)) (x : Point) (n : ℕ) :
    f (a (x.update i n)) = f (a x) := by
  have same (m : ℕ) : f (a (x.update i m)) = f (a (x.update i 0)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have e : x.update i (m+1) = bump i (x.update i m) := by
        ext j
        by_cases u : j = i
        · subst j; simp
        · simp [away u,Finsupp.coe_update,u]
      obtain ⟨y,p,q⟩ := h.pair i (x.update i m)
      rw [e,q,eq,← p,ih]
  have u : x.update i (x i) = x := by ext j; simp
  exact (same n).trans ((same (x i)).symm.trans (by rw [u]))

namespace Force
variable {P Q : Event}

theorem of_iff (h : Force P) (eq : ∀ x, P x ↔ Q x) : Force Q :=
  (show P = Q from funext fun x => propext (eq x)) ▸ h

theorem trivial : Force (fun _ => True) :=
  ⟨Unit,inferInstance,fun _ => (),fun _ => True,Eventually.of_forall fun _ _ => rfl,
    fun _ => Iff.rfl,fun _ _ _ _ => True.intro⟩

theorem small (h : Force P) : Small P := by
  obtain ⟨A,_,r,o,s,q,_⟩ := h
  rw [show P = fun x => o (r x) from funext fun x => propext (q x).symm]
  exact s.map o

theorem and (p : Force P) (q : Force Q) : Force (fun x => P x ∧ Q x) := by
  obtain ⟨A,_,r,o,h,e,u⟩ := p
  obtain ⟨B,_,t,l,g,d,v⟩ := q
  exact ⟨A × B,inferInstance,fun x => (r x,t x),fun a => o a.1 ∧ l a.2,
    h.prod g,fun x => and_congr (e x) (d x),fun a c x k =>
    ⟨u _ (c.map Prod.fst) x k.1,v _ (c.map Prod.snd) x k.2⟩⟩

theorem all {I : Type} [Finite I] (P : I → Event) (h : ∀ i, Force (P i)) :
    Force (fun x => ∀ i, P i x) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, Force (fun x => ∀ i ∈ s, P i x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using trivial
  | insert a s _ ih => simpa using (h a).and ih

end Force
end GridCode.Tape
end

/-! ## TapeEquality -/
section
namespace GridCode.Tape
open Filter
open scoped Classical

theorem comm_bump (i j : ℕ) (x : Point) : bump i (bump j x) = bump j (bump i x) := by
  simp only [bump,add_right_comm]

theorem update_at {i j : ℕ} (hne : j ≠ i) (x : Point) (n : ℕ) :
    x.update i n j = x j := by simp [Finsupp.update_apply,hne]

theorem bump_update {i j : ℕ} (hne : j ≠ i) (x : Point) (n : ℕ) :
    (bump j x).update i n = bump j (x.update i n) := by
  ext a
  by_cases h : a = i
  · subst a; simp [away hne.symm]
  rw [update_at h,bump,bump,Finsupp.add_apply,Finsupp.add_apply,update_at h]

theorem Small.coord (i : ℕ) : Small (fun x => x i) :=
  (eventually_gt_atTop i).mono fun _ e x => away e.ne x

theorem Small.step {A : Type} {r : Point → A} (h : Small r) (i : ℕ) :
    Small (fun x => r (bump i x)) :=
  h.mono fun j t x => (congrArg r (comm_bump i j x)).trans (t _)

namespace Force
variable {P : Event}

theorem zero (i : ℕ) : Force (fun x => x i = 0) := by
  let r : Point → Prop := fun x => x i = 0
  refine ⟨Prop,inferInstance,r,id,(Small.coord i).map (· = 0),fun _ => Iff.rfl,?_⟩
  intro a c x
  apply walk (fun y => y i = 0 → a y) _ _ x
  · rw [c.start]
    exact id
  intro j y ih eq
  by_cases e : i = j
  · subst j; simp at eq
  have g := ih ((away e y).symm.trans eq)
  obtain ⟨z,h,k⟩ := c.pair j y
  rwa [k,show r (bump j z) = r z by simp [r,away e],← h]

theorem equal (i j : ℕ) : Force (fun x => x i = x j) := by
  by_cases ne : i = j
  · subst j; simpa using trivial
  let r := fun x : Point => (x i = x j,x i = x j + 1)
  have hs : Small r := ((Small.coord i).prod (Small.coord j)).map
    (fun p => (p.1 = p.2,p.1 = p.2+1))
  refine ⟨Prop × Prop,inferInstance,r,Prod.fst,hs,fun _ => Iff.rfl,?_⟩
  intro a c
  have base (x : Point) : x i = 0 → x j = 0 → (a x).1 := by
    apply walk (fun y => y i = 0 → y j = 0 → (a y).1) _ _ x
    · rw [c.start]
      simp [r]
    intro k y ih u v
    by_cases p : i = k
    · subst k; simp at u
    by_cases q : j = k
    · subst k; simp at v
    have g := ih ((away p y).symm.trans u) ((away q y).symm.trans v)
    obtain ⟨z,h,l⟩ := c.pair k y
    rwa [l,show r (bump k z) = r z by simp [r,away p,away q],← h]
  have step (x : Point) (v : (a x).1) : (a (bump j (bump i x))).1 := by
    obtain ⟨y,ey,hy⟩ := c.pair i x
    have q : (a (bump i x)).2 := by
      rw [hy]
      rw [ey] at v
      simpa [r,away (Ne.symm ne)] using v
    obtain ⟨z,ez,hz⟩ := c.pair j (bump i x)
    rw [hz]
    rw [ez] at q
    simpa [r,away ne] using q
  have diag (n : ℕ) : ∀ x : Point, x i = n → x j = n → (a x).1 := by
    induction n with
    | zero => exact base
    | succ n ih =>
      intro x u v
      let y := (x.update i n).update j n
      have eq : bump j (bump i y) = x := by
        ext k
        by_cases z : k = i
        · subst k; simp [y,away ne,update_at ne,u]
        by_cases l : k = j
        · subst k; simp [y,away (Ne.symm ne),v]
        simp [y,away z,away l,update_at z,update_at l]
      rw [← eq]
      exact step y (ih y (by simp [y,update_at ne]) (by simp [y]))
  exact fun x h => diag (x i) x rfl h.symm

theorem next (h : Force P) (i : ℕ) : Force (fun x => P (bump i x)) := by
  obtain ⟨A,_,r,o,s,e,v⟩ := h
  let g := fun x => (r x,r (bump i x))
  refine ⟨A × A,inferInstance,g,fun t => o t.2,s.prod (s.step i),fun x => e _,?_⟩
  intro a c x hx
  have w := v _ (c.map Prod.fst) _ hx
  obtain ⟨y,h1,h2⟩ := c.pair i x
  rw [h1]
  rw [h2] at w
  exact w

theorem succ (i j : ℕ) : Force (fun x => x i + 1 = x j) := by
  by_cases n : j = i
  · subst j
    have h := (equal i (i+1)).and ((equal i (i+1)).next i)
    apply h.of_iff
    intro x
    rw [here,away (show i+1 ≠ i by omega)]
    constructor
    · rintro ⟨p,q⟩; exact q.trans p.symm
    · intro p; omega
  apply ((equal i j).next i).of_iff
  intro x
  rw [here,away n]

end Force
end GridCode.Tape
end

/-! ## TapeProject -/
section
namespace GridCode.Tape
open Filter
open scoped Classical

variable {P : Event}

def Outside (S : Finset ℕ) (x y : Point) : Prop := ∀ i ∉ S, y i = x i

theorem paste (S : Finset ℕ) (x : Point) (f : ℕ → ℕ) :
    ∃ y : Point, Outside S x y ∧ ∀ i ∈ S, y i = f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,fun _ _ => rfl,by simp⟩
  | insert i S hi ih =>
    obtain ⟨y,e,u⟩ := ih
    refine ⟨y.update i (f i),?_,?_⟩
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      exact (update_at hj.1 _ _).trans (e _ hj.2)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|m
      · simp
      exact (update_at (show j ≠ i by rintro rfl; contradiction) _ _).trans (u _ m)

namespace Force

theorem proj (h : Force P) (i : ℕ) : Force (fun x => ∃ n, P (x.update i n)) := by
  let p := fun x : Point => ∃ n, P (x.update i n)
  have m := h.small
  have u : Small p := by
    unfold Small at *
    filter_upwards [m,eventually_gt_atTop i] with j v e x
    simp only [p,bump_update e.ne',v]
  obtain ⟨A,_,r,o,s,g,v⟩ := h
  refine ⟨A × Prop,inferInstance,fun x => (r x,p x),Prod.snd,s.prod u,fun _ => Iff.rfl,?_⟩
  intro a c x
  rintro ⟨n,t⟩
  have stable (y : Point) : p (bump i y) = p y := by
    have eq (k : ℕ) : (bump i y).update i k = y.update i k := by
      ext j
      by_cases b : j = i
      · subst j; simp
      rw [update_at b,update_at b,away b]
    simp only [p,eq]
  rw [← c.independent Prod.snd stable x n]
  have b := v _ (c.map Prod.fst) _ t
  obtain ⟨y,h1⟩ := c.at (x.update i n)
  rw [h1] at b ⊢
  exact ⟨y i,by rw [Finsupp.update_self]; exact (g _).mp b⟩

theorem batch (h : Force P) (S : Finset ℕ) : Force (fun x => ∃ y, Outside S x y ∧ P y) := by
  induction S using Finset.induction_on with
  | empty =>
    apply h.of_iff
    intro x
    constructor
    · exact fun t => ⟨x,fun _ _ => rfl,t⟩
    · rintro ⟨y,c,g⟩
      rwa [← show y = x from Finsupp.ext fun j => c j (by simp)]
  | insert i S _ ih =>
    apply (ih.proj i).of_iff
    intro x
    constructor
    · rintro ⟨n,y,c,g⟩
      refine ⟨y,?_,g⟩
      intro j hj
      rw [Finset.mem_insert,not_or] at hj
      exact (c j hj.2).trans (update_at hj.1 _ _)
    · rintro ⟨y,c,g⟩
      refine ⟨y i,y,?_,g⟩
      intro j hj
      by_cases e : j = i
      · subst j; simp
      rw [update_at e]
      exact c _ (by simp [hj,e])

theorem subst (h : Force P) {i j : ℕ} (ne : j ≠ i) :
    Force (fun x => P (x.update i (x j))) := by
  apply ((h.and (equal i j)).proj i).of_iff
  intro x
  simp [update_at ne]

end Force

end GridCode.Tape
end

/-! ## TapeIterate -/
section
/-! # A clock axis and two registers implement primitive recursion. -/
namespace GridCode.Tape
open Filter
open scoped Classical

theorem recover (i : ℕ) (x : Point) {n : ℕ} (h : x i = n+1) :
    bump i (x.update i n) = x := by
  ext j
  by_cases u : j = i
  · subst j; simp [h]
  rw [away u,update_at u]

namespace Force

theorem iterate (i j k : ℕ) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (F G : Point → ℕ) (s : Small F)
    (fj : ∀ x n, F (x.update j n) = F x) (fk : ∀ x n, F (x.update k n) = F x)
    (start : Force (fun x => x i = 0 ∧ F x = x j))
    (step : Force (fun x => G x = x j))
    (rule : ∀ x, F x = x k → F (bump i x) = G x) :
    Force (fun x => F x = x j) := by
  obtain ⟨A,_,r,o,h,e,u⟩ := start
  obtain ⟨B,_,t,p,g,d,v⟩ := step
  obtain ⟨C,_,w,l,f,a,m⟩ := equal j k
  let P (x : Point) := F x = x j
  let Q (x : Point) := F x = x k
  let gold (x : Point) := (r x,t x,w x,P x,Q x)
  have hp : Small P := (s.prod (Small.coord j)).map (fun q => q.1 = q.2)
  have hq : Small Q := (s.prod (Small.coord k)).map (fun q => q.1 = q.2)
  have HB (i : ℕ) (x : Point) : bump i x = x.update i (x i + 1) := by
    ext b
    by_cases z : b = i
    · subst b; simp
    rw [away z,update_at z]
  have indP (x : Point) : P (bump k x) = P x := by
    unfold P
    rw [away jk,HB,fk]
  have indQ (x : Point) : Q (bump j x) = Q x := by
    unfold Q
    rw [away jk.symm,HB,fj]
  refine ⟨A × B × C × Prop × Prop,inferInstance,gold,fun b => b.2.2.2.1,
    h.prod (g.prod (f.prod (hp.prod hq))),fun _ => Iff.rfl,?_⟩
  intro b c
  let out := fun x => (b x).2.2.2.1
  let aux := fun x => (b x).2.2.2.2
  have prev (x : Point) (z : x i = 0) (hx : P x) : out x := by
    have y := u _ (c.map Prod.fst) x ⟨z,hx⟩
    obtain ⟨t,eq⟩ := c.at x
    rw [eq] at y
    unfold out
    rw [eq]
    exact ((e t).mp y).2
  have copy (x : Point) (eq : x j = x k) (hx : out x) : aux x := by
    have y := m _ (c.map (fun z => z.2.2.1)) x eq
    obtain ⟨t,et⟩ := c.at x
    unfold out at hx
    unfold aux
    rw [et] at y hx ⊢
    exact Eq.trans (show F t = t j from hx) ((a t).mp y)
  have tick (x : Point) (eq : G x = x j) (hx : aux x) : out (bump i x) := by
    have y := v _ (c.map (fun z => z.2.1)) x eq
    obtain ⟨t,et,ez⟩ := c.pair i x
    unfold aux at hx
    unfold out
    rw [et] at y hx
    rw [ez]
    exact (rule t hx).trans (((d t).mp y).trans (away ji t).symm)
  have prog (n : ℕ) : ∀ x : Point, x i = n → P x → out x := by
    induction n with
    | zero => exact prev
    | succ n ih =>
      intro x ht hx
      let y := x.update i n
      let z := y.update k (F y)
      have hz : F z = z k := by simp [z,fk]
      have atZ : bump i z = x.update k (F y) := by
        rw [show z = y.update k (F y) from rfl,← bump_update ki.symm,
          show bump i y = x from recover i x ht]
      have q : aux z := by
        have eq := c.independent (fun b => b.2.2.2.2) indQ z (z k)
        change aux _ = aux _ at eq
        rw [← eq]
        apply copy
        · simp [update_at jk.symm]
        apply ih
        · simp [z,y,update_at ji.symm,update_at ki.symm]
        · simpa [P,fj] using hz
      have stepOK : G z = z j := by
        rw [← rule z hz,atZ,fk]
        exact (show F x = x j from hx).trans
          ((update_at ji x n).symm.trans (update_at jk y (F y)).symm)
      have r := tick z stepOK q
      rw [atZ] at r
      exact Eq.mp (c.independent (fun b => b.2.2.2.1) indP x (F y)) r
  exact fun x => prog (x i) x rfl

end Force
end GridCode.Tape
end

/-! ## TapeGraph -/
section
namespace GridCode.Tape
open Filter
open scoped Classical

open List.Vector
abbrev Vec (n : ℕ) := List.Vector ℕ n
abbrev Axes (n : ℕ) := Fin n → ℕ

variable {n m : ℕ}

noncomputable def dataAt (a : Axes n) (x : Point) := ofFn (fun i => x (a i))

def extend (i : ℕ) (a : Axes n) : Axes (n+1) := Fin.cons i a

@[simp] theorem data_get (a : Axes n) (x : Point) (i : Fin n) :
    (dataAt a x).get i = x (a i) := get_ofFn _ _

@[simp] theorem data_head (a : Axes (n+1)) (x : Point) :
    (dataAt a x).head = x (a 0) := head_ofFn _

@[simp] theorem data_tail (a : Axes (n+1)) (x : Point) :
    (dataAt a x).tail = dataAt (fun i => a i.succ) x := tail_ofFn _

theorem data_cons (a : Axes n) (x : Point) (i : ℕ) :
    dataAt (extend i a) x = x i ::ᵥ dataAt a x := by
  rw [← cons_head_tail (dataAt (extend i a) x),data_head,data_tail]
  simp [extend]

theorem small_data (a : Axes n) : Small (dataAt a) := by
  have ev := eventually_all.mpr (fun i => Small.coord (a i))
  filter_upwards [ev] with j h x
  exact List.Vector.ext fun i => by rw [data_get,data_get,h i x]

theorem data_update (a : Axes n) {i : ℕ} (fresh : ∀ t, a t ≠ i) (x : Point) (m : ℕ) :
    dataAt a (x.update i m) = dataAt a x := by
  apply List.Vector.ext
  intro t
  rw [data_get,data_get,update_at (fresh t)]

def Graph (f : Vec n → ℕ) : Prop :=
  ∀ (a : Axes n) (j : ℕ), Force (fun x => f (dataAt a x) = x j)

namespace Graph

theorem comp {f : Vec n → ℕ} {g : Fin n → Vec m → ℕ}
    (hf : Graph f) (hg : ∀ i, Graph (g i)) :
    Graph (fun v => f (ofFn fun i => g i v)) := by
  intro a j
  let M := Finset.univ.sup a + j + 1
  let t := fun i : Fin n => M + i.val
  have inj : Function.Injective t := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  let S := Finset.univ.image t
  have fresh : ∀ u < M, u ∉ S := by
    intro u hu e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    unfold t at hu
    omega
  have newA (i : Fin m) : a i ∉ S := by
    apply fresh
    have h := Finset.le_sup (f := a) (Finset.mem_univ i)
    unfold M
    omega
  have newJ := fresh j (by unfold M; omega)
  have agree {x y} (p : Outside S x y) : dataAt a y = dataAt a x := by
    apply List.Vector.ext
    intro i
    rw [data_get,data_get,p _ (newA i)]
  have h := (hf t j).and (Force.all _ (fun i => hg i a (t i)))
  apply (h.batch S).of_iff
  intro x
  constructor
  · rintro ⟨y,eq,v,r⟩
    have w : dataAt t y = ofFn (fun i => g i (dataAt a x)) := by
      apply List.Vector.ext
      intro i
      rw [data_get,get_ofFn,← r i,agree eq]
    rwa [w,eq j newJ] at v
  · intro v
    let values := fun i => g i (dataAt a x)
    obtain ⟨y,eq,vy⟩ := paste S x (Function.extend t values (fun _ => 0))
    have aux (i : Fin n) : y (t i) = values i :=
      (vy (t i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (inj.extend_apply _ _ i)
    have w : dataAt t y = ofFn values := List.Vector.ext fun i => by
      rw [data_get,get_ofFn,aux]
    refine ⟨y,eq,?_,?_⟩
    · rw [w,eq j newJ]; exact v
    · intro i; rw [agree eq,aux]

end Graph
end GridCode.Tape
end

/-! ## TapePrim -/
section
namespace GridCode.Tape
open Filter
open scoped Classical

open List.Vector

namespace Graph
variable {n : ℕ} {f : Vec n → ℕ} {g : Vec (n+2) → ℕ}

theorem prec_core (hf : Graph f) (hg : Graph g) (a : Axes n) (u v : ℕ) :
    Force (fun x => Nat.rec (f (dataAt a x))
      (fun y z => g (y ::ᵥ z ::ᵥ dataAt a x)) (x u) = x v) := by
  let i := Finset.univ.sup a + u + v + 1
  let j := i+1
  let k := i+2
  have lt (t : Fin n) : a t < i := by
    have h := Finset.le_sup (f := a) (Finset.mem_univ t)
    unfold i
    omega
  have ai (t : Fin n) : a t ≠ i := (lt t).ne
  have aj (t : Fin n) : a t ≠ j := by have := lt t; unfold j; omega
  have ak (t : Fin n) : a t ≠ k := by have := lt t; unfold k; omega
  have ji : j ≠ i := by unfold j; omega
  have ki : k ≠ i := by unfold k; omega
  have jk : j ≠ k := by unfold j k; omega
  let V (t : ℕ) (z : Vec n) : ℕ := Nat.rec (f z) (fun y w => g (y ::ᵥ w ::ᵥ z)) t
  let F (x : Point) := V (x i) (dataAt a x)
  let G (x : Point) := g (x i ::ᵥ x k ::ᵥ dataAt a x)
  have hs : Small F := ((Small.coord i).prod (small_data a)).map (fun p => V p.1 p.2)
  have fj (x : Point) (m : ℕ) : F (x.update j m) = F x := by
    simp only [F,data_update a aj,update_at ji.symm]
  have fk (x : Point) (m : ℕ) : F (x.update k m) = F x := by
    simp only [F,data_update a ak,update_at ki.symm]
  have z : Force (fun x => x i = 0 ∧ F x = x j) := by
    apply ((Force.zero i).and (hf a j)).of_iff
    intro x
    refine and_congr_right fun h => ?_
    rw [show F x = f (dataAt a x) by simp [F,h,V]]
  have t : Force (fun x => G x = x j) := by
    apply (hg (extend i (extend k a)) j).of_iff
    intro x
    rw [data_cons,data_cons]
  have rule (x : Point) (eq : F x = x k) : F (bump i x) = G x := by
    have data : dataAt a (bump i x) = dataAt a x := by
      apply List.Vector.ext
      intro l
      rw [data_get,data_get,away (ai l)]
    unfold F G
    rw [data,here,← eq]
  have h := Force.iterate i j k ji ki jk F G hs fj fk z t rule
  have ui : u ≠ i := by unfold i; omega
  have vj : v ≠ j := by unfold j i; omega
  apply ((h.subst ui).subst vj).of_iff
  intro x
  simp only [F,update_at ji,update_at (show u ≠ j by unfold j i; omega),
    data_update a ai,data_update a aj,Finsupp.update_apply]
  simp [V]

theorem prec (hf : Graph f) (hg : Graph g) :
    Graph (fun v : Vec (n+1) =>
      Nat.rec (f v.tail) (fun y z => g (y ::ᵥ z ::ᵥ v.tail)) v.head) := by
  intro a j
  apply (prec_core hf hg (fun t => a t.succ) (a 0) j).of_iff
  intro x
  simp only [data_head,data_tail]

theorem of_prim (h : Nat.Primrec' f) : Graph f := by
  induction h with
  | zero =>
    intro _ j
    exact (Force.zero j).of_iff fun _ => eq_comm
  | succ =>
    intro a j
    apply (Force.succ (a 0) j).of_iff
    intro x
    simp only [data_head]
  | get t =>
    intro a j
    apply (Force.equal (a t) j).of_iff
    intro x
    simp only [data_get]
  | comp h _ _ u v => exact u.comp v
  | prec _ _ u v => exact u.prec v

end Graph

end GridCode.Tape
end

/-! ## TapeHalt -/
section
namespace GridCode.Tape
open Filter
open scoped Classical

open Board
open Nat.Partrec

theorem graph_pair {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    Force (fun x => f (x 0) (x 1) = x 2) := by
  have v := Graph.of_prim (Nat.Primrec'.prim_iff₂.mpr h)
    (fun i => i.val) 2
  apply v.of_iff
  intro x
  simp

theorem on_axis {p : ℕ → Prop} (h : REPred p) : Force (fun x => p (x 0)) := by
  obtain ⟨q,hq,g⟩ := Check.approx h
  let f := fun i j => if q i j then 0 else 1
  have v : Primrec₂ f := Primrec.ite hq (Primrec.const 0) (Primrec.const 1)
  have mark := ((graph_pair v).and (Force.zero 2)).proj 2
  apply (mark.proj 1).of_iff
  intro x
  simp [Finsupp.update_apply,f,g]

def halts (e : ℕ) : Prop := ((Denumerable.ofNat Code e).eval 0).Dom

theorem halts_re : REPred halts := by
  have h := ComputablePred.halting_problem_re 0
  unfold REPred at h
  exact h.comp (Primrec.ofNat Code).to_comp

theorem not_re : ¬REPred (fun e => ¬ halts e) := by
  intro h
  unfold REPred at h
  apply ComputablePred.halting_problem_not_re 0
  have a : REPred (fun c : Code => ¬ halts (Encodable.encode c)) :=
    h.comp Primrec.encode.to_comp
  simpa [halts] using a

end GridCode.Tape
end

/-! ## TapeAxes -/
section
namespace GridCode.Tape
open Filter
open scoped Classical

open Board

noncomputable def primes := Set.Infinite.natEmbedding _ Nat.infinite_setOfPred_prime
noncomputable def factor (i : ℕ) : ℕ := (primes i).val
theorem prime (i : ℕ) : (factor i).Prime := (primes i).property
theorem inject : Function.Injective factor :=
  fun _ _ h => primes.injective (Subtype.ext h)

noncomputable def point (m : ℕ) : Point :=
  Finsupp.comapDomain factor m.factorization inject.injOn

theorem point_at (m i : ℕ) : point m i = m.factorization (factor i) := rfl

@[simp] theorem point_one : point 1 = 0 := by
  ext i
  rw [point_at,Nat.factorization_one]; rfl

theorem point_mul (i m : ℕ) (hm : 0 < m) : point (factor i * m) = bump i (point m) := by
  ext j
  rw [point_at,Nat.factorization_mul (prime i).ne_zero hm.ne',(prime i).factorization,
    Finsupp.add_apply,bump,Finsupp.add_apply,point_at,add_comm,Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [inject.eq_iff]

theorem point_pow (i e : ℕ) : point (factor i ^ e) = Finsupp.single i e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',point_mul _ _ (pow_pos (prime i).pos _),bump,ih,Finsupp.single_add]

variable {d : ℕ}

noncomputable def addr (k : Fin d → ℕ) (x : Point) : ℕ := ∏ i, k i ^ (x i.val)

theorem addr_zero (k : Fin d → ℕ) : addr k 0 = 1 := by simp [addr]

theorem addr_step (k : Fin d → ℕ) (x : Point) (i : Fin d) :
    addr k (bump i.val x) = k i * addr k x := by
  have a (j : Fin d) : k j ^ (bump i.val x j.val) = (if i = j then k j else 1) * k j ^ x j.val := by
    by_cases e : i = j
    · subst j; simp [pow_succ']
    rw [away (fun u => e (Fin.ext u.symm)),if_neg e,one_mul]
  simp only [addr,a,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]

theorem addr_skip (k : Fin d → ℕ) (x : Point) {i : ℕ} (h : d ≤ i) :
    addr k (bump i x) = addr k x :=
  Finset.prod_congr rfl fun j _ => by rw [away (j.isLt.trans_le h).ne]

theorem addr_reach (k : Fin d → ℕ) (x : Point) : Reach k (addr k x) := by
  apply walk (fun y => Reach k (addr k y)) _ _ x
  · rw [addr_zero]; exact .start
  intro i y h
  by_cases e : i < d
  · rw [addr_step _ _ (⟨i,e⟩ : Fin d)]
    exact .step _ h
  · rwa [addr_skip k _ (le_of_not_gt e)]

theorem addr_pow (k : Fin d → ℕ) (i : Fin d) (n : ℕ) :
    addr k (Finsupp.single i.val n) = k i ^ n := by
  induction n with
  | zero => simp [addr_zero]
  | succ n ih =>
    rw [Finsupp.single_add,← bump,addr_step,ih,pow_succ']

end GridCode.Tape
end

/-! ## TapeBridge -/
section
/-!
# From finite local rules to exact open convex codes

The local constraints may depend on a fixed machine, but the only
unbounded input of their geometric compilation is the length e.
-/
namespace GridCode.Tape
open Filter
open scoped Classical

open Board
variable {A : Type} {d : ℕ}

noncomputable def scale (d : ℕ) (i : Fin (d+1)) : ℕ := factor i.val

def board (d : ℕ) (r : Point → A) (ok : A → Prop) : Rules (Fin (d+1)) A where
  start a := a = r 0
  edge i a b := ∃ y, a = r y ∧ b = r (bump i.val y)
  goal := ok

noncomputable def actual (d : ℕ) (r : Point → A) (ok : A → Prop) :
    Run (scale d) (board d r ok) where
  val m := r (point m)
  init := by change r (point 1) = r 0; rw [point_one]
  next i m h := ⟨_,rfl,congrArg r (point_mul i m h)⟩

theorem push {r : Point → A} {ok : A → Prop} {e : ℕ}
    (h : ok (r (Finsupp.single 0 e))) : Good (scale d) (board d r ok) 0 e := by
  refine ⟨actual d r ok,?_⟩
  change ok (r (point (factor 0 ^ e)))
  rwa [point_pow]

theorem pull {r : Point → A} {ok : A → Prop} {e : ℕ}
    (sm : ∀ i ≥ d, ∀ x, r (bump i x) = r x)
    (h : Weak (scale d) (board d r ok) 0 e) :
    ∃ a, Copy r a ∧ ok (a (Finsupp.single 0 e)) := by
  obtain ⟨a,h⟩ := h
  let k := scale d
  let b := fun x => a.val (addr k x)
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · unfold b
    rw [addr_zero]
    exact a.init
  · intro i x
    by_cases g : i < d+1
    · let l : Fin (d+1) := ⟨i,g⟩
      unfold b
      rw [addr_step k x l]
      exact a.next l _ (addr_reach k x)
    · have ge := le_of_not_gt g
      obtain ⟨y,z,_⟩ := a.next 0 _ (addr_reach k x)
      refine ⟨y,z,?_⟩
      unfold b
      rw [addr_skip k x ge,sm i (by omega)]
      exact z
  · unfold b
    rw [show addr k (Finsupp.single 0 e) = k 0 ^ e from addr_pow k 0 e]
    exact h

theorem reduce {p : ℕ → Prop} (h : REPred p) (c : REPred target) :
    REPred (fun e => ¬p e) := by
  obtain ⟨A,f,r,o,s,hv,g⟩ := on_axis h
  obtain ⟨d,sm⟩ := eventually_atTop.mp s
  let _ := Fintype.ofFinite A
  apply transfer (k := scale d) (fun j => (prime j.val).one_le)
    (board d r (fun x => ¬ o x)) 0 _ _ c
  · intro e hn
    apply push
    intro v
    apply hn
    simpa using (hv _).mp v
  · intro e w hp
    obtain ⟨a,u,t⟩ := pull sm w
    exact t (g a u _ (by simpa using hp))

theorem not_enumerable : ¬REPred target :=
  fun h => not_re (reduce halts_re h)

end GridCode.Tape
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_convexity_decidable.main) := by
  exact fun h => GridCode.Tape.not_enumerable h.to_re
