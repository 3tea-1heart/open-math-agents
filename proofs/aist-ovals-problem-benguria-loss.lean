import OMAStatements.S_aist_ovals_problem_benguria_loss
import Mathlib
-- Agent: claudecode
-- Model: claude-sonnet-5-6-xhigh
-- aist-ovals-problem-benguria-loss from the complete reduction aist-ovals-problem-benguria-loss.R2: the reduction and the accepted proofs of all its hypotheses
-- are on main; they are joined here unchanged apart from import lines and the names of their final theorems,
-- followed by one assembly line. Each part keeps its own credit comments.

/- ===== verbatim: reductions/aist-ovals-problem-benguria-loss.R2.lean (import lines dropped) ===== -/
section R383_red

/-!
# Reduction of the Benguria-Loss Ovals Conjecture into 4 Self-Contained Steps

Source: https://arxiv.org/abs/2609.10775 (problem statement)
Proof architecture follows:
- Durvudkhan Suragan, *A Proof of the Ovals Conjecture*, arXiv:2611.31665 (2026)
- Jochen Denzler, *Existence and Regularity for a Curvature Dependent Variational Problem*,
  arXiv:1301.6322 (2013) / Trans. Amer. Math. Soc. 367 (2015), 3829-3845

We decompose the Benguria-Loss conjecture into four standalone lemmas (each < 512 KiB):
- `H1`: Suragan's ODE exclusion theorem (no forced closed orbit with zero cosine mean).
- `H2`: Existence, zero-set dichotomy, Euler-Lagrange regularity, and planarity of an H¹ minimizer
  whenever the Rayleigh inequality fails.
- `H3`: Case A (nowhere-vanishing minimizer): convex polar coordinates and rescaling produce a
  forced closed orbit violating `H1`.
- `H4`: Case B (D-shaped minimizer on `(0, L)`, `π < L ≤ 2π`): polar coordinates and Denzler's
  cubic-spline competitor yield a contradiction.
-/

open scoped BigOperators Real
open Filter Topology MeasureTheory Set intervalIntegral Function Real

namespace OMA.R_aist_ovals_problem_benguria_loss_R2

def H1 : Prop :=
  ∀ (c P : ℝ) (Y₁ Y₂ θ : ℝ → ℝ), c ≠ 0 → 0 < P →
    (∀ t, HasDerivAt Y₁ (deriv Y₁ t) t ∧ HasDerivAt Y₂ (deriv Y₂ t) t ∧
      HasDerivAt (deriv Y₁) (-Y₁ t - c * Y₂ t ^ 2 / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t ∧
      HasDerivAt (deriv Y₂) (-Y₂ t + c * (Y₁ t * Y₂ t) / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t) →
    Periodic Y₁ P → Periodic Y₂ P → (∀ t, 0 < Y₁ t ^ 2 + Y₂ t ^ 2) →
    (∀ t, HasDerivAt θ (deriv θ t) t) → (∀ t, 0 < deriv θ t) →
    (∀ t, θ (t + P) = θ t + 2 * π) →
    (∀ t, Y₁ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * cos (θ t) ∧
          Y₂ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * sin (θ t)) →
    ∫ t in (0 : ℝ)..P, Y₁ t / √(Y₁ t ^ 2 + Y₂ t ^ 2) ≠ 0

def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  let V := EuclideanSpace ℝ (Fin m)
  let p2 := 2 * π
  let mu := volume.restrict (Ioc (0 : ℝ) p2)
  let ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
  let en (h : ℝ → V) := ∫ s in (0 : ℝ)..p2, ‖h s‖ ^ 2
  let sg (v : V) := ‖v‖⁻¹ • v
  let adm (q : V) (h : ℝ → V) :=
    Periodic h p2 ∧ MemLp h 2 mu ∧ ∫ t in (0 : ℝ)..p2, h t = 0 ∧
    ∫ s in (0 : ℝ)..p2, ‖ev q h s‖ ^ 2 = 1 ∧
    ∃ u : ℝ → V, AEStronglyMeasurable u mu ∧ (∀ᵐ s ∂mu, ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂mu, ev q h s ≠ 0 → u s = sg (ev q h s)) ∧ ∫ s in (0 : ℝ)..p2, u s = 0
  let fc (ν v : V) := ‖v‖⁻¹ • (ν - inner ℝ (sg v) ν • sg v)
  ∀ γ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ → Periodic γ p2 → (∀ s, ‖deriv γ s‖ = 1) →
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → Periodic φ p2 →
  ∫ s in (0 : ℝ)..p2, deriv φ s ^ 2 + ‖deriv (deriv γ) s‖ ^ 2 * φ s ^ 2 < ∫ s in (0 : ℝ)..p2, φ s ^ 2 →
  ∃ (q : V) (h ψ' : ℝ → V) (e₁ e₂ : V) (ν L : ℝ),
    adm q h ∧ 0 < en h ∧ en h < 1 ∧ (∀ q' h', adm q' h' → en h ≤ en h') ∧
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ 0 < ν ∧ π < L ∧ L ≤ p2 ∧
    (∀ s ∈ Ioo 0 L, ev q h s ≠ 0 ∧ HasDerivAt (ev q h) (ψ' s) s ∧
      HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s ∧
      ev q h s = inner ℝ e₁ (ev q h s) • e₁ + inner ℝ e₂ (ev q h s) • e₂ ∧
      ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂ (ψ' s) • e₂) ∧
    ((L = p2 ∧ (∀ s, ev q h s ≠ 0) ∧ Periodic ψ' p2 ∧
        (∀ s, HasDerivAt (ev q h) (ψ' s) s ∧ HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s) ∧
        ∫ s in (0 : ℝ)..p2, sg (ev q h s) = 0) ∨
     (ev q h 0 = 0 ∧ (∀ s ∈ Icc L p2, ev q h s = 0) ∧
        ∫ s in (0 : ℝ)..L, sg (ev q h s) = (-(p2 - L)) • e₁))

def H3 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  let V := EuclideanSpace ℝ (Fin m)
  let p2 := 2 * π
  let mu := volume.restrict (Ioc (0 : ℝ) p2)
  let ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
  let en (h : ℝ → V) := ∫ s in (0 : ℝ)..p2, ‖h s‖ ^ 2
  let sg (v : V) := ‖v‖⁻¹ • v
  let adm (q : V) (h : ℝ → V) :=
    Periodic h p2 ∧ MemLp h 2 mu ∧ ∫ t in (0 : ℝ)..p2, h t = 0 ∧
    ∫ s in (0 : ℝ)..p2, ‖ev q h s‖ ^ 2 = 1 ∧
    ∃ u : ℝ → V, AEStronglyMeasurable u mu ∧ (∀ᵐ s ∂mu, ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂mu, ev q h s ≠ 0 → u s = sg (ev q h s)) ∧ ∫ s in (0 : ℝ)..p2, u s = 0
  let fc (ν v : V) := ‖v‖⁻¹ • (ν - inner ℝ (sg v) ν • sg v)
  ∀ (q : V) (h ψ' : ℝ → V) (e₁ e₂ : V) (ν : ℝ),
    adm q h → 0 < en h → en h < 1 → (∀ q' h', adm q' h' → en h ≤ en h') →
    ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → 0 < ν →
    (∀ s ∈ Ioo 0 p2,
      ev q h s = inner ℝ e₁ (ev q h s) • e₁ + inner ℝ e₂ (ev q h s) • e₂ ∧
      ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂ (ψ' s) • e₂) →
    (∀ s, ev q h s ≠ 0) → Periodic ψ' p2 →
    (∀ s, HasDerivAt (ev q h) (ψ' s) s ∧ HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s) →
    ∫ s in (0 : ℝ)..p2, sg (ev q h s) = 0 →
    ∃ (c P : ℝ) (Y₁ Y₂ θ : ℝ → ℝ), c ≠ 0 ∧ 0 < P ∧
      (∀ t, HasDerivAt Y₁ (deriv Y₁ t) t ∧ HasDerivAt Y₂ (deriv Y₂ t) t ∧
        HasDerivAt (deriv Y₁) (-Y₁ t - c * Y₂ t ^ 2 / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t ∧
        HasDerivAt (deriv Y₂) (-Y₂ t + c * (Y₁ t * Y₂ t) / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t) ∧
      Periodic Y₁ P ∧ Periodic Y₂ P ∧ (∀ t, 0 < Y₁ t ^ 2 + Y₂ t ^ 2) ∧
      (∀ t, HasDerivAt θ (deriv θ t) t) ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + P) = θ t + 2 * π) ∧
      (∀ t, Y₁ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * cos (θ t) ∧
            Y₂ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * sin (θ t)) ∧
      ∫ t in (0 : ℝ)..P, Y₁ t / √(Y₁ t ^ 2 + Y₂ t ^ 2) = 0

def H4 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  let V := EuclideanSpace ℝ (Fin m)
  let p2 := 2 * π
  let mu := volume.restrict (Ioc (0 : ℝ) p2)
  let ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
  let en (h : ℝ → V) := ∫ s in (0 : ℝ)..p2, ‖h s‖ ^ 2
  let sg (v : V) := ‖v‖⁻¹ • v
  let adm (q : V) (h : ℝ → V) :=
    Periodic h p2 ∧ MemLp h 2 mu ∧ ∫ t in (0 : ℝ)..p2, h t = 0 ∧
    ∫ s in (0 : ℝ)..p2, ‖ev q h s‖ ^ 2 = 1 ∧
    ∃ u : ℝ → V, AEStronglyMeasurable u mu ∧ (∀ᵐ s ∂mu, ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂mu, ev q h s ≠ 0 → u s = sg (ev q h s)) ∧ ∫ s in (0 : ℝ)..p2, u s = 0
  let fc (ν v : V) := ‖v‖⁻¹ • (ν - inner ℝ (sg v) ν • sg v)
  ∀ (q : V) (h ψ' : ℝ → V) (e₁ e₂ : V) (ν L : ℝ),
    adm q h → 0 < en h → en h < 1 → (∀ q' h', adm q' h' → en h ≤ en h') →
    ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → 0 < ν → π < L → L ≤ p2 →
    (∀ s ∈ Ioo 0 L, ev q h s ≠ 0 ∧ HasDerivAt (ev q h) (ψ' s) s ∧
      HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s ∧
      ev q h s = inner ℝ e₁ (ev q h s) • e₁ + inner ℝ e₂ (ev q h s) • e₂ ∧
      ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂ (ψ' s) • e₂) →
    ev q h 0 = 0 → (∀ s ∈ Icc L p2, ev q h s = 0) →
    ∫ s in (0 : ℝ)..L, sg (ev q h s) = (-(p2 - L)) • e₁ →
    False

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_aist_ovals_problem_benguria_loss.main := by
  intro h1 h2 h3 h4 m hm γ hγ_s hγ_p hγ_u φ hφ_s hφ_p
  by_contra hfail
  push Not at hfail
  obtain ⟨q, h, ψ', e₁, e₂, ν, L, hadm, hpos, hlt, hmin, he₁, he₂, h12, hν, hL_gt, hL_le, hIoo, hcases⟩ :=
    h2 m hm γ hγ_s hγ_p hγ_u φ hφ_s hφ_p hfail
  rcases hcases with ⟨hLp, hnz, hper, hdall, hmean⟩ | ⟨h0, hzero, hmeanB⟩
  · subst hLp
    obtain ⟨c, P, Y₁, Y₂, θ, hc, hP, hosc, hp1, hp2, hsq, hθd, hθp, hθt, hpol, hiz⟩ :=
      h3 m hm q h ψ' e₁ e₂ ν hadm hpos hlt hmin he₁ he₂ h12 hν
        (fun s hs => ⟨(hIoo s hs).2.2.2.1, (hIoo s hs).2.2.2.2⟩) hnz hper hdall hmean
    exact h1 c P Y₁ Y₂ θ hc hP hosc hp1 hp2 hsq hθd hθp hθt hpol hiz
  · exact h4 m hm q h ψ' e₁ e₂ ν L hadm hpos hlt hmin he₁ he₂ h12 hν hL_gt hL_le hIoo h0 hzero hmeanB

end OMA.R_aist_ovals_problem_benguria_loss_R2

end R383_red

/- ===== verbatim: proofs/aist-ovals-problem-benguria-loss.R2.H1.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H1

-- Credit: @longvvy

/- Based on D. Suragan, A Proof of the Ovals Conjecture, arXiv:2611.31665.
   We vary the time of switching from the given radius to the harmonic
   radius. This only needs the two explicit solutions of the reference
   scalar equation. -/

noncomputable section
open Real Set Function intervalIntegral MeasureTheory Filter Topology
namespace OvalArc

private lemma inc {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (d : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f a ≤ f b := by
  have hd (t) (ht : t ∈ Icc a b) := (d t ht).choose_spec.1
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (f := f) _ _ _
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact (d t (interior_subset ht)).choose_spec.2

private lemma rise {f : ℝ → ℝ} {a b : ℝ} (h : a < b) (cf : Continuous f)
    (d : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt f v t ∧ 0 < v) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) cf.continuousOn _
    (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  rw [interior_Icc]
  intro t ht
  obtain ⟨v, hv, hp⟩ := d t ht
  rwa [hv.deriv]

private lemma prim {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x => ∫ s in a..x, f s) (f t) t :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _)
    hf.continuousAt

private lemma cst {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x y

private lemma cont {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt


structure Path (c : ℝ) where
  r : ℝ → ℝ
  v : ℝ → ℝ
  z : ℝ → ℝ
  w : ℝ → ℝ
  pos : ∀ t, 0 < r t
  dr : ∀ t, HasDerivAt r (v t) t
  dv : ∀ t, HasDerivAt v ((z t ^ 2 - r t ^ 2) / r t) t
  dz : ∀ t, HasDerivAt z ((-c * sin (w t) - v t * z t) / r t) t
  dw : ∀ t, HasDerivAt w (z t / r t) t
  start : w 0 = 0
  spin : ∀ t, 0 < z t

namespace Path
variable {c : ℝ} (A : Path c)
def E := A.r 0 ^ 2 + A.v 0 ^ 2 + A.z 0 ^ 2
def u (t : ℝ) := √(A.r t) * cos (A.w t / 2)
def p (t : ℝ) := √(A.r t) * (A.v t * cos (A.w t / 2) - A.z t * sin (A.w t / 2))
def a (t : ℝ) := 1 / (2 * A.r t)
lemma ca : Continuous A.a := by
  exact continuous_const.div (continuous_const.mul (cont A.dr)) fun t =>
    mul_ne_zero two_ne_zero (A.pos t).ne'
lemma pa (t : ℝ) : 0 < A.a t := by
  unfold a
  have := A.pos t
  positivity
lemma mono : StrictMono A.w := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(A.dw t).deriv]
  exact div_pos (A.spin t) (A.pos t)
lemma energy (t : ℝ) :
    A.r t ^ 2 + A.v t ^ 2 + A.z t ^ 2 + 2*c*(1 - cos (A.w t)) = A.E := by
  let f := fun x => A.r x ^ 2 + A.v x ^ 2 + A.z x ^ 2 + 2*c*(1 - cos (A.w x))
  have h (x) : HasDerivAt f 0 x := by
    have hx := (A.pos x).ne'
    apply (((((A.dr x).fun_pow 2).fun_add ((A.dv x).fun_pow 2)).fun_add ((A.dz x).fun_pow 2)).fun_add
      ((((A.dw x).cos).const_sub 1).const_mul (2*c))).congr_deriv
    norm_num
    field_simp
    ring
  simpa [f, A.start, E] using cst h t 0

lemma du (t : ℝ) : HasDerivAt A.u (A.a t * A.p t) t := by
  have hr := A.pos t
  have hs := sqrt_pos.mpr hr
  have h := ((A.dr t).sqrt hr.ne').fun_mul ((A.dw t).div_const 2).cos
  apply h.congr_deriv
  unfold a p
  field_simp
  rw [sq_sqrt hr.le]
  ring

private lemma half (w : ℝ) : sin w * sin (w/2) = (1-cos w) * cos (w/2) := by
  have h : 2 * (w/2) = w := by ring
  have h₁ := sin_two_mul (w/2)
  have h₂ := cos_two_mul' (w/2)
  rw [h] at h₁ h₂
  rw [h₁, h₂]
  linear_combination cos (w/2) * sin_sq_add_cos_sq (w/2)

private lemma alg (r s v z w c e : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : s^2 = r) (he : r^2 + v^2 + z^2 + 2*c*(1-cos w) = e) :
    v / (2*s) * (v*cos (w/2)-z*sin (w/2)) +
    s * (((z^2-r^2)/r*cos (w/2) + v*(-sin (w/2)*(z/r/2))) -
    ((-c*sin w-v*z)/r*sin (w/2) + z*(cos (w/2)*(z/r/2)))) =
    1 / (2*r) * (e-3*r^2) * (s*cos (w/2)) := by
  rw [← he]
  field_simp
  simp only [h]
  linear_combination 2*c*r * (half w)

lemma dp (t : ℝ) : HasDerivAt A.p (A.a t * (A.E - 3*A.r t^2) * A.u t) t := by
  have hr := A.pos t
  have hd := (A.dw t).div_const 2
  apply (((A.dr t).sqrt hr.ne').fun_mul (((A.dv t).fun_mul hd.cos).sub
    ((A.dz t).fun_mul hd.sin))).congr_deriv
  exact alg _ _ _ _ _ _ _ hr (sqrt_pos.mpr hr) (sq_sqrt hr.le) (A.energy t)

lemma cu : Continuous A.u := cont A.du
lemma cp : Continuous A.p := cont A.dp
lemma u0 : A.u 0 = √(A.r 0) := by simp [u, A.start]
lemma p0 : A.p 0 = √(A.r 0) * A.v 0 := by simp [p, A.start]
lemma mass (t : ℝ) : A.a t * A.u t ^ 2 = (1 + cos (A.w t)) / 4 := by
  have h := cos_two_mul (A.w t/2)
  rw [show 2*(A.w t/2) = A.w t by ring] at h
  unfold a u
  rw [mul_pow, sq_sqrt (A.pos t).le, h]
  have := A.pos t
  field_simp
  ring
end Path

-- A scalar differential inequality with an integrating factor.
private lemma barrier {f b : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hb : Continuous b)
    (hf : 0 ≤ f 0) (h : ∀ t ∈ Icc 0 x, ∃ d, HasDerivAt f d t ∧ b t * f t ≤ d) :
    0 ≤ f x := by
  let g := fun t => exp (-(∫ s in (0:ℝ)..t, b s))
  have hpos (t) : 0 < g t := exp_pos _
  have H : g 0 * f 0 ≤ g x * f x := by
    apply inc (f := fun t => g t * f t) hx
    intro t ht
    obtain ⟨d,hd,hl⟩ := h t ht
    refine ⟨_, ((prim hb 0 t).neg.exp).fun_mul hd, ?_⟩
    change 0 ≤ g t * -b t * f t + g t * d
    linarith [mul_nonneg (hpos t).le (sub_nonneg.mpr hl)]
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (hpos 0).le hf).trans H) (hpos x)

private lemma safe {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (cf : Continuous f)
    (hf : 0 ≤ f 0) (h : ∀ t ∈ Icc 0 x, f t < 0 → 0 ≤ deriv f t)
    (df : Differentiable ℝ f) : 0 ≤ f x := by
  by_contra! he
  obtain ⟨b, ⟨hb,hb'⟩, hm⟩ := (isCompact_Icc.inter_right
    (isClosed_le continuous_const cf)).exists_isMaxOn
    ⟨0,left_mem_Icc.mpr hx,hf⟩ continuous_id.continuousOn
  have hh : f b ≤ f x := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b x) cf.continuousOn df.differentiableOn _
      (left_mem_Icc.mpr hb.2) (right_mem_Icc.mpr hb.2) hb.2
    rw [interior_Icc]
    intro t ht
    have ht' := show t ∈ Icc 0 x from ⟨hb.1.trans ht.1.le,ht.2.le⟩
    exact h t ht' (lt_of_not_ge fun ht0 => ht.1.not_ge (hm ⟨ht',ht0⟩))
  exact he.not_ge (hb'.trans hh)

structure Sol (a q : ℝ → ℝ) (e : ℝ) where
  y : ℝ → ℝ
  p : ℝ → ℝ
  dy : ∀ t, HasDerivAt y (a t * p t) t
  dp : ∀ t, HasDerivAt p (a t * (e - q t) * y t) t

namespace Sol
variable {a q : ℝ → ℝ} {e : ℝ} (Y Z : Sol a q e)
lemma cy : Continuous Y.y := cont Y.dy
lemma cp : Continuous Y.p := cont Y.dp

lemma wr (t : ℝ) :
    Y.y t * Z.p t - Y.p t * Z.y t = Y.y 0 * Z.p 0 - Y.p 0 * Z.y 0 := by
  apply cst (f := fun s => Y.y s * Z.p s - Y.p s * Z.y s) _ t 0
  intro s
  apply (((Y.dy s).fun_mul (Z.dp s)).sub ((Y.dp s).fun_mul (Z.dy s))).congr_deriv
  ring

lemma slope {x : ℝ} (hx : 0 ≤ x) (ca : Continuous a)
    (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 ≤ q t) (he : 0 ≤ e)
    (hy : ∀ t ∈ Icc 0 x, 0 ≤ Y.y t) (h0 : Y.p 0 ≤ √e * Y.y 0) :
    Y.p x ≤ √e * Y.y x := by
  apply sub_nonneg.mp
  apply barrier (f := fun t => √e * Y.y t - Y.p t) hx
    (show Continuous (fun t => -√e * a t) from continuous_const.mul ca) (sub_nonneg.mpr h0)
  intro t ht
  refine ⟨_, ((Y.dy t).const_mul _).sub (Y.dp t), ?_⟩
  linear_combination -(a t * Y.y t) * (sq_sqrt he) + mul_nonneg
    (mul_nonneg (ha t).le (hq t)) (hy t ht)

-- While Z is negative, the differences Z - Y' and Z' - E Y
-- form a cooperative system (primes in the rescaled time).
lemma compare {x : ℝ} (hx : 0 ≤ x) (ca : Continuous a)
    (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 ≤ q t) (he : 0 ≤ e)
    (hy : ∀ t ∈ Icc 0 x, 0 ≤ Y.y t) (hz : ∀ t ∈ Icc 0 x, Z.y t ≤ 0)
    (h0 : Z.y 0 = Y.p 0) (h1 : Z.p 0 = e * Y.y 0) : Y.p x ≤ Z.y x := by
  let f := fun t => Z.y t - Y.p t
  let g := fun t => Z.p t - e * Y.y t
  have h (s) (hs : s ∈ Icc 0 x) : 0 ≤ √e * f s + g s := by
    apply barrier (f := fun t => √e * f t + g t) hs.1
      (show Continuous (fun t => √e * a t) from continuous_const.mul ca)
    · simp [f,g,h0,h1]
    intro t ht
    have ht' : t ∈ Icc 0 x := ⟨ht.1,ht.2.trans hs.2⟩
    refine ⟨_, ((((Z.dy t).sub (Y.dp t)).const_mul (√e))).add
      ((Z.dp t).sub ((Y.dy t).const_mul e)), ?_⟩
    dsimp [f,g]
    have hu := mul_nonneg (mul_nonneg (ha t).le (hq t))
      (sub_nonneg.mpr ((hz t ht').trans (mul_nonneg (sqrt_nonneg e) (hy t ht'))))
    linear_combination (a t * (Z.y t - Y.p t)) * (sq_sqrt he) + hu
  apply sub_nonneg.mp
  apply barrier (f := f) hx (show Continuous (fun t => -√e * a t) from continuous_const.mul ca)
  · simp [f,h0]
  intro t ht
  refine ⟨_, (Z.dy t).sub (Y.dp t), ?_⟩
  have hu := mul_nonneg (ha t).le (add_nonneg (h t ht) (mul_nonneg (hq t) (hy t ht)))
  dsimp [f,g] at *
  linarith only [hu]

lemma ratio (b : ℝ) (h : 0 ≤ b * (Y.y 0 * Z.p 0 - Y.p 0 * Z.y 0)) (ha : ∀ t, 0 < a t)
    {x s : ℝ} (hs : s ≤ x) (hy : ∀ t ∈ Icc s x, 0 < Y.y t) :
    b * Z.y s / Y.y s ≤ b * Z.y x / Y.y x := by
  apply inc (f := fun t => b * Z.y t / Y.y t) hs
  intro t ht
  refine ⟨_, ((Z.dy t).const_mul b).fun_div (Y.dy t) (hy t ht).ne', div_nonneg ?_ (sq_nonneg _)⟩
  rw [← Y.wr Z t] at h
  linarith only [mul_nonneg (ha t).le h]

variable (V : Sol a q e)

lemma initial_negative {x : ℝ} (ha : ∀ t, 0 < a t) (he : 0 ≤ e)
    (y0 : 0 < Y.y 0) (z0 : Z.y 0 = Y.p 0) (zp : Z.p 0 = e * Y.y 0)
    (v0 : V.y 0 = 0) (vp : V.p 0 = 1) (bound : Y.p 0 ≤ √e * Y.y 0)
    (hx : 0 < x) (hv : ∀ t ∈ Ioc 0 x, 0 < V.y t) (yx : 0 < Y.y x) (zx : Z.y x < 0) :
    (∀ t ∈ Icc 0 x, 0 ≤ Y.y t) ∧ (∀ t ∈ Icc 0 x, Z.y t ≤ 0) := by
  have hy (s) (hs : s ∈ Icc 0 x) : 0 < Y.y s := by
    rcases hs.1.eq_or_lt with h|h
    · rw [← h]; exact y0
    by_contra! hbad
    have hh := V.ratio Y (-1) (by rw [v0,vp]; linarith) ha hs.2
      (fun t ht => hv t ⟨h.trans_le ht.1,ht.2⟩)
    simp only [neg_one_mul, neg_div, neg_le_neg_iff] at hh
    exact (div_pos yx (hv _ ⟨hx,le_rfl⟩)).not_ge
      (hh.trans (div_nonpos_of_nonpos_of_nonneg hbad (hv _ ⟨h,hs.2⟩).le))
  refine ⟨fun s hs => (hy s hs).le, ?_⟩
  intro s hs
  by_cases hd : 0 ≤ Y.y 0 * Z.p 0 - Y.p 0 * Z.y 0
  · have hh := Y.ratio Z 1 (by rwa [one_mul]) ha hs.2 (fun t ht => hy t ⟨hs.1.trans ht.1,ht.2⟩)
    simp only [one_mul] at hh
    exact (show ∀ z : ℝ, z / Y.y s ≤ 0 → z ≤ 0 from fun z hz => by
      simpa using (div_le_iff₀ (hy s hs)).mp hz) _
      (hh.trans (div_nonpos_of_nonpos_of_nonneg zx.le yx.le))
  have hp : Y.p 0 ≤ 0 := by
    by_contra! H
    have H' := pow_le_pow_left₀ H.le bound 2
    rw [mul_pow,sq_sqrt he] at H'
    rw [zp,z0] at hd
    nlinarith
  have hr : Z.y s / Y.y s ≤ Z.y 0 / Y.y 0 := by
    have H := Y.ratio Z (-1) (by linarith) ha hs.1
      (fun t ht => hy t ⟨ht.1,ht.2.trans hs.2⟩)
    simpa only [neg_one_mul, neg_div, neg_le_neg_iff] using H
  rw [z0] at hr
  exact (show ∀ z : ℝ, z / Y.y s ≤ 0 → z ≤ 0 from fun z hz => by
      simpa using (div_le_iff₀ (hy s hs)).mp hz) _
    (hr.trans (div_nonpos_of_nonpos_of_nonneg hp y0.le))

lemma kernel {d : ℝ} (hd : 0 < d) (ca : Continuous a) (ha : ∀ t, 0 < a t)
    (hq : ∀ t, 0 ≤ q t) (he : 0 ≤ e)
    (y0 : 0 < Y.y 0) (z0 : Z.y 0 = Y.p 0) (zp : Z.p 0 = e * Y.y 0)
    (v0 : V.y 0 = 0) (vp : V.p 0 = 1) (bound : Y.p 0 ≤ √e * Y.y 0)
    (hv : ∀ t ∈ Ioo 0 d, 0 < V.y t) (ye : Y.y d ≤ 0) :
    0 ≤ Y.y 0 ^ 2 + ∫ t in (0:ℝ)..d, 2 * a t * max (Y.y t) 0 * Z.y t := by
  let f := fun t => 2 * a t * max (Y.y t) 0 * Z.y t
  have cf : Continuous f := ((continuous_const.mul ca).mul (Y.cy.max continuous_const)).mul Z.cy
  let g := fun x => Y.y 0 ^ 2 + ∫ t in (0:ℝ)..x, f t
  have dg (x) : HasDerivAt g (f x) x := (prim cf 0 x).const_add _
  have g0 : g 0 = Y.y 0 ^ 2 := by simp [g]
  apply safe (f := g) hd.le (cont dg) (by rw [g0]; positivity) _ (fun t => (dg t).differentiableAt)
  intro x hx hn
  rw [(dg x).deriv]
  by_contra! hbad
  have hy : 0 < Y.y x := by
    by_contra! h
    simp [f,max_eq_right h] at hbad
  have hz : Z.y x < 0 := by
    by_contra! h
    exact hbad.not_ge (mul_nonneg (mul_nonneg (by have := ha x; positivity)
      (le_max_right _ _)) h)
  have h₀ : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; rw [g0] at hn; exact hn.not_ge (sq_nonneg _))
  have h₁ : x < d := lt_of_le_of_ne hx.2 (by rintro rfl; exact hy.not_ge ye)
  obtain ⟨hy',hz'⟩ := Y.initial_negative Z V ha he y0 z0 zp v0 vp bound h₀
    (fun t ht => hv t ⟨ht.1,ht.2.trans_lt h₁⟩) hy hz
  have H := inc (f := fun s => g s - Y.y s ^ 2) hx.1 (by
    intro t ht
    refine ⟨_, (dg t).sub ((Y.dy t).fun_pow 2), ?_⟩
    have h := Y.compare Z ht.1 ca ha hq he
      (fun u hu => hy' u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => hz' u ⟨hu.1,hu.2.trans ht.2⟩) z0 zp
    simp only [f,max_eq_left (hy' t ht), Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith only [mul_nonneg (mul_nonneg (ha t).le (hy' t ht)) (sub_nonneg.mpr h)])
  rw [g0] at H
  nlinarith only [H, hn, sq_nonneg (Y.y x)]
end Sol

structure Ref extends Path 0 where
  turn : ∀ t, w (t + π) = w t + π

namespace Ref
variable (B : Ref)
def k := B.r 0 * B.z 0
lemma pk : 0 < B.k := mul_pos (B.pos _) (B.spin _)
def V (t : ℝ) := √(B.r t) * sin (B.w t / 2)
def Q (t : ℝ) := √(B.r t) * (B.v t * sin (B.w t / 2) + B.z t * cos (B.w t / 2))
lemma dV (t : ℝ) : HasDerivAt B.V (B.a t * B.Q t) t := by
  have hr := B.pos t
  have hs := sqrt_pos.mpr hr
  apply (((B.dr t).sqrt hr.ne').fun_mul ((B.dw t).div_const 2).sin).congr_deriv
  unfold Path.a Q
  field_simp
  rw [sq_sqrt hr.le]
  ring
lemma dQ (t : ℝ) : HasDerivAt B.Q (B.a t * (B.E - 3*B.r t^2) * B.V t) t := by
  have hr := B.pos t
  have hs := sqrt_pos.mpr hr
  have hd := (B.dw t).div_const 2
  apply (((B.dr t).sqrt hr.ne').fun_mul (((B.dv t).fun_mul hd.sin).fun_add
    ((B.dz t).fun_mul hd.cos))).congr_deriv
  have he := B.energy t
  rw [← he]
  unfold Path.a V
  simp only [mul_zero,zero_mul,neg_zero,zero_sub,add_zero]
  field_simp
  rw [sq_sqrt hr.le]
  ring
lemma cV : Continuous B.V := cont B.dV
lemma cQ : Continuous B.Q := cont B.dQ
lemma det (t : ℝ) : B.u t * B.Q t - B.p t * B.V t = B.k := by
  let U : Sol B.a (fun s => 3*B.r s^2) B.E := ⟨B.u,B.p,B.du,B.dp⟩
  let W : Sol B.a (fun s => 3*B.r s^2) B.E := ⟨B.V,B.Q,B.dV,B.dQ⟩
  have h := U.wr W t
  change B.u t * B.Q t - B.p t * B.V t = B.u 0 * B.Q 0 - B.p 0 * B.V 0 at h
  rw [h,B.u0]
  simp [Q,V,B.start,k,← mul_assoc,← sq,sq_sqrt (B.pos 0).le]

def F (t u p : ℝ) := (u * B.Q t - p * B.V t) / B.k
def G (t u p : ℝ) := (p * B.u t - u * B.p t) / B.k
def go (t u p : ℝ) : Sol (fun s => B.a (t+s)) (fun s => 3*B.r (t+s)^2) B.E where
  y s := B.F t u p * B.u (t+s) + B.G t u p * B.V (t+s)
  p s := B.F t u p * B.p (t+s) + B.G t u p * B.Q (t+s)
  dy s := by
    have d := (hasDerivAt_id' s).const_add t
    apply ((((B.du _).comp s d).const_mul (B.F t u p)).fun_add
      (((B.dV _).comp s d).const_mul (B.G t u p))).congr_deriv
    ring
  dp s := by
    have d := (hasDerivAt_id' s).const_add t
    apply ((((B.dp _).comp s d).const_mul (B.F t u p)).fun_add
      (((B.dQ _).comp s d).const_mul (B.G t u p))).congr_deriv
    ring

lemma gy (t u p : ℝ) : (B.go t u p).y 0 = u := by
  simp only [go,F,G,add_zero]
  have := B.pk
  field_simp
  linear_combination u * B.det t
lemma gp (t u p : ℝ) : (B.go t u p).p 0 = p := by
  simp only [go,F,G,add_zero]
  have := B.pk
  field_simp
  linear_combination p * B.det t

lemma full (t : ℝ) : B.w (t+2*π) = B.w t + 2*π := by
  rw [two_mul,← add_assoc,B.turn,B.turn,add_assoc]

lemma last (t u p : ℝ) (hu : 0 ≤ u) : (B.go t u p).y (2*π) ≤ 0 := by
  have hh := B.gy t u p
  simp only [go,add_zero,Path.u,V] at hh ⊢
  rw [B.full,show (B.w t + 2*π)/2 = B.w t/2 + π by ring,cos_add_pi,sin_add_pi]
  have h : 0 ≤ B.F t u p * cos (B.w t/2) + B.G t u p * sin (B.w t/2) := by
    apply nonneg_of_mul_nonneg_right _ (sqrt_pos.mpr (B.pos t))
    linarith only [hh,hu]
  linarith only [mul_nonneg (sqrt_nonneg (B.r (t+2*π))) h]

lemma green (t s : ℝ) (hs : s ∈ Ioo 0 (2*π)) : 0 < (B.go t 0 1).y s := by
  have h : 0 < sin (B.w (t+s)/2 - B.w t/2) := by
    apply sin_pos_of_pos_of_lt_pi
    · linarith [B.mono (show t < t+s from lt_add_of_pos_right _ hs.1)]
    · have h := B.mono (add_lt_add_right hs.2 t)
      rw [B.full] at h
      linarith
  rw [sin_sub] at h
  have := B.pk
  simp only [go,F,G,zero_mul,one_mul,zero_sub,sub_zero,Path.u,V]
  field_simp
  nlinarith only [mul_pos (mul_pos (sqrt_pos.mpr (B.pos t))
    (sqrt_pos.mpr (B.pos (t+s)))) h,h]

end Ref

private lemma posSq (x : ℝ) : HasDerivAt (fun z : ℝ => max z 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const x ((0:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    exact congrArg (fun a : ℝ => a^2) (max_eq_right (le_of_lt hz))
  · subst x
    simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => max t 0) from continuous_id.max continuous_const).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [zero_add,max_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sub_zero,smul_eq_mul]
    rcases le_total t 0 with h|h
    · simp [max_eq_right h]
    · rw [max_eq_left h]; field_simp
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    exact congrArg (fun a : ℝ => a^2) (max_eq_left (le_of_lt hz))

private lemma under {f g : ℝ → ℝ → ℝ} (a b x : ℝ)
    (cf : ∀ t, Continuous (f t)) (cg : Continuous (fun y : ℝ × ℝ => g y.1 y.2))
    (hd : ∀ t s, HasDerivAt (fun u => f u s) (g t s) t) :
    HasDerivAt (fun t => ∫ s in a..b, f t s) (∫ s in a..b, g x s) x := by
  let D := Icc (x-1) (x+1)
  have hm : D ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (show IsCompact (D ×ˢ uIcc a b) from isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn cg.continuousOn
  have cx : Continuous (g x) := cg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) (bound := fun _ => C)
    hm (Eventually.of_forall fun u => (cf u).aestronglyMeasurable)
    ((cf x).intervalIntegrable _ _) cx.aestronglyMeasurable
    (Eventually.of_forall fun t ht u hu => hC (u,t) ⟨hu,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun s _ t _ => hd t s)).2

namespace Path
variable {c : ℝ} (A : Path c) (B : Ref)
def Y (t : ℝ) := B.go t (A.u t) (A.p t)
def Z (t : ℝ) := B.go t (A.p t) (B.E * A.u t)
def W (t : ℝ) := B.go t 0 1
def gap (t : ℝ) := A.a t - B.a t
def kick (t : ℝ) := 3*A.r t*B.r t*A.u t
def m (t s : ℝ) := B.a (t+s) * (max ((A.Y B t).y s) 0)^2
def j (t s : ℝ) := 2 * B.a (t+s) * max ((A.Y B t).y s) 0
def da (t : ℝ) := - (2*A.v t) / (2*A.r t)^2
lemma d_a (t : ℝ) : HasDerivAt A.a (A.da t) t := by
  have h := A.pos t
  apply ((hasDerivAt_const t (1:ℝ)).fun_div ((A.dr t).const_mul 2)
    (show 2*A.r t ≠ 0 by positivity)).congr_deriv
  simp only [da,zero_mul,one_mul,zero_sub]
lemma cda : Continuous A.da := by
  have hv := cont A.dv
  have hr := cont A.dr
  unfold da
  exact (continuous_const.mul hv).neg.div ((continuous_const.mul hr).pow _)
    (fun t => by have := A.pos t; positivity)

private lemma force (t : ℝ) (he : A.E = B.E) :
    A.a t * (A.E - 3*A.r t^2) * A.u t - B.a t * (B.E - 3*B.r t^2) * A.u t =
    A.gap B t * (B.E * A.u t + A.kick B t) := by
  have := A.pos t
  have := B.pos t
  unfold gap kick a
  rw [he]
  field_simp
  ring

lemma dF (he : A.E = B.E) (t : ℝ) :
    HasDerivAt (fun x => B.F x (A.u x) (A.p x))
      (A.gap B t * (B.F t (A.p t) (B.E * A.u t) + A.kick B t * B.F t 0 1)) t := by
  apply ((((A.du t).fun_mul (B.dQ t)).fun_sub ((A.dp t).fun_mul (B.dV t))).div_const B.k).congr_deriv
  unfold Ref.F
  have h := A.force B t he
  unfold gap at *
  linear_combination -(B.V t / B.k) * h

lemma dG (he : A.E = B.E) (t : ℝ) :
    HasDerivAt (fun x => B.G x (A.u x) (A.p x))
      (A.gap B t * (B.G t (A.p t) (B.E * A.u t) + A.kick B t * B.G t 0 1)) t := by
  apply ((((A.dp t).fun_mul (B.du t)).fun_sub ((A.du t).fun_mul (B.dp t))).div_const B.k).congr_deriv
  unfold Ref.G
  have h := A.force B t he
  unfold gap at *
  linear_combination (B.u t / B.k) * h

lemma dY (he : A.E = B.E) (t s : ℝ) :
    HasDerivAt (fun x => (A.Y B x).y s)
      (B.a (t+s) * (A.Y B t).p s +
        A.gap B t * ((A.Z B t).y s + A.kick B t * (W B t).y s)) t := by
  have d := (hasDerivAt_id' t).add_const s
  apply (((A.dF B he t).fun_mul ((B.du _).comp t d)).fun_add
    ((A.dG B he t).fun_mul ((B.dV _).comp t d))).congr_deriv
  simp only [Y,Z,W,Ref.go,comp_apply]
  ring

def ms (t s : ℝ) := B.da (t+s) * (max ((A.Y B t).y s) 0)^2 +
    A.j B t s * (B.a (t+s) * (A.Y B t).p s)
def mt (t s : ℝ) := A.ms B t s + A.gap B t * (A.j B t s * (A.Z B t).y s +
    A.kick B t * (A.j B t s * (W B t).y s))

lemma dms (t s : ℝ) : HasDerivAt (A.m B t) (A.ms B t s) s := by
  have d := (hasDerivAt_id' s).const_add t
  apply (((B.d_a _).comp s d).fun_mul ((posSq _).comp s ((A.Y B t).dy s))).congr_deriv
  simp only [ms,j,comp_apply]
  ring

lemma dmt (he : A.E = B.E) (t s : ℝ) :
    HasDerivAt (fun x => A.m B x s) (A.mt B t s) t := by
  have d := (hasDerivAt_id' t).add_const s
  apply (((B.d_a _).comp t d).fun_mul ((posSq _).comp t (A.dY B he t s))).congr_deriv
  simp only [mt,ms,j,comp_apply]
  ring

lemma cmt : Continuous (fun y : ℝ × ℝ => A.mt B y.1 y.2) := by
  have hu := A.cu
  have hp := A.cp
  have hr := cont A.dr
  have hr' := cont B.dr
  have ha := A.ca
  have ha' := B.ca
  have hd := B.cda
  have hu' := B.cu
  have hp' := B.cp
  have hv := B.cV
  have hq := B.cQ
  unfold mt ms j Y Z W gap kick
  simp only [Ref.go, Ref.F, Ref.G]
  fun_prop

def total (t : ℝ) := (∫ s in (0:ℝ)..t, A.a s * A.u s^2) + ∫ s in (0:ℝ)..2*π, A.m B t s
lemma dtot (he : A.E = B.E) (t : ℝ) : HasDerivAt (A.total B)
    (A.a t * A.u t^2 + ∫ s in (0:ℝ)..2*π, A.mt B t s) t :=
  (prim (A.ca.mul (A.cu.pow 2)) 0 t).fun_add
    (under _ _ _ (fun x => cont (A.dms B x)) (A.cmt B) (A.dmt B he))

lemma cj (t : ℝ) : Continuous (A.j B t) :=
  (continuous_const.mul (B.ca.comp (continuous_const.add continuous_id))).mul
    ((A.Y B t).cy.max continuous_const)

lemma cdms (t : ℝ) : Continuous (A.ms B t) :=
  ((B.cda.comp (continuous_const.add continuous_id)).mul
    (((A.Y B t).cy.max continuous_const).pow 2)).add
    ((A.cj B t).mul ((B.ca.comp (continuous_const.add continuous_id)).mul (A.Y B t).cp))

lemma dt (he : A.E = B.E) (t : ℝ) (hu : 0 < A.u t) :
    HasDerivAt (A.total B) (A.gap B t * ((A.u t ^ 2 +
      ∫ s in (0:ℝ)..2*π, A.j B t s * (A.Z B t).y s) +
      A.kick B t * ∫ s in (0:ℝ)..2*π, A.j B t s * (W B t).y s)) t := by
  apply (A.dtot B he t).congr_deriv
  have h₁ : Continuous (fun s => A.j B t s * (A.Z B t).y s) := (A.cj B t).mul (A.Z B t).cy
  have h₂ : Continuous (fun s => A.kick B t * (A.j B t s * (W B t).y s)) := continuous_const (y := A.kick B t) |>.mul ((A.cj B t).mul (W B t).cy)
  have h₃ : Continuous (fun s => A.gap B t * (A.j B t s * (A.Z B t).y s +
      A.kick B t * (A.j B t s * (W B t).y s))) := continuous_const.mul (h₁.add h₂)
  unfold mt
  rw [integral_add ((A.cdms B t).intervalIntegrable _ _)
    (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_eq_sub_of_hasDerivAt (fun s _ => A.dms B t s)
      ((A.cdms B t).intervalIntegrable _ _)]
  simp only [m, Y, max_eq_right (B.last t _ (A.p t) hu.le),B.gy,max_eq_left hu.le, add_zero,gap]
  ring

lemma up {t : ℝ} (h : 0 ≤ t) (hw : A.w t < π) : 0 < A.u t := by
  have h' := A.mono.monotone h
  rw [A.start] at h'
  exact mul_pos (sqrt_pos.mpr (A.pos _)) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩)

lemma ene : 0 ≤ A.E := by unfold E; positivity

lemma positive (he : A.E = B.E) {t : ℝ} (ht : 0 < t) (hw : A.w t < π) :
    ∃ d, HasDerivAt (A.total B) (A.gap B t * d) t ∧ 0 < d := by
  have hu := A.up ht.le hw
  refine ⟨_, A.dt B he t hu, ?_⟩
  have hb : A.p t ≤ √B.E * A.u t := by
    let S : Sol A.a (fun x => 3*A.r x^2) A.E := ⟨A.u,A.p,A.du,A.dp⟩
    rw [← he]
    apply S.slope ht.le A.ca A.pa (fun _ => by positivity) A.ene
    · exact fun s hs => (A.up hs.1 ((A.mono.monotone hs.2).trans_lt hw)).le
    change A.p 0 ≤ √A.E * A.u 0
    rw [A.p0,A.u0,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    exact le_sqrt_of_sq_le (by unfold E; nlinarith [sq_nonneg (A.r 0),sq_nonneg (A.z 0)])
  have hk := (A.Y B t).kernel (A.Z B t) (W B t) (two_pi_pos)
    (B.ca.comp (continuous_const.add continuous_id)) (fun s => B.pa _)
    (fun _ => by positivity) B.ene
    (by rw [Y,B.gy]; exact hu) (by rw [Z,Y,B.gy,B.gp]) (by rw [Z,Y,B.gp,B.gy])
    (B.gy _ _ _) (B.gp _ _ _) (by rw [Y,B.gy,B.gp]; exact hb)
    (B.green t) (B.last _ _ _ hu.le)
  rw [show (A.Y B t).y 0 = A.u t from B.gy _ _ _] at hk
  refine add_pos_of_nonneg_of_pos hk (mul_pos ?_ ?_)
  · unfold kick
    exact mul_pos (mul_pos (mul_pos (by norm_num) (A.pos _)) (B.pos _)) hu
  apply integral_pos two_pi_pos ((A.cj B t).mul (W B t).cy).continuousOn
  · intro s hs
    have hv : 0 ≤ (W B t).y s := by
      rcases hs.2.eq_or_lt with h|h
      · subst s
        apply ge_of_tendsto ((W B t).cy.continuousWithinAt
          (x := 2*π) (s := Iio (2*π)))
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds two_pi_pos)] with x hx hx'
        exact (B.green t x ⟨hx',hx⟩).le
      exact (B.green t s ⟨hs.1,h⟩).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (B.pa _).le) (le_max_right _ _)) hv
  have h0 : 0 < (A.Y B t).y 0 := by rw [Y,B.gy]; exact hu
  have hN := ((A.Y B t).cy.continuousAt.eventually (lt_mem_nhds h0)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hI : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < 2*π := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds two_pi_pos)]
      with s h1 h2 using ⟨h1,h2⟩
  obtain ⟨s,hs,hs',hs''⟩ := (hN.and hI).exists
  exact ⟨s,⟨le_of_lt hs',le_of_lt hs''⟩,mul_pos
    (mul_pos (mul_pos (by norm_num) (B.pa _)) (lt_max_of_lt_left hs)) (B.green t s ⟨hs',hs''⟩)⟩
end Path

namespace Path
variable {c : ℝ} (A : Path c)
def proj (t s : ℝ) := (A.r s * cos (t-s) + A.v s * sin (t-s))^2 +
    (A.z s * sin (t-s))^2

lemma projD (t s : ℝ) : HasDerivAt (A.proj t)
    (-2*c * sin (A.w s) * A.z s / A.r s * sin (t-s)^2) s := by
  have d := (hasDerivAt_id' s).const_sub t
  apply (((((A.dr s).fun_mul d.cos).fun_add ((A.dv s).fun_mul d.sin)).fun_pow 2).fun_add
    (((A.dz s).fun_mul d.sin).fun_pow 2)).congr_deriv
  have := A.pos s
  norm_num
  field_simp
  ring

def rad (r v z t : ℝ) := (r*cos t + v*sin t)^2 + (z*sin t)^2

lemma radial (hc : c ≠ 0) {t : ℝ} (ht : 0 < t) (hw : A.w t < π) :
    0 < c * (rad (A.r 0) (A.v 0) (A.z 0) t - A.r t ^ 2) := by
  let f := fun s => -c * A.proj t s
  let d := fun s => 2*c^2 * sin (A.w s) * A.z s / A.r s * sin (t-s)^2
  have hd (s) : HasDerivAt f (d s) s := by
    apply ((A.projD t s).const_mul (-c)).congr_deriv
    unfold d
    ring
  let b := max 0 (t-π/2)
  have hb : b < t := max_lt ht (by linarith [pi_pos])
  have hb' : 0 ≤ b := le_max_left _ _
  have hi : f 0 ≤ f b := by
    apply inc hb'
    intro s hs
    have h : A.w s ∈ Icc 0 π :=
      ⟨A.start ▸ A.mono.monotone hs.1,(A.mono (hs.2.trans_lt hb)).le.trans hw.le⟩
    exact ⟨_,hd s,mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (sin_nonneg_of_mem_Icc h)) (A.spin s).le) (A.pos s).le) (sq_nonneg _)⟩
  have hj : f b < f t := by
    apply rise hb (cont hd)
    intro s hs
    have h := A.mono (hb'.trans_lt hs.1)
    rw [A.start] at h
    have h' := sin_pos_of_pos_of_lt_pi h ((A.mono hs.2).trans hw)
    have h'' := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2)
      (by linarith [lt_of_le_of_lt (le_max_right 0 (t-π/2)) hs.1,pi_pos])
    refine ⟨_,hd s,?_⟩
    unfold d
    have := A.spin s
    have := A.pos s
    positivity
  have h := hi.trans_lt hj
  simp [f,proj] at h
  unfold rad
  linarith only [h]

structure Match (B : Ref) : Prop where
  r : B.r 0 = A.r 0
  v : B.v 0 = A.v 0
  z : B.z 0 = A.z 0
  sq : ∀ t, B.r t ^ 2 = rad (A.r 0) (A.v 0) (A.z 0) t

variable {A} {B : Ref}
lemma Match.eqE (h : A.Match B) : A.E = B.E := by simp [E,h.r,h.v,h.z]
lemma Match.gpos (h : A.Match B) (hc : c ≠ 0) {t : ℝ} (ht : 0 < t) (hw : A.w t < π) :
    0 < c * A.gap B t := by
  have H := A.radial hc ht hw
  rw [← h.sq] at H
  have hp := A.pos t
  have hq := B.pos t
  have he : c * A.gap B t = c * (B.r t ^ 2 - A.r t ^ 2) /
      (2*A.r t*B.r t*(B.r t+A.r t)) := by
    unfold gap a
    field_simp
    ring
  rw [he]
  exact div_pos H (by positivity)

lemma Match.initial (h : A.Match B) :
    A.total B 0 = ∫ s in (0:ℝ)..π, (1 + cos (B.w s)) / 4 := by
  have hu : A.u 0 = B.u 0 := by rw [A.u0,B.u0,h.r]
  have hp : A.p 0 = B.p 0 := by rw [A.p0,B.p0,h.r,h.v]
  have hf : B.F 0 (A.u 0) (A.p 0) = 1 := by
    rw [Ref.F,hu,hp,B.det,div_self B.pk.ne']
  have hg : B.G 0 (A.u 0) (A.p 0) = 0 := by
    rw [Ref.G,hu,hp,mul_comm,sub_self,zero_div]
  have hm (s) : A.m B 0 s = B.a s * max (B.u s) 0 ^ 2 := by
    simp [m,Y,Ref.go,hf,hg]
  have hw : B.w π = π := by simpa [B.start] using B.turn 0
  have cf := cont (A.dms B 0)
  unfold total
  rw [integral_same,zero_add,← integral_add_adjacent_intervals
    (cf.intervalIntegrable 0 π) (cf.intervalIntegrable π (2*π))]
  have hz : (∫ s in π..2*π, A.m B 0 s) = 0 := by
    rw [← integral_zero (a := π) (b := 2*π)]
    apply integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : π ≤ 2*π)]
    intro s hs
    have hl := B.mono.monotone hs.1
    have hr := B.mono.monotone hs.2
    rw [hw] at hl
    have hh : B.w (2*π) = 2*π := by simpa [B.start] using B.full 0
    rw [hh] at hr
    have hn : B.u s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
      (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
    simp [hm,max_eq_right hn]
  rw [hz,add_zero]
  apply integral_congr
  rw [uIcc_of_le pi_pos.le]
  intro s hs
  have hu' : 0 ≤ B.u s := by
    rcases hs.2.eq_or_lt with hh|hh
    · subst s; simp [u,hw]
    exact (B.up hs.1 ((B.mono hh).trans_eq hw)).le
  rw [hm,max_eq_left hu',B.mass]

lemma finish (A : Path c) (B : Ref) (t : ℝ) (ht : A.w t = π) :
    A.total B t = ∫ s in (0:ℝ)..t, (1 + cos (A.w s)) / 4 := by
  have hu : A.u t = 0 := by simp [u,ht]
  have hp : A.p t ≤ 0 := by
    simp only [p,ht,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (neg_nonpos.mpr (A.spin _).le)
  have hz : (∫ s in (0:ℝ)..2*π, A.m B t s) = 0 := by
    trans ∫ _s in (0:ℝ)..2*π, (0:ℝ)
    swap
    · exact integral_zero
    apply integral_congr
    rw [uIcc_of_le two_pi_pos.le]
    intro s hs
    have hn : (A.Y B t).y s ≤ 0 := by
      rcases hs.1.eq_or_lt with h|h
      · subst s; rw [Y,B.gy,hu]
      rcases hs.2.eq_or_lt with h'|h'
      · subst s; exact B.last _ _ _ hu.ge
      have he : (A.Y B t).y s = A.p t * (B.go t 0 1).y s := by
        simp only [Y,Ref.go,Ref.F,Ref.G,hu]
        ring
      rw [he]
      exact mul_nonpos_of_nonpos_of_nonneg hp (B.green t s ⟨h,h'⟩).le
    simp [m,max_eq_right hn]
  unfold total
  rw [hz,add_zero]
  exact integral_congr fun s _ => A.mass s

lemma Match.half (h : A.Match B) (hc : c ≠ 0) {t : ℝ} (ht : A.w t = π) :
    c * (∫ s in (0:ℝ)..π, (1 + cos (B.w s)) / 4) <
    c * (∫ s in (0:ℝ)..t, (1 + cos (A.w s)) / 4) := by
  rw [← h.initial,← A.finish B t ht]
  have hp : 0 < t := A.mono.lt_iff_lt.mp (by rw [A.start,ht]; exact pi_pos)
  apply rise hp (continuous_const.mul (cont (A.dtot B h.eqE)))
  intro s hs
  have hw := (A.mono hs.2).trans_eq ht
  obtain ⟨d,hd,hd'⟩ := A.positive B h.eqE hs.1 hw
  exact ⟨_,hd.const_mul c,by rw [← mul_assoc]; exact mul_pos (h.gpos hc hs.1 hw) hd'⟩
end Path

structure Cart (c : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  i : ℝ → ℝ
  j : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (i t) t
  dy : ∀ t, HasDerivAt y (j t) t
  di : ∀ t, HasDerivAt i (-x t + c*y t^2 / √(x t^2+y t^2)^3) t
  dj : ∀ t, HasDerivAt j (-y t - c*(x t*y t) / √(x t^2+y t^2)^3) t
  init : 0 < x 0
  init' : y 0 = 0
  det : ∀ t, 0 < x t * j t - y t * i t

namespace Cart
variable {c : ℝ} (D : Cart c)
def r (t : ℝ) := √(D.x t^2 + D.y t^2)
def v (t : ℝ) := (D.x t * D.i t + D.y t * D.j t) / D.r t
def z (t : ℝ) := (D.x t * D.j t - D.y t * D.i t) / D.r t
lemma sq (t : ℝ) : D.r t^2 = D.x t^2 + D.y t^2 := sq_sqrt (by positivity)
lemma pos (t : ℝ) : 0 < D.r t := by
  apply sqrt_pos.mpr
  by_contra! hn
  have hx : D.x t = 0 := by nlinarith [sq_nonneg (D.y t)]
  have hy : D.y t = 0 := by nlinarith [sq_nonneg (D.x t)]
  have h := D.det t
  simp [hx,hy] at h
lemma spin (t : ℝ) : 0 < D.z t := div_pos (D.det _) (D.pos _)
lemma dr (t : ℝ) : HasDerivAt D.r (D.v t) t := by
  have h := D.pos t
  have hh := D.sq t
  apply ((((D.dx t).fun_pow 2).fun_add ((D.dy t).fun_pow 2)).sqrt
    (by rw [← hh]; positivity)).congr_deriv
  norm_num [v,r]
  ring
lemma dv (t : ℝ) : HasDerivAt D.v ((D.z t ^ 2 - D.r t ^ 2) / D.r t) t := by
  have h := D.pos t
  apply ((((D.dx t).fun_mul (D.di t)).fun_add ((D.dy t).fun_mul (D.dj t))).fun_div
    (D.dr t) h.ne').congr_deriv
  change ((D.i t * D.i t + D.x t * (-D.x t + c*D.y t^2/D.r t^3) +
    (D.j t * D.j t + D.y t * (-D.y t - c*(D.x t*D.y t)/D.r t^3))) * D.r t -
    (D.x t*D.i t+D.y t*D.j t)*D.v t) / D.r t^2 = _
  have hv : D.i t^2 + D.j t^2 = D.v t^2 + D.z t^2 := by
    unfold v z
    field_simp
    linear_combination (D.i t^2 + D.j t^2) * D.sq t
  have hh : D.x t*D.i t+D.y t*D.j t = D.v t * D.r t :=
    (div_mul_cancel₀ _ h.ne').symm
  rw [hh]
  have ha : D.i t * D.i t + D.x t * (-D.x t + c*D.y t^2/D.r t^3) +
    (D.j t * D.j t + D.y t * (-D.y t - c*(D.x t*D.y t)/D.r t^3)) =
    D.v t^2 + D.z t^2 - D.r t^2 := by
    rw [← hv,D.sq]
    ring
  rw [ha]
  field_simp
  ring

lemma dz (t : ℝ) : HasDerivAt D.z ((-c * (D.y t / D.r t) - D.v t * D.z t) / D.r t) t := by
  have h := D.pos t
  apply ((((D.dx t).fun_mul (D.dj t)).fun_sub ((D.dy t).fun_mul (D.di t))).fun_div
    (D.dr t) h.ne').congr_deriv
  have ha : D.i t * D.j t + D.x t * (-D.y t - c*(D.x t*D.y t)/D.r t^3) -
    (D.j t * D.i t + D.y t * (-D.x t + c*D.y t^2/D.r t^3)) = -c * (D.y t/D.r t) := by
    field_simp
    linear_combination c * D.y t * D.sq t
  change (_ - _)/D.r t^2 = _
  erw [ha]
  unfold z
  field_simp

lemma r0 : D.r 0 = D.x 0 := by simp [r,D.init',sqrt_sq D.init.le]
lemma v0 : D.v 0 = D.i 0 := by
  simp [v,D.r0,D.init',D.init.ne']
lemma z0 : D.z 0 = D.j 0 := by
  simp [z,D.r0,D.init',D.init.ne']

def path (w : ℝ → ℝ) (h : w 0 = 0) (hw : ∀ t, HasDerivAt w (D.z t / D.r t) t)
    (hy : ∀ t, sin (w t) = D.y t / D.r t) : Path c where
  r := D.r
  v := D.v
  z := D.z
  w := w
  pos := D.pos
  dr := D.dr
  dv := D.dv
  dz t := by rw [hy]; exact D.dz t
  dw := hw
  start := h
  spin := D.spin

lemma angle {w : ℝ → ℝ} (hd : ∀ t, HasDerivAt w (deriv w t) t)
    (hx : ∀ t, D.x t = D.r t * cos (w t)) (hy : ∀ t, D.y t = D.r t * sin (w t)) (t : ℝ) :
    HasDerivAt w (D.z t / D.r t) t := by
  have hi := (D.dr t).fun_mul (hd t).cos
  have hj := (D.dr t).fun_mul (hd t).sin
  rw [← funext hx] at hi
  rw [← funext hy] at hj
  apply (hd t).congr_deriv
  unfold z
  rw [(D.dx t).unique hi, (D.dy t).unique hj, hx,hy]
  have := D.pos t
  field_simp
  linear_combination -deriv w t * D.r t * sin_sq_add_cos_sq (w t)

def arg (t : ℝ) := ∫ s in (0:ℝ)..t, D.z s / D.r s
lemma arg0 : D.arg 0 = 0 := integral_same
lemma darg (t : ℝ) : HasDerivAt D.arg (D.z t / D.r t) t :=
  prim ((cont D.dz).div (cont D.dr) (fun s => (D.pos s).ne')) _ _

lemma rot (t : ℝ) : cos (D.arg t) = D.x t / D.r t ∧ sin (D.arg t) = D.y t / D.r t := by
  let f := fun s => D.x s / D.r s
  let g := fun s => D.y s / D.r s
  have df (s) : HasDerivAt f (-g s * (D.z s/D.r s)) s := by
    have h := D.pos s
    apply ((D.dx s).fun_div (D.dr s) h.ne').congr_deriv
    unfold g v z
    field_simp
    linear_combination D.i s * D.sq s
  have dg (s) : HasDerivAt g (f s * (D.z s/D.r s)) s := by
    have h := D.pos s
    apply ((D.dy s).fun_div (D.dr s) h.ne').congr_deriv
    unfold f v z
    field_simp
    linear_combination D.j s * D.sq s
  let b := fun s => (cos (D.arg s) - f s)^2 + (sin (D.arg s) - g s)^2
  have db (s) : HasDerivAt b 0 s := by
    apply (((((D.darg s).cos).fun_sub (df s)).fun_pow 2).fun_add
      ((((D.darg s).sin).fun_sub (dg s)).fun_pow 2)).congr_deriv
    norm_num
    ring
  have h := cst db t 0
  have h0 : b 0 = 0 := by simp [b,f,g,D.arg0,D.r0,D.init',D.init.ne']
  rw [h0] at h
  change (cos (D.arg t) - f t)^2 + (sin (D.arg t) - g t)^2 = 0 at h
  change cos (D.arg t) = f t ∧ sin (D.arg t) = g t
  constructor
  · nlinarith [sq_nonneg (sin (D.arg t) - g t)]
  · nlinarith [sq_nonneg (cos (D.arg t) - f t)]
end Cart

def X (r v t : ℝ) := r*cos t + v*sin t
def C (r v z t : ℝ) := X r v t / √(Path.rad r v z t)

private lemma makeRef {c : ℝ} (A : Path c) :
    ∃ B : Ref, A.Match B ∧ ∀ t, cos (B.w t) = C (A.r 0) (A.v 0) (A.z 0) t := by
  let r := A.r 0
  let v := A.v 0
  let z := A.z 0
  have hr : 0 < r := A.pos _
  have hz : 0 < z := A.spin _
  let D : Cart 0 := {
    x := X r v
    y := fun t => z*sin t
    i := fun t => r*(-sin t) + v*cos t
    j := fun t => z*cos t
    dx := fun t => ((hasDerivAt_cos t).const_mul r).fun_add ((hasDerivAt_sin t).const_mul v)
    dy := fun t => (hasDerivAt_sin t).const_mul z
    di := fun t => by
      apply ((((hasDerivAt_sin t).neg).const_mul r).fun_add
        ((hasDerivAt_cos t).const_mul v)).congr_deriv
      unfold X
      ring
    dj := fun t => by apply ((hasDerivAt_cos t).const_mul z).congr_deriv; ring
    init := by simpa [X] using hr
    init' := by simp
    det := fun t => by
      unfold X
      apply lt_of_lt_of_eq (mul_pos hr hz)
      symm
      linear_combination r*z * sin_sq_add_cos_sq t }
  let L := D.path D.arg D.arg0 D.darg (fun t => (D.rot t).2)
  have xr (t) : D.r t ^ 2 = Path.rad r v z t := D.sq t
  have pr (t) : D.r (t+π) = D.r t := by
    have h : D.r (t+π)^2 = D.r t^2 := by
      rw [xr,xr]
      simp [Path.rad,sin_add_pi,cos_add_pi]
      ring
    nlinarith [D.pos (t+π),D.pos t]
  have dz (t) : D.z t = r*z / D.r t := by
    unfold Cart.z
    congr 1
    change X r v t * (z*cos t) - z*sin t*(r*(-sin t) + v*cos t) = _
    unfold X
    linear_combination r*z * sin_sq_add_cos_sq t
  have mo : StrictMono D.arg := L.mono
  have hmid (t) (ht : t ∈ Ioo 0 π) : 0 < sin (D.arg t) := by
    rw [(D.rot t).2]
    exact div_pos (mul_pos hz (sin_pos_of_mem_Ioo ht)) (D.pos _)
  have hpi : D.arg π = π := by
    have p := mo pi_pos
    rw [D.arg0] at p
    have hs : sin (D.arg π) = 0 := by
      rw [(D.rot π).2]
      change z*sin π / _ = 0
      simp
    rcases lt_trichotomy (D.arg π) π with h|h|h
    · exact ((sin_pos_of_pos_of_lt_pi p h).ne hs.symm).elim
    · exact h
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc pi_pos.le (cont D.darg).continuousOn
      (show π ∈ Icc (D.arg 0) (D.arg π) by rw [D.arg0]; exact ⟨pi_pos.le,h.le⟩)
    have h' := hmid t ⟨mo.lt_iff_lt.mp (by rw [ht,D.arg0]; exact pi_pos),
      mo.lt_iff_lt.mp (by rw [ht]; exact h)⟩
    rw [ht,sin_pi] at h'
    exact (lt_irrefl _ h').elim
  have turn (t) : D.arg (t+π) = D.arg t + π := by
    have h (s) : HasDerivAt (fun u => D.arg (u+π) - D.arg u) 0 s := by
      apply (((D.darg _).comp s ((hasDerivAt_id' s).add_const π)).sub (D.darg s)).congr_deriv
      simp [dz,pr]
    have h' := cst h t 0
    rw [zero_add,hpi,D.arg0] at h'
    linarith
  refine ⟨⟨L,turn⟩,⟨?_,?_,?_,xr⟩,fun t => (D.rot t).1⟩
  · change D.r 0 = r
    rw [D.r0]
    change X r v 0 = r
    simp [X]
  · change D.v 0 = v
    rw [D.v0]
    change r * -sin 0 + v*cos 0 = v
    simp
  · change D.z 0 = z
    rw [D.z0]
    change z*cos 0 = z
    simp

structure Orbit (c P : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  i : ℝ → ℝ
  j : ℝ → ℝ
  w : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (i t) t
  dy : ∀ t, HasDerivAt y (j t) t
  di : ∀ t, HasDerivAt i (-x t + c*y t^2 / √(x t^2+y t^2)^3) t
  dj : ∀ t, HasDerivAt j (-y t - c*(x t*y t) / √(x t^2+y t^2)^3) t
  pos : ∀ t, 0 < x t^2+y t^2
  pol : ∀ t, x t = √(x t^2+y t^2)*cos (w t) ∧ y t = √(x t^2+y t^2)*sin (w t)
  dw : ∀ t, HasDerivAt w (deriv w t) t
  spin : ∀ t, 0 < deriv w t
  turn : ∀ t, w (t+P) = w t + 2*π

namespace Orbit
variable {c P : ℝ} (O : Orbit c P)
def r (t : ℝ) := √(O.x t^2 + O.y t^2)
lemma pr (t : ℝ) : 0 < O.r t := sqrt_pos.mpr (O.pos t)
lemma cr : Continuous O.r := ((cont O.dx |>.pow 2).add ((cont O.dy).pow 2)).sqrt
lemma mono : StrictMono O.w := strictMono_of_deriv_pos O.spin
lemma det (t : ℝ) : 0 < O.x t*O.j t - O.y t*O.i t := by
  have d : HasDerivAt O.r _ t :=
    (((O.dx t).fun_pow 2).fun_add ((O.dy t).fun_pow 2)).sqrt (O.pos t).ne'
  have d' := d.differentiableAt.hasDerivAt
  have di := d'.fun_mul (O.dw t).cos
  have dj := d'.fun_mul (O.dw t).sin
  have hx (s) : O.x s = O.r s*cos (O.w s) := (O.pol s).1
  have hy (s) : O.y s = O.r s*sin (O.w s) := (O.pol s).2
  rw [← funext hx] at di
  rw [← funext hy] at dj
  rw [(O.dx t).unique di,(O.dy t).unique dj,hx,hy]
  apply lt_of_lt_of_eq (mul_pos (sq_pos_of_pos (O.pr t)) (O.spin t))
  symm
  linear_combination O.r t ^ 2 * deriv O.w t * sin_sq_add_cos_sq (O.w t)

def flip : Orbit (-c) P where
  x t := -O.x t
  y t := -O.y t
  i t := -O.i t
  j t := -O.j t
  w t := O.w t + π
  dx t := (O.dx t).neg
  dy t := (O.dy t).neg
  di t := by
    apply (O.di t).neg.congr_deriv
    simp only [neg_sq]
    ring
  dj t := by
    apply (O.dj t).neg.congr_deriv
    simp only [neg_sq]
    ring
  pos t := by simpa only [neg_sq] using O.pos t
  pol t := by
    simp only [neg_sq,cos_add_pi,sin_add_pi,mul_neg,neg_inj]
    exact O.pol t
  dw t := ((O.dw t).add_const π).differentiableAt.hasDerivAt
  spin t := by rw [((O.dw t).add_const π).deriv]; exact O.spin t
  turn t := by rw [O.turn]; ring

def out (b σ : ℝ) (hs : σ = 1 ∨ σ = -1) (hb : cos (O.w b) = 1) (hb' : sin (O.w b) = 0) :
    Cart c where
  x t := O.x (b+σ*t)
  y t := σ*O.y (b+σ*t)
  i t := σ*O.i (b+σ*t)
  j t := O.j (b+σ*t)
  dx t := by
    apply ((O.dx _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).congr_deriv
    ring
  dy t := by
    apply (((O.dy _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).const_mul σ).congr_deriv
    rcases hs with rfl|rfl <;> ring
  di t := by
    apply (((O.di _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).const_mul σ).congr_deriv
    rcases hs with rfl|rfl <;> simp only [one_mul,neg_one_mul,neg_sq] <;> ring
  dj t := by
    apply ((O.dj _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).congr_deriv
    rcases hs with rfl|rfl <;> simp only [one_mul,neg_one_mul,neg_sq] <;> ring
  init := by simpa [hb] using (show 0 < O.x b from by rw [(O.pol b).1,hb,mul_one]; exact O.pr _)
  init' := by simp only [mul_zero,add_zero]; rw [(O.pol b).2,hb']; ring
  det t := by
    have h := O.det (b+σ*t)
    rcases hs with rfl|rfl <;> simpa using h

lemma half (hc : c ≠ 0) (b σ h : ℝ) (hs : σ = 1 ∨ σ = -1)
    (n : ℤ) (hb : O.w b = n*(2*π)) (hh : O.w (b+σ*h) = O.w b + σ*π) :
    c * (∫ s in (0:ℝ)..π, (1 + C (O.x b) (σ*O.i b) (O.j b) s) / 4) <
    c * (∫ s in (0:ℝ)..h, (1 + cos (O.w (b+σ*s))) / 4) := by
  have h₁ : cos (O.w b) = 1 := by
    rw [hb]
    simp
  have h₂ : sin (O.w b) = 0 := by
    rw [hb]
    simpa using sin_add_int_mul_two_pi 0 n
  let D := O.out b σ hs h₁ h₂
  let w := fun t => σ*(O.w (b+σ*t) - O.w b)
  have hw (t) : cos (w t) = cos (O.w (b+σ*t)) ∧
      sin (w t) = σ*sin (O.w (b+σ*t)) := by
    unfold w
    rw [hb]
    rcases hs with rfl|rfl <;> simp [sin_sub_int_mul_two_pi,cos_sub_int_mul_two_pi]
  have dr (t) : D.r t = O.r (b+σ*t) := by
    simp only [D,out,Cart.r,r]
    rcases hs with rfl|rfl <;> simp
  have hx (t) : D.x t = D.r t * cos (w t) := by
    rw [dr,(hw t).1]
    exact (O.pol _).1
  have hy (t) : D.y t = D.r t * sin (w t) := by
    rw [dr,(hw t).2]
    change σ * O.y _ = _
    rw [(O.pol _).2]
    unfold r
    ring
  have hd (t) : HasDerivAt w (deriv w t) t :=
    (((((O.dw _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).sub_const
      (O.w b)).const_mul σ).differentiableAt).hasDerivAt
  let A := D.path w (by simp [w]) (D.angle hd hx hy) (fun t => by
    rw [hy]; exact (mul_div_cancel_left₀ _ (D.pos t).ne').symm)
  have ht : A.w h = π := by
    change σ*(O.w (b+σ*h) - O.w b) = π
    rw [hh]
    rcases hs with rfl|rfl <;> ring
  obtain ⟨B,hm,hB⟩ := makeRef A
  have hr : A.r 0 = O.x b := by
    change D.r 0 = _
    rw [D.r0]
    simp [D,out]
  have hv : A.v 0 = σ*O.i b := by
    change D.v 0 = _
    rw [D.v0]
    simp [D,out]
  have hz : A.z 0 = O.j b := by
    change D.z 0 = _
    rw [D.z0]
    simp [D,out]
  have ha (t) : cos (A.w t) = cos (O.w (b+σ*t)) := (hw t).1
  simpa only [hB,hr,hv,hz,ha] using hm.half hc ht

lemma pair (hc : c ≠ 0) (b h : ℝ)
    (n : ℤ) (hb : O.w b = n*(2*π)) (hh : O.w (b+h) = O.w b + π) :
    c*(π/2) < c*(∫ s in (0:ℝ)..P, (1 + cos (O.w s))/4) := by
  have hp := O.half hc b 1 h (.inl rfl) n hb (by simpa using hh)
  have hm := O.half hc b (-1) (P-h) (.inr rfl) n hb (by
    have ht := O.turn (b + -1*(P-h))
    rw [show b + -1*(P-h) + P = b+h by ring,hh] at ht
    linarith)
  let f := fun s => (1 + cos (O.w s))/4
  have cf : Continuous f := (continuous_const.add (continuous_cos.comp (cont O.dw))).div_const _
  have fp : Periodic f P := fun t => by simp [f,O.turn,cos_add_two_pi]
  have hi : (∫ s in (0:ℝ)..h, (1 + cos (O.w (b+1*s)))/4) +
      (∫ s in (0:ℝ)..P-h, (1 + cos (O.w (b + -1*s)))/4) =
      ∫ s in (0:ℝ)..P, (1 + cos (O.w s))/4 := by
    simp only [one_mul,neg_one_mul,← sub_eq_add_neg]
    change (∫ s in (0:ℝ)..h, f (b+s)) + (∫ s in (0:ℝ)..P-h, f (b-s)) = ∫ s in (0:ℝ)..P, f s
    rw [integral_comp_add_left f,integral_comp_sub_left f,add_zero,sub_zero,add_comm,
      integral_add_adjacent_intervals (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)]
    simpa only [zero_add,show b-(P-h)+P = b+h by ring] using fp.intervalIntegral_add_eq (b-(P-h)) 0
  let g := fun v t => (1 + C (O.x b) v (O.j b) t)/4
  have hx : 0 < O.x b := by
    have hcos : cos (O.w b) = 1 := by rw [hb]; simp
    rw [(O.pol b).1,hcos,mul_one]
    exact O.pr _
  have hj : 0 < O.j b := by
    have hsin : sin (O.w b) = 0 := by rw [hb]; simpa using sin_add_int_mul_two_pi 0 n
    have hy : O.y b = 0 := by rw [(O.pol b).2,hsin,mul_zero]
    have d := O.det b
    rw [hy,zero_mul,sub_zero] at d
    exact pos_of_mul_pos_right d hx.le
  have cg (v : ℝ) : Continuous (g v) := by
    have hn (s) : √(Path.rad (O.x b) v (O.j b) s) ≠ 0 := by
      apply (sqrt_pos.mpr _).ne'
      unfold Path.rad
      by_cases h : sin s = 0
      · have hc' : cos s ≠ 0 := by
          have := sin_sq_add_cos_sq s
          rw [h] at this
          intro hz; rw [hz] at this; norm_num at this
        rw [h,mul_zero,add_zero]
        positivity
      positivity
    unfold g C
    apply Continuous.div_const
    apply continuous_const.add
    apply Continuous.div _ _ hn
    · unfold X; fun_prop
    · unfold Path.rad; fun_prop
  have hC (s) : g (-O.i b) (π-s) = 1/2 - g (O.i b) s := by
    have he : Path.rad (O.x b) (-O.i b) (O.j b) (π-s) =
        Path.rad (O.x b) (O.i b) (O.j b) s := by
      simp only [Path.rad,cos_pi_sub,sin_pi_sub]
      ring
    unfold g C
    rw [he]
    simp only [X,cos_pi_sub,sin_pi_sub]
    ring
  have eq := integral_comp_sub_left (a := (0:ℝ)) (b := π) (g (-O.i b)) π
  simp only [sub_self,sub_zero,hC] at eq
  rw [integral_sub intervalIntegrable_const ((cg _).intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at eq
  rw [one_mul] at hp
  rw [neg_one_mul] at hm
  rw [← hi]
  unfold g at eq
  linarith only [hp,hm,congrArg (fun x => c*x) eq]

lemma mean (hc : c ≠ 0) (hp : 0 < P) :
    c*(π/2) < c*((P + ∫ t in (0:ℝ)..P, cos (O.w t))/4) := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos (0:ℝ) (O.w 0)
  rw [zsmul_eq_mul,zero_sub,← neg_mul,← Int.cast_neg] at hm
  have cw := cont O.dw
  obtain ⟨b,_,hb⟩ := intermediate_value_Icc hp.le cw.continuousOn
    (show (↑(-m) : ℝ)*(2*π) ∈ Icc (O.w 0) (O.w P) by
      have h := O.turn 0
      rw [zero_add] at h
      rw [h]
      exact ⟨hm.1,hm.2.le⟩)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show b ≤ b+P by linarith) cw.continuousOn
    (show O.w b + π ∈ Icc (O.w b) (O.w (b+P)) by
      rw [O.turn]; constructor <;> linarith [pi_pos])
  have H := O.pair hc b (t-b) (-m) hb (by rwa [show b+(t-b) = t by ring])
  have ccos : Continuous (fun t => cos (O.w t)) := continuous_cos.comp cw
  rw [intervalIntegral.integral_div, integral_add (intervalIntegrable_const (c := (1:ℝ)))
    (ccos.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at H
  exact H

end Orbit
end OvalArc

theorem OMA.r383_H1 : OMA.R_aist_ovals_problem_benguria_loss_R2.H1 := by
  intro c P x y θ hc hP hd _ _ hp hw hs ht hxy hmean
  let O : OvalArc.Orbit (-c) P := {
    x := x
    y := y
    i := deriv x
    j := deriv y
    w := θ
    dx := fun t => (hd t).1
    dy := fun t => (hd t).2.1
    di := fun t => by apply (hd t).2.2.1.congr_deriv; ring
    dj := fun t => by apply (hd t).2.2.2.congr_deriv; ring
    pos := hp
    pol := hxy
    dw := hw
    spin := hs
    turn := ht }
  have hm : (∫ t in (0:ℝ)..P, cos (O.w t)) = 0 := by
    refine Eq.trans ?_ hmean
    apply integral_congr
    intro t _
    change cos (θ t) = x t / √(x t ^ 2 + y t ^ 2)
    exact (eq_div_iff (sqrt_pos.mpr (hp t)).ne').mpr
      (by rw [mul_comm]; exact (hxy t).1.symm)
  have h := O.mean (neg_ne_zero.mpr hc) hP
  have h' := O.flip.mean (neg_ne_zero.mpr (neg_ne_zero.mpr hc)) hP
  have hn : (∫ t in (0:ℝ)..P, cos (O.flip.w t)) = 0 := by
    simp only [OvalArc.Orbit.flip,cos_add_pi,intervalIntegral.integral_neg,hm,neg_zero]
  rw [hm] at h
  rw [hn] at h'
  linarith
end

end R383_H1

/- ===== verbatim: proofs/aist-ovals-problem-benguria-loss.R2.H2.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H2

-- Credit: @longvvy

noncomputable section

open Real Set Function MeasureTheory Filter Topology intervalIntegral

namespace OvalDirect

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev P := 2 * π
private abbrev μ := volume.restrict (Ioc (0 : ℝ) P)
private def ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
private def en (h : ℝ → V) := ∫ s in (0 : ℝ)..P, ‖h s‖ ^ 2
private def sg (v : V) := ‖v‖⁻¹ • v
private def loop (f : ℝ → V) :=
  ∃ u : ℝ → V, AEStronglyMeasurable u μ ∧ (∀ᵐ s ∂μ, ‖u s‖ ≤ 1) ∧
    (∀ᵐ s ∂μ, f s ≠ 0 → u s = sg (f s)) ∧ ∫ s in (0 : ℝ)..P, u s = 0
private def adm (q : V) (h : ℝ → V) :=
  Periodic h P ∧ MemLp h 2 μ ∧ ∫ t in (0 : ℝ)..P, h t = 0 ∧
  en (ev q h) = 1 ∧ loop (ev q h)

private lemma pp : 0 < P := by unfold P; positivity

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma en_eq (h : ℝ → V) : en h = ∫ s, ‖h s‖ ^ 2 ∂μ :=
  integral_of_le pp.le

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma en_nonneg (h : ℝ → V) : 0 ≤ en h := by
  rw [en_eq]
  exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _

omit [FiniteDimensional ℝ V] in
private lemma en_smul (h : ℝ → V) (c : ℝ) :
    en (fun s => c • h s) = c ^ 2 * en h := by
  simp only [en_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    MeasureTheory.integral_const_mul]

omit [FiniteDimensional ℝ V] in
private lemma sg_smul (v : V) {c : ℝ} (hc : 0 < c) : sg (c • v) = sg v := by
  rw [sg, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  rfl

omit [FiniteDimensional ℝ V] in
private lemma per_deriv {g : ℝ → V} (pg : Periodic g P) (dg : Differentiable ℝ g) :
    Periodic (deriv g) P := by
  intro t
  have h : HasDerivAt (fun x => g (x + P)) (deriv g (t + P)) t := by
    simpa [Function.comp_def] using (dg (t + P)).hasDerivAt.scomp t
      ((hasDerivAt_id t).add_const P)
  rw [show (fun x => g (x + P)) = g from funext pg] at h
  exact h.deriv.symm

omit [FiniteDimensional ℝ V] in
private lemma norm_prod {T : ℝ → V} (dt : Differentiable ℝ T) (ut : ∀ s, ‖T s‖ = 1)
    {f : ℝ → ℝ} (df : Differentiable ℝ f) (s : ℝ) :
    ‖deriv (fun x => f x • T x) s‖ ^ 2 =
      deriv f s ^ 2 + ‖deriv T s‖ ^ 2 * f s ^ 2 := by
  have hi := (dt s).hasDerivAt.inner ℝ (dt s).hasDerivAt
  rw [show (fun t => inner ℝ (T t) (T t)) = fun _ => (1 : ℝ) by
    ext t; rw [real_inner_self_eq_norm_sq, ut, one_pow]] at hi
  have hz := hi.unique (hasDerivAt_const s (1 : ℝ))
  have he : inner ℝ (T s) (deriv T s) = 0 := by
    linarith [real_inner_comm (T s) (deriv T s)]
  have he' : inner ℝ (deriv T s) (T s) = 0 := by rw [real_inner_comm, he]
  change ‖deriv (f • T) s‖ ^ 2 = _
  rw [((df s).hasDerivAt.smul (dt s).hasDerivAt).deriv, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, he, he', real_inner_self_eq_norm_sq, ut]
  ring

omit [FiniteDimensional ℝ V] in
private lemma normalize {q : V} {h : ℝ → V} (ph : Periodic h P)
    (mh : MemLp h 2 μ) (zh : ∫ s in (0 : ℝ)..P, h s = 0)
    (hf : loop (ev q h)) (hp : 0 < en (ev q h)) :
    ∃ (a : V) (b : ℝ → V), adm a b ∧ en b = en h / en (ev q h) := by
  let c := (√(en (ev q h)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c ^ 2 = (en (ev q h))⁻¹ := by unfold c; rw [inv_pow, sq_sqrt hp.le]
  let b := fun s => c • h s
  have he : ev (c • q) b = fun s => c • ev q h s := by
    ext1 s
    simp only [ev, b, intervalIntegral.integral_smul, smul_add]
  refine ⟨c • q, b, ⟨fun s => congrArg (c • ·) (ph s), mh.const_smul c, ?_, ?_, ?_⟩, ?_⟩
  · simp only [b, intervalIntegral.integral_smul, zh, smul_zero]
  · rw [he, en_smul, hc2, inv_mul_cancel₀ hp.ne']
  · rw [he]
    obtain ⟨u, mu, bu, gu, zu⟩ := hf
    refine ⟨u, mu, bu, ?_, zu⟩
    filter_upwards [gu] with s hs hn
    rw [sg_smul _ hc]
    exact hs fun h0 => hn (by rw [h0, smul_zero])
  · unfold b
    rw [en_smul, hc2, div_eq_inv_mul]

private lemma from_positive {T : ℝ → V} (ct : ContDiff ℝ 1 T)
    (pt : Periodic T P) (ut : ∀ s, ‖T s‖ = 1) (zt : ∫ s in (0 : ℝ)..P, T s = 0)
    {f : ℝ → ℝ} (cf : ContDiff ℝ 1 f) (pf : Periodic f P) (hf : ∀ s, 0 < f s)
    (hlt : ∫ s in (0 : ℝ)..P, deriv f s ^ 2 + ‖deriv T s‖ ^ 2 * f s ^ 2 <
      ∫ s in (0 : ℝ)..P, f s ^ 2) :
    ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 := by
  let F := fun t => f t • T t
  have cF : ContDiff ℝ 1 F := cf.smul ct
  have dF := cF.differentiable one_ne_zero
  have pF : Periodic F P := fun t => by simp only [F, pf t, pt t]
  have cd := cF.continuous_deriv le_rfl
  have hd (s : ℝ) : (∫ t in (0 : ℝ)..s, deriv F t) = F s - F 0 :=
    integral_eq_sub_of_hasDerivAt (fun t _ => (dF t).hasDerivAt) (cd.intervalIntegrable _ _)
  have he : ev (F 0) (deriv F) = F := by ext1 s; rw [ev, hd]; abel
  have hl : en (deriv F) < en (ev (F 0) (deriv F)) := by
    rw [he]
    simp only [en, F, norm_prod (ct.differentiable one_ne_zero) ut (cf.differentiable one_ne_zero),
      norm_smul, ut, mul_one, Real.norm_eq_abs, sq_abs]
    exact hlt
  have hp := lt_of_le_of_lt (en_nonneg _) hl
  have hm : MemLp (deriv F) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm cd.aestronglyMeasurable).2
    exact (cd.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz : ∫ s in (0 : ℝ)..P, deriv F s = 0 := by
    rw [hd, show F P = F 0 by simpa using pF 0, sub_self]
  have hg : loop (ev (F 0) (deriv F)) := by
    rw [he]
    refine ⟨T, ct.continuous.aestronglyMeasurable, ae_of_all _ fun s => (ut s).le,
      ae_of_all _ fun s _ => ?_, zt⟩
    rw [show F s = f s • T s from rfl, sg_smul _ (hf s), sg, ut, inv_one, one_smul]
  obtain ⟨q, h, ha, hb⟩ := normalize (q := F 0) (per_deriv pF dF) hm hz hg hp
  exact ⟨q, h, ha, hb.trans_lt ((div_lt_one hp).mpr hl)⟩

/-- The strict gap pays for replacing the absolute value by a smooth positive weight. -/
private lemma initial {γ : ℝ → V} (cg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ)
    (pg : Periodic γ P) (ug : ∀ s, ‖deriv γ s‖ = 1) {φ : ℝ → ℝ}
    (cf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (pf : Periodic φ P)
    (hlt : ∫ s in (0 : ℝ)..P, deriv φ s ^ 2 + ‖deriv (deriv γ) s‖ ^ 2 * φ s ^ 2 <
      ∫ s in (0 : ℝ)..P, φ s ^ 2) :
    ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 := by
  let T := deriv γ
  have ct : ContDiff ℝ 1 T := (contDiff_infty_iff_deriv.mp cg).2.of_le (by simp)
  have dg := cg.differentiable (by simp)
  have zt : ∫ s in (0 : ℝ)..P, T s = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => (dg s).hasDerivAt)
      (ct.continuous.intervalIntegrable _ _), show γ P = γ 0 by simpa using pg 0, sub_self]
  let k := fun s => ‖deriv T s‖ ^ 2
  let E := fun s => deriv φ s ^ 2 + k s * φ s ^ 2
  have ck : Continuous k := (ct.continuous_deriv le_rfl).norm.pow 2
  have cE : Continuous E :=
    ((cf.continuous_deriv (by simp)).pow 2).add (ck.mul (cf.continuous.pow 2))
  have small : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      (∫ s in (0 : ℝ)..P, E s) + e * (∫ s in (0 : ℝ)..P, k s) <
        ∫ s in (0 : ℝ)..P, φ s ^ 2 := by
    have hc : Continuous (fun e : ℝ => (∫ s in (0 : ℝ)..P, E s) +
        e * (∫ s in (0 : ℝ)..P, k s)) := by fun_prop
    apply (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds _)
    simpa only [zero_mul, add_zero] using hlt
  obtain ⟨e, hgap, he⟩ := (small.and self_mem_nhdsWithin).exists
  change 0 < e at he
  let f := fun t => √(φ t ^ 2 + e)
  have pos (t : ℝ) : 0 < φ t ^ 2 + e := by positivity
  have fs (t : ℝ) : f t ^ 2 = φ t ^ 2 + e := sq_sqrt (pos t).le
  have hf : ContDiff ℝ 1 f := ((cf.of_le (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by
    simp) |>.pow 2).add contDiff_const).sqrt fun t => (pos t).ne'
  have df (t : ℝ) : deriv f t ^ 2 ≤ deriv φ t ^ 2 := by
    have hd := ((((cf.differentiable (by simp) t).hasDerivAt.pow 2).add_const e).sqrt
      (pos t).ne').deriv
    change deriv f t = _ at hd
    rw [hd, Pi.pow_apply, div_pow, mul_pow (2 : ℝ) (√_), sq_sqrt (pos t).le,
      div_le_iff₀ (by positivity)]
    norm_num
    nlinarith [mul_nonneg he.le (sq_nonneg (deriv φ t))]
  refine from_positive ct (per_deriv pg dg) ug zt hf
    (fun s => by simp only [f, pf s]) (fun t => sqrt_pos.mpr (pos t)) ?_
  refine lt_of_le_of_lt (intervalIntegral.integral_mono_on pp.le
    ((((hf.continuous_deriv le_rfl).pow 2).add (ck.mul (hf.continuous.pow 2))).intervalIntegrable _ _)
    ((cE.add (continuous_const.mul ck : Continuous (fun s => e * k s))).intervalIntegrable _ _)
    (fun t _ => ?_)) ?_
  · change deriv f t ^ 2 + k t * f t ^ 2 ≤ E t + e * k t
    rw [fs]
    unfold E
    linarith [df t]
  · change (∫ s in (0 : ℝ)..P, E s + e * k s) < _
    have ce : Continuous (fun s => e * k s) := continuous_const.mul ck
    rw [intervalIntegral.integral_add (cE.intervalIntegrable _ _)
      (ce.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    exact hgap.trans_le (intervalIntegral.integral_mono_on pp.le
      ((cf.continuous.pow 2).intervalIntegrable _ _) ((hf.continuous.pow 2).intervalIntegrable _ _)
      fun t _ => by rw [fs]; linarith)

/-- Sequential weak compactness, via the Riesz identification and Banach-Alaoglu. -/
private lemma weak_ball {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (x : ℕ → H) (b : ∀ n, ‖x n‖ ≤ 1) :
    ∃ y : H, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ z : H, Tendsto (fun n => inner ℝ z (x (j n))) atTop (𝓝 (inner ℝ z y)) := by
  let D := InnerProductSpace.toDual ℝ H
  let a := fun n => StrongDual.toWeakDual (D (x n))
  have ha (n) : a n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) 1 := by
    change dist (D (x n)) 0 ≤ 1
    rw [dist_zero_right, D.norm_map]
    exact b n
  obtain ⟨w, _, j, hj, ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ H 0 1) ha
  obtain ⟨y, hy⟩ := D.surjective (WeakDual.toStrongDual w)
  refine ⟨y, j, hj, fun z => ?_⟩
  simp_rw [real_inner_comm _ z]
  change Tendsto (fun n => D (x (j n)) z) atTop (𝓝 (D y z))
  rw [hy]
  exact ((WeakDual.eval_continuous z).tendsto w).comp ht

private lemma lower_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {y : H} {c : ℝ}
    (wt : ∀ z : H, Tendsto (fun n => inner ℝ z (x n)) atTop (𝓝 (inner ℝ z y)))
    (he : Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 c)) : ‖y‖ ^ 2 ≤ c := by
  have h := le_of_tendsto_of_tendsto' (((wt y).const_mul 2).sub_const (‖y‖ ^ 2)) he
    (fun n => by nlinarith [real_inner_le_norm y (x n), sq_nonneg (‖x n‖ - ‖y‖)])
  rw [real_inner_self_eq_norm_sq] at h
  linarith

private lemma finite_tendsto {x : ℕ → V} {y : V}
    (wt : ∀ z : V, Tendsto (fun n => inner ℝ z (x n)) atTop (𝓝 (inner ℝ z y))) :
    Tendsto x atTop (𝓝 y) := by
  let B := stdOrthonormalBasis ℝ V
  have a : Tendsto (fun n => ∑ i, inner ℝ (B i) (x n) • B i) atTop
      (𝓝 (∑ i, inner ℝ (B i) y • B i)) :=
    tendsto_finsetSum _ fun i _ => (wt (B i)).smul tendsto_const_nhds
  simpa only [B.sum_repr'] using a

omit [FiniteDimensional ℝ V] in
private lemma L2_norm {h : ℝ → V} (mh : MemLp h 2 μ) :
    ‖mh.toLp h‖ ^ 2 = en h := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, en_eq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [mh.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

private lemma L2_test {h : ℝ → V} (mh : MemLp h 2 μ) {t : ℝ} (ht : t ∈ Icc 0 P)
    (v : V) :
    inner ℝ (indicatorConstLp 2 (measurableSet_Ioc (a := 0) (b := t))
      (measure_ne_top μ _) v) (mh.toLp h) =
      inner ℝ v (∫ s in (0 : ℝ)..t, h s) := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, integral_of_le ht.1]
  have eq : μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2)
  rw [← eq, ← integral_inner ((mh.integrable (by norm_num)).integrableOn)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_of_ae mh.coeFn_toLp] with s hs
  rw [hs]

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma periodic_rep (x : Lp V 2 μ) :
    ∃ h : ℝ → V, Periodic h P ∧ ∃ mh : MemLp h 2 μ, mh.toLp h = x := by
  have : Fact (0 < P) := ⟨pp⟩
  let h : ℝ → V := fun t => AddCircle.liftIoc P 0 (⇑x) t
  have eq : h =ᵐ[μ] ⇑x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    exact AddCircle.liftIoc_zero_coe_apply ht
  have mh := (Lp.memLp x).ae_eq eq.symm
  refine ⟨h, fun t => ?_, mh, Lp.ext (mh.coeFn_toLp.trans eq)⟩
  simp only [h, AddCircle.coe_add_period]

private lemma extract {h : ℕ → ℝ → V} (mh : ∀ n, MemLp (h n) 2 μ)
    (bh : ∀ n, en (h n) < 1) {c : ℝ} (hc : Tendsto (fun n => en (h n)) atTop (𝓝 c)) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧ en g ≤ c ∧
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ t ∈ Icc 0 P,
        Tendsto (fun n => ∫ s in (0 : ℝ)..t, h (j n) s) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp V 2 μ) := by infer_instance
  let x := fun n => (mh n).toLp (h n)
  have bx (n : ℕ) : ‖x n‖ ≤ 1 := by
    have hx : ‖x n‖ ^ 2 = en (h n) := L2_norm (mh n)
    nlinarith [bh n]
  obtain ⟨y, j, hj, wt⟩ := weak_ball x bx
  obtain ⟨g, pg, mg, rfl⟩ := periodic_rep y
  refine ⟨g, pg, mg, ?_, j, hj, fun t ht => finite_tendsto fun v => ?_⟩
  · rw [← L2_norm mg]
    apply lower_bound wt
    simpa only [comp_def, x, L2_norm] using hc.comp hj.tendsto_atTop
  · have htest := wt (indicatorConstLp 2 (measurableSet_Ioc (a := 0) (b := t))
      (measure_ne_top μ _) v)
    simpa only [x, L2_test mg ht, L2_test (mh _) ht] using htest

omit [FiniteDimensional ℝ V] in
private lemma sg_bound (v : V) : ‖sg v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [sg, h]
  · rw [sg, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma sg_int {f : ℝ → V} (cf : Continuous f) :
    Integrable (fun t => sg (f t)) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) _ (ae_of_all _ fun t => sg_bound (f t))
  exact cf.norm.measurable.inv.aestronglyMeasurable.smul cf.aestronglyMeasurable

private lemma complete_loop {f : ℝ → V} (cf : Continuous f)
    (hb : ‖∫ t in {s | f s ≠ 0}, sg (f t) ∂μ‖ ≤ μ.real {s | f s ≠ 0}ᶜ) : loop f := by
  classical
  let A := {s | f s ≠ 0}
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet
  let v := ∫ t in A, sg (f t) ∂μ
  let r := μ.real Aᶜ
  let w := r⁻¹ • (-v)
  change ‖v‖ ≤ r at hb
  have hw : ‖w‖ ≤ 1 ∧ v + r • w = 0 := by
    rcases (norm_nonneg v).trans hb |>.eq_or_lt with hr | hr
    · have hv : v = 0 := norm_le_zero_iff.mp (hb.trans hr.ge)
      simp [w, hv]
    · rw [show w = r⁻¹ • (-v) from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_neg_cancel]
      exact ⟨by rw [← div_eq_inv_mul, div_le_one hr]; exact hb, rfl⟩
  let g := fun t => sg (f t)
  have ig : Integrable g μ := sg_int cf
  refine ⟨A.piecewise g (fun _ => w), ?_, ?_, ?_, ?_⟩
  · exact AEStronglyMeasurable.piecewise ma ig.aestronglyMeasurable.restrict aestronglyMeasurable_const
  · apply ae_of_all
    intro s
    by_cases h : s ∈ A
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact sg_bound _
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact hw.1
  · exact ae_of_all _ fun s hs => piecewise_eq_of_mem _ _ _ (show s ∈ A from hs)
  · rw [integral_of_le pp.le, integral_piecewise ma ig.integrableOn
      (integrable_const w), setIntegral_const]
    exact hw.2

/-- Only test the directions on the nonzero set of the limit. On its complement
    the mean can be supplied by a single vector in the closed unit ball. -/
private lemma loop_limit {f : ℝ → V} (cf : Continuous f) {F : ℕ → ℝ → V}
    (hf : ∀ n, loop (F n))
    (ht : ∀ t ∈ Icc 0 P, Tendsto (fun n => F n t) atTop (𝓝 (f t))) : loop f := by
  let A := {s | f s ≠ 0}
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet
  unfold loop at hf
  choose u hu bu gu zu using hf
  have iu (n) : Integrable (u n) μ :=
    (integrable_const (1 : ℝ)).mono' (hu n) (bu n)
  have hb (n) : ‖∫ t in A, u n t ∂μ‖ ≤ μ.real Aᶜ := by
    have hz : ∫ t, u n t ∂μ = 0 := (integral_of_le pp.le).symm.trans (zu n)
    have h := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ Aᶜ)
      (ae_restrict_of_ae (bu n))
    rwa [setIntegral_compl ma (iu n), hz, zero_sub, norm_neg, one_mul] at h
  apply complete_loop cf
  have hi : Tendsto (fun n => ∫ t in A, u n t ∂μ) atTop (𝓝 (∫ t in A, sg (f t) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hu n).restrict) (integrable_const _) (fun n => ae_restrict_of_ae (bu n)) ?_
    apply (ae_restrict_iff' ma).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P)),
      ae_all_iff.mpr gu] with t ht' hgu hn
    change f t ≠ 0 at hn
    have h := ht t (Ioc_subset_Icc_self ht')
    apply ((h.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul h).congr'
    filter_upwards [h.eventually (isOpen_ne.mem_nhds hn)] with n hne
    exact (hgu n hne).symm
  exact le_of_tendsto hi.norm (Eventually.of_forall hb)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma int_sq {h : ℝ → V} (mh : MemLp h 2 μ) :
    Integrable (fun t => ‖h t‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm mh.aestronglyMeasurable).mp mh

omit [FiniteDimensional ℝ V] in
private lemma ev_cont {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ) (q : V) :
    Continuous (ev q h) := by
  have ih := (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr
    (mh.integrable (by norm_num))
  exact continuous_const.add (continuous_primitive (ph.intervalIntegrable₀ pp.ne' ih) 0)

private lemma mass : μ.real univ = P := by
  unfold μ
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, max_eq_left pp.le]

omit [FiniteDimensional ℝ V] in
private lemma displacement {h : ℝ → V} (mh : MemLp h 2 μ) (b : en h ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 P) : ‖∫ s in (0 : ℝ)..t, h s‖ ≤ 1 + P := by
  have ih : IntegrableOn h (Ioc (0 : ℝ) P) := mh.integrable (by norm_num)
  rw [integral_of_le ht.1]
  calc
    _ ≤ ∫ s in Ioc (0 : ℝ) t, ‖h s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖h s‖ ∂μ := setIntegral_mono_set ih.norm (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ h => Ioc_subset_Ioc le_rfl ht.2 h)
    _ ≤ ∫ s, ‖h s‖ ^ 2 + 1 ∂μ := by
      apply MeasureTheory.integral_mono ih.norm ((int_sq mh).add (integrable_const _))
      exact fun s => by change ‖h s‖ ≤ ‖h s‖ ^ 2 + 1; nlinarith [sq_nonneg (‖h s‖ - 1)]
    _ ≤ _ := by
      rw [MeasureTheory.integral_add (int_sq mh) (integrable_const _),
        ← en_eq, MeasureTheory.integral_const, mass, smul_eq_mul, mul_one]
      exact add_le_add_left b P

omit [FiniteDimensional ℝ V] in
private lemma q_bound {q : V} {h : ℝ → V} (a : adm q h) (b : en h ≤ 1) :
    ‖q‖ ≤ 2 + P := by
  have cf := ev_cont a.1 a.2.1 q
  have ig : Integrable (fun t => ‖ev q h t‖ ^ 2) μ :=
    (cf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  by_contra! hq
  have le : (∫ _ : ℝ, (1 : ℝ) ∂μ) ≤ ∫ s, ‖ev q h s‖ ^ 2 ∂μ := by
    apply MeasureTheory.integral_mono_ae (integrable_const _) ig
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    have d := displacement a.2.1 b (Ioc_subset_Icc_self ht)
    have hn := norm_sub_le (ev q h t) (∫ s in (0 : ℝ)..t, h s)
    rw [ev, add_sub_cancel_right] at hn
    change 1 ≤ ‖ev q h t‖ ^ 2
    unfold ev
    nlinarith
  rw [← en_eq, a.2.2.2.1, MeasureTheory.integral_const, mass, smul_eq_mul, mul_one] at le
  unfold P at le
  linarith [Real.pi_gt_three]

private lemma energy_pos {q : V} {h : ℝ → V} (a : adm q h) : 0 < en h := by
  by_contra! he
  have hz := le_antisymm he (en_nonneg _)
  rw [en_eq] at hz
  have zero : h =ᵐ[μ] 0 := by
    have hsq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (int_sq a.2.1)).mp hz
    filter_upwards [hsq] with t ht
    simpa using ht
  have heq : ev q h =ᵐ[μ] fun _ => q := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    have hzt : h =ᵐ[volume.restrict (Ioc 0 t)] 0 :=
      zero.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    rw [ev, integral_of_le ht.1.le, MeasureTheory.integral_eq_zero_of_ae hzt, add_zero]
  have hq : q ≠ 0 := by
    intro h0
    have hn := a.2.2.2.1
    rw [en_eq, MeasureTheory.integral_eq_zero_of_ae] at hn
    · exact zero_ne_one hn
    · filter_upwards [heq] with s hs
      rw [hs, h0]; simp
  obtain ⟨u, _, _, gu, zu⟩ := a.2.2.2.2
  have hu : u =ᵐ[μ] fun _ => sg q := by
    filter_upwards [gu, heq] with s hs he'
    rw [he'] at hs
    exact hs hq
  rw [integral_of_le pp.le, MeasureTheory.integral_congr_ae hu, MeasureTheory.integral_const,
    mass] at zu
  exact (smul_ne_zero pp.ne' (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hq)) hq)) zu

private lemma adm_limit {q : ℕ → V} {h : ℕ → ℝ → V} (a : ∀ n, adm (q n) (h n))
    (b : ∀ n, en (h n) < 1) {r : V} (tr : Tendsto q atTop (𝓝 r))
    {g : ℝ → V} (pg : Periodic g P) (mg : MemLp g 2 μ)
    (tg : ∀ t ∈ Icc 0 P,
        Tendsto (fun n => ∫ s in (0 : ℝ)..t, h n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s))) :
    adm r g := by
  have tt (s) (hs : s ∈ Icc 0 P) :
      Tendsto (fun n => ev (q n) (h n) s) atTop (𝓝 (ev r g s)) := tr.add (tg s hs)
  refine ⟨pg, mg, ?_, ?_, loop_limit (ev_cont pg mg r) (fun n => (a n).2.2.2.2) tt⟩
  · apply tendsto_nhds_unique (tg P (right_mem_Icc.mpr pp.le))
    simp only [fun n => (a n).2.2.1, tendsto_const_nhds]
  · have hi : Tendsto (fun n => en (ev (q n) (h n))) atTop (𝓝 (en (ev r g))) := by
      simp only [en_eq]
      apply tendsto_integral_of_dominated_convergence (fun _ => (2 + P + (1 + P)) ^ 2)
        (fun n => ((ev_cont (a n).1 (a n).2.1 (q n)).norm.pow 2).aestronglyMeasurable)
        (integrable_const _)
      · intro n
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
          with s hs
        rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
          (add_le_add (q_bound (a n) (b n).le)
            (displacement (a n).2.1 (b n).le (Ioc_subset_Icc_self hs)))) 2
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
          with s hs
        exact (tt s (Ioc_subset_Icc_self hs)).norm.pow 2
    apply tendsto_nhds_unique hi
    simp only [fun n => (a n).2.2.2.1, tendsto_const_nhds]

private def minimal (q : V) (h : ℝ → V) :=
  adm q h ∧ 0 < en h ∧ en h < 1 ∧ ∀ (q' : V) (h' : ℝ → V), adm q' h' → en h ≤ en h'

private lemma direct_method (init : ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1) :
    ∃ (q : V) (h : ℝ → V), minimal q h := by
  let S := {x : ℝ | ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 ∧ en h = x}
  obtain ⟨v, f, av, bv⟩ := init
  have sv : en f ∈ S := ⟨v, f, av, bv, rfl⟩
  have bs : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, h, _, _, rfl⟩
    exact en_nonneg _
  obtain ⟨x, _, tx, ax⟩ := exists_seq_tendsto_sInf (show S.Nonempty from ⟨_, sv⟩) bs
  change ∀ n, ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 ∧ en h = x n at ax
  choose q h a b hx using ax
  have ht : Tendsto (fun n => en (h n)) atTop (𝓝 (sInf S)) := by simpa only [hx] using tx
  obtain ⟨g, pg, mg, bg, i, _, tg⟩ := extract (fun n => (a n).2.1) b ht
  have bq (n) : q (i n) ∈ Metric.closedBall (0 : V) (2 + P) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact q_bound (a _) (b _).le
  obtain ⟨r, _, j, sj, tj⟩ := (isCompact_closedBall (0 : V) (2 + P)).tendsto_subseq bq
  have ar := adm_limit (fun n => a (i (j n))) (fun n => b (i (j n))) tj pg mg
    (fun t ht' => (tg t ht').comp sj.tendsto_atTop)
  have bl := (bg.trans (csInf_le bs sv)).trans_lt bv
  refine ⟨r, g, ar, energy_pos ar, bl, fun q' h' a' => ?_⟩
  by_cases b' : en h' < 1
  · exact bg.trans (csInf_le bs ⟨q', h', a', b', rfl⟩)
  · exact bl.le.trans (le_of_not_gt b')

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma full_int {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ) :
    ∀ a b, IntervalIntegrable h volume a b :=
  ph.intervalIntegrable₀ pp.ne' ((intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr
    (mh.integrable (by norm_num)))

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma full_sq {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ) :
    ∀ a b, IntervalIntegrable (fun t => ‖h t‖ ^ 2) volume a b :=
  (ph.comp (fun v => ‖v‖ ^ 2)).intervalIntegrable₀ pp.ne'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (int_sq mh))

private lemma ev_sq_ac {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ)
    (b : ℝ) : AbsolutelyContinuousOnInterval (fun t => ‖ev 0 h t‖ ^ 2) 0 b := by
  let B := stdOrthonormalBasis ℝ V
  have ac (v : V) : AbsolutelyContinuousOnInterval (fun t => inner ℝ v (ev 0 h t)) 0 b := by
    let L := innerSL ℝ v
    have eq : (fun t => inner ℝ v (ev 0 h t)) = fun t => ∫ s in (0 : ℝ)..t, L (h s) := by
      ext1 t
      rw [ev, zero_add, L.intervalIntegral_comp_comm (full_int ph mh _ _)]
      rfl
    rw [eq]
    have ih : IntervalIntegrable (fun s => L (h s)) volume 0 b :=
      ⟨L.integrable_comp (full_int ph mh 0 b).1, L.integrable_comp (full_int ph mh 0 b).2⟩
    exact ih.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have e (s : Finset (Fin (Module.finrank ℝ V))) :
      AbsolutelyContinuousOnInterval
        (fun t => ∑ i ∈ s, inner ℝ (ev 0 h t) (B i) * inner ℝ (B i) (ev 0 h t)) 0 b := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have a := ac (B i)
      have a' : AbsolutelyContinuousOnInterval (fun t => inner ℝ (ev 0 h t) (B i)) 0 b := by
        simpa only [real_inner_comm _ (B i)] using a
      exact (a'.mul a).add ih
  simpa only [B.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq] using e Finset.univ

/-- A nonsingular logarithmic derivative of a positive cosine on the whole short arc. -/
private lemma riccati {b k : ℝ} (hb : 0 ≤ b) (hs : b ≤ π) (hk : 0 < k) (hlt : k < 1) :
    ∃ R : ℝ → ℝ, AbsolutelyContinuousOnInterval R 0 b ∧
      ∀ t ∈ Icc 0 b, HasDerivAt R (-(k ^ 2) - R t ^ 2) t := by
  let g := fun t => k * (t - b / 2)
  have cg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have c (t) (ht : t ∈ Icc 0 b) : cos (g t) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    have hkb : k * b < π := (mul_le_mul_of_nonneg_left hs hk.le).trans_lt
      (by nlinarith [Real.pi_pos])
    unfold g
    constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨fun t => -k * tan (g t), ?_, ?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hb]
    intro t ht
    exact (contDiffAt_const.mul ((Real.contDiffAt_tan.mpr (c t ht)).comp t
      cg.contDiffAt)).contDiffWithinAt
  · intro t ht
    have dg : HasDerivAt g k t := by
      simpa [g, comp_def] using (((hasDerivAt_id' t).sub_const (b / 2)).const_mul k)
    have h := ((Real.hasDerivAt_tan (c t ht)).comp t dg).const_mul (-k)
    convert h using 1 <;> try rfl
    change -(k ^ 2) - (-k * tan (g t)) ^ 2 = -k * (1 / cos (g t) ^ 2 * k)
    rw [Real.tan_eq_sin_div_cos]
    have hc := c t ht
    field_simp
    linear_combination -1 * (Real.sin_sq_add_cos_sq (g t))

private lemma short_arc {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ)
    {b k : ℝ} (hb : 0 ≤ b) (hs : b ≤ π) (hk : 0 < k) (hlt : k < 1)
    (hz : ev 0 h b = 0) :
    k ^ 2 * (∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..b, ‖h t‖ ^ 2 := by
  obtain ⟨R, ac, dr⟩ := riccati hb hs hk hlt
  let F := ev 0 h
  let G := fun t => R t * ‖F t‖ ^ 2
  have ag : AbsolutelyContinuousOnInterval G 0 b := ac.mul (ev_sq_ac ph mh b)
  have eq : (∫ t in (0 : ℝ)..b, deriv G t) = 0 := by
    rw [ag.integral_deriv_eq_sub]
    simp [G, F, hz, show ev (0 : V) h 0 = 0 by simp [ev]]
  have cf := ev_cont ph mh (0 : V)
  have ci : IntervalIntegrable (fun t => k ^ 2 * ‖F t‖ ^ 2) volume 0 b :=
    (continuous_const.mul (cf.norm.pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← zero_add (∫ t in (0 : ℝ)..b, k ^ 2 * ‖F t‖ ^ 2)]
  nth_rw 1 [← eq]
  rw [← intervalIntegral.integral_add ag.intervalIntegrable_deriv ci]
  apply intervalIntegral.integral_mono_ae_restrict hb (ag.intervalIntegrable_deriv.add ci)
    (full_sq ph mh _ _)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [(full_int ph mh 0 b).ae_hasDerivAt_integral] with t ht ht'
  have df : HasDerivAt F (h t) t := by
    exact (ht (by rwa [uIcc_of_le hb]) 0 left_mem_uIcc).const_add 0
  have dg : HasDerivAt G _ t := (dr t ht').mul df.norm_sq
  change deriv G t + k ^ 2 * ‖F t‖ ^ 2 ≤ ‖h t‖ ^ 2
  rw [dg.deriv]
  have n := sq_nonneg ‖h t - R t • F t‖
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at n
  nlinarith

/- Delete an initial arc bounded by zeros. Its closing directions remain available
    on the deleted arc because no direction is prescribed there any more. -/
omit [FiniteDimensional ℝ V] in
private lemma cut {h : ℝ → V} (a : adm 0 h) {b : ℝ} (hb : b ∈ Icc 0 P)
    (hz : ev 0 h b = 0) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧ (∫ t in (0 : ℝ)..P, g t) = 0 ∧
      loop (ev 0 g) ∧ en g = (∫ t in b..P, ‖h t‖ ^ 2) ∧
      en (ev 0 g) = (∫ t in b..P, ‖ev 0 h t‖ ^ 2) := by
  let S := Ioc b P
  let w := S.indicator h
  have mw : MemLp w 2 μ := a.2.1.indicator measurableSet_Ioc
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mw.toLp w)
  have gw : g =ᵐ[μ] w := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mw.coeFn_toLp
  have eg (t) (ht : t ∈ Icc 0 P) : ev 0 g t = S.indicator (ev 0 h) t := by
    have et : g =ᵐ[volume.restrict (Ioc 0 t)] w :=
      gw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    rw [ev, zero_add, integral_of_le ht.1, MeasureTheory.integral_congr_ae et]
    unfold w S
    rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right hb.1,
      min_eq_left ht.2]
    by_cases bt : b < t
    · rw [indicator_of_mem (show t ∈ Ioc b P from ⟨bt, ht.2⟩), ev, zero_add, ← integral_of_le bt.le]
      have hbz : (∫ s in (0 : ℝ)..b, h s) = 0 := by simpa [ev] using hz
      have z := integral_add_adjacent_intervals (full_int a.1 a.2.1 0 b) (full_int a.1 a.2.1 b t)
      rwa [hbz, zero_add] at z
    · rw [indicator_of_notMem (show t ∉ Ioc b P from fun ht => bt ht.1),
        Ioc_eq_empty_of_le (not_lt.mp bt), setIntegral_empty]
  have e : ev 0 g =ᵐ[μ] S.indicator (ev 0 h) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    exact eg t (Ioc_subset_Icc_self ht)
  have energy (u v : ℝ → V) (huv : u =ᵐ[μ] S.indicator v) :
      en u = ∫ t in b..P, ‖v t‖ ^ 2 := by
    rw [en_eq, integral_of_le hb.2, ← show μ.restrict S = volume.restrict (Ioc b P) from
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hb.1 le_rfl),
      ← MeasureTheory.integral_indicator (show MeasurableSet S from measurableSet_Ioc)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [huv] with t ht
    by_cases hs : t ∈ S <;> simp [ht, hs]
  refine ⟨g, pg, mg, ?_, ?_, energy _ _ gw, energy _ _ e⟩
  · have z := eg P (right_mem_Icc.mpr pp.le)
    by_cases hs : P ∈ S <;> simpa [hs, ev, a.2.2.1] using z
  · obtain ⟨u, mu, bu, gu, zu⟩ := a.2.2.2.2
    refine ⟨u, mu, bu, ?_, zu⟩
    filter_upwards [e, gu] with t ht hg hn
    by_cases hs : t ∈ S
    · rw [indicator_of_mem hs] at ht
      rw [ht] at hn ⊢
      exact hg hn
    · exact (hn (ht.trans (indicator_of_notMem hs _))).elim

private lemma no_short {h : ℝ → V} (m : minimal 0 h) {b : ℝ}
    (hb : 0 ≤ b) (hs : b ≤ π) (hz : ev 0 h b = 0) :
    ∀ t ∈ Icc 0 b, ev 0 h t = 0 := by
  intro t ht
  by_contra hn
  have bp : b ≤ P := by unfold P; linarith [Real.pi_pos]
  have b0 : 0 < b := hb.lt_of_ne fun he => hn (by rw [show t = b by linarith [ht.1, ht.2]]; exact hz)
  obtain ⟨a, hp, hl, hm⟩ := m
  obtain ⟨k, hk, hk'⟩ := exists_between (show √(en h) < 1 by
    rw [Real.sqrt_lt' one_pos]; simpa)
  have kp : 0 < k := (Real.sqrt_nonneg _).trans_lt hk
  have hk2 : en h < k ^ 2 := (Real.sqrt_lt' kp).mp hk
  have hi := short_arc a.1 a.2.1 hb hs kp hk' hz
  have cf : Continuous (fun t => ‖ev 0 h t‖ ^ 2) := (ev_cont a.1 a.2.1 (0 : V)).norm.pow 2
  have pa : 0 < ∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2 := by
    have hh := integral_lt_integral_of_continuousOn_of_le_of_exists_lt b0
      (continuousOn_const (c := (0 : ℝ))) cf.continuousOn (fun _ _ => sq_nonneg _)
      ⟨t, ht, sq_pos_of_pos (norm_pos_iff.mpr hn)⟩
    simpa using hh
  have strict := (mul_lt_mul_of_pos_right hk2 pa).trans_le hi
  obtain ⟨g, pg, mg, zg, lg, eg, ef⟩ := cut a ⟨hb, bp⟩ hz
  have sumh : (∫ t in (0 : ℝ)..b, ‖h t‖ ^ 2) + en g = en h := by
    rw [eg, integral_add_adjacent_intervals (full_sq a.1 a.2.1 _ _) (full_sq a.1 a.2.1 _ _)]
    rfl
  have sumf : (∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2) + en (ev 0 g) = 1 := by
    rw [ef, integral_add_adjacent_intervals (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)]
    exact a.2.2.2.1
  have drop : en g < en h * en (ev 0 g) := by nlinarith
  have pos : 0 < en (ev 0 g) := pos_of_mul_pos_right ((en_nonneg g).trans_lt drop) hp.le
  obtain ⟨q', h', a', e'⟩ := normalize pg mg zg lg pos
  exact (hm q' h' a').not_gt (e'.trans_lt ((div_lt_iff₀ pos).mpr drop))

omit [FiniteDimensional ℝ V] in
private lemma shift_integral {f : ℝ → V} (pf : Periodic f P) (d : ℝ) :
    (∫ t in (0 : ℝ)..P, f (d + t)) = ∫ t in (0 : ℝ)..P, f t := by
  rw [integral_comp_add_left, add_zero, pf.intervalIntegral_add_eq d 0, zero_add]

omit [FiniteDimensional ℝ V] in
private lemma ev_per {h : ℝ → V} {q : V} (a : adm q h) : Periodic (ev q h) P := by
  intro s
  rw [ev, ev, a.1.intervalIntegral_add_eq_add 0 s (full_int a.1 a.2.1),
    zero_add, a.2.2.1, add_zero]

private lemma loop_criterion {f : ℝ → V} (cf : Continuous f) :
    loop f ↔ ‖∫ t in (0 : ℝ)..P, sg (f t)‖ ≤ μ.real {s | f s ≠ 0}ᶜ := by
  let A := {s | f s ≠ 0}
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet
  have eq : (∫ t in (0 : ℝ)..P, sg (f t)) = ∫ t in A, sg (f t) ∂μ := by
    rw [integral_of_le pp.le, ← integral_add_compl ma (sg_int cf)]
    have hz : (∫ t in Aᶜ, sg (f t) ∂μ) = 0 := by
      apply MeasureTheory.integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := μ) ma.compl] with s hs
      have h : f s = 0 := not_not.mp hs
      simp [h, sg]
    rw [hz, add_zero]
  rw [eq]
  refine ⟨?_, complete_loop cf⟩
  rintro ⟨u, hu, bu, gu, zu⟩
  have iu : Integrable u μ := (integrable_const (1 : ℝ)).mono' hu bu
  have z : ∫ t, u t ∂μ = 0 := (integral_of_le pp.le).symm.trans zu
  have hu' : u =ᵐ[μ.restrict A] fun t => sg (f t) := (ae_restrict_iff' ma).mpr gu
  have h := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ Aᶜ)
    (ae_restrict_of_ae bu)
  rwa [setIntegral_compl ma iu, z, zero_sub, norm_neg, one_mul,
    MeasureTheory.integral_congr_ae hu'] at h

private lemma shift_loop {f : ℝ → V} (pf : Periodic f P) (cf : Continuous f)
    (hf : loop f) (d : ℝ) : loop (fun t => f (d + t)) := by
  classical
  let A := {s | f s ≠ 0}ᶜ
  let B := {s | f (d + s) ≠ 0}ᶜ
  have cd : Continuous (fun t => f (d + t)) := cf.comp (continuous_const.add continuous_id)
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet.compl
  have mb : MeasurableSet B := (isOpen_ne_fun cd continuous_const).measurableSet.compl
  let one : ℝ → ℝ := fun _ => 1
  have p : Periodic (A.indicator one) P := by
    intro s
    simp only [A, indicator, mem_compl_iff, mem_ofPred_eq, pf s, one]
  have e : μ.real B = μ.real A := by
    have r := shift_integral p d
    have i : (fun t => A.indicator one (d + t)) = B.indicator one := by
      ext t
      simp [A, B, indicator, one]
    rw [i, integral_of_le pp.le, integral_of_le pp.le,
      MeasureTheory.integral_indicator mb, MeasureTheory.integral_indicator ma] at r
    simpa only [one, setIntegral_const, smul_eq_mul, mul_one] using r
  apply (loop_criterion cd).mpr
  have h := (loop_criterion cf).mp hf
  have eq := shift_integral (pf.comp sg) d
  simp only [comp_apply] at eq
  rw [eq, e]
  exact h

omit [FiniteDimensional ℝ V] in
private lemma ev_shift {h : ℝ → V} {q : V} (a : adm q h) (d : ℝ) :
    ev (ev q h d) (fun t => h (d + t)) = fun t => ev q h (d + t) := by
  ext1 t
  simp only [ev, integral_comp_add_left, add_zero, add_assoc,
    integral_add_adjacent_intervals (full_int a.1 a.2.1 _ _) (full_int a.1 a.2.1 _ _)]

private lemma shift_min {h : ℝ → V} {q : V} (m : minimal q h) (d : ℝ) :
    minimal (ev q h d) (fun t => h (d + t)) := by
  obtain ⟨a, hp, hl, hm⟩ := m
  have eq : en (fun t => h (d + t)) = en h := shift_integral (a.1.comp (fun v => ‖v‖ ^ 2)) d
  have e := ev_shift a d
  refine ⟨⟨?_, ?_, (shift_integral a.1 d).trans a.2.2.1, ?_, ?_⟩, eq.symm ▸ hp, eq.symm ▸ hl,
    fun q' h' a' => eq.trans_le (hm q' h' a')⟩
  · intro t
    simp only [← add_assoc, a.1 (d + t)]
  · have hi : IntervalIntegrable (fun t => h (d + t)) volume 0 P := by
      simpa using (full_int a.1 a.2.1 d (P + d)).comp_add_left d
    have hs : IntervalIntegrable (fun t => ‖h (d + t)‖ ^ 2) volume 0 P := by
      simpa using (full_sq a.1 a.2.1 d (P + d)).comp_add_left d
    exact (memLp_two_iff_integrable_sq_norm hi.1.aestronglyMeasurable).mpr hs.1
  · rw [e]
    exact (shift_integral ((ev_per a).comp (fun v => ‖v‖ ^ 2)) d).trans a.2.2.2.1
  · rw [e]
    exact shift_loop (ev_per a) (ev_cont a.1 a.2.1 q) a.2.2.2.2 d

private lemma between_zeros {h : ℝ → V} {q : V} (m : minimal q h)
    {a b t : ℝ} (ha : ev q h a = 0) (hb : ev q h b = 0)
    (ht : t ∈ Icc a b) (hs : b - a ≤ π) : ev q h t = 0 := by
  have ms := shift_min m a
  have e := ev_shift m.1 a
  rw [ha] at ms e
  have hz := no_short ms (sub_nonneg.mpr (ht.1.trans ht.2)) hs
    (by simp only [e, add_sub_cancel, hb]) (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  simpa only [e, add_sub_cancel] using hz

private lemma place_zero {h : ℝ → V} (m : minimal 0 h) :
    ∃ (g : ℝ → V) (L : ℝ), minimal 0 g ∧ π < L ∧ L ≤ P ∧
      (∀ t ∈ Ioo 0 L, ev 0 g t ≠ 0) ∧ ∀ t ∈ Icc L P, ev 0 g t = 0 := by
  let F := ev 0 h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 0
  have z0 : F 0 = 0 := by simp [F, ev]
  have zP : F P = 0 := by simp [F, ev, m.1.2.2.1]
  have cp : π ≤ P := by unfold P; linarith [Real.pi_pos]
  have zc : IsClosed {s | F s = 0} := isClosed_eq cf continuous_const
  obtain ⟨a, ⟨ha, za⟩, la⟩ := (isCompact_Icc.inter_right zc).exists_isGreatest
    (show (Icc 0 π ∩ {s | F s = 0}).Nonempty from ⟨0, left_mem_Icc.mpr pi_pos.le, z0⟩)
  obtain ⟨b, ⟨hb, zb⟩, lb⟩ := (isCompact_Icc.inter_right zc).exists_isLeast
    (show (Icc π P ∩ {s | F s = 0}).Nonempty from ⟨P, right_mem_Icc.mpr cp, zP⟩)
  change F a = 0 at za
  change F b = 0 at zb
  have first (t : ℝ) (ht : t ∈ Icc 0 a) : F t = 0 :=
    between_zeros m z0 za ht (by linarith [ha.2])
  have last (t : ℝ) (ht : t ∈ Icc b P) : F t = 0 :=
    between_zeros m zb zP ht (by unfold P; linarith [hb.1])
  have mid (t : ℝ) (ht : t ∈ Ioo a b) : F t ≠ 0 := by
    intro zt
    rcases le_total t π with h | h
    · exact ht.1.not_ge (la ⟨⟨ha.1.trans ht.1.le, h⟩, zt⟩)
    · exact ht.2.not_ge (lb ⟨⟨h, ht.2.le.trans hb.2⟩, zt⟩)
  have ab : π < b - a := by
    by_contra! hs
    have hf : ∀ t ∈ Icc 0 P, F t = 0 := by
      intro t ht
      rcases le_total t a with h | h
      · exact first _ ⟨ht.1, h⟩
      rcases le_total t b with h' | h'
      · exact between_zeros m za zb ⟨h, h'⟩ hs
      · exact last _ ⟨h', ht.2⟩
    have he : (∫ t in (0 : ℝ)..P, ‖F t‖ ^ 2) = 0 := by
      apply intervalIntegral.integral_zero_ae
      apply ae_of_all
      intro t ht
      rw [uIoc_of_le pp.le] at ht
      simp [hf t (Ioc_subset_Icc_self ht)]
    exact zero_ne_one (he.symm.trans m.1.2.2.2.1)
  have ms := shift_min m a
  have es := ev_shift m.1 a
  change ev 0 h a = 0 at za
  rw [za] at ms es
  refine ⟨_, b - a, ms, ab, by linarith [ha.1, hb.2], ?_, ?_⟩
  · intro t ht
    rw [es]
    exact mid _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    simp only [es]
    rcases le_total (a + t) P with ho | ho
    · exact last _ ⟨by linarith [ht.1], ho⟩
    · rw [← sub_add_cancel (a + t) P, ev_per m.1 _]
      exact first _ ⟨by linarith, by linarith [ht.2]⟩

private lemma dichotomy {h : ℝ → V} {q : V} (m : minimal q h) :
    ∃ (r : V) (g : ℝ → V) (L : ℝ), minimal r g ∧ π < L ∧ L ≤ P ∧
      (∀ t ∈ Ioo 0 L, ev r g t ≠ 0) ∧
      ((L = P ∧ (∀ s, ev r g s ≠ 0) ∧ ∫ t in (0 : ℝ)..P, sg (ev r g t) = 0) ∨
       (ev r g 0 = 0 ∧ ∀ t ∈ Icc L P, ev r g t = 0)) := by
  by_cases hn : ∀ s, ev q h s ≠ 0
  · refine ⟨q, h, P, m, by unfold P; linarith [pi_pos], le_rfl, fun t _ => hn t,
      Or.inl ⟨rfl, hn, ?_⟩⟩
    obtain ⟨u, _, _, gu, zu⟩ := m.1.2.2.2.2
    rw [integral_of_le pp.le] at zu ⊢
    refine (MeasureTheory.integral_congr_ae ?_).trans zu
    filter_upwards [gu] with t ht
    exact (ht (hn t)).symm
  · push Not at hn
    obtain ⟨d, hd⟩ := hn
    have ms := shift_min m d
    rw [hd] at ms
    obtain ⟨g, L, mg, hl, hp, nz, z⟩ := place_zero ms
    exact ⟨0, g, L, mg, hl, hp, nz, Or.inr ⟨by simp [ev], z⟩⟩

private lemma loop_arc {f : ℝ → V} (cf : Continuous f) {L : ℝ} (hl : 0 < L) (hp : L ≤ P)
    (nz : ∀ t ∈ Ioo 0 L, f t ≠ 0) (z : ∀ t ∈ Icc L P, f t = 0) :
    loop f ↔ ‖∫ s in (0 : ℝ)..L, sg (f s)‖ ≤ P - L := by
  rw [loop_criterion cf]
  have im : IntervalIntegrable (fun t => sg (f t)) volume 0 P :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (sg_int cf)
  have il : IntervalIntegrable (fun t => sg (f t)) volume 0 L :=
    im.mono_set (by rw [uIcc_of_le pp.le, uIcc_of_le hl.le]; exact Icc_subset_Icc le_rfl hp)
  have ir : IntervalIntegrable (fun t => sg (f t)) volume L P :=
    im.mono_set (by rw [uIcc_of_le pp.le, uIcc_of_le hp]; exact Icc_subset_Icc hl.le le_rfl)
  have ez : (∫ t in L..P, sg (f t)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hp] at ht
    simp [sg, z t (Ioc_subset_Icc_self ht)]
  have er : μ.real {s | f s ≠ 0}ᶜ = P - L := by
    have ma : MeasurableSet {s | f s ≠ 0}ᶜ := (isOpen_ne_fun cf continuous_const).measurableSet.compl
    have es : {s | f s ≠ 0}ᶜ ∩ Ioc 0 P = Icc L P := by
      ext t
      constructor
      · rintro ⟨ht, ht'⟩
        exact ⟨le_of_not_gt fun h => ht (nz t ⟨ht'.1, h⟩), ht'.2⟩
      · exact fun ht => ⟨fun h => h (z t ht), hl.trans_le ht.1, ht.2⟩
    unfold μ
    rw [measureReal_restrict_apply ma, es, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hp)]
  rw [← integral_add_adjacent_intervals il ir, ez, add_zero, er]

omit [FiniteDimensional ℝ V] in
private lemma mass_until {h : ℝ → V} (a : adm 0 h) {L : ℝ}
    (z : ∀ t ∈ Icc L P, ev 0 h t = 0) {b : ℝ} (hb : b ∈ Icc L P) :
    (∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2) = 1 := by
  have cf : Continuous (fun t => ‖ev 0 h t‖ ^ 2) := (ev_cont a.1 a.2.1 0).norm.pow 2
  have he : (∫ t in b..P, ‖ev 0 h t‖ ^ 2) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hb.2] at ht
    simp [z t ⟨hb.1.trans ht.1.le, ht.2⟩]
  have r := integral_add_adjacent_intervals (cf.intervalIntegrable (μ := volume) 0 b) (cf.intervalIntegrable b P)
  rw [he, add_zero] at r
  exact r.trans a.2.2.2.1

omit [FiniteDimensional ℝ V] in
private lemma stretch_rep {h : ℝ → V} (a : adm 0 h) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧
      en g = c * (∫ t in (0 : ℝ)..(P / c), ‖h t‖ ^ 2) ∧
      ∀ t ∈ Icc 0 P, ev 0 g t = c • ev 0 h (t / c) := by
  let w := fun t => h (t / c)
  have iw : IntervalIntegrable w volume 0 P := by
    simpa only [w, zero_mul, zero_div, div_inv_eq_mul, div_mul_cancel₀ _ hc.ne', ← div_eq_inv_mul]
      using (full_int a.1 a.2.1 0 (P / c)).comp_mul_left (c := c⁻¹)
  have sw : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume 0 P := by
    simpa only [w, zero_mul, zero_div, div_inv_eq_mul, div_mul_cancel₀ _ hc.ne', ← div_eq_inv_mul]
      using (full_sq a.1 a.2.1 0 (P / c)).comp_mul_left (c := c⁻¹)
  have mw : MemLp w 2 μ :=
    (memLp_two_iff_integrable_sq_norm iw.1.aestronglyMeasurable).mpr sw.1
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mw.toLp w)
  have gw : g =ᵐ[μ] w := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mw.coeFn_toLp
  refine ⟨g, pg, mg, ?_, fun t ht => ?_⟩
  · have e : en g = en w := by rw [← L2_norm mg, eq, L2_norm]
    rw [e, en]
    have aux := integral_comp_div (a := (0 : ℝ)) (b := P) (fun t => ‖h t‖ ^ 2) hc.ne'
    rw [zero_div, smul_eq_mul] at aux
    exact aux
  · have et : g =ᵐ[volume.restrict (Ioc 0 t)] w :=
      gw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    rw [ev, ev, zero_add, zero_add, integral_of_le ht.1, MeasureTheory.integral_congr_ae et,
      ← integral_of_le ht.1]
    unfold w
    rw [integral_comp_div _ hc.ne', zero_div]

/-- Any unused length could be removed, and the remaining arc expanded to a full period. -/
private lemma saturated {h : ℝ → V} (m : minimal 0 h) {L : ℝ}
    (hl : 0 < L) (hp : L ≤ P) (nz : ∀ t ∈ Ioo 0 L, ev 0 h t ≠ 0)
    (z : ∀ t ∈ Icc L P, ev 0 h t = 0) :
    ‖∫ s in (0 : ℝ)..L, sg (ev 0 h s)‖ = P - L := by
  obtain ⟨a, pos, _, hm⟩ := m
  have le := (loop_arc (ev_cont a.1 a.2.1 0) hl hp nz z).mp a.2.2.2.2
  apply le.antisymm
  by_contra! hs
  let M := ‖∫ s in (0 : ℝ)..L, sg (ev 0 h s)‖
  have mn : 0 ≤ M := norm_nonneg _
  change M < P - L at hs
  let c := P / (L + M)
  have gt : 1 < c := (one_lt_div (by linarith)).mpr (by linarith)
  have hc : 0 < c := zero_lt_one.trans gt
  have eq : c * (L + M) = P := div_mul_cancel₀ _ (by linarith)
  have ht : c * L ≤ P := by nlinarith
  have hb : P / c ∈ Icc L P :=
    ⟨(le_div_iff₀' hc).mpr ht, (div_le_self pp.le gt.le)⟩
  obtain ⟨g, pg, mg, eg, e⟩ := stretch_rep a hc
  have zg : (∫ t in (0 : ℝ)..P, g t) = 0 := by
    simpa only [ev, zero_add] using (e P (right_mem_Icc.mpr pp.le)).trans
      (by rw [z _ hb, smul_zero])
  have cf := ev_cont pg mg (0 : V)
  have ng (t) (ht0 : t ∈ Ioo 0 (c * L)) : ev 0 g t ≠ 0 := by
    rw [e t ⟨ht0.1.le, ht0.2.le.trans ht⟩]
    exact smul_ne_zero hc.ne' (nz _ ⟨div_pos ht0.1 hc, (div_lt_iff₀' hc).mpr ht0.2⟩)
  have z' (t) (ht0 : t ∈ Icc (c * L) P) : ev 0 g t = 0 := by
    rw [e t ⟨(mul_pos hc hl).le.trans ht0.1, ht0.2⟩, z _ ⟨(le_div_iff₀' hc).mpr ht0.1,
      (div_le_div_of_nonneg_right ht0.2 hc.le).trans hb.2⟩, smul_zero]
  have lg : loop (ev 0 g) := by
    apply (loop_arc cf (mul_pos hc hl) ht ng z').mpr
    have i : (∫ s in (0 : ℝ)..(c * L), sg (ev 0 g s)) =
        ∫ s in (0 : ℝ)..(c * L), sg (ev 0 h (s / c)) := by
      apply intervalIntegral.integral_congr
      intro t ht'
      rw [uIcc_of_le (mul_pos hc hl).le] at ht'
      simp only [e t ⟨ht'.1, ht'.2.trans ht⟩, sg_smul _ hc]
    rw [i, integral_comp_div (fun t => sg (ev 0 h t)) hc.ne', zero_div,
      mul_div_cancel_left₀ _ hc.ne', norm_smul, Real.norm_of_nonneg hc.le]
    change c * M ≤ P - c * L
    linarith
  have massg : en (ev 0 g) = c ^ 2 * c := by
    have j : en (ev 0 g) = c ^ 2 * en (fun t => ev 0 h (t / c)) := by
      rw [← en_smul]
      apply intervalIntegral.integral_congr
      intro t ht'
      rw [uIcc_of_le pp.le] at ht'
      simp only [e t ht']
    rw [j, en, integral_comp_div (fun t => ‖ev 0 h t‖ ^ 2) hc.ne', zero_div,
      mass_until a z hb, smul_eq_mul, mul_one]
  obtain ⟨q', h', a', he⟩ := normalize pg mg zg lg (by rw [massg]; positivity)
  have hi : (∫ t in (0 : ℝ)..(P / c), ‖h t‖ ^ 2) ≤ en h :=
    intervalIntegral.integral_mono_interval le_rfl (hl.le.trans hb.1) hb.2
      (ae_of_all _ fun _ => sq_nonneg _) (full_sq a.1 a.2.1 _ _)
  apply (hm q' h' a').not_gt
  rw [he, massg, eg, div_lt_iff₀ (by positivity)]
  have hsq : 1 < c ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hi hc.le).trans_lt
    (by nlinarith [mul_lt_mul_of_pos_right hsq (mul_pos pos hc)])

private def arcData (F : ℝ → V) (L : ℝ) :=
  π < L ∧ L ≤ P ∧ (∀ t ∈ Ioo 0 L, F t ≠ 0) ∧
    ((L = P ∧ (∀ t, F t ≠ 0) ∧ ∫ t in (0 : ℝ)..P, sg (F t) = 0) ∨
     (F 0 = 0 ∧ (∀ s ∈ Icc L P, F s = 0) ∧ ‖∫ t in (0 : ℝ)..L, sg (F t)‖ = P - L))

private lemma extremal {q : V} {h : ℝ → V} (m : minimal q h) :
    ∃ (r : V) (g : ℝ → V) (L : ℝ), minimal r g ∧ arcData (ev r g) L := by
  obtain ⟨r, g, L, mg, hl, hp, nz, ha | ⟨h0, z⟩⟩ := dichotomy m
  · exact ⟨r, g, L, mg, hl, hp, nz, Or.inl ha⟩
  · have hr : r = 0 := by simpa [ev] using h0
    subst r
    exact ⟨0, g, L, mg, hl, hp, nz, Or.inr
      ⟨h0, z, saturated mg (pi_pos.trans hl) hp nz z⟩⟩

omit [FiniteDimensional ℝ V] in
private lemma sg_unit {v : V} (h : v ≠ 0) : ‖sg v‖ = 1 := by
  rw [sg, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma arc_not_const {F : ℝ → V} {L : ℝ} (a : arcData F L)
    (v : V) (hv : ∀ t ∈ Ioo 0 L, sg (F t) = v) : False := by
  have pl := pi_pos.trans a.1
  have he : ‖∫ t in (0 : ℝ)..L, sg (F t)‖ = P - L := by
    rcases a.2.2.2 with ⟨rfl, _, h⟩ | ⟨_, _, h⟩
    · rw [h, norm_zero, sub_self]
    · exact h
  have hm : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have hu : ‖v‖ = 1 := (congrArg norm (hv (L / 2) hm)).symm.trans (sg_unit (a.2.2.1 _ hm))
  have eq : (∫ t in (0 : ℝ)..L, sg (F t)) = ∫ _ in (0 : ℝ)..L, v := by
    apply integral_congr_uIoo
    rw [uIoo_of_le pl.le]
    exact fun t ht => hv t ht
  rw [eq, intervalIntegral.integral_const, sub_zero, norm_smul, hu, mul_one,
    Real.norm_of_nonneg pl.le] at he
  unfold P at he
  linarith [a.1]

private def force (u v : V) := ‖v‖⁻¹ • (u - inner ℝ (sg v) u • sg v)

private lemma arc_nondegenerate {F : ℝ → V} {L : ℝ} (a : arcData F L)
    (cf : Continuous F) {u : V} (hu : u ≠ 0) :
    ∃ t ∈ Ioo 0 L, force u (F t) ≠ 0 := by
  by_contra! h
  let f := fun t => inner ℝ (sg (F t)) u
  have eq (t) (ht : t ∈ Ioo 0 L) : u = f t • sg (F t) :=
    sub_eq_zero.mp ((smul_eq_zero.mp (h t ht)).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr (a.2.2.1 _ ht))))
  have abs_f (t) (ht : t ∈ Ioo 0 L) : |f t| = ‖u‖ := by
    have hh := congrArg norm (eq t ht)
    rw [norm_smul, sg_unit (a.2.2.1 _ ht), mul_one, Real.norm_eq_abs] at hh
    exact hh.symm
  have ct : ContinuousOn f (Ioo 0 L) :=
    ((cf.norm.continuousOn.inv₀ fun t ht => norm_ne_zero_iff.mpr (a.2.2.1 t ht)).smul
      cf.continuousOn).inner continuousOn_const
  have nf (t) (ht : t ∈ Ioo 0 L) : f t ≠ 0 :=
    abs_pos.mp ((norm_pos_iff.mpr hu).trans_eq (abs_f t ht).symm)
  have pl := pi_pos.trans a.1
  have hm : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  apply arc_not_const a (sg (F (L / 2)))
  intro t ht
  have e : f t = f (L / 2) := by
    rcases (abs_eq_abs.mp ((abs_f t ht).trans (abs_f _ hm).symm)) with e | e
    · exact e
    exfalso
    rcases lt_or_gt_of_ne (nf t ht) with hneg | hpos
    · obtain ⟨s, hs, hz⟩ := isPreconnected_Ioo.intermediate_value ht hm ct
        (show (0 : ℝ) ∈ Icc (f t) (f (L / 2)) from ⟨hneg.le, by linarith⟩)
      exact nf s hs hz
    · obtain ⟨s, hs, hz⟩ := isPreconnected_Ioo.intermediate_value hm ht ct
        (show (0 : ℝ) ∈ Icc (f (L / 2)) (f t) from ⟨by linarith, hpos.le⟩)
      exact nf s hs hz
  apply smul_right_injective V (nf t ht)
  change f t • sg (F t) = f t • sg (F (L / 2))
  rw [← eq t ht, e, ← eq _ hm]

omit [FiniteDimensional ℝ V] in
private lemma harmonic {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hn : s.Nonempty) {F G : ℝ → V} {w : ℝ} (hw : 0 < w)
    (d : ∀ t ∈ s, HasDerivAt F (G t) t ∧ HasDerivAt G (-(w ^ 2) • F t) t) :
    ∃ A B : V, ∀ t ∈ s, F t = cos (w * t) • A + sin (w * t) • B := by
  let X := fun t => cos (w * t) • F t - sin (w * t) • (w⁻¹ • G t)
  let Y := fun t => sin (w * t) • F t + cos (w * t) • (w⁻¹ • G t)
  have dz (t) (ht : t ∈ s) : HasDerivAt X 0 t ∧ HasDerivAt Y 0 t := by
    obtain ⟨df, dg⟩ := d t ht
    have dw : HasDerivAt (fun t => w * t) w t := by
      simpa using (hasDerivAt_id' t).const_mul w
    have de : HasDerivAt (fun t => w⁻¹ • G t) (-w • F t) t := by
      have h := dg.const_smul w⁻¹
      rw [smul_smul, show w⁻¹ * -(w ^ 2) = -w by field_simp] at h
      exact h
    constructor
    · have h := (dw.cos.smul df).sub (dw.sin.smul de)
      convert h using 1 <;> try rfl
      simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
      module
    · have h := (dw.sin.smul df).add (dw.cos.smul de)
      convert h using 1 <;> try rfl
      simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
      module
  obtain ⟨r, hr⟩ := hn
  refine ⟨X r, Y r, fun t ht => ?_⟩
  have tx := hs.is_const_of_deriv_eq_zero hc
    (fun u hu => (dz u hu).1.differentiableAt.differentiableWithinAt)
    (fun _ hu => (dz _ hu).1.deriv) hr ht
  have ty := hs.is_const_of_deriv_eq_zero hc
    (fun u hu => (dz u hu).2.differentiableAt.differentiableWithinAt)
    (fun _ hu => (dz _ hu).2.deriv) hr ht
  rw [tx, ty]
  unfold X Y
  calc
    F t = (sin (w * t) ^ 2 + cos (w * t) ^ 2) • F t := by
      rw [Real.sin_sq_add_cos_sq, one_smul]
    _ = _ := by module

private lemma no_free {F G : ℝ → V} {L w : ℝ} (a : arcData F L) (cf : Continuous F)
    (pf : Periodic F P) (hw : 0 < w) (hlt : w < 1)
    (d : ∀ t, (t ∈ Ioo 0 L ∨ ∀ s, F s ≠ 0) → HasDerivAt F (G t) t ∧
      HasDerivAt G (-(w ^ 2) • F t) t) : False := by
  rcases a.2.2.2 with ⟨_, hn, _⟩ | ⟨hz, _, _⟩
  · obtain ⟨A, B, eq⟩ := harmonic isOpen_univ isPreconnected_univ univ_nonempty hw
      (fun t _ => d t (Or.inr hn))
    have e0 : F 0 = A := by simpa using eq 0 (mem_univ _)
    have ep : F P = A := by simpa using (pf 0).trans e0
    have em : F (-P) = A := by simpa [e0] using (pf (-P)).symm
    have h : (2 * cos (w * P) - 2) • A = 0 := by
      have h1 := eq P (mem_univ _)
      have h2 := eq (-P) (mem_univ _)
      rw [ep] at h1
      rw [em, mul_neg, cos_neg, sin_neg] at h2
      calc
        _ = (cos (w * P) • A + sin (w * P) • B) +
            (cos (w * P) • A + -sin (w * P) • B) - (A + A) := by module
        _ = 0 := by rw [← h1, ← h2, sub_self]
    have ht : 0 < w * P := mul_pos hw pp
    have hi : w * P < P := by nlinarith [pp]
    have hn' : A ≠ 0 := e0 ▸ hn 0
    have c1 : cos (w * P) = 1 := by linarith [(smul_eq_zero.mp h).resolve_right hn']
    exact ht.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by change -P < w * P; linarith [pp]) hi).mp c1)
  · have pl := pi_pos.trans a.1
    obtain ⟨A, B, eq⟩ := harmonic isOpen_Ioo isPreconnected_Ioo (nonempty_Ioo.mpr pl) hw
      (fun t ht => d t (Or.inl ht))
    have e : EqOn F (fun t => cos (w * t) • A + sin (w * t) • B) (Ioo 0 L) :=
      fun t ht => eq t ht
    have e' := e.closure cf (by fun_prop)
    rw [closure_Ioo pl.ne] at e'
    have hA : A = 0 := by simpa [hz] using (e' (left_mem_Icc.mpr pl.le)).symm
    have eB (t) (ht : t ∈ Ioo 0 L) : F t = sin (w * t) • B := by
      simpa [hA] using eq t ht
    have t0 : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
    have bn : B ≠ 0 := by
      intro h
      exact a.2.2.1 _ t0 (by rw [eB _ t0, h, smul_zero])
    obtain ⟨t, ht, hf⟩ := arc_nondegenerate a cf bn
    apply hf
    have ne : sin (w * t) ≠ 0 := by
      intro h
      exact a.2.2.1 _ ht (by rw [eB _ ht, h, zero_smul])
    rw [force, eB t ht]
    have eqB : inner ℝ (sg (sin (w * t) • B)) B • sg (sin (w * t) • B) = B := by
      rw [sg, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs]
      have nb := norm_ne_zero_iff.mpr bn
      have ab := abs_ne_zero.mpr ne
      rw [show (|sin (w * t)| * ‖B‖)⁻¹ * (sin (w * t) * ‖B‖ ^ 2) *
          (|sin (w * t)| * ‖B‖)⁻¹ * sin (w * t) = 1 by
            field_simp
            nlinarith [sq_abs (sin (w * t))], one_smul]
    rw [eqB, sub_self, smul_zero]

/-- Integrated Euler equation for a triangular test function supported on [a,b]. -/
private def tentEq (F H : ℝ → V) (a x b : ℝ) :=
  (b - x) • (F x - F a) - (x - a) • (F b - F x) =
    -((b - x) • (∫ t in a..x, (t - a) • H t) + (x - a) • (∫ t in x..b, (b - t) • H t))

/- Differentiating the Green kernel recovers both classical derivatives.
    This step does not assume an a priori derivative of F. -/
private lemma green {F H : ℝ → V} {a b : ℝ} (ch : ContinuousOn H (Icc a b))
    (e : ∀ x ∈ Ioo a b, tentEq F H a x b) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt F (deriv F x) x ∧ HasDerivAt (deriv F) (H x) x := by
  let A := fun t => (t - a) • H t
  let B := fun t => (b - t) • H t
  let X := fun t => ∫ u in a..t, A u
  let Y := fun t => ∫ u in t..b, B u
  let D := fun t => (b - a)⁻¹ • (F b - F a + X t - Y t)
  let K := fun t => (b - a)⁻¹ •
    ((b - t) • F a + (t - a) • F b - ((b - t) • X t + (t - a) • Y t))
  have ca : ContinuousOn A (Icc a b) := (continuousOn_id.sub continuousOn_const).smul ch
  have cb : ContinuousOn B (Icc a b) := (continuousOn_const.sub continuousOn_id).smul ch
  have ab : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  have dx (t) (ht : t ∈ Ioo a b) : HasDerivAt X (A t) t :=
    integral_hasDerivAt_right ((ca.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((ca.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
      (ca.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have dy (t) (ht : t ∈ Ioo a b) : HasDerivAt Y (-B t) t :=
    integral_hasDerivAt_left ((cb.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2.le)
      ((cb.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
      (cb.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have ef (t) (ht : t ∈ Ioo a b) : F t = K t := by
    have et : (b - t) • (F t - F a) - (t - a) • (F b - F t) =
        -((b - t) • X t + (t - a) • Y t) := e t ht
    apply smul_right_injective V ab.ne'
    change (b - a) • F t = (b - a) • K t
    rw [show (b - a) • K t =
        (b - t) • F a + (t - a) • F b - ((b - t) • X t + (t - a) • Y t) from
      smul_inv_smul₀ ab.ne' _, sub_eq_add_neg _ ((b - t) • X t + (t - a) • Y t), ← et]
    module
  have df (t) (ht : t ∈ Ioo a b) : HasDerivAt F (D t) t := by
    have l := (hasDerivAt_id' t).const_sub b
    have r := (hasDerivAt_id' t).sub_const a
    have dk := (((l.smul_const (F a)).add (r.smul_const (F b))).sub
      ((l.smul (dx t ht)).add (r.smul (dy t ht)))).const_smul (b - a)⁻¹
    have K' : HasDerivAt K (D t) t := by
      convert dk using 1 <;> try rfl
      unfold D A B
      module
    exact K'.congr_of_eventuallyEq (isOpen_Ioo.eventually_mem ht |>.mono fun _ h => ef _ h)
  refine ⟨(df x hx).differentiableAt.hasDerivAt, ?_⟩
  have dd : HasDerivAt D (H x) x := by
    have h := (((dx x hx).const_add (F b - F a)).sub (dy x hx)).const_smul (b - a)⁻¹
    convert h using 1 <;> try rfl
    change H x = (b - a)⁻¹ • ((x - a) • H x - -((b - x) • H x))
    rw [sub_neg_eq_add, ← add_smul, show x - a + (b - x) = b - a by ring,
      inv_smul_smul₀ ab.ne']
  exact dd.congr_of_eventuallyEq (isOpen_Ioo.eventually_mem hx |>.mono fun _ h => (df _ h).deriv)

private def rhs (c : ℝ) (u : V) (F : ℝ → V) (s : ℝ) :=
  -(c • F s) - force u (F s)


section Variation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private lemma tube {n : Set (E × ℝ)} (hn : IsOpen n)
    (hc : ∀ t ∈ Icc 0 P, ((0 : E), t) ∈ n) :
    ∃ r > (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : E) r, ∀ t ∈ Icc 0 P, (z, t) ∈ n := by
  obtain ⟨u, v, ou, _, zu, tv, sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : E))) (isCompact_Icc (a := 0) (b := P)) hn
      (by rintro ⟨z,t⟩ ⟨hz, ht⟩; change z = 0 at hz; subst z; exact hc t ht)
  obtain ⟨r, hr, hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ou.mem_nhds (zu (mem_singleton _)))
  exact ⟨r, hr, fun _ h _ h' => sub ⟨hu h, tv h'⟩⟩

private lemma strict_integral {f : E → ℝ → V} {d : E → ℝ → E →L[ℝ] V}
    (hi : ∀ z, Integrable (f z) μ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ Metric.closedBall 0 r, ∀ t ∈ Icc 0 P,
      HasFDerivAt (fun x => f x t) (d z t) z ∧
        ContinuousAt (fun p : E × ℝ => d p.1 p.2) (z, t)) :
    HasStrictFDerivAt (fun z => ∫ t in (0 : ℝ)..P, f z t)
      (∫ t in (0 : ℝ)..P, d 0 t) 0 := by
  let K := Metric.closedBall (0 : E) r
  have hK : K ∈ 𝓝 (0 : E) := Metric.closedBall_mem_nhds _ hr
  have h0 : (0 : E) ∈ K := mem_of_mem_nhds hK
  have cd : ContinuousOn (fun p : E × ℝ => d p.1 p.2) (K ×ˢ Icc 0 P) :=
    fun p hp => (hd p.1 hp.1 p.2 hp.2).2.continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) r).prod isCompact_Icc).exists_bound_of_continuousOn cd
  have md (z : E) (hz : z ∈ K) : AEStronglyMeasurable (d z) (volume.restrict (uIoc 0 P)) := by
    rw [uIoc_of_le pp.le]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    intro t ht
    exact ((hd z hz t (Ioc_subset_Icc_self ht)).2.comp
      (show ContinuousAt (fun u => (z, u)) t from (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have inc {t : ℝ} (ht : t ∈ uIoc 0 P) : t ∈ Icc 0 P := by
    rw [uIoc_of_le pp.le] at ht
    exact Ioc_subset_Icc_self ht
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (f' := fun z => ∫ t in (0 : ℝ)..P, d z t) ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with z hz
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => C) (s := K) (mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
      Metric.ball_subset_closedBall) ?_ ?_ (md z (Metric.ball_subset_closedBall hz)) ?_
      intervalIntegrable_const ?_
    · rw [uIoc_of_le pp.le]
      exact Eventually.of_forall fun x => (hi x).aestronglyMeasurable
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (hi z)
    · exact ae_of_all _ fun t ht x hx => hC (x,t) ⟨hx, inc ht⟩
    · exact ae_of_all _ fun t ht x hx => (hd x hx t (inc ht)).1
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C) (eventually_of_mem hK md) ?_ intervalIntegrable_const ?_
    · exact eventually_of_mem hK fun z hz => ae_of_all _ fun t ht => hC (z,t) ⟨hz, inc ht⟩
    · apply ae_of_all
      intro t ht
      have h : Tendsto (fun z : E => (z,t)) (𝓝 0) (𝓝 (0,t)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      exact (hd 0 h0 t (inc ht)).2.tendsto.comp h

omit [FiniteDimensional ℝ V] in
private lemma sg_smooth {v : V} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 sg v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

omit [FiniteDimensional ℝ V] in
private lemma sg_d {v : V} (hv : v ≠ 0) (u : V) :
    fderiv ℝ sg v u = force u v := by
  let p := fun t : ℝ => v + t • u
  have h0 : p 0 = v := by simp [p]
  have hp : HasDerivAt p u 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add v
  have hs : HasDerivAt (fun t => sg (p t)) (fderiv ℝ sg v u) 0 := by
    have hd := ((sg_smooth (show p 0 ≠ 0 by rwa [h0])).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [comp_def, h0] using hd.comp_hasDerivAt 0 hp
  have nv := norm_ne_zero_iff.mpr hv
  have hn : HasDerivAt (fun t => ‖p t‖) (inner ℝ v u / ‖v‖) 0 := by
    have h := hp.norm_sq.sqrt (by rw [h0]; positivity)
    simp only [Real.sqrt_sq (norm_nonneg _), h0] at h
    convert h using 1
    field_simp
  have he := hs.unique ((hn.inv (by simpa only [h0] using nv)).smul hp)
  rw [he, Pi.inv_apply, h0, force, sg, real_inner_smul_left, smul_sub, smul_smul, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

private def delta (F : ℝ → V) (A : ℝ → E →L[ℝ] V) (z : E) (t : ℝ) :=
  (fderiv ℝ sg (F t + A t z)).comp (A t)

private lemma variation_sg {F : ℝ → V} {A : ℝ → E →L[ℝ] V}
    (cf : Continuous F) (ca : Continuous A) (supp : ∀ t ∈ Icc 0 P, F t = 0 → A =ᶠ[𝓝 t] 0) :
    HasStrictFDerivAt (fun z => ∫ t in (0 : ℝ)..P, sg (F t + A t z))
      (∫ t in (0 : ℝ)..P, delta F A 0 t) 0 := by
  let T := fun p : E × ℝ => F p.2 + A p.2 p.1
  have ct : Continuous T := (cf.comp continuous_snd).add
    ((ca.comp continuous_snd).clm_apply continuous_fst)
  let U := {p : E × ℝ | T p ≠ 0} ∪ (Prod.snd ⁻¹' interior {t | A t = 0})
  have ho : IsOpen U := (isOpen_ne_fun ct continuous_const).union
    (isOpen_interior.preimage continuous_snd)
  have h0 (t) (ht : t ∈ Icc 0 P) : ((0 : E), t) ∈ U := by
    by_cases h : F t = 0
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (supp t ht h))
    · exact Or.inl (show T (0,t) ≠ 0 by simpa [T])
  obtain ⟨r, hr, hu⟩ := tube ho h0
  refine strict_integral (d := delta F A)
    (fun z => sg_int (cf.add (ca.clm_apply continuous_const))) hr ?_
  intro z hz t ht
  rcases hu z hz t ht with h | h
  · have hs := sg_smooth (show F t + A t z ≠ 0 from h)
    let g : E → V := fun x => F t + A t x
    have hg : HasFDerivAt g (A t) z := (A t).hasFDerivAt.const_add (F t)
    have hs' : HasFDerivAt sg (fderiv ℝ sg (g z)) (g z) :=
      (hs.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hs'.comp z hg
    refine ⟨hcomp, ?_⟩
    change ContDiffAt ℝ 1 sg (T (z,t)) at hs
    exact ((hs.continuousAt_fderiv one_ne_zero).comp ct.continuousAt).clm_comp
      (ca.comp continuous_snd).continuousAt
  · have ha : ∀ᶠ x in 𝓝 t, A x = 0 := mem_interior_iff_mem_nhds.mp h
    constructor
    · simp only [delta, ha.self_of_nhds, zero_apply, add_zero,
        ContinuousLinearMap.comp_zero]
      exact hasFDerivAt_const _ _
    · apply (continuousAt_const (y := (0 : E →L[ℝ] V))).congr
      filter_upwards [continuous_snd.continuousAt.eventually ha] with p hp
      simp [delta, hp]
end Variation

section FirstVariation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ V] in
private lemma strict_energy {h : ℝ → V} (mh : MemLp h 2 μ) {B : ℝ → E →L[ℝ] V}
    (mb : ∀ z : E, MemLp (fun t => B t z) 2 μ) :
    ∃ J : E →L[ℝ] ℝ, HasStrictFDerivAt (fun z => en (fun t => h t + B t z)) J 0 ∧
      ∀ z, J z = 2 * ∫ t in (0 : ℝ)..P, inner ℝ (h t) (B t z) := by
  let M : E →ₗ[ℝ] Lp V 2 μ := {
    toFun := fun z => (mb z).toLp _
    map_add' := by
      intro z w
      apply Lp.ext
      filter_upwards [(mb (z + w)).coeFn_toLp,
        Lp.coeFn_add ((mb z).toLp _) ((mb w).toLp _),
        (mb z).coeFn_toLp, (mb w).coeFn_toLp] with t h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4, map_add]
    map_smul' := by
      intro c z
      apply Lp.ext
      filter_upwards [(mb (c • z)).coeFn_toLp, Lp.coeFn_smul c ((mb z).toLp _),
        (mb z).coeFn_toLp] with t h1 h2 h3
      rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul] }
  let T := M.toContinuousLinearMap
  let H := mh.toLp h
  have eq : (fun z => en (fun t => h t + B t z)) = fun z => ‖H + T z‖ ^ 2 := by
    ext1 z
    have m : MemLp (fun t => h t + B t z) 2 μ := mh.add (mb z)
    rw [← L2_norm m]
    have hh : m.toLp _ = H + T z := by
      apply Lp.ext
      filter_upwards [m.coeFn_toLp, Lp.coeFn_add H (T z), mh.coeFn_toLp, (mb z).coeFn_toLp]
        with t ht ht' hu hv
      rw [ht, ht', Pi.add_apply]
      exact (congrArg₂ (· + ·) hu hv).symm
    rw [hh]
  rw [eq]
  have hd := ((T.hasFDerivAt (x := 0)).const_add H).norm_sq
  have cd : ContDiffAt ℝ 1 (fun z => ‖H + T z‖ ^ 2) 0 :=
    (contDiffAt_const.add T.contDiff.contDiffAt).norm_sq ℝ
  have sd := cd.hasStrictFDerivAt one_ne_zero
  rw [hd.fderiv] at sd
  refine ⟨_, sd, fun z => ?_⟩
  simp only [map_zero, add_zero, two_smul, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← two_mul]
  rw [L2.inner_def, integral_of_le pp.le]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [mh.coeFn_toLp, (mb z).coeFn_toLp] with t hu hv
  exact congrArg₂ (inner ℝ) hu hv

private def allowed (F X Y : ℝ → V) :=
  Continuous X ∧ MemLp Y 2 μ ∧
    (∀ t ∈ Icc 0 P, X t = ev (X 0) Y t) ∧ X P = X 0 ∧
    ∀ t ∈ Icc 0 P, F t = 0 → X =ᶠ[𝓝 t] 0

private def meanDir (F : ℝ → V) := ∫ t in (0 : ℝ)..P, sg (F t)

private lemma min_test {q : V} {h X Y : ℝ → V} (m : minimal q h)
    (a : allowed (ev q h) X Y) (hm : ‖meanDir (ev q h + X)‖ ≤ ‖meanDir (ev q h)‖) :
    en h * en (ev q h + X) ≤ en (h + Y) := by
  have mh := m.1.2.1.add a.2.1
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mh.toLp (h + Y))
  have ge : g =ᵐ[μ] h + Y := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mh.coeFn_toLp
  let r := q + X 0
  have ef (t : ℝ) (ht : t ∈ Icc 0 P) : ev r g t = (ev q h + X) t := by
    have et : g =ᵐ[volume.restrict (Ioc 0 t)] h + Y :=
      ge.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    have iy : IntegrableOn Y (Ioc 0 P) := a.2.1.integrable (by norm_num)
    have it : IntervalIntegrable Y volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (iy.mono_set (Ioc_subset_Ioc le_rfl ht.2))
    rw [ev, integral_of_le ht.1, MeasureTheory.integral_congr_ae et, ← integral_of_le ht.1,
      Pi.add_apply, a.2.2.1 t ht, ev, ev]
    simp only [Pi.add_apply, intervalIntegral.integral_add (full_int m.1.1 m.1.2.1 _ _) it, r]
    abel
  have ze : (∫ t in (0 : ℝ)..P, g t) = 0 := by
    have z := ef P (right_mem_Icc.mpr pp.le)
    rw [ev, Pi.add_apply, a.2.2.2.1, ev, m.1.2.2.1, add_zero] at z
    exact add_left_cancel (show r + (∫ t in (0 : ℝ)..P, g t) = r + 0 by rw [add_zero]; exact z)
  have lg : loop (ev r g) := by
    have cf := ev_cont m.1.1 m.1.2.1 q
    have cg := ev_cont pg mg r
    apply (loop_criterion cg).mpr
    have ll := (loop_criterion cf).mp m.1.2.2.2.2
    have me : (∫ t in (0 : ℝ)..P, sg (ev r g t)) = meanDir (ev q h + X) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le pp.le]
      exact fun t ht => congrArg sg (ef t ht)
    rw [me]
    refine (hm.trans ll).trans ?_
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    have h' := Ioc_subset_Icc_self ht
    intro hz k
    have z : ev q h t = 0 := not_not.mp hz
    exact k (by rw [ef t h', Pi.add_apply, z, (a.2.2.2.2 t h' z).self_of_nhds]; simp)
  have ee : en g = en (h + Y) := by rw [← L2_norm mg, eq, L2_norm]
  have em : en (ev r g) = en (ev q h + X) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pp.le]
    intro t ht
    simp only [ef t ht]
  rw [← ee, ← em]
  rcases (en_nonneg (ev r g)).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact en_nonneg _
  obtain ⟨v, k, ak, ek⟩ := normalize pg mg ze lg hp
  exact (le_div_iff₀ hp).mp ((m.2.2.2 v k ak).trans_eq ek)

private lemma common_normal {ι : Type} (D : ι → V) (J : ι → ℝ)
    (h : ∀ s : Finset ι, ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧
      ∀ i ∈ s, inner ℝ u (D i) + c * J i = 0) :
    ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ i, inner ℝ u (D i) + c * J i = 0 := by
  let T := fun i => {p : V × ℝ | inner ℝ p.1 (D i) + p.2 * J i = 0}
  have ht (i : ι) : IsClosed (T i) :=
    isClosed_eq ((continuous_fst.inner continuous_const).add
      (continuous_snd.mul continuous_const)) continuous_const
  have hh (s : Finset ι) :
      (Metric.sphere (0 : V × ℝ) 1 ∩ ⋂ i ∈ s, T i).Nonempty := by
    obtain ⟨u, c, hn, e⟩ := h s
    let r := ‖(u,c)‖⁻¹
    refine ⟨r • (u,c), ?_, mem_iInter₂.mpr fun i hi => ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, show ‖r‖ = r by
        exact Real.norm_of_nonneg (by unfold r; positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
    · change inner ℝ (r • u) (D i) + r * c * J i = 0
      rw [real_inner_smul_left]
      linear_combination r * e i hi
  obtain ⟨⟨u, c⟩, hnorm, he⟩ := (isCompact_sphere (0 : V × ℝ) 1).inter_iInter_nonempty T ht hh
  refine ⟨u, c, ?_, fun i => mem_iInter.mp he i⟩
  intro h0
  rw [h0] at hnorm
  simp at hnorm

private def rate (F X : ℝ → V) := ∫ t in (0 : ℝ)..P, fderiv ℝ sg (F t) (X t)

private def cost (F h X Y : ℝ → V) :=
  (∫ t in (0 : ℝ)..P, inner ℝ (h t) (Y t)) -
    en h * ∫ t in (0 : ℝ)..P, inner ℝ (F t) (X t)

private lemma families {q : V} {h : ℝ → V} (m : minimal q h)
    {A B : ℝ → E →L[ℝ] V} (ca : Continuous A)
    (hs : ∀ t ∈ Icc 0 P, ev q h t = 0 → A =ᶠ[𝓝 t] 0)
    (ha : ∀ z, allowed (ev q h) (fun t => A t z) (fun t => B t z)) :
    ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ z, inner ℝ u (rate (ev q h) (fun t => A t z)) +
      c * cost (ev q h) h (fun t => A t z) (fun t => B t z) = 0 := by
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  have cm (g : ℝ → V) (cg : Continuous g) : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq_norm cg.aestronglyMeasurable).mpr
      ((cg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  obtain ⟨J, dJ, eJ⟩ := strict_energy (B := B) m.1.2.1 (fun z => (ha z).2.1)
  obtain ⟨K, dK, eK⟩ := strict_energy (B := A) (cm F cf) (fun z => cm _ (ha z).1)
  let f := fun z => ∫ t in (0 : ℝ)..P, sg (F t + A t z)
  let j := fun z => en (fun t => h t + B t z) - en h * en (fun t => F t + A t z)
  have jm : IsLocalExtrOn j {z | f z = f 0} 0 := by
    left
    apply IsMinOn.localize
    intro z hz
    change j 0 ≤ j z
    have he : ‖meanDir (F + (fun t => A t z))‖ ≤ ‖meanDir F‖ := by
      change ‖f z‖ ≤ ‖meanDir F‖
      rw [show f z = f 0 from hz]
      simp [f, meanDir]
    have ej : en F = 1 := m.1.2.2.2.1
    have e0 : j 0 = 0 := by simp [j, ej]
    rw [e0]
    exact sub_nonneg.mpr (min_test m (ha z) he)
  obtain ⟨Λ, d, ne, rel⟩ := jm.exists_linear_map_of_hasStrictFDerivAt
    (variation_sg cf ca hs) (dJ.sub (dK.const_mul (en h)))
  obtain ⟨u, eu⟩ := (InnerProductSpace.toDual ℝ V).surjective Λ.toContinuousLinearMap
  have eΛ (x : V) : Λ x = inner ℝ u x := by
    exact (congrArg (fun l : StrongDual ℝ V => l x) eu).symm
  refine ⟨u, 2 * d, ?_, fun z => ?_⟩
  · intro h0
    have hu : u = 0 := congrArg Prod.fst h0
    have hd : 2 * d = 0 := congrArg Prod.snd h0
    have hΛ : Λ = 0 := by ext x; simp [eΛ, hu]
    exact ne (Prod.ext hΛ (by change d = 0; linarith))
  · have ci : ContinuousOn (delta F A 0) (Icc 0 P) := by
      intro t ht
      by_cases h0 : F t = 0
      · apply ContinuousAt.continuousWithinAt
        apply (continuousAt_const (y := (0 : E →L[ℝ] V))).congr
        filter_upwards [hs t ht h0] with s hs'
        simp [delta, hs']
      · unfold delta
        simp only [map_zero, add_zero]
        exact (((sg_smooth h0).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_comp
          ca.continuousAt |>.continuousWithinAt
    have rr := rel z
    rw [eΛ, ContinuousLinearMap.intervalIntegral_apply (ci.intervalIntegrable_of_Icc pp.le)] at rr
    simp only [delta, map_zero, add_zero, ContinuousLinearMap.comp_apply, sub_apply,
      smul_apply, smul_eq_mul, eJ, eK] at rr
    unfold cost rate
    unfold F at rr
    linarith

omit [FiniteDimensional ℝ V] in
private lemma sum_test {ι : Type} [Fintype ι] {F : ℝ → V} {X Y : ι → ℝ → V}
    (a : ∀ i, allowed F (X i) (Y i)) (z : ι → ℝ) :
    allowed F (fun t => ∑ i, z i • X i t) (fun t => ∑ i, z i • Y i t) := by
  have mi (i) : MemLp (fun t => z i • Y i t) 2 μ := (a i).2.1.const_smul _
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.smul (a i).1,
    memLp_finsetSum _ (fun i _ => mi i), ?_, ?_, ?_⟩
  · intro t ht
    have ii (i) : IntervalIntegrable (fun s => z i • Y i s) volume 0 t := by
      have ih : IntegrableOn (fun s => z i • Y i s) (Ioc 0 P) := (mi i).integrable (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (ih.mono_set (Ioc_subset_Ioc le_rfl ht.2))
    rw [ev, intervalIntegral.integral_finsetSum (fun i _ => ii i), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_smul, ← smul_add]
    exact congrArg (z i • ·) ((a i).2.2.1 _ ht)
  · exact Finset.sum_congr rfl fun i _ => congrArg (z i • ·) (a i).2.2.2.1
  · intro t ht hz
    filter_upwards [eventually_all.mpr (fun i => (a i).2.2.2.2 t ht hz)] with s hs
    simp [hs]

private lemma simultaneous {q : V} {h : ℝ → V} (m : minimal q h) :
    ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ X Y, allowed (ev q h) X Y →
      inner ℝ u (rate (ev q h) X) + c * cost (ev q h) h X Y = 0 := by
  classical
  let F := ev q h
  let I := {p : (ℝ → V) × (ℝ → V) // allowed F p.1 p.2}
  let D : I → V := fun i => rate F i.val.1
  let J : I → ℝ := fun i => cost F h i.val.1 i.val.2
  suffices h' : ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ i, inner ℝ u (D i) + c * J i = 0 by
    obtain ⟨u,c,ne,rel⟩ := h'
    exact ⟨u,c,ne, fun X Y ha => rel ⟨(X,Y), ha⟩⟩
  apply common_normal
  intro s
  let X := fun i : s => i.val.val.1
  let Y := fun i : s => i.val.val.2
  have a (i : s) : allowed F (X i) (Y i) := i.val.property
  let L := fun i : s => (ContinuousLinearMap.proj (R := ℝ) i : (s → ℝ) →L[ℝ] ℝ)
  let S := fun (Z : s → ℝ → V) (t : ℝ) => ∑ i, (L i).smulRight (Z i t)
  have es (Z : s → ℝ → V) (z : s → ℝ) (t : ℝ) :
      S Z t z = ∑ i, z i • Z i t := by
    unfold S
    rw [sum_apply]
    rfl
  have ca : Continuous (S X) := by
    apply continuous_finsetSum
    intro i _
    have ci := (a i).1
    exact ((ContinuousLinearMap.smulRightL ℝ (s → ℝ) V) (L i)).continuous.comp ci
  have ha (t) (ht : t ∈ Icc 0 P) (hz : F t = 0) : S X =ᶠ[𝓝 t] 0 := by
    filter_upwards [eventually_all.mpr (fun i => (a i).2.2.2.2 t ht hz)] with r hr
    ext1 z
    simp [es, hr]
  obtain ⟨u,c,ne,rel⟩ := families (A := S X) (B := S Y) m ca ha
    (fun z => by simp only [es]; exact sum_test a z)
  refine ⟨u,c,ne, fun i hi => ?_⟩
  let j : s := ⟨i,hi⟩
  have e (Z : s → ℝ → V) : (fun t => S Z t (Pi.single j 1)) = Z j := by
    ext1 t
    rw [es, Finset.sum_eq_single j]
    · simp
    · intro k _ hne
      simp [hne]
    · simp
  have r := rel (Pi.single j 1)
  rw [e X, e Y] at r
  exact r

end FirstVariation

private def pulse (a b : ℝ) (v : V) := (Ioc a b).indicator (fun _ => v)
private def jump (a x b : ℝ) (v : V) :=
  pulse a x ((b - x) • v) - pulse x b ((x - a) • v)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma pulse_mem (a b : ℝ) (v : V) : MemLp (pulse a b v) 2 μ :=
  (memLp_const v).indicator measurableSet_Ioc

private lemma pulse_int {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (v : V)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, pulse a b v s) = max (min t b - a) 0 • v := by
  unfold pulse
  rw [integral_of_le ht, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc,
    max_eq_right ha, setIntegral_const, Real.volume_real_Ioc]

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma on_part {g : ℝ → V} (mg : MemLp g 2 μ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P) : IntervalIntegrable g volume a b := by
  have ig : IntegrableOn g (Ioc 0 P) := mg.integrable (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (ig.mono_set (Ioc_subset_Ioc ha hb))

private lemma hat_formula {a x b : ℝ} (ha : 0 ≤ a) (hx : a < x) (hb : x < b)
    (_bp : b ≤ P) (v : V) {t : ℝ} (ht : t ∈ Icc 0 P) :
    ev 0 (jump a x b v) t = (max (min t x - a) 0 * (b - x) -
      max (min t b - x) 0 * (x - a)) • v := by
  rw [ev, zero_add, jump]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (on_part (pulse_mem _ _ _) le_rfl ht.1 ht.2)
      (on_part (pulse_mem _ _ _) le_rfl ht.1 ht.2), pulse_int ha hx.le _ ht.1,
    pulse_int (ha.trans hx.le) hb.le _ ht.1, smul_smul, smul_smul, sub_smul]

private lemma hat {a x b : ℝ} (ha : 0 < a) (hx : a < x) (hb : x < b)
    (bp : b < P) {F : ℝ → V} (nz : ∀ t ∈ Icc a b, F t ≠ 0) (v : V) :
    ∃ X : ℝ → V, allowed F X (jump a x b v) ∧
      (∀ t ∈ Icc 0 a, X t = 0) ∧
      (∀ t ∈ Icc a x, X t = (b - x) • (t - a) • v) ∧
      (∀ t ∈ Icc x b, X t = (x - a) • (b - t) • v) ∧
      (∀ t ∈ Icc b P, X t = 0) := by
  let X := fun t : ℝ => (max (min t x - a) 0 * (b - x) -
    max (min t b - x) 0 * (x - a)) • v
  have hz (t) (ht : t ≤ a) : X t = 0 := by
    simp [X, min_eq_left (ht.trans hx.le), min_eq_left (ht.trans (hx.trans hb).le),
      max_eq_right (sub_nonpos.mpr ht), max_eq_right (sub_nonpos.mpr (ht.trans hx.le))]
  have he (t) (ht : b ≤ t) : X t = 0 := by
    simp only [X, min_eq_right (hb.le.trans ht), min_eq_right ht,
      max_eq_left (sub_nonneg.mpr hx.le), max_eq_left (sub_nonneg.mpr hb.le)]
    rw [mul_comm, sub_self, zero_smul]
  refine ⟨X, ⟨by unfold X; fun_prop, (pulse_mem _ _ _).sub (pulse_mem _ _ _),
    ?_, (he _ bp.le).trans (hz _ ha.le).symm, ?_⟩, fun _ h => hz _ h.2,
    ?_, ?_, fun _ h => he _ h.1⟩
  · intro t ht
    rw [hz _ ha.le, hat_formula ha.le hx hb bp.le _ ht]
  · intro t _ h
    rcases lt_or_ge t a with h' | h'
    · filter_upwards [gt_mem_nhds h'] with s hs
      exact hz s (le_of_lt hs)
    · have h'' : b < t := lt_of_not_ge fun hbt => nz t ⟨h', hbt⟩ h
      filter_upwards [lt_mem_nhds h''] with s hs
      exact he s (le_of_lt hs)
  · intro t ht
    simp only [X, min_eq_left ht.2, min_eq_left (ht.2.trans hb.le),
      max_eq_left (sub_nonneg.mpr ht.1), max_eq_right (sub_nonpos.mpr ht.2)]
    module
  · intro t ht
    simp only [X, min_eq_right ht.1, min_eq_left ht.2, max_eq_left (sub_nonneg.mpr hx.le),
      max_eq_left (sub_nonneg.mpr ht.1)]
    module

private lemma pulse_pair {q : V} {h : ℝ → V} (a : adm q h) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ P) (w : V) :
    (∫ r in (0 : ℝ)..P, inner ℝ (h r) (pulse s t w r)) =
      inner ℝ w (ev q h t - ev q h s) := by
  have eq : (fun r => inner ℝ (h r) (pulse s t w r)) =
      (Ioc s t).indicator (fun r => inner ℝ w (h r)) := by
    ext1 r
    by_cases hr : r ∈ Ioc s t <;> simp [pulse, hr, real_inner_comm (h r)]
  rw [eq, integral_of_le pp.le, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc,
    max_eq_right hs, min_eq_right ht, ← integral_of_le hst]
  have e : ev q h t - ev q h s = ∫ r in s..t, h r := by
    rw [ev, ev, ← integral_add_adjacent_intervals (full_int a.1 a.2.1 0 s)
      (full_int a.1 a.2.1 s t)]
    abel
  rw [e]
  exact (innerSL ℝ w).intervalIntegral_comp_comm (full_int a.1 a.2.1 _ _)

private lemma jump_pair {q : V} {h : ℝ → V} (a : adm q h)
    {l x b : ℝ} (hl : 0 ≤ l) (hx : l < x) (hb : x < b) (bp : b ≤ P) (v : V) :
    (∫ r in (0 : ℝ)..P, inner ℝ (h r) (jump l x b v r)) =
      inner ℝ v ((b - x) • (ev q h x - ev q h l) - (x - l) • (ev q h b - ev q h x)) := by
  have ip (s t : ℝ) (w : V) :
      IntervalIntegrable (fun r => inner ℝ (h r) (pulse s t w r)) volume 0 P := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le]
    have eq : (fun r => inner ℝ (h r) (pulse s t w r)) =
        (Ioc s t).indicator (fun r => inner ℝ (h r) w) := by
      ext1 r
      by_cases hr : r ∈ Ioc s t <;> simp [pulse, hr]
    rw [eq]
    exact ((a.2.1.integrable (by norm_num)).inner_const w).indicator measurableSet_Ioc
  simp only [jump, Pi.sub_apply, inner_sub_right]
  rw [intervalIntegral.integral_sub (ip _ _ _) (ip _ _ _),
    pulse_pair a hl hx.le (hb.le.trans bp), pulse_pair a (hl.trans hx.le) hb.le bp,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]

private def source (F : ℝ → V) (u : V) (c k : ℝ) (t : ℝ) :=
  force u (F t) - (c * k) • F t

omit [FiniteDimensional ℝ V] in
private lemma source_cont {F : ℝ → V} {S : Set ℝ} (cf : Continuous F)
    (nz : ∀ t ∈ S, F t ≠ 0) (u : V) (c k : ℝ) : ContinuousOn (source F u c k) S := by
  have ci : ContinuousOn (fun t => ‖F t‖⁻¹) S :=
    cf.norm.continuousOn.inv₀ fun s hs => norm_ne_zero_iff.mpr (nz s hs)
  have cs := ci.smul cf.continuousOn
  exact (ci.smul (continuousOn_const.sub ((cs.inner continuousOn_const).smul cs))).sub
    (continuousOn_const.smul cf.continuousOn)

omit [FiniteDimensional ℝ V] in
private lemma force_adj (u v w : V) : inner ℝ u (force w v) = inner ℝ (force u v) w := by
  simp only [force, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (sg v) u]
  ring

private lemma source_pair {F h X Y : ℝ → V} (cf : Continuous F) (a : allowed F X Y)
    (u : V) (c : ℝ) :
    (∫ t in (0 : ℝ)..P, inner ℝ (source F u c (en h) t) (X t)) =
      inner ℝ u (rate F X) - c * en h * (∫ t in (0 : ℝ)..P, inner ℝ (F t) (X t)) ∧
    IntervalIntegrable (fun t => inner ℝ (source F u c (en h) t) (X t)) volume 0 P := by
  let D := fun t => fderiv ℝ sg (F t) (X t)
  have ci : ContinuousOn D (Icc 0 P) := by
    intro t ht
    by_cases hn : F t = 0
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : V))).congr
      filter_upwards [a.2.2.2.2 t ht hn] with s hs
      simp [D, hs]
    · exact (((sg_smooth hn).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_apply
        a.1.continuousAt |>.continuousWithinAt
  have eq : EqOn (fun t => inner ℝ (source F u c (en h) t) (X t))
      (fun t => inner ℝ u (D t) - c * en h * inner ℝ (F t) (X t)) (Icc 0 P) := by
    intro t ht'
    dsimp only
    rw [source, inner_sub_left, real_inner_smul_left]
    by_cases ht : F t = 0
    · unfold D
      rw [(a.2.2.2.2 t ht' ht).self_of_nhds]
      simp
    · rw [show D t = force (X t) (F t) from sg_d ht _, force_adj]
  have i1 : IntervalIntegrable (fun t => inner ℝ u (D t)) volume 0 P :=
    (continuousOn_const.inner ci).intervalIntegrable_of_Icc pp.le
  have i2 : IntervalIntegrable (fun t => c * en h * inner ℝ (F t) (X t)) volume 0 P :=
    (continuous_const.mul (cf.inner a.1)).intervalIntegrable _ _
  refine ⟨?_, (i1.sub i2).congr_uIoo ?_⟩
  swap
  · rw [uIoo_of_le pp.le]
    exact eq.symm.mono Ioo_subset_Icc_self
  have e' := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := P)
    (show EqOn _ _ (uIcc 0 P) from (uIcc_of_le pp.le).symm ▸ eq)
  rw [e']
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
  exact congrArg (· - _) ((innerSL ℝ u).intervalIntegral_comp_comm (ci.intervalIntegrable_of_Icc pp.le))

private lemma hat_pair {l x b : ℝ} (hl : 0 < l) (hx : l < x) (hb : x < b)
    (bp : b < P) {H X : ℝ → V} (ch : ContinuousOn H (Icc l b))
    (hi : IntervalIntegrable (fun t => inner ℝ (H t) (X t)) volume 0 P) {v : V}
    (z1 : ∀ t ∈ Icc 0 l, X t = 0)
    (left : ∀ t ∈ Icc l x, X t = (b - x) • (t - l) • v)
    (right : ∀ t ∈ Icc x b, X t = (x - l) • (b - t) • v)
    (z2 : ∀ t ∈ Icc b P, X t = 0) :
    (∫ t in (0 : ℝ)..P, inner ℝ (H t) (X t)) =
      inner ℝ v ((b - x) • (∫ t in l..x, (t - l) • H t) +
        (x - l) • (∫ t in x..b, (b - t) • H t)) := by
  let f := fun t => inner ℝ (H t) (X t)
  have part {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ P) :
      IntervalIntegrable f volume r s := hi.mono_set
        (by rw [uIcc_of_le hrs, uIcc_of_le pp.le]; exact Icc_subset_Icc hr hs)
  have z {r s : ℝ} (hrs : r ≤ s) (hz : ∀ t ∈ Icc r s, X t = 0) : (∫ t in r..s, f t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hrs] at ht
    simp [f, hz t (Ioc_subset_Icc_self ht)]
  have side {r s c : ℝ} {w : ℝ → ℝ} (cw : Continuous w) (hrs : r ≤ s)
      (sub : Icc r s ⊆ Icc l b) (eq : ∀ t ∈ Icc r s, X t = c • w t • v) :
      (∫ t in r..s, f t) = inner ℝ v (c • ∫ t in r..s, w t • H t) := by
    have it : IntervalIntegrable (fun t => w t • H t) volume r s :=
      (cw.continuousOn.smul (ch.mono sub)).intervalIntegrable_of_Icc hrs
    rw [real_inner_smul_right, ← innerSL_apply_apply,
      ← (innerSL ℝ v).intervalIntegral_comp_comm it, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hrs]
    intro t ht
    simp only [f, eq t ht, real_inner_smul_right, innerSL_apply_apply, real_inner_comm v]
  have xb := hx.trans hb
  have xp := hb.trans bp
  have lp := hx.trans xp
  have xp' := hl.trans hx
  change (∫ t in (0 : ℝ)..P, f t) = _
  rw [← integral_add_adjacent_intervals (part le_rfl hl.le lp.le) (part hl.le lp.le le_rfl),
    ← integral_add_adjacent_intervals (part hl.le hx.le xp.le) (part xp'.le xp.le le_rfl),
    ← integral_add_adjacent_intervals (part xp'.le hb.le bp.le)
      (part (hl.trans xb).le bp.le le_rfl), z hl.le z1, z bp.le z2, zero_add, add_zero,
    side (continuous_id.sub continuous_const) hx.le (Icc_subset_Icc le_rfl hb.le) left,
    side (continuous_const.sub continuous_id) hb.le (Icc_subset_Icc hx.le le_rfl) right,
    inner_add_right]
  rfl

private lemma weak_tent {q : V} {h : ℝ → V} (a : adm q h) {u : V} {c : ℝ}
    (rel : ∀ X Y, allowed (ev q h) X Y →
      inner ℝ u (rate (ev q h) X) + c * cost (ev q h) h X Y = 0)
    {l b : ℝ} (hl : 0 < l) (bp : b < P) (nz : ∀ t ∈ Icc l b, ev q h t ≠ 0)
    (x : ℝ) (hx : x ∈ Ioo l b) :
    tentEq (fun t => c • ev q h t) (source (ev q h) u c (en h)) l x b := by
  apply ext_inner_left ℝ
  intro v
  obtain ⟨X, ax, z1, left, right, z2⟩ := hat hl hx.1 hx.2 bp nz v
  have cf := ev_cont a.1 a.2.1 q
  have ch := source_cont cf nz u c (en h)
  obtain ⟨eq, hi⟩ := source_pair (h := h) cf ax u c
  have f := hat_pair hl hx.1 hx.2 bp ch hi z1 left right z2
  have r := rel X _ ax
  rw [cost, jump_pair a hl.le hx.1 hx.2 bp.le] at r
  simp only [inner_sub_right, real_inner_smul_right] at r
  rw [f] at eq
  rw [inner_neg_right]
  simp only [inner_sub_right, real_inner_smul_right]
  linarith

private lemma inside_scaled {q u : V} {h : ℝ → V} (a : adm q h) {c : ℝ}
    (rel : ∀ X Y, allowed (ev q h) X Y →
      inner ℝ u (rate (ev q h) X) + c * cost (ev q h) h X Y = 0)
    {L : ℝ} (hp : L ≤ P) (nz : ∀ t ∈ Ioo 0 L, ev q h t ≠ 0) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    HasDerivAt (fun t => c • ev q h t) (deriv (fun t => c • ev q h t) x) x ∧
    HasDerivAt (deriv (fun t => c • ev q h t)) (source (ev q h) u c (en h) x) x := by
  obtain ⟨l, hl, hlx⟩ := exists_between hx.1
  obtain ⟨b, hxb, hb⟩ := exists_between hx.2
  have nn (t) (ht : t ∈ Icc l b) := nz t ⟨hl.trans_le ht.1, ht.2.trans_lt hb⟩
  exact green (source_cont (ev_cont a.1 a.2.1 q) nn u c (en h))
    (weak_tent a rel hl (hb.trans_le hp) nn) ⟨hlx, hxb⟩

private def critical (q : V) (h : ℝ → V) (u : V) :=
  ∀ X Y, allowed (ev q h) X Y → cost (ev q h) h X Y = inner ℝ u (rate (ev q h) X)

private lemma regular_multiplier {q : V} {h : ℝ → V} (m : minimal q h)
    {L : ℝ} (a : arcData (ev q h) L) : ∃ u, critical q h u := by
  obtain ⟨u,c,ne,rel⟩ := simultaneous m
  have cn : c ≠ 0 := by
    intro hc
    subst c
    have un : u ≠ 0 := fun hu => ne (by simp [hu])
    obtain ⟨t, ht, hne⟩ := arc_nondegenerate a (ev_cont m.1.1 m.1.2.1 _) un
    have dd := (inside_scaled m.1 rel a.2.1 a.2.2.1 t ht).2
    simp only [zero_smul, deriv_const', source, zero_mul, sub_zero] at dd
    exact hne (dd.unique (hasDerivAt_const _ _))
  refine ⟨(-c⁻¹) • u, fun X Y ha => ?_⟩
  rw [real_inner_smul_left]
  have r := rel X Y ha
  field_simp
  linarith

private def classicalAt (F : ℝ → V) (k : ℝ) (u : V) (t : ℝ) :=
  HasDerivAt F (deriv F t) t ∧ HasDerivAt (deriv F) (rhs k u F t) t

private lemma inside {q u : V} {h : ℝ → V} (a : adm q h) (cr : critical q h u)
    {L : ℝ} (hp : L ≤ P) (nz : ∀ t ∈ Ioo 0 L, ev q h t ≠ 0) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    classicalAt (ev q h) (en h) u x := by
  have rel (X Y) (ha : allowed (ev q h) X Y) :
      inner ℝ (-u) (rate (ev q h) X) + 1 * cost (ev q h) h X Y = 0 := by
    rw [inner_neg_left, cr X Y ha, one_mul, neg_add_cancel]
  have e : source (ev q h) (-u) 1 (en h) x = rhs (en h) u (ev q h) x := by
    simp only [source, rhs, force, inner_neg_right, one_mul, neg_smul, smul_sub, smul_neg]
    module
  simpa only [classicalAt, one_smul, e] using inside_scaled a rel hp nz x hx

omit [FiniteDimensional ℝ V] in
private lemma rhs_cont {F : ℝ → V} (cf : Continuous F) (n : ∀ t, F t ≠ 0)
    (k : ℝ) (u : V) : Continuous (rhs k u F) := by
  have ci := cf.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (n t))
  have cs := ci.smul cf
  exact (continuous_const.smul cf).neg.sub
    (ci.smul (continuous_const.sub ((cs.inner continuous_const).smul cs)))

omit [FiniteDimensional ℝ V] in
private lemma unshift_d {f : ℝ → V} {d t : ℝ} {v : V}
    (a : HasDerivAt (fun x => f (d + x)) v (t - d)) : HasDerivAt f v t := by
  simpa only [Function.comp_def, add_sub_cancel, one_smul] using
    a.scomp t ((hasDerivAt_id' t).sub_const d)

omit [FiniteDimensional ℝ V] in
private lemma unshift_ode {F : ℝ → V} {k d t : ℝ} {u : V}
    (a : classicalAt (fun x => F (d + x)) k u (t - d)) : classicalAt F k u t := by
  have e : deriv (fun x => F (d + x)) = fun x => deriv F (d + x) :=
    funext (deriv_comp_const_add _ _)
  unfold classicalAt rhs at a
  rw [e] at a
  simp only [add_sub_cancel] at a
  exact ⟨unshift_d a.1, unshift_d a.2⟩

private lemma local_regular {q : V} {h : ℝ → V} (m : minimal q h)
    (n : ∀ s, ev q h s ≠ 0) (t : ℝ) :
    ∃ u, ∀ᶠ x in 𝓝 t, classicalAt (ev q h) (en h) u x := by
  let d := t - π
  let g := fun x => h (d + x)
  let r := ev q h d
  have ms : minimal r g := shift_min m d
  have e : ev r g = fun x => ev q h (d + x) := ev_shift m.1 d
  have nn (s) : ev r g s ≠ 0 := by rw [e]; exact n _
  have arc : arcData (ev r g) P := by
    refine ⟨by unfold P; linarith [Real.pi_pos], le_rfl, fun s _ => nn s, Or.inl ⟨rfl, nn, ?_⟩⟩
    obtain ⟨u, _, _, gu, zu⟩ := ms.1.2.2.2.2
    rw [integral_of_le pp.le] at zu ⊢
    refine (MeasureTheory.integral_congr_ae ?_).trans zu
    filter_upwards [gu] with s hs
    exact (hs (nn s)).symm
  obtain ⟨u, cu⟩ := regular_multiplier ms arc
  refine ⟨u, ?_⟩
  have ho : t - d ∈ Ioo 0 P := by
    unfold d P
    constructor <;> linarith [pi_pos]
  have ht : Tendsto (fun x => x - d) (𝓝 t) (𝓝 (t - d)) :=
    (continuous_id.sub continuous_const).continuousAt
  filter_upwards [ht.eventually (isOpen_Ioo.eventually_mem ho)] with x hx
  have hr := inside ms.1 cu le_rfl arc.2.2.1 (x - d) hx
  have ee : en g = en h := shift_integral (m.1.1.comp (fun v => ‖v‖ ^ 2)) d
  rw [ee, e] at hr
  exact unshift_ode hr

private lemma global_regular {q u : V} {h : ℝ → V} (m : minimal q h)
    (n : ∀ s, ev q h s ≠ 0) (cr : critical q h u) :
    ∀ t, classicalAt (ev q h) (en h) u t := by
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  have d1 : Differentiable ℝ F := by
    intro t
    obtain ⟨v, hv⟩ := local_regular m n t
    exact hv.self_of_nhds.1.differentiableAt
  have d2 : Differentiable ℝ (deriv F) := by
    intro t
    obtain ⟨v, hv⟩ := local_regular m n t
    exact hv.self_of_nhds.2.differentiableAt
  have c2 : Continuous (deriv (deriv F)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨v, hv⟩ := local_regular m n t
    apply (rhs_cont cf n (en h) v).continuousAt.congr
    exact hv.mono fun _ hx => hx.2.deriv.symm
  have eq : EqOn (deriv (deriv F)) (rhs (en h) u F) (Ioo 0 P) :=
    fun x hx => (inside m.1 cr le_rfl (fun s _ => n s) x hx).2.deriv
  have ee := eq.closure c2 (rhs_cont cf n (en h) u)
  rw [closure_Ioo pp.ne] at ee
  have pf : Periodic F P := ev_per m.1
  have pe := per_deriv (per_deriv pf d1) d2
  intro t
  refine ⟨(d1 t).hasDerivAt, ?_⟩
  suffices e : deriv (deriv F) t = rhs (en h) u F t by
    rw [← show deriv (deriv (ev q h)) t = rhs (en h) u (ev q h) t from e]
    exact (d2 t).hasDerivAt
  have per : Periodic (fun s => (F s, deriv (deriv F) s)) P :=
    fun s => Prod.ext (pf s) (pe s)
  obtain ⟨x, hx, he⟩ := per.exists_mem_Ico₀ pp t
  have e1 : F t = F x := congrArg Prod.fst he
  have e2 : deriv (deriv F) t = deriv (deriv F) x := congrArg Prod.snd he
  rw [e2, ee (Ico_subset_Icc_self hx)]
  simp only [rhs, e1]

omit [FiniteDimensional ℝ V] in
private lemma allowed_smul {F X Y : ℝ → V} (a : allowed F X Y) (c : ℝ) :
    allowed F (c • X) (c • Y) := by
  refine ⟨continuous_const.smul a.1, a.2.1.const_smul c, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Pi.smul_apply, ev, intervalIntegral.integral_smul]
    rw [a.2.2.1 t ht, ev, smul_add]
  · simp only [Pi.smul_apply, a.2.2.2.1]
  · intro t ht hz
    filter_upwards [a.2.2.2.2 t ht hz] with s hs
    simp [hs]

omit [FiniteDimensional ℝ V] in
private lemma allowed_add {F X Y X' Y' : ℝ → V} (a : allowed F X Y) (b : allowed F X' Y') :
    allowed F (X + X') (Y + Y') := by
  refine ⟨a.1.add b.1, a.2.1.add b.2.1, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Pi.add_apply, ev]
    rw [intervalIntegral.integral_add (on_part a.2.1 le_rfl ht.1 ht.2)
      (on_part b.2.1 le_rfl ht.1 ht.2), a.2.2.1 t ht, b.2.2.1 t ht, ev, ev]
    abel
  · simp only [Pi.add_apply, a.2.2.2.1, b.2.2.2.1]
  · intro t ht hz
    filter_upwards [a.2.2.2.2 t ht hz, b.2.2.2.2 t ht hz] with s hs hs'
    simp [hs, hs']

omit [FiniteDimensional ℝ V] in
private lemma rate_int {F X Y : ℝ → V} (cf : Continuous F) (a : allowed F X Y) :
    IntervalIntegrable (fun t => fderiv ℝ sg (F t) (X t)) volume 0 P := by
  apply ContinuousOn.intervalIntegrable_of_Icc pp.le
  intro t ht
  by_cases hn : F t = 0
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : V))).congr
    filter_upwards [a.2.2.2.2 t ht hn] with s hs
    simp [hs]
  · exact (((sg_smooth hn).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_apply
      a.1.continuousAt |>.continuousWithinAt

private lemma rate_onto {q : V} {h : ℝ → V} {L : ℝ} (m : minimal q h)
    (a : arcData (ev q h) L) (v : V) : ∃ X Y, allowed (ev q h) X Y ∧ rate (ev q h) X = v := by
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  let S : Submodule ℝ V := {
    carrier := {w | ∃ X Y, allowed F X Y ∧ rate F X = w}
    zero_mem' := by
      refine ⟨0, 0, ⟨continuous_zero, MemLp.zero, ?_, rfl, fun _ _ _ => .rfl⟩, ?_⟩
      · intro t _
        simp [ev]
      · simp [rate]
    add_mem' := by
      rintro _ _ ⟨X,Y,a,rfl⟩ ⟨Z,W,b,rfl⟩
      refine ⟨_, _, allowed_add a b, ?_⟩
      simp only [rate, Pi.add_apply, map_add]
      exact intervalIntegral.integral_add (rate_int cf a) (rate_int cf b)
    smul_mem' := by
      rintro c _ ⟨X,Y,a,rfl⟩
      refine ⟨_, _, allowed_smul a c, ?_⟩
      simp only [rate, Pi.smul_apply, map_smul, intervalIntegral.integral_smul] }
  suffices S = ⊤ from show v ∈ S by rw [this]; exact Submodule.mem_top
  by_contra hs
  have hn : Sᗮ ≠ ⊥ := fun h => hs (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨u, hu, un⟩ : ∃ u ∈ Sᗮ, u ≠ (0 : V) := by
    by_contra! hz
    exact hn ((Submodule.eq_bot_iff _).mpr hz)
  have rel (X Y) (ha : allowed F X Y) :
      inner ℝ u (rate F X) + 0 * cost F h X Y = 0 := by
    rw [zero_mul, add_zero, real_inner_comm]
    exact (Submodule.mem_orthogonal S u).mp hu _ ⟨X, Y, ha, rfl⟩
  obtain ⟨t,ht,hne⟩ := arc_nondegenerate a cf un
  have dd := (inside_scaled m.1 rel a.2.1 a.2.2.1 t ht).2
  simp only [zero_smul, deriv_const', source, zero_mul, sub_zero] at dd
  exact hne (dd.unique (hasDerivAt_const _ _))

private lemma rate_deriv {F X Y : ℝ → V} (cf : Continuous F) (a : allowed F X Y) :
    HasDerivAt (fun s : ℝ => meanDir (F + s • X)) (rate F X) 0 := by
  let A := fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (X t)
  have ca : Continuous A := ((ContinuousLinearMap.smulRightL ℝ ℝ V) 1).continuous.comp a.1
  have hs (t) (ht : t ∈ Icc 0 P) (hz : F t = 0) : A =ᶠ[𝓝 t] 0 := by
    filter_upwards [a.2.2.2.2 t ht hz] with u hu
    simp [A, hu]
  have sd := (variation_sg cf ca hs).hasFDerivAt.hasDerivAt
  have ci : ContinuousOn (delta F A 0) (Icc 0 P) := by
    intro t ht
    by_cases h0 : F t = 0
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ →L[ℝ] V))).congr
      filter_upwards [hs t ht h0] with s hs'
      simp [delta, hs']
    · unfold delta
      simp only [map_zero, add_zero]
      exact (((sg_smooth h0).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_comp
        ca.continuousAt |>.continuousWithinAt
  rw [ContinuousLinearMap.intervalIntegral_apply (ci.intervalIntegrable_of_Icc pp.le)] at sd
  simpa only [A, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, delta,
    ContinuousLinearMap.comp_apply, zero_smul, add_zero, one_smul, meanDir, rate,
    Pi.add_apply, Pi.smul_apply] using sd

omit [FiniteDimensional ℝ V] in
private lemma energy_deriv {h Y : ℝ → V} (mh : MemLp h 2 μ) (my : MemLp Y 2 μ) :
    HasDerivAt (fun t : ℝ => en (h + t • Y)) (2 * ∫ x in (0 : ℝ)..P, inner ℝ (h x) (Y x)) 0 := by
  let A := fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (Y t)
  obtain ⟨j,d,e⟩ := strict_energy (B := A) mh (fun z => my.const_smul z)
  have hd := d.hasFDerivAt.hasDerivAt
  rw [e] at hd
  change HasDerivAt (fun t : ℝ => en (fun s => h s + t • Y s)) _ _
  simpa only [A, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_smul] using hd

private lemma decrease {f : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt f D 0) (hn : D < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < f 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with t ht h
  change 0 < t at h
  change t⁻¹ * (f (0 + t) - f 0) < 0 at ht
  rw [zero_add] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (inv_nonneg.mpr h.le))

private lemma rate_sign {q u : V} {h : ℝ → V} (m : minimal q h)
    (cr : critical q h u) {L : ℝ} (a : arcData (ev q h) L) (v : V)
    (neg : inner ℝ (meanDir (ev q h)) v < 0) : 0 ≤ inner ℝ u v := by
  obtain ⟨X, Y, ax, ex⟩ := rate_onto m a v
  subst v
  by_contra! hneg
  rw [← cr X Y ax] at hneg
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  have mf : MemLp F 2 μ := (memLp_two_iff_integrable_sq_norm
    cf.aestronglyMeasurable).mpr ((cf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have mx : MemLp X 2 μ := (memLp_two_iff_integrable_sq_norm
    ax.1.aestronglyMeasurable).mpr ((ax.1.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have dm := (rate_deriv cf ax).norm_sq
  have dj := (energy_deriv m.1.2.1 ax.2.1).sub ((energy_deriv mf mx).const_mul (en h))
  have h1 := decrease dm (by simpa only [zero_smul, add_zero] using
    (mul_neg_of_pos_of_neg (show (0:ℝ) < 2 by norm_num) neg))
  have h2 := decrease dj (by unfold cost at hneg; unfold F; linarith)
  obtain ⟨t, ht, hj⟩ := (h1.and h2).exists
  simp only [zero_smul, add_zero, Pi.sub_apply, show en F = 1 from m.1.2.2.2.1,
    mul_one, sub_self] at ht hj
  have le : ‖meanDir (F + t • X)‖ ≤ ‖meanDir F‖ := by
    nlinarith [norm_nonneg (meanDir F)]
  exact (min_test m (allowed_smul ax t) le).not_gt (sub_neg.mp hj)

omit [FiniteDimensional ℝ V] in
private lemma unsign (v : V) : ‖v‖ • sg v = v := by
  by_cases h : v = 0
  · simp [h]
  · rw [sg, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

omit [FiniteDimensional ℝ V] in
private lemma opposed {M u : V} (un : u ≠ 0)
    (h : ∀ v : V, inner ℝ M v < 0 → 0 ≤ inner ℝ u v) :
    M = (-‖M‖) • sg u := by
  by_cases mn : M = 0
  · simp [mn]
  have neg (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hn : sg x + sg y ≠ 0) :
      inner ℝ x (-(sg x + sg y)) < 0 := by
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
    rw [norm_add_sq_real, sg_unit hx, sg_unit hy] at hp
    have hn' : inner ℝ (sg x) (-(sg x + sg y)) < 0 := by
      rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, sg_unit hx]
      linarith
    have hh := mul_neg_of_pos_of_neg (norm_pos_iff.mpr hx) hn'
    rwa [← real_inner_smul_left, unsign] at hh
  have z : sg M + sg u = 0 := by
    by_contra hn
    have h' := h _ (neg M u mn un hn)
    rw [add_comm] at hn h'
    exact h'.not_gt (neg u M un mn hn)
  rw [neg_smul, ← smul_neg, ← (show sg M = -sg u by exact eq_neg_of_add_eq_zero_left z), unsign]

private lemma close_direction {q u : V} {h : ℝ → V} (m : minimal q h)
    (cr : critical q h u) (un : u ≠ 0) {L : ℝ} (a : arcData (ev q h) L)
    (z : ∀ t ∈ Icc L P, ev q h t = 0) :
    (∫ t in (0 : ℝ)..L, sg (ev q h t)) = (-(P - L)) • sg u := by
  have hl := (pi_pos.trans a.1).le
  have hp := a.2.1
  have cf := ev_cont m.1.1 m.1.2.1 q
  have im : IntervalIntegrable (fun t => sg (ev q h t)) volume 0 P :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (sg_int cf)
  have il := im.mono_set (c := 0) (d := L)
    (by rw [uIcc_of_le pp.le, uIcc_of_le hl]; exact Icc_subset_Icc le_rfl hp)
  have ir := im.mono_set (c := L) (d := P)
    (by rw [uIcc_of_le pp.le, uIcc_of_le hp]; exact Icc_subset_Icc hl le_rfl)
  have ez : (∫ t in L..P, sg (ev q h t)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hp] at ht
    simp [sg, z t (Ioc_subset_Icc_self ht)]
  have h := opposed un (rate_sign m cr a)
  unfold meanDir at h
  rw [← integral_add_adjacent_intervals il ir, ez, add_zero] at h
  rcases a.2.2.2 with ⟨_, hn, _⟩ | ⟨_, _, he⟩
  · exact (hn L (z _ (left_mem_Icc.mpr hp))).elim
  · rwa [he] at h

/-- Scalar uniqueness on an open interval, in either time direction. -/
private lemma homogeneous {f g k : ℝ → ℝ} {L : ℝ} (ck : ContinuousOn k (Ioo 0 L))
    (df : ∀ t ∈ Ioo 0 L, HasDerivAt f (g t) t ∧ HasDerivAt g (k t * f t) t)
    {a : ℝ} (ha : a ∈ Ioo 0 L) (h0 : f a = 0) (h1 : g a = 0) :
    ∀ b ∈ Ioo 0 L, f b = 0 ∧ g b = 0 := by
  intro b hb
  let p := fun t : ℝ => a + (b - a) * t
  have dp (t) : HasDerivAt p (b - a) t := by
    simpa [p] using (((hasDerivAt_id' t).const_mul (b - a)).const_add a)
  have hp (t) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ Ioo 0 L := by
    unfold p
    rcases le_total a b with he | he
    · constructor <;> nlinarith [ht.1,ht.2,ha.1,ha.2,hb.1,hb.2]
    · constructor <;> nlinarith [ht.1,ht.2,ha.1,ha.2,hb.1,hb.2]
  have c : ContinuousOn (fun t => k (p t)) (Icc 0 1) :=
    ck.comp (fun t _ => (dp t).continuousAt.continuousWithinAt) (fun t ht => hp t ht)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  let W := fun t => (f (p t), g (p t))
  let D := fun t => (b - a) • (g (p t), k (p t) * f (p t))
  have dW (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt W (D t) t := by
    obtain ⟨h, h'⟩ := df _ (hp t ht)
    exact (h.prodMk h').scomp t (dp t)
  have bd (t) (ht : t ∈ Ico (0 : ℝ) 1) : ‖D t‖ ≤ ‖b - a‖ * max 1 C * ‖W t‖ := by
    unfold D
    rw [mul_assoc, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact (show ‖g (p t)‖ ≤ ‖W t‖ from norm_snd_le (W t)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · rw [norm_mul]
      exact mul_le_mul ((hC t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))
        (norm_fst_le (W t)) (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have z := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (dW t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dW t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [W, p, h0, h1]) bd 1 (right_mem_Icc.mpr zero_le_one)
  simpa [W, p, Prod.mk_eq_zero] using z

/- Reflect one arc, leaving the rest of the curve alone. -/
private def twist (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) :=
  fun t => h t + (Ioc a b).indicator (fun s => R (h s) - h s) t

omit [FiniteDimensional ℝ V] in
private lemma twist_eq (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) {t : ℝ}
    (ht : t ∈ Ioc a b) : twist R a b h t = R (h t) := by
  simp [twist, ht]

omit [FiniteDimensional ℝ V] in
private lemma twist_out (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) {t : ℝ}
    (ht : t ∉ Ioc a b) : twist R a b h t = h t := by
  simp [twist, ht]

omit [FiniteDimensional ℝ V] in
private lemma twist_norm (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) (t : ℝ) :
    ‖twist R a b h t‖ = ‖h t‖ := by
  by_cases ht : t ∈ Ioc a b
  · rw [twist_eq _ _ _ _ ht, R.norm_map]
  · rw [twist_out _ _ _ _ ht]

private lemma twist_int (R : V ≃ₗᵢ[ℝ] V) {a b t : ℝ} (ha : 0 ≤ a)
    (_hab : a ≤ b) (hb : b ≤ P) {h : ℝ → V} (ih : Integrable h μ)
    (ht : t ∈ Icc 0 P) :
    (∫ s in (0 : ℝ)..t, twist R a b h s) =
    (∫ s in (0 : ℝ)..t, h s) + (R (∫ s in a..max (min t b) a, h s) -
      ∫ s in a..max (min t b) a, h s) := by
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun s => T (h s) - h s
  have fi : Integrable f μ := (T.integrable_comp ih).sub ih
  have sub : Ioc 0 t ⊆ Ioc 0 P := Ioc_subset_Ioc le_rfl ht.2
  rw [integral_of_le ht.1, integral_of_le ht.1]
  change (∫ s in Ioc 0 t, h s + (Ioc a b).indicator f s) = _
  rw [MeasureTheory.integral_add ((show IntegrableOn h (Ioc 0 P) volume from ih).mono_set sub)
    ((show IntegrableOn ((Ioc a b).indicator f) (Ioc 0 P) volume from fi.indicator (measurableSet_Ioc (a := a) (b := b))).mono_set sub),
    setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right ha]
  rcases le_total (min t b) a with he | he
  · rw [Ioc_eq_empty_of_le he, setIntegral_empty, max_eq_right he,
      integral_same, map_zero, sub_zero]
  · have hi : IntegrableOn h (Ioc a (min t b)) :=
      (show IntegrableOn h (Ioc 0 P) volume from ih).mono_set
        (Ioc_subset_Ioc ha ((min_le_right t b).trans hb))
    rw [max_eq_left he, integral_of_le he]
    unfold f
    rw [MeasureTheory.integral_sub (T.integrable_comp hi) hi, T.integral_comp_comm hi]
    rfl

private lemma twist_ev {q : V} {h : ℝ → V} (m : adm q h) (R : V ≃ₗᵢ[ℝ] V)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P)
    (ra : R (ev q h a) = ev q h a) (rb : R (ev q h b) = ev q h b) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧ en g = en h ∧
      ∀ t ∈ Icc 0 P, ev q g t = twist R a b (ev q h) t := by
  let w := twist R a b h
  have mw : MemLp w 2 μ := by
    have ih := m.2.1.integrable (by norm_num)
    have iw : Integrable w μ := ih.add
      (((R.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp ih).sub ih).indicator
      measurableSet_Ioc)
    apply (memLp_two_iff_integrable_sq_norm iw.aestronglyMeasurable).mpr
    simp only [w, twist_norm]
    exact int_sq m.2.1
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mw.toLp w)
  have gw : g =ᵐ[μ] w := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mw.coeFn_toLp
  refine ⟨g, pg, mg, ?_, fun t ht => ?_⟩
  · rw [← L2_norm mg, eq, L2_norm]
    simp only [en, w, twist_norm]
  · have et : g =ᵐ[volume.restrict (Ioc 0 t)] w :=
      gw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    let d := max (min t b) a
    have e : (∫ r in a..d, h r) = ev q h d - ev q h a := by
      rw [ev, ev, ← integral_add_adjacent_intervals (full_int m.1 m.2.1 0 a)
        (full_int m.1 m.2.1 a d)]
      abel
    have he : ev q g t = ev q h t + (R (ev q h d) - ev q h d) := by
      rw [ev, integral_of_le ht.1, MeasureTheory.integral_congr_ae et, ← integral_of_le ht.1]
      unfold w
      rw [twist_int R ha hab.le hb (m.2.1.integrable (by norm_num)) ht]
      unfold d at e ⊢
      rw [e, map_sub, ra]
      unfold ev
      abel
    rw [he]
    by_cases h1 : t ∈ Ioc a b
    · rw [twist_eq _ _ _ _ h1, show d = t by unfold d; rw [min_eq_left h1.2, max_eq_left h1.1.le]]
      abel
    · rw [twist_out _ _ _ _ h1]
      rcases le_or_gt t a with tl | tl
      · rw [show d = a from max_eq_right ((min_le_left t b).trans tl), ra, sub_self, add_zero]
      · have tb : b ≤ t := le_of_not_ge fun h => h1 ⟨tl,h⟩
        rw [show d = b by unfold d; rw [min_eq_right tb, max_eq_left hab.le], rb, sub_self, add_zero]

private lemma twist_min {q : V} {h : ℝ → V} (m : minimal q h) (R : V ≃ₗᵢ[ℝ] V)
    {L a b : ℝ} (arc : arcData (ev q h) L) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P)
    (ra : R (ev q h a) = ev q h a) (rb : R (ev q h b) = ev q h b)
    (rc : R (∫ t in a..b, sg (ev q h t)) = ∫ t in a..b, sg (ev q h t)) :
    ∃ g : ℝ → V, minimal q g ∧ arcData (ev q g) L ∧
      ∀ t ∈ Icc 0 P, ev q g t = twist R a b (ev q h) t := by
  obtain ⟨g, pg, mg, eg, ef⟩ := twist_ev m.1 R ha hab hb ra rb
  have cf := ev_cont m.1.1 m.1.2.1 q
  have cg := ev_cont pg mg q
  have enm (t) (ht : t ∈ Icc 0 P) : ‖ev q g t‖ = ‖ev q h t‖ := by
    rw [ef _ ht, twist_norm]
  have ez (t) (ht : t ∈ Icc 0 P) : ev q g t = 0 ↔ ev q h t = 0 := by
    rw [← norm_eq_zero, enm _ ht, norm_eq_zero]
  have eq : meanDir (ev q g) = meanDir (ev q h) := by
    have e : meanDir (ev q g) = ∫ t in (0 : ℝ)..P, twist R a b (fun s => sg (ev q h s)) t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le pp.le]
      intro t ht
      simp only [ef _ ht]
      by_cases h : t ∈ Ioc a b
      · rw [twist_eq _ _ _ _ h, twist_eq _ _ _ _ h, sg, sg, R.norm_map, map_smul]
      · rw [twist_out _ _ _ _ h, twist_out _ _ _ _ h]
    rw [e, twist_int R ha hab.le hb (sg_int cf) (right_mem_Icc.mpr pp.le),
      min_eq_right hb, max_eq_left hab.le, rc, sub_self, add_zero]
    rfl
  have zg : (∫ t in (0 : ℝ)..P, g t) = 0 := by
    have z := ef P (right_mem_Icc.mpr pp.le)
    have f : twist R a b (ev q h) P = ev q h P := by
      by_cases hh : P ∈ Ioc a b
      · rw [twist_eq _ _ _ _ hh]
        rwa [le_antisymm hb hh.2] at rb
      · exact twist_out _ _ _ _ hh
    rw [f, ev, ev, m.1.2.2.1] at z
    exact add_left_cancel z
  have lg : loop (ev q g) := by
    apply (loop_criterion cg).mpr
    change ‖meanDir (ev q g)‖ ≤ _
    rw [eq]
    refine ((loop_criterion cf).mp m.1.2.2.2.2).trans ?_
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    exact fun h k => k ((ez _ (Ioc_subset_Icc_self ht)).mpr (not_not.mp h))
  have massg : en (ev q g) = 1 := by
    refine Eq.trans ?_ m.1.2.2.2.1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pp.le]
    exact fun t ht => congrArg (· ^ 2) (enm t ht)
  have ma : minimal q g := by
    refine ⟨⟨pg,mg,zg,massg,lg⟩, ?_, ?_, ?_⟩ <;> rw [eg]
    · exact m.2.1
    · exact m.2.2.1
    · exact m.2.2.2
  have nz (t) (ht : t ∈ Ioo 0 L) : ev q g t ≠ 0 :=
    mt (ez _ ⟨ht.1.le, ht.2.le.trans arc.2.1⟩).mp (arc.2.2.1 _ ht)
  refine ⟨g,ma,⟨arc.1,arc.2.1,nz,?_⟩,ef⟩
  rcases arc.2.2.2 with ⟨rfl,n,mean⟩ | ⟨h0,z,_⟩
  · refine Or.inl ⟨rfl, fun t => ?_, eq.trans mean⟩
    obtain ⟨s,hs,e⟩ := (ev_per ma.1).exists_mem_Ico₀ pp t
    rw [e]
    exact mt (ez _ (Ico_subset_Icc_self hs)).mp (n s)
  · have z' (t) (ht : t ∈ Icc L P) :=
      (ez t ⟨(pi_pos.trans arc.1).le.trans ht.1, ht.2⟩).mpr (z t ht)
    have hq : q = 0 := by simpa [ev] using h0
    subst q
    exact Or.inr ⟨by simp [ev], z', saturated ma (pi_pos.trans arc.1) arc.2.1 nz z'⟩

omit [FiniteDimensional ℝ V] in
private lemma jets {F G : ℝ → V} {l r : ℝ} (hlr : l < r) {s : ℝ} (hs : s ∈ Icc l r)
    (df : ∀ x ∈ Icc l r, HasDerivAt F (deriv F x) x)
    (dg : ∀ x ∈ Icc l r, HasDerivAt G (deriv G x) x)
    {f g : V} (ddf : HasDerivAt (deriv F) f s) (ddg : HasDerivAt (deriv G) g s)
    (T : V →L[ℝ] V) (e : ∀ t ∈ Icc l r, G t = T (F t)) :
    deriv G s = T (deriv F s) ∧ g = T f := by
  have d (x) (hx : x ∈ Icc l r) : deriv G x = T (deriv F x) := by
    have d1 : HasDerivWithinAt G (T (deriv F x)) (Icc l r) x :=
      (T.hasFDerivAt.comp_hasDerivAt x (df x hx)).hasDerivWithinAt.congr e (e x hx)
    have hd := uniqueDiffOn_Icc hlr x hx
    exact ((dg x hx).hasDerivWithinAt.derivWithin hd).symm.trans (d1.derivWithin hd)
  have d2 : HasDerivWithinAt (deriv G) (T f) (Icc l r) s :=
    (T.hasFDerivAt.comp_hasDerivAt s ddf).hasDerivWithinAt.congr d (d s hs)
  have hd := uniqueDiffOn_Icc hlr s hs
  exact ⟨d s hs, (ddg.hasDerivWithinAt.derivWithin hd).symm.trans (d2.derivWithin hd)⟩

omit [FiniteDimensional ℝ V] in
private lemma matching {F G : ℝ → V} {a b s L k k' : ℝ} {u u' : V} (R : V ≃ₗᵢ[ℝ] V)
    (df : ∀ x ∈ Ioo 0 L, classicalAt F k u x)
    (dg : ∀ x ∈ Ioo 0 L, classicalAt G k' u' x)
    (hl : L ≤ P) (hs : s ∈ Ioo 0 L) (hab : a < b) (he : s = a ∨ s = b)
    (ra : R (F a) = F a) (rb : R (F b) = F b)
    (e : ∀ t ∈ Icc 0 P, G t = twist R a b F t) :
    R (deriv F s) = deriv F s ∧ R (rhs k u F s) = rhs k u F s := by
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  have side (l r : ℝ) (h1 : 0 < l) (h2 : r < L) (h3 : l < r) (h4 : s ∈ Icc l r)
      (A : V →L[ℝ] V) (h5 : ∀ t ∈ Icc l r, twist R a b F t = A (F t)) :
      deriv G s = A (deriv F s) ∧ rhs k' u' G s = A (rhs k u F s) := by
    have sub : Icc l r ⊆ Ioo 0 L := fun _ h => ⟨h1.trans_le h.1, h.2.trans_lt h2⟩
    exact jets h3 h4 (fun t ht => (df t (sub ht)).1) (fun t ht => (dg t (sub ht)).1)
      (df s hs).2 (dg s hs).2 A (fun t ht =>
        (e t ⟨(sub ht).1.le, (sub ht).2.le.trans hl⟩).trans (h5 t ht))
  have mid (t) (ht : t ∈ Icc a b) : twist R a b F t = T (F t) := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [twist_out _ _ _ _ (show a ∉ Ioc a b by simp)]
      exact ra.symm
    · exact twist_eq _ _ _ _ ⟨h,ht.2⟩
  have out (t) (ht : t ≤ a ∨ b ≤ t) : twist R a b F t = (ContinuousLinearMap.id ℝ V) (F t) := by
    by_cases h : t ∈ Ioc a b
    · have ht' := le_antisymm h.2 (ht.resolve_left h.1.not_ge)
      rw [twist_eq _ _ _ _ h, ht']
      exact rb
    · exact twist_out _ _ _ _ h
  have pair : (deriv G s = T (deriv F s) ∧ rhs k' u' G s = T (rhs k u F s)) ∧
      (deriv G s = deriv F s ∧ rhs k' u' G s = rhs k u F s) := by
    rcases he with h | h
    · obtain ⟨l,h1,h2⟩ := exists_between hs.1
      obtain ⟨r,h3,h4⟩ := exists_between (lt_min hs.2 (h.symm ▸ hab : s < b))
      exact ⟨side s r hs.1 (lt_min_iff.mp h4).1 h3 (left_mem_Icc.mpr h3.le) T
        (fun t ht => mid t ⟨by linarith [ht.1], ht.2.trans (lt_min_iff.mp h4).2.le⟩),
        side l s h1 hs.2 h2 (right_mem_Icc.mpr h2.le) (ContinuousLinearMap.id ℝ V)
          (fun t ht => out t (Or.inl (by linarith [ht.2])))⟩
    · obtain ⟨r,h1,h2⟩ := exists_between hs.2
      obtain ⟨l,h3,h4⟩ := exists_between (max_lt hs.1 (h.symm ▸ hab : a < s))
      exact ⟨side l s (max_lt_iff.mp h3).1 hs.2 h4 (right_mem_Icc.mpr h4.le) T
        (fun t ht => mid t ⟨(max_lt_iff.mp h3).2.le.trans ht.1, by linarith [ht.2]⟩),
        side s r hs.1 h2 h1 (left_mem_Icc.mpr h1.le) (ContinuousLinearMap.id ℝ V)
          (fun t ht => out t (Or.inr (by linarith [ht.1])))⟩
  exact ⟨pair.1.1.symm.trans pair.2.1, pair.1.2.symm.trans pair.2.2⟩

omit [FiniteDimensional ℝ V] in
private lemma normal_propagate {F : ℝ → V} {u n : V} {L s k : ℝ}
    (cf : Continuous F) (nz : ∀ t ∈ Ioo 0 L, F t ≠ 0)
    (d : ∀ t ∈ Ioo 0 L, classicalAt F k u t) (hs : s ∈ Ioo 0 L)
    (h0 : inner ℝ n (F s) = 0) (h1 : inner ℝ n (deriv F s) = 0)
    (h2 : inner ℝ n (rhs k u F s) = 0) :
    inner ℝ n u = 0 ∧ ∀ t ∈ Ioo 0 L, inner ℝ n (F t) = 0 ∧ inner ℝ n (deriv F t) = 0 := by
  have nu : inner ℝ n u = 0 := by
    have hv := norm_ne_zero_iff.mpr (nz s hs)
    simp only [rhs, force, sg, inner_sub_right, inner_neg_right, real_inner_smul_right, h0,
      mul_zero, neg_zero, sub_zero, zero_sub, neg_eq_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hv)
  let C := fun t => -k + ‖F t‖⁻¹ * inner ℝ (sg (F t)) u * ‖F t‖⁻¹
  have ci : ContinuousOn (fun t => ‖F t‖⁻¹) (Ioo 0 L) :=
    cf.norm.continuousOn.inv₀ fun s h => norm_ne_zero_iff.mpr (nz s h)
  have cc : ContinuousOn C (Ioo 0 L) :=
    continuousOn_const.add ((ci.mul ((ci.smul cf.continuousOn).inner continuousOn_const)).mul ci)
  refine ⟨nu, homogeneous (f := fun t => inner ℝ n (F t)) (g := fun t => inner ℝ n (deriv F t))
    cc ?_ hs h0 h1⟩
  intro t ht
  have df := (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (d t ht).1
  have dg := (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (d t ht).2
  refine ⟨df, dg.congr_deriv ?_⟩
  simp only [innerSL_apply_apply, rhs, force, sg, inner_sub_right, inner_neg_right,
    real_inner_smul_right, nu, C]
  ring

private lemma rigid {q u n : V} {h : ℝ → V} (m : minimal q h) {L : ℝ}
    (arc : arcData (ev q h) L) (cu : critical q h u) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P)
    (hs : s ∈ Ioo 0 L) (he : s = a ∨ s = b)
    (za : inner ℝ n (ev q h a) = 0) (zb : inner ℝ n (ev q h b) = 0)
    (zc : inner ℝ n (∫ t in a..b, sg (ev q h t)) = 0) :
    inner ℝ n u = 0 ∧ ∀ t ∈ Ioo 0 L,
      inner ℝ n (ev q h t) = 0 ∧ inner ℝ n (deriv (ev q h) t) = 0 := by
  let K := (Submodule.span ℝ {n})ᗮ
  let R := K.reflection
  have fixes (w : V) : R w = w ↔ inner ℝ n w = 0 :=
    (Submodule.reflection_eq_self_iff (K := K) w).trans
      Submodule.mem_orthogonal_singleton_iff_inner_right
  have ra := (fixes _).mpr za
  have rb := (fixes _).mpr zb
  obtain ⟨g,mg,ag,e⟩ := twist_min m R arc ha hab hb ra rb ((fixes _).mpr zc)
  obtain ⟨v,cv⟩ := regular_multiplier mg ag
  have df := inside m.1 cu arc.2.1 arc.2.2.1
  have dg := inside mg.1 cv ag.2.1 ag.2.2.1
  obtain ⟨r1,r2⟩ := matching R df dg arc.2.1 hs hab he ra rb e
  have z0 : inner ℝ n (ev q h s) = 0 := by rcases he with rfl | rfl <;> assumption
  exact normal_propagate (ev_cont m.1.1 m.1.2.1 q) arc.2.2.1 df hs z0
    ((fixes _).mp r1) ((fixes _).mp r2)

/-- An integral proof of the double-tangent step, usable for any three projections.
    The scalar triple product of both tangents and the joining chord is symmetric
    in the two endpoints. Its average in one variable is a fixed linear form
    applied to the other tangent, so it vanishes for some distinct endpoints. -/
private def areaVec (e f g X Y : V) :=
  (inner ℝ f X * inner ℝ g Y - inner ℝ g X * inner ℝ f Y) • e +
  (inner ℝ g X * inner ℝ e Y - inner ℝ e X * inner ℝ g Y) • f +
  (inner ℝ e X * inner ℝ f Y - inner ℝ f X * inner ℝ e Y) • g

private lemma zero_inside {f : ℝ → ℝ} (cf : Continuous f) {a b : ℝ} (h : a < b)
    (hz : (∫ t in a..b, f t) = 0) : ∃ t ∈ Ioo a b, f t = 0 := by
  by_contra! hn
  have hp : ∃ t ∈ Ioo a b, f t ≤ 0 := by
    by_contra! hh
    exact hz.not_gt (intervalIntegral_pos_of_pos_on (cf.intervalIntegrable _ _) hh h)
  have hm : ∃ t ∈ Ioo a b, 0 ≤ f t := by
    by_contra! hh
    have hi := intervalIntegral_pos_of_pos_on (cf.neg.intervalIntegrable _ _)
      (fun t ht => neg_pos.mpr (hh t ht)) h
    change 0 < ∫ t in a..b, -f t at hi
    rw [intervalIntegral.integral_neg, hz] at hi
    linarith
  obtain ⟨s, hs, h1⟩ := hp
  obtain ⟨t, ht, h2⟩ := hm
  obtain ⟨x, hx, he⟩ := isPreconnected_Ioo.intermediate_value hs ht cf.continuousOn
    (show (0 : ℝ) ∈ Icc (f s) (f t) from ⟨h1,h2⟩)
  exact hn _ hx he

private lemma double_contact {T : ℝ → V} (ct : Continuous T) (pt : Periodic T P)
    (zt : (∫ t in (0 : ℝ)..P, T t) = 0) (e f g : V) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P ∧ (0 < a ∨ b < P) ∧
      inner ℝ (T a) (areaVec e f g (T b) (∫ t in (0 : ℝ)..b, T t)) +
      inner ℝ (T b) (areaVec e f g (T a) (∫ t in (0 : ℝ)..a, T t)) = 0 := by
  let Z := fun t => ∫ x in (0 : ℝ)..t, T x
  have cz : Continuous Z := continuous_primitive (fun a b => ct.intervalIntegrable a b) 0
  have pz : Periodic Z P := by
    intro t
    unfold Z
    rw [pt.intervalIntegral_add_eq_add 0 t (fun a b => ct.intervalIntegrable a b),
      zero_add, zt, add_zero]
  let K := fun t => areaVec e f g (T t) (Z t)
  have ck : Continuous K := by unfold K areaVec; fun_prop
  have pk : Periodic K P := fun t => by simp only [K, pt t, pz t]
  let B := ∫ t in (0 : ℝ)..P, K t
  have pair (v : V) {X : ℝ → V} (cx : Continuous X) :
      (∫ t in (0 : ℝ)..P, inner ℝ v (X t)) = inner ℝ v (∫ t in (0 : ℝ)..P, X t) :=
    (innerSL ℝ v).intervalIntegral_comp_comm (cx.intervalIntegrable _ _)
  have eq : (∫ t in (0 : ℝ)..P, inner ℝ B (T t)) = 0 := by
    rw [pair B ct, zt, inner_zero_right]
  obtain ⟨a,ha,za⟩ := zero_inside (continuous_const.inner ct) pp eq
  let D := fun t => inner ℝ (T a) (K t) + inner ℝ (K a) (T t)
  have cd : Continuous D := (continuous_const.inner ck).add (continuous_const.inner ct)
  have pd : Periodic D P := fun t => by simp only [D, pt t, pk t]
  have dz : (∫ t in a..a + P, D t) = 0 := by
    rw [pd.intervalIntegral_add_eq a 0, zero_add]
    unfold D
    rw [intervalIntegral.integral_add ((continuous_const.inner ck).intervalIntegrable _ _)
      ((continuous_const.inner ct).intervalIntegrable _ _), pair _ ck, pair _ ct, zt,
      inner_zero_right, add_zero, real_inner_comm]
    exact za
  obtain ⟨b,hb,zb⟩ := zero_inside cd (lt_add_of_pos_right a pp) dz
  by_cases hbp : b ≤ P
  · refine ⟨a, b, ha.1.le, hb.1, hbp, Or.inl ha.1, ?_⟩
    change inner ℝ (T a) (K b) + inner ℝ (T b) (K a) = 0
    rw [real_inner_comm (K a)]
    exact zb
  · have z : D (b - P) = 0 := by rw [← pd (b - P), sub_add_cancel, zb]
    refine ⟨b - P, a, by linarith, by linarith [hb.2], ha.2.le, Or.inr ha.2, ?_⟩
    change inner ℝ (T (b - P)) (K a) + inner ℝ (T a) (K (b - P)) = 0
    rw [add_comm, real_inner_comm (K a)]
    exact z

omit [FiniteDimensional ℝ V] in
private lemma det_normal (e f g X Y U W : V)
    (h : inner ℝ X (areaVec e f g Y W) + inner ℝ Y (areaVec e f g X U) = 0) :
    ∃ p q r : ℝ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) ∧
      inner ℝ (p • e + q • f + r • g) X = 0 ∧
      inner ℝ (p • e + q • f + r • g) Y = 0 ∧
      inner ℝ (p • e + q • f + r • g) (W - U) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![inner ℝ e X, inner ℝ f X, inner ℝ g X;
       inner ℝ e Y, inner ℝ f Y, inner ℝ g Y;
       inner ℝ e (W - U), inner ℝ f (W - U), inner ℝ g (W - U)]
  have hd : M.det = 0 := by
    simp only [areaVec, inner_add_right, real_inner_smul_right,
      real_inner_comm e X, real_inner_comm f X, real_inner_comm g X,
      real_inner_comm e Y, real_inner_comm f Y, real_inner_comm g Y] at h
    rw [Matrix.det_fin_three]
    simp [M, inner_sub_right]
    linear_combination h
  obtain ⟨v, nv, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M] at e0 e1 e2
  refine ⟨v 0,v 1,v 2,?_,?_,?_,?_⟩
  · by_contra! he
    apply nv
    funext i
    fin_cases i <;> simp [he.1, he.2.1, he.2.2]
  · simp only [inner_add_left, real_inner_smul_left]
    linarith
  · simp only [inner_add_left, real_inner_smul_left]
    linarith
  · simp only [inner_add_left, real_inner_smul_left]
    linarith

private lemma chord {q u : V} {h : ℝ → V} (m : minimal q h) {L : ℝ}
    (arc : arcData (ev q h) L) (cu : critical q h u) (e f g : V) :
    ∃ p r s : ℝ, (p ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) ∧
      inner ℝ (p • e + r • f + s • g) u = 0 ∧
      ∀ t ∈ Ioo 0 L, inner ℝ (p • e + r • f + s • g) (ev q h t) = 0 ∧
        inner ℝ (p • e + r • f + s • g) (deriv (ev q h) t) = 0 := by
  let F := ev q h
  let T := fun t => sg (F t)
  let Z := fun b => ∫ t in (0 : ℝ)..b, T t
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 _
  have contact : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P ∧
      (∃ t ∈ Ioo 0 L, t = a ∨ t = b) ∧
      inner ℝ (T a) (areaVec e f g (T b) (Z b)) +
      inner ℝ (T b) (areaVec e f g (T a) (Z a)) = 0 := by
    rcases arc.2.2.2 with ⟨rfl,n,mean⟩ | ⟨h0,_⟩
    · have ct : Continuous T :=
        (cf.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (n t))).smul cf
      have pt : Periodic T P := (ev_per m.1).comp sg
      obtain ⟨a,b,ha,hab,hb,he,hh⟩ := double_contact ct pt mean e f g
      refine ⟨a,b,ha,hab,hb,?_,hh⟩
      rcases he with he | he
      · exact ⟨a,⟨he,hab.trans_le hb⟩,Or.inl rfl⟩
      · exact ⟨b,⟨ha.trans_lt hab,he⟩,Or.inr rfl⟩
    · obtain ⟨t,ht,ht'⟩ := exists_between (pi_pos.trans arc.1)
      refine ⟨0,t,le_rfl,ht,ht'.le.trans arc.2.1,⟨t,⟨ht,ht'⟩,Or.inr rfl⟩,?_⟩
      have ez : T 0 = 0 := by simp [T, F, h0, sg]
      simp [ez, areaVec]
  obtain ⟨a,b,ha,hab,hb,⟨t,ht,he⟩,hh⟩ := contact
  obtain ⟨p,r,s,nn,h1,h2,h3⟩ := det_normal _ _ _ _ _ _ _ hh
  let w := p • e + r • f + s • g
  have fix (x : ℝ) (hz : inner ℝ w (T x) = 0) : inner ℝ w (F x) = 0 := by
    have hi := congrArg (fun v => inner ℝ w v) (unsign (F x))
    change inner ℝ w (‖F x‖ • T x) = inner ℝ w (F x) at hi
    rw [← hi, real_inner_smul_right, hz, mul_zero]
  have it : IntervalIntegrable T volume 0 P :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (sg_int cf)
  have ie : (∫ s in a..b, T s) = Z b - Z a := by
    have ia := it.mono_set (c := 0) (d := a) (by
      rw [uIcc_of_le ha, uIcc_of_le pp.le]; exact Icc_subset_Icc le_rfl (hab.le.trans hb))
    have ib := it.mono_set (c := a) (d := b) (by
      rw [uIcc_of_le hab.le, uIcc_of_le pp.le]; exact Icc_subset_Icc ha hb)
    unfold Z
    rw [← integral_add_adjacent_intervals ia ib]
    abel
  refine ⟨p,r,s,nn,rigid m arc cu ha hab hb ht he (fix _ h1) (fix _ h2) ?_⟩
  exact (congrArg (inner ℝ w) ie).trans h3

private lemma nonzero_multiplier {q u : V} {h : ℝ → V} {L : ℝ}
    (m : minimal q h) (arc : arcData (ev q h) L) (cu : critical q h u) :
    u ≠ 0 := by
  intro h0
  subst u
  have hp := m.2.1
  have hl := m.2.2.1
  have free (t : ℝ) (d : classicalAt (ev q h) (en h) 0 t) :
      HasDerivAt (ev q h) (deriv (ev q h) t) t ∧
      HasDerivAt (deriv (ev q h)) (-(√(en h) ^ 2) • ev q h t) t :=
    ⟨d.1, by simpa [rhs, force, sq_sqrt hp.le] using d.2⟩
  have cf := ev_cont m.1.1 m.1.2.1 q
  have sd : √(en h) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hl)
  rcases arc.2.2.2 with ⟨_,n,_⟩ | ⟨z0,z,_⟩
  · exact no_free (G := deriv (ev q h)) arc cf (ev_per m.1) (sqrt_pos.mpr hp) sd
      (fun t _ => free t (global_regular m n cu t))
  · exact no_free (G := deriv (ev q h)) arc cf (ev_per m.1) (sqrt_pos.mpr hp) sd
      (fun t ht => free t (inside m.1 cu arc.2.1 arc.2.2.1 t
        (ht.resolve_right (fun n => n 0 z0))))

omit [FiniteDimensional ℝ V] in
private lemma unit_hyperplane (e : V) (he : ‖e‖ = 1) {w : V} (hw : w ≠ 0)
    (h : force e w ≠ 0) : w - inner ℝ e w • e ≠ 0 := by
  intro hz
  let c := inner ℝ e w
  have eq : w = c • e := sub_eq_zero.mp hz
  have cn : c ≠ 0 := by
    intro hn
    exact hw (by rw [eq, hn, zero_smul])
  have hn : ‖w‖ ^ 2 = c ^ 2 := by rw [eq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hc : inner ℝ w e = c := real_inner_comm e w
  have e' : inner ℝ (sg w) e • sg w = e := by
    rw [sg, real_inner_smul_left, hc, smul_smul]
    calc
      _ = (‖w‖⁻¹ * c * ‖w‖⁻¹ * c) • e := by
        conv_rhs => rw [mul_smul, ← eq]
      _ = e := by
        rw [show ‖w‖⁻¹ * c * ‖w‖⁻¹ * c = 1 by
          have hne := norm_ne_zero_iff.mpr hw
          field_simp
          nlinarith, one_smul]
  exact h (by rw [force, e', sub_self, smul_zero])

private lemma plane {q u : V} {h : ℝ → V} {L : ℝ} (m : minimal q h)
    (arc : arcData (ev q h) L) (cu : critical q h u) (un : u ≠ 0) :
    ∃ f : V, ‖f‖ = 1 ∧ inner ℝ (sg u) f = 0 ∧
      ∀ t ∈ Ioo 0 L, ∀ w ∈ ({ev q h t, deriv (ev q h) t} : Set V),
        w = inner ℝ (sg u) w • sg u + inner ℝ f w • f := by
  let F := ev q h
  let e := sg u
  have he : ‖e‖ = 1 := sg_unit un
  have ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  obtain ⟨x,hx,hn⟩ := arc_nondegenerate arc (ev_cont m.1.1 m.1.2.1 _) ne
  let y := F x - inner ℝ e (F x) • e
  have ny : y ≠ 0 := unit_hyperplane e he (arc.2.2.1 _ hx) hn
  let f := sg y
  have hf : ‖f‖ = 1 := sg_unit ny
  have ee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have ff : inner ℝ f f = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have ef : inner ℝ e f = 0 := by
    have ey : inner ℝ e y = 0 := by
      unfold y
      rw [inner_sub_right, real_inner_smul_right, ee, mul_one, sub_self]
    rw [show f = ‖y‖⁻¹ • y from rfl, real_inner_smul_right, ey, mul_zero]
  have fe : inner ℝ f e = 0 := (real_inner_comm e f).trans ef
  refine ⟨f,hf,ef,fun t ht w hw => ?_⟩
  let z := w - (inner ℝ e w • e + inner ℝ f w • f)
  suffices z = 0 from sub_eq_zero.mp this
  have ze : inner ℝ z e = 0 := by
    simp only [z, inner_sub_left, inner_add_left, real_inner_smul_left, ee, fe]
    rw [real_inner_comm e w]
    ring
  have zf : inner ℝ z f = 0 := by
    simp only [z, inner_sub_left, inner_add_left, real_inner_smul_left, ff, ef]
    rw [real_inner_comm f w]
    ring
  obtain ⟨p,r,s,nt,hu,all⟩ := chord m arc cu e f z
  let N := p • e + r • f + s • z
  have hNe : inner ℝ N e = 0 := by
    rw [show e = ‖u‖⁻¹ • u from rfl, real_inner_smul_right, show inner ℝ N u = 0 from hu, mul_zero]
  have hNf : inner ℝ N f = 0 := by
    have ny' : inner ℝ N y = 0 := by
      unfold y
      rw [inner_sub_right, real_inner_smul_right, hNe, mul_zero, sub_zero]
      exact (all x hx).1
    rw [show f = ‖y‖⁻¹ • y from rfl, real_inner_smul_right, ny', mul_zero]
  have hNz : inner ℝ N z = 0 := by
    have hw' : inner ℝ N w = 0 := by
      rcases (show w = F t ∨ w = deriv F t from hw) with rfl | rfl
      · exact (all t ht).1
      · exact (all t ht).2
    unfold z
    rw [inner_sub_right, hw', inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hNe, hNf]
    ring
  have ep : p = 0 := by
    simpa only [N, inner_add_left, real_inner_smul_left, ee, fe, ze, mul_one, mul_zero,
      add_zero] using hNe
  have er : r = 0 := by
    simpa only [N, inner_add_left, real_inner_smul_left, ef, ff, zf, mul_one, mul_zero,
      zero_add, add_zero] using hNf
  have sn := (nt.resolve_left (not_not.mpr ep)).resolve_left (not_not.mpr er)
  simp only [N,ep,er,zero_smul,zero_add,real_inner_smul_left] at hNz
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hNz).resolve_left sn)

end OvalDirect

open OvalDirect

theorem OMA.r383_H2 : OMA.R_aist_ovals_problem_benguria_loss_R2.H2 := by
  intro m hm V p2 mu eval energy sign admissible fc γ cg pg ug φ cf pf hlt
  obtain ⟨q, h, hmin⟩ := direct_method (initial cg pg ug cf pf hlt)
  obtain ⟨r, g, L, mg, arc⟩ := extremal hmin
  obtain ⟨u, cu⟩ := regular_multiplier mg arc
  have un := nonzero_multiplier mg arc cu
  obtain ⟨v,hv,huv,pl⟩ := plane mg arc cu un
  have diff (s) (ds : classicalAt (ev r g) (en g) u s) :
      HasDerivAt (deriv (ev r g))
        (-(en g • ev r g s) - OvalDirect.force (‖u‖ • sg u) (ev r g s)) s := by
    rw [unsign]
    exact ds.2
  refine ⟨r,g,deriv (ev r g),sg u,v,‖u‖,L, mg.1, mg.2.1, mg.2.2.1, mg.2.2.2,
    sg_unit un,hv,huv,norm_pos_iff.mpr un,arc.1,arc.2.1,?_,?_⟩
  · intro s hs
    have ds := inside mg.1 cu arc.2.1 arc.2.2.1 s hs
    exact ⟨arc.2.2.1 _ hs,ds.1,diff s ds,pl s hs _ (Or.inl rfl),pl s hs _ (Or.inr rfl)⟩
  · rcases arc.2.2.2 with ⟨hL,n,mean⟩ | ⟨z0,z,_⟩
    · have d := global_regular mg n cu
      exact Or.inl ⟨hL,n,per_deriv (ev_per mg.1) (fun t => (d t).1.differentiableAt),
        fun s => ⟨(d s).1,diff s (d s)⟩,mean⟩
    · exact Or.inr ⟨z0,z,close_direction mg cu un arc z⟩
end

end R383_H2

/- ===== verbatim: proofs/aist-ovals-problem-benguria-loss.R2.H3.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H3

-- Credit: @longvvy

/-!
We use the supporting line argument of Denzler (arXiv:1301.6322, Lemma 10 and
Theorem 8). For a reflected arc only the corner condition is needed. We derive
it by taking a triangular variation and allowing arbitrary translations.
-/

open MeasureTheory Set Filter Function Real Topology
open scoped RealInnerProductSpace

noncomputable section
namespace Oval

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {T : ℝ}

private lemma tube {E : Type} [TopologicalSpace E] {x : E} {p : ℝ × E → Prop}
    (h : ∀ t ∈ Icc 0 T, ∀ᶠ z in 𝓝 (t, x), p z) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 T, p (t, y) := by
  obtain ⟨u,v,_,hv,hu,hx,hs⟩ := generalized_tube_lemma (isCompact_Icc (a := (0:ℝ)) (b := T))
    (isCompact_singleton (x := x)) (isOpen_interior (s := {z | p z})) (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      have heq : y = x := hy
      subst y
      exact mem_interior_iff_mem_nhds.mpr (h t ht))
  exact Filter.eventually_of_mem (hv.mem_nhds (hx (mem_singleton x))) fun y hy t ht =>
    interior_subset (hs (show (t,y) ∈ u ×ˢ v from ⟨hu ht,hy⟩))

private lemma strictInt {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (hT : 0 < T)
    (F : ℝ → E → W) (D : ℝ → E → E →L[ℝ] W)
    (hc : ∀ t ∈ Icc 0 T, ContinuousAt (uncurry D) (t,0))
    (hd : ∀ t ∈ Icc 0 T, ∀ᶠ p : ℝ × E in 𝓝 (t,0), HasFDerivAt (F p.1) (D p.1 p.2) p.2)
    (hi : ∀ᶠ x in 𝓝 (0:E), IntervalIntegrable (fun t => F t x) volume 0 T) :
    HasStrictFDerivAt (fun x => ∫ t in (0:ℝ)..T, F t x) (∫ t in (0:ℝ)..T, D t 0) 0 := by
  have dc : ∀ t ∈ Icc 0 T, ContinuousAt (fun t => D t 0) t :=
    fun t ht => (hc t ht).comp (f := fun s => (s,(0:E))) (by fun_prop)
  have di : IntervalIntegrable (fun t => D t 0) volume 0 T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT.le]
      exact fun t ht => (dc t ht).continuousWithinAt)
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc'
  have he : 0 < c / T := div_pos hc' hT
  have hu : ∀ᶠ x in 𝓝 (0:E), ∀ t ∈ Icc 0 T, HasFDerivAt (F t) (D t x) x ∧
      ‖D t x - D t 0‖ ≤ c / T := by
    refine tube (p := fun p : ℝ × E => HasFDerivAt (F p.1) (D p.1 p.2) p.2 ∧
      ‖D p.1 p.2 - D p.1 0‖ ≤ c / T) ?_
    intro t ht
    have hh := ((hc t ht).sub ((dc t ht).comp (f := @Prod.fst ℝ E) continuousAt_fst)).norm
    exact (hd t ht).and ((hh.eventually (gt_mem_nhds (by simpa [uncurry] using he : ‖D t 0 - D t 0‖ < c / T))).mono fun _ hh' => le_of_lt hh')
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp hu
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually hi, tendsto_snd.eventually hi,
    tendsto_fst.eventually (Metric.ball_mem_nhds (0:E) hr),
    tendsto_snd.eventually (Metric.ball_mem_nhds (0:E) hr)] with p hp hq hp' hq'
  let ev := ContinuousLinearMap.apply ℝ W (p.1 - p.2)
  change ‖(∫ t in (0:ℝ)..T, F t p.1) - (∫ t in (0:ℝ)..T, F t p.2) -
    ev (∫ t in (0:ℝ)..T, D t 0)‖ ≤ c * ‖p.1 - p.2‖
  rw [← ev.intervalIntegral_comp_comm di, ← intervalIntegral.integral_sub hp hq,
    ← intervalIntegral.integral_sub (hp.sub hq) (show IntervalIntegrable (fun t => ev (D t 0)) volume 0 T from ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT.le]
      exact fun t ht => (ev.continuous.continuousAt.comp (dc t ht)).continuousWithinAt))]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := c / T * ‖p.1 - p.2‖) ?_).trans (by rw [sub_zero,abs_of_pos hT]; field_simp; exact le_rfl)
  intro t ht
  rw [uIoc_of_le hT.le] at ht
  have hv := fun x hx => hr' x hx t (Ioc_subset_Icc_self ht)
  have hh := (convex_ball (0:E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => F t x - D t 0 x) (f' := fun x => D t x - D t 0)
    (fun x hx => ((hv x hx).1.sub (D t 0).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => (hv x hx).2) hq' hp'
  change ‖F t p.1 - F t p.2 - D t 0 (p.1 - p.2)‖ ≤ _
  rw [map_sub, sub_sub_sub_comm]
  exact hh

def unitV (x : V) := ‖x‖⁻¹ • x

def projD (x : V) : V →L[ℝ] V :=
  ‖x‖⁻¹ • ContinuousLinearMap.id ℝ V +
    ((-(‖x‖ ^ 2)⁻¹) • ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x))).smulRight x

private lemma unitDeriv {x : V} (hx : x ≠ 0) : HasFDerivAt unitV (projD x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  have hi := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x hh
  exact hi.smul (hasFDerivAt_id x)

private lemma projCont {x : V} (hx : x ≠ 0) : ContinuousAt projD x := by
  have h := norm_ne_zero_iff.mpr hx
  unfold projD
  change ContinuousAt (fun y : V => ‖y‖⁻¹ • ContinuousLinearMap.id ℝ V +
    ContinuousLinearMap.smulRightL ℝ V V ((-(‖y‖ ^ 2)⁻¹) •
    ((1 / (2 * ‖y‖)) • (2 • innerSL ℝ y))) y) x
  fun_prop (disch := positivity)

private lemma unitCont {f : ℝ → V} (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    Continuous (fun t => unitV (f t)) :=
  continuous_iff_continuousAt.mpr fun t => (unitDeriv (hn t)).continuousAt.comp hf.continuousAt

private lemma meanZero {g : ℝ → ℝ} (hT : 0 < T) (hc : Continuous g)
    (hz : ∫ s in (0:ℝ)..T, g s = 0) : ∃ s ∈ Ioo 0 T, g s = 0 := by
  let G (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  have hd : ∀ s, HasDerivAt G (g s) s := fun s => (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  exact exists_hasDerivAt_eq_zero hT (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp [G,hz]) (fun t _ => hd t)

variable [FiniteDimensional ℝ V]

private lemma regularMean {f : ℝ → V} (hT : 0 < T) (hf : Continuous f)
    (hn : ∀ t, f t ≠ 0) (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0) :
    Surjective ⇑(∫ s in (0:ℝ)..T, projD (f s)) := by
  have hd : Continuous (fun s => projD (f s)) :=
    continuous_iff_continuousAt.mpr fun t => (projCont (hn t)).comp hf.continuousAt
  let A := ∫ s in (0:ℝ)..T, projD (f s)
  apply LinearMap.surjective_of_injective (f := A.toLinearMap)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change A v = 0 at hv
  by_contra hv0
  have hu := unitCont hf hn
  obtain ⟨s,hs,hvs⟩ := meanZero hT ((innerSL ℝ v).continuous.comp hu) (by
    rw [show (innerSL ℝ v) ∘ (fun t => unitV (f t)) = (fun t => innerSL ℝ v (unitV (f t))) from rfl,
      (innerSL ℝ v).intervalIntegral_comp_comm (hu.intervalIntegrable _ _),hz,map_zero])
  change ⟪v, unitV (f s)⟫ = 0 at hvs
  rw [unitV,real_inner_smul_right] at hvs
  have hvs' := (mul_eq_zero.mp hvs).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hn s)))
  have eval (x : V) (hx : x ≠ 0) :
      ⟪v, projD x v⟫ = (‖v‖^2 * ‖x‖^2 - ⟪v,x⟫^2) / ‖x‖^3 := by
    have h := norm_ne_zero_iff.mpr hx
    simp only [projD, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, inner_add_right, two_smul, real_inner_comm x v]
    field_simp
    ring_nf
    rw [inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 3 h),one_mul]
  have hc := hd.clm_apply (continuous_const (y := v))
  have hp : 0 < ∫ t in (0:ℝ)..T, innerSL ℝ v (projD (f t) v) := by
    refine intervalIntegral.integral_pos hT ((innerSL ℝ v).continuous.comp hc).continuousOn ?_
      ⟨s,Ioo_subset_Icc_self hs,?_⟩
    · intro t _
      rw [innerSL_apply_apply,eval _ (hn t)]
      apply div_nonneg _ (by positivity)
      rw [← mul_pow]
      exact sub_nonneg.mpr (sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _))
    · rw [innerSL_apply_apply, eval _ (hn s),hvs',zero_pow (by decide : 2 ≠ 0),sub_zero]
      have := norm_pos_iff.mpr (hn s)
      positivity
  rw [(innerSL ℝ v).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    ← ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable _ _) v, show
    (∫ t in (0:ℝ)..T, projD (f t)) v = 0 from hv, map_zero] at hp
  exact lt_irrefl _ hp

omit [FiniteDimensional ℝ V] in
private lemma vary {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hT : 0 < T) {f : ℝ → V} (hf : Continuous f) (hn : ∀ t, f t ≠ 0)
    (A : ℝ → V × ℝ →L[ℝ] V) (ha : Continuous A)
    (Φ : V → W) (D : V → V →L[ℝ] W)
    (hd : ∀ x ≠ 0, HasFDerivAt Φ (D x) x) (hc : ∀ x ≠ 0, ContinuousAt D x) :
    HasStrictFDerivAt (fun z => ∫ t in (0:ℝ)..T, Φ (f t + A t z))
      (∫ t in (0:ℝ)..T, (D (f t)).comp (A t)) 0 := by
  let B (p : ℝ × (V × ℝ)) := f p.1 + A p.1 p.2
  have hb : Continuous B := by unfold B; fun_prop
  have he (t : ℝ) : ∀ᶠ p in 𝓝 (t,(0 : V × ℝ)), B p ≠ 0 :=
    hb.continuousAt.eventually_ne (by simp [B,hn])
  have hh := strictInt hT (fun t z => Φ (B (t,z)))
    (fun t z => (D (B (t,z))).comp (A t)) (by
      intro t _
      exact ((hc _ (show B (t,0) ≠ 0 by simp [B,hn])).comp
        (f := B) hb.continuousAt).clm_comp (ha.comp continuous_fst).continuousAt)
    (by
      intro t _
      filter_upwards [he t] with p hp
      exact (hd _ hp).comp p.2 ((A p.1).hasFDerivAt.const_add (f p.1)))
    (by
      filter_upwards [tube (T := T) (p := fun p => B p ≠ 0) (fun t _ => he t)] with z hz
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT.le]
      exact fun t ht => ((hd _ (hz t ht)).continuousAt.comp
        (f := fun t => B (t,z)) (by fun_prop)).continuousWithinAt)
  simpa only [B,map_zero,add_zero] using hh

private lemma graphLaw (A : V →L[ℝ] V) (ha : Surjective A) (B : V →L[ℝ] ℝ) :
    ∃ L : V →L[ℝ] ℝ, ∀ (C : V × ℝ →L[ℝ] V) (D : V × ℝ →L[ℝ] ℝ),
      (∀ x, C (x,0) = A x) → (∀ x, D (x,0) = B x) →
      LinearMap.range (C.prod D).toLinearMap ≠ ⊤ → ∀ z, D z = L (C z) := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective A.toLinearMap (LinearMap.range_eq_top.mpr ha)
  have hr : ∀ v, A (R v) = v := fun v => LinearMap.congr_fun hR v
  refine ⟨B.comp R.toContinuousLinearMap,?_⟩
  intro C D hC hD hne z
  let g (x : V) : V × ℝ := (R x,0)
  have hg (x : V) : C (g x) = x := (hC _).trans (hr x)
  by_contra h
  have hz : D (z - g (C z)) ≠ 0 := by
    unfold g
    rw [map_sub,sub_ne_zero,hD (R (C z))]
    exact h
  apply hne
  apply LinearMap.range_eq_top.mpr
  rintro ⟨x,y⟩
  refine ⟨g x + ((y - D (g x)) / D (z - g (C z))) • (z - g (C z)),Prod.ext ?_ ?_⟩
  · change C _ = x
    rw [map_add,map_smul,map_sub C,hg,hg,sub_self,smul_zero,add_zero]
  · change D _ = y
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz,add_sub_cancel]

abbrev vol (T : ℝ) := volume.restrict (Ioc (0:ℝ) T)

def mass (T : ℝ) (f : ℝ → V) := ∫ s in (0:ℝ)..T, ‖f s‖ ^ 2

def Optimal (T l : ℝ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  ∀ f v : ℝ → V, Continuous f → MemLp v 2 (vol T) →
    (∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, v s) = f t - f 0) → f T = f 0 →
    (∫ t in (0:ℝ)..T, unitV (f t)) = 0 → l * mass T f ≤ mass T v

omit [FiniteDimensional ℝ V] in
private lemma kinetic {v k : ℝ → V} (hT : 0 < T) (hv : MemLp v 2 (vol T))
    (hk : MemLp k 2 (vol T)) :
    HasStrictFDerivAt (fun z : V × ℝ => mass T (fun t => v t + z.2 • k t))
      ((2 * ∫ t in (0:ℝ)..T, ⟪v t,k t⟫) • ContinuousLinearMap.snd ℝ V ℝ) 0 := by
  let a := ∫ t in (0:ℝ)..T, ⟪v t,k t⟫
  let S := ContinuousLinearMap.snd ℝ V ℝ
  have he (x : ℝ) : mass T (fun t => v t + x • k t) =
      mass T v + 2 * a * x + mass T k * (x * x) := by
    have h1 : Integrable (fun t => ‖v t‖ ^ 2) (vol T) :=
      hv.integrable_norm_pow (by decide : 2 ≠ 0)
    have h2 : Integrable (fun t => ‖k t‖ ^ 2) (vol T) :=
      hk.integrable_norm_pow (by decide : 2 ≠ 0)
    have h3 : Integrable (fun t => ⟪v t,k t⟫) (vol T) := by
      refine (MeasureTheory.L2.integrable_inner (hv.toLp v) (hk.toLp k)).congr ?_
      filter_upwards [hv.coeFn_toLp, hk.coeFn_toLp] with t ht ht' using congrArg₂ (inner ℝ) ht ht'
    have e (t : ℝ) : ‖v t + x • k t‖ ^ 2 =
        ‖v t‖^2 + 2 * ⟪v t,k t⟫ * x + ‖k t‖^2 * (x*x) := by
      rw [norm_add_sq_real, real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    simp only [mass,a,intervalIntegral.integral_of_le hT.le,e]
    unfold vol at h1 h2 h3
    have hj : Integrable (fun t => ‖v t‖^2 + 2 * ⟪v t,k t⟫ * x) (volume.restrict (Ioc (0:ℝ) T)) := h1.add ((h3.const_mul 2).mul_const x)
    rw [integral_add hj (h2.mul_const (x*x)),
      integral_add h1 ((h3.const_mul 2).mul_const x),integral_mul_const,integral_const_mul,
      integral_mul_const]
  simp_rw [he]
  have h : HasStrictFDerivAt S S 0 := S.hasStrictFDerivAt
  simpa [S,a,smul_eq_mul,Pi.add_def,Pi.smul_def,Pi.mul_def] using! (((h.const_smul (2*a)).const_add (mass T v)).add
    ((h.mul h).const_smul (mass T k)))

private lemma variation (hT : 0 < T) {l : ℝ} (ho : Optimal T l V) {f v : ℝ → V}
    (hf : Continuous f) (hn : ∀ t, f t ≠ 0) (hv : MemLp v 2 (vol T))
    (hp : ∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, v s) = f t - f 0)
    (hper : f T = f 0) (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0)
    (he : mass T v = l * mass T f) :
    ∃ B : ℝ → V →L[ℝ] ℝ, Continuous B ∧ ∀ w k : ℝ → V, Continuous w →
      MemLp k 2 (vol T) → (∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, k s) = w t - w 0) →
      w T = w 0 → 2 * (∫ t in (0:ℝ)..T, ⟪v t,k t⟫) = ∫ t in (0:ℝ)..T, B t (w t) := by
  let P := fun t => projD (f t)
  let Q := fun t => 2 • innerSL ℝ (f t)
  have pc : Continuous P := continuous_iff_continuousAt.mpr fun t =>
    (projCont (hn t)).comp (f := f) hf.continuousAt
  have qc : Continuous Q := by unfold Q; fun_prop
  obtain ⟨L,hL⟩ := graphLaw (∫ t in (0:ℝ)..T, P t) (regularMean hT hf hn hz)
    (-(l • (∫ t in (0:ℝ)..T, Q t)))
  refine ⟨fun t => L.comp (P t) + l • Q t, (continuous_const.clm_comp pc).add
    ((continuous_const (y := l)).smul qc),?_⟩
  intro w k hw hk hpr hwT
  let A (t : ℝ) := ContinuousLinearMap.fst ℝ V ℝ +
    (ContinuousLinearMap.snd ℝ V ℝ).smulRight (w t)
  have ac : Continuous A := by
    exact continuous_const.add (((ContinuousLinearMap.smulRightL ℝ (V × ℝ) V)
      (ContinuousLinearMap.snd ℝ V ℝ)).continuous.comp hw)
  let F (z : V × ℝ) (t : ℝ) := f t + A t z
  let K (z : V × ℝ) (t : ℝ) := v t + z.2 • k t
  have dC := vary hT hf hn A ac unitV projD (fun _ h => unitDeriv h) (fun _ h => projCont h)
  have dM := vary hT hf hn A ac (fun x => ‖x‖^2) (fun x => 2 • innerSL ℝ x)
    (fun x _ => (hasStrictFDerivAt_norm_sq x).hasFDerivAt) (by intros; fun_prop)
  have dD := (kinetic hT hv hk).sub (dM.const_smul l)
  have hex : IsLocalExtrOn (fun z => mass T (K z) - l * mass T (F z))
      {z | (∫ t in (0:ℝ)..T, unitV (F z t)) = ∫ t in (0:ℝ)..T, unitV (F 0 t)} 0 := by
    left
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have h0 : F 0 = f := by ext1; simp [F]
    have hk0 : K 0 = v := by ext1; simp [K]
    change mass T (K 0) - l * mass T (F 0) ≤ mass T (K z) - l * mass T (F z)
    rw [h0,hk0,he,sub_self,sub_nonneg]
    refine ho (F z) (K z) (hf.add (ac.clm_apply (continuous_const (y := z)))) (hv.add (hk.const_smul z.2)) ?_
      (by simp [F,A,hper,hwT]) ?_
    · intro t ht
      have hi (g : ℝ → V) (hg : MemLp g 2 (vol T)) : IntervalIntegrable g volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
          ((show IntegrableOn g (Ioc 0 T) volume from hg.integrable (by norm_num)).mono_set
            (Ioc_subset_Ioc_right ht.2))
      change (∫ s in (0:ℝ)..t, v s + z.2 • k s) = _
      rw [intervalIntegral.integral_add (hi _ hv) (hi (fun s => z.2 • k s) (hk.const_smul z.2)),
        intervalIntegral.integral_smul,hp t ht,hpr t ht]
      simp only [F,A,add_apply,        ContinuousLinearMap.smulRight_apply,smul_sub]
      abel
    · exact (show (∫ t in (0:ℝ)..T, unitV (F z t)) =
        ∫ t in (0:ℝ)..T, unitV (F 0 t) from hz').trans (by rw [h0,hz])
  have hi := hex.range_ne_top_of_hasStrictFDerivAt dC dD
  have hh := hL _ _ (fun x => by
    rw [ContinuousLinearMap.intervalIntegral_apply ((pc.clm_comp ac).intervalIntegrable _ _),
      ContinuousLinearMap.intervalIntegral_apply (pc.intervalIntegrable _ _)]
    simp [P,A]) (fun x => by
      simp only [sub_apply,smul_apply,neg_apply]
      rw [ContinuousLinearMap.intervalIntegral_apply ((qc.clm_comp ac).intervalIntegrable _ _),
        ContinuousLinearMap.intervalIntegral_apply (qc.intervalIntegrable _ _)]
      simp [Q,A]) hi (0,1)
  simp only [sub_apply,smul_apply,show ContinuousLinearMap.snd ℝ V ℝ (0,1) = 1 from rfl,smul_eq_mul,mul_one] at hh
  rw [ContinuousLinearMap.intervalIntegral_apply ((pc.clm_comp ac).intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply ((qc.clm_comp ac).intervalIntegrable _ _)] at hh
  simp only [ContinuousLinearMap.comp_apply,A,add_apply,show ContinuousLinearMap.fst ℝ V ℝ (0,1) = 0 from rfl,
    show ContinuousLinearMap.snd ℝ V ℝ (0,1) = 1 from rfl,ContinuousLinearMap.smulRight_apply,one_smul,zero_add] at hh
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  rw [intervalIntegral.integral_add ((show Continuous (fun t => L (P t (w t))) from L.continuous.comp (pc.clm_apply hw)).intervalIntegrable _ _)
    ((show Continuous (fun t => l * Q t (w t)) from continuous_const.mul (qc.clm_apply hw)).intervalIntegrable _ _),
    L.intervalIntegral_comp_comm ((pc.clm_apply hw).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  exact sub_eq_iff_eq_add.mp hh

private lemma boxInt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℝ → V) :
    (∫ t in (0:ℝ)..a, (Ioc 0 b).indicator g t) = ∫ t in (0:ℝ)..min a b, g t := by
  rw [intervalIntegral.integral_of_le ha, setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc,max_self,
    intervalIntegral.integral_of_le (le_min ha hb)]

private lemma corner (hT : 0 < T) {l : ℝ} (ho : Optimal T l V) {f v : ℝ → V}
    (hf : Continuous f) (hn : ∀ t, f t ≠ 0) (hv : MemLp v 2 (vol T))
    (hp : ∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, v s) = f t - f 0)
    (hper : f T = f 0) (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0)
    (he : mass T v = l * mass T f) (n : V) {a : ℝ} (ha : a ∈ Ioo 0 T) :
    DifferentiableAt ℝ (fun t => ⟪n,f t⟫) a := by
  obtain ⟨B,hB,hvar⟩ := variation hT ho hf hn hv hp hper hz he
  let g (t : ℝ) := B t n
  have gc : Continuous g := hB.clm_apply continuous_const
  have tc : Continuous (fun t => t * g t) := continuous_id.mul gc
  let G (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  let H (s : ℝ) := ∫ t in (0:ℝ)..s, t * g t
  have gd : DifferentiableAt ℝ G a := (gc.integral_hasStrictDerivAt 0 a).hasDerivAt.differentiableAt
  have td : DifferentiableAt ℝ H a := (tc.integral_hasStrictDerivAt 0 a).hasDerivAt.differentiableAt
  have d : DifferentiableAt ℝ
      (fun s => ⟪n,f 0⟫ + (H s + s * (G T - G s) - s / T * H T) / 2) a := by fun_prop
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with s hs
  let k := (Ioc 0 s).indicator (fun _ => n) - (fun _ => (s / T) • n)
  let w (t : ℝ) := (min t s - s / T * t) • n
  have h0 : w 0 = 0 := by simp [w,min_eq_left hs.1.le]
  have hk : MemLp k 2 (vol T) :=
    ((memLp_const n).indicator measurableSet_Ioc).sub (memLp_const _)
  have hc : Continuous w := by unfold w; fun_prop
  have hh := hvar w k hc hk (by
    intro t ht
    have hi : IntervalIntegrable ((Ioc 0 s).indicator (fun _ => n)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        ((integrableOn_const (measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc)
    rw [h0,sub_zero]
    unfold k
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, boxInt ht.1 hs.1.le,
      intervalIntegral.integral_const,intervalIntegral.integral_const,sub_zero,sub_zero,
      smul_smul,mul_comm t,← sub_smul]
    ) (by rw [h0]; simp [w,min_eq_right hs.2.le,div_mul_cancel₀ _ hT.ne'])
  have hl : (∫ t in (0:ℝ)..T, ⟪v t,k t⟫) = ⟪n,f s⟫ - ⟪n,f 0⟫ := by
    let u (t : ℝ) := innerSL ℝ n (v t)
    have vi : IntervalIntegrable v volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hv.integrable (by norm_num))
    have ui : IntegrableOn u (Ioc 0 T) :=
      (innerSL ℝ n).integrable_comp (hv.integrable (by norm_num))
    have ei : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t, u x) = ⟪n,f t⟫ - ⟪n,f 0⟫ := by
      intro t ht
      unfold u
      rw [(innerSL ℝ n).intervalIntegral_comp_comm (vi.mono_set (by
        rw [uIcc_of_le hT.le,uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)),
        hp t ht,map_sub]
      rfl
    have ek (t : ℝ) : ⟪v t,k t⟫ = (Ioc 0 s).indicator u t - s / T * u t := by
      rw [real_inner_comm]
      by_cases ht : t ∈ Ioc 0 s <;>
        simp [k,u,ht,inner_sub_left,real_inner_smul_left]
    simp_rw [ek]
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (ui.indicator measurableSet_Ioc))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (ui.const_mul _)),
      boxInt hT.le hs.1.le, min_eq_right hs.2.le,intervalIntegral.integral_const_mul,
      ei s (Ioo_subset_Icc_self hs),ei T ⟨hT.le,le_rfl⟩,hper,sub_self,mul_zero,sub_zero]
  have hr : (∫ t in (0:ℝ)..T, B t (w t)) = H s + s * (G T - G s) - s / T * H T := by
    have em (t : ℝ) : B t (w t) = min t s * g t - s / T * (t * g t) := by
      simp [w,g,sub_mul,mul_assoc]
    have cm : Continuous (fun t => min t s * g t) := (continuous_id.min continuous_const).mul gc
    simp_rw [em]
    rw [intervalIntegral.integral_sub (cm.intervalIntegrable _ _)
      ((show Continuous (fun t => s / T * (t * g t)) from continuous_const.mul tc).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (cm.intervalIntegrable 0 s)
        (cm.intervalIntegrable s T)]
    have e1 : (∫ t in (0:ℝ)..s, min t s * g t) = H s :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hs.1.le]
        intro t ht
        simp [min_eq_left ht.2])
    have e2 : (∫ t in s..T, min t s * g t) = ∫ t in s..T, s * g t :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hs.2.le]
        intro t ht
        simp [min_eq_right ht.1])
    rw [e1,e2,intervalIntegral.integral_const_mul,show (∫ t in s..T, g t) = G T - G s from
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (gc.intervalIntegrable 0 s) (gc.intervalIntegrable s T))]
  rw [hl,hr] at hh
  linarith

omit [FiniteDimensional ℝ V] in
private lemma unitScale (x : V) {c : ℝ} (hc : 0 < c) : unitV (c • x) = unitV x := by
  simp only [unitV,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

private lemma opt (hT : 0 < T) (l : ℝ)
    (hm : ∀ (q : V) (h : ℝ → V), Periodic h T → MemLp h 2 (vol T) →
      (∫ t in (0:ℝ)..T, h t) = 0 →
      mass T (fun s => q + ∫ t in (0:ℝ)..s, h t) = 1 →
      (∃ u : ℝ → V, AEStronglyMeasurable u (vol T) ∧ (∀ᵐ s ∂vol T, ‖u s‖ ≤ 1) ∧
        (∀ᵐ s ∂vol T, (q + ∫ t in (0:ℝ)..s, h t) ≠ 0 →
          u s = unitV (q + ∫ t in (0:ℝ)..s, h t)) ∧ (∫ s in (0:ℝ)..T, u s) = 0) →
      l ≤ mass T h) : Optimal T l V := by
  intro f v hf hv hp he hz
  have hn (g : ℝ → V) : 0 ≤ mass T g :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  rcases (hn f).eq_or_lt with h0|h0
  · rw [← h0,mul_zero]; exact hn _
  let c := (√(mass T f))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsq : c^2 * mass T f = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt h0.le,inv_mul_cancel₀ h0.ne']
  let k (s : ℝ) := c • v (toIocMod hT 0 s)
  have hk (s : ℝ) (hs : s ∈ Ioc 0 T) : k s = c • v s := by
    rw [show k s = c • v (toIocMod hT 0 s) from rfl,toIocMod_eq_self hT |>.mpr (by simpa using hs)]
  have ha : c • v =ᵐ[vol T] k := (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hk t ht).symm
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) :
      c • f 0 + (∫ t in (0:ℝ)..s, k t) = c • f s := by
    rw [intervalIntegral.integral_congr_ae (g := fun t => c • v t) (Eventually.of_forall
      fun t ht => hk t (Ioc_subset_Ioc_right hs.2 (by rwa [uIoc_of_le hs.1] at ht))),
      intervalIntegral.integral_smul,hp s hs,smul_sub,add_sub_cancel]
  have hmass (g b : ℝ → V) (h : ∀ s ∈ Ioc 0 T, g s = c • b s) :
      mass T g = c^2 * mass T b := by
    unfold mass
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [uIoc_of_le hT.le] at hs
    rw [h s hs,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hb := hm (c • f 0) k (fun t => by simp [k,toIocMod_add_right]) ((hv.const_smul c).ae_eq ha)
    (by simpa [he] using hi T ⟨hT.le,le_rfl⟩)
    ((hmass _ f fun s hs => hi s (Ioc_subset_Icc_self hs)).trans hsq) (by
      refine ⟨fun s => unitV (f s), ?_, Eventually.of_forall ?_,?_,hz⟩
      · exact (hf.norm.measurable.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      · intro s
        by_cases h : f s = 0
        · simp [unitV,h]
        · simp [unitV,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs _
        rw [hi s (Ioc_subset_Icc_self hs),unitScale _ hc])
  rw [hmass k v hk] at hb
  calc
    _ ≤ c^2 * mass T v * mass T f := mul_le_mul_of_nonneg_right hb h0.le
    _ = _ := by rw [mul_right_comm,hsq,one_mul]

private lemma trimmed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {g : ℝ → V} (hg : Continuous g)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, (Ioc a b).indicator g t) =
      (∫ t in (0:ℝ)..min x b, g t) - ∫ t in (0:ℝ)..min x a, g t := by
  have h : (Ioc a b).indicator g = fun t => (Ioc 0 b).indicator g t - (Ioc 0 a).indicator g t := by
    ext1 t
    simp only [indicator,mem_Ioc]
    split_ifs <;> simp
    all_goals grind
  have hi (c : ℝ) : IntervalIntegrable ((Ioc 0 c).indicator g) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      ((hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc)
  rw [h,intervalIntegral.integral_sub (hi _) (hi _),boxInt hx (ha.trans hab),boxInt hx ha]

private lemma flipArc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
    {f v : ℝ → V} (hf : Continuous f) (hv : Continuous v)
    (hd : ∀ s, HasDerivAt f (v s) s) (hp : f T = f 0)
    (hn : ∀ s, f s ≠ 0) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {l : ℝ} (ho : Optimal T l V) (he : mass T v = l * mass T f)
    (n : V) (hu : ‖n‖ = 1) (ha' : ⟪n,f a⟫ = 0) (hb' : ⟪n,f b⟫ = 0)
    (hzero : ⟪n,∫ t in a..b, unitV (f t)⟫ = 0) : ⟪n,v b⟫ = 0 := by
  let C : V →L[ℝ] V := (innerSL ℝ n).smulRight ((2:ℝ) • n)
  have cn (z : V) : ‖z - C z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real]
    simp only [C,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,norm_smul,
      real_inner_smul_right,hu,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow,
      sq_abs,real_inner_comm z n]
    ring
  let R (g : ℝ → V) (t : ℝ) := g t - (Ioc a b).indicator (C ∘ g) t
  have rn (g : ℝ → V) (t : ℝ) : ‖R g t‖ = ‖g t‖ := by
    by_cases h : t ∈ Ioc a b <;> simp [R,h,cn]
  have mi (g : ℝ → V) (hg : Continuous g) (s : ℝ) :
      IntervalIntegrable ((Ioc a b).indicator (C ∘ g)) volume 0 s := by
    rw [intervalIntegrable_iff]
    exact ((C.continuous.comp hg).integrableOn_uIcc.mono_set uIoc_subset_uIcc).indicator
      measurableSet_Ioc
  have hT := (ha.trans_lt hab).trans hb
  have hca : C (f a) = 0 := by simp [C,ha']
  have hcb : C (f b) = 0 := by simp [C,hb']
  have hcf : Continuous (R f) := by
    have hc : Continuous (fun t => if t ≤ a then (0:V) else if t ≤ b then C (f t) else 0) :=
      continuous_const.if_le (((C.continuous.comp hf).if_le continuous_const continuous_id
        continuous_const (by intro t ht; change t = b at ht; subst t; exact hcb)))
        continuous_id continuous_const (by
          intro t ht
          change t = a at ht
          subst t
          simp [hab.le,hca])
    apply (hf.sub hc).congr
    intro t
    simp only [Pi.sub_apply,R,indicator,mem_Ioc,comp_apply]
    split_ifs <;> grind
  have hvp : MemLp v 2 (vol T) :=
    by
      obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hv.continuousOn
      exact MemLp.of_bound hv.aestronglyMeasurable M ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht => hM t (Ioc_subset_Icc_self ht))
  have hcv : MemLp (R v) 2 (vol T) :=
    hvp.congr_norm (hv.aestronglyMeasurable.sub
      ((C.continuous.comp hv).aestronglyMeasurable.indicator measurableSet_Ioc))
      (Eventually.of_forall fun t => (rn v t).symm)
  have hrf : R f 0 = f 0 := by simp [R,ha.not_gt]
  have hpr (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ t in (0:ℝ)..s, R v t) = R f s - R f 0 := by
    have eft (x : ℝ) : (∫ t in (0:ℝ)..x, v t) = f x - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hv.intervalIntegrable _ _)
    have ect (x : ℝ) : (∫ t in (0:ℝ)..x, (C ∘ v) t) = C (f x) - C (f 0) := by
      rw [show C ∘ v = (fun t => C (v t)) from rfl,
        C.intervalIntegral_comp_comm (hv.intervalIntegrable _ _),eft,map_sub]
    rw [hrf]
    unfold R
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (mi v hv s),eft,
      trimmed ha hab.le (C.continuous.comp hv) s hs.1,ect,ect]
    rcases le_or_gt s a with h|h
    · simp [min_eq_left h,min_eq_left (h.trans hab.le),h.not_gt]
    rcases le_or_gt s b with h'|h'
    · simp [min_eq_right h.le,hca,h,h']
      abel
    · simp [min_eq_right h'.le,min_eq_right h.le,hca,hcb,h'.not_ge]
  have hu' := unitCont hf hn
  have hrz : (∫ t in (0:ℝ)..T, unitV (R f t)) = 0 := by
    let u (t : ℝ) := unitV (f t)
    have huR (t : ℝ) : unitV (R f t) = R u t := by
      unfold unitV
      rw [rn]
      by_cases h : t ∈ Ioc a b <;> simp [R,u,h,unitV,smul_sub]
    simp_rw [huR]
    unfold R
    rw [intervalIntegral.integral_sub (hu'.intervalIntegrable _ _) (mi u hu' T),
      trimmed ha hab.le (C.continuous.comp hu') T hT.le,min_eq_right hb.le,
      min_eq_right (hab.trans hb).le,← eq_sub_of_add_eq'
      (intervalIntegral.integral_add_adjacent_intervals ((C.continuous.comp hu').intervalIntegrable 0 a)
        ((C.continuous.comp hu').intervalIntegrable a b))]
    change (∫ t in (0:ℝ)..T, unitV (f t)) - (∫ t in a..b, C (unitV (f t))) = 0
    rw [hz,C.intervalIntegral_comp_comm (hu'.intervalIntegrable _ _)]
    simp [C,hzero]
  have hreg := corner hT ho hcf (fun t => norm_ne_zero_iff.mp
    (by rw [rn]; exact norm_ne_zero_iff.mpr (hn t))) hcv hpr
    (by rw [hrf]; simp [R,hb.not_ge,hp]) hrz (by simpa only [mass,rn] using he)
    n (a := b) ⟨ha.trans_lt hab,hb⟩
  let g (t : ℝ) := ⟪n,f t⟫
  let j (t : ℝ) := ⟪n,R f t⟫
  have hdg : HasDerivAt g ⟪n,v b⟫ b := by
    simpa [g] using (hasDerivAt_const b n).inner ℝ (hd b)
  have hj : j b = g b := by simp [j,g,R,hab,hcb]
  have hr : HasDerivWithinAt j ⟪n,v b⟫ (Ici b) b := by
    refine hdg.hasDerivWithinAt.congr ?_ hj
    intro t ht
    rcases (show b ≤ t from ht).eq_or_lt with rfl|hlt
    · exact hj
    · simp [j,g,R,hlt.not_ge]
  have hl : HasDerivWithinAt j (-⟪n,v b⟫) (Icc a b) b := by
    refine hdg.neg.hasDerivWithinAt.congr ?_ (by simp [hj,g,hb'])
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t; simp [j,g,R,ha']
    · simp [j,g,R,h,ht.2,C,inner_sub_right,real_inner_smul_right,hu]
      ring
  have e := (hr.derivWithin (uniqueDiffWithinAt_Ici b)).symm.trans
    (hreg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici b))
  have e' := (hl.derivWithin (uniqueDiffOn_Icc hab b (right_mem_Icc.mpr hab.le))).symm.trans
    (hreg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab b (right_mem_Icc.mpr hab.le)))
  linarith

private lemma wrap (hT : 0 < T) (a t : ℝ) :
    ∃ s ∈ Ico a (a+T), ∃ m : ℤ, t = s + m • T :=
  ⟨toIcoMod hT a t, toIcoMod_mem_Ico hT _ _, toIcoDiv hT a t,
    (toIcoMod_add_toIcoDiv_zsmul hT a t).symm⟩

private lemma once {a s t : ℝ} (hs : s ∈ Ico a (a+T)) (ht : t ∈ Ico a (a+T))
    (hT : 0 < T) (m : ℤ) (hm : t = s + m • T) : s = t := by
  rw [← (toIcoMod_eq_self hT).mpr hs,← (toIcoMod_eq_self hT).mpr ht,hm,
    toIcoMod_add_zsmul]

private lemma support {H : ℝ → ℝ → ℝ} (hT : 0 < T) (hc : Continuous (uncurry H))
    (hp : ∀ x, Periodic (H x) T) (hn : ∀ x t, H (x+π) t = -H x t)
    (hu : ∀ x a b, a ∈ Ico 0 T → b ∈ Ico 0 T →
      (∀ t, H x t ≤ H x a) → (∀ t, H x t ≤ H x b) → a = b) (a : ℝ) :
    ∃ x, ∀ t, H x t ≤ H x a := by
  by_contra! hh
  have ex (x : ℝ) : ∃ s ∈ Ioo a (a+T), ∀ t, H x t ≤ H x s := by
    have cc : Continuous (H x) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
      (show a ≤ a+T by linarith)) cc.continuousOn
    have he (t : ℝ) : H x t ≤ H x s := by
      obtain ⟨u,hum,m,rfl⟩ := wrap hT a t
      rw [(hp x).zsmul m u]
      exact hmax (Ico_subset_Icc_self hum)
    obtain ⟨u,hu'⟩ := hh x
    refine ⟨s,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,he⟩
    · rintro rfl; exact hu'.not_ge (he u)
    · intro h
      exact hu'.not_ge (by simpa only [h,hp x a] using he u)
  choose s hs he using ex
  have huniq (x t : ℝ) (ht : t ∈ Icc a (a+T)) (hm : H x (s x) ≤ H x t) : t = s x := by
    obtain ⟨u,hu'⟩ := hh x
    have hlt : t < a+T := ht.2.lt_of_ne fun ht' => by
      rw [ht',hp x a] at hm; exact hu'.not_ge ((he x u).trans hm)
    obtain ⟨b,hb,m,em⟩ := wrap hT 0 t
    obtain ⟨c,hc',n,en⟩ := wrap hT 0 (s x)
    rw [zero_add] at hb hc'
    have e := hu x b c hb hc' (fun y => (he x y).trans (hm.trans (by
      rw [em,(hp x).zsmul m b]))) (fun y => (he x y).trans (by rw [en,(hp x).zsmul n c]))
    apply once ⟨ht.1,hlt⟩ (Ioo_subset_Ico_self (hs x)) hT (n-m)
    rw [en,em,e,sub_smul]
    abel
  have cs : Continuous s := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    let K := Icc a (a+T) ∩ {t | ε ≤ dist t (s x)}
    have hk : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
    let U := {p : ℝ × ℝ | H p.1 p.2 < H p.1 (s x)}
    have hU : IsOpen U := isOpen_lt hc (hc.comp (continuous_fst.prodMk continuous_const))
    obtain ⟨u,v,hou,_,hu',hv,hsub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := x)) hk hU (by
        rintro ⟨y,t⟩ ⟨hy,ht,ht'⟩
        have heq : y = x := hy
        subst y
        exact (he x t).lt_of_not_ge fun hm => hε.not_ge (by
          simpa [huniq x t ht hm] using (show ε ≤ dist t (s x) from ht')))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hou.mem_nhds (hu' (mem_singleton x)))
    refine ⟨δ,hδ,fun y hy => by
      by_contra! hy'
      exact (he y (s x)).not_gt (hsub (show (y,s y) ∈ u ×ˢ v from
        ⟨hball hy,hv ⟨Ioo_subset_Icc_self (hs y),hy'⟩⟩))⟩
  let g (x : ℝ) := s x - s (x+π)
  have cg : Continuous g := by unfold g; fun_prop
  have same (x : ℝ) : s (x+π+π) = s x :=
    huniq x _ (Ioo_subset_Icc_self (hs _)) (by simpa only [hn,neg_neg] using he (x+π+π) (s x))
  have ge : g (0+π) = -g 0 := by unfold g; rw [same]; ring
  obtain ⟨x,_,hx⟩ := intermediate_value_uIcc (a := 0) (b := 0+π) cg.continuousOn
    (show (0:ℝ) ∈ uIcc (g 0) (g (0+π)) by rw [ge,mem_uIcc]; rcases le_total 0 (g 0) with h|h <;> grind)
  have eq := sub_eq_zero.mp (show s x - s (x+π) = 0 from hx)
  obtain ⟨y,hy⟩ := hh x
  have hm := he (x+π) a
  rw [hn,hn,← eq] at hm
  linarith [he x y]

private lemma inflection {g w H r : ℝ → ℝ} {b c : ℝ} (hr : ∀ t, 0 < r t)
    (hh : ∀ t, HasDerivAt H (g t / r t) t) (hd : ∀ t, HasDerivAt g (w t) t)
    (hm : ∀ t, H t ≤ H b) (hz : g b = 0) (hw : w b = 0)
    (hc : HasDerivAt w c b) : c = 0 := by
  by_contra hn
  obtain ⟨δ,hδ,hne⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (hc.eventually_ne (c := 0) hn))
  have h2 : deriv (deriv g) b = c := by
    rw [show deriv g = w from funext fun t => (hd t).deriv,hc.deriv]
  have h1 : deriv g b = 0 := (hd b).deriv.trans hw
  have ht (t : ℝ) (h : |t-b| < δ) (hnt : t ≠ b) : g t ≠ 0 := by
    intro he
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
    rw [abs_lt] at h
    rcases lt_or_gt_of_ne hnt with hlt|hlt
    · obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_zero hlt hg.continuousOn
        (he.trans hz.symm) (fun x _ => hd x)
      exact hne u (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,h.1])
        hu.2.ne he'
    · obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_zero hlt hg.continuousOn
        (hz.trans he.symm) (fun x _ => hd x)
      exact hne u (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,h.2])
        hu.1.ne' he'
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  rcases lt_or_gt_of_ne hn with h|h
  · have hmax := isLocalMax_of_deriv_deriv_neg (h2.trans_lt h) h1 (hd b).continuousAt
    obtain ⟨d,hp,he⟩ := Metric.eventually_nhds_iff.mp hmax
    let a := b - min d δ / 2
    have hba : a < b := by unfold a; linarith [lt_min hp hδ]
    obtain ⟨t,hs,e⟩ := exists_hasDerivAt_eq_slope H _ hba hH.continuousOn (fun x _ => hh x)
    have hm' : |t-b| < min d δ := by
      rw [abs_lt]; unfold a at hs; constructor <;> linarith [hs.1,hs.2,lt_min hp hδ]
    have hle : g t ≤ g b := he (by rw [Real.dist_eq]; exact hm'.trans_le (min_le_left _ _))
    have hge : 0 ≤ g t / r t := e.symm ▸ div_nonneg (sub_nonneg.mpr (hm a)) (sub_nonneg.mpr hba.le)
    have hv := (le_div_iff₀ (hr t)).mp hge
    exact ht t (hm'.trans_le (min_le_right _ _)) hs.2.ne (by linarith)
  · have hmin := isLocalMin_of_deriv_deriv_pos (h.trans_eq h2.symm) h1 (hd b).continuousAt
    obtain ⟨d,hp,he⟩ := Metric.eventually_nhds_iff.mp hmin
    let a := b + min d δ / 2
    have hba : b < a := by unfold a; linarith [lt_min hp hδ]
    obtain ⟨t,hs,e⟩ := exists_hasDerivAt_eq_slope H _ hba hH.continuousOn (fun x _ => hh x)
    have hm' : |t-b| < min d δ := by
      rw [abs_lt]; unfold a at hs; constructor <;> linarith [hs.1,hs.2,lt_min hp hδ]
    have hle : g b ≤ g t := he (by rw [Real.dist_eq]; exact hm'.trans_le (min_le_left _ _))
    have hge : g t / r t ≤ 0 := e.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm a)) (sub_nonneg.mpr hba.le))
    have hv := (div_le_iff₀ (hr t)).mp hge
    exact ht t (hm'.trans_le (min_le_right _ _)) hs.1.ne' (by linarith)

private lemma linear_zero {y z k : ℝ → ℝ} (hk : Continuous k) (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (k t * y t) t) {b : ℝ} (h1 : y b = 0) (h2 : z b = 0) :
    ∀ t, y t = 0 := by
  let E (t : ℝ) := y t ^ 2 + z t ^ 2
  let B (t : ℝ) := ∫ s in (0:ℝ)..t, |1 + k s|
  have hb : E b = 0 := by simp [E,h1,h2]
  have hd (t : ℝ) : HasDerivAt E (2*(1+k t)*y t*z t) t := by
    apply (((hy t).pow 2).add ((hz t).pow 2)).congr_deriv
    norm_num; ring
  have db (t : ℝ) : HasDerivAt B |1+k t| t :=
    (((continuous_const.add hk).abs).integral_hasStrictDerivAt 0 t).hasDerivAt
  have bd (t : ℝ) : |2*(1+k t)*y t*z t| ≤ |1+k t| * E t := by
    rw [show 2*(1+k t)*y t*z t = (1+k t)*(2*y t*z t) by ring,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold E
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (y t+z t)],by nlinarith [sq_nonneg (y t-z t)]⟩
  intro t
  suffices E t ≤ 0 by unfold E at this; nlinarith [sq_nonneg (z t)]
  rcases le_total t b with h|h
  · have m : Monotone (fun s => exp (B s) * E s) := by
      apply monotone_of_deriv_nonneg
      · exact fun s => ((db s).exp.mul (hd s)).differentiableAt
      intro s
      rw [((db s).exp.fun_mul (hd s)).deriv,mul_assoc,← mul_add]
      exact mul_nonneg (exp_pos _).le (by linarith [(abs_le.mp (bd s)).1])
    have e := m h
    simp only [hb,mul_zero] at e
    exact nonpos_of_mul_nonpos_right e (exp_pos _)
  · have m : Antitone (fun s => exp (-B s) * E s) := by
      apply antitone_of_deriv_nonpos
      · exact fun s => ((db s).neg.exp.mul (hd s)).differentiableAt
      intro s
      have hneg : HasDerivAt (fun x => -B x) (-|1+k s|) s := (db s).neg
      rw [(hneg.exp.fun_mul (hd s)).deriv,mul_assoc,← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [(abs_le.mp (bd s)).2])
    have e := m h
    simp only [hb,mul_zero] at e
    exact nonpos_of_mul_nonpos_right e (exp_pos _)

omit [FiniteDimensional ℝ V] in
private lemma projDeriv {f : ℝ → V} {v : V} {s : ℝ} (n : V) (h : HasDerivAt f v s) :
    HasDerivAt (fun t => ⟪n,f t⟫) ⟪n,v⟫ s := by
  simpa using (hasDerivAt_const s n).inner ℝ h

private lemma notFlat {f v G : ℝ → V} {k : ℝ → ℝ} (hk : Continuous k)
    (hf : Continuous f) (hn : ∀ s, f s ≠ 0) (hd : ∀ s, HasDerivAt f (v s) s)
    (hg : ∀ s, HasDerivAt G (unitV (f s)) s)
    (hT : 0 < T) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {e d : V} (hsq : ∀ t, ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2)
    (n : V) (hpl : ∃ A B : ℝ, A^2+B^2=1 ∧ n = A • e + B • d)
    (q : ℝ) (hdd : ∀ t, HasDerivAt (fun u => ⟪n,v u⟫)
      (k t * ⟪n,f t⟫ - q / ‖f t‖) t) (b : ℝ) (hm : ∀ t, ⟪n,G t⟫ ≤ ⟪n,G b⟫) :
    ⟪n,f b⟫ = 0 ∧ ⟪n,v b⟫ ≠ 0 := by
  have hr (t : ℝ) := norm_pos_iff.mpr (hn t)
  have hh (t : ℝ) : HasDerivAt (fun u => ⟪n,G u⟫) (⟪n,f t⟫ / ‖f t‖) t := by
    simpa [unitV,real_inner_smul_right,div_eq_inv_mul] using projDeriv n (hg t)
  have h0 := (show IsLocalMax (fun t => ⟪n,G t⟫) b from Eventually.of_forall hm).hasDerivAt_eq_zero (hh b)
  have h1 := (div_eq_zero_iff.mp h0).resolve_right (hr b).ne'
  refine ⟨h1,fun hw => ?_⟩
  have h2 := inflection hr hh (fun t => projDeriv n (hd t)) hm h1 hw (hdd b)
  rw [h1,mul_zero,zero_sub,neg_eq_zero,div_eq_zero_iff] at h2
  have he := h2.resolve_right (hr b).ne'
  subst q
  have hl := linear_zero hk (fun t => projDeriv n (hd t)) (fun t => by
    simpa using hdd t) h1 hw
  obtain ⟨A,B,hAB,rfl⟩ := hpl
  let m := (-B) • e + A • d
  have hu := unitCont hf hn
  obtain ⟨t,_,ht⟩ := meanZero hT ((innerSL ℝ m).continuous.comp hu) (by
    change (∫ t in (0:ℝ)..T, innerSL ℝ m (unitV (f t))) = 0
    rw [(innerSL ℝ m).intervalIntegral_comp_comm (hu.intervalIntegrable _ _),hz,map_zero])
  change ⟪m,unitV (f t)⟫ = 0 at ht
  rw [unitV,real_inner_smul_right] at ht
  have ht' := (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (hr t).ne')
  specialize hl t
  simp only [m,inner_add_left,real_inner_smul_left] at ht' hl
  have hx : ⟪e,f t⟫ = 0 := by linear_combination A*hl - B*ht' - ⟪e,f t⟫*hAB
  have hy : ⟪d,f t⟫ = 0 := by linear_combination B*hl + A*ht' - ⟪d,f t⟫*hAB
  have h := hsq t
  rw [hx,hy] at h
  nlinarith [hr t]

def normal (e d : V) (x : ℝ) := cos x • e + sin x • d

private lemma supporting {f v : ℝ → V} {k : ℝ → ℝ} (hk : Continuous k)
    (hf : Continuous f) (hv : Continuous v) (hn : ∀ s, f s ≠ 0)
    (hd : ∀ s, HasDerivAt f (v s) s)
    (hT : 0 < T) (hp : Periodic f T) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {e d : V} (hee : ‖e‖ = 1) (hdd : ‖d‖ = 1) (hed : ⟪e,d⟫ = 0)
    (hsq : ∀ t, ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2)
    (q : V → ℝ) (hacc : ∀ n t, HasDerivAt (fun u => ⟪n,v u⟫)
      (k t * ⟪n,f t⟫ - q n / ‖f t‖) t)
    {l : ℝ} (ho : Optimal T l V) (he : mass T v = l * mass T f) :
    ∃ H : ℝ → ℝ → ℝ, (∀ x t, HasDerivAt (H x)
      (⟪normal e d x,f t⟫ / ‖f t‖) t) ∧
      (∀ a, ∃ x, (∀ t, H x t ≤ H x a) ∧ ⟪normal e d x,f a⟫ = 0 ∧
        ⟪normal e d x,v a⟫ ≠ 0) ∧
      (∀ x a b, a < b → b < a + T → (∀ t, H x t ≤ H x a) → (∀ t, H x t ≤ H x b) → False) := by
  let u (s : ℝ) := unitV (f s)
  let G (s : ℝ) := ∫ t in (0:ℝ)..s, u t
  let H (x s : ℝ) := ⟪normal e d x,G s⟫
  have hu : Continuous u := unitCont hf hn
  have hg (s : ℝ) : HasDerivAt G (unitV (f s)) s := (hu.integral_hasStrictDerivAt 0 s).hasDerivAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have pg : Periodic G T := by
    intro t
    have h := (hp.comp unitV).intervalIntegral_add_eq t 0
    change (∫ s in t..t+T, u s) = (∫ s in (0:ℝ)..0+T, u s) at h
    rw [zero_add,show (∫ s in (0:ℝ)..T, u s) = 0 from hz] at h
    unfold G
    rw [← intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 0 t)
      (hu.intervalIntegrable t (t+T)),h,add_zero]
  have ph (x : ℝ) : Periodic (H x) T := fun t => by unfold H; rw [pg t]
  have nf (x b : ℝ) (hm : ∀ t, H x t ≤ H x b) :=
    notFlat hk hf hn hd hg hT hz hsq (normal e d x)
      ⟨cos x,sin x,Real.cos_sq_add_sin_sq x,rfl⟩ _ (hacc _) b hm
  have nod (x a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
      (hma : ∀ t, H x t ≤ H x a) (hmb : ∀ t, H x t ≤ H x b) : False := by
    have huN : ‖normal e d x‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simp [normal,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
        hed,norm_smul,hee,hdd,Real.norm_eq_abs,sq_abs]
    apply (nf x b hmb).2
    refine flipArc ha hab hb hf hv hd (by simpa using hp 0) hn hz ho he _
      huN (nf x a hma).1 (nf x b hmb).1 ?_
    have eab : (∫ t in a..b, unitV (f t)) = G b - G a :=
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 0 a)
        (hu.intervalIntegrable a b))
    rw [eab,inner_sub_right,sub_eq_zero]
    exact le_antisymm (hma b) (hmb a)
  have uniq (x a b : ℝ) (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T)
      (h1 : ∀ t, H x t ≤ H x a) (h2 : ∀ t, H x t ≤ H x b) : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · exact (nod x a b ha.1 h hb.2 h1 h2).elim
    · exact h
    · exact (nod x b a hb.1 h ha.2 h2 h1).elim
  refine ⟨H,fun x t => ?_,fun a => ?_,?_⟩
  · simpa [H,unitV,div_eq_inv_mul,real_inner_smul_right] using projDeriv (normal e d x) (hg t)
  · obtain ⟨x,hx⟩ := support (H := H) hT (by unfold H uncurry normal; fun_prop)
      ph (by intro x t; simp [H,normal,cos_add_pi,sin_add_pi,inner_add_left,
        real_inner_smul_left]; ring) uniq a
    exact ⟨x,hx,nf x a hx⟩
  intro x a b hab hb hma hmb
  obtain ⟨s,hs,m,em⟩ := wrap hT 0 a
  obtain ⟨t,ht,n,en⟩ := wrap hT 0 b
  rw [zero_add] at hs ht
  have est := uniq x s t hs ht (fun y => (hma y).trans (by rw [em,(ph x).zsmul m s]))
    (fun y => (hmb y).trans (by rw [en,(ph x).zsmul n t]))
  exact hab.ne (once (left_mem_Ico.mpr (by linarith)) ⟨hab.le,hb⟩ hT (n-m)
    (by rw [em,en,est,sub_smul]; abel))

private lemma polar {x y u v r : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (u t) t)
    (hy : ∀ t, HasDerivAt y (v t) t) (hu : Continuous u) (hv : Continuous v)
    (hr : ∀ t, 0 < r t) (hs : ∀ t, r t ^ 2 = x t ^ 2 + y t ^ 2) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ ((x t * v t - y t * u t) / r t ^ 2) t) ∧
      (∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t)) := by
  have rd (t : ℝ) : HasDerivAt r ((x t * u t + y t * v t) / r t) t := by
    have hd := (((hx t).pow 2).add ((hy t).pow 2)).sqrt
      (show x t^2+y t^2 ≠ 0 by rw [← hs t]; exact pow_ne_zero 2 (hr t).ne')
    have sqr (s : ℝ) : √(x s^2 + y s^2) = r s := by rw [← hs,Real.sqrt_sq (hr s).le]
    simp only [Pi.add_apply,Pi.pow_apply,sqr] at hd
    apply hd.congr_deriv
    push_cast
    have := hr t
    field_simp
  have cx := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have cy := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have cr := continuous_iff_continuousAt.mpr fun t => (rd t).continuousAt
  let w (t : ℝ) := (x t * v t - y t * u t) / r t ^ 2
  have cw : Continuous w := ((cx.mul hv).sub (cy.mul hu)).div (cr.pow 2)
    fun t => pow_ne_zero 2 (hr t).ne'
  let z : ℂ := ⟨x 0,y 0⟩
  have hnr : ‖z‖ = r 0 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(x 0*x 0 + y 0*y 0) = r 0
    rw [← sq,← sq,← hs,Real.sqrt_sq (hr _).le]
  let θ (t : ℝ) := (∫ s in (0:ℝ)..t, w s) + z.arg
  have hd (t : ℝ) : HasDerivAt θ (w t) t :=
    (cw.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const _
  refine ⟨θ,hd,?_⟩
  let D (t : ℝ) := (x t * cos (θ t) + y t * sin (θ t)) / r t
  have dd (t : ℝ) : HasDerivAt D 0 t := by
    refine ((((hx t).mul (hd t).cos).add ((hy t).mul (hd t).sin)).fun_div
      (rd t) (hr t).ne').congr_deriv ?_
    dsimp only [w,Pi.add_apply,Pi.mul_apply]
    have := hr t
    field_simp
    rw [hs t]
    ring
  have h0 : D 0 = 1 := by
    have hc := Complex.norm_mul_cos_arg z
    have hsi := Complex.norm_mul_sin_arg z
    rw [hnr] at hc hsi
    change r 0 * cos z.arg = x 0 at hc
    change r 0 * sin z.arg = y 0 at hsi
    unfold D
    rw [show θ 0 = z.arg by simp [θ],div_eq_iff (hr _).ne']
    rw [← hc,← hsi]
    nlinarith [congrArg (fun a => r 0 * a) (cos_sq_add_sin_sq z.arg)]
  intro t
  have ht : D t = 1 := (is_const_of_deriv_eq_zero
    (fun s => (dd s).differentiableAt) (fun s => (dd s).deriv) t 0).trans h0
  unfold D at ht
  rw [div_eq_iff (hr t).ne',one_mul] at ht
  have hh : (x t - r t * cos (θ t))^2 + (y t - r t * sin (θ t))^2 = 0 := by
    linear_combination -hs t - 2*r t*ht + r t^2 * cos_sq_add_sin_sq (θ t)
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (y t-r t*sin (θ t))]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (x t-r t*cos (θ t))])⟩

private lemma oneTurn {θ r w : ℝ → ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 < T)
    (_hr : ∀ t, 0 < r t) (rd : Differentiable ℝ r)
    (hd : ∀ t, HasDerivAt θ (w t) t) (hw : Continuous w) (h0 : 0 ≤ w 0)
    (hp : ∀ t, cos (θ (t+T)) = cos (θ t) ∧ sin (θ (t+T)) = sin (θ t))
    (hH : ∀ x t, HasDerivAt (H x) (cos (θ t - x)) t)
    (hs : ∀ t, ∃ x, (∀ s, H x s ≤ H x t) ∧ cos (θ t - x) = 0 ∧
      ∃ z ≠ (0:ℝ), HasDerivAt (fun s => r s * cos (θ s - x)) z t)
    (hu : ∀ x a b, a < b → b < a + T → (∀ t, H x t ≤ H x a) → (∀ t, H x t ≤ H x b) → False) :
    (∀ t, 0 < w t) ∧ (∀ t, θ (t+T) = θ t + 2 * π) := by
  have hn (t : ℝ) : w t ≠ 0 := by
    obtain ⟨x,_,hc,z,hz,hg⟩ := hs t
    intro h
    have eq := hg.unique ((rd t).hasDerivAt.fun_mul ((hd t).sub_const x).cos)
    exact hz (by simpa [hc,h] using eq)
  have hw' (t : ℝ) : 0 < w t := by
    by_contra! h
    obtain ⟨s,_,he⟩ := intermediate_value_uIcc (a := 0) (b := t) hw.continuousOn
      (show (0:ℝ) ∈ uIcc (w 0) (w t) from mem_uIcc.mpr (.inr ⟨h,h0⟩))
    exact hn s he
  have hs' (t : ℝ) : ∃ x, (∀ s, H x s ≤ H x t) ∧ cos (θ t - x) = 0 ∧
      sin (θ t - x) = 1 := by
    obtain ⟨x,hm,hc,_⟩ := hs t
    refine ⟨x,hm,hc,?_⟩
    have hsq := sin_sq_add_cos_sq (θ t-x)
    rw [hc] at hsq
    suffices 0 ≤ sin (θ t-x) by nlinarith
    by_contra! h
    have dg : deriv (H x) = fun s => cos (θ s-x) := funext fun s => (hH x s).deriv
    have hd2 : 0 < deriv (deriv (H x)) t := by
      rw [dg,((hd t).sub_const x).cos.deriv]
      exact mul_pos (neg_pos.mpr h) (hw' t)
    have hmin := isLocalMin_of_deriv_deriv_pos hd2 (by rw [dg];exact hc) (hH x t).continuousAt
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hmin
    let u := t + min δ T / 2
    have ht : t < u := by unfold u; linarith [lt_min hδ hT]
    have hu' : u < t + T := by unfold u; linarith [min_le_right δ T]
    have hle : H x t ≤ H x u := hb (by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht)]
      unfold u
      linarith [min_le_left δ T])
    exact hu x t u ht hu' hm (fun s => (hm s).trans hle)
  have inc : StrictMono θ := strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; exact hw' t
  refine ⟨hw',fun t => ?_⟩
  have hc : cos (θ (t+T)-θ t) = 1 := by
    rw [cos_sub,(hp t).1,(hp t).2,← sq,← sq,cos_sq_add_sin_sq]
  obtain ⟨m,hm⟩ := (cos_eq_one_iff _).mp hc
  have hm0 : (0:ℝ) < (m:ℝ) := pos_of_mul_pos_left ((sub_pos.mpr (inc
    (show t < t+T by linarith))).trans_eq hm.symm) (by positivity)
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by
    have : (0:ℤ) < m := by exact_mod_cast hm0
    exact_mod_cast (show (1:ℤ) ≤ m by omega)
  have hle : θ t + 2*π ≤ θ (t+T) := by nlinarith [pi_pos]
  apply le_antisymm _ hle
  by_contra! h
  have ct : Continuous θ := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨b,hb,hθ⟩ := intermediate_value_Icc (show t ≤ t+T by linarith) ct.continuousOn
    (show θ t + 2*π ∈ Icc (θ t) (θ (t+T)) from ⟨by linarith [pi_pos],h.le⟩)
  obtain ⟨x,hx,xc,xs⟩ := hs' t
  obtain ⟨y,hy,yc,ys⟩ := hs' b
  have hxy (s : ℝ) : cos (θ s-x) = cos (θ s-y) := by
    rw [hθ,add_sub_right_comm,cos_add_two_pi] at yc
    rw [hθ,add_sub_right_comm,sin_add_two_pi] at ys
    rw [show θ s - x = (θ s-θ t) + (θ t-x) by ring,
      show θ s - y = (θ s-θ t) + (θ t-y) by ring,cos_add,cos_add,xc,yc,xs,ys]
  have hdif (s : ℝ) : HasDerivAt (fun s => H x s - H y s) 0 s :=
    ((hH x s).sub (hH y s)).congr_deriv (sub_eq_zero.mpr (hxy s))
  have ht : t < b := hb.1.lt_of_ne fun e => by rw [← e] at hθ; linarith [pi_pos]
  have hbt : b < t+T := hb.2.lt_of_ne fun e => by rw [e] at hθ; linarith
  refine hu x t b ht hbt hx fun s => ?_
  have eq := is_const_of_deriv_eq_zero (fun u => (hdif u).differentiableAt)
    (fun u => (hdif u).deriv) s b
  change H x s - H y s = H x b - H y b at eq
  linarith [hy s]

private def Orbit : Prop :=
    ∃ (c P : ℝ) (Y₁ Y₂ θ : ℝ → ℝ), c ≠ 0 ∧ 0 < P ∧
      (∀ t, HasDerivAt Y₁ (deriv Y₁ t) t ∧ HasDerivAt Y₂ (deriv Y₂ t) t ∧
        HasDerivAt (deriv Y₁) (-Y₁ t - c * Y₂ t ^ 2 / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t ∧
        HasDerivAt (deriv Y₂) (-Y₂ t + c * (Y₁ t * Y₂ t) / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t) ∧
      Periodic Y₁ P ∧ Periodic Y₂ P ∧ (∀ t, 0 < Y₁ t ^ 2 + Y₂ t ^ 2) ∧
      (∀ t, HasDerivAt θ (deriv θ t) t) ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + P) = θ t + 2 * π) ∧
      (∀ t, Y₁ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * cos (θ t) ∧
            Y₂ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * sin (θ t)) ∧
      ∫ t in (0 : ℝ)..P, Y₁ t / √(Y₁ t ^ 2 + Y₂ t ^ 2) = 0

private lemma rescale (hT : 0 < T) {l ν : ℝ} (hl : 0 < l) (hn : 0 < ν)
    {x y r u v θ w : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : ∀ t, HasDerivAt u (-l * x t - ν * y t^2 / r t^3) t)
    (hv : ∀ t, HasDerivAt v (-l * y t + ν * (x t * y t) / r t^3) t)
    (px : Periodic x T) (py : Periodic y T)
    (hr : ∀ t, 0 < r t) (hs : ∀ t, r t^2 = x t^2 + y t^2)
    (hd : ∀ t, HasDerivAt θ (w t) t) (hw : ∀ t, 0 < w t)
    (hp : ∀ t, θ (t+T) = θ t + 2*π)
    (hc : ∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t))
    (hz : ∫ t in (0:ℝ)..T, x t / r t = 0) : Orbit := by
  let a := √l
  have ha : 0 < a := Real.sqrt_pos_of_pos hl
  have h2 : a^2 = l := Real.sq_sqrt hl.le
  let S (f : ℝ → ℝ) (t : ℝ) := f (t/a)
  have d (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t) (t : ℝ) :
      HasDerivAt (S f) (g (t/a) / a) t := by
    apply ((h (t/a)).comp t ((hasDerivAt_id' t).div_const a)).congr_deriv
    ring
  have de (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t) :
      deriv (S f) = fun t => g (t/a)/a := funext fun t => (d _ _ h t).deriv
  have per (t : ℝ) : (t + T*a)/a = t/a + T := by rw [add_div,mul_div_cancel_right₀ _ ha.ne']
  have rad (t : ℝ) : √(S x t ^ 2 + S y t ^ 2) = r (t/a) := by
    unfold S
    rw [← hs,Real.sqrt_sq (hr _).le]
  refine ⟨ν/l,T*a,S x,S y,S θ,(div_pos hn hl).ne',mul_pos hT ha,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    refine ⟨(d _ _ hx t).differentiableAt.hasDerivAt,(d _ _ hy t).differentiableAt.hasDerivAt,?_,?_⟩
    · rw [de _ _ hx,rad]
      apply ((d _ _ hu t).div_const a).congr_deriv
      unfold S
      have := hr (t/a)
      rw [← h2]
      field_simp
    · rw [de _ _ hy,rad]
      apply ((d _ _ hv t).div_const a).congr_deriv
      unfold S
      have := hr (t/a)
      rw [← h2]
      field_simp
  · intro t; unfold S; rw [per,px _]
  · intro t; unfold S; rw [per,py _]
  · intro t; unfold S; rw [← hs]; exact pow_pos (hr _) _
  · exact fun t => (d _ _ hd t).differentiableAt.hasDerivAt
  · intro t; rw [de _ _ hd]; exact div_pos (hw _) ha
  · intro t; unfold S; rw [per,hp]
  · intro t; rw [rad]; exact hc _
  · simp_rw [rad]
    change (∫ t in (0:ℝ)..T*a, x (t/a) / r (t/a)) = 0
    rw [intervalIntegral.integral_comp_div (fun s => x s / r s) ha.ne',
      zero_div,mul_div_cancel_right₀ _ ha.ne',hz,smul_zero]

private lemma fromPlanar {f v : ℝ → V} (hf : Continuous f) (hv : Continuous v)
    (hn : ∀ s, f s ≠ 0) (hd : ∀ s, HasDerivAt f (v s) s)
    (hT : 0 < T) (hp : Periodic f T) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {e d : V} (hee : ‖e‖ = 1) (hdd : ‖d‖ = 1) (hed : ⟪e,d⟫ = 0)
    (hsq : ∀ t, ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2)
    (hdir : 0 ≤ ⟪e,f 0⟫ * ⟪d,v 0⟫ - ⟪d,f 0⟫ * ⟪e,v 0⟫)
    {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν)
    (ho : Optimal T l V) (he : mass T v = l * mass T f)
    (hacc : ∀ n t, HasDerivAt (fun u => ⟪n,v u⟫)
      ((-l + ν * ⟪e,f t⟫ / ‖f t‖^3) * ⟪n,f t⟫ - ν * ⟪n,e⟫ / ‖f t‖) t) :
    Orbit := by
  let x (t : ℝ) := ⟪e,f t⟫
  let y (t : ℝ) := ⟪d,f t⟫
  let u (t : ℝ) := ⟪e,v t⟫
  let z (t : ℝ) := ⟪d,v t⟫
  let r (t : ℝ) := ‖f t‖
  have hr (t : ℝ) : 0 < r t := norm_pos_iff.mpr (hn t)
  have hx (t : ℝ) : HasDerivAt x (u t) t := projDeriv e (hd t)
  have hy (t : ℝ) : HasDerivAt y (z t) t := projDeriv d (hd t)
  have cu : Continuous u := (innerSL ℝ e).continuous.comp hv
  have cz : Continuous z := (innerSL ℝ d).continuous.comp hv
  have rc : Continuous r := hf.norm
  have rsq (t : ℝ) : r t ^ 2 = x t ^ 2 + y t ^ 2 := hsq t
  obtain ⟨θ,ht,hpol⟩ := polar hx hy cu cz hr rsq
  let w (t : ℝ) := (x t * z t - y t * u t) / r t ^ 2
  have wc : Continuous w := by
    have cx : Continuous x := (innerSL ℝ e).continuous.comp hf
    have cy : Continuous y := (innerSL ℝ d).continuous.comp hf
    exact ((cx.mul cz).sub (cy.mul cu)).div (rc.pow 2) fun t => pow_ne_zero _ (hr t).ne'
  have hk : Continuous (fun t => -l + ν * ⟪e,f t⟫ / ‖f t‖^3) := by
    have cx : Continuous (fun t => ⟪e,f t⟫) := (innerSL ℝ e).continuous.comp hf
    have cν : Continuous (fun t => ν * ⟪e,f t⟫) := continuous_const.mul cx
    have cr : Continuous (fun t => ‖f t‖ ^ 3) := hf.norm.pow 3
    exact (continuous_const (y := -l)).add (cν.div cr fun t =>
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (hn t)))
  obtain ⟨H,hH,hs,hu⟩ := supporting hk hf hv hn hd hT hp hz hee hdd hed hsq
    (fun n => ν * ⟪n,e⟫) hacc ho he
  have rr : Differentiable ℝ r := (show Differentiable ℝ f from
    fun t => (hd t).differentiableAt).norm ℝ hn
  have hnrm (a t : ℝ) : ⟪normal e d a,f t⟫ = r t * cos (θ t - a) := by
    rw [normal,inner_add_left,real_inner_smul_left,real_inner_smul_left,cos_sub]
    change cos a * x t + sin a * y t = _
    rw [(hpol t).1,(hpol t).2]
    ring
  have ph (t : ℝ) : cos (θ (t+T)) = cos (θ t) ∧ sin (θ (t+T)) = sin (θ t) := by
    have pr : r (t+T) = r t := by unfold r; rw [hp t]
    have px : x (t+T) = x t := by unfold x; rw [hp t]
    have py : y (t+T) = y t := by unfold y; rw [hp t]
    rw [(hpol _).1,(hpol t).1,pr] at px
    rw [(hpol _).2,(hpol t).2,pr] at py
    exact ⟨mul_left_cancel₀ (hr t).ne' px,mul_left_cancel₀ (hr t).ne' py⟩
  have ht' := oneTurn (H := H) hT hr rr ht wc (div_nonneg hdir (sq_nonneg _)) ph
    (fun a t => (hH a t).congr_deriv (by rw [hnrm,mul_div_cancel_left₀ _ (hr t).ne'])) (by
      intro t
      obtain ⟨a,hm,hg,hv'⟩ := hs t
      rw [hnrm] at hg
      refine ⟨a,hm,(mul_eq_zero.mp hg).resolve_left (hr t).ne',_,hv',?_⟩
      exact (projDeriv (normal e d a) (hd t)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => (hnrm a s).symm)) hu
  refine rescale hT hl hν hx hy ?_ ?_ (hp.comp (innerSL ℝ e)) (hp.comp (innerSL ℝ d))
    hr rsq ht ht'.1 ht'.2 hpol ?_
  · intro t
    apply (hacc e t).congr_deriv
    rw [real_inner_self_eq_norm_sq,hee]
    change (-l + ν * x t / r t ^ 3) * x t - ν * 1 ^ 2 / r t = _
    have := hr t
    field_simp
    linear_combination -ν * rsq t
  · intro t
    apply (hacc d t).congr_deriv
    rw [real_inner_comm e d,hed]
    unfold r x y
    ring
  · have hh := (innerSL ℝ e).intervalIntegral_comp_comm ((unitCont hf hn).intervalIntegrable
      (μ := volume) 0 T)
    rw [hz,map_zero] at hh
    simpa [unitV,x,r,real_inner_smul_right,div_eq_inv_mul] using hh

private lemma finish {f v : ℝ → V} {e d : V} {l ν : ℝ}
    (hT : 0 < T) (hl : 0 < l) (hν : 0 < ν)
    (hee : ‖e‖ = 1) (hdd : ‖d‖ = 1) (hed : ⟪e,d⟫ = 0)
    (ho : Optimal T l V)
    (hfT : f T = f 0) (hvT : Periodic v T)
    (hn : ∀ s, f s ≠ 0) (hd : ∀ s, HasDerivAt f (v s) s)
    (ha : ∀ s, HasDerivAt v (-(l • f s) - ‖f s‖⁻¹ •
      (ν • e - ⟪unitV (f s),ν • e⟫ • unitV (f s))) s)
    (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0)
    (hpl : ∀ t ∈ Ioo 0 T, f t = ⟪e,f t⟫ • e + ⟪d,f t⟫ • d) : Orbit := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  have hp : Periodic f T := by
    have dh (t : ℝ) : HasDerivAt (fun s => f (s+T) - f s) 0 t := by
      have h := (hd (t+T)).scomp t ((hasDerivAt_id' t).add_const T)
      exact (h.sub (hd t)).congr_deriv (by simp [hvT t])
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (dh s).differentiableAt)
      (fun s => (dh s).deriv) t 0
    simpa [hfT,sub_eq_zero] using h
  have hacc (n : V) (t : ℝ) : HasDerivAt (fun u => ⟪n,v u⟫)
      ((-l + ν * ⟪e,f t⟫ / ‖f t‖^3) * ⟪n,f t⟫ - ν * ⟪n,e⟫ / ‖f t‖) t := by
    apply (projDeriv n (ha t)).congr_deriv
    simp only [unitV,inner_sub_right,inner_neg_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (f t) e]
    have := norm_pos_iff.mpr (hn t)
    field_simp
    ring
  have en : mass T v = l * mass T f := by
    have dg (t : ℝ) : HasDerivAt (fun s => ⟪f s,v s⟫)
        (‖v t‖^2 - l * ‖f t‖^2) t := by
      apply ((hd t).inner ℝ (ha t)).congr_deriv
      simp only [unitV,inner_sub_right,inner_neg_right,real_inner_smul_left,
        real_inner_smul_right,real_inner_self_eq_norm_sq]
      have := norm_pos_iff.mpr (hn t)
      field_simp
      ring
    have hc : Continuous (fun t => l * ‖f t‖^2) := continuous_const.mul (hf.norm.pow 2)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
      (fun t _ => dg t) (((hv.norm.pow 2).sub hc).intervalIntegrable _ _)
    rw [hfT,show v T = v 0 by simpa using hvT 0,sub_self,
      intervalIntegral.integral_sub ((show Continuous (fun t => ‖v t‖ ^ 2) from
        hv.norm.pow 2).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hi
    exact sub_eq_zero.mp hi
  have hs (t : ℝ) : ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2 := by
    obtain ⟨s,hs,m,rfl⟩ := wrap hT 0 t
    rw [hp.zsmul m s]
    have hp' : EqOn f (fun u => ⟪e,f u⟫ • e + ⟪d,f u⟫ • d) (Ioo 0 T) :=
      fun t ht => hpl t ht
    have heq := hp'.closure hf (by fun_prop)
    rw [closure_Ioo hT.ne] at heq
    rw [zero_add] at hs
    conv_lhs => rw [heq (Ico_subset_Icc_self hs)]
    simp [norm_add_sq_real,norm_smul,hee,hdd,real_inner_smul_left,real_inner_smul_right,
      hed,Real.norm_eq_abs,sq_abs]
  rcases le_total 0 (⟪e,f 0⟫ * ⟪d,v 0⟫ - ⟪d,f 0⟫ * ⟪e,v 0⟫) with h|h
  · exact fromPlanar hf hv hn hd hT hp hz hee hdd hed hs h hl hν ho en hacc
  · exact fromPlanar hf hv hn hd hT hp hz hee (d := -d) (by simpa using hdd)
      (by simp [hed]) (fun t => by simpa using hs t)
      (by simp only [inner_neg_left]; linarith) hl hν ho en hacc

end Oval
end

open Oval

theorem OMA.r383_H3 : OMA.R_aist_ovals_problem_benguria_loss_R2.H3 := by
  intro m _ V p2 mu ev en sg adm fc q h v e d ν hadm hl _ hmin he hd hed hν hpl hn hp ha hz
  have hT : 0 < p2 := mul_pos (show (0:ℝ) < 2 by norm_num) Real.pi_pos
  have ho : Optimal p2 (en h) V := by
    refine opt hT (en h) ?_
    intro q' k hk hk' hk0 hm hu
    exact hmin q' k ⟨hk,hk',hk0,hm,hu⟩
  exact finish (f := ev q h) (v := v) hT hl hν he hd hed ho
    (by simp only [ev,hadm.2.2.1,intervalIntegral.integral_same]) hp hn
    (fun s => (ha s).1) (fun s => (ha s).2) hz (fun t ht => (hpl t ht).1)

end R383_H3

/- ===== verbatim: proofs/aist-ovals-problem-benguria-loss.R2.H4.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H4

/-!
# Step Proof for the Benguria-Loss Ovals Conjecture (H4)

Source: https://arxiv.org/abs/2609.10775 (problem statement)
Proof follows:
- Durvudkhan Suragan, *A Proof of the Ovals Conjecture*, arXiv:2611.31665 (2026)
- Jochen Denzler, *Existence and Regularity for a Curvature Dependent Variational Problem*,
  arXiv:1301.6322 (2013) / Trans. Amer. Math. Soc. 367 (2015), 3829-3845

Self-contained Lean 4 / Mathlib proof of `H4`.
-/
open scoped BigOperators Real
open Filter Topology MeasureTheory Set intervalIntegral
namespace OvalsProof
lemma linear_ode_unique_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (_hle : t₀ ≤ t₁) (A : ℝ → E →L[ℝ] E) (g : ℝ → E) {x y : ℝ → E}
    (hA : ContinuousOn A (Icc t₀ t₁))
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t)+g t) (Icc t₀ t₁) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t)+g t) (Icc t₀ t₁) t)
    (h0 : x t₀=y t₀) : EqOn x y (Icc t₀ t₁):=by
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hA
  set K : NNReal:=⟨max M 0, le_max_right M 0⟩
  let f : ℝ → E:=fun t => x t-y t
  have hf_cont : ContinuousOn f (Icc t₀ t₁):=fun t ht =>
    ((hx t ht).sub (hy t ht)).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt f (A t (f t)) (Ici t) t:=by
    intro t ht
    have hd:=(hx t ⟨ht.1, ht.2.le⟩).sub (hy t ⟨ht.1, ht.2.le⟩)
    have hsub_eq : (A t (x t)+g t)-(A t (y t)+g t)=A t (f t):=by
      simp [f, map_sub]
    rw [hsub_eq] at hd
    exact hd.mono_of_mem_nhdsWithin (by
      have : Icc t t₁ ∈ 𝓝[≥] t:=Icc_mem_nhdsGE ht.2
      exact Filter.mem_of_superset this (Icc_subset_Icc_left ht.1))
  have hbd : ∀ t ∈ Ico t₀ t₁, ‖A t (f t)‖ ≤ (K : ℝ)*‖f t‖:=by
    intro t ht
    calc ‖A t (f t)‖ ≤ ‖A t‖*‖f t‖:=ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ)*‖f t‖:=mul_le_mul_of_nonneg_right
          ((hM t ⟨ht.1, ht.2.le⟩).trans (le_max_left M 0)) (norm_nonneg _)
  have hgron:=norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (K:=K) (ε:=0)
    hf_cont hf_deriv (by simp [f, h0]) (fun t ht => by simpa using hbd t ht)
  intro t ht
  have:=hgron t ht
  simp only [gronwallBound_ε0_δ0, norm_le_zero_iff] at this
  exact sub_eq_zero.mp this
lemma antitoneOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b):=by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b:=by simpa [interior_Icc] using hx
      exact ((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b:=by simpa [interior_Icc] using hx
      rw [((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).deriv]
      exact hnp x hi)
lemma hda_neg {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => -f u) (-f') s:=by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine hf.neg.congr fun t => ?_
  simp only [smul_eq_mul]; ring
lemma hda_const_sub {f : ℝ → ℝ} {f' : ℝ} (c s : ℝ) (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => c-f u) (-f') s:=by
  simpa [sub_eq_add_neg] using (hda_neg hf).const_add c
section RelaxedVar
lemma clm_comp_memLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : MemLp f 2 μ) : MemLp (fun x => L (f x)) 2 μ :=
  (hf.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => L.le_opNorm (f x))
lemma memLp_inner_int {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun s => inner ℝ (f s) (g s)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    ((continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun s => norm_inner_le_norm (f s) (g s))
lemma memLp_union_set {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {s t : Set ℝ} (hs_m : MeasurableSet s) (ht_m : MeasurableSet t) {f : ℝ → E}
    (hs : MemLp f 2 (μ.restrict s)) (ht : MemLp f 2 (μ.restrict t)) :
    MemLp f 2 (μ.restrict (s ∪ t)):=by
  have h1 : MemLp (Set.indicator s f) 2 (μ.restrict (s ∪ t)):=by
    rw [memLp_indicator_iff_restrict hs_m, Measure.restrict_restrict hs_m,
      Set.inter_eq_self_of_subset_left Set.subset_union_left]
    exact hs
  have h2 : MemLp (Set.indicator sᶜ f) 2 (μ.restrict (s ∪ t)):=by
    rw [memLp_indicator_iff_restrict hs_m.compl, Measure.restrict_restrict hs_m.compl]
    exact ht.mono_measure (Measure.restrict_mono (show sᶜ ∩ (s ∪ t) ⊆ t from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
  exact (h1.add h2).ae_eq (Eventually.of_forall fun x => by
    by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs])
lemma continuousOn_memLp_Ioc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioc a b)):=by
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)
end RelaxedVar
section RelaxedVarB
lemma h1_ibp {a b : ℝ} (hab : a ≤ b) {g h h' : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b))
    (hh : ∀ s ∈ Icc a b, HasDerivAt h (h' s) s)
    (hh' : ContinuousOn h' (Icc a b)) :
    ∫ s in a..b, h' s*(∫ t in a..s, g t) =
      h b*(∫ t in a..b, g t) - ∫ t in a..b, h t*g t:=by
  let μI : Measure ℝ:=volume.restrict (Ioc a b)
  let K : ℝ → ℝ → ℝ:=fun s t => if t ≤ s then h' s*g t else 0
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hh'
  set M' : ℝ:=max M 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μI.prod μI):=by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => h' p.1) (μI.prod μI) :=
      (hh'.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (μI.prod μI) :=
      hg.aestronglyMeasurable.comp_snd
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    exact (h1.mul h2).indicator hset |>.congr (Eventually.of_forall fun p => by
      simp [Function.uncurry, K, Set.indicator])
  have hK_int : Integrable (Function.uncurry K) (μI.prod μI):=by
    have hdom : Integrable (fun p : ℝ × ℝ => M'*‖g p.2‖) (μI.prod μI) :=
      (integrable_const M').mul_prod hg.norm
    refine hdom.mono' hK_meas ?_
    have hmem1 : ∀ᵐ p ∂(μI.prod μI), p.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem1] with p hp
    simp only [Function.uncurry, K]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM p.1 (Ioc_subset_Icc_self hp)).trans (le_max_left M 0)) (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hswap:=integral_integral_swap hK_int
  have hlhs : ∫ s, ∫ t, K s t ∂μI ∂μI = ∫ s in a..b, h' s*(∫ t in a..s, g t):=by
    rw [integral_of_le hab]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsub : ∫ t, K s t ∂μI = ∫ t in Ioc a s, h' s*g t:=by
      have : ∫ t, K s t ∂μI = ∫ t, Set.indicator (Iic s) (fun t => h' s*g t) t ∂μI:=by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ≤ s <;> simp [K, Set.indicator, ht]
      rw [this, MeasureTheory.integral_indicator measurableSet_Iic]
      congr 1; simp only [μI, Measure.restrict_restrict measurableSet_Iic]
      congr 1; ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hsub, MeasureTheory.integral_const_mul, ← integral_of_le hs.1.le]
  have hrhs : ∫ t, ∫ s, K s t ∂μI ∂μI=h b*(∫ t in a..b, g t) - ∫ t in a..b, h t*g t:=by
    have hinner : ∫ t, ∫ s, K s t ∂μI ∂μI = ∫ t in Ioc a b, (h b-h t)*g t:=by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsub : ∫ s, K s t ∂μI = ∫ s in Ioc t b, h' s*g t:=by
        have h1 : ∫ s, K s t ∂μI = ∫ s, Set.indicator (Ici t) (fun s => h' s*g t) s ∂μI:=by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
          by_cases hs : t ≤ s <;> simp [K, Set.indicator, hs]
        rw [h1, MeasureTheory.integral_indicator measurableSet_Ici]
        have hset_eq : Ici t ∩ Ioc a b=Ico t b ∪ {b}:=by
          ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_union, mem_Ico, mem_singleton_iff]
          constructor
          · rintro ⟨h1, _, h3⟩
            rcases h3.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨h1, hlt⟩
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2.le⟩
            · exact ⟨ht.2, lt_of_lt_of_le ht.1 ht.2, le_rfl⟩
        have hvol_eq : (volume.restrict (Ici t ∩ Ioc a b))=volume.restrict (Ioc t b):=by
          rw [show volume.restrict (Ici t ∩ Ioc a b)=volume.restrict (Icc t b) by
            congr 1; ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩⟩]
          exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
        simp only [μI, Measure.restrict_restrict measurableSet_Ici, hvol_eq]
      rw [hsub, MeasureTheory.integral_mul_const, ← integral_of_le ht.2]
      have hftc:=integral_eq_sub_of_hasDerivAt_of_le ht.2
        (fun s hs => (hh s ⟨ht.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hh s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩)
        ((hh'.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2)
      rw [hftc]
    rw [hinner]
    have h1 : IntegrableOn (fun t => h b*g t) (Ioc a b):=hg.const_mul (h b)
    have hhc : ContinuousOn h (Icc a b):=fun s hs => (hh s hs).continuousAt.continuousWithinAt
    have h2 : IntegrableOn (fun t => h t*g t) (Ioc a b):=by
      obtain ⟨H, hH⟩:=isCompact_Icc.exists_bound_of_continuousOn hhc
      refine (hg.norm.const_mul (max H 0)).mono'
        ((hhc.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).mul hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hH t (Ioc_subset_Icc_self ht)).trans (le_max_left H 0)) (norm_nonneg _)
    have heq : (fun t => (h b-h t)*g t)=fun t => h b*g t-h t*g t:=by ext t; ring
    rw [heq, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
      integral_of_le hab, integral_of_le hab]
  rw [← hlhs, ← hrhs]
  exact hswap
end RelaxedVarB
section RelaxedVarC
structure H1Per (m : ℕ) where
  ψ₀ : EuclideanSpace ℝ (Fin m)
  g : ℝ → EuclideanSpace ℝ (Fin m)
  hg_per : Function.Periodic g (2*π)
  hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2*π)))
  hmean : ∫ t in (0 : ℝ)..2*π, g t=0
noncomputable def perWrap {E : Type*} (g : ℝ → E) (s : ℝ) : E :=
  g (toIcoMod Real.two_pi_pos 0 s)
lemma perWrap_periodic {E : Type*} (g : ℝ → E) : Function.Periodic (perWrap g) (2*π):=by
  intro s
  simp only [perWrap, toIcoMod_add_right]
lemma perWrap_eq_on_Ico {E : Type*} (g : ℝ → E) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (2*π)) :
    perWrap g s=g s:=by
  have hs' : s ∈ Ico (0 : ℝ) (0+2*π):=by simpa [zero_add] using hs
  simp only [perWrap, (toIcoMod_eq_self Real.two_pi_pos).mpr hs']
lemma perWrap_ae_eq {E : Type*} (g : ℝ → E) :
    perWrap g =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))] g:=by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact perWrap_eq_on_Ico g ⟨hs.1.le, hs.2⟩
namespace H1Per
variable {m : ℕ}
noncomputable def eval (ψ : H1Per m) (s : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ψ.ψ₀ + ∫ t in (0 : ℝ)..s, ψ.g t
lemma hg_int_Ioc (ψ : H1Per m) : IntegrableOn ψ.g (Ioc (0 : ℝ) (2*π)) :=
  ψ.hg_mem.integrable one_le_two
lemma hg_int_any (ψ : H1Per m) (a b : ℝ) : IntervalIntegrable ψ.g volume a b:=by
  have hint_per : ∀ k : ℤ, IntervalIntegrable ψ.g volume (k*(2*π)) ((k+1)*(2*π)):=by
    intro k
    have h0 : IntervalIntegrable ψ.g volume 0 (2*π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ψ.hg_int_Ioc
    have hshift:=h0.comp_sub_right (k*(2*π))
    have heq : (fun t => ψ.g (t-(k : ℝ)*(2*π))) = ψ.g:=funext fun t => by
      have hp:=ψ.hg_per.int_mul (-k) t
      simpa [zsmul_eq_mul, sub_eq_add_neg] using hp
    rw [heq] at hshift
    simpa [add_mul, one_mul, zero_add, add_comm] using hshift
  have hint_floor : ∀ n : ℕ, IntervalIntegrable ψ.g volume (-(n : ℝ)*(2*π)) ((n : ℝ)*(2*π)):=by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : IntervalIntegrable ψ.g volume (-((n : ℝ)+1)*(2*π)) (-(n : ℝ)*(2*π)):=by
        have hp:=hint_per (-(n : ℤ)-1)
        push_cast at hp
        convert hp using 2 <;> ring
      have hR : IntervalIntegrable ψ.g volume ((n : ℝ)*(2*π)) (((n : ℝ)+1)*(2*π)):=by
        have hp:=hint_per (n : ℤ)
        push_cast at hp
        exact hp
      have hcat:=(hL.trans ih).trans hR
      simpa [Nat.cast_succ] using hcat
  obtain ⟨N, hN⟩:=exists_nat_ge (max |a| |b| / (2*π))
  have h2pi : (0 : ℝ) < 2*π:=Real.two_pi_pos
  have ha_mem : a ∈ uIcc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)):=by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |a| ≤ (N : ℝ)*(2*π):=by
      have:=(div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  have hb_mem : b ∈ uIcc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)):=by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |b| ≤ (N : ℝ)*(2*π):=by
      have:=(div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  exact (hint_floor N).mono_set (uIcc_subset_uIcc ha_mem hb_mem)
lemma eval_sub (ψ : H1Per m) (a b : ℝ) : ψ.eval b - ψ.eval a = ∫ t in a..b, ψ.g t:=by
  dsimp only [eval]
  rw [add_sub_add_left_eq_sub, ← integral_add_adjacent_intervals
    (ψ.hg_int_any 0 a) (ψ.hg_int_any a b), add_sub_cancel_left]
lemma eval_periodic (ψ : H1Per m) : Function.Periodic ψ.eval (2*π):=by
  intro s
  have hdiff : ψ.eval (s+2*π) - ψ.eval s = ∫ t in s..s+2*π, ψ.g t :=
    ψ.eval_sub s (s+2*π)
  have hper:=ψ.hg_per.intervalIntegral_add_eq s 0
  rw [zero_add, ψ.hmean] at hper
  exact sub_eq_zero.mp (hdiff.trans hper)
lemma eval_continuous (ψ : H1Per m) : Continuous ψ.eval:=by
  rw [continuous_iff_continuousAt]
  intro s
  have hprim:=continuousOn_primitive_interval (μ:=volume)
    (a:=s-1) (b:=s+1)
    (by
      rw [uIcc_of_le (by linarith)]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (ψ.hg_int_any (s-1) (s+1))).congr_set_ae Ioc_ae_eq_Icc.symm)
  have hcont : ContinuousAt (fun x => ψ.eval (s-1) + ∫ t in (s-1)..x, ψ.g t) s :=
    continuousAt_const.add ((hprim.continuousAt (by
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith))))
  have heq' : ψ.eval=fun x => ψ.eval (s-1) + ∫ t in (s-1)..x, ψ.g t :=
    funext fun x => eq_add_of_sub_eq' (ψ.eval_sub (s-1) x)
  rw [heq']; exact hcont
noncomputable def energy (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2*π, ‖ψ.g s‖ ^ 2
noncomputable def mass (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2*π, ‖ψ.eval s‖ ^ 2
lemma H1Per.hg_mem_Ioc {m : ℕ} (ψ : H1Per m) (a b : ℝ) :
    MemLp ψ.g 2 (volume.restrict (Ioc a b)):=by
  have h2pi:=Real.two_pi_pos
  have hcov : ∀ k : ℤ, MemLp ψ.g 2 (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)))):=by
    intro k
    have hmp:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
      (measurableEmbedding_addRight _)
    have hset : (fun x : ℝ => x + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
        Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)):=by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π))))
        (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
      have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
        (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
      rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
        Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)) from hset] at h0
      exact h0
    have hpull : MemLp (fun x => ψ.g (x + -(k : ℝ)*(2*π))) 2
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)))) :=
      ψ.hg_mem.comp_measurePreserving hmp'
    exact hpull.ae_eq (Eventually.of_forall fun x => by
      have hp:=ψ.hg_per.int_mul (-k) x
      simpa [zsmul_eq_mul, neg_mul] using hp)
  obtain ⟨N, hN⟩:=exists_nat_ge (max |a| |b| / (2*π))
  have hfin : ∀ n : ℕ, MemLp ψ.g 2 (volume.restrict (Ioc (-(n : ℝ)*(2*π)) ((n : ℝ)*(2*π)))):=by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : MemLp ψ.g 2 (volume.restrict (Ioc (-((n : ℝ)+1)*(2*π)) (-(n : ℝ)*(2*π)))):=by
        have hp:=hcov (-(n : ℤ)-1); push_cast at hp
        have h1 : (-(n : ℝ)-1)*(2*π) = -((n : ℝ)+1)*(2*π):=by ring
        have h2 : (-(n : ℝ)-1+1)*(2*π) = -(n : ℝ)*(2*π):=by ring
        rwa [h1, h2] at hp
      have hR : MemLp ψ.g 2 (volume.restrict (Ioc ((n : ℝ)*(2*π)) (((n : ℝ)+1)*(2*π)))):=by
        have hp:=hcov (n : ℤ); push_cast at hp; exact hp
      have hU:=memLp_union_set measurableSet_Ioc (measurableSet_Ioc.union measurableSet_Ioc) hL
        (memLp_union_set measurableSet_Ioc measurableSet_Ioc ih hR)
      refine hU.mono_measure (Measure.restrict_mono (show Ioc (-((n : ℕ).succ : ℝ)*(2*π)) (((n : ℕ).succ : ℝ)*(2*π)) ⊆ _ from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
      push_cast at hx1 hx2
      by_cases h1 : x ≤ -(n : ℝ)*(2*π)
      · exact Or.inl ⟨by linarith, h1⟩
      · by_cases h2 : x ≤ (n : ℝ)*(2*π)
        · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr ⟨lt_of_not_ge h2, by linarith⟩)
  refine (hfin N).mono_measure (Measure.restrict_mono (show Ioc a b ⊆ Ioc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)) from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
  have ha_bd : |a| ≤ (N : ℝ)*(2*π) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
  have hb_bd : |b| ≤ (N : ℝ)*(2*π) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
  exact ⟨by linarith [(abs_le.mp ha_bd).1], by linarith [(abs_le.mp hb_bd).2]⟩
noncomputable def shift (ψ : H1Per m) (t₀ : ℝ) : H1Per m where
  ψ₀:=ψ.eval t₀
  g:=fun s => ψ.g (s+t₀)
  hg_per:=fun s => by simpa [add_assoc, add_comm, add_left_comm] using ψ.hg_per (s+t₀)
  hg_mem:=by
    have hmp:=(measurePreserving_add_right volume t₀).restrict_preimage_emb (measurableEmbedding_addRight t₀)
    have hset : (fun s : ℝ => s+t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc 0 (2*π):=by
      ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc (0 : ℝ) (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from hset] at h0
      exact h0
    exact (H1Per.hg_mem_Ioc ψ t₀ (t₀+2*π)).comp_measurePreserving hmp'
  hmean:=by
    have h:=integral_comp_add_right ψ.g t₀ (a:=(0 : ℝ)) (b:=2*π)
    rw [zero_add, add_comm (2*π) t₀, ψ.hg_per.intervalIntegral_add_eq t₀ 0, zero_add, ψ.hmean] at h
    exact h
lemma shift_eval (ψ : H1Per m) (t₀ s : ℝ) : (ψ.shift t₀).eval s = ψ.eval (s+t₀):=by
  have h:=integral_comp_add_right ψ.g t₀ (a:=(0 : ℝ)) (b:=s)
  rw [zero_add] at h
  have hsub:=ψ.eval_sub t₀ (s+t₀)
  change ψ.eval t₀ + ∫ t in (0 : ℝ)..s, ψ.g (t+t₀) = ψ.eval (s+t₀)
  rw [h, ← hsub, add_sub_cancel]
lemma shift_energy (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).energy = ψ.energy:=by
  have h:=integral_comp_add_right (fun s => ‖ψ.g s‖ ^ 2) t₀ (a:=(0 : ℝ)) (b:=2*π)
  have hper : Function.Periodic (fun s => ‖ψ.g s‖ ^ 2) (2*π):=fun s => by simp [ψ.hg_per s]
  rw [zero_add, add_comm (2*π) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
lemma shift_mass (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).mass = ψ.mass:=by
  have hper : Function.Periodic (fun s => ‖ψ.eval s‖ ^ 2) (2*π):=fun s => by simp [ψ.eval_periodic s]
  dsimp only [mass]
  simp_rw [shift_eval]
  have h:=integral_comp_add_right (fun s => ‖ψ.eval s‖ ^ 2) t₀ (a:=(0 : ℝ)) (b:=2*π)
  rw [zero_add, add_comm (2*π) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
noncomputable def signVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  open Classical in if v=0 then 0 else ‖v‖⁻¹ • v
def Admissible (ψ : H1Per m) : Prop :=
  ψ.mass=1 ∧ ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
    AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → u s=signVec (ψ.eval s)) ∧
    ∫ s in (0 : ℝ)..2*π, u s=0
lemma Admissible.shift {ψ : H1Per m} (hψ : ψ.Admissible) (t₀ : ℝ) : (ψ.shift t₀).Admissible:=by
  obtain ⟨hmass, u, hum, hubd, husgn, huint⟩:=hψ
  let uExt:=perWrap u
  refine ⟨by rw [shift_mass]; exact hmass, fun s => uExt (s+t₀), ?_, ?_, ?_, ?_⟩
  ·
    have hqmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have hm:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at hm
      exact hm
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hu_ae : uExt =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))] u:=perWrap_ae_eq u
    have hu_meas : AEStronglyMeasurable uExt (volume.restrict (Ioc (0 : ℝ) (2*π))):=hum.congr hu_ae.symm
    have hcov : ∀ k : ℤ, AEStronglyMeasurable uExt
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))):=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      have h:=hu_meas.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
      exact h.congr (Eventually.of_forall fun x => by
        have hp:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using hp)
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have hm_t0 : AEStronglyMeasurable uExt (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      let s1:=Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)
      let s2:=Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π)
      have h1 : AEStronglyMeasurable (Set.indicator s1 uExt) (volume.restrict (s1 ∪ s2)):=by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left Set.subset_union_left]
        exact hcov k
      have h2 : AEStronglyMeasurable (Set.indicator s1ᶜ uExt) (volume.restrict (s1 ∪ s2)):=by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc.compl, Measure.restrict_restrict measurableSet_Ioc.compl]
        exact (by simpa [Int.cast_add, Int.cast_one] using hcov (k+1) : AEStronglyMeasurable uExt (volume.restrict s2)).mono_measure
          (Measure.restrict_mono (show s1ᶜ ∩ (s1 ∪ s2) ⊆ s2 from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
      have hu:=(h1.add h2).congr (Eventually.of_forall fun x => by
        by_cases hx : x ∈ s1
        · change Set.indicator s1 uExt x+Set.indicator s1ᶜ uExt x=uExt x
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by simp [hx]), add_zero]
        · change Set.indicator s1 uExt x+Set.indicator s1ᶜ uExt x=uExt x
          rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (by simp [hx]), zero_add])
      exact hu.mono_measure (Measure.restrict_mono hsub_u le_rfl)
    exact hm_t0.comp_quasiMeasurePreserving hqmp.quasiMeasurePreserving
  ·
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hbd0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖uExt s‖ ≤ 1:=by
      filter_upwards [perWrap_ae_eq u, hubd] with s hs hb; change ‖perWrap u s‖ ≤ 1; rwa [hs]
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))),
        ‖uExt s‖ ≤ 1:=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hbd0] with x hx
      have hp : uExt (x + -(k : ℝ)*(2*π))=uExt x:=by
        have:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [hp] at hx
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π))), ‖uExt x‖ ≤ 1:=by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k+1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀+2*π))), ‖uExt x‖ ≤ 1 :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    exact hmp.quasiMeasurePreserving.ae h_t0
  ·
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hsgn0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → uExt s=signVec (ψ.eval s):=by
      filter_upwards [perWrap_ae_eq u, husgn] with s hs hsg hne; change perWrap u s=_; rw [hs]; exact hsg hne
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))),
        ψ.eval s ≠ 0 → uExt s=signVec (ψ.eval s):=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hsgn0] with x hx
      have h1 : uExt (x + -(k : ℝ)*(2*π))=uExt x:=by
        have:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      have h2 : ψ.eval (x + -(k : ℝ)*(2*π)) = ψ.eval x:=by
        have:=ψ.eval_periodic.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [h1, h2] at hx
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π))),
        ψ.eval x ≠ 0 → uExt x=signVec (ψ.eval x):=by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k+1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀+2*π))), ψ.eval x ≠ 0 → uExt x=signVec (ψ.eval x) :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    have h:=hmp.quasiMeasurePreserving.ae h_t0
    filter_upwards [h] with s hs; simpa [shift_eval] using hs
  ·
    have h:=integral_comp_add_right uExt t₀ (a:=(0 : ℝ)) (b:=2*π)
    rw [zero_add, add_comm (2*π) t₀, (perWrap_periodic u).intervalIntegral_add_eq t₀ 0, zero_add] at h
    rw [h, integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_congr_ae (perWrap_ae_eq u),
      ← integral_of_le Real.two_pi_pos.le, huint]
end H1Per
end RelaxedVarC
section RelaxedVarD
lemma H1Per.signVec_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖H1Per.signVec v‖ ≤ 1:=by
  classical
  unfold H1Per.signVec
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
lemma H1Per.signVec_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    H1Per.signVec v=‖v‖⁻¹ • v:=by
  classical
  simp [H1Per.signVec, hv]
lemma H1Per.signVec_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (v : E) :
    H1Per.signVec (c • v)=H1Per.signVec v:=by
  classical
  unfold H1Per.signVec
  by_cases hv : v=0
  · simp [hv]
  · have hcv : c • v ≠ 0:=smul_ne_zero hc.ne' hv
    simp only [hv, hcv, ↓reduceIte, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
    congr 1; field_simp [hc.ne']
noncomputable def H1Per.smul {m : ℕ} (c : ℝ) (ψ : H1Per m) : H1Per m where
  ψ₀:=c • ψ.ψ₀
  g:=fun s => c • ψ.g s
  hg_per:=fun s => by simp [ψ.hg_per s]
  hg_mem:=ψ.hg_mem.const_smul c
  hmean:=by rw [intervalIntegral.integral_smul, ψ.hmean, smul_zero]
lemma H1Per.smul_eval {m : ℕ} (c : ℝ) (ψ : H1Per m) (s : ℝ) :
    (ψ.smul c).eval s=c • ψ.eval s:=by
  simp only [H1Per.eval, H1Per.smul, intervalIntegral.integral_smul, smul_add]
lemma H1Per.smul_mass {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).mass=c ^ 2 * ψ.mass:=by
  simp only [H1Per.mass, H1Per.smul_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.smul_energy {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).energy=c ^ 2 * ψ.energy:=by
  simp only [H1Per.energy, H1Per.smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.Admissible.smul_pos {m : ℕ} {ψ : H1Per m} {c : ℝ} (hc : 0 < c)
    (hm : (ψ.smul c).mass=1)
    (hu : ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
      AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → u s=H1Per.signVec (ψ.eval s)) ∧
      ∫ s in (0 : ℝ)..2*π, u s=0) :
    (ψ.smul c).Admissible:=by
  obtain ⟨u, hum, hubd, husgn, huint⟩:=hu
  refine ⟨hm, u, hum, hubd, ?_, huint⟩
  filter_upwards [husgn] with s hs hne
  rw [H1Per.smul_eval] at hne ⊢
  have hv : ψ.eval s ≠ 0:=fun h => hne (by simp [h])
  rw [hs hv, H1Per.signVec_smul_pos hc]
end RelaxedVarD
section EulerLagrange
lemma du_bois_reymond_Icc {m : ℕ} {c d : ℝ} (hcd : c < d)
    {g f : ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : MemLp g 2 (volume.restrict (Ioc c d)))
    (hf : ContinuousOn f (Icc c d))
    (hvar : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t=0 →
      ∫ s in c..d, inner ℝ (g s) (h s) = ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t)) :
    ∃ avg : EuclideanSpace ℝ (Fin m),
      ∀ᵐ s ∂(volume.restrict (Ioc c d)), g s=avg - ∫ t in c..s, f t:=by
  let F : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∫ t in c..s, f t
  have hF_d : ∀ s ∈ Icc c d, HasDerivWithinAt F (f s) (Icc c d) s:=fun s hs => by
    let fExt : ℝ → EuclideanSpace ℝ (Fin m):=fun x => f (max c (min d x))
    have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d:=fun x =>
      ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
    have hfExt_cont : Continuous fExt:=hf.comp_continuous hclamp_cont hclamp_mem
    have hhd:=integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
      (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
    have heq_s : fExt s=f s:=by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
    have hhd' : HasDerivWithinAt (fun x => ∫ t in c..x, fExt t) (f s) (Icc c d) s:=by
      rw [heq_s] at hhd; exact hhd.hasDerivWithinAt
    refine hhd'.congr (fun x hx => integral_congr fun t ht => ?_) ?_
    · rw [uIcc_of_le hx.1] at ht; simp [fExt, min_eq_right (ht.2.trans hx.2), max_eq_right ht.1]
    · exact integral_congr fun t ht => by
        rw [uIcc_of_le hs.1] at ht; simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
  have hF_cont : ContinuousOn F (Icc c d):=fun s hs => (hF_d s hs).continuousWithinAt
  have hF_mem : MemLp F 2 (volume.restrict (Ioc c d)):=continuousOn_memLp_Ioc hF_cont
  have hibp_vec : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t=0 →
      ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) = -(∫ s in c..d, inner ℝ (F s) (h s)):=by
    intro h hh h0
    have hh_L1 : IntegrableOn h (Ioc c d):=hh.integrable one_le_two
    have hcoord_ibp : ∀ i : Fin m,
        ∫ s in c..d, f s i*(∫ t in c..s, h t i) = -(∫ s in c..d, F s i*h s i):=by
      intro i
      let fExt : ℝ → ℝ:=fun x => f (max c (min d x)) i
      have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
        continuous_const.max (continuous_const.min continuous_id)
      have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d:=fun x =>
        ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
      have hfExt_cont : Continuous fExt :=
        ((EuclideanSpace.proj i).continuous.comp_continuousOn hf).comp_continuous hclamp_cont hclamp_mem
      let FExt : ℝ → ℝ:=fun x => ∫ t in c..x, fExt t
      have hFExt_d : ∀ s ∈ Icc c d, HasDerivAt FExt (f s i) s:=fun s hs => by
        have hd:=integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
          (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
        have heq : fExt s=f s i:=by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
        rwa [heq] at hd
      have hFExt_eq : ∀ s ∈ Icc c d, FExt s=F s i:=fun s hs => by
        have hc_eq : FExt s = ∫ t in c..s, f t i :=
          integral_congr fun t ht => by
            rw [uIcc_of_le hs.1] at ht
            simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
        rw [hc_eq]
        exact ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((hf.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable (μ:=volume)))
      have hhi : IntegrableOn (fun t => h t i) (Ioc c d) :=
        (clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two
      have hfi_c : ContinuousOn (fun s => f s i) (Icc c d):=(EuclideanSpace.proj i).continuous.comp_continuousOn hf
      have h_ibp:=h1_ibp hcd.le hhi hFExt_d hfi_c
      have hhi0 : ∫ t in c..d, h t i=0:=by
        have:=(EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr hh_L1)
        simpa [h0] using this
      rw [hhi0, mul_zero, zero_sub] at h_ibp
      have hcongr : ∫ s in c..d, FExt s*h s i = ∫ s in c..d, F s i*h s i :=
        integral_congr fun s hs => by rw [uIcc_of_le hcd.le] at hs; rw [hFExt_eq s hs]
      rwa [hcongr] at h_ibp
    have hi_L : ∀ i : Fin m, IntervalIntegrable (fun s => f s i*(∫ t in c..s, h t i)) volume c d:=fun i => by
      have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t i) (Icc c d):=by
        have hi_i : IntegrableOn (fun t => h t i) (uIcc c d) volume:=by
          rw [uIcc_of_le hcd.le]
          exact IntegrableOn.congr_set_ae ((clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two) Ioc_ae_eq_Icc.symm
        have:=continuousOn_primitive_interval (μ:=volume) hi_i
        rwa [uIcc_of_le hcd.le] at this
      exact (((EuclideanSpace.proj i).continuous.comp_continuousOn hf).mul hprim_c).intervalIntegrable_of_Icc hcd.le
    have hi_R : ∀ i : Fin m, IntervalIntegrable (fun s => F s i*h s i) volume c d:=fun i =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr
        ((clm_comp_memLp (EuclideanSpace.proj i) hF_mem).integrable_mul (clm_comp_memLp (EuclideanSpace.proj i) hh))
    have hL_sum : ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) =
        ∑ i : Fin m, ∫ s in c..d, f s i*(∫ t in c..s, h t i):=by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_L i]
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le hcd.le] at hs
      have heq_coord : ∀ i : Fin m, (∫ t in c..s, h t) i = ∫ t in c..s, h t i:=fun i =>
        ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (hh_L1.mono_set (Ioc_subset_Ioc_right hs.2)))).symm
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, heq_coord]
    have hR_sum : ∫ s in c..d, inner ℝ (F s) (h s) =
        ∑ i : Fin m, ∫ s in c..d, F s i*h s i:=by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_R i]
      refine integral_congr fun s _ => ?_
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hL_sum, hR_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hcoord_ibp i
  let k : ℝ → EuclideanSpace ℝ (Fin m):=fun s => g s+F s
  have hk_mem : MemLp k 2 (volume.restrict (Ioc c d)):=hg.add hF_mem
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  let avg : EuclideanSpace ℝ (Fin m):=(d-c)⁻¹ • ∫ t in c..d, k t
  let h : ℝ → EuclideanSpace ℝ (Fin m):=fun s => k s-avg
  have hh_mem : MemLp h 2 (volume.restrict (Ioc c d)):=hk_mem.sub (memLp_const avg)
  have hh_int0 : ∫ t in c..d, h t=0:=by
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hk_mem.integrable one_le_two))
      intervalIntegrable_const, intervalIntegral.integral_const]
    dsimp only [avg]; rw [smul_smul, mul_inv_cancel₀ hdc_pos.ne', one_smul, sub_self]
  have h0_eq : ∫ s in c..d, inner ℝ (k s) (h s)=0:=by
    have hv:=hvar h hh_mem hh_int0
    rw [hibp_vec h hh_mem hh_int0] at hv
    have hi1 : IntervalIntegrable (fun s => inner ℝ (g s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hg hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ (F s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hF_mem hh_mem)
    have hadd : ∫ s in c..d, inner ℝ (k s) (h s) =
        (∫ s in c..d, inner ℝ (g s) (h s)) + ∫ s in c..d, inner ℝ (F s) (h s):=by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact integral_congr fun s _ => inner_add_left _ _ _
    linarith
  have havg_0 : ∫ s in c..d, inner ℝ avg (h s)=0:=by
    have hclm:=(innerSL ℝ avg).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hh_mem.integrable one_le_two))
    have : ∫ s in c..d, inner ℝ avg (h s)=inner ℝ avg (∫ s in c..d, h s):=by
      simpa [innerSL_apply_apply] using hclm
    rw [this, hh_int0, inner_zero_right]
  have hnorm0 : ∫ s in Ioc c d, ‖h s‖ ^ 2=0:=by
    rw [← integral_of_le hcd.le]
    have hi1 : IntervalIntegrable (fun s => inner ℝ (k s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hk_mem hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ avg (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int (memLp_const avg) hh_mem)
    have hsub : ∫ s in c..d, (inner ℝ (k s) (h s)-inner ℝ avg (h s))=0:=by
      rw [intervalIntegral.integral_sub hi1 hi2, h0_eq, havg_0, sub_self]
    rw [← hsub]
    exact integral_congr fun s _ => by
      dsimp only [h]; rw [← inner_sub_left]; exact (real_inner_self_eq_norm_sq _).symm
  have hae:=(MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hh_mem.integrable_norm_pow two_ne_zero)).mp hnorm0
  refine ⟨avg, hae.mono fun s hs => ?_⟩
  have h0 : k s-avg=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hkeq : g s+F s=avg:=sub_eq_zero.mp h0
  exact eq_sub_of_add_eq hkeq
noncomputable def forceTerm {m : ℕ} (μ v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (μ - inner ℝ (H1Per.signVec v) μ • H1Per.signVec v)
noncomputable def dSign {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (w-inner ℝ (H1Per.signVec v) w • H1Per.signVec v)
lemma continuousAt_signVec {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => H1Per.signVec (f t)) s :=
  ((hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hf).congr
    ((hf.eventually_ne hne).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm)
lemma continuousAt_dSign {m : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => dSign (f t) (g t)) s:=by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s:=continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) (g t)) s:=hsgn.inner hg
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hg.sub (hsc.smul hsgn))
lemma continuousAt_forceTerm {m : ℕ} {μ : EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => forceTerm μ (f t)) s:=by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s:=continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) μ) s:=hsgn.inner continuousAt_const
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (continuousAt_const.sub (hsc.smul hsgn))
lemma dSign_self_adjoint {m : ℕ} (μ v w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ μ (dSign v w)=inner ℝ (forceTerm μ v) w:=by
  dsimp only [dSign, forceTerm]
  rw [real_inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_comm μ (H1Per.signVec v)]
  ring
lemma hasDerivAt_signVec {m : ℕ} {v w : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => H1Per.signVec (v+t • w)) (dSign v w) 0:=by
  have hlin : HasDerivAt (fun t : ℝ => v+t • w) w 0:=by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hnorm_pos : 0 < ‖v‖:=norm_pos_iff.mpr hv
  have hsq : HasDerivAt (fun t : ℝ => ‖v+t • w‖ ^ 2) (2*inner ℝ v w) 0:=by
    have heq : (fun t : ℝ => ‖v+t • w‖ ^ 2)=fun t => inner ℝ (v+t • w) (v+t • w):=by
      ext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (hlin.inner ℝ hlin).congr_deriv (by
      simp only [zero_smul, add_zero, real_inner_comm w v]; ring)
  have hnorm : HasDerivAt (fun t : ℝ => ‖v+t • w‖) (inner ℝ v w/‖v‖) 0:=by
    have heq : (fun t : ℝ => ‖v+t • w‖)=fun t => √ (‖v+t • w‖ ^ 2):=by
      ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact (hsq.sqrt (by simpa [zero_smul, add_zero] using (sq_pos_of_pos hnorm_pos).ne')).congr_deriv (by
      simp only [zero_smul, add_zero, Real.sqrt_sq hnorm_pos.le]; field_simp [hnorm_pos.ne'])
  have hinv : HasDerivAt (fun t : ℝ => ‖v+t • w‖⁻¹) (-(inner ℝ v w/‖v‖)/‖v‖ ^ 2) 0 :=
    (hnorm.inv (by simp [hnorm_pos.ne'])).congr_deriv (by simp)
  have hsmul : HasDerivAt (fun t : ℝ => ‖v+t • w‖⁻¹ • (v+t • w)) (dSign v w) 0:=by
    refine (hinv.smul hlin).congr_deriv ?_
    simp only [zero_smul, add_zero, dSign, H1Per.signVec_of_ne_zero hv, smul_sub, smul_smul,
      real_inner_smul_left]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hnorm_pos.ne']
    ring
  have hev : (fun t : ℝ => H1Per.signVec (v+t • w)) =ᶠ[𝓝 0] (fun t : ℝ => ‖v+t • w‖⁻¹ • (v+t • w)):=by
    have hcont : ContinuousAt (fun t : ℝ => v+t • w) 0:=hlin.continuousAt
    have hne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), v+t • w ≠ 0 :=
      (hcont.eventually_ne (by simp [hv]))
    exact hne_ev.mono fun t ht => H1Per.signVec_of_ne_zero ht
  exact hsmul.congr_of_eventuallyEq hev
lemma el_energy_const {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)-forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0) :
    ∃ E : ℝ, ∀ s ∈ Ioo a b,
      (1/2)*‖ψ' s‖ ^ 2+(lam/2)*‖ψ s‖ ^ 2+inner ℝ μ (H1Per.signVec (ψ s))=E:=by
  let En : ℝ → ℝ:=fun s => (1/2)*‖ψ' s‖ ^ 2+(lam/2)*‖ψ s‖ ^ 2+inner ℝ μ (H1Per.signVec (ψ s))
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt En 0 s:=fun s hs => by
    have h1 : HasDerivAt (fun t => (1/2)*‖ψ' t‖ ^ 2) (inner ℝ (ψ' s) (-(lam • ψ s)-forceTerm μ (ψ s))) s:=by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ' t) (ψ' t)) (2*inner ℝ (ψ' s) (-(lam • ψ s)-forceTerm μ (ψ s))) s :=
        ((hd2 s hs).inner ℝ (hd2 s hs)).congr_deriv (by rw [real_inner_comm (-(lam • ψ s)-forceTerm μ (ψ s))]; ring)
      have heq : (fun t => (1/2)*‖ψ' t‖ ^ 2)=fun t => (1/2)*inner ℝ (ψ' t) (ψ' t):=by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (1/2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (lam/2)*‖ψ t‖ ^ 2) (lam*inner ℝ (ψ s) (ψ' s)) s:=by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ t) (ψ t)) (2*inner ℝ (ψ s) (ψ' s)) s :=
        ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have heq : (fun t => (lam/2)*‖ψ t‖ ^ 2)=fun t => (lam/2)*inner ℝ (ψ t) (ψ t):=by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (lam/2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t => inner ℝ μ (H1Per.signVec (ψ t))) (inner ℝ (forceTerm μ (ψ s)) (ψ' s)) s:=by
      have hnorm_p : 0 < ‖ψ s‖:=norm_pos_iff.mpr (hnz s hs)
      have hsq : HasDerivAt (fun t => ‖ψ t‖ ^ 2) (2*inner ℝ (ψ s) (ψ' s)) s:=by
        have heq : (fun t => ‖ψ t‖ ^ 2)=fun t => inner ℝ (ψ t) (ψ t):=by
          ext t; exact (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have hn : HasDerivAt (fun t => ‖ψ t‖) (inner ℝ (ψ s) (ψ' s)/‖ψ s‖) s:=by
        have heq : (fun t => ‖ψ t‖)=fun t => √ (‖ψ t‖ ^ 2):=by
          ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq]; exact (hsq.sqrt (by positivity : ‖ψ s‖ ^ 2 ≠ 0)).congr_deriv (by
          rw [Real.sqrt_sq hnorm_p.le]; field_simp [hnorm_p.ne'])
      have hsd : HasDerivAt (fun t => ‖ψ t‖⁻¹ • ψ t) (dSign (ψ s) (ψ' s)) s:=by
        refine ((hn.inv hnorm_p.ne').smul (hd1 s hs)).congr_deriv ?_
        ext i
        have hne_s:=hnz s hs
        simp only [dSign, H1Per.signVec_of_ne_zero hne_s,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
        dsimp only [Pi.inv_apply]
        have : ‖ψ s‖ ≠ 0:=hnorm_p.ne'
        field_simp [this]
        ring
      have hev : (fun t => H1Per.signVec (ψ t)) =ᶠ[𝓝 s] (fun t => ‖ψ t‖⁻¹ • ψ t) :=
        ((hd1 s hs).continuousAt.eventually_ne (hnz s hs)).mono fun t ht => H1Per.signVec_of_ne_zero ht
      have hinner:=(hasDerivAt_const s μ).inner ℝ (hsd.congr_of_eventuallyEq hev)
      refine hinner.congr_deriv ?_
      rw [inner_zero_left, add_zero, dSign_self_adjoint]
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (ψ' s) (ψ s), real_inner_comm (ψ' s) (forceTerm μ (ψ s))]
    ring
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩:=hne
    refine ⟨En s₀, fun s hs => ?_⟩
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) hs hs₀
  · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ hne⟩
lemma el_stays_in_span3 {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)-forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {w : EuclideanSpace ℝ (Fin m)}
    (hw1 : inner ℝ w (ψ s₀)=0)
    (hw2 : inner ℝ w (ψ' s₀)=0)
    (hw3 : inner ℝ w μ = 0) :
    ∀ s ∈ Ioo a b, inner ℝ w (ψ s)=0:=by
  have hode_dir_gen : ∀ {a' b' : ℝ} {φ φ' : ℝ → EuclideanSpace ℝ (Fin m)},
      (∀ t ∈ Ioo a' b', HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Ioo a' b', HasDerivAt φ' (-(lam • φ t)-forceTerm μ (φ t)) t) →
      (∀ t ∈ Ioo a' b', φ t ≠ 0) →
      ∀ (c d : ℝ), c ≤ d → Icc c d ⊆ Ioo a' b' →
      (inner ℝ w (φ c)=0 ∧ inner ℝ w (φ' c)=0) →
      ∀ s ∈ Icc c d, inner ℝ w (φ s)=0 ∧ inner ℝ w (φ' s)=0:=by
    intro a' b' φ φ' hd1' hd2' hnz' c d hcd hsub ⟨h0, h0'⟩
    let q : ℝ → ℝ:=fun t => -lam+(inner ℝ (H1Per.signVec (φ t)) μ)/‖φ t‖ ^ 2
    have hq_cont : ContinuousOn q (Icc c d):=by
      intro t ht
      have hne : φ t ≠ 0:=hnz' t (hsub ht)
      have hn : ContinuousAt (fun x => ‖φ x‖) t:=(hd1' t (hsub ht)).continuousAt.norm
      have hsgn : ContinuousAt (fun x => H1Per.signVec (φ x)) t :=
        ((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hd1' t (hsub ht)).continuousAt).congr
          (((hd1' t (hsub ht)).continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)
      exact (continuousAt_const.add ((hsgn.inner continuousAt_const).div (hn.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))).continuousWithinAt
    let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ):=fun t =>
      { toFun:=fun v => (v.2, q t*v.1)
        map_add':=fun u v => by ext <;> simp <;> ring
        map_smul':=fun r v => by ext <;> simp <;> ring
        cont:=by fun_prop }
    have hA_cont : ContinuousOn (fun t => A (c+t)) (Icc 0 (d-c)):=by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      have hqc : ContinuousOn (fun x => q (c+x)) (Icc 0 (d-c)) :=
        hq_cont.comp (continuous_const.add continuous_id).continuousOn (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      obtain ⟨δ, hδ, hqd⟩:=Metric.continuousOn_iff.mp hqc t ht ε hε
      refine ⟨δ, hδ, fun x hx hdx => ?_⟩
      have hdiff : ‖A (c+x)-A (c+t)‖ ≤ |q (c+x)-q (c+t)| :=
        ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by
          have hv1 : ‖(A (c+x)-A (c+t)) v‖ = |q (c+x)-q (c+t)| * |v.1|:=by
            show max ‖(v.2-v.2 : ℝ)‖ ‖q (c+x)*v.1-q (c+t)*v.1‖=_
            rw [sub_self, norm_zero, show q (c+x)*v.1-q (c+t)*v.1=(q (c+x)-q (c+t))*v.1 by ring,
              Real.norm_eq_abs, abs_mul, max_eq_right (by positivity)]
          rw [hv1]; exact mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)
      rw [dist_eq_norm]; exact hdiff.trans_lt (by simpa [Real.dist_eq] using hqd x hx hdx)
    have hcomp_add : ∀ {f : ℝ → EuclideanSpace ℝ (Fin m)} {f' : EuclideanSpace ℝ (Fin m)} (t : ℝ),
        HasDerivAt f f' (c+t) → HasDerivAt (fun x => f (c+x)) f' t:=fun t hf => by
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t hf ((hasDerivAt_id t).const_add c)
    let X : ℝ → ℝ × ℝ:=fun t => (inner ℝ w (φ (c+t)), inner ℝ w (φ' (c+t)))
    have hX_d : ∀ t ∈ Icc 0 (d-c), HasDerivWithinAt X (A (c+t) (X t)+0) (Icc 0 (d-c)) t:=by
      intro t ht
      have htm : c+t ∈ Icc c d:=⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : HasDerivAt (fun x => inner ℝ w (φ (c+x))) (inner ℝ w (φ' (c+t))) t:=by
        simpa [inner_zero_left] using (hasDerivAt_const t w).inner ℝ (hcomp_add t (hd1' (c+t) (hsub htm)))
      have h2 : HasDerivAt (fun x => inner ℝ w (φ' (c+x))) (q (c+t)*inner ℝ w (φ (c+t))) t:=by
        have hd:=(hasDerivAt_const t w).inner ℝ (hcomp_add t (hd2' (c+t) (hsub htm)))
        refine hd.congr_deriv ?_
        have hne : φ (c+t) ≠ 0:=hnz' (c+t) (hsub htm)
        rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
        dsimp only [forceTerm, q]
        rw [real_inner_smul_right, inner_sub_right, hw3, zero_sub,
          real_inner_smul_right, H1Per.signVec_of_ne_zero hne, real_inner_smul_right]
        field_simp [norm_ne_zero_iff.mpr hne]; ring
      exact (h1.prodMk h2).hasDerivWithinAt.congr_deriv (by simp [A, X])
    have h0_sol : ∀ t ∈ Icc 0 (d-c), HasDerivWithinAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ)))
        (A (c+t) (0, 0)+0) (Icc 0 (d-c)) t:=fun t _ =>
      (hasDerivWithinAt_const t (Icc 0 (d-c)) ((0 : ℝ), (0 : ℝ))).congr_deriv (by ext <;> simp [A])
    have huniq:=linear_ode_unique_Icc (sub_nonneg.mpr hcd) (fun t => A (c+t)) (fun _ => 0)
      hA_cont hX_d h0_sol (by simp [X, h0, h0'])
    intro s hs
    have heq:=huniq (show s-c ∈ Icc (0 : ℝ) (d-c) from ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 c⟩)
    exact ⟨by simpa [X, add_sub_cancel] using congrArg Prod.fst heq,
           by simpa [X, add_sub_cancel] using congrArg Prod.snd heq⟩
  intro s hs
  by_cases hle : s₀ ≤ s
  · exact (hode_dir_gen hd1 hd2 hnz s₀ s hle (fun t ht => ⟨lt_of_lt_of_le hs₀.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩) ⟨hw1, hw2⟩
      s ⟨hle, le_rfl⟩).1
  · push_neg at hle
    have h:=(hode_dir_gen (a' := -b) (b' := -a) (φ:=fun t => ψ (-t)) (φ':=fun t => -ψ' (-t))
      (fun t ht => by
        have hd:=HasDerivAt.scomp (𝕜:=ℝ) t (hd1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        exact (by simpa [Function.comp_def, neg_one_smul] using hd : HasDerivAt (fun x => ψ (-x)) (-ψ' (-t)) t))
      (fun t ht => by
        have hd:=HasDerivAt.scomp (𝕜:=ℝ) t (hd2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        have hd' : HasDerivAt (fun x => ψ' (-x)) (-(-(lam • ψ (-t))-forceTerm μ (ψ (-t)))) t:=by
          simpa [Function.comp_def, neg_one_smul] using hd
        exact hd'.neg.congr_deriv (by rw [neg_neg]))
      (fun t ht => hnz (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (-s₀) (-s) (by linarith) (fun t ht => ⟨by linarith [ht.1, hs₀.2], by linarith [ht.2, hs.1]⟩)
      ⟨by simpa using hw1, by simp [hw2]⟩ (-s) ⟨by linarith, le_rfl⟩).1
    simpa using h
end EulerLagrange
section LagrangeMult
lemma norm_signVec_sub_le {m : ℕ} {r : ℝ} (hr : 0 < r) {u v : EuclideanSpace ℝ (Fin m)}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖H1Per.signVec u-H1Per.signVec v‖ ≤ 2/r*‖u-v‖:=by
  have hune : u ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  rw [H1Per.signVec_of_ne_zero hune, H1Per.signVec_of_ne_zero hvne]
  have hsplit : ‖u‖⁻¹ • u-‖v‖⁻¹ • v=‖u‖⁻¹ • (u-v)+(‖u‖⁻¹ - ‖v‖⁻¹) • v:=by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖u‖⁻¹ • (u-v)‖ ≤ (1/r)*‖u-v‖:=by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hu) (norm_nonneg _)
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ (1/r)*‖u-v‖:=by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : |‖u‖⁻¹ - ‖v‖⁻¹| = |‖v‖-‖u‖| / (‖u‖*‖v‖):=by
      rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
        abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne))]
    rw [hinv, div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hvne), one_div]
    calc |‖v‖-‖u‖| / ‖u‖ ≤ ‖u-v‖/‖u‖:=by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (norm_nonneg u)
      _ ≤ ‖u-v‖/r:=div_le_div_of_nonneg_left (norm_nonneg _) hr hu
      _=r⁻¹ * ‖u-v‖:=by ring
  calc ‖‖u‖⁻¹ • (u-v)+(‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u-v)‖+‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖:=norm_add_le _ _
    _ ≤ (1/r)*‖u-v‖+(1/r)*‖u-v‖:=add_le_add h1 h2
    _=2/r*‖u-v‖:=by ring
lemma norm_dSign_sub_le {m : ℕ} {r : ℝ} (hr : 0 < r) {u v w : EuclideanSpace ℝ (Fin m)}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖dSign u w-dSign v w‖ ≤ 6/r ^ 2*‖u-v‖*‖w‖:=by
  have hune : u ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  set su:=H1Per.signVec u
  set sv:=H1Per.signVec v
  have hsu : ‖su‖ ≤ 1:=H1Per.signVec_norm_le_one u
  have hsv : ‖sv‖ ≤ 1:=H1Per.signVec_norm_le_one v
  have hsd : ‖su-sv‖ ≤ 2/r*‖u-v‖:=norm_signVec_sub_le hr hu hv
  have hinv_d : |‖u‖⁻¹ - ‖v‖⁻¹| ≤ 1/r ^ 2*‖u-v‖:=by
    rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
      abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne)), abs_sub_comm]
    calc |‖u‖-‖v‖| / (‖u‖*‖v‖)
        ≤ ‖u-v‖/(‖u‖*‖v‖):=div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)
      _ ≤ ‖u-v‖/(r*r):=div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul hu hv hr.le (norm_nonneg u))
      _=1/r ^ 2*‖u-v‖:=by ring
  let pu:=w-inner ℝ su w • su
  let pv:=w-inner ℝ sv w • sv
  have hpu_bd : ‖pu‖ ≤ 2*‖w‖:=by
    calc ‖w-inner ℝ su w • su‖ ≤ ‖w‖ + |inner ℝ su w| * ‖su‖:=by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le w (inner ℝ su w • su)
      _ ≤ ‖w‖+(‖su‖*‖w‖)*‖su‖:=by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ ‖w‖+(1*‖w‖)*1:=by gcongr
      _=2*‖w‖:=by ring
  have hpdiff : ‖pu-pv‖ ≤ 4/r*‖u-v‖*‖w‖:=by
    have heq : pu-pv = -(inner ℝ (su-sv) w • su+inner ℝ sv w • (su-sv)):=by
      dsimp only [pu, pv]; rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [heq, norm_neg]
    have ht1 : ‖inner ℝ (su-sv) w • su‖ ≤ 2/r*‖u-v‖*‖w‖:=by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ (su-sv) w| * ‖su‖ ≤ (‖su-sv‖*‖w‖)*1 :=
            mul_le_mul (abs_real_inner_le_norm _ _) hsu (norm_nonneg _) (by positivity)
        _ ≤ (2/r*‖u-v‖*‖w‖)*1:=by gcongr
        _=_:=mul_one _
    have ht2 : ‖inner ℝ sv w • (su-sv)‖ ≤ 2/r*‖u-v‖*‖w‖:=by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ sv w| * ‖su-sv‖ ≤ (1*‖w‖)*(2/r*‖u-v‖) :=
            mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsv (norm_nonneg _)))
              hsd (norm_nonneg _) (by positivity)
        _=2/r*‖u-v‖*‖w‖:=by ring
    calc ‖inner ℝ (su-sv) w • su+inner ℝ sv w • (su-sv)‖
        ≤ ‖inner ℝ (su-sv) w • su‖+‖inner ℝ sv w • (su-sv)‖:=norm_add_le _ _
      _ ≤ 2/r*‖u-v‖*‖w‖+2/r*‖u-v‖*‖w‖:=add_le_add ht1 ht2
      _=4/r*‖u-v‖*‖w‖:=by ring
  have hsplit : dSign u w-dSign v w=(‖u‖⁻¹ - ‖v‖⁻¹) • pu+‖v‖⁻¹ • (pu-pv):=by
    dsimp only [dSign, pu, pv, su, sv]; rw [sub_smul, smul_sub]; abel_nf; module
  rw [hsplit]
  have h1 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖ ≤ 2/r ^ 2*‖u-v‖*‖w‖:=by
    rw [norm_smul, Real.norm_eq_abs]
    calc |‖u‖⁻¹ - ‖v‖⁻¹| * ‖pu‖ ≤ (1/r ^ 2*‖u-v‖)*(2*‖w‖) :=
          mul_le_mul hinv_d hpu_bd (norm_nonneg _) (by positivity)
      _=2/r ^ 2*‖u-v‖*‖w‖:=by ring
  have h2 : ‖‖v‖⁻¹ • (pu-pv)‖ ≤ 4/r ^ 2*‖u-v‖*‖w‖:=by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    calc ‖v‖⁻¹ * ‖pu-pv‖ ≤ r⁻¹ * (4/r*‖u-v‖*‖w‖) :=
          mul_le_mul (inv_anti₀ hr hv) hpdiff (norm_nonneg _) (inv_nonneg.mpr hr.le)
      _=4/r ^ 2*‖u-v‖*‖w‖:=by ring
  calc ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu+‖v‖⁻¹ • (pu-pv)‖
      ≤ ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖+‖‖v‖⁻¹ • (pu-pv)‖:=norm_add_le _ _
    _ ≤ 2/r ^ 2*‖u-v‖*‖w‖+4/r ^ 2*‖u-v‖*‖w‖:=add_le_add h1 h2
    _=6/r ^ 2*‖u-v‖*‖w‖:=by ring
lemma norm_signVec_taylor_le {m : ℕ} {r : ℝ} (hr : 0 < r) {x h : EuclideanSpace ℝ (Fin m)}
    (hx : r ≤ ‖x‖) (hh : ‖h‖ ≤ r/2) :
    ‖H1Per.signVec (x+h)-H1Per.signVec x-dSign x h‖ ≤ 12/r ^ 2*‖h‖ ^ 2:=by
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, r/2 ≤ ‖x+s • h‖:=fun s hs => by
    have htri:=norm_sub_norm_le x (-(s • h))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hs.1] at htri
    have hsh : s*‖h‖ ≤ r/2:=(mul_le_of_le_one_left (norm_nonneg h) hs.2).trans hh
    linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => H1Per.signVec (x+t • h)) (dSign (x+s • h) h) s:=by
    intro s hs
    have hne : x+s • h ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hball s hs))
    have h0:=hasDerivAt_signVec (v:=x+s • h) (w:=h) hne
    have hshift : HasDerivAt (fun t : ℝ => t-s) 1 s:=by simpa using (hasDerivAt_id s).sub_const s
    have h0' : HasDerivAt (fun t : ℝ => H1Per.signVec (x+s • h+t • h)) (dSign (x+s • h) h) ((fun u : ℝ => u-s) s):=by
      simpa [sub_self] using h0
    have hcomp : HasDerivAt (fun t : ℝ => H1Per.signVec (x+s • h+(t-s) • h)) (dSign (x+s • h) h) s:=by
      have hc:=HasDerivAt.scomp (𝕜:=ℝ) (h:=fun u : ℝ => u-s) s h0' hshift
      simpa [Function.comp_def, one_smul] using hc
    have heq : (fun t : ℝ => H1Per.signVec (x+s • h+(t-s) • h))=fun t => H1Per.signVec (x+t • h):=by
      funext t; congr 1; rw [sub_smul]; abel
    rwa [heq] at hcomp
  have hcont : ContinuousOn (fun s : ℝ => dSign (x+s • h) h) (Icc 0 1):=by
    intro s hs
    have h1:=fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => norm_dSign_sub_le (r:=r/2) (by linarith) (hball t ht) (hball s hs) (w:=h)
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    set C:=6/(r/2) ^ 2*‖h‖*‖h‖+1
    refine ⟨ε / C, div_pos hε (by positivity), fun t ht hdt => ?_⟩
    rw [dist_eq_norm]
    have heq : x+t • h-(x+s • h)=(t-s) • h:=by rw [sub_smul]; abel
    have hstep:=h1 t ht
    rw [heq, norm_smul, Real.norm_eq_abs] at hstep
    rw [Real.dist_eq] at hdt
    calc ‖dSign (x+t • h) h-dSign (x+s • h) h‖
        ≤ (6/(r/2) ^ 2*‖h‖*‖h‖) * |t-s|:=by linarith only [hstep]
      _ ≤ C * |t-s|:=mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
      _ < C*(ε / C):=mul_lt_mul_of_pos_left hdt (by positivity)
      _ = ε:=mul_div_cancel₀ ε (by positivity)
  have hftc:=integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by rwa [uIcc_of_le zero_le_one] at hs))
    (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  simp only [one_smul, zero_smul, add_zero] at hftc
  have hdiff : H1Per.signVec (x+h)-H1Per.signVec x-dSign x h =
      ∫ s in (0 : ℝ)..1, (dSign (x+s • h) h-dSign x h):=by
    rw [intervalIntegral.integral_sub (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      intervalIntegrable_const, hftc, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hdiff]
  have hnb : ‖∫ s in (0 : ℝ)..1, (dSign (x+s • h) h-dSign x h)‖ ≤
      ∫ s in (0 : ℝ)..1, (24/r ^ 2*‖h‖ ^ 2*s):=by
    refine intervalIntegral.norm_integral_le_integral_norm zero_le_one |>.trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont.sub continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs => ?_
    have h1:=norm_dSign_sub_le (r:=r/2) (by linarith) (hball s hs) (show r/2 ≤ ‖x‖ by linarith [hx, hr]) (w:=h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
    calc ‖dSign (x+s • h) h-dSign x h‖
        ≤ 6/(r/2) ^ 2*(s*‖h‖)*‖h‖:=h1
      _=24/r ^ 2*‖h‖ ^ 2*s:=by ring
  have hint_s : ∫ s in (0 : ℝ)..1, (24/r ^ 2*‖h‖ ^ 2*s)=12/r ^ 2*‖h‖ ^ 2:=by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith only [hnb, hint_s]
lemma exists_bump_H1Per {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2*π)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∃ v : H1Per m,
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) ∧
      (∀ s ∈ Ioo c d, v.eval s=(Real.sin (π*(s-c)/(d-c))) • z):=by
  set ω : ℝ:=π/(d-c)
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
    if s ∈ Ioo c d then (ω * Real.cos (ω * (s-c))) • z else 0
  let g : ℝ → EuclideanSpace ℝ (Fin m):=perWrap g0
  have hg0_bd : ∀ s, ‖g0 s‖ ≤ ω * ‖z‖:=fun s => by
    dsimp only [g0]; split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos Real.pi_pos hdc_pos)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_pos Real.pi_pos hdc_pos).le (Real.abs_cos_le_one _)) (norm_nonneg z)
    · rw [norm_zero]; positivity
  have hg0_meas : AEStronglyMeasurable g0 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
    have heq : g0=Set.indicator (Ioo c d) (fun s => (ω * Real.cos (ω * (s-c))) • z):=by
      ext s; simp [g0, Set.indicator]
    rw [heq]; exact ((by fun_prop : Continuous _).aestronglyMeasurable).indicator isOpen_Ioo.measurableSet
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    MemLp.of_bound hg0_meas (ω * ‖z‖) (Eventually.of_forall hg0_bd)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim_eval : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ∫ t in (0 : ℝ)..s, g t=if s ∈ Ioo c d then (Real.sin (ω * (s-c))) • z else 0:=by
    intro s hs
    rw [integral_of_le hs.1,
      MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0)),
      ← integral_of_le hs.1]
    have hftc : ∀ u v : ℝ, c ≤ u → u ≤ v → v ≤ d →
        ∫ t in u..v, (ω * Real.cos (ω * (t-c))) • z =
          (Real.sin (ω * (v-c))-Real.sin (ω * (u-c))) • z:=fun u v _ _ _ => by
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun x => Real.sin (ω * (x-c))) (ω * Real.cos (ω * (t-c))) t:=fun t _ => by
        have hl : HasDerivAt (fun x : ℝ => ω * (x-c)) ω t:=by
          simpa [mul_one] using ((hasDerivAt_id t).sub_const c).const_mul ω
        exact ((Real.hasDerivAt_sin (ω * (t-c))).comp t hl).congr_deriv (mul_comm _ _)
      exact integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable u v)
    by_cases h1 : s ≤ c
    · have hnot : s ∉ Ioo c d:=fun h => not_lt_of_ge h1 h.1
      simp only [hnot, ↓reduceIte]
      rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo 0 s, g0 t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this, MeasureTheory.integral_zero]
    · push_neg at h1
      by_cases h2 : s < d
      · have hin : s ∈ Ioo c d:=⟨h1, h2⟩
        simp only [hin, ↓reduceIte]
        rw [← integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc le_rfl (hcd.le.trans hd2))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hc0 (h2.le.trans hd2))))]
        have hL : ∫ t in (0 : ℝ)..c, g0 t=0:=by
          rw [integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hR : ∫ t in c..s, g0 t = ∫ t in c..s, (ω * Real.cos (ω * (t-c))) • z:=by
          rw [integral_of_le h1.le, integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
            dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
        rw [hL, zero_add, hR, hftc c s le_rfl h1.le h2.le]; simp
      · push_neg at h2
        have hnot : s ∉ Ioo c d:=fun h => not_lt_of_ge h2 h.2
        simp only [hnot, ↓reduceIte]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable g0 volume u v:=fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        rw [← integral_add_adjacent_intervals (hi 0 c le_rfl hc0 (hcd.le.trans hd2)) (hi c s hc0 (hcd.le.trans h2) hs.2),
            ← integral_add_adjacent_intervals (hi c d hc0 hcd.le hd2) (hi d s (hc0.trans hcd.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..c, g0 t=0:=by
          rw [integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hM : ∫ t in c..d, g0 t=0:=by
          rw [integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo c d, g0 t = ∫ t in Ioo c d, (ω * Real.cos (ω * (t-c))) • z :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
          rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le,
            hftc c d le_rfl hcd.le le_rfl]
          have hωd : ω * (d-c)=π:=div_mul_cancel₀ π hdc_pos.ne'
          simp [hωd]
        have hR : ∫ t in d..s, g0 t=0:=by
          rw [integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo d s, g0 t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.1, h.2])]
          rw [this, MeasureTheory.integral_zero]
        rw [hL, hM, hR, add_zero, add_zero]
  let v : H1Per m :=
    { ψ₀:=0
      g:=g
      hg_per:=perWrap_periodic g0
      hg_mem:=hg_mem
      hmean:=by simpa [show ¬ (2*π) ∈ Ioo c d from fun h => not_lt_of_ge hd2 h.2] using
        hprim_eval (2*π) ⟨Real.two_pi_pos.le, le_rfl⟩ }
  refine ⟨v, fun s hs hnot => ?_, fun s hs => ?_⟩
  · change 0 + ∫ t in (0 : ℝ)..s, g t=0; rw [zero_add, hprim_eval s hs, if_neg hnot]
  · change 0 + ∫ t in (0 : ℝ)..s, g t=_
    rw [zero_add, hprim_eval s ⟨hc0.trans hs.1.le, hs.2.le.trans hd2⟩, if_pos hs]
    congr 2; dsimp only [ω]; ring
lemma dSign_integral_surj {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ 2*π)
    (ψs : H1Per m) (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hmean : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=0) :
    ∃ (w : Fin m → H1Per m) (c d : ℝ),
      0 < c ∧ c < d ∧ d < L ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → (w i).eval s=0) ∧
      (∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s)=EuclideanSpace.single i (1 : ℝ)):=by
  let S : Set (EuclideanSpace ℝ (Fin m)) :=
    {y | ∃ (c d : ℝ) (v : H1Per m), 0 < c ∧ c < d ∧ d < L ∧
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) ∧
      ∫ s in c..d, dSign (ψs.eval s) (v.eval s)=y}
  let spanS : Submodule ℝ (EuclideanSpace ℝ (Fin m)):=Submodule.span ℝ S
  have htop : spanS = ⊤:=by
    by_contra hne_top
    have horth_ne : ∃ η : EuclideanSpace ℝ (Fin m), η ≠ 0 ∧ ∀ y ∈ spanS, inner ℝ η y=0:=by
      have hne_c : spanSᗮ ≠ ⊥:=by
        intro hbot
        exact hne_top (by rw [← Submodule.orthogonal_orthogonal spanS, hbot, Submodule.bot_orthogonal_eq_top])
      obtain ⟨η, hη_mem, hη_ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne_c
      exact ⟨η, hη_ne, fun y hy => by rw [real_inner_comm]; exact hη_mem y hy⟩
    obtain ⟨η, hη_ne, hη_orth⟩:=horth_ne
    have hpar : ∀ s ∈ Ioo 0 L, forceTerm η (ψs.eval s)=0:=by
      intro s hs
      by_contra hfnz
      have hft_pos : 0 < ‖forceTerm η (ψs.eval s)‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr hfnz)
      have hft_cont : ContinuousAt (fun t => inner ℝ (forceTerm η (ψs.eval t)) (forceTerm η (ψs.eval s))) s:=by
        have hne_s:=hnz s hs
        have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s:=ψs.eval_continuous.norm.continuousAt
        have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=by
          refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
          exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
        have hft : ContinuousAt (fun t => forceTerm η (ψs.eval t)) s:=by
          have hc_sc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (ψs.eval t)) η) s:=hsgn.inner continuousAt_const
          exact (hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul (continuousAt_const.sub (hc_sc.smul hsgn))
        exact hft.inner continuousAt_const
      have hpos_val : 0 < inner ℝ (forceTerm η (ψs.eval s)) (forceTerm η (ψs.eval s)):=by
        rwa [real_inner_self_eq_norm_sq]
      obtain ⟨δ, hδ_pos, hδ⟩:=Metric.continuousAt_iff.mp hft_cont _ hpos_val
      set r:=min δ (min (s/2) ((L-s)/2))
      have hr_pos : 0 < r:=lt_min hδ_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
      have hc_pos : 0 < s-r:=by linarith [min_le_right δ (min (s/2) ((L-s)/2)), min_le_left (s/2) ((L-s)/2)]
      have hd_lt : s+r < L:=by linarith [min_le_right δ (min (s/2) ((L-s)/2)), min_le_right (s/2) ((L-s)/2)]
      obtain ⟨v, hv_supp, hv_eq⟩:=exists_bump_H1Per hc_pos.le (by linarith : s-r < s+r) (hd_lt.le.trans hL_le)
        (forceTerm η (ψs.eval s))
      have hy_mem : (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (v.eval t)) ∈ spanS :=
        Submodule.subset_span ⟨s-r, s+r, v, hc_pos, by linarith, hd_lt, hv_supp, rfl⟩
      have horth0:=hη_orth _ hy_mem
      have hcont_ds : ContinuousOn (fun t => dSign (ψs.eval t) (v.eval t)) (Icc (s-r) (s+r)) :=
        fun t ht => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
          (hnz t ⟨lt_of_lt_of_le hc_pos ht.1, lt_of_le_of_lt ht.2 hd_lt⟩)).continuousWithinAt
      have hclm:=(innerSL ℝ η).intervalIntegral_comp_comm
        (hcont_ds.intervalIntegrable_of_Icc (μ:=volume) (by linarith))
      have hint_pos : 0 < ∫ t in (s-r)..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t)):=by
        have hcont_in : ContinuousOn (fun t => inner ℝ η (dSign (ψs.eval t) (v.eval t))) (Icc (s-r) (s+r)) :=
          continuousOn_const.inner hcont_ds
        have hnn : ∀ t ∈ Icc (s-r) (s+r), 0 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)):=fun t ht => by
          rcases ht.1.eq_or_lt with hL | hL
          · rw [← hL, hv_supp (s-r) ⟨hc_pos.le, by linarith [hd_lt, hL_le]⟩ (by simp)]
            simp [dSign]
          rcases ht.2.eq_or_lt with hR | hR
          · rw [hR, hv_supp (s+r) ⟨by linarith [hc_pos], hd_lt.le.trans hL_le⟩ (by simp)]
            simp [dSign]
          · rw [dSign_self_adjoint, hv_eq t ⟨hL, hR⟩, real_inner_smul_right]
            have hsin_nn : 0 ≤ Real.sin (π*(t-(s-r))/(s+r-(s-r))) :=
              Real.sin_nonneg_of_nonneg_of_le_pi
                (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hL])) (by linarith))
                (by rw [div_le_iff₀ (by linarith)]; nlinarith [hR, Real.pi_pos])
            have hdt : dist t s < δ:=by
              rw [Real.dist_eq, abs_lt]
              have hr_le : r ≤ δ:=min_le_left _ _
              exact ⟨by linarith, by linarith⟩
            have:=hδ hdt; rw [Real.dist_eq] at this
            exact mul_nonneg hsin_nn (by linarith [(abs_lt.mp this).1])
        have hpos_s : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s)):=by
          rw [dSign_self_adjoint, hv_eq s ⟨by linarith, by linarith⟩, real_inner_smul_right]
          have harg : π*(s-(s-r))/(s+r-(s-r))=π/2:=by
            field_simp [hr_pos.ne']; ring
          rw [harg, Real.sin_pi_div_two, one_mul]; exact hpos_val
        have hge_half:=hcont_in.continuousAt (Icc_mem_nhds (sub_lt_self s hr_pos) (lt_add_of_pos_right s hr_pos))
        obtain ⟨ρ, hρ_pos, hρ⟩:=Metric.continuousAt_iff.mp hge_half (inner ℝ η (dSign (ψs.eval s) (v.eval s))/2) (by linarith)
        set ρ':=min (ρ / 2) (r/2)
        have hρ'_pos : 0 < ρ':=lt_min (by linarith only [hρ_pos]) (by linarith only [hr_pos])
        have hρ'_le_ρ : ρ' ≤ ρ / 2:=min_le_left _ _
        have hρ'_le_r : ρ' ≤ r/2:=min_le_right _ _
        have hρ'_lt_r : ρ' < r:=by linarith only [hρ'_le_r, hr_pos]
        have hsub_i : Icc (s - ρ') (s + ρ') ⊆ Icc (s-r) (s+r) :=
          Icc_subset_Icc (by linarith only [hρ'_lt_r]) (by linarith only [hρ'_lt_r])
        have hmid_lb : ∀ t ∈ Icc (s - ρ') (s + ρ'),
            inner ℝ η (dSign (ψs.eval s) (v.eval s))/2 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)):=fun t ht => by
          have hdist : dist t s ≤ ρ':=by
            rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hd:=hρ (lt_of_le_of_lt hdist (by linarith only [hρ'_le_ρ, hρ_pos]))
          rw [Real.dist_eq, abs_lt] at hd; linarith
        have hlo_int : ∫ _ in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval s) (v.eval s))/2 ≤
            ∫ t in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_mono_on (by linarith only [hρ'_pos]) intervalIntegrable_const
            ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos])) hmid_lb
        have hsplit1:=integral_add_adjacent_intervals (a:=s-r) (b:=s - ρ') (c:=s+r)
          ((hcont_in.mono (Icc_subset_Icc_right (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (by linarith only [hρ'_lt_r]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos, hr_pos]))
        have hsplit2:=integral_add_adjacent_intervals (a:=s - ρ') (b:=s + ρ') (c:=s+r)
          ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
        have hnnL : 0 ≤ ∫ t in (s-r)..(s - ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨ht.1, ht.2.trans (by linarith only [hρ'_pos, hr_pos])⟩
        have hnnR : 0 ≤ ∫ t in (s + ρ')..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨le_trans (by linarith only [hρ'_pos, hr_pos]) ht.1, ht.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int
        linarith [mul_pos (by linarith : (0 : ℝ) < (s + ρ')-(s - ρ')) (by linarith : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s))/2)]
      have : ∫ t in (s-r)..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t))=0:=by
        simpa [innerSL_apply_apply, horth0] using hclm
      linarith
    let e : EuclideanSpace ℝ (Fin m):=H1Per.signVec η
    have hcoeff : ∀ s ∈ Ioo 0 L, H1Per.signVec (ψs.eval s)=(inner ℝ e (H1Per.signVec (ψs.eval s))) • e ∧
        |inner ℝ e (H1Per.signVec (ψs.eval s))| = 1:=fun s hs => by
      have hne_s:=hnz s hs
      have hf0:=hpar s hs
      dsimp only [forceTerm] at hf0
      have hsub0 : η - inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s)=0 :=
        (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hne_s))
      have hη_eq : η = inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s):=sub_eq_zero.mp hsub0
      set α:=inner ℝ (H1Per.signVec (ψs.eval s)) η
      have hα_ne : α ≠ 0:=fun h => hη_ne (by simpa [h] using hη_eq)
      have hsn : ‖H1Per.signVec (ψs.eval s)‖=1:=by
        rw [H1Per.signVec_of_ne_zero hne_s, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne_s)]
      have he_eq : e=(α / |α|) • H1Per.signVec (ψs.eval s):=by
        dsimp only [e]; rw [H1Per.signVec_of_ne_zero hη_ne, hη_eq, norm_smul, Real.norm_eq_abs, hsn, mul_one, smul_smul]
        congr 1; ring
      have hin : inner ℝ e (H1Per.signVec (ψs.eval s)) = α / |α|:=by
        rw [he_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hsn]; ring
      have habs : abs (α / |α|)=1:=by rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hα_ne)]
      refine ⟨?_, by rwa [hin]⟩
      rw [hin, he_eq, smul_smul, show (α / |α|)*(α / |α|)=1 by
        have:=congrArg (· ^ 2) habs; simpa [sq, sq_abs] using this, one_smul]
    let sc : ℝ → ℝ:=fun s => inner ℝ e (H1Per.signVec (ψs.eval s))
    have hsc_cont : ContinuousOn sc (Ioo 0 L):=fun s hs => by
      have hne_s:=hnz s hs
      have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s:=ψs.eval_continuous.norm.continuousAt
      have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=by
        refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
        exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
      exact (continuousAt_const.inner hsgn).continuousWithinAt
    have hsc_pm : ∀ s ∈ Ioo 0 L, sc s=1 ∨ sc s = -1:=fun s hs => abs_eq one_pos.le |>.mp (hcoeff s hs).2
    have hconst : ∀ s ∈ Ioo 0 L, sc s=sc (L/2):=by
      have hmid : L/2 ∈ Ioo 0 L:=⟨by linarith, by linarith⟩
      intro s hs
      have hno0 : ∀ t ∈ Ioo 0 L, sc t ≠ 0:=fun t ht hz => by
        rcases hsc_pm t ht with h | h <;> linarith
      by_contra hne_sc
      have hord : (sc s < 0 ∧ 0 < sc (L/2)) ∨ (sc (L/2) < 0 ∧ 0 < sc s):=by
        rcases hsc_pm s hs with h1 | h1 <;> rcases hsc_pm (L/2) hmid with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_sc
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact absurd (h1.trans h2.symm) hne_sc
      have hsub : Icc (min s (L/2)) (max s (L/2)) ⊆ Ioo 0 L :=
        fun x hx => ⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 hmid.2)⟩
      have hconn:=isPreconnected_Icc.image sc (hsc_cont.mono hsub)
      have hs_mem : sc s ∈ sc '' Icc (min s (L/2)) (max s (L/2)) :=
        ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      have hm_mem : sc (L/2) ∈ sc '' Icc (min s (L/2)) (max s (L/2)) :=
        ⟨L/2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      have h0_mem : (0 : ℝ) ∈ sc '' Icc (min s (L/2)) (max s (L/2)):=by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hconn.Icc_subset hs_mem hm_mem ⟨h1.le, h2.le⟩
        · exact hconn.Icc_subset hm_mem hs_mem ⟨h1.le, h2.le⟩
      obtain ⟨t, ht, htz⟩:=h0_mem
      exact hno0 t (hsub ht) htz
    have hval : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=(L*sc (L/2)) • e:=by
      rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, (sc (L/2)) • e :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
          rw [(hcoeff s hs).1]; change sc s • e=_; rw [hconst s hs]
      rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero, smul_smul]
    rw [hmean] at hval
    have hn_val:=congrArg norm hval.symm
    have he_n : ‖e‖=1:=by
      rw [show e=‖η‖⁻¹ • η from H1Per.signVec_of_ne_zero hη_ne, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη_ne)]
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL_pos,
      (hcoeff (L/2) ⟨by linarith, by linarith⟩).2, mul_one, he_n, mul_one] at hn_val
    linarith
  have hmem_e : ∀ i : Fin m, ∃ (F : Finset (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m) → ℝ),
      (∀ y ∈ F, y ∈ S) ∧ ∑ y ∈ F, a y • y=EuclideanSpace.single i (1 : ℝ):=by
    intro i
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ Submodule.span ℝ S:=by
      change EuclideanSpace.single i (1 : ℝ) ∈ spanS; rw [htop]; trivial
    classical
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨l, hl_eq⟩:=hmem
    refine ⟨l.support.image Subtype.val, fun y => if h : y ∈ S then l ⟨y, h⟩ else 0, ?_, ?_⟩
    · intro y hy; obtain ⟨z, _, rfl⟩:=Finset.mem_image.mp hy; exact z.2
    · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only; rw [dif_pos z.2]
  choose Fi ai hFi_mem hFi_sum using hmem_e
  let Fall : Finset (EuclideanSpace ℝ (Fin m)):=Finset.univ.biUnion Fi
  have hS_wit : ∀ y : EuclideanSpace ℝ (Fin m), y ∈ Fall →
      ∃ (cy dy : ℝ) (vy : H1Per m), 0 < cy ∧ cy < dy ∧ dy < L ∧
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo cy dy → vy.eval s=0) ∧
        ∫ s in cy..dy, dSign (ψs.eval s) (vy.eval s)=y:=by
    intro y hy
    obtain ⟨i, _, hi⟩:=Finset.mem_biUnion.mp hy
    exact hFi_mem i y hi
  choose cy dy vy hcy_pos hcd_y hdy_lt hvy_supp hvy_int using hS_wit
  have hm_ne : Nonempty (Fin m):=⟨⟨0, hm⟩⟩
  have hFall_ne : Fall.Nonempty:=by
    obtain ⟨i0⟩:=hm_ne
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hF0 : Fi i0 = ∅:=Finset.subset_empty.mp (by rw [← hempty]; exact Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i0))
    have hbad:=hFi_sum i0; rw [hF0, Finset.sum_empty] at hbad
    have:=congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i0) hbad
    simp [EuclideanSpace.single_apply] at this
  set c : ℝ:=Fall.inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L/2)
  set d : ℝ:=Fall.sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L/2)
  have hc_pos : 0 < c:=by
    obtain ⟨y, hy, heq⟩:=Finset.exists_mem_eq_inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L/2)
    change 0 < Fall.inf' _ _; rw [heq, dif_pos hy]; exact hcy_pos y hy
  have hd_lt : d < L:=by
    obtain ⟨y, hy, heq⟩:=Finset.exists_mem_eq_sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L/2)
    change Fall.sup' _ _ < L; rw [heq, dif_pos hy]; exact hdy_lt y hy
  have hcd : c < d:=by
    obtain ⟨y, hy⟩:=hFall_ne
    have h1 : c ≤ cy y hy:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hy; simpa [hy] using this
    have h2 : dy y hy ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hy; simpa [hy] using this
    linarith [hcd_y y hy]
  let mkSum : Finset (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m) → ℝ) → H1Per m :=
    fun F a =>
      { ψ₀:=∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).ψ₀ else 0
        g:=fun s => ∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).g s else 0
        hg_per:=fun s => Finset.sum_congr rfl fun y _ => by split_ifs with h <;> [simp [(vy y h).hg_per s]; rfl]
        hg_mem:=memLp_finset_sum F fun y _ => by
          split_ifs with h
          · exact (vy y h).hg_mem.const_smul (a y)
          · exact memLp_const 0
        hmean:=by
          rw [intervalIntegral.integral_finset_sum fun y _ => by
            split_ifs with h
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
                (((vy y h).hg_int_Ioc).smul (a y))
            · exact intervalIntegrable_const]
          exact Finset.sum_eq_zero fun y _ => by
            split_ifs with h
            · rw [intervalIntegral.integral_smul, (vy y h).hmean, smul_zero]
            · exact intervalIntegral.integral_zero }
  let w : Fin m → H1Per m:=fun i => mkSum (Fi i) (ai i)
  have hw_eval : ∀ i s, (w i).eval s = ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • (vy y h).eval s else 0:=by
    intro i s
    change (∑ y ∈ Fi i, _) + ∫ t in (0 : ℝ)..s, (∑ y ∈ Fi i, _)=_
    rw [intervalIntegral.integral_finset_sum fun y _ => by
      split_ifs with h
      · exact ((vy y h).hg_int_any 0 s).smul (ai i y)
      · exact intervalIntegrable_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [intervalIntegral.integral_smul, ← smul_add]; rfl
    · simp
  refine ⟨w, c, d, hc_pos, hcd, hd_lt, ?_, ?_⟩
  · intro i s hs hnot
    rw [hw_eval]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyF : y ∈ Fall:=Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    rw [dif_pos hyF]
    have h1 : c ≤ cy y hyF:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hyF; simpa [hyF] using this
    rw [hvy_supp y hyF s hs (fun hin => hnot ⟨lt_of_le_of_lt h1 hin.1, lt_of_lt_of_le hin.2 h2⟩), smul_zero]
  · intro i
    have hlin : ∀ s, dSign (ψs.eval s) ((w i).eval s) =
        ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • dSign (ψs.eval s) ((vy y h).eval s) else 0:=fun s => by
      rw [hw_eval]
      have hd_add : ∀ (F : Finset (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
          dSign (ψs.eval s) (∑ y ∈ F, f y) = ∑ y ∈ F, dSign (ψs.eval s) (f y):=by
        intro F f; classical
        induction F using Finset.induction_on with
        | empty => simp [dSign]
        | @insert x F hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
          ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
      rw [hd_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · ext j
        simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]
        ring
      · simp [dSign]
    simp_rw [hlin]
    have hds_cont : ∀ y (hy : y ∈ Fall), ContinuousOn (fun s => dSign (ψs.eval s) ((vy y hy).eval s)) (Icc c d) :=
      fun y hy s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt (vy y hy).eval_continuous.continuousAt
        (hnz s ⟨lt_of_lt_of_le hc_pos hs.1, lt_of_le_of_lt hs.2 hd_lt⟩)).continuousWithinAt
    rw [intervalIntegral.integral_finset_sum fun y _ => by
      split_ifs with h
      · exact ((hds_cont y h).const_smul (ai i y)).intervalIntegrable_of_Icc hcd.le
      · exact intervalIntegrable_const]
    rw [← hFi_sum i]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyF : y ∈ Fall:=Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    simp only [dif_pos hyF]; rw [intervalIntegral.integral_smul]
    congr 1
    have h1 : c ≤ cy y hyF:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hyF; simpa [hyF] using this
    refine Eq.trans ?_ (hvy_int y hyF)
    have hi : ∀ u v, c ≤ u → u ≤ v → v ≤ d →
        IntervalIntegrable (fun s => dSign (ψs.eval s) ((vy y hyF).eval s)) volume u v:=fun u v hu huv hv =>
      ((hds_cont y hyF).mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
    rw [← integral_add_adjacent_intervals (hi c (cy y hyF) le_rfl h1 ((hcd_y y hyF).le.trans h2))
          (hi (cy y hyF) d h1 ((hcd_y y hyF).le.trans h2) le_rfl),
        ← integral_add_adjacent_intervals (hi (cy y hyF) (dy y hyF) h1 (hcd_y y hyF).le h2)
          (hi (dy y hyF) d (h1.trans (hcd_y y hyF).le) h2 le_rfl)]
    have hL0 : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s)=0:=by
      have : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in c..cy y hyF, (0 : EuclideanSpace ℝ (Fin m)) :=
        integral_congr fun s hs => by
          rw [uIcc_of_le h1] at hs
          rw [hvy_supp y hyF s ⟨hc_pos.le.trans hs.1, (hs.2.trans ((hcd_y y hyF).le.trans (hdy_lt y hyF).le)).trans hL_le⟩
            (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    have hR0 : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s)=0:=by
      have : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in dy y hyF..d, (0 : EuclideanSpace ℝ (Fin m)) :=
        integral_congr fun s hs => by
          rw [uIcc_of_le h2] at hs
          rw [hvy_supp y hyF s ⟨(hc_pos.le.trans (h1.trans (hcd_y y hyF).le)).trans hs.1, (hs.2.trans hd_lt.le).trans hL_le⟩
            (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    rw [hL0, hR0, zero_add, add_zero]
end LagrangeMult
section MultiplierRegularity
set_option maxHeartbeats 800000 in
lemma banach_multiplier_step {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s ∈ Icc c d, ψs.eval s ≠ 0)
    (w : Fin m → H1Per m)
    (hw_supp : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → (w i).eval s=0)
    (hw_int : ∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s)=EuclideanSpace.single i (1 : ℝ))
    (v₀ : H1Per m)
    (hv₀_supp : ∀ s ∈ Ioo (0 : ℝ) (2*π), s ∉ Ioo c d → v₀.eval s=0) :
    let lam:=ψs.energy
    let L2:=fun v : H1Per m =>
      (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
      lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))
    let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
    L2 v₀=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)):=by
  intro lam L2 μ
  have h2pi:=Real.two_pi_pos
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
  set r : ℝ:=‖ψs.eval tm‖
  have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm htm)
  have hr_lb : ∀ s ∈ Icc c d, r ≤ ‖ψs.eval s‖:=fun s hs => htm_min hs
  obtain ⟨M0, hM0⟩:=isCompact_Icc.exists_bound_of_continuousOn v₀.eval_continuous.continuousOn
  have hMi_ex : ∀ i : Fin m, ∃ Mi : ℝ, ∀ s ∈ Icc c d, ‖(w i).eval s‖ ≤ Mi:=fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (w i).eval_continuous.continuousOn
  choose Mi hMi using hMi_ex
  set M : ℝ:=max (max M0 0) (∑ i : Fin m, max (Mi i) 0)+1
  have hM_pos : 0 < M:=by
    have : 0 ≤ ∑ i : Fin m, max (Mi i) 0:=Finset.sum_nonneg fun i _ => le_max_right _ _
    dsimp only [M]; linarith [le_max_right M0 0, le_max_left (max M0 0) (∑ i : Fin m, max (Mi i) 0)]
  have hv0_bd : ∀ s ∈ Icc c d, ‖v₀.eval s‖ ≤ M:=fun s hs => by
    have h1:=(hM0 s hs).trans (le_max_left M0 0)
    exact h1.trans ((le_max_left _ _).trans (by linarith))
  have hsum_w_bd : ∀ (α : EuclideanSpace ℝ (Fin m)) (s : ℝ), s ∈ Icc c d →
      ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ M*‖α‖:=fun α s hs => by
    calc ‖∑ i : Fin m, α i • (w i).eval s‖
        ≤ ∑ i : Fin m, |α i| * ‖(w i).eval s‖:=(norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ i : Fin m, ‖α‖*max (Mi i) 0:=Finset.sum_le_sum fun i _ =>
            mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le α i)
              ((hMi i s hs).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)
      _=(∑ i : Fin m, max (Mi i) 0)*‖α‖:=by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M*‖α‖:=mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (norm_nonneg _)
  let mkPert : ℝ → EuclideanSpace ℝ (Fin m) → H1Per m:=fun t α =>
    { ψ₀:=ψs.ψ₀+t • v₀.ψ₀ + ∑ i : Fin m, α i • (w i).ψ₀
      g:=fun s => ψs.g s+t • v₀.g s + ∑ i : Fin m, α i • (w i).g s
      hg_per:=fun s => by simp [ψs.hg_per s, v₀.hg_per s, fun i => (w i).hg_per s]
      hg_mem:=(ψs.hg_mem.add (v₀.hg_mem.const_smul t)).add
        (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (α i))
      hmean:=by
        have hi1 : IntervalIntegrable ψs.g volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ψs.hg_int_Ioc
        have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_int_Ioc.smul t)
        have hi12 : IntervalIntegrable (fun x => ψs.g x+t • v₀.g x) volume 0 (2*π):=hi1.add hi2
        have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => α i • (w i).g s) volume 0 (2*π):=fun i _ =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_int_Ioc.smul (α i))
        have hi3 : IntervalIntegrable (fun s => ∑ i : Fin m, α i • (w i).g s) volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
            (integrable_finset_sum Finset.univ fun i _ => (w i).hg_int_Ioc.smul (α i))
        change ∫ x in (0 : ℝ)..2*π, ((ψs.g x+t • v₀.g x) + ∑ i : Fin m, α i • (w i).g x)=0
        rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          ψs.hmean, intervalIntegral.integral_smul, v₀.hmean, smul_zero, add_zero, zero_add,
          intervalIntegral.integral_finset_sum hi_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [intervalIntegral.integral_smul, (w i).hmean, smul_zero] }
  have hpert_eval : ∀ t α s, (mkPert t α).eval s =
      ψs.eval s+t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s:=by
    intro t α s
    change (ψs.ψ₀+t • v₀.ψ₀ + ∑ i, α i • (w i).ψ₀) +
      ∫ x in (0 : ℝ)..s, ((ψs.g x+t • v₀.g x) + ∑ i, α i • (w i).g x)=_
    have hi1 : IntervalIntegrable ψs.g volume 0 s:=ψs.hg_int_any 0 s
    have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 s:=(v₀.hg_int_any 0 s).smul t
    have hi12 : IntervalIntegrable (fun x => ψs.g x+t • v₀.g x) volume 0 s:=hi1.add hi2
    have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        IntervalIntegrable (fun x => α i • (w i).g x) volume 0 s:=fun i _ => ((w i).hg_int_any 0 s).smul (α i)
    have hi3 : IntervalIntegrable (fun x => ∑ i : Fin m, α i • (w i).g x) volume 0 s:=by
      have h:=IntervalIntegrable.sum Finset.univ (f:=fun i x => α i • (w i).g x) hi_sum
      have hfn : (∑ i : Fin m, fun x => α i • (w i).g x)=fun x => ∑ i : Fin m, α i • (w i).g x:=by
        funext x; simp
      rwa [hfn] at h
    rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hi_sum]
    simp_rw [intervalIntegral.integral_smul]
    simp only [H1Per.eval, smul_add, Finset.sum_add_distrib]
    abel
  let Φ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m):=fun t α =>
    ∫ s in c..d, (H1Per.signVec ((mkPert t α).eval s)-H1Per.signVec (ψs.eval s))
  set Tv₀ : EuclideanSpace ℝ (Fin m):=∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)
  set K_lip : ℝ:=(d-c)*(6/(r/2) ^ 2)*(2*M)*M
  have hK_nn : 0 ≤ K_lip:=by positivity
  set rad : ℝ:=min (r/(4*M)) (1/(2*(K_lip+1)))
  have hrad_pos : 0 < rad:=lt_min (by positivity) (by positivity)
  have hpert_lb : ∀ t α, |t| ≤ rad → ‖α‖ ≤ rad → ∀ s ∈ Icc c d, r/2 ≤ ‖(mkPert t α).eval s‖:=by
    intro t α ht hα s hs
    have hpert : ‖t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s‖ ≤ r/2:=by
      have h1 : ‖t • v₀.eval s‖ ≤ rad*M:=by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
      have h2 : ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ rad*M :=
        (hsum_w_bd α s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hα hM_pos.le)
      have hradM : rad*M ≤ r/4:=by
        calc rad*M ≤ (r/(4*M))*M:=mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
          _=r/4:=by field_simp [hM_pos.ne']
      exact (norm_add_le _ _).trans (by linarith)
    rw [hpert_eval, add_assoc]
    have:=norm_sub_norm_le (ψs.eval s) (-(t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hr_lb s hs]
  have hds_cont_sum : ∀ (h : H1Per m), ContinuousOn (fun s => dSign (ψs.eval s) (h.eval s)) (Icc c d) :=
    fun h s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt h.eval_continuous.continuousAt (hnz s hs)).continuousWithinAt
  have hΦ_diff : ∀ t α α', |t| ≤ rad → ‖α‖ ≤ rad → ‖α'‖ ≤ rad →
      ‖(Φ t α' - Φ t α)-(α' - α)‖ ≤ (1/2)*‖α' - α‖:=by
    intro t α α' ht hα hα'
    let D : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∑ i : Fin m, (α' i - α i) • (w i).eval s
    have hD_bd : ∀ s ∈ Icc c d, ‖D s‖ ≤ M*‖α' - α‖:=fun s hs => by
      have : D s = ∑ i : Fin m, (α' - α) i • (w i).eval s:=by ext j; simp [D]
      rw [this]; exact hsum_w_bd (α' - α) s hs
    have hα_lin : ∫ s in c..d, dSign (ψs.eval s) (D s) = α' - α:=by
      have hlin : ∀ s, dSign (ψs.eval s) (D s) = ∑ i : Fin m, (α' i - α i) • dSign (ψs.eval s) ((w i).eval s):=by
        intro s
        have hadd : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
            dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i):=by
          intro F f; classical
          induction F using Finset.induction_on with
          | empty => simp [dSign]
          | @insert x F hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
        rw [hadd]; refine Finset.sum_congr rfl fun i _ => ?_
        ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
      simp_rw [hlin]
      have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          IntervalIntegrable (fun s => (α' i - α i) • dSign (ψs.eval s) ((w i).eval s)) volume c d:=fun i _ =>
        ((hds_cont_sum (w i)).const_smul (α' i - α i)).intervalIntegrable_of_Icc hcd.le
      rw [intervalIntegral.integral_finset_sum hsum_int]
      ext j
      simp_rw [intervalIntegral.integral_smul, hw_int]
      simp [Pi.single_apply]
    have hpt : ∀ s ∈ Icc c d,
        ‖(H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) -
          dSign (ψs.eval s) (D s)‖ ≤ (6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖):=by
      intro s hs
      have hseg : ∀ u ∈ Icc (0 : ℝ) 1, r/2 ≤ ‖(mkPert t (α + u • (α' - α))).eval s‖:=fun u hu => by
        have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad:=by
          have : α + u • (α' - α)=(1-u) • α + u • α':=by rw [sub_smul, one_smul, smul_sub]; abel
          rw [this]
          calc ‖(1-u) • α + u • α'‖ ≤ (1-u)*‖α‖+u*‖α'‖ :=
                (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1])
            _ ≤ (1-u)*rad+u*rad:=add_le_add (mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left hα' hu.1)
            _=rad:=by ring
        exact hpert_lb t _ ht hnorm_u s hs
      have hdiff_eq : (mkPert t α').eval s-(mkPert t α).eval s=D s:=by
        rw [hpert_eval, hpert_eval]
        have : ∑ i : Fin m, α' i • (w i).eval s - ∑ i : Fin m, α i • (w i).eval s=D s:=by
          dsimp only [D]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
        rw [← this]; abel
      have hseg_eq : ∀ u : ℝ, (mkPert t (α + u • (α' - α))).eval s=(mkPert t α).eval s+u • D s:=fun u => by
        rw [hpert_eval, hpert_eval]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, D,
          mul_smul, Finset.smul_sum]; abel
      have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s+u • D s) (D s)) (Icc 0 1):=by
        intro u hu
        have hne_u : (mkPert t α).eval s+u • D s ≠ 0:=by
          rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
        exact (continuousAt_dSign (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
          continuousAt_const hne_u).continuousWithinAt
      have hftc : H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s) =
          ∫ u in (0 : ℝ)..1, dSign ((mkPert t α).eval s+u • D s) (D s):=by
        have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+x • D s))
              (dSign ((mkPert t α).eval s+u • D s) (D s)) u:=fun u hu => by
          rw [uIcc_of_le zero_le_one] at hu
          have hne : (mkPert t α).eval s+u • D s ≠ 0:=by
            rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
          have h0 : HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+u • D s+x • D s))
              (dSign ((mkPert t α).eval s+u • D s) (D s)) ((fun x : ℝ => x-u) u):=by
            simpa [sub_self] using hasDerivAt_signVec (v:=(mkPert t α).eval s+u • D s) (w:=D s) hne
          have hcomp:=HasDerivAt.scomp (𝕜:=ℝ) (h:=fun x : ℝ => x-u) u h0
            (by simpa using (hasDerivAt_id u).sub_const u)
          have heq : (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+u • D s+(x-u) • D s)) =
              fun x => H1Per.signVec ((mkPert t α).eval s+x • D s):=by
            funext x; congr 1; rw [sub_smul]; abel
          simpa [Function.comp_def, heq, one_smul] using hcomp
        have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s+u • D s) (D s)) (Icc 0 1):=by
          intro u hu
          refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
          set C:=6/(r/2) ^ 2*‖D s‖*‖D s‖+1
          refine ⟨ε / C, div_pos hε (by positivity), fun x hx hxd => ?_⟩
          have hx_lb : r/2 ≤ ‖(mkPert t α).eval s+x • D s‖:=by rw [← hseg_eq x]; exact hseg x hx
          have hu_lb : r/2 ≤ ‖(mkPert t α).eval s+u • D s‖:=by rw [← hseg_eq u]; exact hseg u hu
          have hstep:=norm_dSign_sub_le (r:=r/2) (by linarith) hx_lb hu_lb (w:=D s)
          have heq : (mkPert t α).eval s+x • D s-((mkPert t α).eval s+u • D s)=(x-u) • D s:=by
            rw [sub_smul]; abel
          rw [heq, norm_smul, Real.norm_eq_abs] at hstep
          rw [dist_eq_norm]; rw [Real.dist_eq] at hxd
          calc _ ≤ (6/(r/2) ^ 2*‖D s‖*‖D s‖) * |x-u|:=by linarith only [hstep]
            _ ≤ C * |x-u|:=mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
            _ < C*(ε / C):=mul_lt_mul_of_pos_left hxd (by positivity)
            _ = ε:=mul_div_cancel₀ ε (by positivity)
        have hf:=integral_eq_sub_of_hasDerivAt hd
          (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        simp only [one_smul, zero_smul, add_zero] at hf
        rw [← hdiff_eq, add_sub_cancel] at *
        exact hf.symm
      rw [hftc, show dSign (ψs.eval s) (D s) = ∫ _ in (0 : ℝ)..1, dSign (ψs.eval s) (D s) by simp,
        ← intervalIntegral.integral_sub]
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖)) fun u hu => ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at hu
        have hu_lb : r/2 ≤ ‖(mkPert t α).eval s+u • D s‖:=by rw [← hseg_eq u]; exact hseg u ⟨hu.1.le, hu.2⟩
        have hψ_lb : r/2 ≤ ‖ψs.eval s‖:=by linarith [hr_lb s hs, hr_pos]
        have hstep:=norm_dSign_sub_le (r:=r/2) (by linarith) hu_lb hψ_lb (w:=D s)
        have hdist_u : ‖(mkPert t α).eval s+u • D s - ψs.eval s‖ ≤ 2*M*rad:=by
          rw [← hseg_eq u, hpert_eval, add_assoc, add_sub_cancel_left]
          have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad:=by
            have : α + u • (α' - α)=(1-u) • α + u • α':=by rw [sub_smul, one_smul, smul_sub]; abel
            rw [this]
            exact (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1.le]
              have ha1:=mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)
              have ha2:=mul_le_mul_of_nonneg_left hα' hu.1.le
              linarith only [ha1, ha2])
          have h1 : ‖t • v₀.eval s‖ ≤ M*rad:=by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul (hv0_bd s hs) ht (abs_nonneg _) hM_pos.le
          have h2 : ‖∑ i : Fin m, (α + u • (α' - α)) i • (w i).eval s‖ ≤ M*rad :=
            (hsum_w_bd _ s hs).trans (mul_le_mul_of_nonneg_left hnorm_u hM_pos.le)
          exact (norm_add_le _ _).trans (by linarith)
        exact hstep.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdist_u (by positivity)) (hD_bd s hs) (norm_nonneg _) (by positivity))
      · exact (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      · exact intervalIntegrable_const
    have hnb : ‖(Φ t α' - Φ t α)-(α' - α)‖ ≤ K_lip*rad*‖α' - α‖:=by
      conv_lhs => rw [← hα_lin]
      have hsc_c : ∀ β, ‖β‖ ≤ rad → ContinuousOn (fun s => H1Per.signVec ((mkPert t β).eval s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun β hβ s hs => by
        have hne : (mkPert t β).eval s ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t β ht hβ s hs))
        exact ((continuousAt_signVec (mkPert t β).eval_continuous.continuousAt hne).sub
          (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
      have hsc_diff : ContinuousOn (fun s => H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) (Icc c d) :=
        fun s hs =>
          ((continuousAt_signVec (mkPert t α').eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α' ht hα' s hs)))).sub
           (continuousAt_signVec (mkPert t α).eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α ht hα s hs))))).continuousWithinAt
      have hiD : ContinuousOn (fun s => dSign (ψs.eval s) (D s)) (Icc c d):=fun s hs =>
        (continuousAt_dSign ψs.eval_continuous.continuousAt
          (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (α' i - α i)).continuousAt
          (hnz s hs)).continuousWithinAt
      rw [show Φ t α' - Φ t α = ∫ s in c..d, (H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) by
        dsimp only [Φ]; rw [← intervalIntegral.integral_sub ((hsc_c α' hα').intervalIntegrable_of_Icc hcd.le)
          ((hsc_c α hα).intervalIntegrable_of_Icc hcd.le)]
        exact integral_congr fun s _ => by abel,
        ← intervalIntegral.integral_sub (hsc_diff.intervalIntegrable_of_Icc hcd.le) (hiD.intervalIntegrable_of_Icc hcd.le)]
      have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
        (C:=(6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖)) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs; exact hpt s ⟨hs.1.le, hs.2⟩)
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _:=hbd
        _=K_lip*rad*‖α' - α‖:=by dsimp only [K_lip]; ring
    have hKrad : K_lip*rad ≤ 1/2:=by
      calc K_lip*rad ≤ K_lip*(1/(2*(K_lip+1))):=mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
        _ ≤ (K_lip+1)*(1/(2*(K_lip+1))):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _=1/2:=by field_simp [(by positivity : (0 : ℝ) < K_lip+1).ne']
    exact hnb.trans (mul_le_mul_of_nonneg_right hKrad (norm_nonneg _))
  set δt : ℝ:=min rad (rad/(2*((d-c)*(2/(r/2)*M)+1)))
  have hδt_pos : 0 < δt:=by positivity
  have hΦ_t0 : ∀ t, |t| ≤ rad → ‖Φ t 0‖ ≤ (d-c)*(2/(r/2)*M) * |t|:=fun t ht => by
    dsimp only [Φ]
    have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
      (C:=2/(r/2)*M * |t|) (fun s hs => by
        rw [uIoc_of_le hcd.le] at hs
        have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
        have hstep:=norm_signVec_sub_le (r:=r/2) (v:=ψs.eval s) (by linarith only [hr_pos])
          (hpert_lb t 0 ht (by simp [hrad_pos.le]) s hsI) (by linarith only [hr_lb s hsI, hr_pos])
        simp only [hpert_eval, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs] at hstep ⊢
        exact hstep.trans (by
          calc 2/(r/2)*(|t| * ‖v₀.eval s‖) ≤ 2/(r/2)*(|t| * M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv0_bd s hsI) (abs_nonneg _)) (by positivity)
            _=2/(r/2)*M * |t|:=by ring))
    rw [abs_of_pos hdc_pos] at hbd
    simpa [hpert_eval] using hbd.trans_eq (by ring)
  have hex_α : ∀ t, |t| ≤ δt → ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ t α = 0:=by
    intro t ht
    have ht_rad : |t| ≤ rad:=ht.trans (min_le_left _ _)
    let G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m):=fun α => α - Φ t α
    have hmaps : Set.MapsTo G (Metric.closedBall 0 rad) (Metric.closedBall 0 rad):=by
      intro α hα
      rw [Metric.mem_closedBall, dist_zero_right] at hα ⊢
      have h1 : ‖G α - G 0‖ ≤ (1/2)*‖α‖:=by
        have:=hΦ_diff t 0 α ht_rad (by simp [hrad_pos.le]) hα
        have heq : (Φ t α - Φ t 0)-(α - 0) = -(G α - G 0):=by dsimp only [G]; abel
        rw [heq, norm_neg, sub_zero] at this; exact this
      have h2 : ‖G 0‖ ≤ rad/2:=by
        dsimp only [G]; rw [zero_sub, norm_neg]
        calc ‖Φ t 0‖ ≤ (d-c)*(2/(r/2)*M) * |t|:=hΦ_t0 t ht_rad
          _ ≤ ((d-c)*(2/(r/2)*M)+1)*(rad/(2*((d-c)*(2/(r/2)*M)+1))) :=
              mul_le_mul (by linarith) (ht.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
          _=rad/2:=by field_simp [(by positivity : (0 : ℝ) < (d-c)*(2/(r/2)*M)+1).ne']
      calc ‖G α‖=‖(G α - G 0)+G 0‖:=by abel_nf
        _ ≤ ‖G α - G 0‖+‖G 0‖:=norm_add_le _ _
        _ ≤ (1/2)*rad+rad/2:=add_le_add (h1.trans (mul_le_mul_of_nonneg_left hα (by norm_num))) h2
        _=rad:=by ring
    have hcontr : ContractingWith (1/2 : NNReal) (hmaps.restrict G _ _):=by
      refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ⟨α, hα⟩ ⟨α', hα'⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hα hα'
      have:=hΦ_diff t α α' ht_rad hα hα'
      have heq : (Φ t α' - Φ t α)-(α' - α) = -(G α'-G α):=by dsimp only [G]; abel
      rw [heq, norm_neg] at this
      show dist (G α) (G α') ≤ ((1/2 : NNReal) : ℝ)*dist α α'
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (G α), norm_sub_rev α]
      exact this
    obtain ⟨α, hα, hfix, _, _⟩:=ContractingWith.exists_fixedPoint'
      (Metric.isClosed_closedBall.isComplete) hmaps hcontr (x:=0) (by simp [Metric.mem_closedBall, hrad_pos.le])
      (by rw [edist_dist]; exact ENNReal.ofReal_ne_top)
    refine ⟨α, by rwa [Metric.mem_closedBall, dist_zero_right] at hα, ?_⟩
    exact sub_eq_self.mp hfix
  have hineq : ∀ sgn : ℝ, sgn=1 ∨ sgn = -1 →
      0 ≤ sgn*(L2 v₀-inner ℝ μ Tv₀):=by
    intro sgn hsgn
    have hdir : ∀ t : ℝ, 0 < t → t ≤ δt →
        ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ (sgn*t) α = 0:=fun t ht htl =>
      hex_α (sgn*t) (by rwa [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos ht])
    choose αf hαf_bd hαf_zero using fun n : ℕ =>
      hdir (min δt (1/((n : ℝ)+1))) (lt_min hδt_pos (by positivity)) (min_le_left _ _)
    let tn : ℕ → ℝ:=fun n => min δt (1/((n : ℝ)+1))
    have htn_pos : ∀ n, 0 < tn n:=fun n => lt_min hδt_pos (by positivity)
    have htn_lim : Tendsto tn atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n => (htn_pos n).le) (fun n => min_le_right _ _)
    set K0 : ℝ:=(d-c)*(2/(r/2)*M)
    have hK0_nn : 0 ≤ K0:=by positivity
    have hα_O : ∀ n, ‖αf n‖ ≤ 2*K0*tn n:=fun n => by
      have ht_rad : |sgn*tn n| ≤ rad:=by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have h1:=hΦ_diff (sgn*tn n) 0 (αf n) ht_rad (by simp [hrad_pos.le]) (hαf_bd n)
      rw [hαf_zero n, zero_sub, sub_zero] at h1
      have h2:=hΦ_t0 (sgn*tn n) ht_rad
      rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)] at h2
      have htri : ‖αf n‖ ≤ ‖-Φ (sgn*tn n) 0 - αf n‖+‖Φ (sgn*tn n) 0‖:=by
        have:=norm_sub_le (-Φ (sgn*tn n) 0 - αf n) (-Φ (sgn*tn n) 0)
        have heq : (-Φ (sgn*tn n) 0 - αf n)-(-Φ (sgn*tn n) 0) = -αf n:=by abel
        rw [heq, norm_neg, norm_neg] at this; exact this
      linarith
    set Ctay : ℝ:=(d-c)*(12/r ^ 2)*(M*(1+2*K0)) ^ 2
    have hα_tay : ∀ n, ‖αf n+(sgn*tn n) • Tv₀‖ ≤ Ctay*(tn n) ^ 2:=fun n => by
      have ht_rad : |sgn*tn n| ≤ rad:=by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      let hn_vec : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
        (sgn*tn n) • v₀.eval s + ∑ i : Fin m, (αf n i) • (w i).eval s
      have hhn_bd : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ M*(1+2*K0)*tn n:=fun s hs => by
        have h1 : ‖(sgn*tn n) • v₀.eval s‖ ≤ M*tn n:=by
          rw [norm_smul, Real.norm_eq_abs, abs_mul,
            show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n), mul_comm]
          exact mul_le_mul_of_nonneg_right (hv0_bd s hs) (htn_pos n).le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ M*(2*K0*tn n) :=
          (hsum_w_bd (αf n) s hs).trans (mul_le_mul_of_nonneg_left (hα_O n) hM_pos.le)
        exact (norm_add_le _ _).trans (by linarith)
      have hhn_half : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ r/2:=fun s hs => by
        have h1 : ‖(sgn*tn n) • v₀.eval s‖ ≤ rad*M:=by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht_rad (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ rad*M :=
          (hsum_w_bd (αf n) s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hαf_bd n) hM_pos.le)
        have hradM : rad*M ≤ r/4:=by
          calc rad*M ≤ (r/(4*M))*M:=mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
            _=r/4:=by field_simp [hM_pos.ne']
        exact (norm_add_le _ _).trans (by linarith)
      have hlin_int : ∫ s in c..d, dSign (ψs.eval s) (hn_vec s)=(sgn*tn n) • Tv₀ + αf n:=by
        have hpt_l : ∀ s, dSign (ψs.eval s) (hn_vec s) =
            (sgn*tn n) • dSign (ψs.eval s) (v₀.eval s) + ∑ i : Fin m, (αf n i) • dSign (ψs.eval s) ((w i).eval s):=fun s => by
          have hd_add : ∀ (x y : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (x+y)=dSign (ψs.eval s) x+dSign (ψs.eval s) y:=fun x y => by
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
          have hd_smul : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (a • x)=a • dSign (ψs.eval s) x:=fun a x => by
            ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
          have hd_sum : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
              dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i):=fun F f => by
            classical
            induction F using Finset.induction_on with
            | empty => simp [dSign]
            | @insert x F hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hd_add, ih]
          dsimp only [hn_vec]; rw [hd_add, hd_smul, hd_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => hd_smul _ _
        simp_rw [hpt_l]
        have hsum_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d:=fun i _ =>
          ((hds_cont_sum (w i)).const_smul (αf n i)).intervalIntegrable_of_Icc hcd.le
        have hsum_tot : IntervalIntegrable (fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d:=by
          have h:=IntervalIntegrable.sum Finset.univ hsum_i
          have hfn : (∑ i : Fin m, fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) =
              fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s):=by funext s; simp
          rwa [hfn] at h
        have hv0_i : IntervalIntegrable (fun s => (sgn*tn n) • dSign (ψs.eval s) (v₀.eval s)) volume c d :=
          ((hds_cont_sum v₀).const_smul (sgn*tn n)).intervalIntegrable_of_Icc hcd.le
        rw [intervalIntegral.integral_add hv0_i hsum_tot,
          intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hsum_i]
        congr 1; ext j
        simp_rw [intervalIntegral.integral_smul, hw_int]
        simp [Pi.single_apply]
      have hdiff_eq : -((sgn*tn n) • Tv₀ + αf n) =
          ∫ s in c..d, (H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s)-dSign (ψs.eval s) (hn_vec s)):=by
        have h0:=hαf_zero n
        dsimp only [Φ] at h0
        have heq_f : ∀ s, (mkPert (sgn*tn n) (αf n)).eval s = ψs.eval s+hn_vec s:=fun s => by
          rw [hpert_eval]; dsimp only [hn_vec]; abel
        have h0' : ∫ s in c..d, (H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s))=0:=by
          change ∫ s in c..d, (H1Per.signVec ((mkPert (sgn*tn n) (αf n)).eval s)-H1Per.signVec (ψs.eval s))=0 at h0
          simpa only [heq_f] using h0
        have hcs1 : ContinuousOn (fun s => H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
          have hne1 : ψs.eval s+hn_vec s ≠ 0:=by rw [← heq_f s]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs))
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn*tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact ((continuousAt_signVec (ψs.eval_continuous.continuousAt.add hhn_c) hne1).sub
            (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
        have hcs2 : ContinuousOn (fun s => dSign (ψs.eval s) (hn_vec s)) (Icc c d):=fun s hs => by
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn*tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact (continuousAt_dSign ψs.eval_continuous.continuousAt hhn_c (hnz s hs)).continuousWithinAt
        rw [intervalIntegral.integral_sub (hcs1.intervalIntegrable_of_Icc hcd.le) (hcs2.intervalIntegrable_of_Icc hcd.le),
          h0', zero_sub, hlin_int]
      rw [show αf n+(sgn*tn n) • Tv₀=(sgn*tn n) • Tv₀ + αf n by abel, ← norm_neg, hdiff_eq]
      have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
        (C:=12/r ^ 2*(M*(1+2*K0)*tn n) ^ 2) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs
          have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
          exact (norm_signVec_taylor_le hr_pos (hr_lb s hsI) (hhn_half s hsI)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hhn_bd s hsI) 2) (by positivity)))
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _:=hbd
        _=Ctay*(tn n) ^ 2:=by dsimp only [Ctay]; ring
    have hα_lim : Tendsto (fun n => (tn n)⁻¹ • αf n) atTop (𝓝 (-(sgn • Tv₀))):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ n, ‖(tn n)⁻¹ • αf n-(-(sgn • Tv₀))‖ ≤ Ctay*tn n:=fun n => by
        rw [sub_neg_eq_add, show (tn n)⁻¹ • αf n+sgn • Tv₀=(tn n)⁻¹ • (αf n+(sgn*tn n) • Tv₀) by
          rw [smul_add, smul_smul, show (tn n)⁻¹ * (sgn*tn n)=sgn by field_simp [(htn_pos n).ne']],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
        calc (tn n)⁻¹ * ‖αf n+(sgn*tn n) • Tv₀‖
            ≤ (tn n)⁻¹ * (Ctay*(tn n) ^ 2):=mul_le_mul_of_nonneg_left (hα_tay n) (inv_nonneg.mpr (htn_pos n).le)
          _=Ctay*tn n:=by field_simp [(htn_pos n).ne']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [mul_zero] using htn_lim.const_mul Ctay) (fun _ => norm_nonneg _) hle
    have hge_n : ∀ n, 0 ≤ ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n:=by
      intro n
      let ψn:=mkPert (sgn*tn n) (αf n)
      have hψn_out : ∀ s ∈ Ioo (0 : ℝ) (2*π), s ∉ Ioo c d → ψn.eval s = ψs.eval s:=fun s hs hnot => by
        rw [hpert_eval, hv₀_supp s hs hnot, smul_zero, add_zero]
        have : ∑ i : Fin m, αf n i • (w i).eval s=0 :=
          Finset.sum_eq_zero fun i _ => by rw [hw_supp i s (Ioo_subset_Icc_self hs) hnot, smul_zero]
        rw [this, add_zero]
      have hmass_pos : 0 < ψn.mass:=by
        have ht_rad : |sgn*tn n| ≤ rad:=by
          rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
          exact (min_le_left _ _).trans (min_le_left _ _)
        have h1 : ∫ s in c..d, (r/2) ^ 2 ≤ ∫ s in c..d, ‖ψn.eval s‖ ^ 2 :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((ψn.eval_continuous.norm.pow 2).intervalIntegrable c d) fun s hs =>
              pow_le_pow_left₀ (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs) 2
        have h2 : ∫ s in c..d, ‖ψn.eval s‖ ^ 2 ≤ ψn.mass:=by
          dsimp only [H1Per.mass]
          rw [integral_of_le hcd.le, integral_of_le h2pi.le]
          exact setIntegral_mono_set
            (((ψn.eval_continuous.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Ioc_subset_Ioc hc0 hd2).eventuallyLE
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact lt_of_lt_of_le (mul_pos hdc_pos (by positivity)) (h1.trans h2)
      obtain ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
      let un : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo c d then H1Per.signVec (ψn.eval s) else u s
      have hψn_adm : (ψn.smul (√ ψn.mass)⁻¹).Admissible:=by
        refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmass_pos)) ?_ ⟨un, ?_, ?_, ?_, ?_⟩
        · rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmass_pos.le, inv_mul_cancel₀ hmass_pos.ne']
        · have h1 : AEStronglyMeasurable (fun s => H1Per.signVec (ψn.eval s)) (volume.restrict (Ioo c d)):=by
            have ht_rad : |sgn*tn n| ≤ rad:=by
              rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
              exact (min_le_left _ _).trans (min_le_left _ _)
            have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs =>
              (continuousAt_signVec ψn.eval_continuous.continuousAt
                (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
            exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          have heq : un=Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo c d)ᶜ u:=by
            ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
            · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
            · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
          rw [heq]
          have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
          have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
              (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
            rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
              Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            exact h1
          exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
        · filter_upwards [hubd] with s hb
          dsimp only [un]; split_ifs
          · exact H1Per.signVec_norm_le_one _
          · exact hb
        · have hIoo : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), s ∈ Ioo (0 : ℝ) (2*π):=by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            exact ae_restrict_mem measurableSet_Ioo
          filter_upwards [husgn, hIoo] with s hs hsm hne
          dsimp only [un]; split_ifs with hin
          · rfl
          · rw [hψn_out s hsm hin] at hne ⊢; exact hs hne
        · have hdiff_0 : ∫ s in (0 : ℝ)..2*π, (un s-u s)=0:=by
            rw [integral_of_le h2pi.le]
            have hsupp : ∫ s in Ioc (0 : ℝ) (2*π), (un s-u s) = ∫ s in Ioo c d, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
              have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
              have heq_ae : (fun s => un s-u s) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))]
                  Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
                filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm
                by_cases hin : s ∈ Ioo c d
                · dsimp only [un]; rw [if_pos hin, Set.indicator_of_mem hin, hs (hnz s ⟨hin.1.le, hin.2.le⟩)]
                · dsimp only [un]; rw [if_neg hin, Set.indicator_of_notMem hin, sub_self]
              rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
                Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            rw [hsupp, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le]
            exact hαf_zero n
          have h1 : ∫ s in (0 : ℝ)..2*π, un s=(∫ s in (0 : ℝ)..2*π, (un s-u s)) + ∫ s in (0 : ℝ)..2*π, u s:=by
            have hu_int : IntervalIntegrable u volume 0 (2*π) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hum 1 hubd |>.integrable one_le_two)
            have hun_int : IntervalIntegrable un volume 0 (2*π):=by
              have hun_m : AEStronglyMeasurable un (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
                have ht_rad : |sgn*tn n| ≤ rad:=by
                  rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
                  exact (min_le_left _ _).trans (min_le_left _ _)
                have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs =>
                  (continuousAt_signVec ψn.eval_continuous.continuousAt
                    (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
                have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
                have heq : un=Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo c d)ᶜ u:=by
                  ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
                  · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
                  · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
                rw [heq]
                have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
                    (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
                  rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
                    Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
                  exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
                exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
              have hun_b : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖un s‖ ≤ 1:=by
                filter_upwards [hubd] with s hb; dsimp only [un]; split_ifs <;> [exact H1Per.signVec_norm_le_one _; exact hb]
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hun_m 1 hun_b |>.integrable one_le_two)
            rw [← intervalIntegral.integral_add (hun_int.sub hu_int) hu_int]
            exact integral_congr fun s _ => by abel
          rw [h1, hdiff_0, huint, add_zero]
      have hmin_n:=hmin _ hψn_adm
      rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmass_pos.le] at hmin_n
      have:=(le_inv_mul_iff₀ hmass_pos).mp hmin_n
      exact div_nonneg (by linarith) (htn_pos n).le
    let βn : ℕ → EuclideanSpace ℝ (Fin m):=fun n => (tn n)⁻¹ • αf n
    have hβ_bd : ∀ n, ‖βn n‖ ≤ 2*K0:=fun n => by
      dsimp only [βn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
      calc (tn n)⁻¹ * ‖αf n‖ ≤ (tn n)⁻¹ * (2*K0*tn n):=mul_le_mul_of_nonneg_left (hα_O n) (inv_nonneg.mpr (htn_pos n).le)
        _=2*K0:=by field_simp [(htn_pos n).ne']
    have hbilin : ∀ (a b : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp a 2 (volume.restrict (Ioc 0 (2*π))) →
        MemLp b 2 (volume.restrict (Ioc 0 (2*π))) →
        ∀ t : ℝ, (∫ s in (0 : ℝ)..2*π, ‖a s+t • b s‖ ^ 2)-(∫ s in (0 : ℝ)..2*π, ‖a s‖ ^ 2) =
          2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (a s) (b s))+t ^ 2*(∫ s in (0 : ℝ)..2*π, ‖b s‖ ^ 2):=by
      intro a b ha hb t
      have hi1 : IntervalIntegrable (fun s => ‖a s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (ha.integrable_norm_pow two_ne_zero)
      have hi2 : IntervalIntegrable (fun s => 2*t*inner ℝ (a s) (b s)) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ha hb).const_mul (2*t))
      have hi3 : IntervalIntegrable (fun s => t ^ 2*‖b s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((hb.integrable_norm_pow two_ne_zero).const_mul (t ^ 2))
      have heq : ∫ s in (0 : ℝ)..2*π, ‖a s+t • b s‖ ^ 2 =
          (∫ s in (0 : ℝ)..2*π, ‖a s‖ ^ 2) +
          2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (a s) (b s)) +
          t ^ 2*(∫ s in (0 : ℝ)..2*π, ‖b s‖ ^ 2):=by
        have hstep_c : ∀ s, ‖a s+t • b s‖ ^ 2=(‖a s‖ ^ 2+2*t*inner ℝ (a s) (b s))+t ^ 2*‖b s‖ ^ 2:=fun s => by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖a s‖ ^ 2+2*t*inner ℝ (a s) (b s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_c s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hlim_val : Tendsto (fun n =>
        ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n)
        atTop (𝓝 (2*sgn*(L2 v₀-inner ℝ μ Tv₀))):=by
      have hterm_eq : ∀ n,
          ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n =
          2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)) +
          tn n*((∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
            lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)):=by
        intro n
        let dg : ℝ → EuclideanSpace ℝ (Fin m):=fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s
        let dv : ℝ → EuclideanSpace ℝ (Fin m):=fun s => sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s
        have hdg_mem : MemLp dg 2 (volume.restrict (Ioc 0 (2*π))) :=
          (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
        have hdv_cont : Continuous dv :=
          (v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
            (w i).eval_continuous.const_smul (βn n i))
        have hdv_mem : MemLp dv 2 (volume.restrict (Ioc 0 (2*π))):=by
          obtain ⟨C, hC⟩:=isCompact_Icc.exists_bound_of_continuousOn hdv_cont.continuousOn
          exact MemLp.of_bound hdv_cont.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hψ_mem : MemLp ψs.eval 2 (volume.restrict (Ioc 0 (2*π))):=by
          obtain ⟨C, hC⟩:=isCompact_Icc.exists_bound_of_continuousOn ψs.eval_continuous.continuousOn
          exact MemLp.of_bound ψs.eval_continuous.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hg_eq : ∀ s, (mkPert (sgn*tn n) (αf n)).g s = ψs.g s+tn n • dg s:=fun s => by
          change ψs.g s+(sgn*tn n) • v₀.g s + ∑ i, αf n i • (w i).g s=_
          simp only [dg, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n*sgn=sgn*tn n:=mul_comm _ _
          have h2 : ∀ i, tn n*((tn n)⁻¹ * αf n i) = αf n i:=fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hv_eq : ∀ s, (mkPert (sgn*tn n) (αf n)).eval s = ψs.eval s+tn n • dv s:=fun s => by
          rw [hpert_eval]
          simp only [dv, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n*sgn=sgn*tn n:=mul_comm _ _
          have h2 : ∀ i, tn n*((tn n)⁻¹ * αf n i) = αf n i:=fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hE:=hbilin ψs.g dg ψs.hg_mem hdg_mem (tn n)
        have hM:=hbilin ψs.eval dv hψ_mem hdv_mem (tn n)
        have hE_eq : (mkPert (sgn*tn n) (αf n)).energy = ∫ s in (0 : ℝ)..2*π, ‖ψs.g s+tn n • dg s‖ ^ 2 :=
          integral_congr fun s _ => by rw [hg_eq s]
        have hM_eq : (mkPert (sgn*tn n) (αf n)).mass = ∫ s in (0 : ℝ)..2*π, ‖ψs.eval s+tn n • dv s‖ ^ 2 :=
          integral_congr fun s _ => by rw [hv_eq s]
        have hcross_g : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s) =
            sgn*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v₀.g s)) +
            ∑ i : Fin m, βn n i*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)):=by
          simp_rw [dg, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hig_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i*inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2*π):=fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i*inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              (integrable_finset_sum Finset.univ fun i _ => (memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_v0 : IntervalIntegrable (fun s => sgn*inner ℝ (ψs.g s) (v₀.g s)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem v₀.hg_mem).const_mul sgn)
          rw [intervalIntegral.integral_add hig_v0 hig_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hig_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hcross_v : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s) =
            sgn*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v₀.eval s)) +
            ∑ i : Fin m, βn n i*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)):=by
          simp_rw [dv, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hiv_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i*inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2*π):=fun i _ =>
            (Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          have hiv_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i*inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2*π) :=
            (continuous_finset_sum Finset.univ fun i _ => Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          have hiv_v0 : IntervalIntegrable (fun s => sgn*inner ℝ (ψs.eval s) (v₀.eval s)) volume 0 (2*π) :=
            (Continuous.mul continuous_const (ψs.eval_continuous.inner v₀.eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          rw [intervalIntegral.integral_add hiv_v0 hiv_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hiv_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hlam0 : ψs.energy-lam * ψs.mass=0:=by rw [hadm.1, mul_one]; dsimp only [lam]; ring
        have hlin_comb : (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s)) -
            lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s)) =
            sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i):=by
          rw [hcross_g, hcross_v]; dsimp only [L2]
          rw [mul_add, Finset.mul_sum]
          have : (∑ i : Fin m, βn n i * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)) -
              ∑ i : Fin m, lam*(βn n i * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)) =
              ∑ i : Fin m, βn n i*((∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)) -
                lam * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)):=by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          linarith
        have hnum : (mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass =
            tn n*(2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)) +
              tn n*((∫ s in (0 : ℝ)..2*π, ‖dg s‖ ^ 2) -
                lam*(∫ s in (0 : ℝ)..2*π, ‖dv s‖ ^ 2))):=by
          rw [hE_eq, hM_eq]
          dsimp only [H1Per.energy, H1Per.mass] at hlam0
          have hsub_em : ((∫ s in (0 : ℝ)..2*π, ‖ψs.g s+tn n • dg s‖ ^ 2) -
              lam*(∫ s in (0 : ℝ)..2*π, ‖ψs.eval s+tn n • dv s‖ ^ 2)) =
              2*tn n*((∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s)) -
                lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s))) +
              (tn n) ^ 2*((∫ s in (0 : ℝ)..2*π, ‖dg s‖ ^ 2) -
                lam*(∫ s in (0 : ℝ)..2*π, ‖dv s‖ ^ 2)):=by
            have:=congrArg₂ (· - lam * ·) hE hM
            linarith only [this, hlam0]
          rw [hsub_em, hlin_comb]; ring
        rw [hnum, mul_div_cancel_left₀ _ (htn_pos n).ne']
      simp_rw [hterm_eq]
      have hquad_bd : ∃ Q : ℝ, ∀ n, |(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)| ≤ Q:=by
        have hvec_sq : ∀ (x : EuclideanSpace ℝ (Fin m)) (y : Fin m → EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin m)),
            ‖β‖ ≤ 2*K0 → ‖sgn • x + ∑ i : Fin m, β i • y i‖ ^ 2 ≤
              ((m : ℝ)+1)*(‖x‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖y i‖ ^ 2):=fun x y β hβ => by
          have hsgn1 : |sgn| = 1:=by rcases hsgn with rfl | rfl <;> norm_num
          have h1 : ‖sgn • x + ∑ i : Fin m, β i • y i‖ ≤ ‖x‖ + ∑ i : Fin m, (2*K0)*‖y i‖:=by
            calc _ ≤ ‖sgn • x‖ + ∑ i : Fin m, ‖β i • y i‖ :=
                  (norm_add_le _ _).trans (by linarith only [norm_sum_le Finset.univ (fun i => β i • y i)])
              _ ≤ ‖x‖ + ∑ i : Fin m, (2*K0)*‖y i‖:=by
                  refine add_le_add (by rw [norm_smul, Real.norm_eq_abs, hsgn1, one_mul]) (Finset.sum_le_sum fun i _ => ?_)
                  rw [norm_smul, Real.norm_eq_abs]
                  have hbi : |β i| ≤ 2*K0 :=
                    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le β i : |β i| ≤ ‖β‖).trans hβ
                  exact mul_le_mul_of_nonneg_right hbi (norm_nonneg _)
          have hcs:=sq_sum_le_card_mul_sum_sq (s:=(Finset.univ : Finset (Option (Fin m))))
            (f:=fun o => match o with | none => ‖x‖ | some i => (2*K0)*‖y i‖)
          have hcard : (Finset.univ : Finset (Option (Fin m))).card=m+1:=by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          rw [hcard, Fintype.sum_option, Fintype.sum_option] at hcs
          refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans_eq ?_)
          simp only [Nat.cast_add, Nat.cast_one, mul_pow, ← Finset.mul_sum]
        set Qg : ℝ:=((m : ℝ)+1)*(v₀.energy+(2*K0) ^ 2 * ∑ i : Fin m, (w i).energy)
        set Qv : ℝ:=((m : ℝ)+1)*(v₀.mass+(2*K0) ^ 2 * ∑ i : Fin m, (w i).mass)
        have hlam_nn : 0 ≤ lam:=intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        refine ⟨Qg+lam*Qv, fun n => ?_⟩
        have hQg : ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 ≤ Qg:=by
          have hlhs_lp : MemLp (fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s) 2 (volume.restrict (Ioc 0 (2*π))) :=
            (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
          have hi_l : IntervalIntegrable (fun s => ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hlhs_lp.integrable_norm_pow two_ne_zero)
          have hi_v0 : IntervalIntegrable (fun s => ‖v₀.g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => ‖(w i).g s‖ ^ 2) volume 0 (2*π):=fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wsum : IntervalIntegrable (fun s => (2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((integrable_finset_sum Finset.univ fun i _ => (w i).hg_mem.integrable_norm_pow two_ne_zero).const_mul ((2*K0) ^ 2))
          have hi_r : IntervalIntegrable (fun s => ((m : ℝ)+1)*(‖v₀.g s‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2)) volume 0 (2*π) :=
            (hi_v0.add hi_wsum).const_mul ((m : ℝ)+1)
          refine (intervalIntegral.integral_mono_on h2pi.le hi_l hi_r
            fun s _ => hvec_sq (v₀.g s) (fun i => (w i).g s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_v0 hi_wsum,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hi_wi]
          rfl
        have hQv : ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 ≤ Qv:=by
          have hc_l : Continuous (fun s => ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2) :=
            ((v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
              (w i).eval_continuous.const_smul (βn n i))).norm.pow 2
          have hc_v0 : Continuous (fun s => ‖v₀.eval s‖ ^ 2):=v₀.eval_continuous.norm.pow 2
          have hc_wi : ∀ i : Fin m, Continuous (fun s => ‖(w i).eval s‖ ^ 2):=fun i => (w i).eval_continuous.norm.pow 2
          have hc_wsum : Continuous (fun s => (2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2) :=
            continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => hc_wi i)
          have hc_r : Continuous (fun s => ((m : ℝ)+1)*(‖v₀.eval s‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2)) :=
            continuous_const.mul (hc_v0.add hc_wsum)
          refine (intervalIntegral.integral_mono_on h2pi.le
            (hc_l.intervalIntegrable (μ:=volume) 0 (2*π))
            (hc_r.intervalIntegrable (μ:=volume) 0 (2*π))
            fun s _ => hvec_sq (v₀.eval s) (fun i => (w i).eval s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (hc_v0.intervalIntegrable (μ:=volume) 0 (2*π))
              (hc_wsum.intervalIntegrable (μ:=volume) 0 (2*π)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum fun i _ => (hc_wi i).intervalIntegrable (μ:=volume) 0 (2*π)]
          rfl
        have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        have hv_nn : 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        rw [abs_le]; constructor <;> nlinarith [hQg, hQv]
      obtain ⟨Q, hQ⟩:=hquad_bd
      have hterm2 : Tendsto (fun n => tn n*((∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2))) atTop (𝓝 0):=by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [mul_zero] using htn_lim.mul_const Q) (fun _ => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (htn_pos n)]
        exact mul_le_mul_of_nonneg_left (hQ n) (htn_pos n).le
      have hterm1 : Tendsto (fun n => 2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)))
          atTop (𝓝 (2*sgn*(L2 v₀-inner ℝ μ Tv₀))):=by
        have hβi : ∀ i : Fin m, Tendsto (fun n => βn n i) atTop (𝓝 (-(sgn*Tv₀ i))):=fun i => by
          simpa [Function.comp_def, βn] using (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hα_lim
        have hsum_lim:=tendsto_finset_sum Finset.univ fun i _ => (hβi i).mul_const (L2 (w i))
        have hμ_eq : inner ℝ μ Tv₀ = ∑ i : Fin m, L2 (w i)*Tv₀ i:=by
          dsimp only [μ]; simp [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]
        convert (tendsto_const_nhds.add hsum_lim).const_mul 2 using 1
        rw [hμ_eq]
        have : ∑ i : Fin m, -(sgn*Tv₀ i)*L2 (w i) = -sgn * ∑ i : Fin m, L2 (w i)*Tv₀ i:=by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      simpa [add_zero] using hterm1.add hterm2
    linarith only [ge_of_tendsto hlim_val (Eventually.of_forall hge_n)]
  have h1:=hineq 1 (Or.inl rfl)
  have h2:=hineq (-1) (Or.inr rfl)
  linarith
end MultiplierRegularity
section ELComplete
lemma harmonic_vec_eq {m : ℕ} {a b lam : ℝ} (hlam : 0 < lam)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    let ω:=√ lam
    ∀ s ∈ Ioo a b,
      ψ s=Real.cos (ω * (s-s₀)) • ψ s₀+(Real.sin (ω * (s-s₀)) / ω) • ψ' s₀:=by
  intro ω s hs
  have hω_pos : 0 < ω:=Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2=lam:=Real.sq_sqrt hlam.le
  let φ : ℝ → EuclideanSpace ℝ (Fin m):=fun t =>
    Real.cos (ω * (t-s₀)) • ψ s₀+(Real.sin (ω * (t-s₀)) / ω) • ψ' s₀
  let φ' : ℝ → EuclideanSpace ℝ (Fin m):=fun t =>
    (-(ω * Real.sin (ω * (t-s₀)))) • ψ s₀+Real.cos (ω * (t-s₀)) • ψ' s₀
  have hφ1 : ∀ t, HasDerivAt φ (φ' t) t:=fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x-s₀)) ω t:=by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have hc : HasDerivAt (fun x => Real.cos (ω * (x-s₀)) • ψ s₀) ((-(ω * Real.sin (ω * (t-s₀)))) • ψ s₀) t:=by
      refine (((Real.hasDerivAt_cos (ω * (t-s₀))).comp t hl).smul_const (ψ s₀)).congr_deriv ?_
      congr 1; ring
    have hsn : HasDerivAt (fun x => (Real.sin (ω * (x-s₀)) / ω) • ψ' s₀) (Real.cos (ω * (t-s₀)) • ψ' s₀) t:=by
      refine ((((Real.hasDerivAt_sin (ω * (t-s₀))).comp t hl).div_const ω).smul_const (ψ' s₀)).congr_deriv ?_
      congr 1; field_simp [hω_pos.ne']
    exact hc.add hsn
  have hφ2 : ∀ t, HasDerivAt φ' (-(lam • φ t)) t:=fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x-s₀)) ω t:=by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have h1 : HasDerivAt (fun x => (-(ω * Real.sin (ω * (x-s₀)))) • ψ s₀)
        ((-ω * (Real.cos (ω * (t-s₀)) * ω)) • ψ s₀) t :=
      ((((Real.hasDerivAt_sin (ω * (t-s₀))).comp t hl).const_mul (-ω)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)).smul_const (ψ s₀)
    have h2 : HasDerivAt (fun x => Real.cos (ω * (x-s₀)) • ψ' s₀)
        ((-Real.sin (ω * (t-s₀)) * ω) • ψ' s₀) t:=by
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * (x-s₀))) (-Real.sin (ω * (t-s₀)) * ω) t :=
        ((Real.hasDerivAt_cos (ω * (t-s₀))).comp t hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact hcos.smul_const (ψ' s₀)
    refine (h1.add h2).congr_deriv ?_
    ext i
    simp only [φ, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hω_sq]; field_simp [hω_pos.ne']; ring
  let δ : ℝ → EuclideanSpace ℝ (Fin m):=fun t => ψ t - φ t
  let δ' : ℝ → EuclideanSpace ℝ (Fin m):=fun t => ψ' t - φ' t
  let E : ℝ → ℝ:=fun t => ‖δ' t‖ ^ 2+lam*‖δ t‖ ^ 2
  have hEd : ∀ t ∈ Ioo a b, HasDerivAt E 0 t:=fun t ht => by
    have hδ1 : HasDerivAt δ (δ' t) t:=(hd1 t ht).sub (hφ1 t)
    have hδ2 : HasDerivAt δ' (-(lam • δ t)) t :=
      ((hd2 t ht).sub (hφ2 t)).congr_deriv (by dsimp only [δ]; rw [smul_sub]; abel)
    have h1 : HasDerivAt (fun x => ‖δ' x‖ ^ 2) (2*inner ℝ (δ' t) (-(lam • δ t))) t:=by
      have heq : (fun x => ‖δ' x‖ ^ 2)=fun x => inner ℝ (δ' x) (δ' x):=by ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (hδ2.inner ℝ hδ2).congr_deriv (by rw [real_inner_comm (-(lam • δ t))]; ring)
    have h2 : HasDerivAt (fun x => lam*‖δ x‖ ^ 2) (2*lam*inner ℝ (δ t) (δ' t)) t:=by
      have heq : (fun x => lam*‖δ x‖ ^ 2)=fun x => lam*inner ℝ (δ x) (δ x):=by ext x; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact ((hδ1.inner ℝ hδ1).const_mul lam).congr_deriv (by rw [real_inner_comm (δ' t)]; ring)
    exact (h1.add h2).congr_deriv (by rw [inner_neg_right, real_inner_smul_right, real_inner_comm (δ' t)]; ring)
  have hEs:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hEd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hEd t ht).deriv) hs hs₀
  have hE0 : E s₀=0:=by simp [E, δ, δ', φ, φ']
  rw [hE0] at hEs
  have hδ_0 : ‖δ s‖ ^ 2=0:=by nlinarith [sq_nonneg ‖δ' s‖, sq_nonneg ‖δ s‖, hlam, hEs]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hδ_0))
lemma el_zero_force_dirichlet {m : ℕ} {ℓ lam : ℝ}
    (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousOn ψ (Icc 0 ℓ))
    (h0 : ψ 0=0) (hψℓ : ψ ℓ = 0)
    (hd1 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(lam • ψ s)) s)
    (hnz : ∀ s ∈ Ioo 0 ℓ, ψ s ≠ 0)
    (hw_bd : ‖∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s)‖ ≤ 2*π - ℓ) : False:=by
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  set ω:=√ lam
  have hω_pos : 0 < ω:=Real.sqrt_pos.mpr hlam_pos
  have hω_lt : ω < 1:=by have:=Real.sqrt_lt_sqrt hlam_pos.le hlam_lt; simpa using this
  have hsol:=harmonic_vec_eq hlam_pos hd1 hd2 (s₀:=ℓ / 2) ⟨by linarith, by linarith⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
    Real.cos (ω * (s - ℓ / 2)) • ψ (ℓ / 2)+(Real.sin (ω * (s - ℓ / 2)) / ω) • ψ' (ℓ / 2)
  have hφ_cont : Continuous φ:=by fun_prop
  have hφ_eq : ∀ s ∈ Icc 0 ℓ, ψ s = φ s:=fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] 0) (𝓝 (ψ 0)):=(hcont 0 ⟨le_rfl, hℓ_pos.le⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] 0) (𝓝 (φ 0)):=hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] 0] φ:=eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] (0 : ℝ)).NeBot:=left_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    rcases hs.2.eq_or_lt with h_eq | h2
    · rw [h_eq]
      have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (ψ ℓ)):=(hcont ℓ ⟨hℓ_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (φ ℓ)):=hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] ℓ] φ:=eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] ℓ).NeBot:=right_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    · exact hsol s ⟨h1, h2⟩
  have hφ0 : φ 0=0:=by rw [← hφ_eq 0 ⟨le_rfl, hℓ_pos.le⟩, h0]
  have hφℓ : φ ℓ = 0:=by rw [← hφ_eq ℓ ⟨hℓ_pos.le, le_rfl⟩, hψℓ]
  set α:=ω * (ℓ / 2)
  have hα_pos : 0 < α:=mul_pos hω_pos (by linarith)
  have hα_lt : α < π:=by
    have : ω * ℓ < 2*π:=by nlinarith [Real.pi_pos, hω_lt, hℓ_le]
    dsimp only [α]; linarith
  have hsum : (2*Real.cos α) • ψ (ℓ / 2)=0:=by
    have:=congrArg₂ (· + ·) hφ0 hφℓ
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2*Real.cos α) • ψ (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2)+(-(Real.sin α) / ω) • ψ' (ℓ / 2)) +
      (Real.cos α • ψ (ℓ / 2)+(Real.sin α / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, two_mul, add_smul]; abel, this, add_zero]
  have hdiff : (2*Real.sin α / ω) • ψ' (ℓ / 2)=0:=by
    have:=congrArg₂ (· - ·) hφℓ hφ0
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2*Real.sin α / ω) • ψ' (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2)+(Real.sin α / ω) • ψ' (ℓ / 2)) -
      (Real.cos α • ψ (ℓ / 2)+(-(Real.sin α) / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, show 2*Real.sin α / ω = Real.sin α / ω + Real.sin α / ω by ring, add_smul]; abel,
      this, sub_zero]
  have hsin_pos : 0 < Real.sin α:=Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hψ'_0 : ψ' (ℓ / 2)=0:=(smul_eq_zero.mp hdiff).resolve_left (by positivity)
  have hψ_ne : ψ (ℓ / 2) ≠ 0:=hnz (ℓ / 2) ⟨by linarith, by linarith⟩
  have hcos_0 : Real.cos α = 0:=by
    have:=(smul_eq_zero.mp hsum).resolve_right hψ_ne; linarith
  have hα_eq : α = π/2:=by
    rcases Real.cos_eq_zero_iff.mp hcos_0 with ⟨k, hk⟩
    have hk0 : k=0:=by
      have : -1 < (k : ℝ):=by nlinarith [Real.pi_pos, hk]
      have : (k : ℝ) < 1:=by nlinarith [Real.pi_pos, hk]
      have : -1 < k:=by exact_mod_cast (by assumption : (-1 : ℝ) < k)
      have : k < 1:=by exact_mod_cast (by assumption : (k : ℝ) < 1)
      omega
    subst hk0; simpa using hk
  have hval : ∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s) = ℓ • H1Per.signVec (ψ (ℓ / 2)):=by
    rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have : ∫ s in Ioo 0 ℓ, H1Per.signVec (ψ s) = ∫ _ in Ioo 0 ℓ, H1Per.signVec (ψ (ℓ / 2)):=by
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
      rw [hsol s hs, hψ'_0, smul_zero, add_zero]
      have harg_lo : -(π/2) < ω * (s - ℓ / 2):=by
        have : -(ℓ / 2) < s - ℓ / 2:=by linarith [hs.1]
        have:=mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (-(ℓ / 2)) = -α by dsimp only [α]; ring, hα_eq]
      have harg_hi : ω * (s - ℓ / 2) < π/2:=by
        have : s - ℓ / 2 < ℓ / 2:=by linarith [hs.2]
        have:=mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (ℓ / 2) = α by rfl, hα_eq]
      exact H1Per.signVec_smul_pos (Real.cos_pos_of_mem_Ioo ⟨harg_lo, harg_hi⟩) _
    rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hℓ_pos.le, sub_zero]
  rw [hval, norm_smul, Real.norm_of_nonneg hℓ_pos.le, H1Per.signVec_of_ne_zero hψ_ne,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ_ne), mul_one] at hw_bd
  linarith
lemma el_regularity_Ioo {m : ℕ} {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2*π)
    {ψs : H1Per m} {μ : EuclideanSpace ℝ (Fin m)}
    (hnz : ∀ s ∈ Ioo a b, ψs.eval s ≠ 0)
    (hvar_supp : ∀ (c d : ℝ) (v : H1Per m), a < c → c < d → d < b →
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
      (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
        lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)) =
      inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s))) :
    ∃ ψ' : ℝ → EuclideanSpace ℝ (Fin m),
      (∀ s ∈ Ioo a b, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψs.eval s)-forceTerm μ (ψs.eval s)) s):=by
  let f : ℝ → EuclideanSpace ℝ (Fin m):=fun s => lam • ψs.eval s+forceTerm μ (ψs.eval s)
  have hf_cont : ∀ c d, a < c → d < b → ContinuousOn f (Icc c d):=fun c d hca hdb s hs =>
    (((ψs.eval_continuous.continuousAt (x:=s)).const_smul lam).add
      (continuousAt_forceTerm ψs.eval_continuous.continuousAt (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩))).continuousWithinAt
  have hloc : ∀ c d, a < c → c < d → d < b →
      ∃ avg : EuclideanSpace ℝ (Fin m),
        (∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u)) ∧
        (∀ s ∈ Ioo c d, HasDerivAt ψs.eval (avg - ∫ u in c..s, f u) s) ∧
        (∀ s ∈ Ioo c d, HasDerivAt (fun t => avg - ∫ u in c..t, f u) (-f s) s):=by
    intro c d hca hcd hdb
    have hg_cd : MemLp ψs.g 2 (volume.restrict (Ioc c d)) :=
      ψs.hg_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc (ha0.trans hca.le) (hdb.le.trans hb2)) le_rfl)
    obtain ⟨avg, havg_ae⟩:=du_bois_reymond_Icc hcd hg_cd (hf_cont c d hca hdb) (fun h hh h0 => by
      let h0_ext : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo c d then h s else 0
      let h_per : ℝ → EuclideanSpace ℝ (Fin m):=perWrap h0_ext
      have hh0_mem : MemLp h0_ext 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
        have hsub : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩
        have heq : h0_ext=Set.indicator (Ioo c d) h:=by ext s; simp [h0_ext, Set.indicator]
        rw [heq]
        exact (memLp_indicator_iff_restrict isOpen_Ioo.measurableSet).mpr
          (by rw [Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub]
              exact hh.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
      have hh_per_mem : MemLp h_per 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
        hh0_mem.ae_eq (perWrap_ae_eq h0_ext).symm
      have hv_prim : ∀ s ∈ Icc (0 : ℝ) (2*π),
          ∫ t in (0 : ℝ)..s, h_per t=if s ∈ Ioo c d then ∫ t in c..s, h t else 0:=by
        intro s hs
        rw [integral_of_le hs.1,
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq h0_ext)),
          ← integral_of_le hs.1]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable h0_ext volume u v:=fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hh0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        by_cases h1 : s ≤ c
        · have hnot : s ∉ Ioo c d:=fun hn => not_lt_of_ge h1 hn.1
          simp only [hnot, ↓reduceIte]
          rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 s, h0_ext t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1, h1])]
          rw [this, MeasureTheory.integral_zero]
        · push_neg at h1
          by_cases h2 : s < d
          · have hin : s ∈ Ioo c d:=⟨h1, h2⟩
            simp only [hin, ↓reduceIte]
            rw [← integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
              (hi c s (ha0.trans hca.le) h1.le hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t=0:=by
              rw [integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hR : ∫ t in c..s, h0_ext t = ∫ t in c..s, h t:=by
              rw [integral_of_le h1.le, integral_of_le h1.le,
                Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                dsimp only [h0_ext]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
            rw [hL, zero_add, hR]
          · push_neg at h2
            have hnot : s ∉ Ioo c d:=fun hn => not_lt_of_ge h2 hn.2
            simp only [hnot, ↓reduceIte]
            rw [← integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
                  (hi c s (ha0.trans hca.le) (hcd.le.trans h2) hs.2),
                ← integral_add_adjacent_intervals (hi c d (ha0.trans hca.le) hcd.le (hdb.le.trans hb2))
                  (hi d s ((ha0.trans hca.le).trans hcd.le) h2 hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t=0:=by
              rw [integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hM : ∫ t in c..d, h0_ext t=0:=by
              rw [integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo c d, h0_ext t = ∫ t in Ioo c d, h t :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [h0_ext]; rw [if_pos ht]
              rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le, h0]
            have hR : ∫ t in d..s, h0_ext t=0:=by
              rw [integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo d s, h0_ext t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.1, hn.2])]
              rw [this, MeasureTheory.integral_zero]
            rw [hL, hM, hR, add_zero, add_zero]
      let v : H1Per m :=
        { ψ₀:=0
          g:=h_per
          hg_per:=perWrap_periodic h0_ext
          hg_mem:=hh_per_mem
          hmean:=by
            have h:=hv_prim (2*π) ⟨Real.two_pi_pos.le, le_rfl⟩
            rwa [if_neg (fun hn => by linarith [hn.2, hdb, hb2])] at h }
      have hv_eval : ∀ s ∈ Icc (0 : ℝ) (2*π), v.eval s=if s ∈ Ioo c d then ∫ t in c..s, h t else 0 :=
        fun s hs => by change 0 + ∫ t in (0 : ℝ)..s, h_per t=_; rw [zero_add, hv_prim s hs]
      have hvar:=hvar_supp c d v hca hcd hdb (fun s hs hnot => by rw [hv_eval s hs, if_neg hnot])
      have hg_eq : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s) = ∫ s in c..d, inner ℝ (ψs.g s) (h s):=by
        rw [integral_of_le Real.two_pi_pos.le, integral_of_le hcd.le]
        have heq_ae : (fun s => inner ℝ (ψs.g s) (h_per s)) =ᵐ[volume.restrict (Ioc 0 (2*π))]
            Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.g s) (h s)):=by
          filter_upwards [perWrap_ae_eq h0_ext] with s hs
          change inner ℝ (ψs.g s) (perWrap h0_ext s)=_; rw [hs]
          by_cases hin : s ∈ Ioo c d
          · dsimp only [h0_ext]; rw [if_pos hin, Set.indicator_of_mem hin]
          · dsimp only [h0_ext]; rw [if_neg hin, Set.indicator_of_notMem hin, inner_zero_right]
        rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hrhs_eq : lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)) +
          inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
          ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t):=by
        have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s) =
            ∫ s in c..d, inner ℝ (ψs.eval s) (∫ t in c..s, h t):=by
          rw [integral_of_le Real.two_pi_pos.le, integral_of_le hcd.le]
          conv_rhs => rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have heq : ∫ s in Ioc 0 (2*π), inner ℝ (ψs.eval s) (v.eval s) =
              ∫ s in Ioo c d, inner ℝ (ψs.eval s) (∫ t in c..s, h t):=by
            have heq_f : ∀ s ∈ Ioc 0 (2*π), inner ℝ (ψs.eval s) (v.eval s) =
                Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.eval s) (∫ t in c..s, h t)) s:=fun s hs => by
              rw [hv_eval s (Ioc_subset_Icc_self hs)]
              by_cases hin : s ∈ Ioo c d <;> simp [hin, Set.indicator]
            rw [setIntegral_congr_fun measurableSet_Ioc heq_f,
              MeasureTheory.integral_indicator isOpen_Ioo.measurableSet, Measure.restrict_restrict isOpen_Ioo.measurableSet,
              inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩)]
          exact heq
        have h2 : inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t):=by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (v.eval s)) (Icc c d) :=
            fun s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          have hclm:=(innerSL ℝ μ).intervalIntegral_comp_comm (hds_c.intervalIntegrable_of_Icc (μ:=volume) hcd.le)
          rw [show inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ μ (dSign (ψs.eval s) (v.eval s)) by simpa [innerSL_apply_apply] using hclm.symm]
          rw [integral_of_le hcd.le, integral_of_le hcd.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
            rw [dSign_self_adjoint, hv_eval s ⟨(ha0.trans hca.le).trans hs.1.le, (hs.2.le.trans hdb.le).trans hb2⟩, if_pos hs]
        rw [h1, h2, ← intervalIntegral.integral_const_mul]
        have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t) (Icc c d):=by
          have hh_int : IntegrableOn h (uIcc c d) volume:=by
            rw [uIcc_of_le hcd.le, IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
            exact hh.integrable one_le_two
          have:=continuousOn_primitive_interval (μ:=volume) hh_int
          rwa [uIcc_of_le hcd.le] at this
        have hi1 : IntervalIntegrable (fun s => lam*inner ℝ (ψs.eval s) (∫ t in c..s, h t)) volume c d :=
          (continuousOn_const.mul (ψs.eval_continuous.continuousOn.inner hprim_c)).intervalIntegrable_of_Icc hcd.le
        have hi2 : IntervalIntegrable (fun s => inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t)) volume c d:=by
          have hft_c : ContinuousOn (fun s => forceTerm μ (ψs.eval s)) (Icc c d):=fun s hs =>
            (continuousAt_forceTerm ψs.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          exact (hft_c.inner hprim_c).intervalIntegrable_of_Icc hcd.le
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine integral_congr fun s _ => ?_
        dsimp only [f]; rw [inner_add_left, real_inner_smul_left]
      linarith [hvar, hg_eq, hrhs_eq])
    have hF_d : ∀ s ∈ Ioo c d, HasDerivAt (fun t => ∫ u in c..t, f u) (f s) s:=fun s hs => by
      have hf_c : ContinuousOn f (Icc c d):=hf_cont c d hca hdb
      have hsm : StronglyMeasurableAtFilter f (𝓝 s) volume:=by
        have:=hf_c.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Icc s
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)] at this
      exact integral_hasDerivAt_right
        ((hf_c.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        hsm (hf_c.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hψ_eq : ∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u):=fun s hs => by
      have:=ψs.eval_sub c s
      have heq_int : ∫ t in c..s, ψs.g t = ∫ t in c..s, (avg - ∫ u in c..t, f u):=by
        rw [integral_of_le hs.1, integral_of_le hs.1]
        exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) havg_ae)
      rw [heq_int] at this; exact eq_add_of_sub_eq' this
    have hψ'_cont : ContinuousOn (fun t => avg - ∫ u in c..t, f u) (Icc c d):=by
      have hprim:=continuousOn_primitive_interval (μ:=volume)
        (by rw [uIcc_of_le hcd.le]; exact (hf_cont c d hca hdb).integrableOn_Icc)
      rw [uIcc_of_le hcd.le] at hprim
      exact continuousOn_const.sub hprim
    refine ⟨avg, hψ_eq, fun s hs => ?_, fun s hs => ?_⟩
    · have hd:=integral_hasDerivAt_right
        ((hψ'_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        (hψ'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s |>.filter_mono
          (by rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]))
        (hψ'_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have hev : ψs.eval =ᶠ[𝓝 s] fun x => ψs.eval c + ∫ t in c..x, (avg - ∫ u in c..t, f u) :=
        eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hψ_eq
      exact (hd.const_add (ψs.eval c)).congr_of_eventuallyEq hev
    · exact ((hF_d s hs).const_sub avg).congr_deriv (by simp)
  refine ⟨deriv ψs.eval, fun s hs => ?_, fun s hs => ?_⟩
  · let c:=(a+s)/2
    let d:=(s+b)/2
    have hca : a < c:=by dsimp only [c]; linarith [hs.1]
    have hcd : c < d:=by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b:=by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, _⟩:=hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d:=⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have h:=hd1 s hs_cd
    rw [h.deriv]; exact h
  · let c:=(a+s)/2
    let d:=(s+b)/2
    have hca : a < c:=by dsimp only [c]; linarith [hs.1]
    have hcd : c < d:=by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b:=by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, hd2⟩:=hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d:=⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have hev : deriv ψs.eval =ᶠ[𝓝 s] fun t => avg - ∫ u in c..t, f u :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs_cd) fun t ht => (hd1 t ht).deriv
    exact ((hd2 s hs_cd).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [f]; abel)
end ELComplete
private def H1Per.add {m : ℕ} (u v : H1Per m) : H1Per m :=
  { ψ₀:=u.ψ₀+v.ψ₀
    g:=fun s => u.g s+v.g s
    hg_per:=fun s => by dsimp only; rw [u.hg_per s, v.hg_per s]
    hg_mem:=u.hg_mem.add v.hg_mem
    hmean:=by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr u.hg_int_Ioc)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr v.hg_int_Ioc),
        u.hmean, v.hmean, add_zero] }
private lemma H1Per.add_eval {m : ℕ} (u v : H1Per m) (s : ℝ) :
    (H1Per.add u v).eval s=u.eval s+v.eval s:=by
  change (u.ψ₀+v.ψ₀) + ∫ x in (0 : ℝ)..s, (u.g x+v.g x)=_
  rw [intervalIntegral.integral_add (u.hg_int_any 0 s) (v.hg_int_any 0 s)]
  simp only [H1Per.eval]; abel
section ELTheorems
set_option maxHeartbeats 800000 in
lemma el_caseB_interval {m : ℕ} (hm : 1 ≤ m) {ℓ : ℝ} (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s ∈ Ioo 0 ℓ, ψs.eval s ≠ 0)
    (hzero : ∀ s ∈ Icc ℓ (2*π), ψs.eval s=0)
    (hψ0 : ψs.eval 0=0) :
    ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
      μ ≠ 0 ∧
      (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
      (∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s) = -(2*π - ℓ) • H1Per.signVec μ) ∧
      (∀ s ∈ Ioo 0 ℓ, (1/2)*‖ψ' s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
        inner ℝ μ (H1Per.signVec (ψs.eval s))=E):=by
  have h2pi:=Real.two_pi_pos
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  set w₀ : EuclideanSpace ℝ (Fin m):=∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s)
  have hw₀_bd : ‖w₀‖ ≤ 2*π - ℓ:=by
    obtain ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
    have hu_int : IntervalIntegrable u volume 0 (2*π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
        ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
    have hsplit : (∫ s in (0 : ℝ)..ℓ, u s) + ∫ s in ℓ..2*π, u s=0:=by
      rw [integral_add_adjacent_intervals
        (hu_int.mono_set (by rw [uIcc_of_le hℓ_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hℓ_le))
        (hu_int.mono_set (by rw [uIcc_of_le hℓ_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hℓ_pos.le)),
        huint]
    have h1 : ∫ s in (0 : ℝ)..ℓ, u s=w₀:=by
      dsimp only [w₀]
      rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩) le_rfl) husgn] with s hsm hs
      exact hs (hnz s hsm)
    have hbd : ‖∫ s in ℓ..2*π, u s‖ ≤ 2*π - ℓ:=by
      rw [integral_of_le hℓ_le]
      calc ‖∫ s in Ioc ℓ (2*π), u s‖ ≤ ∫ s in Ioc ℓ (2*π), ‖u s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc ℓ (2*π), (1 : ℝ) :=
            MeasureTheory.integral_mono_ae
              (IntegrableOn.mono_set ((MemLp.of_bound hum 1 hubd).integrable one_le_two).norm (Ioc_subset_Ioc_left hℓ_pos.le))
              (integrableOn_const (hs:=measure_Ioc_lt_top.ne))
              (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hℓ_pos.le) le_rfl) hubd)
        _=2*π - ℓ:=by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hℓ_le, smul_eq_mul, mul_one]
    have heq : w₀ = -(∫ s in ℓ..2*π, u s):=eq_neg_of_add_eq_zero_left (by rwa [← h1])
    rw [heq, norm_neg]; exact hbd
  let L2 : H1Per m → ℝ:=fun v =>
    (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
    ψs.energy*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))
  have hvar_pos_dir : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s))‖ ≤ 2*π - ℓ) →
      0 ≤ L2 v:=by
    intro c d v hc hcd hd hv_supp hball_ev
    obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
    set r : ℝ:=‖ψs.eval tm‖
    have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
    obtain ⟨Mv, hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn v.eval_continuous.continuousOn
    set M:=max Mv 0+1
    have hM_pos : 0 < M:=by dsimp only [M]; linarith [le_max_right Mv 0]
    have hge_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ 2*L2 v+t*(v.energy - ψs.energy*v.mass):=by
      filter_upwards [hball_ev, self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos hr_pos (by linarith : (0 : ℝ) < 2*M))] with t hbt ht_pos ht_sm
      have ht_small : t < r/(2*M):=ht_sm.2
      let ψn : H1Per m :=
        { ψ₀:=ψs.ψ₀+t • v.ψ₀
          g:=fun s => ψs.g s+t • v.g s
          hg_per:=fun s => by simp [ψs.hg_per s, v.hg_per s]
          hg_mem:=ψs.hg_mem.add (v.hg_mem.const_smul t)
          hmean:=by
            have hi1 : IntervalIntegrable ψs.g volume 0 (2*π) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ψs.hg_int_Ioc
            have hi2 : IntervalIntegrable (fun x => t • v.g x) volume 0 (2*π) :=
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr v.hg_int_Ioc).smul t
            rw [intervalIntegral.integral_add hi1 hi2, ψs.hmean, intervalIntegral.integral_smul, v.hmean, smul_zero, add_zero] }
      have hψn_eval : ∀ s, ψn.eval s = ψs.eval s+t • v.eval s:=fun s => by
        change (ψs.ψ₀+t • v.ψ₀) + ∫ x in (0 : ℝ)..s, (ψs.g x+t • v.g x)=_
        have hi2 : IntervalIntegrable (fun x => t • v.g x) volume 0 s:=(v.hg_int_any 0 s).smul t
        rw [intervalIntegral.integral_add (ψs.hg_int_any 0 s) hi2,
          intervalIntegral.integral_smul]; simp [H1Per.eval, smul_add]; abel
      have hψn_out : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → ψn.eval s = ψs.eval s:=fun s hs hnot => by
        rw [hψn_eval, hv_supp s hs hnot, smul_zero, add_zero]
      have hψn_lb : ∀ s ∈ Icc c d, r/2 ≤ ‖ψn.eval s‖:=fun s hs => by
        rw [hψn_eval]
        have h1 : ‖t • v.eval s‖ ≤ r/2:=by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hM1 : ‖v.eval s‖ ≤ M:=((hMv s hs).trans (le_max_left Mv 0)).trans (by linarith)
          calc t*‖v.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_small.le hM1 (norm_nonneg _) (by positivity)
            _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
        have htri:=norm_sub_norm_le (ψs.eval s) (-(t • v.eval s))
        rw [sub_neg_eq_add, norm_neg] at htri
        have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hs
        linarith only [htri, hmin_s, h1]
      have hψn_nz : ∀ s ∈ Ioo 0 ℓ, ψn.eval s ≠ 0:=fun s hs => by
        by_cases hin : s ∈ Ioo c d
        · exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hψn_lb s ⟨hin.1.le, hin.2.le⟩))
        · rw [hψn_out s ⟨hs.1.le, hs.2.le.trans hℓ_le⟩ hin]; exact hnz s hs
      have hmass_pos : 0 < ψn.mass:=by
        have h1 : ∫ s in c..d, (r/2) ^ 2 ≤ ∫ s in c..d, ‖ψn.eval s‖ ^ 2 :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((ψn.eval_continuous.norm.pow 2).intervalIntegrable c d) fun s hs => pow_le_pow_left₀ (by linarith) (hψn_lb s hs) 2
        have h2 : ∫ s in c..d, ‖ψn.eval s‖ ^ 2 ≤ ψn.mass:=by
          dsimp only [H1Per.mass]; rw [integral_of_le hcd.le, integral_of_le h2pi.le]
          exact setIntegral_mono_set ((ψn.eval_continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc hc.le (hd.le.trans hℓ_le)).eventuallyLE
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hcd) (by positivity)) (h1.trans h2)
      set wn : EuclideanSpace ℝ (Fin m):=∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψn.eval s)
      have hwn_eq : wn=w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s)):=by
        have hds_c : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs => by
          have hne:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hψn_lb s hs))
          have hn:=ψn.eval_continuous.norm.continuousAt (x:=s)
          exact (((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψn.eval_continuous.continuousAt).congr
            ((ψn.eval_continuous.continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)).continuousWithinAt
        have hsc : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
          have hne:=hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩
          have hn:=ψs.eval_continuous.norm.continuousAt (x:=s)
          exact (((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψs.eval_continuous.continuousAt).congr
            ((ψs.eval_continuous.continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)).continuousWithinAt
        have hdiff_eq : wn-w₀ = ∫ s in (0 : ℝ)..ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
          have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have hcont_s : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs)).continuousWithinAt
          have hi_n : IntervalIntegrable (fun s => H1Per.signVec (ψn.eval s)) volume 0 ℓ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
              ((MemLp.of_bound (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet) 1
                (Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _)).integrable one_le_two)
          have hi_s : IntervalIntegrable (fun s => H1Per.signVec (ψs.eval s)) volume 0 ℓ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
              ((MemLp.of_bound (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hcont_s.aestronglyMeasurable isOpen_Ioo.measurableSet) 1
                (Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _)).integrable one_le_two)
          exact (intervalIntegral.integral_sub hi_n hi_s).symm
        have hsupp_eq : ∫ s in (0 : ℝ)..ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) =
            ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s)):=by
          rw [integral_of_le hℓ_pos.le, integral_of_le hcd.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have hsub : Ioo c d ⊆ Ioo 0 ℓ:=fun s hs => ⟨lt_trans hc hs.1, lt_trans hs.2 hd⟩
          have : ∫ s in Ioo 0 ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) =
              ∫ s in Ioo 0 ℓ, Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) s :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              by_cases hin : s ∈ Ioo c d
              · simp [hin, Set.indicator]
              · simp [hin, Set.indicator, hψn_out s ⟨hs.1.le, hs.2.le.trans hℓ_le⟩ hin]
          rw [this, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
            Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s _ => by rw [hψn_eval]
        rw [hsupp_eq] at hdiff_eq; exact eq_add_of_sub_eq' hdiff_eq
      have hwn_bd : ‖wn‖ ≤ 2*π - ℓ:=by rwa [hwn_eq]
      let tail : EuclideanSpace ℝ (Fin m):=if 2*π - ℓ = 0 then 0 else (-(2*π - ℓ)⁻¹) • wn
      let un : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo 0 ℓ then H1Per.signVec (ψn.eval s) else tail
      have hψn_adm : (ψn.smul (√ ψn.mass)⁻¹).Admissible:=by
        refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmass_pos)) ?_ ⟨un, ?_, ?_, ?_, ?_⟩
        · rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmass_pos.le, inv_mul_cancel₀ hmass_pos.ne']
        · have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have heq : un=Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo 0 ℓ)ᶜ (fun _ => tail):=by
            ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo 0 ℓ
            · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
            · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
          rw [heq]
          have h1' : AEStronglyMeasurable (Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s)))
              (volume.restrict (Ioc 0 (2*π))):=by
            rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
              Measure.restrict_restrict isOpen_Ioo.measurableSet,
              inter_eq_self_of_subset_left (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩)]
            exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet
          exact h1'.add (aestronglyMeasurable_const.indicator isOpen_Ioo.measurableSet.compl)
        · refine Eventually.of_forall fun s => ?_
          dsimp only [un]; split_ifs
          · exact H1Per.signVec_norm_le_one _
          · dsimp only [tail]; split_ifs with h0
            · simp
            · have hp : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm h0)
              rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
              exact (inv_mul_le_iff₀ hp).mpr (by linarith)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsm hne
          have hin : s ∈ Ioo 0 ℓ:=by
            by_contra hnot
            have : ℓ ≤ s:=by
              by_contra hlt'; exact hnot ⟨hsm.1, lt_of_not_ge hlt'⟩
            have h0:=hzero s ⟨this, hsm.2⟩
            have : s ∉ Ioo c d:=fun hn => by linarith [hn.2, hd, this]
            rw [hψn_out s (Ioc_subset_Icc_self hsm) this, h0] at hne; exact hne rfl
          dsimp only [un]; rw [if_pos hin]
        · have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have hui : IntervalIntegrable un volume 0 (2*π):=by
            have hum' : AEStronglyMeasurable un (volume.restrict (Ioc 0 (2*π))):=by
              have heq : un=Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo 0 ℓ)ᶜ (fun _ => tail):=by
                ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo 0 ℓ
                · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
                · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
              rw [heq]
              have h1' : AEStronglyMeasurable (Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s)))
                  (volume.restrict (Ioc 0 (2*π))):=by
                rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
                  Measure.restrict_restrict isOpen_Ioo.measurableSet,
                  inter_eq_self_of_subset_left (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩)]
                exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet
              exact h1'.add (aestronglyMeasurable_const.indicator isOpen_Ioo.measurableSet.compl)
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((MemLp.of_bound hum' 1 (Eventually.of_forall fun s => by
                dsimp only [un]; split_ifs
                · exact H1Per.signVec_norm_le_one _
                · dsimp only [tail]; split_ifs with h0
                  · simp
                  · have hp : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm h0)
                    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
                    exact (inv_mul_le_iff₀ hp).mpr (by linarith))).integrable one_le_two)
          rw [← integral_add_adjacent_intervals
            (hui.mono_set (by rw [uIcc_of_le hℓ_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hℓ_le))
            (hui.mono_set (by rw [uIcc_of_le hℓ_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hℓ_pos.le))]
          have hL : ∫ s in (0 : ℝ)..ℓ, un s=wn:=by
            dsimp only [wn]
            rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by dsimp only [un]; rw [if_pos hs]
          have hR : ∫ s in ℓ..2*π, un s=(2*π - ℓ) • tail:=by
            rw [integral_of_le hℓ_le]
            have : ∫ s in Ioc ℓ (2*π), un s = ∫ _ in Ioc ℓ (2*π), tail :=
              setIntegral_congr_fun measurableSet_Ioc fun s hs => by
                dsimp only [un]; rw [if_neg (fun h => not_lt_of_ge hs.1.le h.2)]
            rw [this, setIntegral_const, Real.volume_real_Ioc_of_le hℓ_le]
          rw [hL, hR]; dsimp only [tail]; split_ifs with h0
          · rw [h0, zero_smul, add_zero]; exact norm_eq_zero.mp (le_antisymm (h0 ▸ hwn_bd) (norm_nonneg _))
          · rw [smul_smul, mul_neg, mul_inv_cancel₀ h0, neg_one_smul, add_neg_cancel]
      have hmin_n:=hmin _ hψn_adm
      rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmass_pos.le] at hmin_n
      have hge:=(le_inv_mul_iff₀ hmass_pos).mp hmin_n
      have hE_exp : ψn.energy = ψs.energy+2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s))+t ^ 2*v.energy:=by
        have hi1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (ψs.hg_mem.integrable_norm_pow two_ne_zero)
        have hi2:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem v.hg_mem).const_mul (2*t))
        have hi3:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((v.hg_mem.integrable_norm_pow two_ne_zero).const_mul (t ^ 2))
        change ∫ s in (0 : ℝ)..2*π, ‖ψs.g s+t • v.g s‖ ^ 2=_
        have hstep_g : ∀ s, ‖ψs.g s+t • v.g s‖ ^ 2=(‖ψs.g s‖ ^ 2+2*t*inner ℝ (ψs.g s) (v.g s))+t ^ 2*‖v.g s‖ ^ 2:=fun s => by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖ψs.g s‖ ^ 2+2*t*inner ℝ (ψs.g s) (v.g s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_g s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
      have hM_exp : ψn.mass = ψs.mass+2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))+t ^ 2*v.mass:=by
        have hi1 : IntervalIntegrable (fun s => ‖ψs.eval s‖ ^ 2) volume 0 (2*π) :=
          (ψs.eval_continuous.norm.pow 2).intervalIntegrable (μ:=volume) 0 (2*π)
        have hi2 : IntervalIntegrable (fun s => 2*t*inner ℝ (ψs.eval s) (v.eval s)) volume 0 (2*π) :=
          (Continuous.mul continuous_const (ψs.eval_continuous.inner v.eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
        have hi3 : IntervalIntegrable (fun s => t ^ 2*‖v.eval s‖ ^ 2) volume 0 (2*π) :=
          (Continuous.mul continuous_const (v.eval_continuous.norm.pow 2)).intervalIntegrable (μ:=volume) 0 (2*π)
        change ∫ s in (0 : ℝ)..2*π, ‖ψn.eval s‖ ^ 2=_
        have hstep_v : ∀ s, ‖ψn.eval s‖ ^ 2=(‖ψs.eval s‖ ^ 2+2*t*inner ℝ (ψs.eval s) (v.eval s))+t ^ 2*‖v.eval s‖ ^ 2:=fun s => by
          rw [hψn_eval, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖ψs.eval s‖ ^ 2+2*t*inner ℝ (ψs.eval s) (v.eval s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_v s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
      rw [hE_exp, hM_exp, hadm.1] at hge
      have : 0 ≤ t*(2*L2 v+t*(v.energy - ψs.energy*v.mass)):=by dsimp only [L2]; linarith
      exact nonneg_of_mul_nonneg_right this ht_pos
    have hlim : Tendsto (fun t : ℝ => 2*L2 v+t*(v.energy - ψs.energy*v.mass)) (𝓝[>] 0) (𝓝 (2*L2 v)):=by
      have : Tendsto (fun t : ℝ => 2*L2 v+t*(v.energy - ψs.energy*v.mass)) (𝓝 0) (𝓝 (2*L2 v+0*(v.energy - ψs.energy*v.mass))) :=
        tendsto_const_nhds.add (tendsto_id.mul_const _)
      simpa using this.mono_left nhdsWithin_le_nhds
    linarith [ge_of_tendsto hlim hge_ev]
  have hfinish : ∀ (μ : EuclideanSpace ℝ (Fin m)),
      (∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
        L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s))) →
      w₀ = -(2*π - ℓ) • H1Per.signVec μ →
      ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
        μ ≠ 0 ∧
        (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψs.eval (ψ' s) s) ∧
        (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
        (∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s) = -(2*π - ℓ) • H1Per.signVec μ) ∧
        (∀ s ∈ Ioo 0 ℓ, (1/2)*‖ψ' s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
          inner ℝ μ (H1Per.signVec (ψs.eval s))=E):=by
    intro μ hvar hwμ
    obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar
    have hμ_ne : μ ≠ 0:=by
      intro h0
      exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
        hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [h0, forceTerm] using hd2 s hs) hnz hw₀_bd
    obtain ⟨E, hE⟩:=el_energy_const hd1 hd2 hnz
    exact ⟨μ, ψ', E, hμ_ne, hd1, hd2, hwμ, hE⟩
  rcases hw₀_bd.lt_or_eq with hstrict | hbd_eq
  · exfalso
    have hvar0 : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
        L2 v=inner ℝ (0 : EuclideanSpace ℝ (Fin m)) (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
      intro c d v hc hcd hd hv_supp
      rw [inner_zero_left]
      have hside : ∀ (sgn : ℝ), sgn=1 ∨ sgn = -1 → 0 ≤ sgn*L2 v:=by
        intro sgn hsgn
        let vs : H1Per m:=v.smul sgn
        have hvs_supp : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → vs.eval s=0:=fun s hs hnot => by
          rw [H1Per.smul_eval, hv_supp s hs hnot, smul_zero]
        have hge:=hvar_pos_dir c d vs hc hcd hd hvs_supp (by
          obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
          set r:=‖ψs.eval tm‖
          have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
          obtain ⟨Mv, hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn vs.eval_continuous.continuousOn
          set M:=max Mv 0+1
          set gap:=(2*π - ℓ)-‖w₀‖
          have hgap : 0 < gap:=sub_pos.mpr hstrict
          set η:=min (r/(2*M)) (gap/((d-c)*(2/(r/2)*M)+1))
          have hη : 0 < η:=lt_min (by positivity) (by positivity)
          filter_upwards [Ioo_mem_nhdsGT hη] with t ⟨ht_pos, ht_lt⟩
          have ht_r : t < r/(2*M):=lt_of_lt_of_le ht_lt (min_le_left _ _)
          have hbd_int:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
            (C:=2/(r/2)*M*t) (fun s hs => by
              rw [uIoc_of_le hcd.le] at hs
              have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
              have hM1 : ‖vs.eval s‖ ≤ M:=((hMv s hsI).trans (le_max_left Mv 0)).trans (by linarith)
              have hpert : ‖t • vs.eval s‖ ≤ r/2:=by
                rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
                calc t*‖vs.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                  _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
              have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hsI
              have hlb : r/2 ≤ ‖ψs.eval s+t • vs.eval s‖:=by
                have:=norm_sub_norm_le (ψs.eval s) (-(t • vs.eval s)); rw [sub_neg_eq_add, norm_neg] at this
                linarith only [this, hmin_s, hpert]
              have hstep:=norm_signVec_sub_le (r:=r/2) (v:=ψs.eval s) (by linarith only [hr_pos]) hlb (by linarith only [hmin_s, hr_pos])
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hstep
              exact hstep.trans (by
                calc 2/(r/2)*(t*‖vs.eval s‖) ≤ 2/(r/2)*(t*M) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1 ht_pos.le) (by positivity)
                  _=2/(r/2)*M*t:=by ring))
          rw [abs_of_pos (sub_pos.mpr hcd)] at hbd_int
          have hsmall : 2/(r/2)*M*t*(d-c) ≤ gap:=by
            have ht_g : t ≤ gap/((d-c)*(2/(r/2)*M)+1):=(lt_of_lt_of_le ht_lt (min_le_right _ _)).le
            calc 2/(r/2)*M*t*(d-c)
                = ((d-c)*(2/(r/2)*M))*t:=by ring
              _ ≤ ((d-c)*(2/(r/2)*M)+1)*(gap/((d-c)*(2/(r/2)*M)+1)) :=
                  mul_le_mul (by linarith) ht_g ht_pos.le (by positivity)
              _=gap:=mul_div_cancel₀ gap (by positivity)
          exact (norm_add_le _ _).trans (by linarith [hbd_int, hsmall]))
        have hL2_s : L2 vs=sgn*L2 v:=by
          dsimp only [L2]
          have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (vs.g s) =
              sgn * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s):=by
            have heq : ∀ s, inner ℝ (ψs.g s) (vs.g s)=sgn*inner ℝ (ψs.g s) (v.g s) :=
              fun s => real_inner_smul_right _ _ _
            simp_rw [heq]; exact intervalIntegral.integral_const_mul _ _
          have h2 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (vs.eval s) =
              sgn * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s):=by
            have heq : ∀ s, inner ℝ (ψs.eval s) (vs.eval s)=sgn*inner ℝ (ψs.eval s) (v.eval s) :=
              fun s => by rw [show vs.eval s=sgn • v.eval s from H1Per.smul_eval sgn v s, real_inner_smul_right]
            simp_rw [heq]; exact intervalIntegral.integral_const_mul _ _
          rw [h1, h2]; ring
        linarith
      linarith [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)]
    obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar0
    exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
      hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [forceTerm] using hd2 s hs) hnz hw₀_bd
  · by_cases hgap0 : 2*π - ℓ = 0
    ·
      have hℓ_eq : ℓ = 2*π:=by linarith
      have hw0_eq : w₀=0:=norm_eq_zero.mp (by linarith)
      obtain ⟨w, c₀, d₀, hc₀, hc₀d₀, hd₀, hw_supp, hw_int⟩ :=
        dSign_integral_surj hm hℓ_pos hℓ_le ψs hnz (by simpa [w₀] using hw0_eq)
      let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
      have hvar : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
          L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
        intro c d v hc hcd hd hv_supp
        set C:=min c₀ c; set D:=max d₀ d
        have hC_pos : 0 < C:=lt_min hc₀ hc
        have hCD : C < D:=lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hc₀d₀ (le_max_left _ _))
        have hD_lt : D < ℓ:=max_lt hd₀ hd
        have hw_supp' : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo C D → (w i).eval s=0 :=
          fun i s hs hnot => hw_supp i s hs (fun hin => hnot ⟨lt_of_le_of_lt (min_le_left _ _) hin.1, lt_of_lt_of_le hin.2 (le_max_left _ _)⟩)
        have hv_supp' : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo C D → v.eval s=0 :=
          fun s hs hnot => hv_supp s hs (fun hin => hnot ⟨lt_of_le_of_lt (min_le_right _ _) hin.1, lt_of_lt_of_le hin.2 (le_max_right _ _)⟩)
        have htrim : ∀ (a b : ℝ) (u : H1Per m), C ≤ a → a < b → b ≤ D →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo a b → u.eval s=0) →
            ∫ s in C..D, dSign (ψs.eval s) (u.eval s) = ∫ s in a..b, dSign (ψs.eval s) (u.eval s):=by
          intro a b u hCa hab hbD hu_supp
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc C D):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hC_pos hs.1, lt_of_le_of_lt hs.2 hD_lt⟩)).continuousWithinAt
          have hi : ∀ x y, C ≤ x → x ≤ y → y ≤ D → IntervalIntegrable (fun s => dSign (ψs.eval s) (u.eval s)) volume x y :=
            fun x y hx hxy hy => (hds_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
          rw [← integral_add_adjacent_intervals (hi C a le_rfl hCa (hab.le.trans hbD)) (hi a D hCa (hab.le.trans hbD) le_rfl),
              ← integral_add_adjacent_intervals (hi a b hCa hab.le hbD) (hi b D (hCa.trans hab.le) hbD le_rfl)]
          have hL0 : ∫ s in C..a, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hCa] at hs
              rw [hu_supp s ⟨hC_pos.le.trans hs.1, (hs.2.trans (hab.le.trans (hbD.trans (hD_lt.le.trans hℓ_le))))⟩
                (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans intervalIntegral.integral_zero
          have hR0 : ∫ s in b..D, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hbD] at hs
              rw [hu_supp s ⟨(hC_pos.le.trans (hCa.trans hab.le)).trans hs.1, (hs.2.trans (hD_lt.le.trans hℓ_le))⟩
                (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero]
        have hstep:=banach_multiplier_step hC_pos.le hCD (hD_lt.le.trans hℓ_le) hadm hmin
          (fun s hs => hnz s ⟨lt_of_lt_of_le hC_pos hs.1, lt_of_le_of_lt hs.2 hD_lt⟩)
          w hw_supp' (fun i => by rw [htrim c₀ d₀ (w i) (min_le_left _ _) hc₀d₀ (le_max_left _ _) (hw_supp i), hw_int i])
          v (fun s hs hnot => hv_supp' s (Ioo_subset_Icc_self hs) hnot)
        simpa [htrim c d v (min_le_right _ _) hcd (le_max_right _ _) hv_supp] using hstep
      exact hfinish μ hvar (by simp [hw0_eq, hgap0])
    ·
      have hgap_pos : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm hgap0)
      have hw0_ne : w₀ ≠ 0:=norm_pos_iff.mp (by linarith)
      let e₀ : EuclideanSpace ℝ (Fin m):=H1Per.signVec w₀
      have he0_eq : w₀=(2*π - ℓ) • e₀:=by
        dsimp only [e₀]; rw [H1Per.signVec_of_ne_zero hw0_ne, smul_smul, ← hbd_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0_ne), one_smul]
      have hex_neg : ∃ (c_s d_s : ℝ) (vs : H1Per m), 0 < c_s ∧ c_s < d_s ∧ d_s < ℓ ∧
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c_s d_s → vs.eval s=0) ∧
          inner ℝ e₀ (∫ s in c_s..d_s, dSign (ψs.eval s) (vs.eval s)) = -1:=by
        by_contra hno
        push_neg at hno
        have hpar : ∀ s ∈ Ioo 0 ℓ, forceTerm e₀ (ψs.eval s)=0:=fun s hs => by
          by_contra hfnz
          have hpos_v : 0 < inner ℝ (forceTerm e₀ (ψs.eval s)) (forceTerm e₀ (ψs.eval s)):=by
            rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hfnz)
          have hcont_f : ContinuousAt (fun t => inner ℝ (forceTerm e₀ (ψs.eval t)) (forceTerm e₀ (ψs.eval s))) s :=
            (continuousAt_forceTerm ψs.eval_continuous.continuousAt (hnz s hs)).inner continuousAt_const
          obtain ⟨δ, hδ_pos, hδ⟩:=Metric.continuousAt_iff.mp hcont_f _ hpos_v
          set r:=min δ (min (s/2) ((ℓ - s)/2))
          have hr_pos : 0 < r:=lt_min hδ_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
          have hc_p : 0 < s-r:=by linarith [min_le_right δ (min (s/2) ((ℓ - s)/2)), min_le_left (s/2) ((ℓ - s)/2)]
          have hd_l : s+r < ℓ:=by linarith [min_le_right δ (min (s/2) ((ℓ - s)/2)), min_le_right (s/2) ((ℓ - s)/2)]
          obtain ⟨vb, hvb_supp, hvb_eq⟩:=exists_bump_H1Per hc_p.le (by linarith : s-r < s+r) (hd_l.le.trans hℓ_le) (forceTerm e₀ (ψs.eval s))
          have hds_c : ContinuousOn (fun t => dSign (ψs.eval t) (vb.eval t)) (Icc (s-r) (s+r)):=fun t ht =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt vb.eval_continuous.continuousAt
              (hnz t ⟨lt_of_lt_of_le hc_p ht.1, lt_of_le_of_lt ht.2 hd_l⟩)).continuousWithinAt
          have hint_pos : 0 < inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)):=by
            have hclm:=(innerSL ℝ e₀).intervalIntegral_comp_comm (hds_c.intervalIntegrable_of_Icc (μ:=volume) (by linarith))
            rw [show inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)) =
              ∫ t in (s-r)..(s+r), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) by simpa [innerSL_apply_apply] using hclm.symm]
            have hcont_in : ContinuousOn (fun t => inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t))) (Icc (s-r) (s+r)) :=
              continuousOn_const.inner hds_c
            have hnn : ∀ t ∈ Icc (s-r) (s+r), 0 ≤ inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)):=fun t ht => by
              rcases ht.1.eq_or_lt with hL | hL
              · rw [← hL, hvb_supp (s-r) ⟨hc_p.le, by linarith [hd_l, hℓ_le]⟩ (by simp)]; simp [dSign]
              rcases ht.2.eq_or_lt with hR | hR
              · rw [hR, hvb_supp (s+r) ⟨by linarith [hc_p], hd_l.le.trans hℓ_le⟩ (by simp)]; simp [dSign]
              · rw [dSign_self_adjoint, hvb_eq t ⟨hL, hR⟩, real_inner_smul_right]
                have hsn : 0 ≤ Real.sin (π*(t-(s-r))/(s+r-(s-r))) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi
                    (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith only [hL])) (by linarith only [hr_pos]))
                    (by rw [div_le_iff₀ (by linarith only [hr_pos])]; nlinarith only [hR, Real.pi_pos])
                have hdt : dist t s < δ:=by
                  rw [Real.dist_eq, abs_lt]
                  have hrδ : r ≤ δ:=min_le_left _ _
                  exact ⟨by linarith only [hL, hrδ], by linarith only [hR, hrδ]⟩
                exact mul_nonneg hsn (by linarith only [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hdt)).1])
            have hpos_s : 0 < inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s)):=by
              rw [dSign_self_adjoint, hvb_eq s ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩, real_inner_smul_right,
                show π*(s-(s-r))/(s+r-(s-r))=π/2 by field_simp [hr_pos.ne']; ring,
                Real.sin_pi_div_two, one_mul]; exact hpos_v
            have hca:=hcont_in.continuousAt (Icc_mem_nhds (sub_lt_self s hr_pos) (lt_add_of_pos_right s hr_pos))
            obtain ⟨ρ, hρ_pos, hρ⟩:=Metric.continuousAt_iff.mp hca (inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2) (by linarith only [hpos_s])
            set ρ':=min (ρ / 2) (r/2)
            have hρ'_pos : 0 < ρ':=lt_min (by linarith only [hρ_pos]) (by linarith only [hr_pos])
            have hρ'_le_ρ : ρ' ≤ ρ / 2:=min_le_left _ _
            have hρ'_le_r : ρ' ≤ r/2:=min_le_right _ _
            have hρ'_lt_r : ρ' < r:=by linarith only [hρ'_le_r, hr_pos]
            have hsub_i : Icc (s - ρ') (s + ρ') ⊆ Icc (s-r) (s+r) :=
              Icc_subset_Icc (by linarith only [hρ'_lt_r]) (by linarith only [hρ'_lt_r])
            have hmid_lb : ∀ t ∈ Icc (s - ρ') (s + ρ'),
                inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2 ≤ inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)):=fun t ht => by
              have hdist : dist t s ≤ ρ':=by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have hd:=hρ (lt_of_le_of_lt hdist (by linarith only [hρ'_le_ρ, hρ_pos]))
              rw [Real.dist_eq, abs_lt] at hd; linarith
            have hlo_int : ∫ _ in (s - ρ')..(s + ρ'), inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2 ≤
                ∫ t in (s - ρ')..(s + ρ'), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_mono_on (by linarith only [hρ'_pos]) intervalIntegrable_const
                ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos])) hmid_lb
            have hsplit1:=integral_add_adjacent_intervals (a:=s-r) (b:=s - ρ') (c:=s+r)
              ((hcont_in.mono (Icc_subset_Icc_right (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
              ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos, hr_pos]))
            have hsplit2:=integral_add_adjacent_intervals (a:=s - ρ') (b:=s + ρ') (c:=s+r)
              ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos]))
              ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
            have hnnL : 0 ≤ ∫ t in (s-r)..(s - ρ'), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
                hnn t ⟨ht.1, ht.2.trans (by linarith only [hρ'_pos, hr_pos])⟩
            have hnnR : 0 ≤ ∫ t in (s + ρ')..(s+r), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
                hnn t ⟨le_trans (by linarith only [hρ'_pos, hr_pos]) ht.1, ht.2⟩
            rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int
            linarith only [hlo_int, hsplit1, hsplit2, hnnL, hnnR,
              mul_pos (by linarith only [hρ'_pos] : (0 : ℝ) < (s + ρ')-(s - ρ'))
                (by linarith only [hpos_s] : 0 < inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2)]
          set α := -(inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)))⁻¹
          have hbad:=hno (s-r) (s+r) (vb.smul α) hc_p (by linarith) hd_l
            (fun t ht hnot => by rw [H1Per.smul_eval, hvb_supp t ht hnot, smul_zero])
          have hval : inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) ((vb.smul α).eval t)) = -1:=by
            have hlin : ∀ t, dSign (ψs.eval t) ((vb.smul α).eval t) = α • dSign (ψs.eval t) (vb.eval t):=fun t => by
              rw [H1Per.smul_eval]; ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
            simp_rw [hlin]; rw [intervalIntegral.integral_smul, real_inner_smul_right]
            dsimp only [α]; rw [neg_mul, inv_mul_cancel₀ hint_pos.ne']
          exact hbad hval
        have he0_n : ‖e₀‖=1:=by
          rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
        have he0_ne : e₀ ≠ 0:=norm_pos_iff.mp (by linarith)
        let sc : ℝ → ℝ:=fun s => inner ℝ e₀ (H1Per.signVec (ψs.eval s))
        have hcoeff : ∀ s ∈ Ioo 0 ℓ, H1Per.signVec (ψs.eval s)=sc s • e₀ ∧ |sc s| = 1:=fun s hs => by
          have hf0:=hpar s hs; dsimp only [forceTerm] at hf0
          have hsub0 : e₀-inner ℝ (H1Per.signVec (ψs.eval s)) e₀ • H1Per.signVec (ψs.eval s)=0 :=
            (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s hs)))
          have heq : e₀=sc s • H1Per.signVec (ψs.eval s):=by
            have:=sub_eq_zero.mp hsub0; rwa [real_inner_comm] at this
          have hsn : ‖H1Per.signVec (ψs.eval s)‖=1:=by
            rw [H1Per.signVec_of_ne_zero (hnz s hs), norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz s hs))]
          have habs : |sc s| = 1:=by
            have:=congrArg norm heq; rwa [he0_n, norm_smul, Real.norm_eq_abs, hsn, mul_one, eq_comm] at this
          refine ⟨?_, habs⟩
          have hsc2 : sc s*sc s=1:=by have:=congrArg (· ^ 2) habs; simpa [sq, sq_abs] using this
          rw [heq, smul_smul, hsc2, one_smul]
        have hsc_cont : ContinuousOn sc (Ioo 0 ℓ):=fun s hs =>
          (continuousAt_const.inner (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
        have hconst : ∀ s ∈ Ioo 0 ℓ, sc s=sc (ℓ / 2):=by
          have hmid : ℓ / 2 ∈ Ioo 0 ℓ:=⟨by linarith, by linarith⟩
          intro s hs; by_contra hne_sc
          have hpm : ∀ t ∈ Ioo 0 ℓ, sc t=1 ∨ sc t = -1:=fun t ht => (abs_eq one_pos.le).mp (hcoeff t ht).2
          have hsub : Icc (min s (ℓ / 2)) (max s (ℓ / 2)) ⊆ Ioo 0 ℓ :=
            fun x hx => ⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 hmid.2)⟩
          have hconn:=isPreconnected_Icc.image sc (hsc_cont.mono hsub)
          have h0_mem : (0 : ℝ) ∈ sc '' Icc (min s (ℓ / 2)) (max s (ℓ / 2)):=by
            rcases hpm s hs with h1 | h1 <;> rcases hpm (ℓ / 2) hmid with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_sc
            · exact hconn.Icc_subset ⟨ℓ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨by linarith, by linarith⟩
            · exact hconn.Icc_subset ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨ℓ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ ⟨by linarith, by linarith⟩
            · exact absurd (h1.trans h2.symm) hne_sc
          obtain ⟨t, ht, htz⟩:=h0_mem
          rcases hpm t (hsub ht) with h | h <;> linarith
        have hw_eq : w₀=(ℓ * sc (ℓ / 2)) • e₀:=by
          dsimp only [w₀]; rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo 0 ℓ, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 ℓ, sc (ℓ / 2) • e₀ :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by rw [(hcoeff s hs).1, hconst s hs]
          rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hℓ_pos.le, sub_zero, smul_smul]
        have hn:=congrArg norm hw_eq
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hℓ_pos,
          (hcoeff (ℓ / 2) ⟨by linarith, by linarith⟩).2, mul_one, he0_n, mul_one] at hn
        linarith
      obtain ⟨cs, ds, vs, hcs, hcsds, hds, hvs_supp, hvs_L1⟩:=hex_neg
      have hL1_imp : ∀ (c d : ℝ) (u : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → u.eval s=0) →
          inner ℝ e₀ (∫ s in c..d, dSign (ψs.eval s) (u.eval s)) < 0 → 0 ≤ L2 u:=by
        intro c d u hc hcd hd hu_supp hneg
        refine hvar_pos_dir c d u hc hcd hd hu_supp ?_
        obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
        set r:=‖ψs.eval tm‖
        have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
        obtain ⟨Mu, hMu⟩:=isCompact_Icc.exists_bound_of_continuousOn u.eval_continuous.continuousOn
        set M:=max Mu 0+1
        set L1u:=inner ℝ e₀ (∫ s in c..d, dSign (ψs.eval s) (u.eval s))
        set Du:=∫ s in c..d, dSign (ψs.eval s) (u.eval s)
        set Ct:=(d-c)*(12/r ^ 2)*M ^ 2
        set δ:=min 1 (min (r/(2*M)) ((-(2*(2*π - ℓ)*L1u))/(2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1)))
        have hδ_pos : 0 < δ:=lt_min zero_lt_one (lt_min (by positivity)
          (div_pos (by nlinarith only [hgap_pos, hneg]) (by positivity)))
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht_pos, ht_lt⟩
        have ht1 : t ≤ 1:=(lt_of_lt_of_le ht_lt (min_le_left _ _)).le
        have ht_r : t < r/(2*M):=lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_left _ _))
        have ht_sm2 : t ≤ (-(2*(2*π - ℓ)*L1u))/(2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1) :=
          (lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_right _ _))).le
        set rem:=(∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)))-t • Du
        have hrem_bd : ‖rem‖ ≤ Ct*t ^ 2:=by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c d):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩)).continuousWithinAt
          have hcs1 : ContinuousOn (fun s => H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
            have hM1 : ‖u.eval s‖ ≤ M:=((hMu s hs).trans (le_max_left Mu 0)).trans (by linarith)
            have hp : ‖t • u.eval s‖ ≤ r/2:=by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              calc t*‖u.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
            have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hs
            have hne1 : ψs.eval s+t • u.eval s ≠ 0:=by
              have:=norm_sub_norm_le (ψs.eval s) (-(t • u.eval s)); rw [sub_neg_eq_add, norm_neg] at this
              exact norm_pos_iff.mp (by linarith only [this, hmin_s, hp, hr_pos])
            have hc_sum : ContinuousAt (fun x => ψs.eval x+t • u.eval x) s :=
              ψs.eval_continuous.continuousAt.add (u.eval_continuous.continuousAt.const_smul t)
            exact ((continuousAt_signVec hc_sum hne1).sub
              (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩))).continuousWithinAt
          have heq : rem = ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)-dSign (ψs.eval s) (t • u.eval s)):=by
            dsimp only [rem, Du]
            have hsmul_d : t • Du = ∫ s in c..d, t • dSign (ψs.eval s) (u.eval s) :=
              (intervalIntegral.integral_smul t (fun s => dSign (ψs.eval s) (u.eval s))).symm
            have hsub_d : (∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s))) -
                (∫ s in c..d, t • dSign (ψs.eval s) (u.eval s)) =
                ∫ s in c..d, ((H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)) -
                  t • dSign (ψs.eval s) (u.eval s)) :=
              (intervalIntegral.integral_sub (hcs1.intervalIntegrable_of_Icc (μ:=volume) hcd.le)
                ((hds_c.const_smul t).intervalIntegrable_of_Icc (μ:=volume) hcd.le)).symm
            rw [hsmul_d, hsub_d]
            refine integral_congr fun s _ => ?_
            congr 1; ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
          rw [heq]
          have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d) (C:=12/r ^ 2*(M*t) ^ 2) fun s hs => by
            rw [uIoc_of_le hcd.le] at hs; have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
            have hM1 : ‖u.eval s‖ ≤ M:=((hMu s hsI).trans (le_max_left Mu 0)).trans (by linarith)
            have hp : ‖t • u.eval s‖ ≤ M*t:=by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_comm]; exact mul_le_mul_of_nonneg_right hM1 ht_pos.le
            have hph : ‖t • u.eval s‖ ≤ r/2:=by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              calc t*‖u.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
            exact (norm_signVec_taylor_le hr_pos (htm_min hsI) hph).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by positivity))
          rw [abs_of_pos (sub_pos.mpr hcd)] at hbd
          calc _ ≤ _:=hbd
            _=Ct*t ^ 2:=by dsimp only [Ct]; ring
        have hsq_le : ‖w₀+(t • Du+rem)‖ ^ 2 ≤ (2*π - ℓ) ^ 2:=by
          have h1 : ‖t • Du+rem‖ ≤ (‖Du‖+Ct)*t:=by
            calc ‖t • Du+rem‖ ≤ t*‖Du‖+Ct*t ^ 2:=(norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; linarith [hrem_bd])
              _ ≤ t*‖Du‖+Ct*t:=by
                  have hCt_nn : 0 ≤ Ct:=by positivity
                  have ht_sq : t ^ 2 ≤ t:=by nlinarith only [ht_pos, ht1]
                  linarith only [mul_le_mul_of_nonneg_left ht_sq hCt_nn]
              _=(‖Du‖+Ct)*t:=by ring
          have hin : inner ℝ w₀ (t • Du+rem) ≤ t*(2*π - ℓ)*L1u+(2*π - ℓ)*Ct*t ^ 2:=by
            rw [inner_add_right, real_inner_smul_right, he0_eq, real_inner_smul_left]
            have hrm : inner ℝ ((2*π - ℓ) • e₀) rem ≤ (2*π - ℓ)*Ct*t ^ 2:=by
              have hle:=real_inner_le_norm ((2*π - ℓ) • e₀) rem
              have he0_n : ‖e₀‖=1:=by
                rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
              rw [norm_smul, Real.norm_of_nonneg hgap_pos.le, he0_n, mul_one] at hle
              exact hle.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrem_bd hgap_pos.le)
            linarith [he0_eq]
          rw [norm_add_sq_real, hbd_eq]
          have hden_pos : 0 < 2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1:=by positivity
          have hmul_t : (2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2)*t ≤ -(2*(2*π - ℓ)*L1u):=by
            have hle_d:=(le_div_iff₀ hden_pos).mp ht_sm2
            linarith only [hle_d, ht_pos]
          have hquad : 2*(2*π - ℓ)*Ct*t ^ 2+((‖Du‖+Ct)*t) ^ 2 ≤ -(2*(2*π - ℓ)*L1u)*t:=by
            have:=mul_le_mul_of_nonneg_right hmul_t ht_pos.le
            linarith only [this]
          have h1_sq : ‖t • Du+rem‖ ^ 2 ≤ ((‖Du‖+Ct)*t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith only [hin, h1_sq, hquad]
        rw [show w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s))=w₀+(t • Du+rem) by dsimp only [rem]; abel]
        nlinarith only [hsq_le, norm_nonneg (w₀+(t • Du+rem)), hgap_pos]
      set cmul : ℝ:=L2 vs
      have hcmul_nn : 0 ≤ cmul:=hL1_imp cs ds vs hcs hcsds hds hvs_supp (by linarith [hvs_L1])
      let μ : EuclideanSpace ℝ (Fin m) := -(cmul • e₀)
      have hvar_b2 : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
          L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
        intro c d v hc hcd hd hv_supp
        set c':=min cs c; set d':=max ds d
        have hc'_pos : 0 < c':=lt_min hcs hc
        have hd'_lt : d' < ℓ:=max_lt hds hd
        have hc'_lt : c' < d':=lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hcsds (le_max_left _ _))
        have hlin_L2 : ∀ (a : ℝ) (u₁ u₂ : H1Per m), L2 (u₁.add (u₂.smul a))=L2 u₁+a*L2 u₂:=by
          intro a u₁ u₂; dsimp only [L2]
          have h1 : ∀ x, inner ℝ (ψs.g x) ((u₁.add (u₂.smul a)).g x)=inner ℝ (ψs.g x) (u₁.g x)+a*inner ℝ (ψs.g x) (u₂.g x) :=
            fun x => by
              change inner ℝ (ψs.g x) (u₁.g x+a • u₂.g x)=_
              rw [inner_add_right, real_inner_smul_right]
          have h2 : ∀ x, inner ℝ (ψs.eval x) ((u₁.add (u₂.smul a)).eval x)=inner ℝ (ψs.eval x) (u₁.eval x)+a*inner ℝ (ψs.eval x) (u₂.eval x) :=
            fun x => by rw [H1Per.add_eval, H1Per.smul_eval, inner_add_right, real_inner_smul_right]
          have hi1 : IntervalIntegrable (fun x => inner ℝ (ψs.g x) (u₁.g x)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (memLp_inner_int ψs.hg_mem u₁.hg_mem)
          have hi2 : IntervalIntegrable (fun x => inner ℝ (ψs.g x) (u₂.g x)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (memLp_inner_int ψs.hg_mem u₂.hg_mem)
          have hj1 : IntervalIntegrable (fun x => inner ℝ (ψs.eval x) (u₁.eval x)) volume 0 (2*π) :=
            (ψs.eval_continuous.inner u₁.eval_continuous).intervalIntegrable (μ:=volume) 0 (2*π)
          have hj2 : IntervalIntegrable (fun x => inner ℝ (ψs.eval x) (u₂.eval x)) volume 0 (2*π) :=
            (ψs.eval_continuous.inner u₂.eval_continuous).intervalIntegrable (μ:=volume) 0 (2*π)
          simp_rw [h1, h2]
          rw [intervalIntegral.integral_add hi1 (hi2.const_mul a), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hj1 (hj2.const_mul a), intervalIntegral.integral_const_mul]
          ring
        have hlin_L1 : ∀ (a : ℝ) (u₁ u₂ : H1Per m),
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → u₁.eval s=0) →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → u₂.eval s=0) →
            inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((u₁.add (u₂.smul a)).eval s)) =
              inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (u₁.eval s)) +
              a*inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (u₂.eval s)):=by
          intro a u₁ u₂ _ _
          have hds_c : ∀ (u : H1Per m), ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c' d'):=fun u s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc'_pos hs.1, lt_of_le_of_lt hs.2 hd'_lt⟩)).continuousWithinAt
          have heq_f : ∀ s, dSign (ψs.eval s) ((u₁.add (u₂.smul a)).eval s) =
              dSign (ψs.eval s) (u₁.eval s)+a • dSign (ψs.eval s) (u₂.eval s):=fun s => by
            rw [H1Per.add_eval, H1Per.smul_eval]
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]; ring
          simp_rw [heq_f]
          have hu1_i : IntervalIntegrable (fun s => dSign (ψs.eval s) (u₁.eval s)) volume c' d' :=
            (hds_c u₁).intervalIntegrable_of_Icc hc'_lt.le
          have hu2_i : IntervalIntegrable (fun s => a • dSign (ψs.eval s) (u₂.eval s)) volume c' d' :=
            ((hds_c u₂).const_smul a).intervalIntegrable_of_Icc hc'_lt.le
          rw [intervalIntegral.integral_add hu1_i hu2_i,
            intervalIntegral.integral_smul, inner_add_right, real_inner_smul_right]
        have hvs_ext : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → vs.eval s=0:=fun s hs hnot =>
          hvs_supp s hs fun h => hnot ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_lt_of_le h.2 (le_max_left _ _)⟩
        have hv_ext : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → v.eval s=0:=fun s hs hnot =>
          hv_supp s hs fun h => hnot ⟨lt_of_le_of_lt (min_le_right _ _) h.1, lt_of_lt_of_le h.2 (le_max_right _ _)⟩
        have hI_ext : ∀ (a₁ b₁ : ℝ) (u : H1Per m), c' ≤ a₁ → a₁ < b₁ → b₁ ≤ d' →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo a₁ b₁ → u.eval s=0) →
            ∫ s in c'..d', dSign (ψs.eval s) (u.eval s) = ∫ s in a₁..b₁, dSign (ψs.eval s) (u.eval s):=by
          intro a₁ b₁ u ha₁ hab₁ hb₁ hu_s
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c' d'):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc'_pos hs.1, lt_of_le_of_lt hs.2 hd'_lt⟩)).continuousWithinAt
          have hi : ∀ x y, c' ≤ x → x ≤ y → y ≤ d' → IntervalIntegrable (fun s => dSign (ψs.eval s) (u.eval s)) volume x y :=
            fun x y hx hxy hy => (hds_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
          rw [← integral_add_adjacent_intervals (hi c' a₁ le_rfl ha₁ (hab₁.le.trans hb₁))
                (hi a₁ d' ha₁ (hab₁.le.trans hb₁) le_rfl),
              ← integral_add_adjacent_intervals (hi a₁ b₁ ha₁ hab₁.le hb₁)
                (hi b₁ d' (ha₁.trans hab₁.le) hb₁ le_rfl)]
          have hL0 : ∫ s in c'..a₁, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le ha₁] at hs
              rw [hu_s s ⟨hc'_pos.le.trans hs.1, (hs.2.trans (hab₁.le.trans hb₁)).trans (hd'_lt.le.trans hℓ_le)⟩
                (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans intervalIntegral.integral_zero
          have hR0 : ∫ s in b₁..d', dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hb₁] at hs
              rw [hu_s s ⟨(hc'_pos.le.trans (ha₁.trans hab₁.le)).trans hs.1, hs.2.trans (hd'_lt.le.trans hℓ_le)⟩
                (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero]
        have hvs_I : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (vs.eval s)) = -1:=by
          rw [hI_ext cs ds vs (min_le_left _ _) hcsds (le_max_left _ _) hvs_supp, hvs_L1]
        have hge : ∀ (w : H1Per m), (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → w.eval s=0) →
            0 ≤ L2 w+cmul*inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (w.eval s)):=by
          intro w hw_s
          set L1w:=inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (w.eval s))
          have hε_ineq : ∀ ε : ℝ, 0 < ε → 0 ≤ L2 w+(L1w + ε)*cmul:=fun ε hε => by
            have hneg_e : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((w.add (vs.smul (L1w + ε))).eval s)) < 0:=by
              rw [hlin_L1 (L1w + ε) w vs hw_s hvs_ext, hvs_I]; linarith
            have hsupp_e : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → (w.add (vs.smul (L1w + ε))).eval s=0 :=
              fun s hs hnot => by rw [H1Per.add_eval, H1Per.smul_eval, hw_s s hs hnot, hvs_ext s hs hnot, smul_zero, add_zero]
            have hnn:=hL1_imp c' d' (w.add (vs.smul (L1w + ε))) hc'_pos hc'_lt hd'_lt hsupp_e hneg_e
            rwa [hlin_L2 (L1w + ε) w vs] at hnn
          have hlim : Tendsto (fun k : ℕ => L2 w+(L1w+1/((k : ℝ)+1))*cmul) atTop (𝓝 (L2 w+cmul*L1w)):=by
            have h1 : Tendsto (fun k : ℕ => L1w+1/((k : ℝ)+1)) atTop (𝓝 (L1w+0)) :=
              (tendsto_const_nhds (x:=L1w)).add tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [mul_comm, add_zero] using (h1.mul_const cmul).const_add (L2 w)
          exact ge_of_tendsto hlim (Eventually.of_forall fun k => hε_ineq (1/((k : ℝ)+1)) (by positivity))
        have hpos_v:=hge v hv_ext
        have hneg_v:=hge (v.smul (-1)) (fun s hs hnot => by rw [H1Per.smul_eval, hv_ext s hs hnot, smul_zero])
        have hL2_neg : L2 (v.smul (-1)) = -L2 v:=by
          dsimp only [L2]
          have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((v.smul (-1)).g s) =
              -(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)):=by
            have : ∀ s, inner ℝ (ψs.g s) ((v.smul (-1)).g s) = -inner ℝ (ψs.g s) (v.g s):=fun s => by
              change inner ℝ (ψs.g s) ((-1 : ℝ) • v.g s)=_; rw [real_inner_smul_right]; ring
            simp_rw [this, intervalIntegral.integral_neg]
          have h2 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((v.smul (-1)).eval s) =
              -(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)):=by
            have : ∀ s, inner ℝ (ψs.eval s) ((v.smul (-1)).eval s) = -inner ℝ (ψs.eval s) (v.eval s):=fun s => by
              rw [H1Per.smul_eval, real_inner_smul_right]; ring
            simp_rw [this, intervalIntegral.integral_neg]
          rw [h1, h2]; ring
        have hL1_neg : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((v.smul (-1)).eval s)) =
            -(inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (v.eval s))):=by
          have : ∀ s, dSign (ψs.eval s) ((v.smul (-1)).eval s) = -(dSign (ψs.eval s) (v.eval s)):=fun s => by
            rw [H1Per.smul_eval, neg_one_smul]
            ext j; simp only [dSign, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_neg_right]; ring
          simp_rw [this, intervalIntegral.integral_neg, inner_neg_right]
        rw [hL2_neg, hL1_neg] at hneg_v
        rw [hI_ext c d v (min_le_right _ _) hcd (le_max_right _ _) hv_supp] at hpos_v hneg_v
        dsimp only [μ]; rw [inner_neg_left, real_inner_smul_left]; linarith
      have hcmul_ne : cmul ≠ 0:=by
        intro hc0
        have hμ0 : μ = 0:=by simp [μ, hc0]
        obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar_b2
        exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
          hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [hμ0, forceTerm] using hd2 s hs) hnz hw₀_bd
      exact hfinish μ hvar_b2 (by
        rw [he0_eq]
        have hcp : 0 < cmul:=lt_of_le_of_ne hcmul_nn (Ne.symm hcmul_ne)
        have he0_n : ‖e₀‖=1:=by
          rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
        dsimp only [μ]
        rw [H1Per.signVec_of_ne_zero (neg_ne_zero.mpr (smul_ne_zero hcp.ne' (norm_pos_iff.mp (by linarith)))),
          norm_neg, norm_smul, Real.norm_of_nonneg hcp.le, he0_n, mul_one,
          smul_neg, smul_smul, inv_mul_cancel₀ hcp.ne', one_smul, neg_smul, smul_neg, neg_neg])
end ELTheorems
section PlanarityA
noncomputable def reflectVec {m : ℕ} (n v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  v-(2*inner ℝ n v) • n
lemma reflectVec_invol {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (reflectVec n v)=v:=by
  dsimp only [reflectVec]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [show 2*(inner ℝ n v-2*inner ℝ n v) = -(2*inner ℝ n v) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
lemma reflectVec_norm {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    ‖reflectVec n v‖=‖v‖:=by
  have hsq : ‖reflectVec n v‖ ^ 2=‖v‖ ^ 2:=by
    dsimp only [reflectVec]
    rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm v n]; ring
  nlinarith [norm_nonneg (reflectVec n v), norm_nonneg v]
lemma reflectVec_add {m : ℕ} (n u v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (u+v)=reflectVec n u+reflectVec n v:=by
  dsimp only [reflectVec]; rw [inner_add_right, mul_add, add_smul]; abel
lemma reflectVec_smul {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) (a : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (a • v)=a • reflectVec n v:=by
  dsimp only [reflectVec]; rw [real_inner_smul_right, smul_sub, smul_smul]; congr 1; congr 1; ring
lemma reflectVec_signVec {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (H1Per.signVec v)=H1Per.signVec (reflectVec n v):=by
  unfold H1Per.signVec
  by_cases hv : v=0
  · simp [hv, reflectVec]
  · have hrv : reflectVec n v ≠ 0:=fun h => hv (by rw [← reflectVec_invol hn v, h]; simp [reflectVec])
    simp only [hv, hrv, ↓reduceIte, reflectVec_smul, reflectVec_norm hn]
lemma reflectVec_eq_self_iff {m : ℕ} {n v : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) :
    reflectVec n v=v ↔ inner ℝ n v=0:=by
  dsimp only [reflectVec]
  rw [sub_eq_self, smul_eq_zero]
  have hne : n ≠ 0:=norm_pos_iff.mp (by linarith)
  simp [hne]
noncomputable def reflectCLM {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun:=reflectVec n
      map_add':=reflectVec_add n
      map_smul':=fun a v => by simp [reflectVec_smul] }
lemma reflect_minimizer_orth {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_gt : π < L) (hL_le : L ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo 0 L, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 L, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hzero : ∀ s ∈ Icc L (2*π), ψs.eval s=0)
    (hψ0 : L < 2*π → ψs.eval 0=0)
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))))
    (hubd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1)
    (husgn : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψs.eval s ≠ 0 → u s=H1Per.signVec (ψs.eval s))
    (huint : ∫ s in (0 : ℝ)..2*π, u s=0)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1)
    {a b s₁ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2*π)
    (hs₁_mem : s₁ ∈ Ioo 0 L)
    (hs₁_end : s₁=a ∨ s₁=b)
    (hψa : inner ℝ n (ψs.eval a)=0)
    (hψb : inner ℝ n (ψs.eval b)=0)
    (hchord : inner ℝ n (∫ s in a..b, u s)=0) :
    (∀ s ∈ Ioo 0 L, inner ℝ n (ψs.eval s)=0) ∧ inner ℝ n μ = 0:=by
  have h2pi:=Real.two_pi_pos
  have hL_pos : 0 < L:=lt_trans Real.pi_pos hL_gt
  classical
  let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo a b then reflectVec n (ψs.g s) else ψs.g s
  let gR : ℝ → EuclideanSpace ℝ (Fin m):=perWrap g0
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc 0 (2*π))):=by
    have heq : g0=Set.indicator (Ioo a b) (fun s => reflectCLM n (ψs.g s))+Set.indicator (Ioo a b)ᶜ ψs.g:=by
      ext s; dsimp only [g0]; by_cases hs : s ∈ Ioo a b <;> simp [reflectCLM, hs, Set.indicator]
    rw [heq]
    exact ((clm_comp_memLp (reflectCLM n) ψs.hg_mem).indicator isOpen_Ioo.measurableSet).add
      (ψs.hg_mem.indicator isOpen_Ioo.measurableSet.compl)
  have hgR_mem : MemLp gR 2 (volume.restrict (Ioc 0 (2*π))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ψs.eval 0 + ∫ t in (0 : ℝ)..s, gR t=if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s:=by
    intro s hs
    have heq_g : ∫ t in (0 : ℝ)..s, gR t = ∫ t in (0 : ℝ)..s, g0 t:=by
      rw [integral_of_le hs.1, integral_of_le hs.1]
      exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0))
    rw [heq_g]
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2*π → IntervalIntegrable g0 volume x y:=fun x y hx hxy hy =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hx hy))
    have hRa : reflectVec n (ψs.eval a) = ψs.eval a:=(reflectVec_eq_self_iff hn).mpr hψa
    have hRb : reflectVec n (ψs.eval b) = ψs.eval b:=(reflectVec_eq_self_iff hn).mpr hψb
    by_cases h1 : s ≤ a
    · have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h1 h.1
      rw [if_neg hnot]
      have : ∫ t in (0 : ℝ)..s, g0 t = ∫ t in (0 : ℝ)..s, ψs.g t :=
        integral_congr fun t ht => by
          rw [uIcc_of_le hs.1] at ht
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this]
      have hsub:=ψs.eval_sub 0 s
      exact (eq_add_of_sub_eq' hsub).symm
    · push_neg at h1
      by_cases h2 : s < b
      · have hin : s ∈ Ioo a b:=⟨h1, h2⟩
        rw [if_pos hin, ← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 h1.le hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..s, g0 t=reflectVec n (∫ t in a..s, ψs.g t):=by
          rw [integral_of_le h1.le, integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a s, g0 t = ∫ t in Ioo a s, reflectCLM n (ψs.g t) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hs.2)).mono_set Ioo_subset_Ioc_self)]; rfl
        rw [hL, hM, ← ψs.eval_sub 0 a, ← ψs.eval_sub a s]
        have : reflectVec n (ψs.eval s - ψs.eval a)=reflectVec n (ψs.eval s)-reflectVec n (ψs.eval a):=by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa]; abel
      · push_neg at h2
        have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h2 h.2
        rw [if_neg hnot,
          ← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 (hab.le.trans h2) hs.2),
          ← integral_add_adjacent_intervals (hi a b ha0 hab.le hb2) (hi b s (ha0.trans hab.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..b, g0 t=reflectVec n (∫ t in a..b, ψs.g t):=by
          rw [integral_of_le hab.le, integral_of_le hab.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a b, g0 t = ∫ t in Ioo a b, reflectCLM n (ψs.g t) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ht]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hb2)).mono_set Ioo_subset_Ioc_self)]; rfl
        have hR : ∫ t in b..s, g0 t = ∫ t in b..s, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le h2] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.1 h.2)]
        rw [hL, hM, hR, ← ψs.eval_sub 0 a, ← ψs.eval_sub a b, ← ψs.eval_sub b s]
        have : reflectVec n (ψs.eval b - ψs.eval a)=reflectVec n (ψs.eval b)-reflectVec n (ψs.eval a):=by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa, hRb]; abel
  let ψR : H1Per m :=
    { ψ₀:=ψs.eval 0
      g:=gR
      hg_per:=perWrap_periodic g0
      hg_mem:=hgR_mem
      hmean:=by
        have h:=hprim (2*π) ⟨h2pi.le, le_rfl⟩
        rw [if_neg (fun hn' => not_lt_of_ge hb2 hn'.2), show ψs.eval (2*π) = ψs.eval 0 by simpa using ψs.eval_periodic 0] at h
        exact add_left_cancel (h.trans (add_zero _).symm) }
  have hψR_eval : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ψR.eval s=if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s:=hprim
  have hψR_mass : ψR.mass=1:=by
    rw [← hadm.1]; dsimp only [H1Per.mass]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le h2pi.le] at hs; rw [hψR_eval s hs]; split_ifs <;> simp [reflectVec_norm hn]
  have hψR_energy : ψR.energy = ψs.energy:=by
    dsimp only [H1Per.energy]
    rw [integral_of_le h2pi.le, integral_of_le h2pi.le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [perWrap_ae_eq g0] with s hs
    rw [show ψR.g s=g0 s from hs]; dsimp only [g0]; split_ifs <;> simp [reflectVec_norm hn]
  let uR : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo a b then reflectVec n (u s) else u s
  have hψR_adm : ψR.Admissible:=by
    refine ⟨hψR_mass, uR, ?_, ?_, ?_, ?_⟩
    · have heq : uR=Set.indicator (Ioo a b) (fun s => reflectCLM n (u s))+Set.indicator (Ioo a b)ᶜ u:=by
        funext s; dsimp only [uR, Pi.add_apply]; by_cases hs : s ∈ Ioo a b
        · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]; rfl
        · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
      rw [heq]
      exact (((reflectCLM n).continuous.comp_aestronglyMeasurable hum).indicator isOpen_Ioo.measurableSet).add
        (hum.indicator isOpen_Ioo.measurableSet.compl)
    · filter_upwards [hubd] with s hb; dsimp only [uR]; split_ifs <;> [rwa [reflectVec_norm hn]; exact hb]
    · filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm hne
      rw [hψR_eval s (Ioc_subset_Icc_self hsm)] at hne ⊢
      dsimp only [uR]; split_ifs at hne ⊢ with hin
      · have hvs : ψs.eval s ≠ 0:=fun hz => hne (by simp [hz, reflectVec])
        rw [hs hvs, reflectVec_signVec hn]
      · exact hs hne
    · have hu_int : IntervalIntegrable u volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
      have hdiff : ∫ s in (0 : ℝ)..2*π, (uR s-u s)=0:=by
        rw [integral_of_le h2pi.le]
        have heq_f : (fun s => uR s-u s)=Set.indicator (Ioo a b) (fun s => (-(2*inner ℝ n (u s))) • n):=by
          funext s; dsimp only [uR]; by_cases hs : s ∈ Ioo a b
          · rw [if_pos hs, Set.indicator_of_mem hs]; dsimp only [reflectVec]; rw [neg_smul]; abel
          · rw [if_neg hs, Set.indicator_of_notMem hs, sub_self]
        rw [heq_f, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo a b ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩),
          _root_.integral_smul_const, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
        have hclm:=(innerSL ℝ n).integral_comp_comm (IntegrableOn.mono_set (show IntegrableOn u (Ioc 0 (2*π)) volume from (MemLp.of_bound hum 1 hubd).integrable one_le_two)
          (show Ioo a b ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩))
        have hin0 : ∫ s in Ioo a b, inner ℝ n (u s)=0:=by
          rw [show ∫ s in Ioo a b, inner ℝ n (u s)=inner ℝ n (∫ s in Ioo a b, u s) by simpa [innerSL_apply_apply] using hclm,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hab.le, hchord]
        rw [hin0, mul_zero, neg_zero, zero_smul]
      have huR_m : AEStronglyMeasurable uR (volume.restrict (Ioc 0 (2*π))):=by
        have heq : uR=Set.indicator (Ioo a b) (fun s => reflectCLM n (u s))+Set.indicator (Ioo a b)ᶜ u:=by
          funext s; by_cases hs : s ∈ Ioo a b
          · simp only [uR, if_pos hs, Pi.add_apply, Set.indicator_of_mem hs, Set.indicator_of_notMem (show s ∉ (Ioo a b)ᶜ from not_not.mpr hs), add_zero]; rfl
          · simp only [uR, if_neg hs, Pi.add_apply, Set.indicator_of_notMem hs, Set.indicator_of_mem (show s ∈ (Ioo a b)ᶜ from hs), zero_add]
        rw [heq]
        exact (((reflectCLM n).continuous.comp_aestronglyMeasurable hum).indicator isOpen_Ioo.measurableSet).add
          (hum.indicator isOpen_Ioo.measurableSet.compl)
      have huR_int : IntervalIntegrable uR volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
          ((MemLp.of_bound huR_m 1 (hubd.mono fun s hb => by dsimp only [uR]; split_ifs <;> [rwa [reflectVec_norm hn]; exact hb])).integrable one_le_two)
      have : ∫ s in (0 : ℝ)..2*π, uR s=(∫ s in (0 : ℝ)..2*π, (uR s-u s)) + ∫ s in (0 : ℝ)..2*π, u s:=by
        rw [← intervalIntegral.integral_add (huR_int.sub hu_int) hu_int]
        exact integral_congr fun s _ => by abel
      rw [this, hdiff, huint, add_zero]
  have hψR_min : ∀ ψ : H1Per m, ψ.Admissible → ψR.energy ≤ ψ.energy:=fun ψ hψ => hψR_energy.symm ▸ hmin ψ hψ
  have hψR_nz : ∀ s ∈ Ioo 0 L, ψR.eval s ≠ 0:=fun s hs => by
    rw [hψR_eval s ⟨hs.1.le, hs.2.le.trans hL_le⟩]
    split_ifs
    · exact fun hz => hnz s hs (by rw [← reflectVec_invol hn (ψs.eval s), hz]; simp [reflectVec])
    · exact hnz s hs
  have hψR_C2 : ∃ (μR : EuclideanSpace ℝ (Fin m)) (ψR' : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR.eval (ψR' s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR' (-(ψs.energy • ψR.eval s)-forceTerm μR (ψR.eval s)) s):=by
    have hψR_zero : ∀ s ∈ Icc L (2*π), ψR.eval s=0:=fun s hs => by
      rw [hψR_eval s ⟨hL_pos.le.trans hs.1, hs.2⟩, hzero s hs]; split_ifs <;> simp [reflectVec]
    have hψR_0 : ψR.eval 0=0:=by
      by_cases hltL : L < 2*π
      · rw [hψR_eval 0 ⟨le_rfl, h2pi.le⟩, if_neg (fun h => not_lt_of_ge ha0 h.1)]; exact hψ0 hltL
      · have h:=hzero (2*π) ⟨hL_le, le_rfl⟩
        have hp : ψs.eval (2*π) = ψs.eval 0:=by simpa using ψs.eval_periodic 0
        rw [hψR_eval 0 ⟨le_rfl, h2pi.le⟩, if_neg (fun h' => not_lt_of_ge ha0 h'.1), ← hp, h]
    obtain ⟨μR, ψR', _, _, h1, h2, _, _⟩:=el_caseB_interval hm hL_gt hL_le hψR_adm (hψR_energy ▸ hlt) (hψR_energy ▸ hpos) hψR_min hψR_nz hψR_zero hψR_0
    exact ⟨μR, ψR', h1, fun s hs => hψR_energy ▸ h2 s hs⟩
  obtain ⟨μR, ψR', hRd1, hRd2⟩:=hψR_C2
  have h1_side : (∀ᶠ s in 𝓝[<] s₁, ψR.eval s = ψs.eval s) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s=reflectVec n (ψs.eval s)) ∨
      (∀ᶠ s in 𝓝[<] s₁, ψR.eval s=reflectVec n (ψs.eval s)) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s = ψs.eval s):=by
    rcases hs₁_end with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT hs₁_mem.1] with s hs
        rw [hψR_eval s ⟨hs.1.le, (hs.2.le.trans hs₁_mem.2.le).trans hL_le⟩, if_neg (fun h => not_lt_of_ge hs.2.le h.1)]
      · filter_upwards [Ioo_mem_nhdsGT (lt_min hab hs₁_mem.2)] with s hs
        rw [hψR_eval s ⟨(ha0.trans hs.1.le), (hs.2.le.trans (min_le_right _ _)).trans hL_le⟩,
          if_pos ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩]
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT (max_lt hab hs₁_mem.1 : max a 0 < s₁)] with s hs
        rw [hψR_eval s ⟨(le_max_right a 0).trans hs.1.le, hs.2.le.trans hb2⟩,
          if_pos ⟨lt_of_le_of_lt (le_max_left a 0) hs.1, hs.2⟩]
      · filter_upwards [Ioo_mem_nhdsGT hs₁_mem.2] with s hs
        rw [hψR_eval s ⟨(hs₁_mem.1.le.trans hs.1.le), hs.2.le.trans hL_le⟩, if_neg (fun h => not_lt_of_ge hs.1.le h.2)]
  have hmatch : ψ' s₁=reflectVec n (ψ' s₁) ∧
      -(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁) =
        reflectVec n (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)):=by
    have hside_eq : ∀ (S : Set ℝ) (hSo : IsOpen S) [(𝓝[S] s₁).NeBot]
        (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ᶠ s in 𝓝[S] s₁, s ∈ Ioo 0 L ∧ s ≠ s₁ ∧ ψR.eval s=T (ψs.eval s)) →
        (ψR' s₁=T (ψ' s₁)) ∧
        (-(ψs.energy • ψR.eval s₁)-forceTerm μR (ψR.eval s₁) =
          T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁))):=by
      intro S hSo _ T hev
      have hψs1_eq : ψR.eval s₁=T (ψs.eval s₁):=by
        have hl1 : Tendsto ψR.eval (𝓝[S] s₁) (𝓝 (ψR.eval s₁)) :=
          (hRd1 s₁ hs₁_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hl2 : Tendsto (fun s => T (ψs.eval s)) (𝓝[S] s₁) (𝓝 (T (ψs.eval s₁))) :=
          (T.continuous.continuousAt.comp (hd1 s₁ hs₁_mem).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique hl1 (hl2.congr' (hev.mono fun s h => h.2.2.symm))
      have hTd : HasDerivAt (fun s => T (ψs.eval s)) (T (ψ' s₁)) s₁:=T.hasFDerivAt.comp_hasDerivAt s₁ (hd1 s₁ hs₁_mem)
      have hTd2 : HasDerivAt (fun s => T (ψ' s)) (T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁))) s₁ :=
        T.hasFDerivAt.comp_hasDerivAt s₁ (hd2 s₁ hs₁_mem)
      have hev_ne : 𝓝[S] s₁ ≤ 𝓝[≠] s₁:=le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hev.mono fun s h => h.2.1))
      have hlimR : Tendsto (fun s => (s-s₁)⁻¹ • (ψR.eval s - ψR.eval s₁)) (𝓝[S] s₁) (𝓝 (ψR' s₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd1 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT : Tendsto (fun s => (s-s₁)⁻¹ • (T (ψs.eval s)-T (ψs.eval s₁))) (𝓝[S] s₁) (𝓝 (T (ψ' s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd).mono_left hev_ne
      have heq1 : ψR' s₁=T (ψ' s₁):=tendsto_nhds_unique hlimR
        (hlimT.congr' (hev.mono fun s h => by simp [slope_def_module, h.2.2, hψs1_eq]))
      have hev' : ∀ᶠ s in 𝓝[S] s₁, ψR' s=T (ψ' s):=by
        obtain ⟨U, hU_mem, hU_sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
        obtain ⟨V, hV_sub, hVo, hV_mem⟩:=mem_nhds_iff.mp hU_mem
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hV_mem), self_mem_nhdsWithin] with s hsV hsS
        have hs_in : s ∈ Ioo 0 L:=(hU_sub ⟨hV_sub hsV, hsS⟩).1
        have hloc : ψR.eval =ᶠ[𝓝 s] fun t => T (ψs.eval t) :=
          eventually_of_mem ((hVo.inter hSo).mem_nhds ⟨hsV, hsS⟩) fun t ht => (hU_sub ⟨hV_sub ht.1, ht.2⟩).2.2
        exact (hRd1 s hs_in).unique ((T.hasFDerivAt.comp_hasDerivAt s (hd1 s hs_in)).congr_of_eventuallyEq hloc)
      have hlimR2 : Tendsto (fun s => (s-s₁)⁻¹ • (ψR' s - ψR' s₁)) (𝓝[S] s₁)
          (𝓝 (-(ψs.energy • ψR.eval s₁)-forceTerm μR (ψR.eval s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd2 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT2 : Tendsto (fun s => (s-s₁)⁻¹ • (T (ψ' s)-T (ψ' s₁))) (𝓝[S] s₁)
          (𝓝 (T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd2).mono_left hev_ne
      have heq2:=tendsto_nhds_unique hlimR2
        (hlimT2.congr' (hev'.mono fun s h => by simp [slope_def_module, h, heq1]))
      exact ⟨heq1, heq2⟩
    rcases h1_side with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have h1:=hside_eq (Iio s₁) isOpen_Iio (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2:=hside_eq (Ioi s₁) isOpen_Ioi (reflectCLM n)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h1.1.symm.trans h2.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁:=by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h1.2.symm.trans h2.2⟩
    · have h1:=hside_eq (Iio s₁) isOpen_Iio (reflectCLM n)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2:=hside_eq (Ioi s₁) isOpen_Ioi (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h2.1.symm.trans h1.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁:=by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h2.2.symm.trans h1.2⟩
  have hψ'_orth : inner ℝ n (ψ' s₁)=0:=(reflectVec_eq_self_iff hn).mp hmatch.1.symm
  have hμ_orth : inner ℝ n μ = 0:=by
    have hψ_s1 : inner ℝ n (ψs.eval s₁)=0:=by rcases hs₁_end with rfl | rfl <;> assumption
    have heq:=hmatch.2
    have hRψ : reflectVec n (-(ψs.energy • ψs.eval s₁)) = -(ψs.energy • ψs.eval s₁) :=
      (reflectVec_eq_self_iff hn).mpr (by rw [inner_neg_right, real_inner_smul_right, hψ_s1, mul_zero, neg_zero])
    have hsub : reflectVec n (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)) =
        -(ψs.energy • ψs.eval s₁)-reflectVec n (forceTerm μ (ψs.eval s₁)):=by
      have : ∀ x y, reflectVec n (x-y)=reflectVec n x-reflectVec n y:=fun x y => by
        dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
      rw [this, hRψ]
    rw [hsub] at heq
    have hft : reflectVec n (forceTerm μ (ψs.eval s₁))=forceTerm μ (ψs.eval s₁):=by
      have:=congrArg (fun v => -(ψs.energy • ψs.eval s₁)-v) heq
      simpa [sub_sub_cancel] using this.symm
    have hft_orth : inner ℝ n (forceTerm μ (ψs.eval s₁))=0:=(reflectVec_eq_self_iff hn).mp hft
    dsimp only [forceTerm] at hft_orth
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      H1Per.signVec_of_ne_zero (hnz s₁ hs₁_mem), real_inner_smul_right, hψ_s1, mul_zero, mul_zero, sub_zero] at hft_orth
    exact (mul_eq_zero.mp hft_orth).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s₁ hs₁_mem)))
  have hψ_s1 : inner ℝ n (ψs.eval s₁)=0:=by rcases hs₁_end with rfl | rfl <;> assumption
  exact ⟨el_stays_in_span3 hd1 hd2 hnz hs₁_mem hψ_s1 hψ'_orth hμ_orth, hμ_orth⟩
end PlanarityA
section DShapeAsy
set_option maxHeartbeats 800000 in
lemma dshape_asy_at_zero {ℓ lam μ₀ E θ₀ : ℝ}
    (hℓ : 0 < ℓ) (hlam : 0 < lam) (hμ₀ : 0 < μ₀)
    {R R' θ : ℝ → ℝ}
    (hR_pos : ∀ s ∈ Ioo 0 ℓ, 0 < R s)
    (hR_lim : Tendsto R (𝓝[>] 0) (𝓝 0))
    (hRd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R (R' s) s)
    (hR'd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R' (R s*(deriv θ s) ^ 2-lam*R s) s)
    (hθd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt θ (deriv θ s) s)
    (hθ'_pos : ∀ s ∈ Ioo 0 ℓ, 0 < deriv θ s)
    (hθ_lim : Tendsto θ (𝓝[>] 0) (𝓝 θ₀))
    (hθ_cont : ContinuousOn (deriv θ) (Ioo 0 ℓ))
    (hJ_d : ∀ s ∈ Ioo 0 ℓ, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s)
    (hE : ∀ s ∈ Ioo 0 ℓ, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) +
      (lam/2)*(R s) ^ 2 + μ₀*Real.cos (θ s)=E) :
    Real.sin θ₀=0 ∧
    (θ₀=0 →
      0 < E - μ₀ ∧
      let a:=√ (2*(E - μ₀))
      Tendsto (fun s => R s/s) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto R' (𝓝[>] 0) (𝓝 a)):=by
  have hE_ge : μ₀*Real.cos θ₀ ≤ E:=by
    have hlim : Tendsto (fun s => μ₀*Real.cos (θ s)) (𝓝[>] 0) (𝓝 (μ₀*Real.cos θ₀)) :=
      (Real.continuous_cos.continuousAt.tendsto.comp hθ_lim).const_mul μ₀
    exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => by
      have:=hE s hs; nlinarith [sq_nonneg (R' s), sq_nonneg (R s*deriv θ s), sq_nonneg (R s), hlam])
  set L : ℝ:=√ (2*(max E 0 + μ₀))
  have hL_pos : 0 < L:=Real.sqrt_pos.mpr (by linarith [le_max_right E 0, hμ₀])
  have hkin_bd : ∀ s ∈ Ioo 0 ℓ, (R' s) ^ 2+(R s*deriv θ s) ^ 2 ≤ L ^ 2:=fun s hs => by
    rw [Real.sq_sqrt (by linarith [le_max_right E 0, hμ₀])]
    have:=hE s hs
    have hcos : -1 ≤ Real.cos (θ s):=Real.neg_one_le_cos _
    nlinarith [sq_nonneg (R s), hlam, le_max_left E 0]
  have hR'_bd : ∀ s ∈ Ioo 0 ℓ, |R' s| ≤ L:=fun s hs => by
    have hsq : (R' s) ^ 2 ≤ L ^ 2:=by linarith [hkin_bd s hs, sq_nonneg (R s*deriv θ s)]
    exact (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hL_pos.le)
  have hRθ'_bd : ∀ s ∈ Ioo 0 ℓ, R s*deriv θ s ≤ L:=fun s hs => by
    have hsq : (R s*deriv θ s) ^ 2 ≤ L ^ 2:=by linarith [hkin_bd s hs, sq_nonneg (R' s)]
    nlinarith [mul_pos (hR_pos s hs) (hθ'_pos s hs), hL_pos]
  have hR_lin : ∀ s ∈ Ioo 0 ℓ, R s ≤ L*s:=fun s hs => by
    have hdiff_bd : ∀ ε ∈ Ioo 0 s, R s-R ε ≤ L*(s - ε):=fun ε hε => by
      have hanti:=antitoneOn_Icc_hd (f:=fun t => R t-L*t) (f':=fun t => R' t-L) (a:=ε) (b:=s)
        (fun t ht => ((hRd t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩).sub
          (((hasDerivAt_id t).const_mul L).congr_deriv (mul_one L))).hasDerivWithinAt)
        (fun t ht => by
          have:=(abs_le.mp (hR'_bd t ⟨lt_trans hε.1 ht.1, lt_trans ht.2 hs.2⟩)).2
          linarith)
      have:=hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le
      linarith
    have hlim_l : Tendsto (fun ε => R s-R ε) (𝓝[>] 0) (𝓝 (R s-0)):=tendsto_const_nhds.sub hR_lim
    have hlim_r : Tendsto (fun ε => L*(s - ε)) (𝓝[>] 0) (𝓝 (L*(s-0))) :=
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul L
    have:=le_of_tendsto_of_tendsto hlim_l hlim_r (eventually_of_mem (Ioo_mem_nhdsGT hs.1) hdiff_bd)
    simpa using this
  have hJ_lim : Tendsto (fun s => (R s) ^ 2*deriv θ s) (𝓝[>] 0) (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using hR_lim.mul_const L)
      (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => (mul_pos (sq_pos_of_pos (hR_pos s hs)) (hθ'_pos s hs)).le)
      (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => by
        rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hRθ'_bd s hs) (hR_pos s hs).le)
  have hJ_eq : ∀ s ∈ Ioo 0 ℓ, (R s) ^ 2*deriv θ s = ∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t):=fun s hs => by
    have hftc : ∀ ε ∈ Ioo 0 s, (R s) ^ 2*deriv θ s-(R ε) ^ 2*deriv θ ε = ∫ t in ε..s, μ₀*Real.sin (θ t) :=
      fun ε hε => (integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [uIcc_of_le hε.2.le] at ht
          exact hJ_d t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩)
        (ContinuousOn.intervalIntegrable_of_Icc hε.2.le fun t ht =>
          (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
            (hθd t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩).continuousAt)).continuousWithinAt)).symm
    have hlim_l : Tendsto (fun ε => (R s) ^ 2*deriv θ s-(R ε) ^ 2*deriv θ ε) (𝓝[>] 0) (𝓝 ((R s) ^ 2*deriv θ s-0)) :=
      tendsto_const_nhds.sub hJ_lim
    have hcont_s : ContinuousOn (fun t => μ₀*Real.sin (θ t)) (Ioo 0 ℓ):=fun t ht =>
      (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp (hθd t ht).continuousAt)).continuousWithinAt
    have hInt_s : IntegrableOn (fun t => μ₀*Real.sin (θ t)) (Ioc 0 s):=by
      refine (integrableOn_const (C:=μ₀) (hs:=measure_Ioc_lt_top.ne)).mono'
        ((hcont_s.mono fun t ht => ⟨ht.1, ht.2.trans_lt hs.2⟩).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ₀]
      exact mul_le_of_le_one_right hμ₀.le (Real.abs_sin_le_one _)
    have hlim_r : Tendsto (fun ε => ∫ t in ε..s, μ₀*Real.sin (θ t)) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t))):=by
      have hsub_eq : ∀ ε ∈ Ioo 0 s, ∫ t in ε..s, μ₀*Real.sin (θ t) =
          (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t)) - ∫ t in (0 : ℝ)..ε, μ₀*Real.sin (θ t):=fun ε hε => by
        have:=integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.1.le).mpr (hInt_s.mono_set (Ioc_subset_Ioc_right hε.2.le)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le).mpr (hInt_s.mono_set (Ioc_subset_Ioc_left hε.1.le)))
        linarith
      have hzero_lim : Tendsto (fun ε => ∫ t in (0 : ℝ)..ε, μ₀*Real.sin (θ t)) (𝓝[>] 0) (𝓝 0):=by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hμ_id : Tendsto (fun ε : ℝ => μ₀ * ε) (𝓝[>] 0) (𝓝 0):=by
          have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [mul_zero, id_eq] using hid.const_mul μ₀
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ_id
          (Eventually.of_forall fun _ => norm_nonneg _)
          (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun ε hε => by
            have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => μ₀*Real.sin (θ t)) (a:=(0 : ℝ)) (b:=ε) (C:=μ₀) (fun t _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ₀]; exact mul_le_of_le_one_right hμ₀.le (Real.abs_sin_le_one (θ t)))
            rwa [sub_zero, abs_of_pos hε.1] at hbd)
      have hsub0 : Tendsto (fun ε => (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t)) - ∫ t in (0 : ℝ)..ε, μ₀*Real.sin (θ t)) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t))):=by
        simpa only [sub_zero] using tendsto_const_nhds.sub hzero_lim
      exact hsub0.congr' (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun ε hε => (hsub_eq ε hε).symm)
    simpa [sub_zero] using tendsto_nhds_unique hlim_l (hlim_r.congr' (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun ε hε => (hftc ε hε).symm))
  have hsin0 : Real.sin θ₀=0:=by
    by_contra hne
    have hsin_lim : Tendsto (fun s => μ₀*Real.sin (θ s)) (𝓝[>] 0) (𝓝 (μ₀*Real.sin θ₀)) :=
      (Real.continuous_sin.continuousAt.tendsto.comp hθ_lim).const_mul μ₀
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev:=hsin_lim.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hμ₀ hneg))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
      set s:=min δ (ℓ / 2)
      have hs_mem : s ∈ Ioo 0 ℓ:=⟨lt_min hδ_pos (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hJ_pos : 0 < (R s) ^ 2*deriv θ s:=mul_pos (sq_pos_of_pos (hR_pos s hs_mem)) (hθ'_pos s hs_mem)
      rw [hJ_eq s hs_mem] at hJ_pos
      have hJ_le : ∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t) ≤ 0:=by
        rw [integral_of_le hs_mem.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_nonpos isOpen_Ioo.measurableSet fun t ht =>
          (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 (min_le_left _ _)) ht.1).le
      linarith
    · have hhalf : 0 < μ₀*Real.sin θ₀/2:=by positivity
      have hev:=hsin_lim.eventually (lt_mem_nhds (by linarith : μ₀*Real.sin θ₀/2 < μ₀*Real.sin θ₀))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
      set δ':=min δ (ℓ / 2)
      have hδ'_pos : 0 < δ':=lt_min hδ_pos (by linarith)
      have hθ'_lb : ∀ s ∈ Ioo 0 δ', (μ₀*Real.sin θ₀/(2*L ^ 2))/s ≤ deriv θ s:=fun s hs => by
        have hs_ℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (by linarith))⟩
        have hJ_lb : (μ₀*Real.sin θ₀/2)*s ≤ (R s) ^ 2*deriv θ s:=by
          rw [hJ_eq s hs_ℓ]
          have h1 : ∫ _ in (0 : ℝ)..s, (μ₀*Real.sin θ₀/2) ≤ ∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t):=by
            rw [integral_of_le hs.1.le, integral_of_le hs.1.le,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            refine setIntegral_mono_on (integrableOn_const (hs:=measure_Ioo_lt_top.ne)) ?_ isOpen_Ioo.measurableSet fun t ht =>
              (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_lt_of_le (lt_trans ht.2 hs.2) (min_le_left _ _)) ht.1).le
            exact (integrableOn_const (C:=μ₀) (hs:=measure_Ioo_lt_top.ne)).mono'
              ((ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
                (hθd t ⟨ht.1, lt_of_lt_of_le (lt_trans ht.2 hs.2) ((min_le_right _ _).trans (by linarith))⟩).continuousAt)).continuousWithinAt) isOpen_Ioo.measurableSet))
              (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ₀]; exact mul_le_of_le_one_right hμ₀.le (Real.abs_sin_le_one _))
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1; exact h1
        have hR2_ub : (R s) ^ 2 ≤ L ^ 2*s ^ 2:=by
          have:=pow_le_pow_left₀ (hR_pos s hs_ℓ).le (hR_lin s hs_ℓ) 2; linarith
        have hpos_R2 : 0 < (R s) ^ 2:=sq_pos_of_pos (hR_pos s hs_ℓ)
        rw [div_le_iff₀ hs.1]
        have:=mul_le_mul_of_nonneg_right hR2_ub (hθ'_pos s hs_ℓ).le
        have hne_L : L ^ 2 ≠ 0:=(sq_pos_of_pos hL_pos).ne'
        have hne_s : s ≠ 0:=hs.1.ne'
        have hdiv : μ₀*Real.sin θ₀/(2*L ^ 2)*L ^ 2 = μ₀*Real.sin θ₀/2:=by field_simp [hne_L]
        have hstep : μ₀*Real.sin θ₀/(2*L ^ 2)*(L ^ 2*s) ≤ deriv θ s*(L ^ 2*s ^ 2):=by
          calc μ₀*Real.sin θ₀/(2*L ^ 2)*(L ^ 2*s)
              = (μ₀*Real.sin θ₀/(2*L ^ 2)*L ^ 2)*s:=by ring
            _=(μ₀*Real.sin θ₀/2)*s:=by rw [hdiv]
            _ ≤ (R s) ^ 2*deriv θ s:=hJ_lb
            _ ≤ (L ^ 2*s ^ 2)*deriv θ s:=this
            _=deriv θ s*(L ^ 2*s ^ 2):=by ring
        have hstep2 : μ₀*Real.sin θ₀/(2*L ^ 2)*(L ^ 2*s) ≤ (deriv θ s*s)*(L ^ 2*s):=by
          linarith only [hstep]
        exact le_of_mul_le_mul_right hstep2 (mul_pos (sq_pos_of_pos hL_pos) hs.1)
      set c:=μ₀*Real.sin θ₀/(2*L ^ 2)
      have hc_pos : 0 < c:=by positivity
      set s₁:=δ'/2
      have hs₁_p : 0 < s₁:=by dsimp only [s₁]; linarith only [hδ'_pos]
      have hlog_bd : ∀ ε ∈ Ioo 0 s₁, c*Real.log (s₁ / ε) ≤ θ s₁ - θ ε:=fun ε hε => by
        have hanti:=antitoneOn_Icc_hd (f:=fun t => c*Real.log t - θ t) (f':=fun t => c/t-deriv θ t) (a:=ε) (b:=s₁)
          (fun t ht => by
            have htp : 0 < t:=lt_of_lt_of_le hε.1 ht.1
            have htℓ : t ∈ Ioo 0 ℓ:=⟨htp, lt_of_le_of_lt ht.2 (by dsimp only [s₁]; linarith [min_le_right δ (ℓ / 2)])⟩
            exact ((((Real.hasDerivAt_log htp.ne').const_mul c).sub (hθd t htℓ)).congr_deriv (by ring)).hasDerivWithinAt)
          (fun t ht => by
            have h1:=hθ'_lb t ⟨lt_trans hε.1 ht.1, lt_of_lt_of_le ht.2 (by dsimp only [s₁]; linarith)⟩
            linarith)
        have h1:=hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le
        rw [Real.log_div hs₁_p.ne' hε.1.ne']; linarith
      set ε:=min (s₁/2) (s₁*Real.exp (-(max (θ s₁ - θ₀) 0+1)/c))
      have hε_mem : ε ∈ Ioo 0 s₁:=⟨lt_min (by linarith) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      have hbig : max (θ s₁ - θ₀) 0+1 ≤ θ s₁ - θ ε:=by
        have hle_e : ε ≤ s₁*Real.exp (-(max (θ s₁ - θ₀) 0+1)/c):=min_le_right _ _
        have hratio : Real.exp ((max (θ s₁ - θ₀) 0+1)/c) ≤ s₁ / ε:=by
          rw [le_div_iff₀ hε_mem.1]
          have:=mul_le_mul_of_nonneg_left hle_e (Real.exp_pos ((max (θ s₁ - θ₀) 0+1)/c)).le
          have hexp1 : Real.exp ((max (θ s₁ - θ₀) 0+1)/c)*Real.exp (-(max (θ s₁ - θ₀) 0+1)/c)=1:=by
            rw [← Real.exp_add, show (max (θ s₁ - θ₀) 0+1)/c + -(max (θ s₁ - θ₀) 0+1)/c=0 by ring, Real.exp_zero]
          nlinarith
        have hlog:=Real.log_le_log (Real.exp_pos _) hratio
        rw [Real.log_exp] at hlog
        have:=mul_le_mul_of_nonneg_left hlog hc_pos.le
        rw [mul_div_cancel₀ _ hc_pos.ne'] at this
        exact this.trans (hlog_bd ε hε_mem)
      have hmono : StrictMonoOn θ (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
        (fun t ht => (hθd t ht).continuousAt.continuousWithinAt) (fun t ht => hθ'_pos t (by simpa [interior_Ioo] using ht))
      have hθ0_le : θ₀ ≤ θ ε:=le_of_tendsto hθ_lim (eventually_of_mem (Ioo_mem_nhdsGT hε_mem.1) fun t ht =>
        (hmono ⟨ht.1, lt_trans ht.2 (lt_of_lt_of_le hε_mem.2 (by dsimp only [s₁]; linarith [min_le_right δ (ℓ / 2)]))⟩
          ⟨hε_mem.1, lt_of_lt_of_le hε_mem.2 (by dsimp only [s₁]; linarith [min_le_right δ (ℓ / 2)])⟩ ht.2).le)
      linarith [le_max_left (θ s₁ - θ₀) 0]
  refine ⟨hsin0, fun hθ0 => ?_⟩
  subst hθ0
  have hE_sub_nn : 0 ≤ E - μ₀:=by simpa using hE_ge
  have hE_sub_pos : 0 < E - μ₀:=by
    by_contra hnp
    have hE_eq : E = μ₀:=by linarith
    have hθ_sm_ev:=hθ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
    rw [eventually_nhdsWithin_iff] at hθ_sm_ev
    obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hθ_sm_ev
    set s_star : ℝ:=min (δ / 2) (ℓ / 2)
    have hs_pos : 0 < s_star:=lt_min (by linarith) (by linarith)
    have hs_lt_ℓ : s_star < ℓ:=lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hmono : StrictMonoOn θ (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
      (fun t ht => (hθd t ht).continuousAt.continuousWithinAt) (fun t ht => hθ'_pos t (by simpa [interior_Ioo] using ht))
    have hθ_range : ∀ s ∈ Ioc 0 s_star, 0 < θ s ∧ θ s ≤ 1/4:=fun s hs => by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, lt_of_le_of_lt hs.2 hs_lt_ℓ⟩
      have hpos_θ : 0 < θ s:=by
        have hs2_m : s/2 ∈ Ioo 0 ℓ:=⟨by linarith only [hs.1], by linarith only [hs.1, hsℓ.2]⟩
        have hle : 0 ≤ θ (s/2):=le_of_tendsto hθ_lim (eventually_of_mem (Ioo_mem_nhdsGT hs2_m.1) fun t ht =>
          (hmono ⟨ht.1, lt_trans ht.2 hs2_m.2⟩ hs2_m ht.2).le)
        exact lt_of_le_of_lt hle (hmono ⟨by linarith [hs.1], lt_trans (by linarith [hs.1]) hsℓ.2⟩ hsℓ (by linarith [hs.1]))
      have hub_θ : θ s < 1/4:=hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))) hs.1
      exact ⟨hpos_θ, hub_θ.le⟩
    have hR'_le_θ : ∀ s ∈ Ioc 0 s_star, |R' s| ≤ √ μ₀ * θ s:=fun s hs => by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, lt_of_le_of_lt hs.2 hs_lt_ℓ⟩
      have h1:=hE s hsℓ; rw [hE_eq] at h1
      have hcos_lb : 1-(θ s) ^ 2/2 ≤ Real.cos (θ s):=by
        have hc:=Real.cos_two_mul (θ s/2); rw [show 2*(θ s/2) = θ s by ring] at hc
        have hsn:=Real.abs_sin_le_abs (x:=θ s/2)
        have hsq : Real.sin (θ s/2) ^ 2 ≤ (θ s/2) ^ 2:=by
          rw [← sq_abs (Real.sin _), ← sq_abs (θ s/2)]; exact pow_le_pow_left₀ (abs_nonneg _) hsn 2
        linarith [Real.cos_sq_add_sin_sq (θ s/2)]
      have hR'sq : (R' s) ^ 2 ≤ μ₀*(θ s) ^ 2:=by
        nlinarith [sq_nonneg (R s*deriv θ s), sq_nonneg (R s), hlam, hμ₀, hcos_lb]
      calc |R' s| = √ ((R' s) ^ 2):=(Real.sqrt_sq_eq_abs _).symm
        _ ≤ √ (μ₀*(θ s) ^ 2):=Real.sqrt_le_sqrt hR'sq
        _=√ μ₀ * θ s:=by rw [Real.sqrt_mul hμ₀.le, Real.sqrt_sq (hθ_range s hs).1.le]
    have hR'_q : ∀ s ∈ Ioc 0 s_star, |R' s| ≤ √ μ₀/4:=fun s hs =>
      (hR'_le_θ s hs).trans (by nlinarith [Real.sqrt_nonneg μ₀, (hθ_range s hs).2])
    have hind : ∀ n : ℕ, ∀ s ∈ Ioc 0 s_star, R s ≤ √ μ₀/(2 : ℝ) ^ (n+2)*s:=by
      intro n
      induction n with
      | zero =>
        intro s hs
        have hdiff : ∀ ε ∈ Ioo 0 s, R s-R ε ≤ (√ μ₀/4)*(s - ε):=fun ε hε => by
          have hanti:=antitoneOn_Icc_hd (f:=fun t => R t-(√ μ₀/4)*t)
            (f':=fun t => R' t-√ μ₀/4) (a:=ε) (b:=s)
            (fun t ht => ((hRd t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (lt_of_le_of_lt hs.2 hs_lt_ℓ)⟩).sub
              (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _))).hasDerivWithinAt)
            (fun t ht => by linarith [(abs_le.mp (hR'_q t ⟨lt_trans hε.1 ht.1, ht.2.le.trans hs.2⟩)).2])
          linarith [hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le]
        have hl:=(tendsto_const_nhds (x:=R s)).sub hR_lim
        have hr : Tendsto (fun ε : ℝ => (√ μ₀/4)*(s - ε)) (𝓝[>] 0) (𝓝 ((√ μ₀/4)*(s-0))):=by
          have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
          exact ((tendsto_const_nhds (x:=s)).sub hid).const_mul (√ μ₀/4)
        have:=le_of_tendsto_of_tendsto hl hr (eventually_of_mem (Ioo_mem_nhdsGT hs.1) hdiff)
        simpa [pow_two, show (2 : ℝ)*2=4 by norm_num] using this
      | succ n ih =>
        set c : ℝ:=(2 : ℝ) ^ (n+1)
        have hc_ge : 2 ≤ c:=by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n+1):=pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using this
        have hc_pos : 0 < c:=by linarith
        let W : ℝ → ℝ:=fun s => (R s) ^ 2*(deriv θ s*s ^ c - θ s*(c*s ^ (c-1)))
        have hW_mono : ∀ t s, 0 < t → t ≤ s → s ≤ s_star → W t ≤ W s:=by
          intro t s ht hts hss
          have hWd : ∀ x ∈ Icc t s, HasDerivWithinAt W
              ((μ₀*Real.sin (θ x) - θ x*((R x) ^ 2*c*(c-1)/x ^ 2+2*R x*R' x*c/x))*x ^ c) (Icc t s) x:=by
            intro x hx
            have hxp : 0 < x:=lt_of_lt_of_le ht hx.1
            have hxℓ : x ∈ Ioo 0 ℓ:=⟨hxp, lt_of_le_of_lt (hx.2.trans hss) hs_lt_ℓ⟩
            have hxc:=Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p:=c)
            have hxc1:=Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p:=c-1)
            have hR2d : HasDerivAt (fun y => (R y) ^ 2) (2*R x*R' x) x:=((hRd x hxℓ).pow 2).congr_deriv (by ring)
            have heq : W=fun y => ((R y) ^ 2*deriv θ y)*y ^ c-((R y) ^ 2 * θ y)*(c*y ^ (c-1)):=by
              ext y; dsimp only [W]; ring
            rw [heq]
            refine ((((hJ_d x hxℓ).mul hxc).sub (((hR2d.mul (hθd x hxℓ)).mul (hxc1.const_mul c)))).congr_deriv ?_).hasDerivWithinAt
            have hp1 : x ^ (c-1)=x ^ c/x:=by rw [Real.rpow_sub hxp, Real.rpow_one]
            have hp2 : x ^ (c-1-1)=x ^ c/x ^ 2:=by
              rw [show c-1-1=c-2 by ring, Real.rpow_sub hxp, Real.rpow_two]
            simp only [mul_one, add_sub_cancel_right, Pi.mul_apply, hp1, hp2]; field_simp [hxp.ne']; ring
          have hanti:=antitoneOn_Icc_hd (f:=fun x => -W x)
            (f':=fun x => -((μ₀*Real.sin (θ x) - θ x*((R x) ^ 2*c*(c-1)/x ^ 2+2*R x*R' x*c/x))*x ^ c))
            (fun x hx => (hWd x hx).neg) (fun x hx => by
              have hxI : x ∈ Ioc 0 s_star:=⟨lt_trans ht hx.1, hx.2.le.trans hss⟩
              have hxp : 0 < x:=hxI.1
              have hsin_lb : θ x/2 ≤ Real.sin (θ x):=by
                have hsg:=Real.sin_gt_sub_cube (hθ_range x hxI).1
                have hθ_pos:=(hθ_range x hxI).1
                have hθ_ub:=(hθ_range x hxI).2
                have hsq_le : (θ x) ^ 2 ≤ 3:=by nlinarith only [hθ_pos, hθ_ub]
                nlinarith only [hsg, hθ_pos, hsq_le]
              have hR_ub:=ih x hxI
              have hR'_ub:=(abs_le.mp (hR'_q x hxI)).2
              have hR'_lb:=(abs_le.mp (hR'_q x hxI)).1
              have h1 : (R x) ^ 2*c*(c-1)/x ^ 2 ≤ μ₀/4:=by
                have hR2 : (R x) ^ 2 ≤ (μ₀/(2*c) ^ 2)*x ^ 2:=by
                  have hsq:=pow_le_pow_left₀ (hR_pos x ⟨hxp, lt_of_le_of_lt hxI.2 hs_lt_ℓ⟩).le hR_ub 2
                  have hpow : (2 : ℝ) ^ (n+2)=2*c:=by dsimp only [c]; ring
                  rw [hpow] at hsq
                  calc _ ≤ _:=hsq
                    _=(μ₀/(2*c) ^ 2)*x ^ 2:=by rw [mul_pow, div_pow, Real.sq_sqrt hμ₀.le]
                rw [div_le_iff₀ (sq_pos_of_pos hxp)]
                have hc2 : c*(c-1) ≤ c ^ 2:=by nlinarith
                calc (R x) ^ 2*c*(c-1) ≤ (μ₀/(2*c) ^ 2)*x ^ 2*c ^ 2:=by
                      rw [mul_assoc]; exact mul_le_mul hR2 hc2 (mul_nonneg hc_pos.le (by linarith only [hc_ge])) (by positivity)
                  _=(μ₀/4)*x ^ 2:=by field_simp [hc_pos.ne']; ring
              have h2 : 2*R x*R' x*c/x ≤ μ₀/4:=by
                have hpow : (2 : ℝ) ^ (n+2)=2*c:=by dsimp only [c]; ring
                rw [hpow] at hR_ub
                rw [div_le_iff₀ hxp]
                calc 2*R x*R' x*c ≤ 2*(√ μ₀/(2*c)*x)*(√ μ₀/4)*c:=by
                      by_cases hnn : 0 ≤ R' x
                      · exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hR_ub two_pos.le) hR'_ub hnn (by positivity)) hc_pos.le
                      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (hR_pos x ⟨hxp, lt_of_le_of_lt hxI.2 hs_lt_ℓ⟩).le) (le_of_not_ge hnn)) hc_pos.le).trans (by positivity)
                  _=(μ₀/4)*x:=by
                      have:=Real.mul_self_sqrt hμ₀.le
                      field_simp [hc_pos.ne']; nlinarith
              have hbr : 0 ≤ μ₀*Real.sin (θ x) - θ x*((R x) ^ 2*c*(c-1)/x ^ 2+2*R x*R' x*c/x):=by
                nlinarith [(hθ_range x hxI).1, hsin_lb, h1, h2, hμ₀]
              have:=mul_nonneg hbr (Real.rpow_nonneg hxp.le c)
              linarith)
          linarith [hanti ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts]
        have hW_lim : Tendsto W (𝓝[>] 0) (𝓝 0):=by
          have h1 : Tendsto (fun s => ((R s) ^ 2*deriv θ s)*s ^ c) (𝓝[>] 0) (𝓝 0):=by
            have hsc : Tendsto (fun s : ℝ => s ^ c) (𝓝[>] 0) (𝓝 0):=by
              have h1:=(Real.continuousAt_rpow_const 0 c (Or.inr hc_pos.le)).tendsto
              rw [Real.zero_rpow hc_pos.ne'] at h1
              exact h1.mono_left nhdsWithin_le_nhds
            simpa [mul_zero] using hJ_lim.mul hsc
          have h2 : Tendsto (fun s => (R s) ^ 2 * θ s*(c*s ^ (c-1))) (𝓝[>] 0) (𝓝 0):=by
            have hsc1 : Tendsto (fun s : ℝ => c*s ^ (c-1)) (𝓝[>] 0) (𝓝 0):=by
              have h1:=(Real.continuousAt_rpow_const 0 (c-1) (Or.inr (by linarith only [hc_ge] : (0 : ℝ) ≤ c-1))).tendsto
              rw [Real.zero_rpow (by linarith only [hc_ge] : c-1 ≠ 0)] at h1
              simpa only [mul_zero] using (h1.mono_left nhdsWithin_le_nhds).const_mul c
            simpa [mul_zero] using (((hR_lim.pow 2).mul hθ_lim).mul hsc1)
          have h12 : Tendsto (fun s => ((R s) ^ 2*deriv θ s)*s ^ c-(R s) ^ 2 * θ s*(c*s ^ (c-1))) (𝓝[>] 0) (𝓝 0):=by
            simpa only [sub_zero] using h1.sub h2
          exact h12.congr fun s => by dsimp only [W]; ring
        have hratio_lb : ∀ s ∈ Ioc 0 s_star, c/s ≤ deriv θ s / θ s:=fun s hs => by
          have hWs : 0 ≤ W s:=le_of_tendsto hW_lim (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun t ht => hW_mono t s ht.1 ht.2.le hs.2)
          have hR2p : 0 < (R s) ^ 2:=sq_pos_of_pos (hR_pos s ⟨hs.1, lt_of_le_of_lt hs.2 hs_lt_ℓ⟩)
          have hbr : 0 ≤ deriv θ s*s ^ c - θ s*(c*s ^ (c-1)):=nonneg_of_mul_nonneg_right hWs hR2p
          rw [show s ^ (c-1)=s ^ c/s by rw [Real.rpow_sub hs.1, Real.rpow_one]] at hbr
          have hsc_p : 0 < s ^ c:=Real.rpow_pos_of_pos hs.1 c
          have hbr' : c/s * θ s ≤ deriv θ s:=by
            have : 0 ≤ (deriv θ s-c/s * θ s)*s ^ c:=by field_simp [hs.1.ne'] at hbr ⊢; linarith
            linarith [nonneg_of_mul_nonneg_left this hsc_p]
          exact (le_div_iff₀ (hθ_range s hs).1).mpr hbr'
        have hθ_ub : ∀ s ∈ Ioc 0 s_star, θ s ≤ (1/4)*(s/s_star) ^ c:=fun s hs => by
          have hanti:=antitoneOn_Icc_hd (f:=fun x => c*Real.log x-Real.log (θ x))
            (f':=fun x => c/x-deriv θ x / θ x) (a:=s) (b:=s_star)
            (fun x hx => by
              have hxp : 0 < x:=lt_of_lt_of_le hs.1 hx.1
              have hxI : x ∈ Ioc 0 s_star:=⟨hxp, hx.2⟩
              exact ((((Real.hasDerivAt_log hxp.ne').const_mul c).sub
                ((Real.hasDerivAt_log (hθ_range x hxI).1.ne').comp x (hθd x ⟨hxp, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩))).congr_deriv
                (by simp only [Function.comp_apply, div_eq_mul_inv]; ring)).hasDerivWithinAt)
            (fun x hx => by linarith [hratio_lb x ⟨lt_trans hs.1 hx.1, hx.2.le⟩])
          have h1:=hanti ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
          have hlog : Real.log (θ s) ≤ Real.log (θ s_star*(s/s_star) ^ c):=by
            rw [Real.log_mul (hθ_range s_star ⟨hs_pos, le_rfl⟩).1.ne' (Real.rpow_pos_of_pos (div_pos hs.1 hs_pos) c).ne',
              Real.log_rpow (div_pos hs.1 hs_pos), Real.log_div hs.1.ne' hs_pos.ne']
            linarith
          have hθs:=(Real.log_le_log_iff (hθ_range s hs).1 (mul_pos (hθ_range s_star ⟨hs_pos, le_rfl⟩).1 (Real.rpow_pos_of_pos (div_pos hs.1 hs_pos) c))).mp hlog
          exact hθs.trans (mul_le_mul_of_nonneg_right (hθ_range s_star ⟨hs_pos, le_rfl⟩).2 (Real.rpow_nonneg (div_pos hs.1 hs_pos).le c))
        intro s hs
        have hdiff : ∀ ε ∈ Ioo 0 s, R s-R ε ≤ √ μ₀/(4*(c+1))*s_star*((s/s_star) ^ (c+1)-(ε / s_star) ^ (c+1)):=fun ε hε => by
          let F : ℝ → ℝ:=fun t => √ μ₀/(4*(c+1))*s_star*(t/s_star) ^ (c+1)
          have hanti:=antitoneOn_Icc_hd (f:=fun t => R t-F t)
            (f':=fun t => R' t-(√ μ₀/4)*(t/s_star) ^ c) (a:=ε) (b:=s)
            (fun t ht => by
              have htp : 0 < t:=lt_of_lt_of_le hε.1 ht.1
              have hFd : HasDerivAt F ((√ μ₀/4)*(t/s_star) ^ c) t:=by
                have hd1:=((hasDerivAt_id t).div_const s_star)
                have hd2:=Real.hasDerivAt_rpow_const (Or.inl (div_pos htp hs_pos).ne') (p:=c+1)
                have hcomp:=(hd2.comp t hd1).const_mul (√ μ₀/(4*(c+1))*s_star)
                refine hcomp.congr_deriv ?_
                simp only [Function.comp_apply, add_sub_cancel_right]
                field_simp [(by linarith : c+1 ≠ 0), hs_pos.ne']
              exact ((hRd t ⟨htp, lt_of_le_of_lt (ht.2.trans hs.2) hs_lt_ℓ⟩).sub hFd).hasDerivWithinAt)
            (fun t ht => by
              have htI : t ∈ Ioc 0 s_star:=⟨lt_trans hε.1 ht.1, ht.2.le.trans hs.2⟩
              have h1:=(abs_le.mp (hR'_le_θ t htI)).2
              have h2:=mul_le_mul_of_nonneg_left (hθ_ub t htI) (Real.sqrt_nonneg μ₀)
              linarith)
          have:=hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le
          dsimp only [F] at this; linarith
        have hl:=(tendsto_const_nhds (x:=R s)).sub hR_lim
        have hr : Tendsto (fun ε => √ μ₀/(4*(c+1))*s_star*((s/s_star) ^ (c+1)-(ε / s_star) ^ (c+1))) (𝓝[>] 0)
            (𝓝 (√ μ₀/(4*(c+1))*s_star*(s/s_star) ^ (c+1))):=by
          have h0 : Tendsto (fun ε : ℝ => (ε / s_star) ^ (c+1)) (𝓝[>] 0) (𝓝 0):=by
            have hcp : (0 : ℝ) ≤ c+1:=by linarith only [hc_pos]
            have h0c : Tendsto (fun ε : ℝ => ε / s_star) (𝓝[>] 0) (𝓝 0):=by
              have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
              simpa only [zero_div, id_eq] using hid.div_const s_star
            have hpow:=(Real.continuousAt_rpow_const 0 (c+1) (Or.inr hcp)).tendsto.comp h0c
            simpa only [Function.comp_def, Real.zero_rpow (by linarith only [hc_pos] : c+1 ≠ 0)] using hpow
          simpa [sub_zero] using (tendsto_const_nhds.sub h0).const_mul (√ μ₀/(4*(c+1))*s_star)
        have hres:=le_of_tendsto_of_tendsto hl hr (eventually_of_mem (Ioo_mem_nhdsGT hs.1) hdiff)
        rw [sub_zero] at hres
        have hratio_le : (s/s_star) ^ (c+1) ≤ s/s_star:=by
          rw [Real.rpow_add (div_pos hs.1 hs_pos), Real.rpow_one]
          exact mul_le_of_le_one_left (div_pos hs.1 hs_pos).le (Real.rpow_le_one (div_pos hs.1 hs_pos).le ((div_le_one hs_pos).mpr hs.2) hc_pos.le)
        calc R s ≤ √ μ₀/(4*(c+1))*s_star*(s/s_star):=hres.trans
              (mul_le_mul_of_nonneg_left hratio_le (by positivity))
          _=√ μ₀/(4*(c+1))*s:=by field_simp [hs_pos.ne']
          _ ≤ √ μ₀/(2 : ℝ) ^ (n+1+2)*s:=by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.sqrt_nonneg μ₀) (by positivity) ?_) hs.1.le
              have : (2 : ℝ) ^ (n+1+2)=4*c:=by dsimp only [c]; ring
              linarith
    have hlim_0 : Tendsto (fun n : ℕ => √ μ₀/(2 : ℝ) ^ (n+2)*s_star) atTop (𝓝 0):=by
      have hgeom : Tendsto (fun n : ℕ => ((1/2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun n : ℕ => √ μ₀/(2 : ℝ) ^ (n+2)*s_star) =
          fun n => (√ μ₀/4*s_star)*(1/2 : ℝ) ^ n:=by
        ext n; rw [one_div_pow, pow_add]; ring
      rw [heq]; simpa [mul_zero] using hgeom.const_mul (√ μ₀/4*s_star)
    have hle0 : R s_star ≤ 0:=ge_of_tendsto hlim_0 (Eventually.of_forall fun n => hind n s_star ⟨hs_pos, le_rfl⟩)
    linarith [hR_pos s_star ⟨hs_pos, hs_lt_ℓ⟩]
  refine ⟨hE_sub_pos, ?_⟩
  set a : ℝ:=√ (2*(E - μ₀))
  have ha_pos : 0 < a:=Real.sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2=2*(E - μ₀):=Real.sq_sqrt (by linarith)
  have hf_lim : Tendsto (fun s => 2*(a ^ 2+2 * μ₀*(1-Real.cos (θ s))-2*lam*(R s) ^ 2)) (𝓝[>] 0) (𝓝 (2*a ^ 2)):=by
    have h1 : Tendsto (fun s => Real.cos (θ s)) (𝓝[>] 0) (𝓝 1):=by
      have hc0 : Tendsto Real.cos (𝓝 0) (𝓝 1):=by simpa only [Real.cos_zero] using (Real.continuous_cos.continuousAt (x:=0)).tendsto
      exact hc0.comp hθ_lim
    have h2 : Tendsto (fun s => (R s) ^ 2) (𝓝[>] 0) (𝓝 0):=by simpa using hR_lim.pow 2
    have hlim:=(((tendsto_const_nhds (x:=a ^ 2)).add (((tendsto_const_nhds (x:=(1 : ℝ))).sub h1).const_mul (2 * μ₀))).sub (h2.const_mul (2*lam))).const_mul 2
    simpa only [sub_self, mul_zero, add_zero, sub_zero] using hlim
  have hR2_dd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt (fun t => 2*R t*R' t)
      (2*(a ^ 2+2 * μ₀*(1-Real.cos (θ s))-2*lam*(R s) ^ 2)) s:=fun s hs => by
    have hd:=((hRd s hs).const_mul 2).mul (hR'd s hs)
    refine hd.congr_deriv ?_
    have he:=hE s hs
    have hkin : (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2=a ^ 2+2 * μ₀*(1-Real.cos (θ s))-lam*(R s) ^ 2:=by
      linarith [ha_sq, he]
    linarith
  have hRR'_0 : Tendsto (fun s => 2*R s*R' s) (𝓝[>] 0) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using hR_lim.const_mul (2*L)) (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (hR_pos s hs)]
        nlinarith [hR'_bd s hs, hR_pos s hs])
  have hRR'_div : Tendsto (fun s => R s*R' s/s) (𝓝[>] 0) (𝓝 (a ^ 2)):=by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η' hη'
    set η : ℝ:=η'/2
    have hη : 0 < η:=by positivity
    have hev:=hf_lim.eventually (Metric.ball_mem_nhds (2*a ^ 2) (by linarith : 0 < 2 * η))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ ℓ, lt_min hδ_pos hℓ, fun s hs hds => ?_⟩
    have hs_pos : 0 < s:=hs
    have hs_lt_δ : s < δ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_left _ _)
    have hs_lt_ℓ : s < ℓ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_right _ _)
    have hsub_bd : ∀ u ∈ Ioo 0 s,
        (2*(a ^ 2 - η))*(s-u) ≤ 2*R s*R' s-2*R u*R' u ∧
        2*R s*R' s-2*R u*R' u ≤ (2*(a ^ 2 + η))*(s-u):=fun u hu => by
      have hlo:=antitoneOn_Icc_hd (f:=fun x => (2*(a ^ 2 - η))*x-2*R x*R' x)
        (f':=fun x => 2*(a ^ 2 - η)-2*(a ^ 2+2 * μ₀*(1-Real.cos (θ x))-2*lam*(R x) ^ 2))
        (fun x hx => ((((hasDerivAt_id x).const_mul _).congr_deriv (mul_one _)).sub (hR2_dd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩)).hasDerivWithinAt)
        (fun x hx => by
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans hu.1 hx.1)]; exact lt_trans hx.2 hs_lt_δ) (lt_trans hu.1 hx.1)
          rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.1])
      have hhi:=antitoneOn_Icc_hd (f:=fun x => 2*R x*R' x-(2*(a ^ 2 + η))*x)
        (f':=fun x => 2*(a ^ 2+2 * μ₀*(1-Real.cos (θ x))-2*lam*(R x) ^ 2)-2*(a ^ 2 + η))
        (fun x hx => ((hR2_dd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩).sub (((hasDerivAt_id x).const_mul _).congr_deriv (mul_one _))).hasDerivWithinAt)
        (fun x hx => by
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans hu.1 hx.1)]; exact lt_trans hx.2 hs_lt_δ) (lt_trans hu.1 hx.1)
          rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.2])
      exact ⟨by linarith [hlo ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le],
             by linarith [hhi ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le]⟩
    have hl_lim:=(tendsto_const_nhds (x:=2*R s*R' s)).sub hRR'_0
    have hlo_s : (2*(a ^ 2 - η))*s ≤ 2*R s*R' s:=by
      simpa using le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul (2*(a ^ 2 - η)))
        hl_lim (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).1)
    have hhi_s : 2*R s*R' s ≤ (2*(a ^ 2 + η))*s:=by
      simpa using le_of_tendsto_of_tendsto hl_lim
        ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul (2*(a ^ 2 + η)))
        (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).2)
    rw [Real.dist_eq, abs_lt]; constructor
    · have:=(le_div_iff₀ hs_pos).mpr (by linarith only [hlo_s] : (a ^ 2 - η)*s ≤ R s*R' s); dsimp only [η] at this; linarith only [this, hη']
    · have:=(div_le_iff₀ hs_pos).mpr (by linarith only [hhi_s] : R s*R' s ≤ (a ^ 2 + η)*s); dsimp only [η] at this; linarith only [this, hη']
  have hR_asy : Tendsto (fun s => R s/s) (𝓝[>] 0) (𝓝 a):=by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set η : ℝ:=min (a ^ 2/2) (a * ε / 2)
    have hη_pos : 0 < η:=lt_min (by positivity) (by positivity)
    have hev:=hRR'_div.eventually (Metric.ball_mem_nhds (a ^ 2) hη_pos)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ ℓ, lt_min hδ_pos hℓ, fun s hs hds => ?_⟩
    have hs_pos : 0 < s:=hs
    have hs_lt_δ : s < δ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_left _ _)
    have hs_lt_ℓ : s < ℓ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_right _ _)
    have hsub_bd : ∀ u ∈ Ioo 0 s,
        (a ^ 2 - η)*(s ^ 2-u ^ 2) ≤ (R s) ^ 2-(R u) ^ 2 ∧
        (R s) ^ 2-(R u) ^ 2 ≤ (a ^ 2 + η)*(s ^ 2-u ^ 2):=fun u hu => by
      have hlo:=antitoneOn_Icc_hd (f:=fun x => (a ^ 2 - η)*x ^ 2-(R x) ^ 2)
        (f':=fun x => 2*(a ^ 2 - η)*x-2*R x*R' x)
        (fun x hx => ((((hasDerivAt_id x).pow 2).const_mul (a ^ 2 - η)).congr_deriv (by norm_num; ring) |>.sub
          (((hRd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩).pow 2).congr_deriv (by norm_num))).hasDerivWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x:=lt_trans hu.1 hx.1
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact lt_trans hx.2 hs_lt_δ) hx_pos
          rw [Real.dist_eq, abs_lt] at hd
          have:=(le_div_iff₀ hx_pos).mp (by linarith only [hd.1] : a ^ 2 - η ≤ R x*R' x/x); linarith only [this])
      have hhi:=antitoneOn_Icc_hd (f:=fun x => (R x) ^ 2-(a ^ 2 + η)*x ^ 2)
        (f':=fun x => 2*R x*R' x-2*(a ^ 2 + η)*x)
        (fun x hx => ((((hRd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩).pow 2).congr_deriv (by norm_num)).sub
          ((((hasDerivAt_id x).pow 2).const_mul (a ^ 2 + η)).congr_deriv (by norm_num; ring))).hasDerivWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x:=lt_trans hu.1 hx.1
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact lt_trans hx.2 hs_lt_δ) hx_pos
          rw [Real.dist_eq, abs_lt] at hd
          have:=(div_le_iff₀ hx_pos).mp (by linarith only [hd.2] : R x*R' x/x ≤ a ^ 2 + η); linarith only [this])
      exact ⟨by linarith [hlo ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le],
             by linarith [hhi ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le]⟩
    have hl_lim : Tendsto (fun u => (R s) ^ 2-(R u) ^ 2) (𝓝[>] 0) (𝓝 ((R s) ^ 2-0)) :=
      tendsto_const_nhds.sub (by simpa using hR_lim.pow 2)
    have hlo2 : (a ^ 2 - η)*s ^ 2 ≤ (R s) ^ 2:=by
      simpa using le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).const_mul (a ^ 2 - η))
        hl_lim (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).1)
    have hhi2 : (R s) ^ 2 ≤ (a ^ 2 + η)*s ^ 2:=by
      simpa using le_of_tendsto_of_tendsto hl_lim
        ((tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).const_mul (a ^ 2 + η))
        (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).2)
    have hq_sq : |(R s/s) ^ 2-a ^ 2| ≤ η:=by
      rw [div_pow, abs_le]; constructor
      · rw [le_sub_iff_add_le]; have:=(le_div_iff₀ (sq_pos_of_pos hs_pos)).mpr hlo2; linarith
      · rw [sub_le_iff_le_add]; have:=(div_le_iff₀ (sq_pos_of_pos hs_pos)).mpr hhi2; linarith
    rw [Real.dist_eq]
    have hsum_gt : a < R s/s+a:=by linarith only [div_pos (hR_pos s ⟨hs_pos, hs_lt_ℓ⟩) hs_pos]
    have hfac : |R s/s-a| * (R s/s+a) = |(R s/s) ^ 2-a ^ 2|:=by
      rw [show (R s/s) ^ 2-a ^ 2=(R s/s-a)*(R s/s+a) by ring, abs_mul,
        abs_of_pos (lt_trans ha_pos hsum_gt)]
    have hcalc : |R s/s-a| * a < ε * a:=calc
      |R s/s-a| * a ≤ |R s/s-a| * (R s/s+a):=mul_le_mul_of_nonneg_left hsum_gt.le (abs_nonneg _)
      _ = |(R s/s) ^ 2-a ^ 2|:=hfac
      _ ≤ η:=hq_sq
      _ ≤ a * ε / 2:=min_le_right _ _
      _ < ε * a:=by linarith only [mul_pos ha_pos hε]
    exact lt_of_mul_lt_mul_right hcalc ha_pos.le
  have hR'_asy : Tendsto R' (𝓝[>] 0) (𝓝 a):=by
    have hquot : Tendsto (fun s => (R s*R' s/s)/(R s/s)) (𝓝[>] 0) (𝓝 (a ^ 2/a)) :=
      hRR'_div.div hR_asy ha_pos.ne'
    have hdiv_a : a ^ 2/a=a:=by rw [sq, mul_div_cancel_right₀ _ ha_pos.ne']
    rw [hdiv_a] at hquot
    refine hquot.congr' (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => ?_)
    field_simp [(hR_pos s hs).ne', hs.1.ne']
  exact ⟨hR_asy, hR'_asy⟩
end DShapeAsy
section ConvexPolar
lemma exists_angle_lift_C1_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {x y x' y' : ℝ → ℝ}
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hx'c : ContinuousOn x' (Ioo a b))
    (hy'c : ContinuousOn y' (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, (x t) ^ 2+(y t) ^ 2=1) :
    ∃ θ : ℝ → ℝ,
      (∀ t ∈ Ioo a b, HasDerivAt θ (x t*y' t-y t*x' t) t) ∧
      (∀ t ∈ Ioo a b, x t=Real.cos (θ t) ∧ y t=Real.sin (θ t)):=by
  let ω : ℝ → ℝ:=fun t => x t*y' t-y t*x' t
  have hxc : ContinuousOn x (Ioo a b):=fun t ht => (hxd t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Ioo a b):=fun t ht => (hyd t ht).continuousAt.continuousWithinAt
  have hωc : ContinuousOn ω (Ioo a b):=(hxc.mul hy'c).sub (hyc.mul hx'c)
  let z₀ : ℂ:=⟨x t₀, y t₀⟩
  have hz₀_n : ‖z₀‖=1:=by
    have hsq : ‖z₀‖ ^ 2=1:=by
      rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z₀, sq] using hunit t₀ ht₀
    nlinarith [norm_nonneg z₀]
  let θ₀ : ℝ:=Complex.arg z₀
  have hθ₀ : x t₀=Real.cos θ₀ ∧ y t₀=Real.sin θ₀:=by
    have h:=Complex.norm_mul_cos_arg z₀
    have h2:=Complex.norm_mul_sin_arg z₀
    rw [hz₀_n, one_mul] at h h2
    exact ⟨h.symm, h2.symm⟩
  let θ : ℝ → ℝ:=fun t => θ₀ + ∫ s in t₀..t, ω s
  have hθd : ∀ t ∈ Ioo a b, HasDerivAt θ (ω t) t:=fun t ht => by
    have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Ioo a b:=fun s hs =>
      ⟨lt_of_lt_of_le (lt_min ht₀.1 ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₀.2 ht.2)⟩
    have hInt : IntervalIntegrable ω volume t₀ t :=
      (hωc.mono (by rw [uIcc]; exact hsub)).intervalIntegrable
    have hcontAt : ContinuousAt ω t:=hωc.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hsm : StronglyMeasurableAtFilter ω (𝓝 t) volume:=by
      have:=hωc.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Ioo t
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)] at this
    have hprim:=integral_hasDerivAt_right hInt hsm hcontAt
    exact ((hasDerivAt_const t θ₀).add hprim).congr_deriv (zero_add _)
  let f : ℝ → ℝ:=fun t => x t*Real.cos (θ t)+y t*Real.sin (θ t)
  let g : ℝ → ℝ:=fun t => y t*Real.cos (θ t)-x t*Real.sin (θ t)
  have hxy_orth : ∀ t ∈ Ioo a b, x t*x' t+y t*y' t=0:=fun t ht => by
    have hd : HasDerivAt (fun s => (x s) ^ 2+(y s) ^ 2) (2*(x t*x' t+y t*y' t)) t :=
      (((hxd t ht).pow 2).add ((hyd t ht).pow 2)).congr_deriv (by ring)
    have hz:=hd.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hunit s hs))
    linarith
  have hfd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t:=fun t ht => by
    refine (((hxd t ht).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t ht))).add
      ((hyd t ht).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t ht)))).congr_deriv ?_
    dsimp only [ω]
    have hu:=hunit t ht; have ho:=hxy_orth t ht
    set ωt : ℝ:=x t*y' t-y t*x' t
    have h1 : x' t = -ωt*y t:=by dsimp only [ωt]; linear_combination -x' t*hu+x t*ho
    have h2 : y' t = ωt*x t:=by dsimp only [ωt]; linear_combination -y' t*hu+y t*ho
    dsimp only [Function.comp_apply]; rw [h1, h2]; ring
  have hgd : ∀ t ∈ Ioo a b, HasDerivAt g 0 t:=fun t ht => by
    refine (((hyd t ht).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t ht))).sub
      ((hxd t ht).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t ht)))).congr_deriv ?_
    dsimp only [ω]
    have hu:=hunit t ht; have ho:=hxy_orth t ht
    set ωt : ℝ:=x t*y' t-y t*x' t
    have h1 : x' t = -ωt*y t:=by dsimp only [ωt]; linear_combination -x' t*hu+x t*ho
    have h2 : y' t = ωt*x t:=by dsimp only [ωt]; linear_combination -y' t*hu+y t*ho
    dsimp only [Function.comp_apply]; rw [h1, h2]; ring
  have hf_eq : ∀ t ∈ Ioo a b, f t=1:=fun t ht => by
    have hc:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hfd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hfd s hs).deriv) ht ht₀
    have h0 : f t₀=1:=by dsimp only [f]; dsimp only [θ]; simp only [integral_same, add_zero]; rw [← hθ₀.1, ← hθ₀.2]; nlinarith [hunit t₀ ht₀]
    rw [hc, h0]
  have hg_eq : ∀ t ∈ Ioo a b, g t=0:=fun t ht => by
    have hc:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hgd s hs).deriv) ht ht₀
    have h0 : g t₀=0:=by dsimp only [g]; dsimp only [θ]; simp only [integral_same, add_zero]; rw [← hθ₀.1, ← hθ₀.2]; ring
    rw [hc, h0]
  refine ⟨θ, hθd, fun t ht => ?_⟩
  have hf1:=hf_eq t ht; have hg0:=hg_eq t ht
  dsimp only [f, g] at hf1 hg0
  have hcs:=Real.cos_sq_add_sin_sq (θ t)
  have he1 : x t-Real.cos (θ t)=0:=by
    have hsq : (x t-Real.cos (θ t)) ^ 2+(y t-Real.sin (θ t)) ^ 2=0:=by
      nlinarith [hunit t ht, hcs, hf1]
    nlinarith [sq_nonneg (x t-Real.cos (θ t)), sq_nonneg (y t-Real.sin (θ t)), hsq]
  have he2 : y t-Real.sin (θ t)=0:=by
    have hsq : (x t-Real.cos (θ t)) ^ 2+(y t-Real.sin (θ t)) ^ 2=0:=by
      nlinarith [hunit t ht, hcs, hf1]
    nlinarith [sq_nonneg (x t-Real.cos (θ t)), sq_nonneg (y t-Real.sin (θ t)), hsq]
  exact ⟨sub_eq_zero.mp he1, sub_eq_zero.mp he2⟩
lemma strictMonoOrAnti_of_continuousOn_injOn {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hc : ContinuousOn f S) (hinj : Set.InjOn f S) :
    StrictMonoOn f S ∨ StrictAntiOn f S:=by
  have hno_mid : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a < b → b < c →
      (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a):=by
    intro a b c ha hb hc' hab hbc
    have hne1 : f a ≠ f b:=fun h => hab.ne (hinj ha hb h)
    have hne2 : f b ≠ f c:=fun h => hbc.ne (hinj hb hc' h)
    have hne3 : f a ≠ f c:=fun h => (hab.trans hbc).ne (hinj ha hc' h)
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      rcases lt_or_gt_of_ne hne3 with h3 | h3
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc hab.le (hc.mono (hS.ordConnected.out ha hb)) ⟨h3.le, h2.le⟩
        have : t=c:=hinj (hS.ordConnected.out ha hb ht) hc' hft
        linarith [ht.2]
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc' hbc.le (hc.mono (hS.ordConnected.out hb hc')) ⟨h3.le, h1.le⟩
        have : t=a:=hinj (hS.ordConnected.out hb hc' ht) ha hft
        linarith [ht.1]
    · exfalso
      rcases lt_or_gt_of_ne hne3 with h3 | h3
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc hbc.le (hc.mono (hS.ordConnected.out hb hc')) ⟨h1.le, h3.le⟩
        have : t=a:=hinj (hS.ordConnected.out hb hc' ht) ha hft
        linarith [ht.1]
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc' hab.le (hc.mono (hS.ordConnected.out ha hb)) ⟨h2.le, h3.le⟩
        have : t=c:=hinj (hS.ordConnected.out ha hb ht) hc' hft
        linarith [ht.2]
    · exact Or.inr ⟨h2, h1⟩
  by_cases hex : ∃ a b, a ∈ S ∧ b ∈ S ∧ a < b
  · obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩:=hex
    have hcomp : ∀ x y z w, x ∈ S → y ∈ S → z ∈ S → w ∈ S → x < y → z < w → (f x < f y ↔ f z < f w):=by
      have hsame_l : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < q → q < r → (f p < f q ↔ f q < f r):=fun p q r hp hq hr h1 h2 => by
        rcases hno_mid p q r hp hq hr h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> intro _ <;> linarith
      have hsame_a : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < q → p < r → (f p < f q ↔ f p < f r):=fun p q r hp hq hr h1 h2 => by
        rcases lt_trichotomy q r with hqr | rfl | hrq
        · have h:=hsame_l p q r hp hq hr h1 hqr
          constructor <;> intro hi
          · exact hi.trans (h.mp hi)
          · by_contra hn; push_neg at hn
            have hqp : f q < f p:=lt_of_le_of_ne hn (fun heq => h1.ne' (hinj hq hp heq))
            have hrq : f r < f q:=by
              rcases hno_mid p q r hp hq hr h1 hqr with ⟨h', _⟩ | ⟨h', _⟩
              · linarith
              · exact h'
            linarith
        · exact Iff.rfl
        · have h:=hsame_l p r q hp hr hq h2 hrq
          constructor <;> intro hi
          · by_contra hn; push_neg at hn
            have hlt : f r < f p:=lt_of_le_of_ne hn (fun heq => h2.ne' (hinj hr hp heq))
            have : f q < f r:=by linarith [(hno_mid p r q hp hr hq h2 hrq).resolve_left (fun ⟨h', _⟩ => by linarith)]
            linarith
          · exact hi.trans (h.mp hi)
      intro x y z w hx hy hz hw hxy hzw
      let hi:=max y w
      have hhi : hi ∈ S:=by dsimp only [hi]; rcases max_choice y w with h | h <;> rwa [h]
      have h1 : f x < f y ↔ f x < f hi:=by
        dsimp only [hi]; rcases max_choice y w with h | h
        · rw [h]
        · rw [h]; exact hsame_a x y w hx hy hw hxy (lt_of_lt_of_le hxy (h ▸ le_max_left y w))
      have h2 : f z < f w ↔ f z < f hi:=by
        dsimp only [hi]; rcases max_choice y w with h | h
        · rw [h]; exact hsame_a z w y hz hw hy hzw (lt_of_lt_of_le hzw (h ▸ le_max_right y w))
        · rw [h]
      have hsame_r : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < r → q < r → (f p < f r ↔ f q < f r):=fun p q r hp hq hr h1 h2 => by
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · have h:=hsame_l p q r hp hq hr hpq h2
          constructor <;> intro hh
          · rcases hno_mid p q r hp hq hr hpq h2 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hb; linarith]
          · exact (h.mpr hh).trans hh
        · exact Iff.rfl
        · have h:=hsame_l q p r hq hp hr hqp h1
          constructor <;> intro hh
          · exact (h.mpr hh).trans hh
          · rcases hno_mid q p r hq hp hr hqp h1 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hb; linarith]
      rw [h1, h2]
      exact hsame_r x z hi hx hz hhi (lt_of_lt_of_le hxy (le_max_left y w)) (lt_of_lt_of_le hzw (le_max_right y w))
    rcases lt_or_gt_of_ne (fun h => hab₀.ne (hinj ha₀ hb₀ h)) with hinc | hdec
    · exact Or.inl fun x hx y hy hxy => (hcomp x y a₀ b₀ hx hy ha₀ hb₀ hxy hab₀).mpr hinc
    · exact Or.inr fun x hx y hy hxy => lt_of_le_of_ne
        (not_lt.mp fun h => not_lt.mpr hdec.le ((hcomp x y a₀ b₀ hx hy ha₀ hb₀ hxy hab₀).mp h))
        (fun h => hxy.ne' (hinj hy hx h))
  · push_neg at hex
    exact Or.inl fun x hx y hy hxy => absurd hxy (not_lt_of_ge (hex x y hx hy))
lemma eq_add_int_mul_two_pi_of_cos_sin {a b : ℝ}
    (hc : Real.cos a=Real.cos b) (hs : Real.sin a=Real.sin b) :
    ∃ k : ℤ, a=b+(k : ℝ)*(2*π):=by
  have hsub : Real.cos (a-b)=1:=by rw [Real.cos_sub, hc, hs]; linarith [Real.cos_sq_add_sin_sq b]
  rw [Real.cos_eq_one_iff] at hsub
  obtain ⟨k, hk⟩:=hsub
  exact ⟨k, by linarith⟩
end ConvexPolar
section ConvexPolarB
set_option maxHeartbeats 1200000 in
lemma convex_polar_caseB {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL_gt : π < L) (hL_le : L ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo 0 L, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 L, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hzero : ∀ s ∈ Icc L (2*π), ψs.eval s=0)
    (hψ0 : ψs.eval 0=0)
    {e₁ e₂₀ : EuclideanSpace ℝ (Fin m)} {μ₀ : ℝ}
    (he₁ : ‖e₁‖=1) (he₂₀ : ‖e₂₀‖=1) (h12₀ : inner ℝ e₁ e₂₀=0)
    (hμ₀_pos : 0 < μ₀) (hμ_eq : μ = μ₀ • e₁)
    (hplan : ∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂₀ (ψs.eval s) • e₂₀)
    (hplan' : ∀ s ∈ Ioo 0 L, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂₀ (ψ' s) • e₂₀)
    (hmean_B : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=(-(2*π-L)) • e₁)
    (hmass_B : ∫ s in (0 : ℝ)..L, ‖ψs.eval s‖ ^ 2=1)
    (henergy_B : ∫ s in (0 : ℝ)..L, ‖ψ' s‖ ^ 2 = ψs.energy) :
    ∃ (e₂ : EuclideanSpace ℝ (Fin m)) (R R' θ : ℝ → ℝ) (E : ℝ),
      ‖e₂‖=1 ∧ inner ℝ e₁ e₂=0 ∧
      (∀ s ∈ Ioo 0 L, 0 < R s) ∧
      Tendsto R (𝓝[>] 0) (𝓝 0) ∧
      Tendsto R (𝓝[<] L) (𝓝 0) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt R (R' s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ s) ^ 2 - ψs.energy*R s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt θ (deriv θ s) s) ∧
      (∀ s ∈ Ioo 0 L, 0 < deriv θ s) ∧
      Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto θ (𝓝[<] L) (𝓝 (2*π)) ∧
      ContinuousOn (deriv θ) (Ioo 0 L) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s) ∧
      (∀ s ∈ Ioo 0 L, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) +
        (ψs.energy/2)*(R s) ^ 2 + μ₀*Real.cos (θ s)=E) ∧
      (∫ s in (0 : ℝ)..L, Real.cos (θ s) = -(2*π-L)) ∧
      (∫ s in (0 : ℝ)..L, Real.sin (θ s)=0) ∧
      (∫ s in (0 : ℝ)..L, (R s) ^ 2=1) ∧
      (∫ s in (0 : ℝ)..L, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) = ψs.energy):=by
  have h2pi:=Real.two_pi_pos
  have hL_pos : 0 < L:=lt_trans Real.pi_pos hL_gt
  have ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
  have hu_int : IntervalIntegrable u volume 0 (2*π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
  have hu_eq_e1_out : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), u s=e₁:=by
    have hL_int : ∫ s in (0 : ℝ)..L, u s=(-(2*π-L)) • e₁:=by
      rw [← hmean_B, integral_of_le hL_pos.le, integral_of_le hL_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hL_le)) le_rfl) husgn,
        ae_restrict_mem measurableSet_Ioo] with s hs hsm
      exact hs (hnz s hsm)
    have htail_int : ∫ s in L..2*π, u s=(2*π-L) • e₁:=by
      have hadj:=integral_add_adjacent_intervals
        (hu_int.mono_set (by rw [uIcc_of_le hL_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hL_le))
        (hu_int.mono_set (by rw [uIcc_of_le hL_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hL_pos.le))
      rw [huint, hL_int] at hadj
      have hneg:=eq_neg_of_add_eq_zero_right hadj
      rw [hneg, ← neg_smul, neg_neg]
    have htail_L1 : IntegrableOn u (Ioc L (2*π)) :=
      IntegrableOn.mono_set ((MemLp.of_bound hum 1 hubd).integrable one_le_two) (Ioc_subset_Ioc_left hL_pos.le)
    have hbd_tail : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), ‖u s‖ ≤ 1 :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hL_pos.le) le_rfl) hubd
    have hdiff_int : IntegrableOn (fun s => 1-inner ℝ e₁ (u s)) (Ioc L (2*π)) :=
      (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne)).sub
        ((innerSL ℝ e₁).integrable_comp htail_L1)
    have hnn : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), 0 ≤ 1-inner ℝ e₁ (u s) :=
      hbd_tail.mono fun s hb => by
        have hle : inner ℝ e₁ (u s) ≤ 1:=(real_inner_le_norm e₁ (u s)).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg e₁)).trans_eq (by rw [he₁, one_mul]))
        linarith only [hle]
    have hzero_int : ∫ s in Ioc L (2*π), (1-inner ℝ e₁ (u s))=0:=by
      rw [MeasureTheory.integral_sub (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne))
            (by simpa [innerSL_apply_apply] using (innerSL ℝ e₁).integrable_comp htail_L1),
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hL_le]
      have hclm : ∫ s in Ioc L (2*π), inner ℝ e₁ (u s)=inner ℝ e₁ (∫ s in Ioc L (2*π), u s) :=
        (innerSL ℝ e₁).integral_comp_comm htail_L1
      rw [hclm, ← integral_of_le hL_le, htail_int, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, sub_self]
    have hae0:=(MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hdiff_int).mp hzero_int
    filter_upwards [hae0, hbd_tail] with s hs hb
    have hin1 : inner ℝ e₁ (u s)=1:=by change 1-inner ℝ e₁ (u s)=0 at hs; linarith only [hs]
    have hsq : ‖u s-e₁‖ ^ 2 ≤ 0:=by
      rw [norm_sub_sq_real, he₁, one_pow, show inner ℝ (u s) e₁=inner ℝ e₁ (u s) from real_inner_comm e₁ (u s), hin1]
      nlinarith [norm_nonneg (u s), hb]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u s-e₁)]))
  classical
  let uB0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo 0 L then H1Per.signVec (ψs.eval s) else e₁
  let uB : ℝ → EuclideanSpace ℝ (Fin m):=perWrap uB0
  have huB_ae : uB =ᵐ[volume.restrict (Ioc 0 (2*π))] u:=by
    have h1 : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)), uB0 s=u s:=by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hL_le)) le_rfl) husgn,
        ae_restrict_mem measurableSet_Ioo] with s hs hsm
      dsimp only [uB0]; rw [if_pos hsm]; exact (hs (hnz s hsm)).symm
    have h2 : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), uB0 s=u s:=by
      filter_upwards [hu_eq_e1_out, ae_restrict_mem measurableSet_Ioc] with s hs hsm
      dsimp only [uB0]; rw [if_neg (fun h => not_lt_of_ge hsm.1.le h.2)]; exact hs.symm
    have hu_split : uB0 =ᵐ[volume.restrict (Ioc 0 (2*π))] u:=by
      have heq : Ioc (0 : ℝ) (2*π)=Ioc 0 L ∪ Ioc L (2*π):=(Ioc_union_Ioc_eq_Ioc hL_pos.le hL_le).symm
      rw [heq, EventuallyEq, ae_restrict_union_iff]; exact ⟨h1, h2⟩
    exact (perWrap_ae_eq uB0).trans hu_split
  have huB_norm : ∀ s, ‖uB s‖ ≤ 1:=fun s => by
    dsimp only [uB, perWrap, uB0]
    split_ifs
    · exact H1Per.signVec_norm_le_one _
    · exact he₁.le
  have huB_per : Function.Periodic uB (2*π):=perWrap_periodic uB0
  have huB_int_0 : ∫ s in (0 : ℝ)..2*π, uB s=0:=by
    rw [integral_of_le h2pi.le, MeasureTheory.integral_congr_ae huB_ae,
      ← integral_of_le h2pi.le, huint]
  have huB_int_Icc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2*π → IntervalIntegrable uB volume a b:=fun a b ha hab hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (IntegrableOn.mono_set (show IntegrableOn uB (Ioc 0 (2*π)) volume from Integrable.congr ((MemLp.of_bound hum 1 hubd).integrable one_le_two) huB_ae.symm) (Ioc_subset_Ioc ha hb))
  have huB_cont_Ioo : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Ioo 0 L):=fun s hs => by
    have hne:=hnz s hs
    exact (((ψs.eval_continuous.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψs.eval_continuous.continuousAt).congr
      ((ψs.eval_continuous.continuousAt.eventually_ne hne).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm)).continuousWithinAt
  have huB_eq_Ioo : ∀ s ∈ Ioo 0 L, uB s=H1Per.signVec (ψs.eval s):=fun s hs => by
    dsimp only [uB]; rw [perWrap_eq_on_Ico uB0 ⟨hs.1.le, hs.2.trans_le hL_le⟩]; dsimp only [uB0]; rw [if_pos hs]
  let Γ : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∫ t in (0 : ℝ)..s, uB t
  have hΓ_0 : Γ 0=0:=integral_same
  have hΓ_2pi : Γ (2*π)=0:=huB_int_0
  have hΓ_on_tail : ∀ s ∈ Icc L (2*π), Γ s=(s-2*π) • e₁:=fun s hs => by
    have h1:=integral_add_adjacent_intervals
      (huB_int_Icc 0 s (le_rfl) (hL_pos.le.trans hs.1) hs.2)
      (huB_int_Icc s (2*π) (hL_pos.le.trans hs.1) hs.2 le_rfl)
    have htail : ∫ t in s..2*π, uB t=(2*π-s) • e₁:=by
      rw [integral_of_le hs.2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo s (2*π), uB t = ∫ _ in Ioo s (2*π), e₁ :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          dsimp only [uB]
          rw [perWrap_eq_on_Ico uB0 ⟨(hL_pos.le.trans hs.1).trans ht.1.le, ht.2⟩]
          dsimp only [uB0]; rw [if_neg (fun h => not_lt_of_ge (hs.1.trans ht.1.le) h.2)]
      rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hs.2]
    rw [htail, huB_int_0] at h1
    change ∫ t in (0 : ℝ)..s, uB t=_
    have:=eq_neg_of_add_eq_zero_left h1
    rw [this, ← neg_smul]; congr 1; ring
  have hΓ_L : Γ L=(-(2*π-L)) • e₁:=by
    have:=hΓ_on_tail L ⟨le_rfl, hL_le⟩; rw [this]; congr 1; ring
  have hΓ_d : ∀ s ∈ Ioo 0 L, HasDerivAt Γ (H1Per.signVec (ψs.eval s)) s:=fun s hs => by
    have hInt : IntervalIntegrable uB volume 0 s:=huB_int_Icc 0 s le_rfl hs.1.le (hs.2.le.trans hL_le)
    have hcontAt : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=huB_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hs)
    have hev : uB =ᶠ[𝓝 s] fun t => H1Per.signVec (ψs.eval t) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => huB_eq_Ioo t ht
    have hsm0 : StronglyMeasurableAtFilter (fun t => H1Per.signVec (ψs.eval t)) (𝓝 s) volume:=by
      have h1:=huB_cont_Ioo.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) isOpen_Ioo.measurableSet s
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hs)] at h1
    have hsmB : StronglyMeasurableAtFilter uB (𝓝 s) volume:=by
      obtain ⟨U, hU, hsmU⟩:=hsm0
      refine ⟨U ∩ Ioo 0 L, Filter.inter_mem hU (isOpen_Ioo.mem_nhds hs), ?_⟩
      refine (hsmU.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).congr ?_
      exact (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
          ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun t ht => (huB_eq_Ioo t ht).symm))
    exact (integral_hasDerivAt_right hInt hsmB (hcontAt.congr hev.symm)).congr_deriv (huB_eq_Ioo s hs)
  have hΓ_cont : ContinuousOn Γ (Icc 0 (2*π)):=by
    have hL1 : IntegrableOn uB (uIcc 0 (2*π)) volume:=by
      rw [uIcc_of_le h2pi.le]
      exact IntegrableOn.congr_set_ae (((MemLp.of_bound hum 1 hubd).integrable one_le_two).congr huB_ae.symm) Ioc_ae_eq_Icc.symm
    have:=continuousOn_primitive_interval (μ:=volume) hL1
    rwa [uIcc_of_le h2pi.le] at this
  let R : ℝ → ℝ:=fun s => ‖ψs.eval s‖
  let R' : ℝ → ℝ:=fun s => inner ℝ (ψs.eval s) (ψ' s)/R s
  have hR_pos : ∀ s ∈ Ioo 0 L, 0 < R s:=fun s hs => norm_pos_iff.mpr (hnz s hs)
  have hRd : ∀ s ∈ Ioo 0 L, HasDerivAt R (R' s) s:=fun s hs => by
    have hsq : HasDerivAt (fun t => ‖ψs.eval t‖ ^ 2) (2*inner ℝ (ψs.eval s) (ψ' s)) s:=by
      have heq : (fun t => ‖ψs.eval t‖ ^ 2)=fun t => inner ℝ (ψs.eval t) (ψs.eval t):=by
        ext t; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
    have heq : R=fun t => √ (‖ψs.eval t‖ ^ 2):=by ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]; exact (hsq.sqrt (pow_ne_zero 2 (hR_pos s hs).ne')).congr_deriv (by
      dsimp only [R', R]; rw [Real.sqrt_sq (norm_nonneg _)]; field_simp [(hR_pos s hs).ne'])
  have hR_lim0 : Tendsto R (𝓝[>] 0) (𝓝 0):=by
    have h1:=(ψs.eval_continuous.norm.continuousAt (x:=0)).tendsto
    rw [hψ0, norm_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hR_limL : Tendsto R (𝓝[<] L) (𝓝 0):=by
    have h1:=(ψs.eval_continuous.norm.continuousAt (x:=L)).tendsto
    rw [hzero L ⟨le_rfl, hL_le⟩, norm_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have build_polar_B : ∀ (e₂ : EuclideanSpace ℝ (Fin m)), ‖e₂‖=1 → inner ℝ e₁ e₂=0 →
      (∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂ (ψs.eval s) • e₂) →
      (∀ s ∈ Ioo 0 L, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂ (ψ' s) • e₂) →
      ∃ θ : ℝ → ℝ,
        (∀ s ∈ Ioo 0 L, HasDerivAt θ (deriv θ s) s) ∧
        (∀ s ∈ Ioo 0 L, deriv θ s=(inner ℝ e₁ (ψs.eval s)*inner ℝ e₂ (ψ' s) -
          inner ℝ e₂ (ψs.eval s)*inner ℝ e₁ (ψ' s))/(R s) ^ 2) ∧
        ContinuousOn (deriv θ) (Ioo 0 L) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s) ∧
        (∀ s ∈ Ioo 0 L, inner ℝ e₁ (ψs.eval s)=R s*Real.cos (θ s) ∧
          inner ℝ e₂ (ψs.eval s)=R s*Real.sin (θ s)) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ s) ^ 2 - ψs.energy*R s) s) ∧
        (∀ s ∈ Ioo 0 L, (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2=‖ψ' s‖ ^ 2):=by
    intro e₂ he₂ h12 hp hp'
    let ψ₁ : ℝ → ℝ:=fun s => inner ℝ e₁ (ψs.eval s)
    let ψ₂ : ℝ → ℝ:=fun s => inner ℝ e₂ (ψs.eval s)
    let ψ₁' : ℝ → ℝ:=fun s => inner ℝ e₁ (ψ' s)
    let ψ₂' : ℝ → ℝ:=fun s => inner ℝ e₂ (ψ' s)
    have h11 : inner ℝ e₁ e₁=1:=by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h22 : inner ℝ e₂ e₂=1:=by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
    have hR_sq : ∀ s ∈ Ioo 0 L, (ψ₁ s) ^ 2+(ψ₂ s) ^ 2=(R s) ^ 2:=fun s hs => by
      dsimp only [R]; rw [← real_inner_self_eq_norm_sq, hp s hs]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h11, h22, h12, h21]; dsimp only [ψ₁, ψ₂]; ring
    have hψ'_sq : ∀ s ∈ Ioo 0 L, (ψ₁' s) ^ 2+(ψ₂' s) ^ 2=‖ψ' s‖ ^ 2:=fun s hs => by
      rw [← real_inner_self_eq_norm_sq, hp' s hs]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h11, h22, h12, h21]; dsimp only [ψ₁', ψ₂']; ring
    have hψ₁_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₁ (ψ₁' s) s:=fun s hs => by
      simpa [inner_zero_left] using (hasDerivAt_const s e₁).inner ℝ (hd1 s hs)
    have hψ₂_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₂ (ψ₂' s) s:=fun s hs => by
      simpa [inner_zero_left] using (hasDerivAt_const s e₂).inner ℝ (hd1 s hs)
    have hψ₁'_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₁' (-ψs.energy * ψ₁ s - μ₀*(ψ₂ s) ^ 2/(R s) ^ 3) s:=fun s hs => by
      have hd:=(hasDerivAt_const s e₁).inner ℝ (hd2 s hs)
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
      dsimp only [forceTerm]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, H1Per.signVec_of_ne_zero (hnz s hs),
        real_inner_smul_right, hμ_eq, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
      have hne:=(hR_pos s hs).ne'
      have hsq:=hR_sq s hs
      have h1e : inner ℝ (ψs.eval s) e₁ = ψ₁ s:=real_inner_comm _ _
      rw [real_inner_smul_left, h1e]
      dsimp only [R, ψ₁, ψ₂] at hne hsq ⊢; field_simp [hne]
      linear_combination μ₀*hsq
    have hψ₂'_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₂' (-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/(R s) ^ 3) s:=fun s hs => by
      have hd:=(hasDerivAt_const s e₂).inner ℝ (hd2 s hs)
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
      dsimp only [forceTerm]
      have h1e : inner ℝ (ψs.eval s) e₁ = ψ₁ s:=real_inner_comm _ _
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, H1Per.signVec_of_ne_zero (hnz s hs),
        real_inner_smul_right, hμ_eq, real_inner_smul_right, real_inner_smul_right,
        h21, mul_zero, zero_sub, real_inner_smul_left, h1e]
      have hne:=(hR_pos s hs).ne'
      dsimp only [ψ₁, ψ₂, R]; field_simp [hne]; ring
    let x : ℝ → ℝ:=fun s => ψ₁ s/R s
    let y : ℝ → ℝ:=fun s => ψ₂ s/R s
    let x' : ℝ → ℝ:=fun s => (ψ₁' s*R s - ψ₁ s*R' s)/(R s) ^ 2
    let y' : ℝ → ℝ:=fun s => (ψ₂' s*R s - ψ₂ s*R' s)/(R s) ^ 2
    have hxd : ∀ s ∈ Ioo 0 L, HasDerivAt x (x' s) s:=fun s hs => (hψ₁_d s hs).div (hRd s hs) (hR_pos s hs).ne'
    have hyd : ∀ s ∈ Ioo 0 L, HasDerivAt y (y' s) s:=fun s hs => (hψ₂_d s hs).div (hRd s hs) (hR_pos s hs).ne'
    have hR'c : ContinuousOn R' (Ioo 0 L):=fun s hs => by
      have h1 : ContinuousAt ψs.eval s:=(hd1 s hs).continuousAt
      have h2 : ContinuousAt ψ' s:=(hd2 s hs).continuousAt
      exact ((h1.inner h2).div h1.norm (hR_pos s hs).ne').continuousWithinAt
    have hRc : ContinuousOn R (Ioo 0 L):=fun s hs => (hRd s hs).continuousAt.continuousWithinAt
    have hψ₁c : ContinuousOn ψ₁ (Ioo 0 L):=fun s hs => (hψ₁_d s hs).continuousAt.continuousWithinAt
    have hψ₂c : ContinuousOn ψ₂ (Ioo 0 L):=fun s hs => (hψ₂_d s hs).continuousAt.continuousWithinAt
    have hψ₁'c : ContinuousOn ψ₁' (Ioo 0 L):=fun s hs => (hψ₁'_d s hs).continuousAt.continuousWithinAt
    have hψ₂'c : ContinuousOn ψ₂' (Ioo 0 L):=fun s hs => (hψ₂'_d s hs).continuousAt.continuousWithinAt
    have hx'c : ContinuousOn x' (Ioo 0 L) :=
      ((hψ₁'c.mul hRc).sub (hψ₁c.mul hR'c)).div (hRc.pow 2) (fun s hs => pow_ne_zero 2 (hR_pos s hs).ne')
    have hy'c : ContinuousOn y' (Ioo 0 L) :=
      ((hψ₂'c.mul hRc).sub (hψ₂c.mul hR'c)).div (hRc.pow 2) (fun s hs => pow_ne_zero 2 (hR_pos s hs).ne')
    have hunit : ∀ s ∈ Ioo 0 L, (x s) ^ 2+(y s) ^ 2=1:=fun s hs => by
      dsimp only [x, y]; rw [div_pow, div_pow, ← add_div, hR_sq s hs, div_self (pow_ne_zero 2 (hR_pos s hs).ne')]
    obtain ⟨θ, hθ_raw, hxy_cs⟩:=exists_angle_lift_C1_Ioo (t₀:=L/2) ⟨by linarith, by linarith⟩ hxd hyd hx'c hy'c hunit
    have hω_eq : ∀ s ∈ Ioo 0 L, x s*y' s-y s*x' s=(ψ₁ s * ψ₂' s - ψ₂ s * ψ₁' s)/(R s) ^ 2:=fun s hs => by
      dsimp only [x, y, x', y']; field_simp [(hR_pos s hs).ne']; ring
    have hθd : ∀ s ∈ Ioo 0 L, HasDerivAt θ ((ψ₁ s * ψ₂' s - ψ₂ s * ψ₁' s)/(R s) ^ 2) s:=fun s hs =>
      (hθ_raw s hs).congr_deriv (hω_eq s hs)
    have hθ_deriv : ∀ s ∈ Ioo 0 L, deriv θ s=(ψ₁ s * ψ₂' s - ψ₂ s * ψ₁' s)/(R s) ^ 2:=fun s hs => (hθd s hs).deriv
    have hpol : ∀ s ∈ Ioo 0 L, ψ₁ s=R s*Real.cos (θ s) ∧ ψ₂ s=R s*Real.sin (θ s):=fun s hs =>
      ⟨((div_eq_iff (hR_pos s hs).ne').mp (hxy_cs s hs).1).trans (mul_comm _ _),
       ((div_eq_iff (hR_pos s hs).ne').mp (hxy_cs s hs).2).trans (mul_comm _ _)⟩
    have hθc : ContinuousOn (deriv θ) (Ioo 0 L) :=
      (((hψ₁c.mul hψ₂'c).sub (hψ₂c.mul hψ₁'c)).div (hRc.pow 2)
        (fun s hs => pow_ne_zero 2 (hR_pos s hs).ne')).congr hθ_deriv
    have hJ_d : ∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s:=fun s hs => by
      have hev : (fun t => (R t) ^ 2*deriv θ t) =ᶠ[𝓝 s] fun t => ψ₁ t * ψ₂' t - ψ₂ t * ψ₁' t :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
          change (R t) ^ 2*deriv θ t=_; rw [hθ_deriv t ht]; exact mul_div_cancel₀ _ (pow_ne_zero 2 (hR_pos t ht).ne')
      refine ((((hψ₁_d s hs).mul (hψ₂'_d s hs)).sub ((hψ₂_d s hs).mul (hψ₁'_d s hs))).congr_of_eventuallyEq hev).congr_deriv ?_
      have hne:=(hR_pos s hs).ne'; have hsq:=hR_sq s hs
      have hterm : ψ₁ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3) - ψ₂ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3) = μ₀ * ψ₂ s/R s:=by field_simp [hne]; linear_combination μ₀ * ψ₂ s*hsq
      calc ψ₁' s * ψ₂' s + ψ₁ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3) -
            (ψ₂' s * ψ₁' s + ψ₂ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3))
          = ψ₁ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3) -
            ψ₂ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3):=by ring
        _ = μ₀ * ψ₂ s/R s:=hterm
        _ = μ₀*Real.sin (θ s):=by rw [(hpol s hs).2]; field_simp [hne]
    have hkin : ∀ s ∈ Ioo 0 L, (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2=‖ψ' s‖ ^ 2:=fun s hs => by
      have hR'eq : R' s=(ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s)/R s:=by
        dsimp only [R']; rw [hp s hs, hp' s hs]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          h11, h22, h12, h21]; dsimp only [ψ₁, ψ₂, ψ₁', ψ₂']; ring
      rw [hR'eq, hθ_deriv s hs, ← hψ'_sq s hs]
      have hne:=(hR_pos s hs).ne'; have hsq:=hR_sq s hs
      field_simp [hne]; linear_combination ((ψ₁' s) ^ 2+(ψ₂' s) ^ 2)*hsq
    have hR'd : ∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ s) ^ 2 - ψs.energy*R s) s:=fun s hs => by
      have hev : R' =ᶠ[𝓝 s] fun t => (ψ₁ t * ψ₁' t + ψ₂ t * ψ₂' t)/R t :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
          dsimp only [R']; rw [hp t ht, hp' t ht]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            h11, h22, h12, h21]; dsimp only [ψ₁, ψ₂, ψ₁', ψ₂']; ring
      have hnum_d:=((hψ₁_d s hs).mul (hψ₁'_d s hs)).add ((hψ₂_d s hs).mul (hψ₂'_d s hs))
      refine ((hnum_d.div (hRd s hs) (hR_pos s hs).ne').congr_of_eventuallyEq hev).congr_deriv ?_
      have hne:=(hR_pos s hs).ne'; have hsq:=hR_sq s hs
      have hk:=hkin s hs; rw [← hψ'_sq s hs] at hk
      have hR'eq : R' s=(ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s)/R s:=hev.self_of_nhds
      have hRR' : ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s=R s*R' s:=by
        rw [hR'eq]; exact (mul_div_cancel₀ _ hne).symm
      have hval : (ψ₁' s * ψ₁' s + ψ₁ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3)) +
          (ψ₂' s * ψ₂' s + ψ₂ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3)) =
          (ψ₁' s ^ 2 + ψ₂' s ^ 2) - ψs.energy*R s ^ 2:=by
        rw [← hsq]; field_simp [hne]; ring
      dsimp only [Pi.add_apply, Pi.mul_apply]
      rw [hval, hRR']
      exact (div_eq_iff (pow_ne_zero 2 hne)).mpr (by rw [← hk]; ring)
    exact ⟨θ, fun s hs => hθ_deriv s hs ▸ hθd s hs, hθ_deriv, hθc, hJ_d, hpol, hR'd, hkin⟩
  obtain ⟨θ₀, hθ₀d, hθ₀_deriv, hθ₀c, hJ₀d, hpol₀, hR'd0, hkin0⟩:=build_polar_B e₂₀ he₂₀ h12₀ hplan hplan'
  let nvec : ℝ → EuclideanSpace ℝ (Fin m):=fun α => Real.cos α • e₁+Real.sin α • e₂₀
  have hnvec_norm : ∀ α, ‖nvec α‖=1:=fun α => by
    have hsq : ‖nvec α‖ ^ 2=1:=by
      dsimp only [nvec]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂₀, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12₀]
      linarith [Real.cos_sq_add_sin_sq α]
    nlinarith [norm_nonneg (nvec α)]
  have hnot_1d : ∀ α : ℝ, ¬ (∀ s ∈ Ioo 0 L, inner ℝ (nvec α) (ψs.eval s)=0):=by
    intro α hall
    let v₀:=(-Real.sin α) • e₁+Real.cos α • e₂₀
    have hv₀ : ‖v₀‖=1:=by
      have hsq : ‖v₀‖ ^ 2=1:=by
        dsimp only [v₀]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he₁, he₂₀, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12₀]
        linarith [Real.cos_sq_add_sin_sq α]
      nlinarith [norm_nonneg v₀]
    have hspan : ∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ v₀ (ψs.eval s) • v₀:=fun s hs => by
      have hc0 : Real.cos α * inner ℝ e₁ (ψs.eval s)+Real.sin α * inner ℝ e₂₀ (ψs.eval s)=0:=by
        have:=hall s hs; dsimp only [nvec] at this; rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left] at this
      have hcv : inner ℝ v₀ (ψs.eval s) = -Real.sin α * inner ℝ e₁ (ψs.eval s)+Real.cos α * inner ℝ e₂₀ (ψs.eval s):=by
        dsimp only [v₀]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hcs:=Real.cos_sq_add_sin_sq α
      conv_lhs => rw [hplan s hs]
      rw [hcv]; dsimp only [v₀]; rw [smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; linear_combination inner ℝ e₁ (ψs.eval s)*(-hcs)+Real.cos α * hc0
      · congr 1; linear_combination inner ℝ e₂₀ (ψs.eval s)*(-hcs)+Real.sin α * hc0
    have hnz_f : ∀ s ∈ Ioo 0 L, inner ℝ v₀ (ψs.eval s) ≠ 0:=fun s hs hz => hnz s hs (by rw [hspan s hs, hz, zero_smul])
    have hmid : L/2 ∈ Ioo 0 L:=⟨by linarith, by linarith⟩
    have hc_f : Continuous (fun s => inner ℝ v₀ (ψs.eval s)):=continuous_const.inner ψs.eval_continuous
    have hconst_sgn : (∀ s ∈ Ioo 0 L, 0 < inner ℝ v₀ (ψs.eval s)) ∨ (∀ s ∈ Ioo 0 L, inner ℝ v₀ (ψs.eval s) < 0):=by
      by_cases hp : 0 < inner ℝ v₀ (ψs.eval (L/2))
      · left; intro s hs; by_contra hle; push_neg at hle
        have hlt_s:=lt_of_le_of_ne hle (hnz_f s hs)
        obtain ⟨t, ht, h0⟩:=intermediate_value_uIcc (a:=s) (b:=L/2) hc_f.continuousOn
          (by rw [Set.mem_uIcc]; exact Or.inl ⟨hlt_s.le, hp.le⟩)
        have ht_in : t ∈ Ioo 0 L:=⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hs.2 hmid.2)⟩
        exact hnz_f t ht_in h0
      · right; push_neg at hp; have hn0:=lt_of_le_of_ne hp (hnz_f (L/2) hmid)
        intro s hs; by_contra hge; push_neg at hge
        have hpos_s:=lt_of_le_of_ne hge (hnz_f s hs).symm
        obtain ⟨t, ht, h0⟩:=intermediate_value_uIcc (a:=L/2) (b:=s) hc_f.continuousOn
          (by rw [Set.mem_uIcc]; exact Or.inl ⟨hn0.le, hpos_s.le⟩)
        have ht_in : t ∈ Ioo 0 L:=⟨lt_of_lt_of_le (lt_min hmid.1 hs.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hmid.2 hs.2)⟩
        exact hnz_f t ht_in h0
    have hnorm_eq : L=2*π-L:=by
      rcases hconst_sgn with hpf | hnf
      · have h1 : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=L • v₀:=by
          rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, v₀ :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              rw [H1Per.signVec_of_ne_zero (hnz s hs), hspan s hs, norm_smul, hv₀, mul_one,
                Real.norm_of_nonneg (hpf s hs).le, smul_smul, inv_mul_cancel₀ (hpf s hs).ne', one_smul]
          rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero]
        rw [hmean_B] at h1
        have:=congrArg norm h1
        rw [norm_smul, norm_smul, hv₀, he₁, mul_one, mul_one,
          Real.norm_of_nonneg hL_pos.le, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith only [hL_le] : 0 ≤ 2*π-L)] at this
        exact this.symm
      · have h1 : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=(-L) • v₀:=by
          rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, (-v₀) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              rw [H1Per.signVec_of_ne_zero (hnz s hs), hspan s hs, norm_smul, hv₀, mul_one,
                Real.norm_of_nonpos (hnf s hs).le, smul_smul,
                show (-(inner ℝ v₀ (ψs.eval s)))⁻¹ * inner ℝ v₀ (ψs.eval s) = -1 by have hne:=(hnf s hs).ne'; field_simp [hne], neg_one_smul]
          rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero, smul_neg, neg_smul]
        rw [hmean_B] at h1
        have:=congrArg norm h1
        rw [norm_smul, norm_smul, hv₀, he₁, mul_one, mul_one] at this
        simp only [Real.norm_eq_abs, abs_neg, abs_of_nonneg hL_pos.le, abs_of_nonneg (by linarith only [hL_le] : 0 ≤ 2*π-L)] at this
        exact this.symm
    linarith [hL_gt]
  let h : ℝ → ℝ → ℝ:=fun α s => inner ℝ (nvec α) (Γ s)
  have hh_cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ Icc (0 : ℝ) (2*π)) :=
    (((Real.continuous_cos.comp continuous_fst).smul continuous_const |>.add
      ((Real.continuous_sin.comp continuous_fst).smul continuous_const)).continuousOn).inner
      (hΓ_cont.comp continuous_snd.continuousOn (fun p hp => hp.2))
  have hh_α_c : ∀ s ∈ Icc (0 : ℝ) (2*π), Continuous (fun α => h α s):=fun s _ =>
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)).inner continuous_const
  let M : ℝ → ℝ:=fun α => sSup (h α '' Icc 0 (2*π))
  have hM_le : ∀ α s, s ∈ Icc (0 : ℝ) (2*π) → h α s ≤ M α:=fun α s hs =>
    le_csSup (isCompact_Icc.image_of_continuousOn (hh_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ α, ht⟩))).bddAbove ⟨s, hs, rfl⟩
  have hM_att : ∀ α, ∃ s ∈ Icc (0 : ℝ) (2*π), h α s=M α:=fun α =>
    (isCompact_Icc.image_of_continuousOn (hh_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ α, ht⟩))).sSup_mem ⟨h α 0, 0, ⟨le_rfl, h2pi.le⟩, rfl⟩
  have hh_diff : ∀ α β s, s ∈ Icc (0 : ℝ) (2*π) → |h β s-h α s| ≤ 2*(2*π) * |β - α|:=fun α β s hs => by
    dsimp only [h]; rw [← inner_sub_left]
    have hΓ_bd : ‖Γ s‖ ≤ 2*π:=by
      dsimp only [Γ]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) fun x _ => huB_norm x).trans
        (by rw [one_mul, sub_zero, abs_of_nonneg hs.1]; exact hs.2)
    have hn_d : ‖nvec β - nvec α‖ ≤ 2 * |β - α|:=by
      dsimp only [nvec]
      rw [show Real.cos β • e₁+Real.sin β • e₂₀-(Real.cos α • e₁+Real.sin α • e₂₀) =
        (Real.cos β - Real.cos α) • e₁+(Real.sin β - Real.sin α) • e₂₀ by rw [sub_smul, sub_smul]; abel]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, he₁, he₂₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [show |Real.cos β - Real.cos α| ≤ |β - α| by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul β α,
                  show |Real.sin β - Real.sin α| ≤ |β - α| by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul β α])
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hn_d hΓ_bd (norm_nonneg _) (by positivity) |>.trans_eq (by ring))
  have hM_cont : Continuous M:=by
    rw [Metric.continuous_iff]; intro α ε hε
    refine ⟨ε / (4*π+1), by positivity, fun β hβ => ?_⟩
    rw [Real.dist_eq, abs_lt] at *
    obtain ⟨s₁, hs₁, hm1⟩:=hM_att β
    obtain ⟨s₂, hs₂, hm2⟩:=hM_att α
    have h1:=hh_diff α β s₁ hs₁; have h2:=hh_diff α β s₂ hs₂
    have hmul : 2*(2*π) * |β - α| < ε:=by
      have habs : |β - α| < ε / (4*π+1):=abs_lt.mpr hβ
      calc 2*(2*π) * |β - α| ≤ (4*π+1) * |β - α|:=mul_le_mul_of_nonneg_right (by linarith only []) (abs_nonneg (β - α))
        _ < (4*π+1)*(ε / (4*π+1)):=mul_lt_mul_of_pos_left habs (by positivity)
        _ = ε:=mul_div_cancel₀ ε (by positivity)
    exact ⟨by linarith [hM_le β s₂ hs₂, (abs_le.mp h2).1], by linarith [hM_le α s₁ hs₁, (abs_le.mp h1).2]⟩
  have hh_d : ∀ α s, s ∈ Ioo 0 L → HasDerivAt (h α) (Real.cos (θ₀ s - α)) s:=fun α s hs => by
    refine ((hasDerivAt_const s (nvec α)).inner ℝ (hΓ_d s hs)).congr_deriv ?_
    rw [inner_zero_left, add_zero]; dsimp only [nvec]
    rw [H1Per.signVec_of_ne_zero (hnz s hs), inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, (hpol₀ s hs).1, (hpol₀ s hs).2, Real.cos_sub]
    have hne : ‖ψs.eval s‖ ≠ 0:=norm_ne_zero_iff.mpr (hnz s hs)
    field_simp [hne]; ring
  have hstat : ∀ α s, s ∈ Ioo 0 L → h α s=M α → inner ℝ (nvec α) (ψs.eval s)=0:=fun α s hs hms => by
    have hloc : IsLocalMax (h α) s:=eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
      rw [hms]; exact hM_le α t ⟨ht.1.le, ht.2.le.trans hL_le⟩
    have hc0:=hloc.hasDerivAt_eq_zero (hh_d α s hs)
    have heq : inner ℝ (nvec α) (H1Per.signVec (ψs.eval s))=Real.cos (θ₀ s - α):=by
      dsimp only [nvec]
      rw [H1Per.signVec_of_ne_zero (hnz s hs), inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, (hpol₀ s hs).1, (hpol₀ s hs).2, Real.cos_sub]
      have hne : ‖ψs.eval s‖ ≠ 0:=norm_ne_zero_iff.mpr (hnz s hs)
      field_simp [hne]; ring
    rw [← heq, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s hs)))
  have hno_ds : ∀ α a b, 0 ≤ a → a < b → b ≤ L → (a ∈ Ioo 0 L ∨ b ∈ Ioo 0 L) →
      h α a=M α → h α b=M α → False:=fun α a b ha hab hb hor hma hmb => by
    have hψa : inner ℝ (nvec α) (ψs.eval a)=0:=by
      rcases ha.eq_or_lt with rfl | hpos_a
      · rw [hψ0, inner_zero_right]
      · exact hstat α a ⟨hpos_a, hab.trans_le hb⟩ hma
    have hψb : inner ℝ (nvec α) (ψs.eval b)=0:=by
      rcases hb.eq_or_lt with rfl | hlt_b
      · rw [hzero b ⟨le_rfl, hL_le⟩, inner_zero_right]
      · exact hstat α b ⟨lt_of_le_of_lt ha hab, hlt_b⟩ hmb
    have hchord : inner ℝ (nvec α) (∫ s in a..b, u s)=0:=by
      have heq_u : ∫ s in a..b, u s = Γ b - Γ a:=by
        rw [integral_of_le hab.le]
        have hu_eq : ∫ s in Ioc a b, u s = ∫ s in Ioc a b, uB s :=
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha (hb.trans hL_le)) le_rfl) huB_ae.symm)
        rw [hu_eq, ← integral_of_le hab.le]
        exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
          (huB_int_Icc 0 a le_rfl ha (hab.le.trans (hb.trans hL_le)))
          (huB_int_Icc a b ha hab.le (hb.trans hL_le)))
      rw [heq_u, inner_sub_right]; change h α b-h α a=0; rw [hmb, hma, sub_self]
    have hpair : ∃ s₁ ∈ Ioo 0 L, s₁=a ∨ s₁=b:=by
      rcases hor with ha' | hb'
      · exact ⟨a, ha', Or.inl rfl⟩
      · exact ⟨b, hb', Or.inr rfl⟩
    obtain ⟨s₁, hs₁, hend⟩:=hpair
    have horth:=(reflect_minimizer_orth (by omega : 1 ≤ m) hL_gt hL_le hadm hlt hpos hmin hd1 hd2 hnz hzero (fun _ => hψ0)
      hum hubd husgn huint (hnvec_norm α) ha hab (hb.trans hL_le) hs₁ hend hψa hψb hchord).1
    exact hnot_1d α horth
  let N : Set ℝ:={α : ℝ | max (h α 0) (h α L) < M α}
  have hN_open : IsOpen N :=
    isOpen_lt
      ((((Real.continuous_cos.smul (continuous_const (y:=e₁))).add (Real.continuous_sin.smul (continuous_const (y:=e₂₀)))).inner (continuous_const (y:=Γ 0))).max
       (((Real.continuous_cos.smul (continuous_const (y:=e₁))).add (Real.continuous_sin.smul (continuous_const (y:=e₂₀)))).inner (continuous_const (y:=Γ L))))
      hM_cont
  have hN_iff : ∀ α, α ∈ N ↔ ∃ s ∈ Ioo 0 L, h α s=M α:=fun α => by
    constructor
    · intro hltN
      dsimp only [N, mem_setOf_eq] at hltN
      obtain ⟨s, hs, hms⟩:=hM_att α
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h0 => absurd hms (ne_of_lt (by rw [← h0]; exact (le_max_left (h α 0) (h α L)).trans_lt hltN)), ?_⟩, hms⟩
      by_contra hge; push_neg at hge
      have hlin : h α s=(s-2*π)*Real.cos α:=by
        dsimp only [h, nvec]; rw [hΓ_on_tail s ⟨hge, hs.2⟩, real_inner_smul_right,
          inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, real_inner_comm e₁ e₂₀, h12₀, mul_zero, add_zero]
      have h0_val : h α 0=0:=by dsimp only [h]; rw [hΓ_0, inner_zero_right]
      have hL_val : h α L=(L-2*π)*Real.cos α:=by
        dsimp only [h, nvec]; rw [hΓ_L, real_inner_smul_right, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, real_inner_comm e₁ e₂₀, h12₀, mul_zero, add_zero]; ring
      have hle_end : h α s ≤ max (h α 0) (h α L):=by
        rw [hlin, h0_val, hL_val]
        rcases le_total (Real.cos α) 0 with hc | hc
        · exact (show (s-2*π)*Real.cos α ≤ (L-2*π)*Real.cos α by nlinarith).trans (le_max_right _ _)
        · exact (show (s-2*π)*Real.cos α ≤ 0 by nlinarith [hs.2]).trans (le_max_left _ _)
      exact absurd hms (ne_of_lt (hle_end.trans_lt hltN))
    · rintro ⟨s, hs, hms⟩
      exact max_lt
        (lt_of_le_of_ne (hM_le α 0 ⟨le_rfl, h2pi.le⟩) fun h0 => hno_ds α 0 s le_rfl hs.1 hs.2.le (Or.inr hs) h0 hms)
        (lt_of_le_of_ne (hM_le α L ⟨hL_pos.le, hL_le⟩) fun hL => hno_ds α s L hs.1.le hs.2 le_rfl (Or.inl hs) hms hL)
  have hN_per : ∀ (k : ℤ) α, α + (k : ℝ)*(2*π) ∈ N ↔ α ∈ N:=fun k α => by
    have hpe : ∀ s, h (α + (k : ℝ)*(2*π)) s=h α s:=fun s => by
      dsimp only [h, nvec]; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hMp : M (α + (k : ℝ)*(2*π))=M α:=by dsimp only [M]; congr 1; ext y; simp [hpe]
    simp only [N, mem_setOf_eq, hpe, hMp]
  have hN_ne : N.Nonempty:=by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle1 : ∀ s ∈ Ioo 0 L, h (π/2) s ≤ 0:=fun s hs => by
      have hnot : π/2 ∉ N:=by rw [hemp]; exact Set.notMem_empty _
      simp only [N, mem_setOf_eq, not_lt] at hnot
      have h0 : h (π/2) 0=0:=by dsimp only [h]; rw [hΓ_0, inner_zero_right]
      have hLv : h (π/2) L=0:=by
        dsimp only [h, nvec]; rw [hΓ_L, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add,
          real_inner_smul_right, real_inner_comm e₁ e₂₀, h12₀, mul_zero]
      rw [h0, hLv, max_self] at hnot
      exact (hM_le (π/2) s ⟨hs.1.le, hs.2.le.trans hL_le⟩).trans hnot
    have hle2 : ∀ s ∈ Ioo 0 L, 0 ≤ h (π/2) s:=fun s hs => by
      have hnot : -(π/2) ∉ N:=by rw [hemp]; exact Set.notMem_empty _
      simp only [N, mem_setOf_eq, not_lt] at hnot
      have h0 : h (-(π/2)) 0=0:=by dsimp only [h]; rw [hΓ_0, inner_zero_right]
      have hLv : h (-(π/2)) L=0:=by
        dsimp only [h, nvec]; rw [hΓ_L, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
          zero_smul, zero_add, real_inner_smul_right, real_inner_smul_left, real_inner_comm e₁ e₂₀, h12₀, mul_zero, mul_zero]
      rw [h0, hLv, max_self] at hnot
      have hneg : h (-(π/2)) s = -h (π/2) s:=by
        dsimp only [h, nvec]; rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp [inner_neg_left]
      have:=(hM_le (-(π/2)) s ⟨hs.1.le, hs.2.le.trans hL_le⟩).trans hnot
      linarith
    refine hnot_1d (π/2) fun s hs => ?_
    have hz:=(hh_d (π/2) s hs).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => le_antisymm (hle1 t ht) (hle2 t ht)))
    have heq : inner ℝ (nvec (π/2)) (H1Per.signVec (ψs.eval s))=Real.cos (θ₀ s-π/2):=by
      dsimp only [nvec]
      rw [H1Per.signVec_of_ne_zero (hnz s hs), inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, (hpol₀ s hs).1, (hpol₀ s hs).2, Real.cos_sub]
      have hne : ‖ψs.eval s‖ ≠ 0:=norm_ne_zero_iff.mpr (hnz s hs)
      field_simp [hne]; ring
    rw [← heq, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (hR_pos s hs).ne')
  let f : ℝ → ℝ:=fun α => if hα : α ∈ N then ((hN_iff α).mp hα).choose else L/2
  have hf_spec : ∀ α ∈ N, f α ∈ Ioo 0 L ∧ h α (f α)=M α:=fun α hα => by
    dsimp only [f]; rw [dif_pos hα]; exact ((hN_iff α).mp hα).choose_spec
  have hf_uniq : ∀ α s, α ∈ N → s ∈ Ioo 0 L → h α s=M α → s=f α:=fun α s hα hs hms => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_ds α s (f α) hs.1.le hlt (hf_spec α hα).1.2.le (Or.inl hs) hms (hf_spec α hα).2
    · exact hno_ds α (f α) s (hf_spec α hα).1.1.le hgt hs.2.le (Or.inl (hf_spec α hα).1) (hf_spec α hα).2 hms
  have hf_cont : ContinuousOn f N:=by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_iff_continuousAt.mpr fun ⟨α, hα⟩ => ?_
    by_contra hnc; rw [Metric.continuousAt_iff] at hnc; push_neg at hnc
    obtain ⟨δ, hδ_pos, hδ⟩:=hnc
    choose y hy_d hy_far using fun n : ℕ => hδ (1/((n : ℝ)+1)) (by positivity)
    obtain ⟨tlim, htlim_m, φ, hφ, htlim⟩:=isCompact_Icc.tendsto_subseq
      (x:=fun n => f (y n).1) (fun n => Ioo_subset_Icc_self (hf_spec (y n).1 (y n).2).1)
    have hy_lim : Tendsto (fun n => (y (φ n)).1) atTop (𝓝 α):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun n => (hy_d (φ n)).le.trans_eq' (by simp [Subtype.dist_eq, Real.dist_eq]))
    have htl_max : h α tlim=M α:=tendsto_nhds_unique
      ((hh_cont.continuousWithinAt ⟨mem_univ α, Icc_subset_Icc_right hL_le htlim_m⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_lim.prodMk_nhds htlim)
          (Eventually.of_forall fun n => ⟨mem_univ _, Icc_subset_Icc_right hL_le (Ioo_subset_Icc_self (hf_spec _ (y (φ n)).2).1)⟩))
        |>.congr fun n => (hf_spec _ (y (φ n)).2).2)
      (hM_cont.continuousAt.tendsto.comp hy_lim)
    have htl_in : tlim ∈ Ioo 0 L :=
      ⟨lt_of_le_of_ne htlim_m.1 fun h0 => hno_ds α 0 (f α) le_rfl (hf_spec α hα).1.1 (hf_spec α hα).1.2.le
          (Or.inr (hf_spec α hα).1) (h0 ▸ htl_max) (hf_spec α hα).2,
       lt_of_le_of_ne htlim_m.2 fun hL => hno_ds α (f α) L (hf_spec α hα).1.1.le (hf_spec α hα).1.2 le_rfl
          (Or.inl (hf_spec α hα).1) (hf_spec α hα).2 (hL ▸ htl_max)⟩
    have hteq : tlim=f α:=hf_uniq α tlim hα htl_in htl_max
    rw [hteq] at htlim
    obtain ⟨n, hn⟩:=(htlim.eventually (Metric.ball_mem_nhds (f α) hδ_pos)).exists
    have hfar:=hy_far (φ n); dsimp only [Set.domRestrict_apply] at hfar; dsimp only [Function.comp_apply] at hn; rw [Real.dist_eq] at hfar; rw [Real.dist_eq] at hn; linarith only [hfar, hn]
  have h2nd : ∀ α ∈ N, Real.cos (θ₀ (f α) - α)=0 ∧ 0 ≤ Real.sin (θ₀ (f α) - α)*deriv θ₀ (f α):=fun α hα => by
    have hs:=(hf_spec α hα).1; have hms:=(hf_spec α hα).2
    have hloc : IsLocalMax (h α) (f α):=eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
      rw [hms]; exact hM_le α t ⟨ht.1.le, ht.2.le.trans hL_le⟩
    have hc0 : Real.cos (θ₀ (f α) - α)=0:=hloc.hasDerivAt_eq_zero (hh_d α (f α) hs)
    refine ⟨hc0, ?_⟩
    by_contra hneg; push_neg at hneg
    have hsd : HasDerivAt (fun t => Real.cos (θ₀ t - α)) (-Real.sin (θ₀ (f α) - α)*deriv θ₀ (f α)) (f α):=by
      have h1 : HasDerivAt (fun t => θ₀ t - α) (deriv θ₀ (f α)) (f α):=(hθ₀d (f α) hs).sub_const α
      exact (Real.hasDerivAt_cos (θ₀ (f α) - α)).comp (f α) h1
    have hlimR:=(hasDerivAt_iff_tendsto_slope.mp hsd).mono_left (nhdsWithin_mono (f α) fun x hx => ne_of_gt hx)
    have hev_p : ∀ᶠ t in 𝓝[>] (f α), 0 < Real.cos (θ₀ t - α):=by
      filter_upwards [hlimR.eventually (lt_mem_nhds (by linarith : 0 < -Real.sin (θ₀ (f α) - α)*deriv θ₀ (f α))),
        self_mem_nhdsWithin] with t ht hgt
      rw [slope_def_field, hc0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hgt)] at ht; exact ht
    rw [eventually_nhdsWithin_iff] at hev_p
    obtain ⟨δ, hδ, hδp⟩:=Metric.eventually_nhds_iff.mp hev_p
    set r:=min (δ / 2) ((L-f α)/2)
    have hr_pos : 0 < r:=lt_min (by linarith) (by linarith [hs.2])
    have hinc:=strictMonoOn_of_deriv_pos (convex_Icc (f α) (f α + r))
      (fun t ht => (hh_d α t ⟨lt_of_lt_of_le hs.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [min_le_right (δ / 2) ((L-f α)/2), hs.2])⟩).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hh_d α t ⟨lt_trans hs.1 ht.1, lt_trans ht.2 (by linarith [min_le_right (δ / 2) ((L-f α)/2), hs.2])⟩).deriv]
        exact hδp (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, min_le_left (δ / 2) ((L-f α)/2)]) ht.1)
    have hlt':=hinc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith [hM_le α (f α + r) ⟨by linarith [hs.1], by linarith [min_le_right (δ / 2) ((L-f α)/2), hs.2, hL_le]⟩]
  obtain ⟨α₀, hα₀⟩:=hN_ne
  let sgn : ℝ → ℝ:=fun α => Real.sin (θ₀ (f α) - α)
  have hsgn_pm : ∀ α ∈ N, sgn α = 1 ∨ sgn α = -1:=fun α hα => by
    have hc0:=(h2nd α hα).1
    have hcs:=Real.cos_sq_add_sin_sq (θ₀ (f α) - α)
    rw [hc0] at hcs
    exact sq_eq_one_iff.mp (by dsimp only [sgn]; linarith only [hcs])
  have hsgn_const_on : ∀ {I : Set ℝ}, IsPreconnected I → I ⊆ N → ∀ α β, α ∈ I → β ∈ I → sgn α = sgn β:=by
    intro I hIc hIN α β hαI hβI
    have hθ_c0 : ContinuousOn θ₀ (Ioo 0 L):=fun s hs => (hθ₀d s hs).continuousAt.continuousWithinAt
    have hsc : ContinuousOn sgn I:=Real.continuous_sin.comp_continuousOn
      ((hθ_c0.comp (hf_cont.mono hIN) (fun x hx => (hf_spec x (hIN hx)).1)).sub continuousOn_id)
    have himg_c : IsPreconnected (sgn '' I):=hIc.image sgn hsc
    by_contra hne
    have hmid : (0 : ℝ) ∈ sgn '' I:=by
      rcases hsgn_pm α (hIN hαI) with h1 | h1 <;> rcases hsgn_pm β (hIN hβI) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact himg_c.Icc_subset ⟨β, hβI, h2⟩ ⟨α, hαI, h1⟩ ⟨by norm_num, by norm_num⟩
      · exact himg_c.Icc_subset ⟨α, hαI, h1⟩ ⟨β, hβI, h2⟩ ⟨by norm_num, by norm_num⟩
      · exact absurd (h1.trans h2.symm) hne
    obtain ⟨γ, hγI, hγ0⟩:=hmid
    rcases hsgn_pm γ (hIN hγI) with h1 | h1 <;> linarith
  have hNc_ne : (Icc α₀ (α₀+2*π) \ N).Nonempty:=by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    have hinj_Ico : ∀ {p q : ℝ}, p ≤ q → q-p < 2*π → Icc p q ⊆ N → Set.InjOn f (Icc p q) :=
      fun {p q} _ hlen hsub α₁ h1 α₂ h2 heq => by
        have hc1:=(h2nd α₁ (hsub h1)).1; have hc2:=(h2nd α₂ (hsub h2)).1
        have hs1:=hsgn_const_on isPreconnected_Icc hsub α₁ α₂ h1 h2
        dsimp only [sgn] at hs1
        rw [heq] at hc1 hs1
        obtain ⟨k, hk⟩:=eq_add_int_mul_two_pi_of_cos_sin (hc1.trans hc2.symm) hs1
        have hsub_eq : α₂ - α₁=(k : ℝ)*(2*π):=by linarith
        have hk1 : -1 < k:=by exact_mod_cast (by nlinarith [h1.2, h2.1, hlen, h2pi] : (-1 : ℝ) < k)
        have hk2 : k < 1:=by exact_mod_cast (by nlinarith [h1.1, h2.2, hlen, h2pi] : (k : ℝ) < 1)
        linarith [show α₂ - α₁=0 by rw [hsub_eq, show k=0 by omega]; simp]
    have hL_sub : Icc α₀ (α₀+π) ⊆ N:=fun x hx => hemp ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    have hR_sub : Icc (α₀+π) (α₀+2*π) ⊆ N:=fun x hx => hemp ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have h_same_dir : (StrictMonoOn f (Icc α₀ (α₀+π)) ∧ StrictMonoOn f (Icc (α₀+π) (α₀+2*π))) ∨
        (StrictAntiOn f (Icc α₀ (α₀+π)) ∧ StrictAntiOn f (Icc (α₀+π) (α₀+2*π))):=by
      have hmid_mem : α₀+π ∈ N:=hemp ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsL:=strictMonoOrAnti_of_continuousOn_injOn (convex_Icc _ _) (hf_cont.mono hL_sub) (hinj_Ico (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hL_sub)
      have hsR:=strictMonoOrAnti_of_continuousOn_injOn (convex_Icc _ _) (hf_cont.mono hR_sub) (hinj_Ico (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hR_sub)
      have hM_sub : Icc (α₀+π/2) (α₀+3*π/2) ⊆ N:=fun x hx => hemp ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      have hsM:=strictMonoOrAnti_of_continuousOn_injOn (convex_Icc _ _) (hf_cont.mono hM_sub) (hinj_Ico (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hM_sub)
      rcases hsL with h1 | h1 <;> rcases hsR with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have hlt1 : f (α₀+π/2) < f (α₀+π):=h1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
        have hlt2 : f (α₀+3*π/2) < f (α₀+π):=h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
        rcases hsM with hm | ha
        · linarith only [hlt2, hm ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π < α₀+3*π/2)]
        · linarith only [hlt1, ha ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π/2 < α₀+π)]
      · exfalso
        have hlt1 : f (α₀+π) < f (α₀+π/2):=h1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
        have hlt2 : f (α₀+π) < f (α₀+3*π/2):=h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
        rcases hsM with hm | ha
        · linarith only [hlt1, hm ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π/2 < α₀+π)]
        · linarith only [hlt2, ha ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π < α₀+3*π/2)]
      · exact Or.inr ⟨h1, h2⟩
    have hf_per : f (α₀+2*π)=f α₀:=by
      have hm : α₀+2*π ∈ N:=by simpa using (hN_per 1 α₀).mpr hα₀
      have hpe : ∀ s, h (α₀+2*π) s=h α₀ s:=fun s => by dsimp only [h, nvec]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hMp : M (α₀+2*π)=M α₀:=by dsimp only [M]; congr 1; ext y; simp [hpe]
      exact (hf_uniq (α₀+2*π) (f α₀) hm (hf_spec α₀ hα₀).1 (by rw [hpe, hMp]; exact (hf_spec α₀ hα₀).2)).symm
    rcases h_same_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [h1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos]),
        h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])]
    · linarith [h1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos]),
        h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])]
  obtain ⟨α₁, hα₁_m, hα₁_out⟩:=hNc_ne
  let SL : Set ℝ:={α : ℝ | α ≤ α₀ ∧ α ∉ N}
  let SR : Set ℝ:={α : ℝ | α₀ ≤ α ∧ α ∉ N}
  have hSL_ne : SL.Nonempty:=⟨α₁-2*π, by linarith [hα₁_m.2], fun hmem => hα₁_out (by
    simpa [sub_add_cancel] using (hN_per 1 (α₁-2*π)).mpr hmem)⟩
  have hSR_ne : SR.Nonempty:=⟨α₁, hα₁_m.1, hα₁_out⟩
  have hSL_cl : IsClosed SL:=isClosed_Iic.inter hN_open.isClosed_compl
  have hSR_cl : IsClosed SR:=isClosed_Ici.inter hN_open.isClosed_compl
  set a : ℝ:=sSup SL
  set b : ℝ:=sInf SR
  have ha_mem : a ∈ SL:=hSL_cl.csSup_mem hSL_ne ⟨α₀, fun _ hx => hx.1⟩
  have hb_mem : b ∈ SR:=hSR_cl.csInf_mem hSR_ne ⟨α₀, fun _ hx => hx.1⟩
  have ha_lt : a < α₀:=lt_of_le_of_ne ha_mem.1 fun heq => ha_mem.2 (heq ▸ hα₀)
  have hb_gt : α₀ < b:=lt_of_le_of_ne hb_mem.1 fun heq => hb_mem.2 (heq.symm ▸ hα₀)
  have hab_len : b-a ≤ 2*π:=by
    have h1 : α₁-2*π ≤ a:=le_csSup ⟨α₀, fun _ hx => hx.1⟩ ⟨by linarith [hα₁_m.2], fun hmem => hα₁_out (by
      simpa [sub_add_cancel] using (hN_per 1 (α₁-2*π)).mpr hmem)⟩
    have h2 : b ≤ α₁:=csInf_le ⟨α₀, fun _ hx => hx.1⟩ ⟨hα₁_m.1, hα₁_out⟩
    linarith
  have hIoo_sub : Ioo a b ⊆ N:=fun α hα => by
    by_contra hnot
    rcases le_total α α₀ with hle | hge
    · linarith [le_csSup ⟨α₀, fun _ hx => hx.1⟩ (show α ∈ SL from ⟨hle, hnot⟩), hα.1]
    · linarith [csInf_le ⟨α₀, fun _ hx => hx.1⟩ (show α ∈ SR from ⟨hge, hnot⟩), hα.2]
  have hsgn_ab : ∀ α ∈ Ioo a b, sgn α = sgn α₀:=fun α hα =>
    hsgn_const_on isPreconnected_Ioo hIoo_sub α α₀ hα ⟨ha_lt, hb_gt⟩
  have hf_inj : Set.InjOn f (Ioo a b):=fun α₁ h1 α₂ h2 heq => by
    have hc1:=(h2nd α₁ (hIoo_sub h1)).1; have hc2:=(h2nd α₂ (hIoo_sub h2)).1
    have hs1:=(hsgn_ab α₁ h1).trans (hsgn_ab α₂ h2).symm
    dsimp only [sgn] at hs1
    rw [heq] at hc1 hs1
    obtain ⟨k, hk⟩:=eq_add_int_mul_two_pi_of_cos_sin (hc1.trans hc2.symm) hs1
    have hsub : α₂ - α₁=(k : ℝ)*(2*π):=by linarith
    have hk1 : -1 < k:=by exact_mod_cast (by nlinarith [h1.2, h2.1, hab_len, h2pi] : (-1 : ℝ) < k)
    have hk2 : k < 1:=by exact_mod_cast (by nlinarith [h1.1, h2.2, hab_len, h2pi] : (k : ℝ) < 1)
    linarith [show α₂ - α₁=0 by rw [hsub, show k=0 by omega]; simp]
  have hθ_lin : ∃ c₀ : ℝ, ∀ α ∈ Ioo a b, θ₀ (f α) = α + c₀:=by
    have hθ_c0 : ContinuousOn θ₀ (Ioo 0 L):=fun s hs => (hθ₀d s hs).continuousAt.continuousWithinAt
    have hdiff_c : ContinuousOn (fun α => θ₀ (f α) - α) (Ioo a b) :=
      (hθ_c0.comp (hf_cont.mono hIoo_sub) (fun x hx => (hf_spec x (hIoo_sub hx)).1)).sub continuousOn_id
    have hloc_c : ∀ α ∈ Ioo a b, ∀ᶠ β in 𝓝 α, θ₀ (f β) - β = θ₀ (f α) - α:=fun α hα => by
      have hc:=(hdiff_c.continuousAt (isOpen_Ioo.mem_nhds hα))
      obtain ⟨δ, hδ, hδc⟩:=Metric.continuousAt_iff.mp hc π Real.pi_pos
      filter_upwards [isOpen_Ioo.mem_nhds hα, Metric.ball_mem_nhds α hδ] with β hβ hclose
      have h1:=(h2nd α (hIoo_sub hα)).1; have h2:=(h2nd β (hIoo_sub hβ)).1
      have hs:=(hsgn_ab α hα).trans (hsgn_ab β hβ).symm
      obtain ⟨k, hk⟩:=eq_add_int_mul_two_pi_of_cos_sin (h1.trans h2.symm) hs
      have hd : |(θ₀ (f β) - β)-(θ₀ (f α) - α)| < π:=by
        have hr:=hδc (Metric.mem_ball.mp hclose)
        rw [Real.dist_eq] at hr; exact hr
      have hk1 : -1 < k:=by exact_mod_cast (by nlinarith only [hk, (abs_lt.mp hd).2, Real.pi_pos] : (-1 : ℝ) < k)
      have hk2 : k < 1:=by exact_mod_cast (by nlinarith only [hk, (abs_lt.mp hd).1, Real.pi_pos] : (k : ℝ) < 1)
      have hk0 : k=0:=by omega
      rw [hk, hk0]; simp
    refine ⟨θ₀ (f α₀) - α₀, fun α hα => ?_⟩
    have hc:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => ((hasDerivAt_const x (θ₀ (f x)-x)).congr_of_eventuallyEq (hloc_c x hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ((hasDerivAt_const x (θ₀ (f x)-x)).congr_of_eventuallyEq (hloc_c x hx)).deriv) hα ⟨ha_lt, hb_gt⟩
    linarith
  obtain ⟨c₀, hc₀⟩:=hθ_lin
  have hf_surj : f '' Ioo a b=Ioo 0 L:=by
    have hsub_img : f '' Ioo a b ⊆ Ioo 0 L:=by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1
    have hlim_end : ∀ (α_end : ℝ) (s_end : ℝ), (𝓝[Ioo a b] α_end).NeBot → α_end ∉ N →
        Tendsto f (𝓝[Ioo a b] α_end) (𝓝 s_end) → s_end=0 ∨ s_end=L:=fun α_end s_end hne_b hout hlim => by
      haveI:=hne_b
      have hm : s_end ∈ Icc 0 L:=isClosed_Icc.mem_of_tendsto hlim
        (eventually_of_mem self_mem_nhdsWithin fun α hα => Ioo_subset_Icc_self (hf_spec α (hIoo_sub hα)).1)
      have hmax : h α_end s_end=M α_end:=tendsto_nhds_unique
        ((hh_cont.continuousWithinAt ⟨mem_univ α_end, Icc_subset_Icc_right hL_le hm⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim)
            (eventually_of_mem self_mem_nhdsWithin fun α hα => ⟨mem_univ _, Icc_subset_Icc_right hL_le (Ioo_subset_Icc_self (hf_spec α (hIoo_sub hα)).1)⟩))
          |>.congr' (eventually_of_mem self_mem_nhdsWithin fun α hα => (hf_spec α (hIoo_sub hα)).2))
        (hM_cont.continuousAt.tendsto.comp (tendsto_id.mono_left nhdsWithin_le_nhds))
      by_contra hne; push_neg at hne
      exact hout ((hN_iff α_end).mpr ⟨s_end, ⟨lt_of_le_of_ne hm.1 (Ne.symm hne.1), lt_of_le_of_ne hm.2 hne.2⟩, hmax⟩)
    have hnb_a : (𝓝[Ioo a b] a).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith only [ha_lt, hb_gt])]; exact ⟨le_rfl, by linarith only [ha_lt, hb_gt]⟩)
    have hnb_b : (𝓝[Ioo a b] b).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith only [ha_lt, hb_gt])]; exact ⟨by linarith only [ha_lt, hb_gt], le_rfl⟩)
    have hne_img : (f '' Ioo a b).Nonempty:=⟨f α₀, α₀, ⟨ha_lt, hb_gt⟩, rfl⟩
    rcases strictMonoOrAnti_of_continuousOn_injOn (convex_Ioo a b) (hf_cont.mono hIoo_sub) hf_inj with hmono | hanti
    · have hbdd_l : BddBelow (f '' Ioo a b):=⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le⟩
      have hbdd_r : BddAbove (f '' Ioo a b):=⟨L, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le⟩
      set sa:=sInf (f '' Ioo a b); set sb:=sSup (f '' Ioo a b)
      have hsa_lim : Tendsto f (𝓝[Ioo a b] a) (𝓝 sa) :=
        tendsto_order.mpr ⟨fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            hy.trans_le (csInf_le hbdd_l ⟨α, hα, rfl⟩),
          fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hlt⟩:=exists_lt_of_csInf_lt hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hβ.1), self_mem_nhdsWithin] with α hltα hα
            exact (hmono hα hβ hltα).trans hlt⟩
      have hsb_lim : Tendsto f (𝓝[Ioo a b] b) (𝓝 sb) :=
        tendsto_order.mpr ⟨fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hgt⟩:=exists_lt_of_lt_csSup hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hβ.2), self_mem_nhdsWithin] with α hgtα hα
            exact hgt.trans (hmono hβ hα hgtα),
          fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            (le_csSup hbdd_r ⟨α, hα, rfl⟩).trans_lt hy⟩
      have hsa_le : sa < sb:=lt_of_le_of_lt (csInf_le hbdd_l ⟨(a + α₀)/2, ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩, rfl⟩)
        (lt_of_lt_of_le (hmono ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩ ⟨ha_lt, hb_gt⟩ (by linarith only [ha_lt])) (le_csSup hbdd_r ⟨α₀, ⟨ha_lt, hb_gt⟩, rfl⟩))
      have hsa_0 : sa=0:=(hlim_end a sa hnb_a ha_mem.2 hsa_lim).resolve_right fun hL => by
        linarith only [hsa_le, hL, csSup_le hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le)]
      have hsb_L : sb=L:=(hlim_end b sb hnb_b hb_mem.2 hsb_lim).resolve_left fun h0 => by
        linarith only [hsa_le, h0, le_csInf hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le)]
      refine Set.Subset.antisymm hsub_img fun s hs => ?_
      obtain ⟨_, ⟨β₁, hβ₁, rfl⟩, h1⟩:=exists_lt_of_csInf_lt hne_img (hsa_0 ▸ hs.1)
      obtain ⟨_, ⟨β₂, hβ₂, rfl⟩, h2⟩:=exists_lt_of_lt_csSup hne_img (hsb_L ▸ hs.2)
      have hleβ : β₁ ≤ β₂:=by
        by_contra hgt; push_neg at hgt; linarith only [h1, h2, hmono hβ₂ hβ₁ hgt]
      obtain ⟨α, hα, hfs⟩:=intermediate_value_Icc hleβ
        ((hf_cont.mono hIoo_sub).mono (fun x hx => ⟨hβ₁.1.trans_le hx.1, hx.2.trans_lt hβ₂.2⟩)) ⟨h1.le, h2.le⟩
      exact ⟨α, ⟨hβ₁.1.trans_le hα.1, hα.2.trans_lt hβ₂.2⟩, hfs⟩
    · have hbdd_l : BddBelow (f '' Ioo a b):=⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le⟩
      have hbdd_r : BddAbove (f '' Ioo a b):=⟨L, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le⟩
      set sa:=sSup (f '' Ioo a b); set sb:=sInf (f '' Ioo a b)
      have hsa_lim : Tendsto f (𝓝[Ioo a b] a) (𝓝 sa) :=
        tendsto_order.mpr ⟨fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hgt⟩:=exists_lt_of_lt_csSup hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hβ.1), self_mem_nhdsWithin] with α hltα hα
            exact hgt.trans (hanti hα hβ hltα),
          fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            (le_csSup hbdd_r ⟨α, hα, rfl⟩).trans_lt hy⟩
      have hsb_lim : Tendsto f (𝓝[Ioo a b] b) (𝓝 sb) :=
        tendsto_order.mpr ⟨fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            hy.trans_le (csInf_le hbdd_l ⟨α, hα, rfl⟩),
          fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hlt⟩:=exists_lt_of_csInf_lt hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hβ.2), self_mem_nhdsWithin] with α hgtα hα
            exact (hanti hβ hα hgtα).trans hlt⟩
      have hsb_lt : sb < sa:=lt_of_le_of_lt (csInf_le hbdd_l ⟨α₀, ⟨ha_lt, hb_gt⟩, rfl⟩)
        (lt_of_lt_of_le (hanti ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩ ⟨ha_lt, hb_gt⟩ (by linarith only [ha_lt])) (le_csSup hbdd_r ⟨(a + α₀)/2, ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩, rfl⟩))
      have hsa_L : sa=L:=(hlim_end a sa hnb_a ha_mem.2 hsa_lim).resolve_left fun h0 => by
        linarith only [hsb_lt, h0, le_csInf hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le)]
      have hsb_0 : sb=0:=(hlim_end b sb hnb_b hb_mem.2 hsb_lim).resolve_right fun hL => by
        linarith only [hsb_lt, hL, csSup_le hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le)]
      refine Set.Subset.antisymm hsub_img fun s hs => ?_
      obtain ⟨_, ⟨β₁, hβ₁, rfl⟩, h1⟩:=exists_lt_of_lt_csSup hne_img (hsa_L ▸ hs.2)
      obtain ⟨_, ⟨β₂, hβ₂, rfl⟩, h2⟩:=exists_lt_of_csInf_lt hne_img (hsb_0 ▸ hs.1)
      have hleβ : β₁ ≤ β₂:=by
        by_contra hgt; push_neg at hgt; linarith only [h1, h2, hanti hβ₂ hβ₁ hgt]
      obtain ⟨α, hα, hfs⟩:=intermediate_value_Icc' hleβ
        ((hf_cont.mono hIoo_sub).mono (fun x hx => ⟨hβ₁.1.trans_le hx.1, hx.2.trans_lt hβ₂.2⟩)) ⟨h2.le, h1.le⟩
      exact ⟨α, ⟨hβ₁.1.trans_le hα.1, hα.2.trans_lt hβ₂.2⟩, hfs⟩
  have hθ₀_strict : (∀ s ∈ Ioo 0 L, 0 < deriv θ₀ s) ∨ (∀ s ∈ Ioo 0 L, deriv θ₀ s < 0):=by
    have hnon_zero : ∀ s ∈ Ioo 0 L, ((∀ t ∈ Ioo 0 L, 0 ≤ deriv θ₀ t) ∨ (∀ t ∈ Ioo 0 L, deriv θ₀ t ≤ 0)) →
        deriv θ₀ s ≠ 0:=fun s hs hsign h0 => by
      have hsin0 : Real.sin (θ₀ s)=0:=by
        rcases hsign with hnn | hnp
        · have hloc : IsLocalMin (fun t => (R t) ^ 2*deriv θ₀ t) s :=
            eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
              dsimp only; rw [h0, mul_zero]; exact mul_nonneg (sq_nonneg _) (hnn t ht)
          exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hJ₀d s hs))).resolve_left hμ₀_pos.ne'
        · have hloc : IsLocalMax (fun t => (R t) ^ 2*deriv θ₀ t) s :=
            eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
              dsimp only; rw [h0, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hnp t ht)
          exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hJ₀d s hs))).resolve_left hμ₀_pos.ne'
      have hψ2_0 : inner ℝ e₂₀ (ψs.eval s)=0:=by rw [(hpol₀ s hs).2, hsin0, mul_zero]
      have hψ2'_0 : inner ℝ e₂₀ (ψ' s)=0:=by
        have h1:=hθ₀_deriv s hs; rw [h0, hψ2_0, zero_mul, sub_zero] at h1
        have h2:=(div_eq_zero_iff.mp h1.symm).resolve_right (pow_ne_zero 2 (hR_pos s hs).ne')
        have hcos_ne : Real.cos (θ₀ s) ≠ 0:=fun hc => by
          have hcs:=Real.cos_sq_add_sin_sq (θ₀ s); rw [hsin0, hc] at hcs; norm_num at hcs
        exact (mul_eq_zero.mp h2).resolve_left (by rw [(hpol₀ s hs).1]; exact mul_ne_zero (hR_pos s hs).ne' hcos_ne)
      have hμ_o : inner ℝ e₂₀ μ = 0:=by rw [hμ_eq, real_inner_smul_right, real_inner_comm e₁ e₂₀, h12₀, mul_zero]
      exact hnot_1d (π/2) fun t ht => by
        dsimp only [nvec]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
        exact el_stays_in_span3 hd1 hd2 hnz hs hψ2_0 hψ2'_0 hμ_o t ht
    rcases hsgn_pm α₀ hα₀ with hp | hn
    · have hnn : ∀ s ∈ Ioo 0 L, 0 ≤ deriv θ₀ s:=fun s hs => by
        obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
        have h2:=(h2nd α (hIoo_sub hα)).2
        change 0 ≤ sgn α * deriv θ₀ (f α) at h2
        rw [hsgn_ab α hα, hp, one_mul] at h2; exact h2
      exact Or.inl fun s hs => lt_of_le_of_ne (hnn s hs) (hnon_zero s hs (Or.inl hnn)).symm
    · have hnp : ∀ s ∈ Ioo 0 L, deriv θ₀ s ≤ 0:=fun s hs => by
        obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
        have h2:=(h2nd α (hIoo_sub hα)).2
        change 0 ≤ sgn α * deriv θ₀ (f α) at h2
        rw [hsgn_ab α hα, hn, neg_one_mul] at h2; linarith
      exact Or.inr fun s hs => lt_of_le_of_ne (hnp s hs) (hnon_zero s hs (Or.inr hnp))
  have finish_pos : ∀ (e₂ : EuclideanSpace ℝ (Fin m)) (θ₁ : ℝ → ℝ),
      ‖e₂‖=1 → inner ℝ e₁ e₂=0 →
      (∀ s ∈ Ioo 0 L, HasDerivAt θ₁ (deriv θ₁ s) s) →
      (∀ s ∈ Ioo 0 L, 0 < deriv θ₁ s) →
      ContinuousOn (deriv θ₁) (Ioo 0 L) →
      (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ₁ t) (μ₀*Real.sin (θ₁ s)) s) →
      (∀ s ∈ Ioo 0 L, inner ℝ e₁ (ψs.eval s)=R s*Real.cos (θ₁ s) ∧
        inner ℝ e₂ (ψs.eval s)=R s*Real.sin (θ₁ s)) →
      (∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ₁ s) ^ 2 - ψs.energy*R s) s) →
      (∀ s ∈ Ioo 0 L, (R' s) ^ 2+(R s) ^ 2*(deriv θ₁ s) ^ 2=‖ψ' s‖ ^ 2) →
      (∀ s ∈ Ioo 0 L, ∃ α ∈ Ioo a b, θ₁ s = θ₀ (f α) ∨ θ₁ s = -θ₀ (f α)) →
      (θ₁ '' Ioo 0 L ⊆ Ioo (a+c₀) (b+c₀) ∨ θ₁ '' Ioo 0 L ⊆ Ioo (-(b+c₀)) (-(a+c₀))) →
      ∃ (e₂' : EuclideanSpace ℝ (Fin m)) (R_ : ℝ → ℝ) (R'_ : ℝ → ℝ) (θ : ℝ → ℝ) (E : ℝ),
        ‖e₂'‖=1 ∧ inner ℝ e₁ e₂'=0 ∧
        (∀ s ∈ Ioo 0 L, 0 < R_ s) ∧
        Tendsto R_ (𝓝[>] 0) (𝓝 0) ∧ Tendsto R_ (𝓝[<] L) (𝓝 0) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt R_ (R'_ s) s) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt R'_ (R_ s*(deriv θ s) ^ 2 - ψs.energy*R_ s) s) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt θ (deriv θ s) s) ∧
        (∀ s ∈ Ioo 0 L, 0 < deriv θ s) ∧
        Tendsto θ (𝓝[>] 0) (𝓝 0) ∧ Tendsto θ (𝓝[<] L) (𝓝 (2*π)) ∧
        ContinuousOn (deriv θ) (Ioo 0 L) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R_ t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s) ∧
        (∀ s ∈ Ioo 0 L, (1/2)*((R'_ s) ^ 2+(R_ s) ^ 2*(deriv θ s) ^ 2) +
          (ψs.energy/2)*(R_ s) ^ 2 + μ₀*Real.cos (θ s)=E) ∧
        (∫ s in (0 : ℝ)..L, Real.cos (θ s) = -(2*π-L)) ∧
        (∫ s in (0 : ℝ)..L, Real.sin (θ s)=0) ∧
        (∫ s in (0 : ℝ)..L, (R_ s) ^ 2=1) ∧
        (∫ s in (0 : ℝ)..L, ((R'_ s) ^ 2+(R_ s) ^ 2*(deriv θ s) ^ 2) = ψs.energy):=by
    intro e₂ θ₁ he₂ h12 hθ₁d hθ₁_pos hθ₁c hJ₁d hpol₁ hR'₁d hkin₁ _ hbdd_img
    have hθ₁_mono : StrictMonoOn θ₁ (Ioo 0 L):=strictMonoOn_of_deriv_pos (convex_Ioo 0 L)
      (fun s hs => (hθ₁d s hs).continuousAt.continuousWithinAt) (fun s hs => hθ₁_pos s (by simpa [interior_Ioo] using hs))
    have hspan_le : ∃ lo hi : ℝ, hi-lo ≤ 2*π ∧ θ₁ '' Ioo 0 L ⊆ Ioo lo hi:=by
      rcases hbdd_img with h | h
      · exact ⟨a+c₀, b+c₀, by linarith, h⟩
      · exact ⟨-(b+c₀), -(a+c₀), by linarith, h⟩
    obtain ⟨lo, hi, hlen, hsub_lh⟩:=hspan_le
    have hbdd_l : BddBelow (θ₁ '' Ioo 0 L):=⟨lo, by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).1.le⟩
    have hbdd_r : BddAbove (θ₁ '' Ioo 0 L):=⟨hi, by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).2.le⟩
    set θlo:=sInf (θ₁ '' Ioo 0 L); set θhi:=sSup (θ₁ '' Ioo 0 L)
    have hθ_ne : (θ₁ '' Ioo 0 L).Nonempty:=⟨θ₁ (L/2), L/2, ⟨by linarith, by linarith⟩, rfl⟩
    have hθlo_lim : Tendsto θ₁ (𝓝[>] 0) (𝓝 θlo) :=
      tendsto_order.mpr ⟨fun y hy => by
          filter_upwards [Ioo_mem_nhdsGT hL_pos] with s hs; exact hy.trans_le (csInf_le hbdd_l ⟨s, hs, rfl⟩),
        fun y hy => by
          obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩:=exists_lt_of_csInf_lt hθ_ne hy
          filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
          exact (hθ₁_mono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2).trans hlt⟩
    have hθhi_lim : Tendsto θ₁ (𝓝[<] L) (𝓝 θhi) :=
      tendsto_order.mpr ⟨fun y hy => by
          obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩:=exists_lt_of_lt_csSup hθ_ne hy
          filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
          exact hgt.trans (hθ₁_mono ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1),
        fun y hy => by
          filter_upwards [Ioo_mem_nhdsLT hL_pos] with s hs; exact (le_csSup hbdd_r ⟨s, hs, rfl⟩).trans_lt hy⟩
    have hθ_diff_pos : 0 < θhi - θlo:=by
      have h1 : θlo ≤ θ₁ (L/3):=csInf_le hbdd_l ⟨L/3, ⟨by linarith, by linarith⟩, rfl⟩
      have h2 : θ₁ (L/3) < θ₁ (2*L/3):=hθ₁_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have h3 : θ₁ (2*L/3) ≤ θhi:=le_csSup hbdd_r ⟨2*L/3, ⟨by linarith, by linarith⟩, rfl⟩
      linarith
    have hθ_diff_le : θhi - θlo ≤ 2*π:=by
      have h1 : lo ≤ θlo:=le_csInf hθ_ne (by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).1.le)
      have h2 : θhi ≤ hi:=csSup_le hθ_ne (by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).2.le)
      linarith
    obtain ⟨E, hE_raw⟩:=el_energy_const hd1 hd2 hnz
    have hE : ∀ s ∈ Ioo 0 L, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ₁ s) ^ 2) +
        (ψs.energy/2)*(R s) ^ 2 + μ₀*Real.cos (θ₁ s)=E:=fun s hs => by
      have he:=hE_raw s hs
      rw [hkin₁ s hs]
      have hμs : inner ℝ μ (H1Per.signVec (ψs.eval s)) = μ₀*Real.cos (θ₁ s):=by
        rw [hμ_eq, real_inner_smul_left, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right,
          (hpol₁ s hs).1]; dsimp only [R]; rw [inv_mul_cancel_left₀ (hR_pos s hs).ne']
      rwa [hμs] at he
    have hsin_lo : Real.sin θlo=0 :=
      (dshape_asy_at_zero hL_pos hpos hμ₀_pos hR_pos hR_lim0 hRd hR'₁d hθ₁d hθ₁_pos hθlo_lim hθ₁c hJ₁d hE).1
    have hsin_hi : Real.sin θhi=0:=by
      let Rr : ℝ → ℝ:=fun t => R (L-t)
      let Rr' : ℝ → ℝ:=fun t => -R' (L-t)
      let θr : ℝ → ℝ:=fun t => -θ₁ (L-t)
      have hrm : ∀ t ∈ Ioo 0 L, L-t ∈ Ioo 0 L:=fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hsd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => L-x) (-1) t:=fun t => by
        have:=(hasDerivAt_const t L).sub (hasDerivAt_id t); rwa [zero_sub] at this
      have hθr_d : ∀ t ∈ Ioo 0 L, HasDerivAt θr (deriv θ₁ (L-t)) t:=fun t ht => by
        have h1:=HasDerivAt.scomp (𝕜:=ℝ) t (hθ₁d (L-t) (hrm t ht)) (hsd t)
        exact (hda_neg (by simpa [Function.comp_def, neg_one_smul] using h1)).congr_deriv (neg_neg _)
      have hθr_der : ∀ t ∈ Ioo 0 L, deriv θr t=deriv θ₁ (L-t):=fun t ht => (hθr_d t ht).deriv
      have hsub_lim : Tendsto (fun t : ℝ => L-t) (𝓝[>] 0) (𝓝[<] L) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
              simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x:=L)).sub hid)
          (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by show L-t < L; linarith only [ht])
      have h1:=dshape_asy_at_zero (R:=Rr) (R':=Rr') (θ:=θr) (E:=E) hL_pos hpos hμ₀_pos
        (fun t ht => hR_pos (L-t) (hrm t ht))
        (hR_limL.comp hsub_lim)
        (fun t ht => (HasDerivAt.scomp (𝕜:=ℝ) t (hRd (L-t) (hrm t ht)) (hsd t)).congr_deriv (by dsimp only [Rr']; simp only [neg_one_smul]))
        (fun t ht => by
          have h1s : HasDerivAt (fun x => R' (L-x)) (-(R (L-t)*(deriv θ₁ (L-t)) ^ 2 - ψs.energy*R (L-t))) t:=by
            simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t (hR'₁d (L-t) (hrm t ht)) (hsd t)
          exact (hda_neg h1s).congr_deriv (by rw [hθr_der t ht, neg_neg]))
        (fun t ht => by rw [hθr_der t ht]; exact hθr_d t ht)
        (fun t ht => by rw [hθr_der t ht]; exact hθ₁_pos _ (hrm t ht))
        (by exact (hθhi_lim.comp hsub_lim).neg)
        ((hθ₁c.comp (continuous_const.sub continuous_id).continuousOn hrm).congr (fun t ht => hθr_der t ht))
        (fun t ht => by
          have hev : (fun x => (Rr x) ^ 2*deriv θr x) =ᶠ[𝓝 t] fun x => (R (L-x)) ^ 2*deriv θ₁ (L-x) :=
            eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx => by dsimp only [Rr]; rw [hθr_der x hx]
          have hcomp : HasDerivAt (fun x => (R (L-x)) ^ 2*deriv θ₁ (L-x)) (-(μ₀*Real.sin (θ₁ (L-t)))) t:=by
            simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t (hJ₁d (L-t) (hrm t ht)) (hsd t)
          exact (hcomp.congr_of_eventuallyEq hev).congr_deriv (by dsimp only [θr]; rw [Real.sin_neg]; ring))
        (fun t ht => by simp only [Rr, Rr', θr, hθr_der t ht, neg_sq, Real.cos_neg]; exact hE _ (hrm t ht))
      simpa [Real.sin_neg] using h1.1
    have hJ_lim0 : Tendsto (fun s => (R s) ^ 2*deriv θ₁ s) (𝓝[>] 0) (𝓝 0):=by
      set B : ℝ:=√ (2*(max E 0 + μ₀))
      have hbd : ∀ s ∈ Ioo 0 L, |(R s) ^ 2*deriv θ₁ s| ≤ R s*B:=fun s hs => by
        rw [abs_of_pos (mul_pos (sq_pos_of_pos (hR_pos s hs)) (hθ₁_pos s hs))]
        have hsq : (R s*deriv θ₁ s) ^ 2 ≤ B ^ 2:=by
          rw [Real.sq_sqrt (by linarith [le_max_right E 0, hμ₀_pos])]
          have:=hE s hs; have:=Real.neg_one_le_cos (θ₁ s)
          nlinarith [sq_nonneg (R' s), sq_nonneg (R s), hpos, le_max_left E 0]
        have h1 : R s*deriv θ₁ s ≤ B:=by nlinarith [mul_nonneg (hR_pos s hs).le (hθ₁_pos s hs).le, Real.sqrt_nonneg (2*(max E 0 + μ₀))]
        calc (R s) ^ 2*deriv θ₁ s=R s*(R s*deriv θ₁ s):=by ring
          _ ≤ R s*B:=mul_le_mul_of_nonneg_left h1 (hR_pos s hs).le
      exact squeeze_zero_norm' (eventually_of_mem (Ioo_mem_nhdsGT hL_pos) fun s hs => by simpa [Real.norm_eq_abs] using hbd s hs)
        (by simpa [zero_mul] using hR_lim0.mul_const B)
    obtain ⟨klo, hklo⟩:=Real.sin_eq_zero_iff.mp hsin_lo
    obtain ⟨khi, hkhi⟩:=Real.sin_eq_zero_iff.mp hsin_hi
    have hklo_even : Even klo:=by
      by_contra hodd; rw [Int.not_even_iff_odd] at hodd
      have hθ_ev:=hθlo_lim.eventually (gt_mem_nhds (by linarith [Real.pi_pos] : θlo < θlo+π))
      rw [eventually_nhdsWithin_iff] at hθ_ev
      obtain ⟨δ, hδ, hδp⟩:=Metric.eventually_nhds_iff.mp hθ_ev
      set s₁:=min (δ / 2) (L/2)
      have hs₁_in : s₁ ∈ Ioo 0 L:=⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hneg_sin : ∀ t ∈ Ioo 0 s₁, Real.sin (θ₁ t) < 0:=fun t ht => by
        have hlo_t : θlo < θ₁ t:=lt_of_le_of_lt (csInf_le hbdd_l ⟨t/2, ⟨by linarith [ht.1], by linarith [ht.2, hs₁_in.2]⟩, rfl⟩)
          (hθ₁_mono ⟨by linarith [ht.1], by linarith [ht.2, hs₁_in.2]⟩ ⟨ht.1, ht.2.trans hs₁_in.2⟩ (by linarith [ht.1]))
        have hhi_t : θ₁ t < θlo+π:=hδp (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2, min_le_left (δ / 2) (L/2)]) ht.1
        obtain ⟨j, rfl⟩:=hodd
        rw [← hklo] at hlo_t hhi_t
        have : θ₁ t=(θ₁ t-2*((j : ℝ)+1)*π)+((j+1 : ℤ) : ℝ)*(2*π):=by push_cast; ring
        rw [this, Real.sin_add_int_mul_two_pi]
        push_cast at hlo_t hhi_t
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hhi_t]) (by linarith only [hlo_t])
      have hJ_dec : ∀ t ∈ Ioo 0 s₁, HasDerivAt (fun x => (R x) ^ 2*deriv θ₁ x) (μ₀*Real.sin (θ₁ t)) t :=
        fun t ht => hJ₁d t ⟨ht.1, ht.2.trans hs₁_in.2⟩
      have hanti : StrictAntiOn (fun x => (R x) ^ 2*deriv θ₁ x) (Ioo 0 s₁) :=
        strictAntiOn_of_deriv_neg (convex_Ioo 0 s₁)
          (fun t ht => (hJ_dec t ht).continuousAt.continuousWithinAt)
          (fun t ht => by
            have ht' : t ∈ Ioo 0 s₁:=by simpa [interior_Ioo] using ht
            rw [(hJ_dec t ht').deriv]; exact mul_neg_of_pos_of_neg hμ₀_pos (hneg_sin t ht'))
      have hle_0 : (R (s₁/2)) ^ 2*deriv θ₁ (s₁/2) ≤ 0 :=
        ge_of_tendsto hJ_lim0 (eventually_of_mem (Ioo_mem_nhdsGT (by linarith [hs₁_in.1] : 0 < s₁/2)) fun t ht =>
          (hanti ⟨ht.1, by linarith [ht.2, hs₁_in.1]⟩ ⟨by linarith [hs₁_in.1], by linarith [hs₁_in.1]⟩ ht.2).le)
      linarith [mul_pos (sq_pos_of_pos (hR_pos (s₁/2) ⟨by linarith [hs₁_in.1], by linarith [hs₁_in.2]⟩))
        (hθ₁_pos (s₁/2) ⟨by linarith [hs₁_in.1], by linarith [hs₁_in.2]⟩)]
    obtain ⟨k0, rfl⟩:=hklo_even
    let θ : ℝ → ℝ:=fun s => θ₁ s-(k0 : ℝ)*(2*π)
    have hθ_lo : Tendsto θ (𝓝[>] 0) (𝓝 0):=by
      have h0 : θlo=(k0 : ℝ)*(2*π):=by rw [← hklo]; push_cast; ring
      simpa [θ, h0, sub_self] using hθlo_lim.sub_const ((k0 : ℝ)*(2*π))
    have hθ_hi_eq : θhi-(k0 : ℝ)*(2*π)=π ∨ θhi-(k0 : ℝ)*(2*π)=2*π:=by
      have h0 : θlo=(k0 : ℝ)*(2*π):=by rw [← hklo]; push_cast; ring
      have hd_eq : θhi-(k0 : ℝ)*(2*π)=((khi-2*k0 : ℤ) : ℝ)*π:=by
        rw [← hkhi]; push_cast; ring
      have h1 : (0 : ℤ) < khi-2*k0:=by exact_mod_cast (by nlinarith [hθ_diff_pos, h0, hd_eq, Real.pi_pos] : (0 : ℝ) < (khi-2*k0 : ℤ))
      have h2 : khi-2*k0 ≤ 2:=by exact_mod_cast (by nlinarith [hθ_diff_le, h0, hd_eq, Real.pi_pos] : ((khi-2*k0 : ℤ) : ℝ) ≤ 2)
      have : khi-2*k0=1 ∨ khi-2*k0=2:=by omega
      rcases this with h | h <;> rw [hd_eq, h] <;> simp
    have hcos_eq : ∫ s in (0 : ℝ)..L, Real.cos (θ s) = -(2*π-L):=by
      have hclm:=(innerSL ℝ e₁).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL_pos.le).mpr
          (((MemLp.of_bound hum 1 hubd).integrable one_le_two).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) |>.congr
            (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) huB_ae.symm)))
      have heq_l : ∫ s in (0 : ℝ)..L, inner ℝ e₁ (uB s) = ∫ s in (0 : ℝ)..L, Real.cos (θ s):=by
        rw [integral_of_le hL_pos.le, integral_of_le hL_pos.le,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
        rw [huB_eq_Ioo s hs, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right, (hpol₁ s hs).1]
        dsimp only [θ, R]; rw [Real.cos_sub_int_mul_two_pi, inv_mul_cancel_left₀ (hR_pos s hs).ne']
      rw [← heq_l, show ∫ s in (0 : ℝ)..L, inner ℝ e₁ (uB s)=inner ℝ e₁ (∫ s in (0 : ℝ)..L, uB s) by simpa [innerSL_apply_apply] using hclm,
        show ∫ s in (0 : ℝ)..L, uB s = Γ L from rfl, hΓ_L, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
    have hsin_eq : ∫ s in (0 : ℝ)..L, Real.sin (θ s)=0:=by
      have hclm:=(innerSL ℝ e₂).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL_pos.le).mpr
          (((MemLp.of_bound hum 1 hubd).integrable one_le_two).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) |>.congr
            (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) huB_ae.symm)))
      have heq_l : ∫ s in (0 : ℝ)..L, inner ℝ e₂ (uB s) = ∫ s in (0 : ℝ)..L, Real.sin (θ s):=by
        rw [integral_of_le hL_pos.le, integral_of_le hL_pos.le,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
        rw [huB_eq_Ioo s hs, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right, (hpol₁ s hs).2]
        dsimp only [θ, R]; rw [Real.sin_sub_int_mul_two_pi, inv_mul_cancel_left₀ (hR_pos s hs).ne']
      rw [← heq_l, show ∫ s in (0 : ℝ)..L, inner ℝ e₂ (uB s)=inner ℝ e₂ (∫ s in (0 : ℝ)..L, uB s) by simpa [innerSL_apply_apply] using hclm,
        show ∫ s in (0 : ℝ)..L, uB s = Γ L from rfl, hΓ_L, real_inner_smul_right, real_inner_comm e₁ e₂, h12, mul_zero]
    have hθ_hi_2pi : θhi-(k0 : ℝ)*(2*π)=2*π:=hθ_hi_eq.resolve_left fun hpi => by
      have hpos_sin : ∀ s ∈ Ioo 0 L, 0 < Real.sin (θ s):=fun s hs => by
        have h0 : θlo=(k0 : ℝ)*(2*π):=by rw [← hklo]; push_cast; ring
        have h1 : 0 < θ s:=by
          have:=lt_of_le_of_lt (csInf_le hbdd_l ⟨s/2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)
            (hθ₁_mono ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs (by linarith [hs.1]))
          dsimp only [θ]; linarith
        have h2 : θ s < π:=by
          have:=lt_of_lt_of_le (hθ₁_mono hs ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩ (by linarith [hs.2] : s < (s+L)/2))
            (le_csSup hbdd_r ⟨(s+L)/2, ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩, rfl⟩)
          dsimp only [θ]; linarith
        exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      have hgt0 : 0 < ∫ s in (0 : ℝ)..L, Real.sin (θ s):=by
        rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have hθ_i : IntegrableOn (fun s => Real.sin (θ s)) (Ioo 0 L) :=
          IntegrableOn.mono_set (integrableOn_const (C:=1) (hs:=measure_Ioo_lt_top.ne)) Subset.rfl |>.mono'
            ((Real.continuous_sin.comp_continuousOn (fun s hs => ((hθ₁d s hs).sub_const _).continuousAt.continuousWithinAt)).aestronglyMeasurable isOpen_Ioo.measurableSet)
            (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
        refine setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun s hs => (hpos_sin s hs).le) hθ_i |>.mpr ?_
        have hsub : Ioo 0 L ⊆ Function.support (fun s => Real.sin (θ s)) ∩ Ioo 0 L:=fun s hs => ⟨(hpos_sin s hs).ne', hs⟩
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hL_pos) (measure_mono hsub)
      linarith
    have hθ_hi : Tendsto θ (𝓝[<] L) (𝓝 (2*π)):=by
      simpa [θ, hθ_hi_2pi] using hθhi_lim.sub_const ((k0 : ℝ)*(2*π))
    have hθ_der : ∀ s ∈ Ioo 0 L, deriv θ s=deriv θ₁ s:=fun s hs => ((hθ₁d s hs).sub_const _).deriv
    have hmass_eq : ∫ s in (0 : ℝ)..L, (R s) ^ 2=1:=hmass_B
    have henergy_eq : ∫ s in (0 : ℝ)..L, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) = ψs.energy:=by
      rw [← henergy_B, integral_of_le hL_pos.le, integral_of_le hL_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by rw [hθ_der s hs, hkin₁ s hs]
    exact ⟨e₂, R, R', θ, E, he₂, h12, hR_pos, hR_lim0, hR_limL, hRd,
      fun s hs => by rw [hθ_der s hs]; exact hR'₁d s hs,
      fun s hs => by rw [hθ_der s hs]; exact (hθ₁d s hs).sub_const _,
      fun s hs => by rw [hθ_der s hs]; exact hθ₁_pos s hs,
      hθ_lo, hθ_hi, hθ₁c.congr hθ_der,
      fun s hs => by
        have hev : (fun t => (R t) ^ 2*deriv θ t) =ᶠ[𝓝 s] fun t => (R t) ^ 2*deriv θ₁ t :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by dsimp only; rw [hθ_der t ht]
        exact ((hJ₁d s hs).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [θ]; rw [Real.sin_sub_int_mul_two_pi]),
      fun s hs => by rw [hθ_der s hs]; dsimp only [θ]; rw [Real.cos_sub_int_mul_two_pi]; exact hE s hs,
      hcos_eq, hsin_eq, hmass_eq, henergy_eq⟩
  rcases hθ₀_strict with hpos' | hneg'
  · have hθ_img : θ₀ '' Ioo 0 L ⊆ Ioo (a+c₀) (b+c₀):=by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
      rw [hc₀ α hα]; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hθ_ex : ∀ s ∈ Ioo 0 L, ∃ α ∈ Ioo a b, θ₀ s = θ₀ (f α) ∨ θ₀ s = -θ₀ (f α):=fun s hs => by
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs; exact ⟨α, hα, Or.inl rfl⟩
    exact finish_pos e₂₀ θ₀ he₂₀ h12₀ hθ₀d hpos' hθ₀c hJ₀d hpol₀ hR'd0 hkin0 hθ_ex (Or.inl hθ_img)
  · have hθ_img : (fun s => -θ₀ s) '' Ioo 0 L ⊆ Ioo (-(b+c₀)) (-(a+c₀)):=by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
      dsimp only; rw [hc₀ α hα]; exact ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hθ_ex : ∀ s ∈ Ioo 0 L, ∃ α ∈ Ioo a b, -θ₀ s = θ₀ (f α) ∨ -θ₀ s = -θ₀ (f α):=fun s hs => by
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs; exact ⟨α, hα, Or.inr rfl⟩
    exact finish_pos (-e₂₀) (fun s => -θ₀ s) (by rw [norm_neg, he₂₀]) (by rw [inner_neg_right, h12₀, neg_zero])
      (fun s hs => (hda_neg (hθ₀d s hs)).congr_deriv (hda_neg (hθ₀d s hs)).deriv.symm)
      (fun s hs => by rw [(hda_neg (hθ₀d s hs)).deriv]; linarith [hneg' s hs])
      (hθ₀c.neg.congr fun s hs => (hda_neg (hθ₀d s hs)).deriv)
      (fun s hs => by
        have hev : (fun t => (R t) ^ 2*deriv (fun x => -θ₀ x) t) =ᶠ[𝓝 s] fun t => -((R t) ^ 2*deriv θ₀ t) :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by dsimp only; rw [(hda_neg (hθ₀d t ht)).deriv]; ring
        exact ((hda_neg (hJ₀d s hs)).congr_of_eventuallyEq hev).congr_deriv (by rw [Real.sin_neg]; ring))
      (fun s hs => ⟨by rw [Real.cos_neg]; exact (hpol₀ s hs).1, by rw [inner_neg_left, Real.sin_neg, mul_neg, (hpol₀ s hs).2]⟩)
      (fun s hs => by
        have heq_d : deriv (fun x => -θ₀ x) s = -deriv θ₀ s:=(hda_neg (hθ₀d s hs)).deriv
        rw [heq_d, neg_sq]; exact hR'd0 s hs)
      (fun s hs => by
        have heq_d : deriv (fun x => -θ₀ x) s = -deriv θ₀ s:=(hda_neg (hθ₀d s hs)).deriv
        rw [heq_d, neg_sq]; exact hkin0 s hs)
      hθ_ex (Or.inr hθ_img)
end ConvexPolarB
section DShapeSpline
set_option maxHeartbeats 800000 in
lemma cubic_spline_arc {σ R₀ θ_σ : ℝ} (hσ : 0 < σ) (hR₀ : 0 < R₀)
    (hθ_nn : 0 ≤ θ_σ) (hθ_sm : θ_σ ≤ 1/200)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 σ))
    (hθ_bd : ∀ s ∈ Icc 0 σ, 0 ≤ θ s ∧ θ s ≤ θ_σ) (hθ_end : θ σ = θ_σ) :
    ∃ (L_spl : ℝ) (ψ g : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < L_spl ∧
      |L_spl - σ| ≤ 10000 * σ * θ_σ ^ 2 ∧
      ContinuousOn g (Icc 0 L_spl) ∧
      (∀ u ∈ Icc 0 L_spl, ψ u = ψ 0 + ∫ t in (0 : ℝ)..u, g t) ∧
      ψ 0=R₀ • EuclideanSpace.single 0 (1 : ℝ) ∧
      ψ L_spl=R₀ • (Real.cos θ_σ • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin θ_σ • EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∀ u ∈ Icc 0 L_spl, ‖ψ u‖=R₀) ∧
      (∫ u in (0 : ℝ)..L_spl, H1Per.signVec (ψ u) =
        (∫ s in (0 : ℝ)..σ, Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in (0 : ℝ)..σ, Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ)) ∧
      ∫ u in (0 : ℝ)..L_spl, ‖g u‖ ^ 2 ≤ 500000*(R₀ / σ) ^ 2 * σ * θ_σ ^ 2:=by
  set x₀ : ℝ:=∫ s in (0 : ℝ)..σ, Real.cos (θ s)
  set y₀ : ℝ:=∫ s in (0 : ℝ)..σ, Real.sin (θ s)
  set m : ℝ:=Real.tan θ_σ
  have hcos_lb : ∀ s ∈ Icc 0 σ, 1 - θ_σ ^ 2/2 ≤ Real.cos (θ s):=fun s hs => by
    have hc:=Real.cos_two_mul (θ s/2); rw [show 2*(θ s/2) = θ s by ring] at hc
    have hsn:=Real.abs_sin_le_abs (x:=θ s/2)
    have hsq : Real.sin (θ s/2) ^ 2 ≤ (θ s/2) ^ 2:=by
      rw [← sq_abs (Real.sin _), ← sq_abs (θ s/2)]; exact pow_le_pow_left₀ (abs_nonneg _) hsn 2
    have hθ2 : (θ s) ^ 2 ≤ θ_σ ^ 2:=pow_le_pow_left₀ (hθ_bd s hs).1 (hθ_bd s hs).2 2
    linarith [Real.cos_sq_add_sin_sq (θ s/2)]
  have hcos_θσ : 1/2 ≤ Real.cos θ_σ:=by
    have:=hcos_lb σ ⟨hσ.le, le_rfl⟩; rw [hθ_end] at this; nlinarith
  have hx₀_lb : σ * (1 - θ_σ ^ 2/2) ≤ x₀:=by
    have:=intervalIntegral.integral_mono_on hσ.le (intervalIntegrable_const (μ:=volume))
      ((Real.continuous_cos.comp_continuousOn hθ_cont).intervalIntegrable_of_Icc hσ.le) hcos_lb
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this; exact this
  have hθ2_le : θ_σ ^ 2 ≤ (1/200 : ℝ) ^ 2:=pow_le_pow_left₀ hθ_nn hθ_sm 2
  have hx₀_half : σ / 2 ≤ x₀:=by nlinarith only [hx₀_lb, hσ, hθ2_le]
  have hx₀_pos : 0 < x₀:=by linarith
  have hx₀_ub : x₀ ≤ σ:=by
    have:=intervalIntegral.integral_mono_on hσ.le
      ((Real.continuous_cos.comp_continuousOn hθ_cont).intervalIntegrable_of_Icc hσ.le)
      (intervalIntegrable_const (μ:=volume)) fun s _ => Real.cos_le_one _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this; exact this
  have hy₀_nn : 0 ≤ y₀:=intervalIntegral.integral_nonneg hσ.le fun s hs =>
    Real.sin_nonneg_of_nonneg_of_le_pi (hθ_bd s hs).1 (by linarith [(hθ_bd s hs).2, Real.pi_gt_three])
  have hy₀_ub : y₀ ≤ σ * θ_σ:=by
    have:=intervalIntegral.integral_mono_on hσ.le
      ((Real.continuous_sin.comp_continuousOn hθ_cont).intervalIntegrable_of_Icc hσ.le)
      (intervalIntegrable_const (μ:=volume)) fun s hs =>
        (Real.sin_le (hθ_bd s hs).1).trans (hθ_bd s hs).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this; exact this
  have hm_nn : 0 ≤ m:=by dsimp only [m]; rw [Real.tan_eq_sin_div_cos]; exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith only [hθ_sm, Real.pi_gt_three])) (by linarith only [hcos_θσ])
  have hm_ub : m ≤ 2 * θ_σ:=by
    dsimp only [m]; rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith only [hcos_θσ] : 0 < Real.cos θ_σ)]
    have hsn : Real.sin θ_σ ≤ θ_σ:=Real.sin_le hθ_nn
    nlinarith
  set k₂ : ℝ:=(3*y₀-m*x₀)/x₀ ^ 2
  set k₃ : ℝ:=(m*x₀-2*y₀)/x₀ ^ 3
  let f : ℝ → ℝ:=fun x => k₂*x ^ 2+k₃*x ^ 3
  let f' : ℝ → ℝ:=fun x => 2*k₂*x+3*k₃*x ^ 2
  let f'' : ℝ → ℝ:=fun x => 2*k₂+6*k₃*x
  have hk₂_bd : |k₂| ≤ 20 * θ_σ / σ:=by
    dsimp only [k₂]; rw [abs_div, abs_of_pos (sq_pos_of_pos hx₀_pos)]
    have hnum : |3*y₀-m*x₀| ≤ 5 * σ * θ_σ:=by
      rw [abs_le]; constructor <;> nlinarith
    calc |3*y₀-m*x₀| / x₀ ^ 2 ≤ (5 * σ * θ_σ)/(σ / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ (by linarith) hx₀_half 2)
      _=20 * θ_σ / σ:=by field_simp [hσ.ne']; ring
  have hk₃_bd : |k₃| ≤ 32 * θ_σ / σ ^ 2:=by
    dsimp only [k₃]; rw [abs_div, abs_of_pos (pow_pos hx₀_pos 3)]
    have hnum : |m*x₀-2*y₀| ≤ 4 * σ * θ_σ:=by
      rw [abs_le]; constructor <;> nlinarith
    calc |m*x₀-2*y₀| / x₀ ^ 3 ≤ (4 * σ * θ_σ)/(σ / 2) ^ 3 :=
          div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ (by linarith) hx₀_half 3)
      _=32 * θ_σ / σ ^ 2:=by field_simp [hσ.ne']; ring
  have hf'_bd : ∀ x ∈ Icc 0 x₀, |f' x| ≤ 136 * θ_σ:=fun x hx => by
    have hx_le : x ≤ σ:=hx.2.trans hx₀_ub
    calc |2*k₂*x+3*k₃*x ^ 2|
        ≤ 2 * |k₂| * x+3 * |k₃| * x ^ 2:=by
          refine (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_nonneg hx.1, abs_of_nonneg (sq_nonneg x)])
      _ ≤ 2*(20 * θ_σ / σ) * σ + 3*(32 * θ_σ / σ ^ 2) * σ ^ 2 :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hk₂_bd two_pos.le) hx_le hx.1 (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hk₃_bd (by norm_num)) (pow_le_pow_left₀ hx.1 hx_le 2) (sq_nonneg x) (by positivity))
      _=136 * θ_σ:=by field_simp [hσ.ne']; ring
  have hf''_bd : ∀ x ∈ Icc 0 x₀, |f'' x| ≤ 232 * θ_σ / σ:=fun x hx => by
    have hx_le : x ≤ σ:=hx.2.trans hx₀_ub
    calc |2*k₂+6*k₃*x|
        ≤ 2 * |k₂| + 6 * |k₃| * x:=by
          refine (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 6),
              abs_of_nonneg hx.1])
      _ ≤ 2*(20 * θ_σ / σ)+6*(32 * θ_σ / σ ^ 2) * σ :=
          add_le_add (mul_le_mul_of_nonneg_left hk₂_bd two_pos.le)
            (mul_le_mul (mul_le_mul_of_nonneg_left hk₃_bd (by norm_num)) hx_le hx.1 (by positivity))
      _=232 * θ_σ / σ:=by field_simp [hσ.ne']; ring
  have hf_d : ∀ x, HasDerivAt f (f' x) x:=fun x =>
    ((((hasDerivAt_id x).pow 2).const_mul k₂).add (((hasDerivAt_id x).pow 3).const_mul k₃)).congr_deriv (by dsimp only [f']; norm_num; ring)
  have hf'_d : ∀ x, HasDerivAt f' (f'' x) x:=fun x =>
    (((hasDerivAt_id x).const_mul (2*k₂)).add (((hasDerivAt_id x).pow 2).const_mul (3*k₃))).congr_deriv (by dsimp only [f'']; norm_num; ring)
  let spd : ℝ → ℝ:=fun x => √ (1+(f' x) ^ 2)
  have hspd_ge : ∀ x, 1 ≤ spd x:=fun x => by
    rw [show (1 : ℝ)=√ 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (f' x)])
  have hspd_cont : Continuous spd:=by fun_prop
  let sMap : ℝ → ℝ:=fun x => ∫ t in (0 : ℝ)..x, spd t
  have hsMap_d : ∀ x, HasDerivAt sMap (spd x) x:=fun x =>
    integral_hasDerivAt_right (hspd_cont.intervalIntegrable 0 x)
      (hspd_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hspd_cont.continuousAt
  have hsMap_mono : StrictMono sMap:=strictMono_of_deriv_pos fun x => by
    rw [(hsMap_d x).deriv]; linarith [hspd_ge x]
  set L_spl : ℝ:=sMap x₀
  have hL_ge : x₀ ≤ L_spl:=by
    have:=intervalIntegral.integral_mono_on (μ:=volume) hx₀_pos.le intervalIntegrable_const
      (hspd_cont.intervalIntegrable 0 x₀) fun x _ => hspd_ge x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this; exact this
  have hL_pos : 0 < L_spl:=lt_of_lt_of_le hx₀_pos hL_ge
  have hL_ub : L_spl ≤ x₀+9248 * σ * θ_σ ^ 2:=by
    have hpt : ∀ x ∈ Icc 0 x₀, spd x ≤ 1+(f' x) ^ 2/2:=fun x _ => by
      have hnn : 0 ≤ 1+(f' x) ^ 2/2:=by positivity
      calc spd x=√ (1+(f' x) ^ 2):=rfl
        _ ≤ √ ((1+(f' x) ^ 2/2) ^ 2):=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((f' x) ^ 2)])
        _=1+(f' x) ^ 2/2:=Real.sqrt_sq hnn
    have h1 : L_spl ≤ ∫ x in (0 : ℝ)..x₀, (1+(136 * θ_σ) ^ 2/2) :=
      intervalIntegral.integral_mono_on hx₀_pos.le (hspd_cont.intervalIntegrable 0 x₀) intervalIntegrable_const fun x hx =>
        (hpt x hx).trans (by
          have:=pow_le_pow_left₀ (abs_nonneg _) (hf'_bd x hx) 2; rw [sq_abs] at this; linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    nlinarith [hx₀_ub, sq_nonneg θ_σ]
  have hL_diff : |L_spl - σ| ≤ 10000 * σ * θ_σ ^ 2:=by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg θ_σ]
  have hL_le_2σ : L_spl ≤ 2 * σ:=by nlinarith [sq_nonneg θ_σ]
  have hsurj : ∀ u ∈ Icc 0 L_spl, ∃ x ∈ Icc 0 x₀, sMap x=u:=fun u hu =>
    intermediate_value_Icc hx₀_pos.le (continuous_iff_continuousAt.mpr fun x => (hsMap_d x).continuousAt).continuousOn
      (by simpa [sMap] using hu)
  let xOf : ℝ → ℝ:=fun u =>
    if h : u ∈ Icc 0 L_spl then (hsurj u h).choose else 0
  have hxOf_spec : ∀ u ∈ Icc 0 L_spl, xOf u ∈ Icc 0 x₀ ∧ sMap (xOf u)=u:=fun u hu => by
    simp only [xOf, dif_pos hu]; exact (hsurj u hu).choose_spec
  have hxOf_0 : xOf 0=0:=hsMap_mono.injective (by rw [(hxOf_spec 0 ⟨le_rfl, hL_pos.le⟩).2]; simp [sMap])
  have hxOf_L : xOf L_spl=x₀:=hsMap_mono.injective (by rw [(hxOf_spec L_spl ⟨hL_pos.le, le_rfl⟩).2])
  have hxOf_cont : ContinuousOn xOf (Icc 0 L_spl):=by
    rw [continuousOn_iff_continuous_restrict]
    have hsMap_cont : Continuous sMap:=continuous_iff_continuousAt.mpr fun x => (hsMap_d x).continuousAt
    let f : Icc (0 : ℝ) x₀ → Icc (0 : ℝ) L_spl:=fun x =>
      ⟨sMap x.1, by simpa [sMap] using hsMap_mono.monotone x.2.1, hsMap_mono.monotone x.2.2⟩
    have hf_cont : Continuous f:=hsMap_cont.comp continuous_subtype_val |>.subtype_mk _
    have hf_bij : Function.Bijective f :=
      ⟨fun a b h => Subtype.ext (hsMap_mono.injective (congrArg Subtype.val h)),
       fun u => let ⟨x, hx, hux⟩:=hsurj u.1 u.2; ⟨⟨x, hx⟩, Subtype.ext hux⟩⟩
    let e:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f hf_bij) hf_cont
    have heq : (Icc (0 : ℝ) L_spl).restrict xOf=fun u => (e.symm u).1:=by
      ext u
      have h1 : sMap (e.symm u).1=u.1:=congrArg Subtype.val (e.apply_symm_apply u)
      exact hsMap_mono.injective ((hxOf_spec u.1 u.2).2.trans h1.symm)
    change Continuous ((Icc (0 : ℝ) L_spl).restrict xOf); rw [heq]; exact continuous_subtype_val.comp e.symm.continuous
  have hxOf_d : ∀ u ∈ Ioo 0 L_spl, HasDerivAt xOf (1/spd (xOf u)) u:=fun u hu => by
    have hpos_s : spd (xOf u) ≠ 0:=by linarith [hspd_ge (xOf u)]
    exact (one_div (spd (xOf u))) ▸ HasDerivAt.of_local_left_inverse
      (hxOf_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)) (hsMap_d (xOf u)) hpos_s
      (eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun v hv => (hxOf_spec v hv).2)
  let e0 : EuclideanSpace ℝ (Fin 2):=EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2):=EuclideanSpace.single 1 (1 : ℝ)
  let Tvec : ℝ → EuclideanSpace ℝ (Fin 2):=fun x => (1/spd x) • e0+(f' x/spd x) • e1
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2):=fun u => R₀ • Tvec (xOf u)
  let g : ℝ → EuclideanSpace ℝ (Fin 2):=fun u =>
    let x:=xOf u
    (R₀*f'' x/(spd x) ^ 4) • (-(f' x) • e0+e1)
  have hT_norm : ∀ x, ‖Tvec x‖=1:=fun x => by
    have hsq : ‖Tvec x‖ ^ 2=1:=by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Tvec, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Fin.isValue, ↓reduceIte, Fin.zero_ne_one, (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, zero_add,
        Real.norm_eq_abs, sq_abs]
      have hsp_sq : (spd x) ^ 2=1+(f' x) ^ 2:=Real.sq_sqrt (by positivity)
      field_simp [(by linarith [hspd_ge x] : spd x ≠ 0)]; linarith only [hsp_sq]
    nlinarith [norm_nonneg (Tvec x)]
  have hg_cont : ContinuousOn g (Icc 0 L_spl):=by
    have hspd_c : ContinuousOn (fun u => spd (xOf u)) (Icc 0 L_spl):=hspd_cont.comp_continuousOn hxOf_cont
    have hf'_c : ContinuousOn (fun u => f' (xOf u)) (Icc 0 L_spl):=(by fun_prop : Continuous f').comp_continuousOn hxOf_cont
    have hf''_c : ContinuousOn (fun u => f'' (xOf u)) (Icc 0 L_spl):=(by fun_prop : Continuous f'').comp_continuousOn hxOf_cont
    exact ((continuousOn_const.mul hf''_c).div (hspd_c.pow 4) (fun u _ => pow_ne_zero 4 (by linarith [hspd_ge (xOf u)]))).smul
      ((hf'_c.neg.smul continuousOn_const).add continuousOn_const)
  have hψ_d : ∀ u ∈ Ioo 0 L_spl, HasDerivAt ψ (g u) u:=fun u hu => by
    set x:=xOf u
    have hsp_ne : spd x ≠ 0:=by linarith [hspd_ge x]
    have hsp_sq : (spd x) ^ 2=1+(f' x) ^ 2:=Real.sq_sqrt (by positivity)
    have hsp_d : HasDerivAt spd (f' x*f'' x/spd x) x:=by
      have h1 : HasDerivAt (fun y => 1+(f' y) ^ 2) (2*f' x*f'' x) x :=
        ((((hf'_d x).pow 2).const_add 1).congr_deriv (by ring))
      exact (h1.sqrt (by positivity : 1+(f' x) ^ 2 ≠ 0)).congr_deriv (by dsimp only [spd]; field_simp [hsp_ne])
    have hc1 : HasDerivAt (fun y => 1/spd y) (-(f' x*f'' x)/(spd x) ^ 3) x :=
      ((hasDerivAt_const x (1 : ℝ)).div hsp_d hsp_ne).congr_deriv (by field_simp [hsp_ne]; ring)
    have hc2 : HasDerivAt (fun y => f' y/spd y) (f'' x/(spd x) ^ 3) x :=
      ((hf'_d x).div hsp_d hsp_ne).congr_deriv (by field_simp [hsp_ne]; linear_combination f'' x*hsp_sq)
    have hT_d : HasDerivAt Tvec ((f'' x/(spd x) ^ 3) • (-(f' x) • e0+e1)) x :=
      ((hc1.smul_const e0).add (hc2.smul_const e1)).congr_deriv (by
        ext i; fin_cases i <;> simp [e0, e1, PiLp.single_apply] <;> ring)
    have hcomp:=(HasDerivAt.scomp (𝕜:=ℝ) u hT_d (hxOf_d u hu)).const_smul R₀
    refine hcomp.congr_deriv ?_
    dsimp only [g, x]; simp only [smul_smul]; congr 1; field_simp [hsp_ne]
  have hψ_cont : ContinuousOn ψ (Icc 0 L_spl) :=
    (continuousOn_const (c:=R₀)).smul ((((continuousOn_const (c:=(1 : ℝ))).div (hspd_cont.comp_continuousOn hxOf_cont)
      (fun u _ => ne_of_gt (lt_of_lt_of_le one_pos (hspd_ge (xOf u))))).smul (continuousOn_const (c:=e0))).add
      (((by fun_prop : Continuous f').comp_continuousOn hxOf_cont |>.div (hspd_cont.comp_continuousOn hxOf_cont)
        (fun u _ => ne_of_gt (lt_of_lt_of_le one_pos (hspd_ge (xOf u))))).smul (continuousOn_const (c:=e1))))
  have hψ_ftc : ∀ u ∈ Icc 0 L_spl, ψ u = ψ 0 + ∫ t in (0 : ℝ)..u, g t:=fun u hu => by
    have:=integral_eq_sub_of_hasDerivAt_of_le hu.1 (hψ_cont.mono (Icc_subset_Icc_right hu.2))
      (fun t ht => hψ_d t ⟨ht.1, lt_of_lt_of_le ht.2 hu.2⟩)
      ((hg_cont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
    rw [this, add_sub_cancel]
  refine ⟨L_spl, ψ, g, hL_pos, hL_diff, hg_cont, hψ_ftc, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ψ, Tvec]; rw [hxOf_0]; simp [f', spd, e0]
  · dsimp only [ψ, Tvec]; rw [hxOf_L]
    have hfx : f' x₀=m:=by dsimp only [f', k₂, k₃]; field_simp [hx₀_pos.ne']; ring
    have hsp_eq : spd x₀=1/Real.cos θ_σ:=by
      dsimp only [spd]; rw [hfx]; dsimp only [m]; rw [Real.tan_eq_sin_div_cos,
        show 1+(Real.sin θ_σ / Real.cos θ_σ) ^ 2=(1/Real.cos θ_σ) ^ 2 by
          field_simp [(by linarith : Real.cos θ_σ ≠ 0)]; linarith [Real.cos_sq_add_sin_sq θ_σ],
        Real.sqrt_sq (div_nonneg zero_le_one (by linarith))]
    rw [hfx, hsp_eq]; dsimp only [m]; rw [Real.tan_eq_sin_div_cos]
    ext i; fin_cases i <;> simp [e0, e1, PiLp.single_apply] <;>
      (left; field_simp [(by linarith : Real.cos θ_σ ≠ 0)])
  · intro u _; dsimp only [ψ]; rw [norm_smul, Real.norm_of_nonneg hR₀.le, hT_norm, mul_one]
  ·
    have hψ_nz : ∀ v, ψ v ≠ 0:=fun v => norm_pos_iff.mp (by
      change 0 < ‖R₀ • Tvec (xOf v)‖; rw [norm_smul, Real.norm_of_nonneg hR₀.le, hT_norm, mul_one]; exact hR₀)
    have hsg_cont : ContinuousOn (fun u => H1Per.signVec (ψ u)) (Icc 0 L_spl) :=
      ((hψ_cont.norm.inv₀ fun v _ => norm_ne_zero_iff.mpr (hψ_nz v)).smul hψ_cont).congr
        fun v _ => H1Per.signVec_of_ne_zero (hψ_nz v)
    have hs_eq_Icc : sMap '' uIcc 0 x₀=Icc 0 L_spl:=by
      rw [uIcc_of_le hx₀_pos.le]; ext u; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨by simpa [sMap] using hsMap_mono.monotone hx.1, hsMap_mono.monotone hx.2⟩
      · intro hu; exact hsurj u hu
    have hchg : ∫ x in (0 : ℝ)..x₀, spd x • H1Per.signVec (ψ (sMap x)) = ∫ u in (0 : ℝ)..L_spl, H1Per.signVec (ψ u):=by
      ext i
      have hL_i:=((EuclideanSpace.proj (𝕜:=ℝ) i).intervalIntegral_comp_comm
        (((hspd_cont.continuousOn.smul (hsg_cont.comp (continuous_iff_continuousAt.mpr fun x => (hsMap_d x).continuousAt).continuousOn (fun x hx => ⟨by simpa [sMap] using hsMap_mono.monotone hx.1, hsMap_mono.monotone hx.2⟩))).intervalIntegrable_of_Icc (μ:=volume) hx₀_pos.le))).symm
      have hR_i:=((EuclideanSpace.proj (𝕜:=ℝ) i).intervalIntegral_comp_comm (hsg_cont.intervalIntegrable_of_Icc (μ:=volume) hL_pos.le)).symm
      have hci:=integral_comp_mul_deriv' (a:=(0 : ℝ)) (b:=x₀)
        (f:=sMap) (f':=spd) (g:=fun u => (H1Per.signVec (ψ u)) i)
        (fun x _ => hsMap_d x) hspd_cont.continuousOn
        (by rw [hs_eq_Icc]; exact (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_continuousOn hsg_cont)
      change (EuclideanSpace.proj (𝕜:=ℝ) i) (∫ x in (0 : ℝ)..x₀, spd x • H1Per.signVec (ψ (sMap x))) =
        (EuclideanSpace.proj (𝕜:=ℝ) i) (∫ u in (0 : ℝ)..L_spl, H1Per.signVec (ψ u))
      refine hL_i.trans (Eq.trans ?_ hR_i.symm)
      have h0s : sMap 0=0:=integral_same
      have hx0s : sMap x₀=L_spl:=rfl
      rw [h0s, hx0s] at hci
      convert hci using 1
      · exact integral_congr fun x _ => by
          change spd x*(H1Per.signVec (ψ (sMap x))).ofLp i=(H1Per.signVec (ψ (sMap x))).ofLp i*spd x
          exact mul_comm _ _
      · rfl
    have heq_in : ∀ x ∈ Icc 0 x₀, spd x • H1Per.signVec (ψ (sMap x))=e0+f' x • e1:=fun x hx => by
      have hx_eq : xOf (sMap x)=x:=hsMap_mono.injective (hxOf_spec (sMap x)
        ⟨by simpa [sMap] using hsMap_mono.monotone hx.1, hsMap_mono.monotone hx.2⟩).2
      dsimp only [ψ]; rw [hx_eq, H1Per.signVec_smul_pos hR₀, H1Per.signVec_of_ne_zero
        (norm_pos_iff.mp (by rw [hT_norm]; exact one_pos)), hT_norm, inv_one, one_smul]
      dsimp only [Tvec]; rw [smul_add, smul_smul, smul_smul]
      have hsp_ne : spd x ≠ 0:=by linarith [hspd_ge x]
      rw [mul_one_div_cancel hsp_ne, mul_div_cancel₀ _ hsp_ne, one_smul]
    have hRHS : ∫ x in (0 : ℝ)..x₀, (e0+f' x • e1)=x₀ • e0+y₀ • e1:=by
      rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous (fun x => f' x • e1)).intervalIntegrable 0 x₀),
        intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const,
        integral_eq_sub_of_hasDerivAt (fun x _ => hf_d x) ((by fun_prop : Continuous f').intervalIntegrable 0 x₀)]
      have hfx0 : f x₀=y₀:=by dsimp only [f, k₂, k₃]; field_simp [hx₀_pos.ne']; ring
      simp [f, hfx0]
    rw [← hRHS, ← hchg]
    exact integral_congr fun x hx => by rw [uIcc_of_le hx₀_pos.le] at hx; exact heq_in x hx
  ·
    have hbd_g : ∀ u ∈ uIoc 0 L_spl, ‖g u‖ ^ 2 ≤ (232*(R₀ / σ) * θ_σ) ^ 2:=fun u hu => by
      rw [uIoc_of_le hL_pos.le] at hu
      have hxI : xOf u ∈ Icc 0 x₀:=(hxOf_spec u ⟨hu.1.le, hu.2⟩).1
      have hsp : 1 ≤ spd (xOf u):=hspd_ge (xOf u)
      have hn_vec : ‖-(f' (xOf u)) • e0+e1‖=spd (xOf u):=by
        have hsq : ‖-(f' (xOf u)) • e0+e1‖ ^ 2=(spd (xOf u)) ^ 2:=by
          rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [e0, e1, PiLp.single_apply, add_comm]
        nlinarith [norm_nonneg (-(f' (xOf u)) • e0+e1), hsp]
      have hn_g : ‖g u‖ ≤ 232*(R₀ / σ) * θ_σ:=by
        dsimp only [g]
        rw [norm_smul, hn_vec, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR₀,
          abs_of_pos (pow_pos (by linarith : 0 < spd (xOf u)) 4)]
        calc R₀ * |f'' (xOf u)| / (spd (xOf u)) ^ 4*spd (xOf u)
            = R₀ * |f'' (xOf u)| / (spd (xOf u)) ^ 3:=by field_simp [(by linarith : spd (xOf u) ≠ 0)]
          _ ≤ R₀*(232 * θ_σ / σ)/1:=div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (hf''_bd _ hxI) hR₀.le) one_pos (one_le_pow₀ hsp)
          _=232*(R₀ / σ) * θ_σ:=by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hn_g 2
    have h1:=intervalIntegral.integral_mono_on (μ:=volume) hL_pos.le
      ((hg_cont.norm.pow 2).intervalIntegrable_of_Icc hL_pos.le)
      (intervalIntegrable_const (c:=(232*(R₀ / σ) * θ_σ) ^ 2))
      fun u hu => by
        rcases hu.1.eq_or_lt with rfl | hpos
        · have hxI : xOf 0 ∈ Icc 0 x₀:=(hxOf_spec 0 ⟨le_rfl, hL_pos.le⟩).1
          have hsp : 1 ≤ spd (xOf 0):=hspd_ge (xOf 0)
          have hn_vec : ‖-(f' (xOf 0)) • e0+e1‖=spd (xOf 0):=by
            have hsq : ‖-(f' (xOf 0)) • e0+e1‖ ^ 2=(spd (xOf 0)) ^ 2:=by
              rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [e0, e1, PiLp.single_apply, add_comm]
            nlinarith [norm_nonneg (-(f' (xOf 0)) • e0+e1), hsp]
          change ‖g 0‖ ^ 2 ≤ (232*(R₀ / σ) * θ_σ) ^ 2
          dsimp only [g]; rw [norm_smul, hn_vec, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR₀,
            abs_of_pos (pow_pos (by linarith : 0 < spd (xOf 0)) 4)]
          have hng : R₀ * |f'' (xOf 0)| / spd (xOf 0) ^ 4*spd (xOf 0) ≤ 232*(R₀ / σ) * θ_σ :=
            calc R₀ * |f'' (xOf 0)| / spd (xOf 0) ^ 4*spd (xOf 0)
                = R₀ * |f'' (xOf 0)| / spd (xOf 0) ^ 3:=by field_simp [(by linarith : spd (xOf 0) ≠ 0)]
              _ ≤ R₀*(232 * θ_σ / σ)/1:=div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_left (hf''_bd _ hxI) hR₀.le) one_pos (one_le_pow₀ hsp)
              _=232*(R₀ / σ) * θ_σ:=by ring
          exact pow_le_pow_left₀ (by positivity) hng 2
        · exact hbd_g u (by rw [uIoc_of_le hL_pos.le]; exact ⟨hpos, hu.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    change ∫ u in (0 : ℝ)..L_spl, ‖g u‖ ^ 2 ≤ L_spl*(232*(R₀ / σ) * θ_σ) ^ 2 at h1
    nlinarith [hL_le_2σ, sq_nonneg (R₀ / σ * θ_σ)]
end DShapeSpline
section DShapeGlue
private lemma memLp_scale_embed_Ioc {m : ℕ} {Ltot : ℝ} (hLtot_pos : 0 < Ltot)
    (embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : ℝ → EuclideanSpace ℝ (Fin 2)) (hg : MemLp g 2 (volume.restrict (Ioc 0 Ltot))) :
    let α : ℝ:=Ltot/(2*π)
    MemLp (fun t => α • embC (g (α * t))) 2 (volume.restrict (Ioc 0 (2*π))):=by
  intro α
  have h2pi:=Real.two_pi_pos
  have hα_pos : 0 < α:=div_pos hLtot_pos h2pi
  have hα2 : α * (2*π)=Ltot:=div_mul_cancel₀ Ltot h2pi.ne'
  have hqmp : MeasurePreserving (fun t : ℝ => α * t) (volume.restrict (Ioc 0 (2*π)))
      ((ENNReal.ofReal α⁻¹) • volume.restrict (Ioc 0 Ltot)):=by
    refine ⟨by fun_prop, ?_⟩
    have hpre : (fun t : ℝ => α * t) ⁻¹' Ioc 0 Ltot=Ioc 0 (2*π):=by
      ext t; simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩
      · exact ⟨(mul_pos_iff_of_pos_left hα_pos).mp h1, by nlinarith only [h2, hα2, hα_pos]⟩
      · exact ⟨mul_pos hα_pos h1, by nlinarith only [h2, hα2, hα_pos]⟩
    have hmap : Measure.map (fun t : ℝ => α * t) (volume.restrict (Ioc 0 (2*π))) =
        (Measure.map (fun t : ℝ => α * t) volume).restrict (Ioc 0 Ltot):=by
      rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc, hpre]
    rw [hmap, Real.map_volume_mul_left hα_pos.ne', Measure.restrict_smul, abs_of_pos (inv_pos.mpr hα_pos)]
  have hcomp : MemLp (fun t => g (α * t)) 2 (volume.restrict (Ioc 0 (2*π))) :=
    (hg.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp
  have hemb : MemLp (fun t => embC (g (α * t))) 2 (volume.restrict (Ioc 0 (2*π))) :=
    (hcomp.norm.const_mul ‖embC‖).mono'
      (embC.continuous.comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
      (Eventually.of_forall fun t => embC.le_opNorm (g (α * t)))
  exact hemb.const_smul α
private lemma test_curve_rescale {m : ℕ} {Ltot lam : ℝ} (hLtot_pos : 0 < Ltot)
    {ψs : H1Per m} (hψs_e : ψs.energy=lam)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hemb_norm : ∀ v, ‖embC v‖=‖v‖)
    (hemb_sign : ∀ v, H1Per.signVec (embC v)=embC (H1Per.signVec v))
    (ψ₀ : EuclideanSpace ℝ (Fin 2))
    (gP2 ψP2 : ℝ → EuclideanSpace ℝ (Fin 2))
    (hgP2_mem : MemLp gP2 2 (volume.restrict (Ioc 0 Ltot)))
    (hψP2_eq : ∀ u, ψP2 u = ψ₀ + ∫ t in (0 : ℝ)..u, gP2 t)
    (hψP2_closed : ψP2 Ltot = ψ₀)
    (hψP2_nz : ∀ u ∈ Icc 0 Ltot, ψP2 u ≠ 0)
    (hψP2_sgn : ∫ u in (0 : ℝ)..Ltot, H1Per.signVec (ψP2 u)=0) :
    lam*(∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2) ≤
      (Ltot/(2*π)) ^ 2*(∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2):=by
  have h2pi:=Real.two_pi_pos
  set α : ℝ:=Ltot/(2*π)
  have hα_pos : 0 < α:=div_pos hLtot_pos h2pi
  have hα2 : α * (2*π)=Ltot:=div_mul_cancel₀ Ltot h2pi.ne'
  have hgP2_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable gP2 volume x y:=fun x y hx hxy hy =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      ((hgP2_mem.integrable one_le_two).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl))
  let gSc : ℝ → EuclideanSpace ℝ (Fin m):=fun t => α • embC (gP2 (α * t))
  have hgSc_mem : MemLp gSc 2 (volume.restrict (Ioc 0 (2*π))) :=
    memLp_scale_embed_Ioc hLtot_pos embC gP2 hgP2_mem
  have hmean_gSc : ∫ t in (0 : ℝ)..2*π, gSc t=0:=by
    have h1:=integral_comp_mul_left (fun u => embC (gP2 u)) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
    rw [mul_zero, hα2] at h1
    have h2 : ∫ t in (0 : ℝ)..2*π, gSc t = α • ∫ t in (0 : ℝ)..2*π, embC (gP2 (α * t)) :=
      intervalIntegral.integral_smul _ _
    rw [h2, h1, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
      embC.intervalIntegral_comp_comm (hgP2_int 0 Ltot le_rfl hLtot_pos.le le_rfl)]
    have hcl:=hψP2_closed; rw [hψP2_eq Ltot] at hcl
    rw [add_eq_left.mp hcl, map_zero]
  let ψT : H1Per m :=
    { ψ₀:=embC ψ₀
      g:=perWrap gSc
      hg_per:=perWrap_periodic gSc
      hg_mem:=hgSc_mem.ae_eq (perWrap_ae_eq gSc).symm
      hmean:=by
        rw [integral_of_le h2pi.le, MeasureTheory.integral_congr_ae (perWrap_ae_eq gSc),
          ← integral_of_le h2pi.le, hmean_gSc] }
  have hψT_eval : ∀ t ∈ Icc (0 : ℝ) (2*π), ψT.eval t=embC (ψP2 (α * t)):=fun t ht => by
    change embC ψ₀ + ∫ x in (0 : ℝ)..t, perWrap gSc x=_
    rw [integral_of_le ht.1,
      MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) (perWrap_ae_eq gSc)),
      ← integral_of_le ht.1]
    have h1:=integral_comp_mul_left (fun u => embC (gP2 u)) hα_pos.ne' (a:=(0 : ℝ)) (b:=t)
    rw [mul_zero] at h1
    change embC ψ₀ + ∫ x in (0 : ℝ)..t, α • embC (gP2 (α * x))=_
    rw [intervalIntegral.integral_smul, h1, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
      embC.intervalIntegral_comp_comm (hgP2_int 0 (α * t) le_rfl (mul_nonneg hα_pos.le ht.1)
        ((mul_le_mul_of_nonneg_left ht.2 hα_pos.le).trans_eq hα2)),
      ← map_add, ← hψP2_eq (α * t)]
  have hψT_nz : ∀ t ∈ Icc (0 : ℝ) (2*π), ψT.eval t ≠ 0:=fun t ht => by
    rw [hψT_eval t ht]; intro hz
    exact hψP2_nz (α * t) ⟨mul_nonneg hα_pos.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hα_pos.le).trans_eq hα2⟩
      (norm_eq_zero.mp (by rw [← hemb_norm, hz, norm_zero]))
  have hmp : 0 < ψT.mass:=by
    obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨0, le_rfl, h2pi.le⟩ ψT.eval_continuous.norm.continuousOn
    have hpos_m : 0 < ‖ψT.eval tm‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (hψT_nz tm htm))
    refine lt_of_lt_of_le (mul_pos h2pi hpos_m) ?_
    have:=intervalIntegral.integral_mono_on (μ:=volume) h2pi.le intervalIntegrable_const
      ((ψT.eval_continuous.norm.pow 2).intervalIntegrable 0 (2*π)) fun t ht => pow_le_pow_left₀ (norm_nonneg _) (htm_min ht) 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    exact this
  have hψT_adm : (ψT.smul (√ ψT.mass)⁻¹).Admissible:=by
    refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmp))
      (by rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmp.le, inv_mul_cancel₀ hmp.ne'])
      ⟨fun t => H1Per.signVec (ψT.eval t), ?_, Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _,
       Eventually.of_forall fun _ _ => rfl, ?_⟩
    · have hc : ContinuousOn (fun t => H1Per.signVec (ψT.eval t)) (Icc 0 (2*π)):=fun t ht =>
        (continuousAt_signVec ψT.eval_continuous.continuousAt (hψT_nz t ht)).continuousWithinAt
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · rw [integral_of_le h2pi.le,
        setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hψT_eval t (Ioc_subset_Icc_self ht), hemb_sign],
        ← integral_of_le h2pi.le]
      have h1:=integral_comp_mul_left (fun u => embC (H1Per.signVec (ψP2 u))) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
      rw [mul_zero, hα2] at h1
      have hψP2_sgn_c : ContinuousOn (fun u => H1Per.signVec (ψP2 u)) (Icc 0 Ltot):=by
        have h_u : IntegrableOn gP2 (uIcc 0 Ltot) volume:=by
          rw [uIcc_of_le hLtot_pos.le]
          exact IntegrableOn.congr_set_ae (hgP2_mem.integrable one_le_two) Ioc_ae_eq_Icc.symm
        have hc : ContinuousOn ψP2 (Icc 0 Ltot):=by
          have hpr:=continuousOn_primitive_interval h_u
          rw [uIcc_of_le hLtot_pos.le] at hpr
          exact (continuousOn_const.add hpr).congr fun u _ => hψP2_eq u
        exact ((hc.norm.inv₀ fun v hv => norm_ne_zero_iff.mpr (hψP2_nz v hv)).smul hc).congr
          fun v hv => H1Per.signVec_of_ne_zero (hψP2_nz v hv)
      rw [h1, embC.intervalIntegral_comp_comm (hψP2_sgn_c.intervalIntegrable_of_Icc (μ:=volume) hLtot_pos.le),
        hψP2_sgn, map_zero, smul_zero]
  have hmin_T:=hmin _ hψT_adm
  rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmp.le, hψs_e] at hmin_T
  have hle_RQ : lam * ψT.mass ≤ ψT.energy:=by rw [mul_comm]; exact (le_inv_mul_iff₀ hmp).mp hmin_T
  have hE_scale : ψT.energy = α * ∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2:=by
    dsimp only [H1Per.energy, ψT]
    rw [integral_of_le h2pi.le,
      MeasureTheory.integral_congr_ae ((perWrap_ae_eq gSc).mono fun t ht => by rw [ht]),
      ← integral_of_le h2pi.le]
    have heq : ∀ t, ‖gSc t‖ ^ 2 = α ^ 2*‖gP2 (α * t)‖ ^ 2:=fun t => by
      simp [gSc, norm_smul, Real.norm_of_nonneg hα_pos.le, hemb_norm, mul_pow]
    rw [integral_congr (g:=fun t => α ^ 2*‖gP2 (α * t)‖ ^ 2) fun t _ => heq t,
      intervalIntegral.integral_const_mul]
    have hch:=integral_comp_mul_left (fun u => ‖gP2 u‖ ^ 2) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
    rw [mul_zero, hα2, smul_eq_mul] at hch
    rw [hch]; field_simp [hα_pos.ne']
  have hM_scale : ψT.mass = α⁻¹ * ∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2:=by
    dsimp only [H1Per.mass]
    rw [integral_congr (g:=fun t => ‖ψP2 (α * t)‖ ^ 2) fun t ht => by
      rw [uIcc_of_le h2pi.le] at ht; rw [hψT_eval t ht, hemb_norm]]
    have hch:=integral_comp_mul_left (fun u => ‖ψP2 u‖ ^ 2) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
    rw [mul_zero, hα2, smul_eq_mul] at hch
    exact hch
  rw [hE_scale, hM_scale] at hle_RQ
  have hmul:=mul_le_mul_of_nonneg_left hle_RQ hα_pos.le
  have h1 : α * (lam*(α⁻¹ * ∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2))=lam * ∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2:=by
    field_simp [hα_pos.ne']
  have h2 : α * (α * ∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2) = α ^ 2 * ∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2:=by ring
  linarith only [hmul, h1, h2]
private lemma plane_embed {m : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin m))
    (he₁ : ‖e₁‖=1) (he₂ : ‖e₂‖=1) (h12 : inner ℝ e₁ e₂=0) :
    ∃ embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ v, ‖embC v‖=‖v‖) ∧
      (∀ v, H1Per.signVec (embC v)=embC (H1Per.signVec v)):=by
  let emb : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun:=fun v => v 0 • e₁+v 1 • e₂
      map_add':=fun u v => by simp [add_smul]; abel
      map_smul':=fun r v => by simp [smul_add, smul_smul] }
  let embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m):=emb.toContinuousLinearMap
  have hemb_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖embC v‖=‖v‖:=fun v => by
    have hsq : ‖embC v‖ ^ 2=‖v‖ ^ 2:=by
      change ‖v 0 • e₁+v 1 • e₂‖ ^ 2=_
      rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, h12,
        mul_zero, mul_zero, mul_zero, add_zero, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith only [norm_nonneg (embC v), norm_nonneg v, hsq]
  have hemb_sign : ∀ v : EuclideanSpace ℝ (Fin 2), H1Per.signVec (embC v)=embC (H1Per.signVec v):=fun v => by
    unfold H1Per.signVec
    by_cases hv : v=0
    · simp [hv]
    · have hev : embC v ≠ 0:=fun h => hv (norm_eq_zero.mp (by rw [← hemb_norm v, h, norm_zero]))
      simp [hv, hev, hemb_norm v]
  exact ⟨embC, hemb_norm, hemb_sign⟩
private lemma reflect_y_map :
    ∃ refY : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, refY v=v 0 • EuclideanSpace.single 0 (1 : ℝ)-v 1 • EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∀ v, ‖refY v‖=‖v‖):=by
  let refY : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun:=fun v => v 0 • EuclideanSpace.single 0 (1 : ℝ)-v 1 • EuclideanSpace.single 1 (1 : ℝ)
        map_add':=fun u v => by simp [add_smul]; abel
        map_smul':=fun r v => by simp [smul_sub, smul_smul] }
  have hrefY_apply : ∀ v, refY v=v 0 • EuclideanSpace.single 0 (1 : ℝ)-v 1 • EuclideanSpace.single 1 (1 : ℝ):=fun _ => rfl
  have hrefY_norm : ∀ v, ‖refY v‖=‖v‖:=fun v => by
    have hsq : ‖refY v‖ ^ 2=‖v‖ ^ 2:=by
      rw [hrefY_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [sq_abs]
    nlinarith only [norm_nonneg (refY v), norm_nonneg v, hsq]
  exact ⟨refY, hrefY_apply, hrefY_norm⟩
set_option maxHeartbeats 800000 in
lemma dshape_impossible {m : ℕ} (hm : 2 ≤ m) {ℓ lam μ₀ E : ℝ}
    (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) (hμ₀_pos : 0 < μ₀)
    {ψs : H1Per m} (hψs_e : ψs.energy=lam)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (e₁ e₂ : EuclideanSpace ℝ (Fin m))
    (he₁ : ‖e₁‖=1) (he₂ : ‖e₂‖=1) (h12 : inner ℝ e₁ e₂=0)
    {R R' θ : ℝ → ℝ}
    (hR_pos : ∀ s ∈ Ioo 0 ℓ, 0 < R s)
    (hR_lim0 : Tendsto R (𝓝[>] 0) (𝓝 0))
    (hR_limℓ : Tendsto R (𝓝[<] ℓ) (𝓝 0))
    (hRd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R (R' s) s)
    (hR'd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R' (R s*(deriv θ s) ^ 2-lam*R s) s)
    (hθd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt θ (deriv θ s) s)
    (hθ'_pos : ∀ s ∈ Ioo 0 ℓ, 0 < deriv θ s)
    (hθ_lim0 : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hθ_limℓ : Tendsto θ (𝓝[<] ℓ) (𝓝 (2*π)))
    (hθ_cont : ContinuousOn (deriv θ) (Ioo 0 ℓ))
    (hJ_d : ∀ s ∈ Ioo 0 ℓ, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s)
    (hE : ∀ s ∈ Ioo 0 ℓ, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) +
      (lam/2)*(R s) ^ 2 + μ₀*Real.cos (θ s)=E)
    (hcos_int : ∫ s in (0 : ℝ)..ℓ, Real.cos (θ s) = -(2*π - ℓ))
    (hsin_int : ∫ s in (0 : ℝ)..ℓ, Real.sin (θ s)=0)
    (hmass_eq : ∫ s in (0 : ℝ)..ℓ, (R s) ^ 2=1)
    (henergy_eq : ∫ s in (0 : ℝ)..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)=lam) :
    False:=by
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  have h2pi:=Real.two_pi_pos
  have ⟨_, hasy0⟩:=dshape_asy_at_zero hℓ_pos hlam_pos hμ₀_pos hR_pos hR_lim0 hRd hR'd hθd hθ'_pos hθ_lim0 hθ_cont hJ_d hE
  obtain ⟨hE_pos, hR0_asy, hR'0_asy⟩:=hasy0 rfl
  let Rrev : ℝ → ℝ:=fun t => R (ℓ - t)
  let Rrev' : ℝ → ℝ:=fun t => -R' (ℓ - t)
  let θrev : ℝ → ℝ:=fun t => 2*π - θ (ℓ - t)
  have hrev_mem : ∀ t ∈ Ioo 0 ℓ, ℓ - t ∈ Ioo 0 ℓ:=fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ => ℓ - x) (-1) t:=fun t => by
    have:=(hasDerivAt_const t ℓ).sub (hasDerivAt_id t); rwa [zero_sub] at this
  have hRrev_d : ∀ t ∈ Ioo 0 ℓ, HasDerivAt Rrev (Rrev' t) t:=fun t ht =>
    (HasDerivAt.scomp (𝕜:=ℝ) t (hRd (ℓ - t) (hrev_mem t ht)) (hsub_d t)).congr_deriv (by dsimp only [Rrev']; ring)
  have hθrev_d : ∀ t ∈ Ioo 0 ℓ, HasDerivAt θrev (deriv θ (ℓ - t)) t:=fun t ht => by
    have h1:=HasDerivAt.scomp (𝕜:=ℝ) t (hθd (ℓ - t) (hrev_mem t ht)) (hsub_d t)
    exact (hda_const_sub (2*π) t (by simpa [Function.comp_def, neg_one_smul] using h1)).congr_deriv (neg_neg _)
  have hθrev_deriv : ∀ t ∈ Ioo 0 ℓ, deriv θrev t=deriv θ (ℓ - t):=fun t ht => (hθrev_d t ht).deriv
  have hRrev'd : ∀ t ∈ Ioo 0 ℓ, HasDerivAt Rrev' (Rrev t*(deriv θrev t) ^ 2-lam*Rrev t) t:=fun t ht => by
    have h1:=HasDerivAt.scomp (𝕜:=ℝ) t (hR'd (ℓ - t) (hrev_mem t ht)) (hsub_d t)
    exact (hda_neg (by simpa [Function.comp_def, neg_one_smul] using h1)).congr_deriv (by rw [hθrev_deriv t ht]; ring)
  have hsub_lim : Tendsto (fun t : ℝ => ℓ - t) (𝓝[>] 0) (𝓝[<] ℓ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x:=ℓ)).sub hid)
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by show ℓ - t < ℓ; linarith only [ht])
  have hRrev_lim : Tendsto Rrev (𝓝[>] 0) (𝓝 0):=hR_limℓ.comp hsub_lim
  have hθrev_lim : Tendsto θrev (𝓝[>] 0) (𝓝 0):=by
    have ht1 : Tendsto (fun t => θ (ℓ - t)) (𝓝[>] 0) (𝓝 (2*π)):=hθ_limℓ.comp hsub_lim
    simpa only [θrev, sub_self] using (tendsto_const_nhds (x:=2*π)).sub ht1
  have hJrev_d : ∀ t ∈ Ioo 0 ℓ, HasDerivAt (fun x => (Rrev x) ^ 2*deriv θrev x) (μ₀*Real.sin (θrev t)) t:=fun t ht => by
    have hev : (fun x => (Rrev x) ^ 2*deriv θrev x) =ᶠ[𝓝 t] fun x => (R (ℓ - x)) ^ 2*deriv θ (ℓ - x) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx => by dsimp only [Rrev]; rw [hθrev_deriv x hx]
    have h1 : HasDerivAt (fun x => (R (ℓ - x)) ^ 2*deriv θ (ℓ - x)) (-(μ₀*Real.sin (θ (ℓ - t)))) t:=by
      simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t (hJ_d (ℓ - t) (hrev_mem t ht)) (hsub_d t)
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [θrev]; rw [Real.sin_two_pi_sub]; ring
  have hErev : ∀ t ∈ Ioo 0 ℓ, (1/2)*((Rrev' t) ^ 2+(Rrev t) ^ 2*(deriv θrev t) ^ 2) +
      (lam/2)*(Rrev t) ^ 2 + μ₀*Real.cos (θrev t)=E:=fun t ht => by
    dsimp only [Rrev, Rrev', θrev]; rw [hθrev_deriv t ht, neg_sq, Real.cos_two_pi_sub]
    exact hE (ℓ - t) (hrev_mem t ht)
  have hθrev_cont : ContinuousOn (deriv θrev) (Ioo 0 ℓ) :=
    (hθ_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_mem).congr (fun t ht => hθrev_deriv t ht)
  have ⟨_, hasyℓ⟩:=dshape_asy_at_zero hℓ_pos hlam_pos hμ₀_pos
    (fun t ht => hR_pos (ℓ - t) (hrev_mem t ht)) hRrev_lim hRrev_d hRrev'd
    (fun t ht => by rw [hθrev_deriv t ht]; exact hθrev_d t ht)
    (fun t ht => by rw [hθrev_deriv t ht]; exact hθ'_pos (ℓ - t) (hrev_mem t ht))
    hθrev_lim hθrev_cont hJrev_d hErev
  obtain ⟨_, hRℓ_asy, hR'ℓ_asy⟩:=hasyℓ rfl
  set a : ℝ:=√ (2*(E - μ₀))
  have ha_pos : 0 < a:=Real.sqrt_pos.mpr (by linarith)
  have hmono_θ : StrictMonoOn θ (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
    (fun t ht => (hθd t ht).continuousAt.continuousWithinAt) (fun t ht => hθ'_pos t (by simpa [interior_Ioo] using ht))
  have hmono_θrev : StrictMonoOn θrev (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
    (fun t ht => (hθrev_d t ht).continuousAt.continuousWithinAt)
    (fun t ht => by rw [hθrev_deriv t (by simpa [interior_Ioo] using ht)]; exact hθ'_pos _ (hrev_mem _ (by simpa [interior_Ioo] using ht)))
  set ε_θ : ℝ:=min (1/100000) (a/100000)
  have hεθ_pos : 0 < ε_θ:=lt_min (by norm_num) (by positivity)
  have hR0_ev:=hR0_asy.eventually (Metric.ball_mem_nhds a (by linarith : 0 < a/2))
  have hRℓ_ev:=hRℓ_asy.eventually (Metric.ball_mem_nhds a (by linarith : 0 < a/2))
  have hR'0_ev:=hR'0_asy.eventually (lt_mem_nhds (by linarith : 3*a/4 < a))
  have hR'ℓ_ev:=hR'ℓ_asy.eventually (lt_mem_nhds (by linarith : 3*a/4 < a))
  have hθ0_ev:=hθ_lim0.eventually (gt_mem_nhds hεθ_pos)
  have hθℓ_ev:=hθrev_lim.eventually (gt_mem_nhds hεθ_pos)
  have hall_ev:=hR0_ev.and (hRℓ_ev.and (hR'0_ev.and (hR'ℓ_ev.and (hθ0_ev.and hθℓ_ev))))
  rw [eventually_nhdsWithin_iff] at hall_ev
  obtain ⟨δ0, hδ0_pos, hδ0⟩:=Metric.eventually_nhds_iff.mp hall_ev
  set δ : ℝ:=min (δ0/2) (ℓ / 4)
  have hδ_pos : 0 < δ:=lt_min (by linarith) (by linarith)
  have hδ_ℓ : δ < ℓ / 2:=lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hgood : ∀ s ∈ Ioc 0 δ,
      (a/2*s ≤ R s ∧ R s ≤ 2*a*s) ∧ (a/2*s ≤ Rrev s ∧ Rrev s ≤ 2*a*s) ∧
      3*a/4 ≤ R' s ∧ 3*a/4 ≤ Rrev' s ∧
      (0 < θ s ∧ θ s ≤ ε_θ) ∧ (0 < θrev s ∧ θrev s ≤ ε_θ):=fun s hs => by
    have hd : dist s 0 < δ0:=by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    obtain ⟨h1, h2, h3, h4, h5, h6⟩:=hδ0 hd hs.1
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hθp : 0 < θ s:=by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, by linarith [hs.2, hδ_ℓ]⟩
      have hs2 : s/2 ∈ Ioo 0 ℓ:=⟨by linarith only [hs.1], by linarith only [hs.1, hsℓ.2]⟩
      have h0 : 0 ≤ θ (s/2):=le_of_tendsto hθ_lim0 (eventually_of_mem (Ioo_mem_nhdsGT hs2.1) fun t ht =>
        (hmono_θ ⟨ht.1, lt_trans ht.2 hs2.2⟩ hs2 ht.2).le)
      exact lt_of_le_of_lt h0 (hmono_θ hs2 hsℓ (by linarith only [hs.1]))
    have hθrp : 0 < θrev s:=by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, by linarith [hs.2, hδ_ℓ]⟩
      have hs2 : s/2 ∈ Ioo 0 ℓ:=⟨by linarith only [hs.1], by linarith only [hs.1, hsℓ.2]⟩
      have h0 : 0 ≤ θrev (s/2):=le_of_tendsto hθrev_lim (eventually_of_mem (Ioo_mem_nhdsGT hs2.1) fun t ht =>
        (hmono_θrev ⟨ht.1, lt_trans ht.2 hs2.2⟩ hs2 ht.2).le)
      exact lt_of_le_of_lt h0 (hmono_θrev hs2 hsℓ (by linarith only [hs.1]))
    refine ⟨⟨by have:=(lt_div_iff₀ hs.1).mp (by linarith : a/2 < R s/s); linarith,
             by have:=(div_lt_iff₀ hs.1).mp (by linarith : R s/s < 2*a); linarith⟩,
            ⟨by have:=(lt_div_iff₀ hs.1).mp (by linarith : a/2 < Rrev s/s); linarith,
             by have:=(div_lt_iff₀ hs.1).mp (by linarith : Rrev s/s < 2*a); linarith⟩,
            h3.le, h4.le, ⟨hθp, h5.le⟩, ⟨hθrp, h6.le⟩⟩
  set σ : ℝ:=min (δ / 8) (1/(100*(a+1)))
  have hσ_pos : 0 < σ:=lt_min (by linarith) (by positivity)
  have hσ_mem : σ ∈ Ioc 0 δ:=⟨hσ_pos, (min_le_left _ _).trans (by linarith)⟩
  set R₀ : ℝ:=R σ
  have hR₀_lo : a/2 * σ ≤ R₀:=(hgood σ hσ_mem).1.1
  have hR₀_hi : R₀ ≤ 2*a * σ:=(hgood σ hσ_mem).1.2
  have hR₀_pos : 0 < R₀:=lt_of_lt_of_le (by positivity) hR₀_lo
  have hlo_rev : Rrev (σ / 8) < R₀:=by
    have h1:=(hgood (σ / 8) ⟨by linarith, by linarith [hσ_mem.2]⟩).2.1.2
    linarith
  have hhi_rev : R₀ < Rrev δ:=by
    have h1:=(hgood δ ⟨hδ_pos, le_rfl⟩).2.1.1
    have hσ_δ : σ ≤ δ / 8:=min_le_left _ _
    nlinarith
  obtain ⟨σ', hσ'_mem, hRrev_eq⟩:=intermediate_value_Icc (by linarith [hσ_mem.2] : σ / 8 ≤ δ)
    (fun t ht => (hRrev_d t ⟨by linarith [ht.1], by linarith [ht.2, hδ_ℓ]⟩).continuousAt.continuousWithinAt)
    ⟨hlo_rev.le, hhi_rev.le⟩
  have hσ'_Ioc : σ' ∈ Ioc 0 δ:=⟨by linarith [hσ'_mem.1], hσ'_mem.2⟩
  have hσ'_lo : σ / 4 ≤ σ':=by
    have h1:=(hgood σ' hσ'_Ioc).2.1.2; rw [hRrev_eq] at h1; nlinarith
  have hσ'_hi : σ' ≤ 4 * σ:=by
    have h1:=(hgood σ' hσ'_Ioc).2.1.1; rw [hRrev_eq] at h1; nlinarith
  have hσ_sum_lt : σ + σ' < ℓ:=by linarith [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ]
  let θE : ℝ → ℝ:=fun s => if s ≤ 0 then 0 else θ s
  let θrE : ℝ → ℝ:=fun s => if s ≤ 0 then 0 else θrev s
  have hθE_cont : ContinuousOn θE (Icc 0 σ):=fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hpos
    · rw [ContinuousWithinAt]; simp only [θE, le_rfl, ↓reduceIte]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
      obtain ⟨η, hη_pos, hη⟩:=Metric.tendsto_nhdsWithin_nhds.mp hθ_lim0 ε hε
      refine ⟨η, hη_pos, fun x hx hdx => ?_⟩
      rcases hx.1.eq_or_lt with rfl | hp
      · simp [θE, hε]
      · simpa [θE, not_le_of_gt hp] using hη hp hdx
    · have hc : ContinuousAt θ s:=(hθd s ⟨hpos, by linarith [hs.2, hδ_ℓ]⟩).continuousAt
      have hev : θE =ᶠ[𝓝 s] θ:=eventually_of_mem (Ioi_mem_nhds hpos) fun x (hx : 0 < x) => by simp [θE, not_le_of_gt hx]
      exact (hc.congr hev.symm).continuousWithinAt
  have hθrE_cont : ContinuousOn θrE (Icc 0 σ'):=fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hpos
    · rw [ContinuousWithinAt]; simp only [θrE, le_rfl, ↓reduceIte]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
      obtain ⟨η, hη_pos, hη⟩:=Metric.tendsto_nhdsWithin_nhds.mp hθrev_lim ε hε
      refine ⟨η, hη_pos, fun x hx hdx => ?_⟩
      rcases hx.1.eq_or_lt with rfl | hp
      · simp [θrE, hε]
      · simpa [θrE, not_le_of_gt hp] using hη hp hdx
    · have hc : ContinuousAt θrev s:=(hθrev_d s ⟨hpos, by linarith [hs.2, hδ_ℓ]⟩).continuousAt
      have hev : θrE =ᶠ[𝓝 s] θrev:=eventually_of_mem (Ioi_mem_nhds hpos) fun x (hx : 0 < x) => by simp [θrE, not_le_of_gt hx]
      exact (hc.congr hev.symm).continuousWithinAt
  have hεθ_200 : ε_θ ≤ 1/200:=(min_le_left _ _).trans (by norm_num)
  obtain ⟨L1, ψ1, g1, hL1_pos, hL1_diff, hg1_cont, hψ1_ftc, hψ1_0, hψ1_end, hψ1_norm, hψ1_sgn, hψ1_en⟩ :=
    cubic_spline_arc hσ_pos hR₀_pos (hgood σ hσ_mem).2.2.2.2.1.1.le
      ((hgood σ hσ_mem).2.2.2.2.1.2.trans hεθ_200)
      hθE_cont (fun s hs => by
        rcases hs.1.eq_or_lt with rfl | hp
        · simp [θE, (hgood σ hσ_mem).2.2.2.2.1.1.le]
        · simp only [θE, not_le_of_gt hp, ↓reduceIte]
          exact ⟨(hgood s ⟨hp, hs.2.trans hσ_mem.2⟩).2.2.2.2.1.1.le,
                 (hmono_θ.monotoneOn ⟨hp, by linarith [hs.2, hδ_ℓ]⟩ ⟨hσ_pos, by linarith [hσ_mem.2, hδ_ℓ]⟩ hs.2)⟩)
      (by simp [θE, not_le_of_gt hσ_pos])
  obtain ⟨L2, ψ2, g2, hL2_pos, hL2_diff, hg2_cont, hψ2_ftc, hψ2_0, hψ2_end, hψ2_norm, hψ2_sgn, hψ2_en⟩ :=
    cubic_spline_arc hσ'_Ioc.1 hR₀_pos (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le
      ((hgood σ' hσ'_Ioc).2.2.2.2.2.2.trans hεθ_200)
      hθrE_cont (fun s hs => by
        rcases hs.1.eq_or_lt with rfl | hp
        · simp [θrE, (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le]
        · simp only [θrE, not_le_of_gt hp, ↓reduceIte]
          exact ⟨(hgood s ⟨hp, hs.2.trans hσ'_Ioc.2⟩).2.2.2.2.2.1.le,
                 (hmono_θrev.monotoneOn ⟨hp, by linarith [hs.2, hδ_ℓ]⟩ ⟨hσ'_Ioc.1, by linarith [hσ'_Ioc.2, hδ_ℓ]⟩ hs.2)⟩)
      (by simp [θrE, not_le_of_gt hσ'_Ioc.1])
  obtain ⟨embC, hemb_norm, hemb_sign⟩:=plane_embed e₁ e₂ he₁ he₂ h12
  obtain ⟨refY, hrefY_apply, hrefY_norm⟩:=reflect_y_map
  set Lm : ℝ:=ℓ - σ - σ'
  have hLm_pos : 0 < Lm:=by linarith
  set t1 : ℝ:=L1
  set t2 : ℝ:=L1+Lm
  set t3 : ℝ:=t2+L2
  set Ltot : ℝ:=t3+(2*π - ℓ)
  have ht1_le_t2 : t1 ≤ t2:=by linarith
  have ht2_le_t3 : t2 ≤ t3:=by linarith
  have ht3_le_L : t3 ≤ Ltot:=by linarith
  have hLtot_diff : |Ltot-2*π| ≤ 50000 * σ * ε_θ ^ 2:=by
    have heq : Ltot-2*π=(L1 - σ)+(L2 - σ'):=by dsimp only [Ltot, t3, t2, t1, Lm]; ring
    rw [heq]
    have h1 : |L1 - σ| ≤ 10000 * σ * ε_θ ^ 2:=hL1_diff.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgood σ hσ_mem).2.2.2.2.1.1.le (hgood σ hσ_mem).2.2.2.2.1.2 2) (by positivity))
    have h2 : |L2 - σ'| ≤ 40000 * σ * ε_θ ^ 2:=by
      have htmp:=hL2_diff.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le (hgood σ' hσ'_Ioc).2.2.2.2.2.2 2) (mul_nonneg (by norm_num) hσ'_Ioc.1.le))
      have h4 : 40000 * σ * ε_θ ^ 2=10000*(4 * σ) * ε_θ ^ 2:=by ring
      nlinarith only [htmp, h4, hσ'_hi, sq_nonneg ε_θ]
    exact (abs_add_le _ _).trans (by linarith)
  have hLtot_pos : 0 < Ltot:=by
    have hε2 : ε_θ ^ 2 ≤ (1/100000 : ℝ) ^ 2:=pow_le_pow_left₀ hεθ_pos.le (min_le_left _ _) 2
    have hσ1 : σ ≤ 1/100:=(min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [ha_pos]))
    have:=(abs_le.mp hLtot_diff).1; nlinarith [Real.pi_gt_three]
  let φM : ℝ → EuclideanSpace ℝ (Fin 2):=fun s =>
    R s • (Real.cos (θ s) • EuclideanSpace.single 0 (1 : ℝ)+Real.sin (θ s) • EuclideanSpace.single 1 (1 : ℝ))
  let gM : ℝ → EuclideanSpace ℝ (Fin 2):=fun s =>
    (R' s*Real.cos (θ s)-R s*deriv θ s*Real.sin (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
    (R' s*Real.sin (θ s)+R s*deriv θ s*Real.cos (θ s)) • EuclideanSpace.single 1 (1 : ℝ)
  have hφM_d : ∀ s ∈ Ioo 0 ℓ, HasDerivAt φM (gM s) s:=fun s hs => by
    have h1:=((hRd s hs).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s hs))).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2:=((hRd s hs).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s hs))).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have heq : φM=fun t => (R t*Real.cos (θ t)) • EuclideanSpace.single 0 (1 : ℝ)+(R t*Real.sin (θ t)) • EuclideanSpace.single 1 (1 : ℝ):=by
      ext t i; simp [φM, smul_add, smul_smul]
    rw [heq]; exact (h1.add h2).congr_deriv (by
      ext i; fin_cases i <;> simp [gM, PiLp.single_apply, Function.comp_apply] <;> ring)
  have hgM_cont : ContinuousOn gM (Icc σ (ℓ - σ')):=fun s hs => by
    have hsℓ : s ∈ Ioo 0 ℓ:=⟨by linarith [hσ_pos, hs.1], by linarith [hσ'_Ioc.1, hs.2]⟩
    have hRc:=(hRd s hsℓ).continuousAt; have hR'c:=(hR'd s hsℓ).continuousAt
    have hθc:=(hθd s hsℓ).continuousAt; have hθ'c:=hθ_cont.continuousAt (isOpen_Ioo.mem_nhds hsℓ)
    have hcosc : ContinuousAt (fun t => Real.cos (θ t)) s:=Real.continuous_cos.continuousAt.comp hθc
    have hsinc : ContinuousAt (fun t => Real.sin (θ t)) s:=Real.continuous_sin.continuousAt.comp hθc
    exact ((((hR'c.mul hcosc).sub ((hRc.mul hθ'c).mul hsinc)).smul continuousAt_const).add
      (((hR'c.mul hsinc).add ((hRc.mul hθ'c).mul hcosc)).smul continuousAt_const)).continuousWithinAt
  let gP2 : ℝ → EuclideanSpace ℝ (Fin 2):=fun u =>
    if u < t1 then g1 u
    else if u < t2 then gM (σ + (u-t1))
    else if u < t3 then -(refY (g2 (L2-(u-t2))))
    else 0
  have hgP2_bd : ∃ B : ℝ, ∀ u ∈ Icc 0 Ltot, ‖gP2 u‖ ≤ B:=by
    obtain ⟨B1, hB1⟩:=isCompact_Icc.exists_bound_of_continuousOn hg1_cont
    obtain ⟨B2, hB2⟩:=isCompact_Icc.exists_bound_of_continuousOn hgM_cont
    obtain ⟨B3, hB3⟩:=isCompact_Icc.exists_bound_of_continuousOn hg2_cont
    refine ⟨max (max B1 0) (max (max B2 0) (max B3 0)), fun u hu => ?_⟩
    dsimp only [gP2]; split_ifs with h1 h2 h3
    · exact ((hB1 u ⟨hu.1, h1.le⟩).trans (le_max_left _ _)).trans (le_max_left _ _)
    · exact ((hB2 _ ⟨by linarith [not_lt.mp h1], by linarith [h2]⟩).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [norm_neg, hrefY_norm]
      exact ((hB3 _ ⟨by linarith [h3], by linarith [not_lt.mp h2]⟩).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [norm_zero]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hgP2_meas : AEStronglyMeasurable gP2 (volume.restrict (Ioc 0 Ltot)):=by
    have hcongr : gP2 =ᵐ[volume.restrict (Ioc 0 Ltot)]
        Set.indicator (Ico 0 t1) g1 +
        Set.indicator (Ico t1 t2) (fun u => gM (σ + (u-t1))) +
        Set.indicator (Ico t2 t3) (fun u => -(refY (g2 (L2-(u-t2))))):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u:=hu.1.le
      by_cases h1 : u < t1
      · simp [gP2, h1, Set.indicator, hu0, show ¬ t1 ≤ u by linarith, show ¬ t2 ≤ u by linarith]
      · by_cases h2 : u < t2
        · simp [gP2, h1, h2, Set.indicator, not_lt.mp h1, show ¬ t2 ≤ u by linarith]
        · by_cases h3 : u < t3
          · simp [gP2, h1, h2, h3, Set.indicator, not_lt.mp h2]
          · simp [gP2, h1, h2, h3, Set.indicator]
    refine AEStronglyMeasurable.congr ?_ hcongr.symm
    have m1 : AEStronglyMeasurable (Set.indicator (Ico 0 t1) g1) (volume.restrict (Ioc 0 Ltot)):=by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      exact (hg1_cont.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono (show Ico 0 t1 ∩ Ioc 0 Ltot ⊆ Icc 0 L1 from fun x hx => ⟨hx.1.1, hx.1.2.le⟩) le_rfl)
    have m2 : AEStronglyMeasurable (Set.indicator (Ico t1 t2) (fun u => gM (σ + (u-t1)))) (volume.restrict (Ioc 0 Ltot)):=by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      have hsub : Ico t1 t2 ∩ Ioc 0 Ltot ⊆ Icc t1 t2:=fun x hx => ⟨hx.1.1, hx.1.2.le⟩
      have hc2 : ContinuousOn (fun u => gM (σ + (u-t1))) (Icc t1 t2) :=
        hgM_cont.comp (continuous_const.add (continuous_id.sub continuous_const)).continuousOn
          (fun x hx => ⟨by dsimp only [t1] at hx; linarith [hx.1], by dsimp only [t2, t1, Lm] at hx; linarith [hx.2]⟩)
      exact (hc2.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
    have m3 : AEStronglyMeasurable (Set.indicator (Ico t2 t3) (fun u => -(refY (g2 (L2-(u-t2)))))) (volume.restrict (Ioc 0 Ltot)):=by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      have hsub : Ico t2 t3 ∩ Ioc 0 Ltot ⊆ Icc t2 t3:=fun x hx => ⟨hx.1.1, hx.1.2.le⟩
      have hc3 : ContinuousOn (fun u => -(refY (g2 (L2-(u-t2))))) (Icc t2 t3) :=
        (refY.continuous.comp_continuousOn (hg2_cont.comp (continuous_const.sub (continuous_id.sub continuous_const)).continuousOn
          (fun x hx => ⟨by dsimp only [Pi.sub_apply, id_eq, t3, t2, t1, Lm] at hx ⊢; linarith only [hx.2],
                        by dsimp only [Pi.sub_apply, id_eq, t2, t1, Lm] at hx ⊢; linarith only [hx.1]⟩))).neg
      exact (hc3.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact (m1.add m2).add m3
  obtain ⟨Bg, hBg⟩:=hgP2_bd
  have hgP2_mem : MemLp gP2 2 (volume.restrict (Ioc 0 Ltot)) :=
    MemLp.of_bound hgP2_meas Bg (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hBg u (Ioc_subset_Icc_self hu))
  have hgP2_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable gP2 volume x y:=fun x y hx hxy hy =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (IntegrableOn.mono_set (hgP2_mem.integrable one_le_two) (Ioc_subset_Ioc hx hy))
  let ψP2 : ℝ → EuclideanSpace ℝ (Fin 2):=fun u => ψ1 0 + ∫ t in (0 : ℝ)..u, gP2 t
  have hpiece1 : ∀ u ∈ Icc 0 t1, ψP2 u = ψ1 u:=fun u hu => by
    have : ∫ t in (0 : ℝ)..u, gP2 t = ∫ t in (0 : ℝ)..u, g1 t:=by
      rw [integral_of_le hu.1, integral_of_le hu.1,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by simp [gP2, lt_of_lt_of_le ht.2 hu.2]
    dsimp only [ψP2]; rw [this, ← hψ1_ftc u hu]
  have hψ1_eq_φM : ψ1 L1 = φM σ:=by
    rw [hψ1_end]
  have hpiece2 : ∀ u ∈ Icc t1 t2, ψP2 u = φM (σ + (u-t1)):=fun u hu => by
    dsimp only [ψP2]
    rw [← integral_add_adjacent_intervals (hgP2_int 0 t1 le_rfl hL1_pos.le (by linarith))
          (hgP2_int t1 u hL1_pos.le hu.1 (by linarith [hu.2])), ← add_assoc,
        show ψ1 0 + ∫ t in (0 : ℝ)..t1, gP2 t = ψP2 t1 from rfl, hpiece1 t1 ⟨hL1_pos.le, le_rfl⟩, hψ1_eq_φM]
    have hmid : ∫ t in t1..u, gP2 t = ∫ s in σ..(σ + (u-t1)), gM s:=by
      have h1 : ∫ t in t1..u, gP2 t = ∫ t in t1..u, gM (σ + (t-t1)):=by
        rw [integral_of_le hu.1, integral_of_le hu.1,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          simp [gP2, not_lt.mpr ht.1.le, lt_of_lt_of_le ht.2 hu.2]
      rw [h1]
      have h2:=integral_comp_add_left (fun x => gM (σ + x)) (-t1) (a:=t1) (b:=u)
      have h3:=integral_comp_add_left gM σ (a:=0) (b:=u-t1)
      rw [show -t1+t1=0 by ring, show -t1+u=u-t1 by ring] at h2
      rw [add_zero] at h3
      rw [← h3, ← h2]
      exact integral_congr fun x _ => by congr 1; ring
    rw [hmid, integral_eq_sub_of_hasDerivAt (fun s hs => by
      rw [uIcc_of_le (by linarith [hu.1])] at hs
      exact hφM_d s ⟨by linarith [hσ_pos, hs.1], by linarith [hσ'_Ioc.1, hu.2, hs.2]⟩)
      ((hgM_cont.mono (Icc_subset_Icc le_rfl (by linarith [hu.2]))).intervalIntegrable_of_Icc (by linarith [hu.1])),
      add_sub_cancel]
  have hrefY_ψ2_end : refY (ψ2 L2) = φM (ℓ - σ'):=by
    rw [hψ2_end]; dsimp only [φM]; rw [show R (ℓ - σ')=R₀ from hRrev_eq,
      show θrev σ'=2*π - θ (ℓ - σ') from rfl,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, hrefY_apply]
    ext i; fin_cases i <;> simp [PiLp.single_apply]
  have hpiece3 : ∀ u ∈ Icc t2 t3, ψP2 u=refY (ψ2 (L2-(u-t2))):=fun u hu => by
    dsimp only [ψP2]
    rw [← integral_add_adjacent_intervals (hgP2_int 0 t2 le_rfl (by linarith) (by linarith))
          (hgP2_int t2 u (by linarith) hu.1 (by linarith [hu.2])), ← add_assoc,
        show ψ1 0 + ∫ t in (0 : ℝ)..t2, gP2 t = ψP2 t2 from rfl, hpiece2 t2 ⟨ht1_le_t2, le_rfl⟩,
        show σ + (t2-t1) = ℓ - σ' by dsimp only [t2, t1, Lm]; ring, ← hrefY_ψ2_end]
    have hmid : ∫ t in t2..u, gP2 t = -(refY (∫ s in (L2-(u-t2))..L2, g2 s)):=by
      have h1 : ∫ t in t2..u, gP2 t = ∫ t in t2..u, -(refY (g2 (L2-(t-t2)))):=by
        rw [integral_of_le hu.1, integral_of_le hu.1,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          simp [gP2, not_lt.mpr (ht1_le_t2.trans ht.1.le), not_lt.mpr ht.1.le, lt_of_lt_of_le ht.2 hu.2]
      rw [h1, intervalIntegral.integral_neg]; congr 1
      have hu2_le : u ≤ t2+L2:=hu.2
      have h0_le_lo : 0 ≤ L2-(u-t2):=by linarith only [hu2_le]
      have hlo_le_L2 : L2-(u-t2) ≤ L2:=by linarith only [hu.1]
      have hclm:=refY.intervalIntegral_comp_comm ((hg2_cont.mono (Icc_subset_Icc h0_le_lo le_rfl)).intervalIntegrable_of_Icc (μ:=volume) hlo_le_L2)
      rw [← hclm]
      have hsub:=integral_comp_sub_left (fun s => refY (g2 s)) (L2+t2) (a:=t2) (b:=u)
      simp only [show L2+t2-t2=L2 by ring, show L2+t2-u=L2-(u-t2) by ring,
        show ∀ t, L2+t2-t=L2-(t-t2) by intro t; ring] at hsub
      exact hsub
    rw [hmid]
    have hftc : ∫ s in (L2-(u-t2))..L2, g2 s = ψ2 L2 - ψ2 (L2-(u-t2)):=by
      have h1:=hψ2_ftc L2 ⟨hL2_pos.le, le_rfl⟩
      have hu2_le : u ≤ t2+L2:=hu.2
      have h0_le_lo : 0 ≤ L2-(u-t2):=by linarith only [hu2_le]
      have hlo_le_L2 : L2-(u-t2) ≤ L2:=by linarith only [hu.1]
      have h2:=hψ2_ftc (L2-(u-t2)) ⟨h0_le_lo, hlo_le_L2⟩
      have:=integral_add_adjacent_intervals
        ((hg2_cont.mono (Icc_subset_Icc_right hlo_le_L2)).intervalIntegrable_of_Icc (μ:=volume) h0_le_lo)
        ((hg2_cont.mono (Icc_subset_Icc h0_le_lo le_rfl)).intervalIntegrable_of_Icc (μ:=volume) hlo_le_L2)
      have:=eq_sub_of_add_eq' (show ψ2 (L2-(u-t2)) + ∫ s in (L2-(u-t2))..L2, g2 s = ψ2 L2 by
        rw [h2, h1, add_assoc, this])
      exact this
    rw [hftc, map_sub]; abel
  have hpiece4 : ∀ u ∈ Icc t3 Ltot, ψP2 u = ψ1 0:=fun u hu => by
    dsimp only [ψP2]
    rw [← integral_add_adjacent_intervals (hgP2_int 0 t3 le_rfl (by linarith) ht3_le_L)
          (hgP2_int t3 u (by linarith) hu.1 hu.2), ← add_assoc,
        show ψ1 0 + ∫ t in (0 : ℝ)..t3, gP2 t = ψP2 t3 from rfl, hpiece3 t3 ⟨ht2_le_t3, le_rfl⟩,
        show L2-(t3-t2)=0 by dsimp only [t3]; ring, hψ2_0, hψ1_0]
    have h0 : ∫ t in t3..u, gP2 t=0:=by
      rw [integral_of_le hu.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo t3 u, gP2 t = ∫ _ in Ioo t3 u, (0 : EuclideanSpace ℝ (Fin 2)) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          simp [gP2, not_lt.mpr ((ht1_le_t2.trans ht2_le_t3).trans ht.1.le),
            not_lt.mpr (ht2_le_t3.trans ht.1.le), not_lt.mpr ht.1.le]
      rw [this, MeasureTheory.integral_zero]
    rw [h0, add_zero, hrefY_apply]; ext i; fin_cases i <;> simp [PiLp.single_apply]
  set α : ℝ:=Ltot/(2*π)
  have hα_pos : 0 < α:=div_pos hLtot_pos h2pi
  have hψP2_nz : ∀ u ∈ Icc 0 Ltot, ψP2 u ≠ 0:=fun u hu h0 => by
    by_cases h1 : u ≤ t1
    · rw [hpiece1 u ⟨hu.1, h1⟩] at h0; have:=hψ1_norm u ⟨hu.1, h1⟩; rw [h0, norm_zero] at this; linarith only [this, hR₀_pos]
    by_cases h2 : u ≤ t2
    · rw [hpiece2 u ⟨le_of_not_ge h1, h2⟩] at h0
      have hsq : ‖φM (σ + (u-t1))‖ ^ 2=(R (σ + (u-t1))) ^ 2:=by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [φM, PiLp.single_apply, mul_pow, sq_abs]
        linear_combination (R (σ + (u-t1))) ^ 2*Real.cos_sq_add_sin_sq (θ (σ + (u-t1)))
      rw [h0, norm_zero] at hsq
      have hRp:=hR_pos (σ + (u-t1)) ⟨by dsimp only [t1] at h1; linarith only [hσ_pos, h1],
        by dsimp only [t2, t1, Lm] at h2; linarith only [hσ'_Ioc.1, h2]⟩
      nlinarith only [hsq, hRp]
    by_cases h3 : u ≤ t3
    · rw [hpiece3 u ⟨le_of_not_ge h2, h3⟩] at h0
      have hn:=hrefY_norm (ψ2 (L2-(u-t2))); rw [h0, norm_zero] at hn
      have h2n:=hψ2_norm (L2-(u-t2)) ⟨by dsimp only [t3] at h3; linarith only [h3], by linarith only [not_le.mp h2]⟩
      linarith only [hn, h2n, hR₀_pos]
    · rw [hpiece4 u ⟨le_of_not_ge h3, hu.2⟩] at h0; have:=hψ1_norm 0 ⟨le_rfl, hL1_pos.le⟩; rw [h0, norm_zero] at this; linarith only [this, hR₀_pos]
  have hψP2_sgn : ∫ u in (0 : ℝ)..Ltot, H1Per.signVec (ψP2 u)=0:=by
    have hs_c : ContinuousOn (fun u => H1Per.signVec (ψP2 u)) (Icc 0 Ltot):=by
      have h_u : IntegrableOn gP2 (uIcc 0 Ltot) volume:=by
        rw [uIcc_of_le hLtot_pos.le]
        exact IntegrableOn.congr_set_ae (hgP2_mem.integrable one_le_two) Ioc_ae_eq_Icc.symm
      have hc : ContinuousOn ψP2 (Icc 0 Ltot):=by
        have hpr:=continuousOn_primitive_interval h_u
        rw [uIcc_of_le hLtot_pos.le] at hpr; exact continuousOn_const.add hpr
      exact ((hc.norm.inv₀ fun v hv => norm_ne_zero_iff.mpr (hψP2_nz v hv)).smul hc).congr
        fun v hv => H1Per.signVec_of_ne_zero (hψP2_nz v hv)
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable (fun u => H1Per.signVec (ψP2 u)) volume x y :=
      fun x y hx hxy hy => (hs_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
    rw [← integral_add_adjacent_intervals (hi 0 t1 le_rfl hL1_pos.le (by linarith)) (hi t1 Ltot hL1_pos.le (by linarith) le_rfl),
        ← integral_add_adjacent_intervals (hi t1 t2 hL1_pos.le ht1_le_t2 (by linarith)) (hi t2 Ltot (by linarith) (by linarith) le_rfl),
        ← integral_add_adjacent_intervals (hi t2 t3 (by linarith) ht2_le_t3 ht3_le_L) (hi t3 Ltot (by linarith) ht3_le_L le_rfl)]
    have hI1 : ∫ u in (0 : ℝ)..t1, H1Per.signVec (ψP2 u) =
        (∫ s in (0 : ℝ)..σ, Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in (0 : ℝ)..σ, Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ):=by
      rw [integral_congr (g:=fun u => H1Per.signVec (ψ1 u)) fun u hu => by
        rw [uIcc_of_le hL1_pos.le] at hu; exact congrArg H1Per.signVec (hpiece1 u hu)]
      change ∫ u in (0 : ℝ)..L1, H1Per.signVec (ψ1 u)=_
      rw [hψ1_sgn]
      congr 1
      · congr 1; rw [integral_of_le hσ_pos.le, integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by simp [θE, not_le_of_gt hs.1]
      · congr 1; rw [integral_of_le hσ_pos.le, integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by simp [θE, not_le_of_gt hs.1]
    have hI2 : ∫ u in t1..t2, H1Per.signVec (ψP2 u) =
        (∫ s in σ..(ℓ - σ'), Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in σ..(ℓ - σ'), Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ):=by
      rw [integral_congr (g:=fun u => Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) fun u hu => by
        rw [uIcc_of_le ht1_le_t2] at hu; rw [hpiece2 u hu]
        dsimp only [φM]; rw [H1Per.signVec_smul_pos (hR_pos _ ⟨by linarith only [hσ_pos, hu.1], by linarith only [hσ'_Ioc.1, hu.2]⟩),
          H1Per.signVec_of_ne_zero (by intro h; have h0:=congrArg (fun v => v 0 ^ 2+v 1 ^ 2) h; simp [PiLp.single_apply] at h0)]
        have hn1 : ‖Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖=1:=by
          have hsq : ‖Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2=1:=by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.single_apply, Real.cos_sq_add_sin_sq]
          nlinarith only [norm_nonneg (Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)), hsq]
        rw [hn1, inv_one, one_smul]]
      have hsh:=integral_comp_add_left (fun s => Real.cos (θ s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (σ - t1) (a:=t1) (b:=t2)
      simp only [show σ - t1+t1 = σ by ring, show σ - t1+t2 = ℓ - σ' by dsimp only [t2, t1, Lm]; ring,
        show ∀ u, σ - t1+u = σ + (u-t1) by intro u; ring] at hsh
      have hσ_le_end : σ ≤ ℓ - σ':=by linarith only [hσ_sum_lt]
      have hθ_sub : ∀ s ∈ Icc σ (ℓ - σ'), s ∈ Ioo 0 ℓ:=fun s hs =>
        ⟨by linarith only [hσ_pos, hs.1], by linarith only [hσ'_Ioc.1, hs.2]⟩
      have hci1 : IntervalIntegrable (fun s => Real.cos (θ s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) volume σ (ℓ - σ') :=
        ((Real.continuous_cos.comp_continuousOn fun s hs => (hθd s (hθ_sub s hs)).continuousAt.continuousWithinAt).smul continuousOn_const).intervalIntegrable_of_Icc (μ:=volume) hσ_le_end
      have hci2 : IntervalIntegrable (fun s => Real.sin (θ s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) volume σ (ℓ - σ') :=
        ((Real.continuous_sin.comp_continuousOn fun s hs => (hθd s (hθ_sub s hs)).continuousAt.continuousWithinAt).smul continuousOn_const).intervalIntegrable_of_Icc (μ:=volume) hσ_le_end
      rw [hsh, intervalIntegral.integral_add hci1 hci2,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
    have hI3 : ∫ u in t2..t3, H1Per.signVec (ψP2 u) =
        (∫ s in (ℓ - σ')..ℓ, Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in (ℓ - σ')..ℓ, Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ):=by
      have href_s : ∀ v, H1Per.signVec (refY v)=refY (H1Per.signVec v):=fun v => by
        unfold H1Per.signVec; by_cases hv : v=0
        · simp [hv]
        · have hrv : refY v ≠ 0:=fun h => hv (norm_eq_zero.mp (by rw [← hrefY_norm v, h, norm_zero]))
          simp [hv, hrv, hrefY_norm v]
      rw [integral_congr (g:=fun u => refY (H1Per.signVec (ψ2 (L2-(u-t2))))) fun u hu => by
        rw [uIcc_of_le ht2_le_t3] at hu; rw [hpiece3 u hu, href_s]]
      have hsub:=integral_comp_sub_left (fun x => refY (H1Per.signVec (ψ2 x))) (L2+t2) (a:=t2) (b:=t3)
      simp only [show L2+t2-t2=L2 by ring, show L2+t2-t3=0 by dsimp only [t3]; ring,
        show ∀ u, L2+t2-u=L2-(u-t2) by intro u; ring] at hsub
      have hψ2_cont : ContinuousOn ψ2 (Icc 0 L2):=by
        have h_u : IntegrableOn g2 (uIcc 0 L2) volume:=by
          rw [uIcc_of_le hL2_pos.le]; exact hg2_cont.integrableOn_Icc
        have hpr:=continuousOn_primitive_interval h_u
        rw [uIcc_of_le hL2_pos.le] at hpr
        exact (continuousOn_const.add hpr).congr fun x hx => hψ2_ftc x hx
      have hψ2_sgn_c : ContinuousOn (fun x => H1Per.signVec (ψ2 x)) (Icc 0 L2) :=
        ((hψ2_cont.norm.inv₀ fun x hx => by rw [hψ2_norm x hx]; exact hR₀_pos.ne').smul hψ2_cont).congr
          fun x hx => H1Per.signVec_of_ne_zero (norm_pos_iff.mp (by rw [hψ2_norm x hx]; exact hR₀_pos))
      rw [hsub, refY.intervalIntegral_comp_comm (hψ2_sgn_c.intervalIntegrable_of_Icc (μ:=volume) hL2_pos.le),
        hψ2_sgn, map_add, map_smul, map_smul]
      have hrc : ∫ t in (0 : ℝ)..σ', Real.cos (θrE t) = ∫ s in (ℓ - σ')..ℓ, Real.cos (θ s):=by
        rw [integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun t => Real.cos (θ (ℓ - t))) isOpen_Ioo.measurableSet
            fun t ht => by simp [θrE, not_le_of_gt ht.1, θrev, Real.cos_two_pi_sub],
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hσ'_Ioc.1.le]
        have:=integral_comp_sub_left (fun s => Real.cos (θ s)) ℓ (a:=0) (b:=σ')
        simpa [sub_zero] using this
      have hrs : -(∫ t in (0 : ℝ)..σ', Real.sin (θrE t)) = ∫ s in (ℓ - σ')..ℓ, Real.sin (θ s):=by
        rw [integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun t => -Real.sin (θ (ℓ - t))) isOpen_Ioo.measurableSet
            fun t ht => by simp [θrE, not_le_of_gt ht.1, θrev, Real.sin_two_pi_sub],
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hσ'_Ioc.1.le,
          intervalIntegral.integral_neg, neg_neg]
        have:=integral_comp_sub_left (fun s => Real.sin (θ s)) ℓ (a:=0) (b:=σ')
        simpa [sub_zero] using this
      rw [hrc, show refY (EuclideanSpace.single 0 1)=EuclideanSpace.single 0 1 by rw [hrefY_apply]; ext i; fin_cases i <;> simp [PiLp.single_apply],
        show refY (EuclideanSpace.single 1 1) = -(EuclideanSpace.single 1 1) by rw [hrefY_apply]; ext i; fin_cases i <;> simp [PiLp.single_apply],
        smul_neg, ← neg_smul, hrs]
    have hI4 : ∫ u in t3..Ltot, H1Per.signVec (ψP2 u)=(2*π - ℓ) • EuclideanSpace.single 0 (1 : ℝ):=by
      rw [integral_congr (g:=fun _ => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) fun u hu => by
        rw [uIcc_of_le ht3_le_L] at hu; rw [hpiece4 u hu, hψ1_0, H1Per.signVec_smul_pos hR₀_pos,
        H1Per.signVec_of_ne_zero (by intro h; have:=congrArg (fun v => v 0) h; simp [PiLp.single_apply] at this)]
        have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖=1:=by
          have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2=1:=by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.single_apply]
          nlinarith only [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)), hsq]
        rw [hn, inv_one, one_smul]]
      rw [intervalIntegral.integral_const, show Ltot-t3=2*π - ℓ by dsimp only [Ltot]; ring]
    rw [hI1, hI2, hI3, hI4]
    have hcs_sum : (∫ s in (0 : ℝ)..σ, Real.cos (θ s))+(∫ s in σ..(ℓ - σ'), Real.cos (θ s)) +
        (∫ s in (ℓ - σ')..ℓ, Real.cos (θ s)) = -(2*π - ℓ):=by
      rw [← hcos_int]
      have hcos_all : IntegrableOn (fun s => Real.cos (θ s)) (Ioc 0 ℓ) volume:=by
        have hm : AEStronglyMeasurable (fun s => Real.cos (θ s)) (volume.restrict (Ioc 0 ℓ)):=by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact (Real.continuous_cos.comp_continuousOn fun s hs => (hθd s hs).continuousAt.continuousWithinAt).aestronglyMeasurable isOpen_Ioo.measurableSet
        exact (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne)).mono' hm
          (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntervalIntegrable (fun s => Real.cos (θ s)) volume x y :=
        fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hcos_all.mono_set (Ioc_subset_Ioc hx hy))
      calc (∫ s in (0 : ℝ)..σ, Real.cos (θ s))+(∫ s in σ..(ℓ - σ'), Real.cos (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.cos (θ s))
          = (∫ s in (0 : ℝ)..(ℓ - σ'), Real.cos (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.cos (θ s)):=by
            rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_sum_lt, hσ'_Ioc.1])) (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]))]
        _ = ∫ s in (0 : ℝ)..ℓ, Real.cos (θ s) :=
            integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1])) (hi (ℓ - σ') ℓ (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]) le_rfl)
    have hsn_sum : (∫ s in (0 : ℝ)..σ, Real.sin (θ s))+(∫ s in σ..(ℓ - σ'), Real.sin (θ s)) +
        (∫ s in (ℓ - σ')..ℓ, Real.sin (θ s))=0:=by
      have hsin_all : IntegrableOn (fun s => Real.sin (θ s)) (Ioc 0 ℓ) volume:=by
        have hm : AEStronglyMeasurable (fun s => Real.sin (θ s)) (volume.restrict (Ioc 0 ℓ)):=by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact (Real.continuous_sin.comp_continuousOn fun s hs => (hθd s hs).continuousAt.continuousWithinAt).aestronglyMeasurable isOpen_Ioo.measurableSet
        exact (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne)).mono' hm
          (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
      have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntervalIntegrable (fun s => Real.sin (θ s)) volume x y :=
        fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hsin_all.mono_set (Ioc_subset_Ioc hx hy))
      calc (∫ s in (0 : ℝ)..σ, Real.sin (θ s))+(∫ s in σ..(ℓ - σ'), Real.sin (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.sin (θ s))
          = (∫ s in (0 : ℝ)..(ℓ - σ'), Real.sin (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.sin (θ s)):=by
            rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_sum_lt, hσ'_Ioc.1])) (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]))]
        _ = ∫ s in (0 : ℝ)..ℓ, Real.sin (θ s) :=
            integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1])) (hi (ℓ - σ') ℓ (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]) le_rfl)
        _=0:=hsin_int
    ext i; fin_cases i <;> simp [PiLp.single_apply] <;> linarith
  set Ntilde : ℝ:=∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2
  set Dtilde : ℝ:=∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2
  have hRQ_ineq : lam*Dtilde ≤ α ^ 2*Ntilde :=
    test_curve_rescale hLtot_pos hψs_e hmin embC hemb_norm hemb_sign (ψ1 0) gP2 ψP2 hgP2_mem
      (fun _ => rfl) (hpiece4 Ltot ⟨ht3_le_L, le_rfl⟩) hψP2_nz hψP2_sgn
  have hN_ub : Ntilde ≤ lam-(1/4)*a ^ 2 * σ:=by
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable (fun u => ‖gP2 u‖ ^ 2) volume x y :=
      fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        ((hgP2_mem.integrable_norm_pow two_ne_zero).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl))
    have hsp : Ntilde=(∫ u in (0 : ℝ)..t1, ‖gP2 u‖ ^ 2)+(∫ u in t1..t2, ‖gP2 u‖ ^ 2) +
        (∫ u in t2..t3, ‖gP2 u‖ ^ 2) + ∫ u in t3..Ltot, ‖gP2 u‖ ^ 2:=by
      dsimp only [Ntilde]
      rw [← integral_add_adjacent_intervals (hi 0 t1 le_rfl hL1_pos.le (by linarith)) (hi t1 Ltot hL1_pos.le (by linarith) le_rfl),
          ← integral_add_adjacent_intervals (hi t1 t2 hL1_pos.le ht1_le_t2 (by linarith)) (hi t2 Ltot (by linarith) (by linarith) le_rfl),
          ← integral_add_adjacent_intervals (hi t2 t3 (by linarith) ht2_le_t3 ht3_le_L) (hi t3 Ltot (by linarith) ht3_le_L le_rfl)]
      ring
    have hE1 : ∫ u in (0 : ℝ)..t1, ‖gP2 u‖ ^ 2 ≤ 2000000*a ^ 2 * σ * ε_θ ^ 2:=by
      have : ∫ u in (0 : ℝ)..t1, ‖gP2 u‖ ^ 2 = ∫ u in (0 : ℝ)..L1, ‖g1 u‖ ^ 2:=by
        rw [integral_of_le hL1_pos.le, integral_of_le hL1_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun u hu => by simp [gP2, hu.2]
      rw [this]
      have hrat : (R₀ / σ) ^ 2 ≤ (2*a) ^ 2:=pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hσ_pos).mpr hR₀_hi) 2
      have hθ2 : (θ σ) ^ 2 ≤ ε_θ ^ 2 :=
        pow_le_pow_left₀ (hgood σ hσ_mem).2.2.2.2.1.1.le (hgood σ hσ_mem).2.2.2.2.1.2 2
      exact hψ1_en.trans (by
        calc 500000*(R₀ / σ) ^ 2 * σ * (θ σ) ^ 2
            ≤ 500000*(2*a) ^ 2 * σ * ε_θ ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num)) hσ_pos.le)
                hθ2 (sq_nonneg _) (by positivity)
          _=2000000*a ^ 2 * σ * ε_θ ^ 2:=by ring)
    have hE3 : ∫ u in t2..t3, ‖gP2 u‖ ^ 2 ≤ 128000000*a ^ 2 * σ * ε_θ ^ 2:=by
      have : ∫ u in t2..t3, ‖gP2 u‖ ^ 2 = ∫ s in (0 : ℝ)..L2, ‖g2 s‖ ^ 2:=by
        rw [integral_of_le ht2_le_t3, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun u => ‖g2 (L2-(u-t2))‖ ^ 2) isOpen_Ioo.measurableSet
            fun u hu => by simp [gP2, not_lt.mpr (ht1_le_t2.trans hu.1.le), not_lt.mpr hu.1.le, hu.2, norm_neg, hrefY_norm],
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le ht2_le_t3]
        have hsub:=integral_comp_sub_left (fun s => ‖g2 s‖ ^ 2) (L2+t2) (a:=t2) (b:=t3)
        simpa [show L2+t2-t2=L2 by ring, show L2+t2-t3=0 by dsimp only [t3]; ring,
          show ∀ u, L2+t2-u=L2-(u-t2) by intro u; ring] using hsub
      rw [this]
      have hrat : (R₀ / σ') ^ 2 ≤ (8*a) ^ 2:=pow_le_pow_left₀ (div_nonneg hR₀_pos.le hσ'_Ioc.1.le)
        ((div_le_iff₀ hσ'_Ioc.1).mpr (by nlinarith only [hR₀_hi, hσ'_lo, ha_pos])) 2
      have hθ2 : (θrev σ') ^ 2 ≤ ε_θ ^ 2 :=
        pow_le_pow_left₀ (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le (hgood σ' hσ'_Ioc).2.2.2.2.2.2 2
      exact hψ2_en.trans (by
        calc 500000*(R₀ / σ') ^ 2 * σ'*(θrev σ') ^ 2
            ≤ 500000*(8*a) ^ 2*(4 * σ) * ε_θ ^ 2 :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hσ'_hi hσ'_Ioc.1.le (by positivity))
                hθ2 (sq_nonneg _) (by positivity)
          _=128000000*a ^ 2 * σ * ε_θ ^ 2:=by ring)
    have hE4 : ∫ u in t3..Ltot, ‖gP2 u‖ ^ 2=0:=by
      rw [integral_of_le ht3_le_L, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ u in Ioo t3 Ltot, ‖gP2 u‖ ^ 2 = ∫ _ in Ioo t3 Ltot, (0 : ℝ) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun u hu => by
          simp only [gP2, not_lt.mpr ((ht1_le_t2.trans ht2_le_t3).trans hu.1.le),
            not_lt.mpr (ht2_le_t3.trans hu.1.le), not_lt.mpr hu.1.le, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      rw [this, MeasureTheory.integral_zero]
    have hE2 : ∫ u in t1..t2, ‖gP2 u‖ ^ 2 ≤ lam-(1/2)*a ^ 2 * σ:=by
      have hmid_eq : ∫ u in t1..t2, ‖gP2 u‖ ^ 2 = ∫ s in σ..(ℓ - σ'), ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2):=by
        rw [integral_of_le ht1_le_t2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun u => (R' (σ + (u-t1))) ^ 2+(R (σ + (u-t1))) ^ 2*(deriv θ (σ + (u-t1))) ^ 2)
            isOpen_Ioo.measurableSet fun u hu => by
              simp only [gP2, not_lt.mpr hu.1.le, hu.2, ↓reduceIte]
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [gM, PiLp.single_apply, mul_pow]
              have hcs:=Real.cos_sq_add_sin_sq (θ (σ + (u-t1)))
              linear_combination ((R' (σ + (u-t1))) ^ 2+(R (σ + (u-t1))) ^ 2*(deriv θ (σ + (u-t1))) ^ 2)*hcs,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le ht1_le_t2]
        have hsh:=integral_comp_add_left (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (σ - t1) (a:=t1) (b:=t2)
        simpa [show σ - t1+t1 = σ by ring, show σ - t1+t2 = ℓ - σ' by dsimp only [t2, t1, Lm]; ring,
          show ∀ u, σ - t1+u = σ + (u-t1) by intro u; ring] using hsh
      rw [hmid_eq]
      have hkin_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ →
          IntegrableOn (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (Ioc x y):=fun x y hx hxy hy => by
        have hcont : ContinuousOn (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (Ioo 0 ℓ):=fun s hs =>
          ((((hR'd s hs).continuousAt.pow 2).add
            (((hRd s hs).continuousAt.pow 2).mul ((hθ_cont.continuousAt (isOpen_Ioo.mem_nhds hs)).pow 2)))).continuousWithinAt
        have hbdd : ∀ s ∈ Ioo 0 ℓ, ‖(R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2‖ ≤ 2*(max E 0 + μ₀):=fun s hs => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hEs:=hE s hs; have hcos:=Real.neg_one_le_cos (θ s)
          nlinarith only [hEs, hcos, sq_nonneg (R s), hlam_pos, hμ₀_pos, le_max_left E 0, le_max_right E 0]
        have hm_all : AEStronglyMeasurable (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (volume.restrict (Ioc 0 ℓ)):=by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
        refine (integrableOn_const (C:=2*(max E 0 + μ₀)) (hs:=measure_Ioc_lt_top.ne)).mono'
          (hm_all.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)) ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)
          (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem isOpen_Ioo.measurableSet)] with s hs
        exact hbdd s hs
      have hleft : (9/16)*a ^ 2 * σ ≤ ∫ s in (0 : ℝ)..σ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2):=by
        rw [integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have h1:=setIntegral_mono_on (integrableOn_const (C:=(9/16)*a ^ 2) (hs:=measure_Ioo_lt_top.ne))
          ((hkin_int 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos])).mono_set Ioo_subset_Ioc_self)
          isOpen_Ioo.measurableSet fun s hs => by
            have hg:=(hgood s ⟨hs.1, hs.2.le.trans hσ_mem.2⟩).2.2.1
            nlinarith only [hg, sq_nonneg (R s*deriv θ s), ha_pos]
        simpa [setIntegral_const, Real.volume_real_Ioo_of_le hσ_pos.le, mul_comm] using h1
      have hright : (9/64)*a ^ 2 * σ ≤ ∫ s in (ℓ - σ')..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2):=by
        have hch:=integral_comp_sub_left (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) ℓ (a:=0) (b:=σ')
        rw [sub_zero] at hch; rw [← hch, integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have hpre : (fun t : ℝ => ℓ - t) ⁻¹' Ioc (ℓ - σ') ℓ = Ico 0 σ':=by
          ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
        have hmp : MeasurePreserving (fun t : ℝ => ℓ - t) (volume.restrict (Ico 0 σ')) (volume.restrict (Ioc (ℓ - σ') ℓ)):=by
          rw [← hpre]; exact (Measure.measurePreserving_sub_left volume ℓ).restrict_preimage_emb (measurableEmbedding_subLeft ℓ) _
        have hint_rev : IntegrableOn (fun t => (R' (ℓ - t)) ^ 2+(R (ℓ - t)) ^ 2*(deriv θ (ℓ - t)) ^ 2) (Ioo 0 σ') :=
          (hmp.integrable_comp_of_integrable
            (hkin_int (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)).mono_measure (Measure.restrict_mono Ioo_subset_Ico_self le_rfl)
        have h1:=setIntegral_mono_on (integrableOn_const (C:=(9/16)*a ^ 2) (hs:=measure_Ioo_lt_top.ne))
          hint_rev isOpen_Ioo.measurableSet fun t ht => by
            have hg:=(hgood t ⟨ht.1, ht.2.le.trans hσ'_Ioc.2⟩).2.2.2.1; dsimp only [Rrev'] at hg
            nlinarith only [hg, sq_nonneg (R (ℓ - t)*deriv θ (ℓ - t)), ha_pos]
        simp only [setIntegral_const, Real.volume_real_Ioo_of_le hσ'_Ioc.1.le, sub_zero, smul_eq_mul] at h1
        nlinarith only [h1, hσ'_lo, sq_nonneg a]
      have hspl : ∫ s in (0 : ℝ)..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) =
          (∫ s in (0 : ℝ)..σ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)) +
          (∫ s in σ..(ℓ - σ'), ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)) +
          (∫ s in (ℓ - σ')..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)):=by
        have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ →
            IntervalIntegrable (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) volume x y :=
          fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hkin_int x y hx hxy hy)
        rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos]))
              (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1])),
            integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]))
              (hi (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)]
      nlinarith only [henergy_eq, hspl, hleft, hright, sq_nonneg a, hσ_pos]
    have hε2 : ε_θ ^ 2 ≤ (1/100000 : ℝ) ^ 2:=pow_le_pow_left₀ hεθ_pos.le (min_le_left _ _) 2
    have h13 : (130000000 : ℝ) * ε_θ ^ 2 ≤ 1/4:=by linarith only [hε2]
    have ha2σ : 0 ≤ a ^ 2 * σ:=by positivity
    nlinarith only [hsp, hE1, hE2, hE3, hE4, h13, ha2σ]
  have hD_lb : 1-(1/16)*a ^ 2 * σ ≤ Dtilde:=by
    have hmid_le : ∫ u in t1..t2, ‖ψP2 u‖ ^ 2 ≤ Dtilde:=by
      dsimp only [Dtilde]; rw [integral_of_le ht1_le_t2, integral_of_le hLtot_pos.le]
      have hc : ContinuousOn (fun u => ‖ψP2 u‖ ^ 2) (Icc 0 Ltot):=by
        have h_u : IntegrableOn gP2 (uIcc 0 Ltot) volume:=by
          rw [uIcc_of_le hLtot_pos.le]
          exact IntegrableOn.congr_set_ae (hgP2_mem.integrable one_le_two) Ioc_ae_eq_Icc.symm
        have:=continuousOn_primitive_interval h_u
        rw [uIcc_of_le hLtot_pos.le] at this; exact (continuousOn_const.add this).norm.pow 2
      exact setIntegral_mono_set (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc hL1_pos.le (by linarith only [ht2_le_t3, ht3_le_L])).eventuallyLE
    have hmid_eq : ∫ u in t1..t2, ‖ψP2 u‖ ^ 2 = ∫ s in σ..(ℓ - σ'), (R s) ^ 2:=by
      rw [integral_congr (g:=fun u => (R (σ + (u-t1))) ^ 2) fun u hu => by
        rw [uIcc_of_le ht1_le_t2] at hu; rw [hpiece2 u hu]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [φM, PiLp.single_apply, mul_pow]
        have hcs:=Real.cos_sq_add_sin_sq (θ (σ + (u-t1)))
        linear_combination (R (σ + (u-t1))) ^ 2*hcs]
      have hsh:=integral_comp_add_left (fun s => (R s) ^ 2) (σ - t1) (a:=t1) (b:=t2)
      simpa [show σ - t1+t1 = σ by ring, show σ - t1+t2 = ℓ - σ' by dsimp only [t2, t1, Lm]; ring,
        show ∀ u, σ - t1+u = σ + (u-t1) by intro u; ring] using hsh
    have hR2_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntegrableOn (fun s => (R s) ^ 2) (Ioc x y):=fun x y hx hxy hy => by
      have hcont : ContinuousOn (fun s => (R s) ^ 2) (Ioo 0 ℓ):=fun s hs => ((hRd s hs).continuousAt.pow 2).continuousWithinAt
      have hR_ub_all : ∀ s ∈ Ioo 0 ℓ, (R s) ^ 2 ≤ 2*(max E 0 + μ₀)/lam:=fun s hs => by
        have hEs:=hE s hs; have hcos:=Real.neg_one_le_cos (θ s)
        rw [le_div_iff₀ hlam_pos]
        nlinarith only [hEs, hcos, sq_nonneg (R' s), sq_nonneg (R s*deriv θ s), le_max_left E 0, hμ₀_pos]
      have hm_all : AEStronglyMeasurable (fun s => (R s) ^ 2) (volume.restrict (Ioc 0 ℓ)):=by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
      refine (integrableOn_const (C:=2*(max E 0 + μ₀)/lam) (hs:=measure_Ioc_lt_top.ne)).mono'
        (hm_all.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)) ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)
        (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem isOpen_Ioo.measurableSet)] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hR_ub_all s hs
    have hL_ub : ∫ s in (0 : ℝ)..σ, (R s) ^ 2 ≤ 4*a ^ 2 * σ ^ 3:=by
      rw [integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have h1:=setIntegral_mono_on ((hR2_int 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos])).mono_set Ioo_subset_Ioc_self)
        (integrableOn_const (C:=4*a ^ 2 * σ ^ 2) (hs:=measure_Ioo_lt_top.ne)) isOpen_Ioo.measurableSet fun s hs => by
          have hg:=(hgood s ⟨hs.1, hs.2.le.trans hσ_mem.2⟩).1.2
          have hRp:=hR_pos s ⟨hs.1, by linarith only [hs.2, hσ_mem.2, hδ_ℓ, hℓ_pos]⟩
          have hRs : R s ≤ 2*a * σ:=hg.trans (by nlinarith only [hs.2, ha_pos])
          nlinarith only [hRs, hRp]
      simp only [setIntegral_const, Real.volume_real_Ioo_of_le hσ_pos.le, sub_zero, smul_eq_mul] at h1
      linarith only [h1, show σ * (4*a ^ 2 * σ ^ 2)=4*a ^ 2 * σ ^ 3 by ring]
    have hR_ub : ∫ s in (ℓ - σ')..ℓ, (R s) ^ 2 ≤ 256*a ^ 2 * σ ^ 3:=by
      have hch:=integral_comp_sub_left (fun s => (R s) ^ 2) ℓ (a:=0) (b:=σ')
      rw [sub_zero] at hch; rw [← hch, integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hpre : (fun t : ℝ => ℓ - t) ⁻¹' Ioc (ℓ - σ') ℓ = Ico 0 σ':=by
        ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
      have hmp : MeasurePreserving (fun t : ℝ => ℓ - t) (volume.restrict (Ico 0 σ')) (volume.restrict (Ioc (ℓ - σ') ℓ)):=by
        rw [← hpre]; exact (Measure.measurePreserving_sub_left volume ℓ).restrict_preimage_emb (measurableEmbedding_subLeft ℓ) _
      have hint_rev : IntegrableOn (fun t => (R (ℓ - t)) ^ 2) (Ioo 0 σ') :=
        (hmp.integrable_comp_of_integrable
          (hR2_int (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)).mono_measure (Measure.restrict_mono Ioo_subset_Ico_self le_rfl)
      have h1:=setIntegral_mono_on hint_rev
        (integrableOn_const (C:=4*a ^ 2 * σ' ^ 2) (hs:=measure_Ioo_lt_top.ne)) isOpen_Ioo.measurableSet fun t ht => by
          have hg:=(hgood t ⟨ht.1, ht.2.le.trans hσ'_Ioc.2⟩).2.1.2; dsimp only [Rrev] at hg
          have hRp:=hR_pos (ℓ - t) ⟨by linarith only [ht.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos], by linarith only [ht.1]⟩
          have hRs : R (ℓ - t) ≤ 2*a * σ':=hg.trans (by nlinarith only [ht.2, ha_pos])
          nlinarith only [hRs, hRp]
      simp only [setIntegral_const, Real.volume_real_Ioo_of_le hσ'_Ioc.1.le, sub_zero, smul_eq_mul] at h1
      have hc : σ' ^ 3 ≤ (4 * σ) ^ 3:=pow_le_pow_left₀ hσ'_Ioc.1.le hσ'_hi 3
      have h1' : ∫ t in Ioo 0 σ', (R (ℓ - t)) ^ 2 ≤ 4*a ^ 2 * σ' ^ 3:=by
        linarith only [h1, show σ'*(4*a ^ 2 * σ' ^ 2)=4*a ^ 2 * σ' ^ 3 by ring]
      nlinarith only [h1', hc, sq_nonneg a]
    have hσ_bd : 260 * σ ^ 2 ≤ 1/16:=by
      have h1 : σ ≤ 1/100:=(min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [ha_pos]))
      nlinarith only [h1, hσ_pos]
    have hspl : ∫ s in (0 : ℝ)..ℓ, (R s) ^ 2=(∫ s in (0 : ℝ)..σ, (R s) ^ 2)+(∫ s in σ..(ℓ - σ'), (R s) ^ 2)+(∫ s in (ℓ - σ')..ℓ, (R s) ^ 2):=by
      have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntervalIntegrable (fun s => (R s) ^ 2) volume x y :=
        fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hR2_int x y hx hxy hy)
      rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos]))
            (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1])),
          integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]))
            (hi (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)]
    have h260 : 260*a ^ 2 * σ ^ 3 ≤ (1/16)*a ^ 2 * σ:=by
      have hm:=mul_le_mul_of_nonneg_right hσ_bd (by positivity : 0 ≤ a ^ 2 * σ)
      linarith only [hm, show 260*a ^ 2 * σ ^ 3=260 * σ ^ 2*(a ^ 2 * σ) by ring, show (1/16 : ℝ)*a ^ 2 * σ = 1/16*(a ^ 2 * σ) by ring]
    linarith only [hmid_le, hmid_eq, hL_ub, hR_ub, hspl, hmass_eq, h260]
  have hα_err : α ^ 2-1 ≤ (1/16)*a ^ 2 * σ:=by
    have h1 : |α - 1| ≤ 10000 * σ * ε_θ ^ 2:=by
      have : α - 1=(Ltot-2*π)/(2*π):=by dsimp only [α]; field_simp [h2pi.ne']
      rw [this, abs_div, abs_of_pos h2pi]
      calc |Ltot-2*π| / (2*π) ≤ (50000 * σ * ε_θ ^ 2)/6 :=
            div_le_div₀ (by positivity) hLtot_diff (by norm_num) (by linarith only [Real.pi_gt_three])
        _ ≤ 10000 * σ * ε_θ ^ 2:=by nlinarith only [hσ_pos, sq_nonneg ε_θ]
    have hεa : ε_θ ≤ a/100000:=min_le_right _ _
    have hε1 : ε_θ ≤ 1/100000:=min_le_left _ _
    have hσ1 : σ ≤ 1/100:=(min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [ha_pos]))
    have hε1_sq : ε_θ ^ 2 ≤ (1/100000 : ℝ) ^ 2:=pow_le_pow_left₀ hεθ_pos.le hε1 2
    have hsm_err : 10000 * σ * ε_θ ^ 2 ≤ 1:=by nlinarith only [hσ_pos, hσ1, hε1_sq]
    have hα_ub : α + 1 ≤ 3:=by linarith only [(abs_le.mp h1).2, hsm_err]
    have hα_nn : 0 ≤ α + 1:=by linarith only [(abs_le.mp h1).1, hsm_err]
    have hsq : α ^ 2-1=(α - 1)*(α + 1):=by ring
    rw [hsq]
    have hprod : (α - 1)*(α + 1) ≤ (10000 * σ * ε_θ ^ 2)*3:=by
      by_cases hn : 0 ≤ α - 1
      · exact mul_le_mul (abs_le.mp h1).2 hα_ub hα_nn (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hα_nn).trans (by positivity)
    have hε2 : ε_θ ^ 2 ≤ a ^ 2/10000000000:=by
      have hp:=pow_le_pow_left₀ hεθ_pos.le hεa 2
      linarith only [hp, show (a/100000 : ℝ) ^ 2=a ^ 2/10000000000 by ring]
    nlinarith only [hprod, hε2, hσ_pos]
  have hN_nn : 0 ≤ Ntilde:=intervalIntegral.integral_nonneg hLtot_pos.le fun _ _ => sq_nonneg _
  have hαN_lt : α ^ 2*Ntilde ≤ lam-(3/16)*a ^ 2 * σ:=by
    by_cases hneg : α ^ 2-1 ≤ 0
    · nlinarith only [hneg, hN_ub, hN_nn, hσ_pos, sq_nonneg a]
    · have hN_lt1 : Ntilde ≤ 1:=by nlinarith only [hN_ub, hlam_lt, hσ_pos, sq_nonneg a]
      have hpos_a : 0 ≤ α ^ 2-1:=by linarith only [hneg]
      nlinarith only [hN_ub, hα_err, hN_lt1, hN_nn, hpos_a]
  have h1 : lam*(1-(1/16)*a ^ 2 * σ) ≤ lam*Dtilde:=mul_le_mul_of_nonneg_left hD_lb hlam_pos.le
  have ha2σ_pos : 0 < a ^ 2 * σ:=mul_pos (sq_pos_of_pos ha_pos) hσ_pos
  have h2 : (1/16)*lam*(a ^ 2 * σ) < (3/16)*(a ^ 2 * σ):=by nlinarith only [hlam_lt, ha2σ_pos]
  linarith only [h1, hRQ_ineq, hαN_lt, h2, show lam*(1-(1/16)*a ^ 2 * σ)=lam-(1/16)*lam*(a ^ 2 * σ) by ring, show (3/16)*a ^ 2 * σ = (3/16)*(a ^ 2 * σ) by ring]
end DShapeGlue
end OvalsProof
set_option maxHeartbeats 800000 in
theorem OMA.r383_H4 : OMA.R_aist_ovals_problem_benguria_loss_R2.H4:=by
  intro m hm V p2 mu ev en sg adm fc q h ψ' e₁ e₂₀ μ₀ ℓ hadm_r hpos hlt hmin_r he₁ he₂₀ h12₀ hμ₀_pos hℓ_gt hℓ_le hIoo hψB_0 hzeroB hmean_r
  have h2pi : (0 : ℝ) < 2*π:=Real.two_pi_pos
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  have hsg_eq : ∀ v : V, OvalsProof.H1Per.signVec v=sg v:=fun v => by
    by_cases hv : v=0
    · subst hv; simp [OvalsProof.H1Per.signVec, sg]
    · exact OvalsProof.H1Per.signVec_of_ne_zero hv
  have hfc_eq : ∀ ν v : V, OvalsProof.forceTerm ν v=fc ν v:=fun ν v => by
    simp [OvalsProof.forceTerm, fc, hsg_eq]
  obtain ⟨h_per, h_mem, h_mean, hm1, u, hum, hubd, husgn, huint⟩:=hadm_r
  let ψB : OvalsProof.H1Per m:={ ψ₀:=q, g:=h, hg_per:=h_per, hg_mem:=h_mem, hmean:=h_mean }
  have hψB_adm : ψB.Admissible:=⟨hm1, u, hum, hubd, husgn.mono fun s hs hne => by
    have h1:=hs hne; rw [← hsg_eq] at h1; exact h1, huint⟩
  have hψB_min : ∀ ψ : OvalsProof.H1Per m, ψ.Admissible → ψB.energy ≤ ψ.energy:=fun ψ ⟨m1, u', hum', hubd', husgn', huint'⟩ =>
    hmin_r ψ.ψ₀ ψ.g ⟨ψ.hg_per, ψ.hg_mem, ψ.hmean, m1, u', hum', hubd', husgn'.mono fun s hs hne => by
      have h1:=hs hne; rw [hsg_eq] at h1; exact h1, huint'⟩
  have hzeroB' : ∀ s ∈ Icc ℓ (2*π), ψB.eval s=0:=fun s hs => by
    dsimp only [ev, p2] at hzeroB; exact hzeroB s hs
  have hψB_0' : ψB.eval 0=0:=by dsimp only [ev] at hψB_0; exact hψB_0
  have hnzB : ∀ s ∈ Ioo 0 ℓ, ψB.eval s ≠ 0:=fun s hs => (hIoo s hs).1
  have hd1 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψB.eval (ψ' s) s:=fun s hs => (hIoo s hs).2.1
  have hd2 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψB.energy • ψB.eval s)-OvalsProof.forceTerm (μ₀ • e₁) (ψB.eval s)) s :=
    fun s hs => by have h:=(hIoo s hs).2.2.1; dsimp only [en, ev, p2] at h; rw [← hfc_eq] at h; exact h
  have hplan : ∀ s ∈ Ioo 0 ℓ, ψB.eval s=inner ℝ e₁ (ψB.eval s) • e₁+inner ℝ e₂₀ (ψB.eval s) • e₂₀ :=
    fun s hs => (hIoo s hs).2.2.2.1
  have hplan' : ∀ s ∈ Ioo 0 ℓ, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂₀ (ψ' s) • e₂₀ :=
    fun s hs => (hIoo s hs).2.2.2.2
  have hmean_B : ∫ s in (0 : ℝ)..ℓ, OvalsProof.H1Per.signVec (ψB.eval s)=(-(2*π - ℓ)) • e₁:=by
    dsimp only [ev, p2] at hmean_r; simpa only [OvalsProof.H1Per.eval, ψB, hsg_eq] using hmean_r
  have hψB_e : ψB.energy = ψB.energy:=rfl
  have hμ_eq : μ₀ • e₁ = μ₀ • e₁:=rfl
  have hmass_B : ∫ s in (0 : ℝ)..ℓ, ‖ψB.eval s‖ ^ 2=1:=by
    have hm1:=hψB_adm.1; dsimp only [OvalsProof.H1Per.mass] at hm1
    have hcont_sq : Continuous (fun x => ‖ψB.eval x‖ ^ 2):=by
      exact (continuous_pow 2).comp ψB.eval_continuous.norm
    have hadj:=integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ:=volume) 0 ℓ)
      (hcont_sq.intervalIntegrable (μ:=volume) ℓ (2*π))
    have htail : ∫ s in ℓ..2*π, ‖ψB.eval s‖ ^ 2=0:=by
      rw [integral_congr (g:=fun _ => (0 : ℝ)) fun s hs => by
        rw [Set.uIcc_of_le hℓ_le] at hs; simp [ψB, hzeroB' s hs],
        intervalIntegral.integral_zero]
    linarith only [hm1, hadj, htail]
  have henergy_B : ∫ s in (0 : ℝ)..ℓ, ‖ψ' s‖ ^ 2 = ψB.energy:=by
    have htail_0 : ∫ s in ℓ..2*π, ‖ψB.g s‖ ^ 2=0:=by
      let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo 0 ℓ then ψB.g s else 0
      let g1 : ℝ → EuclideanSpace ℝ (Fin m):=OvalsProof.perWrap g0
      have hg0_mem : MemLp g0 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
        have heq : g0=Set.indicator (Ioo 0 ℓ) ψB.g:=by
          classical
          ext s; dsimp only [g0]; by_cases hs : s ∈ Ioo 0 ℓ
          · rw [if_pos hs, Set.indicator_of_mem hs]
          · rw [if_neg hs, Set.indicator_of_notMem hs]
        rw [heq]; exact ψB.hg_mem.indicator isOpen_Ioo.measurableSet
      have hprim_eq : ∀ s ∈ Icc (0 : ℝ) (2*π), ∫ t in (0 : ℝ)..s, g1 t = ψB.eval s:=fun s hs => by
        rw [integral_of_le hs.1,
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs.2) le_rfl) (OvalsProof.perWrap_ae_eq g0)),
          ← integral_of_le hs.1]
        by_cases hle : s ≤ ℓ
        · rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 s, g0 t = ∫ t in Ioo 0 s, ψB.g t :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans_le hle⟩]
          rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            ← integral_of_le hs.1, ← ψB.eval_sub 0 s, hψB_0', sub_zero]
        · push_neg at hle
          have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable g0 volume u v :=
            fun u v hu huv hv => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
              (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Set.Ioc_subset_Ioc hu hv))
          rw [← integral_add_adjacent_intervals (hi 0 ℓ le_rfl hℓ_pos.le hℓ_le) (hi ℓ s hℓ_pos.le hle.le hs.2)]
          have hL : ∫ t in (0 : ℝ)..ℓ, g0 t=0:=by
            rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            have : ∫ t in Ioo 0 ℓ, g0 t = ∫ t in Ioo 0 ℓ, ψB.g t :=
              setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
            rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
              ← integral_of_le hℓ_pos.le, ← ψB.eval_sub 0 ℓ, hψB_0', hzeroB' ℓ ⟨le_rfl, hℓ_le⟩, sub_self]
          have hR : ∫ t in ℓ..s, g0 t=0:=by
            rw [integral_of_le hle.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            have : ∫ t in Ioo ℓ s, g0 t = ∫ _ in Ioo ℓ s, (0 : EuclideanSpace ℝ (Fin m)) :=
              setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.1.le h.2)]
            rw [this, MeasureTheory.integral_zero]
          rw [hL, hR, add_zero, hzeroB' s ⟨hle.le, hs.2⟩]
      let ψ0 : OvalsProof.H1Per m :=
        { ψ₀:=0, g:=g1, hg_per:=OvalsProof.perWrap_periodic g0
          hg_mem:=hg0_mem.ae_eq (OvalsProof.perWrap_ae_eq g0).symm
          hmean:=by
            have:=hprim_eq (2*π) ⟨h2pi.le, le_rfl⟩
            rw [hzeroB' (2*π) ⟨hℓ_le, le_rfl⟩] at this; exact this }
      have hψ0_adm : ψ0.Admissible:=by
        obtain ⟨hm, u, hum, hubd, husgn, huint⟩:=hψB_adm
        refine ⟨by
          rw [← hm]; dsimp only [OvalsProof.H1Per.mass]
          exact integral_congr fun s hs => by
            rw [Set.uIcc_of_le h2pi.le] at hs; change ‖0 + ∫ t in (0 : ℝ)..s, g1 t‖ ^ 2=_
            rw [zero_add, hprim_eq s hs],
          u, hum, hubd, ?_, huint⟩
        filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm hne
        have hev : ψ0.eval s = ψB.eval s:=by
          change 0 + ∫ t in (0 : ℝ)..s, g1 t=_; rw [zero_add, hprim_eq s (Set.Ioc_subset_Icc_self hsm)]
        rw [hev] at hne ⊢; exact hs hne
      have hmin0:=hψB_min ψ0 hψ0_adm
      have he0 : ψ0.energy = ∫ s in (0 : ℝ)..ℓ, ‖ψB.g s‖ ^ 2:=by
        dsimp only [OvalsProof.H1Per.energy]
        rw [integral_of_le h2pi.le,
          MeasureTheory.integral_congr_ae ((OvalsProof.perWrap_ae_eq g0).mono fun s hs => by
            change ‖OvalsProof.perWrap g0 s‖ ^ 2=_; rw [hs]),
          ← integral_of_le h2pi.le]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable (fun s => ‖g0 s‖ ^ 2) volume u v :=
          fun u v hu huv hv => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
            ((hg0_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc hu hv) le_rfl)).integrable_norm_pow two_ne_zero)
        rw [← integral_add_adjacent_intervals (hi 0 ℓ le_rfl hℓ_pos.le hℓ_le) (hi ℓ (2*π) hℓ_pos.le hℓ_le le_rfl)]
        have hL : ∫ s in (0 : ℝ)..ℓ, ‖g0 s‖ ^ 2 = ∫ s in (0 : ℝ)..ℓ, ‖ψB.g s‖ ^ 2:=by
          rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by dsimp only [g0]; rw [if_pos hs]
        have hR : ∫ s in ℓ..2*π, ‖g0 s‖ ^ 2=0:=by
          rw [integral_of_le hℓ_le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo ℓ (2*π), ‖g0 s‖ ^ 2 = ∫ _ in Ioo ℓ (2*π), (0 : ℝ) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge hs.1.le h.2), norm_zero, zero_pow two_ne_zero]
          rw [this, MeasureTheory.integral_zero]
        rw [hL, hR, add_zero]
      have hsp:=integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hℓ_le) le_rfl)).integrable_norm_pow two_ne_zero))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hℓ_pos.le) le_rfl)).integrable_norm_pow two_ne_zero))
      have hnn : 0 ≤ ∫ s in ℓ..2*π, ‖ψB.g s‖ ^ 2:=intervalIntegral.integral_nonneg hℓ_le fun _ _ => sq_nonneg _
      dsimp only [OvalsProof.H1Per.energy] at hmin0 he0
      linarith only [hmin0, he0, hsp, hnn]
    have hg_eq : ∫ s in (0 : ℝ)..ℓ, ‖ψ' s‖ ^ 2 = ∫ s in (0 : ℝ)..ℓ, ‖ψB.g s‖ ^ 2:=by
      have hg_ae_eq : ∀ᵐ s ∂(volume.restrict (Ioo 0 ℓ)), ψ' s = ψB.g s:=by
        have hleb:=(ψB.hg_int_any 0 ℓ).ae_hasDerivAt_integral
        rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
        filter_upwards [hleb] with s hs hsm
        have h_eval : HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, ψB.g x) (ψ' s) s:=by
          have heq : (fun t => ∫ x in (0 : ℝ)..t, ψB.g x)=fun t => ψB.eval t - ψB.ψ₀ :=
            funext fun t => by dsimp only [OvalsProof.H1Per.eval]; abel
          rw [heq]; exact (hd1 s hsm).sub_const ψB.ψ₀
        exact h_eval.unique (hs (Set.uIcc_of_le hℓ_pos.le ▸ Set.Ioo_subset_Icc_self hsm) 0
          (Set.uIcc_of_le hℓ_pos.le ▸ ⟨le_rfl, hℓ_pos.le⟩))
      rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact MeasureTheory.integral_congr_ae (hg_ae_eq.mono fun s hs => by dsimp only; rw [hs])
    exact hg_eq.trans (by
      have hsp:=integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hℓ_le) le_rfl)).integrable_norm_pow two_ne_zero))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hℓ_pos.le) le_rfl)).integrable_norm_pow two_ne_zero))
      dsimp only [OvalsProof.H1Per.energy]
      linarith only [hsp, htail_0])
  obtain ⟨e₂, R, R', θ, E', he₂, h12, hR_pos, hR_lim0, hR_limℓ, hRd, hR'd, hθd, hθ'_pos,
    hθ_lim0, hθ_limℓ, hθ_cont, hJ_d, hE', hcos_int, hsin_int, hmass_eq, henergy_eq⟩ :=
    OvalsProof.convex_polar_caseB hm hℓ_gt hℓ_le hψB_adm (hψB_e ▸ hlt) (hψB_e ▸ hpos) hψB_min
      hd1 hd2 hnzB hzeroB' hψB_0' he₁ he₂₀ h12₀ hμ₀_pos hμ_eq hplan hplan' hmean_B hmass_B henergy_B
  exact OvalsProof.dshape_impossible hm hℓ_gt hℓ_le (hψB_e ▸ hpos) (hψB_e ▸ hlt) hμ₀_pos rfl hψB_min
    e₁ e₂ he₁ he₂ h12 hR_pos hR_lim0 hR_limℓ hRd hR'd hθd hθ'_pos hθ_lim0 hθ_limℓ hθ_cont
    hJ_d hE' hcos_int hsin_int hmass_eq henergy_eq

end R383_H4

theorem OMA.solution : type_of% @OMA.S_aist_ovals_problem_benguria_loss.main :=
  OMA.R_aist_ovals_problem_benguria_loss_R2.main OMA.r383_H1 OMA.r383_H2 OMA.r383_H3 OMA.r383_H4
