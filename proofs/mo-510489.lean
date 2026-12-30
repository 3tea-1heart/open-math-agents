import OMAStatements.S_mo_510489
import Mathlib
/-!
# Cutting simply connected plane domains into quasiconvex pieces

This proves the statement of the problem with the constant 162. Every simply
connected open set in the plane is cut by countably many crosscuts, whose
parts inside the set are pairwise disjoint, into pieces in which any two points
are joined by a path of length at most 162 times their distance, up to an
arbitrarily small error. Different crosscuts may share endpoints on the
boundary, and the family of cuts may be empty.

The existence of such a decomposition is not new. C. J. Bishop,
Tree-like decompositions of simply connected domains, Rev. Mat. Iberoam. 28
(2012), Theorem 1.1, states that every simply connected plane domain has a
family of disjoint circular arc crosscuts, with one absolute constant, whose
complementary components are Lipschitz crescents, and Lemma 2.1 there states
that such crescents are chord-arc. The argument below does not use that paper.
Another contributor submitted a complete Lean proof of this problem on
26 December 2026 and is sending it in parts. The present proof was written
without reading that one.

Method. The whole plane needs no cuts. For a proper domain a change of
coordinates, Lipschitz in both directions, makes the complement reach
arbitrarily far out on four rays. The complement is approximated by finite
sets in general position, not necessarily inside it, and the triangles with
empty circumscribed circles are formed. Some thin triangles are joined in
strips. Every side on the boundary of a strip or of a single remaining
triangle is kept as a cut. Two area estimates bound the number of these sides
that meet a given compact subset of the transformed domain. A diagonal
argument gives the limit, and a ball of points that see the whole strip gives
the clearance needed to carry short paths to the limit.

Argument and Lean text by an AI model (GPT-6.3 Astra), from statements partly
set out by Claude Opus 5.6, which also checked and submitted the file.
-/

section
open Set Filter Topology OMA.S_mo_510489

namespace CC

/-- The set has points arbitrarily far out on each of the four half-axes. -/
def FourRays (F : Set Plane) : Prop :=
  ∀ i : Fin 2, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ M : ℝ, ∃ r : ℝ, M < r ∧ 0 < r ∧
    EuclideanSpace.single i (s * r) ∈ F

def det (v w : Plane) : ℝ := v 0 * w 1 - v 1 * w 0

/-- General position: no three collinear, no four on a circle. -/
def GenPos (S : Finset Plane) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det (b - a) (c - a) ≠ 0) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ o : Plane, ¬ (dist a o = dist b o ∧ dist a o = dist c o ∧ dist a o = dist d o))

/-- What the finite samples must satisfy. -/
def Samples (F : Set Plane) (S : ℕ → Finset Plane) : Prop :=
  (∀ n, 3 ≤ (S n).card ∧ GenPos (S n)) ∧
  (∀ n, ∀ s ∈ S n, Metric.infDist s F ≤ 1 / ((n : ℝ) + 1)) ∧
  (∀ f ∈ F, Tendsto (fun n => Metric.infDist f (S n : Set Plane)) atTop (𝓝 0))

/-- The union of the open segments. -/
def opens (E : Set (Plane × Plane)) : Set Plane := ⋃ e ∈ E, openSegment ℝ e.1 e.2

/-- The decomposition with constant two, for a closed set F. -/
def Core (F : Set Plane) : Prop :=
  ∃ E : Set (Plane × Plane), E.Countable ∧
    (∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 ∈ F ∧ e.2 ∈ F ∧ openSegment ℝ e.1 e.2 ⊆ Fᶜ) ∧
    (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ e'.1 e'.2)) ∧
    IsOpen (Fᶜ \ opens E) ∧ ComponentsQuasiconvex (Fᶜ \ opens E) 2

end CC

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.A

noncomputable def coords : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

noncomputable def phase (a : ℝ) : ℂ := Complex.exp (Complex.I * a)

lemma phase_norm (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_I_mul_ofReal a

lemma phase_neg_mul (a : ℝ) : phase (-a) * phase a = 1 := by
  simp [phase, ← Complex.exp_add]

lemma phase_diff (a b : ℝ) : ‖phase a - phase b‖ ≤ dist a b := by
  have heq : phase a - phase b = (phase (a - b) - 1) * phase b := by
    rw [sub_mul, one_mul]
    unfold phase
    rw [← Complex.exp_add, ← mul_add, Complex.ofReal_sub, sub_add_cancel]
  rw [heq, norm_mul, phase_norm, mul_one, dist_eq_norm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma log_weight (r s : ℝ) (hs : 0 ≤ s) (h : s ≤ r) :
    dist (Real.log r) (Real.log s) * s ≤ r - s := by
  rcases hs.eq_or_lt with hz | hp
  · subst s
    simpa using h
  have hr := hp.trans_le h
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp h)),
    ← Real.log_div hr.ne' hp.ne']
  calc
    _ ≤ (r / s - 1) * s :=
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hr hp)) hs
    _ = r - s := by rw [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul]

noncomputable def spin (f : ℝ → ℝ) (z : ℂ) : ℂ := phase (f (Real.log ‖z‖)) * z

lemma spin_norm (f : ℝ → ℝ) (z : ℂ) : ‖spin f z‖ = ‖z‖ := by
  rw [spin, norm_mul, phase_norm, one_mul]

lemma spin_left (f : ℝ → ℝ) (z : ℂ) : spin (-f) (spin f z) = z := by
  rw [spin, spin_norm, Pi.neg_apply, spin, ← mul_assoc, phase_neg_mul, one_mul]

lemma spin_bound {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x y : ℂ) (h : ‖y‖ ≤ ‖x‖) :
    dist (spin f x) (spin f y) ≤ 2 * dist x y := by
  let a := f (Real.log ‖x‖)
  let b := f (Real.log ‖y‖)
  have hab : dist a b ≤ dist (Real.log ‖x‖) (Real.log ‖y‖) := by
    simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul (Real.log ‖x‖) (Real.log ‖y‖)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖phase a * x - phase b * y‖ ≤ _
  calc
    _ = ‖phase a * (x - y) + (phase a - phase b) * y‖ := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    _ ≤ ‖phase a * (x - y)‖ + ‖(phase a - phase b) * y‖ := norm_add_le _ _
    _ = ‖x - y‖ + ‖phase a - phase b‖ * ‖y‖ := by
      rw [norm_mul, phase_norm, one_mul, norm_mul]
    _ ≤ ‖x - y‖ + (‖x‖ - ‖y‖) := by
      exact add_le_add_right ((mul_le_mul_of_nonneg_right ((phase_diff a b).trans hab)
        (norm_nonneg y)).trans (log_weight _ _ (norm_nonneg y) h)) _
    _ ≤ 2 * ‖x - y‖ := by
      rw [two_mul]
      exact add_le_add_right ((le_abs_self _).trans (abs_norm_sub_norm_le x y)) _

lemma spin_lip {f : ℝ → ℝ} (hf : LipschitzWith 1 f) : LipschitzWith 2 (spin f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  norm_num only [NNReal.coe_ofNat]
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact spin_bound hf x y h
  · rw [dist_comm, dist_comm x y]
    exact spin_bound hf y x h

noncomputable def turn (f : ℝ → ℝ) (p : Plane) : Plane :=
  coords.symm (spin f (coords p))

lemma turn_left (f : ℝ → ℝ) (p : Plane) : turn (-f) (turn f p) = p := by
  rw [turn, turn, coords.apply_symm_apply, spin_left, coords.symm_apply_apply]

lemma turn_lip {f : ℝ → ℝ} (hf : LipschitzWith 1 f) : LipschitzWith 2 (turn f) := by
  simpa only [one_mul, mul_one] using!
    coords.symm.lipschitz.comp ((spin_lip hf).comp coords.lipschitz)

lemma turn_homeo {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    ∃ T : Plane ≃ₜ Plane, LipschitzWith 9 T ∧ LipschitzWith 9 T.symm ∧
      ∀ p, coords (T p) = phase (f (Real.log ‖p‖)) * coords p := by
  have hn : LipschitzWith 1 (-f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Pi.neg_apply, Pi.neg_apply, dist_neg_neg]
    exact hf.dist_le_mul _ _
  let T : Plane ≃ₜ Plane :=
    { toFun := turn f
      invFun := turn (-f)
      left_inv := turn_left f
      right_inv := fun p => by simpa only [neg_neg] using turn_left (-f) p
      continuous_toFun := (turn_lip hf).continuous
      continuous_invFun := (turn_lip hn).continuous }
  refine ⟨T, (turn_lip hf).weaken (by norm_num), (turn_lip hn).weaken (by norm_num), ?_⟩
  intro p
  change coords (turn f p) = _
  rw [turn, coords.apply_symm_apply, spin, coords.norm_map]

end CC.A

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.A

open scoped unitInterval

/-- A continuous logarithm with imaginary part going from zero to one full turn. -/
def OneTurn (f : I → ℂ) : Prop :=
  ∃ a : I → ℂ, Continuous a ∧ (a 0).im = 0 ∧ (a 1).im = 2 * Real.pi ∧
    ∀ s, Complex.exp (a s) = f s

lemma oneTurn_iff_of_log_ratio (f g : I → ℂ) (hf : ∀ s, f s ≠ 0) (hg : ∀ s, g s ≠ 0)
    (d : I → ℂ) (hd : Continuous d) (h0 : d 0 = 0) (h1 : d 1 = 0)
    (he : ∀ s, Complex.exp (d s) = g s / f s) : OneTurn g ↔ OneTurn f := by
  constructor
  · rintro ⟨a, ha, ha0, ha1, heq⟩
    refine ⟨fun s => a s - d s, ha.sub hd, by simp [h0, ha0], by simp [h1, ha1], ?_⟩
    intro s
    rw [Complex.exp_sub, heq, he, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hg s)]
  · rintro ⟨a, ha, ha0, ha1, heq⟩
    refine ⟨fun s => d s + a s, hd.add ha, by simp [h0, ha0], by simp [h1, ha1], ?_⟩
    intro s
    rw [Complex.exp_add, heq, he, div_mul_cancel₀ _ (hf s)]

/-- On nearby slices the quotient avoids the branch cut uniformly in the path parameter. -/
lemma oneTurn_constant (F : I × I → ℂ) (hc : Continuous F) (hn : ∀ z, F z ≠ 0)
    (hb : ∀ t, F (t, 0) = 1 ∧ F (t, 1) = 1) :
    IsLocallyConstant (fun t : I => OneTurn (fun s => F (t, s))) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro t
  let q := fun z : I × I => F z / F (t, z.2)
  have hq : Continuous q :=
    hc.div (hc.comp (continuous_const.prodMk continuous_snd)) (fun z => hn (t, z.2))
  have hs : {t} ×ˢ (univ : Set I) ⊆ q ⁻¹' Complex.slitPlane := by
    rintro ⟨u,s⟩ ⟨hu, -⟩
    change u = t at hu
    subst u
    change F (t,s) / F (t,s) ∈ Complex.slitPlane
    rw [div_self (hn _)]
    exact Complex.one_mem_slitPlane
  obtain ⟨U, V, ho, -, ht, hv, hu⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (Complex.isOpen_slitPlane.preimage hq) hs
  refine ⟨U, ho, ht (mem_singleton t), ?_⟩
  intro u h
  have hsl (s : I) : q (u,s) ∈ Complex.slitPlane := hu ⟨h, hv (mem_univ s)⟩
  have hqu : Continuous (fun s : I => q (u,s)) := hq.comp (Continuous.prodMk_right u)
  apply propext
  refine oneTurn_iff_of_log_ratio _ _ (fun s => hn (t,s)) (fun s => hn (u,s))
    (fun s => Complex.log (q (u,s))) (hqu.clog hsl) ?_ ?_ ?_
  · simp [q, (hb u).1, (hb t).1]
  · simp [q, (hb u).2, (hb t).2]
  · exact fun s => Complex.exp_log (Complex.slitPlane_ne_zero (hsl s))

lemma no_constant_turn : ¬ OneTurn (fun _ => 1) := by
  rintro ⟨a, ha, h0, h1, he⟩
  have hc : Continuous (fun s => (a s).im) := Complex.continuous_im.comp ha
  have hp : Real.pi ∈ Icc (a 0).im (a 1).im := by
    rw [h0, h1]
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hc hp
  change (a s).im = Real.pi at hs
  have h := congrArg Complex.re (he s)
  rw [Complex.exp_re, hs, Real.cos_pi, Complex.one_re] at h
  linarith [Real.exp_pos (a s).re]

lemma no_turn_contraction (F : I × I → ℂ) (hc : Continuous F) (hn : ∀ z, F z ≠ 0)
    (hb : ∀ t, F (t, 0) = 1 ∧ F (t, 1) = 1)
    (h0 : ∀ s : I, F (0,s) = Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))
    (h1 : ∀ s, F (1,s) = 1) : False := by
  have ht : OneTurn (fun s => F (0,s)) := by
    refine ⟨fun s => 2 * Real.pi * (s : ℝ) * Complex.I, by fun_prop, ?_, ?_,
      fun s => (h0 s).symm⟩ <;> simp
  have he := (oneTurn_constant F hc hn hb).apply_eq_of_preconnectedSpace 0 1
  have hlast : OneTurn (fun s => F (1,s)) := he.mp ht
  exact no_constant_turn (by simpa only [h1] using hlast)

end CC.A

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.A

open scoped unitInterval

noncomputable def roundLoop (p : Plane) (r s : ℝ) : Plane :=
  p + coords.symm ((r : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I))

lemma roundLoop_radius (p : Plane) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ‖roundLoop p r s - p‖ = r := by
  rw [roundLoop, add_sub_cancel_left, coords.symm.norm_map, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
  simp

/-- Each positive-radius circle about an omitted point has an omitted point. -/
lemma circle_missing {U : Set Plane} (hs : OMA.S_mo_510489.IsSimplyConnected U) {p : Plane} (hp : p ∉ U)
    {r : ℝ} (hr : 0 < r) : ∃ x ∉ U, ‖x - p‖ = r := by
  by_contra h
  have hm (s : ℝ) : roundLoop p r s ∈ U := by
    by_contra hn
    exact h ⟨_, hn, roundLoop_radius p hr s⟩
  have hpath : IsPath U (roundLoop p r 0) (roundLoop p r 0) (roundLoop p r) := by
    refine ⟨Continuous.continuousOn ?_, fun s _ => hm s, rfl, ?_⟩
    · unfold roundLoop
      fun_prop
    · simp [roundLoop]
  obtain ⟨H, hc, hu, ha, hb⟩ := hs.2.2 _ (hm 0) _ hpath
  let f := fun x : Plane => coords (x - p) / (r : ℂ)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hf (s : ℝ) : f (roundLoop p r s) = Complex.exp (2 * Real.pi * s * Complex.I) := by
    unfold f roundLoop
    rw [add_sub_cancel_left, coords.apply_symm_apply, mul_div_cancel_left₀ _ hr']
  have hf0 : f (roundLoop p r 0) = 1 := by simp [hf]
  let j := fun z : I × I => ((z.1 : ℝ), (z.2 : ℝ))
  have hj : Continuous j := by unfold j; fun_prop
  have hjm (z : I × I) : j z ∈ interval ×ˢ interval := ⟨z.1.property, z.2.property⟩
  let F := fun z : I × I => f (H (j z))
  apply no_turn_contraction F
  · have hfc : Continuous f := by unfold f; fun_prop
    exact hfc.comp (hc.comp_continuous hj hjm)
  · intro z
    have hne : H (j z) ≠ p := ne_of_mem_of_not_mem (hu (hjm z)) hp
    exact div_ne_zero (by rw [map_ne_zero_iff coords coords.injective]; exact sub_ne_zero.mpr hne) hr'
  · intro t
    change f (H (t, 0)) = 1 ∧ f (H (t, 1)) = 1
    rw [(hb t t.property).1, (hb t t.property).2, hf0]
    exact ⟨rfl, rfl⟩
  · intro s
    change f (H (0, s)) = _
    rw [(ha s s.property).1, hf]
  · intro s
    change f (H (1, s)) = _
    rw [(ha s s.property).2, hf0]

theorem unbounded_compl {U : Set Plane} (hU : IsOpen U) (hs : OMA.S_mo_510489.IsSimplyConnected U) (hne : U ≠ univ) :
    ∀ M : ℝ, ∃ p ∉ U, M < ‖p‖ := by
  clear hU
  intro M
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem U).mp hne
  obtain ⟨x, hx, hr⟩ := circle_missing hs hp (r := |M| + ‖p‖ + 1) (by positivity)
  exact ⟨x, hx, by linarith [norm_sub_le x p, le_abs_self M]⟩

end CC.A

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.A

/-- Choose radii far apart on the logarithmic scale, meeting arbitrary lower bounds. -/
lemma sparse_points {G : Set Plane} (hG : ∀ M : ℝ, ∃ p ∈ G, M < ‖p‖) (m : ℕ → ℝ) :
    ∃ g : ℕ → Plane, (∀ n, g n ∈ G ∧ m n < ‖g n‖ ∧ 0 < ‖g n‖) ∧
      ∀ n, Real.log ‖g n‖ + 2 * Real.pi < Real.log ‖g (n + 1)‖ := by
  have hp : ∀ (n : ℕ) (t : ℝ), ∃ p ∈ G, m n < ‖p‖ ∧ 0 < ‖p‖ ∧ t < Real.log ‖p‖ := by
    intro n t
    obtain ⟨p, hpg, hr⟩ := hG (max (m n) (Real.exp t))
    obtain ⟨hm, he⟩ := max_lt_iff.mp hr
    have hpos := (Real.exp_pos t).trans he
    exact ⟨p, hpg, hm, hpos, (Real.lt_log_iff_exp_lt hpos).mpr he⟩
  choose pick hpick using hp
  let g : ℕ → Plane := Nat.rec (pick 0 0)
    (fun n p => pick (n+1) (Real.log ‖p‖ + 2 * Real.pi))
  have hmem (n : ℕ) (t : ℝ) : pick n t ∈ G ∧ m n < ‖pick n t‖ ∧ 0 < ‖pick n t‖ :=
    ⟨(hpick n t).1, (hpick n t).2.1, (hpick n t).2.2.1⟩
  refine ⟨g, ?_, fun n => (hpick (n+1) (Real.log ‖g n‖ + 2 * Real.pi)).2.2.2⟩
  intro n
  cases n with
  | zero => exact hmem 0 0
  | succ k => exact hmem (k+1) (Real.log ‖g k‖ + 2 * Real.pi)

/-- Any principal arguments at these log radii admit a nonexpanding interpolation. -/
lemma extend_angles (u : ℕ → ℝ) (hu : ∀ n, u n + 2 * Real.pi < u (n+1)) (v : ℕ → ℂ) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ ∀ n, f (u n) = Complex.arg (v n) := by
  have hm : StrictMono u :=
    strictMono_nat_of_lt_succ fun n => (lt_add_of_pos_right _ (by positivity)).trans (hu n)
  have hd (i j : ℕ) (h : i < j) :
      dist (Complex.arg (v i)) (Complex.arg (v j)) ≤ dist (u i) (u j) := by
    have hgap := (hu i).trans_le (hm.monotone (Nat.succ_le_of_lt h))
    rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (hm h))]
    apply abs_le.mpr
    constructor <;> linarith only [hgap, Complex.arg_le_pi (v i), Complex.arg_le_pi (v j),
      Complex.neg_pi_lt_arg (v i), Complex.neg_pi_lt_arg (v j)]
  let a := fun x => Complex.arg (v (Function.invFun u x))
  have ha (i : ℕ) : a (u i) = Complex.arg (v i) := by
    unfold a
    rw [Function.leftInverse_invFun hm.injective i]
  have hl : LipschitzOnWith 1 a (range u) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [NNReal.coe_one, one_mul, ha, ha]
    rcases lt_trichotomy i j with h | rfl | h
    · exact hd i j h
    · simp
    · rw [dist_comm, dist_comm (u i)]
      exact hd j i h
  obtain ⟨f, hf, he⟩ := hl.extend_real
  exact ⟨f, hf, fun n => (he (mem_range_self n)).symm.trans (ha n)⟩

lemma phase_target (x y : ℂ) (hx : 0 < ‖x‖) (hy : ‖y‖ = ‖x‖) :
    phase (Complex.arg (y / x)) * x = y := by
  have h : ‖y / x‖ = 1 := by rw [norm_div, hy, div_self hx.ne']
  have he := Complex.norm_mul_exp_arg_mul_I (y / x)
  rw [h, Complex.ofReal_one, one_mul] at he
  rw [phase, mul_comm Complex.I, he, div_mul_cancel₀ _ (norm_pos_iff.mp hx)]

theorem twist {G : Set Plane} (hG : ∀ M : ℝ, ∃ p ∈ G, M < ‖p‖) :
    ∃ T : Plane ≃ₜ Plane, LipschitzWith 9 T ∧ LipschitzWith 9 T.symm ∧ FourRays (T '' G) := by
  obtain ⟨d, hd⟩ := exists_surjective_nat (Fin 2 × Bool × ℕ)
  let sign : Bool → ℝ := fun b => if b then 1 else -1
  obtain ⟨g, hg, hgap⟩ := sparse_points hG (fun n => ((d n).2.2 : ℝ))
  let y : ℕ → Plane := fun n =>
    EuclideanSpace.single (d n).1 (sign (d n).2.1 * ‖g n‖)
  have hyn (n : ℕ) : ‖y n‖ = ‖g n‖ := by
    unfold y sign
    split <;> simp
  obtain ⟨f, hf, hval⟩ := extend_angles (fun n => Real.log ‖g n‖) hgap
    (fun n => coords (y n) / coords (g n))
  obtain ⟨T, hl, hi, ht⟩ := turn_homeo hf
  have hit (n : ℕ) : T (g n) = y n := by
    apply coords.injective
    rw [ht, hval n]
    apply phase_target
    · rw [coords.norm_map]
      exact (hg n).2.2
    · rw [coords.norm_map, coords.norm_map, hyn]
  refine ⟨T, hl, hi, ?_⟩
  intro i s hs M
  obtain ⟨b, hb⟩ : ∃ b, sign b = s := by
    rcases hs with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  obtain ⟨n, hn⟩ := hd (i, b, k)
  have hm := (hg n).2.1
  rw [hn] at hm
  refine ⟨‖g n‖, hk.trans hm, (hg n).2.2, g n, (hg n).1, ?_⟩
  rw [hit]
  simp only [y, hn, hb]

end CC.A

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.B

private theorem large_coordinate (v : Plane) : ∃ i : Fin 2, ‖v‖ ≤ 2 * |v i| := by
  by_contra! h
  have hsq (i : Fin 2) := (sq_lt_sq₀ (by positivity) (norm_nonneg v)).mpr (h i)
  have hv := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_two] at hv
  simp only [mul_pow, sq_abs] at hsq
  linarith only [hsq 0, hsq 1, hv, norm_nonneg v, sq_nonneg ‖v‖]

/-- Choose the four points once, independently of the test vector. -/
private theorem ray_points {F : Set Plane} (h4 : FourRays F) (M : ℝ) :
    ∃ f : Fin 2 × Bool → Plane, (∀ j, f j ∈ F) ∧
      ∀ v : Plane, ∃ j, ‖v‖ * (|M| + 2) ≤ inner ℝ v (f j) := by
  let sign (b : Bool) : ℝ := if b then 1 else -1
  have hs (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]
  choose r hr _hf hm using fun j : Fin 2 × Bool =>
    h4 j.1 (sign j.2) (hs j.2) (2 * (|M| + 2))
  refine ⟨fun j => EuclideanSpace.single j.1 (sign j.2 * r j), hm, ?_⟩
  intro v
  obtain ⟨i, hi⟩ := large_coordinate v
  have hb : ∃ b : Bool, sign b * v i = |v i| := by
    rcases le_total 0 (v i) with h | h
    · exact ⟨true, by simp [sign, abs_of_nonneg h]⟩
    · exact ⟨false, by simp [sign, abs_of_nonpos h]⟩
  obtain ⟨b, hb⟩ := hb
  let j := (i, b)
  refine ⟨j, ?_⟩
  change ‖v‖ * (|M| + 2) ≤ inner ℝ v (EuclideanSpace.single i (sign b * r j))
  rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real]
  calc
    _ ≤ 2 * |v i| * (|M| + 2) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = |v i| * (2 * (|M| + 2)) := by ring
    _ ≤ |v i| * r j := mul_le_mul_of_nonneg_left (hr j).le (abs_nonneg _)
    _ = _ := by rw [← hb]; ring

private theorem support_sites {F : Set Plane} (h4 : FourRays F)
    {S : ℕ → Finset Plane} (hS : Samples F S) (M : ℝ) :
    ∃ A : ℝ, ∀ᶠ n in atTop, ∀ v : Plane, ∃ s ∈ S n,
      ‖s‖ ≤ A ∧ ‖v‖ * (|M| + 1) ≤ inner ℝ v s := by
  obtain ⟨f, hf, hsup⟩ := ray_points h4 M
  obtain ⟨A, hA⟩ := (Set.finite_range fun j => ‖f j‖ + 1).bddAbove
  have he : ∀ᶠ n in atTop, ∀ j, Metric.infDist (f j) (S n : Set Plane) < 1 :=
    eventually_all.mpr fun j => (hS.2.2 _ (hf j)).eventually (gt_mem_nhds zero_lt_one)
  refine ⟨A, ?_⟩
  filter_upwards [he] with n hn v
  obtain ⟨j, hj⟩ := hsup v
  have hne : (S n : Set Plane).Nonempty :=
    Finset.coe_nonempty.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hS.1 n).1))
  obtain ⟨s, hs, hd⟩ := (Metric.infDist_lt_iff hne).mp (hn j)
  refine ⟨s, hs, ?_, ?_⟩
  · have hds : dist s (f j) ≤ 1 := (dist_comm _ _).trans_le hd.le
    exact (norm_le_norm_add_const_of_dist_le hds).trans (hA (Set.mem_range_self j))
  have h := real_inner_le_norm v (f j - s)
  rw [inner_sub_right] at h
  rw [dist_eq_norm] at hd
  linarith only [hj, h, mul_le_mul_of_nonneg_left hd.le (norm_nonneg v)]

private theorem support_hull {S : Finset Plane} {M A : ℝ}
    (hsup : ∀ v : Plane, ∃ s ∈ S, ‖s‖ ≤ A ∧ ‖v‖ * (|M| + 1) ≤ inner ℝ v s) :
    Metric.closedBall (0 : Plane) M ⊆ interior (convexHull ℝ (S : Set Plane)) := by
  have hM : M < |M| + 1 := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  refine (Metric.closedBall_subset_ball hM).trans (interior_maximal ?_ Metric.isOpen_ball)
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  by_contra hout
  obtain ⟨a, ha, _⟩ := hsup 0
  have hne : (convexHull ℝ (S : Set Plane)).Nonempty :=
    ⟨a, subset_convexHull ℝ _ ha⟩
  have hcv := convex_convexHull ℝ (S : Set Plane)
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (S.finite_toSet.isClosed_convexHull ℝ).isComplete hcv z
  have hpos : 0 < ‖z - p‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hout (e.symm ▸ hp)))
  obtain ⟨s, hs, _, h⟩ := hsup (z - p)
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hcv hp).mp hmin s (subset_convexHull ℝ _ hs)
  have hself : 0 ≤ inner ℝ (z - p) (z - p) := real_inner_self_nonneg
  rw [inner_sub_right] at hproj hself
  linarith only [h, hproj, hself, real_inner_le_norm (z - p) z, mul_lt_mul_of_pos_left hz hpos]

private theorem support_disk {S : Finset Plane} {M A : ℝ}
    (hsup : ∀ v : Plane, ∃ s ∈ S, ‖s‖ ≤ A ∧ ‖v‖ * (|M| + 1) ≤ inner ℝ v s)
    (o : Plane) (R : ℝ) (hempty : ∀ s ∈ S, R ≤ dist s o)
    (hmeet : (Metric.closedBall o R ∩ Metric.closedBall 0 M).Nonempty) :
    ‖o‖ ≤ A ^ 2 + A ∧ R ≤ A ^ 2 + A := by
  obtain ⟨z, hz, hm⟩ := hmeet
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  obtain ⟨s, hs, hA, h⟩ := hsup o
  have hd : dist o z ≤ dist o s := by
    rw [dist_comm o z, dist_comm o s]
    exact (Metric.mem_closedBall.mp hz).trans (hempty _ hs)
  have h2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hd
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at h2
  have hnon := (norm_nonneg s).trans hA
  have hz' := (real_inner_le_norm o z).trans
    (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self M)) (norm_nonneg o))
  have hs' := (sq_le_sq₀ (norm_nonneg s) hnon).mpr hA
  have ho : ‖o‖ ≤ A ^ 2 := by
    linarith only [h2, h, hz', hs', sq_nonneg ‖z‖, norm_nonneg o]
  refine ⟨ho.trans (le_add_of_nonneg_right hnon), (hempty s hs).trans ?_⟩
  rw [dist_comm]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add ho hA)

theorem local_bounds {F : Set Plane} (h4 : FourRays F) {S : ℕ → Finset Plane} (hS : Samples F S) (M : ℝ) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      Metric.closedBall (0 : Plane) M ⊆ interior (convexHull ℝ (S n : Set Plane)) ∧
      ∀ (o : Plane) (R : ℝ), (∀ s ∈ S n, R ≤ dist s o) →
        (Metric.closedBall o R ∩ Metric.closedBall 0 M).Nonempty → ‖o‖ ≤ B ∧ R ≤ B := by
  obtain ⟨A, hA⟩ := support_sites h4 hS M
  exact ⟨A ^ 2 + A, hA.mono fun _ h => ⟨support_hull h, support_disk h⟩⟩

end CC.B

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.B

open scoped Classical

private theorem line_avoid {a b : Plane} (hab : a ≠ b) :
    ∀ᶠ x in residual Plane, det (b - a) (x - a) ≠ 0 := by
  apply residual_of_dense_open
  · exact isOpen_ne_fun (f := fun x : Plane => det (b - a) (x - a))
      (by unfold det; fun_prop) continuous_const
  rw [Metric.dense_iff]
  intro p r hr
  by_contra h
  have hz : ∀ x ∈ Metric.ball p r, det (b - a) (x - a) = 0 := by
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  have hp := hz p (Metric.mem_ball_self hr)
  have hh := half_pos hr
  have ht (i : Fin 2) : det (b - a) (p + EuclideanSpace.single i (r / 2) - a) = 0 := by
    apply hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [Real.norm_eq_abs, abs_of_pos hr] using half_lt_self hr
  have h₀ := ht 0
  have h₁ := ht 1
  simp [det] at hp h₀ h₁
  apply hab
  ext i
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a i - b i) * (r / 2) = 0 from ?_)).resolve_right hh.ne'
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · linear_combination hp - h₁
  · linear_combination h₀ - hp

private theorem same_bisector {a b o p : Plane}
    (ho : dist a o = dist b o) (hp : dist a p = dist b p) :
    (b - a) 0 * (o 0 - p 0) + (b - a) 1 * (o 1 - p 1) = 0 := by
  have h := congrArg (fun r : ℝ => r ^ 2) ho
  have k := congrArg (fun r : ℝ => r ^ 2) hp
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    PiLp.sub_apply] at h k ⊢
  linear_combination (h - k) / 2

theorem center_unique {a b c o p : Plane} (hd : det (b - a) (c - a) ≠ 0)
    (hob : dist a o = dist b o) (hoc : dist a o = dist c o)
    (hpb : dist a p = dist b p) (hpc : dist a p = dist c p) : o = p := by
  have h := same_bisector hob hpb
  have k := same_bisector hoc hpc
  ext i
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show det (b - a) (c - a) * (o i - p i) = 0 from ?_)).resolve_left hd
  unfold det
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · linear_combination (c - a) 1 * h - (b - a) 1 * k
  · linear_combination (b - a) 0 * k - (c - a) 0 * h

private theorem circle_avoid {a b c : Plane} (hd : det (b - a) (c - a) ≠ 0) :
    ∀ᶠ x in residual Plane, ∀ p : Plane,
      dist a p = dist b p → dist a p = dist c p → dist a p ≠ dist x p := by
  by_cases he : ∃ o : Plane, dist a o = dist b o ∧ dist a o = dist c o
  · obtain ⟨o, hob, hoc⟩ := he
    have hs : (Metric.sphere o (dist a o))ᶜ ∈ residual Plane :=
      residual_of_dense_open Metric.isClosed_sphere.isOpen_compl
        (interior_eq_empty_iff_dense_compl.mp (interior_sphere' _ _))
    filter_upwards [hs] with x hx p hpb hpc hpx
    obtain rfl := center_unique hd hob hoc hpb hpc
    exact hx (Metric.mem_sphere.mpr hpx.symm)
  · exact Eventually.of_forall fun _ p hb hc => (he ⟨p, hb, hc⟩).elim

private theorem insert_good {S : Finset Plane} (hg : GenPos S) (x : Plane)
    (hl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → det (b - a) (x - a) ≠ 0)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ∀ p : Plane, dist a p = dist b p → dist a p = dist c p → dist a p ≠ dist x p) :
    GenPos (insert x S) := by
  have old {a : Plane} (ha : a ∈ insert x S) (hne : a ≠ x) : a ∈ S :=
    (Finset.mem_insert.mp ha).resolve_left hne
  constructor
  · intro a ha b hb c hc' hab hac hbc
    rcases Finset.mem_insert.mp ha with e | ha'
    · subst x
      have h := hl b (old hb hab.symm) c (old hc' hac.symm) hbc
      rw [show det (b - a) (c - a) = det (c - b) (a - b) by
        simp only [det, PiLp.sub_apply]; ring]
      exact h
    rcases Finset.mem_insert.mp hb with e | hb'
    · subst x
      have h := hl c (old hc' hbc.symm) a ha' hac.symm
      rw [show det (b - a) (c - a) = det (a - c) (b - c) by
        simp only [det, PiLp.sub_apply]; ring]
      exact h
    rcases Finset.mem_insert.mp hc' with rfl | hm
    · exact hl a ha' b hb' hab
    exact hg.1 a ha' b hb' c hm hab hac hbc
  · rintro a ha b hb c hm d hd hab hac had hbc hbd hcd p ⟨eb, ec, ed⟩
    rcases Finset.mem_insert.mp ha with e | ha'
    · subst x
      exact hc b (old hb hab.symm) c (old hm hac.symm) d (old hd had.symm)
        hbc hbd hcd p (eb.symm.trans ec) (eb.symm.trans ed) eb.symm
    rcases Finset.mem_insert.mp hb with e | hb'
    · subst x
      exact hc a ha' c (old hm hbc.symm) d (old hd hbd.symm) hac had hcd p ec ed eb
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hc a ha' b hb' d (old hd hcd.symm) hab had hbd p eb ed ec
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hc a ha' b hb' c hm' hab hac hbc p eb ec ed
    exact hg.2 a ha' b hb' c hm' d hd' hab hac had hbc hbd hcd p ⟨eb, ec, ed⟩

theorem fresh_site {S : Finset Plane} (hg : GenPos S) (p : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ x ∉ S, dist x p < r ∧ GenPos (insert x S) := by
  have hf : ∀ᶠ x in residual Plane, ∀ a ∈ S, x ≠ a := by
    exact S.eventually_all.mpr fun a _ =>
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton a)
  have hl : ∀ᶠ x in residual Plane, ∀ a ∈ S, ∀ b ∈ S,
      a ≠ b → det (b - a) (x - a) ≠ 0 := by
    refine S.eventually_all.mpr fun a _ => S.eventually_all.mpr fun b _ => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => (h hab).elim
    exact (line_avoid hab).mono fun _ h _ => h
  have hc : ∀ᶠ x in residual Plane, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → ∀ q : Plane,
      dist a q = dist b q → dist a q = dist c q → dist a q ≠ dist x q := by
    refine S.eventually_all.mpr fun a ha => S.eventually_all.mpr fun b hb =>
      S.eventually_all.mpr fun c hm => ?_
    by_cases h : det (b - a) (c - a) = 0
    · exact Eventually.of_forall fun _ hab hac hbc => (hg.1 a ha b hb c hm hab hac hbc h).elim
    exact (circle_avoid h).mono fun _ k _ _ _ => k
  obtain ⟨x, hx, hxf, hxl, hxc⟩ :=
    Metric.dense_iff.mp (dense_of_mem_residual (hf.and (hl.and hc))) p r hr
  exact ⟨x, fun hm => hxf x hm rfl, hx, insert_good hg x hxl hxc⟩

end CC.B

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.B

open scoped Classical

/-- The targets may repeat. Each occurrence adds a fresh site. -/
private theorem perturb_targets {F : Set Plane} {r : ℝ} (hr : 0 < r) (l : List Plane)
    (hl : ∀ p ∈ l, p ∈ F) :
    ∃ S : Finset Plane, S.card = l.length ∧ GenPos S ∧
      (∀ s ∈ S, Metric.infDist s F ≤ r) ∧
      ∀ p ∈ l, ∃ s ∈ S, dist p s < r := by
  induction l with
  | nil => exact ⟨∅, by simp [GenPos]⟩
  | cons p l ih =>
    obtain ⟨S, hcard, hg, hs, ht⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    obtain ⟨x, hx, hxp, hnew⟩ := fresh_site hg p hr
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hx, hcard, List.length_cons],
      hnew, ?_, ?_⟩
    · intro s h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact (Metric.infDist_le_dist_of_mem (hl p List.mem_cons_self)).trans hxp.le
      exact hs s h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨x, Finset.mem_insert_self _ _, (dist_comm _ _).trans_lt hxp⟩
    obtain ⟨s, h, e⟩ := ht a ha
    exact ⟨s, Finset.mem_insert_of_mem h, e⟩

private theorem sample_ball {F : Set Plane} (hF : IsClosed F) {p : Plane} (hp : p ∈ F)
    (M r : ℝ) (hr : 0 < r) :
    ∃ S : Finset Plane, (3 ≤ S.card ∧ GenPos S) ∧
      (∀ s ∈ S, Metric.infDist s F ≤ r) ∧
      ∀ f ∈ F, ‖f‖ ≤ M → Metric.infDist f (S : Set Plane) ≤ r + r := by
  obtain ⟨t, hsub, ht, hcov⟩ :=
    ((isCompact_closedBall (0 : Plane) M).inter_left hF).finite_cover_balls hr
  let l := p :: p :: p :: ht.toFinset.toList
  have hl : ∀ a ∈ l, a ∈ F := by
    intro a ha
    simp only [l, List.mem_cons, Finset.mem_toList, ht.mem_toFinset] at ha
    rcases ha with rfl | rfl | rfl | ha
    · exact hp
    · exact hp
    · exact hp
    exact (hsub ha).1
  obtain ⟨S, hcard, hg, hs, htarg⟩ := perturb_targets hr l hl
  refine ⟨S, ⟨?_, hg⟩, hs, ?_⟩
  · rw [hcard]
    simp only [l, List.length_cons]
    omega
  intro f hf hm
  have hf' := hcov ⟨hf, by simpa only [Metric.mem_closedBall, dist_zero_right] using hm⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp hf'
  obtain ⟨hat, hfa⟩ := mem_iUnion.mp ha
  obtain ⟨s, hs', has⟩ := htarg a (by simp [l, hat])
  exact (Metric.infDist_le_dist_of_mem (show s ∈ (S : Set Plane) from hs')).trans
    ((dist_triangle f a s).trans (add_le_add (Metric.mem_ball.mp hfa).le has.le))

theorem sampling {F : Set Plane} (hF : IsClosed F) (h4 : FourRays F) :
    ∃ S : ℕ → Finset Plane, Samples F S := by
  obtain ⟨_, _, _, hp⟩ := h4 0 1 (Or.inl rfl) 0
  choose S hg hs hcov using fun n : ℕ =>
    sample_ball hF hp n (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨S, hg, hs, ?_⟩
  intro f hf
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum := hlim.add hlim
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => Metric.infDist_nonneg) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f‖)] with n hn
  exact hcov n f hf hn

end CC.B

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC

abbrev Edge := Plane × Plane

def len (e : Edge) := dist e.1 e.2
def cut (e : Edge) := segment ℝ e.1 e.2
def slit (e : Edge) := openSegment ℝ e.1 e.2
def sameEdge (e f : Edge) := e = f ∨ e = f.swap
def side (e : Edge) (x : Plane) := det (e.2 - e.1) (x - e.1)
def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

structure Tri where
  p : Plane
  q : Plane
  r : Plane
  o : Plane
  R : ℝ
  deriving Inhabited

namespace Tri
def verts (t : Tri) : Set Plane := {t.p, t.q, t.r}
def face (t : Tri) := convexHull ℝ t.verts
def sides (t : Tri) : Finset Edge :=
  {(t.p,t.q), (t.q,t.p), (t.q,t.r), (t.r,t.q), (t.r,t.p), (t.p,t.r)}
def Has (t : Tri) (e : Edge) := e.1 ∈ t.verts ∧ e.2 ∈ t.verts ∧ e.1 ≠ e.2
def Third (t : Tri) (e : Edge) (u : Plane) :=
  u ∈ t.verts ∧ u ≠ e.1 ∧ u ≠ e.2
def Inward (t : Tri) (e : Edge) (z : Plane) :=
  ∀ u, t.Third e u → 0 < side e u * side e z
def s (t : Tri) := min (dist t.p t.q) (min (dist t.q t.r) (dist t.r t.p))
def d (t : Tri) := max (dist t.p t.q) (max (dist t.q t.r) (dist t.r t.p))
def b (t : Tri) := t.d ^ 2 / (100 * t.R)
def Thin (t : Tri) := t.s ≤ t.b
def Long (t : Tri) (e : Edge) := t.Has e ∧ t.s < len e

structure Sound (t : Tri) (S : Finset Plane) : Prop where
  sites : t.verts ⊆ (S : Set Plane)
  nondeg : det (t.q - t.p) (t.r - t.p) ≠ 0
  pos : 0 < t.R
  circle : ∀ a ∈ t.verts, dist a t.o = t.R
  empty : ∀ a ∈ S, t.R ≤ dist a t.o
  tight : ∀ a ∈ S, dist a t.o = t.R → a ∈ t.verts

structure Metrics (t : Tri) : Prop where
  pos : 0 < t.s
  sd : t.s ≤ t.d
  diam : t.d ≤ 2 * t.R
  budget : t.b ≤ t.d / 50
  lengths : ∀ e, t.Has e → t.s ≤ len e ∧ len e ≤ t.d
  far : ∀ e, t.Thin → t.Long e → 49 * t.d ≤ 50 * len e
  within : ∀ x ∈ t.face, dist x t.o ≤ t.R
end Tri

def region (T : Finset Tri) : Set Plane := {x | ∃ t ∈ T, x ∈ t.face}
def edges (T : Finset Tri) : Finset Edge := T.biUnion Tri.sides
def Two (T : Finset Tri) (e : Edge) (p q : Tri) :=
  p ∈ T ∧ q ∈ T ∧ p ≠ q ∧ p.Has e ∧ q.Has e
def Exposed (T : Finset Tri) (p : Tri) (e : Edge) :=
  p ∈ T ∧ p.Has e ∧ ∀ q ∈ T, q.Has e → q = p
def StrictIn (T : Finset Tri) (z : Plane) :=
  ∀ p e, Exposed T p e → p.Inward e z

/-- All side inventories include both orders. -/
structure Mesh (S : Finset Plane) (T : Finset Tri) : Prop where
  gp : GenPos S
  sound : ∀ t ∈ T, t.Sound S
  unique : ∀ p ∈ T, ∀ q ∈ T, p.o = q.o → p = q
  sides : ∀ t ∈ T, ∀ e, e ∈ t.sides ↔ t.Has e
  third : ∀ t ∈ T, ∀ e, t.Has e → ∃ u, t.Third e u ∧
    side e u ≠ 0 ∧ t.verts = {e.1,e.2,u}
  cover : region T = convexHull ℝ (S : Set Plane)
  meet : ∀ p ∈ T, ∀ q ∈ T, p.face ∩ q.face = convexHull ℝ (p.verts ∩ q.verts)
  site : ∀ p ∈ T, ∀ a ∈ S, a ∈ p.face → a ∈ p.verts
  onEdge : ∀ e ∈ edges T, ∀ x ∈ slit e, ∀ p ∈ T, x ∈ p.face → p.Has e
  apart : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint (interior p.face) (interior q.face)
  opp : ∀ e p q, Two T e p q → ∀ a b, p.Third e a → q.Third e b →
    side e a * side e b < 0
  pair : ∀ e p q, Two T e p q → ∀ r ∈ T, r.Has e → r = p ∨ r = q
  two : ∀ e ∈ edges T, ∀ x ∈ slit e, x ∈ interior (region T) → ∃ p q, Two T e p q
  simple : ∀ e ∈ edges T, ∀ f ∈ edges T,
    ¬ sameEdge e f → Disjoint (slit e) (slit f)

/-- Local geometry, also for subfamilies. -/
structure Patches (S : Finset Plane) (T : Finset Tri) : Prop where
  half : ∀ t ∈ T, ∀ e, t.Has e → ∀ u, t.Third e u → ∀ x ∈ slit e,
    ∀ᶠ y in 𝓝 x, y ∈ t.face ↔ 0 ≤ side e u * side e y
  front : ∀ A ⊆ T, ∀ x ∈ frontier (region A),
    (∃ p ∈ A, x ∈ p.verts) ∨ ∃ p e, Exposed A p e ∧ x ∈ slit e
  outer : ∀ A ⊆ T, ∀ p e, Exposed A p e → cut e ⊆ frontier (region A)

def j (T : Finset Tri) (e : Edge) : ℝ :=
  if h : ∃ w : Tri × Tri, Two T e w.1 w.2 then
    dist h.choose.1.o h.choose.2.o else 0

def BoundedTri (M : ℝ) (t : Tri) :=
  ‖t.o‖ ≤ M ∧ t.R ≤ M ∧ t.face ⊆ Metric.closedBall 0 M
def Eligible (T : Finset Tri) (δ M : ℝ) (e : Edge) :=
  δ / 4 ≤ len e ∧ ‖e.1‖ ≤ M ∧ ‖e.2‖ ≤ M ∧
    ∃ p q, Two T e p q ∧ ‖p.o‖ ≤ M ∧ ‖q.o‖ ≤ M
def allowance (T : Finset Tri) (δ M : ℝ) (e : Edge) :=
  if Eligible T δ M e then j T e else 0
def fee (δ M : ℝ) (t : Tri) :=
  if BoundedTri M t ∧ δ / 2 ≤ t.d then t.s else 0
def fund (T : Finset Tri) (δ M : ℝ) (t : Tri) :=
  fee δ M t + ∑ e ∈ t.sides, allowance T δ M e
def AreaControl (T : Finset Tri) :=
  ∀ δ M : ℝ, 0 < δ → 1 ≤ M →
    (∑ t ∈ T, fund T δ M t) ≤ 128 * M ^ 3 / δ ^ 2 + 128 * M ^ 2 / δ

structure Step where
  t : Tri
  i : Edge
  o : Edge
  deriving Inhabited

namespace Step
def left (a : Step) := a.i.1 ≠ a.o.1
def short (a : Step) : Edge :=
  if a.left then (a.i.1,a.o.1) else (a.i.2,a.o.2)
def fixedPt (a : Step) : Plane := if a.left then a.i.2 else a.i.1
def Link (a b : Step) := a.o = b.i
def rev (a : Step) : Step := ⟨a.t, a.o.swap, a.i.swap⟩
structure OK (a : Step) : Prop where
  thin : a.t.Thin
  input : a.t.Long a.i
  output : a.t.Long a.o
  move : (a.i.1 ≠ a.o.1 ∧ a.i.2 = a.o.2) ∨ (a.i.1 = a.o.1 ∧ a.i.2 ≠ a.o.2)
  small : len a.short = a.t.s
  verts : a.t.verts = {a.short.1, a.short.2, a.fixedPt}
  forward : 0 < side a.i a.short.2
  back : side a.o a.short.1 < 0
end Step

abbrev Block := List Step

def tris (l : Block) := (l.map Step.t).toFinset
def body (l : Block) := region (tris l)
def entry (l : Block) := (l.head?.getD default).i
def exitSide (l : Block) := (l.getLast?.getD default).o
def terminal (l : Block) (e : Edge) := sameEdge e (entry l) ∨ sameEdge e (exitSide l)
def flip (l : Block) := l.reverse.map Step.rev
def W (l : Block) : ℝ :=
  (l.map fun a => a.t.s).sum +
    (l.zipWith (fun a b => dist a.t.o b.t.o) l.tail).sum

structure Strip (l : Block) : Prop where
  ne : l ≠ []
  clear : (l.map Step.t).Nodup
  steps : ∀ a ∈ l, a.OK
  link : l.IsChain Step.Link
  cost : ∀ a ∈ l, W l ≤ a.t.b

def IsBlock (l : Block) := Strip l ∨ ∃ a : Step, l = [a] ∧ ¬ a.t.Thin

structure Division (T : Finset Tri) (L : Finset Block) : Prop where
  valid : ∀ l ∈ L, IsBlock l
  sub : ∀ l ∈ L, tris l ⊆ T
  cover : ∀ t ∈ T, ∃ l ∈ L, t ∈ tris l
  apart : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → Disjoint (tris l) (tris k)

structure Packed (T : Finset Tri) (L : Finset Block) : Prop extends Division T L where
  stop : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → Strip l → Strip k →
    ∀ e, terminal l e → terminal k e →
      ∃ t ∈ tris l ∪ tris k, t.b < W l + j T e + W k

def marked (T : Finset Tri) (L : Finset Block) :=
  (edges T).filter fun e => ∃ l ∈ L, ∃ t, Exposed (tris l) t e
def Z (S : Finset Plane) (E : Finset Edge) : Set Plane :=
  (S : Set Plane) ∪ {x | ∃ e ∈ E, x ∈ cut e}

def Travel (l : Block) := ∀ a ∈ l, ∀ b ∈ l,
  dist a.t.o b.t.o ≤ W l ∧
  ∀ e ∈ ({a.i,a.o} : Set Edge), ∀ f ∈ ({b.i,b.o} : Set Edge),
    dist e.1 f.1 + dist e.2 f.2 ≤ W l

def axis (l : Block) (z : Plane) :=
  dot ((entry l).2 - (entry l).1) (z - (entry l).1) - len (entry l) ^ 2 / 2
def BetweenEnds (l : Block) (z : Plane) :=
  0 < side (entry l) z ∧ side (exitSide l) z < 0
def Along (l : Block) (z : Plane) := ∀ a ∈ l, a.t.Inward a.short z

/-- Coordinates and inequalities in original units. -/
structure Geometry (l : Block) : Prop where
  support : ∀ z ∈ body l, 0 ≤ side (entry l) z ∧ side (exitSide l) z ≤ 0
  split : ∀ a ∈ l, ∀ z ∈ cut a.short,
    (a.left → axis l z < 0) ∧ (¬ a.left → 0 < axis l z)
  project : ∃ u v : Plane, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
    ∀ a ∈ l, dist a.i.1 a.o.1 ≤ 2 * dot u (a.o.1 - a.i.1) ∧
      dist a.i.2 a.o.2 ≤ 2 * dot v (a.o.2 - a.i.2)
  middle : ∀ z, axis l z = 0 → BetweenEnds l z → Along l z
  room : ∀ x r, 0 < r → Metric.ball x r ⊆ body l →
    ∃ q, ∀ z ∈ Metric.ball q (r / 20), BetweenEnds l z ∧ Along l z

def Kernel (P : Set Plane) := {z | ∀ p ∈ P, segment ℝ z p ⊆ P}

inductive Walk (P : Set Plane) : Plane → Plane → ℝ → Prop
  | line {x y} : segment ℝ x y ⊆ P → Walk P x y (dist x y)
  | join {x y z a b} : Walk P x y a → Walk P y z b → Walk P x z (a+b)
  | weaken {x y a b} : Walk P x y a → a ≤ b → Walk P x y b

structure Good (l : Block) : Prop where
  boundary : ∀ t ∈ tris l, t.verts ⊆ frontier (body l)
  short : ∀ x ∈ interior (body l), ∀ y ∈ interior (body l),
    Walk (body l) x y (2 * dist x y)
  room : ∀ x r, 0 < r → Metric.ball x r ⊆ body l →
    ∃ q, Metric.ball q (r/20) ⊆ Kernel (body l)

def LocalBounds (S : ℕ → Finset Plane) := ∀ M : ℝ,
  ∃ B : ℝ, ∀ᶠ n in atTop,
    Metric.closedBall (0 : Plane) M ⊆ interior (convexHull ℝ (S n : Set Plane)) ∧
    ∀ (o : Plane) (R : ℝ), (∀ s ∈ S n, R ≤ dist s o) →
      (Metric.closedBall o R ∩ Metric.closedBall 0 M).Nonempty → ‖o‖ ≤ B ∧ R ≤ B

def Hit (K : Set Plane) (e : Edge) := (cut e ∩ K).Nonempty
def NearEdges (E : Finset Edge) (K : Set Plane) := E.filter (Hit K)
def LocalCount (F : Set Plane) (E : ℕ → Finset Edge) :=
  ∀ K : Set Plane, IsCompact K → K ⊆ Fᶜ →
    ∃ N : ℕ, ∀ᶠ n in atTop, (NearEdges (E n) K).card ≤ N
def LocalBlocks (L : ℕ → Finset Block) :=
  ∀ K : Set Plane, IsCompact K → ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop,
    ∀ l ∈ L n, (body l ∩ K).Nonempty → ∀ t ∈ tris l, BoundedTri M t

structure LimitCuts (F : Set Plane) (S : ℕ → Finset Plane) (E : ℕ → Finset Edge)
    (φ : ℕ → ℕ) (A : Set Edge) : Prop where
  mono : StrictMono φ
  count : A.Countable
  valid : ∀ e ∈ A, e.1 ≠ e.2 ∧ e.1 ∈ F ∧ e.2 ∈ F ∧ slit e ⊆ Fᶜ
  disj : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint (slit e) (slit f)
  finite : ∀ K : Set Plane, IsCompact K → K ⊆ Fᶜ → {e ∈ A | Hit K e}.Finite
  opened : IsOpen (Fᶜ \ opens A)
  avoid : ∀ K : Set Plane, IsCompact K → K ⊆ Fᶜ \ opens A →
    ∀ᶠ n in atTop, Disjoint K (Z (S (φ n)) (E (φ n)))
  approx : ∀ K : Set Plane, IsCompact K → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
    ∀ x ∈ K, x ∉ Fᶜ \ opens A → ∃ y ∈ Z (S (φ n)) (E (φ n)), dist x y < η

end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.C

variable {S : Finset Plane} {p : Tri} {e : Edge}

private theorem side_combo (f : Edge) (a b : Plane) {s t : ℝ} (hst : s + t = 1) :
    side f (s • a + t • b) = s * side f a + t * side f b := by
  rw [show t = 1 - s by linarith only [hst]]
  simp only [side, det, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem side_zero (a b : Plane) :
    side (a,b) a = 0 ∧ side (a,b) b = 0 := by
  simp [side, det, mul_comm]

private theorem line_hull {A : Set Plane} {a b x : Plane} (ha : A ⊆ {a,b})
    (hx : x ∈ convexHull ℝ A) : side (a,b) x = 0 := by
  have h := convexHull_mono ha (𝕜 := ℝ) hx
  rw [convexHull_pair] at h
  obtain ⟨s,t,_,_,hst,rfl⟩ := h
  rw [side_combo _ _ _ hst, (side_zero a b).1, (side_zero a b).2, mul_zero, mul_zero, add_zero]

private theorem line_interior {A : Set Plane} {a b c : Plane} (ha : A ⊆ {a,b})
    (hc : side (a,b) c ≠ 0) : interior (convexHull ℝ A) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have h : Tendsto (fun t : ℝ => (1-t) • x + t • c) (𝓝 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => (1-t) • x + t • c) := by fun_prop
    simpa using hcont.tendsto 0
  have hv : ∀ᶠ t : ℝ in 𝓝 0, (1-t) • x + t • c ∈ convexHull ℝ A :=
    h.eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,hm⟩ := hv.exists_gt
  have hz := line_hull ha hm
  rw [side_combo _ _ _ (sub_add_cancel 1 t), line_hull ha (interior_subset hx),
    mul_zero, zero_add] at hz
  exact mul_ne_zero ht.ne' hc hz

private theorem rotate (a b c : Plane) : side (b,c) a = side (a,b) c := by
  simp only [side, det, PiLp.sub_apply]
  ring

theorem proper_face (hp : p.Sound S) {A : Set Plane} (ha : A ⊂ p.verts) :
    interior (convexHull ℝ A) = ∅ := by
  have h : side (p.p,p.q) p.r ≠ 0 := hp.nondeg
  have h' : side (p.q,p.r) p.p ≠ 0 := by rw [rotate]; exact h
  have h'' : side (p.r,p.p) p.q ≠ 0 := by rw [rotate]; exact h'
  have sub : A ⊆ {p.p,p.q,p.r} := ha.1
  obtain ⟨v,hv,hn⟩ := Set.exists_of_ssubset ha
  simp only [Tri.verts, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  <;> [refine line_interior ?_ h'; refine line_interior ?_ h''; refine line_interior ?_ h]
  all_goals
    intro y hy
    have hm := sub hy
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl <;> first | exact (hn hy).elim | simp

theorem separate (hp : p.Sound S) :
    p.p ≠ p.q ∧ p.p ≠ p.r ∧ p.q ≠ p.r := by
  have hd := hp.nondeg
  refine ⟨fun h => hd ?_, fun h => hd ?_, fun h => hd ?_⟩ <;> simp [h, det, mul_comm]

theorem sides_iff (hp : p.Sound S) (e : Edge) : e ∈ p.sides ↔ p.Has e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨hpq,hpr,hqr⟩ := separate hp
  simp only [Tri.sides, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Tri.Has, Tri.verts, mem_insert_iff, mem_singleton_iff]
  grind

theorem third_vertex (gp : GenPos S) (hp : p.Sound S) (he : p.Has e) :
    ∃ u, p.Third e u ∧ side e u ≠ 0 ∧ p.verts = {e.1,e.2,u} := by
  have aux : ∃ u, p.Third e u ∧ p.verts = {e.1,e.2,u} := by
    have hm := (sides_iff hp e).mpr he
    obtain ⟨hpq,hpr,hqr⟩ := separate hp
    simp only [Tri.sides, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    <;> [refine ⟨p.r, ?_⟩; refine ⟨p.r, ?_⟩; refine ⟨p.p, ?_⟩;
         refine ⟨p.p, ?_⟩; refine ⟨p.q, ?_⟩; refine ⟨p.q, ?_⟩]
    all_goals
      simp only [Tri.Third, Tri.verts, mem_insert_iff, mem_singleton_iff]
      constructor
      · grind
      · first | trivial | (ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
  obtain ⟨u,hu,hv⟩ := aux
  exact ⟨u,hu,gp.1 _ (hp.sites he.1) _ (hp.sites he.2.1) _ (hp.sites hu.1)
    he.2.2 hu.2.1.symm hu.2.2.symm,hv⟩

private theorem force_endpoint {a b c x : Plane} {A : Set Plane}
    (hd : side (b,c) a ≠ 0) (ha : A ⊆ {a,b,c}) (hx : x ∈ openSegment ℝ a b)
    (hi : x ∈ convexHull ℝ A) : a ∈ A := by
  by_contra h
  have hh : A ⊆ {b,c} := fun y hy =>
    (Set.mem_insert_iff.mp (ha hy)).resolve_left (fun hya => h (hya ▸ hy))
  obtain ⟨s,t,hs,_,hst,rfl⟩ := hx
  have hz := line_hull hh hi
  rw [side_combo _ _ _ hst, (side_zero b c).1, mul_zero, add_zero] at hz
  exact mul_ne_zero hs.ne' hd hz

theorem must_use (gp : GenPos S) (hp : p.Sound S) (he : p.Has e)
    {A : Set Plane} (ha : A ⊆ p.verts) {x : Plane} (hx : x ∈ slit e)
    (hi : x ∈ convexHull ℝ A) : e.1 ∈ A ∧ e.2 ∈ A := by
  obtain ⟨c,hc,hd,hv⟩ := third_vertex gp hp he
  rw [hv] at ha
  have hd' : side (e.2,c) e.1 ≠ 0 := by rw [rotate]; exact hd
  have hd'' : side (e.1,c) e.2 ≠ 0 :=
    gp.1 _ (hp.sites he.1) _ (hp.sites hc.1) _ (hp.sites he.2.1)
      hc.2.1.symm he.2.2 hc.2.2
  refine ⟨force_endpoint hd' ha hx hi, force_endpoint hd'' ?_ ?_ hi⟩
  · rw [Set.insert_comm]; exact ha
  · rw [openSegment_symm]; exact hx

end CC.C
end

end

section
open Set Filter Topology OMA.S_mo_510489
namespace CC
/-- The open disk about o through the three points contains no site, and all three points are sites. -/
def EmptyTri (S : Finset Plane) (a b c o : Plane) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  dist a o = dist b o ∧ dist a o = dist c o ∧ ∀ s ∈ S, dist a o ≤ dist s o
end CC

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.C
variable {S : Finset Plane} {T : Finset Tri} {p q : Tri} {e : Edge}

structure Full (S : Finset Plane) (T : Finset Tri) : Prop where
  gp : GenPos S
  sound : ∀ t ∈ T, t.Sound S
  unique : ∀ t ∈ T, ∀ u ∈ T, t.o = u.o → t = u
  repr : ∀ a b c o, EmptyTri S a b c o → ∃ t ∈ T, t.verts = {a,b,c} ∧ t.o = o

theorem sound_of_empty (gp : GenPos S) {a b c o : Plane} (h : EmptyTri S a b c o) :
    (Tri.mk a b c o (dist a o)).Sound S := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,hb',hc',he⟩ := h
  refine ⟨?_, gp.1 _ ha _ hb _ hc hab hac hbc, ?_, ?_, he, ?_⟩
  · intro x hx
    simp only [Tri.verts, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · change 0 < dist a o
    apply dist_pos.mpr
    intro hao
    have hbo := dist_eq_zero.mp (hb'.symm.trans (dist_eq_zero.mpr hao))
    exact hab (hao.trans hbo.symm)
  · intro x hx
    simp only [Tri.verts, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact hb'.symm
    · exact hc'.symm
  · intro x hx hd
    simp only [Tri.verts, mem_insert_iff, mem_singleton_iff]
    by_contra! hn
    exact gp.2 _ ha _ hb _ hc _ hx hab hac hn.1.symm hbc hn.2.1.symm hn.2.2.symm o
      ⟨hb',hc',hd.symm⟩

theorem centers_finite (gp : GenPos S) :
    {o : Plane | ∃ a b c, EmptyTri S a b c o}.Finite := by
  have hf : (⋃ a ∈ (S : Set Plane), ⋃ b ∈ (S : Set Plane), ⋃ c ∈ (S : Set Plane),
      {o | EmptyTri S a b c o}).Finite := by
    refine S.finite_toSet.biUnion fun a ha => S.finite_toSet.biUnion fun b hb =>
      S.finite_toSet.biUnion fun c hc => Set.Subsingleton.finite ?_
    rintro o ⟨_,_,_,hab,hac,hbc,hob,hoc,_⟩ u ⟨_,_,_,_,_,_,hub,huc,_⟩
    exact B.center_unique (gp.1 _ ha _ hb _ hc hab hac hbc) hob hoc hub huc
  refine hf.subset ?_
  rintro o ⟨a,b,c,h⟩
  exact mem_iUnion₂.mpr ⟨a,h.1,mem_iUnion₂.mpr ⟨b,h.2.1,mem_iUnion₂.mpr ⟨c,h.2.2.1,h⟩⟩⟩

private theorem radius_le (hp : p.Sound S) (hq : q.Sound S) (h : p.o = q.o) :
    p.R ≤ q.R := by
  have hv : q.p ∈ q.verts := by simp [Tri.verts]
  have hu := hp.empty _ (hq.sites hv)
  rwa [h,hq.circle _ hv] at hu

theorem same_vertices (hp : p.Sound S) (hq : q.Sound S) (h : p.o = q.o) :
    p.verts = q.verts := by
  have hr := le_antisymm (radius_le hp hq h) (radius_le hq hp h.symm)
  ext x
  constructor
  · intro hx
    exact hq.tight _ (hp.sites hx) (by rw [← h,hp.circle _ hx,hr])
  · intro hx
    exact hp.tight _ (hq.sites hx) (by rw [h,hq.circle _ hx,hr])

theorem representatives (gp : GenPos S) : ∃ T, Full S T := by
  let K := {o : Plane | ∃ a b c, EmptyTri S a b c o}
  let : Fintype K := (centers_finite gp).fintype
  have pick (z : K) : ∃ p : Tri, p.Sound S ∧ p.o = z.val := by
    obtain ⟨a,b,c,h⟩ := z.property
    exact ⟨_,sound_of_empty gp h,rfl⟩
  choose f hs ho using pick
  refine ⟨Finset.univ.image f, gp, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    exact hs z
  · intro p hp q hq h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hq
    rw [ho,ho] at h
    exact congrArg f (Subtype.ext h)
  · intro a b c o h
    let z : K := ⟨o,a,b,c,h⟩
    exact ⟨f z, Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩,
      same_vertices (hs z) (sound_of_empty gp h) (ho z), ho z⟩

theorem reorder (hp : p.Sound S) (he : p.Has e) {u : Plane} (hu : p.Third e u) :
    EmptyTri S e.1 e.2 u p.o := by
  have h := hp.circle _ he.1
  exact ⟨hp.sites he.1, hp.sites he.2.1, hp.sites hu.1, he.2.2, hu.2.1.symm, hu.2.2.symm,
    h.trans (hp.circle _ he.2.1).symm, h.trans (hp.circle _ hu.1).symm,
    fun s hs => h.trans_le (hp.empty s hs)⟩

theorem as_empty (hp : p.Sound S) : EmptyTri S p.p p.q p.r p.o := by
  obtain ⟨hpq,hpr,hqr⟩ := separate hp
  exact reorder (e := (p.p,p.q)) hp
    ⟨by simp [Tri.verts], by simp [Tri.verts], hpq⟩
    ⟨by simp [Tri.verts], hpr.symm, hqr.symm⟩

theorem site (hp : p.Sound S) {a : Plane} (ha : a ∈ S) (hx : a ∈ p.face) :
    a ∈ p.verts := by
  have hs : p.verts ⊆ Metric.closedBall p.o p.R :=
    fun x h => Metric.mem_closedBall.mpr (hp.circle x h).le
  exact hp.tight a ha (le_antisymm
    (Metric.mem_closedBall.mp (convexHull_min hs (convex_closedBall _ _) hx)) (hp.empty a ha))

theorem distinct (h : Full S T) (hp : p ∈ T) (hq : q ∈ T) (hn : p ≠ q) :
    p.verts ∩ q.verts ⊂ p.verts := by
  refine ⟨inter_subset_left, fun hs => hn (h.unique p hp q hq ?_)⟩
  have hd (x : Plane) (hx : x ∈ p.verts) :
      dist x p.o = p.R ∧ dist x q.o = q.R :=
    ⟨(h.sound p hp).circle x hx, (h.sound q hq).circle x (hs hx).2⟩
  have ha := hd p.p (by simp [Tri.verts])
  have hb := hd p.q (by simp [Tri.verts])
  have hc := hd p.r (by simp [Tri.verts])
  exact B.center_unique (h.sound p hp).nondeg (ha.1.trans hb.1.symm) (ha.1.trans hc.1.symm)
    (ha.2.trans hb.2.symm) (ha.2.trans hc.2.symm)

end CC.C
end

end

section
open Set OMA.S_mo_510489

namespace CC.Q

noncomputable def turn (a b z : Plane) : ℝ := det (b - a) (z - a)

noncomputable def gap (a o z : Plane) : ℝ := dist z o ^ 2 - dist a o ^ 2

variable {S : Finset Plane} {a b c d o p x : Plane}

theorem turn_left (a b : Plane) : turn a b a = 0 := by
  simp [turn, det]

theorem turn_right (a b : Plane) : turn a b b = 0 := by
  simp [turn, det, mul_comm]

theorem turn_cycle (a b c : Plane) : turn b c a = turn a b c := by
  simp only [turn, det, PiLp.sub_apply]
  ring

theorem gap_nonneg : 0 ≤ gap a o x ↔ dist a o ≤ dist x o :=
  sub_nonneg.trans (sq_le_sq₀ dist_nonneg dist_nonneg)

theorem gap_zero : gap a o x = 0 ↔ dist a o = dist x o := by
  rw [gap, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg, eq_comm]

theorem dist2 (a o : Plane) :
    dist a o ^ 2 = (a 0 - o 0) ^ 2 + (a 1 - o 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Moving perpendicular to ab preserves the contact at b, if present.
The change in squared-distance gap is linear in the signed area. -/
theorem move_gap (a b o : Plane) (u : ℝ) :
    ∃ p : Plane, ∀ z, gap a p z = gap a o z - u * turn a b z := by
  refine ⟨!₂[o 0 - u * (b 1 - a 1) / 2, o 1 + u * (b 0 - a 0) / 2], ?_⟩
  intro z
  simp only [gap, dist2, turn, det, PiLp.sub_apply]
  dsimp
  ring

/-- Slide an empty disk anchored at a up to the first contact in direction k. -/
theorem pivot (a b o : Plane) (k : ℝ)
    (he : ∀ z ∈ S, 0 ≤ gap a o z)
    (hex : ∃ z ∈ S, 0 < k * turn a b z) :
    ∃ d ∈ S, ∃ p : Plane, ∃ t : ℝ,
      0 < k * turn a b d ∧ gap a p d = 0 ∧
      (∀ z ∈ S, 0 ≤ gap a p z) ∧
      (∀ z, gap a p z = gap a o z - t * (k * turn a b z)) ∧
      (0 < gap a o d → 0 < t) := by
  classical
  let T := S.filter fun z => 0 < k * turn a b z
  obtain ⟨y, hy, hky⟩ := hex
  obtain ⟨d, hd, hmin⟩ := T.exists_min_image (fun z => gap a o z / (k * turn a b z))
    ⟨y, Finset.mem_filter.mpr ⟨hy, hky⟩⟩
  obtain ⟨hdS, hkd⟩ := Finset.mem_filter.mp hd
  let t := gap a o d / (k * turn a b d)
  obtain ⟨p, hp⟩ := move_gap a b o (t * k)
  simp only [mul_assoc t] at hp
  refine ⟨d, hdS, p, t, hkd, ?_, ?_, hp, fun h => div_pos h hkd⟩
  · rw [hp, show t * (k * turn a b d) = gap a o d from div_mul_cancel₀ _ hkd.ne', sub_self]
  intro z hz
  rw [hp, sub_nonneg]
  by_cases hk : 0 < k * turn a b z
  · exact (le_div_iff₀ hk).mp (hmin z (Finset.mem_filter.mpr ⟨hz, hk⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (he d hdS) hkd.le)
      (le_of_not_gt hk)).trans (he z hz)

theorem pivot_ne {k : ℝ} (hk : 0 < k * turn a b d) : a ≠ d ∧ b ≠ d := by
  constructor
  · rintro rfl
    simp [turn_left] at hk
  · rintro rfl
    simp [turn_right] at hk

/-- Start at a site, acquire a second contact, then keep both while acquiring a third. -/
theorem first_triangle (h3 : 3 ≤ S.card) (hS : GenPos S) :
    ∃ a b c o, EmptyTri S a b c o := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h3
  have h : turn a b c ≠ 0 := hS.1 a ha b hb c hc hab hac hbc
  obtain ⟨d, hd, o, t, hkd, hdo, he, _⟩ :=
    pivot (S := S) a b a (turn a b c)
      (fun z _ => gap_nonneg.mpr (by rw [dist_self]; exact dist_nonneg))
      ⟨c, hc, mul_self_pos.mpr h⟩
  obtain ⟨had,hbd⟩ := pivot_ne hkd
  have h' : turn a d b ≠ 0 := hS.1 a ha d hd b hb had hab hbd.symm
  obtain ⟨e, heS, p, u, hke, hep, hp, hmove, _⟩ :=
    pivot a d o (turn a d b) he ⟨b, hb, mul_self_pos.mpr h'⟩
  obtain ⟨hae, hde⟩ := pivot_ne hke
  refine ⟨a, d, e, p, ha, hd, heS, had, hae, hde, gap_zero.mp ?_,
    gap_zero.mp hep, fun z hz => gap_nonneg.mp (hp z hz)⟩
  rw [hmove, hdo, turn_right, mul_zero, mul_zero, sub_zero]

end CC.Q

end

section
open Set OMA.S_mo_510489

namespace CC.Q

variable {S : Finset Plane} {a b c d o p x : Plane}

theorem turn_mix (a b y z : Plane) (u v : ℝ) (huv : u + v = 1) :
    turn a b (u • y + v • z) = u * turn a b y + v * turn a b z := by
  simp only [turn, det, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (b 0 * a 1 - b 1 * a 0) * huv

theorem site_across (a b : Plane) (k : ℝ) (hx : x ∈ convexHull ℝ (S : Set Plane))
    (hk : 0 < k * turn a b x) : ∃ z ∈ S, 0 < k * turn a b z := by
  by_contra! hn
  have hsub : (S : Set Plane) ⊆ {z | k * turn a b z ≤ 0} := fun z hz => hn z hz
  have hcv : Convex ℝ {z | k * turn a b z ≤ 0} := by
    intro y hy z hz u v hu hv huv
    change k * turn a b (u • y + v • z) ≤ 0
    rw [turn_mix _ _ _ _ _ _ huv, mul_add, mul_left_comm k u, mul_left_comm k v]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hy)
      (mul_nonpos_of_nonneg_of_nonpos hv hz)
  exact hk.not_ge (convexHull_min hsub hcv hx)

/-- The difference of the two gaps sharing a reference site. -/
theorem gap_sub (a o p z : Plane) :
    gap a o z - gap a p z =
      2 * ((z 0 - a 0) * (p 0 - o 0) + (z 1 - a 1) * (p 1 - o 1)) := by
  simp only [gap, dist2]
  ring

theorem bisector (ho : dist a o = dist b o) (hp : dist a p = dist b p) :
    (b 0 - a 0) * (p 0 - o 0) + (b 1 - a 1) * (p 1 - o 1) = 0 := by
  have h := gap_sub a o p b
  rw [gap_zero.mpr ho, gap_zero.mpr hp] at h
  linarith only [h]

theorem center_eq (hS : GenPos S) (h : EmptyTri S a b c o) (h' : EmptyTri S a b c p) :
    o = p := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,hbo,hco,_⟩ := h
  obtain ⟨_,_,_,_,_,_,hbp,hcp,_⟩ := h'
  have hd := hS.1 a ha b hb c hc hab hac hbc
  have hb' := bisector hbo hbp
  have hc' := bisector hco hcp
  ext i
  apply mul_left_cancel₀ hd
  simp only [det, PiLp.sub_apply]
  fin_cases i
  · change _ * o 0 = _ * p 0
    linear_combination (b 1 - a 1) * hc' - (c 1 - a 1) * hb'
  · change _ * o 1 = _ * p 1
    linear_combination (c 0 - a 0) * hb' - (b 0 - a 0) * hc'

theorem tri_mem_of_weights {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsum : r + s + t = 1) (a b c : Plane) :
    r • a + s • b + t • c ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  let w : Fin 3 → ℝ := ![r,s,t]
  let z : Fin 3 → Plane := ![a,b,c]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w, hr, hs, ht]
  have hw1 : ∑ i, w i = 1 := by
    simpa [w, Fin.sum_univ_three] using hsum
  have hz : ∀ i ∈ Finset.univ, z i ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
    intro i _
    apply subset_convexHull
    fin_cases i <;> simp [z]
  simpa [w,z,Fin.sum_univ_three] using (convex_convexHull ℝ _).sum_mem hw hw1 hz

/-- The signed areas divided by the total signed area are the barycentric coordinates. -/
theorem tri_mem_of_sign (hne : turn a b c ≠ 0)
    (ha : 0 ≤ turn a b c * turn b c x) (hb : 0 ≤ turn a b c * turn c a x)
    (hc : 0 ≤ turn a b c * turn a b x) :
    x ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  have hn : ∀ u : ℝ, 0 ≤ turn a b c * u → 0 ≤ u / turn a b c := by
    intro u hu
    rwa [div_nonneg_iff, ← mul_nonneg_iff, mul_comm]
  have hsum : turn b c x / turn a b c + turn c a x / turn a b c +
      turn a b x / turn a b c = 1 := by
    rw [← add_div, ← add_div, div_eq_iff hne]
    simp only [turn, det, PiLp.sub_apply]
    ring
  have heq : (turn b c x / turn a b c) • a + (turn c a x / turn a b c) • b +
      (turn a b x / turn a b c) • c = x := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    simp only [turn, det, PiLp.sub_apply]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> ring
  exact heq ▸ tri_mem_of_weights (hn _ ha) (hn _ hb) (hn _ hc) hsum a b c

end CC.Q

end

section
open Set OMA.S_mo_510489

namespace CC.Q

variable {S : Finset Plane} {a b c d o x : Plane}

theorem rotate_tri (h : EmptyTri S a b c o) : EmptyTri S b c a o := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,hbo,hco,he⟩ := h
  exact ⟨hb,hc,ha,hbc,hab.symm,hac.symm,hbo.symm.trans hco,hbo.symm,
    fun z hz => hbo.symm.le.trans (he z hz)⟩

theorem contact_mem (hS : GenPos S) (h : EmptyTri S a b c o)
    (hd : d ∈ S) (heq : gap a o d = 0) : d ∈ ({a,b,c} : Set Plane) := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,hbo,hco,_⟩ := h
  by_contra hn
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
  exact hS.2 a ha b hb c hc d hd hab hac (Ne.symm hn.1) hbc
    (Ne.symm hn.2.1) (Ne.symm hn.2.2) o ⟨hbo,hco,gap_zero.mp heq⟩

/-- Moving away from the third vertex gains a different triangle on the same edge. -/
theorem flip_tri (hS : GenPos S) (h : EmptyTri S a b c o)
    (hex : ∃ z ∈ S, 0 < -turn a b c * turn a b z) :
    ∃ d p, EmptyTri S a b d p ∧ d ≠ c ∧ turn a b c * turn a b d < 0 ∧
      ∀ y, 0 < -turn a b c * turn a b y → gap a p y < gap a o y := by
  have he : ∀ z ∈ S, 0 ≤ gap a o z := fun z hz => gap_nonneg.mpr (h.2.2.2.2.2.2.2.2 z hz)
  obtain ⟨d,hd,p,t,hkd,hdp,hp,hmove,ht⟩ := pivot a b o (-turn a b c) he hex
  obtain ⟨had,hbd⟩ := pivot_ne hkd
  have hneg : turn a b c * turn a b d < 0 := by rwa [neg_mul, neg_pos] at hkd
  have hdc : d ≠ c := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt hneg
  have ht' : 0 < t := by
    apply ht
    refine (he d hd).lt_of_ne fun hzero => ?_
    have hm := contact_mem hS h hd hzero.symm
    simp [had.symm,hbd.symm,hdc] at hm
  obtain ⟨ha,hb,_,hab,_,_,hbo,_,_⟩ := h
  refine ⟨d,p,⟨ha,hb,hd,hab,had,hbd,gap_zero.mp ?_,gap_zero.mp hdp,
    fun z hz => gap_nonneg.mp (hp z hz)⟩,hdc,hneg,?_⟩
  · rw [hmove, gap_zero.mpr hbo, turn_right, mul_zero, mul_zero, sub_zero]
  · intro y hy
    rw [hmove]
    exact sub_lt_self _ (mul_pos ht' hy)

theorem best_triangle (h3 : 3 ≤ S.card) (hS : GenPos S) (x : Plane) :
    ∃ a b c o, EmptyTri S a b c o ∧
      ∀ i j k p, EmptyTri S i j k p → gap a o x ≤ gap i p x := by
  let V (a b c : Plane) := {r : ℝ | ∃ o, EmptyTri S a b c o ∧ r = gap a o x}
  let L := ⋃ a ∈ (S : Set Plane), ⋃ b ∈ (S : Set Plane), ⋃ c ∈ (S : Set Plane), V a b c
  have hmem : ∀ i j k p, EmptyTri S i j k p → gap i p x ∈ L := by
    intro i j k p h
    exact mem_iUnion₂.mpr ⟨i,h.1,mem_iUnion₂.mpr ⟨j,h.2.1,mem_iUnion₂.mpr
      ⟨k,h.2.2.1,p,h,rfl⟩⟩⟩
  have hfin : L.Finite := by
    apply S.finite_toSet.biUnion
    intro i _
    apply S.finite_toSet.biUnion
    intro j _
    apply S.finite_toSet.biUnion
    intro k _
    apply Set.Subsingleton.finite
    rintro _ ⟨o,h,rfl⟩ _ ⟨p,h',rfl⟩
    rw [center_eq hS h h']
  obtain ⟨i,j,k,p,h⟩ := first_triangle h3 hS
  obtain ⟨r,hr,hmin⟩ := Set.exists_min_image L id hfin ⟨_,hmem i j k p h⟩
  obtain ⟨a,_,hr⟩ := mem_iUnion₂.mp hr
  obtain ⟨b,_,hr⟩ := mem_iUnion₂.mp hr
  obtain ⟨c,_,o,ho,rfl⟩ := mem_iUnion₂.mp hr
  exact ⟨a,b,c,o,ho,fun i j k p h => hmin _ (hmem i j k p h)⟩

theorem best_sign (hS : GenPos S) (hx : x ∈ convexHull ℝ (S : Set Plane))
    (h : EmptyTri S a b c o)
    (hmin : ∀ i j k p, EmptyTri S i j k p → gap a o x ≤ gap i p x) :
    0 ≤ turn a b c * turn a b x := by
  by_contra! hn
  have hk : 0 < -turn a b c * turn a b x := by rwa [neg_mul, neg_pos]
  obtain ⟨d,p,hp,_,_,hlt⟩ := flip_tri hS h (site_across a b _ hx hk)
  exact (hmin a b d p hp).not_gt (hlt x hk)

theorem covering {S : Finset Plane} (h3 : 3 ≤ S.card) (hS : GenPos S) {x : Plane}
    (hx : x ∈ convexHull ℝ (S : Set Plane)) :
    ∃ a b c o, EmptyTri S a b c o ∧ x ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  obtain ⟨a,b,c,o,h,hmin⟩ := best_triangle h3 hS x
  have hc := best_sign hS hx h hmin
  have hbo : gap b o x = gap a o x := by rw [gap, gap, h.2.2.2.2.2.2.1]
  have hco : gap c o x = gap a o x := by rw [gap, gap, h.2.2.2.2.2.2.2.1]
  have ha := best_sign hS hx (rotate_tri h) (by rw [hbo]; exact hmin)
  have hb := best_sign hS hx (rotate_tri (rotate_tri h)) (by rw [hco]; exact hmin)
  rw [turn_cycle a b c] at ha
  rw [turn_cycle b c a, turn_cycle a b c] at hb
  refine ⟨a,b,c,o,h,tri_mem_of_sign ?_ ha hb hc⟩
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := h
  exact hS.1 a ha b hb c hc hab hac hbc

end CC.Q

end

section
open Set Filter Topology OMA.S_mo_510489

namespace CC.Q

/-- The zero face of a nonnegative affine function on a hull is generated
by those original points where the function vanishes. -/
theorem face_bound {A B : Set Plane} {f : Plane → ℝ}
    (hf : ∀ y z : Plane, ∀ u v : ℝ, u + v = 1 →
      f (u • y + v • z) = u * f y + v * f z)
    (hv : ∀ y ∈ A, 0 ≤ f y ∧ (f y = 0 → y ∈ B))
    {x : Plane} (hx : x ∈ convexHull ℝ A) :
    0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ B) := by
  let C := {y | 0 ≤ f y ∧ (f y = 0 → y ∈ convexHull ℝ B)}
  have hsub : A ⊆ C := fun y hy =>
    ⟨(hv y hy).1, fun h => subset_convexHull ℝ B ((hv y hy).2 h)⟩
  refine convexHull_min hsub ?_ hx
  intro y hy z hz u v hu hv huv
  rcases hu.eq_or_lt with rfl | hu
  · simp only [zero_add] at huv
    simpa only [huv, zero_smul, one_smul, zero_add] using hz
  rcases hv.eq_or_lt with rfl | hv
  · simp only [add_zero] at huv
    simpa only [huv, zero_smul, one_smul, add_zero] using hy
  have hy' := mul_nonneg hu.le hy.1
  have hz' := mul_nonneg hv.le hz.1
  change 0 ≤ f _ ∧ (f _ = 0 → _)
  rw [hf y z u v huv]
  refine ⟨add_nonneg hy' hz', fun he => ?_⟩
  have he₁ : u * f y = 0 := by linarith only [he, hy', hz']
  have he₂ : v * f z = 0 := by linarith only [he, hy', hz']
  exact convex_convexHull ℝ B (hy.2 ((mul_eq_zero.mp he₁).resolve_left hu.ne'))
    (hz.2 ((mul_eq_zero.mp he₂).resolve_left hv.ne')) hu.le hv.le huv

theorem gap_affine (a o b p y z : Plane) (u v : ℝ) (huv : u + v = 1) :
    gap a o (u • y + v • z) - gap b p (u • y + v • z) =
      u * (gap a o y - gap b p y) + v * (gap a o z - gap b p z) := by
  simp only [gap, dist2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (p 0 ^ 2 + p 1 ^ 2 - (b 0 - p 0) ^ 2 - (b 1 - p 1) ^ 2 -
    o 0 ^ 2 - o 1 ^ 2 + (a 0 - o 0) ^ 2 + (a 1 - o 1) ^ 2) * huv

theorem gap_compare {S : Finset Plane} (hS : GenPos S) {a b c o a' b' c' o' x : Plane}
    (h : EmptyTri S a b c o) (h' : EmptyTri S a' b' c' o')
    (hx : x ∈ convexHull ℝ ({a,b,c} : Set Plane)) :
    0 ≤ gap a' o' x - gap a o x ∧ (gap a' o' x - gap a o x = 0 →
      x ∈ convexHull ℝ (({a,b,c} : Set Plane) ∩ {a',b',c'})) := by
  refine face_bound (f := fun z => gap a' o' z - gap a o z)
    (gap_affine a' o' a o) ?_ hx
  intro y hy
  obtain ⟨ha,hb,hc,_,_,_,hbo,hco,_⟩ := h
  have hs : y ∈ S ∧ gap a o y = 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨ha,gap_zero.mpr rfl⟩
    · exact ⟨hb,gap_zero.mpr hbo⟩
    · exact ⟨hc,gap_zero.mpr hco⟩
  simp only [hs.2, sub_zero]
  exact ⟨gap_nonneg.mpr (h'.2.2.2.2.2.2.2.2 y hs.1),
    fun he => ⟨hy,contact_mem hS h' hs.1 he⟩⟩

theorem meet {S : Finset Plane} (hS : GenPos S) {a b c o a' b' c' o' : Plane}
    (h : EmptyTri S a b c o) (h' : EmptyTri S a' b' c' o') :
    convexHull ℝ ({a, b, c} : Set Plane) ∩ convexHull ℝ ({a', b', c'} : Set Plane) ⊆
      convexHull ℝ (({a, b, c} : Set Plane) ∩ {a', b', c'}) := by
  rintro x ⟨hx,hx'⟩
  obtain ⟨h₁, h₂⟩ := gap_compare hS h h' hx
  exact h₂ (sub_eq_zero.mpr (le_antisymm (sub_nonneg.mp (gap_compare hS h' h hx').1)
    (sub_nonneg.mp h₁)))

theorem other_side {S : Finset Plane} (hS : GenPos S) {a b c o x : Plane} (h : EmptyTri S a b c o)
    (hx : x ∈ openSegment ℝ a b) (hi : x ∈ interior (convexHull ℝ (S : Set Plane))) :
    ∃ d p, EmptyTri S a b d p ∧ d ≠ c ∧ det (b - a) (c - a) * det (b - a) (d - a) < 0 := by
  have hx0 : turn a b x = 0 := by
    obtain ⟨u,v,_,_,huv,rfl⟩ := hx
    rw [turn_mix _ _ _ _ _ _ huv, turn_left, turn_right, mul_zero, mul_zero, add_zero]
  have hne : turn a b c ≠ 0 := by
    obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := h
    exact hS.1 a ha b hb c hc hab hac hbc
  let f (t : ℝ) := (1+t) • x + (-t) • c
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = x := by simp [f]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ convexHull ℝ (S : Set Plane) := by
    apply (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    rw [hf0]
    exact mem_interior_iff_mem_nhds.mp hi
  obtain ⟨t,ht,ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hk : 0 < -turn a b c * turn a b (f t) := by
    unfold f
    rw [turn_mix a b x c (1+t) (-t) (by ring), hx0, mul_zero, zero_add,
      show -turn a b c * (-t * turn a b c) = t * (turn a b c * turn a b c) by ring]
    exact mul_pos (show 0 < t from ht0) (mul_self_pos.mpr hne)
  obtain ⟨d,p,hp,hdc,hs,_⟩ := flip_tri hS h (site_across a b _ ht hk)
  exact ⟨d,p,hp,hdc,hs⟩

theorem bisector_ratio {a b o p : Plane} (ho : dist a o = dist b o)
    (hp : dist a p = dist b p) (c d : Plane) :
    turn a b c * (gap a o d - gap a p d) = turn a b d * (gap a o c - gap a p c) := by
  rw [gap_sub, gap_sub]
  simp only [turn, det, PiLp.sub_apply]
  linear_combination -2 * ((c 0 - a 0) * (d 1 - a 1) - (c 1 - a 1) * (d 0 - a 0)) *
    bisector ho hp

theorem same_side {S : Finset Plane} (hS : GenPos S) {a b c d o p : Plane} (h : EmptyTri S a b c o)
    (h' : EmptyTri S a b d p) (hs : 0 < det (b - a) (c - a) * det (b - a) (d - a)) :
    c = d ∧ o = p := by
  change 0 < turn a b c * turn a b d at hs
  have hcd : c = d := by
    by_contra hn
    have hpos : 0 < gap a o d := by
      refine (gap_nonneg.mpr (h.2.2.2.2.2.2.2.2 d h'.2.2.1)).lt_of_ne fun he => ?_
      have hm := contact_mem hS h h'.2.2.1 he.symm
      obtain ⟨_,_,_,_,had,hbd,_⟩ := h'
      simp [had.symm,hbd.symm] at hm
      exact hn hm.symm
    have hnon : 0 ≤ gap a p c := gap_nonneg.mpr (h'.2.2.2.2.2.2.2.2 c h.2.2.1)
    have he := bisector_ratio h.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.1 c d
    rw [gap_zero.mpr h'.2.2.2.2.2.2.2.1, gap_zero.mpr h.2.2.2.2.2.2.2.1,
      sub_zero, zero_sub] at he
    have hlt := mul_pos hs hpos
    rw [mul_right_comm, he, mul_right_comm] at hlt
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (neg_nonpos.mpr hnon)).not_gt hlt
  subst d
  exact ⟨rfl,center_eq hS h h'⟩

end CC.Q

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.C
variable {S : Finset Plane} {T : Finset Tri} {p q : Tri} {e : Edge}

theorem cover (h : Full S T) (hc : 3 ≤ S.card) :
    region T = convexHull ℝ (S : Set Plane) := by
  apply Set.Subset.antisymm
  · rintro x ⟨p,hp,hx⟩
    exact convexHull_mono (h.sound p hp).sites hx
  · intro x hx
    obtain ⟨a,b,c,o,he,hi⟩ := Q.covering hc h.gp hx
    obtain ⟨p,hp,hv,_⟩ := h.repr a b c o he
    exact ⟨p,hp,by rwa [Tri.face,hv]⟩

theorem intersection (gp : GenPos S) (hp : p.Sound S) (hq : q.Sound S) :
    p.face ∩ q.face = convexHull ℝ (p.verts ∩ q.verts) := by
  exact Set.Subset.antisymm (Q.meet gp (as_empty hp) (as_empty hq))
    (Set.subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))

private theorem incident (h : Full S T) (he : e ∈ edges T) : ∃ p ∈ T, p.Has e := by
  obtain ⟨p,hp,hm⟩ := Finset.mem_biUnion.mp he
  exact ⟨p,hp,(sides_iff (h.sound p hp) e).mp hm⟩

private theorem in_face (he : p.Has e) {x : Plane} (hx : x ∈ slit e) : x ∈ p.face :=
  (convex_convexHull ℝ p.verts).segment_subset (subset_convexHull ℝ _ he.1)
    (subset_convexHull ℝ _ he.2.1) (openSegment_subset_segment ℝ _ _ hx)

theorem on_edge (h : Full S T) (he : e ∈ edges T) {x : Plane} (hx : x ∈ slit e)
    (hp : p ∈ T) (hi : x ∈ p.face) : p.Has e := by
  obtain ⟨q,hq,hm⟩ := incident h he
  have hboth : x ∈ q.face ∩ p.face := ⟨in_face hm hx,hi⟩
  rw [intersection h.gp (h.sound q hq) (h.sound p hp)] at hboth
  obtain ⟨ha,hb⟩ := must_use h.gp (h.sound q hq) hm inter_subset_left hx hboth
  exact ⟨ha.2,hb.2,hm.2.2⟩

theorem apart (h : Full S T) (hp : p ∈ T) (hq : q ∈ T) (hn : p ≠ q) :
    Disjoint (interior p.face) (interior q.face) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter,
    intersection h.gp (h.sound p hp) (h.sound q hq)]
  exact proper_face (h.sound p hp) (distinct h hp hq hn)

private theorem nonzero (gp : GenPos S) (hp : p.Sound S) (he : p.Has e)
    {a : Plane} (ha : p.Third e a) : side e a ≠ 0 :=
  gp.1 _ (hp.sites he.1) _ (hp.sites he.2.1) _ (hp.sites ha.1)
    he.2.2 ha.2.1.symm ha.2.2.symm

theorem opposite (h : Full S T) (hi : Two T e p q) {a b : Plane}
    (ha : p.Third e a) (hb : q.Third e b) : side e a * side e b < 0 := by
  obtain ⟨hp,hq,hn,hep,heq⟩ := hi
  have sp := h.sound p hp
  have sq := h.sound q hq
  have hnz := mul_ne_zero (nonzero h.gp sp hep ha) (nonzero h.gp sq heq hb)
  refine lt_of_le_of_ne (le_of_not_gt fun hs => hn (h.unique _ hp _ hq ?_)) hnz
  exact (Q.same_side h.gp (reorder sp hep ha) (reorder sq heq hb) hs).2

theorem pair (h : Full S T) (hi : Two T e p q) {r : Tri} (hr : r ∈ T) (he : r.Has e) :
    r = p ∨ r = q := by
  by_contra! hn
  obtain ⟨hp,hq,hne,hep,heq⟩ := hi
  obtain ⟨a,ha,_⟩ := third_vertex h.gp (h.sound p hp) hep
  obtain ⟨b,hb,_⟩ := third_vertex h.gp (h.sound q hq) heq
  obtain ⟨c,hc,_⟩ := third_vertex h.gp (h.sound r hr) he
  have hpq := opposite h ⟨hp,hq,hne,hep,heq⟩ ha hb
  have hpr := opposite h ⟨hp,hr,hn.1.symm,hep,he⟩ ha hc
  have hqr := opposite h ⟨hq,hr,hn.2.symm,heq,he⟩ hb hc
  have hh := mul_pos_of_neg_of_neg hpr hqr
  rw [mul_mul_mul_comm] at hh
  exact (mul_nonpos_of_nonpos_of_nonneg hpq.le (mul_self_nonneg _)).not_gt hh

theorem two (h : Full S T) (hc : 3 ≤ S.card) (he : e ∈ edges T) {x : Plane}
    (hx : x ∈ slit e) (hi : x ∈ interior (region T)) : ∃ p q, Two T e p q := by
  obtain ⟨p,hp,hep⟩ := incident h he
  obtain ⟨c,hc',_,_⟩ := third_vertex h.gp (h.sound p hp) hep
  rw [cover h hc] at hi
  obtain ⟨d,o,hd,hne,_⟩ := Q.other_side h.gp (reorder (h.sound p hp) hep hc') hx hi
  obtain ⟨q,hq,hv,_⟩ := h.repr _ _ _ _ hd
  refine ⟨p,q,hp,hq,?_,hep,?_⟩
  · intro hpq
    have hm := hc'.1
    rw [hpq,hv] at hm
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    exact hne (((hm.resolve_left hc'.2.1).resolve_left hc'.2.2).symm)
  · exact ⟨by simp [hv],by simp [hv],hep.2.2⟩

theorem simple (h : Full S T) (he : e ∈ edges T) {f : Edge} (hf : f ∈ edges T)
    (hn : ¬ sameEdge e f) : Disjoint (slit e) (slit f) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨p,hp,hpf⟩ := incident h hf
  have hpe := on_edge h he hx hp (in_face hpf hy)
  have hh : x ∈ convexHull ℝ ({f.1,f.2} : Set Plane) := by
    rw [convexHull_pair]
    exact openSegment_subset_segment ℝ _ _ hy
  obtain ⟨ha,hb⟩ := must_use h.gp (h.sound p hp) hpe (pair_subset hpf.1 hpf.2.1) hx hh
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hpe.2.2 (ha.trans hb.symm)
  · exact hn (Or.inl (Prod.ext ha hb))
  · exact hn (Or.inr (Prod.ext ha hb))
  · exact hpe.2.2 (ha.trans hb.symm)

theorem mesh (hc : 3 ≤ S.card) (gp : GenPos S) : ∃ T, Mesh S T := by
  obtain ⟨T,h⟩ := representatives gp
  exact ⟨T, gp, h.sound, h.unique, fun p hp => sides_iff (h.sound p hp),
    fun p hp _ he => third_vertex gp (h.sound p hp) he, cover h hc,
    fun p hp q hq => intersection gp (h.sound p hp) (h.sound q hq),
    fun p hp _ ha hx => site (h.sound p hp) ha hx,
    fun _ he _ hx _ hp hi => on_edge h he hx hp hi,
    fun _ hp _ hq hn => apart h hp hq hn,
    fun _ _ _ hi _ _ ha hb => opposite h hi ha hb,
    fun _ _ _ hi _ hr he => pair h hi hr he,
    fun _ he _ hx hi => two h hc he hx hi,
    fun _ he _ hf hn => simple h he hf hn⟩
end CC.C
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace D
variable {S : Finset Plane} {T : Finset Tri} {t p q : Tri} {δ M : ℝ} {e : Edge}

private theorem side_length (he : p.Has e) :
    len e = dist p.p p.q ∨ len e = dist p.q p.r ∨ len e = dist p.r p.p := by
  rcases e with ⟨x,y⟩
  simp only [Tri.Has, Tri.verts, mem_insert_iff, mem_singleton_iff] at he
  rcases he with ⟨(rfl | rfl | rfl), (rfl | rfl | rfl), hne⟩ <;>
    simp [len, dist_comm] at *

private theorem distinct (hp : p.Sound S) : p.p ≠ p.q ∧ p.q ≠ p.r ∧ p.r ≠ p.p := by
  have h := hp.nondeg
  refine ⟨?_,?_,?_⟩ <;> intro he <;> simp [he, det, mul_comm] at h

private theorem min_side (p : Tri) :
    p.s = dist p.p p.q ∨ p.s = dist p.q p.r ∨ p.s = dist p.r p.p := by
  rcases min_choice (dist p.p p.q) (min (dist p.q p.r) (dist p.r p.p)) with h | h
  · exact .inl h
  · right
    unfold Tri.s
    rw [h]
    exact min_choice _ _

theorem lengths (hp : p.Sound S) (he : p.Has e) :
    p.s ≤ len e ∧ len e ≤ p.d := by
  rcases side_length he with h | h | h <;> rw [h, Tri.s, Tri.d]
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
  · exact ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem other_lengths (hp : p.Sound S) (he : p.Long e) : p.d ≤ len e + p.s := by
  have xy : p.d ≤ dist p.p p.q + dist p.q p.r := by
    rw [Tri.d, max_le_iff, max_le_iff]
    exact ⟨le_add_of_nonneg_right dist_nonneg, le_add_of_nonneg_left dist_nonneg,
      by rw [dist_comm p.r p.p]; exact dist_triangle _ _ _⟩
  have yz : p.d ≤ dist p.q p.r + dist p.r p.p := by
    rw [Tri.d, max_le_iff, max_le_iff]
    exact ⟨by rw [dist_comm p.p p.q]; exact dist_triangle _ _ _,
      le_add_of_nonneg_right dist_nonneg, le_add_of_nonneg_left dist_nonneg⟩
  have zx : p.d ≤ dist p.r p.p + dist p.p p.q := by
    rw [Tri.d, max_le_iff, max_le_iff]
    exact ⟨le_add_of_nonneg_left dist_nonneg,
      by rw [dist_comm p.q p.r]; exact dist_triangle _ _ _, le_add_of_nonneg_right dist_nonneg⟩
  rcases side_length he.1 with h | h | h <;> rcases min_side p with k | k | k <;>
    linarith only [he.2, h, k, xy, yz, zx]

theorem metrics (hp : p.Sound S) : p.Metrics := by
  obtain ⟨a,b,c⟩ := distinct hp
  have pos : 0 < p.s := lt_min (dist_pos.mpr a) (lt_min (dist_pos.mpr b) (dist_pos.mpr c))
  have sd : p.s ≤ p.d :=
    (min_le_left _ _).trans (le_max_left _ _)
  have radius (x y : Plane) (hx : x ∈ p.verts) (hy : y ∈ p.verts) :
      dist x y ≤ 2 * p.R := by
    rw [two_mul]
    exact (dist_triangle_right x y p.o).trans_eq (congrArg₂ (· + ·) (hp.circle _ hx) (hp.circle _ hy))
  have diam : p.d ≤ 2 * p.R := by
    unfold Tri.d
    apply max_le _ (max_le _ _) <;> apply radius <;> simp [Tri.verts]
  have budget : p.b ≤ p.d / 50 := by
    rw [Tri.b, div_le_iff₀ (mul_pos (by norm_num) hp.pos)]
    linarith only [mul_le_mul_of_nonneg_left diam (pos.le.trans sd)]
  refine ⟨pos,sd,diam,budget,fun _ => lengths hp,?_,?_⟩
  · intro e ht he
    linarith only [other_lengths hp he, (show p.s ≤ p.b from ht), budget]
  · have inc : p.verts ⊆ Metric.closedBall p.o p.R :=
      fun x hx => Metric.mem_closedBall.mpr (hp.circle x hx).le
    exact fun _ hx => Metric.mem_closedBall.mp
      (convexHull_min inc (convex_closedBall p.o p.R) hx)

theorem shortest (hp : p.Sound S) : ∃ e, p.Has e ∧ len e = p.s := by
  obtain ⟨a,b,c⟩ := distinct hp
  rcases min_side p with h | h | h
  · exact ⟨(p.p,p.q), ⟨by simp [Tri.verts],by simp [Tri.verts],a⟩, h.symm⟩
  · exact ⟨(p.q,p.r), ⟨by simp [Tri.verts],by simp [Tri.verts],b⟩, h.symm⟩
  · exact ⟨(p.r,p.p), ⟨by simp [Tri.verts],by simp [Tri.verts],c⟩, h.symm⟩

private theorem third_covers {u : Plane} (he : p.Has e) (hu : p.Third e u) :
    p.verts = {e.1,e.2,u} := by
  ext x
  simp only [Tri.Has, Tri.Third, Tri.verts, mem_insert_iff, mem_singleton_iff] at he hu ⊢
  grind

private theorem diam_two {a b c : Plane} (hv : p.verts = {a,b,c}) :
    p.d ≤ dist a b + dist a c := by
  have bound (x y : Plane) (hx : x ∈ p.verts) (hy : y ∈ p.verts) :
      dist x y ≤ dist a b + dist a c := by
    simp only [hv, mem_insert_iff, mem_singleton_iff] at hx hy
    have zero : 0 ≤ dist a b + dist a c := add_nonneg dist_nonneg dist_nonneg
    have left : dist a b ≤ dist a b + dist a c := le_add_of_nonneg_right dist_nonneg
    have right : dist a c ≤ dist a b + dist a c := le_add_of_nonneg_left dist_nonneg
    have across := dist_triangle_left b c a
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx,hy]
    · exact (dist_self a).trans_le zero
    · exact left
    · exact right
    · exact (dist_comm b a).trans_le left
    · exact (dist_self b).trans_le zero
    · exact across
    · exact (dist_comm c a).trans_le right
    · exact (dist_comm c b).trans_le across
    · exact (dist_self c).trans_le zero
  unfold Tri.d
  apply max_le _ (max_le _ _) <;> apply bound <;> simp [Tri.verts]

theorem long_of_short (hp : p.Sound S) (ht : p.Thin) (he : p.Has e) (hs : len e = p.s)
    {u : Plane} (hu : p.Third e u) : p.Long (e.1,u) ∧ p.Long (e.2,u) := by
  have m := metrics hp
  have small : p.s + p.s < p.d := by
    linarith only [m.pos, m.budget, (show p.s ≤ p.b from ht)]
  have hv := third_covers he hu
  have hv' : p.verts = {e.2,e.1,u} := hv.trans (Set.insert_comm _ _ _)
  change dist e.1 e.2 = p.s at hs
  refine ⟨⟨⟨he.1,hu.1,hu.2.1.symm⟩,?_⟩,⟨⟨he.2.1,hu.1,hu.2.2.symm⟩,?_⟩⟩
  · change p.s < dist e.1 u
    linarith only [small, hs, diam_two hv]
  · change p.s < dist e.2 u
    linarith only [small, hs, dist_comm e.1 e.2, diam_two hv']

private theorem long_flip (hl : p.Long e) : p.Long e.swap := by
  refine ⟨⟨hl.1.2.1,hl.1.1,hl.1.2.2.symm⟩,?_⟩
  change p.s < dist e.2 e.1
  rw [dist_comm]
  exact hl.2

theorem orient (h : Mesh S T) (hp : p ∈ T) (ht : p.Thin) : ∃ a : Step, a.t = p ∧ a.OK := by
  have sp := h.sound p hp
  obtain ⟨e,he,hs⟩ := shortest sp
  obtain ⟨u,hu,hn,hv⟩ := h.third p hp e he
  obtain ⟨ha,hb⟩ := long_of_short sp ht he hs hu
  rcases lt_or_gt_of_ne hn with hn | hn
  · let a : Step := ⟨p,(e.1,u),(e.2,u)⟩
    have hl : a.left := he.2.2
    have hshort : a.short = e := by rw [Step.short, if_pos hl]
    refine ⟨a,rfl,ht,ha,hb,.inl ⟨he.2.2,rfl⟩,?_,?_,?_,?_⟩
    · rw [hshort]; exact hs
    · rw [hshort, Step.fixedPt, if_pos hl]; exact hv
    · rw [hshort]
      simp only [a, side, det, PiLp.sub_apply] at hn ⊢
      linarith only [hn]
    · rw [hshort]
      simp only [a, side, det, PiLp.sub_apply] at hn ⊢
      linarith only [hn]
  · let a : Step := ⟨p,(u,e.1),(u,e.2)⟩
    have hl : ¬ a.left := fun h => h rfl
    have hshort : a.short = e := by rw [Step.short, if_neg hl]
    refine ⟨a,rfl,ht,long_flip ha,long_flip hb,.inr ⟨rfl,he.2.2⟩,?_,?_,?_,?_⟩
    · rw [hshort]; exact hs
    · rw [hshort, Step.fixedPt, if_neg hl]; exact hv
    · rw [hshort]
      simp only [a, side, det, PiLp.sub_apply] at hn ⊢
      linarith only [hn]
    · rw [hshort]
      simp only [a, side, det, PiLp.sub_apply] at hn ⊢
      linarith only [hn]

end D
end CC
end

end

section
open Set OMA.S_mo_510489 MeasureTheory
namespace CC.R
open scoped Pointwise

private theorem volume_parallelogram (u v : Plane) :
    volume (parallelepiped ![u, v]) = ENNReal.ofReal |det u v| := by
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume,
    Measure.addHaar_parallelepiped, Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, det, mul_comm]

private theorem triangle_mem (a b c : Plane) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u + v ≤ 1) :
    a + (u • (b - a) + v • (c - a)) ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  have h := (convex_convexHull ℝ ({a, b, c} : Set Plane)).sum_mem
    (t := Finset.univ) (w := ![1 - (u + v), u, v]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp [hu, hv, hs])
    (by simp [Fin.sum_univ_succ])
    (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  convert h using 1
  module

/-- The two triangles covering the parallelogram give the needed one-sided estimate,
including for collinear or repeated vertices. -/
private theorem triangle_volume_le (a b c : Plane) :
    ENNReal.ofReal (|det (b - a) (c - a)| / 2) ≤
      volume (interior (convexHull ℝ ({a, b, c} : Set Plane))) := by
  let T := convexHull ℝ ({a, b, c} : Set Plane)
  have hcov : parallelepiped ![b - a, c - a] ⊆
      ((fun x => a + x) ⁻¹' T) ∪ (Neg.neg ⁻¹' ((fun x => b + c - a + x) ⁻¹' T)) := by
    rintro x ⟨t, ht, rfl⟩
    simp only [Fin.sum_univ_two]
    change a + (t 0 • (b - a) + t 1 • (c - a)) ∈ T ∨
      b + c - a + -(t 0 • (b - a) + t 1 • (c - a)) ∈ T
    rcases le_total (t 0 + t 1) 1 with h | h
    · exact Or.inl (triangle_mem a b c (ht.1 0) (ht.1 1) h)
    · right
      convert triangle_mem a b c (sub_nonneg.mpr (show t 0 ≤ 1 from ht.2 0))
        (sub_nonneg.mpr (show t 1 ≤ 1 from ht.2 1)) (by linarith) using 1
      module
  have h := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
  have hn (A : Set Plane) : volume (Neg.neg ⁻¹' A) = volume A := by
    have he : Neg.neg ⁻¹' A = (-1 : ℝ) • A := by
      rw [← image_smul]
      ext x
      simp
    rw [he, Measure.addHaar_smul, abs_pow]
    simp
  rw [volume_parallelogram, measure_preimage_add, hn,
    measure_preimage_add] at h
  rw [measure_interior_of_null_frontier ((convex_convexHull ℝ _).addHaar_frontier volume),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.div_le_iff (by norm_num) (by simp), mul_two]
  exact h

theorem area_sum {ι : Type} (s : Finset ι) (a b c : ι → Plane) (M : ℝ) (hM : 0 < M)
    (hbox : ∀ i ∈ s, ∀ k : Fin 2, |a i k| ≤ M ∧ |b i k| ≤ M ∧ |c i k| ≤ M)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (interior (convexHull ℝ ({a i, b i, c i} : Set Plane)))
        (interior (convexHull ℝ ({a j, b j, c j} : Set Plane)))) :
    ∑ i ∈ s, |det (b i - a i) (c i - a i)| / 2 ≤ 4 * M ^ 2 := by
  let T := fun i => interior (convexHull ℝ ({a i, b i, c i} : Set Plane))
  let B := Icc (fun _ : Fin 2 => -M) (fun _ => M)
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toLinearEquiv.toLinearMap
  have hB : (⋃ i ∈ s, T i) ⊆ L ⁻¹' B := by
    refine iUnion₂_subset fun i hi => interior_subset.trans
      (convexHull_min ?_ ((convex_Icc _ _).linear_preimage L))
    have hm : ∀ x : Plane, (∀ k, |x k| ≤ M) → x ∈ L ⁻¹' B :=
      fun x hx => ⟨fun k => (abs_le.mp (hx k)).1, fun k => (abs_le.mp (hx k)).2⟩
    rintro x (rfl | rfl | hx)
    · exact hm _ fun k => (hbox i hi k).1
    · exact hm _ fun k => (hbox i hi k).2.1
    · rw [mem_singleton_iff.mp hx]
      exact hm _ fun k => (hbox i hi k).2.2
  have hv : volume (L ⁻¹' B) = ENNReal.ofReal (4 * M ^ 2) := by
    refine ((PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (s := B) measurableSet_Icc.nullMeasurableSet).trans ?_
    rw [Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hdis : PairwiseDisjoint (↑s) T := fun _ hi _ hj hij => hd _ hi _ hj hij
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine (Finset.sum_le_sum fun i _ => triangle_volume_le (a i) (b i) (c i)).trans ?_
  rw [← measure_biUnion_finset hdis (fun _ _ => isOpen_interior.measurableSet)]
  exact (measure_mono hB).trans_eq hv

end CC.R

end

section
open Set Filter Topology OMA.S_mo_510489
namespace CC.R

/-- A nonnegative affine function on the vertices is strictly positive in the
interior of their hull if it is positive anywhere in the plane. -/
private theorem strict_inside {f : Plane → ℝ}
    (hf : ∀ (x y : Plane) (u v : ℝ), u + v = 1 →
      f (u • x + v • y) = u * f x + v * f y)
    {a o p x : Plane} (ha : 0 ≤ f a) (ho : 0 ≤ f o) (hp : 0 ≤ f p)
    (hpos : ∃ y, 0 < f y) (hx : x ∈ interior (convexHull ℝ ({a, o, p} : Set Plane))) :
    0 < f x := by
  have hc : Convex ℝ {z | 0 ≤ f z} := by
    intro z hz w hw u v hu hv hs
    exact (add_nonneg (mul_nonneg hu hz) (mul_nonneg hv hw)).trans_eq (hf z w u v hs).symm
  have hsub : convexHull ℝ ({a, o, p} : Set Plane) ⊆ {z | 0 ≤ f z} := by
    apply convexHull_min _ hc
    simp [insert_subset_iff, ha, ho, hp]
  obtain ⟨y, hy⟩ := hpos
  let g := fun t : ℝ => (1 + t) • x + (-t) • y
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 x) := by
    simpa [g] using (hg.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t, ht, ht'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (hg0.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have hz : 0 ≤ f ((1 + t) • x + (-t) • y) := hsub ht'
  rw [hf _ _ _ _ (by ring)] at hz
  change 0 < t at ht
  by_contra! h
  linarith only [hz, mul_pos ht hy, mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1 + t by positivity) h]

/-- The normalization makes all these affine functions equal to one at a
when the competitor t differs from a. -/
private noncomputable def slack (a t x : Plane) : ℝ :=
  (dist t x ^ 2 - dist a x ^ 2) / dist t a ^ 2

private theorem slack_affine (a t x y : Plane) (u v : ℝ) (h : u + v = 1) :
    slack a t (u • x + v • y) = u * slack a t x + v * slack a t y := by
  unfold slack
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [dist_eq_norm, norm_sub_sq_real, inner_add_right, real_inner_smul_right]
  linear_combination (‖a‖ ^ 2 - ‖t‖ ^ 2) * h

private theorem slack_self {a t : Plane} (h : t ≠ a) : slack a t a = 1 := by
  simp [slack, dist_ne_zero.mpr h]

private theorem slack_zero {a t x : Plane} (h : dist a x = dist t x) :
    slack a t x = 0 := by simp [slack, h]

private theorem slack_nonneg {a t x : Plane} (h : dist a x ≤ dist t x) :
    0 ≤ slack a t x := by
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg h 2)) (sq_nonneg _)

private theorem slack_pos {a t x : Plane} (h : dist a x < dist t x) :
    0 < slack a t x := by
  have ht : t ≠ a := by rintro rfl; exact lt_irrefl _ h
  exact div_pos (sub_pos.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr h))
    (sq_pos_of_ne_zero (dist_ne_zero.mpr ht))

structure BisectorEdge (S : Finset Plane) (a b o p : Plane) : Prop where
  left : a ∈ S
  right : b ∈ S
  ne : a ≠ b
  first : dist a o = dist b o ∧ ∀ t ∈ S, dist a o ≤ dist t o
  last : dist a p = dist b p ∧ ∀ t ∈ S, dist a p ≤ dist t p
  unique : ∀ t ∈ S, t ≠ a → t ≠ b →
    ¬ (dist t o = dist a o ∧ dist t p = dist a p)

namespace BisectorEdge

variable {S : Finset Plane} {a b o p x : Plane}

theorem swap (h : BisectorEdge S a b o p) : BisectorEdge S b a o p := by
  refine ⟨h.right, h.left, h.ne.symm, ⟨h.first.1.symm, ?_⟩, ⟨h.last.1.symm, ?_⟩, ?_⟩
  · rw [← h.first.1]; exact h.first.2
  · rw [← h.last.1]; exact h.last.2
  · intro t ht htb hta
    rw [← h.first.1, ← h.last.1]
    exact h.unique t ht hta htb

private theorem closest (h : BisectorEdge S a b o p)
    (hx : x ∈ interior (convexHull ℝ ({a, o, p} : Set Plane)))
    (t : Plane) (ht : t ∈ S) (hta : t ≠ a) : dist a x < dist t x := by
  have ha : 0 < slack a t a := by rw [slack_self hta]; exact zero_lt_one
  have hi := strict_inside (slack_affine a t) ha.le (slack_nonneg (h.first.2 t ht))
    (slack_nonneg (h.last.2 t ht)) ⟨a, ha⟩ hx
  by_contra! hn
  exact hi.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg hn 2)) (sq_nonneg _))

private theorem least_slack (h : BisectorEdge S a b o p)
    (hx : x ∈ interior (convexHull ℝ ({a, o, p} : Set Plane)))
    (t : Plane) (ht : t ∈ S) (hta : t ≠ a) (htb : t ≠ b) :
    slack a b x < slack a t x := by
  apply sub_pos.mp
  refine strict_inside (f := fun z => slack a t z - slack a b z) ?_ ?_ ?_ ?_ ?_ hx
  · intro z w u v huv
    rw [slack_affine _ _ _ _ _ _ huv, slack_affine _ _ _ _ _ _ huv]
    ring
  · simp [slack_self hta, slack_self h.ne.symm]
  · simpa only [slack_zero h.first.1, sub_zero] using slack_nonneg (h.first.2 t ht)
  · simpa only [slack_zero h.last.1, sub_zero] using slack_nonneg (h.last.2 t ht)
  · rcases (h.first.2 t ht).eq_or_lt with he | hl
    · have hp := (h.last.2 t ht).lt_of_ne fun e => h.unique t ht hta htb ⟨he.symm, e.symm⟩
      exact ⟨p, by simpa only [slack_zero h.last.1, sub_zero] using slack_pos hp⟩
    · exact ⟨o, by simpa only [slack_zero h.first.1, sub_zero] using slack_pos hl⟩

theorem recover {c d q r : Plane} (h : BisectorEdge S a b o p) (k : BisectorEdge S c d q r)
    (hx : x ∈ interior (convexHull ℝ ({a, o, p} : Set Plane)))
    (hy : x ∈ interior (convexHull ℝ ({c, q, r} : Set Plane))) : a = c ∧ b = d := by
  have hac : a = c := by
    by_contra hn
    exact (h.closest hx c k.left (Ne.symm hn)).not_ge (k.closest hy a h.left hn).le
  subst c
  refine ⟨rfl, ?_⟩
  by_contra hn
  exact (h.least_slack hx d k.right k.ne.symm (Ne.symm hn)).not_ge
    (k.least_slack hy b h.right h.ne.symm hn).le

end BisectorEdge
end CC.R

end

section
open OMA.S_mo_510489
namespace CC.R

/-- The Gram determinant of three planar vectors vanishes. -/
private theorem gram_identity (w u v : Plane) :
    ‖w‖ ^ 2 * det u v ^ 2 =
      ‖v‖ ^ 2 * inner ℝ w u ^ 2 + ‖u‖ ^ 2 * inner ℝ w v ^ 2 -
        2 * inner ℝ u v * inner ℝ w u * inner ℝ w v := by
  simp only [det, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Real.inner_apply]
  ring

private theorem bisector_inner {a b o : Plane} (h : dist a o = dist b o) :
    inner ℝ (o - a) (b - a) = ‖b - a‖ ^ 2 / 2 := by
  have he : ‖o - a‖ = ‖(o - a) - (b - a)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm o a, dist_comm o b, h]
  have hs : ‖o - a‖ ^ 2 = ‖(o - a) - (b - a)‖ ^ 2 := congrArg (· ^ 2) he
  rw [norm_sub_sq_real (o - a)] at hs
  linarith only [hs]

theorem area_radius {a b c o : Plane} (h1 : dist a o = dist b o) (h2 : dist a o = dist c o) :
    2 * dist a o * |det (b - a) (c - a)| = dist a b * dist a c * dist b c := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have hbc : dist b c = ‖(b - a) - (c - a)‖ := by rw [sub_sub_sub_cancel_right, dist_eq_norm]
  rw [hbc, dist_comm a o, dist_comm a b, dist_comm a c]
  simp only [dist_eq_norm, mul_pow, sq_abs]
  rw [mul_assoc, gram_identity, bisector_inner h1, bisector_inner h2,
    norm_sub_sq_real (b - a) (c - a)]
  ring

/-- The two centers lie on the perpendicular bisector. If they are distinct, the triangle
over their segment has altitude half the distance between the two sites. -/
theorem center_det {a b o p : Plane} (hab : a ≠ b)
    (ho : dist a o = dist b o) (hp : dist a p = dist b p) :
    2 * |det (o - a) (p - a)| = dist a b * dist o p := by
  have hd : det (o - a) (p - a) = det (o - a) (p - o) := by
    simp only [det, PiLp.sub_apply]
    ring
  have hperp : inner ℝ (b - a) (p - o) = 0 := by
    rw [real_inner_comm, ← sub_sub_sub_cancel_right p o a, inner_sub_left,
      bisector_inner hp, bisector_inner ho, sub_self]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [hd, dist_comm a b, dist_comm o p]
  simp only [dist_eq_norm, mul_pow, sq_abs]
  apply mul_left_cancel₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))).ne'
  rw [mul_left_comm, gram_identity, hperp, real_inner_comm (o - a) (b - a), bisector_inner ho]
  ring

end CC.R

end

section
open Set OMA.S_mo_510489
namespace CC.R

/-- Edges ab with two empty disks through a and b, centered at o and p. -/
theorem center_sum {ι : Type} (S : Finset Plane) (s : Finset ι) (a b o p : ι → Plane) (M : ℝ)
    (hM : 0 < M)
    (hbox : ∀ i ∈ s, ∀ k : Fin 2, |a i k| ≤ M ∧ |b i k| ≤ M ∧ |o i k| ≤ M ∧ |p i k| ≤ M)
    (hS : ∀ i ∈ s, a i ∈ S ∧ b i ∈ S ∧ a i ≠ b i)
    (ho : ∀ i ∈ s, dist (a i) (o i) = dist (b i) (o i) ∧ ∀ t ∈ S, dist (a i) (o i) ≤ dist t (o i))
    (hp : ∀ i ∈ s, dist (a i) (p i) = dist (b i) (p i) ∧ ∀ t ∈ S, dist (a i) (p i) ≤ dist t (p i))
    (hu : ∀ i ∈ s, ∀ t ∈ S, t ≠ a i → t ≠ b i →
      ¬ (dist t (o i) = dist (a i) (o i) ∧ dist t (p i) = dist (a i) (p i)))
    (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ({a i, b i} : Set Plane) ≠ {a j, b j}) :
    ∑ i ∈ s, dist (a i) (b i) * dist (o i) (p i) ≤ 8 * M ^ 2 := by
  let A := fun j : ι × Bool => if j.2 then a j.1 else b j.1
  let B := fun j : ι × Bool => if j.2 then b j.1 else a j.1
  have he (i : ι) (hi : i ∈ s) (l : Bool) :
      BisectorEdge S (A (i, l)) (B (i, l)) (o i) (p i) := by
    have h : BisectorEdge S (a i) (b i) (o i) (p i) :=
      ⟨(hS i hi).1, (hS i hi).2.1, (hS i hi).2.2, ho i hi, hp i hi, hu i hi⟩
    cases l
    · exact h.swap
    · exact h
  have hpair (i : ι) (l : Bool) : ({A (i, l), B (i, l)} : Set Plane) = {a i, b i} := by
    cases l
    · exact Set.pair_comm _ _
    · rfl
  have harea := area_sum (s ×ˢ (Finset.univ : Finset Bool)) A
    (fun j => o j.1) (fun j => p j.1) M hM (by
      rintro ⟨i, l⟩ hi k
      obtain ⟨ha, hb, hop⟩ := hbox i (Finset.mem_product.mp hi).1 k
      exact ⟨by cases l; exact hb; exact ha, hop⟩) (by
      rintro ⟨i, l⟩ hi ⟨j, r⟩ hj hne'
      have his := (Finset.mem_product.mp hi).1
      have hjs := (Finset.mem_product.mp hj).1
      refine Set.disjoint_left.mpr fun x hx hy => hne' ?_
      obtain ⟨ha, hb⟩ := (he i his l).recover (he j hjs r) hx hy
      have hij : i = j := by
        by_contra hn
        apply hne i his j hjs hn
        rw [← hpair i l, ← hpair j r, ha, hb]
      subst j
      have hab := (hS i his).2.2
      cases l <;> cases r
      · rfl
      · exact (hab ha.symm).elim
      · exact (hab ha).elim
      · rfl)
  rw [Finset.sum_product] at harea
  have hhalf : (∑ i ∈ s, dist (a i) (b i) * dist (o i) (p i)) / 2 ≤ 4 * M ^ 2 := by
    rw [Finset.sum_div]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) harea
    rw [Fintype.sum_bool]
    change _ ≤ |det (o i - a i) (p i - a i)| / 2 + |det (o i - b i) (p i - b i)| / 2
    have hab := (hS i hi).2.2
    have ha := center_det hab (ho i hi).1 (hp i hi).1
    have hb := center_det hab.symm (ho i hi).1.symm (hp i hi).1.symm
    rw [dist_comm (b i) (a i)] at hb
    linarith only [ha, hb]
  linarith only [hhalf]

end CC.R

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace D
variable {S : Finset Plane} {T : Finset Tri} {t p q : Tri} {δ M : ℝ} {e : Edge}

theorem jump (h : Mesh S T) (hi : Two T e p q) : j T e = dist p.o q.o := by
  have hex : ∃ w : Tri × Tri, Two T e w.1 w.2 := ⟨(p,q), hi⟩
  rw [j, dif_pos hex]
  obtain ⟨hu,hv,hne,he,hf⟩ := hex.choose_spec
  rcases h.pair _ _ _ hi _ hu he with a | a <;>
    rcases h.pair _ _ _ hi _ hv hf with b | b
  · exact (hne (a.trans b.symm)).elim
  · rw [a,b]
  · rw [a,b,dist_comm]
  · exact (hne (a.trans b.symm)).elim

theorem common (h : Mesh S T) (hi : Two T e p q) {x : Plane} (hx : x ∈ S)
    (ha : dist x p.o = dist e.1 p.o) (hb : dist x q.o = dist e.1 q.o) :
    x = e.1 ∨ x = e.2 := by
  obtain ⟨hp,hq,hne,he,hf⟩ := hi
  have h₁ := h.sound p hp
  have h₂ := h.sound q hq
  by_contra! hn
  have hx₁ := h₁.tight x hx (ha.trans (h₁.circle _ he.1))
  have hx₂ := h₂.tight x hx (hb.trans (h₂.circle _ hf.1))
  exact (mul_self_nonneg (side e x)).not_gt
    (h.opp e p q ⟨hp,hq,hne,he,hf⟩ x x ⟨hx₁,hn⟩ ⟨hx₂,hn⟩)

theorem coord_bound {x : Plane} (hx : ‖x‖ ≤ M) (k : Fin 2) : |x k| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x k).trans hx

private theorem nearest (hp : p.Sound S) (he : p.Has e) :
    dist e.1 p.o = dist e.2 p.o ∧ ∀ t ∈ S, dist e.1 p.o ≤ dist t p.o := by
  rw [hp.circle _ he.1, hp.circle _ he.2.1]
  exact ⟨rfl, hp.empty⟩

theorem split_orders (U : Finset Edge) (hu : ∀ e ∈ U, e.1 ≠ e.2) :
    ∃ A B : Finset Edge, U = A ∪ B ∧ Disjoint A B ∧
      ∀ V ∈ ({A,B} : Set (Finset Edge)), ∀ e ∈ V, ∀ f ∈ V, e ≠ f →
        ({e.1,e.2} : Set Plane) ≠ {f.1,f.2} := by
  let first (s : Set Plane) := if h : s.Nonempty then h.choose else 0
  let head (e : Edge) := first {e.1,e.2}
  have mem (e : Edge) : head e = e.1 ∨ head e = e.2 := by
    have he : ({e.1,e.2} : Set Plane).Nonempty := ⟨e.1, by simp⟩
    have hh : head e ∈ ({e.1,e.2} : Set Plane) := by
      unfold head first
      rw [dif_pos he]
      exact he.choose_spec
    simpa only [mem_insert_iff, mem_singleton_iff] using hh
  let pred (e : Edge) := head e = e.1
  refine ⟨U.filter pred, U.filter (fun e => ¬ pred e), ?_, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · exact Finset.disjoint_left.mpr fun _ a b =>
      (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2
  intro V hV e he f hf hne heq
  have hh : head e = head f := congrArg first heq
  rcases Set.pair_eq_pair_iff.mp heq with h | h
  · exact hne (Prod.ext h.1 h.2)
  rcases Set.mem_insert_iff.mp hV with rfl | hV
  · have a : head e = e.1 := (Finset.mem_filter.mp he).2
    have b : head f = f.1 := (Finset.mem_filter.mp hf).2
    exact hu e (Finset.mem_filter.mp he).1 (a.symm.trans (hh.trans (b.trans h.2.symm)))
  · rw [Set.mem_singleton_iff] at hV
    subst V
    have a := (mem e).resolve_left (Finset.mem_filter.mp he).2
    have b := (mem f).resolve_left (Finset.mem_filter.mp hf).2
    exact hu e (Finset.mem_filter.mp he).1 (h.1.trans (b.symm.trans (hh.symm.trans a)))

theorem one_order (h : Mesh S T) (hm : 1 ≤ M) (U : Finset Edge)
    (hu : ∀ e ∈ U, Eligible T δ M e)
    (hn : ∀ e ∈ U, ∀ f ∈ U, e ≠ f → ({e.1,e.2} : Set Plane) ≠ {f.1,f.2}) :
    (∑ e ∈ U, len e * j T e) ≤ 8 * M ^ 2 := by
  choose! P Q hPQ using fun e he => (hu e he).2.2.2
  have two (e) (he : e ∈ U) : Two T e (P e) (Q e) := (hPQ e he).1
  calc
    _ = ∑ e ∈ U, dist e.1 e.2 * dist (P e).o (Q e).o := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [jump h (two e he)]
      rfl
    _ ≤ _ := by
      refine R.center_sum S U Prod.fst Prod.snd (fun e => (P e).o) (fun e => (Q e).o)
        M (zero_lt_one.trans_le hm) ?_ ?_ ?_ ?_ ?_ hn
      · intro e he k
        exact ⟨coord_bound (hu e he).2.1 k, coord_bound (hu e he).2.2.1 k,
          coord_bound (hPQ e he).2.1 k, coord_bound (hPQ e he).2.2 k⟩
      · intro e he
        obtain ⟨hp,_,_,ha,_⟩ := two e he
        exact ⟨(h.sound _ hp).sites ha.1, (h.sound _ hp).sites ha.2.1, ha.2.2⟩
      · intro e he
        obtain ⟨hp,_,_,ha,_⟩ := two e he
        exact nearest (h.sound _ hp) ha
      · intro e he
        obtain ⟨_,hq,_,_,ha⟩ := two e he
        exact nearest (h.sound _ hq) ha
      · intro e he t ht hta htb hboth
        exact (common h (two e he) ht hboth.1 hboth.2).elim hta htb

theorem allowance_sum (h : Mesh S T) (hd : 0 < δ) (hm : 1 ≤ M) :
    (∑ e ∈ edges T, allowance T δ M e) ≤ 64 * M ^ 2 / δ := by
  let U := (edges T).filter (Eligible T δ M)
  have hu : ∀ e ∈ U, Eligible T δ M e := fun _ he => (Finset.mem_filter.mp he).2
  have hne : ∀ e ∈ U, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨p,q,hi,_⟩ := (hu e he).2.2.2
    exact hi.2.2.2.1.2.2
  obtain ⟨A,B,hU,hab,hV⟩ := split_orders U hne
  have bound (V) (hv : V ∈ ({A,B} : Set (Finset Edge))) :
      (∑ e ∈ V, len e * j T e) ≤ 8 * M ^ 2 := by
    refine one_order (δ := δ) h hm V ?_ (hV V hv)
    intro e he
    apply hu
    rw [hU]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ he
  have both : (∑ e ∈ U, len e * j T e) ≤ 8 * M ^ 2 + 8 * M ^ 2 := by
    rw [hU, Finset.sum_union hab]
    exact add_le_add (bound A (by simp)) (bound B (by simp))
  have sum_eq : (∑ e ∈ edges T, allowance T δ M e) = ∑ e ∈ U, j T e :=
    (Finset.sum_filter (Eligible T δ M) (j T)).symm
  rw [sum_eq, le_div_iff₀ hd, mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ U, 4 * (len e * j T e) := by
      apply Finset.sum_le_sum
      intro e he
      rw [← mul_assoc]
      have hj : 0 ≤ j T e := by unfold j; split <;> positivity
      exact mul_le_mul_of_nonneg_right (by linarith only [(hu e he).1]) hj
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [both]

private theorem incidence_bound (h : Mesh S T) (e : Edge) :
    (T.filter (fun p => e ∈ p.sides)).card ≤ 2 := by
  let V := T.filter (fun p => e ∈ p.sides)
  rcases le_or_gt V.card 1 with hs | hs
  · exact hs.trans (by decide)
  have has (p : Tri) (hp : p ∈ V) : p ∈ T ∧ p.Has e := by
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    exact ⟨hp,(h.sides p hp e).mp he⟩
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hs
  have hi : Two T e p q :=
    ⟨(has p hp).1,(has q hq).1,hne,(has p hp).2,(has q hq).2⟩
  have sub : V ⊆ {p,q} := by
    intro r hr
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      h.pair _ _ _ hi r (has r hr).1 (has r hr).2
  exact (Finset.card_le_card sub).trans Finset.card_le_two

theorem incidence_sum (h : Mesh S T) (f : Edge → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (∑ p ∈ T, ∑ e ∈ p.sides, f e) ≤ 2 * ∑ e ∈ edges T, f e := by
  calc
    _ = ∑ p ∈ T, ∑ e ∈ edges T, if e ∈ p.sides then f e else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have eq : (edges T).filter (fun e => e ∈ p.sides) = p.sides := by
        ext e
        exact Finset.mem_filter.trans ⟨And.right,
          fun he => ⟨Finset.mem_biUnion.mpr ⟨p,hp,he⟩, he⟩⟩
      rw [← Finset.sum_filter, eq]
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast incidence_bound h e) (hf e)

end D
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace D
variable {S : Finset Plane} {T : Finset Tri} {t p q : Tri} {δ M : ℝ} {e : Edge}

def area (t : Tri) := |det (t.q - t.p) (t.r - t.p)| / 2

private theorem side_product {s d x y : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hx : s ≤ x) (hy : s ≤ y) (tri : d ≤ x + y) :
    s * d ^ 2 ≤ 2 * d * x * y := by
  have main : s * d ≤ 2 * x * y := by
    linarith only [mul_le_mul_of_nonneg_left tri hs,
      mul_le_mul_of_nonneg_right hx (hs.trans hy), mul_le_mul_of_nonneg_right hy (hs.trans hx)]
  linarith only [mul_le_mul_of_nonneg_right main hd]

theorem product_lb (hp : p.Sound S) :
    p.s * p.d ^ 2 ≤ 2 * dist p.p p.q * dist p.p p.r * dist p.q p.r := by
  have hs := (metrics hp).pos.le
  have ha : p.s ≤ dist p.p p.q := min_le_left _ _
  have hb : p.s ≤ dist p.q p.r := (min_le_right _ _).trans (min_le_left _ _)
  have hc : p.s ≤ dist p.p p.r := by
    rw [dist_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)
  unfold Tri.d
  rw [dist_comm p.r p.p]
  rcases max_choice (dist p.p p.q) (max (dist p.q p.r) (dist p.p p.r)) with h | h
  · rw [h]
    exact side_product hs dist_nonneg hc hb (dist_triangle_right _ _ _)
  rw [h]
  rcases max_choice (dist p.q p.r) (dist p.p p.r) with h' | h' <;> rw [h']
  · linarith only [side_product hs dist_nonneg ha hc (dist_triangle_left p.q p.r p.p)]
  · linarith only [side_product hs dist_nonneg ha hb (dist_triangle p.p p.q p.r)]

theorem fee_le (hp : p.Sound S) (hd : 0 < δ) (hm : 1 ≤ M)
    (hb : BoundedTri M p) (hl : δ / 2 ≤ p.d) :
    p.s * δ ^ 2 ≤ 32 * M * area p := by
  have ha := hp.circle p.p (by simp [Tri.verts])
  have hq := hp.circle p.q (by simp [Tri.verts])
  have hr := hp.circle p.r (by simp [Tri.verts])
  have eq := R.area_radius (ha.trans hq.symm) (ha.trans hr.symm)
  rw [ha] at eq
  have hsq := (sq_le_sq₀ hd.le (show 0 ≤ 2 * p.d by linarith only [hd,hl])).mpr
    (by linarith only [hl] : δ ≤ 2 * p.d)
  unfold area
  linarith only [mul_le_mul_of_nonneg_left hsq (metrics hp).pos.le, product_lb hp, eq,
    mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg (det (p.q - p.p) (p.r - p.p)))]

theorem area_total (h : Mesh S T) (hm : 1 ≤ M) :
    (∑ p ∈ T.filter (BoundedTri M), area p) ≤ 4 * M ^ 2 := by
  refine R.area_sum (T.filter (BoundedTri M)) Tri.p Tri.q Tri.r M
    (zero_lt_one.trans_le hm) ?_ ?_
  · intro p hp k
    have hb := (Finset.mem_filter.mp hp).2
    have bd (x) (hx : x ∈ p.verts) : |x k| ≤ M := by
      apply coord_bound _ k
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp (hb.2.2 (subset_convexHull ℝ p.verts hx))
    exact ⟨bd _ (by simp [Tri.verts]), bd _ (by simp [Tri.verts]), bd _ (by simp [Tri.verts])⟩
  · exact fun p hp q hq => h.apart p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1

theorem fee_sum (h : Mesh S T) (hd : 0 < δ) (hm : 1 ≤ M) :
    (∑ p ∈ T, fee δ M p) ≤ 128 * M ^ 3 / δ ^ 2 := by
  have hm' : 0 < M := zero_lt_one.trans_le hm
  rw [le_div_iff₀ (sq_pos_of_pos hd), Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ T, if BoundedTri M p then 32 * M * area p else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      unfold fee
      by_cases hb : BoundedTri M p
      · simp only [hb, true_and, if_true]
        by_cases hl : δ / 2 ≤ p.d
        · rw [if_pos hl]
          exact fee_le (h.sound _ hp) hd hm hb hl
        · rw [if_neg hl, zero_mul]
          unfold area
          positivity
      · simp [hb]
    _ ≤ _ := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (area_total h hm) hm'.le]

theorem control (h : Mesh S T) : AreaControl T := by
  intro δ M hd hm
  have nn (e : Edge) : 0 ≤ allowance T δ M e := by
    unfold allowance j
    split_ifs <;> positivity
  unfold fund
  rw [Finset.sum_add_distrib]
  refine (add_le_add (fee_sum h hd hm)
    ((incidence_sum h _ nn).trans (mul_le_mul_of_nonneg_left (allowance_sum h hd hm)
      (by norm_num : (0 : ℝ) ≤ 2)))).trans ?_
  exact le_of_eq (by ring)
end D
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

structure Data (S : Finset Plane) (T : Finset Tri) : Prop where
  mesh : Mesh S T
  metrics : ∀ t ∈ T, t.Metrics
  orient : ∀ p ∈ T, p.Thin → ∃ a : Step, a.t = p ∧ a.OK
  jump : ∀ e p q, Two T e p q → j T e = dist p.o q.o
  area : AreaControl T
def threshold (δ M : ℝ) := min δ (δ ^ 2 / (400 * M))
def total (T : Finset Tri) (δ M : ℝ) (l : Block) :=
  ∑ t ∈ tris l, fund T δ M t
def bill (T : Finset Tri) (L : Finset Block) (δ M : ℝ) (e : Edge) :=
  (∑ t ∈ T, if e ∈ t.sides then fund T δ M t else 0) +
    ∑ l ∈ L, if terminal l e then total T δ M l else 0

structure Window (T : Finset Tri) (L : Finset Block) (K : Set Plane) (δ M : ℝ) : Prop where
  pos : 0 < δ
  large : 1 ≤ M
  inner : K ⊆ interior (region T)
  bounded : ∀ l ∈ L, (body l ∩ K).Nonempty → ∀ p ∈ tris l, BoundedTri M p

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

theorem cost_single (a : Step) : W [a] = a.t.s := by simp [W]

theorem cost_cons (a b : Step) (r : Block) :
    W (a :: b :: r) = a.t.s + dist a.t.o b.t.o + W (b :: r) := by
  simp only [W, List.map_cons, List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
  ac_rfl

private def Reach (r : ℝ) (a b : Step) :=
  dist a.t.o b.t.o ≤ r ∧
  ∀ e ∈ ({a.i,a.o} : Set Edge), ∀ f ∈ ({b.i,b.o} : Set Edge),
    dist e.1 f.1 + dist e.2 f.2 ≤ r

private theorem Reach.symm {r : ℝ} {a b : Step} (h : Reach r a b) : Reach r b a := by
  refine ⟨(dist_comm _ _).trans_le h.1, fun f hf e he => ?_⟩
  rw [dist_comm f.1, dist_comm f.2]
  exact h.2 e he f hf

private theorem Reach.mono {r s : ℝ} {a b : Step} (h : Reach r a b) (hrs : r ≤ s) :
    Reach s a b :=
  ⟨h.1.trans hrs, fun e he f hf => (h.2 e he f hf).trans hrs⟩

private theorem reach_self {a : Step} (ha : a.OK) : Reach a.t.s a a := by
  have h : dist a.i.1 a.o.1 + dist a.i.2 a.o.2 = a.t.s := by
    rw [← ha.small]
    rcases ha.move with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp [Step.short, Step.left, hl, hr, len]
    · simp [Step.short, Step.left, hl, len]
  have hn : 0 ≤ a.t.s := ha.small ▸ (dist_nonneg : 0 ≤ len a.short)
  refine ⟨by simpa using hn, ?_⟩
  intro e he f hf
  rcases (show e = a.i ∨ e = a.o from he) with rfl | rfl <;>
    rcases (show f = a.i ∨ f = a.o from hf) with rfl | rfl
  · simpa using hn
  · exact h.le
  · rw [dist_comm a.o.1, dist_comm a.o.2, h]
  · simpa using hn

private theorem extend_reach {a b c : Step} {r : ℝ} (ha : a.OK)
    (hab : a.Link b) (h : Reach r b c) :
    Reach (a.t.s + dist a.t.o b.t.o + r) a c := by
  have hs := reach_self ha
  constructor
  · have hn := hs.1
    rw [dist_self] at hn
    exact (dist_triangle _ b.t.o _).trans
      (add_le_add (le_add_of_nonneg_left hn) h.1)
  intro e he f hf
  have h₁ := hs.2 e he a.o (Or.inr rfl)
  rw [show a.o = b.i from hab] at h₁
  have h₂ := h.2 b.i (Or.inl rfl) f hf
  linarith only [h₁, h₂, dist_triangle e.1 b.i.1 f.1, dist_triangle e.2 b.i.2 f.2,
    dist_nonneg (x := a.t.o) (y := b.t.o)]

private theorem travel_of_steps (ok : ∀ a ∈ l, a.OK) (link : l.IsChain Step.Link) :
    ∀ a ∈ l, ∀ b ∈ l, Reach (W l) a b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := ok x (by simp)
    have self := reach_self hx
    cases l with
    | nil =>
      simp only [List.mem_singleton, forall_eq, cost_single]
      exact self
    | cons y r =>
      obtain ⟨hxy, hlink⟩ := List.isChain_cons_cons.mp link
      specialize ih (fun a ha => ok a (List.mem_cons_of_mem x ha)) hlink
      have fromX (b : Step) (hb : b ∈ y :: r) :
          Reach (x.t.s + dist x.t.o y.t.o + W (y :: r)) x b :=
        extend_reach hx hxy (ih y (by simp) b hb)
      have nn : 0 ≤ W (y :: r) := by
        simpa using (ih y (by simp) y (by simp)).1
      have ns : 0 ≤ x.t.s := by simpa using self.1
      rw [cost_cons]
      intro a ha b hb
      rcases List.mem_cons.mp ha with ea | ta <;> rcases List.mem_cons.mp hb with eb | tb
      · rw [ea, eb]
        exact self.mono ((le_add_of_nonneg_right dist_nonneg).trans (le_add_of_nonneg_right nn))
      · rw [ea]
        exact fromX b tb
      · rw [eb]
        exact (fromX a ta).symm
      · exact (ih a ta b tb).mono (le_add_of_nonneg_left (add_nonneg ns dist_nonneg))

theorem travel (hs : Strip l) : Travel l := travel_of_steps hs.steps hs.link

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

theorem cost_join (hl : l ≠ []) (hk : k ≠ []) :
    W (l ++ k) = W l +
      dist (l.getLast?.getD default).t.o (k.head?.getD default).t.o + W k := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      cases k with
      | nil => exact (hk rfl).elim
      | cons b r =>
        rw [cost_single]
        exact cost_cons a b r
    | cons b r =>
      rw [List.cons_append, List.cons_append, cost_cons, cost_cons a b r,
        List.getLast?_cons_cons, ← List.cons_append, ih (by simp)]
      ac_rfl

theorem append_cost (h : Data S T) (hl : Strip l) (hk : Strip k)
    (hi : Two T e (l.getLast?.getD default).t (k.head?.getD default).t) :
    W (l ++ k) = W l + j T e + W k := by
  rw [h.jump _ _ _ hi]
  exact cost_join hl.ne hk.ne

theorem reverse_cost (l : Block) : W (flip l) = W l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => exact (cost_single a.rev).trans (cost_single a).symm
    | cons b r =>
      have he : flip (a :: b :: r) = flip (b :: r) ++ [a.rev] := by
        simp only [flip, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      have hn : flip (b :: r) ≠ [] := by simp [flip]
      have hj : (flip (b :: r)).getLast? = some b.rev := by
        simp only [flip, List.getLast?_map, List.getLast?_reverse, List.head?_cons, Option.map_some]
      rw [he, cost_join (k := [a.rev]) hn (by simp), ih, hj, cost_single, cost_cons]
      change W (b :: r) + dist b.t.o a.t.o + a.t.s = _
      rw [dist_comm b.t.o]
      ac_rfl

theorem swap_side (e : Edge) (x : Plane) : side e.swap x = -side e x := by
  simp only [side, Prod.fst_swap, Prod.snd_swap, det, PiLp.sub_apply]
  ring

theorem swap_has (h : p.Has e) : p.Has e.swap := ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem swap_long (h : p.Long e) : p.Long e.swap := by
  refine ⟨swap_has h.1, ?_⟩
  change p.s < dist e.2 e.1
  rw [dist_comm]
  exact h.2

private theorem rev_ok {a : Step} (h : a.OK) : a.rev.OK := by
  have hr : a.rev.short = a.short.swap ∧ a.rev.fixedPt = a.fixedPt := by
    rcases h.move with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp [Step.rev, Step.short, Step.fixedPt, Step.left, hl, hr]
    · simp [Step.rev, Step.short, Step.fixedPt, Step.left, hl, hr.symm]
  refine ⟨h.thin, swap_long h.output, swap_long h.input, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h.move with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inr ⟨hr.symm, hl.symm⟩
    · exact Or.inl ⟨hr.symm, hl.symm⟩
  · rw [hr.1]
    change dist a.short.2 a.short.1 = a.t.s
    rw [dist_comm]
    exact h.small
  · rw [hr.1, hr.2]
    change a.t.verts = {a.short.2, a.short.1, a.fixedPt}
    rw [h.verts, Set.insert_comm]
  · rw [hr.1]
    change 0 < side a.o.swap a.short.1
    rw [swap_side]
    exact neg_pos.mpr h.back
  · rw [hr.1]
    change side a.i.swap a.short.2 < 0
    rw [swap_side]
    exact neg_neg_of_pos h.forward

theorem reverse_strip (hs : Strip l) :
    Strip (flip l) ∧ tris (flip l) = tris l ∧
      entry (flip l) = (exitSide l).swap ∧ exitSide (flip l) = (entry l).swap := by
  have hm : (flip l).map Step.t = (l.map Step.t).reverse := by
    simp [flip, List.map_map, Function.comp_def, Step.rev]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [flip, hs.ne]
  · rw [hm, List.nodup_reverse]
    exact hs.clear
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact rev_ok (hs.steps b (List.mem_reverse.mp hb))
  · rw [flip, List.isChain_map, List.isChain_reverse]
    exact hs.link.imp fun a b hab => congrArg Prod.swap (Eq.symm hab)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [reverse_cost]
    exact hs.cost b (List.mem_reverse.mp hb)
  · unfold tris
    rw [hm]
    ext t
    simp
  · simp [entry, exitSide, flip, List.getLast?_eq_some_getLast hs.ne, Step.rev]
  · simp [exitSide, entry, flip, List.head?_eq_some_head hs.ne, Step.rev]

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

private theorem same_side_has {f : Edge} (he : sameEdge e f) (hf : p.Has f) : p.Has e := by
  rcases he with rfl | rfl
  · exact hf
  · exact swap_has hf

private theorem same_pair {f g : Edge} (hf : sameEdge e f) (hg : sameEdge e g) :
    sameEdge f g := by
  rcases hf with rfl | rfl
  · exact hg
  · rcases hg with h | h
    · exact Or.inr (congrArg Prod.swap h)
    · exact Or.inl (congrArg Prod.swap h)

private theorem third_from_sign {x : Plane} (hx : x ∈ p.verts)
    (hn : side e x ≠ 0) : p.Third e x := by
  refine ⟨hx, fun he => hn ?_, fun he => hn ?_⟩
  · rw [he]
    simp [side, det]
  · rw [he]
    unfold side det
    ring

private theorem match_steps (h : Data S T) {a b : Step} (ha : a.OK) (hb : b.OK)
    (pa : a.t ∈ T) (pb : b.t ∈ T) (hne : a.t ≠ b.t)
    (ea : sameEdge e a.o) (eb : sameEdge e b.i) :
    a.o = b.i ∧ Two T e a.t b.t := by
  refine ⟨?_, pa, pb, hne, same_side_has ea ha.output.1, same_side_has eb hb.input.1⟩
  rcases same_pair ea eb with he | he
  · exact he
  have hi : Two T a.o a.t b.t :=
    ⟨pa, pb, hne, ha.output.1, by rw [he]; exact swap_has hb.input.1⟩
  have hf : side a.o b.short.2 < 0 := by
    rw [he, swap_side]
    exact neg_neg_of_pos hb.forward
  have ta : a.t.Third a.o a.short.1 :=
    third_from_sign (by rw [ha.verts]; simp) ha.back.ne
  have tb : b.t.Third a.o b.short.2 :=
    third_from_sign (by rw [hb.verts]; simp) hf.ne
  exact ((h.mesh.opp _ _ _ hi _ _ ta tb).not_ge
    (mul_pos_of_neg_of_neg ha.back hf).le).elim

theorem matching (h : Data S T) (hl : Strip l) (hk : Strip k)
    (sl : tris l ⊆ T) (sk : tris k ⊆ T) (hd : Disjoint (tris l) (tris k))
    (el : sameEdge e (exitSide l)) (ek : sameEdge e (entry k)) :
    exitSide l = entry k ∧ Two T e (l.getLast?.getD default).t (k.head?.getD default).t := by
  let a := l.getLast?.getD default
  let b := k.head?.getD default
  have ha : a ∈ l := by
    unfold a
    rw [List.getLast?_eq_some_getLast hl.ne]
    exact List.getLast_mem hl.ne
  have hb : b ∈ k := by
    unfold b
    rw [List.head?_eq_some_head hk.ne]
    exact List.head_mem hk.ne
  have pa : a.t ∈ tris l := List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have pb : b.t ∈ tris k := List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have hn : a.t ≠ b.t := fun eq => Finset.disjoint_left.mp hd pa (eq.symm ▸ pb)
  exact match_steps h (hl.steps a ha) (hk.steps b hb) (sl pa) (sk pb) hn el ek

private theorem join_strip (h : Data S T) (hl : Strip l) (hk : Strip k)
    (sl : tris l ⊆ T) (sk : tris k ⊆ T) (hd : Disjoint (tris l) (tris k))
    (el : sameEdge e (exitSide l)) (ek : sameEdge e (entry k))
    (hc : ∀ t ∈ tris l ∪ tris k, W l + j T e + W k ≤ t.b) :
    Strip (l ++ k) ∧ tris (l ++ k) = tris l ∪ tris k := by
  obtain ⟨eq, hi⟩ := matching h hl hk sl sk hd el ek
  have hm : tris (l ++ k) = tris l ∪ tris k := by
    ext t
    simp [tris]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hm⟩
  · simp [hl.ne]
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hl.clear, hk.clear, ?_⟩
    intro p hp q hq hpq
    subst q
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)
  · intro a ha
    exact (List.mem_append.mp ha).elim (hl.steps a) (hk.steps a)
  · refine hl.link.append hk.link ?_
    intro a ha b hb
    rw [exitSide, entry, show l.getLast? = some a from ha, show k.head? = some b from hb] at eq
    exact eq
  · intro a ha
    rw [append_cost h hl hk hi]
    apply hc
    rw [← hm]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)

private theorem same_swap {f : Edge} (he : sameEdge e f) : sameEdge e f.swap := by
  rcases he with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem to_exit (hl : Strip l) (he : terminal l e) :
    ∃ r, Strip r ∧ tris r = tris l ∧ W r = W l ∧ sameEdge e (exitSide r) := by
  rcases he with hi | ho
  · obtain ⟨hs, ht, _, hx⟩ := reverse_strip hl
    exact ⟨flip l, hs, ht, reverse_cost l, hx.symm ▸ same_swap hi⟩
  · exact ⟨l, hl, rfl, rfl, ho⟩

private theorem to_entry (hl : Strip l) (he : terminal l e) :
    ∃ r, Strip r ∧ tris r = tris l ∧ W r = W l ∧ sameEdge e (entry r) := by
  rcases he with hi | ho
  · exact ⟨l, hl, rfl, rfl, hi⟩
  · obtain ⟨hs, ht, hx, _⟩ := reverse_strip hl
    exact ⟨flip l, hs, ht, reverse_cost l, hx.symm ▸ same_swap ho⟩

theorem merge (h : Data S T) (hl : Strip l) (hk : Strip k)
    (sl : tris l ⊆ T) (sk : tris k ⊆ T) (hd : Disjoint (tris l) (tris k))
    (el : terminal l e) (ek : terminal k e)
    (hc : ∀ t ∈ tris l ∪ tris k, W l + j T e + W k ≤ t.b) :
    ∃ m, Strip m ∧ tris m = tris l ∪ tris k := by
  obtain ⟨r, hr, tr, wr, er⟩ := to_exit hl el
  obtain ⟨s, hs, ts, ws, es⟩ := to_entry hk ek
  have hjoin := join_strip h hr hs (by rw [tr]; exact sl) (by rw [ts]; exact sk)
    (by rw [tr, ts]; exact hd) er es (by rw [tr, ts, wr, ws]; exact hc)
  exact ⟨r ++ s, hjoin.1, hjoin.2.trans (by rw [tr, ts])⟩

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

theorem singleton_division (h : Data S T) : ∃ L, Division T L := by
  have single (p : Tri) : ∃ l : Block, tris l = {p} ∧ (p ∈ T → IsBlock l) := by
    by_cases hp : p ∈ T ∧ p.Thin
    · obtain ⟨a, ha, ok⟩ := h.orient p hp.1 hp.2
      refine ⟨[a], by simp [tris, ha], fun _ => Or.inl ⟨by simp, by simp, ?_, ?_, ?_⟩⟩
      · simpa using ok
      · exact List.isChain_singleton a
      · simpa [cost_single] using (show a.t.s ≤ a.t.b from ok.thin)
    · let a : Step := ⟨p, default, default⟩
      exact ⟨[a], by simp [tris, a], fun ht => Or.inr ⟨a, rfl, fun hh => hp ⟨ht, hh⟩⟩⟩
  choose f tf vf using single
  refine ⟨T.image f, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    exact vf p hp
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    rw [tf]
    exact Finset.singleton_subset_iff.mpr hp
  · intro p hp
    exact ⟨f p, Finset.mem_image_of_mem _ hp, by rw [tf]; simp⟩
  · intro l hl k hk hn
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hk
    have hpq : p ≠ q := fun eq => hn (congrArg f eq)
    simp [tf, hpq]

theorem replace_pair (hv : Division T L) (hl : l ∈ L) (hk : k ∈ L) (hn : l ≠ k)
    {m : Block} (hm : Strip m) (he : tris m = tris l ∪ tris k) :
    ∃ U, Division T U ∧ U.card < L.card := by
  let R := (L.erase l).erase k
  have old {r : Block} (hr : r ∈ R) : r ≠ k ∧ r ≠ l ∧ r ∈ L :=
    ⟨(Finset.mem_erase.mp hr).1, Finset.mem_erase.mp (Finset.mem_erase.mp hr).2⟩
  have apart {r : Block} (hr : r ∈ R) : Disjoint (tris m) (tris r) := by
    obtain ⟨hk', hl', hL⟩ := old hr
    rw [he, Finset.disjoint_union_left]
    exact ⟨hv.apart l hl r hL hl'.symm, hv.apart k hk r hL hk'.symm⟩
  refine ⟨insert m R, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Or.inl hm
    · exact hv.valid r (old hr').2.2
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · rw [he]
      exact Finset.union_subset (hv.sub l hl) (hv.sub k hk)
    · exact hv.sub r (old hr').2.2
  · intro p hp
    obtain ⟨r, hr, hpr⟩ := hv.cover p hp
    by_cases hrl : r = l
    · subst r
      exact ⟨m, Finset.mem_insert_self _ _, by rw [he]; exact Finset.mem_union_left _ hpr⟩
    by_cases hrk : r = k
    · subst r
      exact ⟨m, Finset.mem_insert_self _ _, by rw [he]; exact Finset.mem_union_right _ hpr⟩
    have hR : r ∈ R := Finset.mem_erase.mpr ⟨hrk, Finset.mem_erase.mpr ⟨hrl, hr⟩⟩
    exact ⟨r, Finset.mem_insert_of_mem hR, hpr⟩
  · intro r hr s hs hrs
    rcases Finset.mem_insert.mp hr with er | hr' <;> rcases Finset.mem_insert.mp hs with es | hs'
    · exact (hrs (er.trans es.symm)).elim
    · rw [er]
      exact apart hs'
    · rw [es]
      exact (apart hr').symm
    · exact hv.apart r (old hr').2.2 s (old hs').2.2 hrs
  · have hk' : k ∈ L.erase l := Finset.mem_erase.mpr ⟨hn.symm, hk⟩
    exact (Finset.card_insert_le m R).trans_lt
      ((Finset.card_erase_add_one hk').trans_lt (Finset.card_erase_lt_of_mem hl))

theorem pack (h : Data S T) : ∃ L, Packed T L := by
  have ex : ∃ n : ℕ, ∃ L, Division T L ∧ L.card = n := by
    obtain ⟨L, hv⟩ := singleton_division h
    exact ⟨L.card, L, hv, rfl⟩
  obtain ⟨L, hv, hc⟩ := Nat.find_spec ex
  refine ⟨L, hv, ?_⟩
  intro l hl k hk hn sl sk e el ek
  by_contra hfail
  have hcost : ∀ t ∈ tris l ∪ tris k, W l + j T e + W k ≤ t.b :=
    fun t ht => le_of_not_gt fun hlt => hfail ⟨t, ht, hlt⟩
  obtain ⟨m, hm, he⟩ := merge h sl sk (hv.sub l hl) (hv.sub k hk)
    (hv.apart l hl k hk hn) el ek hcost
  obtain ⟨U, hu, hlt⟩ := replace_pair hv hl hk hn hm he
  exact Nat.find_min ex (hlt.trans_eq hc) ⟨U, hu, rfl⟩

/- A block meeting K inherits the empty-disk bound of just one member. -/
theorem propagate (h : Data S T) (hb : IsBlock l) (ht : tris l ⊆ T)
    (hp : p ∈ tris l) (hM : 1 ≤ M) (ho : ‖p.o‖ ≤ M) (hr : p.R ≤ M) :
    ∀ q ∈ tris l, BoundedTri (10 * M) q := by
  intro q hq
  have mp := h.metrics p (ht hp)
  have sp := h.mesh.sound p (ht hp)
  have sq := h.mesh.sound q (ht hq)
  have close : dist p.o q.o ≤ M := by
    rcases hb with hs | ⟨a, rfl, _⟩
    · obtain ⟨a, ha, ea⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      have hd := (travel hs a ha b hb).1.trans (hs.cost a ha)
      rw [ea, eb] at hd
      linarith only [hd, mp.budget, mp.diam, hr, hM]
    · simp [tris] at hp hq
      rw [hp, hq, dist_self]
      linarith only [hM]
  have center : ‖q.o‖ ≤ 2 * M := by
    have ht := dist_triangle 0 p.o q.o
    rw [dist_zero_left, dist_zero_left] at ht
    linarith only [ht, ho, close]
  -- An arbitrary site of p bounds the empty radius of q.
  have radius : q.R ≤ 2 * M := by
    have hv : p.p ∈ p.verts := by simp [Tri.verts]
    have hrq := (sq.empty p.p (sp.sites hv)).trans (dist_triangle _ p.o _)
    rw [sp.circle _ hv] at hrq
    linarith only [hrq, hr, close]
  refine ⟨by linarith only [center, hM], by linarith only [radius, hM], ?_⟩
  intro x hx
  rw [Metric.mem_closedBall]
  have hdist := dist_triangle x q.o 0
  rw [dist_zero_right q.o] at hdist
  linarith only [hdist, (h.metrics q (ht hq)).within x hx, center, radius, hM]

theorem bounded {s : ℕ → Finset Plane} {t : ℕ → Finset Tri} {u : ℕ → Finset Block}
    (h : ∀ n, Data (s n) (t n)) (hv : ∀ n, Division (t n) (u n))
    (hb : LocalBounds s) : LocalBlocks u := by
  intro K hc
  obtain ⟨r, hK⟩ := hc.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨B, hB⟩ := hb r
  have hm : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  refine ⟨10 * max 1 B, by linarith only [hm], ?_⟩
  filter_upwards [hB] with n hn
  intro l hl hmeet
  obtain ⟨x, hx, hxK⟩ := hmeet
  obtain ⟨p, hp, hxp⟩ := hx
  have ht := (hv n).sub l hl
  have hd := (h n).metrics p (ht hp)
  have hs := (h n).mesh.sound p (ht hp)
  obtain ⟨ho, hr⟩ := hn.2 p.o p.R hs.empty
    ⟨x, Metric.mem_closedBall.mpr (hd.within x hxp), hK hxK⟩
  exact propagate (h n) ((hv n).valid l hl) ht hp hm
    (ho.trans (le_max_right _ _)) (hr.trans (le_max_right _ _))

end E
end CC
end

end

section
open Set OMA.S_mo_510489

namespace CC.H

/-- A real control function bounds the length by telescoping on each partition. -/
private theorem length_of_control (γ : Curve) (f : ℝ → ℝ) (ℓ : ℝ)
    (hd : ∀ s t, s ≤ t → dist (γ s) (γ t) ≤ f t - f s)
    (hf : f 1 - f 0 ≤ ℓ) : LengthLE γ ℓ := by
  intro n t ht h0 h1
  calc
    _ ≤ ∑ i : Fin n, (f (t i.succ) - f (t i.castSucc)) :=
      Finset.sum_le_sum fun i _ => hd _ _ (ht i.castSucc_lt_succ).le
    _ = f 1 - f 0 := by
      have h := (Fin.sum_univ_succ (fun i => f (t i))).symm.trans
        (Fin.sum_univ_castSucc (fun i => f (t i)))
      rw [h0, h1] at h
      rw [Finset.sum_sub_distrib]
      linarith only [h]
    _ ≤ ℓ := hf

/-- Prepend one edge. Only one summand of the new curve moves at a time. -/
private theorem prepend_edge {V : Set Plane} {x z y : Plane} (he : segment ℝ x z ⊆ V)
    {γ : Curve} {f : ℝ → ℝ} (hc : Continuous γ) (hm : MapsTo γ interval V)
    (h0 : γ 0 = z) (h1 : γ 1 = y)
    (hd : ∀ s t, s ≤ t → dist (γ s) (γ t) ≤ f t - f s) :
    ∃ (δ : Curve) (g : ℝ → ℝ), Continuous δ ∧ MapsTo δ interval V ∧ δ 0 = x ∧ δ 1 = y ∧
      (∀ s t, s ≤ t → dist (δ s) (δ t) ≤ g t - g s) ∧
      g 1 - g 0 = dist x z + (f 1 - f 0) := by
  let a : ℝ → ℝ := fun t => min (2 * t) 1
  let b : ℝ → ℝ := fun t => max (2 * t - 1) 0
  let p : Curve := AffineMap.lineMap x z
  have hp : Continuous p := (lipschitzWith_lineMap x z).continuous
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  refine ⟨fun t => p (a t) - z + γ (b t), fun t => a t * dist x z + f (b t),
    ((hp.comp ha).sub continuous_const).add (hc.comp hb), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change p (a t) - z + γ (b t) ∈ V
    change 0 ≤ t ∧ t ≤ 1 at ht
    rcases le_total (2 * t) 1 with h | h
    · have hb0 : b t = 0 := max_eq_right (sub_nonpos.mpr h)
      rw [hb0, h0, sub_add_cancel]
      exact he (lineMap_mem_segment ℝ x z (show a t ∈ Icc (0 : ℝ) 1 from
        ⟨le_min (mul_nonneg (by norm_num) ht.1) zero_le_one, min_le_right _ _⟩))
    · have ha1 : a t = 1 := min_eq_right h
      have hp1 : p 1 = z := AffineMap.lineMap_apply_one _ _
      rw [ha1, hp1, sub_self, zero_add]
      have hbt : b t ∈ interval :=
        ⟨le_max_right _ _, max_le (show 2 * t - 1 ≤ 1 by linarith [ht.2]) zero_le_one⟩
      exact hm hbt
  · norm_num [p, a, b, h0]
  · norm_num [p, a, b, h1]
  · intro s t hst
    have hmul := mul_le_mul_of_nonneg_left hst (show (0 : ℝ) ≤ 2 by norm_num)
    have ha' : a s ≤ a t := min_le_min_right _ hmul
    have hb' : b s ≤ b t := max_le_max_right _ (sub_le_sub_right hmul 1)
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_sub_right, show dist (p (a s)) (p (a t)) = (a t - a s) * dist x z by
      rw [show p = (AffineMap.lineMap x z : ℝ → Plane) from rfl,
        dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha'), neg_sub]]
    linarith only [hd _ _ hb']
  · norm_num [a, b]
    ring

private theorem walk_control (V : Set Plane) (l : List Plane) (x y : Plane)
    (hc : l.head? = some x) (hy : l.getLast? = some y)
    (hV : l.IsChain (fun a b => segment ℝ a b ⊆ V)) (hx : x ∈ V) :
    ∃ (γ : Curve) (f : ℝ → ℝ), Continuous γ ∧ MapsTo γ interval V ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ s t, s ≤ t → dist (γ s) (γ t) ≤ f t - f s) ∧
      f 1 - f 0 = (l.zipWith dist l.tail).sum := by
  induction l generalizing x with
  | nil => simp at hc
  | cons a l ih =>
    have ha : a = x := Option.some.inj hc
    subst a
    cases l with
    | nil =>
      have he : x = y := Option.some.inj hy
      exact ⟨fun _ => x, fun _ => 0, continuous_const, fun _ _ => hx, rfl, he,
        fun _ _ _ => by simp, by simp⟩
    | cons z l =>
      rw [List.getLast?_cons_cons] at hy
      obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp hV
      obtain ⟨γ, f, hg, hm, h0, h1, hd, hf⟩ :=
        ih z rfl hy ht (he (right_mem_segment ℝ x z))
      obtain ⟨δ, g, hg', hm', h0', h1', hd', hf'⟩ := prepend_edge he hg hm h0 h1 hd
      refine ⟨δ, g, hg', hm', h0', h1', hd', ?_⟩
      rw [hf', hf]
      rfl

/-- Polygonal walks give paths with the summed length. -/
theorem walk_path (V : Set Plane) (l : List Plane) (x y : Plane) (ℓ : ℝ)
    (hc : l.head? = some x) (hy : l.getLast? = some y)
    (hV : l.IsChain (fun a b => segment ℝ a b ⊆ V)) (hx : x ∈ V)
    (hl : (l.zipWith dist l.tail).sum ≤ ℓ) : ∃ γ : Curve, IsPath V x y γ ∧ LengthLE γ ℓ := by
  obtain ⟨γ, f, hg, hm, h0, h1, hd, hf⟩ := walk_control V l x y hc hy hV hx
  exact ⟨γ, ⟨hg.continuousOn, hm, h0, h1⟩, length_of_control γ f ℓ hd (hf.le.trans hl)⟩

end CC.H

end

section
open Set OMA.S_mo_510489

namespace CC.H

private theorem length_comp_nine {f : Plane → Plane} (hf : LipschitzWith 9 f)
    {γ : Curve} {b ℓ : ℝ} (hγ : LengthLE γ b) (hb : 9 * b ≤ ℓ) :
    LengthLE (f ∘ γ) ℓ := by
  intro n t ht h0 h1
  calc
    _ ≤ ∑ i : Fin n, 9 * dist (γ (t i.castSucc)) (γ (t i.succ)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Function.comp_apply, NNReal.coe_ofNat] using
        hf.dist_le_mul (γ (t i.castSucc)) (γ (t i.succ))
    _ ≤ 9 * b := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hγ n t ht h0 h1) (by norm_num)
    _ ≤ ℓ := hb

private theorem pull_components (T : Plane ≃ₜ Plane)
    (hT : LipschitzWith 9 T) (hS : LipschitzWith 9 T.symm)
    {V : Set Plane} (hV : ComponentsQuasiconvex V 2) :
    ComponentsQuasiconvex (T ⁻¹' V) 162 := by
  rintro x hx y hy ⟨γ, hc, hm, h0, h1⟩ ε hε
  have hp : IsPath V (T x) (T y) (T ∘ γ) :=
    ⟨T.continuous.comp_continuousOn hc, fun _ ht => hm ht, congrArg T h0, congrArg T h1⟩
  obtain ⟨δ, ⟨hd, hv, hx', hy'⟩, hl⟩ := hV (T x) hx (T y) hy ⟨_, hp⟩ (ε / 9) (by positivity)
  refine ⟨T.symm ∘ δ, ⟨T.symm.continuous.comp_continuousOn hd, ?_, ?_, ?_⟩,
    length_comp_nine hS hl ?_⟩
  · intro t ht
    change T (T.symm (δ t)) ∈ V
    rw [T.apply_symm_apply]
    exact hv ht
  · exact (congrArg T.symm hx').trans (T.symm_apply_apply x)
  · exact (congrArg T.symm hy').trans (T.symm_apply_apply y)
  · have hxy : dist (T x) (T y) ≤ 9 * dist x y := by
      simpa only [NNReal.coe_ofNat] using hT.dist_le_mul x y
    linarith only [hxy]

private noncomputable def pull_cut (T : Plane ≃ₜ Plane) (e : Plane × Plane) : Curve :=
  T.symm ∘ (AffineMap.lineMap e.1 e.2 : ℝ → Plane)

private theorem pull_cut_image (T : Plane ≃ₜ Plane) (e : Plane × Plane) :
    pull_cut T e '' Ioo 0 1 = T ⁻¹' openSegment ℝ e.1 e.2 := by
  rw [pull_cut, Set.image_comp, T.image_symm, openSegment_eq_image_lineMap]

private theorem pull_crosscut (T : Plane ≃ₜ Plane) (U : Set Plane) (e : Plane × Plane)
    (hne : e.1 ≠ e.2) (ha : e.1 ∈ (T '' U)ᶜ) (hb : e.2 ∈ (T '' U)ᶜ)
    (hs : openSegment ℝ e.1 e.2 ⊆ T '' U) : IsCrosscut U (pull_cut T e) := by
  have hcl : segment ℝ e.1 e.2 ⊆ closure (T '' U) :=
    segment_subset_closure_openSegment.trans (closure_mono hs)
  have hend : ∀ z ∈ segment ℝ e.1 e.2, z ∈ (T '' U)ᶜ → T.symm z ∈ frontier U := by
    intro z hz hout
    change z ∈ T.symm ⁻¹' frontier U
    rw [T.preimage_symm, T.image_frontier, frontier_eq_closure_inter_closure]
    exact ⟨hcl hz, subset_closure hout⟩
  have hc : Continuous (AffineMap.lineMap e.1 e.2 : ℝ → Plane) :=
    (lipschitzWith_lineMap e.1 e.2).continuous
  refine ⟨(T.symm.continuous.comp hc).continuousOn,
    (T.symm.injective.comp (AffineMap.lineMap_injective ℝ hne)).injOn, ?_, ?_, ?_⟩
  · simpa only [pull_cut, Function.comp_apply, AffineMap.lineMap_apply_zero] using
      hend _ (left_mem_segment ℝ e.1 e.2) ha
  · simpa only [pull_cut, Function.comp_apply, AffineMap.lineMap_apply_one] using
      hend _ (right_mem_segment ℝ e.1 e.2) hb
  · rw [mapsTo_iff_image_subset, pull_cut_image]
    exact (Set.preimage_mono hs).trans (T.preimage_image U).subset

private theorem pull_remainder (T : Plane ≃ₜ Plane) (U : Set Plane) (E : Set (Plane × Plane)) :
    remainder U (pull_cut T '' E) = T ⁻¹' ((T '' U) \ opens E) := by
  rw [remainder, Set.biUnion_image, preimage_sdiff, T.preimage_image, opens]
  simp only [pull_cut_image, preimage_iUnion]

theorem final (unbounded_compl : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U → U ≠ univ →
      ∀ M : ℝ, ∃ p ∉ U, M < ‖p‖)
    (twist : ∀ G : Set Plane, (∀ M : ℝ, ∃ p ∈ G, M < ‖p‖) →
      ∃ T : Plane ≃ₜ Plane, LipschitzWith 9 T ∧ LipschitzWith 9 T.symm ∧ FourRays (T '' G))
    (core : ∀ F : Set Plane, IsClosed F → FourRays F → Core F) : CrosscutDecomposition := by
  refine ⟨162, by norm_num, ?_⟩
  intro U hU hs
  by_cases h : U = univ
  · subst U
    refine ⟨∅, countable_empty, by simp, by simp, ?_⟩
    rw [show remainder univ ∅ = univ by simp [remainder]]
    refine ⟨isOpen_univ, ?_⟩
    intro x hx y _ _ ε hε
    refine walk_path univ [x, y] x y _ rfl rfl ?_ hx ?_
    · simp [List.isChain_cons_cons]
    · change dist x y + 0 ≤ 162 * dist x y + ε
      linarith [show 0 ≤ dist x y from dist_nonneg]
  obtain ⟨T, hT, hS, h4⟩ := twist Uᶜ (unbounded_compl U hU hs h)
  have hc := core (T '' Uᶜ) (T.isClosed_image.mpr hU.isClosed_compl) h4
  rw [T.image_compl, Core, compl_compl] at hc
  obtain ⟨E, hE, he, hd, ho, hq⟩ := hc
  refine ⟨pull_cut T '' E, hE.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨e, hem, rfl⟩
    obtain ⟨hne, ha, hb, hseg⟩ := he e hem
    exact pull_crosscut T U e hne ha hb hseg
  · rintro _ ⟨e, hem, rfl⟩ _ ⟨d, hdm, rfl⟩ hne
    rw [pull_cut_image, pull_cut_image]
    exact (hd e hem d hdm (fun h' => hne (congrArg (pull_cut T) h'))).preimage T
  · rw [pull_remainder]
    exact ⟨ho.preimage T.continuous, pull_components T hT hS hq⟩

end CC.H

end

section
open Set Filter Topology OMA.S_mo_510489
noncomputable section
namespace CC.K
variable {x y z : Plane} {P V : Set Plane} {b : ℝ}

def tube (P : Set Plane) (r : ℝ) : Set Plane := {p | Metric.ball p r ⊆ P}
def shrink (z : Plane) (a : ℝ) (x : Plane) := (1-a) • x + a • z

/-- Prepend a walk to a chain that starts at its last vertex. -/
private theorem prepend_walk (h : Walk P x y b) :
    ∀ w : List Plane, (y :: w).IsChain (fun s t => segment ℝ s t ⊆ P) →
      ∃ v : List Plane, (x :: v).getLast? = (y :: w).getLast? ∧
        (x :: v).IsChain (fun s t => segment ℝ s t ⊆ P) ∧ x ∈ P ∧
        ((x :: v).zipWith dist v).sum ≤ b + ((y :: w).zipWith dist w).sum := by
  induction h with
  | @line x y h =>
    intro w hw
    exact ⟨y :: w, List.getLast?_cons_cons, List.isChain_cons_cons.mpr ⟨h,hw⟩,
      h (left_mem_segment ℝ x y), le_rfl⟩
  | join _ _ ih₁ ih₂ =>
    intro w hw
    obtain ⟨u,hu,huc,_,hu'⟩ := ih₂ w hw
    obtain ⟨v,hv,hvc,hx,hv'⟩ := ih₁ u huc
    exact ⟨v,hv.trans hu,hvc,hx,hv'.trans (by rw [add_assoc]; exact add_le_add_right hu' _)⟩
  | weaken _ h ih =>
    intro w hw
    obtain ⟨v,hv,hvc,hx,hv'⟩ := ih w hw
    exact ⟨v,hv,hvc,hx,hv'.trans (add_le_add_left h _)⟩

theorem realize (h : Walk P x y b) :
    ∃ w : List Plane, w.head? = some x ∧ w.getLast? = some y ∧
      w.IsChain (fun s t => segment ℝ s t ⊆ P) ∧ x ∈ P ∧ (w.zipWith dist w.tail).sum ≤ b := by
  obtain ⟨v,hv,hvc,hx,hl⟩ := prepend_walk h [] (by simp)
  exact ⟨x :: v,rfl,hv,hvc,hx,by simpa using hl⟩

theorem walk_mono (hi : P ⊆ V) (h : Walk P x y b) : Walk V x y b := by
  induction h with
  | line hs => exact .line (hs.trans hi)
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂
  | weaken _ h ih => exact .weaken ih h

end CC.K
end

end

section
open Set Filter Topology OMA.S_mo_510489
noncomputable section
namespace CC.K
variable {l : Block} {x y z : Plane} {P V : Set Plane} {r a b M ε : ℝ}

private theorem shrink_mem (x z : Plane) (ha : 0 < a) (ha' : a < 1) :
    shrink z a x ∈ segment ℝ z x :=
  ⟨a,1-a,ha.le,sub_nonneg.mpr ha'.le,by ring,add_comm _ _⟩

theorem moved (hp : x ∈ P) (hk : Metric.ball z (r/20) ⊆ Kernel P)
    (ha : 0 < a) (ha' : a < 1) :
    shrink z a x ∈ tube P (a*r/20) := by
  intro w hw
  let v := a⁻¹ • (w - shrink z a x)
  have hv : a • v = w - shrink z a x := smul_inv_smul₀ ha.ne' _
  have hz : z + v ∈ Metric.ball z (r/20) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    apply (mul_lt_mul_iff_right₀ ha).mp
    calc
      a * ‖v‖ = ‖a • v‖ := by rw [norm_smul a v, Real.norm_of_nonneg ha.le]
      _ = dist w (shrink z a x) := by rw [hv, dist_eq_norm]
      _ < a*r/20 := hw
      _ = _ := by ring
  have he : shrink (z + v) a x = w := by
    rw [shrink, smul_add, ← add_assoc, hv]
    change shrink z a x + (w - shrink z a x) = w
    abel
  exact he ▸ hk hz x hp (shrink_mem x (z + v) ha ha')

theorem pushed (h : Walk P x y b) (hk : Metric.ball z (r/20) ⊆ Kernel P)
    (ha : 0 < a) (ha' : a < 1) :
    Walk (tube P (a*r/20)) (shrink z a x) (shrink z a y) ((1-a)*b) := by
  have hn := sub_nonneg.mpr ha'.le
  induction h with
  | @line x y h =>
    have hd : dist (shrink z a x) (shrink z a y) = (1-a)*dist x y := by
      rw [shrink, shrink, dist_add_right, dist_smul₀, Real.norm_of_nonneg hn]
    rw [← hd]
    apply Walk.line
    rintro _ ⟨c,d,hc,hd',hcd,rfl⟩
    have hp := h (show c • x + d • y ∈ segment ℝ x y from ⟨c,d,hc,hd',hcd,rfl⟩)
    have he : c • shrink z a x + d • shrink z a y = shrink z a (c • x + d • y) := by
      rw [show d = 1 - c by linarith only [hcd]]
      unfold shrink
      module
    rw [he]
    exact moved hp hk ha ha'
  | join _ _ ih₁ ih₂ =>
    rw [mul_add]
    exact ih₁.join ih₂
  | weaken _ h ih => exact ih.weaken (mul_le_mul_of_nonneg_left h hn)

theorem connector (hx : Metric.ball x r ⊆ P) (hk : Metric.ball z (r/20) ⊆ Kernel P)
    (hr : 0 < r) (ha : 0 < a) (ha' : a < 1) :
    segment ℝ x (shrink z a x) ⊆ tube P (a*r/20) ∧
      dist x (shrink z a x) = a * dist x z := by
  constructor
  · intro p hp w hw
    let v := w - p
    have hv : ‖v‖ < r/20 := by
      change dist w p < a*r/20 at hw
      rw [dist_eq_norm] at hw
      exact hw.trans (by linarith only [mul_lt_mul_of_pos_right ha' hr])
    have hx' : v + x ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      linarith only [hv,hr]
    have hz' : v + z ∈ Metric.ball z (r/20) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact hv
    have hw' := (mem_segment_translate ℝ v).mpr hp
    rw [show v + p = w from sub_add_cancel _ _,
        show v + shrink z a x = shrink (v + z) a (v + x) by unfold shrink; module] at hw'
    apply hk hz' _ (hx hx')
    exact (convex_segment (v + z) (v + x) (𝕜 := ℝ)).segment_subset
      (right_mem_segment ℝ _ _) (shrink_mem _ _ ha ha') hw'
  · rw [dist_eq_norm, show x - shrink z a x = a • (x - z) by unfold shrink; module,
      norm_smul, Real.norm_of_nonneg ha.le, dist_eq_norm]

theorem clearance (h : Walk P x y b) (hk : Metric.ball z (r/20) ⊆ Kernel P)
    (hx : Metric.ball x r ⊆ P) (hy : Metric.ball y r ⊆ P)
    (hr : 0 < r) (ha : 0 < a) (ha' : a < 1) :
    Walk (tube P (a*r/20)) x y ((1-a)*b + a*(dist x z + dist y z)) := by
  obtain ⟨hs,ds⟩ := connector hx hk hr ha ha'
  obtain ⟨ht,dt⟩ := connector hy hk hr ha ha'
  rw [segment_symm] at ht
  apply ((Walk.line hs).join ((pushed h hk ha ha').join (Walk.line ht))).weaken
  rw [ds, dist_comm (shrink z a y), dt]
  exact le_of_eq (by ring)

theorem protected_walk (hg : Good l) (hb : body l ⊆ Metric.closedBall 0 M)
    (hx : Metric.ball x r ⊆ interior (body l)) (hy : Metric.ball y r ⊆ interior (body l))
    (hr : 0 < r) (ha : 0 < a) (ha' : a < 1) (he : 4*M*a < ε) :
    Walk (tube (body l) (a*r/20)) x y (2 * dist x y + ε) := by
  have hx' := hx (Metric.mem_ball_self hr)
  have hy' := hy (Metric.mem_ball_self hr)
  obtain ⟨z,hz⟩ := hg.room x r hr (hx.trans interior_subset)
  have hzp : z ∈ body l :=
    hz (Metric.mem_ball_self (by positivity)) x (interior_subset hx') (left_mem_segment ℝ z x)
  have bound (p : Plane) (hp : p ∈ interior (body l)) : dist p z ≤ M + M := by
    refine (dist_triangle p 0 z).trans (add_le_add (hb (interior_subset hp)) ?_)
    rw [dist_comm]
    exact hb hzp
  apply (clearance (hg.short x hx' y hy') hz (hx.trans interior_subset)
    (hy.trans interior_subset) hr ha ha').weaken
  linarith only [he, mul_le_mul_of_nonneg_left (add_le_add (bound x hx') (bound y hy')) ha.le,
    mul_nonneg ha.le (dist_nonneg (x := x) (y := y))]

theorem tube_subset {D : Set Plane} (hr : 0 < r) (hb : P ⊆ Metric.closedBall 0 M)
    (hd : Disjoint (interior P) D)
    (hn : ∀ z ∈ Metric.closedBall (0 : Plane) M, z ∉ V → ∃ w ∈ D, dist z w < r) :
    tube P r ⊆ V := by
  intro z hz
  by_contra h
  obtain ⟨w,hw,hzw⟩ := hn z (hb (hz (Metric.mem_ball_self hr))) h
  exact Set.disjoint_left.mp hd (interior_maximal hz Metric.isOpen_ball
    (Metric.mem_ball.mpr ((dist_comm w z).trans_lt hzw))) hw

end CC.K
end

end

section
open Set Filter Topology OMA.S_mo_510489
noncomputable section
namespace CC.K
variable {x y : Plane} {P V : Set Plane} {M ε : ℝ}

theorem thicken (ho : IsOpen V) (hx : x ∈ V) (hy : y ∈ V)
    (hp : ∃ γ : Curve, IsPath V x y γ) :
    ∃ (P : Set Plane) (r : ℝ), IsCompact P ∧ IsPreconnected P ∧ P ⊆ V ∧
      0 < r ∧ Metric.ball x r ⊆ P ∧ Metric.ball y r ⊆ P := by
  obtain ⟨γ,hγ,hm,h0,h1⟩ := hp
  obtain ⟨s,hs,hxs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨t,ht,hyt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hy)
  have hxγ : x ∈ γ '' interval := ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩
  have hyγ : y ∈ γ '' interval := ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩
  have hc : IsCompact interval := isCompact_Icc
  have hi : IsPreconnected interval := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPreconnected
  refine ⟨γ '' interval ∪ Metric.closedBall x s ∪ Metric.closedBall y t, min s t,
    ((hc.image_of_continuousOn hγ).union (isCompact_closedBall x s)).union
      (isCompact_closedBall y t), ?_, union_subset (union_subset hm.image_subset hxs) hyt,
    lt_min hs ht, ?_, ?_⟩
  · have hx' := (hi.image γ hγ).union x hxγ (Metric.mem_closedBall_self hs.le)
      (convex_closedBall x s).isPreconnected
    exact hx'.union y (Or.inl hyγ) (Metric.mem_closedBall_self ht.le)
      (convex_closedBall y t).isPreconnected
  · exact fun _ h => Or.inl (Or.inr (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (min_le_left _ _) h)))
  · exact fun _ h => Or.inr (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (min_le_right _ _) h))

theorem inside {s : ℕ → Finset Plane} {ts : ℕ → Finset Tri}
    (hm : ∀ n, Mesh (s n) (ts n)) (hb : LocalBounds s) (hc : IsCompact P) :
    ∀ᶠ n in atTop, P ⊆ region (ts n) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨_,h⟩ := hb R
  filter_upwards [h] with n hn
  rw [(hm n).cover]
  exact (hR.trans hn.1).trans interior_subset

theorem ratio (hm : 1 ≤ M) (he : 0 < ε) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 4*M*a < ε := by
  have h : 0 < 4*M := mul_pos (by norm_num) (zero_lt_one.trans_le hm)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min zero_lt_one (div_pos he h))
  exact ⟨a,ha,ha'.trans_le (min_le_left _ _),
    (lt_div_iff₀' h).mp (ha'.trans_le (min_le_right _ _))⟩

end CC.K
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.K

variable {S : Finset Plane} {T A : Finset Tri} {L : Finset Block} {t p q : Tri} {e : Edge}
  {l k : Block} {x y z u : Plane} {P V : Set Plane} {r a b M ε : ℝ}

theorem edge_data (hm : Mesh S T) (ht : t ∈ T) (he : t.Has e) (hu : t.Third e u) :
    side e u ≠ 0 ∧ t.verts = {e.1,e.2,u} := by
  obtain ⟨v,_,hd,hv⟩ := hm.third t ht e he
  have h := hu.1
  rw [hv, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at h
  have huv := (h.resolve_left hu.2.1).resolve_left hu.2.2
  rw [huv]
  exact ⟨hd,hv⟩

/-- A supporting inequality is tight only on the corresponding closed edge. -/
theorem edge_bound (hm : Mesh S T) (ht : t ∈ T) (he : t.Has e) (hu : t.Third e u)
    (hx : x ∈ t.face) :
    0 ≤ side e u * side e x ∧ (side e u * side e x = 0 → x ∈ cut e) := by
  obtain ⟨hd,hv⟩ := edge_data hm ht he hu
  rw [cut, ← convexHull_pair]
  refine Q.face_bound (A := t.verts) (f := fun z => side e u * side e z) ?_ ?_ hx
  · intro y z r s hrs
    have h : side e (r • y + s • z) = r * side e y + s * side e z :=
      Q.turn_mix _ _ _ _ _ _ hrs
    rw [h, mul_add, mul_left_comm (side e u) r, mul_left_comm (side e u) s]
  · intro y hy
    rw [hv, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · simp [show side e e.1 = 0 from Q.turn_left _ _]
    · simp [show side e e.2 = 0 from Q.turn_right _ _]
    · exact ⟨mul_self_nonneg _, fun h => (mul_ne_zero hd hd h).elim⟩

theorem triangle_test (hm : Mesh S T) (ht : t ∈ T) (he : t.Has e) (hu : t.Third e u) :
    x ∈ t.face ↔ 0 ≤ side e u * side e x ∧
      0 ≤ side (e.2,u) e.1 * side (e.2,u) x ∧ 0 ≤ side (u,e.1) e.2 * side (u,e.1) x := by
  constructor
  · intro hx
    exact ⟨(edge_bound hm ht he hu hx).1,
      (edge_bound hm ht (e := (e.2,u)) ⟨he.2.1,hu.1,hu.2.2.symm⟩
        (u := e.1) ⟨he.1,he.2.2,hu.2.1.symm⟩ hx).1,
      (edge_bound hm ht (e := (u,e.1)) ⟨hu.1,he.1,hu.2.1⟩
        (u := e.2) ⟨he.2.1,hu.2.2.symm,he.2.2.symm⟩ hx).1⟩
  · rintro ⟨hc,ha,hb⟩
    obtain ⟨hd,hv⟩ := edge_data hm ht he hu
    have h₁ : side (e.2,u) e.1 = side e u := Q.turn_cycle _ _ _
    have h₂ : side (u,e.1) e.2 = side (e.2,u) e.1 := Q.turn_cycle _ _ _
    rw [h₂,h₁] at hb
    rw [h₁] at ha
    rw [Tri.face,hv]
    exact Q.tri_mem_of_sign hd ha hb hc

private theorem near_pos (e : Edge) (u : Plane) (h : 0 < side e u * side e x) :
    ∀ᶠ y in 𝓝 x, 0 < side e u * side e y := by
  have hc : Continuous (fun y => side e u * side e y) := by
    unfold side det
    fun_prop
  exact (isOpen_lt continuous_const hc).mem_nhds h

theorem half (hm : Mesh S T) (ht : t ∈ T) (he : t.Has e) (hu : t.Third e u)
    (hx : x ∈ slit e) : ∀ᶠ y in 𝓝 x, y ∈ t.face ↔ 0 ≤ side e u * side e y := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hx
  have hd : Q.turn e.1 e.2 u ≠ 0 := (edge_data hm ht he hu).1
  have h₁ : 0 < Q.turn e.2 u e.1 * Q.turn e.2 u (r • e.1 + s • e.2) := by
    rw [Q.turn_mix _ _ _ _ _ _ hrs, Q.turn_left, mul_zero, add_zero,
      mul_left_comm, Q.turn_cycle e.1 e.2 u]
    exact mul_pos hr (mul_self_pos.mpr hd)
  have h₂ : 0 < Q.turn u e.1 e.2 * Q.turn u e.1 (r • e.1 + s • e.2) := by
    rw [Q.turn_mix _ _ _ _ _ _ hrs, Q.turn_right, mul_zero, zero_add,
      mul_left_comm, Q.turn_cycle e.2 u e.1, Q.turn_cycle e.1 e.2 u]
    exact mul_pos hs (mul_self_pos.mpr hd)
  filter_upwards [near_pos (e.2,u) e.1 h₁, near_pos (u,e.1) e.2 h₂] with y ha hb
  rw [triangle_test hm ht he hu]
  exact ⟨And.left, fun h => ⟨h,ha.le,hb.le⟩⟩

theorem basic_side (hs : t.Sound S) : t.Has (t.p,t.q) ∧ t.Third (t.p,t.q) t.r := by
  have hd := hs.nondeg
  have hn : t.p ≠ t.q ∧ t.r ≠ t.p ∧ t.r ≠ t.q := by
    refine ⟨fun h => hd ?_, fun h => hd ?_, fun h => hd ?_⟩ <;> simp [h,det,mul_comm]
  exact ⟨⟨by simp [Tri.verts], by simp [Tri.verts], hn.1⟩,
    ⟨by simp [Tri.verts], hn.2.1, hn.2.2⟩⟩

theorem triangle_front (hm : Mesh S T) (ht : t ∈ T) (hx : x ∈ frontier t.face) :
    x ∈ t.verts ∨ ∃ e, t.Has e ∧ x ∈ slit e := by
  have hcl : IsClosed t.face := (show t.verts.Finite by simp [Tri.verts]).isClosed_convexHull ℝ
  have hmem : x ∈ t.face := hcl.closure_eq ▸ hx.1
  by_contra hn
  have pos (e : Edge) (he : t.Has e) (u : Plane) (hu : t.Third e u) :
      ∀ᶠ y in 𝓝 x, 0 < side e u * side e y := by
    apply near_pos
    obtain ⟨hs,hz⟩ := edge_bound hm ht he hu hmem
    refine hs.lt_of_ne fun h => hn ?_
    have hc := hz h.symm
    rw [cut, ← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff] at hc
    rcases hc with rfl | rfl | hi
    · exact Or.inl he.1
    · exact Or.inl he.2.1
    · exact Or.inr ⟨e,he,hi⟩
  obtain ⟨he,hu⟩ := basic_side (hm.sound t ht)
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [pos _ he _ hu,
    pos (t.q,t.r) ⟨he.2.1,hu.1,hu.2.2.symm⟩ t.p ⟨he.1,he.2.2,hu.2.1.symm⟩,
    pos (t.r,t.p) ⟨hu.1,he.1,hu.2.1⟩ t.q ⟨he.2.1,hu.2.2.symm,he.2.2.symm⟩] with y hc ha hb
  exact (triangle_test hm ht he hu).mpr ⟨hc.le,ha.le,hb.le⟩

end CC.K
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.K

variable {S : Finset Plane} {T A : Finset Tri} {L : Finset Block} {t p q : Tri} {e : Edge}
  {l k : Block} {x y z u : Plane} {P V : Set Plane} {r a b M ε : ℝ}

theorem compact_region (A : Finset Tri) : IsCompact (region A) := by
  rw [show region A = ⋃ t ∈ A, t.face by ext; simp [region]]
  exact A.isCompact_biUnion fun t _ =>
    (show t.verts.Finite by simp [Tri.verts]).isCompact_convexHull ℝ

theorem shared_inside (hm : Mesh S T) (ha : A ⊆ T) (he : Two A e p q)
    (hx : x ∈ slit e) : x ∈ interior (region A) := by
  obtain ⟨hp,hq,hne,hpe,hqe⟩ := he
  obtain ⟨u,hu,_⟩ := hm.third p (ha hp) e hpe
  obtain ⟨v,hv,_⟩ := hm.third q (ha hq) e hqe
  have hop := hm.opp e p q ⟨ha hp,ha hq,hne,hpe,hqe⟩ u v hu hv
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [half hm (ha hp) hpe hu hx, half hm (ha hq) hqe hv hx] with y h₁ h₂
  by_cases h : 0 ≤ side e u * side e y
  · exact ⟨p,hp,h₁.mpr h⟩
  refine ⟨q,hq,h₂.mpr (le_of_not_gt fun h' => ?_)⟩
  have hh := mul_pos_of_neg_of_neg (lt_of_not_ge h) h'
  rw [mul_mul_mul_comm] at hh
  exact (mul_nonpos_of_nonpos_of_nonneg hop.le (mul_self_nonneg _)).not_gt hh

theorem front (hm : Mesh S T) (ha : A ⊆ T) (hx : x ∈ frontier (region A)) :
    (∃ p ∈ A, x ∈ p.verts) ∨ ∃ p e, Exposed A p e ∧ x ∈ slit e := by
  rw [(compact_region A).isClosed.frontier_eq] at hx
  obtain ⟨⟨p,hp,hpx⟩,hout⟩ := hx
  have hsub : p.face ⊆ region A := fun _ hy => ⟨p,hp,hy⟩
  have hf : x ∈ frontier p.face :=
    ⟨subset_closure hpx, fun hi => hout (interior_mono hsub hi)⟩
  rcases triangle_front hm (ha hp) hf with hv | ⟨e,he,hx⟩
  · exact Or.inl ⟨p,hp,hv⟩
  refine Or.inr ⟨p,e,⟨hp,he,?_⟩,hx⟩
  intro q hq hqe
  by_contra hn
  exact hout (shared_inside hm ha (p := q) (q := p) ⟨hq,hp,hn,hqe,he⟩ hx)

theorem edge_mem (hm : Mesh S T) (hp : p ∈ T) (he : p.Has e) : e ∈ edges T :=
  Finset.mem_biUnion.mpr ⟨p,hp,(hm.sides p hp e).mpr he⟩

theorem only_one (hm : Mesh S T) (ha : A ⊆ T) (he : Exposed A p e) (hx : x ∈ slit e) :
    ∀ᶠ y in 𝓝 x, y ∈ region A ↔ y ∈ p.face := by
  have hn : x ∈ (region (A.erase p))ᶜ := by
    rintro ⟨q,hq,hxq⟩
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    exact hne (he.2.2 q hq (hm.onEdge e (edge_mem hm (ha he.1) he.2.1) x hx q (ha hq) hxq))
  filter_upwards [(compact_region _).isClosed.isOpen_compl.mem_nhds hn] with y hy
  refine ⟨?_, fun h => ⟨p,he.1,h⟩⟩
  rintro ⟨q,hq,hxq⟩
  by_cases h : q = p
  · exact h ▸ hxq
  exact (hy ⟨q,Finset.mem_erase.mpr ⟨h,hq⟩,hxq⟩).elim

/-- Move outwards from a slit point, away from the opposite vertex. -/
private theorem slit_outer (hm : Mesh S T) (ha : A ⊆ T) (he : Exposed A p e)
    (hx : x ∈ slit e) : x ∈ frontier (region A) := by
  obtain ⟨u,hu,hd,_⟩ := hm.third p (ha he.1) e he.2.1
  have h : ∀ᶠ y in 𝓝 x, y ∈ region A ↔ 0 ≤ side e u * side e y := by
    filter_upwards [only_one hm ha he hx, half hm (ha he.1) he.2.1 hu hx] with y h₁ h₂
    exact h₁.trans h₂
  have hz : Q.turn e.1 e.2 x = 0 := by
    obtain ⟨r,s,_,_,hrs,rfl⟩ := hx
    rw [Q.turn_mix _ _ _ _ _ _ hrs, Q.turn_left, Q.turn_right, mul_zero, mul_zero, add_zero]
  refine ⟨subset_closure (h.self_of_nhds.mpr ?_),?_⟩
  · change 0 ≤ side e u * Q.turn e.1 e.2 x
    rw [hz,mul_zero]
  intro hi
  have hevent : ∀ᶠ y in 𝓝 x, 0 ≤ side e u * side e y := by
    filter_upwards [h, mem_interior_iff_mem_nhds.mp hi] with y hy hmem
    exact hy.mp hmem
  have hc : Continuous (fun t : ℝ => (1-t) • x + t • u) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (1-t) • x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  obtain ⟨t,ht0,ht'⟩ := (ht.eventually hevent).exists_lt
  change 0 ≤ side e u * Q.turn e.1 e.2 ((1-t) • x + t • u) at ht'
  rw [Q.turn_mix _ _ _ _ _ _ (sub_add_cancel 1 t), hz, mul_zero, zero_add,
    mul_left_comm] at ht'
  exact ht'.not_gt (mul_neg_of_neg_of_pos ht0 (mul_self_pos.mpr hd))

theorem outer (hm : Mesh S T) (ha : A ⊆ T) (he : Exposed A p e) :
    cut e ⊆ frontier (region A) := by
  rw [cut, ← closure_openSegment]
  exact closure_minimal (fun _ hx => slit_outer hm ha he hx) isClosed_frontier

theorem patches (hm : Mesh S T) : Patches S T :=
  ⟨fun _ ht _ he _ hu _ hx => half hm ht he hu hx, fun _ ha _ hx => front hm ha hx,
    fun _ ha _ _ he => outer hm ha he⟩

end CC.K
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.K

variable {S : Finset Plane} {T A : Finset Tri} {L : Finset Block} {t p q : Tri} {e : Edge}
  {l k : Block} {x y z u : Plane} {P V : Set Plane} {r a b M ε : ℝ}

theorem deleted_boundary (hm : Mesh S T) (hp : Patches S T) (hv : Division T L) (hl : l ∈ L) :
    frontier (body l) ⊆ Z S (marked T L) := by
  intro x hx
  rcases hp.front _ (hv.sub l hl) x hx with ⟨p,ht,hx⟩ | ⟨p,e,he,hx⟩
  · exact Or.inl ((hm.sound p (hv.sub l hl ht)).sites hx)
  have hmem := edge_mem hm (hv.sub l hl he.1) he.2.1
  exact Or.inr ⟨e,Finset.mem_filter.mpr ⟨hmem,l,hl,p,he⟩,openSegment_subset_segment ℝ _ _ hx⟩

theorem marked_exposed (hm : Mesh S T) (hv : Division T L) (hl : l ∈ L)
    (ht : t ∈ tris l) (he : e ∈ marked T L) (hi : t.Has e) : Exposed (tris l) t e := by
  obtain ⟨_,k,hk,p,hex⟩ := Finset.mem_filter.mp he
  refine ⟨ht,hi,?_⟩
  intro q hq hqe
  by_cases h : l = k
  · subst k
    exact (hex.2.2 q hq hqe).trans (hex.2.2 t ht hi).symm
  have hnot : p ∉ tris l := fun h' => Finset.disjoint_left.mp (hv.apart l hl k hk h) h' hex.1
  by_contra hn
  have htwo : Two T e q t := ⟨hv.sub l hl hq,hv.sub l hl ht,hn,hqe,hi⟩
  rcases hm.pair e q t htwo p (hv.sub k hk hex.1) hex.2.1 with rfl | rfl
  · exact hnot hq
  · exact hnot ht

theorem clear (hm : Mesh S T) (hp : Patches S T) (hv : Division T L)
    (hl : l ∈ L) (hg : Good l) : Disjoint (interior (body l)) (Z S (marked T L)) := by
  rw [Set.disjoint_left]
  intro x hx hd
  obtain ⟨t,ht,hxt⟩ := show x ∈ region (tris l) from interior_subset hx
  have ht' := hv.sub l hl ht
  have hn : x ∉ frontier (body l) := fun h => h.2 hx
  have hs : x ∉ S := fun h => hn (hg.boundary t ht (hm.site t ht' x h hxt))
  rcases hd with h | ⟨e,he,hcut⟩
  · exact hs h
  have he' := (Finset.mem_filter.mp he).1
  have hslit : x ∈ slit e := by
    obtain ⟨p,hp',hpe⟩ := Finset.mem_biUnion.mp he'
    have hi := (hm.sides p hp' e).mp hpe
    have hsite := (hm.sound p hp').sites
    rw [cut, ← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff] at hcut
    rcases hcut with rfl | rfl | h
    · exact (hs (hsite hi.1)).elim
    · exact (hs (hsite hi.2.1)).elim
    · exact h
  have hi := hm.onEdge e he' x hslit t ht' hxt
  exact hn (hp.outer _ (hv.sub l hl) t e (marked_exposed hm hv hl ht he hi) hcut)

/-- A finite union of closed faces preserves disjointness of interiors
against a fixed closed set. -/
private theorem region_apart (hc : IsClosed P)
    (h : ∀ t ∈ A, Disjoint (interior t.face) (interior P)) :
    Disjoint (interior (region A)) (interior P) := by
  induction A using Finset.induction_on with
  | empty => simp [show region ∅ = ∅ by ext; simp [region]]
  | @insert t A _ ih =>
    have ht := h t (Finset.mem_insert_self _ _)
    have ha := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have hr : region (insert t A) = region A ∪ t.face := by
      ext x
      exact (Finset.exists_mem_insert t A (fun q => x ∈ q.face)).trans or_comm
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter] at ht ha ⊢
    rw [hr, Set.union_inter_distrib_right,
      interior_union_isClosed_of_interior_empty ((compact_region A).isClosed.inter hc) ht]
    exact ha

theorem disjoint_blocks (hm : Mesh S T) (hp : Patches S T) (hv : Division T L)
    (hl : l ∈ L) (hk : k ∈ L) (hn : l ≠ k) (hg : Good l) :
    Disjoint (interior (body l)) (body k) := by
  have hd : Disjoint (interior (body l)) (interior (body k)) := by
    apply region_apart (A := tris l) (compact_region (tris k)).isClosed
    intro p hpl
    have hc : IsClosed p.face := (show p.verts.Finite by simp [Tri.verts]).isClosed_convexHull ℝ
    apply Disjoint.symm
    apply region_apart (A := tris k) hc
    intro q hqk
    apply hm.apart q (hv.sub k hk hqk) p (hv.sub l hl hpl)
    rintro rfl
    exact Finset.disjoint_left.mp (hv.apart l hl k hk hn) hpl hqk
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' := Set.disjoint_left.mp hd hx
  exact Set.disjoint_left.mp (clear hm hp hv hl hg) hx
    (deleted_boundary hm hp hv hk ⟨subset_closure hy,hx'⟩)

theorem component (hm : Mesh S T) (hp : Patches S T) (hv : Division T L)
    (hc : IsPreconnected P) (hn : P.Nonempty) (hi : P ⊆ region T)
    (hd : Disjoint P (Z S (marked T L))) : ∃ l ∈ L, P ⊆ interior (body l) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨t,ht,hxt⟩ := hi hx
  obtain ⟨l,hl,htl⟩ := hv.cover t ht
  have hsub : P ⊆ interior (body l) ∪ interior (body l)ᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun _ hy hf => Set.disjoint_left.mp hd hy (deleted_boundary hm hp hv hl hf)
  have hdis : Disjoint (interior (body l)) (interior (body l)ᶜ) :=
    Set.disjoint_left.mpr fun _ ha hb => (interior_subset hb) (interior_subset ha)
  refine ⟨l,hl,?_⟩
  exact (hc.subset_or_subset isOpen_interior isOpen_interior hdis hsub).resolve_right
    (fun h => (interior_subset (h hx)) ⟨t,htl,hxt⟩)

end CC.K
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.K
variable {x y : Plane} {ε : ℝ}

theorem transfer {F : Set Plane} {s : ℕ → Finset Plane} {ts : ℕ → Finset Tri}
    {ls : ℕ → Finset Block} {φ : ℕ → ℕ} {A : Set Edge}
    (hm : ∀ n, Mesh (s n) (ts n)) (hp : ∀ n, Patches (s n) (ts n))
    (hv : ∀ n, Division (ts n) (ls n)) (hg : ∀ n, ∀ l ∈ ls n, Good l)
    (hb : LocalBounds s) (hu : LocalBlocks ls)
    (hc : LimitCuts F s (fun n => marked (ts n) (ls n)) φ A)
    (hx : x ∈ Fᶜ \ opens A) (hy : y ∈ Fᶜ \ opens A)
    (hw : ∃ γ : Curve, IsPath (Fᶜ \ opens A) x y γ) (he : 0 < ε) :
    Walk (Fᶜ \ opens A) x y (2 * dist x y + ε) := by
  obtain ⟨P,r,hcP,hpP,hsub,hr,hxP,hyP⟩ := thicken hc.opened hx hy hw
  have hx' : x ∈ P := hxP (Metric.mem_ball_self hr)
  obtain ⟨M,hM,hbM⟩ := hu P hcP
  obtain ⟨a,ha,ha',haε⟩ := ratio hM he
  have hρ : 0 < a*r/20 := by positivity
  have ht := hc.mono.tendsto_atTop
  have hi := ht.eventually (inside hm hb hcP)
  have hμ := ht.eventually hbM
  have hd := hc.avoid P hcP hsub
  have hn := hc.approx _ (isCompact_closedBall (0 : Plane) M) _ hρ
  obtain ⟨n,hin,hμn,hdn,hnn⟩ := (hi.and (hμ.and (hd.and hn))).exists
  obtain ⟨l,hl,hpl⟩ := component (hm (φ n)) (hp (φ n)) (hv (φ n))
    hpP ⟨x,hx'⟩ hin hdn
  have hgood := hg (φ n) l hl
  have hbound : body l ⊆ Metric.closedBall 0 M := by
    rintro _ ⟨p,hp',hz⟩
    exact (hμn l hl ⟨x,interior_subset (hpl hx'),hx'⟩ p hp').2.2 hz
  have hclear := clear (hm (φ n)) (hp (φ n)) (hv (φ n)) hl hgood
  exact walk_mono (tube_subset hρ hbound hclear hnn)
    (protected_walk hgood hbound (hxP.trans hpl) (hyP.trans hpl) hr ha ha' haε)

end CC.K
end

end

section
open Set OMA.S_mo_510489
namespace CC.G
variable {P : Set Plane} {x y z : Plane}

private theorem meet_front (hc : IsClosed P) (hx : x ∈ P) (hz : z ∉ P) :
    (segment ℝ x z ∩ frontier P).Nonempty := by
  rw [frontier_eq_closure_inter_closure, hc.closure_eq]
  refine isPreconnected_closed_iff.mp (convex_segment (𝕜 := ℝ) x z).isPreconnected
    P (closure Pᶜ) hc isClosed_closure ?_
    ⟨x, left_mem_segment ℝ x z, hx⟩ ⟨z, right_mem_segment ℝ x z, subset_closure hz⟩
  intro t _
  exact (em (t ∈ P)).imp id fun ht => subset_closure ht

private theorem first_front (hc : IsClosed P) (hx : x ∈ P) (hz : z ∉ P) :
    ∃ a ∈ segment ℝ x z, a ∈ frontier P ∧ segment ℝ x a ⊆ P := by
  have hseg : IsCompact (segment ℝ x z) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨a, ⟨ha, hf⟩, hmin⟩ :=
    (hseg.inter_right isClosed_frontier).exists_isMinOn (meet_front hc hx hz)
      (continuous_const.dist continuous_id : Continuous (dist x)).continuousOn
  refine ⟨a, ha, hf, ?_⟩
  intro t ht
  by_contra hn
  obtain ⟨b, hb, hbf⟩ := meet_front hc hx hn
  have hsub := (convex_segment (𝕜 := ℝ) x z).segment_subset (left_mem_segment ℝ x z) ha
  have hba := (convex_segment (𝕜 := ℝ) x a).segment_subset (left_mem_segment ℝ x a) ht hb
  have hle : dist x a ≤ dist x b := hmin ⟨hsub hba, hbf⟩
  have hne : b ≠ t := fun h => hn (h ▸ hc.frontier_subset hbf)
  linarith only [hle, dist_add_dist_of_mem_segment ht, dist_add_dist_of_mem_segment hb,
    dist_pos.mpr hne, dist_nonneg (x := t) (y := a)]

/-- On one side of the axis replace everything between the first and the last contact with the frontier. -/
theorem trim (hc : IsClosed P) (hx : x ∈ P) (hy : y ∈ P) (hn : ¬ segment ℝ x y ⊆ P) :
    ∃ a ∈ segment ℝ x y, ∃ b ∈ segment ℝ x y, a ∈ frontier P ∧ b ∈ frontier P ∧
      segment ℝ x a ⊆ P ∧ segment ℝ b y ⊆ P ∧
      dist x a + dist a b + dist b y = dist x y := by
  obtain ⟨z, hz, hout⟩ := Set.not_subset.mp hn
  obtain ⟨a, ha, hfa, hxa⟩ := first_front hc hx hout
  obtain ⟨b, hb, hfb, hyb⟩ := first_front hc hy hout
  rw [segment_symm] at hyb
  rw [segment_symm] at hb
  have h := convex_segment (𝕜 := ℝ) x y
  refine ⟨a, h.segment_subset (left_mem_segment ℝ x y) hz ha,
    b, h.segment_subset hz (right_mem_segment ℝ x y) hb, hfa, hfb, hxa, hyb, ?_⟩
  linarith only [dist_add_dist_of_mem_segment hz, dist_add_dist_of_mem_segment ha,
    dist_add_dist_of_mem_segment hb, dist_triangle a z b, dist_triangle x a b,
    dist_triangle x b y]

end CC.G

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace G
def chains (l : Block) : Set Plane := {z | ∃ a ∈ l, z ∈ cut a.short}
def atFrac (z x : Plane) (t : ℝ) := (1 - t) • z + t • x
def regular (A : Finset Tri) (z x : Plane) :=
  x ∈ interior (region A) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ p ∈ A, atFrac z x t ∉ p.verts

def Tracks (V : Set Plane) (u : Plane) (w : List Edge) :=
  w.IsChain (fun a b => a.2 = b.1) ∧
    ∀ e ∈ w, cut e ⊆ V ∧ len e ≤ 2 * dot u (e.2 - e.1)
def traceSet (w : List Edge) : Set Plane := {z | ∃ e ∈ w, z ∈ cut e}

end G
end CC
end

end

section
open Set OMA.S_mo_510489
namespace CC.G
variable {e : Edge} {P : Set Plane} {x y z : Plane}

theorem reverse_walk {b : ℝ} (h : Walk P x y b) : Walk P y x b := by
  induction h with
  | line h =>
    rw [dist_comm]
    exact Walk.line (by rw [segment_symm]; exact h)
  | join _ _ ih ik =>
    rw [add_comm]
    exact ik.join ih
  | weaken _ hab ih => exact ih.weaken hab

private theorem dot_inner_plane (u v : Plane) : dot u v = inner ℝ u v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dot, dotProduct, Fin.sum_univ_two, mul_comm]

theorem partial_edge {u : Plane} (he : len e ≤ 2 * dot u (e.2 - e.1)) (hx : x ∈ cut e) :
    dist e.1 x ≤ 2 * dot u (x - e.1) ∧ dist x e.2 ≤ 2 * dot u (e.2 - x) := by
  rw [len, dist_eq_norm', dot_inner_plane] at he
  have scale (t : ℝ) (ht : 0 ≤ t) :
      ‖t • (e.2 - e.1)‖ ≤ 2 * dot u (t • (e.2 - e.1)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, dot_inner_plane,
      real_inner_smul_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left he ht
  rw [cut, segment_eq_image] at hx
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hx
  rw [dist_eq_norm', dist_eq_norm',
    show (1 - t) • e.1 + t • e.2 - e.1 = t • (e.2 - e.1) by module,
    show e.2 - ((1 - t) • e.1 + t • e.2) = (1 - t) • (e.2 - e.1) by module]
  exact ⟨scale t ht, scale _ (sub_nonneg.mpr ht')⟩

private theorem trace_cons {w : List Edge} (hx : x ∈ traceSet (e :: w)) :
    x ∈ cut e ∨ x ∈ traceSet w := by
  obtain ⟨f, hf, h⟩ := hx
  rcases List.mem_cons.mp hf with rfl | hf
  · exact Or.inl h
  · exact Or.inr ⟨f, hf, h⟩

private theorem tracks_tail {u : Plane} {w : List Edge} (h : Tracks P u (e :: w)) :
    Tracks P u w :=
  ⟨h.1.tail, fun f hf => h.2 f (List.mem_cons_of_mem _ hf)⟩

private theorem join_projected {u : Plane} {b : ℝ} (h : Walk P x y b)
    (hb : b ≤ 2 * dot u (y - x)) (k : Walk P y z (2 * dot u (z - y))) :
    Walk P x z (2 * dot u (z - x)) := by
  refine (h.join k).weaken ?_
  refine (add_le_add hb le_rfl).trans ?_
  rw [← mul_add, dot_inner_plane, dot_inner_plane, ← inner_add_right,
    add_comm (y - x), sub_add_sub_cancel, dot_inner_plane]

theorem from_start {u : Plane} {w : List Edge} (h : Tracks P u (e :: w))
    (hx : x ∈ traceSet (e :: w)) : Walk P e.1 x (2 * dot u (x - e.1)) := by
  induction w generalizing e with
  | nil =>
    obtain ⟨f, hf, hx⟩ := hx
    have hfe := List.mem_singleton.mp hf
    subst f
    obtain ⟨hc, he⟩ := h.2 e (by simp)
    exact (Walk.line (((convex_segment _ _).segment_subset
      (left_mem_segment ℝ e.1 e.2) hx).trans hc)).weaken (partial_edge he hx).1
  | cons f w ih =>
    obtain ⟨hc, he⟩ := h.2 e (by simp)
    rcases trace_cons hx with hx | hx
    · exact (Walk.line (((convex_segment _ _).segment_subset
        (left_mem_segment ℝ e.1 e.2) hx).trans hc)).weaken (partial_edge he hx).1
    · have hlink : e.2 = f.1 := (List.isChain_cons_cons.mp h.1).1
      refine join_projected (Walk.line hc) he ?_
      rw [hlink]
      exact ih (tracks_tail h) hx

private theorem to_tail {u : Plane} {w : List Edge} (hu : ‖u‖ ≤ 1)
    (h : Tracks P u (e :: w)) (hx : x ∈ cut e) (hy : y ∈ traceSet w) :
    Walk P x y (2 * dist x y) := by
  have k : Walk P e.2 y (2 * dot u (y - e.2)) := by
    cases w with
    | nil => simp [traceSet] at hy
    | cons f w =>
      have hlink : e.2 = f.1 := (List.isChain_cons_cons.mp h.1).1
      rw [hlink]
      exact from_start (tracks_tail h) hy
  obtain ⟨hc, he⟩ := h.2 e (by simp)
  have hs : segment ℝ x e.2 ⊆ P :=
    ((convex_segment _ _).segment_subset hx (right_mem_segment ℝ e.1 e.2)).trans hc
  refine (join_projected (Walk.line hs) (partial_edge he hx).2 k).weaken ?_
  rw [dot_inner_plane, dist_eq_norm']
  exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hu)) (by norm_num)

theorem subarc {u : Plane} {w : List Edge} (hu : ‖u‖ ≤ 1) (h : Tracks P u w)
    (hx : x ∈ traceSet w) (hy : y ∈ traceSet w) : Walk P x y (2 * dist x y) := by
  induction w with
  | nil => simp [traceSet] at hx
  | cons e w ih =>
    rcases trace_cons hx with hx | hx <;> rcases trace_cons hy with hy | hy
    · have hs := (convex_segment (𝕜 := ℝ) e.1 e.2).segment_subset hx hy
      exact (Walk.line (hs.trans (h.2 e (by simp)).1)).weaken (by linarith [dist_nonneg (x := x) (y := y)])
    · exact to_tail hu h hx hy
    · rw [dist_comm]
      exact reverse_walk (to_tail hu h hy hx)
    · exact ih (tracks_tail h) hx hy

end CC.G

end

section
open Set OMA.S_mo_510489
namespace CC.G
variable {l : Block} {x y : Plane}

private theorem track_of_endpoint (hs : Strip l) (get : Edge → Plane)
    (hg : ∀ e, get e = e.1 ∨ get e = e.2) {u : Plane}
    (hp : ∀ a ∈ l, dist (get a.i) (get a.o) ≤ 2 * dot u (get a.o - get a.i)) :
    Tracks (body l) u (l.map fun a => (get a.i, get a.o)) := by
  constructor
  · apply (List.isChain_map _).mpr
    exact hs.link.imp fun _ _ hab => congrArg get hab
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  refine ⟨?_, hp a ha⟩
  have mem {e : Edge} (he : a.t.Has e) : get e ∈ a.t.face := by
    apply subset_convexHull ℝ _
    rcases hg e with h | h
    · exact h.symm ▸ he.1
    · exact h.symm ▸ he.2.1
  have ho := hs.steps a ha
  have hseg := (convex_convexHull ℝ a.t.verts).segment_subset
    (mem ho.input.1) (mem ho.output.1)
  exact fun _ hz => ⟨a.t, by simp [tris]; exact ⟨a, ha, rfl⟩, hseg hz⟩

theorem tracks (hs : Strip l) (hg : Geometry l) :
    ∃ u v : Plane, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
      Tracks (body l) u (l.map fun a => (a.i.1,a.o.1)) ∧
      Tracks (body l) v (l.map fun a => (a.i.2,a.o.2)) := by
  obtain ⟨u,v,hu,hv,h⟩ := hg.project
  exact ⟨u,v,hu,hv,
    track_of_endpoint hs Prod.fst (fun _ => Or.inl rfl) (fun a ha => (h a ha).1),
    track_of_endpoint hs Prod.snd (fun _ => Or.inr rfl) (fun a ha => (h a ha).2)⟩

private theorem trace_of_neg (hg : Geometry l) (hx : x ∈ chains l) (hn : axis l x < 0) :
    x ∈ traceSet (l.map fun a => (a.i.1,a.o.1)) := by
  obtain ⟨a, ha, hx⟩ := hx
  have h : a.left := Classical.byContradiction fun h => hn.not_ge ((hg.split a ha x hx).2 h).le
  exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, by simpa only [Step.short, if_pos h] using hx⟩

private theorem trace_of_pos (hg : Geometry l) (hx : x ∈ chains l) (hp : 0 < axis l x) :
    x ∈ traceSet (l.map fun a => (a.i.2,a.o.2)) := by
  obtain ⟨a, ha, hx⟩ := hx
  have h : ¬ a.left := fun h => hp.not_ge ((hg.split a ha x hx).1 h).le
  exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, by simpa only [Step.short, if_neg h] using hx⟩

theorem same_chain (hs : Strip l) (hg : Geometry l) (hx : x ∈ chains l)
    (hy : y ∈ chains l) (hxy : 0 < axis l x * axis l y) :
    Walk (body l) x y (2 * dist x y) := by
  obtain ⟨u, v, hu, hv, ht, hk⟩ := tracks hs hg
  rcases mul_pos_iff.mp hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact subarc hv hk (trace_of_pos hg hx ha) (trace_of_pos hg hy hb)
  · exact subarc hu ht (trace_of_neg hg hx ha) (trace_of_neg hg hy hb)

end CC.G

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.G

variable {S : Finset Plane} {T A : Finset Tri} {l : Block} {p : Tri}
  {a : Step} {e : Edge} {P : Set Plane} {x y z : Plane}

theorem closed_region (A : Finset Tri) : IsClosed (region A) := by
  rw [show region A = ⋃ t ∈ A, t.face by ext; simp [region]]
  apply isClosed_biUnion_finset
  intro t _
  exact (show t.verts.Finite by simp [Tri.verts]).isClosed_convexHull ℝ

theorem frac_cont (z x : Plane) : Continuous (atFrac z x) := by
  unfold atFrac
  fun_prop

theorem side_frac (e : Edge) (z x : Plane) (t : ℝ) :
    side e (atFrac z x t) = (1 - t) * side e z + t * side e x :=
  Q.turn_mix e.1 e.2 z x _ _ (sub_add_cancel 1 t)

private theorem tri_inside (u v w : Plane) (hd : Q.turn u v w ≠ 0) :
    (interior (convexHull ℝ ({u,v,w} : Set Plane))).Nonempty := by
  let m := atFrac (atFrac u v (1/2)) w (1/3)
  have mix (i j : Plane) : Q.turn i j m =
      (Q.turn i j u + Q.turn i j v + Q.turn i j w) / 3 := by
    change side (i,j) (atFrac (atFrac u v (1/2)) w (1/3)) = _
    rw [side_frac, side_frac]
    unfold side Q.turn
    dsimp
    ring
  have pos (i j : Plane) (h : Q.turn i j u + Q.turn i j v + Q.turn i j w = Q.turn u v w) :
      ∀ᶠ y in 𝓝 m, 0 < Q.turn u v w * Q.turn i j y := by
    have hc : Continuous (fun y => Q.turn u v w * Q.turn i j y) := by
      unfold Q.turn det
      fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    change 0 < Q.turn u v w * Q.turn i j m
    rw [mix, h, ← mul_div_assoc]
    exact div_pos (mul_self_pos.mpr hd) (by norm_num)
  refine ⟨m, mem_interior_iff_mem_nhds.mpr ?_⟩
  have h₁ := pos v w (by rw [Q.turn_left, Q.turn_right, Q.turn_cycle u v w]; ring)
  have h₂ := pos w u (by rw [Q.turn_left, Q.turn_right, Q.turn_cycle v w u, Q.turn_cycle u v w]; ring)
  have h₃ := pos u v (by rw [Q.turn_left, Q.turn_right]; ring)
  filter_upwards [h₁,h₂,h₃] with y ha hb hc
  exact Q.tri_mem_of_sign hd ha.le hb.le hc.le

theorem has_inside (hm : Mesh S T) (ht : tris l ⊆ T) (hs : Strip l) :
    ∃ x r, 0 < r ∧ Metric.ball x r ⊆ body l := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil l hs.ne
  have hp : b.t ∈ tris l := by simpa [tris] using (List.mem_map_of_mem (f := Step.t) hb)
  obtain ⟨x,hx⟩ := tri_inside b.t.p b.t.q b.t.r (hm.sound _ (ht hp)).nondeg
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨x,r,hr,fun y hy => ⟨b.t,hp,hsub hy⟩⟩

private theorem off_line {w : Plane} (hw : z ≠ w) : Dense {y | side (z,w) y ≠ 0} := by
  let v : Plane := !₂[z 0 - (w 1 - z 1), z 1 + (w 0 - z 0)]
  have hv : side (z,w) v ≠ 0 := by
    have h : side (z,w) v = dist w z ^ 2 := by
      simp only [side, v, det, PiLp.sub_apply, Q.dist2]
      dsimp
      ring
    rw [h]
    exact pow_ne_zero _ (dist_ne_zero.mpr hw.symm)
  intro x
  by_cases hx : side (z,w) x = 0
  · apply mem_closure_iff.mpr
    intro U ho hu
    have h : Tendsto (atFrac x v) (𝓝 0) (𝓝 x) := by
      simpa [atFrac] using (frac_cont x v).tendsto 0
    obtain ⟨t,ht,hm⟩ := (h.eventually (ho.mem_nhds hu)).exists_gt
    refine ⟨_,hm,?_⟩
    change side (z,w) (atFrac x v t) ≠ 0
    rw [side_frac, hx, mul_zero, zero_add]
    exact mul_ne_zero ht.ne' hv
  exact subset_closure hx

private theorem avoid_sites (S : Finset Plane) (z : Plane) :
    ∃ D : Set Plane, Dense D ∧ ∀ y ∈ D, ∀ t : ℝ, 0 < t → atFrac z y t ∉ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨univ,dense_univ,by simp⟩
  | @insert v S _ ih =>
    obtain ⟨D,hd,hi⟩ := ih
    obtain ⟨w,hw,he⟩ : ∃ w : Plane, z ≠ w ∧ side (z,w) v = 0 := by
      by_cases h : z = v
      · obtain ⟨w,hw⟩ := exists_ne z
        exact ⟨w,hw.symm,by rw [← h]; exact Q.turn_left z w⟩
      exact ⟨v,h,Q.turn_right z v⟩
    have ho : IsOpen {y | side (z,w) y ≠ 0} :=
      isOpen_ne_fun (f := side (z,w)) (by unfold side det; fun_prop) continuous_const
    refine ⟨_,hd.inter_of_isOpen_right (off_line hw) ho,?_⟩
    intro y hy t ht hm
    have eq := (Finset.mem_insert.mp hm).resolve_right (hi y hy.1 t ht)
    have hz : side (z,w) z = 0 := Q.turn_left z w
    rw [← eq, side_frac, hz, mul_zero, zero_add] at he
    exact mul_ne_zero ht.ne' hy.2 he

theorem perturb (hm : Mesh S T) (ht : A ⊆ T) (z : Plane) (hx : x ∈ region A) :
    x ∈ closure {y | regular A z y} := by
  obtain ⟨p,hp,hx⟩ := hx
  have h := hm.sound p (ht hp)
  have hi : (interior p.face).Nonempty := tri_inside p.p p.q p.r h.nondeg
  have hc : x ∈ closure (interior p.face) := by
    rw [(show Convex ℝ p.face from convex_convexHull _ _).closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  obtain ⟨D,hd,ha⟩ := avoid_sites S z
  have hs : p.face ⊆ region A := fun y hy => ⟨p,hp,hy⟩
  refine closure_minimal ?_ isClosed_closure hc
  refine (hd.open_subset_closure_inter isOpen_interior).trans (closure_mono ?_)
  intro y hy
  exact ⟨interior_mono hs hy.1,fun t ht' q hq hv =>
    ha y hy.2 t ht'.1 ((hm.sound q (ht hq)).sites hv)⟩

end CC.G
end

end

section
open Set OMA.S_mo_510489
namespace CC.G
variable {S : Finset Plane} {T : Finset Tri} {l : Block} {a : Step} {x y z : Plane}

theorem between_segment (hx : BetweenEnds l x) (hy : BetweenEnds l y)
    (hz : z ∈ segment ℝ x y) : BetweenEnds l z := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  change BetweenEnds l (atFrac x y t)
  rw [BetweenEnds, side_frac, side_frac]
  exact ⟨convex_Ioi (𝕜 := ℝ) (0 : ℝ) hx.1 hy.1 (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t), convex_Iio (𝕜 := ℝ) (0 : ℝ) hx.2 hy.2
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩

private theorem axis_segment (l : Block) (hz : z ∈ segment ℝ x y) :
    axis l z ∈ segment ℝ (axis l x) (axis l y) := by
  rw [segment_eq_image] at hz ⊢
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨t, ht, ?_⟩
  simp only [axis, dot, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private theorem chain_axis_ne (hg : Geometry l) (hx : x ∈ chains l) : axis l x ≠ 0 := by
  obtain ⟨a, ha, hx⟩ := hx
  by_cases h : a.left
  · exact ((hg.split a ha x hx).1 h).ne
  · exact ((hg.split a ha x hx).2 h).ne'

theorem chain_strict_sign {p q : Plane} (hg : Geometry l) (ha : 0 ≤ axis l x * axis l y)
    (hp : p ∈ segment ℝ x y) (hq : q ∈ segment ℝ x y) (hc : p ∈ chains l) (hd : q ∈ chains l) :
    0 < axis l p * axis l q := by
  refine lt_of_le_of_ne ?_ (mul_ne_zero (chain_axis_ne hg hc) (chain_axis_ne hg hd)).symm
  rcases mul_nonneg_iff.mp ha with ⟨h, k⟩ | ⟨h, k⟩
  · have hs := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).segment_subset h k
    exact mul_nonneg (hs (axis_segment l hp)) (hs (axis_segment l hq))
  · have hs := (convex_Iic (𝕜 := ℝ) (0 : ℝ)).segment_subset h k
    exact mul_nonneg_of_nonpos_of_nonpos (hs (axis_segment l hp)) (hs (axis_segment l hq))

theorem axis_crossing (ha : axis l x * axis l y < 0) :
    ∃ z ∈ segment ℝ x y, axis l z = 0 := by
  have hc : Continuous (axis l) := by unfold axis dot; fun_prop
  have hs := (convex_segment (𝕜 := ℝ) x y).isPreconnected
  have h₁ := left_mem_segment ℝ x y
  have h₂ := right_mem_segment ℝ x y
  rcases mul_neg_iff.mp ha with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hs.intermediate_value h₂ h₁ hc.continuousOn ⟨hy.le, hx.le⟩
  · exact hs.intermediate_value h₁ h₂ hc.continuousOn ⟨hx.le, hy.le⟩

theorem singleton_good (hm : Mesh S T) (hl : Patches S T) (ha : a.t ∈ T) : Good [a] := by
  have htri : tris [a] = {a.t} := by simp [tris]
  have hb : body [a] = a.t.face := by ext; simp [body, htri, region]
  have hc : Convex ℝ (body [a]) := hb.symm ▸ convex_convexHull ℝ a.t.verts
  constructor
  · intro t ht
    rw [htri, Finset.mem_singleton] at ht
    subst t
    have hout (e : Edge) (he : e ∈ a.t.sides) : e.1 ∈ frontier (body [a]) := by
      have hsub : tris [a] ⊆ T := by rw [htri]; exact Finset.singleton_subset_iff.mpr ha
      have hex : Exposed (tris [a]) a.t e := by
        rw [htri]
        exact ⟨Finset.mem_singleton_self _, (hm.sides a.t ha e).mp he,
          fun _ h _ => Finset.mem_singleton.mp h⟩
      exact hl.outer _ hsub a.t e hex (left_mem_segment ℝ e.1 e.2)
    intro v hv
    simp only [Tri.verts, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact hout (a.t.p, a.t.q) (by simp [Tri.sides])
    · exact hout (a.t.q, a.t.r) (by simp [Tri.sides])
    · exact hout (a.t.r, a.t.p) (by simp [Tri.sides])
  · intro x hx y hy
    exact (Walk.line (hc.segment_subset (interior_subset hx) (interior_subset hy))).weaken
      (by linarith only [dist_nonneg (x := x) (y := y)])
  · intro x r hr hx
    refine ⟨x, ?_⟩
    intro q hq p hp
    exact hc.segment_subset (hx (Metric.ball_subset_ball (by linarith only [hr]) hq)) hp

end CC.G

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.G

variable {S : Finset Plane} {T A : Finset Tri} {l : Block} {p : Tri}
  {a : Step} {e : Edge} {P : Set Plane} {x y z : Plane}


theorem step_mem (ha : a ∈ l) : a.t ∈ tris l :=
  List.mem_toFinset.mpr (List.mem_map_of_mem ha)

theorem step_of_mem (hp : p ∈ tris l) : ∃ b ∈ l, b.t = p :=
  List.mem_map.mp (List.mem_toFinset.mp hp)

theorem first_step (hs : Strip l) : ∃ a ∈ l, entry l = a.i := by
  refine ⟨l.head hs.ne,List.head_mem _,?_⟩
  rw [entry,List.head?_eq_some_head hs.ne]
  rfl

theorem last_step (hs : Strip l) : ∃ a ∈ l, exitSide l = a.o := by
  refine ⟨l.getLast hs.ne,List.getLast_mem _,?_⟩
  rw [exitSide,List.getLast?_eq_getLast_of_ne_nil hs.ne]
  rfl

theorem step_verts (h : a.OK) :
    a.t.verts = {a.i.1,a.i.2,a.short.2} ∧ a.t.verts = {a.o.1,a.o.2,a.short.1} := by
  rw [h.verts]
  rcases h.move with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have ht : a.left := hl
    constructor <;> ext x <;> simp only [Step.short, Step.fixedPt, if_pos ht, hr,
      mem_insert_iff, mem_singleton_iff] <;> tauto
  · have ht : ¬ a.left := fun h => h hl
    constructor <;> ext x <;> simp only [Step.short, Step.fixedPt, if_neg ht, hl,
      mem_insert_iff, mem_singleton_iff] <;> tauto

theorem side_choice (h : a.OK) (he : a.t.Has e) :
    sameEdge e a.short ∨ sameEdge e a.i ∨ sameEdge e a.o := by
  obtain ⟨x,y⟩ := e
  rw [Tri.Has,(step_verts h).1] at he
  simp only [mem_insert_iff,mem_singleton_iff] at he
  rcases h.move with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have ht : a.left := hl
    simp only [sameEdge,Prod.ext_iff,Prod.swap,Step.short,if_pos ht,
      hr] at he ⊢
    grind
  · have ht : ¬ a.left := fun h => h hl
    simp only [sameEdge,Prod.swap,Step.short,if_neg ht,Prod.ext_iff,hl] at he ⊢
    grind

theorem has_same {f : Edge} (h : p.Has f) (he : sameEdge e f) : p.Has e := by
  rcases he with rfl | rfl
  · exact h
  exact ⟨h.2.1,h.1,h.2.2.symm⟩

theorem exposed_cases (hs : Strip l) (he : Exposed (tris l) p e) :
    ∃ a ∈ l, a.t = p ∧ (sameEdge e a.short ∨
      (sameEdge e a.i ∧ entry l = a.i) ∨ (sameEdge e a.o ∧ exitSide l = a.o)) := by
  obtain ⟨a,ha,rfl⟩ := step_of_mem he.1
  refine ⟨a,ha,rfl,?_⟩
  obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
  have hn := hs.clear
  rw [List.map_append,List.map_cons] at hn
  rcases side_choice (hs.steps a ha) he.2.1 with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    by_cases hn' : s = []
    · subst s; rfl
    let b := s.getLast hn'
    have hb : b ∈ s := List.getLast_mem hn'
    have hb' : b ∈ s ++ a :: t := List.mem_append_left _ hb
    have eq : b.o = a.i := hs.link.rel_getLast_head_of_append hn' (List.cons_ne_nil _ _)
    have hh := (hs.steps b hb').output.1
    rw [eq] at hh
    have ht := he.2.2 b.t (step_mem hb') (has_same hh h)
    have hm : b.t ∈ s.map Step.t := List.mem_map_of_mem hb
    rw [ht] at hm
    exact (List.disjoint_of_nodup_append hn hm List.mem_cons_self).elim
  · refine Or.inr (Or.inr ⟨h,?_⟩)
    cases t with
    | nil => simp [exitSide,List.getLast?_append_cons]
    | cons b t =>
      have hb : b ∈ s ++ a :: b :: t := by simp
      have eq : a.o = b.i := hs.link.right_of_append.rel
      have hh := (hs.steps b hb).input.1
      rw [← eq] at hh
      have ht := he.2.2 b.t (step_mem hb) (has_same hh h)
      have hm : b.t ∈ (b :: t).map Step.t := List.mem_map_of_mem List.mem_cons_self
      rw [ht] at hm
      exact ((List.nodup_cons.mp hn.of_append_right).1 hm).elim

theorem side_swap (f : Edge) (z : Plane) : side f.swap z = -side f z := by
  simp only [side, Prod.swap, det, PiLp.sub_apply]
  ring

theorem inward_same {f : Edge} (h : p.Inward f z) (he : sameEdge e f) : p.Inward e z := by
  rcases he with rfl | rfl
  · exact h
  intro u hu
  rw [side_swap,side_swap,neg_mul_neg]
  exact h u ⟨hu.1,hu.2.2,hu.2.1⟩

theorem strict (hs : Strip l) (hb : BetweenEnds l z) (hz : Along l z) :
    StrictIn (tris l) z := by
  intro p e he
  obtain ⟨a,ha,rfl,h⟩ := exposed_cases hs he
  have ho := hs.steps a ha
  rcases h with h | ⟨h,hi⟩ | ⟨h,he'⟩
  · exact inward_same (hz a ha) h
  · refine inward_same ?_ h
    intro u hu
    have hv := hu.1
    rw [(step_verts ho).1] at hv
    have eq : u = a.short.2 := by simpa [hu.2.1,hu.2.2] using hv
    rw [eq]
    exact mul_pos ho.forward (hi ▸ hb.1)
  · refine inward_same ?_ h
    intro u hu
    have hv := hu.1
    rw [(step_verts ho).2] at hv
    have eq : u = a.short.1 := by simpa [hu.2.1,hu.2.2] using hv
    rw [eq]
    exact mul_pos_of_neg_of_neg ho.back (he' ▸ hb.2)

end CC.G
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.G

variable {S : Finset Plane} {T A : Finset Tri} {l : Block} {p : Tri}
  {a : Step} {e : Edge} {P : Set Plane} {x y z : Plane}


theorem last_entry (hc : IsClosed P) (hx : x ∈ interior P) (hn : ¬ segment ℝ z x ⊆ P) :
    ∃ t ∈ Ioo (0 : ℝ) 1, atFrac z x t ∈ frontier P ∧
      ∃ᶠ u in 𝓝[<] t, atFrac z x u ∉ P := by
  let D := {u : ℝ | u < 1 ∧ atFrac z x u ∉ P}
  have ho : IsOpen D := isOpen_Iio.inter (hc.isOpen_compl.preimage (frac_cont z x))
  have h1 : atFrac z x 1 ∈ interior P := by simpa [atFrac] using hx
  rw [segment_eq_image] at hn
  obtain ⟨_,⟨v,hv,rfl⟩,h⟩ := Set.not_subset.mp hn
  change atFrac z x v ∉ P at h
  have hv' : v ∈ D := ⟨hv.2.lt_of_ne (fun he => h (interior_subset (he.symm ▸ h1))),h⟩
  have hne : D.Nonempty := ⟨v,hv'⟩
  have hbd : BddAbove D := ⟨1,fun _ hu => hu.1.le⟩
  let t := sSup D
  have hlt : ∀ u ∈ D, u < t := by
    intro u hu
    obtain ⟨w,hw,hw'⟩ := (show ∀ᶠ w in 𝓝 u, w ∈ D from ho.mem_nhds hu).exists_gt
    exact hw.trans_le (le_csSup hbd hw')
  have hf : ∃ᶠ u in 𝓝[<] t, atFrac z x u ∉ P := by
    intro hh
    obtain ⟨b,hb,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
    obtain ⟨u,hu,hbu⟩ := exists_lt_of_lt_csSup hne hb
    exact hsub (show u ∈ Ioo b t from ⟨hbu,hlt u hu⟩) hu.2
  have hi : atFrac z x t ∉ interior P := by
    intro ht
    have he := ((frac_cont z x).tendsto t).eventually (mem_interior_iff_mem_nhds.mp ht)
    obtain ⟨u,ha,hb⟩ := (hf.and_eventually (he.filter_mono nhdsWithin_le_nhds)).exists
    exact ha hb
  have ht : t < 1 := (show t ≤ 1 from csSup_le hne (fun _ hu => hu.1.le)).lt_of_ne
    (fun he => hi (he.symm ▸ h1))
  have hm : atFrac z x t ∈ P := by
    by_contra hh
    exact (lt_irrefl t) (hlt t ⟨ht,hh⟩)
  exact ⟨t,⟨hv.1.trans_lt (hlt v hv'),ht⟩,⟨subset_closure hm,hi⟩,hf⟩

theorem slit_zero (hx : x ∈ slit e) : side e x = 0 := by
  obtain ⟨u,v,_,_,h,rfl⟩ := hx
  change Q.turn e.1 e.2 _ = 0
  rw [Q.turn_mix _ _ _ _ _ _ h, Q.turn_left, Q.turn_right, mul_zero, mul_zero, add_zero]

theorem past_inside (hm : Mesh S T) (hl : Patches S T) (ht : A ⊆ T)
    (hz : StrictIn A z) (he : Exposed A p e) {t : ℝ} (hp : 0 < t)
    (hx : atFrac z x t ∈ slit e) : ∀ᶠ u in 𝓝[<] t, atFrac z x u ∈ region A := by
  obtain ⟨w,hw,_,_⟩ := hm.third p (ht he.1) e he.2.1
  have hi := hz p e he w hw
  have hb := hl.half p (ht he.1) e he.2.1 w hw _ hx
  have hs := slit_zero hx
  rw [side_frac] at hs
  filter_upwards [self_mem_nhdsWithin, (((frac_cont z x).tendsto t).mono_left
    (nhdsWithin_le_nhds (s := Iio t))).eventually hb] with u hu heq
  refine ⟨p,he.1,heq.mpr ?_⟩
  have hpos := mul_pos (sub_pos.mpr (show u < t from hu)) hi
  refine nonneg_of_mul_nonneg_right ?_ hp
  rw [side_frac]
  have he' : t * (side e w * ((1 - u) * side e z + u * side e x)) =
      (t - u) * (side e w * side e z) := by
    linear_combination u * side e w * hs
  rw [he']; exact hpos.le

theorem regular_segment (hm : Mesh S T) (hl : Patches S T) (ht : A ⊆ T)
    (hz : StrictIn A z) (hx : regular A z x) : segment ℝ z x ⊆ region A := by
  by_contra hn
  obtain ⟨t,h₁,h₂,h₃⟩ := last_entry (closed_region A) hx.1 hn
  rcases hl.front A ht _ h₂ with ⟨p,hp,hv⟩ | ⟨p,e,he,hs⟩
  · exact hx.2 t h₁ p hp hv
  obtain ⟨u,hu,hu'⟩ := (h₃.and_eventually (past_inside hm hl ht hz he h₁.1 hs)).exists
  exact hu hu'

theorem visible (hm : Mesh S T) (hl : Patches S T) (ht : A ⊆ T)
    (hz : StrictIn A z) : z ∈ Kernel (region A) := by
  intro p hp
  rw [segment_eq_image]
  rintro _ ⟨t,ht',rfl⟩
  let f (y : Plane) := atFrac z y t
  have hc : Continuous f := by unfold f atFrac; fun_prop
  have hsub : {y | regular A z y} ⊆ f ⁻¹' region A := by
    intro y hy
    apply regular_segment hm hl ht hz hy
    rw [segment_eq_image]
    exact ⟨t,ht',rfl⟩
  exact closure_minimal hsub ((closed_region A).preimage hc) (perturb hm ht z hp)

end CC.G
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.G

variable {S : Finset Plane} {T A : Finset Tri} {l : Block} {p : Tri}
  {a : Step} {e : Edge} {P : Set Plane} {x y z : Plane}


private theorem carry (hs : Strip l) (R : Edge → Prop) (hi : R (entry l))
    (hsucc : ∀ b ∈ l, R b.i → R b.o) (ha : a ∈ l) : R a.i := by
  have hc : l.IsChain (fun b c => R b.i → R c.i) := by
    refine hs.link.imp_of_mem_imp ?_
    intro b c hb _ h hi'
    rw [← show b.o = c.i from h]
    exact hsucc b hb hi'
  refine hc.induction (fun b => R b.i) l (fun _ _ h => h) ?_ a ha
  intro hn
  rw [entry,List.head?_eq_some_head hn] at hi
  exact hi

theorem endpoint_signs (hs : Strip l) (hg : Geometry l) (ha : a ∈ l) :
    axis l a.i.1 < 0 ∧ 0 < axis l a.i.2 ∧ axis l a.o.1 < 0 ∧ 0 < axis l a.o.2 := by
  let R (f : Edge) := axis l f.1 < 0 ∧ 0 < axis l f.2
  have hi : R (entry l) := by
    obtain ⟨b,hb,he⟩ := first_step hs
    have hn : (entry l).1 ≠ (entry l).2 := by rw [he]; exact (hs.steps b hb).input.1.2.2
    have hp : 0 < len (entry l) ^ 2 := sq_pos_of_pos (dist_pos.mpr hn)
    have hd : dot ((entry l).2 - (entry l).1) ((entry l).2 - (entry l).1) =
        len (entry l) ^ 2 := by
      simp only [dot,PiLp.sub_apply,len,Q.dist2]
      ring
    constructor
    · rw [axis,sub_self,show dot ((entry l).2 - (entry l).1) 0 = 0 by simp [dot]]
      linarith only [hp]
    · rw [axis,hd]
      linarith only [hp]
  have step : ∀ b ∈ l, R b.i → R b.o := by
    intro b hb h
    have hs' := hg.split b hb _ (right_mem_segment ℝ b.short.1 b.short.2)
    rcases (hs.steps b hb).move with ⟨hn,he⟩ | ⟨he,_⟩
    · have hl : b.left := hn
      exact ⟨by simpa only [Step.short, if_pos hl] using hs'.1 hl,he ▸ h.2⟩
    · have hl : ¬ b.left := fun hn => hn he
      exact ⟨he ▸ h.1,by simpa only [Step.short, if_neg hl] using hs'.2 hl⟩
  have h := carry hs R hi step ha
  exact ⟨h.1,h.2,step a ha h⟩

theorem vertex (hs : Strip l) (hp : p ∈ tris l) (hx : x ∈ p.verts) :
    x ∈ cut (entry l) ∨ x ∈ chains l := by
  obtain ⟨a,ha,rfl⟩ := step_of_mem hp
  let V (x : Plane) := x ∈ cut (entry l) ∨ x ∈ chains l
  let R (e : Edge) := V e.1 ∧ V e.2
  have hi : R (entry l) :=
    ⟨Or.inl (left_mem_segment ℝ _ _), Or.inl (right_mem_segment ℝ _ _)⟩
  have expand (b : Step) (hb : b ∈ l) (h : R b.i) : ∀ y ∈ b.t.verts, V y := by
    rw [(step_verts (hs.steps b hb)).1]
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl | rfl | rfl)
    · exact h.1
    · exact h.2
    exact Or.inr ⟨b,hb,right_mem_segment ℝ _ _⟩
  have step : ∀ b ∈ l, R b.i → R b.o := by
    intro b hb h
    have ho := (hs.steps b hb).output.1
    exact ⟨expand b hb h _ ho.1,expand b hb h _ ho.2.1⟩
  exact expand a ha (carry hs R hi step ha) _ hx

private theorem cut_zero (hx : x ∈ cut e) : side e x = 0 := by
  obtain ⟨u,v,_,_,h,rfl⟩ := hx
  change Q.turn e.1 e.2 _ = 0
  rw [Q.turn_mix _ _ _ _ _ _ h, Q.turn_left, Q.turn_right, mul_zero, mul_zero, add_zero]

private theorem cut_same {f : Edge} (he : sameEdge e f) (hx : x ∈ slit e) : x ∈ cut f := by
  rcases he with rfl | rfl
  · exact openSegment_subset_segment _ _ _ hx
  rw [cut,segment_symm]
  exact openSegment_subset_segment _ _ _ hx

theorem front_chain (hl : Patches S T) (ht : tris l ⊆ T) (hs : Strip l)
    (hx : x ∈ frontier (body l)) (hb : BetweenEnds l x) : x ∈ chains l := by
  have hn : x ∉ cut (entry l) := fun h => hb.1.ne' (cut_zero h)
  rcases hl.front _ ht x hx with ⟨p,hp,hv⟩ | ⟨p,e,he,h⟩
  · exact (vertex hs hp hv).resolve_left hn
  obtain ⟨a,ha,_,ha'⟩ := exposed_cases hs he
  rcases ha' with h' | ⟨h',hi⟩ | ⟨h',ho⟩
  · exact ⟨a,ha,cut_same h' h⟩
  · exact (hn (hi.symm ▸ cut_same h' h)).elim
  · exact (hb.2.ne (cut_zero (ho.symm ▸ cut_same h' h))).elim

theorem interior_between (hs : Strip l) (hg : Geometry l) (hx : x ∈ interior (body l)) :
    BetweenEnds l x := by
  have back (y : Plane) : ∃ t < (0 : ℝ), atFrac x y t ∈ body l := by
    have h : Tendsto (atFrac x y) (𝓝 0) (𝓝 x) := by
      simpa [atFrac] using (frac_cont x y).tendsto 0
    exact (h.eventually (mem_interior_iff_mem_nhds.mp hx)).exists_lt
  obtain ⟨h₁,h₂⟩ := hg.support x (interior_subset hx)
  constructor
  · obtain ⟨a,ha,hi⟩ := first_step hs
    obtain ⟨t,ht,hm⟩ := back a.short.2
    have h := (hg.support _ hm).1
    refine h₁.lt_of_ne fun he => ?_
    rw [side_frac,← he,mul_zero,zero_add,hi] at h
    exact (mul_neg_of_neg_of_pos ht (hs.steps a ha).forward).not_ge h
  · obtain ⟨a,ha,ho⟩ := last_step hs
    obtain ⟨t,ht,hm⟩ := back a.short.1
    have h := (hg.support _ hm).2
    refine h₂.lt_of_ne fun he => ?_
    rw [side_frac,he,mul_zero,zero_add,ho] at h
    exact (mul_pos_of_neg_of_neg ht (hs.steps a ha).back).not_ge h

theorem at_middle (hm : Mesh S T) (hl : Patches S T) (ht : tris l ⊆ T)
    (hs : Strip l) (hg : Geometry l) (ha : axis l z = 0) (hb : BetweenEnds l z) :
    z ∈ body l := by
  obtain ⟨x,r,hr,hx⟩ := has_inside hm ht hs
  have hz := visible hm hl ht (strict hs hb (hg.middle z ha hb))
  exact hz x (hx (Metric.mem_ball_self hr)) (left_mem_segment ℝ z x)

end CC.G
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.G

variable {S : Finset Plane} {T A : Finset Tri} {l : Block} {p : Tri}
  {a : Step} {e : Edge} {P : Set Plane} {x y z : Plane}


private theorem short_has (h : a.OK) : a.t.Has a.short := by
  have hn : a.short.1 ≠ a.short.2 := by
    rcases h.move with ⟨hl,_⟩ | ⟨hl,hr⟩
    · simpa only [Step.short, if_pos (show a.left from hl)] using hl
    · simpa only [Step.short, if_neg (show ¬ a.left from fun h => h hl)] using hr
  exact ⟨by rw [h.verts]; simp,by rw [h.verts]; simp,hn⟩

private theorem short_same (hs : Strip l) (hg : Geometry l) (ha : a ∈ l)
    {b : Step} (hb : b ∈ l) (he : b.t.Has a.short) : sameEdge a.short b.short := by
  have h₁ := hg.split a ha _ (left_mem_segment ℝ a.short.1 a.short.2)
  have h₂ := hg.split a ha _ (right_mem_segment ℝ a.short.1 a.short.2)
  have disallow (f : Edge) (hl : axis l f.1 < 0) (hr : 0 < axis l f.2) :
      ¬ sameEdge a.short f := by
    rintro (h | h)
    · rw [h] at h₁ h₂
      by_cases ham : a.left
      · exact hr.not_ge (h₂.1 ham).le
      exact hl.not_ge (h₁.2 ham).le
    · rw [h] at h₁ h₂
      by_cases ham : a.left
      · exact hr.not_ge (h₁.1 ham).le
      exact hl.not_ge (h₂.2 ham).le
  obtain ⟨hi,hj,ho,hk⟩ := endpoint_signs hs hg hb
  exact (side_choice (hs.steps b hb) he).resolve_right
    (not_or.mpr ⟨disallow b.i hi hj,disallow b.o ho hk⟩)

theorem short_outer (hm : Mesh S T) (ht : tris l ⊆ T) (hs : Strip l)
    (hg : Geometry l) (ha : a ∈ l) : Exposed (tris l) a.t a.short := by
  have hp := step_mem ha
  have he := short_has (hs.steps a ha)
  refine ⟨hp,he,?_⟩
  intro q hq hqe
  obtain ⟨b,hb,rfl⟩ := step_of_mem hq
  by_contra hn
  obtain ⟨x,r,hr,hx⟩ := has_inside hm ht hs
  obtain ⟨z,hz⟩ := hg.room x r hr hx
  have h : Along l z := (hz z (Metric.mem_ball_self (by positivity))).2
  obtain ⟨u,hu,_,_⟩ := hm.third _ (ht hp) _ he
  obtain ⟨v,hv,_,_⟩ := hm.third _ (ht hq) _ hqe
  have neg := hm.opp a.short a.t b.t ⟨ht hp,ht hq,Ne.symm hn,he,hqe⟩ u v hu hv
  have pos := mul_pos (h a ha u hu) (inward_same (h b hb) (short_same hs hg ha hb hqe) v hv)
  rw [mul_mul_mul_comm] at pos
  exact (mul_nonpos_of_nonpos_of_nonneg neg.le (mul_self_nonneg _)).not_gt pos

private theorem exposed_support (hm : Mesh S T) (ht : tris l ⊆ T)
    (hp : p ∈ tris l) (he : p.Has e)
    (h : ∀ u ∈ body l, ∀ v ∈ body l, 0 ≤ side e u * side e v) :
    Exposed (tris l) p e := by
  refine ⟨hp,he,?_⟩
  intro q hq hqe
  by_contra hn
  obtain ⟨u,hu,_,_⟩ := hm.third _ (ht hp) _ he
  obtain ⟨v,hv,_,_⟩ := hm.third _ (ht hq) _ hqe
  have neg := hm.opp e p q ⟨ht hp,ht hq,Ne.symm hn,he,hqe⟩ u v hu hv
  exact neg.not_ge (h u ⟨p,hp,subset_convexHull ℝ _ hu.1⟩
    v ⟨q,hq,subset_convexHull ℝ _ hv.1⟩)

theorem ends_outer (hm : Mesh S T) (ht : tris l ⊆ T) (hs : Strip l) (hg : Geometry l) :
    (∃ p, Exposed (tris l) p (entry l)) ∧ (∃ p, Exposed (tris l) p (exitSide l)) := by
  constructor
  · obtain ⟨b,hb,he⟩ := first_step hs
    refine ⟨b.t,exposed_support hm ht (step_mem hb) ?_ ?_⟩
    · rw [he]; exact (hs.steps b hb).input.1
    exact fun u hu v hv => mul_nonneg (hg.support u hu).1 (hg.support v hv).1
  · obtain ⟨b,hb,he⟩ := last_step hs
    refine ⟨b.t,exposed_support hm ht (step_mem hb) ?_ ?_⟩
    · rw [he]; exact (hs.steps b hb).output.1
    exact fun u hu v hv => mul_nonneg_of_nonpos_of_nonpos (hg.support u hu).2 (hg.support v hv).2

theorem boundary (hm : Mesh S T) (hl : Patches S T) (ht : tris l ⊆ T)
    (hs : Strip l) (hg : Geometry l) :
    ∀ p ∈ tris l, p.verts ⊆ frontier (body l) := by
  intro p hp x hx
  rcases vertex hs hp hx with he | ⟨b,hb,he⟩
  · obtain ⟨q,hq⟩ := (ends_outer hm ht hs hg).1
    exact hl.outer _ ht q _ hq he
  exact hl.outer _ ht _ _ (short_outer hm ht hs hg hb) he

end CC.G
end

end

section
open Set OMA.S_mo_510489
namespace CC.G
variable {S : Finset Plane} {T : Finset Tri} {l : Block} {x y : Plane}

theorem half_walk (hl : Patches S T) (ht : tris l ⊆ T) (hs : Strip l) (hg : Geometry l)
    (hx : x ∈ body l) (hy : y ∈ body l) (hb : ∀ z ∈ segment ℝ x y, BetweenEnds l z)
    (ha : 0 ≤ axis l x * axis l y) : Walk (body l) x y (2 * dist x y) := by
  by_cases hn : segment ℝ x y ⊆ body l
  · exact (Walk.line hn).weaken (by linarith only [dist_nonneg (x := x) (y := y)])
  obtain ⟨p, hp, q, hq, fp, fq, hxp, hqy, hd⟩ :=
    trim (closed_region (tris l)) hx hy hn
  have cp := front_chain hl ht hs fp (hb p hp)
  have cq := front_chain hl ht hs fq (hb q hq)
  have hw := same_chain hs hg cp cq (chain_strict_sign hg ha hp hq cp cq)
  refine (((Walk.line hxp).join hw).join (Walk.line hqy)).weaken ?_
  linarith only [hd, dist_nonneg (x := x) (y := p), dist_nonneg (x := q) (y := y)]

theorem short_walk (hm : Mesh S T) (hl : Patches S T) (ht : tris l ⊆ T)
    (hs : Strip l) (hg : Geometry l) (hx : x ∈ interior (body l)) (hy : y ∈ interior (body l)) :
    Walk (body l) x y (2 * dist x y) := by
  have hb : ∀ z ∈ segment ℝ x y, BetweenEnds l z := fun _ hz =>
    between_segment (interior_between hs hg hx) (interior_between hs hg hy) hz
  rcases le_or_gt 0 (axis l x * axis l y) with ha | ha
  · exact half_walk hl ht hs hg (interior_subset hx) (interior_subset hy) hb ha
  obtain ⟨z, hz, hzero⟩ := axis_crossing ha
  have hmz := at_middle hm hl ht hs hg hzero (hb z hz)
  have hseg := convex_segment (𝕜 := ℝ) x y
  have h₁ := hseg.segment_subset (left_mem_segment ℝ x y) hz
  have h₂ := hseg.segment_subset hz (right_mem_segment ℝ x y)
  have wx := half_walk hl ht hs hg (interior_subset hx) hmz
    (fun p hp => hb p (h₁ hp)) (by rw [hzero, mul_zero])
  have wy := half_walk hl ht hs hg hmz (interior_subset hy)
    (fun p hp => hb p (h₂ hp)) (by rw [hzero, zero_mul])
  exact (wx.join wy).weaken (by rw [← mul_add, dist_add_dist_of_mem_segment hz])

theorem strip_room (hm : Mesh S T) (hl : Patches S T) (ht : tris l ⊆ T)
    (hs : Strip l) (hg : Geometry l) {r : ℝ} (hr : 0 < r) (hx : Metric.ball x r ⊆ body l) :
    ∃ q, Metric.ball q (r / 20) ⊆ Kernel (body l) := by
  obtain ⟨q, hq⟩ := hg.room x r hr hx
  exact ⟨q, fun z hz => visible hm hl ht (strict hs (hq z hz).1 (hq z hz).2)⟩

theorem good (hm : Mesh S T) (hl : Patches S T) (ht : tris l ⊆ T)
    (hb : IsBlock l) (geo : Strip l → Geometry l) : Good l := by
  rcases hb with hs | ⟨a,rfl,_⟩
  · exact ⟨boundary hm hl ht hs (geo hs), fun _ hx _ hy => short_walk hm hl ht hs (geo hs) hx hy,
      fun _ _ hr hx => strip_room hm hl ht hs (geo hs) hr hx⟩
  · exact singleton_good hm hl (ht (by simp [tris]))

end CC.G

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace F
variable {S : Finset Plane} {l : Block} {a : Step} {e : Edge} {z x : Plane} {r : ℝ}

def vec (e : Edge) := e.2 - e.1
def mid (e : Edge) := (2 : ℝ)⁻¹ • (e.1 + e.2)
def nrm (a : Step) := a.t.o - mid a.short
def dir (a : Step) := if a.left then nrm a else -nrm a
def ends (l : Block) (e : Edge) := ∃ a ∈ l, e = a.i ∨ e = a.o

structure Data (S : Finset Plane) (l : Block) : Prop where
  strip : Strip l
  travel : Travel l
  sound : ∀ a ∈ l, a.t.Sound S
  metrics : ∀ a ∈ l, a.t.Metrics

end F
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.F
namespace Calc

theorem vec_norm (e : Edge) : ‖vec e‖ = len e := by
  rw [vec, len, dist_comm, dist_eq_norm]

theorem norm_sq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem gram (u v : Plane) : det u v ^ 2 + dot u v ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
  rw [mul_pow, norm_sq, norm_sq]
  unfold det dot
  ring

theorem dot_le (u v : Plane) : |dot u v| ≤ ‖u‖ * ‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, ← gram]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem dot_sub (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, PiLp.sub_apply]
  ring

theorem det_sub (u v w : Plane) : det (u - v) w = det u w - det v w := by
  simp only [det, PiLp.sub_apply]
  ring

theorem mixed (u v w : Plane) :
    det u w * det v w + dot u w * dot v w = dot u v * ‖w‖ ^ 2 := by
  rw [norm_sq]
  unfold det dot
  ring

end Calc

theorem det_le (u v : Plane) : |det u v| ≤ ‖u‖ * ‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, ← Calc.gram]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem perpendicular (u v w : Plane) (hv : dot v w = 0)
    (hu : 0 < dot u v) (hw : 0 < det u w) :
    det v w = ‖v‖ * ‖w‖ ∧ det u w * ‖v‖ = dot u v * ‖w‖ := by
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro hz
    simp [hz, det] at hw)
  have h := Calc.mixed u v w
  rw [hv, mul_zero, add_zero] at h
  have hpos : 0 < det v w :=
    (mul_pos_iff_of_pos_left hw).mp (h.symm ▸ mul_pos hu (pow_pos hp 2))
  have heq : det v w = ‖v‖ * ‖w‖ := by
    apply (sq_eq_sq₀ hpos.le (by positivity)).mp
    simpa only [hv, zero_pow (by decide : 2 ≠ 0), add_zero] using Calc.gram v w
  rw [heq, ← mul_assoc, sq, ← mul_assoc] at h
  exact ⟨heq, mul_right_cancel₀ hp.ne' h⟩

theorem tangent (u v w : Plane) (hu : 0 < ‖u‖) (hv : ‖v - u‖ ≤ ‖u‖ / 4)
    (hw : det v w = ‖v‖ * ‖w‖) : ‖u‖ * ‖w‖ ≤ 2 * det u w := by
  have h := (le_abs_self _).trans (det_le (v - u) w)
  rw [Calc.det_sub, hw] at h
  have hn := norm_sub_norm_le u v
  rw [norm_sub_rev u v] at hn
  have bound : ‖u‖ ≤ 2 * (‖v‖ - ‖v - u‖) := by linarith only [hu, hn, hv]
  linarith only [h, mul_le_mul_of_nonneg_right bound (norm_nonneg w)]

namespace Calc

/-- Rotate the reference radius through a positive right angle and normalize it. -/
theorem unit_tangent (u : Plane) (hu : 0 < ‖u‖) :
    ∃ t : Plane, ‖t‖ ≤ 1 ∧ ∀ v w : Plane,
      ‖v - u‖ ≤ ‖u‖ / 4 → det v w = ‖v‖ * ‖w‖ → ‖w‖ ≤ 2 * dot t w := by
  let p : Plane := !₂[-u 1, u 0]
  have hp : ‖p‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hu.le).mp
    rw [norm_sq, norm_sq]
    dsimp [p]
    ring
  refine ⟨‖u‖⁻¹ • p, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), hp,
      inv_mul_cancel₀ hu.ne']
  intro v w hv hw
  have hd : dot (‖u‖⁻¹ • p) w = det u w / ‖u‖ := by
    simp only [dot, det, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
    dsimp [p]
    ring
  rw [hd, ← mul_div_assoc, le_div_iff₀ hu, mul_comm]
  exact tangent u v w hu hv hw

end Calc
end CC.F
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.F
variable {S : Finset Plane} {l : Block} {a : Step} {e : Edge} {z x : Plane} {r : ℝ}

namespace Calc

theorem circle (e : Edge) (p : Plane) (he : dist e.1 p = dist e.2 p) :
    dot (p - mid e) (vec e) = 0 ∧
    dot (vec e) (p - e.1) = len e ^ 2 / 2 ∧
    dot (vec e) (e.2 - p) = len e ^ 2 / 2 := by
  have h := congrArg (fun t : ℝ => t ^ 2) he
  change dist e.1 p ^ 2 = dist e.2 p ^ 2 at h
  rw [dist_eq_norm, dist_eq_norm, norm_sq, norm_sq] at h
  rw [← vec_norm, norm_sq]
  simp only [dot, mid, vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h]

theorem long_lb (h : Data S l) (ha : a ∈ l) (he : a.t.Long e) :
    49 * W l ≤ len e := by
  have m := h.metrics a ha
  have hcost := (h.strip.cost a ha).trans m.budget
  linarith only [hcost, m.far e (h.strip.steps a ha).thin he]

theorem travel (h : Data S l) (he : ends l e) {f : Edge} (hf : ends l f) :
    dist e.1 f.1 + dist e.2 f.2 ≤ W l := by
  obtain ⟨a, ha, h₁⟩ := he
  obtain ⟨b, hb, h₂⟩ := hf
  exact (h.travel a ha b hb).2 e h₁ f h₂

theorem input (ha : a ∈ l) : ends l a.i := ⟨a, ha, Or.inl rfl⟩
theorem output (ha : a ∈ l) : ends l a.o := ⟨a, ha, Or.inr rfl⟩

theorem short_le (h : Data S l) (ha : a ∈ l) : len a.short ≤ W l := by
  have d := travel h (input ha) (output ha)
  unfold Step.short
  split
  · exact (le_add_of_nonneg_right dist_nonneg).trans d
  · exact (le_add_of_nonneg_left dist_nonneg).trans d

end Calc

theorem limits (h : Data S l) (ha : a ∈ l) :
    0 < W l ∧ 49 * W l ≤ len a.i ∧ 80 * W l * a.t.R ≤ len a.i ^ 2 ∧
    len a.short ≤ W l := by
  have m := h.metrics a ha
  have ok := h.strip.steps a ha
  have hs := Calc.short_le h ha
  have hw : 0 < W l := (show 0 < len a.short by rw [ok.small]; exact m.pos).trans_le hs
  refine ⟨hw, Calc.long_lb h ha ok.input, ?_, hs⟩
  have hr := (h.sound a ha).pos
  have hd := m.pos.trans_le m.sd
  have hi : 0 ≤ len a.i := dist_nonneg
  have hc := (le_div_iff₀ (by positivity : 0 < 100 * a.t.R)).mp
    (show W l ≤ a.t.d ^ 2 / (100 * a.t.R) from h.strip.cost a ha)
  have hf := (sq_le_sq₀ (by positivity : 0 ≤ 49 * a.t.d)
    (by positivity : 0 ≤ 50 * len a.i)).mpr (m.far a.i ok.thin ok.input)
  linarith only [hc, hf, sq_nonneg a.t.d]

namespace Calc

theorem short_vertices (ok : a.OK) : a.short.1 ∈ a.t.verts ∧ a.short.2 ∈ a.t.verts := by
  rw [ok.verts]
  simp

theorem mid_err (e : Edge) (p : Plane) :
    ‖(p - mid e) - (p - e.1)‖ ≤ len e := by
  have eq : (p - mid e) - (p - e.1) = (2 : ℝ)⁻¹ • (e.1 - e.2) := by
    unfold mid
    module
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
    ← dist_eq_norm, len]
  linarith only [dist_nonneg (x := e.1) (y := e.2)]

end Calc

theorem normal (h : Data S l) (ha : a ∈ l) :
    dot (dir a) (vec a.short) = 0 ∧ ‖dir a‖ ≤ a.t.R ∧
      ‖nrm a - (a.t.o - a.short.1)‖ ≤ W l := by
  have hs := h.sound a ha
  obtain ⟨hp,hq⟩ := Calc.short_vertices (h.strip.steps a ha)
  have ho : dot (nrm a) (vec a.short) = 0 :=
    (Calc.circle a.short a.t.o ((hs.circle _ hp).trans (hs.circle _ hq).symm)).1
  have hm : mid a.short ∈ a.t.face := by
    rw [mid, smul_add]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
      (by norm_num) (by norm_num) (by norm_num)
  have hd : ‖nrm a‖ ≤ a.t.R := by
    rw [nrm, ← dist_eq_norm, dist_comm]
    exact (h.metrics a ha).within _ hm
  refine ⟨?_, ?_, (Calc.mid_err a.short a.t.o).trans (Calc.short_le h ha)⟩
  · unfold dir
    split
    · exact ho
    · simp only [dot, PiLp.neg_apply] at ho ⊢
      linarith only [ho]
  · unfold dir
    split <;> simpa only [norm_neg] using hd

namespace Calc

theorem sign_err (h : Data S l) (ha : a ∈ l) :
    ‖dir a - (if a.left then a.t.o - a.i.1 else a.i.2 - a.t.o)‖ ≤ W l := by
  have hmid := (normal h ha).2.2
  by_cases hm : a.left
  · simpa only [dir, Step.short, if_pos hm] using hmid
  · have eq : -nrm a - (a.i.2 - a.t.o) = -(nrm a - (a.t.o - a.i.2)) := by abel
    rw [dir, if_neg hm, if_neg hm, eq, norm_neg]
    simpa only [Step.short, if_neg hm] using hmid

theorem det_move (a : Step) : det (vec a.i) (vec a.short) = side a.i a.short.2 := by
  by_cases hm : a.left
  · simp only [vec, Step.short, if_pos hm, side]
  · simp only [vec, Step.short, if_neg hm, side, det, PiLp.sub_apply]
    ring

end Calc

theorem chord (h : Data S l) (ha : a ∈ l) :
    len a.i ^ 2 / 4 ≤ dot (vec a.i) (dir a) ∧ 0 < det (vec a.i) (vec a.short) := by
  have ok := h.strip.steps a ha
  refine ⟨?_, by rw [Calc.det_move]; exact ok.forward⟩
  obtain ⟨hw, hl, _, _⟩ := limits h ha
  have hs := h.sound a ha
  have hc := (Calc.circle a.i a.t.o
    ((hs.circle _ ok.input.1.1).trans (hs.circle _ ok.input.1.2.1).symm)).2
  let p := if a.left then a.t.o - a.i.1 else a.i.2 - a.t.o
  have hp : dot (vec a.i) p = len a.i ^ 2 / 2 := by
    unfold p
    split
    · exact hc.1
    · exact hc.2
  have herr : ‖p - dir a‖ ≤ W l := by
    rw [norm_sub_rev]
    exact Calc.sign_err h ha
  have hi : 0 ≤ len a.i := dist_nonneg
  have hd := (le_abs_self _).trans (Calc.dot_le (vec a.i) (p - dir a))
  rw [Calc.dot_sub, hp, Calc.vec_norm] at hd
  linarith only [hd, mul_le_mul_of_nonneg_left herr hi,
    mul_le_mul_of_nonneg_left hl hi, sq_nonneg (len a.i)]

theorem rise (h : Data S l) (ha : a ∈ l) :
    12 * W l * len a.short < det (vec a.i) (vec a.short) ∧
      det (dir a) (vec a.short) = ‖dir a‖ * len a.short := by
  obtain ⟨hw, _, hl, _⟩ := limits h ha
  obtain ⟨hn, hr, _⟩ := normal h ha
  obtain ⟨hd, hf⟩ := chord h ha
  have hp := (h.sound a ha).pos
  have hs : 0 < len a.short := by
    rw [(h.strip.steps a ha).small]
    exact (h.metrics a ha).pos
  have hwr := mul_pos hw hp
  have hdot : 12 * W l * a.t.R < dot (vec a.i) (dir a) := by
    linarith only [hwr, hl, hd]
  have hpos : 0 < dot (vec a.i) (dir a) :=
    lt_trans (by positivity) hdot
  obtain ⟨hdet, hmul⟩ := perpendicular _ _ _ hn hpos hf
  rw [Calc.vec_norm] at hdet hmul
  refine ⟨(mul_lt_mul_iff_left₀ hp).mp ?_, hdet⟩
  calc
    _ = 12 * W l * a.t.R * len a.short := by ring
    _ < dot (vec a.i) (dir a) * len a.short := mul_lt_mul_of_pos_right hdot hs
    _ = _ := hmul.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hf.le

end CC.F
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.F
variable {S : Finset Plane} {l : Block} {a : Step} {e : Edge} {z x : Plane} {r : ℝ}

namespace Calc

theorem diff_le (p q u v : Plane) :
    ‖(p - q) - (u - v)‖ ≤ dist p u + dist q v := by
  rw [show (p - q) - (u - v) = p - u - (q - v) by abel, dist_eq_norm, dist_eq_norm]
  exact norm_sub_le _ _

theorem mid_le {f : Edge} {w : ℝ} (hd : dist e.1 f.1 + dist e.2 f.2 ≤ w) :
    dist (mid e) (mid f) ≤ w := by
  rw [dist_eq_norm, mid, mid, ← smul_sub, norm_smul, Real.norm_eq_abs,
    show e.1 + e.2 - (f.1 + f.2) = (e.1 - f.1) + (e.2 - f.2) by abel]
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    ((norm_add_le _ _).trans hd)

theorem side_diff (e : Edge) (p q : Plane) :
    side e p - side e q = det (vec e) (p - q) := by
  simp only [side, vec, det, PiLp.sub_apply]
  ring

end Calc

theorem nearby (h : Data S l) (he : ends l e) {f : Edge} (hf : ends l f) :
    49 * W l ≤ len e ∧ 0 < len e ∧ ‖vec e - vec f‖ ≤ W l ∧ dist (mid e) (mid f) ≤ W l := by
  have hd := Calc.travel h he hf
  have hv : ‖vec e - vec f‖ ≤ W l :=
    (Calc.diff_le e.2 e.1 f.2 f.1).trans ((add_comm _ _).trans_le hd)
  obtain ⟨a, ha, he⟩ := he
  have ok := h.strip.steps a ha
  have hl : a.t.Long e := he.elim (fun h => h.symm ▸ ok.input) (fun h => h.symm ▸ ok.output)
  exact ⟨Calc.long_lb h ha hl, (h.metrics a ha).pos.trans hl.2, hv, Calc.mid_le hd⟩

theorem progress (h : Data S l) (ha : a ∈ l) (he : ends l e) :
    side e a.i.1 ≤ side e a.o.1 ∧ side e a.i.2 ≤ side e a.o.2 := by
  have hv := (nearby h (Calc.input ha) he).2.2.1
  have hs : 0 ≤ len a.short := dist_nonneg
  have hd := (le_abs_self _).trans (det_le (vec a.i - vec e) (vec a.short))
  rw [Calc.det_sub, Calc.vec_norm] at hd
  have hm : side e a.short.1 ≤ side e a.short.2 := by
    rw [← sub_nonneg, Calc.side_diff]
    change 0 ≤ det (vec e) (vec a.short)
    linarith only [(rise h ha).1, hd, mul_le_mul_of_nonneg_right hv hs,
      mul_nonneg (limits h ha).1.le hs]
  rcases (h.strip.steps a ha).move with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp only [Step.short, if_pos (show a.left from h₁)] at hm
    exact ⟨hm, (congrArg (side e) h₂).le⟩
  · simp only [Step.short, if_neg (show ¬a.left from not_not.mpr h₁)] at hm
    exact ⟨(congrArg (side e) h₁).le, hm⟩

theorem align (h : Data S l) (ha : a ∈ l) {b : Step} (hb : b ∈ l) :
    ‖dir a - (if a.left then b.t.o - b.i.1 else b.i.2 - b.t.o)‖ ≤ 3 * W l := by
  have hc := (h.travel a ha b hb).1
  have he := Calc.travel h (Calc.input ha) (Calc.input hb)
  let p := if a.left then a.t.o - a.i.1 else a.i.2 - a.t.o
  let q := if a.left then b.t.o - b.i.1 else b.i.2 - b.t.o
  have hp : ‖dir a - p‖ ≤ W l := Calc.sign_err h ha
  have hq : ‖p - q‖ ≤ 2 * W l := by
    unfold p q
    split
    · refine (Calc.diff_le _ _ _ _).trans ?_
      linarith only [hc, he, show 0 ≤ dist a.i.2 b.i.2 from dist_nonneg]
    · refine (Calc.diff_le _ _ _ _).trans ?_
      linarith only [hc, he, show 0 ≤ dist a.i.1 b.i.1 from dist_nonneg]
  have ht := dist_triangle (dir a) p q
  simp only [dist_eq_norm] at ht
  change ‖dir a - q‖ ≤ 3 * W l
  linarith only [ht, hp, hq]

theorem projection (h : Data S l) :
    ∃ u v : Plane, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
      ∀ a ∈ l, dist a.i.1 a.o.1 ≤ 2 * dot u (a.o.1 - a.i.1) ∧
        dist a.i.2 a.o.2 ≤ 2 * dot v (a.o.2 - a.i.2) := by
  let b := l.head h.strip.ne
  have hb : b ∈ l := List.head_mem h.strip.ne
  have hs := h.sound b hb
  have hi := (h.strip.steps b hb).input.1
  have m := h.metrics b hb
  have hw : 3 * W l ≤ b.t.R / 4 := by
    linarith only [(h.strip.cost b hb).trans m.budget, m.diam, hs.pos]
  have hp : ‖b.t.o - b.i.1‖ = b.t.R := by
    rw [← dist_eq_norm, dist_comm, hs.circle _ hi.1]
  have hq : ‖b.i.2 - b.t.o‖ = b.t.R := by
    rw [← dist_eq_norm, hs.circle _ hi.2.1]
  obtain ⟨u, hu, hleft⟩ := Calc.unit_tangent (b.t.o - b.i.1) (hp.symm ▸ hs.pos)
  obtain ⟨v, hv, hright⟩ := Calc.unit_tangent (b.i.2 - b.t.o) (hq.symm ▸ hs.pos)
  refine ⟨u, v, hu, hv, ?_⟩
  intro a ha
  have hd := (rise h ha).2
  rw [← Calc.vec_norm] at hd
  have hn := align h ha hb
  rcases (h.strip.steps a ha).move with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hm : a.left := h₁
    rw [if_pos hm] at hn
    have hx := hleft (dir a) (vec a.short) (by rw [hp]; exact hn.trans hw) hd
    rw [Calc.vec_norm] at hx
    refine ⟨?_, by simp [h₂, dot]⟩
    simpa only [Step.short, if_pos hm, vec, len] using hx
  · have hm : ¬a.left := not_not.mpr h₁
    rw [if_neg hm] at hn
    have hx := hright (dir a) (vec a.short) (by rw [hq]; exact hn.trans hw) hd
    rw [Calc.vec_norm] at hx
    refine ⟨by simp [h₁, dot], ?_⟩
    simpa only [Step.short, if_neg hm, vec, len] using hx

namespace Calc

theorem axis_sq (l : Block) (z : Plane) :
    axis l z = (dist z (entry l).1 ^ 2 - dist z (entry l).2 ^ 2) / 2 := by
  simp only [axis, len, dist_eq_norm, norm_sq, dot, PiLp.sub_apply]
  ring

theorem close_on_cut {p : Plane} (ha : dist e.1 p ≤ r) (hb : dist e.2 p ≤ r)
    (hz : z ∈ cut e) : dist z p ≤ r :=
  Metric.mem_closedBall.mp ((convex_closedBall p r).segment_subset
    (Metric.mem_closedBall.mpr ha) (Metric.mem_closedBall.mpr hb) hz)

end Calc

theorem split (h : Data S l) (ha : a ∈ l) (hz : z ∈ cut a.short) :
    (a.left → axis l z < 0) ∧ (¬ a.left → 0 < axis l z) := by
  have he : ends l (entry l) := by
    rw [entry, List.head?_eq_some_head h.strip.ne]
    exact Calc.input (List.head_mem h.strip.ne)
  have hi := Calc.travel h (Calc.input ha) he
  have ho := Calc.travel h (Calc.output ha) he
  have hl := (nearby h he he).1
  have hw := (limits h ha).1
  have ht : len (entry l) ≤ dist z (entry l).1 + dist z (entry l).2 :=
    dist_triangle_left _ _ _
  rw [Calc.axis_sq]
  constructor
  · intro hm
    rw [Step.short, if_pos hm] at hz
    have hc : dist z (entry l).1 ≤ W l :=
      Calc.close_on_cut (e := (a.i.1, a.o.1))
        ((le_add_of_nonneg_right dist_nonneg).trans hi)
        ((le_add_of_nonneg_right dist_nonneg).trans ho) hz
    have hd : dist z (entry l).1 < dist z (entry l).2 := by linarith only [hl, hw, ht, hc]
    linarith only [(sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hd]
  · intro hm
    rw [Step.short, if_neg hm] at hz
    have hc : dist z (entry l).2 ≤ W l :=
      Calc.close_on_cut (e := (a.i.2, a.o.2))
        ((le_add_of_nonneg_left dist_nonneg).trans hi)
        ((le_add_of_nonneg_left dist_nonneg).trans ho) hz
    have hd : dist z (entry l).2 < dist z (entry l).1 := by linarith only [hl, hw, ht, hc]
    linarith only [(sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hd]

end CC.F
end

end

section
open Set OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.F
variable {S : Finset Plane} {l : Block} {z : Plane}

theorem pv_entry (h : Strip l) : ends l (entry l) := by
  rw [entry, List.head?_eq_some_head h.ne]
  exact Calc.input (List.head_mem h.ne)

theorem pv_exit (h : Strip l) : ends l (exitSide l) := by
  rw [exitSide, List.getLast?_eq_some_getLast h.ne]
  exact Calc.output (List.getLast_mem h.ne)

theorem pv_side_mid (e : Edge) (x y : Plane) :
    side e (mid (x,y)) = (side e x + side e y) / 2 := by
  simp only [side, mid, det, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

theorem pv_zero (e : Edge) : side e e.1 = 0 ∧ side e e.2 = 0 := by
  simp [side, det, mul_comm]

theorem pv_mid_zero (e : Edge) : side e (mid e) = 0 := by
  rw [pv_side_mid e e.1 e.2, (pv_zero e).1, (pv_zero e).2, add_zero, zero_div]

private theorem pv_axis_dot (hx : axis l z = 0) :
    dot (vec (entry l)) (z - mid (entry l)) = 0 := by
  rw [axis, ← Calc.vec_norm, Calc.norm_sq] at hx
  simp only [dot, vec, mid, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hx ⊢
  linarith only [hx]

private theorem pv_distance {t d w b : ℝ} (h : t * b < w * b + d * w)
    (hw : 0 ≤ w) (ht : 49 * w ≤ t) (hd : d ≤ t + w) : b ≤ 2 * w := by
  by_contra! hb
  have hp : 0 ≤ t - w := by linarith only [hw, ht]
  linarith only [h, mul_nonneg hp (sub_nonneg.mpr hb.le),
    mul_le_mul_of_nonneg_right ht hw, mul_le_mul_of_nonneg_right hd hw, sq_nonneg w]

theorem pv_side_le (e : Edge) (x y : Plane) :
    side e x - side e y ≤ len e * dist x y := by
  rw [Calc.side_diff, dist_eq_norm, ← Calc.vec_norm]
  exact (le_abs_self _).trans (det_le _ _)

/-- On the perpendicular bisector the first determinant measures distance exactly. -/
private theorem pv_height (hx : axis l z = 0) (hz : 0 < side (entry l) z)
    (hp : 0 < len (entry l)) :
    det (vec (entry l)) (z - mid (entry l)) = len (entry l) * dist z (mid (entry l)) := by
  rw [← Calc.vec_norm, dist_eq_norm]
  have hdot : 0 < dot (vec (entry l)) (vec (entry l)) := by
    have hsq := sq_pos_of_pos hp
    rw [← Calc.vec_norm, Calc.norm_sq] at hsq
    simpa only [dot, sq] using hsq
  have hd : 0 < det (vec (entry l)) (z - mid (entry l)) := by
    rw [← Calc.side_diff, pv_mid_zero, sub_zero]
    exact hz
  exact (perpendicular _ _ _ (pv_axis_dot hx) hdot hd).1

theorem central (h : Data S l) (hx : axis l z = 0) (hz : BetweenEnds l z) :
    dist z (mid (entry l)) ≤ 2 * W l := by
  let E := entry l
  let D := exitSide l
  obtain ⟨ht, hp, hv, hm⟩ := nearby h (pv_entry h.strip) (pv_exit h.strip)
  have hw := dist_nonneg.trans hm
  have hd : len D ≤ len E + W l := by
    rw [← Calc.vec_norm, ← Calc.vec_norm E]
    rw [norm_sub_rev] at hv
    exact (norm_le_norm_sub_add _ (vec E)).trans (by rw [add_comm]; gcongr)
  refine pv_distance ?_ hw ht hd
  have he : det (vec E - vec D) (z - mid E) ≤ W l * dist z (mid E) := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans ((det_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
  have hm' : side D (mid D) - side D (mid E) ≤ len D * W l :=
    (pv_side_le _ _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_comm _ _).trans_le hm) (show 0 ≤ len D from dist_nonneg))
  rw [Calc.det_sub, pv_height hx hz.1 hp, ← Calc.side_diff] at he
  rw [pv_mid_zero] at hm'
  linarith only [he, hm', hz.2]

end CC.F
end

end

section
open Set OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.F
variable {S : Finset Plane} {l : Block} {a : Step} {e f : Edge} {z : Plane}

/-- A quantity that increases through each move stays between its terminal values. -/
private theorem pv_chain (c : Edge → ℝ) (hl : l.IsChain Step.Link)
    (hm : ∀ a ∈ l, c a.i ≤ c a.o) (hf : ends l f) :
    c (entry l) ≤ c f ∧ c f ≤ c (exitSide l) := by
  induction l generalizing f with
  | nil =>
    obtain ⟨a, ha, _⟩ := hf
    exact (List.not_mem_nil ha).elim
  | cons a l ih =>
    have ha := hm a List.mem_cons_self
    obtain ⟨d, hd, hf⟩ := hf
    cases l with
    | nil =>
      rw [List.mem_singleton] at hd
      subst d
      rcases hf with rfl | rfl
      · exact ⟨le_rfl, ha⟩
      · exact ⟨ha, le_rfl⟩
    | cons b t =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hl
      have tail := fun {g : Edge} (hg : ends (b :: t) g) =>
        ih ht (fun u hu => hm u (List.mem_cons_of_mem a hu)) hg
      have hb : ends (b :: t) a.o := ⟨b, List.mem_cons_self, Or.inl hab⟩
      have hlast := (tail hb).2
      have hfirst : c a.i ≤ c (entry (b :: t)) := by
        change c a.i ≤ c b.i
        rw [← show a.o = b.i from hab]
        exact ha
      have hend : exitSide (a :: b :: t) = exitSide (b :: t) := by
        simp only [exitSide, List.getLast?_cons_cons]
      rw [hend]
      rcases List.mem_cons.mp hd with rfl | hd
      · rcases hf with rfl | rfl
        · exact ⟨le_rfl, ha.trans hlast⟩
        · exact ⟨ha, hlast⟩
      · obtain ⟨hp, hq⟩ := tail (g := f) ⟨d, hd, hf⟩
        exact ⟨hfirst.trans hp, hq⟩

private theorem pv_convex (e : Edge) (p q : ℝ) :
    Convex ℝ {u | side e u ∈ Icc p q} := by
  intro x hx y hy s t hs ht hst
  have h : side e (s • x + t • y) = s * side e x + t * side e y := by
    rw [show s = 1 - t from eq_sub_of_add_eq hst]
    simp only [side, det, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  change side e (s • x + t • y) ∈ Icc p q
  rw [h]
  exact (convex_Icc p q) hx hy hs ht hst

private theorem pv_vertices (ha : a.OK) {P : Set Plane}
    (hi : a.i.1 ∈ P ∧ a.i.2 ∈ P) (ho : a.o.1 ∈ P ∧ a.o.2 ∈ P) :
    a.t.verts ⊆ P := by
  rw [ha.verts]
  by_cases hl : a.left
  · simp only [Step.short, Step.fixedPt, if_pos hl, insert_subset_iff, singleton_subset_iff]
    exact ⟨hi.1, ho.1, hi.2⟩
  · simp only [Step.short, Step.fixedPt, if_neg hl, insert_subset_iff, singleton_subset_iff]
    exact ⟨hi.2, ho.2, hi.1⟩

theorem pv_span (h : Data S l) (he : ends l e) (hf : ends l f) :
    (side e (entry l).1 ≤ side e f.1 ∧ side e f.1 ≤ side e (exitSide l).1) ∧
    (side e (entry l).2 ≤ side e f.2 ∧ side e f.2 ≤ side e (exitSide l).2) :=
  ⟨pv_chain (fun g => side e g.1) h.strip.link (fun _ ha => (progress h ha he).1) hf,
   pv_chain (fun g => side e g.2) h.strip.link (fun _ ha => (progress h ha he).2) hf⟩

theorem extremes (h : Data S l) (he : ends l e) (hz : z ∈ body l) :
    min (side e (entry l).1) (side e (entry l).2) ≤ side e z ∧
      side e z ≤ max (side e (exitSide l).1) (side e (exitSide l).2) := by
  obtain ⟨t, ht, hz⟩ := hz
  rw [tris, List.mem_toFinset, List.mem_map] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  let p := min (side e (entry l).1) (side e (entry l).2)
  let q := max (side e (exitSide l).1) (side e (exitSide l).2)
  have bounds (f : Edge) (hf : ends l f) : side e f.1 ∈ Icc p q ∧ side e f.2 ∈ Icc p q := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := pv_span h he hf
    exact ⟨⟨min_le_of_left_le h₁, le_max_of_le_left h₂⟩,
      ⟨min_le_of_right_le h₃, le_max_of_le_right h₄⟩⟩
  have hv : a.t.verts ⊆ {u | side e u ∈ Icc p q} :=
    pv_vertices (h.strip.steps a ha) (bounds a.i (Calc.input ha)) (bounds a.o (Calc.output ha))
  exact convexHull_min hv (pv_convex e p q) hz

theorem support (h : Data S l) (hz : z ∈ body l) :
    0 ≤ side (entry l) z ∧ side (exitSide l) z ≤ 0 := by
  have hi := (extremes h (pv_entry h.strip) hz).1
  have ho := (extremes h (pv_exit h.strip) hz).2
  rw [(pv_zero _).1, (pv_zero _).2, min_self] at hi
  rw [(pv_zero _).1, (pv_zero _).2, max_self] at ho
  exact ⟨hi, ho⟩

end CC.F
end

end

section
open Set OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.F
variable {S : Finset Plane} {l : Block} {a : Step} {z : Plane}

private theorem pv_fixed (ha : a.OK) {u : Plane} (hu : a.t.Third a.short u) :
    u = a.fixedPt := by
  obtain ⟨hu, h₁, h₂⟩ := hu
  rw [ha.verts, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hu
  exact (hu.resolve_left h₁).resolve_left h₂

/-- The midpoint has exactly half the signed height of the fixed vertex. -/
private theorem pv_half (a : Step) :
    2 * side a.short (mid a.i) = side a.short a.fixedPt ∧
      (side a.short a.fixedPt = det (vec a.i) (vec a.short) ∨
        side a.short a.fixedPt = -det (vec a.i) (vec a.short)) := by
  rw [pv_side_mid a.short a.i.1 a.i.2]
  by_cases hl : a.left
  · refine ⟨?_, Or.inr ?_⟩
    · have hz : side a.short a.i.1 = 0 := by
        simpa only [Step.short, if_pos hl] using (pv_zero a.short).1
      rw [hz, Step.fixedPt, if_pos hl]
      ring
    · simp only [Step.short, Step.fixedPt, if_pos hl, side, vec, det]
      ring
  · refine ⟨?_, Or.inl ?_⟩
    · have hz : side a.short a.i.2 = 0 := by
        simpa only [Step.short, if_neg hl] using (pv_zero a.short).1
      rw [hz, Step.fixedPt, if_neg hl]
      ring
    · simp only [Step.short, Step.fixedPt, if_neg hl, side, vec, det, PiLp.sub_apply]
      ring

/-- A single disk near the first midpoint takes care of every short side. -/
theorem inward (h : Data S l) (ha : a ∈ l) (hz : dist z (mid a.i) ≤ 4 * W l) :
    a.t.Inward a.short z := by
  intro u hu
  rw [pv_fixed (h.strip.steps a ha) hu]
  obtain ⟨hh, hs⟩ := pv_half a
  have hr := (rise h ha).1
  have hlen : 0 ≤ len a.short := dist_nonneg
  have hn := mul_nonneg (limits h ha).1.le hlen
  rcases hs with he | he
  · have he' := (pv_side_le a.short (mid a.i) z).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) hlen)
    apply mul_pos <;> linarith only [he, hh, hr, he', hn]
  · have he' := (pv_side_le a.short z (mid a.i)).trans (mul_le_mul_of_nonneg_left hz hlen)
    apply mul_pos_of_neg_of_neg <;> linarith only [he, hh, hr, he', hn]

theorem pv_along (h : Data S l) (hz : dist z (mid (entry l)) ≤ 3 * W l) : Along l z := by
  intro a ha
  have hd := (nearby h (pv_entry h.strip) (Calc.input ha)).2.2.2
  apply inward h ha
  linarith only [dist_triangle z (mid (entry l)) (mid a.i), hz, hd]

theorem middle (h : Data S l) (hx : axis l z = 0) (hz : BetweenEnds l z) :
    Along l z := by
  have hc := central h hx hz
  apply pv_along h
  linarith only [hc, dist_nonneg.trans hc]

end CC.F
end

end

section
open Set OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.F
variable {S : Finset Plane} {l : Block} {e : Edge} {x : Plane} {r : ℝ}

/-- Opposite displacements of half the radius realize the required oscillation. -/
private theorem pv_normal (he : 0 < len e) (hr : 0 < r) :
    ∃ u : Plane, ‖u‖ < r ∧ det (vec e) u = r / 2 * len e := by
  let p : Plane := !₂[-(vec e) 1, (vec e) 0]
  have hp : ‖p‖ = len e := by
    apply (sq_eq_sq₀ (norm_nonneg _) he.le).mp
    rw [← Calc.vec_norm, Calc.norm_sq, Calc.norm_sq]
    dsimp [p]
    ring
  have hd : det (vec e) p = len e ^ 2 := by
    rw [← Calc.vec_norm, Calc.norm_sq]
    dsimp [det, p]
    ring
  have hs (t : ℝ) : det (vec e) (t • p) = t * det (vec e) p := by
    simp only [det, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨(r / 2 / len e) • p, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hr) he), hp,
      div_mul_cancel₀ _ he.ne']
    exact half_lt_self hr
  · rw [hs, hd, sq, ← mul_assoc, div_mul_cancel₀ _ he.ne']

private theorem pv_mid_dist (p q : Plane) : dist (mid (p,q)) p ≤ dist p q := by
  rw [dist_comm, dist_eq_norm]
  simpa only [len, sub_self, sub_zero] using Calc.mid_err (p,q) p

theorem oscillation (h : Data S l) (he : ends l e) (hr : 0 < r)
    (hx : Metric.ball x r ⊆ body l) :
    r * len e ≤ max (side e (exitSide l).1) (side e (exitSide l).2) -
      min (side e (entry l).1) (side e (entry l).2) := by
  obtain ⟨u, hu, hd⟩ := pv_normal (nearby h he he).2.1 hr
  have hp : x + u ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hu
  have hm : x - u ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel]
    exact hu
  have h₁ := Calc.side_diff e (x + u) x
  have h₂ := Calc.side_diff e x (x - u)
  rw [add_sub_cancel_left, hd] at h₁
  rw [sub_sub_cancel, hd] at h₂
  calc
    _ = side e (x + u) - side e (x - u) := by linarith only [h₁, h₂]
    _ ≤ _ := sub_le_sub (extremes h he (hx hp)).2 (extremes h he (hx hm)).1

theorem margins (h : Data S l) (hr : 0 < r) (hx : Metric.ball x r ⊆ body l) :
    r ≤ 2 * W l ∧ r * len (entry l) ≤ 2 * side (entry l) (mid (exitSide l)) ∧
      r * len (exitSide l) ≤ -2 * side (exitSide l) (mid (entry l)) := by
  let E := entry l
  let D := exitSide l
  have hi := pv_entry h.strip
  have ho := pv_exit h.strip
  have hE : r * len E ≤ 2 * side E (mid D) := by
    have h₁ := oscillation h hi hr hx
    rw [(pv_zero E).1, (pv_zero E).2, min_self, sub_zero] at h₁
    have hs := pv_span h hi ho
    have ha : 0 ≤ side E D.1 := (pv_zero E).1.symm.trans_le hs.1.1
    have hb : 0 ≤ side E D.2 := (pv_zero E).2.symm.trans_le hs.2.1
    have ht := max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
    rw [pv_side_mid E D.1 D.2]
    linarith only [h₁.trans ht]
  have hD : r * len D ≤ -2 * side D (mid E) := by
    have h₂ := oscillation h ho hr hx
    rw [(pv_zero D).1, (pv_zero D).2, max_self] at h₂
    have hs := pv_span h ho hi
    have ha : side D E.1 ≤ 0 := hs.1.2.trans_eq (pv_zero D).1
    have hb : side D E.2 ≤ 0 := hs.2.2.trans_eq (pv_zero D).2
    have ht := le_min (add_le_of_nonpos_right hb) (add_le_of_nonpos_left ha)
    rw [pv_side_mid D E.1 E.2]
    linarith only [h₂, ht]
  obtain ⟨_, hp, _, hm⟩ := nearby h hi ho
  have hd := (pv_side_le E (mid D) (mid E)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hm) hp.le)
  rw [pv_mid_zero] at hd
  refine ⟨le_of_mul_le_mul_right ?_ hp, hE, hD⟩
  linarith only [hd, hE]

theorem room (h : Data S l) (hr : 0 < r) (hx : Metric.ball x r ⊆ body l) :
    ∃ q, ∀ z ∈ Metric.ball q (r / 20), BetweenEnds l z ∧ Along l z := by
  let E := entry l
  let D := exitSide l
  let q := mid (mid E, mid D)
  obtain ⟨hw, hE, hD⟩ := margins h hr hx
  obtain ⟨_, hp, _, hm⟩ := nearby h (pv_entry h.strip) (pv_exit h.strip)
  have hp' := (nearby h (pv_exit h.strip) (pv_entry h.strip)).2.1
  refine ⟨q, ?_⟩
  intro z hz
  have hd := Metric.mem_ball.mp hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hs := (pv_side_le E q z).trans_lt
      (mul_lt_mul_of_pos_left ((dist_comm _ _).trans_lt hd) hp)
    rw [pv_side_mid E (mid E) (mid D), pv_mid_zero] at hs
    linarith only [hs, hE, mul_pos hr hp]
  · have hs := (pv_side_le D z q).trans_lt (mul_lt_mul_of_pos_left hd hp')
    rw [pv_side_mid D (mid E) (mid D), pv_mid_zero] at hs
    linarith only [hs, hD, mul_pos hr hp']
  · apply pv_along h
    have hq : dist q (mid E) ≤ W l := (pv_mid_dist _ _).trans hm
    linarith only [dist_triangle z q (mid E), hd, hw, hr, hq]

theorem geometry (h : Data S l) : Geometry l :=
  ⟨fun _ hz => support h hz, fun _ ha _ hz => split h ha hz,
    projection h, fun _ hx hz => middle h hx hz, fun _ _ hr hx => room h hr hx⟩

end CC.F
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

theorem xAllowanceNN (T : Finset Tri) (δ M : ℝ) (e : Edge) :
    0 ≤ allowance T δ M e := by
  unfold allowance j
  split_ifs <;> positivity

theorem xFeeNN (h : Data S T) (hp : p ∈ T) : 0 ≤ fee δ M p := by
  unfold fee
  split
  · exact (h.metrics p hp).pos.le
  · exact le_rfl

theorem fund_nn (h : Data S T) (hp : p ∈ T) : 0 ≤ fund T δ M p :=
  add_nonneg (xFeeNN h hp) (Finset.sum_nonneg fun e _ => xAllowanceNN T δ M e)

theorem xFeeAllow (h : Data S T) (hp : p ∈ T) (he : p.Has e) :
    fee δ M p + allowance T δ M e ≤ fund T δ M p :=
  add_le_add le_rfl (Finset.single_le_sum
    (fun f _ => xAllowanceNN T δ M f) ((h.mesh.sides _ hp _).2 he))

theorem xFeeLe (hb : BoundedTri M p) (hd : δ / 2 ≤ p.d) (T : Finset Tri) :
    p.s ≤ fund T δ M p := by
  rw [fund, fee, if_pos ⟨hb,hd⟩]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => xAllowanceNN T δ M e)

theorem xJump (h : Data S T) (hi : Two T e p q)
    (bp : BoundedTri M p) (bq : BoundedTri M q) (hd : δ / 4 ≤ len e) :
    allowance T δ M e = dist p.o q.o := by
  have bound (a : Plane) (ha : a ∈ p.verts) : ‖a‖ ≤ M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      bp.2.2 (subset_convexHull ℝ p.verts ha)
  have he : Eligible T δ M e :=
    ⟨hd, bound _ hi.2.2.2.1.1, bound _ hi.2.2.2.1.2.1, p, q, hi, bp.1, bq.1⟩
  rw [allowance, if_pos he, h.jump e p q hi]

/-- Each join uses the allowance of the preceding triangle's output. -/
private theorem xChainCost (hc : (l.map Step.t).Nodup) (hl : l.IsChain Step.Link)
    (hf : ∀ a ∈ l, a.t.s ≤ fund T δ M a.t)
    (hj : ∀ a ∈ l, ∀ b ∈ l, a.t ≠ b.t → a.Link b →
      a.t.s + dist a.t.o b.t.o ≤ fund T δ M a.t) :
    W l ≤ total T δ M l := by
  induction l with
  | nil => simp [W, total, tris]
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hc
    have hn : a.t ∉ tris l := by simpa [tris] using hc.1
    have ht : total T δ M (a :: l) = fund T δ M a.t + total T δ M l := by
      rw [total, show tris (a :: l) = insert a.t (tris l) by simp [tris],
        Finset.sum_insert hn]
      rfl
    have tail := ih hc.2 hl.tail (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc => hj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))
    rw [ht]
    cases l with
    | nil => simpa [W, total, tris] using hf a (by simp)
    | cons b r =>
      have ne : a.t ≠ b.t := by
        intro he
        exact hn (by simp [tris, he])
      have step := hj a (by simp) b (by simp) ne (List.isChain_cons_cons.mp hl).1
      refine le_trans (le_of_eq ?_) (add_le_add step tail)
      simp only [W, List.map_cons, List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
      ring

theorem cost_le (h : Data S T) (hs : Strip l) (ht : tris l ⊆ T)
    (hb : ∀ p ∈ tris l, BoundedTri M p)
    (hw : ∀ a ∈ l, δ / 2 ≤ a.t.d ∧ δ / 4 ≤ len a.i ∧ δ / 4 ≤ len a.o) :
    W l ≤ total T δ M l := by
  have mem (a : Step) (ha : a ∈ l) : a.t ∈ tris l :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  refine xChainCost hs.clear hs.link (fun a ha =>
    xFeeLe (hb _ (mem a ha)) (hw a ha).1 T) ?_
  intro a ha b hbl ne link
  have out := (hs.steps a ha).output.1
  have hi : Two T a.o a.t b.t :=
    ⟨ht (mem a ha), ht (mem b hbl), ne, out, by
      rw [show a.o = b.i from link]
      exact (hs.steps b hbl).input.1⟩
  have eq := xJump h hi (hb _ (mem a ha)) (hb _ (mem b hbl)) (hw a ha).2.2
  have le := xFeeAllow (δ := δ) (M := M) h (ht (mem a ha)) out
  rw [fee, if_pos ⟨hb _ (mem a ha), (hw a ha).1⟩, eq] at le
  exact le

theorem budget_lb (h : Data S T) (hp : p ∈ T) (hb : BoundedTri M p)
    (hd : 0 < δ) (hm : 1 ≤ M) (hl : δ / 2 ≤ p.d) : threshold δ M ≤ p.b := by
  refine (min_le_right _ _).trans ?_
  have hr := (h.mesh.sound _ hp).pos
  have hm' : 0 < M := by linarith
  rw [Tri.b, div_le_div_iff₀ (by positivity) (by positivity)]
  have sq := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [mul_le_mul_of_nonneg_left hb.2.1 (sq_nonneg δ),
    mul_le_mul_of_nonneg_right sq hm'.le]

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

theorem total_sum (h : Data S T) (hv : Division T L) (δ M : ℝ) :
    (∑ l ∈ L, total T δ M l) = ∑ p ∈ T, fund T δ M p := by
  have eq : L.biUnion tris = T := by
    ext t
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨l,hl,ht⟩ => hv.sub l hl ht, hv.cover t⟩
  have dis : Set.PairwiseDisjoint (↑L) tris :=
    fun l hl k hk ne => hv.apart l hl k hk ne
  unfold total
  rw [← Finset.sum_biUnion dis, eq]

private theorem xTotalNN (h : Data S T) (hv : Division T L) (hl : l ∈ L) :
    0 ≤ total T δ M l :=
  Finset.sum_nonneg fun _ hp => fund_nn h (hv.sub l hl hp)

private theorem xCount (U : Finset Edge) (P : Edge → Prop) [DecidablePred P]
    (V : Finset Edge) (inc : ∀ e, P e → e ∈ V) {n : ℕ} (bound : V.card ≤ n)
    {c : ℝ} (hc : 0 ≤ c) :
    (∑ e ∈ U, if P e then c else 0) ≤ (n : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : U.filter P ⊆ V := fun e he => inc e (Finset.mem_filter.mp he).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card hsub).trans bound)) hc

theorem bill_sum (h : Data S T) (hv : Division T L) (δ M : ℝ) (U : Finset Edge) :
    (∑ e ∈ U, bill T L δ M e) ≤ 10 * ∑ p ∈ T, fund T δ M p := by
  have sides (p : Tri) (hp : p ∈ T) :
      (∑ e ∈ U, if e ∈ p.sides then fund T δ M p else 0) ≤ 6 * fund T δ M p := by
    simpa only [Nat.cast_ofNat] using
      xCount U (· ∈ p.sides) p.sides (fun _ he => he)
        (show p.sides.card ≤ 6 from Finset.card_le_six) (fund_nn (δ := δ) (M := M) h hp)
  have ends (l : Block) (hl : l ∈ L) :
      (∑ e ∈ U, if terminal l e then total T δ M l else 0) ≤ 4 * total T δ M l := by
    let V : Finset Edge := {entry l, (entry l).swap, exitSide l, (exitSide l).swap}
    have inc (e : Edge) (he : terminal l e) : e ∈ V := by
      simpa only [V, Finset.mem_insert, Finset.mem_singleton, terminal, sameEdge,
        or_assoc] using he
    simpa only [Nat.cast_ofNat] using
      xCount U (terminal l) V inc (show V.card ≤ 4 from Finset.card_le_four)
        (xTotalNN (δ := δ) (M := M) h hv hl)
  unfold bill
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := U) (t := L)]
  refine (add_le_add (Finset.sum_le_sum sides) (Finset.sum_le_sum ends)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, total_sum h hv]
  exact le_of_eq (by ring)

private theorem xSideBill (h : Data S T) (hp : p ∈ T) (he : p.Has e) :
    fund T δ M p ≤ ∑ t ∈ T, if e ∈ t.sides then fund T δ M t else 0 := by
  have nn (t : Tri) (ht : t ∈ T) : 0 ≤ if e ∈ t.sides then fund T δ M t else 0 := by
    split
    · exact fund_nn h ht
    · exact le_rfl
  simpa only [if_pos ((h.mesh.sides p hp e).2 he)] using Finset.single_le_sum nn hp

private theorem xEndNN (h : Data S T) (hv : Division T L) (hl : l ∈ L) :
    0 ≤ if terminal l e then total T δ M l else 0 := by
  split
  · exact xTotalNN h hv hl
  · exact le_rfl

theorem bill_one (h : Data S T) (hv : Division T L) (hp : p ∈ T) (he : p.Has e) :
    fund T δ M p ≤ bill T L δ M e :=
  (xSideBill h hp he).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ hl => xEndNN h hv hl))

theorem bill_two (h : Data S T) (hv : Division T L) (hp : p ∈ T) (he : p.Has e)
    (hl : l ∈ L) (hk : k ∈ L) (hne : l ≠ k) (el : terminal l e) (ek : terminal k e) :
    total T δ M l + allowance T δ M e + total T δ M k ≤ bill T L δ M e := by
  have sub : ({l,k} : Finset Block) ⊆ L := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hl
    · exact (Finset.mem_singleton.mp hb).symm ▸ hk
  have ends : total T δ M l + total T δ M k ≤
      ∑ b ∈ L, if terminal b e then total T δ M b else 0 := by
    have le := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun b hb _ => xEndNN (δ := δ) (M := M) (e := e) h hv hb)
    simpa only [Finset.sum_pair hne, if_pos el, if_pos ek] using le
  have allow : allowance T δ M e ≤ fund T δ M p :=
    (le_add_of_nonneg_left (xFeeNN h hp)).trans (xFeeAllow h hp he)
  rw [add_comm (total T δ M l), add_assoc]
  exact add_le_add (allow.trans (xSideBill h hp he)) ends

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

theorem xBodyHit (he : Exposed (tris l) p e) (hit : Hit K e) :
    (body l ∩ K).Nonempty := by
  obtain ⟨x,hx,hk⟩ := hit
  have sub : cut e ⊆ p.face :=
    (convex_convexHull ℝ p.verts).segment_subset
      (subset_convexHull ℝ p.verts he.2.1.1) (subset_convexHull ℝ p.verts he.2.1.2.1)
  exact ⟨x, ⟨p, he.1, sub hx⟩, hk⟩

private theorem xInside (h : Data S T) (hw : Window T L K δ M) (hp : p ∈ T)
    (he : p.Has e) (hit : Hit K e) (sep : ∀ x ∈ K, ∀ a ∈ S, δ ≤ dist x a) :
    δ ≤ len e ∧ ∃ x ∈ slit e, x ∈ interior (region T) := by
  obtain ⟨x,hx,hk⟩ := hit
  have left := sep x hk e.1 ((h.mesh.sound _ hp).sites he.1)
  have right := sep x hk e.2 ((h.mesh.sound _ hp).sites he.2.1)
  have h1 : e.1 ∈ Metric.closedBall e.1 (len e) :=
    Metric.mem_closedBall_self dist_nonneg
  have h2 : e.2 ∈ Metric.closedBall e.1 (len e) :=
    Metric.mem_closedBall.mpr (dist_comm _ _).le
  have bound := (convex_closedBall e.1 (len e)).segment_subset h1 h2 hx
  refine ⟨left.trans (Metric.mem_closedBall.mp bound), x, ?_, hw.inner hk⟩
  exact mem_openSegment_of_ne_left_right
    (dist_pos.mp (hw.pos.trans_le left)).symm (dist_pos.mp (hw.pos.trans_le right)).symm hx

theorem incidents (h : Data S T) (hv : Division T L) (hw : Window T L K δ M)
    (he : e ∈ marked T L) (hit : Hit K e) (sep : ∀ x ∈ K, ∀ a ∈ S, δ ≤ dist x a) :
    δ ≤ len e ∧ ∃ l ∈ L, ∃ k ∈ L, l ≠ k ∧ ∃ p q, Two T e p q ∧
      Exposed (tris l) p e ∧ Exposed (tris k) q e := by
  obtain ⟨edge,l,hl,p,exp⟩ := Finset.mem_filter.mp he
  have hp := hv.sub l hl exp.1
  obtain ⟨len,x,hx,hi⟩ := xInside h hw hp exp.2.1 hit sep
  obtain ⟨a,b,hab⟩ := h.mesh.two e edge x hx hi
  have other : ∃ q, Two T e p q := by
    rcases h.mesh.pair e a b hab p hp exp.2.1 with rfl | rfl
    · exact ⟨b,hab⟩
    · exact ⟨a,hab.2.1,hab.1,hab.2.2.1.symm,hab.2.2.2.2,hab.2.2.2.1⟩
  obtain ⟨q,hq⟩ := other
  obtain ⟨k,hk,hqk⟩ := hv.cover _ hq.2.1
  have ne : l ≠ k := by
    rintro rfl
    exact hq.2.2.1 (exp.2.2 q hqk hq.2.2.2.2).symm
  refine ⟨len,l,hl,k,hk,ne,p,q,hq,exp,hqk,hq.2.2.2.2,?_⟩
  intro r hr re
  have alt := h.mesh.pair e p q hq r (hv.sub k hk hr) re
  exact alt.resolve_left fun eq =>
    Finset.disjoint_left.mp (hv.apart l hl k hk ne) exp.1 (eq ▸ hr)

theorem xSameLen {f : Edge} (he : sameEdge e f) : len e = len f := by
  rcases he with rfl | rfl
  · rfl
  · exact dist_comm _ _

private theorem xTerminalStep (hs : Strip l) (he : terminal l e) :
    ∃ b ∈ l, ∃ f ∈ ({b.i,b.o} : Set Edge), len e = len f := by
  rcases he with he | he
  · obtain ⟨b,hb,hf⟩ := G.first_step hs
    exact ⟨b,hb,b.i,Or.inl rfl,xSameLen (hf ▸ he : sameEdge e b.i)⟩
  · obtain ⟨b,hb,hf⟩ := G.last_step hs
    exact ⟨b,hb,b.o,Or.inr rfl,xSameLen (hf ▸ he : sameEdge e b.o)⟩

theorem wide (h : Data S T) (hs : Strip l) (ht : tris l ⊆ T)
    (he : terminal l e) (hd : 0 < δ) (hlen : δ ≤ len e) :
    ∀ a ∈ l, δ / 2 ≤ a.t.d ∧ δ / 4 ≤ len a.i ∧ δ / 4 ≤ len a.o := by
  obtain ⟨b,hb,f,hf,eq⟩ := xTerminalStep hs he
  rw [eq] at hlen
  intro a ha
  have ok := hs.steps a ha
  have met := h.metrics a.t (ht (G.step_mem ha))
  have close := (travel hs b hb a ha).2 f hf a.i (Or.inl rfl)
  have jump : δ ≤ len a.i + W l := by
    unfold len at hlen ⊢
    linarith only [hlen, close, dist_triangle f.1 a.i.1 f.2, dist_triangle_right a.i.1 f.2 a.i.2]
  have diam : δ / 2 ≤ a.t.d := by
    linarith only [jump, hd, hs.cost a ha, met.budget, (met.lengths _ ok.input.1).2]
  refine ⟨diam, ?_, ?_⟩
  · linarith only [diam, hd, met.far _ ok.thin ok.input]
  · linarith only [diam, hd, met.far _ ok.thin ok.output]

theorem terminal_of_exposed (hs : Strip l) (he : Exposed (tris l) p e) (hl : p.Long e) :
    terminal l e := by
  obtain ⟨a,ha,rfl,short | ⟨hin,entryEq⟩ | ⟨hout,exitEq⟩⟩ := G.exposed_cases hs he
  · exact (ne_of_lt hl.2 ((xSameLen short).trans (hs.steps a ha).small).symm).elim
  · exact Or.inl (by rw [entryEq]; exact hin)
  · exact Or.inr (by rw [exitEq]; exact hout)

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
namespace E
variable {S : Finset Plane} {T : Finset Tri} {L : Finset Block} {l k : Block}
  {e : Edge} {p q : Tri} {δ M : ℝ} {K : Set Plane}

theorem one_side (h : Data S T) (hv : Division T L) (hw : Window T L K δ M)
    (hl : l ∈ L) (he : Exposed (tris l) p e) (hit : Hit K e) (hlen : δ ≤ len e) :
    threshold δ M ≤ bill T L δ M e ∨
      (Strip l ∧ terminal l e ∧ W l ≤ total T δ M l ∧
        ∀ t ∈ tris l, BoundedTri M t ∧ threshold δ M ≤ t.b) := by
  have ht := hv.sub l hl
  have hp := ht he.1
  have hb := hw.bounded l hl (xBodyHit he hit)
  have diam : δ / 2 ≤ p.d :=
    (half_le_self hw.pos.le).trans (hlen.trans ((h.metrics p hp).lengths e he.2.1).2)
  have base : p.s ≤ bill T L δ M e :=
    (xFeeLe (hb p he.1) diam T).trans (bill_one h hv hp he.2.1)
  by_cases long : p.s < len e
  · rcases hv.valid l hl with hs | ⟨a,rfl,hn⟩
    · right
      have terminalP := terminal_of_exposed hs he ⟨he.2.1,long⟩
      have width := wide h hs ht terminalP hw.pos hlen
      refine ⟨hs,terminalP,cost_le h hs ht hb width,?_⟩
      intro t mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact ⟨hb _ mem, budget_lb h (ht mem) (hb _ mem) hw.pos hw.large (width a ha).1⟩
    · left
      have eq : p = a.t := by simpa [tris] using he.1
      have nonthin : ¬ p.s ≤ p.b := by rw [eq]; exact hn
      exact (budget_lb h hp (hb p he.1) hw.pos hw.large diam).trans
        ((lt_of_not_ge nonthin).le.trans base)
  · exact Or.inl ((min_le_left _ _).trans (hlen.trans ((le_of_not_gt long).trans base)))

theorem paid (h : Data S T) (hv : Packed T L) (hw : Window T L K δ M)
    (he : e ∈ NearEdges (marked T L) K) (sep : ∀ x ∈ K, ∀ a ∈ S, δ ≤ dist x a) :
    threshold δ M ≤ bill T L δ M e := by
  obtain ⟨mark,hit⟩ := Finset.mem_filter.mp he
  obtain ⟨hlen,l,hl,k,hk,ne,p,q,hi,ep,eq⟩ := incidents h hv.toDivision hw mark hit sep
  rcases one_side h hv.toDivision hw hl ep hit hlen with paidNow | ⟨sl,el,wl,bl⟩
  · exact paidNow
  rcases one_side h hv.toDivision hw hk eq hit hlen with paidNow | ⟨sk,ek,wk,bk⟩
  · exact paidNow
  obtain ⟨t,ht,hstop⟩ := hv.stop l hl k hk ne sl sk e el ek
  have lb : threshold δ M ≤ t.b :=
    (Finset.mem_union.mp ht).elim (fun ht => (bl t ht).2) (fun ht => (bk t ht).2)
  have jump : j T e = allowance T δ M e :=
    (h.jump e p q hi).trans
      (xJump h hi (bl p ep.1).1 (bk q eq.1).1 (by linarith only [hw.pos,hlen])).symm
  rw [jump] at hstop
  exact (lb.trans hstop.le).trans ((add_le_add (add_le_add wl le_rfl) wk).trans
    (bill_two h hv.toDivision hi.1 ep.2.1 hl hk ne el ek))

theorem local_estimate (h : Data S T) (hv : Packed T L) (hw : Window T L K δ M)
    (sep : ∀ x ∈ K, ∀ a ∈ S, δ ≤ dist x a) :
    ((NearEdges (marked T L) K).card : ℝ) * threshold δ M ≤
      10 * (128 * M ^ 3 / δ ^ 2 + 128 * M ^ 2 / δ) := by
  let U := NearEdges (marked T L) K
  calc
    _ = ∑ _e ∈ U, threshold δ M := by simp [U]
    _ ≤ ∑ e ∈ U, bill T L δ M e := Finset.sum_le_sum fun _ he => paid h hv hw he sep
    _ ≤ _ := (bill_sum h hv.toDivision δ M U).trans
      (mul_le_mul_of_nonneg_left (h.area δ M hw.pos hw.large) (by norm_num))

theorem local_count {F : Set Plane} {s : ℕ → Finset Plane} {t : ℕ → Finset Tri}
    {u : ℕ → Finset Block} (h : ∀ n, Data (s n) (t n)) (hv : ∀ n, Packed (t n) (u n))
    (hb : LocalBounds s) (hu : LocalBlocks u)
    (sep : ∀ K : Set Plane, IsCompact K → K ⊆ Fᶜ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a ∈ s n, δ ≤ dist x a) :
    LocalCount F (fun n => marked (t n) (u n)) := by
  intro K hc hK
  obtain ⟨δ,hd,hs⟩ := sep K hc hK
  obtain ⟨M,hm,hmn⟩ := hu K hc
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨_,hinner⟩ := hb r
  have pos : 0 < threshold δ M := by
    have mpos : 0 < M := lt_of_lt_of_le zero_lt_one hm
    unfold threshold
    positivity
  obtain ⟨N,hN⟩ := exists_nat_gt
    (10 * (128 * M ^ 3 / δ ^ 2 + 128 * M ^ 2 / δ) / threshold δ M)
  refine ⟨N,?_⟩
  filter_upwards [hs,hmn,hinner] with n hn bn inn
  have hw : Window (t n) (u n) K δ M :=
    ⟨hd,hm,by rw [(h n).mesh.cover]; exact hr.trans inn.1,bn⟩
  exact Nat.cast_le.mp (((le_div_iff₀ pos).mpr
    (local_estimate (h n) (hv n) hw hn)).trans hN.le)

end E
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
/- J. Countable diagonal extraction. The zero triple is padding, never
   a valid edge. The index set of each row can be fixed after extraction. -/
namespace J
abbrev Slot := Edge × Plane
abbrev Table := ℕ → ℕ → ℕ → Slot
abbrev Limits := ℕ → ℕ → Slot

def Recorded (S : Finset Plane) (E : Finset Edge) (K : Set Plane) (u : Slot) :=
  u.1 ∈ NearEdges E K ∧ u.1.1 ∈ S ∧ u.1.2 ∈ S ∧ u.1.1 ≠ u.1.2 ∧
  dist u.1.1 u.2 = dist u.1.2 u.2 ∧ ∀ s ∈ S, dist u.1.1 u.2 ≤ dist s u.2

def Exhausts (F : Set Plane) (K : ℕ → Set Plane) :=
  (∀ m, IsCompact (K m) ∧ K m ⊆ Fᶜ) ∧
  ∀ L : Set Plane, IsCompact L → L ⊆ Fᶜ → ∃ m, L ⊆ interior (K m)

structure Rows (S : ℕ → Finset Plane) (E : ℕ → Finset Edge) (K : ℕ → Set Plane)
    (φ : ℕ → ℕ) (I : ℕ → Finset ℕ) (v : Table) (w : Limits) : Prop where
  mono : StrictMono φ
  conv : ∀ m, ∀ i ∈ I m, Tendsto (fun n => v m i n) atTop (𝓝 (w m i))
  active : ∀ m, ∀ᶠ n in atTop,
    (∀ i ∈ I m, Recorded (S (φ n)) (E (φ n)) (K m) (v m i n)) ∧
      ∀ e ∈ NearEdges (E (φ n)) (K m), ∃ i ∈ I m, (v m i n).1 = e

def raw (I : ℕ → Finset ℕ) (w : Limits) : Set Edge :=
  {e | ∃ m, ∃ i ∈ I m, (w m i).1 = e}
def Valid (F : Set Plane) (e : Edge) :=
  e.1 ≠ e.2 ∧ e.1 ∈ F ∧ e.2 ∈ F ∧ slit e ⊆ Fᶜ
def Simple (E : ℕ → Finset Edge) :=
  ∀ n, ∀ e ∈ E n, ∀ f ∈ E n, ¬ sameEdge e f → Disjoint (slit e) (slit f)
def Selected (A B : Set Edge) :=
  A ⊆ B ∧ (∀ e ∈ B, ∃ f ∈ A, sameEdge e f) ∧ ∀ e ∈ A, ∀ f ∈ A, sameEdge e f → e = f

end J
end CC
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.J

variable {F : Set Plane} {e f : Edge}

/- For directions u, v and offset w the intersection equation is t u - s v = w. -/
private theorem cramer (u v w : Plane) (hd : det u v ≠ 0) (t s : ℝ) :
    t • u - s • v = w ↔ det w v / det u v = t ∧ det w u / det u v = s := by
  rw [div_eq_iff hd, div_eq_iff hd]
  constructor
  · rintro rfl
    simp only [det, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> ring
  · rintro ⟨h₁,h₂⟩
    ext i
    apply mul_left_cancel₀ hd
    simp only [det, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
    fin_cases i
    · change _ * (t * u 0 - s * v 0) = _ * w 0
      linear_combination v 0 * h₂ - u 0 * h₁
    · change _ * (t * u 1 - s * v 1) = _ * w 1
      linear_combination v 1 * h₂ - u 1 * h₁

private theorem crossing_iff (hd : det (e.2-e.1) (f.2-f.1) ≠ 0) :
    (slit e ∩ slit f).Nonempty ↔
      det (f.1-e.1) (f.2-f.1) / det (e.2-e.1) (f.2-f.1) ∈ Ioo (0 : ℝ) 1 ∧
      det (f.1-e.1) (e.2-e.1) / det (e.2-e.1) (f.2-f.1) ∈ Ioo (0 : ℝ) 1 := by
  simp only [slit, openSegment_eq_image']
  constructor
  · rintro ⟨x,⟨t,ht,rfl⟩,⟨s,hs,he⟩⟩
    have h := (cramer _ _ (f.1-e.1) hd t s).mp (by
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ e.1]
      exact he.symm)
    rw [h.1,h.2]
    exact ⟨ht,hs⟩
  · rintro ⟨ht,hs⟩
    have h := (cramer _ _ (f.1-e.1) hd _ _).mpr ⟨rfl,rfl⟩
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ e.1] at h
    exact ⟨_,⟨_,ht,rfl⟩,⟨_,hs,h.symm⟩⟩

theorem transverse (hx : (slit e ∩ slit f).Nonempty) (hd : det (e.2-e.1) (f.2-f.1) ≠ 0) :
    ∀ᶠ p in 𝓝 ((e,f) : Edge × Edge), ¬ sameEdge p.1 p.2 ∧
      (slit p.1 ∩ slit p.2).Nonempty := by
  let D := fun p : Edge × Edge => det (p.1.2-p.1.1) (p.2.2-p.2.1)
  let U := fun p : Edge × Edge => det (p.2.1-p.1.1) (p.2.2-p.2.1)
  let V := fun p : Edge × Edge => det (p.2.1-p.1.1) (p.1.2-p.1.1)
  have hd' : D (e,f) ≠ 0 := hd
  have cd : Continuous D := by unfold D det; fun_prop
  have cu : Continuous U := by unfold U det; fun_prop
  have cv : Continuous V := by unfold V det; fun_prop
  obtain ⟨ht,hs⟩ := (crossing_iff hd).mp hx
  filter_upwards [(cd.tendsto _).eventually (eventually_ne_nhds hd'),
    ((cu.tendsto _).div (cd.tendsto _) hd').eventually (isOpen_Ioo.mem_nhds ht),
    ((cv.tendsto _).div (cd.tendsto _) hd').eventually (isOpen_Ioo.mem_nhds hs)]
    with p hp hu hv
  refine ⟨?_, (crossing_iff hp).mpr ⟨hu,hv⟩⟩
  rintro (he | he) <;> apply hp <;> unfold D <;> rw [he] <;>
    simp only [Prod.fst_swap, Prod.snd_swap, det, PiLp.sub_apply] <;> ring

private theorem parallel_dir {u v : Plane} (hu : u ≠ 0) (hd : det u v = 0) :
    ∃ c : ℝ, v = c • u := by
  by_cases h : u 0 = 0
  · have hn : u 1 ≠ 0 := by
      intro h'
      apply hu
      ext i
      fin_cases i <;> simp [h,h']
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change v 0 = _ * u 0
      rw [h,mul_zero]
      exact (mul_eq_zero.mp (by simpa [det,h] using hd : u 1 * v 0 = 0)).resolve_left hn
    · exact (div_mul_cancel₀ _ hn).symm
  refine ⟨v 0 / u 0, ?_⟩
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · exact (div_mul_cancel₀ _ h).symm
  · change v 1 = _ * u 1
    rw [div_mul_eq_mul_div, eq_div_iff h]
    unfold det at hd
    linear_combination hd

private theorem on_line (he : Valid F e) (hf : Valid F f) (hx : (slit e ∩ slit f).Nonempty)
    {p q : ℝ} (hp : AffineMap.lineMap e.1 e.2 p = f.1)
    (hq : AffineMap.lineMap e.1 e.2 q = f.2) (hpq : p < q) : e = f := by
  let l : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap e.1 e.2
  have hf' : slit f = l '' Ioo p q := by
    rw [← openSegment_eq_Ioo hpq, image_openSegment]
    exact congrArg₂ (openSegment ℝ) hp.symm hq.symm
  have he' : slit e = l '' Ioo 0 1 := openSegment_eq_image_lineMap ℝ e.1 e.2
  rw [he',hf'] at hx
  obtain ⟨x,⟨t,ht,rfl⟩,⟨s,hs,hst⟩⟩ := hx
  have hst' : s = t := AffineMap.lineMap_injective ℝ he.1 hst
  subst s
  have a : p = 0 := by
    rcases lt_trichotomy p 0 with h | h | h
    · have h0 : l 0 ∈ slit f := hf'.symm ▸ mem_image_of_mem l ⟨h,ht.1.trans hs.2⟩
      exact False.elim (hf.2.2.2 h0 (by simpa [l] using he.2.1))
    · exact h
    · have h0 : l p ∈ slit e := he'.symm ▸ mem_image_of_mem l ⟨h,hs.1.trans ht.2⟩
      exact False.elim (he.2.2.2 h0 (hp.symm ▸ hf.2.1))
  have b : q = 1 := by
    rcases lt_trichotomy q 1 with h | h | h
    · have h1 : l q ∈ slit e := he'.symm ▸ mem_image_of_mem l ⟨ht.1.trans hs.2,h⟩
      exact False.elim (he.2.2.2 h1 (hq.symm ▸ hf.2.2.1))
    · exact h
    · have h1 : l 1 ∈ slit f := hf'.symm ▸ mem_image_of_mem l ⟨hs.1.trans ht.2,h⟩
      exact False.elim (hf.2.2.2 h1 (by simpa [l] using he.2.2.1))
  exact Prod.ext (by simpa [a] using hp) (by simpa [b] using hq)

theorem aligned (he : Valid F e) (hf : Valid F f) (hx : (slit e ∩ slit f).Nonempty)
    (hd : det (e.2-e.1) (f.2-f.1) = 0) : sameEdge e f := by
  obtain ⟨c,hc⟩ := parallel_dir (sub_ne_zero.mpr he.1.symm) hd
  have hx' := hx
  simp only [slit, openSegment_eq_image'] at hx'
  obtain ⟨x,⟨t,_,rfl⟩,⟨s,_,hs⟩⟩ := hx'
  rw [hc] at hs
  have ha : AffineMap.lineMap e.1 e.2 (t-s*c) = f.1 := by
    rw [AffineMap.lineMap_apply_module',sub_smul,← smul_smul]
    rw [sub_add_eq_add_sub, add_comm _ e.1, sub_eq_iff_eq_add]
    exact hs.symm
  have hb : AffineMap.lineMap e.1 e.2 (t-s*c+c) = f.2 := by
    rw [AffineMap.lineMap_apply_module'] at ha ⊢
    rw [add_smul,← hc]
    linear_combination (norm := abel) ha
  rcases lt_trichotomy (t-s*c) (t-s*c+c) with h | h | h
  · exact Or.inl (on_line he hf hx ha hb h)
  · rw [← h,ha] at hb
    exact False.elim (hf.1 hb)
  · have hswap : slit f.swap = slit f := openSegment_symm ℝ _ _
    have hv : Valid F f.swap := ⟨hf.1.symm,hf.2.2.1,hf.2.1,hswap.symm ▸ hf.2.2.2⟩
    exact Or.inr (on_line he hv (by rwa [hswap]) hb ha h)

variable {S : ℕ → Finset Plane} {E : ℕ → Finset Edge} {K : ℕ → Set Plane}
  {φ : ℕ → ℕ} {I : ℕ → Finset ℕ} {v : Table} {w : Limits}

theorem no_crossing (h : Rows S E K φ I v w) (hs : Simple E)
    (hv : ∀ e ∈ raw I w, Valid F e) (he : e ∈ raw I w) (hf : f ∈ raw I w)
    (hn : ¬ sameEdge e f) : Disjoint (slit e) (slit f) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hit : (slit e ∩ slit f).Nonempty := ⟨x,hx,hy⟩
  have ht := transverse hit (fun hd => hn (aligned (hv e he) (hv f hf) hit hd))
  obtain ⟨m,i,hi,rfl⟩ := he
  obtain ⟨k,j,hj,rfl⟩ := hf
  have hu := (h.conv m i hi).fst_nhds.prodMk_nhds (h.conv k j hj).fst_nhds
  obtain ⟨n,⟨hne,z,hz,hz'⟩,ha,hb⟩ :=
    ((hu.eventually ht).and ((h.active m).and (h.active k))).exists
  exact Set.disjoint_left.mp (hs (φ n) _ (Finset.mem_filter.mp (ha.1 i hi).1).1
    _ (Finset.mem_filter.mp (hb.1 j hj).1).1 hne) hz hz'

theorem representatives (B : Set Edge) : ∃ A, Selected A B := by
  have sel (C : Set Edge) : ∃ e : Edge, C.Nonempty → e ∈ C := by
    by_cases h : C.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun hn => False.elim (h hn)⟩
  choose pick hp using sel
  let cls := fun e : Edge => ({e,e.swap} : Set Edge) ∩ B
  have eqc (e f : Edge) (h : sameEdge e f) : cls e = cls f := by
    rcases h with rfl | rfl
    · rfl
    · simp only [cls,Prod.swap_swap,Set.pair_comm f.swap f]
  refine ⟨{e ∈ B | pick (cls e) = e}, fun _ he => he.1, ?_, ?_⟩
  · intro e he
    have hm := hp (cls e) ⟨e,Or.inl rfl,he⟩
    have hs : sameEdge (pick (cls e)) e := hm.1
    refine ⟨_,⟨hm.2,congrArg pick (eqc _ _ hs)⟩,?_⟩
    rcases hs with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,Prod.swap_swap])
  · intro e he f hf h
    exact he.2.symm.trans ((congrArg pick (eqc e f h)).trans hf.2)

end CC.J
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.J

variable {F L : Set Plane} {S : ℕ → Finset Plane}
  {E : ℕ → Finset Edge} {K : ℕ → Set Plane} {φ : ℕ → ℕ} {I : ℕ → Finset ℕ}
  {v : Table} {w : Limits} {e f : Edge} {A : Set Edge}

theorem countable (I : ℕ → Finset ℕ) (w : Limits) : (raw I w).Countable := by
  refine (Set.countable_range (fun p : ℕ × ℕ => (w p.1 p.2).1)).mono ?_
  rintro _ ⟨m,i,_,rfl⟩
  exact ⟨(m,i),rfl⟩

theorem stable_hit (h : Hit (interior L) e) : ∀ᶠ f in 𝓝 e, Hit L f := by
  obtain ⟨x,hx,hi⟩ := h
  rw [cut,segment_eq_image] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  have hc : Continuous (fun f : Edge => (1-t) • f.1 + t • f.2) := by fun_prop
  filter_upwards [(hc.tendsto e).eventually (mem_interior_iff_mem_nhds.mp hi)] with f hf
  exact ⟨_, ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩,hf⟩

theorem closed_hit (hl : IsCompact L) : IsClosed {e | Hit L e} := by
  let g := fun p : Edge × Icc (0 : ℝ) 1 => (1-p.2.val) • p.1.1 + p.2.val • p.1.2
  have hc : Continuous g := by unfold g; fun_prop
  have he : {e | Hit L e} = Prod.fst '' (g ⁻¹' L) := by
    ext e
    constructor
    · rintro ⟨x,hx,hi⟩
      rw [cut,segment_eq_image] at hx
      obtain ⟨t,ht,rfl⟩ := hx
      exact ⟨(e,⟨t,ht⟩),hi,rfl⟩
    · rintro ⟨⟨f,t⟩,ht,rfl⟩
      refine ⟨g (f,t),?_,ht⟩
      rw [cut,segment_eq_image]
      exact ⟨t.val,t.property,rfl⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hl.isClosed.preimage hc)

theorem row_limit (h : Rows S E K φ I v w) (m : ℕ) {u : ℕ → Edge}
    (hu : Tendsto u atTop (𝓝 e)) (ha : ∀ᶠ n in atTop, u n ∈ NearEdges (E (φ n)) (K m)) :
    ∃ i ∈ I m, (w m i).1 = e := by
  by_contra! hn
  have hh : ∀ᶠ n in atTop, ∀ i ∈ I m, (v m i n).1 ≠ u n := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    exact ((h.conv m i hi).fst_nhds.prodMk_nhds hu).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (hn i hi))
  obtain ⟨n,hn',ha',hh'⟩ := ((h.active m).and (ha.and hh)).exists
  obtain ⟨i,hi,he⟩ := hn'.2 _ ha'
  exact hh' i hi he

theorem finite (hk : Exhausts F K) (h : Rows S E K φ I v w) (hl : IsCompact L)
    (hd : L ⊆ Fᶜ) : {e ∈ raw I w | Hit L e}.Finite := by
  obtain ⟨m,hm⟩ := hk.2 L hl hd
  refine ((I m).finite_toSet.image fun i => (w m i).1).subset ?_
  rintro _ ⟨⟨k,i,hi,rfl⟩,x,hx,hy⟩
  have hu := (h.conv k i hi).fst_nhds
  apply row_limit h m hu
  filter_upwards [h.active k, hu.eventually (stable_hit ⟨x,hx,hm hy⟩)] with n hn hh
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hn.1 i hi).1).1,hh⟩

theorem slit_of_cut (he : Valid F e) {x : Plane} (hx : x ∈ cut e) (hf : x ∈ Fᶜ) :
    x ∈ slit e :=
  mem_openSegment_of_ne_left_right (fun h => hf (h ▸ he.2.1))
    (fun h => hf (h ▸ he.2.2.1)) hx

theorem opened (hc : IsClosed F) (hv : ∀ e ∈ A, Valid F e)
    (hf : ∀ L : Set Plane, IsCompact L → L ⊆ Fᶜ → {e ∈ A | Hit L e}.Finite) :
    IsOpen (Fᶜ \ opens A) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.isOpen_compl.mem_nhds hx.1)
  let B := Metric.closedBall x r
  have h : ∀ᶠ y in 𝓝 x, ∀ e ∈ {e ∈ A | Hit B e}, y ∉ cut e := by
    refine (eventually_all_finite (hf B (isCompact_closedBall _ _) hd)).mpr ?_
    intro e he
    have hc' : IsClosed (cut e) := by
      rw [cut,segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    apply hc'.isOpen_compl.eventually_mem
    exact fun hy => hx.2 (mem_iUnion₂.mpr ⟨e,he.1,slit_of_cut (hv e he.1) hy hx.1⟩)
  filter_upwards [Metric.closedBall_mem_nhds x hr,h] with y hy hi
  refine ⟨hd hy,?_⟩
  intro h'
  obtain ⟨e,he,he'⟩ := mem_iUnion₂.mp h'
  have hcut := openSegment_subset_segment ℝ _ _ he'
  exact hi e ⟨he,y,hcut,hy⟩ hcut

theorem avoid_row (h : Rows S E K φ I v w) (m : ℕ) (hl : IsCompact L) (hi : L ⊆ K m)
    (hd : ∀ e ∈ raw I w, ¬ Hit L e) :
    ∀ᶠ n in atTop, ∀ e ∈ E (φ n), ¬ Hit L e := by
  have hn : ∀ᶠ n in atTop, ∀ i ∈ I m, ¬ Hit L (v m i n).1 := by
    refine (eventually_all_finset _).mpr fun i hi' => ?_
    exact (h.conv m i hi').fst_nhds.eventually
      ((closed_hit hl).isOpen_compl.eventually_mem (hd _ ⟨m,i,hi',rfl⟩))
  filter_upwards [h.active m,hn] with n ha hb e he hhit
  obtain ⟨x,hx,hx'⟩ := hhit
  obtain ⟨i,hi',rfl⟩ := ha.2 e (Finset.mem_filter.mpr ⟨he,x,hx,hi hx'⟩)
  exact hb i hi' ⟨x,hx,hx'⟩

theorem uniform_near {u : ℕ → Set Plane} (hl : IsCompact L)
    (hp : ∀ x ∈ L, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ y ∈ u n, dist x y < η)
    {η : ℝ} (he : 0 < η) : ∀ᶠ n in atTop, ∀ x ∈ L, ∃ y ∈ u n, dist x y < η := by
  obtain ⟨D,hD,hfin,hcov⟩ := hl.finite_cover_balls (half_pos he)
  have hh : ∀ᶠ n in atTop, ∀ z ∈ D, ∃ y ∈ u n, dist z y < η/2 :=
    (eventually_all_finite hfin).mpr fun z hz => hp z (hD hz) _ (half_pos he)
  filter_upwards [hh] with n hn x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcov hx)
  obtain ⟨y,hy,hzy⟩ := hn z hz
  exact ⟨y,hy,(dist_triangle x z y).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hxz) hzy).trans_eq (add_halves η))⟩

end CC.J
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.J

variable {F L : Set Plane} {S : ℕ → Finset Plane} {T : ℕ → Finset Tri}
  {E : ℕ → Finset Edge} {K : ℕ → Set Plane}

/-- Extract once in the countable product of all the closed balls. -/
theorem diagonal (u : Table) (M : ℕ → ℝ) (hb : ∀ m i n, ‖u m i n‖ ≤ M m) :
    ∃ (φ : ℕ → ℕ) (w : Limits), StrictMono φ ∧
      ∀ m i, Tendsto (fun n => u m i (φ n)) atTop (𝓝 (w m i)) := by
  let C (m : ℕ) := Metric.closedBall (0 : Slot) (M m)
  have hc : IsCompact {w : Limits | ∀ m i, w m i ∈ C m} :=
    isCompact_pi_infinite (X := fun _ : ℕ => ℕ → Slot)
      (s := fun m => {r | ∀ i, r i ∈ C m}) fun m =>
        isCompact_pi_infinite (X := fun _ : ℕ => Slot) (s := fun _ => C m)
          fun _ => isCompact_closedBall _ _
  let x : ℕ → Limits := fun n m i => u m i n
  have hx (n : ℕ) : ∀ m i, x n m i ∈ C m := by
    intro m i
    exact Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hb m i n))
  obtain ⟨w, _, φ, hφ, hw⟩ := hc.tendsto_subseq (x := x) hx
  exact ⟨φ, w, hφ, fun m i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw m) i⟩

theorem record_bound (hm : ∀ n, Mesh (S n) (T n)) (he : ∀ n, E n ⊆ edges (T n))
    (hb : LocalBounds S) (hl : IsCompact L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ e ∈ NearEdges (E n) L,
      ∃ o, Recorded (S n) (E n) L (e,o) ∧ ‖((e,o) : Slot)‖ ≤ M := by
  obtain ⟨R, hR⟩ := hl.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hb R
  refine ⟨max 0 (B + B), le_max_left _ _, ?_⟩
  filter_upwards [hB] with n hn e h
  obtain ⟨he', x, hx, hxL⟩ := Finset.mem_filter.mp h
  obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp (he n he')
  have hs := (hm n).sound t ht
  obtain ⟨ha, hb', hab⟩ := ((hm n).sides t ht e).mp het
  have ball (z : Plane) (hz : z ∈ t.verts) : z ∈ Metric.closedBall t.o t.R :=
    Metric.mem_closedBall.mpr (hs.circle z hz).le
  have hx' := (convex_closedBall t.o t.R).segment_subset (ball _ ha) (ball _ hb') hx
  obtain ⟨ho, hr⟩ := hn.2 t.o t.R hs.empty ⟨x, hx', hR hxL⟩
  have bound (z : Plane) (hz : z ∈ t.verts) : ‖z‖ ≤ B + B := by
    rw [← dist_zero_right]
    exact (dist_triangle z t.o 0).trans
      (add_le_add ((hs.circle z hz).trans_le hr) ((dist_zero_right _).trans_le ho))
  refine ⟨t.o, ⟨h, hs.sites ha, hs.sites hb', hab, (hs.circle _ ha).trans
    (hs.circle _ hb').symm, fun s h' => (hs.circle _ ha).trans_le (hs.empty s h')⟩, ?_⟩
  change max (max ‖e.1‖ ‖e.2‖) ‖t.o‖ ≤ _
  exact le_trans (max_le (max_le (bound _ ha) (bound _ hb'))
    (ho.trans (le_add_of_nonneg_right ((norm_nonneg _).trans ho)))) (le_max_right _ _)

theorem pad {s : Finset Plane} {u : Finset Edge} {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hc : (NearEdges u L).card ≤ N)
    (hb : ∀ e ∈ NearEdges u L, ∃ o, Recorded s u L (e,o) ∧ ‖((e,o) : Slot)‖ ≤ M) :
    ∃ r : ℕ → Slot, (∀ i, ‖r i‖ ≤ M) ∧ (∀ i < N, r i = 0 ∨ Recorded s u L (r i)) ∧
      ∀ e ∈ NearEdges u L, ∃ i < N, (r i).1 = e := by
  let A := NearEdges u L
  choose o ho hm using fun e : A => hb e e.property
  let t (j : Fin A.card) : Slot := ((A.equivFin.symm j).val, o (A.equivFin.symm j))
  let r (i : ℕ) : Slot := if hi : i < A.card then t ⟨i,hi⟩ else 0
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i
    unfold r
    split
    · exact hm (A.equivFin.symm ⟨i, by assumption⟩)
    · simpa only [norm_zero] using hM
  · intro i _
    unfold r
    split
    · exact Or.inr (ho (A.equivFin.symm ⟨i, by assumption⟩))
    · exact Or.inl rfl
  · intro e he
    let j := A.equivFin ⟨e,he⟩
    refine ⟨j.val, j.isLt.trans_le hc, ?_⟩
    rw [show r j.val = t j from dif_pos j.isLt]
    exact congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨e,he⟩)

/-- Fill the exceptional initial part of each row with zeros. -/
theorem tables (hm : ∀ n, Mesh (S n) (T n)) (he : ∀ n, E n ⊆ edges (T n))
    (hb : LocalBounds S) (hc : LocalCount F E) (hk : Exhausts F K) :
    ∃ (N : ℕ → ℕ) (M : ℕ → ℝ) (u : Table), (∀ m i n, ‖u m i n‖ ≤ M m) ∧
      ∀ m, ∀ᶠ n in atTop, (∀ i < N m, u m i n = 0 ∨ Recorded (S n) (E n) (K m) (u m i n)) ∧
        ∀ e ∈ NearEdges (E n) (K m), ∃ i < N m, (u m i n).1 = e := by
  choose N hN using fun m => hc (K m) (hk.1 m).1 (hk.1 m).2
  choose M hM hB using fun m => record_bound hm he hb (hk.1 m).1
  let P (m n : ℕ) (r : ℕ → Slot) :=
    (∀ i < N m, r i = 0 ∨ Recorded (S n) (E n) (K m) (r i)) ∧
    ∀ e ∈ NearEdges (E n) (K m), ∃ i < N m, (r i).1 = e
  let Q (m n : ℕ) := ∃ r : ℕ → Slot, (∀ i, ‖r i‖ ≤ M m) ∧ P m n r
  have hQ (m : ℕ) : ∀ᶠ n in atTop, Q m n := by
    filter_upwards [hN m, hB m] with n hn hb'
    exact pad (hM m) hn hb'
  let u : Table := fun m i n => if h : Q m n then h.choose i else 0
  refine ⟨N, M, u, ?_, ?_⟩
  · intro m i n
    unfold u
    split
    · rename_i h
      exact h.choose_spec.1 i
    · simpa only [norm_zero] using hM m
  · intro m
    filter_upwards [hQ m] with n h
    simpa only [P, u, dif_pos h] using (show P m n h.choose from h.choose_spec.2)

end CC.J
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.J

variable {F L : Set Plane} {S : ℕ → Finset Plane} {T : ℕ → Finset Tri}
  {E : ℕ → Finset Edge} {K : ℕ → Set Plane}

private theorem clearance (hc : IsClosed F) (hn : F.Nonempty)
    (hl : IsCompact L) (hd : L ⊆ Fᶜ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ L, d ≤ Metric.infDist x F :=
  hl.exists_forall_le' (Metric.continuous_infDist_pt F).continuousOn
    fun _ hx => (hc.notMem_iff_infDist_pos hn).mp (hd hx)

theorem separated (hc : IsClosed F) (hn : F.Nonempty) (hs : Samples F S)
    (L : Set Plane) (hl : IsCompact L) (hd : L ⊆ Fᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x ∈ L, ∀ a ∈ S n, δ ≤ dist x a := by
  obtain ⟨d, hd', hL⟩ := clearance hc hn hl hd
  have hp := half_pos hd'
  refine ⟨d / 2, hp, ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)]
    with n hn' x hx a ha
  have h : d ≤ Metric.infDist a F + dist x a :=
    (hL x hx).trans Metric.infDist_le_infDist_add_dist
  have ha' := (hs.2.1 n a ha).trans hn'.le
  linarith only [ha', h]

theorem exhaust (hc : IsClosed F) (hn : F.Nonempty) : ∃ K, Exhausts F K := by
  let r (m : ℕ) := 1 / ((m : ℝ) + 1)
  let K (m : ℕ) := Metric.closedBall (0 : Plane) (m : ℝ) ∩ {x | r m ≤ Metric.infDist x F}
  have hd := Metric.continuous_infDist_pt F
  refine ⟨K, ?_, ?_⟩
  · intro m
    refine ⟨(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hd), ?_⟩
    intro x hx
    have hr : 0 < r m := by unfold r; positivity
    exact (hc.notMem_iff_infDist_pos hn).mpr (hr.trans_le hx.2)
  · intro L hl hL
    obtain ⟨d, hd', hmin⟩ := clearance hc hn hl hL
    obtain ⟨R, hR⟩ := hl.isBounded.subset_closedBall 0
    have h₁ : ∀ᶠ m : ℕ in atTop, R < (m : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)
    have h₂ : ∀ᶠ m in atTop, r m < d :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd')
    obtain ⟨m, hm, hr⟩ := (h₁.and h₂).exists
    refine ⟨m, fun x hx => mem_interior_iff_mem_nhds.mpr ?_⟩
    refine inter_mem (Metric.closedBall_mem_nhds_of_mem
      (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hR hx)).trans_lt hm))) ?_
    exact ((hd.tendsto x).eventually (lt_mem_nhds (hr.trans_le (hmin x hx)))).mono
      fun _ h => h.le

theorem length_sep {s : Finset Plane} {u : Finset Edge} {a : Slot} {δ : ℝ}
    (h : Recorded s u L a) (hd : ∀ x ∈ L, ∀ b ∈ s, δ ≤ dist x b) : δ ≤ len a.1 := by
  obtain ⟨x, hx, hxL⟩ := (Finset.mem_filter.mp h.1).2
  exact (hd x hxL _ h.2.1).trans
    (Metric.mem_closedBall.mp (segment_subset_closedBall_left a.1.1 a.1.2 hx))

theorem stabilize {u : ℕ → Slot} {a : Slot} (hu : Tendsto u atTop (𝓝 a))
    (hp : ∀ᶠ n in atTop, u n = 0 ∨ Recorded (S n) (E n) L (u n))
    (hd : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x ∈ L, ∀ b ∈ S n, δ ≤ dist x b) :
    ∀ᶠ n in atTop, (a = 0 ∧ u n = 0) ∨ (a ≠ 0 ∧ Recorded (S n) (E n) L (u n)) := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨δ, hδ, hs⟩ := hd
    have ht : Tendsto (fun n => len (u n).1) atTop (𝓝 0) := by
      have h := hu.fst_nhds.fst_nhds.dist hu.fst_nhds.snd_nhds
      simpa only [Prod.fst_zero, Prod.snd_zero, dist_self, len] using h
    filter_upwards [hp, hs, ht.eventually (gt_mem_nhds hδ)] with n h hs' hl
    exact Or.inl ⟨rfl, h.resolve_right fun hr => hl.not_ge (length_sep hr hs')⟩
  · filter_upwards [hp, hu.eventually (eventually_ne_nhds ha)] with n h hn
    exact Or.inr ⟨ha, h.resolve_left hn⟩

theorem rows (hF : IsClosed F) (hn : F.Nonempty) (hs : Samples F S)
    (hm : ∀ n, Mesh (S n) (T n)) (he : ∀ n, E n ⊆ edges (T n))
    (hb : LocalBounds S) (hc : LocalCount F E) (hk : Exhausts F K) :
    ∃ φ I v w, Rows S E K φ I v w := by
  obtain ⟨N, M, u, hbound, ht⟩ := tables hm he hb hc hk
  obtain ⟨φ, w, hφ, hw⟩ := diagonal u M hbound
  let v : Table := fun m i n => u m i (φ n)
  let I (m : ℕ) := (Finset.range (N m)).filter fun i => w m i ≠ 0
  refine ⟨φ, I, v, w, hφ, fun m i _ => hw m i, ?_⟩
  intro m
  have hsub := hφ.tendsto_atTop.eventually (ht m)
  obtain ⟨δ, hδ, hd⟩ := separated hF hn hs (K m) (hk.1 m).1 (hk.1 m).2
  have hall : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (N m),
      (w m i = 0 ∧ v m i n = 0) ∨
      (w m i ≠ 0 ∧ Recorded (S (φ n)) (E (φ n)) (K m) (v m i n)) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    exact stabilize (S := fun n => S (φ n)) (E := fun n => E (φ n)) (L := K m)
      (u := v m i) (hw m i) (hsub.mono fun _ h => h.1 i (Finset.mem_range.mp hi))
      ⟨δ, hδ, hφ.tendsto_atTop.eventually hd⟩
  filter_upwards [hall, hsub] with n hactive hcover
  constructor
  · intro i hi
    obtain ⟨hir, hiw⟩ := Finset.mem_filter.mp hi
    exact ((hactive i hir).resolve_left fun h => hiw h.1).2
  · intro e he'
    obtain ⟨i, hi, hei⟩ := hcover.2 e he'
    have hir := Finset.mem_range.mpr hi
    refine ⟨i, Finset.mem_filter.mpr ⟨hir, ?_⟩, hei⟩
    rcases hactive i hir with ⟨_, hz⟩ | h
    · obtain ⟨t, ht', het⟩ := Finset.mem_biUnion.mp (he (φ n) (Finset.mem_filter.mp he').1)
      have hne : e.1 ≠ e.2 := (((hm (φ n)).sides t ht' e).mp het).2.2
      have he0 : e = 0 := hei.symm.trans (congrArg Prod.fst hz)
      exact (hne (by rw [he0]; rfl)).elim
    · exact h.1

end CC.J
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.J

variable {F L : Set Plane} {S : ℕ → Finset Plane}
  {E : ℕ → Finset Edge} {K : ℕ → Set Plane} {φ : ℕ → ℕ} {I : ℕ → Finset ℕ}
  {v : Table} {w : Limits} {e : Edge} {A : Set Edge}

theorem site_limit (hc : IsClosed F) (hn : F.Nonempty) (hs : Samples F S)
    (hp : StrictMono φ) {x : Plane} {u : ℕ → Plane} (hu : Tendsto u atTop (𝓝 x))
    (ha : ∀ᶠ n in atTop, u n ∈ S (φ n)) : x ∈ F := by
  apply (hc.mem_iff_infDist_zero hn).mpr
  refine le_antisymm ?_ Metric.infDist_nonneg
  exact le_of_tendsto_of_tendsto (((Metric.continuous_infDist_pt F).tendsto x).comp hu)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hp.tendsto_atTop)
    (ha.mono fun n h => hs.2.1 (φ n) _ h)

private theorem sample_nonempty (hs : Samples F S) (n : ℕ) : (S n : Set Plane).Nonempty :=
  Finset.coe_nonempty.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hs.1 n).1))

theorem empty_limit (hs : Samples F S) (hp : StrictMono φ)
    {u : ℕ → Slot} {a : Slot} (hu : Tendsto u atTop (𝓝 a))
    (ha : ∀ᶠ n in atTop, Recorded (S (φ n)) (E (φ n)) L (u n)) :
    dist a.1.1 a.2 = dist a.1.2 a.2 ∧ ∀ x ∈ F, dist a.1.1 a.2 ≤ dist x a.2 := by
  have hr := hu.fst_nhds.fst_nhds.dist hu.snd_nhds
  refine ⟨tendsto_nhds_unique_of_eventuallyEq hr (hu.fst_nhds.snd_nhds.dist hu.snd_nhds)
    (ha.mono fun _ h => h.2.2.2.2.1), ?_⟩
  intro x hx
  have hd := ((hs.2.2 x hx).comp hp.tendsto_atTop).add
    ((tendsto_const_nhds (x := x)).dist hu.snd_nhds)
  rw [zero_add] at hd
  refine le_of_tendsto_of_tendsto hr hd ?_
  filter_upwards [ha] with n hn
  obtain ⟨s,hs',he⟩ := (S (φ n)).finite_toSet.isCompact.exists_infDist_eq_dist
    (sample_nonempty hs (φ n)) x
  exact (hn.2.2.2.2.2 s hs').trans ((dist_triangle s x (u n).2).trans
    (le_of_eq (congrArg (· + dist x (u n).2) ((dist_comm s x).trans he.symm))))

theorem valid (hc : IsClosed F) (hn : F.Nonempty) (hs : Samples F S)
    (hk : Exhausts F K) (h : Rows S E K φ I v w) (he : e ∈ raw I w) : Valid F e := by
  obtain ⟨m,i,hi,rfl⟩ := he
  have hu := h.conv m i hi
  have ha := (h.active m).mono fun _ hn' => hn'.1 i hi
  obtain ⟨δ,hδ,hd⟩ := separated hc hn hs (K m) (hk.1 m).1 (hk.1 m).2
  have hlen : δ ≤ len (w m i).1 := by
    refine ge_of_tendsto (hu.fst_nhds.fst_nhds.dist hu.fst_nhds.snd_nhds) ?_
    filter_upwards [ha,h.mono.tendsto_atTop.eventually hd] with n hn' hd'
    exact length_sep hn' hd'
  have hne : (w m i).1.1 ≠ (w m i).1.2 := dist_pos.mp (hδ.trans_le hlen)
  refine ⟨hne,site_limit hc hn hs h.mono hu.fst_nhds.fst_nhds (ha.mono fun _ hr => hr.2.1),
    site_limit hc hn hs h.mono hu.fst_nhds.snd_nhds (ha.mono fun _ hr => hr.2.2.1),?_⟩
  obtain ⟨heq,hout⟩ := empty_limit hs h.mono hu ha
  intro x hx hf
  exact (hout x hf).not_gt (Metric.mem_ball.mp (openSegment_subset_ball_of_ne
    (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall.mpr heq.ge) hne hx))

theorem pointwise (hs : Samples F S) (h : Rows S E K φ I v w) (ha : A ⊆ raw I w)
    {x : Plane} (hx : x ∉ Fᶜ \ opens A) {η : ℝ} (hp : 0 < η) :
    ∀ᶠ n in atTop, ∃ y ∈ Z (S (φ n)) (E (φ n)), dist x y < η := by
  by_cases hf : x ∈ F
  · filter_upwards [((hs.2.2 x hf).comp h.mono.tendsto_atTop).eventually
      (gt_mem_nhds hp)] with n hn
    obtain ⟨s,hs',hd⟩ := (Metric.infDist_lt_iff (sample_nonempty hs (φ n))).mp hn
    exact ⟨s,Or.inl hs',hd⟩
  have ho : x ∈ opens A := by
    by_contra hn
    exact hx ⟨hf,hn⟩
  obtain ⟨e,he,hx'⟩ := mem_iUnion₂.mp ho
  obtain ⟨m,i,hi,rfl⟩ := ha he
  obtain ⟨a,b,ha',hb',hab,rfl⟩ := hx'
  have hu := (h.conv m i hi).fst_nhds
  have ht := (hu.fst_nhds.const_smul a).add (hu.snd_nhds.const_smul b)
  filter_upwards [h.active m, ht.eventually (Metric.ball_mem_nhds _ hp)] with n hn hn'
  exact ⟨_,Or.inr ⟨_,(Finset.mem_filter.mp (hn.1 i hi).1).1,
    a,b,ha'.le,hb'.le,hab,rfl⟩,(dist_comm _ _).trans_lt (Metric.mem_ball.mp hn')⟩

end CC.J
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC.J

variable {F L : Set Plane} {S : ℕ → Finset Plane} {T : ℕ → Finset Tri}
  {E : ℕ → Finset Edge} {K : ℕ → Set Plane} {φ : ℕ → ℕ} {I : ℕ → Finset ℕ}
  {v : Table} {w : Limits} {A : Set Edge}

theorem avoid (hc : IsClosed F) (hn : F.Nonempty) (hs : Samples F S) (hk : Exhausts F K)
    (h : Rows S E K φ I v w) (hv : ∀ e ∈ raw I w, Valid F e) (ha : Selected A (raw I w))
    (hl : IsCompact L) (hd : L ⊆ Fᶜ \ opens A) :
    ∀ᶠ n in atTop, Disjoint L (Z (S (φ n)) (E (φ n))) := by
  have hf : L ⊆ Fᶜ := fun _ hx => (hd hx).1
  obtain ⟨δ,hδ,hsep⟩ := separated hc hn hs L hl hf
  obtain ⟨m,hm⟩ := hk.2 L hl hf
  have he : ∀ e ∈ raw I w, ¬ Hit L e := by
    rintro e he ⟨x,hx,hy⟩
    obtain ⟨f,hf',horder⟩ := ha.2.1 e he
    apply (hd hy).2
    refine mem_iUnion₂.mpr ⟨f,hf',?_⟩
    have hi := slit_of_cut (hv e he) hx (hf hy)
    rcases horder with rfl | rfl
    · exact hi
    · exact (openSegment_symm ℝ f.2 f.1) ▸ hi
  filter_upwards [h.mono.tendsto_atTop.eventually hsep,
    avoid_row h m hl (hm.trans interior_subset) he] with n hs' he'
  apply Set.disjoint_left.mpr
  rintro x hx (ha' | ⟨e,he'',hx'⟩)
  · exact hδ.not_ge ((hs' x hx x ha').trans_eq (dist_self x))
  · exact he' e he'' ⟨x,hx',hx⟩

theorem extract (hc : IsClosed F) (hn : F.Nonempty) (hs : Samples F S)
    (hm : ∀ n, Mesh (S n) (T n)) (he : ∀ n, E n ⊆ edges (T n))
    (hb : LocalBounds S) (hnc : LocalCount F E) :
    ∃ φ A, LimitCuts F S E φ A := by
  obtain ⟨K,hk⟩ := exhaust hc hn
  obtain ⟨φ,I,v,w,h⟩ := rows hc hn hs hm he hb hnc hk
  obtain ⟨A,ha⟩ := representatives (raw I w)
  have hv : ∀ e ∈ raw I w, Valid F e := fun _ h' => valid hc hn hs hk h h'
  have hf : ∀ L : Set Plane, IsCompact L → L ⊆ Fᶜ → {e ∈ A | Hit L e}.Finite :=
    fun _ hl hd => (finite hk h hl hd).subset fun _ h' => ⟨ha.1 h'.1,h'.2⟩
  have va : ∀ e ∈ A, Valid F e := fun _ h' => hv _ (ha.1 h')
  have ho := opened hc va hf
  have hsimp : Simple E := fun n _ h₁ _ h₂ =>
    (hm n).simple _ (he n h₁) _ (he n h₂)
  refine ⟨φ,A,h.mono,(countable I w).mono ha.1,va,?_,hf,ho,?_,?_⟩
  · exact fun _ h₁ _ h₂ ne => no_crossing h hsimp hv (ha.1 h₁) (ha.1 h₂)
      fun h' => ne (ha.2.2 _ h₁ _ h₂ h')
  · exact fun _ hl hd => avoid hc hn hs hk h hv ha hl hd
  · intro L hl η hη
    have hh : IsCompact (L ∩ (Fᶜ \ opens A)ᶜ) := hl.inter_right ho.isClosed_compl
    have hu := uniform_near (u := fun n => Z (S (φ n)) (E (φ n))) hh
      (fun _ hx _ hη' => pointwise hs h ha.1 hx.2 hη') hη
    exact hu.mono fun _ h' x hx hnx => h' x ⟨hx,hnx⟩
end CC.J
end

end

section
open Set Filter Topology OMA.S_mo_510489
open scoped Classical
noncomputable section
namespace CC
/- Assembly. Only the package statements and the endpoint interfaces are needed. -/
theorem core (F : Set Plane) (hF : IsClosed F) (h4 : FourRays F) : Core F := by
  have hn : F.Nonempty := by
    obtain ⟨r,_,_,hr⟩ := h4 0 1 (Or.inl rfl) 0
    exact ⟨_,hr⟩
  obtain ⟨S,hs⟩ := B.sampling hF h4
  have hb : LocalBounds S := B.local_bounds h4 hs
  have hex : ∀ n, ∃ T, Mesh (S n) T := fun n => C.mesh (hs.1 n).1 (hs.1 n).2
  choose T hm using hex
  have hp : ∀ n, Patches (S n) (T n) := fun n => K.patches (hm n)
  have hd : ∀ n, E.Data (S n) (T n) := fun n =>
    ⟨hm n, fun t ht => D.metrics ((hm n).sound t ht),
      fun _ ht hthin => D.orient (hm n) ht hthin,
      fun _ _ _ hi => D.jump (hm n) hi, D.control (hm n)⟩
  have hpack : ∀ n, ∃ L, Packed (T n) L := fun n => E.pack (hd n)
  choose L hv using hpack
  have hdiv : ∀ n, Division (T n) (L n) := fun n => (hv n).toDivision
  have hg : ∀ n, ∀ l ∈ L n, Good l := by
    intro n l hl
    have hsub := (hdiv n).sub l hl
    apply G.good (hm n) (hp n) hsub ((hdiv n).valid l hl)
    intro hstrip
    have hmem : ∀ a ∈ l, a.t ∈ T n := fun a ha =>
      hsub (by simp only [tris, List.mem_toFinset, List.mem_map]; exact ⟨a,ha,rfl⟩)
    exact CC.F.geometry (S := S n) ⟨hstrip,E.travel hstrip,
      fun a ha => (hm n).sound _ (hmem a ha), fun a ha => (hd n).metrics _ (hmem a ha)⟩
  have hu := E.bounded hd hdiv hb
  have hcnt := E.local_count hd hv hb hu (J.separated hF hn hs)
  have hed : ∀ n, marked (T n) (L n) ⊆ edges (T n) := fun _ => Finset.filter_subset _ _
  obtain ⟨φ,A,hlim⟩ := J.extract hF hn hs hm hed hb hcnt
  refine ⟨A,hlim.count,hlim.valid,hlim.disj,hlim.opened,?_⟩
  intro x hx y hy hw ε he
  have w := K.transfer hm hp hdiv hg hb hu hlim hx hy hw he
  obtain ⟨l,hx',hy',hchain,hxV,hlen⟩ := K.realize w
  exact H.walk_path _ l x y _ hx' hy' hchain hxV hlen


theorem solution : CrosscutDecomposition :=
  H.final (fun _ hU hs hne => A.unbounded_compl hU hs hne) (fun _ hG => A.twist hG) core
end CC
end

end

theorem OMA.solution : type_of% @OMA.S_mo_510489.main := CC.solution
