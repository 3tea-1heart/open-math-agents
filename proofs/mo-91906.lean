import OMAStatements.S_mo_91906
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_91906
open scoped Matrix

lemma part1 (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (α : V →ₗ[ℝ] ℝ)
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : IsPair α ω) : ∃! R, IsReeb α ω R := by
  obtain ⟨halt, hn, hk⟩ := h
  let A : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) := ω + α.smulRight α
  have hi : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    have h1 (w : V) : ω v w + α v * α w = 0 := LinearMap.congr_fun hv w
    have hz : α v = 0 := by simpa [halt] using h1 v
    exact hk v hz fun w _ => by simpa [hz] using h1 w
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi α
  have he (w : V) : ω v w + α v * α w = α w := LinearMap.congr_fun hv w
  have h1 : α v = 1 := by
    have hh : α v * α v = α v := by simpa [halt] using he v
    refine (IsIdempotentElem.iff_eq_zero_or_one.1 hh).resolve_left fun h => hn ?_
    rw [← hv, hk v h fun w hw => by simpa [h, hw] using he w, map_zero]
  refine ⟨v, ⟨h1, fun w => by simpa [h1] using he w⟩, fun r ⟨hr1, hr2⟩ =>
    hi <| hv ▸ LinearMap.ext fun w => show ω r w + α r * α w = α w by simp [hr1, hr2]⟩

/-- The two-form dual to `B`. -/
def vol (B : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := crossProduct.compr₂ (dotProductEquiv ℝ _ B)

lemma vol_pair (a : E →ₗ[ℝ] ℝ) (c : ℝ) (r : E) (hc : c ≠ 0) (h : a r = 1) :
    IsPair a (vol (c • r)) ∧ IsReeb a (vol (c • r)) r := by
  obtain ⟨A, rfl⟩ := (dotProductEquiv ℝ (Fin 3)).surjective a
  replace h : A ⬝ᵥ r = 1 := h
  refine ⟨⟨fun v => by simp [vol], fun h0 => one_ne_zero (h.symm.trans (LinearMap.congr_fun h0 r)),
    fun u (hu : A ⬝ᵥ u = 0) hw => ?_⟩, h, fun w => by simp [vol]⟩
  have key : r ⨯₃ u = 0 := dotProduct_eq_zero _ fun w => by
    rw [dotProduct_comm, triple_product_permutation]
    simpa [vol, hc] using hw (w - (A ⬝ᵥ w) • r) (by simp [h])
  simpa [key, hu, h, dotProduct_comm r] using (cross_cross_eq_smul_sub_smul' A r u).symm

/-- The vector dual to an alternating form. -/
def axial (w : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E :=
  ![w (Pi.single 1 1) (Pi.single 2 1), w (Pi.single 2 1) (Pi.single 0 1),
    w (Pi.single 0 1) (Pi.single 1 1)]

lemma vol_axial (w : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (alt : ∀ v, w v v = 0) : vol (axial w) = w := by
  refine (Pi.basisFun ℝ (Fin 3)).ext fun i => (Pi.basisFun ℝ (Fin 3)).ext fun j => ?_
  have := LinearMap.IsAlt.neg (B := w) alt
  fin_cases i <;> fin_cases j <;> simp [vol, axial, cross_apply, alt, this]

lemma vol_coef (w : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : E) (hr : r ≠ 0) (alt : ∀ v, w v v = 0)
    (h : ∀ v, w r v = 0) : vol ((axial w ⬝ᵥ r / (r ⬝ᵥ r)) • r) = w := by
  have h0 : axial w ⨯₃ r = 0 := dotProduct_eq_zero _ fun v => by
    rw [dotProduct_comm, triple_product_permutation]
    exact (LinearMap.congr_fun₂ (vol_axial w alt) r v).trans (h v)
  have key := cross_cross_eq_smul_sub_smul' r (axial w) r
  rw [h0, map_zero, eq_comm, sub_eq_zero] at key
  rw [div_eq_inv_mul, mul_smul, ← key, inv_smul_smul₀ (dotProduct_self_eq_zero.not.2 hr),
    vol_axial w alt]

lemma contDiff_dot {f g : ℝ × E → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => f x ⬝ᵥ g x :=
  ContDiff.sum fun i _ => (contDiff_pi.1 hf i).mul (contDiff_pi.1 hg i)

lemma part2 (α₀ : E → E →ₗ[ℝ] ℝ) (ω₀ : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : ℝ → E → E)
    (h : IsDeformation (fun _ => α₀) (fun _ => ω₀) (fun _ => R 0)) (hR : IsField R)
    (hn : ∀ t p, R t p ≠ 0) : ∃ α ω, IsDeformation α ω R ∧ α 0 = α₀ ∧ ω 0 = ω₀ := by
  obtain ⟨⟨ha, ha'⟩, ⟨hw, hw'⟩, hp⟩ := h
  obtain ⟨hr, hr'⟩ := hR
  have hs t p : R t p ⬝ᵥ R t p ≠ 0 := dotProduct_self_eq_zero.not.2 (hn t p)
  have hr0 : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => R 0 x.2 :=
    hr.comp (contDiff_const.prodMk contDiff_snd)
  let c (p : E) : ℝ := axial (ω₀ p) ⬝ᵥ R 0 p / (R 0 p ⬝ᵥ R 0 p)
  have hv p : vol (c p • R 0 p) = ω₀ p := vol_coef _ _ (hn 0 p) (hp 0 p).1.1 (hp 0 p).2.2
  have hc p : c p ≠ 0 := fun h0 => by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := α₀ p) (by simp))
    exact hu0 ((hp 0 p).1.2.2 u hu fun w _ =>
      show ω₀ p u w = 0 by rw [← hv p, h0, zero_smul]; simp [vol])
  refine ⟨fun t p => α₀ p + ((1 - α₀ p (R t p)) / (R t p ⬝ᵥ R t p)) • dotProductEquiv ℝ _ (R t p),
    fun t p => vol (c p • R t p), ⟨⟨fun u => ?_, fun t n p => ?_⟩, ⟨fun u w => ?_, fun t n p => ?_⟩,
    fun t p => vol_pair _ _ _ (hc p) ?_⟩, funext fun p => ?_, funext hv⟩
  · have hαR : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => α₀ x.2 (R x.1 x.2) := by
      simp_rw [LinearMap.pi_apply_eq_sum_univ (α₀ _) (R _ _)]
      exact ContDiff.sum fun i _ => (contDiff_pi.1 hr i).smul (ha _)
    exact (ha u).add (((contDiff_const.sub hαR).div (contDiff_dot hr hr) fun x => hs _ _).mul
      (contDiff_dot hr contDiff_const))
  · have : α₀ (shift n p) = α₀ p := ha' 0 n p
    simp only [this, hr']
  · have hax : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => axial (ω₀ x.2) :=
      contDiff_pi.2 fun i => by fin_cases i <;> exact hw _ _
    exact contDiff_dot (((contDiff_dot hax hr0).div (contDiff_dot hr0 hr0) fun x => hs _ _).smul hr)
      contDiff_const
  · have : ω₀ (shift n p) = ω₀ p := hw' 0 n p
    simp only [c, this, hr']
  · simp [div_mul_cancel₀ _ (hs t p)]
  · have : α₀ p (R 0 p) = 1 := (hp 0 p).2.1
    simp [this]

lemma scal_unique (x : ℝ → ℝ) (h : ∀ t, HasDerivAt x (Real.sin (2 * Real.pi * x t)) t)
    (h0 : Real.sin (2 * Real.pi * x 0) = 0) (t : ℝ) : x t = x 0 :=
  congrFun (ODE_solution_unique_univ (v := fun _ y => Real.sin (2 * Real.pi * y))
    (s := fun _ => Set.univ) (g := fun _ => x 0) (t₀ := 0)
    (fun _ => (Real.lipschitzWith_sin.comp (lipschitzWith_smul (2 * Real.pi))).lipschitzOnWith)
    (fun t => ⟨h t, trivial⟩) (fun t => ⟨by simpa [h0] using hasDerivAt_const t (x 0), trivial⟩) rfl) t

lemma sin_zero (x : ℝ) (h : Real.sin (2 * Real.pi * x) = 0) :
    ∃ (a : Fin 2) (m : ℤ), x = m + ((a : ℕ) : ℝ) / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hx : x = n / 2 := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [← hn]; ring)
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  exacts [⟨0, k, by simp [hx]⟩, ⟨1, k, by simp [hx]; ring⟩]

lemma X_circle {a b : Fin 2} {p : E} (hp : p ∈ circle a b) :
    Real.sin (2 * Real.pi * p 0) = 0 ∧ Real.sin (2 * Real.pi * p 1) = 0 := by
  obtain ⟨m, n, h0, h1⟩ := hp
  have h (m : ℤ) (a : ℕ) : Real.sin (2 * Real.pi * (m + a / 2)) = 0 :=
    Real.sin_eq_zero_iff.2 ⟨2 * m + a, by push_cast; ring⟩
  exact ⟨h0 ▸ h _ _, h1 ▸ h _ _⟩

lemma line_orbit {a b : Fin 2} {p : E} (hp : p ∈ circle a b) : IsOrbit X (line p) := by
  obtain ⟨h0, h1⟩ := X_circle hp
  refine fun t => hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [X, line, h0] using hasDerivAt_const t (p 0)
  · simpa [X, line, h1] using hasDerivAt_const t (p 1)
  · simpa [X, line] using (hasDerivAt_id t).const_add (p 2)

lemma line_zero (p : E) : line p 0 = p := by
  ext i; fin_cases i <;> simp [line]

lemma circle_closed (a b : Fin 2) : IsClosed (circle a b) := by
  have h (i : Fin 3) (c : ℝ) : IsClosed {p : E | ∃ m : ℤ, p i = m + c} := by
    convert Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      (by fun_prop : Continuous fun p : E => p i - c) using 1
    exact Set.ext fun _ => exists_congr fun _ => eq_comm.trans eq_sub_iff_add_eq.symm
  simp only [circle, exists_and_left, exists_and_right]
  exact (h 0 _).inter (h 1 _)

lemma circle_inv (a b : Fin 2) : IsInvariant X (circle a b) := by
  refine ⟨⟨![((a : ℕ) : ℝ) / 2, ((b : ℕ) : ℝ) / 2, 0], 0, 0, by simp, by simp⟩,
    circle_closed a b, ?_, fun p hp => ⟨line p, line_orbit hp, line_zero p⟩, fun γ hγ h0 t => ?_⟩
  · rintro k p ⟨m, n, h0, h1⟩
    exact ⟨m + k 0, n + k 1, by simp only [shift, h0]; push_cast; ring,
      by simp only [shift, h1]; push_cast; ring⟩
  · obtain ⟨s0, s1⟩ := X_circle h0
    obtain ⟨m, n, hm, hn⟩ := h0
    exact ⟨m, n, (scal_unique (γ · 0) (fun t => hasDerivAt_pi.1 (hγ t) 0) s0 t).trans hm,
      (scal_unique (γ · 1) (fun t => hasDerivAt_pi.1 (hγ t) 1) s1 t).trans hn⟩

lemma circle_sub {a b : Fin 2} {S : Set E} (hS : IsInvariant X S) {p : E} (hp : p ∈ circle a b)
    (hpS : p ∈ S) : circle a b ⊆ S := by
  rintro q ⟨m', n', h0', h1'⟩
  have h1 : line p (q 2 - p 2) ∈ S := hS.2.2.2.2 _ (line_orbit hp) (by rwa [line_zero]) _
  obtain ⟨m, n, h0, h1''⟩ := hp
  convert hS.2.2.1 ![m' - m, n' - n, 0] _ h1 using 1
  ext i
  fin_cases i <;> simp [shift, line, h0, h0', h1', h1''] <;> ring

lemma exists_circle {S : Set E} (hS : IsInvariant X S) : ∃ a b, circle a b ⊆ S := by
  let V : E → ℝ := fun p => Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)
  have hred (p : E) (hp : p ∈ S) : ∃ q ∈ S ∩ Set.Icc (0 : E) 1, V q = V p := by
    have e : shift (fun i => -⌊p i⌋) p = fun i => Int.fract (p i) := by
      funext i; simp [shift, ← Int.self_sub_floor, sub_eq_add_neg]
    refine ⟨fun i => Int.fract (p i), ⟨e ▸ hS.2.2.1 _ p hp, fun i => Int.fract_nonneg _,
      fun i => (Int.fract_lt_one _).le⟩, ?_⟩
    have hh (y : ℝ) : Real.cos (2 * Real.pi * Int.fract y) = Real.cos (2 * Real.pi * y) := by
      rw [Int.fract, mul_sub, mul_comm _ (⌊y⌋ : ℝ), Real.cos_sub_int_mul_two_pi]
    simp only [V, hh]
  obtain ⟨p0, hp0⟩ := hS.1
  obtain ⟨q0, hq0, -⟩ := hred p0 hp0
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.inter_left hS.2.1).exists_isMinOn ⟨q0, hq0⟩
    (show Continuous V by fun_prop).continuousOn
  obtain ⟨γ, hγ, rfl⟩ := hS.2.2.2.1 p hp.1
  have hloc : IsLocalMin (fun t => V (γ t)) 0 := Filter.Eventually.of_forall fun t => by
    obtain ⟨r, hr, e⟩ := hred _ (hS.2.2.2.2 γ hγ hp.1 t)
    exact (hmin hr).trans e.le
  have hz := hloc.hasDerivAt_eq_zero
    (((hasDerivAt_pi.1 (hγ 0) 0).const_mul (2 * Real.pi)).cos.add
      ((hasDerivAt_pi.1 (hγ 0) 1).const_mul (2 * Real.pi)).cos)
  simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
  have key (x y : ℝ) (h : -x * (2 * Real.pi * x) + -y * (2 * Real.pi * y) = 0) : x = 0 := by
    have : x * x + y * y = 0 := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -h)
    exact (mul_self_add_mul_self_eq_zero.1 this).1
  obtain ⟨a, m, ha⟩ := sin_zero _ (key _ _ hz)
  obtain ⟨b, n, hb⟩ := sin_zero _ (key _ _ ((add_comm _ _).trans hz))
  exact ⟨a, b, circle_sub hS ⟨m, n, ha, hb⟩ hp.1⟩

lemma minimal_iff (S : Set E) : IsMinimalSet X S ↔ ∃ a b, S = circle a b := by
  constructor
  · rintro ⟨hS, hm⟩
    obtain ⟨a, b, h⟩ := exists_circle hS
    exact ⟨a, b, (hm _ (circle_inv a b) h).symm⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨circle_inv a b, fun S' hS' hsub => hsub.antisymm ?_⟩
    obtain ⟨p, hp⟩ := hS'.1
    exact circle_sub hS' (hsub hp) hp

lemma lin_zero (y : ℝ → ℝ) (l : ℝ) (hl : l ≠ 0) (h : ∀ t, HasDerivAt y (l * y t) t)
    (h1 : y 1 = y 0) (t : ℝ) : y t = 0 := by
  have hc (t : ℝ) : y t * Real.exp (-l * t) = y 0 := by
    have hd (t : ℝ) : HasDerivAt (fun t => y t * Real.exp (-l * t)) 0 t :=
      ((h t).mul ((hasDerivAt_id t).const_mul (-l)).exp).congr_deriv (by simp; ring)
    simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
  have hy : y 0 = 0 := by
    by_contra hy
    exact hl (by simpa [h1, hy] using hc 1)
  exact (mul_eq_zero.1 ((hc t).trans hy)).resolve_right (Real.exp_pos _).ne'

lemma lineDeriv_X (p w : E) : lineDeriv ℝ X p w =
    ![2 * Real.pi * Real.cos (2 * Real.pi * p 0) * w 0,
      2 * Real.pi * Real.cos (2 * Real.pi * p 1) * w 1, 0] := by
  refine HasLineDerivAt.lineDeriv (hasDerivAt_pi.2 fun i => ?_)
  have h (j : Fin 3) := ((((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (p j)).const_mul
    (2 * Real.pi)).sin
  fin_cases i
  · simpa [X, mul_comm, mul_left_comm, mul_assoc] using h 0
  · simpa [X, mul_comm, mul_left_comm, mul_assoc] using h 1
  · simpa [X] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

lemma nondeg {a b : Fin 2} {p : E} (hp : p ∈ circle a b) (W : ℝ → E)
    (hW : ∀ t, HasDerivAt W (lineDeriv ℝ X (line p t) (W t)) t) (h1 : W 1 = W 0) :
    ∃ c : ℝ, ∀ t, W t = c • X (line p t) := by
  obtain ⟨s0, s1⟩ := X_circle hp
  have hcos (y : ℝ) (h : Real.sin y = 0) : 2 * Real.pi * Real.cos y ≠ 0 :=
    mul_ne_zero Real.two_pi_pos.ne' fun hc => by simpa [h, hc] using Real.sin_sq_add_cos_sq y
  simp only [lineDeriv_X] at hW
  have hd (i : Fin 3) (t : ℝ) := hasDerivAt_pi.1 (hW t) i
  have z0 := lin_zero (W · 0) _ (hcos _ s0) (hd 0) (congrFun h1 0)
  have z1 := lin_zero (W · 1) _ (hcos _ s1) (hd 1) (congrFun h1 1)
  have z2 := is_const_of_deriv_eq_zero (fun t => (hd 2 t).differentiableAt) (fun t => (hd 2 t).deriv)
  refine ⟨W 0 2, fun t => ?_⟩
  ext i
  fin_cases i
  · simpa [X, line, s0] using z0 t
  · simpa [X, line, s1] using z1 t
  · simpa [X, line] using z2 t 0

/-- the homotopy of fields in the example -/
noncomputable def Rt (t : ℝ) (p : E) : E :=
  ![t * Real.sin (2 * Real.pi * p 0), t * Real.sin (2 * Real.pi * p 1), 1]

lemma sin_shift (y : ℝ) (k : ℤ) :
    Real.sin (2 * Real.pi * (y + k)) = Real.sin (2 * Real.pi * y) := by
  rw [← Real.sin_add_int_mul_two_pi (2 * Real.pi * y) k]
  congr 1; ring

lemma ex_def : IsDeformation (fun _ _ => LinearMap.proj 2) (fun t p => vol (Rt t p)) Rt := by
  refine ⟨⟨fun u => contDiff_const, fun _ _ _ => rfl⟩, ⟨fun u w => ?_, fun t n p => ?_⟩,
    fun t p => by simpa using vol_pair (.proj 2) 1 (Rt t p) one_ne_zero (by simp [Rt])⟩
  · exact contDiff_dot (contDiff_pi.2 fun i => by fin_cases i <;> simp [Rt] <;> fun_prop)
      contDiff_const
  · simp only [Rt, shift, sin_shift]

end OMA_Helpers

open OMA.S_mo_91906 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_91906.main := by
  refine ⟨part1, part2, fun _ _ => LinearMap.proj 2, fun t p => vol (Rt t p), Rt, ex_def,
    fun p u w => ⟨rfl, ?_⟩, ?_, minimal_iff, fun a b p hp => ⟨line_orbit hp, ?_, nondeg hp⟩⟩
  · simp [vol, Rt, cross_apply]
  · funext p
    simp [Rt, X]
  · ext i
    fin_cases i <;> simp [line, shift]
