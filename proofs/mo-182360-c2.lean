import OMAStatements.S_mo_182360_c2
open Set
namespace OMA.P_mo_182360_c2

theorem const_of_countable {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] (f : A → ℝ)
    (hf : Continuous f) (hc : (range f).Countable) (a b : A) : f a = f b :=
  hc.isTotallyDisconnected _ Subset.rfl (isPreconnected_range hf) ⟨a, rfl⟩ ⟨b, rfl⟩

theorem const_of_int {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] (f : A → ℝ)
    (hf : Continuous f) (θ : ℝ) (hc : ∀ a, ∃ m n : ℤ, f a = 2 * Real.pi * m + θ * (2 * Real.pi * n))
    (a b : A) : f a = f b := by
  apply const_of_countable f hf
  apply (countable_range (fun p : ℤ × ℤ => 2 * Real.pi * p.1 + θ * (2 * Real.pi * p.2))).mono
  rintro _ ⟨a, rfl⟩
  obtain ⟨m, n, h⟩ := hc a
  exact ⟨(m, n), h.symm⟩

/-- A continuous function on the plane which is `2π`-periodic in both variables is bounded. -/
theorem bdd_of_periodic (G : ℝ × ℝ → ℝ) (hG : Continuous G)
    (h1 : ∀ x y, G (x + 2 * Real.pi, y) = G (x, y)) (h2 : ∀ x y, G (x, y + 2 * Real.pi) = G (x, y)) :
    ∃ C, ∀ u, |G u| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) (2 * Real.pi) ×ˢ Icc (0:ℝ) (2 * Real.pi))).exists_bound_of_continuousOn
      hG.continuousOn
  refine ⟨C, fun ⟨x, y⟩ => ?_⟩
  have e1 : Function.Periodic (fun x => G (x, y)) (2 * Real.pi) := fun x => h1 x y
  obtain ⟨x', hx', ex⟩ := e1.exists_mem_Ico₀ Real.two_pi_pos x
  have e2 : Function.Periodic (fun y => G (x', y)) (2 * Real.pi) := fun y => h2 x' y
  obtain ⟨y', hy', ey⟩ := e2.exists_mem_Ico₀ Real.two_pi_pos y
  have := hC (x', y') ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩
  rw [ex, ey]; exact this

/-- A lift of a doubly periodic map moves by a linear map up to a bounded error. -/
theorem linear_part (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hp : ∀ u : ℝ × ℝ, ∀ m n : ℤ, ∃ k : ℤ,
      F (u.1 + 2 * Real.pi * m, u.2 + 2 * Real.pi * n) = F u + 2 * Real.pi * k) :
    ∃ a b : ℤ, ∃ C, ∀ u : ℝ × ℝ, |F u - (a * u.1 + b * u.2)| ≤ C := by
  have hpi := Real.pi_pos
  obtain ⟨a, ha⟩ := hp (0, 0) 1 0
  obtain ⟨b, hb⟩ := hp (0, 0) 0 1
  have h1 : ∀ x y, F (x + 2 * Real.pi, y) - F (x, y) = 2 * Real.pi * a := by
    intro x y
    have := const_of_int (fun u : ℝ × ℝ => F (u.1 + 2 * Real.pi, u.2) - F u) (by fun_prop) 0
      (fun u => by
        obtain ⟨k, hk⟩ := hp u 1 0
        refine ⟨k, 0, ?_⟩
        simp at hk ⊢
        linarith) (x, y) (0, 0)
    simp at this ha
    linarith
  have h2 : ∀ x y, F (x, y + 2 * Real.pi) - F (x, y) = 2 * Real.pi * b := by
    intro x y
    have := const_of_int (fun u : ℝ × ℝ => F (u.1, u.2 + 2 * Real.pi) - F u) (by fun_prop) 0
      (fun u => by
        obtain ⟨k, hk⟩ := hp u 0 1
        refine ⟨k, 0, ?_⟩
        simp at hk ⊢
        linarith) (x, y) (0, 0)
    simp at this hb
    linarith
  obtain ⟨C, hC⟩ := bdd_of_periodic (fun u => F u - (a * u.1 + b * u.2)) (by fun_prop)
    (fun x y => by have := h1 x y; simp only; linarith)
    (fun x y => by have := h2 x y; simp only; linarith)
  exact ⟨a, b, C, hC⟩

theorem irr_zero {θ : ℝ} (hθ : Irrational θ) {a b : ℤ} (h : (a : ℝ) + b * θ = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply hθ
    refine ⟨-(a : ℚ) / b, ?_⟩
    push_cast
    field_simp
    linarith
  subst hb
  simp at h
  exact ⟨h, rfl⟩

theorem lin_bdd {c d C : ℝ} (h : ∀ t : ℝ, |c - t * d| ≤ C) : d = 0 := by
  by_contra hd
  have h1 := h ((c - (C + 1)) / d)
  rw [div_mul_cancel₀ _ hd] at h1
  have := le_abs_self (c - (c - (C + 1)))
  linarith

theorem key {θ θ' : ℝ} (hθ : Irrational θ) (H K : ℝ × ℝ → ℝ × ℝ) (hH : Continuous H) (hK : Continuous K)
    (per : ∀ u : ℝ × ℝ, ∀ m n : ℤ, ∃ k l : ℤ, H (u.1 + 2 * Real.pi * m, u.2 + 2 * Real.pi * n)
      = ((H u).1 + 2 * Real.pi * k, (H u).2 + 2 * Real.pi * l))
    (inv : ∀ u : ℝ × ℝ, ∃ k l : ℤ, K (H u) = (u.1 + 2 * Real.pi * k, u.2 + 2 * Real.pi * l))
    (leaf : ∀ t : ℝ, ∃ τ : ℝ, ∃ k l : ℤ, H (t, θ * t)
      = ((H (0, 0)).1 + τ + 2 * Real.pi * k, (H (0, 0)).2 + θ' * τ + 2 * Real.pi * l)) :
    ∃ a b c d : ℤ, (a : ℝ) + b * θ ≠ 0 ∧ θ' * (a + b * θ) = c + d * θ := by
  obtain ⟨a, b, C, hC⟩ := linear_part (fun u => (H u).1) (by fun_prop) (fun u m n => by
    obtain ⟨k, l, h⟩ := per u m n
    exact ⟨k, by rw [h]⟩)
  obtain ⟨c, d, D, hD⟩ := linear_part (fun u => (H u).2) (by fun_prop) (fun u m n => by
    obtain ⟨k, l, h⟩ := per u m n
    exact ⟨l, by rw [h]⟩)
  have hcon : ∀ t : ℝ, (H (t, θ * t)).2 - θ' * (H (t, θ * t)).1
      = (H (0, 0)).2 - θ' * (H (0, 0)).1 := by
    intro t
    have := const_of_int (fun t : ℝ => (H (t, θ * t)).2 - θ' * (H (t, θ * t)).1
      - ((H (0, 0)).2 - θ' * (H (0, 0)).1)) (by fun_prop) θ' (fun t => by
        obtain ⟨τ, k, l, h⟩ := leaf t
        refine ⟨l, -k, ?_⟩
        simp only [h]
        push_cast
        ring) t 0
    simp at this
    linarith
  have hrel : ((c : ℝ) + d * θ) - θ' * (a + b * θ) = 0 := by
    apply lin_bdd (c := (H (0, 0)).2 - θ' * (H (0, 0)).1) (C := D + |θ'| * C)
    intro t
    rw [← hcon t]
    have e1 := hC (t, θ * t)
    have e2 := hD (t, θ * t)
    simp only at e1 e2
    have : (H (t, θ * t)).2 - θ' * (H (t, θ * t)).1 - t * (((c : ℝ) + d * θ) - θ' * (a + b * θ))
        = ((H (t, θ * t)).2 - (c * t + d * (θ * t))) - θ' * ((H (t, θ * t)).1 - (a * t + b * (θ * t))) := by
      ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    gcongr
  refine ⟨a, b, c, d, ?_, by linarith⟩
  intro h0
  rw [h0] at hrel
  obtain ⟨rfl, rfl⟩ := irr_zero hθ h0
  obtain ⟨rfl, rfl⟩ := irr_zero hθ (a := c) (b := d) (by linarith)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-C) C ×ˢ Icc (-D) D)).exists_bound_of_continuousOn hK.continuousOn
  have hbd : ∀ u, ‖K (H u)‖ ≤ B := by
    intro u
    apply hB
    have e1 := hC u
    have e2 := hD u
    simp at e1 e2
    exact ⟨abs_le.1 e1, abs_le.1 e2⟩
  have hc : ∀ x : ℝ, (K (H (x, 0))).1 - x = (K (H (0, 0))).1 - 0 := by
    intro x
    exact const_of_int (fun x : ℝ => (K (H (x, 0))).1 - x) (by fun_prop) 0 (fun x => by
      obtain ⟨k, l, h⟩ := inv (x, 0)
      refine ⟨k, 0, ?_⟩
      simp [h]) x 0
  have : (1 : ℝ) = 0 := by
    apply lin_bdd (c := -(K (H (0, 0))).1) (C := B)
    intro t
    have e := hc t
    have e3 := (norm_fst_le _).trans (hbd (t, 0))
    rw [Real.norm_eq_abs, ← abs_neg] at e3
    have e4 : -(K (H (0, 0))).1 - t * 1 = -(K (H (t, 0))).1 := by linarith
    rw [e4]; exact e3
  exact one_ne_zero this

theorem lift1 (f : ℝ × ℝ → ℂ) (hf : Continuous f) (a : ℝ) (ha : 0 < a)
    (h : ∀ u, ∃ x : ℝ, f u = a * Circle.exp x) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ u, f u = a * Circle.exp (g u) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hmem : ∀ u, f u / a ∈ Submonoid.unitSphere ℂ := by
    intro u
    obtain ⟨x, hx⟩ := h u
    rw [hx, mul_div_cancel_left₀ _ ha']
    exact (Circle.exp x).2
  let F : C(ℝ × ℝ, Circle) := ⟨fun u => ⟨f u / a, hmem u⟩, by
    apply Continuous.subtype_mk; fun_prop⟩
  obtain ⟨x, hx⟩ := h (0, 0)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0) x (by
    apply Circle.ext
    change _ = f (0, 0) / a
    rw [hx, mul_div_cancel_left₀ _ ha'])
  refine ⟨g, g.continuous, fun u => ?_⟩
  have : Circle.exp (g u) = F u := congrFun hg u
  rw [this]
  change f u = a * (f u / a)
  field_simp

open OMA.S_mo_182360_c2
open scoped ContDiff ComplexConjugate

/-- The field on `S3`: rotation speeds `1` and `2 + |z|²`. -/
noncomputable def V (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * p.1, Complex.I * ((2 + ‖p.1‖ ^ 2 : ℝ) : ℂ) * p.2)

/-- Its projection to `S2`. -/
noncomputable def X (q : ℂ × ℝ) : ℂ × ℝ := (-(Complex.I * (((3 + q.2) / 2 : ℝ) : ℂ) * q.1), 0)

/-- The standard torus with radii `a`, `b`. -/
noncomputable def P (a b : ℝ) (u : ℝ × ℝ) : ℂ × ℂ :=
  (a * Complex.exp (u.1 * Complex.I), b * Complex.exp (u.2 * Complex.I))

theorem smooth_V : ContDiff ℝ ∞ V := by
  have h : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ((2 + ‖p.1‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_fst.norm_sq ℝ))
  exact (contDiff_const.mul contDiff_fst).prodMk ((contDiff_const.mul h).mul contDiff_snd)

theorem smooth_X : ContDiff ℝ ∞ X := by
  have h : ContDiff ℝ ∞ (fun p : ℂ × ℝ => (((3 + p.2) / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.add contDiff_snd).div_const _)
  exact ((contDiff_const.mul h).mul contDiff_fst).neg.prodMk contDiff_const

theorem smooth_P (a b : ℝ) : ContDiff ℝ ∞ (P a b) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.mul (h1.mul contDiff_const).cexp).prodMk
    (contDiff_const.mul (h2.mul contDiff_const).cexp)

theorem smooth_hopf : ContDiff ℝ ∞ hopf := by
  have h : ContDiff ℝ ∞ (fun p : ℂ × ℂ => conj p.2) := Complex.conjCLE.contDiff.comp contDiff_snd
  exact ((contDiff_const.mul contDiff_fst).mul h).prodMk
    ((contDiff_fst.norm_sq ℝ).sub (contDiff_snd.norm_sq ℝ))

theorem dcongr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {d d' : E} {t : ℝ}
    (h : HasDerivAt f d t) (hf : g = f) (hd : d' = d) : HasDerivAt g d' t := by
  rw [hf, hd]; exact h

theorem hasDeriv_rot (z : ℂ) (c t : ℝ) :
    HasDerivAt (fun t : ℝ => z * Complex.exp ((c * t : ℝ) * Complex.I))
      (Complex.I * c * (z * Complex.exp ((c * t : ℝ) * Complex.I))) t := by
  have h : HasDerivAt (fun t : ℝ => ((c * t : ℝ) : ℂ) * Complex.I) (((c * 1 : ℝ) : ℂ) * Complex.I) t :=
    (((hasDerivAt_id t).const_mul c).ofReal_comp).mul_const _
  refine dcongr ((h.cexp).const_mul z) rfl ?_
  push_cast; ring

theorem norm_rot (z : ℂ) (x : ℝ) : ‖z * Complex.exp (x * Complex.I)‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The solution of `V` through `p`. -/
noncomputable def flow (p : ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  (p.1 * Complex.exp ((1 * t : ℝ) * Complex.I), p.2 * Complex.exp (((2 + ‖p.1‖ ^ 2) * t : ℝ) * Complex.I))

theorem flow_zero (p : ℂ × ℂ) : flow p 0 = p := by simp [flow]

theorem flow_sol (p : ℂ × ℂ) : IsSolution V (flow p) := by
  intro t
  have := (hasDeriv_rot p.1 1 t).prodMk (hasDeriv_rot p.2 (2 + ‖p.1‖ ^ 2) t)
  refine dcongr this rfl ?_
  simp only [V, flow, norm_rot, Complex.ofReal_one, mul_one]

theorem rot_unique (g : ℝ → ℂ) (c : ℝ) (h : ∀ t, HasDerivAt g (Complex.I * c * g t) t) (t : ℝ) :
    g t = g 0 * Complex.exp ((c * t : ℝ) * Complex.I) := by
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => g t * (1 * Complex.exp (((-c) * t : ℝ) * Complex.I))) 0 t := by
    intro t
    refine dcongr ((h t).mul (hasDeriv_rot 1 (-c) t)) rfl ?_
    push_cast; ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  simp only [one_mul, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h2
  rw [← h2, mul_assoc, ← Complex.exp_add]
  have : ((-c * t : ℝ) : ℂ) * Complex.I + ((c * t : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, mul_one]

theorem sol_unique (γ : ℝ → ℂ × ℂ) (h : IsSolution V γ) (t : ℝ) : γ t = flow (γ 0) t := by
  have h1 : ∀ t, (γ t).1 = (γ 0).1 * Complex.exp ((1 * t : ℝ) * Complex.I) := by
    apply rot_unique (fun t => (γ t).1) 1
    intro t
    have : HasDerivAt (fun t => (γ t).1) (V (γ t)).1 t := 
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := γ t)).comp_hasDerivAt t (h t)
    simpa [V] using this
  have h2 : ∀ t, (γ t).2 = (γ 0).2 * Complex.exp (((2 + ‖(γ 0).1‖ ^ 2) * t : ℝ) * Complex.I) := by
    apply rot_unique (fun t => (γ t).2) (2 + ‖(γ 0).1‖ ^ 2)
    intro t
    have : HasDerivAt (fun t => (γ t).2) (V (γ t)).2 t := 
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := γ t)).comp_hasDerivAt t (h t)
    have e : ‖(γ t).1‖ = ‖(γ 0).1‖ := by rw [h1 t, norm_rot]
    simp only [V, e] at this
    exact this
  exact Prod.ext (h1 t) (h2 t)

theorem sameOrbit_iff (p q : ℂ × ℂ) : SameOrbit V p q ↔ ∃ t, flow p t = q := by
  constructor
  · rintro ⟨γ, h, h0, t, ht⟩
    exact ⟨t, by rw [← h0, ← sol_unique γ h t, ht]⟩
  · rintro ⟨t, ht⟩
    exact ⟨flow p, flow_sol p, flow_zero p, t, ht⟩

theorem flow_P {a : ℝ} (b : ℝ) (u : ℝ × ℝ) (t : ℝ) :
    flow (P a b u) t = P a b (u.1 + t, u.2 + (2 + a ^ 2) * t) := by
  have e : ‖(P a b u).1‖ ^ 2 = a ^ 2 := by
    simp only [P, norm_rot]; simp
  unfold flow
  rw [e]
  simp only [P, mul_assoc, ← Complex.exp_add]
  push_cast
  congr 4 <;> ring

theorem exp_eq (x y : ℝ) : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) ↔
    ∃ n : ℤ, y = x + 2 * Real.pi * n := by
  rw [eq_comm, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have : (x : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I)
      = ((x + 2 * Real.pi * n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, mul_left_inj' Complex.I_ne_zero]
  norm_cast

theorem P_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ × ℝ) : P a b u = P a b v ↔
    ∃ m n : ℤ, v = (u.1 + 2 * Real.pi * m, u.2 + 2 * Real.pi * n) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [P, Prod.ext_iff, mul_right_inj' ha', mul_right_inj' hb', exp_eq]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩; exact ⟨m, n, hm, hn⟩
  · rintro ⟨m, n, hm, hn⟩; exact ⟨⟨m, hm⟩, n, hn⟩

theorem deriv_P (a b : ℝ) (u v : ℝ × ℝ) : fderiv ℝ (P a b) u v =
    (Complex.I * v.1 * (P a b u).1, Complex.I * v.2 * (P a b u).2) := by
  have h1 : HasFDerivAt (P a b) (fderiv ℝ (P a b) u) (u + (0:ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((smooth_P a b).differentiable (by simp) u).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u
  have h3 := h1.comp_hasDerivAt (0:ℝ) h2
  refine h3.unique ?_
  have := (hasDeriv_rot (P a b u).1 v.1 0).prodMk (hasDeriv_rot (P a b u).2 v.2 0)
  refine dcongr this ?_ ?_
  · funext t
    simp only [P, Function.comp, mul_assoc, ← Complex.exp_add]
    simp
    constructor <;> left <;> congr 1 <;> ring
  · simp

theorem hopf_lift (p : ℂ × ℂ) (hp : p ∈ S3) : fderiv ℝ hopf p (V p) = X (hopf p) := by
  have h1 : HasFDerivAt hopf (fderiv ℝ hopf p) (flow p 0) := by
    rw [flow_zero]
    exact (smooth_hopf.differentiable (by simp) p).hasFDerivAt
  have h2 := flow_sol p 0
  rw [flow_zero] at h2
  have h3 := h1.comp_hasDerivAt (0:ℝ) h2
  refine h3.unique ?_
  have := (hasDeriv_rot (hopf p).1 (-(1 + ‖p.1‖ ^ 2)) 0).prodMk (hasDerivAt_const (0:ℝ) (hopf p).2)
  refine dcongr this ?_ ?_
  · funext t
    simp only [Function.comp, hopf, flow, norm_rot]
    refine Prod.ext ?_ rfl
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    have : Complex.exp (((-(1 + ‖p.1‖ ^ 2) * t : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((1 * t : ℝ) : ℂ) * Complex.I) * Complex.exp ((((2 + ‖p.1‖ ^ 2) * t : ℝ) : ℂ) * -Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  · have e : (3 + (hopf p).2) / 2 = 1 + ‖p.1‖ ^ 2 := by
      have : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
      simp only [hopf]; linarith
    simp only [X, e]
    simp
    ring

theorem X_center : IsCenter X (0, 1) := by
  refine ⟨by simp [S2], by simp [X], {q | 0 < q.2}, ?_, ?_⟩
  · exact (isOpen_lt continuous_const continuous_snd).mem_nhds (by simp)
  rintro q ⟨hq0, hq⟩ hne
  have hq0 : 0 < q.2 := hq0
  have hq : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
  have h1 : q.1 ≠ 0 := by
    intro h
    apply hne
    rw [h] at hq
    simp at hq
    rcases hq with hq | hq
    · exact Prod.ext h hq
    · linarith
  have hc : 0 < (3 + q.2) / 2 := by linarith
  refine ⟨?_, fun t => (q.1 * Complex.exp (((-((3 + q.2) / 2)) * t : ℝ) * Complex.I), q.2), ?_, by simp,
    2 * Real.pi / ((3 + q.2) / 2), by positivity, ?_⟩
  · intro h
    have := congrArg Prod.fst h
    simp only [X, Prod.fst_zero, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, h1, or_false, false_or] at this
    exact hc.ne' (by exact_mod_cast this)
  · intro t
    have := (hasDeriv_rot q.1 (-((3 + q.2) / 2)) t).prodMk (hasDerivAt_const t q.2)
    refine dcongr this rfl ?_
    simp only [X]
    push_cast
    refine Prod.ext ?_ rfl
    simp only; ring
  · intro t
    refine Prod.ext ?_ rfl
    simp only
    congr 1
    rw [exp_eq]
    refine ⟨1, ?_⟩
    push_cast
    field_simp
    ring

theorem kron {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) (hθ : Irrational (2 + a ^ 2)) :
    IsKroneckerTorus V (range (P a b)) := by
  have n1 : ∀ u, ‖(P a b u).1‖ = a := fun u => by simp only [P, norm_rot]; simp [ha.le]
  have n2 : ∀ u, ‖(P a b u).2‖ = b := fun u => by simp only [P, norm_rot]; simp [hb.le]
  refine ⟨?_, 2 + a ^ 2, P a b, hθ, smooth_P a b, rfl, P_eq ha hb, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    change ‖(P a b u).1‖ ^ 2 + ‖(P a b u).2‖ ^ 2 = 1
    rw [n1, n2, hab]
  · intro u
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [deriv_P] at hv
    have z1 : (P a b u).1 ≠ 0 := by rw [← norm_ne_zero_iff, n1]; exact ha.ne'
    have z2 : (P a b u).2 ≠ 0 := by rw [← norm_ne_zero_iff, n2]; exact hb.ne'
    simpa [Prod.ext_iff, z1, z2] using hv
  · intro u
    refine ⟨1, one_ne_zero, ?_⟩
    rw [deriv_P, one_smul]
    simp only [V, n1]
    simp

theorem lift2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ × ℝ → ℂ × ℂ) (hf : Continuous f)
    (h : ∀ u, f u ∈ range (P a b)) : ∃ H : ℝ × ℝ → ℝ × ℝ, Continuous H ∧ ∀ u, f u = P a b (H u) := by
  obtain ⟨g1, c1, h1⟩ := lift1 (fun u => (f u).1) (by fun_prop) a ha (fun u => by
    obtain ⟨v, hv⟩ := h u
    exact ⟨v.1, by rw [← hv]; rfl⟩)
  obtain ⟨g2, c2, h2⟩ := lift1 (fun u => (f u).2) (by fun_prop) b hb (fun u => by
    obtain ⟨v, hv⟩ := h u
    exact ⟨v.2, by rw [← hv]; rfl⟩)
  exact ⟨fun u => (g1 u, g2 u), by fun_prop, fun u => Prod.ext (h1 u) (h2 u)⟩

theorem equiv_rel {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hθ : Irrational (2 + a ^ 2)) (h : TopEquivalent V (range (P a b)) (range (P a' b'))) :
    ∃ i j k l : ℤ, (i : ℝ) + j * (2 + a ^ 2) ≠ 0 ∧ (2 + a' ^ 2) * (i + j * (2 + a ^ 2)) = k + l * (2 + a ^ 2) := by
  obtain ⟨h, hh⟩ := h
  have cP := (smooth_P a b).continuous
  have cP' := (smooth_P a' b').continuous
  obtain ⟨H, cH, eH⟩ := lift2 ha' hb' (fun u => (h ⟨P a b u, u, rfl⟩ : ℂ × ℂ)) (by fun_prop)
    (fun u => (h _).2)
  obtain ⟨K, cK, eK⟩ := lift2 ha hb (fun u => (h.symm ⟨P a' b' u, u, rfl⟩ : ℂ × ℂ)) (by fun_prop)
    (fun u => (h.symm _).2)
  apply key hθ H K cH cK
  · intro u m n
    rw [← P_eq ha' hb', ← eH, ← eH]
    have : P a b u = P a b (u.1 + 2 * Real.pi * m, u.2 + 2 * Real.pi * n) := (P_eq ha hb _ _).2 ⟨m, n, rfl⟩
    simp only [this]
  · intro u
    rw [← P_eq ha hb, ← eK]
    have : (⟨P a' b' (H u), H u, rfl⟩ : range (P a' b')) = h ⟨P a b u, u, rfl⟩ := Subtype.ext (eH u).symm
    rw [this, Homeomorph.symm_apply_apply]
  · intro t
    have h1 := (hh ⟨P a b (0, 0), _, rfl⟩ ⟨P a b (t, (2 + a ^ 2) * t), _, rfl⟩).1 (by
      rw [sameOrbit_iff]
      exact ⟨t, by rw [flow_P]; simp⟩)
    rw [sameOrbit_iff, eH, eH] at h1
    obtain ⟨τ, hτ⟩ := h1
    rw [flow_P, P_eq ha' hb'] at hτ
    obtain ⟨m, n, e⟩ := hτ
    exact ⟨τ, m, n, e⟩

theorem countable_rel (θ : ℝ) : {θ' : ℝ | ∃ i j k l : ℤ, (i : ℝ) + j * θ ≠ 0 ∧
    θ' * (i + j * θ) = k + l * θ}.Countable := by
  apply (countable_range (fun p : ℤ × ℤ × ℤ × ℤ =>
    ((p.2.2.1 : ℝ) + p.2.2.2 * θ) / (p.1 + p.2.1 * θ))).mono
  rintro θ' ⟨i, j, k, l, h0, h⟩
  exact ⟨(i, j, k, l), by simp only; rw [← h]; field_simp⟩

theorem slopes : ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo (2:ℝ) 3 ∧ Irrational (s n)) ∧
    ∀ m n, m < n → ¬ ∃ i j k l : ℤ, (i : ℝ) + j * s m ≠ 0 ∧ s n * (i + j * s m) = k + l * s m := by
  apply exists_seq_of_forall_finset_exists (fun x : ℝ => x ∈ Ioo (2:ℝ) 3 ∧ Irrational x)
    (fun x y => ¬ ∃ i j k l : ℤ, (i : ℝ) + j * x ≠ 0 ∧ y * (i + j * x) = k + l * x)
  intro s _
  have hc : ((⋃ x ∈ s, {θ' : ℝ | ∃ i j k l : ℤ, (i : ℝ) + j * x ≠ 0 ∧ θ' * (i + j * x) = k + l * x})
      ∪ range ((↑) : ℚ → ℝ)).Countable :=
    (s.countable_toSet.biUnion fun x _ => countable_rel x).union (countable_range _)
  have hn : ¬ (Ioo (2:ℝ) 3).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by norm_num), not_le]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨y, hy, hy'⟩ := not_subset.1 (fun h => hn (hc.mono h))
  simp only [mem_union, not_or] at hy'
  refine ⟨y, ⟨hy, hy'.2⟩, fun x hx h => hy'.1 ?_⟩
  exact mem_biUnion hx h

theorem topEquivalent_symm {T T' : Set (ℂ × ℂ)} (h : TopEquivalent V T T') : TopEquivalent V T' T := by
  obtain ⟨h, hh⟩ := h
  exact ⟨h.symm, fun x y => by simpa using (hh (h.symm x) (h.symm y)).symm⟩

end OMA.P_mo_182360_c2

open OMA.P_mo_182360_c2 OMA.S_mo_182360_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_182360_c2.main := by
  obtain ⟨s, hs, hr⟩ := slopes
  refine ⟨V, X, ⟨smooth_V, ?_⟩, ?_, ⟨smooth_X, ?_⟩, hopf_lift, ⟨_, X_center⟩,
    fun n => range (P (√(s n - 2)) (√(3 - s n))), fun n => ?_, ?_⟩
  · intro p _
    simp only [V, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro p hp h
    have hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have h3 : ((2 + ‖p.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : (2 + ‖p.1‖ ^ 2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    simp only [V, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Complex.I_ne_zero, h3, false_or] at h1 h2
    rw [h1, h2] at hp
    simp at hp
  · intro q _
    simp only [X, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hs n
    have e1 : √(s n - 2) ^ 2 = s n - 2 := Real.sq_sqrt (by linarith)
    have e2 : √(3 - s n) ^ 2 = 3 - s n := Real.sq_sqrt (by linarith)
    apply kron (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
    · rw [e1, e2]; ring
    · rw [e1]; convert h3 using 1; ring
  · have main : ∀ m n, m < n → ¬ TopEquivalent V (range (P (√(s m - 2)) (√(3 - s m))))
        (range (P (√(s n - 2)) (√(3 - s n)))) := by
      intro m n hmn h
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs m
      obtain ⟨⟨h1', h2'⟩, h3'⟩ := hs n
      have e1 : 2 + √(s m - 2) ^ 2 = s m := by rw [Real.sq_sqrt (by linarith)]; ring
      have e1' : 2 + √(s n - 2) ^ 2 = s n := by rw [Real.sq_sqrt (by linarith)]; ring
      have := equiv_rel (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
        (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith)) (by rw [e1]; exact h3) h
      rw [e1, e1'] at this
      exact hr m n hmn this
    intro m n hmn h
    rcases lt_or_gt_of_ne hmn with h' | h'
    · exact main m n h' h
    · exact main n m h' (topEquivalent_symm h)
