import OMAStatements.S_mo_249509_c2

namespace OMA.P_mo_249509_c2
open OMA.S_mo_249509_c2 Set

abbrev P := Set.Ioi (0 : ℝ)

/-- Data of a member of the cone: a function with its first two derivatives. -/
structure Dat (f : P → ℝ) (F F1 F2 : ℝ → ℝ) : Prop where
  eq : ∀ x : P, F x = f x
  h1 : ∀ x : ℝ, 0 < x → HasDerivAt F (F1 x) x
  h2 : ∀ x : ℝ, 0 < x → HasDerivAt F1 (F2 x) x
  hc : ContinuousOn F2 (Ioi 0)

lemma mem_of {f : P → ℝ} {F F1 F2 : ℝ → ℝ} (d : Dat f F F1 F2) (hp : ∀ x, 0 < f x)
    (hD : ∀ x : ℝ, 0 < x → 0 ≤ F x - x * F1 x - x ^ 2 * F2 x) : f ∈ cone := by
  have e1 : ∀ x : ℝ, 0 < x → deriv F x = F1 x := fun x hx => (d.h1 x hx).deriv
  have ev : ∀ x : ℝ, 0 < x → deriv F =ᶠ[nhds x] F1 := fun x hx =>
    Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => e1 y hy)
  have e2 : ∀ x : ℝ, 0 < x → deriv (deriv F) x = F2 x := fun x hx => by
    rw [(ev x hx).deriv_eq]; exact (d.h2 x hx).deriv
  refine ⟨hp, F, d.eq, ?_, fun x hx => by rw [e1 x hx, e2 x hx]; exact hD x hx⟩
  have h1' : ContDiffOn ℝ 1 (deriv F) (Ioi 0) := by
    have : (1 : WithTop ℕ∞) = 0 + 1 := by simp
    rw [this, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => ?_, by simp, ?_⟩
    · exact ((d.h2 x hx).congr_of_eventuallyEq (ev x hx)).differentiableAt.differentiableWithinAt
    · rw [contDiffOn_zero]
      exact d.hc.congr (fun x hx => e2 x hx)
  have : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [this, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun x hx => (d.h1 x hx).differentiableAt.differentiableWithinAt, by simp, h1'⟩

lemma of_mem {f : P → ℝ} (h : f ∈ cone) : ∃ F F1 F2 : ℝ → ℝ, Dat f F F1 F2 ∧
    (∀ x : ℝ, 0 < x → 0 < F x) ∧
    (∀ x : ℝ, 0 < x → 0 ≤ F x - x * F1 x - x ^ 2 * F2 x) := by
  obtain ⟨hp, F, he, hF, hD⟩ := h
  have t : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [t, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hF
  obtain ⟨a, -, b⟩ := hF
  have t : (1 : WithTop ℕ∞) = 0 + 1 := by simp
  rw [t, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at b
  obtain ⟨b, -, c⟩ := b
  refine ⟨F, deriv F, deriv (deriv F), ⟨he, fun x hx => ?_, fun x hx => ?_, c.continuousOn⟩,
    fun x hx => ?_, hD⟩
  · exact ((a x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  · exact ((b x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  · have := hp ⟨x, hx⟩
    rw [← he] at this; exact this

/-- Positive solutions of the equation are nonnegative combinations of `x` and `1 / x`. -/
lemma kernel {f : P → ℝ} {F F1 F2 : ℝ → ℝ} (d : Dat f F F1 F2)
    (hp : ∀ x : ℝ, 0 < x → 0 < F x)
    (hD : ∀ x : ℝ, 0 < x → F x - x * F1 x - x ^ 2 * F2 x = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ x : P, f x = a * x + b * (1 / (x : ℝ)) := by
  have hA : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => (F y + y * F1 y) / (2 * y)) 0 x := by
    intro x hx
    have := ((d.h1 x hx).add ((hasDerivAt_id x).mul (d.h2 x hx))).div
      ((hasDerivAt_id x).const_mul 2) (by simp; exact hx.ne')
    refine this.congr_deriv ?_
    have := hD x hx
    simp only [id, Pi.add_apply, Pi.mul_apply]
    rw [div_eq_zero_iff]; left
    linear_combination (-2) * this
  have hB : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => y * (F y - y * F1 y) / 2) 0 x := by
    intro x hx
    have := ((hasDerivAt_id x).mul ((d.h1 x hx).sub ((hasDerivAt_id x).mul (d.h2 x hx)))).div_const 2
    refine this.congr_deriv ?_
    have := hD x hx
    simp only [id, Pi.sub_apply, Pi.mul_apply]
    linear_combination (1/2) * this
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (isPreconnected_Ioi (a := (0:ℝ)))
    (fun x hx => (hA x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hA x hx).deriv)
  obtain ⟨b, hb⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (isPreconnected_Ioi (a := (0:ℝ)))
    (fun x hx => (hB x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hB x hx).deriv)
  have key : ∀ x : ℝ, 0 < x → F x = a * x + b * (1 / x) := by
    intro x hx
    rw [← ha x hx, ← hb x hx]
    field_simp
    ring
  have pos : ∀ x : ℝ, 0 < x → 0 < a * x ^ 2 + b := by
    intro x hx
    have := mul_pos (hp x hx) hx
    rw [key x hx] at this
    have e : (a * x + b * (1 / x)) * x = a * x ^ 2 + b := by field_simp
    rwa [e] at this
  refine ⟨a, b, ?_, ?_, fun x => by rw [← d.eq]; exact key x x.2⟩
  · by_contra h
    push Not at h
    have hq : 0 < |b| / (-a) + 1 := by
      have : 0 ≤ |b| / (-a) := div_nonneg (abs_nonneg _) (by linarith)
      linarith
    have := pos (Real.sqrt (|b| / (-a) + 1)) (Real.sqrt_pos.2 hq)
    rw [Real.sq_sqrt hq.le] at this
    have e : a * (|b| / (-a) + 1) = -|b| + a := by
      have := h.ne
      field_simp
    rw [e] at this
    linarith [le_abs_self b]
  · by_contra h
    push Not at h
    have hq : 0 < -b / (|a| + 1) := div_pos (by linarith) (by positivity)
    have := pos (Real.sqrt (-b / (|a| + 1))) (Real.sqrt_pos.2 hq)
    rw [Real.sq_sqrt hq.le] at this
    have e : (|a| + 1) * (-b / (|a| + 1)) = -b := by field_simp
    nlinarith [le_abs_self a]

lemma comb_dat (a b : ℝ) : Dat (fun x : P => a * (x : ℝ) + b * (1 / (x : ℝ)))
    (fun x => a * x + b * (1 / x)) (fun x => a - b * (1 / x ^ 2)) (fun x => b * (2 / x ^ 3)) := by
  refine ⟨fun x => rfl, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := ((hasDerivAt_id x).const_mul a).add ((hasDerivAt_inv hx.ne').const_mul b)
    simp only [one_div]
    exact this.congr_deriv (by ring)
  · have := (((hasDerivAt_pow 2 x).inv (by positivity)).const_mul b).const_sub a
    simp only [one_div]
    refine this.congr_deriv ?_
    have := hx.ne'
    field_simp
    norm_num
    try ring
  · refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) ?_)
    intro x hx
    have : (0:ℝ) < x := hx
    positivity

lemma comb_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (fun x : P => a * (x : ℝ) + b * (1 / (x : ℝ))) ∈ cone := by
  refine mem_of (comb_dat a b) (fun x => ?_) (fun x hx => ?_)
  · have hx : (0:ℝ) < x := x.2
    rcases ha.eq_or_lt with h | h
    · have : 0 < b := by linarith
      rw [← h]; positivity
    · positivity
  · have := hx.ne'
    apply le_of_eq
    field_simp
    ring

/-- If a positive combination of two members of the cone solves the equation, so does the first. -/
lemma first_kernel {u v : P → ℝ} (hu : u ∈ cone) (hv : v ∈ cone) {s t a b : ℝ} (hs : 0 < s)
    (ht : 0 < t) (h : ∀ x : P, s * u x + t * v x = a * (x : ℝ) + b * (1 / (x : ℝ))) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ ∀ x : P, u x = p * x + q * (1 / (x : ℝ)) := by
  obtain ⟨U, U1, U2, dU, pU, DU⟩ := of_mem hu
  obtain ⟨V, V1, V2, dV, pV, DV⟩ := of_mem hv
  have d := comb_dat a b
  have e0 : ∀ x : ℝ, 0 < x → s * U x + t * V x = a * x + b * (1 / x) := fun x hx => by
    have := h ⟨x, hx⟩
    rw [← dU.eq, ← dV.eq] at this; exact this
  have e1 : ∀ x : ℝ, 0 < x → s * U1 x + t * V1 x = a - b * (1 / x ^ 2) := fun x hx =>
    (((dU.h1 x hx).const_mul s).add ((dV.h1 x hx).const_mul t)).unique
      ((d.h1 x hx).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => e0 y hy)))
  have e2 : ∀ x : ℝ, 0 < x → s * U2 x + t * V2 x = b * (2 / x ^ 3) := fun x hx =>
    (((dU.h2 x hx).const_mul s).add ((dV.h2 x hx).const_mul t)).unique
      ((d.h2 x hx).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => e1 y hy)))
  refine kernel dU pU (fun x hx => ?_)
  have z : a * x + b * (1 / x) - x * (a - b * (1 / x ^ 2)) - x ^ 2 * (b * (2 / x ^ 3)) = 0 := by
    have := hx.ne'
    field_simp
    ring
  rw [← e0 x hx, ← e1 x hx, ← e2 x hx] at z
  have h1 := DU x hx
  have h2 := mul_nonneg ht.le (DV x hx)
  have h3 : s * (U x - x * U1 x - x ^ 2 * U2 x) ≤ 0 := by linarith
  exact le_antisymm (by by_contra hh; push Not at hh; nlinarith [mul_pos hs hh]) h1

lemma ext_x : IsExtremeRay cone (ray (fun x : P => (x : ℝ))) := by
  have hm : (fun x : P => (x : ℝ)) ∈ cone := by
    simpa using comb_mem (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨_, hm, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    have := comb_mem (a := c) (b := 0) hc.le le_rfl (by linarith)
    convert this using 1
    ext x; simp
  · rintro u hu v hv _ ⟨c, hc, rfl⟩ ⟨s, t, hs, ht, -, h⟩
    have h' : ∀ x : P, s * u x + t * v x = c * (x : ℝ) + 0 * (1 / (x : ℝ)) := fun x => by
      simpa using congrFun h x
    obtain ⟨p, q, hp, hq, e⟩ := first_kernel hu hv hs ht h'
    obtain ⟨p', q', hp', hq', e'⟩ := first_kernel hv hu ht hs (fun x => by rw [add_comm]; exact h' x)
    have k1 := h' ⟨1, by simp⟩
    have k2 := h' ⟨2, by simp⟩
    rw [e, e'] at k1 k2
    norm_num at k1 k2
    have z : s * q + t * q' = 0 := by linarith
    have z1 := mul_nonneg hs.le hq
    have z2 := mul_nonneg ht.le hq'
    have q0 : q = 0 := by
      have : s * q = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hs.ne'
      · exact h
    have := hu.1 ⟨1, by simp⟩
    rw [e] at this
    refine ⟨p, by simpa [q0] using this, ?_⟩
    ext x
    simp [e, q0]

lemma ext_inv : IsExtremeRay cone (ray (fun x : P => 1 / (x : ℝ))) := by
  have hm : (fun x : P => 1 / (x : ℝ)) ∈ cone := by
    simpa using comb_mem (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨_, hm, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    have := comb_mem (a := 0) (b := c) le_rfl hc.le (by linarith)
    convert this using 1
    ext x; simp
  · rintro u hu v hv _ ⟨c, hc, rfl⟩ ⟨s, t, hs, ht, -, h⟩
    have h' : ∀ x : P, s * u x + t * v x = 0 * (x : ℝ) + c * (1 / (x : ℝ)) := fun x => by
      simpa using congrFun h x
    obtain ⟨p, q, hp, hq, e⟩ := first_kernel hu hv hs ht h'
    obtain ⟨p', q', hp', hq', e'⟩ := first_kernel hv hu ht hs (fun x => by rw [add_comm]; exact h' x)
    have k1 := h' ⟨1, by simp⟩
    have k2 := h' ⟨2, by simp⟩
    rw [e, e'] at k1 k2
    norm_num at k1 k2
    have z : s * p + t * p' = 0 := by linarith
    have z1 := mul_nonneg hs.le hp
    have z2 := mul_nonneg ht.le hp'
    have q0 : p = 0 := by
      have : s * p = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hs.ne'
      · exact h
    have := hu.1 ⟨1, by simp⟩
    rw [e] at this
    refine ⟨q, by simpa [q0] using this, ?_⟩
    ext x
    simp [e, q0]

/-- An element of the cone that generates an extreme ray solves the equation. -/
lemma split {f : P → ℝ} (hf : f ∈ cone) (hE : IsExtreme ℝ cone (ray f))
    {F F1 F2 : ℝ → ℝ} (d : Dat f F F1 F2) (hp : ∀ x : ℝ, 0 < x → 0 < F x)
    (hD : ∀ x : ℝ, 0 < x → 0 ≤ F x - x * F1 x - x ^ 2 * F2 x) :
    ∀ x : ℝ, 0 < x → F x - x * F1 x - x ^ 2 * F2 x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0, hne⟩ := hne
  have hpos : 0 < F x0 - x0 * F1 x0 - x0 ^ 2 * F2 x0 := lt_of_le_of_ne (hD x0 hx0) (Ne.symm hne)
  have cF : ContinuousOn F (Ioi 0) := fun x hx => (d.h1 x hx).continuousAt.continuousWithinAt
  have cF1 : ContinuousOn F1 (Ioi 0) := fun x hx => (d.h2 x hx).continuousAt.continuousWithinAt
  have cD : ContinuousOn (fun x => F x - x * F1 x - x ^ 2 * F2 x) (Ioi 0) :=
    (cF.sub (continuousOn_id.mul cF1)).sub ((continuousOn_id.pow 2).mul d.hc)
  have hev : ∀ᶠ x in nhds x0, 0 < x ∧ 0 < F x - x * F1 x - x ^ 2 * F2 x :=
    (lt_mem_nhds hx0).and
      ((cD.continuousAt (Ioi_mem_nhds hx0)).eventually (lt_mem_nhds hpos))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  let φ : ContDiffBump x0 := ⟨r / 2, r, by positivity, by linarith⟩
  have φs : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff
  have φ1 : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) := by
    have : ContDiff ℝ (1 + 1) (φ : ℝ → ℝ) := by norm_num; exact φs
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have φ2 : Continuous (deriv (deriv (φ : ℝ → ℝ))) := φ1.continuous_deriv le_rfl
  have hφ1 : ∀ x, HasDerivAt (φ : ℝ → ℝ) (deriv φ x) x := fun x =>
    (φs.differentiable (by norm_num) x).hasDerivAt
  have hφ2 : ∀ x, HasDerivAt (deriv (φ : ℝ → ℝ)) (deriv (deriv φ) x) x := fun x =>
    (φ1.differentiable (by norm_num) x).hasDerivAt
  have out : ∀ x, x ∉ Metric.closedBall x0 r →
      φ x = 0 ∧ deriv (φ : ℝ → ℝ) x = 0 ∧ deriv (deriv (φ : ℝ → ℝ)) x = 0 := by
    intro x hx
    have ev : (φ : ℝ → ℝ) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      apply φ.zero_of_le_dist
      simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
      exact hy.le
    refine ⟨ev.eq_of_nhds, by rw [ev.deriv_eq]; simp, ?_⟩
    rw [ev.deriv.deriv_eq]; simp
  have K : IsCompact (Metric.closedBall x0 r) := isCompact_closedBall x0 r
  have Kne : (Metric.closedBall x0 r).Nonempty := ⟨x0, Metric.mem_closedBall_self hr.le⟩
  have Ksub : Metric.closedBall x0 r ⊆ Ioi 0 := fun x hx => (hball hx).1
  obtain ⟨xm, hxm, hm⟩ := K.exists_isMinOn Kne (cF.mono Ksub)
  obtain ⟨xd, hxd, hd⟩ := K.exists_isMinOn Kne (cD.mono Ksub)
  have cφ : Continuous (fun x => |φ x - x * deriv φ x - x ^ 2 * deriv (deriv φ) x|) := by
    have := φs.continuous
    have := φ1.continuous
    fun_prop
  obtain ⟨xM, hxM, hM⟩ := K.exists_isMaxOn Kne cφ.continuousOn
  set M := |φ xM - xM * deriv φ xM - xM ^ 2 * deriv (deriv φ) xM| with hMdef
  have M0 : 0 ≤ M := abs_nonneg _
  have δ0 := (hball hxd).2
  set δ := F xd - xd * F1 xd - xd ^ 2 * F2 xd with hδ
  have m0 := hp xm (Ksub hxm)
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e * M ≤ δ ∧ e < F xm := by
    refine ⟨min (δ / (M + 1)) (F xm / 2), by positivity, ?_, ?_⟩
    · calc _ ≤ δ / (M + 1) * M := by gcongr; exact min_le_left _ _
        _ ≤ δ / (M + 1) * (M + 1) := by gcongr; linarith
        _ = δ := by field_simp
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have memb : ∀ s : ℝ, |s| = e → (fun x : P => f x + s * φ x) ∈ cone := by
    intro s hs
    have hs0 : ∀ y : ℝ, -(e * |y|) ≤ s * y := fun y => by
      rw [← hs, ← abs_mul]; exact neg_abs_le _
    refine mem_of (F := fun x => F x + s * φ x) (F1 := fun x => F1 x + s * deriv φ x)
      (F2 := fun x => F2 x + s * deriv (deriv φ) x)
      ⟨fun x => by simp only [d.eq], fun x hx => (d.h1 x hx).add ((hφ1 x).const_mul s),
        fun x hx => (d.h2 x hx).add ((hφ2 x).const_mul s),
        d.hc.add (continuousOn_const.mul φ2.continuousOn)⟩ ?_ ?_
    · intro x
      rw [← d.eq]
      by_cases hx : (x : ℝ) ∈ Metric.closedBall x0 r
      · have a1 : F xm ≤ F x := hm hx
        have a2 := hs0 (φ x)
        rw [abs_of_nonneg φ.nonneg] at a2
        have a3 : e * φ (x : ℝ) ≤ e * 1 := by gcongr; exact φ.le_one
        linarith
      · rw [(out x hx).1]; simpa using hp x x.2
    · intro x hx0'
      have e3 : F x + s * φ x - x * (F1 x + s * deriv φ x) - x ^ 2 * (F2 x + s * deriv (deriv φ) x)
        = (F x - x * F1 x - x ^ 2 * F2 x)
          + s * (φ x - x * deriv φ x - x ^ 2 * deriv (deriv φ) x) := by ring
      simp only [e3]
      by_cases hx : x ∈ Metric.closedBall x0 r
      · have a1 : δ ≤ F x - x * F1 x - x ^ 2 * F2 x := hd hx
        have a2 := hs0 (φ x - x * deriv φ x - x ^ 2 * deriv (deriv φ) x)
        have a3 : |φ x - x * deriv φ x - x ^ 2 * deriv (deriv φ) x| ≤ M := hM hx
        have a4 := mul_le_mul_of_nonneg_left a3 he.le
        linarith
      · obtain ⟨o1, o2, o3⟩ := out x hx
        rw [o1, o2, o3]; simpa using hD x hx0'
  have m1 := memb e (abs_of_pos he)
  have m2 := memb (-e) (by rw [abs_neg, abs_of_pos he])
  have m3 : f ∈ ray f := ⟨1, one_pos, by simp⟩
  have hmem := hE.left_mem_of_mem_openSegment m1 m2 m3
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring⟩
  obtain ⟨c, hc, hcf⟩ := hmem
  have g1 := congrFun hcf ⟨x0 + r + 1, by simp only [mem_Ioi]; linarith⟩
  have g2 := congrFun hcf ⟨x0, hx0⟩
  simp only [Pi.smul_apply, smul_eq_mul] at g1 g2
  rw [(out (x0 + r + 1) (by
    simp only [Metric.mem_closedBall, Real.dist_eq, not_le]
    rw [abs_of_pos] <;> linarith)).1] at g1
  have hpf := hf.1 ⟨x0 + r + 1, by simp only [mem_Ioi]; linarith⟩
  have c1 : c = 1 := by
    have : (c - 1) * f ⟨x0 + r + 1, by simp only [mem_Ioi]; linarith⟩ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hpf.ne'
  have one : φ x0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  rw [one, c1] at g2
  linarith

lemma ray_smul {f : P → ℝ} {c : ℝ} (hc : 0 < c) : ray (c • f) = ray f := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * c, by positivity, by rw [smul_smul]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k / c, by positivity, by rw [smul_smul]; congr 1; field_simp⟩

lemma rays : {R | IsExtremeRay cone R} =
    {ray (fun x : P => (x : ℝ)), ray (fun x : P => 1 / (x : ℝ))} := by
  ext R
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hE⟩
    obtain ⟨F, F1, F2, d, hp, hD⟩ := of_mem hf
    obtain ⟨a, b, ha, hb, e⟩ := kernel d hp (split hf hE d hp hD)
    rcases ha.eq_or_lt with a0 | a0
    · right
      have h1 := hf.1 ⟨1, by simp⟩
      rw [e, ← a0] at h1
      have : f = b • (fun x : P => 1 / (x : ℝ)) := by ext x; simp [e, ← a0]
      rw [this, ray_smul (by simpa using h1)]
    rcases hb.eq_or_lt with b0 | b0
    · left
      have : f = a • (fun x : P => (x : ℝ)) := by ext x; simp [e, ← b0]
      rw [this, ray_smul a0]
    exfalso
    have m1 := comb_mem (a := 2 * a) (b := 0) (by linarith) le_rfl (by linarith)
    have m2 := comb_mem (a := 0) (b := 2 * b) le_rfl (by linarith) (by linarith)
    have m3 : f ∈ ray f := ⟨1, one_pos, by simp⟩
    obtain ⟨c, hc, hcf⟩ := hE.left_mem_of_mem_openSegment m1 m2 m3
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
        ring⟩
    have g1 := congrFun hcf ⟨1, by simp⟩
    have g2 := congrFun hcf ⟨2, by simp⟩
    simp only [Pi.smul_apply, smul_eq_mul, e] at g1 g2
    have := mul_pos hc b0
    norm_num at g1 g2
    nlinarith
  · rintro (rfl | rfl)
    · exact ext_x
    · exact ext_inv

/-- The function `2 + cos (log x)`. -/
noncomputable def w : P → ℝ := fun x => 2 + Real.cos (Real.log x)

lemma w_mem : w ∈ cone := by
  refine mem_of (F := fun x => 2 + Real.cos (Real.log x))
    (F1 := fun x => -Real.sin (Real.log x) / x)
    (F2 := fun x => (-Real.cos (Real.log x) + Real.sin (Real.log x)) / x ^ 2)
    ⟨fun x => rfl, fun x hx => ?_, fun x hx => ?_, ?_⟩ ?_ ?_
  · exact (((Real.hasDerivAt_log hx.ne').cos).const_add 2).congr_deriv (by ring)
  · refine (((Real.hasDerivAt_log hx.ne').sin.neg).div (hasDerivAt_id x) hx.ne').congr_deriv ?_
    have := hx.ne'
    change (-(Real.cos (Real.log x) * x⁻¹) * x - (-Real.sin (Real.log x)) * 1) / x ^ 2 = _
    field_simp
    ring
  · have hl : ContinuousOn Real.log (Ioi 0) :=
      Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
    refine ((Real.continuous_cos.comp_continuousOn hl).neg.add
      (Real.continuous_sin.comp_continuousOn hl)).div (by fun_prop) ?_
    intro x hx
    have : (0:ℝ) < x := hx
    positivity
  · intro x
    have := Real.neg_one_le_cos (Real.log x)
    simp only [w]; linarith
  · intro x hx
    have := Real.neg_one_le_cos (Real.log x)
    have e : 2 + Real.cos (Real.log x) - x * (-Real.sin (Real.log x) / x)
      - x ^ 2 * ((-Real.cos (Real.log x) + Real.sin (Real.log x)) / x ^ 2)
      = 2 + 2 * Real.cos (Real.log x) := by
      have := hx.ne'
      field_simp
      ring
    simp only [e]; linarith

lemma w_not : w ∉ closure
    (PointedCone.hull ℝ (power '' Set.Icc (-1) 1) : Set (P → ℝ)) := by
  let o : P := ⟨1, by simp⟩
  let p : P := ⟨Real.exp Real.pi, Real.exp_pos _⟩
  let q : P := ⟨Real.exp (-Real.pi), Real.exp_pos _⟩
  have hcl : IsClosed {h : P → ℝ | 2 * h o ≤ h p + h q} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : (PointedCone.hull ℝ (power '' Set.Icc (-1) 1) : Set (P → ℝ)) ⊆
      {h : P → ℝ | 2 * h o ≤ h p + h q} := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨t, -, rfl⟩ := hh
      simp only [mem_ofPred_eq, power, o, p, q, Real.one_rpow, ← Real.exp_mul]
      have := Real.one_le_cosh (Real.pi * t)
      rw [Real.cosh_eq] at this
      rw [neg_mul]
      linarith
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [mem_ofPred_eq, Pi.add_apply] at *
      linarith
    | smul c a _ ha =>
      simp only [mem_ofPred_eq] at *
      have := mul_le_mul_of_nonneg_left ha c.2
      change 2 * ((c : ℝ) * a o) ≤ (c : ℝ) * a p + (c : ℝ) * a q
      linarith
  intro hw
  have := closure_minimal hsub hcl hw
  simp only [mem_ofPred_eq, w, o, p, q, Real.log_exp, Real.log_one, Real.cos_zero, Real.cos_neg,
    Real.cos_pi] at this
  norm_num at this

end OMA.P_mo_249509_c2

theorem OMA.solution : type_of% @OMA.S_mo_249509_c2.main := by
  exact ⟨OMA.P_mo_249509_c2.rays, OMA.P_mo_249509_c2.w, OMA.P_mo_249509_c2.w_mem,
    OMA.P_mo_249509_c2.w_not⟩
