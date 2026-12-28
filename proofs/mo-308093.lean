import OMAStatements.S_mo_308093
import Mathlib

/-
平面域的一致化。圆盘内的二次映射取自 Fisher、Hubbard 和 Wittner 的构造
（A Proof of the Uniformization Theorem for Arbitrary Plane Domains, 1988）。
这里对具有指定提升性质的映射取原点导数模的下确界，直接构造近似覆盖。
无界域先通过 exp(2πi cosh z) 提升，再用 Bloch 型估计控制紧集上的极限。
-/

noncomputable section
open Set Metric Filter Function Complex
open scoped Topology ComplexConjugate Real Manifold
namespace LadderCover

abbrev D := ball (0 : ℂ) 1

lemma oD : IsOpen D := isOpen_ball
lemma zD : (0 : ℂ) ∈ D := mem_ball_self one_pos
lemma memD {x : ℂ} : x ∈ D ↔ ‖x‖ < 1 := mem_ball_zero_iff

lemma liftCover {c a b : ℂ} {r : ℝ} {g q : ℂ → ℂ}
    (hq : IsCoveringMapOn q {0}ᶜ)
    (dq : ∀ w, q w ≠ 0 → ∃ d, HasStrictDerivAt q d w ∧ d ≠ 0)
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ x ∈ ball c r, g x ≠ 0)
    (ha : a ∈ ball c r) (he : q b = g a) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h a = b ∧
      ∀ x ∈ ball c r, q (h x) = g x := by
  classical
  let U := ball c r
  have := (convex_ball c r).contractibleSpace ⟨a, ha⟩
  have := (isOpen_ball (x := c) (ε := r)).locallyPathConnectedSpace
  obtain ⟨H, ⟨H₀, HH⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    ⟨U.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
    (a₀ := ⟨a, ha⟩) he (fun x ↦ hn x x.2)
  let h := fun z ↦ if hz : z ∈ U then H ⟨z, hz⟩ else 0
  have hH (z : U) : h z = H z := by simp [h]
  have hc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr
    (H.continuous.congr fun z ↦ (hH z).symm)
  have eq : ∀ x ∈ U, q (h x) = g x := fun x hx ↦
    (congrArg q (hH ⟨x, hx⟩)).trans (congrFun HH ⟨x, hx⟩)
  refine ⟨h, ?_, (hH ⟨a, ha⟩).trans H₀, eq⟩
  intro z hz
  obtain ⟨d, hd, nd⟩ := dq (h z) (by rw [eq z hz]; exact hn z hz)
  have hi := hd.to_localInverse nd
  rw [eq z hz] at hi
  apply DifferentiableAt.differentiableWithinAt
  apply (hi.hasDerivAt.differentiableAt.comp z
    (hg.differentiableAt (isOpen_ball.mem_nhds hz))).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz,
    (hc.continuousAt (isOpen_ball.mem_nhds hz)).eventually
      (hd.eventually_left_inverse nd)] with x hx hxi
  simpa only [comp_apply, ← eq x hx] using hxi.symm

lemma liftSquare {c a b : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ x ∈ ball c r, g x ≠ 0)
    (ha : a ∈ ball c r) (he : b ^ 2 = g a) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h a = b ∧
      ∀ x ∈ ball c r, h x ^ 2 = g x := by
  refine liftCover (isCoveringMapOn_npow 2 (by norm_num : (↑(2:ℕ) : ℂ) ≠ 0))
    (fun w hw ↦ ⟨2*w, ?_, ?_⟩) hg hn ha he
  · simpa using hasStrictDerivAt_pow 2 w
  · exact mul_ne_zero two_ne_zero (by simpa using hw)

lemma liftExp {c a b : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ x ∈ ball c r, g x ≠ 0)
    (ha : a ∈ ball c r) (he : exp b = g a) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h a = b ∧
      ∀ x ∈ ball c r, exp (h x) = g x :=
  liftCover isCoveringMapOn_exp (fun w hw ↦ ⟨_, hasStrictDerivAt_exp w, hw⟩) hg hn ha he

def M (a z : ℂ) := (z + a) / (1 + conj a * z)

variable {a b z : ℂ}

lemma mlt (ha : a ∈ D) (hz : z ∈ D) : ‖z + a‖ < ‖1 + conj a * z‖ := by
  have h : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (memD.mp ha) (by decide)))
      (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (memD.mp hz) (by decide)))
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  suffices ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) from
    sub_pos.mp (this.symm ▸ h)
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im,
    conj_re, conj_im, one_re, one_im]
  ring

lemma mden (ha : a ∈ D) (hz : z ∈ D) : 1 + conj a * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (mlt ha hz))

lemma mD (ha : a ∈ D) : MapsTo (M a) D D := by
  intro w hw
  rw [memD, M, norm_div, div_lt_one₀ (norm_pos_iff.mpr (mden ha hw))]
  exact mlt ha hw

lemma mDiff (ha : a ∈ D) : DifferentiableOn ℂ (M a) D :=
  (differentiableOn_id.add_const a).div
    ((differentiableOn_id.const_mul (conj a)).const_add 1) (fun _ hw ↦ mden ha hw)

lemma negD (ha : a ∈ D) : -a ∈ D := by simpa [memD] using ha

lemma mInv (ha : a ∈ D) (hz : z ∈ D) : M (-a) (M a z) = z := by
  have h := mden (negD ha) (mD ha hz)
  rw [M, div_eq_iff h, map_neg]
  have e : M a z * (1 + conj a * z) = z + a := div_mul_cancel₀ _ (mden ha hz)
  linear_combination e

lemma mInv' (ha : a ∈ D) (hz : z ∈ D) : M a (M (-a) z) = z := by
  simpa using mInv (negD ha) hz

@[simp] lemma mZero (a : ℂ) : M a 0 = a := by simp [M]

lemma sqD (ha : a ∈ D) : a^2 ∈ D := memD.mpr (by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (memD.mp ha) (by decide))

def Q (b : ℂ) := M (-(b^2)) ∘ (fun x : ℂ ↦ x^2) ∘ M b

lemma qD (hb : b ∈ D) : MapsTo (Q b) D D :=
  (mD (negD (sqD hb))).comp (fun _ hz ↦ sqD (mD hb hz))

lemma qDiff (hb : b ∈ D) : DifferentiableOn ℂ (Q b) D :=
  (mDiff (negD (sqD hb))).comp ((mDiff hb).pow 2) (fun _ hz ↦ sqD (mD hb hz))

@[simp] lemma qZero (b : ℂ) : Q b 0 = 0 := by simp [Q, M]

lemma qEq (hb : b ∈ D) (hz : z ∈ D) : M (b^2) (Q b z) = M b z ^ 2 :=
  mInv' (sqD hb) (sqD (mD hb hz))

lemma mDer (a : ℂ) : HasDerivAt (M a) (1 - (‖a‖ : ℂ)^2) 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).add_const a).fun_div
    (((hasDerivAt_id' (0:ℂ)).const_mul (conj a)).const_add 1) (by simp)
  simpa [M, mul_conj, normSq_eq_norm_sq] using! h

lemma qDer (hb : b ∈ D) :
    (1 + ‖b‖ ^ 2) * ‖deriv (Q b) 0‖ = 2 * ‖b‖ := by
  have h := (qDiff hb).differentiableAt (oD.mem_nhds zD)
  have hm : HasDerivAt (M (b^2)) (1 - (‖b^2‖ : ℂ)^2) (Q b 0) := by
    rw [qZero]; exact mDer _
  have h' := (hm.comp 0 h.hasDerivAt).unique
    (((mDer b).fun_pow 2).congr_of_eventuallyEq
      (show M (b^2) ∘ Q b =ᶠ[𝓝 0] (fun x ↦ M b x ^ 2) from
        eventually_of_mem (oD.mem_nhds zD) (fun _ hz ↦ qEq hb hz)))
  have hp : 0 < 1 - ‖b‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (memD.mp hb) (by decide))
  have hc : (1 - (‖b‖ : ℂ)^2) ≠ 0 := by exact_mod_cast hp.ne'
  have e : (1 + (‖b‖ : ℂ)^2) * deriv (Q b) 0 = 2 * b := by
    apply mul_left_cancel₀ hc
    simp only [mZero, norm_pow, ofReal_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h'
    linear_combination h'
  have hh := congrArg norm e
  rw [norm_mul, norm_mul, norm_ofNat, ← ofReal_pow, ← ofReal_one, ← ofReal_add,
    norm_real, Real.norm_of_nonneg (by positivity)] at hh
  exact hh

lemma qLift {c t : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hb : b ∈ D) (hz : z ∈ D) (hg : DifferentiableOn ℂ g (ball c r))
    (hm : MapsTo g (ball c r) D) (hn : ∀ x ∈ ball c r, g x ≠ -(b^2))
    (ht : t ∈ ball c r) (he : Q b z = g t) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h t = z ∧
      MapsTo h (ball c r) D ∧ ∀ x ∈ ball c r, Q b (h x) = g x := by
  have d := (mDiff (sqD hb)).comp hg hm
  have n : ∀ x ∈ ball c r, (M (b^2) ∘ g) x ≠ 0 := fun x hx ↦
    div_ne_zero (mt eq_neg_of_add_eq_zero_left (hn x hx)) (mden (sqD hb) (hm hx))
  obtain ⟨u, du, ut, eu⟩ := liftSquare d n ht
    (show M b z ^ 2 = M (b^2) (g t) by rw [← he, qEq hb hz])
  have hu : MapsTo u (ball c r) D := by
    intro x hx
    have e := memD.mp (mD (sqD hb) (hm hx))
    rw [← comp_apply (f := M (b^2)) (g := g), ← eu x hx, norm_pow] at e
    exact memD.mpr ((pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp e)
  refine ⟨M (-b) ∘ u, (mDiff (negD hb)).comp du hu, by rw [comp_apply, ut, mInv hb hz],
    (mD (negD hb)).comp hu, fun x hx ↦ ?_⟩
  simp only [Q, comp_apply, mInv' hb (hu hx), eu x hx, mInv (sqD hb) (hm hx)]

/- 只要求圆盘中的映射能提升所有值落在 S 内的全纯圆盘。
近似时允许 F 在靠近单位圆周的地方取到 S 外的值。 -/
structure Good (S : Set ℂ) (v : ℂ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F D
  zero : F 0 = v
  lift : ∀ {c : ℂ} {r : ℝ} {g : ℂ → ℂ} {t z : ℂ},
    DifferentiableOn ℂ g (ball c r) → MapsTo g (ball c r) S →
    t ∈ ball c r → z ∈ D → F z = g t →
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h t = z ∧
      MapsTo h (ball c r) D ∧ ∀ x ∈ ball c r, F (h x) = g x

variable {S : Set ℂ} {v : ℂ} {F : ℂ → ℂ}

lemma goodStart {R : ℝ} (hR : 0 < R) (hs : S ⊆ ball v R) :
    Good S v (fun z ↦ v + R*z) := by
  have ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨by fun_prop, by simp, ?_⟩
  intro c r g t w dg mg ht _ e
  refine ⟨fun x ↦ (g x - v) / R, (dg.sub_const v).div_const _, ?_, ?_, ?_⟩
  · simp only [← e, add_sub_cancel_left]; field_simp
  · intro x hx
    rw [memD, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one₀ hR]
    exact mem_ball_iff_norm.mp (hs (mg hx))
  · intro x _
    field_simp
    ring

lemma Good.step (h : Good S v F) (hb : b ∈ D) (hn : F (-(b^2)) ∉ S) :
    Good S v (F ∘ Q b) := by
  refine ⟨h.diff.comp (qDiff hb) (qD hb), by simp [h.zero], ?_⟩
  intro c r g t w dg mg ht hw he
  obtain ⟨k, dk, kt, mk, ek⟩ := h.lift dg mg ht (qD hb hw) he
  have nk : ∀ x ∈ ball c r, k x ≠ -(b^2) := by
    intro x hx ex
    apply hn
    rw [← ex, ek x hx]
    exact mg hx
  obtain ⟨l, dl, lt, ml, el⟩ := qLift hb hw dk mk nk ht kt.symm
  exact ⟨l, dl, lt, ml, fun x hx ↦ by rw [comp_apply, el x hx, ek x hx]⟩

lemma Good.lower (h : Good S v F) {δ : ℝ} (hd : 0 < δ) (hs : ball v δ ⊆ S) :
    δ ≤ ‖deriv F 0‖ := by
  obtain ⟨k, dk, kv, mk, ek⟩ := h.lift (g := id) differentiableOn_id
    (fun _ hx ↦ hs hx) (mem_ball_self hd) zD h.zero
  have e : deriv F 0 * deriv k v = 1 := by
    have df : DifferentiableAt ℂ F (k v) := h.diff.differentiableAt (oD.mem_nhds (by rw [kv]; exact zD))
    have ee : F ∘ k =ᶠ[𝓝 v] id := eventually_of_mem (ball_mem_nhds _ hd) (fun x hx ↦ ek x hx)
    simpa only [deriv_comp v df (dk.differentiableAt (ball_mem_nhds _ hd)), kv, deriv_id] using ee.deriv_eq
  have hk := norm_deriv_le_div_of_mapsTo_ball dk (R₂ := 1)
    (by rw [kv]; exact fun _ hx ↦ ball_subset_closedBall (mk hx)) hd
  calc
    δ = ‖deriv F 0‖ * ‖deriv k v‖ * δ := by rw [← norm_mul, e, norm_one, one_mul]
    _ ≤ ‖deriv F 0‖ * (1 / δ) * δ := by gcongr
    _ = _ := by field_simp

lemma qDrop {r : ℝ} (hr : r < 1) (h : ‖b‖ ^ 2 < r) :
    (1-r)^2 / 8 ≤ 1 - ‖deriv (Q b) 0‖ := by
  have hb : ‖b‖ < 1 := by nlinarith
  have eq := qDer (memD.mpr hb)
  have h₁ : 1-r ≤ 2*(1-‖b‖) := by nlinarith [sq_nonneg (1-‖b‖)]
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hr.le) h₁ 2
  have h₃ : 0 ≤ 1 - ‖deriv (Q b) 0‖ := sub_nonneg.mpr
    (norm_deriv_le_one_of_mapsTo_ball (qDiff (memD.mpr hb))
      (by rw [qZero]; exact fun _ hx ↦ ball_subset_closedBall (qD (memD.mpr hb) hx)) one_pos)
  nlinarith only [h₂, eq, mul_nonneg (sub_nonneg.mpr (h.trans hr).le) h₃]

/- 如果内圈有点落在 S 外，就让它成为 Q 的分支值。
复合后提升性质不变，原点导数模则至少减少 δ(1-r)²/8。 -/
lemma approx {R δ r : ℝ} (hR : 0 < R) (hs : S ⊆ ball v R)
    (hd : 0 < δ) (hδ : ball v δ ⊆ S) (hr : r < 1) :
    ∃ F, Good S v F ∧ MapsTo F (ball 0 r) S := by
  let A := {x : ℝ | ∃ F, Good S v F ∧ x = ‖deriv F 0‖}
  have ne : A.Nonempty := ⟨_, _, goodStart hR hs, rfl⟩
  have bd : BddBelow A := ⟨δ, by rintro _ ⟨f, hf, rfl⟩; exact hf.lower hd hδ⟩
  have pos : 0 < (1-r)^2 / 8 := div_pos (pow_pos (sub_pos.mpr hr) _) (by norm_num)
  by_contra! hn
  apply (lt_irrefl (sInf A))
  calc
    sInf A < sInf A + δ * ((1-r)^2 / 8) := lt_add_of_pos_right _ (mul_pos hd pos)
    _ ≤ sInf A := by
      apply le_csInf ne
      rintro _ ⟨f,hf,rfl⟩
      have ex : ∃ w ∈ ball (0:ℂ) r, f w ∉ S := by
        by_contra! nh
        exact hn f hf (fun _ hx ↦ nh _ hx)
      obtain ⟨w, hw, nw⟩ := ex
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-w) (by decide : 0 < 2)
      have hu' : ‖u‖ ^ 2 < r := by rw [← norm_pow, hu, norm_neg]; exact mem_ball_zero_iff.mp hw
      have ud : u ∈ D := memD.mpr (by nlinarith)
      have g := hf.step ud (by simpa [hu] using nw)
      have hi := csInf_le bd (show ‖deriv (f ∘ Q u) 0‖ ∈ A from ⟨_,g,rfl⟩)
      rw [deriv_comp 0 (hf.diff.differentiableAt (oD.mem_nhds (qD ud zD)))
        ((qDiff ud).differentiableAt (oD.mem_nhds zD)), qZero, norm_mul] at hi
      have hh := mul_le_mul (hf.lower hd hδ) (qDrop hr hu') pos.le (norm_nonneg _)
      linarith

/- 在导数受控的小圆盘上给出像集内含圆盘的半径下界。 -/
lemma blochLocal {c : ℂ} {r : ℝ} (hr : 0 < r)
    (df : DifferentiableOn ℂ F (ball c r)) (hn : 0 < ‖deriv F c‖)
    (h : ∀ x ∈ ball c r, ‖deriv F x‖ ≤ 2 * ‖deriv F c‖) :
    ball (F c) (‖deriv F c‖ * r / 24) ⊆ F '' ball c r := by
  let d := deriv F c
  let s := r / 6
  have hs : 0 < s := by unfold s; positivity
  have sub : closedBall c s ⊆ ball c r := closedBall_subset_ball (by unfold s; linarith)
  have dg : DifferentiableOn ℂ (deriv F) (ball c r) := df.deriv isOpen_ball
  have mg : MapsTo (deriv F) (ball c r) (closedBall d (3 * ‖d‖)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by unfold d; linarith [h x hx])
  have db : ∀ x ∈ closedBall c s, ‖deriv F x - d‖ ≤ ‖d‖ / 2 := by
    intro x hx
    rw [← dist_eq_norm]
    apply (dist_le_div_mul_dist_of_mapsTo_ball dg mg (sub hx)).trans
    calc
      _ ≤ 3 * ‖d‖ / r * s := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by positivity)
      _ = _ := by unfold s; field_simp; ring
  have dc : DiffContOnCl ℂ F (ball c s) :=
    ⟨df.mono (ball_subset_closedBall.trans sub),
      df.continuousOn.mono (by rw [closure_ball c hs.ne']; exact sub)⟩
  have fr : ∃ᶠ x in 𝓝 c, F x ≠ F c := by
    by_contra! hc
    have e : F =ᶠ[𝓝 c] fun _ ↦ F c := hc
    have : deriv F c = 0 := e.deriv_eq.trans (deriv_const _ _)
    simp [this] at hn
  have low : ∀ x ∈ sphere c s, ‖d‖ / 2 * s ≤ ‖F x - F c‖ := by
    intro x hx
    let G := fun y ↦ F y - d*y
    have hd (y) (hy : y ∈ closedBall c s) : HasDerivAt G (deriv F y - d) y := by
      simpa [G] using! ((df.differentiableAt (isOpen_ball.mem_nhds (sub hy))).hasDerivAt.sub
        ((hasDerivAt_id' y).const_mul d))
    have bnd := (convex_closedBall c s).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hd y hy).differentiableAt)
      (fun y hy ↦ (hd y hy).deriv.symm ▸ db y hy : ∀ y ∈ closedBall c s, ‖deriv G y‖ ≤ ‖d‖ / 2)
      (mem_closedBall_self hs.le) (sphere_subset_closedBall hx)
    have aux := norm_sub_le (F x - F c) (G x - G c)
    rw [show F x - F c - (G x - G c) = d * (x - c) by unfold G; ring,
      norm_mul, mem_sphere_iff_norm.mp hx] at aux
    rw [mem_sphere_iff_norm.mp hx] at bnd
    linarith
  have im := dc.ball_subset_image_closedBall hs low fr
  rw [show ‖deriv F c‖ * r / 24 = ‖d‖ / 2 * s / 2 by unfold d s; ring]
  exact im.trans (image_mono sub)

lemma bloch {c : ℂ} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (holes : ∀ y, ∃ x ∈ ball y K, x ∉ S)
    (df : DifferentiableOn ℂ F D) (sub : closedBall c R ⊆ D)
    (mf : MapsTo F (closedBall c R) S) : ‖deriv F c‖ ≤ 48*K/R := by
  rw [le_div_iff₀ hR]
  by_contra! h
  let w := fun x ↦ ‖deriv F x‖ * (R - dist x c)
  have hw : ContinuousOn w (closedBall c R) :=
    ((df.deriv oD).continuousOn.mono sub).norm.mul
      (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨a, ha, maxa⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨c, mem_closedBall_self hR.le⟩ hw
  have big : 48*K < ‖deriv F a‖ * (R - dist a c) := by
    have hm : w c ≤ w a := maxa (mem_closedBall_self hR.le)
    simp only [w, dist_self, sub_zero] at hm
    exact h.trans_le hm
  have hp := (show 0 < 48*K by positivity).trans big
  have hda : 0 < ‖deriv F a‖ := pos_of_mul_pos_left hp (sub_nonneg.mpr (mem_closedBall.mp ha))
  let r := (R - dist a c) / 2
  have hr : 0 < r := half_pos (pos_of_mul_pos_right hp (norm_nonneg _))
  have small : ∀ x ∈ ball a r, r ≤ R - dist x c := by
    intro x hx
    have := mem_ball.mp hx
    unfold r at *
    linarith [dist_triangle x a c]
  have sa : ball a r ⊆ closedBall c R := fun x hx ↦
    mem_closedBall.mpr (by linarith [small x hx])
  have bnd : ∀ x ∈ ball a r, ‖deriv F x‖ ≤ 2*‖deriv F a‖ := by
    intro x hx
    apply le_of_mul_le_mul_right _ hr
    have hm : w x ≤ w a := maxa (sa hx)
    unfold w at hm
    apply (mul_le_mul_of_nonneg_left (small x hx) (norm_nonneg _)).trans
    unfold r
    linarith
  have im := blochLocal hr (df.mono (sa.trans sub)) hda bnd
  obtain ⟨x,hx,nx⟩ := holes (F a)
  obtain ⟨u,hu,rfl⟩ := im (ball_subset_ball (by unfold r; linarith : K ≤ ‖deriv F a‖ * r / 24) hx)
  exact nx (mf (sa hu))

/- 映射和每一条局部逆分支沿同一个超滤子取极限。 -/
abbrev L : Filter ℝ := (Ultrafilter.of (atTop : Filter ℝ) : Filter ℝ)

lemma large (x : ℝ) : ∀ᶠ t in L, x < t :=
  (eventually_gt_atTop x).filter_mono (Ultrafilter.of_le atTop)

variable {U : Set ℂ} {P : ℝ → ℂ → ℂ}

lemma compactLimit (ho : IsOpen U) (dp : ∀ᶠ t in L, DifferentiableOn ℂ (P t) U)
    (bp : ∀ x ∈ U, ∃ r > 0, ∃ C : ℝ,
      ∀ᶠ t in L, ∀ y ∈ ball x r, ‖P t y‖ ≤ C) :
    ∃ f, TendstoLocallyUniformlyOn P f L U ∧ DifferentiableOn ℂ f U := by
  have ex : ∀ x ∈ U, ∃ w, Tendsto (fun t ↦ P t x) L (𝓝 w) := by
    intro x hx
    obtain ⟨r,hr,C,hC⟩ := bp x hx
    have ht : ∀ᶠ t in L, P t x ∈ closedBall (0:ℂ) C := by
      filter_upwards [hC] with t h using mem_closedBall_zero_iff.mpr (h x (mem_ball_self hr))
    obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds'
      ((Ultrafilter.of (atTop : Filter ℝ)).map (fun t ↦ P t x)) ht
    exact ⟨w, hw⟩
  choose! f hf using ex
  suffices conv : TendstoLocallyUniformlyOn P f L U from
    ⟨f, conv, conv.differentiableOn dp ho⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he x hx
  obtain ⟨r,hr,C,hC⟩ := bp x hx
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have sub : ball x ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hsub
  let A := 2*C / ρ
  have osc : ∀ᶠ t in L, ∀ y ∈ ball x ρ, dist (P t y) (P t x) ≤ A * dist y x := by
    filter_upwards [dp, hC] with t dt bt
    have m : MapsTo (P t) (ball x ρ) (closedBall (P t x) (2*C)) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [bt y (ball_subset_ball (min_le_left r s) hy), bt x (mem_ball_self hr)])
    exact fun _ hy ↦ dist_le_div_mul_dist_of_mapsTo_ball (dt.mono sub) m hy
  have e3 : 0 < ε/3 := by positivity
  have nb : ∀ᶠ y in 𝓝 x, A * dist y x < ε/3 :=
    (show ContinuousAt (fun y ↦ A * dist y x) x by fun_prop).eventually
      (gt_mem_nhds (by simpa using e3))
  refine ⟨ball x ρ ∩ {y | A * dist y x < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ hρ) nb), ?_⟩
  filter_upwards [osc, (Metric.tendsto_nhds.mp (hf x hx)) _ e3] with t ht htx
  rintro y ⟨hy,hy'⟩
  have hfy : dist (f y) (f x) ≤ A * dist y x :=
    le_of_tendsto ((hf y (sub hy)).dist (hf x hx)) (osc.mono fun i hi ↦ hi y hy)
  apply (dist_triangle4 _ (f x) (P t x) _).trans_lt
  rw [dist_comm (f x), dist_comm (P t x) (P t y)]
  change A * dist y x < ε/3 at hy'
  linarith [ht y hy]

lemma moving {f : ℂ → ℂ} {u : ℝ → ℂ} (ho : IsOpen U)
    (hp : TendstoLocallyUniformlyOn P f L U) (df : DifferentiableOn ℂ f U)
    (hz : z ∈ U) (hu : Tendsto u L (𝓝 z)) :
    Tendsto (fun t ↦ P t (u t)) L (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨s,hs,ht⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hp _ (half_pos he) z hz
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz)] at hs
  have hfu := (df.continuousOn.continuousAt (ho.mem_nhds hz)).tendsto.comp hu
  filter_upwards [hu hs, ht, Metric.tendsto_nhds.mp hfu _ (half_pos he)] with t h1 h2 h3
  change dist (f (u t)) (f z) < ε / 2 at h3
  apply (dist_triangle _ (f (u t)) _).trans_lt
  rw [dist_comm (P t (u t))]
  linarith [h2 _ h1]

lemma nonconst (df : DifferentiableOn ℂ F D) (dn : 0 < ‖deriv F 0‖) (hz : z ∈ D) :
    ∃ᶠ x in 𝓝 z, F x ≠ F z := by
  by_contra! he
  have eq : EqOn F (fun _ ↦ F z) D :=
    (df.analyticOnNhd oD).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hz he
  have e : F =ᶠ[𝓝 0] fun _ ↦ F z := eventually_of_mem (oD.mem_nhds zD) fun _ hx ↦ eq hx
  rw [e.deriv_eq, deriv_const, norm_zero] at dn
  exact lt_irrefl _ dn

/- 在非恒定极限的每一点附近选取小圆周。像集估计保证极限值
在充分靠后的近似映射中也能取到。 -/
lemma omitLimit (hp : TendstoLocallyUniformlyOn P F L D)
    (df : DifferentiableOn ℂ F D) (dn : 0 < ‖deriv F 0‖)
    (dp : ∀ᶠ t in L, DifferentiableOn ℂ (P t) D ∧ 0 < ‖deriv (P t) 0‖)
    (mp : ∀ r < 1, ∀ᶠ t in L, MapsTo (P t) (ball 0 r) S) :
    MapsTo F D S := by
  intro x hx
  obtain ⟨b,hb,hb'⟩ := exists_between (memD.mp hx)
  have nb : ball 0 b ∈ 𝓝 x := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hb)
  have hn := ((df.analyticOnNhd oD x hx).eventually_eq_or_eventually_ne
    (analyticAt_const (v := F x))).resolve_left (not_eventually.mpr (nonconst df dn hx))
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem nb (eventually_nhdsWithin_iff.mp hn))
  have s₁ : closedBall x r ⊆ ball 0 b := hsub.trans inter_subset_left
  have s₂ : closedBall x r ⊆ D := s₁.trans (ball_subset_ball hb'.le)
  have sn : sphere x r ⊆ D := sphere_subset_closedBall.trans s₂
  obtain ⟨a,ha,hm⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (((df.continuousOn.mono sn).sub continuousOn_const).norm :
      ContinuousOn (fun y ↦ ‖F y - F x‖) (sphere x r))
  let ε := ‖F a - F x‖
  have he : 0 < ε := norm_sub_pos_iff.mpr
    ((hsub (sphere_subset_closedBall ha)).2 (ne_of_mem_sphere ha hr.ne'))
  have cv := (tendstoLocallyUniformlyOn_iff_forall_isCompact oD).mp hp _ s₂
    (isCompact_closedBall x r)
  obtain ⟨t,⟨dt,nt⟩,mt,bt⟩ := (dp.and ((mp b hb').and
    (Metric.tendstoUniformlyOn_iff.mp cv (ε/5) (by positivity)))).exists
  have dc : DiffContOnCl ℂ (P t) (ball x r) :=
    ⟨dt.mono (ball_subset_closedBall.trans s₂),
      dt.continuousOn.mono (by rw [closure_ball x hr.ne']; exact s₂)⟩
  have bx := bt x (mem_closedBall_self hr.le)
  have low : ∀ y ∈ sphere x r, ε / 2 ≤ ‖P t y - P t x‖ := by
    intro y hy
    have hi : ε ≤ ‖F y - F x‖ := hm hy
    rw [← dist_eq_norm] at hi ⊢
    have tr := dist_triangle4 (F y) (P t y) (P t x) (F x)
    rw [dist_comm (P t x) (F x)] at tr
    linarith [bt y (sphere_subset_closedBall hy)]
  obtain ⟨u,hu,eu⟩ := dc.ball_subset_image_closedBall hr low (nonconst dt nt hx)
    (show F x ∈ ball (P t x) (ε/2/2) from mem_ball.mpr (by linarith))
  rw [← eu]
  exact mt (s₁ hu)

lemma approxFamily (hv : v ∈ S) (hs : IsOpen S) :
    ∃ P : ℝ → ℂ → ℂ, (∀ t, Good (S ∩ ball v t) v (P t)) ∧
      (∃ δ > 0, ∀ᶠ t in L, δ ≤ ‖deriv (P t) 0‖) ∧
      (∀ r < 1, ∀ᶠ t in L, MapsTo (P t) (ball 0 r) S) := by
  obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp hs v hv
  have ex : ∀ t : ℝ, ∃ f, Good (S ∩ ball v t) v f ∧
      (δ < t → MapsTo f (ball 0 (1 - t⁻¹)) S) := by
    intro t
    by_cases ht : δ < t
    · have h := hd.trans ht
      obtain ⟨f,hf,mf⟩ := approx h (inter_subset_right (s := S) (t := ball v t))
        hd (subset_inter hδ (ball_subset_ball ht.le)) (sub_lt_self 1 (inv_pos.mpr h))
      exact ⟨f,hf,fun _ _ hx ↦ (mf hx).1⟩
    · exact ⟨_, goodStart hd (inter_subset_right.trans (ball_subset_ball (le_of_not_gt ht))),
        fun h ↦ (ht h).elim⟩
  choose P g m using ex
  refine ⟨P,g,⟨δ,hd,?_⟩,?_⟩
  · filter_upwards [large δ] with t ht using
      (g t).lower hd (subset_inter hδ (ball_subset_ball ht.le))
  · intro r hr
    filter_upwards [large δ, large (1-r)⁻¹] with t ht ht'
    have e : t⁻¹ < 1-r := (inv_lt_comm₀ (hd.trans ht) (sub_pos.mpr hr)).mpr ht'
    exact (m t ht).mono_left (ball_subset_ball (by linarith))

theorem limitFamily (hv : v ∈ S) (hs : IsOpen S) {K : ℝ} (hK : 0 < K)
    (holes : ∀ y, ∃ x ∈ ball y K, x ∉ S) :
    ∃ (P : ℝ → ℂ → ℂ) (f : ℂ → ℂ), (∀ t, Good (S ∩ ball v t) v (P t)) ∧
      TendstoLocallyUniformlyOn P f L D ∧ DifferentiableOn ℂ f D ∧ MapsTo f D S := by
  obtain ⟨P,g,⟨δ,hd,hδ⟩,m⟩ := approxFamily hv hs
  have dp : ∀ᶠ t in L, DifferentiableOn ℂ (P t) D := .of_forall fun t ↦ (g t).diff
  have bound : ∀ x ∈ D, ∃ r > 0, ∃ C : ℝ, ∀ᶠ t in L, ∀ y ∈ ball x r, ‖P t y‖ ≤ C := by
    intro x hx
    obtain ⟨a,ha,ha'⟩ := exists_between (memD.mp hx)
    obtain ⟨b,hb,hb'⟩ := exists_between ha'
    let R := b-a
    have hr : 0 < R := sub_pos.mpr hb
    have hsub : ball (0:ℂ) a ⊆ D := ball_subset_ball ha'.le
    refine ⟨a-‖x‖, sub_pos.mpr ha, 48*K/R * a + ‖v‖, ?_⟩
    filter_upwards [m b hb'] with t ht
    have db : ∀ y ∈ ball (0:ℂ) a, ‖deriv (P t) y‖ ≤ 48*K/R := by
      intro y hy
      have sb : closedBall y R ⊆ ball (0:ℂ) b :=
        closedBall_subset_ball' (by unfold R; linarith [mem_ball.mp hy])
      exact bloch hr hK holes (g t).diff (sb.trans (ball_subset_ball hb'.le))
        (fun _ hz ↦ ht (sb hz))
    intro y hy
    have hy' : y ∈ ball (0:ℂ) a := by
      apply mem_ball.mpr
      have := mem_ball.mp hy
      rw [← dist_zero_right x] at this
      linarith [dist_triangle y x 0]
    have h0 : 0 < a := (norm_nonneg _).trans_lt ha
    have est := (convex_ball (0:ℂ) a).norm_image_sub_le_of_norm_deriv_le
      (fun _ hz ↦ (g t).diff.differentiableAt (oD.mem_nhds (hsub hz)))
      db (mem_ball_self h0) hy'
    rw [(g t).zero, sub_zero] at est
    have hyb := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy').le
      (show 0 ≤ 48*K/R by positivity)
    linarith [norm_sub_norm_le (P t y) v]
  obtain ⟨f,cf,df⟩ := compactLimit oD dp bound
  have der := (cf.deriv dp oD).tendsto_at zD
  have dn : 0 < ‖deriv f 0‖ := hd.trans_le (ge_of_tendsto der.norm hδ)
  exact ⟨P,f,g,cf,df,omitLimit cf df dn
    (dp.and (hδ.mono fun _ h ↦ hd.trans_le h)) m⟩

lemma branchOpen {g p : ℂ → ℂ} (ho : IsOpen U) (dg : DifferentiableOn ℂ g U)
    (eg : ∀ x ∈ U, p (g x) = x) {W : Set ℂ} (hw : IsOpen W) (sub : W ⊆ U) :
    IsOpen (g '' W) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hm := (dg.analyticOnNhd ho x (sub hx)).eventually_constant_or_nhds_le_map_nhds
  apply (hm.resolve_left ?_) (image_mem_map (hw.mem_nhds hx))
  intro hc
  have e : (fun y : ℂ ↦ y) =ᶠ[𝓝 x] (fun _ ↦ x) := by
    filter_upwards [hc, hw.mem_nhds hx] with y he hy
    exact (eg y (sub hy)).symm.trans ((congrArg p he).trans (eg x (sub hx)))
  simpa using e.deriv_eq

def Sections (p : ℂ → ℂ) (B : Set ℂ) :=
  ∀ z ∈ D, p z ∈ B → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g B ∧
    MapsTo g B D ∧ g (p z) = z ∧ ∀ x ∈ B, p (g x) = x

/- 先在稍大的圆盘上提取中间映射的逆分支，再提升到单位圆盘。
最大模原理保证极限逆分支仍落在开圆盘内。 -/
lemma limitSections {q : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (good : ∀ t, Good (S ∩ ball v t) v (P t))
    (hp : TendstoLocallyUniformlyOn P F L D) (df : DifferentiableOn ℂ F D)
    (mf : MapsTo F D S) (dq : Differentiable ℂ q)
    (hr : r < R)
    (inv : ∀ w ∈ S, q w ∈ ball c R → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c R) ∧
      MapsTo h (ball c R) S ∧ h (q w) = w ∧ ∀ x ∈ ball c R, q (h x) = x) :
    Sections (q ∘ F) (ball c r) := by
  intro z hz hy
  change q (F z) ∈ ball c r at hy
  have sr : closedBall c r ⊆ ball c R := closedBall_subset_ball hr
  have sb := ball_subset_closedBall.trans sr
  obtain ⟨h,dh,mh,eh,ih⟩ := inv (F z) (mf hz) (sb hy)
  have im := branchOpen isOpen_ball dh ih isOpen_ball sb
  have ymem : F z ∈ h '' ball c r := ⟨_,hy,eh⟩
  obtain ⟨C,bC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    ((dh.continuousOn.mono sr).sub (continuousOn_const (c := v)))
  let y := fun t ↦ q (P t z)
  have yt : Tendsto y L (𝓝 (q (F z))) := (dq.continuous.tendsto _).comp (hp.tendsto_at hz)
  have ex : ∀ᶠ t in L, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball c r) ∧
      k (y t) = z ∧ MapsTo k (ball c r) D ∧ ∀ x ∈ ball c r, P t (k x) = h x := by
    filter_upwards [large C, (hp.tendsto_at hz) (im.mem_nhds ymem),
      yt (isOpen_ball.mem_nhds hy)] with t ht htz hty
    apply (good t).lift (dh.mono sb) _ hty hz
    · obtain ⟨x,hx,e⟩ := htz
      change P t z = h (q (P t z))
      change h x = P t z at e
      rw [← e, ih x (sb hx)]
    · intro x hx
      exact ⟨mh (sb hx),mem_ball_iff_norm.mpr ((bC x (ball_subset_closedBall hx)).trans_lt ht)⟩
  obtain ⟨T,hT,ht⟩ := ex.exists_mem
  choose! k hk' using ht
  have hk : ∀ᶠ t in L, DifferentiableOn ℂ (k t) (ball c r) ∧
      k t (y t) = z ∧ MapsTo (k t) (ball c r) D ∧ ∀ x ∈ ball c r, P t (k t x) = h x :=
    eventually_of_mem hT fun t ht ↦ hk' t ht
  obtain ⟨g,cg,dg⟩ := compactLimit isOpen_ball (hk.mono fun _ h ↦ h.1) (by
    intro x hx
    obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    exact ⟨s,hs,1,hk.mono fun _ h _ hu ↦ (memD.mp (h.2.2.1 (hsub hu))).le⟩)
  have gz : g (q (F z)) = z :=
    tendsto_nhds_unique_of_eventuallyEq (moving isOpen_ball cg dg hy yt)
      tendsto_const_nhds (hk.mono fun _ h ↦ h.2.1)
  have mg : MapsTo g (ball c r) D := by
    have bd : ∀ x ∈ ball c r, ‖g x‖ ≤ 1 := fun x hx ↦
      le_of_tendsto (cg.tendsto_at hx).norm (hk.mono fun _ h ↦ (memD.mp (h.2.2.1 hx)).le)
    intro x hx
    rw [memD]
    by_contra! nx
    have eq : ‖g (q (F z))‖ = ‖g x‖ :=
      norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball _ _).isPreconnected
        isOpen_ball dg hx (isMaxOn_iff.mpr fun a ha ↦ (bd a ha).trans nx) hy
    rw [gz] at eq
    exact (memD.mp hz).not_ge (nx.trans_eq eq.symm)
  refine ⟨g,dg,mg,gz,fun x hx ↦ ?_⟩
  have e : F (g x) = h x :=
    tendsto_nhds_unique_of_eventuallyEq (moving oD hp df (mg hx) (cg.tendsto_at hx))
      tendsto_const_nhds (hk.mono fun _ h ↦ h.2.2.2 x hx)
  rw [comp_apply, e, ih x (sb hx)]

lemma secSurj {p : ℂ → ℂ} (hs : IsPreconnected S) (mp : MapsTo p D S)
    (loc : ∀ c ∈ S, ∃ r > 0, Sections p (ball c r)) :
    p '' D = S := by
  have sat : ∀ c ∈ S, ∃ r > 0, (ball c r ∩ p '' D).Nonempty → ball c r ⊆ p '' D := by
    intro c hc
    obtain ⟨r,hr,sec⟩ := loc c hc
    refine ⟨r,hr,?_⟩
    rintro ⟨_,hy,z,hz,rfl⟩ x hx
    obtain ⟨g,_,mg,_,eg⟩ := sec z hz hy
    exact ⟨g x,mg hx,eg x hx⟩
  have op : IsOpen (p '' D) := by
    apply Metric.isOpen_iff.mpr
    intro c hc
    obtain ⟨r,hr,hsat⟩ := sat c (mp.image_subset hc)
    exact ⟨r,hr,hsat ⟨c,mem_ball_self hr,hc⟩⟩
  apply subset_antisymm mp.image_subset
  apply hs.subset_of_closure_inter_subset op ⟨p 0, mp zD, 0,zD,rfl⟩
  rintro c ⟨hc,hc'⟩
  obtain ⟨r,hr,h⟩ := sat c hc'
  exact h (mem_closure_iff_nhds.mp hc _ (ball_mem_nhds _ hr)) (mem_ball_self hr)

lemma uniqueSheet {p f g : ℂ → ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (df : DifferentiableOn ℂ f U) (dg : DifferentiableOn ℂ g U)
    (ef : ∀ x ∈ U, p (f x) = x) (eg : ∀ x ∈ U, p (g x) = x)
    {x : ℂ} (hx : x ∈ U) (he : f x = g x) : EqOn f g U := by
  have n : f '' U ∈ 𝓝 (g x) := (branchOpen ho df ef ho Subset.rfl).mem_nhds ⟨x,hx,he⟩
  apply (df.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (dg.analyticOnNhd ho) hc hx
  filter_upwards [(dg.continuousOn.continuousAt (ho.mem_nhds hx)) n,
    ho.mem_nhds hx] with y hy hy'
  obtain ⟨u,hu,eu⟩ := hy
  have uy := (ef u hu).symm.trans ((congrArg p eu).trans (eg y hy'))
  exact uy ▸ eu

lemma secCover {p : ℂ → ℂ} (dp : DifferentiableOn ℂ p D) (surj : p '' D = S)
    (loc : ∀ c ∈ S, ∃ r > 0, Sections p (ball c r)) :
    IsCoveringMapOn (fun z : D ↦ p z) S := by
  classical
  intro c hc
  obtain ⟨r,hr,hsec⟩ := loc c hc
  let B := ball c r
  have ob : IsOpen B := isOpen_ball
  have cb : IsPreconnected B := (convex_ball c r).isPreconnected
  have h0 : c ∈ B := mem_ball_self hr
  let π₀ := fun z : D ↦ p z
  have cπ : Continuous π₀ := continuousOn_iff_continuous_domRestrict.mp dp.continuousOn
  let T := π₀ ⁻¹' {c}
  have ne : Nonempty T := by
    obtain ⟨z,hz,e⟩ := (show c ∈ p '' D by rwa [surj])
    exact ⟨⟨⟨z,hz⟩,e⟩⟩
  have ex : ∀ i : T, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g B ∧ MapsTo g B D ∧
      g c = i.val.val ∧ ∀ x ∈ B, p (g x) = x := by
    intro i
    have e : p i.val = c := i.2
    obtain ⟨g,dg,mg,hg,eg⟩ := hsec i.val i.val.2 (by rw [e]; exact h0)
    exact ⟨g,dg,mg,by rwa [← e],eg⟩
  choose g dg mg gc eg using ex
  let W (i : T) : Set D := Subtype.val ⁻¹' (g i '' B)
  have ow (i : T) : IsOpen (W i) :=
    (branchOpen ob (dg i) (eg i) ob Subset.rfl).preimage continuous_subtype_val
  have ge (i : T) (z : D) (hz : z ∈ W i) : π₀ z ∈ B ∧ g i (π₀ z) = z.val := by
    obtain ⟨x,hx,e⟩ := hz
    change p z.val ∈ B ∧ g i (p z.val) = z.val
    rw [← e, eg i x hx]
    exact ⟨hx,rfl⟩
  have disc : IsDiscrete T := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro z hz
    let i : T := ⟨z,hz⟩
    refine ⟨W i, ow i, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨⟨c,h0,gc i⟩,hz⟩)⟩
    rintro w ⟨hw,hw'⟩
    have e : π₀ w = c := hw'
    exact Subtype.ext ((ge i w hw).2.symm.trans (by rw [e]; exact gc i))
  have : DiscreteTopology T := disc.1
  have : Nonempty D := ⟨⟨0,zD⟩⟩
  refine IsEvenlyCovered.of_trivialization
    (t := ob.trivializationDiscrete (f := π₀) W B ?_ ?_ ?_ ?_ ?_) h0
  · intro i V hv
    refine ⟨fun h ↦ (h.preimage cπ).inter (ow i),fun h ↦ ?_⟩
    have op := oD.isOpenEmbedding_subtypeVal.isOpenMap _ h
    convert (continuousOn_open_iff ob).mp (dg i).continuousOn _ op using 1
    ext x
    constructor
    · intro hx
      exact ⟨hv hx, ⟨g i x,mg i (hv hx)⟩,
        ⟨show p (g i x) ∈ V by rwa [eg i x (hv hx)],⟨x,hv hx,rfl⟩⟩,rfl⟩
    · rintro ⟨hx,w,⟨hw,_⟩,e⟩
      change p w.val ∈ V at hw
      rwa [e,eg i x hx] at hw
  · intro i z hz w hw he
    exact Subtype.ext ((ge i z hz).2.symm.trans (by rw [he]; exact (ge i w hw).2))
  · intro i x hx
    exact ⟨⟨g i x,mg i hx⟩,⟨x,hx,rfl⟩,eg i x hx⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have eq := uniqueSheet ob cb (dg i) (dg j) (eg i) (eg j)
      (ge i z hi).1 ((ge i z hi).2.trans (ge j z hj).2.symm)
    exact hij (Subtype.ext (Subtype.ext ((gc i).symm.trans ((eq h0).trans (gc j)))))
  · intro z hz
    obtain ⟨k,dk,mk,ek,ik⟩ := hsec z z.2 hz
    let i : T := ⟨⟨k c,mk h0⟩,ik c h0⟩
    have eq := uniqueSheet ob cb (dg i) dk (eg i) ik h0 (gc i)
    exact mem_iUnion.mpr ⟨i,π₀ z,hz,(eq hz).trans ek⟩

/- 中间映射将问题化为内切圆半径具有统一上界的情形。 -/
def τ : ℂ := 2 * π * I
lemma τne : τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
  (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
def proj (z : ℂ) := exp (cosh z * τ)

lemma dproj : Differentiable ℂ proj := by unfold proj; fun_prop

lemma coshAux {u s : ℂ} (hs : s^2 = u^2 - 1) :
    u+s ≠ 0 ∧ ∀ w : ℂ, exp w = u+s → cosh w = u := by
  have e : (u+s)*(u-s) = 1 := by linear_combination -hs
  refine ⟨left_ne_zero_of_mul_eq_one e, fun w hw ↦ ?_⟩
  have en : exp (-w) = u-s := by
    rw [exp_neg, hw]
    exact inv_eq_of_mul_eq_one_right e
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  rw [two_cosh,hw,en]
  ring

lemma onto_proj {u : ℂ} (hu : u ≠ 0) : ∃ w, proj w = u := by
  let a := log u / τ
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (a^2-1) (by decide : 0 < 2)
  obtain ⟨n,h⟩ := coshAux hs
  refine ⟨log (a+s), ?_⟩
  rw [proj,h _ (exp_log n),show a * τ = log u from div_mul_cancel₀ _ τne, exp_log hu]

lemma projInv {c w : ℂ} {R : ℝ}
    (hn : ∀ x ∈ ball c R, x ≠ 0 ∧ x ≠ 1) (hw : proj w ∈ ball c R) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c R) ∧ h (proj w) = w ∧
      ∀ x ∈ ball c R, proj (h x) = x := by
  obtain ⟨l,dl,lw,el⟩ := liftExp (g := id) differentiableOn_id
    (fun x hx ↦ (hn x hx).1) hw (show exp (cosh w * τ) = id (proj w) from rfl)
  let u := fun x ↦ l x / τ
  have du : DifferentiableOn ℂ u (ball c R) := dl.div_const _
  have uw : u (proj w) = cosh w := by unfold u; rw [lw,mul_div_cancel_right₀ _ τne]
  have eu (x) (hx : x ∈ ball c R) : exp (u x * τ) = x := by
    unfold u
    rw [div_mul_cancel₀ _ τne]
    exact el x hx
  have n : ∀ x ∈ ball c R, u x ^ 2 - 1 ≠ 0 := by
    intro x hx he
    apply (hn x hx).2
    rw [← eu x hx]
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp he) with h | h
    · rw [h,one_mul]; exact exp_two_pi_mul_I
    · rw [h,neg_one_mul, exp_neg, τ, exp_two_pi_mul_I, inv_one]
  obtain ⟨s,ds,sw,es⟩ := liftSquare ((du.pow 2).sub_const 1) n hw
    (show sinh w ^ 2 = u (proj w) ^ 2 - 1 by rw [uw]; linear_combination -(cosh_sq_sub_sinh_sq w))
  obtain ⟨h,dh,hw',eh⟩ := liftExp (du.add ds) (fun x hx ↦ (coshAux (es x hx)).1)
    hw (show exp w = u (proj w) + s (proj w) by rw [uw,sw,cosh_add_sinh])
  exact ⟨h,dh,hw',fun x hx ↦ by rw [proj,(coshAux (es x hx)).2 _ (eh x hx),eu x hx]⟩

lemma realHole (x : ℝ) : ∃ (y : ℝ) (n : ℕ), |y-x| ≤ 2 ∧ Real.cosh y = n := by
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨y,n,hy,e⟩ := this (-x) (by linarith)
    exact ⟨-y,n,by rw [show -y-x = -(y - -x) by ring,abs_neg]; exact hy,
      by rw [Real.cosh_neg,e]⟩
  have h₂ : 2 ≤ Real.cosh 2 := by
    rw [Real.cosh_eq]
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_two,Real.exp_pos (-2)]
  have e : Real.cosh x + 1 ≤ Real.cosh (x+2) := by
    rw [Real.cosh_add]
    have hx' := Real.one_le_cosh x
    have hh := mul_nonneg (Real.sinh_nonneg_iff.mpr hx)
      (Real.sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 2))
    nlinarith
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc (show x ≤ x+2 by linarith)
    Real.continuous_cosh.continuousOn
    (show (⌈Real.cosh x⌉₊ : ℝ) ∈ Icc (Real.cosh x) (Real.cosh (x+2)) from
      ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (Real.cosh_pos _).le).le.trans e⟩)
  exact ⟨y,_,abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩,ey⟩

lemma projHoles (z : ℂ) : ∃ w ∈ ball z (2 + 2*π), proj w = 1 := by
  obtain ⟨y,n,hy,ey⟩ := realHole z.re
  obtain ⟨m,hm,-⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) z.im 0
  rw [zsmul_eq_mul,mem_Ico,zero_add] at hm
  refine ⟨y + (m:ℂ)*(2*π*I), ?_, ?_⟩
  · rw [mem_ball_iff_norm]
    apply (norm_le_abs_re_add_abs_im _).trans_lt
    simp only [sub_re,sub_im,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,
      intCast_re,intCast_im, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero,zero_add,
      sub_zero,mul_one]
    exact add_lt_add_of_le_of_lt hy (by rw [abs_sub_comm,abs_of_nonneg hm.1]; exact hm.2)
  · rw [proj,cosh_periodic.int_mul m, ← ofReal_cosh,ey,ofReal_natCast]
    exact exp_nat_mul_two_pi_mul_I n

theorem discCover (ho : IsOpen S) (hc : IsPreconnected S) (hs : S.Nonempty)
    (h0 : 0 ∉ S) (h1 : 1 ∉ S) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p D ∧
      IsCoveringMapOn (fun z : D ↦ p z) S ∧ p '' D = S := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := onto_proj (ne_of_mem_of_not_mem hu h0)
  have hin : v ∈ proj ⁻¹' S := by rwa [mem_preimage,hv]
  have holes : ∀ y, ∃ x ∈ ball y (2+2*π), x ∉ proj ⁻¹' S := by
    intro y
    obtain ⟨x,hx,e⟩ := projHoles y
    exact ⟨x,hx,by rwa [mem_preimage,e]⟩
  obtain ⟨P,F,g,conv,df,mf⟩ := limitFamily hin (ho.preimage dproj.continuous)
    (by positivity) holes
  have dp := dproj.comp_differentiableOn df
  have loc : ∀ c ∈ S, ∃ r > 0, Sections (proj ∘ F) (ball c r) := by
    intro c h
    obtain ⟨R,hR,sub⟩ := Metric.isOpen_iff.mp ho c h
    refine ⟨R/2,half_pos hR,limitSections g conv df mf dproj (half_lt_self hR) ?_⟩
    intro w _ hw
    obtain ⟨k,dk,ek,ik⟩ := projInv (fun x hx ↦
      ⟨ne_of_mem_of_not_mem (sub hx) h0,ne_of_mem_of_not_mem (sub hx) h1⟩) hw
    exact ⟨k,dk,fun x hx ↦ by rw [mem_preimage,ik x hx]; exact sub hx,ek,ik⟩
  have sur := secSurj hc (p := proj ∘ F) (fun _ hx ↦ mf hx) loc
  exact ⟨_,dp,secCover dp sur loc,sur⟩

open scoped UpperHalfPlane

def cay (z : ℂ) := (z - I) / (z + I)
def uncay (w : ℂ) := I * (1 + w) / (1 - w)

lemma cayLt (hz : 0 < z.im) : ‖z-I‖ < ‖z+I‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, normSq_apply, sub_re,sub_im,add_re,add_im,I_re,I_im]
  nlinarith

lemma cayDen (hz : 0 < z.im) : z + I ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (cayLt hz))

lemma cayMem (hz : 0 < z.im) : cay z ∈ D := by
  rw [memD,cay,norm_div,div_lt_one₀ (norm_pos_iff.mpr (cayDen hz))]
  exact cayLt hz

lemma uncayDen (hz : z ∈ D) : 1 - z ≠ 0 := by
  intro he
  have h := memD.mp hz
  rw [← sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

lemma uncayMem (hz : z ∈ D) : 0 < (uncay z).im := by
  have h : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (memD.mp hz) (by decide)
  rw [Complex.sq_norm, normSq_apply] at h
  rw [uncay, div_im, ← sub_div]
  apply div_pos _ (normSq_pos.mpr (uncayDen hz))
  simp only [mul_re,mul_im,add_re,add_im,sub_re,sub_im,one_re,one_im,I_re,I_im]
  nlinarith

lemma unCay_cay (hz : 0 < z.im) : uncay (cay z) = z := by
  rw [uncay,div_eq_iff (uncayDen (cayMem hz))]
  have e : cay z * (z + I) = z - I := div_mul_cancel₀ _ (cayDen hz)
  linear_combination e

lemma cay_unCay (hz : z ∈ D) : cay (uncay z) = z := by
  rw [cay,div_eq_iff (cayDen (uncayMem hz))]
  have e : uncay z * (1-z) = I * (1+z) := div_mul_cancel₀ _ (uncayDen hz)
  linear_combination e

def cayHomeo : ℍ ≃ₜ D where
  toFun z := ⟨cay z, cayMem z.2⟩
  invFun w := ⟨uncay w,uncayMem w.2⟩
  left_inv z := UpperHalfPlane.ext (unCay_cay z.2)
  right_inv w := Subtype.ext (cay_unCay w.2)
  continuous_toFun := Continuous.subtype_mk
    ((UpperHalfPlane.continuous_coe.sub continuous_const).div
      (UpperHalfPlane.continuous_coe.add continuous_const) (fun z ↦ cayDen z.2)) _
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    ((continuous_const.mul (continuous_const.add continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val) (fun w ↦ uncayDen w.2))

lemma transfer {p : ℂ → ℂ} (dp : DifferentiableOn ℂ p D) :
    MDifferentiable (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) (fun z : ℍ ↦ p (cayHomeo z)) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have dc : DifferentiableAt ℂ cay (z:ℂ) :=
    ((differentiableAt_id.sub_const I).div (differentiableAt_id.add_const I) (cayDen z.2))
  apply ((dp.differentiableAt (oD.mem_nhds (cayMem z.2))).comp _ dc).congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.2] with w hw
  exact congrArg (p ∘ cay) hw

open OMA.S_mo_308093

lemma ladderEq : ladderPunctures =
    range (fun n : ℕ ↦ 0 + (n:ℂ)*I) ∪ range (fun n : ℕ ↦ 1 + (n:ℂ)*I) := by
  ext z
  simp only [ladderPunctures,mem_ofPred_eq,mem_union,mem_range,zero_add,exists_or]
  simp [eq_comm]

lemma ladderClosed : IsClosed ladderPunctures := by
  have h (a : ℂ) : Isometry (fun n : ℕ ↦ a + (n:ℂ)*I) := by
    apply Isometry.of_dist_eq
    intro m n
    rw [dist_add_left,dist_eq_norm,← sub_mul,norm_mul,norm_I,mul_one,
      ← dist_eq_norm,← ofReal_natCast,← ofReal_natCast,Complex.isometry_ofReal.dist_eq,
      Nat.dist_cast_real]
  rw [ladderEq]
  exact (h 0).isClosedEmbedding.isClosed_range.union (h 1).isClosedEmbedding.isClosed_range

lemma ladderConnected : IsConnected ladderPuncturesᶜ := by
  have hc : ladderPunctures.Countable := by
    rw [ladderEq]
    exact (countable_range _).union (countable_range _)
  exact hc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)

end LadderCover

open LadderCover OMA.S_mo_308093
open scoped UpperHalfPlane

theorem OMA.solution : type_of% @OMA.S_mo_308093.main := by
  have h0 : 0 ∉ ladderPuncturesᶜ := fun h ↦ h ⟨0,Or.inl (by simp)⟩
  have h1 : 1 ∉ ladderPuncturesᶜ := fun h ↦ h ⟨0,Or.inr (by simp)⟩
  obtain ⟨p,dp,cov,sur⟩ := discCover ladderClosed.isOpen_compl
    ladderConnected.isPreconnected ladderConnected.nonempty h0 h1
  refine ⟨fun z : ℍ ↦ p (cayHomeo z),transfer dp,cov.comp_homeomorph cayHomeo,?_⟩
  rw [← sur]
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(cayHomeo z).2,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨cayHomeo.symm ⟨z,hz⟩,
      congrArg (fun u : D ↦ p u) (cayHomeo.apply_symm_apply ⟨z,hz⟩)⟩

end

