import OMAStatements.S_arxiv_2609_20196_c2
open Filter Topology Metric
namespace OMA.P_arxiv_2609_20196_c2

/-- Lipschitz bound from the Schwarz lemma. -/
lemma lip_one {φ : ℂ → ℂ} {R M : ℝ}
    (hd : DifferentiableOn ℂ φ (ball 0 R)) (hM : ∀ z ∈ ball (0:ℂ) R, ‖φ z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : ‖φ z - φ 0‖ ≤ 2 * M / R * ‖z‖ := by
  have hR : 0 < R := by
    have := mem_ball_zero_iff.1 hz
    exact (norm_nonneg _).trans_lt this
  have key : ∀ e > 0, ‖φ z - φ 0‖ ≤ (2 * M + e) / R * ‖z‖ := by
    intro e he
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M + e) hd (by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hM w hw
      have h2 := hM 0 (mem_ball_self hR)
      have h3 := norm_sub_le (φ w) (φ 0)
      linarith) hz
    simpa [dist_eq_norm] using h
  apply le_of_forall_pos_le_add
  intro e he
  have h := key e he
  have hz' : ‖z‖ < R := mem_ball_zero_iff.1 hz
  have : e / R * ‖z‖ ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    nlinarith
  calc _ ≤ _ := h
    _ = 2 * M / R * ‖z‖ + e / R * ‖z‖ := by ring
    _ ≤ _ := by linarith

/-- A bounded function with `n`-fold rotational symmetry is nearly constant near the centre. -/
lemma rot_bound {φ : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M)
    (hd : DifferentiableOn ℂ φ (ball 0 R)) (hM : ∀ z ∈ ball (0:ℂ) R, ‖φ z‖ ≤ M)
    {n : ℕ} (hn : n ≠ 0) {ω : ℂ} (hω : IsPrimitiveRoot ω n)
    (hs : ∀ z ∈ ball (0:ℂ) R, φ (ω * z) = φ z) {z : ℂ} (hz : ‖z‖ ≤ R / 4) :
    ‖φ z - φ 0‖ ≤ 2 * M * (1 / 2) ^ n := by
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hn
  set r : NNReal := ⟨R / 2, by positivity⟩ with hr
  have hrv : (r : ℝ) = R / 2 := rfl
  have hr0 : 0 < r := by
    rw [← NNReal.coe_pos, hrv]; positivity
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 R := closedBall_subset_ball (by rw [hrv]; linarith)
  have hp := (hd.mono hsub).hasFPowerSeriesOnBall hr0
  set a : ℕ → ℂ := fun k => (cauchyPowerSeries φ 0 r k) (fun _ => 1) with ha
  have hsum : ∀ w : ℂ, ‖w‖ < R / 2 → HasSum (fun k => a k * w ^ k) (φ w) := by
    intro w hw
    have := hp.hasSum (y := w) (by
      simp only [Metric.mem_eball, edist_zero_right]
      rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, hrv]
      exact hw)
    simp only [zero_add] at this
    have e : (fun k => a k * w ^ k) = fun k => (cauchyPowerSeries φ 0 r k) (fun _ => w) := by
      funext k
      have h1 := (cauchyPowerSeries φ 0 r k).map_smul_univ (fun _ => w) (fun _ => 1)
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      rw [h1, mul_comm]
    rw [e]; exact this
  have hak : ∀ k, ‖a k‖ ≤ M * (R / 2)⁻¹ ^ k := by
    intro k
    have h1 : ‖a k‖ ≤ ‖cauchyPowerSeries φ 0 r k‖ := by
      have := (cauchyPowerSeries φ 0 r k).le_opNorm (fun _ => 1)
      simpa only [norm_one, Finset.prod_const_one, mul_one] using this
    have h2 := norm_cauchyPowerSeries_le φ 0 r k
    have h3 : (∫ θ : ℝ in (0:ℝ)..2 * Real.pi, ‖φ (circleMap 0 r θ)‖) ≤ M * (2 * Real.pi) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (f := fun θ : ℝ => ‖φ (circleMap 0 r θ)‖) (C := M) (by
          intro θ _
          rw [norm_norm]
          apply hM
          apply hsub
          exact circleMap_mem_closedBall 0 r.2 θ)
      have h4 := le_trans (le_abs_self _) this
      rwa [sub_zero, abs_of_pos Real.two_pi_pos] at h4
    refine h1.trans (h2.trans ?_)
    have h5 : |(r:ℝ)|⁻¹ = (R/2)⁻¹ := by rw [hrv, abs_of_pos (by positivity)]
    rw [h5]
    gcongr
    calc _ ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) := by gcongr
      _ = M := by field_simp
  have hz2 : ‖z‖ < R / 2 := by linarith
  -- sum over rotations
  have hrot : ∀ j : ℕ, φ (ω ^ j * z) = φ z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, hs _ (by
        rw [mem_ball_zero_iff, norm_mul, norm_pow, hω1]; simp; linarith), ih]
  have hS : HasSum (fun k => ∑ j ∈ Finset.range n, a k * (ω ^ j * z) ^ k)
      (∑ j ∈ Finset.range n, φ (ω ^ j * z)) := by
    apply hasSum_sum
    intro j _
    apply hsum
    rw [norm_mul, norm_pow, hω1]; simpa using hz2
  simp only [hrot, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
  have hterm : ∀ k, ∑ j ∈ Finset.range n, a k * (ω ^ j * z) ^ k
      = if n ∣ k then (n:ℂ) * (a k * z ^ k) else 0 := by
    intro k
    have : ∀ j ∈ Finset.range n, a k * (ω ^ j * z) ^ k = (a k * z ^ k) * (ω ^ k) ^ j := by
      intro j _; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j k]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    split_ifs with h
    · rw [(hω.pow_eq_one_iff_dvd k).2 h]; simp; ring
    · have h1 : ω ^ k ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd k).1 h')
      rw [geom_sum_eq h1, ← pow_mul, mul_comm k n, pow_mul, hω.pow_eq_one]; simp
  simp only [hterm] at hS
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hS2 := hS.mul_left ((n:ℂ)⁻¹)
  rw [inv_mul_cancel_left₀ hn'] at hS2
  have h0 : φ 0 = a 0 := by
    have := hsum 0 (by simpa using half_pos hR)
    have h2 := hasSum_single (f := fun k => a k * (0:ℂ)^k) 0 (by intro k hk; simp [hk])
    simpa using this.unique h2
  have hS3 := (hasSum_nat_add_iff' 1).2 hS2
  simp only [Finset.sum_range_one, dvd_zero, if_true, pow_zero, mul_one,
    inv_mul_cancel_left₀ hn', ← h0] at hS3
  have hg : HasSum (fun k : ℕ => M * (1/2:ℝ)^n * (1/2)^k) (2 * M * (1/2)^n) := by
    have := hasSum_geometric_two.mul_left (M * (1/2:ℝ)^n)
    have e : M * (1/2:ℝ)^n * 2 = 2 * M * (1/2)^n := by ring
    rwa [e] at this
  -- compare
  have hS4 : HasSum (fun k => if n ≤ k + 1 then
      (n:ℂ)⁻¹ * (if n ∣ k + 1 then (n:ℂ) * (a (k+1) * z ^ (k+1)) else 0) else 0) (φ z - φ 0) := by
    refine (congrArg (fun F : ℕ → ℂ => HasSum F (φ z - φ 0)) (funext fun k => ?_)).mpr hS3
    by_cases h2 : n ∣ k + 1
    · rw [if_pos (Nat.le_of_dvd (Nat.succ_pos k) h2)]
    · simp [h2]
  have hb : ∀ k, ‖a k * z ^ k‖ ≤ M * (1/2)^k := by
    intro k
    rw [norm_mul, norm_pow]
    calc _ ≤ M * (R / 2)⁻¹ ^ k * (R/4)^k := by gcongr; exact hak k
      _ = M * ((R/2)⁻¹ * (R/4))^k := by rw [mul_pow]; ring
      _ = _ := by congr 2; field_simp; norm_num
  have hinj : Function.Injective (fun k : ℕ => k + (n-1)) := fun a b h => by simpa using h
  have hS5 := (hinj.hasSum_iff (by
    intro k hk
    have : ¬ n ≤ k + 1 := by
      intro h; apply hk; exact ⟨k - (n-1), by simp; omega⟩
    simp [this])).2 hS4
  refine hS5.norm_le_of_bounded hg ?_
  intro k
  simp only [Function.comp]
  have e : k + (n-1) + 1 = n + k := by omega
  rw [e]
  split_ifs with h1 h2
  · rw [inv_mul_cancel_left₀ hn']
    refine (hb _).trans (le_of_eq ?_)
    rw [pow_add]; ring
  · simp; positivity
  · simp; positivity

end OMA.P_arxiv_2609_20196_c2

namespace OMA.P_arxiv_2609_20196_c2
open OMA.S_arxiv_2609_20196_c2

/-! ### Supremum norm -/

lemma bdd_norm (h : ℕ →₀ ℂ) : BddAbove (Set.range fun n => ‖h n‖) := by
  refine ⟨∑ i ∈ h.support, ‖h i‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ∈ h.support
  · exact Finset.single_le_sum (f := fun i => ‖h i‖) (fun i _ => norm_nonneg _) hn
  · simp only [Finsupp.notMem_support_iff.1 hn, norm_zero]
    exact Finset.sum_nonneg fun i _ => norm_nonneg _

lemma norm_le_supNorm (h : ℕ →₀ ℂ) (n : ℕ) : ‖h n‖ ≤ supNorm h := le_ciSup (bdd_norm h) n

lemma supNorm_nonneg (h : ℕ →₀ ℂ) : 0 ≤ supNorm h := (norm_nonneg _).trans (norm_le_supNorm h 0)

lemma supNorm_le {h : ℕ →₀ ℂ} {a : ℝ} (H : ∀ n, ‖h n‖ ≤ a) : supNorm h ≤ a := ciSup_le H

lemma supNorm_smul_le (w : ℂ) (h : ℕ →₀ ℂ) : supNorm (w • h) ≤ ‖w‖ * supNorm h := by
  apply supNorm_le
  intro n
  simp only [Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_supNorm h n) (norm_nonneg _)

/-! ### Finitely supported functions -/

abbrev Fin' (g : ℕ → ℂ) : Prop := ∃ h : ℕ →₀ ℂ, ⇑h = g

lemma fin_of_bound {g : ℕ → ℂ} (N : ℕ) (H : ∀ n, N ≤ n → g n = 0) : Fin' g := by
  have : (Function.support g).Finite := (Set.finite_lt_nat N).subset (by
    intro n hn; by_contra h; exact hn (H n (not_lt.1 h)))
  exact ⟨Finsupp.ofSupportFinite g this, rfl⟩

lemma fin_add {g g' : ℕ → ℂ} (h : Fin' g) (h' : Fin' g') : Fin' (g + g') := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a + b, by simp⟩

lemma fin_sub {g g' : ℕ → ℂ} (h : Fin' g) (h' : Fin' g') : Fin' (g - g') := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a - b, by simp⟩

lemma fin_smul {g : ℕ → ℂ} (z : ℂ) (h : Fin' g) : Fin' (z • g) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨z • a, by simp⟩

lemma fin_single (k : ℕ) (z : ℂ) : Fin' (Pi.single k z) := ⟨Finsupp.single k z, by
  ext n; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]⟩

lemma tend_add {x g : ℕ → ℂ} {c : ℂ} (hx : Tendsto x atTop (𝓝 c)) (hg : Fin' g) :
    Tendsto (x + g) atTop (𝓝 c) := by
  obtain ⟨h, rfl⟩ := hg
  refine hx.congr' ?_
  obtain ⟨N, hN⟩ := h.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  have : h n = 0 := by
    by_contra h0
    exact absurd (hN (Finsupp.mem_support_iff.2 h0)) (not_le.2 hn)
  simp [this]

/-! ### Boxes and holomorphy along lines -/

def Box (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) (v : ℕ → ℂ) (ρ M : ℝ) : Prop :=
  ∀ g : ℕ → ℂ, Fin' g → (∀ i, ‖g i‖ < ρ) → v + g ∈ X ∧ ‖f (v + g)‖ ≤ M

def Hol (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) : Prop :=
  ∀ v g : ℕ → ℂ, Fin' g → ∀ z : ℂ, v + z • g ∈ X → DifferentiableAt ℂ (fun w => f (v + w • g)) z

lemma Box.shift {X f v ρ M} (hB : Box X f v ρ M) {g : ℕ → ℂ} (hg : Fin' g) {a ρ' : ℝ}
    (hga : ∀ i, ‖g i‖ ≤ a) (h : a + ρ' ≤ ρ) : Box X f (v + g) ρ' M := by
  intro g' hg' hb
  rw [add_assoc]
  apply hB _ (fin_add hg hg')
  intro i
  calc ‖(g + g') i‖ ≤ ‖g i‖ + ‖g' i‖ := norm_add_le _ _
    _ < ρ := by linarith [hga i, hb i]

lemma deriv_line {X f D} (hA : AdmissiblyHolomorphic X f D) (v : ℕ → ℂ) (h : ℕ →₀ ℂ) (z : ℂ)
    (hz : v + z • ⇑h ∈ X) : HasDerivAt (fun w : ℂ => f (v + w • ⇑h)) (D (v + z • ⇑h) h) z := by
  obtain ⟨-, -, h3⟩ := hA _ hz
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set B := supNorm h + 1 with hBdef
  have hB : 0 < B := by have := supNorm_nonneg h; linarith
  obtain ⟨δ, hδ, H⟩ := h3 (c / B) (by positivity)
  have : ∀ᶠ w in 𝓝 z, ‖w - z‖ < δ / B := by
    have := Metric.ball_mem_nhds z (show 0 < δ / B by positivity)
    filter_upwards [this] with w hw
    rwa [mem_ball, dist_eq_norm] at hw
  filter_upwards [this] with w hw
  have h1 : supNorm ((w - z) • h) ≤ ‖w - z‖ * B :=
    (supNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have h2 := H ((w - z) • h) (h1.trans_lt (by rwa [← lt_div_iff₀ hB]))
  have e : v + z • ⇑h + ⇑((w - z) • h) = v + w • ⇑h := by
    ext n; simp; ring
  rw [e, map_smul] at h2
  refine h2.trans ?_
  calc c / B * supNorm ((w - z) • h) ≤ c / B * (‖w - z‖ * B) := by gcongr
    _ = _ := by field_simp

lemma hol_of {X f D} (hA : AdmissiblyHolomorphic X f D) : Hol X f := by
  rintro v _ ⟨h, rfl⟩ z hz
  exact (deriv_line hA v h z hz).differentiableAt

lemma exists_box {X f D} (hO : LocallyBoxOpen X) (hA : AdmissiblyHolomorphic X f D)
    {x : ℕ → ℂ} (hx : x ∈ X) : ∃ ρ > 0, ∃ M ≥ 0, Box X f x ρ M := by
  obtain ⟨r, hr, H⟩ := hO x hx
  obtain ⟨-, ⟨C, hC⟩, h3⟩ := hA x hx
  obtain ⟨δ, hδ, H3⟩ := h3 1 one_pos
  set ρ := min r δ / 2 with hρ
  have hm : 0 < min r δ := lt_min hr hδ
  refine ⟨ρ, by positivity, ‖f x‖ + (|C| + 1) * ρ, by positivity, ?_⟩
  rintro _ ⟨h, rfl⟩ hb
  have hs : supNorm h ≤ ρ := supNorm_le fun n => (hb n).le
  have hlt : ρ < min r δ := by rw [hρ]; linarith
  refine ⟨H h (hs.trans_lt (hlt.trans_le (min_le_left _ _))), ?_⟩
  have h4 := H3 h (hs.trans_lt (hlt.trans_le (min_le_right _ _)))
  have h5 := hC h
  have h6 : C * supNorm h ≤ |C| * supNorm h :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (supNorm_nonneg h)
  have h7 : |C| * supNorm h ≤ |C| * ρ := mul_le_mul_of_nonneg_left hs (abs_nonneg C)
  have e : f (x + ⇑h) = (f (x + ⇑h) - f x - D x h) + D x h + f x := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  linarith

/-! ### Lipschitz and block estimates in a box -/

lemma lip_box {X f v ρ M} (hM : 0 ≤ M) (hH : Hol X f) (hB : Box X f v ρ M) {g g' : ℕ → ℂ}
    (hg : Fin' g) (hg' : Fin' g') (h1 : ∀ i, ‖g i‖ ≤ ρ / 2) {δ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ / 2)
    (h3 : ∀ i, ‖g' i - g i‖ ≤ δ) : ‖f (v + g') - f (v + g)‖ ≤ 4 * M * δ / ρ := by
  have hρ : 0 < ρ := by linarith
  have hin : ∀ z ∈ ball (0:ℂ) (ρ / 2 / δ), v + g + z • (g' - g) ∈ X ∧
      ‖f (v + g + z • (g' - g))‖ ≤ M := by
    intro z hz
    rw [mem_ball_zero_iff, lt_div_iff₀ hδ] at hz
    rw [add_assoc]
    apply hB _ (fin_add hg (fin_smul z (fin_sub hg' hg)))
    intro i
    calc _ ≤ ‖g i‖ + ‖z‖ * ‖g' i - g i‖ := by
          refine (norm_add_le _ _).trans ?_
          simp
      _ ≤ ρ / 2 + ‖z‖ * δ := by gcongr; exact h1 i; exact h3 i
      _ < ρ := by linarith
  have := lip_one (φ := fun z => f (v + g + z • (g' - g))) (R := ρ / 2 / δ)
    (fun z hz => (hH _ _ (fin_sub hg' hg) z (hin z hz).1).differentiableWithinAt)
    (fun z hz => (hin z hz).2) (z := 1) (by
      rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hδ]; linarith)
  simp only [one_smul, zero_smul, add_zero, norm_one, mul_one] at this
  have e : v + g + (g' - g) = v + g' := by abel
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  field_simp; ring

noncomputable def blk (p : ℕ → ℕ) (n : ℕ) (ω : ℂ) : ℕ → ℂ :=
  fun i => ∑ j ∈ Finset.range n, if p j = i then ω ^ j else 0

lemma blk_apply {p : ℕ → ℕ} (hp : Function.Injective p) {n : ℕ} (ω : ℂ) {j : ℕ} (hj : j < n) :
    blk p n ω (p j) = ω ^ j := by
  unfold blk
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [if_neg]; exact fun h => hb (hp h)
  · intro h; exact absurd (Finset.mem_range.2 hj) h

lemma blk_apply' {p : ℕ → ℕ} {n : ℕ} (ω : ℂ) {i : ℕ} (hi : ∀ j < n, p j ≠ i) :
    blk p n ω i = 0 := by
  unfold blk
  exact Finset.sum_eq_zero fun j hj => if_neg (hi j (Finset.mem_range.1 hj))

lemma blk_norm {p : ℕ → ℕ} (hp : Function.Injective p) {n : ℕ} {ω : ℂ} (hω : ‖ω‖ = 1) (i : ℕ) :
    ‖blk p n ω i‖ ≤ 1 := by
  by_cases h : ∃ j < n, p j = i
  · obtain ⟨j, hj, rfl⟩ := h
    rw [blk_apply hp ω hj, norm_pow, hω, one_pow]
  · push Not at h
    rw [blk_apply' ω h]; simp

lemma blk_fin (p : ℕ → ℕ) (n : ℕ) (ω : ℂ) : Fin' (blk p n ω) := by
  apply fin_of_bound (∑ j ∈ Finset.range n, p j + 1)
  intro i hi
  apply blk_apply'
  rintro j hj rfl
  have := Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  omega

lemma exists_cycle {p : ℕ → ℕ} (hp : Function.Injective p) {n : ℕ} (hn : n ≠ 0) :
    ∃ σ : Equiv.Perm ℕ, IsFinitePerm σ ∧ (∀ j < n, σ (p j) = p ((j + 1) % n)) ∧
      ∀ i, (∀ j < n, p j ≠ i) → σ i = i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let q : Fin (m + 1) ↪ ℕ := ⟨fun j => p j, fun a b h => Fin.ext (hp h)⟩
  have h2 : ∀ i, (∀ j < m + 1, p j ≠ i) → (finRotate (m + 1)).viaFintypeEmbedding q i = i := by
    intro i hi
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨j, hj⟩
    exact hi j j.2 hj
  refine ⟨(finRotate (m + 1)).viaFintypeEmbedding q, ?_, ?_, h2⟩
  · refine (Set.finite_range q).subset ?_
    intro i hi
    by_contra h
    exact hi (h2 i fun j hj e => h ⟨⟨j, hj⟩, e⟩)
  · intro j hj
    have := (finRotate (m + 1)).viaFintypeEmbedding_apply_image q ⟨j, hj⟩
    refine this.trans ?_
    rw [finRotate_apply]
    change p _ = p _
    congr 1
    rw [Fin.val_add]
    simp

lemma block_box {X f w ρ M} (hρ : 0 < ρ) (hM : 0 ≤ M) (hH : Hol X f) (hS : SymmetricOn X f)
    (hB : Box X f w ρ M) {p : ℕ → ℕ} (hp : Function.Injective p) {n : ℕ} (hn : n ≠ 0) {c : ℂ}
    (hw : ∀ j < n, w (p j) = c) {ω : ℂ} (hω : IsPrimitiveRoot ω n) {s : ℂ} (hs : ‖s‖ ≤ ρ / 4) :
    ‖f (w + s • blk p n ω) - f w‖ ≤ 2 * M * (1 / 2) ^ n := by
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hn
  have hin : ∀ z ∈ ball (0:ℂ) ρ, w + z • blk p n ω ∈ X ∧ ‖f (w + z • blk p n ω)‖ ≤ M := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    apply hB _ (fin_smul z (blk_fin p n ω))
    intro i
    calc _ = ‖z‖ * ‖blk p n ω i‖ := by simp
      _ ≤ ‖z‖ * 1 := by gcongr; exact blk_norm hp hω1 i
      _ < ρ := by linarith
  have := rot_bound (φ := fun z => f (w + z • blk p n ω)) hρ hM
    (fun z hz => (hH _ _ (blk_fin p n ω) z (hin z hz).1).differentiableWithinAt)
    (fun z hz => (hin z hz).2) hn hω (by
      intro z hz
      obtain ⟨σ, h1, h2, h3⟩ := exists_cycle hp hn
      have := hS _ (hin z hz).1 σ h1
      rw [← this]
      congr 1
      ext i
      by_cases h : ∃ j < n, p j = i
      · obtain ⟨j, hj, rfl⟩ := h
        have hj' : (j + 1) % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
        simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [h2 j hj, hw j hj, hw _ hj', blk_apply hp ω hj, blk_apply hp ω hj']
        have : ω ^ ((j + 1) % n) = ω ^ (j + 1) := by
          conv_rhs => rw [← Nat.div_add_mod (j+1) n, pow_add, pow_mul, hω.pow_eq_one]
          simp
        rw [this, pow_succ]; ring
      · push Not at h
        simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [h3 i h, blk_apply' ω h]; simp) hs
  simpa using this

end OMA.P_arxiv_2609_20196_c2

namespace OMA.P_arxiv_2609_20196_c2
open OMA.S_arxiv_2609_20196_c2

/-! ### Vanishing of the dependence on a tail coordinate -/

lemma root_close (m : ℕ) (hm : 0 < m) (j : ℕ) (hj : j < m) :
    ‖Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)) ^ (j + 1) -
      Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ (j + 1)‖ ≤ 7 / (m + 1) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmc1 : (m:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  set a : ℝ := 2 * Real.pi * (j + 1) / (m + 1) with ha
  set b : ℝ := 2 * Real.pi * (j + 1) / m with hb
  have e1 : Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)) ^ (j + 1)
      = Complex.exp (Complex.I * a) := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [ha]; push_cast; field_simp
  have e2 : Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ (j + 1)
      = Complex.exp (Complex.I * b) := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [hb]; push_cast; field_simp
  rw [e1, e2]
  have e3 : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)
      = - (Complex.exp (Complex.I * a) * (Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1)) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, neg_sub]
    congr 2; push_cast; ring
  rw [e3, norm_neg, norm_mul, mul_comm Complex.I (a:ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast hj
  have e4 : b - a = 2 * Real.pi * ((j + 1) / m) / (m + 1) := by
    rw [ha, hb]; field_simp; ring
  rw [e4, Real.norm_of_nonneg (by positivity)]
  gcongr
  have h1 : ((j:ℝ) + 1) / m ≤ 1 := by rw [div_le_one hm']; exact hj'
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

lemma tail_est {X f v ρ M} (hρ : 0 < ρ) (hM : 0 ≤ M) (hH : Hol X f) (hS : SymmetricOn X f)
    (hB : Box X f v ρ M) {c : ℂ} (hv : Tendsto v atTop (𝓝 c)) {k : ℕ} (hk : v k = c) {s : ℂ}
    (hs : ‖s‖ ≤ ρ / 8) (m : ℕ) (hm : 7 ≤ m) :
    ‖f (v + Pi.single k s) - f v‖ ≤ 10 * M / (m + 1) := by
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hm7 : (7:ℝ) ≤ m := by exact_mod_cast hm
  set ε : ℝ := ρ / (8 * (m + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ ρ / 8 := by
    rw [hε]; gcongr; linarith
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hv) ε hε0
  set N := max N0 (k + 1) with hN
  have hNk : k < N := by have := le_max_right N0 (k+1); omega
  have hvN : ∀ i, N ≤ i → ‖c - v i‖ ≤ ε := by
    intro i hi
    have := hN0 i ((le_max_left _ _).trans hi)
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this.le
  set d : ℕ → ℂ := fun i => if N ≤ i ∧ i < N + m then c - v i else 0 with hd
  have hdf : Fin' d := fin_of_bound (N + m) (by
    intro n hn; simp only [hd]; rw [if_neg]; omega)
  have hdn : ∀ i, ‖d i‖ ≤ ε := by
    intro i; simp only [hd]
    split_ifs with h
    · exact hvN i h.1
    · simpa using hε0.le
  have hsn : ∀ i, ‖(Pi.single k s : ℕ → ℂ) i‖ ≤ ρ / 8 := by
    intro i
    rw [Pi.single_apply]; split_ifs
    · exact hs
    · simp; positivity
  have hsf := fin_single k s
  have hdk : d k = 0 := by simp only [hd]; rw [if_neg]; omega
  set α := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) with hα
  set β := Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)) with hβ
  have hαp : IsPrimitiveRoot α m := Complex.isPrimitiveRoot_exp m (by omega)
  have hβp : IsPrimitiveRoot β (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  have hα1 : ‖α‖ = 1 := hαp.norm'_eq_one (by omega)
  have hβ1 : ‖β‖ = 1 := hβp.norm'_eq_one (by omega)
  set p : ℕ → ℕ := fun j => N + j with hp
  have hpi : Function.Injective p := fun a b h => by simpa [hp] using h
  set q : ℕ → ℕ := fun j => if j = 0 then k else N + (j - 1) with hq
  have hqi : Function.Injective q := by
    intro a b h
    simp only [hq] at h
    split_ifs at h <;> omega
  have hsα : ‖s * α‖ ≤ ρ / 8 := by rw [norm_mul, hα1, mul_one]; exact hs
  -- step 1
  have S1 : ‖f (v + (d + Pi.single k s)) - f (v + Pi.single k s)‖ ≤ 4 * M * ε / ρ :=
    lip_box hM hH hB hsf (fin_add hdf hsf) (fun i => (hsn i).trans (by linarith)) hε0
      (by linarith) (fun i => by simpa using hdn i)
  have S5 : ‖f (v + d) - f (v + 0)‖ ≤ 4 * M * ε / ρ :=
    lip_box hM hH hB ⟨0, rfl⟩ hdf (fun i => by simp; positivity) hε0
      (by linarith) (fun i => by simpa using hdn i)
  -- step 2
  have S2 := block_box (X := X) (f := f) (w := v + (d + Pi.single k s)) (ρ := ρ / 2) (M := M)
    (by positivity) hM hH hS
    (hB.shift (fin_add hdf hsf) (a := ρ / 4) (fun i => (norm_add_le _ _).trans (by
      have := hdn i; have := hsn i; linarith)) (by linarith)) hpi (n := m) (by omega) (c := c)
    (by
      intro j hj
      have h1 : N + j ≠ k := by omega
      simp [hp, hd, hj, Pi.single_apply, h1]) hαp (s := s * α) (by linarith)
  have S4 := block_box (X := X) (f := f) (w := v + d) (ρ := ρ / 2) (M := M)
    (by positivity) hM hH hS
    (hB.shift hdf (a := ρ / 4) (fun i => by have := hdn i; linarith) (by linarith))
    hqi (n := m + 1) (by omega) (c := c)
    (by
      intro j hj
      by_cases h0 : j = 0
      · simp [hq, h0, hk, hdk]
      · have h1 : j - 1 < m := by omega
        simp [hq, hd, h0, h1]) hβp (s := s) (by linarith)
  -- step 3
  have S3 : ‖f (v + (d + s • blk q (m+1) β)) -
      f (v + (d + Pi.single k s + (s * α) • blk p m α))‖ ≤ 4 * M * (ρ / 8 * (7 / (m + 1))) / ρ := by
    refine lip_box hM hH hB (fin_add (fin_add hdf hsf) (fin_smul _ (blk_fin _ _ _)))
      (fin_add hdf (fin_smul _ (blk_fin _ _ _))) ?_ (by positivity) ?_ ?_
    · intro i
      have h1 := blk_norm hpi (n := m) hα1 i
      calc _ ≤ ‖d i‖ + ‖(Pi.single k s : ℕ → ℂ) i‖ + ‖s * α‖ * ‖blk p m α i‖ := by
            refine (norm_add_le _ _).trans ?_
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul (s * α)]
            gcongr
            exact norm_add_le _ _
        _ ≤ ρ / 8 + ρ / 8 + ρ / 8 * 1 := by
            gcongr
            · exact (hdn i).trans hε1
            · exact hsn i
        _ ≤ _ := by linarith
    · have : 7 / ((m:ℝ) + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
      nlinarith
    · intro i
      have e : (d + s • blk q (m+1) β) i - (d + (Pi.single k s : ℕ → ℂ) + (s * α) • blk p m α) i
          = s * blk q (m+1) β i - (Pi.single k s : ℕ → ℂ) i - s * α * blk p m α i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      have hpos : 0 ≤ ρ / 8 * (7 / ((m:ℝ) + 1)) := by positivity
      by_cases h : ∃ j < m, N + j = i
      · obtain ⟨j, hj, rfl⟩ := h
        have h1 : blk q (m+1) β (N + j) = β ^ (j + 1) := by
          have := blk_apply hqi β (n := m + 1) (j := j + 1) (by omega)
          simpa [hq] using this
        have h2 : blk p m α (N + j) = α ^ j := blk_apply hpi α hj
        have h3 : (Pi.single k s : ℕ → ℂ) (N + j) = 0 := by
          rw [Pi.single_apply, if_neg]; omega
        rw [h1, h2, h3]
        have e2 : s * β ^ (j + 1) - 0 - s * α * α ^ j = s * (β ^ (j+1) - α ^ (j+1)) := by
          rw [pow_succ α]; ring
        rw [e2, norm_mul]
        exact mul_le_mul hs (root_close m (by omega) j hj) (norm_nonneg _) (by positivity)
      · push Not at h
        have h2 : blk p m α i = 0 := blk_apply' α h
        by_cases hik : i = k
        · subst hik
          have h1 : blk q (m+1) β i = 1 := by
            have := blk_apply hqi β (n := m + 1) (j := 0) (by omega)
            simpa [hq] using this
          rw [h1, h2]; simpa using hpos
        · have h1 : blk q (m+1) β i = 0 := by
            apply blk_apply'
            intro j hj
            simp only [hq]
            split_ifs with h0
            · exact fun h' => hik h'.symm
            · exact h _ (by omega)
          rw [h1, h2, Pi.single_apply, if_neg hik]; simpa using hpos
  have hpow : ∀ n : ℕ, (1/2:ℝ)^n ≤ 1 / (n + 1) := by
    intro n
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.lt_two_pow_self
  have P1 : 4 * M * ε / ρ = M / 2 / (m + 1) := by rw [hε]; field_simp; ring
  have P3 : 4 * M * (ρ / 8 * (7 / ((m:ℝ) + 1))) / ρ = 7 / 2 * M / (m + 1) := by field_simp; ring
  have P2 : 2 * M * (1/2:ℝ)^m ≤ 2 * M / (m + 1) := by
    calc _ ≤ 2 * M * (1 / (m + 1)) := by gcongr; exact hpow m
      _ = _ := by ring
  have P4 : 2 * M * (1/2:ℝ)^(m+1) ≤ 2 * M / (m + 1) := by
    refine le_trans ?_ P2
    rw [pow_succ]
    have : 0 ≤ 2 * M * (1/2:ℝ)^m := by positivity
    linarith
  rw [P1] at S1 S5
  rw [P3] at S3
  have S2' := S2.trans P2
  have S4' := S4.trans P4
  rw [add_assoc] at S2' S4'
  rw [add_zero] at S5
  set A := f (v + Pi.single k s)
  set B := f (v + (d + Pi.single k s))
  set C := f (v + (d + Pi.single k s + (s * α) • blk p m α))
  set E := f (v + (d + s • blk q (m+1) β))
  set F := f (v + d)
  set G := f v
  have e : A - G = -(B - A) - (C - B) - (E - C) + (E - F) + (F - G) := by ring
  rw [e]
  have t : ‖-(B - A) - (C - B) - (E - C) + (E - F) + (F - G)‖ ≤
      ‖B - A‖ + ‖C - B‖ + ‖E - C‖ + ‖E - F‖ + ‖F - G‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_neg]
  have s1 : M / 2 / ((m:ℝ)+1) + 2 * M / (m+1) + 7/2*M/(m+1) + 2*M/(m+1) + M/2/(m+1)
      = 17/2 * M / (m+1) := by ring
  have s2 : 17/2 * M / ((m:ℝ)+1) ≤ 10 * M / (m+1) := by gcongr; norm_num
  linarith

lemma tail_const {X f v ρ M} (hρ : 0 < ρ) (hM : 0 ≤ M) (hH : Hol X f) (hS : SymmetricOn X f)
    (hB : Box X f v ρ M) {c : ℂ} (hv : Tendsto v atTop (𝓝 c)) {k : ℕ} (hk : v k = c) {s : ℂ}
    (hs : ‖s‖ ≤ ρ / 8) : f (v + Pi.single k s) = f v := by
  have h1 : Tendsto (fun m : ℕ => 10 * M / ((m:ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (10 * M)
    rw [mul_zero] at this
    exact this.congr fun m => mul_one_div _ _
  have h2 : ‖f (v + Pi.single k s) - f v‖ ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop 7] with m hm
    exact tail_est hρ hM hH hS hB hv hk hs m hm
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-! ### Independence of a coordinate, and its propagation -/

/-- Near `x`, the function `f` does not depend on the coordinate `k`. -/
def Ind (f : (ℕ → ℂ) → ℂ) (x : ℕ → ℂ) (k : ℕ) : Prop :=
  ∃ δ > 0, ∀ g : ℕ → ℂ, Fin' g → (∀ i, ‖g i‖ < δ) → ∀ s : ℂ, ‖s‖ < δ →
    f (x + g + Pi.single k s) = f (x + g)

lemma single_norm_le (k : ℕ) (s : ℂ) (i : ℕ) : ‖(Pi.single k s : ℕ → ℂ) i‖ ≤ ‖s‖ := by
  rw [Pi.single_apply]; split_ifs <;> simp

lemma ind_tail {X f x ρ M} (hρ : 0 < ρ) (hM : 0 ≤ M) (hH : Hol X f) (hS : SymmetricOn X f)
    (hB : Box X f x ρ M) {c : ℂ} (hx : Tendsto x atTop (𝓝 c)) {k : ℕ} (hk : ‖x k - c‖ < ρ / 32) :
    Ind f x k := by
  refine ⟨ρ / 32, by positivity, ?_⟩
  intro g hg hgb s hs
  set a := x k + g k - c with ha
  have han : ‖a‖ ≤ ρ / 16 := by
    have e : a = (x k - c) + g k := by rw [ha]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := hgb k; linarith
  set u := g + Pi.single k (-a) with hu
  have huf : Fin' u := fin_add hg (fin_single _ _)
  have hB' : Box X f (x + u) (3 * ρ / 4) M := hB.shift huf (a := ρ / 4) (by
    intro i
    refine (norm_add_le _ _).trans ?_
    have h1 := single_norm_le k (-a) i
    rw [norm_neg] at h1
    have := hgb i; linarith) (by linarith)
  have hv := tend_add hx huf
  have hvk : (x + u) k = c := by
    simp only [hu, Pi.add_apply, Pi.single_eq_same, ha]; ring
  have r1 := tail_const (by positivity) hM hH hS hB' hv hvk (s := a) (by linarith)
  have r2 := tail_const (by positivity) hM hH hS hB' hv hvk (s := a + s) (by
    refine (norm_add_le _ _).trans ?_; linarith)
  have e1 : x + u + Pi.single k a = x + g := by
    ext i; simp only [hu, Pi.add_apply, Pi.single_apply]; split_ifs <;> ring
  have e2 : x + u + Pi.single k (a + s) = x + g + Pi.single k s := by
    ext i; simp only [hu, Pi.add_apply, Pi.single_apply]; split_ifs <;> ring
  rw [e1] at r1; rw [e2] at r2
  rw [r1, r2]

lemma ind_near {f x k} (h : Ind f x k) : ∃ δ > 0, ∀ u : ℕ → ℂ, Fin' u → (∀ i, ‖u i‖ < δ) →
    Ind f (x + u) k := by
  obtain ⟨δ, hδ, H⟩ := h
  refine ⟨δ / 2, by positivity, fun u hu hub => ⟨δ / 2, by positivity, ?_⟩⟩
  intro g hg hgb s hs
  rw [add_assoc x u g]
  exact H (u + g) (fin_add hu hg) (fun i => (norm_add_le _ _).trans_lt (by
    have := hub i; have := hgb i; linarith)) s (by linarith)

lemma ind_back {X f y r M} (hr : 0 < r) (hH : Hol X f) (hB : Box X f y r M) {u : ℕ → ℂ}
    (hu : Fin' u) (hub : ∀ i, ‖u i‖ < r / 8) {k : ℕ} (h : Ind f (y + u) k) : Ind f y k := by
  obtain ⟨δ', hδ', H⟩ := h
  refine ⟨min (r / 4) δ', by positivity, ?_⟩
  intro g hg hgb s hs
  have hs1 : ‖s‖ < r / 4 := hs.trans_le (min_le_left _ _)
  have hs2 : ‖s‖ < δ' := hs.trans_le (min_le_right _ _)
  have hdf := fin_sub hg hu
  have hdb : ∀ i, ‖(g - u) i‖ ≤ 3 * r / 8 := by
    intro i
    refine (norm_sub_le _ _).trans ?_
    have := (hgb i).trans_le (min_le_left _ _)
    have := hub i; linarith
  have key : ∀ t : ℂ, ‖t‖ < r / 4 → ∀ z ∈ ball (0:ℂ) (3/2),
      (y + u + Pi.single k t) + z • (g - u) ∈ X := by
    intro t ht z hz
    rw [mem_ball_zero_iff] at hz
    have := (hB (u + Pi.single k t + z • (g - u))
      (fin_add (fin_add hu (fin_single _ _)) (fin_smul z hdf)) (by
        intro i
        calc _ ≤ ‖u i‖ + ‖(Pi.single k t : ℕ → ℂ) i‖ + ‖z‖ * ‖(g - u) i‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [Pi.smul_apply, smul_eq_mul, norm_mul]
              gcongr
              exact norm_add_le _ _
          _ ≤ r / 8 + r / 4 + 3 / 2 * (3 * r / 8) := by
              gcongr
              · exact (hub i).le
              · exact (single_norm_le k t i).trans ht.le
              · exact hdb i
          _ < r := by linarith)).1
    have e : y + u + Pi.single k t + z • (g - u) = y + (u + Pi.single k t + z • (g - u)) := by abel
    rw [e]; exact this
  have A : ∀ t : ℂ, ‖t‖ < r / 4 →
      AnalyticOnNhd ℂ (fun z : ℂ => f ((y + u + Pi.single k t) + z • (g - u))) (ball 0 (3/2)) := by
    intro t ht
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    exact (hH _ _ hdf z (key t ht z hz)).differentiableWithinAt
  have E : (fun z : ℂ => f ((y + u + Pi.single k s) + z • (g - u))) =ᶠ[𝓝 0]
      (fun z : ℂ => f ((y + u + Pi.single k 0) + z • (g - u))) := by
    have : ball (0:ℂ) (δ' / r) ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by positivity)
    filter_upwards [this] with z hz
    rw [mem_ball_zero_iff, lt_div_iff₀ hr] at hz
    have := H (z • (g - u)) (fin_smul z hdf) (by
      intro i
      calc _ = ‖z‖ * ‖(g - u) i‖ := by simp
        _ ≤ ‖z‖ * r := by gcongr; exact (hdb i).trans (by linarith)
        _ < δ' := hz) s hs2
    rw [Pi.single_zero, add_zero, ← this]
    congr 1; abel
  have := (A s hs1).eqOn_of_preconnected_of_eventuallyEq (A 0 (by simpa using hr))
    (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) E
    (show (1:ℂ) ∈ ball (0:ℂ) (3/2) by rw [mem_ball_zero_iff, norm_one]; norm_num)
  simp only [one_smul, Pi.single_zero, add_zero] at this
  have e1 : y + u + Pi.single k s + (g - u) = y + g + Pi.single k s := by abel
  have e2 : y + u + (g - u) = y + g := by abel
  rwa [e1, e2] at this

lemma ind_segment {X f D} (hO : LocallyBoxOpen X) (hA : AdmissiblyHolomorphic X f D)
    {y z : ℕ → ℂ} (h : SegmentStep X y z) {k : ℕ} (hy : Ind f y k) : Ind f z k := by
  obtain ⟨h, rfl, hseg⟩ := h
  have hH := hol_of hA
  have main : Ind f (y + ((0:ℝ):ℂ) • ⇑h) k ↔ Ind f (y + ((1:ℝ):ℂ) • ⇑h) k := by
    refine (isPreconnected_Icc (a := (0:ℝ)) (b := 1)).induction₂
      (fun a b => Ind f (y + (a:ℂ) • ⇑h) k ↔ Ind f (y + (b:ℂ) • ⇑h) k) ?_
      (fun _ _ _ _ _ _ p q => p.trans q) (fun _ _ _ _ p => p.symm) (by simp) (by simp)
    intro a ha
    obtain ⟨r, hr, M, hM, hB⟩ := exists_box hO hA (hseg a ha)
    have small : ∀ δ > 0, ∀ᶠ b : ℝ in 𝓝 a, ∀ i, ‖(((b - a : ℝ) : ℂ) • ⇑h) i‖ < δ := by
      intro δ hδ
      have hs := supNorm_nonneg h
      have : ball a (δ / (supNorm h + 1)) ∈ 𝓝 a := ball_mem_nhds _ (by positivity)
      filter_upwards [this] with b hb i
      rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hb
      calc _ = ‖b - a‖ * ‖h i‖ := by
            rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
        _ ≤ ‖b - a‖ * (supNorm h + 1) := by
            gcongr; exact (norm_le_supNorm h i).trans (by linarith)
        _ < δ := hb
    have e : ∀ b : ℝ, y + (b:ℂ) • ⇑h = y + (a:ℂ) • ⇑h + ((b - a : ℝ) : ℂ) • ⇑h := by
      intro b; ext i; simp; ring
    apply nhdsWithin_le_nhds
    by_cases hI : Ind f (y + (a:ℂ) • ⇑h) k
    · obtain ⟨δ, hδ, H⟩ := ind_near hI
      filter_upwards [small δ hδ] with b hb
      refine ⟨fun _ => ?_, fun _ => hI⟩
      rw [e b]
      exact H _ (fin_smul _ ⟨h, rfl⟩) hb
    · filter_upwards [small (r / 8) (by positivity)] with b hb
      refine ⟨fun h' => absurd h' hI, fun h' => ?_⟩
      rw [e b] at h'
      exact ind_back hr hH hB (fin_smul _ ⟨h, rfl⟩) hb h'
  have := main.1 (by simpa using hy)
  simpa using this

lemma ind_chain {X f D} (hO : LocallyBoxOpen X) (hA : AdmissiblyHolomorphic X f D)
    {y z : ℕ → ℂ} (h : Relation.ReflTransGen (SegmentStep X) y z) {k : ℕ} (hy : Ind f y k) :
    Ind f z k := by
  induction h with
  | refl => exact hy
  | tail _ h ih => exact ind_segment hO hA h ih

lemma swap_fin (j k : ℕ) : IsFinitePerm (Equiv.swap j k) := by
  refine (Set.toFinite {j, k}).subset ?_
  intro n hn
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

lemma fin_comp {g : ℕ → ℂ} (hg : Fin' g) (σ : Equiv.Perm ℕ) : Fin' (g ∘ σ) := by
  obtain ⟨h, rfl⟩ := hg
  exact ⟨h.equivMapDomain σ.symm, by ext n; simp⟩

/-- Transport of independence by a transposition. -/
lemma ind_swap {X f x ρ M} (hρ : 0 < ρ) (hS : SymmetricOn X f) (hB : Box X f x ρ M) {j k : ℕ}
    (h : Ind f x j) : Ind f (x ∘ Equiv.swap j k) k := by
  obtain ⟨δ, hδ, H⟩ := h
  refine ⟨min δ (ρ / 2), by positivity, ?_⟩
  intro g hg hgb s hs
  set σ := Equiv.swap j k with hσ
  have hg' := fin_comp hg σ
  have hs1 := hs.trans_le (min_le_left _ _)
  have hs2 := hs.trans_le (min_le_right _ _)
  have m1 := (hB (g ∘ σ + Pi.single j s) (fin_add hg' (fin_single _ _)) (by
    intro i
    refine (norm_add_le _ _).trans_lt ?_
    have := (hgb (σ i)).trans_le (min_le_right _ _)
    have := single_norm_le j s i
    simp only [Function.comp]
    linarith)).1
  have m2 := (hB (g ∘ σ) hg' (fun i => by
    have := (hgb (σ i)).trans_le (min_le_right _ _)
    simp only [Function.comp]; linarith)).1
  have r1 := hS _ m1 σ (swap_fin j k)
  have r2 := hS _ m2 σ (swap_fin j k)
  have r3 := H (g ∘ σ) hg' (fun i => (hgb (σ i)).trans_le (min_le_left _ _)) s hs1
  have e2 : (x + g ∘ σ) ∘ σ = x ∘ σ + g := by
    ext i; simp [hσ]
  have e1 : (x + (g ∘ σ + Pi.single j s)) ∘ σ = x ∘ σ + g + Pi.single k s := by
    ext i
    have : (Pi.single j s : ℕ → ℂ) (σ i) = (Pi.single k s : ℕ → ℂ) i := by
      rw [Pi.single_apply, Pi.single_apply]
      congr 1
      rw [hσ, Equiv.swap_apply_eq_iff]; simp
    simp [hσ] at this ⊢
    rw [this]; ring
  rw [e1] at r1; rw [e2] at r2
  rw [r1, r2, ← add_assoc, r3]

lemma ind_all {X f D} {c : ℂ} (hT : ∀ x ∈ X, Tendsto x atTop (𝓝 c)) (hO : LocallyBoxOpen X)
    (hP : PermInvariant X) (hC : ChainConnected X) (hA : AdmissiblyHolomorphic X f D)
    (hS : SymmetricOn X f) {x : ℕ → ℂ} (hx : x ∈ X) (k : ℕ) : Ind f x k := by
  obtain ⟨ρ, hρ, M, hM, hB⟩ := exists_box hO hA hx
  obtain ⟨j, hj⟩ := ((Metric.tendsto_atTop.1 (hT x hx)) (ρ / 32) (by positivity))
  have h1 := ind_tail hρ hM (hol_of hA) hS hB (hT x hx) (k := j) (by
    rw [← dist_eq_norm]; exact hj j le_rfl)
  have h2 := ind_swap hρ hS hB (k := k) h1
  exact ind_chain hO hA (hC _ (hP x hx _ (swap_fin j k)) x hx) h2

theorem part_one (c : ℂ) (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ)
    (D : (ℕ → ℂ) → (ℕ →₀ ℂ) →ₗ[ℂ] ℂ)
    (hT : ∀ x ∈ X, Tendsto x atTop (𝓝 c)) (hO : LocallyBoxOpen X)
    (hP : PermInvariant X) (hC : ChainConnected X) (hA : AdmissiblyHolomorphic X f D)
    (hS : SymmetricOn X f) :
    (∀ x ∈ X, ∀ h : ℕ →₀ ℂ, D x h = 0) ∧ (∀ x ∈ X, ∀ y ∈ X, f x = f y) := by
  have hD : ∀ x ∈ X, ∀ h : ℕ →₀ ℂ, D x h = 0 := by
    intro x hx h
    have h1 : ∀ k, D x (Finsupp.single k 1) = 0 := by
      intro k
      obtain ⟨δ, hδ, H⟩ := ind_all hT hO hP hC hA hS hx k
      have d1 := deriv_line hA x (Finsupp.single k 1) 0 (by simpa using hx)
      rw [zero_smul, add_zero] at d1
      have d2 : HasDerivAt (fun w : ℂ => f (x + w • ⇑(Finsupp.single k (1:ℂ)))) 0 0 := by
        refine (hasDerivAt_const (0:ℂ) (f x)).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds (0:ℂ) hδ] with w hw
        have := H 0 ⟨0, rfl⟩ (by simpa using hδ) w (by simpa using hw)
        rw [add_zero] at this
        rw [← this]
        congr 2
        ext i; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      exact d1.unique d2
    induction h using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | single k a =>
      have : Finsupp.single k a = a • Finsupp.single k (1:ℂ) := by simp
      rw [this, map_smul, h1, smul_zero]
  refine ⟨hD, ?_⟩
  intro x hx y hy
  have := hC x hx y hy
  clear hy
  induction this with
  | refl => rfl
  | @tail b z _ h ih =>
    rw [ih]
    obtain ⟨h, rfl, hseg⟩ := h
    have hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun t : ℝ => f (b + (t:ℂ) • ⇑h)) 0 t := by
      intro t ht
      have := (deriv_line hA b h t (hseg t ht)).comp_ofReal
      rwa [hD _ (hseg t ht)] at this
    have := constant_of_has_deriv_right_zero (f := fun t : ℝ => f (b + (t:ℂ) • ⇑h))
      (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (by simp)
    simpa using this.symm

end OMA.P_arxiv_2609_20196_c2

namespace OMA.P_arxiv_2609_20196_c2
open OMA.S_arxiv_2609_20196_c2

/-! ### The second part: a domain that is not chain-connected -/

/-- `x k` is close to `3` and the other coordinates are small. -/
def Wit (x : ℕ → ℂ) (k : ℕ) (r : ℝ) : Prop := ‖x k - 3‖ ≤ r ∧ ∀ j, j ≠ k → ‖x j‖ ≤ r

def Dom : Set (ℕ → ℂ) := {x | Tendsto x atTop (𝓝 0) ∧ ∃ k, ∃ r < 1, Wit x k r}

open Classical in
noncomputable def idx (x : ℕ → ℂ) : ℕ := if h : ∃ k, ‖x k - 3‖ < 1 then h.choose else 0

lemma wit_unique {x k r} (h : Wit x k r) (hr : r < 1) {i : ℕ} (hi : ‖x i - 3‖ < 1) : i = k := by
  by_contra hne
  have h1 := h.2 i hne
  have h2 : ‖(3:ℂ)‖ ≤ ‖x i‖ + ‖x i - 3‖ := by
    have := norm_sub_le (x i) (x i - 3)
    simpa using this
  have h3 : ‖(3:ℂ)‖ = 3 := by norm_num
  linarith

lemma idx_eq {x k r} (h : Wit x k r) (hr : r < 1) : idx x = k := by
  have hex : ∃ k, ‖x k - 3‖ < 1 := ⟨k, h.1.trans_lt hr⟩
  unfold idx
  rw [dif_pos hex]
  exact wit_unique h hr hex.choose_spec

lemma wit_add {x k r} (h : Wit x k r) (g : ℕ →₀ ℂ) : Wit (x + ⇑g) k (r + supNorm g) := by
  constructor
  · have e : (x + ⇑g) k - 3 = (x k - 3) + g k := by simp; ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h.1 (norm_le_supNorm g k))
  · intro j hj
    exact (norm_add_le _ _).trans (add_le_add (h.2 j hj) (norm_le_supNorm g j))

noncomputable def fex (x : ℕ → ℂ) : ℂ := x (idx x)

noncomputable def Dex (x : ℕ → ℂ) : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.lapply (idx x)

lemma fex_add {x k r} (h : Wit x k r) (g : ℕ →₀ ℂ) (hg : supNorm g < 1 - r) :
    fex (x + ⇑g) = x k + g k := by
  unfold fex
  rw [idx_eq (wit_add h g) (by linarith)]; rfl

lemma supNorm_zero' : supNorm 0 = 0 :=
  le_antisymm (supNorm_le fun n => by simp) (supNorm_nonneg _)

lemma wit_comp {x k r} (h : Wit x k r) (σ : Equiv.Perm ℕ) : Wit (x ∘ σ) (σ.symm k) r := by
  constructor
  · simpa using h.1
  · intro j hj
    exact h.2 (σ j) (fun e => hj (by rw [← e]; simp))

theorem part_two : ∃ (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) (D : (ℕ → ℂ) → (ℕ →₀ ℂ) →ₗ[ℂ] ℂ),
      (∀ x ∈ X, Tendsto x atTop (𝓝 0)) ∧
      LocallyBoxOpen X ∧ PermInvariant X ∧
      AdmissiblyHolomorphic X f D ∧ ContinuousDifferential X D ∧ SymmetricOn X f ∧
      ∃ x ∈ X, (∀ᶠ n in atTop, x n = 0) ∧ ∃ k, x k ≠ 0 ∧ D x (Finsupp.single k 1) ≠ 0 := by
  refine ⟨Dom, fex, Dex, fun x hx => hx.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, k, r, hr, h⟩
    exact ⟨1 - r, by linarith, fun g hg =>
      ⟨tend_add hx ⟨g, rfl⟩, k, r + supNorm g, by linarith, wit_add h g⟩⟩
  · rintro x ⟨hx, k, r, hr, h⟩ σ -
    exact ⟨hx.comp σ.injective.nat_tendsto_atTop, σ.symm k, r, hr, wit_comp h σ⟩
  · rintro x ⟨hx, k, r, hr, h⟩
    have hidx := idx_eq h hr
    have hfx : fex x = x k := by unfold fex; rw [hidx]
    refine ⟨?_, ⟨1, fun g => ?_⟩, fun η hη => ⟨1 - r, by linarith, fun g hg => ?_⟩⟩
    · intro i
      have h1 : ∀ᶠ e in 𝓝 (0:ℂ), fex (x + ⇑(Finsupp.single i e)) =
          x k + (if i = k then e else 0) := by
        filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < 1 - r by linarith)] with e he
        rw [mem_ball_zero_iff] at he
        rw [fex_add h, Finsupp.single_apply]
        refine lt_of_le_of_lt (supNorm_le fun n => ?_) he
        rw [Finsupp.single_apply]; split_ifs <;> simp
      filter_upwards [h1.eventually_nhds] with w hw
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hw
      split_ifs <;> fun_prop
    · rw [one_mul]; exact norm_le_supNorm g (idx x)
    · have : Dex x g = g k := by simp [Dex, hidx]
      rw [fex_add h g hg, hfx, this]
      have : x k + g k - x k - g k = 0 := by ring
      rw [this, norm_zero]
      exact mul_nonneg hη.le (supNorm_nonneg g)
  · rintro x ⟨hx, k, r, hr, h⟩ η hη
    refine ⟨(1 - r) / 2, by linarith, ?_⟩
    rintro y ⟨hy, k', r', hr', h'⟩ hxy g
    have e1 : k = k' := by
      apply wit_unique h' hr'
      have e : y k - 3 = (y k - x k) + (x k - 3) := by ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      have := hxy k; have := h.1; linarith
    have : Dex y = Dex x := by unfold Dex; rw [idx_eq h hr, idx_eq h' hr', e1]
    rw [this, sub_self, norm_zero]
    exact mul_nonneg hη.le (supNorm_nonneg g)
  · rintro x ⟨hx, k, r, hr, h⟩ σ -
    unfold fex
    rw [idx_eq h hr, idx_eq (wit_comp h σ) hr]; simp
  · have h : Wit (Pi.single 0 3) 0 0 := by
      constructor
      · simp
      · intro j hj; rw [Pi.single_apply, if_neg hj]; simp
    have hz : ∀ᶠ n in atTop, (Pi.single 0 3 : ℕ → ℂ) n = 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Pi.single_apply, if_neg hn.ne']
    refine ⟨Pi.single 0 3, ⟨tendsto_const_nhds.congr' (hz.mono fun n hn => hn.symm),
      0, 0, one_pos, h⟩, hz, 0, by simp, ?_⟩
    simp [Dex, idx_eq h one_pos]

end OMA.P_arxiv_2609_20196_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20196_c2.main :=
  ⟨OMA.P_arxiv_2609_20196_c2.part_one, OMA.P_arxiv_2609_20196_c2.part_two⟩
