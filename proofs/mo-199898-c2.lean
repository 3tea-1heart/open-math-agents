import OMAStatements.S_mo_199898_c2

open Filter Topology
open OMA.S_mo_199898_c2

namespace OMA.P_mo_199898_c2

/-- Coefficients: `c` at the powers `n^(k+1)` of a prime `n`, and `0` elsewhere. -/
noncomputable def coef (c : ℝ) (n m : ℕ) : ℝ :=
  open Classical in if n.Prime ∧ ∃ k : ℕ, m = n ^ (k + 1) then c else 0

lemma coef_nonneg {c : ℝ} (hc : 0 ≤ c) (n m : ℕ) : 0 ≤ coef c n m := by
  unfold coef; split_ifs <;> simp [hc]

lemma norm_x {p : ℕ} (hp : p.Prime) (s : ℂ) : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]; simp

lemma norm_x_lt {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_x hp]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

lemma term_pow (c : ℝ) {p : ℕ} (hp : p.Prime) (s : ℂ) (k : ℕ) :
    LSeries.term (fun m => (coef c p m : ℂ)) s (p ^ (k + 1)) = c * ((p : ℂ) ^ (-s)) ^ (k + 1) := by
  have h0 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have h1 : coef c p (p ^ (k + 1)) = c := by
    unfold coef; rw [if_pos ⟨hp, k, rfl⟩]
  rw [LSeries.term_of_ne_zero h0, h1, Complex.cpow_neg, inv_pow, div_eq_mul_inv]
  congr 2
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul]
  rw [← Complex.cpow_nat_mul]

lemma pow_inj {p : ℕ} (hp : p.Prime) : Function.Injective (fun k : ℕ => p ^ (k + 1)) := by
  intro a b h
  have := Nat.pow_right_injective hp.two_le h
  omega

lemma hasSum_prime (c : ℝ) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    LSeriesHasSum (fun m => (coef c p m : ℂ)) s
      (c * ((p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s)))) := by
  unfold LSeriesHasSum
  rw [← (pow_inj hp).hasSum_iff]
  · have h := ((hasSum_geometric_of_norm_lt_one (norm_x_lt hp hs)).mul_left
      ((p : ℂ) ^ (-s))).mul_left (c : ℂ)
    rw [← div_eq_mul_inv] at h
    have e : (LSeries.term (fun m => (coef c p m : ℂ)) s ∘ fun k : ℕ => p ^ (k + 1)) =
        fun i : ℕ => (c : ℂ) * ((p : ℂ) ^ (-s) * ((p : ℂ) ^ (-s)) ^ i) := by
      funext k
      simp only [Function.comp]
      rw [term_pow c hp]; ring
    rw [e]
    exact h
  · intro m hm
    by_cases h0 : m = 0
    · simp [h0]
    · rw [LSeries.term_of_ne_zero h0]
      have : coef c p m = 0 := by
        unfold coef; rw [if_neg]
        rintro ⟨-, k, rfl⟩
        exact hm ⟨k, rfl⟩
      simp [this]

lemma hasSum_nonprime (c : ℝ) {p : ℕ} (hp : ¬ p.Prime) (s : ℂ) :
    LSeriesHasSum (fun m => (coef c p m : ℂ)) s 0 := by
  have : (fun m => (coef c p m : ℂ)) = 0 := by
    funext m; simp [coef, hp]
  unfold LSeriesHasSum
  have h2 : LSeries.term (0 : ℕ → ℂ) s = fun _ => 0 := by
    funext m; simp [LSeries.term]
  rw [this, h2]
  exact hasSum_zero

lemma summ (c : ℝ) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun m => (coef c n m : ℂ)) s := by
  by_cases hp : n.Prime
  · exact (hasSum_prime c hp hs).LSeriesSummable
  · exact (hasSum_nonprime c hp s).LSeriesSummable

lemma re_pos_of_summ {s : ℝ} (h : LSeriesSummable (fun m => (coef 1 2 m : ℂ)) (s : ℂ)) :
    0 < s := by
  by_contra hs
  have h1 := (h.comp_injective (pow_inj Nat.prime_two)).tendsto_atTop_zero.norm
  rw [norm_zero] at h1
  have h2 := h1.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨k, hk⟩ := h2.exists
  simp only [Function.comp] at hk
  rw [term_pow 1 Nat.prime_two] at hk
  rw [norm_mul, norm_pow, norm_x Nat.prime_two] at hk
  have : (1:ℝ) ≤ ((2:ℕ) : ℝ) ^ (-(s:ℂ).re) :=
    Real.one_le_rpow (by norm_num) (by simp; linarith)
  have := one_le_pow₀ this (n := k + 1)
  simp at hk this
  linarith

lemma L_scale (c : ℝ) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun m => (coef c n m : ℂ)) s = c * LSeries (fun m => (coef 1 n m : ℂ)) s := by
  by_cases hp : n.Prime
  · rw [(hasSum_prime c hp hs).LSeries_eq, (hasSum_prime 1 hp hs).LSeries_eq]; simp
  · rw [(hasSum_nonprime c hp s).LSeries_eq, (hasSum_nonprime 1 hp s).LSeries_eq]; simp

lemma L_re_nonneg (n : ℕ) (s : ℝ) : 0 ≤ (LSeries (fun m => (coef 1 n m : ℂ)) s).re := by
  have h : ∀ m, LSeries.term (fun m => (coef 1 n m : ℂ)) s m =
      ((if m = 0 then 0 else coef 1 n m / (m:ℝ) ^ s : ℝ) : ℂ) := by
    intro m
    by_cases h0 : m = 0
    · simp [h0]
    · rw [LSeries.term_of_ne_zero h0, if_neg h0]
      push_cast
      rw [Complex.ofReal_cpow (by positivity)]
      simp
  unfold LSeries
  simp_rw [h]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  refine tsum_nonneg fun m => ?_
  split_ifs
  · exact le_rfl
  · have := coef_nonneg zero_le_one n m
    positivity

lemma equiv : Equivalent (coef 1) (coef (3/2)) := by
  refine ⟨3/2, by norm_num, fun s hs n => ?_⟩
  have h0 : 0 < s := re_pos_of_summ (hs 2).1
  have h1 := L_re_nonneg n s
  rw [L_scale (3/2) n (s := (s:ℂ)) (by simpa using h0), Complex.re_ofReal_mul]
  set L := (LSeries (fun m => (coef 1 n m : ℂ)) s).re
  constructor
  · have : (3/2 : ℝ) ^ (-1 - s) ≤ (3/2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at this
    nlinarith
  · have : (3/2 : ℝ) ^ (0:ℝ) ≤ (3/2 : ℝ) ^ (1 + s) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_zero] at this
    nlinarith

lemma one_sub_ne {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 := norm_x_lt hp hs
  rw [← sub_eq_zero.mp h] at h1
  simp at h1

lemma factor_f {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 + LSeries (fun m => (coef 1 p m : ℂ)) s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [(hasSum_prime 1 hp hs).LSeries_eq]
  have := one_sub_ne hp hs
  field_simp
  simp

lemma factor_nonprime (c : ℝ) {p : ℕ} (hp : ¬ p.Prime) (s : ℂ) :
    1 + LSeries (fun m => (coef c p m : ℂ)) s = 1 := by
  rw [(hasSum_nonprime c hp s).LSeries_eq, add_zero]

lemma hasProd_f {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun n => 1 + LSeries (fun m => (coef 1 n m : ℂ)) s) (riemannZeta s) := by
  have h := riemannZeta_eulerProduct_hasProd hs
  have h2 := (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime})
    (f := fun n : ℕ => (1 - (n : ℂ) ^ (-s))⁻¹) (a := riemannZeta s)).mp h
  convert h2 using 1
  funext n
  by_cases hp : n.Prime
  · rw [Set.mulIndicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp), factor_f hp (by linarith)]
  · rw [Set.mulIndicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hp), factor_nonprime 1 hp]

lemma mult_g {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun n => 1 + LSeries (fun m => (coef (3/2) n m : ℂ)) s) := by
  apply multipliable_one_add_of_summable
  have h1 : Summable (fun n : ℕ => 3 * (n : ℝ) ^ (-s.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 3
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h1
  by_cases hp : n.Prime
  · rw [(hasSum_prime (3/2) hp (by linarith)).LSeries_eq, norm_mul, norm_div, norm_x hp]
    have h2 : (n : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      calc (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)
        _ = 1 / n := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
    have h3 : 1 / 2 ≤ ‖1 - (n : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1:ℂ) ((n : ℂ) ^ (-s))
      rw [norm_one, norm_x hp] at this
      linarith
    have h4 : 0 ≤ (n : ℝ) ^ (-s.re) := by positivity
    have h5 : ‖((3/2 : ℝ) : ℂ)‖ = 3 / 2 := by
      rw [Complex.norm_real]; norm_num
    rw [h5]
    have h6 : (n : ℝ) ^ (-s.re) / ‖1 - (n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-s.re) / (1/2) :=
      div_le_div_of_nonneg_left h4 (by norm_num) h3
    linarith
  · rw [(hasSum_nonprime (3/2) hp s).LSeries_eq, norm_zero]
    positivity

lemma factor_real {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    r = (p : ℝ) ^ (-s) ∧
    ‖1 + LSeries (fun m => (coef 1 p m : ℂ)) (s : ℂ)‖ = (1 - r)⁻¹ ∧
    ‖1 + LSeries (fun m => (coef 1 p m : ℂ)) ((2 * s : ℝ) : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
    ‖1 + LSeries (fun m => (coef (3/2) p m : ℂ)) (s : ℂ)‖ = (1 + r / 2) / (1 - r) := by
  have hx : ∀ t : ℝ, (p : ℂ) ^ (-(t:ℂ)) = (((p : ℝ) ^ (-t) : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_cpow (by positivity)]; simp
  have hr1 : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hr0 : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hsq : (p : ℝ) ^ (-(2 * s)) = ((p : ℝ) ^ (-s)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  refine ⟨(p : ℝ) ^ (-s), hr0, hr1, rfl, ?_, ?_, ?_⟩
  · rw [factor_f hp (by simpa using hs), hx, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg]
    exact inv_nonneg.mpr (by linarith)
  · rw [factor_f hp (by rw [Complex.ofReal_re]; linarith), hx, hsq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg]
    exact inv_nonneg.mpr (by nlinarith)
  · rw [(hasSum_prime (3/2) hp (by simpa using hs)).LSeries_eq, hx]
    set r := (p : ℝ) ^ (-s)
    have : (1:ℂ) + ((3/2 : ℝ) : ℂ) * ((r : ℂ) / (1 - (r : ℂ))) =
        (((1 + r / 2) / (1 - r) : ℝ) : ℂ) := by
      have h1 : (1:ℝ) - r ≠ 0 := by linarith
      have : (1 + r / 2) / (1 - r) = 1 + 3/2 * (r / (1 - r)) := by field_simp; ring
      rw [this]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (by linarith) (by linarith)

lemma ineq {s : ℝ} (hs : 1 < s) :
    ‖product (coef (3/2)) s‖ ^ 2 ≤ ‖riemannZeta s‖ ^ 3 ∧
    ‖riemannZeta s‖ ^ 3 ≤ ‖product (coef (3/2)) s‖ ^ 2 * ‖riemannZeta ((2 * s : ℝ) : ℂ)‖ := by
  have hF := (hasProd_f (s := (s:ℂ)) (by simpa using hs)).norm
  have hF2 := (hasProd_f (s := ((2 * s : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)).norm
  have hG := (mult_g (s := (s:ℂ)) (by simpa using hs)).hasProd.norm
  unfold HasProd at hF hF2 hG
  constructor
  · refine le_of_tendsto_of_tendsto' (hG.pow 2) (hF.pow 3) fun S => ?_
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun n _ => ?_
    by_cases hp : n.Prime
    · obtain ⟨r, h0, h1, -, e1, -, e3⟩ := factor_real hp (s := s) (by linarith)
      have h2' : 0 < 1 - r := by linarith
      rw [e1, e3, div_pow, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 0 < (1 - r) ^ 2 := by positivity
      have h3 : (1 + r / 2) ^ 2 * (1 - r) ≤ 1 := by nlinarith [pow_pos h0 2, pow_pos h0 3]
      nlinarith
    · rw [factor_nonprime _ hp, factor_nonprime _ hp]; norm_num
  · refine le_of_tendsto_of_tendsto' (hF.pow 3) ((hG.pow 2).mul hF2) fun S => ?_
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun n _ => ?_
    by_cases hp : n.Prime
    · obtain ⟨r, h0, h1, -, e1, e2, e3⟩ := factor_real hp (s := s) (by linarith)
      rw [e1, e2, e3]
      have h2 : 0 < 1 - r := by linarith
      have h3 : 0 < 1 - r ^ 2 := by nlinarith
      have h4 : 1 - r ^ 2 ≤ (1 + r / 2) ^ 2 * (1 - r) := by
        nlinarith [pow_pos h0 2, pow_pos h0 3, mul_pos (pow_pos h0 2) h2]
      rw [div_pow, inv_pow, ← one_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have h5 : 0 < (1 - r) ^ 2 := by positivity
      nlinarith
    · rw [factor_nonprime _ hp, factor_nonprime _ hp, factor_nonprime _ hp]; norm_num

lemma sum_le_prod (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (S : Finset ℕ) :
    1 + ∑ n ∈ S, b n ≤ ∏ n ∈ S, (1 + b n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have := Finset.sum_nonneg (s := S) fun n _ => hb n
    nlinarith [hb a, mul_nonneg (hb a) this]

lemma not_mult :
    ¬ Multipliable (fun n => 1 + LSeries (fun m => (coef 1 n m : ℂ)) ((1:ℝ) : ℂ)) := by
  intro h
  have hP := h.hasProd.norm
  set P := ‖∏' n, (1 + LSeries (fun m => (coef 1 n m : ℂ)) ((1:ℝ) : ℂ))‖
  apply not_summable_one_div_on_primes
  set b : ℕ → ℝ := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n) with hbdef
  have hb : ∀ n, 0 ≤ b n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  have hle : ∀ n, 1 + b n ≤ ‖1 + LSeries (fun m => (coef 1 n m : ℂ)) ((1:ℝ) : ℂ)‖ := by
    intro n
    by_cases hp : n.Prime
    · obtain ⟨r, h0, h1, hr, e1, -, -⟩ := factor_real hp (s := 1) one_pos
      rw [e1, hbdef, Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp)]
      rw [Real.rpow_neg_one] at hr
      rw [one_div, ← hr, ← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    · rw [factor_nonprime _ hp, hbdef,
        Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hp)]
      norm_num
  refine summable_of_sum_le (c := P + 1) hb fun S => ?_
  unfold HasProd at hP
  have h1 := hP.eventually (gt_mem_nhds (show P < P + 1 by linarith))
  obtain ⟨T, hT, hST⟩ := (h1.and (eventually_ge_atTop S)).exists
  calc ∑ n ∈ S, b n ≤ ∑ n ∈ T, b n :=
        Finset.sum_le_sum_of_subset_of_nonneg hST fun n _ _ => hb n
    _ ≤ 1 + ∑ n ∈ T, b n := by linarith
    _ ≤ ∏ n ∈ T, (1 + b n) := sum_le_prod b hb T
    _ ≤ _ := Finset.prod_le_prod (fun n _ => by linarith [hb n]) fun n _ => hle n
    _ ≤ P + 1 := hT.le

lemma abscissa : IsGLB {α : ℝ | ProductConvergesOn (coef 1) α} 1 := by
  constructor
  · intro α hα
    by_contra hlt
    exact not_mult (hα ((1:ℝ) : ℂ) (by simpa using hlt)).2
  · intro β hβ
    refine hβ ?_
    intro s hs
    exact ⟨fun n => summ 1 n (by linarith), (hasProd_f hs).multipliable⟩

lemma mero_zeta (z : ℂ) : MeromorphicAt riemannZeta z := by
  have hd : ∀ w : ℂ, w ≠ 1 → AnalyticAt ℂ riemannZeta w := by
    intro w hw
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    exact differentiableAt_riemannZeta hu
  by_cases hz : z = 1
  · subst hz
    set W : ℂ → ℂ := Function.update (fun z => (z - 1) * riemannZeta z) 1 1 with hW
    have hWa : AnalyticAt ℂ W 1 := by
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have : W =ᶠ[𝓝 u] fun z => (z - 1) * riemannZeta z := by
          filter_upwards [isOpen_ne.mem_nhds hu] with v hv
          rw [hW, Function.update_of_ne hv]
        rw [this.differentiableAt_iff]
        exact ((differentiableAt_id.sub_const 1)).mul (differentiableAt_riemannZeta hu)
      · rw [hW, continuousAt_update_same]
        exact riemannZeta_residue_one
    have h1 : MeromorphicAt (fun z : ℂ => (z - 1)⁻¹ * W z) 1 := by
      have : AnalyticAt ℂ (fun z : ℂ => z - 1) 1 := by fun_prop
      exact this.meromorphicAt.inv.mul hWa.meromorphicAt
    refine h1.congr ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    rw [hW, Function.update_of_ne hu]
    field_simp
  · exact (hd z hz).meromorphicAt

lemma real_tendsto : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Continuous fun s : ℝ => (s : ℂ) := Complex.continuous_ofReal
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 1 := ne_of_gt hs
    simpa using this

lemma not_continues : ¬ ContinuesPast (coef (3/2)) 1 := by
  rintro ⟨δ, hδ, H, hH, hEq⟩
  have hH1 : MeromorphicAt H 1 := hH 1 (by simp [hδ])
  have hsub : MeromorphicAt (fun z : ℂ => z - 1) 1 := by
    have : AnalyticAt ℂ (fun z : ℂ => z - 1) 1 := by fun_prop
    exact this.meromorphicAt
  set W : ℂ → ℂ := (fun z : ℂ => z - 1) ^ 3 * H ^ 2 with hW
  have hWm : MeromorphicAt W 1 := (hsub.pow 3).mul (hH1.pow 2)
  have hord : meromorphicOrderAt W 1 = 3 + 2 * meromorphicOrderAt H 1 := by
    rw [hW, meromorphicOrderAt_mul (hsub.pow 3) (hH1.pow 2), meromorphicOrderAt_pow hsub,
      meromorphicOrderAt_pow hH1, meromorphicOrderAt_id_sub_const]
    norm_num
  -- the comparison function
  have hZ : Tendsto (fun s : ℝ => ‖((s:ℂ) - 1) * riemannZeta s‖ ^ 3) (𝓝[>] 1) (𝓝 1) := by
    have := ((riemannZeta_residue_one.comp real_tendsto).norm).pow 3
    simpa [Function.comp_def] using this
  have hz2 : Tendsto (fun s : ℝ => ‖riemannZeta ((2 * s : ℝ) : ℂ)‖) (𝓝[>] 1)
      (𝓝 ‖riemannZeta 2‖) := by
    have h1 : ContinuousAt riemannZeta 2 :=
      (differentiableAt_riemannZeta (by norm_num)).continuousAt
    have h2 : Tendsto (fun s : ℝ => ((2 * s : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 2) := by
      have : Continuous fun s : ℝ => ((2 * s : ℝ) : ℂ) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (h1.tendsto.comp h2).norm
  have hWn : ∀ s : ℝ, 1 < s → ‖W s‖ = ‖(s:ℂ) - 1‖ ^ 3 * ‖product (coef (3/2)) s‖ ^ 2 := by
    intro s hs
    simp only [hW, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
    rw [hEq s (by simpa using hs)]
  have hup : ∀ s : ℝ, 1 < s → ‖W s‖ ≤ ‖((s:ℂ) - 1) * riemannZeta s‖ ^ 3 := by
    intro s hs
    rw [hWn s hs, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (ineq hs).1 (by positivity)
  have hlo : ∀ s : ℝ, 1 < s → ‖((s:ℂ) - 1) * riemannZeta s‖ ^ 3 ≤
      ‖W s‖ * ‖riemannZeta ((2 * s : ℝ) : ℂ)‖ := by
    intro s hs
    rw [hWn s hs, norm_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ineq hs).2 (by positivity)
  rcases lt_trichotomy (meromorphicOrderAt W 1) 0 with h | h | h
  · have h1 := (tendsto_cobounded_iff_meromorphicOrderAt_neg hWm).mpr h
    have h2 := (tendsto_norm_cobounded_atTop.comp h1).comp real_tendsto
    have h3 := h2.eventually (eventually_ge_atTop (2:ℝ))
    have h4 := hZ.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
    obtain ⟨s, ⟨h5, h6⟩, h7⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
    have := hup s h7
    simp only [Function.comp] at h5
    linarith
  · rw [hord] at h
    cases hn : meromorphicOrderAt H 1 with
    | top => rw [hn] at h; simp at h
    | coe n =>
      rw [hn] at h
      have : (3 + 2 * n : ℤ) = 0 := WithTop.coe_injective h
      omega
  · have h1 := (tendsto_zero_iff_meromorphicOrderAt_pos hWm).mpr h
    have h2 := ((h1.comp real_tendsto).norm).mul hz2
    rw [norm_zero, zero_mul] at h2
    have h3 : (1:ℝ) ≤ 0 := by
      refine le_of_tendsto_of_tendsto hZ h2 ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hlo s hs
    linarith

end OMA.P_mo_199898_c2

open OMA.P_mo_199898_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199898_c2.main) := by
  intro h
  refine not_continues (h (coef 1) (coef (3/2)) (coef_nonneg (by norm_num))
    (coef_nonneg (by norm_num)) ⟨0, fun s hs n => ⟨summ _ n hs, summ _ n hs⟩⟩ equiv 1 abscissa ?_)
  refine ⟨1, one_pos, riemannZeta, fun z _ => mero_zeta z, fun s hs => ?_⟩
  exact (hasProd_f hs).tprod_eq.symm
