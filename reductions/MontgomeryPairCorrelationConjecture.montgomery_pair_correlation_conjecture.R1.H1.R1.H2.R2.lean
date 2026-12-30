import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1
import Mathlib

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R1.H2.R2 of step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1_H2_R2

-- Two scalar tests on independent sequences of finite grids
--
-- C(T,x) counts [x,1] with the normalization in the parent. Write P=min(1,C)
-- and G(x)=∫[x,1] K. Compare the upper square sum of P and the lower
-- mixed sum of P,G separately with the square sum of G. Each comparison
-- allows n units of error on n² interior samples. Neither comparison
-- alone singles out the limiting profile (consider P=0 and P=1).
--
-- grid_bounds turns either sum estimate into an integral estimate with
-- error at most 2/n, even for step functions. Only after integrating do
-- we combine the two tests. The grids need never coincide. The resulting
-- squared distance tends to zero. If C(T,q) differs from G(q) by at least
-- 2h, with 2h ≤ min(q,1-q), this costs at least h³ in squared distance.
-- This uses the original count at q, including both endpoints. The bound
-- G(q) ≤ 1-q ensures that clipping cannot conceal such a discrepancy.
--
-- Conversely fixed_grid derives both tests at every fixed resolution
-- from the rational limits. Thus the two estimates together impose
-- no stronger asymptotic requirement. Both estimates remain open.
-- Count monotonicity and kernel integrals come from the first
-- reduction by @Cameron-Lyons. The interval family is due to @Oceanswave.

open Filter MeasureTheory
open MontgomeryPairCorrelationConjecture (zetaPairCorrelationCount guePairKernel)
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
  (zetaPairCorrelationCount_mono guePairKernel_intervalIntegrable
    gueIntegral_nonneg gueIntegral_le_sub)

/-- On arbitrarily fine grids the sum of squared capped counts
eventually has excess at most n (among n² samples). -/
def H1 : Prop :=
  RiemannHypothesis →
    let P := fun T x : ℝ => min 1 ((zetaPairCorrelationCount T x 1 : ℝ) /
      ((T / (2 * Real.pi)) * Real.log T))
    let G := fun x : ℝ => ∫ u in x..(1:ℝ), guePairKernel u
    ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∀ᶠ T : ℝ in atTop,
      let p := fun i : ℕ => ((i:ℝ)+1) / ((n:ℝ)^2+1)
      (∑ i ∈ Finset.range (n^2), P T (p i) * P T (p i)) ≤
        (∑ i ∈ Finset.range (n^2), G (p i) * G (p i)) + n

/-- On a possibly different sequence of grids, a single weighted sum
of capped counts has eventual shortfall at most n. -/
def H2 : Prop :=
  RiemannHypothesis →
    let P := fun T x : ℝ => min 1 ((zetaPairCorrelationCount T x 1 : ℝ) /
      ((T / (2 * Real.pi)) * Real.log T))
    let G := fun x : ℝ => ∫ u in x..(1:ℝ), guePairKernel u
    ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∀ᶠ T : ℝ in atTop,
      let p := fun i : ℕ => ((i:ℝ)+1) / ((n:ℝ)^2+1)
      (∑ i ∈ Finset.range (n^2), G (p i) * G (p i)) ≤
        (∑ i ∈ Finset.range (n^2), P T (p i) * G (p i)) + n

lemma product_ii {P Q : ℝ → ℝ}
    (hp : AntitoneOn P (Set.Icc 0 1)) (hq : AntitoneOn Q (Set.Icc 0 1))
    (p0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ P x) (q0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ Q x) :
    IntervalIntegrable (fun x => P x * Q x) volume 0 1 := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  intro x hx y hy hxy
  exact mul_le_mul (hp hx hy hxy) (hq hx hy hxy) (q0 _ hy) (p0 _ hx)

lemma energy_identity {P G : ℝ → ℝ}
    (hp : AntitoneOn P (Set.Icc 0 1)) (hg : AntitoneOn G (Set.Icc 0 1))
    (p0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ P x) (g0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ G x) :
    IntervalIntegrable (fun x => (P x - G x)^2) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, (P x - G x)^2) =
      (∫ x in (0:ℝ)..1, P x * P x) + (∫ x in (0:ℝ)..1, G x * G x) -
        2 * (∫ x in (0:ℝ)..1, P x * G x) := by
  have h₁ := product_ii hp hp p0 p0
  have h₂ := product_ii hg hg g0 g0
  have h₃ := (product_ii hp hg p0 g0).const_mul 2
  have heq : (fun x => (P x - G x)^2) =
      (fun x => P x * P x + G x * G x - 2 * (P x * G x)) := by
    funext x
    ring
  rw [heq]
  refine ⟨(h₁.add h₂).sub h₃, ?_⟩
  rw [intervalIntegral.integral_sub (h₁.add h₂) h₃,
      intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul]

lemma interval_cost {D : ℝ → ℝ} (hi : IntervalIntegrable D volume 0 1)
    (hn : ∀ x, 0 ≤ D x) {a b h : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hw : b-a = h)
    (hl : ∀ x ∈ Set.Icc a b, h^2 ≤ D x) :
    h^3 ≤ ∫ x in (0:ℝ)..1, D x := by
  have hi' : IntervalIntegrable D volume a b := hi.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha hb)
  calc
    _ = ∫ _x in a..b, h^2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hw]
      ring
    _ ≤ ∫ x in a..b, D x :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hi' hl
    _ ≤ _ := intervalIntegral.integral_mono_interval ha hab hb (Eventually.of_forall hn) hi

/-- A discrepancy in the original (unbounded) profile creates a whole
one-sided interval of discrepancies in the clipped profile. -/
lemma local_cost (C G : ℝ → ℝ) (hc : AntitoneOn C (Set.Icc 0 1))
    (hg : ∀ x y : ℝ, x ≤ y → G x - G y ≤ y - x)
    (hi : IntervalIntegrable (fun x => (min 1 (C x) - G x)^2) volume 0 1)
    {q h : ℝ} (hh : 0 < h) (hl : 2*h ≤ q) (hr : 2*h ≤ 1-q)
    (hgq : G q ≤ 1-q) (he : 2*h ≤ |C q - G q|) :
    h^3 ≤ ∫ x in (0:ℝ)..1, (min 1 (C x) - G x)^2 := by
  have hq : q ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  rcases le_abs.mp he with hu | hd
  · refine interval_cost hi (fun _ => sq_nonneg _) (a := q-h) (b := q)
        (by linarith) (by linarith) hq.2 (by ring) ?_
    intro x hx
    have hcx := hc (show x ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hx.1],hx.2.trans hq.2⟩) hq hx.2
    have hp : h + G x ≤ min 1 (C x) := by
      apply le_min <;> linarith [hg x q hx.2,hx.1]
    exact pow_le_pow_left₀ hh.le (by linarith : h ≤ min 1 (C x) - G x) _
  · refine interval_cost hi (fun _ => sq_nonneg _) (a := q) (b := q+h)
        hq.1 (by linarith) (by linarith) (by ring) ?_
    intro x hx
    have hcx := hc hq (show x ∈ Set.Icc (0:ℝ) 1 from
      ⟨hq.1.trans hx.1,by linarith [hx.2]⟩) hx.1
    have hp : h ≤ G x - min 1 (C x) := by
      linarith [hg q x hx.1,hx.2,min_le_right (1:ℝ) (C x)]
    rw [sub_sq_comm]
    exact pow_le_pow_left₀ hh.le hp _

/-- Two one-sided scalar estimates suffice. No uniformity in q or rate is needed. -/
lemma profile_limit (C : ℝ → ℝ → ℝ) (G : ℝ → ℝ)
    (hc : ∀ T, 1 < T → AntitoneOn (C T) (Set.Icc 0 1))
    (h0 : ∀ T, 1 < T → ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ C T x)
    (hg : ∀ x y : ℝ, x ≤ y → 0 ≤ G x - G y ∧ G x - G y ≤ y - x)
    (h1 : G 1 = 0)
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      (∫ x in (0:ℝ)..1, min 1 (C T x) * min 1 (C T x)) ≤
        (∫ x in (0:ℝ)..1, G x * G x) + ε)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      (∫ x in (0:ℝ)..1, G x * G x) ≤
        (∫ x in (0:ℝ)..1, min 1 (C T x) * G x) + ε)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Tendsto (fun T => C T q) atTop (nhds (G q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let h := min q (min (1-q) ε) / 2
  have hh : 0 < h := by
    have hx : 0 < 1-q := by linarith
    unfold h
    positivity
  have hu : 2*h ≤ q ∧ 2*h ≤ 1-q ∧ 2*h ≤ ε := by
    have : 2*h ≤ min q (min (1-q) ε) := by unfold h; linarith
    simpa only [le_min_iff] using this
  have he : 0 < h^3/4 := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), hA _ he, hB _ he] with T hT ha hb
  rw [Real.dist_eq]
  by_contra! hn
  let P := fun x => min 1 (C T x)
  have hp : AntitoneOn P (Set.Icc 0 1) := fun _ hx _ hy he' =>
    min_le_min le_rfl (hc T hT hx hy he')
  have hp0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ P x :=
    fun x hx => le_min zero_le_one (h0 _ hT x hx)
  have hg' : AntitoneOn G (Set.Icc 0 1) :=
    fun x _ y _ hxy => sub_nonneg.mp (hg x y hxy).1
  have hg0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ G x := by
    intro x hx
    simpa only [h1, sub_zero] using (hg x 1 hx.2).1
  have hgq : G q ≤ 1-q := by
    simpa only [h1, sub_zero] using (hg q 1 hq'.le).2
  obtain ⟨hi, heq⟩ := energy_identity hp hg' hp0 hg0
  have hs := local_cost (C T) G (hc T hT) (fun x y le => (hg x y le).2)
    hi hh hu.1 hu.2.1 hgq (hu.2.2.trans hn)
  unfold P at heq
  linarith [pow_pos hh 3]

/-- Lower and upper Darboux sums for any antitone profile taking values in [0,1].
Only interior samples are needed, so jumps at both endpoints are harmless. -/
lemma grid_bounds (F : ℝ → ℝ) (hf : AntitoneOn F (Set.Icc 0 1))
    (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, F x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    let S := ∑ i ∈ Finset.range k, F (((i:ℝ)+1) / ((k:ℝ)+1))
    S ≤ ((k:ℝ)+1) * (∫ x in (0:ℝ)..1, F x) ∧
      ((k:ℝ)+1) * (∫ x in (0:ℝ)..1, F x) ≤ S + 1 := by
  let m := (k:ℝ)+1
  let p := fun i : ℕ => (i:ℝ)/m
  have hm : 0 < m := by unfold m; positivity
  have h0 : p 0 = 0 := by simp [p]
  have h1 : p (k+1) = 1 := by simp [p,m,div_self (show (k:ℝ)+1 ≠ 0 by positivity)]
  have hp : Monotone p := fun i j h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hm.le
  have hi : IntervalIntegrable F volume 0 1 :=
    (show AntitoneOn F (Set.uIcc 0 1) by rwa [Set.uIcc_of_le zero_le_one]).intervalIntegrable
  have hmem (i : ℕ) (h : i ≤ k+1) : p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨h0 ▸ hp (Nat.zero_le i), h1 ▸ hp h⟩
  have hcell (i : ℕ) (hi' : i ≤ k) :
      F (p (i+1)) ≤ m * (∫ x in p i..p (i+1), F x) ∧
        m * (∫ x in p i..p (i+1), F x) ≤ F (p i) := by
    have ha := hmem i (by omega)
    have hb := hmem (i+1) (by omega)
    have hl := hp (Nat.le_succ i)
    have hj : IntervalIntegrable F volume (p i) (p (i+1)) := hi.mono_set (by
      rw [Set.uIcc_of_le hl, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc ha.1 hb.2)
    have c (u : ℝ) : m * (∫ _x in p i..p (i+1), u) = u := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      simp only [p,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    constructor
    · calc
        _ = m * (∫ _x in p i..p (i+1), F (p (i+1))) := (c _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hl intervalIntegrable_const hj
            (fun x hx => hf ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩ hb hx.2)) hm.le
    · calc
        _ ≤ m * (∫ _x in p i..p (i+1), F (p i)) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hl hj intervalIntegrable_const
              (fun x hx => hf ha ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩ hx.1)) hm.le
        _ = _ := c _
  have hsum (r : ℕ) (hr : r ≤ k+1) :
      let A := ∑ i ∈ Finset.range r, F (p (i+1))
      A ≤ m * (∫ x in (0:ℝ)..p r, F x) ∧
        m * (∫ x in (0:ℝ)..p r, F x) + F (p r) ≤ A + F 0 := by
    induction r with
    | zero => simp [h0]
    | succ r ih =>
      obtain ⟨hA,hB⟩ := ih (by omega)
      have ha := hmem r (by omega)
      have hb := hmem (r+1) hr
      have hl := hp (Nat.le_succ r)
      have hu : IntervalIntegrable F volume 0 (p r) := hi.mono_set (by
        rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl ha.2)
      have hv' : IntervalIntegrable F volume (p r) (p (r+1)) := hi.mono_set (by
        rw [Set.uIcc_of_le hl, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc ha.1 hb.2)
      obtain ⟨hC,hD⟩ := hcell r (by omega)
      dsimp only
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals hu hv', mul_add]
      constructor <;> linarith
  have h := hsum (k+1) le_rfl
  dsimp only at h ⊢
  rw [Finset.sum_range_succ,h1] at h
  have ha := (hv 0 ⟨le_rfl,zero_le_one⟩).2
  have hb := (hv 1 ⟨zero_le_one,le_rfl⟩).1
  simp only [p, m, Nat.cast_add, Nat.cast_one] at h
  constructor <;> linarith [h.1,h.2]

/-- The two applications may use disjoint sets of grid sizes. In both
directions the unnormalized allowance n becomes at most 2/n after integration. -/
lemma sparse_comparison (F H : ℝ → ℝ → ℝ)
    (hf : ∀ T, 1 < T → AntitoneOn (F T) (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, F T x ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ T, 1 < T → AntitoneOn (H T) (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, H T x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∀ᶠ T : ℝ in atTop,
      let p := fun i : ℕ => ((i:ℝ)+1) / ((n:ℝ)^2+1)
      (∑ i ∈ Finset.range (n^2), F T (p i)) ≤
        (∑ i ∈ Finset.range (n^2), H T (p i)) + n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (∫ x in (0:ℝ)..1, F T x) ≤ (∫ x in (0:ℝ)..1, H T x) + ε := by
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (2/ε)
  obtain ⟨n,hn,hs'⟩ := hs M
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : 2 < (n:ℝ)*ε := (div_lt_iff₀ hε).mp (hM.trans (Nat.cast_lt.mpr hn))
  have h3 : (n:ℝ)+1 ≤ ((n:ℝ)^2+1)*ε := by
    nlinarith [mul_le_mul_of_nonneg_left h2.le (show (0:ℝ) ≤ n by positivity)]
  filter_upwards [eventually_gt_atTop (1:ℝ), hs'] with T hT hsT
  have ha := (grid_bounds _ (hf T hT).1 (hf T hT).2 (n^2)).2
  have hb := (grid_bounds _ (hh T hT).1 (hh T hT).2 (n^2)).1
  simp only [Nat.cast_pow] at ha hb
  dsimp only at hsT
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2+1 by positivity)
  rw [mul_add]
  linarith only [ha,hb,h3,hsT]

lemma product_profile {P Q : ℝ → ℝ}
    (hp : AntitoneOn P (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, P x ∈ Set.Icc (0:ℝ) 1)
    (hq : AntitoneOn Q (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, Q x ∈ Set.Icc (0:ℝ) 1) :
    AntitoneOn (fun x => P x * Q x) (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, P x * Q x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · intro x hx y hy hxy
    exact mul_le_mul (hp.1 hx hy hxy) (hq.1 hx hy hxy) (hq.2 y hy).1 (hp.2 x hx).1
  · intro x hx
    obtain ⟨p0,p1⟩ := hp.2 x hx
    obtain ⟨q0,q1⟩ := hq.2 x hx
    exact ⟨mul_nonneg p0 q0, mul_le_one₀ p1 q0 q1⟩

/-- In the reverse direction, pointwise convergence at rational arguments
alone gives *both* comparisons for every fixed positive resolution. -/
lemma fixed_grid (C : ℝ → ℝ → ℝ) (G : ℝ → ℝ)
    (ht : ∀ q : ℚ, 0 < q → q < 1 →
      Tendsto (fun T => C T q) atTop (nhds (G q)))
    (hg : ∀ x ∈ Set.Icc (0:ℝ) 1, G x ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    ∀ᶠ T : ℝ in atTop,
      let p := fun i : ℕ => ((i:ℝ)+1) / ((n:ℝ)^2+1)
      let P := fun x => min 1 (C T x)
      (∑ i ∈ Finset.range (n^2), P (p i) * P (p i)) ≤
        (∑ i ∈ Finset.range (n^2), G (p i) * G (p i)) + n ∧
      (∑ i ∈ Finset.range (n^2), G (p i) * G (p i)) ≤
        (∑ i ∈ Finset.range (n^2), P (p i) * G (p i)) + n := by
  let p := fun i : ℕ => ((i:ℝ)+1) / ((n:ℝ)^2+1)
  let P := fun (T x : ℝ) => min 1 (C T x)
  have hlim (i : ℕ) (hi : i ∈ Finset.range (n^2)) :
      Tendsto (fun T => P T (p i)) atTop (nhds (G (p i))) := by
    let q := ((i:ℚ)+1) / ((n:ℚ)^2+1)
    have hq : 0 < q := by unfold q; positivity
    have hq' : q < 1 := by
      unfold q
      rw [div_lt_one (by positivity)]
      exact add_lt_add_left (by exact_mod_cast Finset.mem_range.mp hi) _
    have hp : (q : ℝ) = p i := by unfold q p; push_cast; rfl
    have hv := ht q hq hq'
    rw [hp] at hv
    have hb : G (p i) ≤ 1 := by
      apply hg
      rw [← hp]
      exact ⟨by exact_mod_cast hq.le,by exact_mod_cast hq'.le⟩
    have hs := (tendsto_const_nhds (x := (1:ℝ))).min hv
    rw [min_eq_right hb] at hs
    exact hs
  let I := ∑ i ∈ Finset.range (n^2), G (p i) * G (p i)
  have ha : Tendsto (fun T => ∑ i ∈ Finset.range (n^2), P T (p i) * P T (p i))
      atTop (nhds I) := by
    exact tendsto_finsetSum _ (fun i hi => (hlim i hi).mul (hlim i hi))
  have hb : Tendsto (fun T => ∑ i ∈ Finset.range (n^2), P T (p i) * G (p i))
      atTop (nhds I) := by
    exact tendsto_finsetSum _ (fun i hi => (hlim i hi).mul_const _)
  have hn' : 0 < (n:ℝ) := by positivity
  filter_upwards [ha.eventually_lt_const (show I < I+n by linarith),
    hb.eventually_const_lt (show I-n < I by linarith)] with T hu hl
  exact ⟨hu.le, sub_le_iff_le_add.mp hl.le⟩

theorem main : H1 → H2 → OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1.H2 := by
  intro ha hb hr q hq hq'
  let C := fun T x : ℝ => (zetaPairCorrelationCount T x 1 : ℝ) /
    ((T / (2 * Real.pi)) * Real.log T)
  let P := fun T x : ℝ => min 1 (C T x)
  let G := fun x : ℝ => ∫ u in x..(1:ℝ), guePairKernel u
  have hc (T : ℝ) (ht : 1 < T) : AntitoneOn (C T) (Set.Icc 0 1) := by
    intro x _ y _ hxy
    have hl := Real.log_pos ht
    have ht' : 0 < T := by linarith
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (zetaPairCorrelationCount_mono ht hxy le_rfl)) (by positivity)
  have hc0 (T : ℝ) (ht : 1 < T) : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ C T x := by
    intro x _
    have hl := Real.log_pos ht
    have ht' : 0 < T := by linarith
    unfold C
    positivity
  have hg (x y : ℝ) (hxy : x ≤ y) :
      0 ≤ G x - G y ∧ G x - G y ≤ y - x := by
    have he : G x - G y = ∫ u in x..y, guePairKernel u :=
      sub_eq_iff_eq_add.mpr (intervalIntegral.integral_add_adjacent_intervals
        (guePairKernel_intervalIntegrable x y) (guePairKernel_intervalIntegrable y 1)).symm
    rw [he]
    exact ⟨gueIntegral_nonneg hxy,gueIntegral_le_sub hxy⟩
  have hu : G 1 = 0 := by simp [G]
  have gp : AntitoneOn G (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, G x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨fun x _ y _ hxy => sub_nonneg.mp (hg x y hxy).1, ?_⟩
    intro x hx
    obtain ⟨hl,hr'⟩ := hg x 1 hx.2
    exact ⟨by linarith,by linarith [hx.1]⟩
  have pp (T : ℝ) (ht : 1 < T) : AntitoneOn (P T) (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, P T x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨fun _ hx _ hy hxy => min_le_min le_rfl (hc T ht hx hy hxy), ?_⟩
    exact fun x hx => ⟨le_min zero_le_one (hc0 T ht x hx),min_le_left _ _⟩
  have hs := sparse_comparison (fun T x => P T x * P T x) (fun _ x => G x * G x)
    (fun T ht => product_profile (pp T ht) (pp T ht))
    (fun _ _ => product_profile gp gp) (ha hr)
  have hm := sparse_comparison (fun _ x => G x * G x) (fun T x => P T x * G x)
    (fun _ _ => product_profile gp gp)
    (fun T ht => product_profile (pp T ht) gp) (hb hr)
  exact profile_limit C G hc hc0 hg hu hs hm (q:ℝ)
    (by exact_mod_cast hq) (by exact_mod_cast hq')

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1_H2_R2
