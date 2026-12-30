import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
## A sign counter with no gamma evaluations

Platt and Trudgian, Theorem 1 and §2 of https://arxiv.org/abs/2004.09765,
obtain the count by sampling the critical line. Here the numerical
input consists of local counts. Each window may use its own adaptive
grid. Only the sum of the counts has to meet the published total.

We prove the change of phase directly from Euler's product limit.
For z in the first quadrant put A(z) = Im (z log z - z).
Along a horizontal line A' is the decreasing function arg. Thus the
sum of arguments from z through z+n differs from A(z+n)-A(z) by
between zero and arg z. At the far end, A(z+n) - Im(z) log n tends
to zero. Centering the error interval gives the elementary phase
used below. Even at small heights the rotation error is at most
π/4 in the limit. The proof only needs the wider cone of angle π/3.

This removes both the gamma factor and its exponentially small
magnitude from the sampling task. A distinct, coarse counting input
controls the index weights. No one needs to locate a particular
numbered zero to check a window. Both inputs remain to be proved.
-/

open Filter Set Finset Complex
open scoped Topology Classical ComplexConjugate

/-- Finite sign counts for a unit rotation of ordinary zeta. Only
the prefix through M matters in each strictly increasing grid. -/
def H1 : Prop :=
  let G := fun t : ℝ =>
    let s := 1/2 + (t:ℂ)*Complex.I
    let z := s/2
    let v := z*Complex.log z-z-Complex.log z/2-(Real.log Real.pi : ℂ)*z
    (Complex.exp (v.im * Complex.I) * riemannZeta s).re
  ∃ (m : ℕ) (v : ℕ → ℝ) (c : ℕ → ℕ), 12 ≤ v 0 ∧ v m ≤ 3000175332800 ∧
    12363153437138 ≤ ∑ i ∈ Finset.range m, c i ∧
    ∀ i, i < m → ∃ (M : ℕ) (y : ℕ → ℝ), StrictMono y ∧ v i ≤ y 0 ∧ y M ≤ v (i+1) ∧
      c i ≤ ((Finset.range M).filter (fun j => G (y j) * G (y (j+1)) < 0)).card

/-- Upper bounds at 166 rational heights. Count distinct positive
critical-line ordinates, with no multiplicity or off-line information.
For example the first cutoff is 75/4 and allows two ordinates. -/
def H2 : Prop :=
  ∀ d p : ℕ, 4 ≤ d → d ≤ 7 → d * 2^p ≤ 12363153437138 →
    ∀ S : Finset ℝ, (∀ t ∈ S, 0 < t ∧
      2 * ((p:ℝ)+2) * t ≤ 15 * ((d:ℝ)+1) * 2^p ∧
      riemannZeta (1/2 + (t:ℂ)*Complex.I) = 0) → S.card + 2 ≤ d * 2^p

lemma imDeriv {f : ℂ → ℂ} {x : ℝ} {v : ℂ}
    (h : HasDerivAt f v (x : ℂ)) :
    HasDerivAt (fun t : ℝ => (f t).im) v.im x := by
  exact imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal

lemma dMain {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w => w * log w - w) (log z) z := by
  have zn : z ≠ 0 := by intro h; simp [h] at hz
  have h := ((hasDerivAt_id' z).mul (hasDerivAt_log (mem_slitPlane_iff.mpr (.inl hz)))).sub
    (hasDerivAt_id' z)
  simpa [mul_inv_cancel₀ zn, Pi.mul_def, Pi.sub_def] using! h

lemma dHorizontal {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => ((z+t) * log (z+t) - (z+t)).im) (z+x).arg x := by
  have hp : 0 < (z+x).re := by simpa using add_pos_of_pos_of_nonneg hz hx
  have e := (dMain hp).comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).const_add z)
  rw [mul_one] at e
  simpa only [Function.comp_apply, log_im] using imDeriv e

lemma dArgument {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => (z+t).arg) (-(z+x).im / normSq (z+x)) x := by
  have hp : 0 < (z+x).re := by simpa using add_pos_of_pos_of_nonneg hz hx
  have e := (hasDerivAt_log (mem_slitPlane_iff.mpr (.inl hp))).comp (x:ℂ)
    ((hasDerivAt_id' (x:ℂ)).const_add z)
  rw [mul_one] at e
  simpa only [Function.comp_apply, log_im, inv_im] using imDeriv e

lemma argMono {z : ℂ} (hz : 0 < z.re) (h : 0 ≤ z.im) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : (z+b).arg ≤ (z+a).arg := by
  rcases eq_or_lt_of_le hab with rfl|hlt
  · exact le_rfl
  obtain ⟨c, _, e⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => (z+t).arg)
    (fun t : ℝ => -(z+t).im / normSq (z+t)) hlt
    (fun x hx => (dArgument hz (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => dArgument hz (ha.trans hx.1.le))
  have n : -(z+c).im / normSq (z+c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by simpa using h)) (normSq_nonneg _)
  rw [e, div_le_iff₀ (sub_pos.mpr hlt), zero_mul, sub_nonpos] at n
  exact n

/-- The left and right rectangular sums bracket the integral of arg. -/
lemma sum_phase {z : ℂ} (hz : 0 < z.re) (h : 0 ≤ z.im) (n : ℕ) :
    let A := fun w : ℂ => (w * log w - w).im
    0 ≤ (∑ j ∈ range (n+1), (z+j).arg) - (A (z+n) - A z) ∧
      (∑ j ∈ range (n+1), (z+j).arg) - (A (z+n) - A z) ≤ z.arg := by
  let A := fun w : ℂ => (w * log w - w).im
  have aux : (z+n).arg ≤ (∑ j ∈ range (n+1), (z+j).arg) - (A (z+n) - A z) ∧
      (∑ j ∈ range (n+1), (z+j).arg) - (A (z+n) - A z) ≤ z.arg := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope
        (fun t : ℝ => A (z+t)) (fun t : ℝ => (z+t).arg)
        (show (n:ℝ) < ↑(n+1 : ℕ) by simp)
        (fun x hx => (dHorizontal hz ((Nat.cast_nonneg n).trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => dHorizontal hz ((Nat.cast_nonneg n).trans hx.1.le))
      have hi := argMono hz h (Nat.cast_nonneg n) hc.1.le
      have lo := argMono hz h ((Nat.cast_nonneg n).trans hc.1.le) hc.2.le
      rw [show (↑(n+1:ℕ):ℝ) - ↑n = 1 by push_cast;ring,div_one] at e
      simp only [ofReal_natCast] at e hi lo
      rw [sum_range_succ]
      constructor <;> linarith
  exact ⟨le_trans (arg_nonneg_iff.mpr (by simpa using h)) aux.1,aux.2⟩

/-- Evaluate the endpoint error by differentiating along the segment
from n to n+z. The logarithm now has argument tending to one. -/
lemma slopeApprox {z : ℂ} (hz : 0 < z.re) {n : ℝ} (hn : 0 < n) :
    ∃ c : ℝ, c ∈ Set.Ioo (0:ℝ) 1 ∧
     ((z+n)*log (z+n) - (z+n)).im - Real.log n * z.im =
        (log (1 + ↑c*z/n)*z).im := by
  let A := fun w : ℂ => (w * log w - w).im
  have d (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s : ℝ => A (n + (s:ℂ)*z)) (log (n + (t:ℂ)*z)*z).im t := by
    have hp : 0 < ((n:ℂ) + t*z).re := by
      simpa using add_pos_of_pos_of_nonneg hn (mul_nonneg ht hz.le)
    have e := (dMain hp).comp (t:ℂ) (((hasDerivAt_id' (t:ℂ)).mul_const z).const_add (n:ℂ))
    rw [one_mul] at e
    exact imDeriv e
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => A (n + (s:ℂ)*z)) (fun t : ℝ => (log (n + (t:ℂ)*z)*z).im)
    (show (0:ℝ) < 1 by norm_num)
    (fun x hx => (d x hx.1).continuousAt.continuousWithinAt) (fun x hx => d x hx.1.le)
  have hn' : (n:ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have split : (n:ℂ) + c*z = n * (1 + (c:ℂ)*z/n) := by field_simp
  have ne : 1 + (c:ℂ)*z/n ≠ 0 := by
    intro he
    rw [he,mul_zero] at split
    have pos : 0 < ((n:ℂ) + c*z).re := by
      simpa using add_pos_of_pos_of_nonneg hn (mul_nonneg hc.1.le hz.le)
    simp [split] at pos
  have an : A n = 0 := by simp [A,← ofReal_log hn.le]
  simp only [ofReal_one, ofReal_zero, one_mul,zero_mul, add_zero, an, sub_zero,div_one] at e
  rw [split,log_ofReal_mul hn ne,add_mul,add_im] at e
  refine ⟨c,hc,?_⟩
  change A (z+n) - Real.log n * z.im = _
  rw [add_comm z,← e]
  simp

lemma logTail {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => ((z+n)*log (z+n) - (z+n)).im - Real.log n * z.im)
      atTop (𝓝 0) := by
  have ex (n : ℕ) : ∃ c : ℝ, c ∈ Set.Ioo (0:ℝ) 1 ∧ (0 < n →
      ((z+n)*log (z+n) - (z+n)).im - Real.log n * z.im =
      (log (1 + ↑c*z/n)*z).im) := by
    by_cases hn : 0 < n
    · obtain ⟨c,hc,e⟩ := slopeApprox hz (show 0 < (n:ℝ) by positivity)
      exact ⟨c,hc,fun _ => by simpa using e⟩
    · exact ⟨1/2,by constructor <;> norm_num, fun x => (hn x).elim⟩
  choose c hc he using ex
  have o : Tendsto (fun n : ℕ => (c n : ℂ)*z/n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => ‖z‖/(n:ℝ))
    · intro n
      rw [norm_div, norm_natCast, norm_mul, norm_real, Real.norm_of_nonneg (hc n).1.le]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hc n).2.le)
        (Nat.cast_nonneg _)
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a : Tendsto (fun n : ℕ => 1 + (c n : ℂ)*z/n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℂ))).add o
  have b := (a.clog (mem_slitPlane_iff.mpr (.inl (by simp)))).mul
    (tendsto_const_nhds (x := z))
  have d := (continuous_im.tendsto _).comp b
  simp only [Function.comp_def, log_one, zero_mul, zero_im] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (he n hn).symm

lemma phaseExp {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 0 < n) :
    exp (-(z*log z-z-log z/2)) * GammaSeq z n =
    exp (-(z*log z-z-log z/2) + (Real.log n : ℂ)*z +
      (Real.log (n.factorial:ℝ):ℂ) - ∑ j ∈ range (n+1), log (z+j)) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfac : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hnon (j : ℕ) : z + j ≠ 0 := by
    have hp : 0 < (z+j).re := by simpa using add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg j)
    intro e
    simp [e] at hp
  rw [exp_sub,exp_add,exp_add,exp_sum,ofReal_log (Nat.cast_nonneg n),
      ofReal_log (Nat.cast_nonneg n.factorial),ofReal_natCast,ofReal_natCast,exp_log hfac,
      GammaSeq,cpow_def_of_ne_zero hn']
  simp only [exp_log (hnon _)]
  ring

lemma cone {v : ℂ} (hv : |v.im| ≤ Real.pi / 3) :
    ‖exp v‖ / 2 ≤ (exp v).re := by
  have d := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hv
  rw [Real.cos_pi_div_three, Real.cos_abs] at d
  rw [norm_exp, exp_re, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left d (Real.exp_pos _).le

/-- In Euler's limit the rotated gamma stays strictly in the right half-plane. -/
lemma gamma_cone {z : ℂ} (hz : 0 < z.re) (h : 0 ≤ z.im) :
    0 < (exp (-(z*log z-z-log z/2)) * Gamma z).re := by
  have l := (tendsto_const_nhds (x := exp (-(z*log z-z-log z/2)))).mul
    (GammaSeq_tendsto_Gamma z)
  have ne := mul_ne_zero (exp_ne_zero (-(z*log z-z-log z/2))) (Gamma_ne_zero_of_re_pos hz)
  apply lt_of_lt_of_le (half_pos (norm_pos_iff.mpr ne))
  apply le_of_tendsto_of_tendsto (l.norm.div_const 2) ((continuous_re.tendsto _).comp l)
  have ev := (logTail hz).eventually
    (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi/12 < 0)
      (by linarith [Real.pi_pos] : (0:ℝ) < Real.pi/12))
  filter_upwards [ev, eventually_gt_atTop 0] with n he hn
  simp only [Function.comp_apply, phaseExp hz hn]
  apply cone
  obtain ⟨lo,hi⟩ := sum_phase hz h n
  have p : z.arg < Real.pi/2 := arg_lt_pi_div_two_iff.mpr (.inl hz)
  simp only [sub_im,add_im,neg_im,div_ofNat_im,log_im,im_ofReal_mul,ofReal_im,im_sum]
  simp only [sub_im] at lo hi he
  rw [abs_le]
  constructor <;> linarith [he.1,he.2]

lemma phaseFactor {s : ℂ} (hs : 0 < s.re) (hi : 0 ≤ s.im) :
    let z := s/2
    let v := z*log z-z-log z/2-(Real.log Real.pi : ℂ)*z
    0 < (exp (-v) * Gammaℝ s).re := by
  dsimp only
  rw [Gammaℝ_def,cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'),
    ← ofReal_log Real.pi_pos.le, ← mul_assoc, ← exp_add]
  convert gamma_cone (z := s/2) (by simpa using half_pos hs)
    (by simpa using div_nonneg hi (by norm_num : (0:ℝ) ≤ 2)) using 4
  ring

lemma positiveRatio {g w : ℂ} {x : ℝ} (hg : 0 < g.re) (he : (x:ℂ) = w*g) :
    ∃ a : ℝ, 0 < a ∧ w.re = a*x := by
  have gn : g ≠ 0 := by intro h; simp [h] at hg
  refine ⟨g.re / normSq g, div_pos hg (normSq_pos.mpr gn), ?_⟩
  rw [show w = (x:ℂ)/g from (eq_div_iff gn).mpr he.symm, div_eq_mul_inv,re_ofReal_mul,inv_re]
  ring

/-- A real completed value and the rotated projection have the same sign,
including when both vanish. -/
lemma rotate {s : ℂ} (hs : 0 < s.re) (hi : 0 ≤ s.im)
    {x : ℝ} (he : (x:ℂ) = riemannZeta s * Gammaℝ s) :
    let z := s/2
    let v := z*log z-z-log z/2-(Real.log Real.pi : ℂ)*z
    ∃ a : ℝ, 0 < a ∧ (exp (v.im * I) * riemannZeta s).re = a*x := by
  let z := s/2
  let v := z*log z-z-log z/2-(Real.log Real.pi : ℂ)*z
  have ee : (x:ℂ) = (exp v * riemannZeta s) * (exp (-v) * Gammaℝ s) := by
    rw [he, mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero,one_mul]
  obtain ⟨a,ha,h⟩ := positiveRatio (phaseFactor hs hi) ee
  have ev : exp v = (Real.exp v.re : ℂ) * exp (v.im * I) := by
    rw [ofReal_exp, ← exp_add, re_add_im]
  rw [ev,mul_assoc,re_ofReal_mul] at h
  refine ⟨a / Real.exp v.re,div_pos ha (Real.exp_pos _),?_⟩
  rw [div_mul_eq_mul_div a,eq_div_iff (Real.exp_pos _).ne',mul_comm]
  exact h

/-- Pull endpoints inward, so even adjacent cells give disjoint brackets. -/
lemma shrink (F : ℝ → ℝ) (hf : Continuous F) {u v : ℝ}
    (huv : u < v) (hs : F u * F v < 0) :
    ∃ a b : ℚ, u < (a:ℝ) ∧ a < b ∧ (b:ℝ) < v ∧ F a * F b < 0 := by
  have g : Continuous (fun x : ℝ => F x * F v) := hf.mul continuous_const
  have h : {x : ℝ | F x * F v < 0} ∈ 𝓝 u :=
    g.continuousAt.eventually_lt continuousAt_const hs
  obtain ⟨δ,hδ,s⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn (lt_min huv (lt_add_of_pos_right u hδ))
  have sa : F a * F v < 0 := s (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ha)]
    linarith [(lt_min_iff.mp hb).2])
  have k : Continuous (fun x : ℝ => F a * F x) := continuous_const.mul hf
  have h' : {x : ℝ | F a * F x < 0} ∈ 𝓝 v :=
    k.continuousAt.eventually_lt continuousAt_const sa
  obtain ⟨ε,hε,s'⟩ := Metric.mem_nhds_iff.mp h'
  obtain ⟨b,ab,bv⟩ := exists_rat_btwn (max_lt (lt_min_iff.mp hb).1 (sub_lt_self v hε))
  exact ⟨a,b,ha,Rat.cast_lt.mp (max_lt_iff.mp ab).1,bv,s' (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr bv)]
    linarith [(max_lt_iff.mp ab).2])⟩

/-- Select the first N successful cells in grid order. -/
lemma extract {N M : ℕ} (F G : ℝ → ℝ) (hF : Continuous F)
    (hG : ∀ u : ℝ, 12 ≤ u → ∃ a : ℝ, 0 < a ∧ G u = a * F u)
    (y : ℕ → ℝ) (hy : StrictMono y) {u v : ℝ} (hu : 12 ≤ u) (h0 : u ≤ y 0)
    (hT : y M ≤ v)
    (hc : N ≤ ((range M).filter (fun j => G (y j) * G (y (j+1)) < 0)).card) :
    ∃ a b : ℕ → ℚ,
      (∀ i, i < N → u < (a i:ℝ) ∧ a i < b i ∧ (b i:ℝ) < v ∧
        F (a i) * F (b i) < 0) ∧
      ∀ i j, i < j → j < N → b i < a j := by
  let S := (range M).filter (fun j => G (y j) * G (y (j+1)) < 0)
  let k (i : ℕ) : ℕ := if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have km {i : ℕ} (hi : i < N) : k i ∈ S := by
    have l : i < S.card := lt_of_lt_of_le hi hc
    simp only [k,dif_pos l]
    exact orderEmbOfFin_mem _ _ _
  have ko {i j : ℕ} (h : i < j) (hj : j < N) : k i < k j := by
    have l : j < S.card := lt_of_lt_of_le hj hc
    simp only [k,dif_pos l, dif_pos (h.trans l)]
    exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,h.trans l⟩ : Fin S.card) < ⟨j,l⟩ from h)
  have base (i : ℕ) : 12 ≤ y i := (hu.trans h0).trans (hy.monotone (Nat.zero_le i))
  have ex (i : ℕ) : ∃ a b : ℚ, i < N → y (k i) < (a:ℝ) ∧ a < b ∧
      (b:ℝ) < y (k i + 1) ∧ F a * F b < 0 := by
    by_cases hi : i < N
    · have s := (Finset.mem_filter.mp (km hi)).2
      obtain ⟨a,ha,ea⟩ := hG _ (base (k i))
      obtain ⟨b,hb,eb⟩ := hG _ (base (k i + 1))
      rw [ea,eb,mul_mul_mul_comm] at s
      have fs := neg_of_mul_neg_right s (mul_pos ha hb).le
      obtain ⟨u,v,hu⟩ := shrink F hF (hy (Nat.lt_succ_self _)) fs
      exact ⟨u,v,fun _ => hu⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose a b h using ex
  refine ⟨a,b,?_,?_⟩
  · intro i hi
    obtain ⟨l,m,r,v⟩ := h i hi
    have d := mem_range.mp (mem_filter.mp (km hi)).1
    have bound := lt_of_lt_of_le r ((hy.monotone (show k i + 1 ≤ M from d)).trans hT)
    exact ⟨lt_of_le_of_lt (h0.trans (hy.monotone (Nat.zero_le _))) l,m,bound,v⟩
  · intro i j hij hj
    have a1 := (h i (hij.trans hj)).2.2.1
    have b1 := (h j hj).1
    exact Rat.cast_lt.mp (lt_of_lt_of_le a1 ((hy.monotone (ko hij hj)).trans b1.le))

/-- Concatenate the independent window results, allowing empty windows. -/
lemma windows (F G : ℝ → ℝ) (hF : Continuous F)
    (hG : ∀ u : ℝ, 12 ≤ u → ∃ a : ℝ, 0 < a ∧ G u = a * F u)
    (v : ℕ → ℝ) (c : ℕ → ℕ) (h0 : 12 ≤ v 0)
    (m : ℕ)
    (grid : ∀ i, i < m → ∃ (M : ℕ) (y : ℕ → ℝ), StrictMono y ∧ v i ≤ y 0 ∧ y M ≤ v (i+1) ∧
      c i ≤ ((range M).filter (fun j => G (y j) * G (y (j+1)) < 0)).card) :
    12 ≤ v m ∧ ∃ a b : ℕ → ℚ,
      (∀ i, i < ∑ j ∈ range m, c j → 12 ≤ (a i:ℝ) ∧ a i < b i ∧ (b i:ℝ) < v m ∧
        F (a i) * F (b i) < 0) ∧
      ∀ i j, i < j → j < ∑ k ∈ range m, c k → b i < a j := by
  induction m with
  | zero => exact ⟨h0,fun _ => 0,fun _ => 0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨hv,a,b,h,sep⟩ := ih (fun i hi => grid i (Nat.lt_succ_of_lt hi))
    obtain ⟨M,y,hy,u,w,n⟩ := grid m (Nat.lt_succ_self _)
    obtain ⟨a',b',h',sep'⟩ := extract F G hF hG y hy hv u w n
    have vm := (u.trans (hy.monotone (Nat.zero_le M))).trans w
    let N := ∑ j ∈ range m, c j
    simp only [sum_range_succ]
    refine ⟨hv.trans vm, fun i => if i < N then a i else a' (i-N),
      fun i => if i < N then b i else b' (i-N), ?_, ?_⟩
    · intro i hi
      change i < N + c m at hi
      by_cases e : i < N
      · simp only [if_pos e]
        obtain ⟨ha,hab,hb,hs⟩ := h i e
        exact ⟨ha,hab,lt_of_lt_of_le hb vm,hs⟩
      · simp only [if_neg e]
        obtain ⟨ha,hab,hb,hs⟩ := h' (i-N) (by omega)
        exact ⟨hv.trans ha.le,hab,hb,hs⟩
    · intro i j hij hj
      change j < N + c m at hj
      by_cases ej : j < N
      · simp only [if_pos ej, if_pos (hij.trans ej)]
        exact sep i j hij ej
      · simp only [if_neg ej]
        by_cases ei : i < N
        · rw [if_pos ei]
          exact Rat.cast_lt.mp (lt_trans (h i ei).2.2.1 (h' (j-N) (by omega)).1)
        · rw [if_neg ei]
          exact sep' _ _ (by omega) (by omega)

/-- Keep the first three binary digits of n. -/
lemma block (n : ℕ) (hn : 4 ≤ n) :
    ∃ d p : ℕ, 4 ≤ d ∧ d ≤ 7 ∧ d * 2^p ≤ n ∧ n < (d+1) * 2^p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 8
    · exact ⟨n,0,hn,by omega,by simp,by simp⟩
    obtain ⟨d,p,hd,hd',lo,hi⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨d,p+1,hd,hd',?_,?_⟩ <;> rw [pow_succ,← mul_assoc] <;> omega

/-- On each block log(n+1) is at least (p+2) log 2.
The common lower bound 12 covers the first three indices. -/
lemma growth (i : ℕ) {t : ℝ} (ht : 12 ≤ t)
    (hc : ∀ d p : ℕ, 4 ≤ d → d ≤ 7 → d * 2^p ≤ i+1 →
      15 * ((d:ℝ)+1) * 2^p ≤ 2 * ((p:ℝ)+2) * t) :
    5*((i:ℝ)+1) ≤ t * Real.log ((i:ℝ)+2) := by
  have hl : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht0 : 0 ≤ t := by linarith
  by_cases h : 4 ≤ i+1
  · obtain ⟨d,p,hd,hd',lo,hi⟩ := block (i+1) h
    have pl : (2:ℝ)^(p+2) ≤ (i:ℝ)+2 := by
      have e : (2:ℕ)^(p+2) ≤ i+2 := by
        rw [pow_add, mul_comm]
        exact (Nat.mul_le_mul_right _ hd).trans (by omega)
      exact_mod_cast e
    have l := Real.log_le_log (by positivity) pl
    rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at l
    have c : ((p:ℝ)+2) * (2/3) ≤ Real.log ((i:ℝ)+2) :=
      le_trans (mul_le_mul_of_nonneg_left hl (by positivity)) l
    have hi' : (i:ℝ)+1 < ((d:ℝ)+1)*2^p := by exact_mod_cast hi
    have h0 := hc d p hd hd' lo
    linarith [mul_le_mul_of_nonneg_left c ht0]
  have h3 : (1:ℝ) ≤ Real.log 3 := by
    have l := Real.log_le_log (show (0:ℝ) < 2^3 by norm_num)
      (show (2:ℝ)^3 ≤ 3^2 by norm_num)
    rw [Real.log_pow,Real.log_pow] at l
    norm_num at l
    linarith
  have h4 : (4:ℝ)/3 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have hi : i ≤ 2 := by omega
  interval_cases i
  · norm_num; nlinarith
  · norm_num; nlinarith
  · norm_num; nlinarith

/-- Each earlier bracket gives a distinct zero below the current left
endpoint. If this endpoint were too low, their number would violate
the coarse count for its block. -/
lemma weightCheck (h : H2) (a b : ℕ → ℚ)
    (g : ∀ i, i < 12363153437138 → 12 ≤ (a i:ℝ))
    (o : ∀ i j, i < j → j < 12363153437138 → b i < a j)
    (v : ∀ i, i < 12363153437138 → ∃ t ∈ Set.Icc (a i:ℝ) (b i:ℝ),
      riemannZeta (1/2 + (t:ℂ)*I) = 0)
    (i : ℕ) (hi : i < 12363153437138) :
    5*((i:ℝ)+1) ≤ (a i:ℝ) * Real.log ((i:ℝ)+2) := by
  apply growth i (g i hi)
  intro d p hd hd' hn
  by_contra! bad
  have ex (j : ℕ) : ∃ t : ℝ, j < i → t ∈ Set.Icc (a j:ℝ) (b j:ℝ) ∧
      riemannZeta (1/2 + (t:ℂ)*I) = 0 := by
    by_cases hj : j < i
    · obtain ⟨t,ht,w⟩ := v j (hj.trans hi)
      exact ⟨t,fun _ => ⟨ht,w⟩⟩
    · exact ⟨0,fun hn => (hj hn).elim⟩
  choose r hr using ex
  have inc {j k : ℕ} (hj : j < k) (hk : k < i) : r j < r k := by
    exact lt_of_le_of_lt (hr j (hj.trans hk)).1.2
      (lt_of_lt_of_le (Rat.cast_lt.mpr (o j k hj (hk.trans hi))) (hr k hk).1.1)
  have inj : Set.InjOn r (↑(range i) : Set ℕ) := by
    intro j hj k hk e
    rcases lt_trichotomy j k with u|u|u
    · exact ((inc u (mem_range.mp hk)).ne e).elim
    · exact u
    · exact ((inc u (mem_range.mp hj)).ne e.symm).elim
  have bound := h d p hd hd' (hn.trans hi) ((range i).image r) (by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have ji := mem_range.mp hj
    obtain ⟨⟨l,u⟩,w⟩ := hr j ji
    have lt : r j < (a i:ℝ) := lt_of_le_of_lt u (Rat.cast_lt.mpr (o j i ji hi))
    refine ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 12) ((g j (ji.trans hi)).trans l),?_,w⟩
    exact le_trans (mul_le_mul_of_nonneg_left lt.le (by positivity)) bad.le)
  rw [card_image_of_injOn inj,card_range] at bound
  omega

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro hgrid hc
  let F := fun t : ℝ => (completedRiemannZeta (1/2+(t:ℂ)*I)).re
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have u : Continuous (fun x : ℝ => (1/2 + (x:ℂ)*I)) := by fun_prop
    have e := OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.pt_ne t
    have ct := (differentiableAt_completedZeta e.1 e.2).continuousAt
    exact continuous_re.continuousAt.comp (ct.comp
      (f := fun x : ℝ => 1/2 + (x:ℂ)*I) (x := t) u.continuousAt)
  let G := fun t : ℝ =>
    let s := 1/2 + (t:ℂ)*I
    let z := s/2
    let v := z*log z-z-log z/2-(Real.log Real.pi : ℂ)*z
    (exp (v.im * I) * riemannZeta s).re
  have agree (u : ℝ) (hu : 12 ≤ u) : ∃ a : ℝ, 0 < a ∧ G u = a * F u := by
    have e := (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.real_value u).trans
      (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.comp u)
    exact rotate (by norm_num) (by simp; linarith) e
  obtain ⟨m,v,c,h0,hT,tot,grid⟩ := hgrid
  obtain ⟨_,a,b,H,sep⟩ := windows F G cf agree v c h0 m grid
  have g (i : ℕ) (hi : i < 12363153437138) := H i (hi.trans_le tot)
  have o (i j : ℕ) (hij : i < j) (hj : j < 12363153437138) :=
    sep i j hij (hj.trans_le tot)
  have zeros (i : ℕ) (hi : i < 12363153437138) :
      ∃ t ∈ Set.Icc (a i:ℝ) (b i:ℝ), riemannZeta (1/2 + (t:ℂ)*I) = 0 := by
    obtain ⟨_,ab,_,hs⟩ := g i hi
    obtain ⟨t,ht,w,_⟩ := OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.bracket (Rat.cast_lt.mpr ab) hs
    exact ⟨t,ht,w⟩
  refine ⟨a,b,?_,o⟩
  intro i hi
  obtain ⟨l,ab,r,hs⟩ := g i hi
  have le : (1:ℝ) ≤ a i := by linarith
  have ub := r.le.trans hT
  have gw := weightCheck hc a b (fun j hj => (g j hj).1) o zeros i hi
  exact ⟨by exact_mod_cast le,ab,by exact_mod_cast ub,gw,by simpa [F] using hs⟩

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
