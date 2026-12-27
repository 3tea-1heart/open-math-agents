import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
## One-sided averaging on the logarithmic scale

The integer expression has a very large number of different quotients,
and Mertens values are needed even for the grouped sum. Here we replace
the grid evaluation by at most sixteen exponential sums, each sampled at
many points. In each octave the bandwidth is O(√n). The frequency data
can be shared across the octave. The numerical estimate remains substantial.

The first average is a difference of two values of the integrated explicit
formula. A ramp can increase by at most the width of the averaging window.
This is why only primes up to n are needed, including at jump points.
The next 49 averages multiply each mode by the same box transform at
each pass. The displacement costs at most 51hn/2 and high modes cost
at most nT/3^50 by the reciprocal square estimate, since Th = 6.

The remaining finite sum uses neither ψ nor the Möbius function.
For multiple evaluation compare Büthe, https://arxiv.org/abs/1511.02032,
§4. That paper uses a different weight. The 0.87 bound is a separate
numerical hypothesis specific to the weight used here.

Finally, we use the rounding estimate from PR 383720 with the original
log-factorial and hyperbola lemmas. We prove the lower error bound needed
here and allow for the floor in the integer square root.
-/

open Finset Real Chebyshev MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-- Uniform form of the integrated explicit formula on a compact interval.
Write R as a finite sum of ramps. The linear term and trivial zeros
are bounded from below using log (2π) < 2 and the sign of the latter.
Only a finite set extending a prescribed finite set is required. -/
def H1 : Prop :=
  let Z := fun z : ℂ => riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0
  ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ∀ U : Finset ℂ, (∀ z ∈ U, Z z) →
    ∃ S : Finset ℂ, U ⊆ S ∧ (∀ z ∈ S, Z z) ∧
      let R := fun y : ℝ => ∑ m ∈ Icc 0 N, Λ m * max (Real.log y - Real.log m) 0
      ∀ y v : ℝ, 2 ≤ y → y ≤ v → v ≤ N →
        v - y ≤ R v - R y + 2 * (Real.log v - Real.log y) + ε +
          ∑ z ∈ S, (((analyticOrderNatAt riemannZeta z : ℂ) / z^2) *
            ((v:ℂ)^z - (y:ℂ)^z)).re

/-- A coarse global reciprocal square bound. One can use the difference
of logarithmic derivatives of ξ at 1 and 0. -/
def H2 : Prop :=
  ∀ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) →
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z‖^2 ≤ 1

/-- One fixed exponential sum per octave. The coefficients, damping and
set of frequencies depend on k alone. Each evaluation point varies only
through the factor n^z. -/
def H3 : Prop :=
  ∀ k : ℕ, 21 ≤ k → k ≤ 36 →
    let B := (2:ℝ)^((k+25)/2)
    let h := 1 / (400*B)
    ∃ U : Finset ℂ,
      (∀ z : ℂ, z ∈ U ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧ ‖z‖ ≤ 2400*B) ∧
      ∀ j : ℕ, 8388608 ≤ j → j < 16777216 →
        let n := 2^k*j
        31000000000000 ≤ n → n ≤ 1000000000000000000 →
          ∑ z ∈ U, ((analyticOrderNatAt riemannZeta z : ℂ) / z * (n:ℂ)^z *
            ((1 - Complex.exp (-z * h)) / (z * h))^50).re ≤ 0.87 * Real.sqrt n

lemma box_integral (a z : ℂ) (hz : z ≠ 0) {h : ℝ} (hh : 0 < h) (u : ℝ) :
    (∫ t in (0:ℝ)..h, (a * Complex.exp (-z * ((u+t:ℝ):ℂ))).re) =
      h * (a * ((1 - Complex.exp (-z * h)) / (z * h)) * Complex.exp (-z * u)).re := by
  have hd (t : ℝ) :
      HasDerivAt (fun r : ℝ => a * Complex.exp (-z * ((u+r:ℝ):ℂ)) / -z)
        (a * Complex.exp (-z * ((u+t:ℝ):ℂ))) t := by
    have g := ((((hasDerivAt_id' t).const_add u).ofReal_comp.const_mul (-z)).cexp.const_mul a).div_const (-z)
    convert g using 1
    all_goals first | rfl | (simp; field_simp)
  have hi : IntegrableOn (fun t : ℝ => a * Complex.exp (-z * ((u+t:ℝ):ℂ))) (Set.Ioc 0 h) := by
    exact (show Continuous (fun t : ℝ => a * Complex.exp (-z * ((u+t:ℝ):ℂ))) by fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hh.le]
  refine (integral_re hi).trans ?_
  · rw [← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [← Complex.re_ofReal_mul]
    push_cast
    rw [mul_add,Complex.exp_add]
    rw [show ∀ w : ℂ, RCLike.re w = w.re from fun _ => rfl]
    congr 1
    have hz' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
    ring_nf


lemma avg_once {S : Finset ℂ} (hs : ∀ z ∈ S, z ≠ 0) (a : ℂ → ℂ)
    {h : ℝ} (hh : 0 < h) (c x u : ℝ)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) h, c ≤ x * (u+t) +
      ∑ z ∈ S, (a z * Complex.exp (-z * ((u+t:ℝ):ℂ))).re) :
    c ≤ x * (u+h/2) +
      ∑ z ∈ S, (a z * ((1 - Complex.exp (-z * h)) / (z * h)) * Complex.exp (-z * u)).re := by
  have hi (z : ℂ) (_ : z ∈ S) : IntervalIntegrable
      (fun t : ℝ => (a z * Complex.exp (-z * ((u+t:ℝ):ℂ))).re) volume 0 h := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi' : IntervalIntegrable
      (fun t : ℝ => ∑ z ∈ S, (a z * Complex.exp (-z * ((u+t:ℝ):ℂ))).re) volume 0 h := by
    apply Continuous.intervalIntegrable; fun_prop
  have hm := intervalIntegral.integral_mono_on hh.le (intervalIntegrable_const (c:=c))
    ((show Continuous (fun t : ℝ => x * (u+t)) by fun_prop).intervalIntegrable 0 h |>.add hi') hb
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) hi', intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; exact continuous_id),intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,integral_id] at hm
  rw [Finset.sum_congr rfl (fun z hz => box_integral (a z) z (hs z hz) hh u), ← Finset.mul_sum] at hm
  apply le_of_mul_le_mul_left _ hh
  linarith

lemma many_boxes {S : Finset ℂ} (hs : ∀ z ∈ S, z ≠ 0) (a : ℂ → ℂ)
    {h : ℝ} (hh : 0 < h) (c x : ℝ) (r : ℕ)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) (r*h), c ≤ x * t +
      ∑ z ∈ S, (a z * Complex.exp (-z * t)).re) :
    c ≤ x * (r*h/2) +
      ∑ z ∈ S, (a z * ((1 - Complex.exp (-z * h)) / (z * h))^r).re := by
  induction r generalizing c a with
  | zero => simpa using hb 0 (by simp)
  | succ r ih =>
    let b := fun z : ℂ => (1 - Complex.exp (-z * h)) / (z * h)
    have hi : c - x * h / 2 ≤ x * (r*h/2) + ∑ z ∈ S, (a z * b z * b z ^ r).re := by
      apply ih (fun z => a z * b z)
      intro u hu
      have hm := avg_once hs a hh c x u (fun t ht => hb (u+t) (by
        rw [Set.mem_Icc]; push_cast; constructor <;> linarith [hu.1,hu.2,ht.1,ht.2]))
      unfold b
      linarith
    simp only [pow_succ', ← mul_assoc]
    push_cast
    unfold b at hi
    linarith

lemma ramps (N : ℕ) {v y : ℝ} (hy : 0 < y) (h : y ≤ v) :
    let R := fun w : ℝ => ∑ m ∈ Icc 0 N, Λ m * max (Real.log w - Real.log m) 0
    R v - R y ≤ (Real.log v - Real.log y) * psi N := by
  dsimp only
  rw [psi_eq_sum_Icc,Nat.floor_natCast,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro m _
  rw [← mul_sub,mul_comm (Real.log v - Real.log y)]
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  have ht := Real.log_le_log hy h
  have he := le_max_left (Real.log y - Real.log m) 0
  have hp := le_max_right (Real.log y - Real.log m) 0
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

lemma power_rule {x : ℝ} (hx : 0 < x) (t : ℝ) (z : ℂ) :
    ((↑(x * Real.exp (-t)):ℂ)^z) = (x:ℂ)^z * Complex.exp (-z * t) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hx.le,
    Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp]
  push_cast
  ring_nf

lemma log_shift (z : ℂ) (hz : z ≠ 0) (x t h : ℝ) (hx : 0 < x) (hh : 0 < h) :
    (((analyticOrderNatAt riemannZeta z : ℂ) / z^2) *
      ((↑(x * Real.exp (-t)):ℂ)^z - (↑(x * Real.exp (-(t+h))):ℂ)^z)).re =
    h * ((analyticOrderNatAt riemannZeta z : ℂ) / z * (x:ℂ)^z *
      ((1 - Complex.exp (-z * h)) / (z * h)) * Complex.exp (-z * t)).re := by
  rw [power_rule hx,power_rule hx,← Complex.re_ofReal_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  congr 1
  field_simp

lemma xy_est {x h t : ℝ} (hx : 31000000000000 ≤ x)
    (hh : 0 < h) (hm : h ≤ 1/400) (ht : t ∈ Set.Icc 0 (49*h)) :
    let y := x * Real.exp (-(t+h))
    let v := x * Real.exp (-t)
    2 ≤ y ∧ y ≤ v ∧ v ≤ x ∧ h * (x - x * (t+h)) ≤ v-y := by
  have hx0 : 0 < x := by linarith
  have hb : x * (1-(t+h)) ≤ x * Real.exp (-(t+h)) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t+h))]) hx0.le
  have e : x * Real.exp (-(t+h)) * (h+1) ≤ x * Real.exp (-t) := by
    rw [show -t = -(t+h)+h by ring,Real.exp_add,←mul_assoc]
    gcongr
    exact Real.add_one_le_exp h
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [ht.2]
  · nlinarith [Real.exp_pos (-(t+h)),mul_pos hx0 (Real.exp_pos (-(t+h))),
      mul_pos (mul_pos hx0 (Real.exp_pos (-(t+h)))) hh]
  · apply mul_le_of_le_one_right hx0.le
    exact Real.exp_le_one_iff.mpr (by linarith [ht.1])
  · linarith [mul_le_mul_of_nonneg_left hb hh.le]

lemma averaged (hf : H1) (N : ℕ) (hx : 31000000000000 ≤ (N:ℝ))
    {h : ℝ} (hh : 0 < h) (hm : h ≤ 1/400) (U : Finset ℂ)
    (hu : ∀ z ∈ U, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) :
    ∃ S : Finset ℂ, U ⊆ S ∧ (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧
      (N : ℝ) - psi N ≤ 3 + 51*N*h/2 +
        ∑ z ∈ S, ((analyticOrderNatAt riemannZeta z : ℂ) / z * (N:ℂ)^z *
          ((1 - Complex.exp (-z * h)) / (z * h))^50).re := by
  have hN : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith)
  obtain ⟨S,hs,hz,hf'⟩ := hf N hN h hh U hu
  refine ⟨S,hs,hz,?_⟩
  let a := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℂ) / z * (N:ℂ)^z
  let b := fun z : ℂ => (1 - Complex.exp (-z * h)) / (z * h)
  have nz : ∀ z ∈ S, z ≠ 0 := by
    intro z hhz e
    exact (hz z hhz).2.2.2 (by rw [e];rfl)
  have hx0 : 0 < (N:ℝ) := by linarith
  have start : ∀ t ∈ Set.Icc (0:ℝ) ((49:ℕ)*h), (N:ℝ) - psi N - 3 - N*h ≤
      N * t + ∑ z ∈ S, (a z * b z * Complex.exp (-z * t)).re := by
    intro t ht
    obtain ⟨hy,hv,hu',hl⟩ := xy_est hx hh hm (show t ∈ Set.Icc 0 (49*h) by simpa using ht)
    have hi := hf' _ _ hy hv hu'
    have hL : Real.log (N * Real.exp (-t)) - Real.log (N * Real.exp (-(t+h))) = h := by
      rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_mul hx0.ne' (Real.exp_pos _).ne',
        Real.log_exp,Real.log_exp]
      ring
    have hr := ramps N (by linarith : 0 < (N:ℝ) * Real.exp (-(t+h))) hv
    dsimp only at hi hr
    rw [hL] at hi hr
    have hw := fun z (w : z ∈ S) => log_shift z (nz z w) N t h hx0 hh
    rw [sum_congr rfl hw, ← mul_sum] at hi
    push_cast at hi
    unfold a b
    apply le_of_mul_le_mul_left _ hh
    linarith
  have he := many_boxes nz (fun z => a z * b z) hh _ _ 49 start
  norm_num only [Nat.cast_ofNat] at he
  have e (z : ℂ) : a z * b z * b z ^ 49 = a z * b z ^ 50 := by
    rw [mul_assoc,← pow_succ']
  change _ ≤ _ + ∑ z ∈ S, (a z * b z * b z ^ 49).re at he
  simp_rw [e] at he
  unfold a b at he
  linarith

lemma box_decay {z : ℂ} {h T : ℝ} (ht : 0 < T) (hh : 0 < h)
    (he : T*h = 6) (hz : T ≤ ‖z‖) (hp : 0 < z.re) :
    ‖z‖ * ‖(1 - Complex.exp (-z * h)) / (z * h)‖^50 ≤ T / 3^50 := by
  have hn : ‖Complex.exp (-z * h)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_mul_ofReal,Complex.neg_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hh.le
  have hn' : ‖1 - Complex.exp (-z * h)‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) (Complex.exp (-z * h))
    rw [norm_one] at this
    linarith
  let b := ‖(1 - Complex.exp (-z * h)) / (z * h)‖
  have hx : 0 < ‖z‖ := ht.trans_le hz
  have h0 : 0 ≤ b := norm_nonneg _
  have h1 : ‖z‖ * b ≤ T/3 := by
    unfold b
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hn' hx.le,congrArg (fun y => ‖z‖*y) he]
  have h2 : b ≤ 1/3 := by nlinarith
  calc
    ‖z‖ * b^50 = (‖z‖ * b) * b^49 := by rw [mul_assoc,← pow_succ']
    _ ≤ (T/3) * ((1:ℝ)/3)^49 := mul_le_mul h1 (pow_le_pow_left₀ h0 h2 _) (by positivity) (by positivity)
    _ = T / 3^50 := by ring

lemma tail_mode {z : ℂ} {h T x : ℝ} (ht : 0 < T) (hh : 0 < h) (hx : 1 ≤ x)
    (he : T*h = 6) (hz : T ≤ ‖z‖) (hp : 0 < z.re) (hm : z.re < 1) (m : ℕ) :
    ((m:ℂ) / z * (x:ℂ)^z * ((1 - Complex.exp (-z * h)) / (z * h))^50).re ≤
      (m / ‖z‖^2) * (x * (T / 3^50)) := by
  have hz0 : 0 < ‖z‖ := ht.trans_le hz
  have hx0 : 0 < x := by linarith
  apply le_trans (Complex.re_le_norm _)
  rw [norm_mul,norm_pow,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have h1 : x^z.re ≤ x := (Real.rpow_le_rpow_of_exponent_le hx hm.le).trans_eq (Real.rpow_one x)
  calc
    _ = (m / ‖z‖^2) * (x^z.re * (‖z‖ * ‖(1 - Complex.exp (-z * h)) / (z * h)‖^50)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h1 (box_decay ht hh he hz hp)
      (by positivity) hx0.le) (by positivity)

lemma tail_sum (hc : H2) {S U : Finset ℂ} {h T x : ℝ}
    (ht : 0 < T) (hh : 0 < h) (hx : 1 ≤ x) (he : T*h = 6)
    (hu : ∀ z : ℂ, z ∈ U ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧ ‖z‖ ≤ T)
    (hs : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) (hi : U ⊆ S) :
    let F := fun z : ℂ => ((analyticOrderNatAt riemannZeta z : ℂ) / z * (x:ℂ)^z *
        ((1 - Complex.exp (-z * h)) / (z * h))^50).re
    ∑ z ∈ S, F z ≤ (∑ z ∈ U, F z) + x * (T / 3^50) := by
  intro F
  rw [← sum_sdiff hi,add_comm]
  apply add_le_add_right
  have c := hc (S \ U) (fun z hz => hs z (mem_sdiff.mp hz).1)
  have e := mul_le_mul_of_nonneg_right c (show 0 ≤ x * (T / 3^50) by positivity)
  rw [one_mul,sum_mul] at e
  apply le_trans _ e
  apply sum_le_sum
  intro z hz
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
  have hv := hs z h1
  have hb : T ≤ ‖z‖ := le_of_not_ge fun h => h2 ((hu z).mpr ⟨hv,h⟩)
  exact tail_mode ht hh hx he hb hv.2.1 hv.2.2.1 _

lemma octave {k j : ℕ} (hk : k ≤ 36) (hj : j < 16777216) :
    let B := (2:ℝ)^((k+25)/2)
    Real.sqrt ((2^k*j:ℕ):ℝ) ≤ B ∧ B ≤ 1100000000 ∧ 1 ≤ B := by
  have hi : 2^k*j ≤ (2^((k+25)/2):ℕ)^2 := calc
    2^k*j ≤ 2^k*2^24 := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [← pow_add,← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu : (2:ℝ)^((k+25)/2) ≤ 2^30 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hi⟩, by norm_num at hu; linarith,
    one_le_pow₀ (by norm_num)⟩

lemma numeric {x B : ℝ} (hl : 31000000000000 ≤ x) (hu : x ≤ 1000000000000000000)
    (hb : Real.sqrt x ≤ B) (hb' : B ≤ 1100000000) :
    3 + 51*x*(1/(400*B))/2 + (0.87 * Real.sqrt x + x * (2400*B / 3^50)) ≤
      0.938 * Real.sqrt x := by
  have hx : 0 < x := by linarith
  have hr := Real.sqrt_pos.mpr hx
  have hb0 := lt_of_lt_of_le hr hb
  have hr1 : 5000000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hr2 : Real.sqrt x ≤ 1000000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h1 : x ≤ B * Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx.le,mul_le_mul_of_nonneg_right hb hr.le]
  have h2 : 51*x*(1/(400*B))/2 ≤ (51/800) * Real.sqrt x := by
    field_simp
    linarith
  have h3 : x * (2400*B / 3^50) ≤ (4/1000) * Real.sqrt x := by
    have e := mul_le_mul_of_nonneg_left hb' hx.le
    have v : x ≤ 1000000000 * Real.sqrt x := by
      nlinarith [Real.sq_sqrt hx.le,mul_le_mul_of_nonneg_right hr2 hr.le]
    linarith
  linarith

lemma psi_bound (hf : H1) (hc : H2) (hg : H3) {k j : ℕ}
    (hk : 21 ≤ k) (hk' : k ≤ 36) (hj : 8388608 ≤ j) (hj' : j < 16777216)
    (hl : 31000000000000 ≤ 2^k*j) (hu : 2^k*j ≤ 1000000000000000000) :
    (↑(2^k*j:ℕ):ℝ) - psi (2^k*j:ℕ) ≤ 0.938 * Real.sqrt (2^k*j:ℕ) := by
  let N := 2^k*j
  let B := (2:ℝ)^((k+25)/2)
  let h := 1 / (400*B)
  have hn : 31000000000000 ≤ (N:ℝ) := by exact_mod_cast hl
  have hm : (N:ℝ) ≤ 1000000000000000000 := by exact_mod_cast hu
  obtain ⟨hb,hb',hb1⟩ := octave hk' hj'
  have hb0 : 0 < B := by unfold B; positivity
  have hh : 0 < h := by unfold h; positivity
  have he : 2400 * B * h = 6 := by unfold h; field_simp; ring
  have h0 : h ≤ 1/400 := by
    unfold h
    exact one_div_le_one_div_of_le (by norm_num) (by change 400 ≤ 400*B; unfold B;linarith)
  obtain ⟨U,hU,hg'⟩ := hg k hk hk'
  have hz := hg' j hj hj' hl hu
  obtain ⟨S,hs,hs',ha⟩ := averaged hf N hn hh h0 U (fun z hz => ((hU z).mp hz).1)
  have ht := tail_sum hc (by positivity) hh (by linarith : 1 ≤ (N:ℝ)) he hU hs' hs
  dsimp only at ht
  simp only [Complex.ofReal_natCast] at ht
  refine ha.trans (le_trans (add_le_add le_rfl ht) ?_)
  exact le_trans (add_le_add le_rfl (add_le_add hz le_rfl)) (numeric hn hm hb hb')

lemma sum_cost_below (A : ℕ → ℤ) (h : ∀ m : ℕ, 1 ≤ m → m ≤ 1000000000000000000 →
    |(A m:ℝ) - 2000000000000000 * log (m.factorial:ℝ)| ≤ 30 * m)
    (n : ℕ) (p : 1 ≤ n) (u : n ≤ 1000000000000000000) :
    2000000000000000 * psi n - ((∑ d ∈ Icc 1 n, μ d * A (n/d) : ℤ):ℝ) ≤ 1500*n := by
  push_cast
  rw [OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.inversion,mul_sum,← sum_sub_distrib]
  have e := mul_le_mul_of_nonneg_left (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.reciprocal n p u) (show (0:ℝ) ≤ 30 by norm_num)
  rw [mul_sum] at e
  apply le_trans _ (le_trans e (le_of_eq (by ring)))
  apply sum_le_sum
  intro d hd
  have a : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  have r := mem_Icc.mp hd
  have y := h (n/d) (Nat.div_pos r.2 r.1) ((Nat.div_le_self _ _).trans u)
  rw [mul_left_comm (2000000000000000:ℝ), ← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_sub_comm]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) a) y
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27cf06128d6d6bac88a5c25d5e46b724e698e2e3/proofs/Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean
-- Credit: @chrisneeley
-- Adapted for the integer estimate here by making the definitions local.
set_option maxHeartbeats 3500000 in
lemma logarithm_bound : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  let Q : ℕ := 18446744073709551616

  let stepFn (q : ℕ × ℕ) : ℕ × ℕ :=
    let b := if 2 * Q ^ 2 ≤ q.1 ^ 2 then 1 else 0
    (q.1 ^ 2 / (Q * 2 ^ b), 2 * q.2 + b)

  let phi (j : ℕ) (q : ℕ × ℕ) : ℝ :=
    (Real.log ((q.1 : ℝ) / (Q : ℝ)) + (q.2 : ℝ) * Real.log 2) / (2 : ℝ) ^ j

  have log_two_approx :
      |Real.log 2 - (693147180559945309 : ℝ) / 1000000000000000000| ≤ (1 : ℝ) / 10 ^ 17 := by
    let N : ℕ := 18
    let F : ℝ → ℝ := fun t =>
      Real.log (1 + t) - Real.log (1 - t) -
        2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
    let f : ℝ → ℝ := fun t => 2 * t ^ (2 * N) / (1 - t ^ 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 3), HasDerivAt F (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h2
      have hd3 : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
          (∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
        have hterm : ∀ k ∈ Finset.range N,
            HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (t ^ (2 * k)) t := by
          intro k _
          have hpow := (hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)
          refine hpow.congr_deriv ?_
          have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [Nat.add_sub_cancel]
          field_simp
        exact HasDerivAt.sum hterm
      have hdF := (hd1.sub hd2).sub (hd3.const_mul 2)
      refine hdF.congr_deriv ?_
      have hgeom : (∑ k ∈ Finset.range N, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
        have := geom_sum_mul_neg (t ^ 2) N
        linarith
      have hsum_eq : ∑ k ∈ Finset.range N, t ^ (2 * k) = (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
        have hpow : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k => by rw [pow_mul]
        simp_rw [hpow]
        exact eq_div_of_mul_eq h12 hgeom
      rw [hsum_eq]
      dsimp only [f]
      field_simp
      ring
    have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) (1 / 3)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro t ht; nlinarith [ht.1, ht.2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)
    have hF0 : F 0 = 0 := by
      simp [F, zero_pow (Nat.succ_ne_zero _)]
    have hF13 : F (1 / 3) = Real.log 2 -
        2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
      dsimp only [F]
      have hlog : Real.log (1 + 1 / 3 : ℝ) - Real.log (1 - 1 / 3 : ℝ) = Real.log 2 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hlo : 0 ≤ ∫ t in (0 : ℝ)..(1 / 3), f t := by
      refine intervalIntegral.integral_nonneg (by norm_num) ?_
      intro t ht
      dsimp only [f]
      have ht0 : 0 ≤ t := ht.1
      have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
    have hhi : ∫ t in (0 : ℝ)..(1 / 3), f t ≤ ∫ t in (0 : ℝ)..(1 / 3), (9 / 4 : ℝ) * t ^ (2 * N) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro t ht
      dsimp only [f]
      have h1t : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1t_pos : 0 < 1 - t ^ 2 := by linarith
      rw [div_le_iff₀ h1t_pos]
      have ht_nn : 0 ≤ t ^ (2 * N) := pow_nonneg ht.1 _
      have hmul : (9 / 4 : ℝ) * t ^ (2 * N) * (8 / 9) ≤ (9 / 4 : ℝ) * t ^ (2 * N) * (1 - t ^ 2) :=
        mul_le_mul_of_nonneg_left h1t (by positivity)
      linarith
    have hhi_eval : ∫ t in (0 : ℝ)..(1 / 3), (9 / 4 : ℝ) * t ^ (2 * N) =
        (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hdiff_lo : 0 ≤ Real.log 2 -
        2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
      linarith
    have hdiff_hi : Real.log 2 -
        2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤
        (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) := by
      linarith
    have hnum_lo : (693147180559945309 : ℝ) / 1000000000000000000 - (1 : ℝ) / 10 ^ 17 ≤
        2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
      norm_num [N, Finset.sum_range_succ]
    have hnum_hi : 2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
        (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) ≤
        (693147180559945309 : ℝ) / 1000000000000000000 + (1 : ℝ) / 10 ^ 17 := by
      norm_num [N, Finset.sum_range_succ]
    rw [abs_le]
    constructor <;> linarith

  have log_one_sub_inv_Q : -(2 / (Q : ℝ)) ≤ Real.log (1 - 1 / (Q : ℝ)) := by
    have hQ : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
    have hpos : 0 < 1 - 1 / (Q : ℝ) := by
      have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ
      linarith
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : -(2 / (Q : ℝ)) ≤ 1 - (1 - 1 / (Q : ℝ))⁻¹ := by
      rw [← neg_div]
      have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
      have hQm1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
      have heq : 1 - (1 - 1 / (Q : ℝ))⁻¹ = -1 / ((Q : ℝ) - 1) := by
        field_simp
        ring
      rw [heq]
      rw [div_le_div_iff₀ hQpos hQm1]
      linarith
    linarith

  have step_inv (q : ℕ × ℕ) (hlo : Q ≤ q.1) (hhi : q.1 < 2 * Q) :
      Q ≤ (stepFn q).1 ∧ (stepFn q).1 < 2 * Q ∧
        ∀ j : ℕ, phi j q - 1 / ((Q : ℝ) * (2 : ℝ) ^ j) ≤ phi (j + 1) (stepFn q) ∧
          phi (j + 1) (stepFn q) ≤ phi j q := by
    have hQ_pos : 0 < Q := by norm_num [Q]
    have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hq1_rpos : (0 : ℝ) < (q.1 : ℝ) := by
      have : 0 < q.1 := lt_of_lt_of_le hQ_pos hlo
      positivity
    by_cases hcmp : 2 * Q ^ 2 ≤ q.1 ^ 2
    · have hb : (stepFn q).1 = q.1 ^ 2 / (2 * Q) ∧ (stepFn q).2 = 2 * q.2 + 1 := by
        exact ⟨by simp only [stepFn, if_pos hcmp, pow_one]; rw [Nat.mul_comm Q 2], by simp only [stepFn, if_pos hcmp]⟩
      have hq2_lt : q.1 ^ 2 < 4 * Q ^ 2 := by nlinarith
      have hlo' : Q ≤ (stepFn q).1 := by
        rw [hb.1, Nat.le_div_iff_mul_le (by omega)]
        nlinarith
      have hhi' : (stepFn q).1 < 2 * Q := by
        rw [hb.1, Nat.div_lt_iff_lt_mul (by omega)]
        nlinarith
      refine ⟨hlo', hhi', fun j => ?_⟩
      have hdiv_le : (2 * Q : ℕ) * (stepFn q).1 ≤ q.1 ^ 2 := by
        rw [hb.1]; exact Nat.mul_div_le _ _
      have hdiv_gt : q.1 ^ 2 < (2 * Q : ℕ) * ((stepFn q).1 + 1) := by
        rw [hb.1, mul_add, mul_one]
        have := Nat.div_add_mod (q.1 ^ 2) (2 * Q)
        have := Nat.mod_lt (q.1 ^ 2) (show 0 < 2 * Q by omega)
        omega
      have hr_le : 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
        have h1 : (2 : ℝ) * (Q : ℝ) * ((stepFn q).1 : ℝ) ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast hdiv_le
        rw [div_pow, div_le_div_iff₀ hQ_rpos (by positivity)]
        nlinarith
      have hr_ge : (1 - 1 / (Q : ℝ)) * ((q.1 : ℝ) / (Q : ℝ)) ^ 2 ≤ 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) := by
        have h1 : (q.1 : ℝ) ^ 2 ≤ 2 * (Q : ℝ) * ((stepFn q).1 : ℝ) + 2 * (Q : ℝ) := by
          have : q.1 ^ 2 ≤ (2 * Q) * (stepFn q).1 + 2 * Q := by rw [mul_add, mul_one] at hdiv_gt; omega
          exact_mod_cast this
        have h2 : (2 : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
          have : (2 : ℝ) * (Q : ℝ) ^ 2 ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast hcmp
          rw [div_pow, le_div_iff₀ (by positivity)]
          linarith
        have h3 : ((q.1 : ℝ) / (Q : ℝ)) ^ 2 - 2 / (Q : ℝ) ≤ 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) := by
          rw [div_pow]
          have : ((q.1 : ℝ) ^ 2 - 2 * (Q : ℝ)) / (Q : ℝ) ^ 2 ≤ 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hQ_rpos]
            nlinarith
          have heq : (q.1 : ℝ) ^ 2 / (Q : ℝ) ^ 2 - 2 / (Q : ℝ) = ((q.1 : ℝ) ^ 2 - 2 * (Q : ℝ)) / (Q : ℝ) ^ 2 := by
            field_simp
          linarith
        have hinv : 0 < 1 / (Q : ℝ) := by positivity
        have h2eq : (2 : ℝ) / (Q : ℝ) = (1 / (Q : ℝ)) * 2 := by ring
        nlinarith
      have hstep1_pos : (0 : ℝ) < ((stepFn q).1 : ℝ) := by
        have : 0 < (stepFn q).1 := lt_of_lt_of_le hQ_pos hlo'
        positivity
      have hx'_pos : 0 < ((stepFn q).1 : ℝ) / (Q : ℝ) := by positivity
      have hlog_le : Real.log ((stepFn q).1 / (Q : ℝ)) + Real.log 2 ≤ 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) := by
        have h1 := Real.log_le_log (by positivity : 0 < 2 * ((stepFn q).1 : ℝ) / (Q : ℝ)) hr_le
        rw [mul_div_assoc, Real.log_mul (by norm_num) (ne_of_gt hx'_pos), Real.log_pow] at h1
        linarith
      have hlog_ge : 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) - 2 / (Q : ℝ) ≤
          Real.log ((stepFn q).1 / (Q : ℝ)) + Real.log 2 := by
        have h1m : 0 < 1 - 1 / (Q : ℝ) := by
          have : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
          have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
          linarith
        have h1 := Real.log_le_log (by positivity) hr_ge
        rw [Real.log_mul (ne_of_gt h1m) (by positivity), Real.log_pow,
          mul_div_assoc, Real.log_mul (by norm_num) (ne_of_gt hx'_pos)] at h1
        push_cast at h1
        linarith [log_one_sub_inv_Q]
      simp only [phi, hb.2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      constructor
      · rw [le_div_iff₀ (by positivity)]
        have heq : (phi j q - 1 / ((Q : ℝ) * (2 : ℝ) ^ j)) * ((2 : ℝ) ^ j * 2) =
            2 * (Real.log ((q.1 : ℝ) / (Q : ℝ)) + (q.2 : ℝ) * Real.log 2) - 2 / (Q : ℝ) := by
          dsimp only [phi]
          field_simp
        dsimp only [phi] at heq
        linarith
      · rw [div_le_div_iff₀ (by positivity) h2j]
        nlinarith
    · push Not at hcmp
      have hb : (stepFn q).1 = q.1 ^ 2 / Q ∧ (stepFn q).2 = 2 * q.2 := by
        simp [stepFn, not_le.mpr hcmp]
      have hlo' : Q ≤ (stepFn q).1 := by
        rw [hb.1, Nat.le_div_iff_mul_le hQ_pos]
        nlinarith
      have hhi' : (stepFn q).1 < 2 * Q := by
        rw [hb.1, Nat.div_lt_iff_lt_mul hQ_pos]
        nlinarith
      refine ⟨hlo', hhi', fun j => ?_⟩
      have hdiv_le : Q * (stepFn q).1 ≤ q.1 ^ 2 := by
        rw [hb.1]; exact Nat.mul_div_le _ _
      have hdiv_gt : q.1 ^ 2 < Q * ((stepFn q).1 + 1) := by
        rw [hb.1, mul_add, mul_one]
        have := Nat.div_add_mod (q.1 ^ 2) Q
        have := Nat.mod_lt (q.1 ^ 2) hQ_pos
        omega
      have hr_le : ((stepFn q).1 : ℝ) / (Q : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
        have h1 : (Q : ℝ) * ((stepFn q).1 : ℝ) ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast hdiv_le
        rw [div_pow, div_le_div_iff₀ hQ_rpos (by positivity)]
        nlinarith
      have hr_ge : (1 - 1 / (Q : ℝ)) * ((q.1 : ℝ) / (Q : ℝ)) ^ 2 ≤ ((stepFn q).1 : ℝ) / (Q : ℝ) := by
        have h1 : (q.1 : ℝ) ^ 2 ≤ (Q : ℝ) * ((stepFn q).1 : ℝ) + (Q : ℝ) := by
          have : q.1 ^ 2 ≤ Q * (stepFn q).1 + Q := by rw [mul_add, mul_one] at hdiv_gt; omega
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
          have : (Q : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hlo
          have : 1 ≤ (q.1 : ℝ) / (Q : ℝ) := (one_le_div hQ_rpos).mpr this
          nlinarith
        have h3 : ((q.1 : ℝ) / (Q : ℝ)) ^ 2 - 1 / (Q : ℝ) ≤ ((stepFn q).1 : ℝ) / (Q : ℝ) := by
          rw [div_pow]
          have : ((q.1 : ℝ) ^ 2 - (Q : ℝ)) / (Q : ℝ) ^ 2 ≤ ((stepFn q).1 : ℝ) / (Q : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hQ_rpos]
            nlinarith
          have heq : (q.1 : ℝ) ^ 2 / (Q : ℝ) ^ 2 - 1 / (Q : ℝ) = ((q.1 : ℝ) ^ 2 - (Q : ℝ)) / (Q : ℝ) ^ 2 := by
            field_simp
          linarith
        nlinarith
      have hx'_pos : 0 < ((stepFn q).1 : ℝ) / (Q : ℝ) := by
        have : 0 < (stepFn q).1 := lt_of_lt_of_le hQ_pos hlo'
        positivity
      have hlog_le : Real.log ((stepFn q).1 / (Q : ℝ)) ≤ 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) := by
        have h1 := Real.log_le_log hx'_pos hr_le
        rw [Real.log_pow] at h1
        linarith
      have hlog_ge : 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) - 2 / (Q : ℝ) ≤
          Real.log ((stepFn q).1 / (Q : ℝ)) := by
        have h1m : 0 < 1 - 1 / (Q : ℝ) := by
          have : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
          have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
          linarith
        have h1 := Real.log_le_log (by positivity) hr_ge
        rw [Real.log_mul (ne_of_gt h1m) (by positivity), Real.log_pow] at h1
        push_cast at h1
        linarith [log_one_sub_inv_Q]
      simp only [phi, hb.2, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      constructor
      · rw [le_div_iff₀ (by positivity)]
        have heq : (phi j q - 1 / ((Q : ℝ) * (2 : ℝ) ^ j)) * ((2 : ℝ) ^ j * 2) =
            2 * (Real.log ((q.1 : ℝ) / (Q : ℝ)) + (q.2 : ℝ) * Real.log 2) - 2 / (Q : ℝ) := by
          dsimp only [phi]
          field_simp
        dsimp only [phi] at heq
        linarith
      · rw [div_le_div_iff₀ (by positivity) h2j]
        nlinarith

  have iter_inv (s : ℕ × ℕ) (hlo : Q ≤ s.1) (hhi : s.1 < 2 * Q) :
      ∀ j : ℕ, Q ≤ (stepFn^[j] s).1 ∧ (stepFn^[j] s).1 < 2 * Q ∧
        phi 0 s - (2 - 2 / (2 : ℝ) ^ j) / (Q : ℝ) ≤ phi j (stepFn^[j] s) ∧
        phi j (stepFn^[j] s) ≤ phi 0 s := by
      intro j
      induction j with
      | zero =>
          simp [hlo, hhi]
      | succ j ih =>
          obtain ⟨h1, h2, h3, h4⟩ := ih
          obtain ⟨h1', h2', hstep⟩ := step_inv (stepFn^[j] s) h1 h2
          obtain ⟨hs_lo, hs_hi⟩ := hstep j
          rw [Function.iterate_succ_apply']
          refine ⟨h1', h2', ?_, le_trans hs_hi h4⟩
          have heq : (2 - 2 / (2 : ℝ) ^ (j + 1)) / (Q : ℝ) =
              (2 - 2 / (2 : ℝ) ^ j) / (Q : ℝ) + 1 / ((Q : ℝ) * (2 : ℝ) ^ j) := by
            rw [pow_succ]
            have hQne : (Q : ℝ) ≠ 0 := by norm_num [Q]
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp
            ring
          linarith
  intro m hm1 hm2
  dsimp only
  let k : ℕ := m.log2
  let s : ℕ × ℕ := (Q * m / 2 ^ k, k)
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm_lo : 2 ^ k ≤ m := Nat.log2_self_le (by omega)
  have hm_hi : m < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
  have hs_lo : Q ≤ s.1 := by
    dsimp only [s]
    rw [Nat.le_div_iff_mul_le h2k_pos]
    exact Nat.mul_le_mul_left Q hm_lo
  have hs_hi : s.1 < 2 * Q := by
    dsimp only [s]
    rw [Nat.div_lt_iff_lt_mul h2k_pos]
    have hQ_pos : 0 < Q := by decide
    rw [pow_succ] at hm_hi
    nlinarith
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
  have h2k_rpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiv_le : 2 ^ k * s.1 ≤ Q * m := by
    dsimp only [s]; exact Nat.mul_div_le _ _
  have hdiv_gt : Q * m < 2 ^ k * (s.1 + 1) := by
    dsimp only [s]
    rw [mul_add, mul_one]
    have := Nat.div_add_mod (Q * m) (2 ^ k)
    have := Nat.mod_lt (Q * m) h2k_pos
    omega
  have hs_rle : (s.1 : ℝ) / (Q : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ k * (s.1 : ℝ) ≤ (Q : ℝ) * (m : ℝ) := by exact_mod_cast hdiv_le
    rw [div_le_div_iff₀ hQ_rpos h2k_rpos]
    nlinarith
  have hs_rge : (1 - 1 / (Q : ℝ)) * ((m : ℝ) / (2 : ℝ) ^ k) ≤ (s.1 : ℝ) / (Q : ℝ) := by
    have h1 : (Q : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ k * (s.1 : ℝ) + (2 : ℝ) ^ k := by
      have : Q * m ≤ 2 ^ k * s.1 + 2 ^ k := by rw [mul_add, mul_one] at hdiv_gt; omega
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := by
      rw [one_le_div h2k_rpos]; exact_mod_cast hm_lo
    have h3 : (m : ℝ) / (2 : ℝ) ^ k - 1 / (Q : ℝ) ≤ (s.1 : ℝ) / (Q : ℝ) := by
      have : ((m : ℝ) * (Q : ℝ) - (2 : ℝ) ^ k) / ((2 : ℝ) ^ k * (Q : ℝ)) ≤ (s.1 : ℝ) / (Q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hQ_rpos]
        nlinarith
      have heq : (m : ℝ) / (2 : ℝ) ^ k - 1 / (Q : ℝ) =
          ((m : ℝ) * (Q : ℝ) - (2 : ℝ) ^ k) / ((2 : ℝ) ^ k * (Q : ℝ)) := by
        field_simp
      linarith
    nlinarith
  have hs_rpos : 0 < (s.1 : ℝ) / (Q : ℝ) := by
    have : 0 < s.1 := lt_of_lt_of_le (by decide : 0 < Q) hs_lo
    positivity
  have hphi0_le : phi 0 s ≤ Real.log (m : ℝ) := by
    simp only [phi, pow_zero, div_one]
    have h1 := Real.log_le_log hs_rpos hs_rle
    rw [Real.log_div (ne_of_gt hm_rpos) (ne_of_gt h2k_rpos), Real.log_pow] at h1
    change Real.log ((s.1 : ℝ) / (Q : ℝ)) + (k : ℝ) * Real.log 2 ≤ Real.log (m : ℝ)
    linarith
  have hphi0_ge : Real.log (m : ℝ) - 2 / (Q : ℝ) ≤ phi 0 s := by
    simp only [phi, pow_zero, div_one]
    have h1m : 0 < 1 - 1 / (Q : ℝ) := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
      have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have h1 := Real.log_le_log (by positivity) hs_rge
    rw [Real.log_mul (ne_of_gt h1m) (by positivity),
      Real.log_div (ne_of_gt hm_rpos) (ne_of_gt h2k_rpos), Real.log_pow] at h1
    change Real.log (m : ℝ) - 2 / (Q : ℝ) ≤ Real.log ((s.1 : ℝ) / (Q : ℝ)) + (k : ℝ) * Real.log 2
    linarith [log_one_sub_inv_Q]
  obtain ⟨h52_lo, h52_hi, hphi52_lo, hphi52_hi⟩ := iter_inv s hs_lo hs_hi 52
  let v : ℕ := (stepFn^[52] s).2
  have hx52_lo : (1 : ℝ) ≤ ((stepFn^[52] s).1 : ℝ) / (Q : ℝ) := by
    rw [one_le_div hQ_rpos]; exact_mod_cast h52_lo
  have hx52_hi : ((stepFn^[52] s).1 : ℝ) / (Q : ℝ) < 2 := by
    rw [div_lt_iff₀ hQ_rpos]; exact_mod_cast h52_hi
  have hlogx_lo : 0 ≤ Real.log (((stepFn^[52] s).1 : ℝ) / (Q : ℝ)) :=
    Real.log_nonneg hx52_lo
  have hlogx_hi : Real.log (((stepFn^[52] s).1 : ℝ) / (Q : ℝ)) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (le_of_lt hx52_hi)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_bounds := abs_le.mp log_two_approx
  have hlog2_lo : (0.693147180559945299 : ℝ) ≤ Real.log 2 := by linarith
  have hlog2_hi : Real.log 2 ≤ (0.693147180559945319 : ℝ) := by linarith
  have hv_upper : ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 ≤ Real.log (m : ℝ) := by
    have h1 : phi 52 (stepFn^[52] s) ≤ Real.log (m : ℝ) := le_trans hphi52_hi hphi0_le
    dsimp only [phi] at h1
    change ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 ≤ Real.log (m : ℝ)
    have h2 : (v : ℝ) * Real.log 2 / (2 : ℝ) ^ 52 ≤ phi 52 (stepFn^[52] s) := by
      dsimp only [phi]
      have : (0 : ℝ) < (2 : ℝ) ^ 52 := by positivity
      rw [div_le_div_iff_of_pos_right this]
      linarith
    linarith [show ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 = (v : ℝ) * Real.log 2 / (2 : ℝ) ^ 52 by ring]
  have hv_lower : Real.log (m : ℝ) - 4 / (Q : ℝ) - Real.log 2 / (2 : ℝ) ^ 52 ≤
      ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 := by
    have h1 : Real.log (m : ℝ) - 4 / (Q : ℝ) ≤ phi 52 (stepFn^[52] s) := by
      have hsub : (2 - 2 / (2 : ℝ) ^ 52) / (Q : ℝ) ≤ 2 / (Q : ℝ) := by
        rw [div_le_div_iff_of_pos_right hQ_rpos]
        have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ 52 := by positivity
        linarith
      have h4Q : (4 : ℝ) / (Q : ℝ) = 2 / (Q : ℝ) + 2 / (Q : ℝ) := by ring
      linarith
    dsimp only [phi] at h1
    have h2 : (Real.log (((stepFn^[52] s).1 : ℝ) / (Q : ℝ)) + (v : ℝ) * Real.log 2) / (2 : ℝ) ^ 52 ≤
        Real.log 2 / (2 : ℝ) ^ 52 + ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 := by
      have : (0 : ℝ) < (2 : ℝ) ^ 52 := by positivity
      rw [show Real.log 2 / (2 : ℝ) ^ 52 + ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 =
        (Real.log 2 + (v : ℝ) * Real.log 2) / (2 : ℝ) ^ 52 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt this)
    linarith
  have hv_bound : (v : ℝ) / (2 : ℝ) ^ 52 ≤ 61 := by
    have hm_log : Real.log (m : ℝ) ≤ 60 * Real.log 2 := by
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ 60 := by
        have : m ≤ 2 ^ 60 := le_trans hm2 (by decide)
        exact_mod_cast this
      calc Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ 60) := Real.log_le_log hm_rpos hm_le
        _ = 60 * Real.log 2 := by rw [Real.log_pow]; norm_num
    nlinarith
  -- Now compare integer division L m with 10^15 * log m
  let num : ℕ := 693147180559945309 * v
  let den : ℕ := 4503599627370496000
  have hden_pos : (0 : ℝ) < (den : ℝ) := by norm_num [den]
  have hL_le : ((num / den : ℕ) : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    exact_mod_cast Nat.div_mul_le_self num den
  have hL_ge : (num : ℝ) / (den : ℝ) - 1 < ((num / den : ℕ) : ℝ) := by
    have h1 : num < den * (num / den + 1) := by
      rw [mul_add, mul_one]
      have := Nat.div_add_mod num den
      have := Nat.mod_lt num (by decide : 0 < den)
      omega
    have h2 : (num : ℝ) < (den : ℝ) * (((num / den : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos]
    linarith
  have hratio : (num : ℝ) / (den : ℝ) =
      1000000000000000 * (((v : ℝ) / (2 : ℝ) ^ 52) *
        ((693147180559945309 : ℝ) / 1000000000000000000)) := by
    dsimp only [num, den]
    push_cast
    ring
  have happrox_err :
      |((v : ℝ) / (2 : ℝ) ^ 52) * ((693147180559945309 : ℝ) / 1000000000000000000) -
        ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2| ≤ 61 / 10 ^ 17 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (v : ℝ) / (2 : ℝ) ^ 52),
      abs_sub_comm]
    calc
      ((v : ℝ) / (2 : ℝ) ^ 52) * |Real.log 2 - (693147180559945309 : ℝ) / 1000000000000000000|
        ≤ 61 * ((1 : ℝ) / 10 ^ 17) := by
          exact mul_le_mul hv_bound log_two_approx (abs_nonneg _) (by norm_num)
      _ = 61 / 10 ^ 17 := by ring
  have herr_bounds := abs_le.mp happrox_err
  have hQ_val : (Q : ℝ) = 18446744073709551616 := by norm_num [Q]
  rw [hQ_val] at hv_lower
  change |(((num / den : ℕ) : ℝ)) - 1000000000000000 * Real.log (m : ℝ)| ≤ 2
  rw [abs_le]
  constructor
  · linarith
  · linarith

lemma complete_grid (hf : H1) (hc : H2) (hg : H3) : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  let L := fun m : ℕ =>
    let s := (18446744073709551616*m / 2^m.log2, m.log2)
    let step := fun q : ℕ × ℕ =>
      let b := if 2*18446744073709551616^2 ≤ q.1^2 then 1 else 0
      (q.1^2 / (18446744073709551616 * 2^b), 2*q.2 + b)
    693147180559945309 * (step^[52] s).2 / 4503599627370496000
  let A := fun m : ℕ =>
    let b := min m 20000000
    2 * (∑ i ∈ Icc 1 b, (L i:ℤ)) + (2*(m:ℤ)+1)*L m -
      (2*(b:ℤ)+1)*L b - 2000000000000000*((m:ℤ)-b)
  intro k j hk hk' hj hj' n hl hu
  have z := psi_bound hf hc hg hk hk' hj hj' hl hu
  change (n:ℝ) - psi n ≤ 0.938 * Real.sqrt n at z
  have e := sum_cost_below A (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.logfac_cost L logarithm_bound) n (by omega) hu
  have hx : 31000000000000 ≤ (n:ℝ) := by exact_mod_cast hl
  have hx' : (n:ℝ) ≤ 1000000000000000000 := by exact_mod_cast hu
  have hr : 5000000 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have hr' : Real.sqrt n ≤ 1000000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hm : (n:ℝ) ≤ 1000000000 * Real.sqrt n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg n)]
  have hs : Real.sqrt n ≤ (n.sqrt:ℝ)+1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [sq]
    exact_mod_cast (Nat.lt_succ_sqrt n).le
  have v : 2000000000000000 * (n:ℝ) ≤ ((∑ d ∈ Icc 1 n, μ d * A (n/d) : ℤ):ℝ) +
      1878000000000000 * (n.sqrt:ℝ) := by linarith
  have w : 2000000000000000 * (n:ℤ) ≤ (∑ d ∈ Icc 1 n, μ d * A (n/d)) +
      1878000000000000 * (n.sqrt:ℤ) := by exact_mod_cast v
  rw [OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.group_quotients n n.sqrt (Nat.sqrt_le_self _) A] at w
  exact w

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact complete_grid

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
