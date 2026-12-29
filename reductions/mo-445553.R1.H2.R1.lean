import OMAReductions.R_mo_445553_R1

-- Reduction mo-445553.R1.H2.R1 of step mo-445553.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_445553_R1_H2_R1

open Finset

/- Take t to be the sum of odd reciprocals below p in the prime field.
H1 asks for a one-sided bound on a centered Jacobi sum at t. H2 asks
for unbounded excursions of a centered logarithmic quadratic sum.
Both averages are over the full field. No distribution law is assumed
for the harmonic residues beyond these individual estimates. -/
def H1 : Prop :=
  let A (h : ℕ) : ℝ :=
    let p := 2*h+1
    let t : ZMod p := ∑ j ∈ range h, (↑(2*j+1 : ℕ) : ZMod p)⁻¹
    let L (u : ZMod p) : ℝ :=
      let z := ∑ k : ZMod p, (jacobiSym k.val p : ℂ) * ZMod.stdAddChar (k*u)
      (z.re + z.im) / p
    L t - (∑ u, L u) / p - Real.log 2 / (2*(p:ℝ))
  ∃ C : ℝ, ∀ n : ℕ, (∑ h ∈ range n with (2*h+1).Prime, A h) ≤ C

def H2 : Prop :=
  let B (h : ℕ) : ℝ :=
    let p := 2*h+1
    let t : ZMod p := ∑ j ∈ range h, (↑(2*j+1 : ℕ) : ZMod p)⁻¹
    let V (u : ZMod p) : ℝ :=
      let z := ∑ k : ZMod p, ZMod.stdAddChar (k^2*u)
      Real.log (1 + (z.re + z.im) / p)
    Real.log 2 / (2*(p:ℝ)) - ((∑ u, V u) / p - V t)
  ∀ M : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M < ∑ h ∈ range n with (2*h+1).Prime, B h

theorem shifted_prod (h : ℕ) :
    (∏ i ∈ range h, (2*h+1 + 2*i + 1)) = 2^h * (h+1).ascFactorial h := by
  rw [Nat.ascFactorial_eq_prod_range]
  conv_rhs => lhs; rw [← Finset.card_range h, ← Finset.prod_const]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  ring

lemma factorial_odd (h : ℕ) :
    Nat.factorial (2*h) = Nat.factorial h * 2^h * ∏ i ∈ range h, (2*i+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ, ih,
      Nat.factorial_succ, prod_range_succ, pow_succ]
    ring

lemma shifted_odd (h : ℕ) :
    (∏ i ∈ range h, (2*h+1 + 2*i + 1)) = 2^(2*h) * ∏ i ∈ range h, (2*i+1) := by
  rw [shifted_prod]
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos h)
  rw [mul_left_comm, Nat.factorial_mul_ascFactorial, ← two_mul, factorial_odd, two_mul, pow_add]
  ring

-- Keep the integer remainder and the linear coefficient modulo p together.
lemma first_coefficient (p h : ℕ) [Fact p.Prime] (hb : 2*h < p) :
    ∃ d r : ℕ, (∏ i ∈ range h, (p+2*i+1)) =
      (∏ i ∈ range h, (2*i+1)) + p*d + p^2*r ∧
    (d : ZMod p) = (↑(∏ i ∈ range h, (2*i+1)) : ZMod p) *
      ∑ i ∈ range h, (↑(2*i+1 : ℕ) : ZMod p)⁻¹ := by
  induction h with
  | zero => exact ⟨0,0,by simp⟩
  | succ h ih =>
    obtain ⟨d,r,hr,hd⟩ := ih (by omega)
    refine ⟨(2*h+1)*d + ∏ i ∈ range h, (2*i+1), (p+2*h+1)*r+d, ?_, ?_⟩
    · rw [prod_range_succ, prod_range_succ, hr]
      ring
    · have nz : (↑(2*h+1 : ℕ) : ZMod p) ≠ 0 :=
        mt (ZMod.natCast_eq_zero_iff _ _).mp
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      rw [Nat.cast_add, Nat.cast_mul, hd, prod_range_succ, Nat.cast_mul, sum_range_succ,
        mul_add, mul_assoc, mul_assoc, mul_inv_cancel₀ nz, mul_one]
      ring

-- The implication needed here from the odd-reciprocal form of Eisenstein’s congruence.
lemma odd_reciprocals (h : ℕ) (hp : (2*h+1).Prime)
    (hz : (∑ j ∈ range h, (↑(2*j+1 : ℕ) : ZMod (2*h+1))⁻¹) = 0) :
    2^(2*h) ≡ 1 [MOD (2*h+1)^2] := by
  have : Fact (2*h+1).Prime := ⟨hp⟩
  let P := ∏ i ∈ range h, (2*i+1)
  have cop : (2*h+1).Coprime P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    rw [mem_range] at hi
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨d,r,hr,hd⟩ := first_coefficient (2*h+1) h (by omega)
  rw [hz, mul_zero, ZMod.natCast_eq_zero_iff] at hd
  obtain ⟨k,hk⟩ := hd
  rw [shifted_odd,hk] at hr
  apply Nat.ModEq.cancel_right_of_coprime (cop.pow_left 2)
  rw [one_mul]
  have eq : 2^(2*h)*P = P + (2*h+1)^2*(k+r) := by
    dsimp [P]
    rw [hr]
    ring
  rw [eq]
  exact (Nat.ModEq.add_left P (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_right ((2*h+1)^2) (k+r)))).trans (by rw [add_zero])


-- Project to the real part plus the imaginary part to handle both signs at minus one.
set_option maxHeartbeats 800000 in
lemma phase_laws (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) :
    let g (u : ZMod p) := ∑ k : ZMod p, (jacobiSym k.val p : ℂ) * ZMod.stdAddChar (k*u)
    let lin (u : ZMod p) := ((g u).re + (g u).im) / p
    let quad (u : ZMod p) :=
      let z := ∑ k : ZMod p, ZMod.stdAddChar (k^2*u)
      (z.re + z.im) / p
    (∃ a : ZMod p, a ≠ 0 ∧ ∀ u, lin (a*u) = -lin u) ∧
    quad 0 = 1 ∧ ∀ u, u ≠ 0 → quad u = lin u ∧ lin u ^ 2 = 1/(p:ℝ) := by
  intro g lin quad
  have asMul (u : ZMod p) :
      g u = gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
        (ZMod.stdAddChar.mulShift u) := by
    dsimp only [g,gaussSum]
    apply sum_congr rfl
    intro k _
    rw [MulChar.ringHomComp_apply, AddChar.mulShift_apply, mul_comm u,
      ← jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simp
  have quadratic (u : ZMod p) (hu : u ≠ 0) :
      g u ^ 2 = (↑(quadraticChar (ZMod p) (-1)) : ℂ) * p := by
    have nt : quadraticChar (ZMod p) ≠ 1 :=
      quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact odd)
    have hnt := (MulChar.ringHomComp_ne_one_iff
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr nt
    rw [asMul,gaussSum_sq hnt ((quadraticChar_isQuadratic _).comp _) ?_, ZMod.card]
    · rfl
    · intro a ha
      rw [AddChar.mulShift_mulShift]
      apply ZMod.isPrimitive_stdAddChar
      exact mul_ne_zero (by assumption) (by assumption)
  have trace_sq (u : ZMod p) (hu : u ≠ 0) :
      ((g u).re + (g u).im)^2 = p := by
    have z := quadratic u hu
    rw [sq] at z
    have a := congrArg Complex.re z
    have b := congrArg Complex.im z
    simp only [Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
      Complex.natCast_re,Complex.natCast_im] at a b
    rcases sq_eq_one_iff.mp (quadraticChar_sq_one
        (show (-1 : ZMod p) ≠ 0 by simp)) with h | h
    · rw [h, Int.cast_one] at a
      have hzero : (g u).re = 0 ∨ (g u).im = 0 := by
        apply mul_eq_zero.mp
        linarith
      rcases hzero with h0|h0 <;> rw [h0] at a ⊢ <;> nlinarith [show (0:ℝ) ≤ p by positivity]
    · rw [h, Int.cast_neg, Int.cast_one] at a
      have hzero : (g u).re = 0 ∨ (g u).im = 0 := by
        apply mul_eq_zero.mp
        linarith
      rcases hzero with h0|h0 <;> rw [h0] at a ⊢ <;> nlinarith [show (0:ℝ) ≤ p by positivity]
  have squares (u : ZMod p) (hu : u ≠ 0) :
      (∑ k : ZMod p, ZMod.stdAddChar (k^2 * u)) = g u := by
    have hf : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have zero : (∑ k : ZMod p, ZMod.stdAddChar (k * u)) = 0 := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), if_neg hu,Nat.cast_zero]
    rw [← Finset.sum_fiberwise univ (fun k : ZMod p => k^2)]
    conv_rhs =>
      rw [← add_zero (g u), ← zero]
      dsimp only [g]
      rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    have aux : ((univ.filter fun k : ZMod p => k^2 = i).card : ℂ) =
        (jacobiSym i.val p : ℂ) + 1 := by
      have eq : ((univ.filter fun k : ZMod p => k^2 = i).card : ℤ) =
          quadraticChar (ZMod p) i + 1 := by
        simpa using quadraticChar_card_sqrts hf i
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact_mod_cast eq
    have eq : (∑ k : ZMod p with k^2=i, ZMod.stdAddChar (k^2 * u)) =
        ∑ _k : ZMod p with _k^2=i, ZMod.stdAddChar (i * u) := by
      apply sum_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2]
    rw [eq, sum_const, nsmul_eq_mul, aux, add_mul,one_mul]
  have flip :
      ∃ a : ZMod p, a ≠ 0 ∧ ∀ u : ZMod p, lin (a*u) = -lin u := by
    have ch : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' ch
    let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    have ha' : χ a = -1 := by simp [χ, MulChar.ringHomComp_apply,ha]
    have inv : χ⁻¹ = χ := ((quadraticChar_isQuadratic _).comp _).inv
    refine ⟨a, a.ne_zero, ?_⟩
    intro u
    have hs : g (a*u) = -g u := by
      have f := gaussSum_mulShift_eq χ (ZMod.stdAddChar.mulShift u) a
      rw [inv,ha', neg_one_mul, AddChar.mulShift_mulShift] at f
      rw [asMul,asMul]
      simpa only [mul_comm u] using f
    dsimp only [lin]
    rw [hs,Complex.neg_re,Complex.neg_im]
    ring
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨flip, ?_, ?_⟩
  · simp [quad, AddChar.map_zero_eq_one, ZMod.card, hn]
  · intro u hu
    constructor
    · dsimp only [quad,lin]
      rw [squares u hu]
    · dsimp only [lin]
      rw [div_pow,trace_sq u hu]
      field_simp


-- A nonsquare permutes the nonzero arguments in opposite-sign pairs of values.
lemma average_formula (p : ℕ) [Fact p.Prime] (lin quad : ZMod p → ℝ)
    (flip : ∃ a : ZMod p, a ≠ 0 ∧ ∀ u, lin (a*u) = -lin u)
    (hz : quad 0 = 1)
    (basics : ∀ u, u ≠ 0 → quad u = lin u ∧ lin u ^ 2 = 1/(p:ℝ)) :
    2 * ∑ u : ZMod p, Real.log (1 + quad u) =
      2 * Real.log 2 + ((p:ℝ)-1) * Real.log (1 - 1/(p:ℝ)) := by
  obtain ⟨a,ha,anti⟩ := flip
  let L := fun u : ZMod p => Real.log (1 + quad u)
  have ep := Equiv.sum_comp (Equiv.mulLeft₀ a ha) L
  change (∑ u, L (a*u)) = ∑ u, L u at ep
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have tot : (∑ u, (L u + L (a*u))) = 2 * ∑ u, L u := by
    rw [sum_add_distrib,ep,two_mul]
  change 2 * ∑ u, L u = _
  rw [← tot,← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
  have pr : ∀ u ∈ univ.erase (0 : ZMod p), L u + L (a*u) = Real.log (1 - 1/(p:ℝ)) := by
    intro u h
    have hu := (mem_erase.mp h).1
    obtain ⟨ho,hq⟩ := basics u hu
    have ht := (basics _ (mul_ne_zero ha hu)).1
    have hs : lin u ^ 2 < 1 := hq.trans_lt (div_lt_one (by linarith) |>.mpr hp)
    dsimp only [L]
    rw [ho,ht,anti,← Real.log_mul (by nlinarith) (by nlinarith), ← hq]
    congr 1
    ring
  rw [sum_congr rfl pr,sum_const, nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card,Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  dsimp only [L]
  rw [mul_zero,hz,one_add_one_eq_two]
  ring

lemma mean_exact_lower (p : ℕ) [Fact p.Prime] (lin quad : ZMod p → ℝ)
    (flip : ∃ a : ZMod p, a ≠ 0 ∧ ∀ u, lin (a*u) = -lin u)
    (hz : quad 0 = 1)
    (basics : ∀ u, u ≠ 0 → quad u = lin u ∧ lin u ^ 2 = 1/(p:ℝ)) :
    Real.log 2 - 1/2 ≤ ∑ u : ZMod p, Real.log (1 + quad u) := by
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (0:ℝ)<1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
  have lh := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hlt) (sub_nonneg.mpr hp.le)
  have a : ((p:ℝ)-1) * (1 - (1 - 1/(p:ℝ))⁻¹) = -1 := by
    have nz : (p:ℝ) ≠ 0 := by linarith
    have n1 : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  rw [a] at lh
  linarith [average_formula p lin quad flip hz basics]

lemma log_cubic (x : ℝ) (hx : x^2 ≤ 1/3) :
    Real.log (1+x) ≤ x - x^2/2 + 3*|x|^3 := by
  have h : |x| ≤ 2 / 3 := by nlinarith [sq_abs x]
  have hb : |-x| < 1 := by rw [abs_neg]; linarith
  have r := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hb 2)).2
  have h' : |x|^3 / (1-|x|) ≤ 3*|x|^3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ |x|^3 by positivity)]
  norm_num [sum_range_succ,abs_neg] at r
  linarith

lemma cubic_error (x y : ℝ) (hx : x^2 = 1/y) (hy : 0 < y) :
    |x|^3 = 1 / y ^ ((3:ℝ)/2) := by
  rw [Real.rpow_div_two_eq_sqrt _ hy.le, show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  have he : |x| = 1 / Real.sqrt y := by
    rw [← Real.sqrt_sq_eq_abs,hx,Real.sqrt_div (by norm_num),Real.sqrt_one]
  rw [he,div_pow,one_pow]

-- Away from the zero phase the two centered tests differ in this direction
-- by at most a summable error. The half-log terms cancel the first-order bias.
lemma discrepancy (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (lin quad : ZMod p → ℝ)
    (flip : ∃ a : ZMod p, a ≠ 0 ∧ ∀ u, lin (a*u) = -lin u)
    (hz : quad 0 = 1)
    (basics : ∀ u, u ≠ 0 → quad u = lin u ∧ lin u ^ 2 = 1/(p:ℝ))
    (u : ZMod p) (hu : u ≠ 0) :
    Real.log 2 / (2*p) - ((∑ k, Real.log (1 + quad k)) / p - Real.log (1 + quad u)) ≤
    (lin u - (∑ k, lin k) / p) - Real.log 2 / (2*p) + 3 * (1/(p:ℝ)^((3:ℝ)/2)) := by
  obtain ⟨ht,hs⟩ := basics u hu
  have pbig : (3:ℝ) ≤ p := by
    have := (Fact.out : p.Prime).two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have pos : 0 < (p:ℝ) := by linarith
  have small : lin u ^ 2 ≤ 1/3 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) pbig
  have price := log_cubic _ small
  rw [hs, cubic_error _ _ hs pos] at price
  have lower := div_le_div_of_nonneg_right (mean_exact_lower p lin quad flip hz basics) pos.le
  have lm : (∑ x, lin x) = 0 := by
    obtain ⟨a,ha,h⟩ := flip
    have e := Equiv.sum_comp (Equiv.mulLeft₀ a ha) lin
    change (∑ x, lin (a*x)) = ∑ x, lin x at e
    simp only [h,sum_neg_distrib] at e
    linarith
  rw [lm,zero_div,ht]
  rw [show (Real.log 2 - 1/2)/p = 2*(Real.log 2/(2*p))-1/(p:ℝ)/2 by ring] at lower
  linarith

-- Full-field second moment bounds for use in estimating the two discrepancies.
lemma linear_second_moment (p : ℕ) [Fact p.Prime] (L : ZMod p → ℝ)
    (flip : ∃ a : ZMod p, a ≠ 0 ∧ ∀ u, L (a*u) = -L u)
    (hs : ∀ u, u ≠ 0 → L u ^ 2 = 1/(p:ℝ)) :
    (∑ u, L u ^ 2) = ((p:ℝ) - 1) / p := by
  obtain ⟨a,_,hf⟩ := flip
  have hz := hf 0
  rw [mul_zero] at hz
  have hz' : L 0 = 0 := by linarith
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)),hz',zero_pow (by decide : 2 ≠ 0),add_zero]
  have he : ∀ u ∈ univ.erase (0 : ZMod p), L u ^ 2 = 1/(p:ℝ) :=
    fun u hu => hs u (mem_erase.mp hu).1
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card,Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]
  ring

lemma log_vector_bound (x : ℝ) (hx : x^2 ≤ 1/3) :
    (Real.log (1+x))^2 ≤ 9*x^2 := by
  have small : |x| ≤ 2/3 := by nlinarith [sq_abs x]
  have h : 0 < 1+x := by linarith [(abs_le.mp small).1]
  have up : Real.log (1+x) ≤ 3*|x| := by
    linarith [Real.log_le_sub_one_of_pos h,le_abs_self x,abs_nonneg x]
  have low : -(3*|x|) ≤ Real.log (1+x) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos h)
    rw [le_sub_comm,inv_eq_one_div, div_le_iff₀ h]
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp small).1 (abs_nonneg x),neg_le_abs x]
  nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr up)]

lemma quad_log_second (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (V L : ZMod p → ℝ)
    (hz : V 0 = 1) (hs : ∀ u, u ≠ 0 → V u = L u ∧ L u ^ 2 = 1/(p:ℝ)) :
    (∑ u, (Real.log (1 + V u))^2) ≤ 10 := by
  have hp : (3:ℝ) ≤ p := by
    have := (Fact.out : p.Prime).two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have h0 : 0 < (p:ℝ) := by linarith
  have b : (Real.log 2)^2 ≤ 1 := by
    nlinarith [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have each : ∀ u ∈ univ.erase (0 : ZMod p), (Real.log (1 + V u))^2 ≤ 9*(1/(p:ℝ)) := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := hs u (mem_erase.mp hu).1
    rw [h₁,← h₂]
    exact log_vector_bound _ (h₂.trans_le (one_div_le_one_div_of_le (by norm_num) hp))
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)),hz,one_add_one_eq_two]
  apply le_trans (add_le_add (sum_le_sum each) b)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]
  field_simp
  linarith
lemma head_bound (f : ℕ → ℝ) (K : ℕ)
    (h : ∀ i : ℕ, K ≤ i → (2*i+1).Prime → f i ≤ 0)
    (n : ℕ) (hn : K ≤ n) :
    ∑ i ∈ ((range n).filter fun i => (2*i+1).Prime), f i ≤ ∑ i ∈ ((range K).filter fun i => (2*i+1).Prime), f i := by
  have e : ∑ i ∈ ((range n).filter fun i => (2*i+1).Prime) \ ((range K).filter fun i => (2*i+1).Prime), f i ≤ 0 := by
    apply sum_nonpos
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hp := (mem_filter.mp h₁).2
    exact h i (le_of_not_gt (fun l => h₂ (mem_filter.mpr ⟨mem_range.mpr l,hp⟩))) hp
  rw [sum_sdiff_eq_sub (filter_subset_filter _ (range_mono hn))] at e
  exact sub_nonpos.mp e

-- Isolate a possible finite exceptional prefix and sum the cubic remainders.
lemma transfer_crit (a b : ℕ → ℝ) (K : ℕ)
    (hab : ∀ i : ℕ, K ≤ i → (2*i+1).Prime →
      b i ≤ a i + 3 * (1 / (↑(2*i+1 : ℕ) : ℝ)^((3:ℝ)/2)))
    (ha : ∃ C : ℝ, ∀ n : ℕ, (∑ i ∈ ((range n).filter fun i => (2*i+1).Prime), a i) ≤ C)
    (hb : ∀ M : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M < ∑ i ∈ ((range n).filter fun i => (2*i+1).Prime), b i) : False := by
  let e := fun i : ℕ => 3 * (1 / (↑(2*i+1 : ℕ) : ℝ)^((3:ℝ)/2))
  have summ : Summable e :=
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3:ℝ)/2)).comp_injective
      (i:=fun i : ℕ => 2*i+1) (by intro i j h;dsimp at h;omega)).mul_left 3
  let f := fun i => b i - (a i + e i)
  let T := ∑ i ∈ ((range K).filter fun i => (2*i+1).Prime), f i
  obtain ⟨C,hC⟩ := ha
  obtain ⟨n,hn,hbn⟩ := hb (T+C+∑' i, e i) K
  have hcut : ∑ i ∈ ((range n).filter fun i => (2*i+1).Prime), f i ≤ T :=
    head_bound f K (fun i hi hp => sub_nonpos.mpr (hab i hi hp)) n hn
  dsimp only [f] at hcut
  rw [sum_sub_distrib,sum_add_distrib] at hcut
  have he := summ.sum_le_tsum ((range n).filter fun i => (2*i+1).Prime) (by intro i _; dsimp [e]; positivity)
  linarith [hC n]

theorem main : H1 → H2 → OMA.R_mo_445553_R1.H2 := by
  intro left right finite
  obtain ⟨K,hK⟩ := finite.bddAbove
  unfold H1 at left
  unfold H2 at right
  refine transfer_crit _ _ (K+1) ?_ left right
  intro i hi hp
  have : Fact (2*i+1).Prime := ⟨hp⟩
  have odd : 2*i+1 ≠ 2 := by omega
  obtain ⟨flip,base,square⟩ := phase_laws (2*i+1) odd
  let u : ZMod (2*i+1) := ∑ j ∈ range i, (↑(2*j+1 : ℕ) : ZMod (2*i+1))⁻¹
  have nz : u ≠ 0 := by
    intro zero
    have hw := odd_reciprocals i hp zero
    have : 2*i+1 ≤ K := hK ⟨hp,by simpa using hw⟩
    omega
  exact discrepancy (2*i+1) odd _ _ flip base square u nz

end OMA.R_mo_445553_R1_H2_R1
