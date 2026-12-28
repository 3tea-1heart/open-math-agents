import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2 of step arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2

/-
For m = 3k+1 and weight one, prove strict descent from k to k+1
whenever l ≥ 8 and (k+1)^2 ≥ 2 l^3. Thus for each such l the remaining
check has fewer than sqrt(2) l^(3/2) indices. No unproved estimates
on complete power sums are used.

Write h = 1/(k+1), p = l, z = 1-2ih, x = z^2. At a single binomial
coefficient set s and t to the even part and z times the odd part of
(1+z)^p. The tilt lemma propagates two remainder estimates in p.
A polynomial correction of degrees one, three and five in z-h has
zero mean in the short row. Its symmetrized form cancels the leading
losses from the pointwise remainder, giving the second-order growth
bound. The last term of the numerator is treated separately.

The first-order tilt and prefix arguments originate in the parent
problem notes by @MonMothma1ABY, in particular #3201075.
-/


open Finset
namespace GP

-- A certificate for the even and odd parts of the binomial tilt.
set_option maxHeartbeats 1200000 in
lemma tilt_step (p x s t : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : t ≤ p*x*s)
    (hw : p*x*s-t ≤ (p^2-1)/3*x*t)
    (he : (p^2-1)/3*x*t-(p*x*s-t) ≤ p^4/20*x^2*t)
    (hv : (p-1)*(p-2)*(p+1)/24*x*t - (1-s+(p-1)/2*t) ≤ p^5/100*x^2*t) :
    let q := p+1
    let a := s+t
    let b := t+x*s
    b ≤ q*x*a ∧ q*x*a-b ≤ (q^2-1)/3*x*b ∧
    (q^2-1)/3*x*b-(q*x*a-b) ≤ q^4/20*x^2*b ∧
    (q-1)*(q-2)*(q+1)/24*x*b - (1-a+(q-1)/2*b) ≤ q^5/100*x^2*b := by
  dsimp only
  have hp0 : 0 ≤ p := by linarith
  have h₂ : 0 ≤ p^2-1 := by nlinarith
  have h₃ : 0 ≤ p-1 := by linarith
  have ha : 0 ≤ (p+1)*x*t := by positivity
  have hb := mul_le_mul_of_nonneg_left hu (show 0 ≤ (p+2)/3*x by positivity)
  have hc := mul_le_mul_of_nonneg_left hw (show 0 ≤ (p+2)/3*x by positivity)
  have hd := mul_le_mul_of_nonneg_left hw (show 0 ≤ (p-1)*(p+2)/24*x by positivity)
  have h4 : p^4/20 + (p+2)/3*((p^2-1)/3) ≤ (p+1)^4/20 := by
    linarith only [hp0, sq_nonneg p, show 0 ≤ p^3 by positivity]
  have h5 : p^5/100 + p^4/40 + (p-1)*(p+2)/24*((p^2-1)/3) ≤ (p+1)^5/100 := by
    linarith only [hp, sq_nonneg p, show 0 ≤ p^3 by positivity, show 0 ≤ p^4 by positivity]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hu, ha]
  · linarith only [hw,hb]
  · linarith only [he,hc,mul_le_mul_of_nonneg_right h4 (show 0 ≤ x^2*t by positivity),
      show 0 ≤ (p+1)^4/20*x^3*s by positivity]
  · linarith only [hv,he,hd,mul_le_mul_of_nonneg_right h5 (show 0 ≤ x^2*t by positivity),
      show 0 ≤ (p+1)^5/100*x^3*s by positivity]

set_option maxHeartbeats 800000 in
lemma tilt (z : ℝ) (l : ℕ) (hl : 1 ≤ l) :
    let p := (l : ℝ)
    let x := z^2
    let s := ((1+z)^l+(1-z)^l)/2
    let t := z*((1+z)^l-(1-z)^l)/2
    0 ≤ s ∧ 0 ≤ t ∧ t ≤ p*x*s ∧ p*x*s-t ≤ (p^2-1)/3*x*t ∧
    (p^2-1)/3*x*t-(p*x*s-t) ≤ p^4/20*x^2*t ∧
    (p-1)*(p-2)*(p+1)/24*x*t - (1-s+(p-1)/2*t) ≤ p^5/100*x^2*t := by
  induction l, hl using Nat.le_induction with
  | base =>
    dsimp only
    push_cast
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [sq_nonneg z,show 0 ≤ z^6 by positivity]
  | succ j hj ih =>
    rcases ih with ⟨hs,ht,hu,hw,he,hv⟩
    have eqs : ((1+z)^(j+1)+(1-z)^(j+1))/2 =
        ((1+z)^j+(1-z)^j)/2 + z*((1+z)^j-(1-z)^j)/2 := by rw [pow_succ,pow_succ]; ring
    have eqt : z*((1+z)^(j+1)-(1-z)^(j+1))/2 =
        z*((1+z)^j-(1-z)^j)/2 + z^2*(((1+z)^j+(1-z)^j)/2) := by rw [pow_succ,pow_succ]; ring
    dsimp only
    rw [eqs,eqt,Nat.cast_succ]
    exact ⟨add_nonneg hs ht, add_nonneg ht (mul_nonneg (sq_nonneg z) hs),
      tilt_step _ _ _ _ (by exact_mod_cast hj) (sq_nonneg z) hs ht hu hw he hv⟩

-- The plus tilt shifts the row down by one. Centering the short row
-- forces the first, third and fifth odd moments to vanish.
lemma centered (k l : ℕ) (h : ℝ) (hh : ((k:ℝ)+1)*h=1)
    (d : ℕ) (hd : Odd d) :
    ∑ i ∈ range (k+1), (k.choose i:ℝ)^l * ((1-2*i*h)-h)^d = 0 := by
  let f (i : ℕ) := (k.choose i:ℝ)^l * ((1-2*i*h)-h)^d
  have he : ∑ i ∈ range (k+1), f (k+1-1-i) = ∑ i ∈ range (k+1), -f i := by
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by simpa using hi
    have eq : (1-2*((k-i:ℕ):ℝ)*h)-h = -((1-2*i*h)-h) := by
      rw [Nat.cast_sub hik]; linarith
    unfold f
    rw [Nat.add_sub_cancel, Nat.choose_symm hik, eq,hd.neg_pow, mul_neg]
  rw [sum_range_reflect,sum_neg_distrib] at he
  change ∑ i ∈ range (k+1), f i = 0
  linarith

lemma tilt_sum (k l : ℕ) (hl : 1 ≤ l) (h : ℝ) (hh : ((k:ℝ)+1)*h=1) (f : ℝ → ℝ) :
    ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l *
        (((1+(1-2*i*h))^l * f (1-2*i*h) + (1-(1-2*i*h))^l * f (-(1-2*i*h)))/2) =
      2^l * ∑ i ∈ range (k+1), (k.choose i:ℝ)^l * f (1-2*i*h) := by
  let g (i : ℕ) := ((k+1).choose i:ℝ)^l * ((1+(1-2*i*h))^l * f (1-2*i*h))
  have he : ∑ i ∈ range (k+2), g i = 2^l * ∑ i ∈ range (k+1),
      (k.choose i:ℝ)^l * f (1-2*i*h) := by
    rw [show k+2 = k+1+1 by rfl, sum_range_succ,mul_sum]
    have e : g (k+1) = 0 := by
      have a : 1+(1-2*((k+1:ℕ):ℝ)*h)=0 := by push_cast; linarith
      simp only [g,a,zero_pow (show l ≠ 0 by omega),zero_mul,mul_zero]
    rw [e,add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k+1 := le_of_lt (mem_range.mp hi)
    have ch : (k.choose i:ℝ)*((k:ℝ)+1) = ((k+1).choose i:ℝ) * ((k:ℝ)+1-i) := by
      have w := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_mul_succ_eq k i)
      push_cast [Nat.cast_sub hik] at w
      exact w
    have b : ((k+1).choose i:ℝ) * (1+(1-2*i*h)) = 2*(k.choose i:ℝ) := by
      linear_combination -2*((k+1).choose i:ℝ)*hh + 2*(k.choose i:ℝ)*hh - 2*h*ch
    unfold g
    rw [← mul_assoc, ← mul_pow, b,mul_pow,mul_assoc]
  rw [← he]
  have e2 : (∑ i ∈ range (k+2), (g i + g (k+2-1-i))/2) = ∑ i ∈ range (k+2), g i := by
    rw [← sum_div,sum_add_distrib,sum_range_reflect]; ring
  refine Eq.trans ?_ e2
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp hi)
  have a : 1-2*((k+1-i:ℕ):ℝ)*h = -(1-2*i*h) := by
    rw [Nat.cast_sub hik]; push_cast; linarith
  unfold g
  rw [show k+2-1 = k+1 by omega, Nat.choose_symm hik,a,← sub_eq_add_neg]
  ring

set_option maxHeartbeats 1500000 in
lemma envelope (p h a b d x s t : ℝ) (hp : 1 ≤ p) (hh : 0 ≤ h) (hph : p*h ≤ 1/4)
    (ha : a = (p-1)*(p-2)*(p+1)/24) (hb : b = p^4/100)
    (hd : d = a - 10*h*b) (hd0 : 0 ≤ d)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : t ≤ p*x*s) (hw : p*x*s-t ≤ (p^2-1)/3*x*t)
    (hv : (p-1)*(p-2)*(p+1)/24*x*t - (1-s+(p-1)/2*t) ≤ p^5/100*x^2*t) :
    (p*(1-(p-1)*h/2)+d*(3*h^2-2*p*h^3))*s +
      (-p*(p-1)/2+40*h^3*p*b+3*h*d)*(t-h*s) +
      d*p*(x*t-3*h*x*s+2*h^3*s) -
      2*p^2*b*(x^2*t-5*h*x^2*s+20*h^3*x*s-16*h^5*s) ≤ p := by
  have hp0 : 0 ≤ p := by linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hu3 : 3*h*t-2*p*h^3*s ≤ p*x*t-p*(x*t-3*h*x*s+2*h^3*s) := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*h by positivity)]
  have hu5 : p*x^2*t ≤ 2*p*(x^2*t-5*h*x^2*s+20*h^3*x*s-16*h^5*s) +
      10*h*x*t-40*h^3*(t-h*s) := by
    have h₁ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 10*h*x by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 40*h^3 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hph (show 0 ≤ p*x^2*t by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hph (show 0 ≤ h^4*s by positivity)
    linarith only [h₁,h₂,h₃,h₄,show 0 ≤ h*x^2*t by positivity,
      show 0 ≤ p*x^2*t by positivity,show 0 ≤ h^4*s by positivity]
  rw [← ha, show p^5/100 = p*b by rw [hb]; ring] at hv
  linarith only [mul_le_mul_of_nonneg_left hv hp0,
    mul_le_mul_of_nonneg_left hu3 hd0,
    mul_le_mul_of_nonneg_left hu5 (mul_nonneg hp0 hb0),
    congrArg (fun u : ℝ => u*p*x*t) hd]

set_option maxHeartbeats 1800000 in
lemma growth (k l : ℕ) (hl : 1 ≤ l) (p h a b d : ℝ) (hp : p=l) (hh : ((k:ℝ)+1)*h=1)
    (hh0 : 0 ≤ h) (hph : p*h ≤ 1/4)
    (ha : a = (p-1)*(p-2)*(p+1)/24) (hb : b = p^4/100)
    (hd : d = a - 10*h*b) (hd0 : 0 ≤ d) :
    (p*(1-(p-1)*h/2)+d*(3*h^2-2*p*h^3)) * 2^l *
      (∑ i ∈ range (k+1), (k.choose i:ℝ)^l) ≤
    p * ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l := by
  let C := p*(1-(p-1)*h/2)+d*(3*h^2-2*p*h^3)
  let D := -p*(p-1)/2+40*h^3*p*b+3*h*d
  let E := d*p
  let F := -2*p^2*b
  let f (z : ℝ) := C + D*(z-h) + E*((z-h)^3-3*h^2*(z-h)) +
    F*((z-h)^5-10*h^2*(z-h)^3+25*h^4*(z-h))
  have hf (z : ℝ) : f z = C + D*(z-h) + E*(z^3-3*h*z^2+2*h^3) +
      F*(z^5-5*h*z^4+20*h^3*z^2-16*h^5) := by unfold f; ring
  have drop : (∑ i ∈ range (k+1), (k.choose i:ℝ)^l * f (1-2*i*h)) =
      C * ∑ i ∈ range (k+1), (k.choose i:ℝ)^l := by
    have h1 := centered k l h hh 1 (by decide)
    rw [show (fun i : ℕ => (k.choose i:ℝ)^l * ((1-2*i*h)-h)^1) =
      fun i : ℕ => (k.choose i:ℝ)^l * ((1-2*i*h)-h) by funext; rw [pow_one]] at h1
    have h3 := centered k l h hh 3 (by decide)
    have h5 := centered k l h hh 5 (by decide)
    let g (i : ℕ) := (k.choose i:ℝ)^l
    let u (i : ℕ) := 1-2*(i:ℝ)*h-h
    have eq (i : ℕ) : (k.choose i:ℝ)^l * f (1-2*i*h) =
        C*g i + (D-3*h^2*E+25*h^4*F)*(g i*u i) +
        (E-10*h^2*F)*(g i*u i^3) + F*(g i*u i^5) := by
      unfold f g u; ring
    simp_rw [eq]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum]
    dsimp only [g,u]
    rw [h1,h3,h5]; ring
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast hl
  rw [show p*(1-(p-1)*h/2)+d*(3*h^2-2*p*h^3) = C from rfl,
    mul_comm C, mul_assoc,← drop,← tilt_sum k l hl h hh f,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm p]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let z := 1-2*(i:ℝ)*h
  let s := ((1+z)^l+(1-z)^l)/2
  let t := z*((1+z)^l-(1-z)^l)/2
  have hz : ((1+z)^l*f z + (1-z)^l*f (-z))/2 =
      C*s+D*(t-h*s)+E*(z^2*t-3*h*z^2*s+2*h^3*s)+
      F*((z^2)^2*t-5*h*(z^2)^2*s+20*h^3*z^2*s-16*h^5*s) := by
    rw [hf,hf]; unfold s t; ring
  refine hz.trans_le ?_
  rcases tilt z l hl with ⟨hs,ht,hu,hw,_,hv⟩
  rw [← hp] at hu hw hv
  have q := envelope p h a b d _ _ _ hp1 hh0 hph ha hb hd hd0 (sq_nonneg z) hs ht hu hw hv
  dsimp only [C,D,E,F]
  rw [neg_mul (2:ℝ),neg_mul (2*p^2),neg_mul (2*p^2*b),← sub_eq_add_neg]
  exact q

-- Weighted telescoping of the truncated row, following the estimate in
-- @MonMothma1ABY's note 3201075 on the parent question.
set_option maxHeartbeats 1400000 in
lemma prefix_bound (k l : ℕ) (hl : 1 ≤ l) (h : ℝ) (hh : ((k:ℝ)+1)*h=1) (hh0 : 0 ≤ h) :
    (2:ℝ)^l * ((3*k+1).choose k:ℝ)^l ≤
      (2^l-1+4*l*h)*(∑ i ∈ range (k+1), ((3*k+1).choose i:ℝ)^l) := by
  let w (i : ℕ) := ((3*k+1).choose i:ℝ)^l
  let v (i : ℕ) := if i = 0 then (0:ℝ) else w (i-1)
  let u (i : ℕ) := (k:ℝ)+1-i
  have w0 (i) : 0 ≤ w i := by unfold w; positivity
  have b (i : ℕ) (hi : i ∈ range (k+1)) :
      2*v i ≤ w i ∧ w i - 2^l*v i ≤ 2*l*h*(u i*w i) := by
    cases i with
    | zero =>
      have hh1 : 1 ≤ (l:ℝ) := by exact_mod_cast hl
      have hw : 1 ≤ 2*l*h*((k:ℝ)+1) := by
        linarith only [hh1,congrArg (fun a : ℝ => (l:ℝ)*a) hh]
      simp only [v,if_true,u,Nat.cast_zero,sub_zero,mul_zero]
      rw [← mul_assoc]
      exact ⟨w0 0,le_mul_of_one_le_left (w0 0) hw⟩
    | succ i =>
      have ik : i+1 ≤ k := by simpa using hi
      have hik : (i:ℝ)+1 ≤ k := by exact_mod_cast ik
      let q := 2*((i:ℝ)+1)/(3*k+1-i)
      have pos : 0 < 3*(k:ℝ)+1-i := by linarith
      have q0 : 0 ≤ q := div_nonneg (by positivity) pos.le
      have q1 : q ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
      have qa : 1-q ≤ 2*h*u (i+1) := by
        rw [sub_le_comm]
        apply (le_div_iff₀ pos).mpr
        unfold u
        push_cast
        have hi0 : 0 ≤ (k:ℝ)-i-1 := by linarith
        linarith only [show 0 ≤ h*((k:ℝ)-i-1)^2 by positivity,hi0,hh,
          congrArg (fun a : ℝ => a*((k:ℝ)-i-1)) hh,
          show 0 ≤ h*((k:ℝ)-i-1) by positivity]
      have eq : q*((3*k+1).choose (i+1):ℝ) = 2*((3*k+1).choose i:ℝ) := by
        have ch := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_succ_right_eq (3*k+1) i)
        push_cast [Nat.cast_sub (show i ≤ 3*k+1 by omega)] at ch
        unfold q
        rw [div_mul_eq_mul_div,div_eq_iff pos.ne']
        linarith only [ch]
      have e : 2^l*v (i+1) = q^l*w (i+1) := by
        simp only [v,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,w,← mul_pow,eq]
      have hq := one_add_mul_le_pow (a:=q-1) (by linarith) l
      rw [show 1+(q-1)=q by ring] at hq
      constructor
      · apply le_trans _ (e.trans_le (mul_le_of_le_one_left (w0 _) (pow_le_one₀ q0 q1)))
        apply mul_le_mul_of_nonneg_right _ (by simp [v,w])
        simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hl
      · rw [e,← one_sub_mul,← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (w0 _)
        linarith only [hq,mul_le_mul_of_nonneg_left qa (Nat.cast_nonneg (α:=ℝ) l)]
  have vs : ∑ i ∈ range (k+1), v i = ∑ i ∈ range k, w i := by
    rw [sum_range_succ']; simp [v]
  have ws : ∑ i ∈ range (k+1), u i*v i =
      (∑ i ∈ range (k+1), u i*w i) - ∑ i ∈ range (k+1), w i := by
    rw [sum_range_succ',← sum_sub_distrib,sum_range_succ]
    have eq (i : ℕ) : u (i+1)*v (i+1) = u i*w i - w i := by
      simp [u,v]; ring
    simp only [eq,v,if_true,mul_zero,add_zero]
    have uk : u k = 1 := by unfold u; ring
    rw [uk,one_mul,sub_self,add_zero]
  have hW : (∑ i ∈ range (k+1), u i*w i) ≤ 2*∑ i ∈ range (k+1), w i := by
    have h1 : 2*∑ i ∈ range (k+1), u i*v i ≤ ∑ i ∈ range (k+1), u i*w i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hik : (i:ℝ) ≤ k := by exact_mod_cast (show i ≤ k by simpa using hi)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (b i hi).1 (by unfold u; linarith)
    rw [ws] at h1
    linarith
  have est := sum_le_sum (s := range (k+1)) (fun i hi => (b i hi).2)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,vs] at est
  have eq := sum_range_succ w k
  change 2^l*w k ≤ (2^l-1+4*l*h)*∑ i ∈ range (k+1), w i
  linarith only [est,mul_le_mul_of_nonneg_left hW (show 0 ≤ 2*(l:ℝ)*h by positivity),
    congrArg (fun a : ℝ => (2:ℝ)^l*a) eq]

lemma quadratic (l : ℕ) (h : ℝ) (h0 : 0 ≤ h) (h2 : h ≤ 2) :
    (1-h/2)^l ≤ 1 - l*h/2 + l*((l:ℝ)-1)*h^2/8 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ,Nat.cast_succ]
    apply le_trans (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1-h/2))
    have hp : 0 ≤ (l:ℝ)*((l:ℝ)-1) := by
      by_cases h : l=0
      · simp [h]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    linarith only [mul_nonneg hp (show 0 ≤ h^3 by positivity)]

lemma two_pow (l : ℕ) (hl : 8 ≤ l) : 18*(l:ℝ) ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,show (8:ℝ) ≤ j by exact_mod_cast hj]

set_option maxHeartbeats 900000 in
lemma scalar (l : ℕ) (hl : 8 ≤ l) (p h a b d : ℝ) (hp : p=l)
    (hh0 : 0 < h)
    (ha : a = (p-1)*(p-2)*(p+1)/24) (hb : b = p^4/100)
    (hd : d = a - 10*h*b)
    (hw : p^3*h^2 ≤ 1/2) :
    p*h ≤ 1/4 ∧ 0 ≤ d ∧
    p*(1+(1-h/2)^l*(2^l-1+4*p*h)) <
    (p*(1-(p-1)*h/2)+d*(3*h^2-2*p*h^3))*2^l := by
  have hp8 : 8 ≤ p := by rw [hp]; exact_mod_cast hl
  have hp0 : 0 < p := by linarith
  have hph : p*h ≤ 1/4 := by
    have hz : (p*h)^2 ≤ (1/4:ℝ)^2 := by
      linarith only [hw, mul_le_mul_of_nonneg_right hp8 (show 0 ≤ p^2*h^2 by positivity)]
    nlinarith
  have h2 : h ≤ 2 := by nlinarith
  have hd0 : 0 ≤ d := by
    rw [hd,ha,hb]
    linarith only [mul_le_mul_of_nonneg_right hph (show 0 ≤ p^3 by positivity),
      mul_le_mul_of_nonneg_right hp8 (show 0 ≤ p^2 by positivity),
      mul_le_mul_of_nonneg_right hp8 hp0.le,hp0]
  refine ⟨hph,hd0,?_⟩
  have hq : p*((1-h/2)^l + h/4) < p*(1-(p-1)*h/2)+d*(3*h^2-2*p*h^3) := by
    have hq1 := quadratic l h hh0.le h2
    rw [← hp] at hq1
    have e : 2*a*p ≤ p^4/12 := by
      rw [ha]
      linarith only [mul_le_mul_of_nonneg_right hp8 hp0.le,
        show 0 ≤ p^3 by positivity,hp0]
    rw [hd,hb,ha]
    rw [ha] at e
    linarith only [mul_le_mul_of_nonneg_left hq1 hp0.le,
      mul_le_mul_of_nonneg_right e (show 0 ≤ h^3 by positivity),
      mul_le_mul_of_nonneg_right hph (show 0 ≤ p*h by positivity),
      mul_le_mul_of_nonneg_right hw (show 0 ≤ p*h by positivity),
      mul_le_mul_of_nonneg_right hp8 (show 0 ≤ p*h^2 by positivity),
      show 0 < p*h by positivity,show 0 ≤ h^2 by positivity,show 0 ≤ p^5*h^4 by positivity]
  have ht := two_pow l hl
  rw [← hp] at ht
  have hb1 : 1-p*h/2 ≤ (1-h/2)^l := by
    have eq := one_add_mul_le_pow (a:=-h/2) (by linarith) l
    rw [← hp,show 1+ -h/2 = 1-h/2 by ring] at eq
    linarith
  have hb2 : (1-h/2)^l ≤ 1 := pow_le_one₀ (show 0 ≤ 1-h/2 by linarith) (show 1-h/2 ≤ 1 by linarith)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hq (show 0 < (2:ℝ)^l by positivity))
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ p*h by positivity),
    mul_le_mul_of_nonneg_left hb1 hp0.le,
    mul_le_mul_of_nonneg_left hb2 (show 0 ≤ p^2*h by positivity)]

lemma positive_sum (n k l : ℕ) : 0 < ∑ i ∈ range (k+1), (n.choose i:ℝ)^l := by
  apply sum_pos'
  · intros; positivity
  · exact ⟨0,by simp,by simp⟩

set_option maxHeartbeats 1200000 in
theorem descent (k l : ℕ) (hl : 8 ≤ l) (hk : 2*l^3 ≤ (k+1)^2) :
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 1), (k.choose i) ^ l) <
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 2), ((k+1).choose i) ^ l) := by
  let p : ℝ := l
  let h : ℝ := ((k:ℝ)+1)⁻¹
  let a := (p-1)*(p-2)*(p+1)/24
  let b := p^4/100
  let d := a - 10*h*b
  let Q := 1-h/2
  let C := p*(1-(p-1)*h/2)+d*(3*h^2-2*p*h^3)
  let U := ∑ i ∈ range (k+1), ((3*k+1).choose i:ℝ)^l
  let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
  let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
  let Y := ∑ i ∈ range (k+2), ((3*k+1).choose i:ℝ)^l
  have hl' : 1 ≤ l := by omega
  have hp : 0 < p := by unfold p; positivity
  have hh : ((k:ℝ)+1)*h=1 := mul_inv_cancel₀ (by positivity)
  have hh0 : 0 < h := by unfold h; positivity
  have hw : p^3*h^2 ≤ 1/2 := by
    have hi : 2*p^3 ≤ ((k:ℝ)+1)^2 := by unfold p; exact_mod_cast hk
    have he : ((k:ℝ)+1)^2*h^2 = 1 := by rw [← mul_pow,hh,one_pow]
    linarith only [he,mul_le_mul_of_nonneg_right hi (sq_nonneg h)]
  obtain ⟨hph,hd0,hc⟩ := scalar l hl p h a b d rfl hh0 rfl rfl rfl hw
  have hg : C*2^l*V ≤ p*W := growth k l hl' p h a b d rfl hh hh0.le hph rfl rfl rfl hd0
  have hu : 0 < U := positive_sum _ _ _
  have hv : 0 < V := positive_sum _ _ _
  have e : ((3*k+1).choose (k+1):ℝ) = Q*(2*((3*k+1).choose k:ℝ)) := by
    have ch := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_succ_right_eq (3*k+1) k)
    push_cast [Nat.cast_sub (show k ≤ 3*k+1 by omega)] at ch
    unfold Q
    linear_combination h*ch + (2*((3*k+1).choose k:ℝ)-((3*k+1).choose (k+1):ℝ))*hh
  have hq : 0 ≤ Q := by
    have h1 : h ≤ 1 := by nlinarith [show (0:ℝ) ≤ k by positivity]
    unfold Q; linarith
  have hy : Y ≤ (1+Q^l*(2^l-1+4*p*h))*U := by
    unfold Y
    rw [sum_range_succ,e,mul_pow,mul_pow,add_mul,one_mul,mul_assoc (Q^l)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prefix_bound k l hl' h hh hh0.le)
      (pow_nonneg hq _))
  have cm : p*(1+Q^l*(2^l-1+4*p*h)) < C*2^l := hc
  have cmp : p*Y < C*2^l*U := by
    exact (mul_le_mul_of_nonneg_left hy hp.le).trans_lt
      (by simpa only [mul_assoc] using mul_lt_mul_of_pos_right cm hu)
  have goal : Y*V < U*W := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_lt_mul_of_pos_right cmp hv,mul_le_mul_of_nonneg_right hg hu.le]
  unfold Y V U W at goal
  exact_mod_cast goal

end GP

def H1 : Prop := ∀ l k : ℕ, 4 ≤ l → 1 ≤ k → l < 8 →
  (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 1), (k.choose i) ^ l)

def H2 : Prop := ∀ l k : ℕ, 8 ≤ l → 1 ≤ k → (k+1)^2 < 2*l^3 →
  (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 1), (k.choose i) ^ l)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro h₁ h₂ l k hl hk
  by_cases h : l < 8
  · exact h₁ l k hl hk h
  have he : 8 ≤ l := by omega
  rcases lt_or_ge ((k+1)^2) (2*l^3) with ht | ht
  · exact h₂ l k he hk ht
  · exact (GP.descent k l he ht).ne'

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2
