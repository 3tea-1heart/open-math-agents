import OMAReductions.R_mo_446494_R3_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction mo-446494.R3.H2.R1.H2.R1.H1.R1.H2.R1 of step mo-446494.R3.H2.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-
Write z = s^(k+1), u = a-b, v = a+b. The condition k > 0 implies
z divides wuv. Cancel the common part of z and w. By noTie from
the earlier reduction, the remaining denominator vanishes at zero
modulo three. It divides uv and has a prime factor f with this same
vanishing. The grid excludes a simple zero of f by successive lifts.
Thus f has degree at least two and divides one of the contrasts.

Completing the square eliminates w. Positivity at infinity bounds
both contrast degrees from below. If f^k divides both contrasts,
remove it from each. At a simple prime factor of s, the quotients
are both prime to f by parity of the multiplicity in a square.
Otherwise orient the contrasts and remove f from just the first.
The two remaining nonsquare statements are sufficient conditions.
For fixed s and the contrasts, no search for w is needed.
-/

namespace OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H2_R1

open Polynomial
open OMA.R_mo_446494_R3_H2_R1_H2_R1 (threePrime noTie ndThreeTwo dvd3coeff)

/-- A prime factor f has been removed from one contrast.
The other contrast has multiplicity less than k at f. -/
def H1 : Prop :=
  ∀ (p k n : ℕ) (c : ℤ) (f r u v : ℤ[X]),
    let s := f*r
    let m := p*(k+1)
    let E := s^3-16*(3*X+4)*C ((3:ℤ)^p*c)^3
    let G := fun a : ℤ[X] =>
      ¬ 3 ∣ a ∧ (k+1)*s.natDegree ≤ a.natDegree ∧
      (∀ j : ℕ, ∃ x : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (x:ℚ)) ∧
      ∀ j : ℕ, (3:ℤ)^(n+1+m+1) ∣ a.eval (3*(j:ℤ))
    (3 ≤ p ∧ 0 < k ∧ (∃ j : ℕ, k+1=2^j) ∧ ¬ (3:ℤ) ∣ c ∧ ¬ 3 ∣ s ∧
      Prime f ∧ 3 ∣ f.eval 0 ∧ 3 ∣ f.coeff 1 ∧ 2 ≤ f.natDegree ∧
      (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i) ∧
      (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
        (3:ℤ) ∣ v - ((j:ℤ)+4)*c) ∧
      (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) →
    G (f*u) → G v → ¬ 3 ∣ (f*u+v) → ¬ 3^(n+1) ∣ (f*u-v) →
    ¬ f^k ∣ v →
    ¬ IsSquare ((u*v)^2-4*3^(2*n+2)*(f^k*r^(k+1))^2*
      ((f*u)^2+v^2+4*3^(2*n+1)*s^(2*k-1)*E))

/-- The common power f^k has been removed from both contrasts.
For a simple factor of s, neither quotient is divisible by f. -/
def H2 : Prop :=
  ∀ (p k n : ℕ) (c : ℤ) (f r u v : ℤ[X]),
    let s := f*r
    let m := p*(k+1)
    let E := s^3-16*(3*X+4)*C ((3:ℤ)^p*c)^3
    let G := fun a : ℤ[X] =>
      ¬ 3 ∣ a ∧ (k+1)*s.natDegree ≤ a.natDegree ∧
      (∀ j : ℕ, ∃ x : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (x:ℚ)) ∧
      ∀ j : ℕ, (3:ℤ)^(n+1+m+1) ∣ a.eval (3*(j:ℤ))
    (3 ≤ p ∧ 0 < k ∧ (∃ j : ℕ, k+1=2^j) ∧ ¬ (3:ℤ) ∣ c ∧ ¬ 3 ∣ s ∧
      Prime f ∧ 3 ∣ f.eval 0 ∧ 3 ∣ f.coeff 1 ∧ 2 ≤ f.natDegree ∧
      (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i) ∧
      (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
        (3:ℤ) ∣ v - ((j:ℤ)+4)*c) ∧
      (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) →
    G (f^k*u) → G (f^k*v) → ¬ 3 ∣ (f^k*u+f^k*v) → ¬ 3^(n+1) ∣ (f^k*u-f^k*v) →
    (¬ f ∣ r → ¬ f ∣ u*v) →
    ¬ IsSquare ((u*v)^2-4*3^(2*n+2)*f*(r^(k+1))^2*
      (f*(u^2+v^2)+4*3^(2*n+1)*r^(2*k-1)*E))

private def initial (p k : ℕ) (c : ℤ) (s f : ℤ[X]) : Prop :=
  3 ≤ p ∧ 0 < k ∧ (∃ j : ℕ, k+1=2^j) ∧ ¬ (3:ℤ) ∣ c ∧ ¬ 3 ∣ s ∧
      Prime f ∧ 3 ∣ f.eval 0 ∧ 3 ∣ f.coeff 1 ∧ 2 ≤ f.natDegree ∧
      (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i) ∧
      (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
        (3:ℤ) ∣ v - ((j:ℤ)+4)*c) ∧
      (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))

private def outer (p k n : ℕ) (s a : ℤ[X]) : Prop :=
  let m := p*(k+1)
  ¬ 3 ∣ a ∧ (k+1)*s.natDegree ≤ a.natDegree ∧
      (∀ j : ℕ, ∃ x : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (x:ℚ)) ∧
      ∀ j : ℕ, (3:ℤ)^(n+1+m+1) ∣ a.eval (3*(j:ℤ))

/- Since k is positive the full centre divides both terms on the right.
The product on the left is primitive by anisotropy modulo three. -/

lemma divideShape (k n : ℕ) (s w a b t : ℤ[X]) (hk : 0 < k)
    (h : s^(k+1)*(a^2+b^2+2*3^(2*n+2)*w^2)+w*(a^2-b^2) =
      2*3^(2*n+1)*(16*(3*X+4)*(s^k*t)^3-(s^(k+1))^3)) :
    w*(a-b)*(a+b) = s^(k+1) *
      (2*3^(2*n+1)*s^(2*k-1)*(16*(3*X+4)*t^3-s^3)-
      (a^2+b^2+2*3^(2*n+2)*w^2)) := by
  rw [mul_pow,← pow_mul,← pow_mul,show k*3=(k+1)+(2*k-1) by omega,
    show (k+1)*3=(k+1)+(2*k-1)+3 by omega,pow_add s (k+1) (2*k-1),
    pow_add s (k+1+(2*k-1)) 3,pow_add s (k+1) (2*k-1)] at h
  linear_combination h

lemma twoSquares (a b : ℤ[X]) (ha : ¬ 3 ∣ a) : ¬ 3 ∣ a^2+b^2 := by
  intro h
  exact noTie 1 0 a b (by norm_num) (by simp) ha (by simpa using h)

lemma primThree (k n : ℕ) (s w a b t : ℤ[X]) (hs : ¬ 3 ∣ s) (ha : ¬ 3 ∣ a)
    (h : w*(a-b)*(a+b) = s^(k+1) *
      (2*3^(2*n+1)*s^(2*k-1)*(16*(3*X+4)*t^3-s^3)-
      (a^2+b^2+2*3^(2*n+2)*w^2))) :
    ¬ 3 ∣ w ∧ ¬ 3 ∣ (a-b) ∧ ¬ 3 ∣ (a+b) := by
  have h0 : ¬ 3 ∣ w*(a-b)*(a+b) := by
    rw [h]
    intro hd
    have ht := (threePrime.dvd_or_dvd hd).resolve_left (fun e => hs (threePrime.dvd_of_dvd_pow e))
    rw [pow_succ (3:ℤ[X]) (2*n),pow_succ (3:ℤ[X]) (2*n+1)] at ht
    obtain ⟨x,hx⟩ := ht
    apply twoSquares a b ha
    refine ⟨2*3^(2*n)*s^(2*k-1)*(16*(3*X+4)*t^3-s^3)-2*3^(2*n+1)*w^2-x,?_⟩
    linear_combination -hx
  exact ⟨fun h' => h0 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _),
    fun h' => h0 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _),
    fun h' => h0 (dvd_mul_of_dvd_right h' _)⟩

lemma reducedZero {s w a b h y g t : ℤ[X]} (m : ℕ) (hs : s ≠ 0)
    (ha : ¬ 3 ∣ a-b) (hz0 : ¬ (3:ℤ)^(m+1) ∣ s.eval 0) (hw0 : (3:ℤ)^(m+1) ∣ w.eval 0)
    (hs' : s=g*h) (hw' : w=g*y)
    (he : w*(a-b)*(a+b)=s*(3*t-(a^2+b^2))) :
    3 ∣ h.eval 0 := by
  have hg : g ≠ 0 := left_ne_zero_of_mul (hs' ▸ hs : g*h ≠ 0)
  rw [hs',eval_mul] at hz0
  rw [hw',eval_mul] at hw0
  rw [hs',hw',mul_assoc,mul_assoc,mul_assoc] at he
  have h1 := mul_left_cancel₀ hg he
  by_contra hh
  have h3 : 3 ∣ y.eval 0 := by
    by_contra hn
    have hd := Int.prime_three.pow_dvd_of_dvd_mul_right (m+1) hn hw0
    exact hz0 (dvd_mul_of_dvd_left hd _)
  apply noTie h y (a-b) (a+b) hh h3
  · exact ha
  · refine ⟨2*h*t,?_⟩
    linear_combination 2*h1

lemma centerUnit (p : ℕ) (s : ℤ[X]) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) (j : ℕ) :
    ∃ v : ℤ, s.eval (3*(j:ℤ)) = 3^p*v ∧ ¬ 3 ∣ v := by
  obtain ⟨y,hy⟩ := ht j
  rw [pow_add] at hy
  refine ⟨(4+3*(j:ℤ))*c+3^2*y,?_,?_⟩
  · linear_combination hy
  · rintro ⟨u,hu⟩
    exact hc ⟨u-3*y-(1+j)*c,by linear_combination hu⟩

lemma centerPower (p q : ℕ) (s : ℤ[X]) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) (j : ℕ) :
    ¬ (3:ℤ)^(p*q+1) ∣ (s^q).eval (3*(j:ℤ)) := by
  obtain ⟨v,hv,h⟩ := centerUnit p s c hc ht j
  rw [eval_pow,hv,mul_pow,← pow_mul,pow_succ,mul_dvd_mul_iff_left (by positivity)]
  exact fun hd => h (Int.prime_three.dvd_of_dvd_pow hd)

lemma markedPrime (h : ℤ[X]) (hn : h ≠ 0) (h0 : 3 ∣ h.eval 0) :
    ∃ f : ℤ[X], Prime f ∧ f ∣ h ∧ 3 ∣ f.eval 0 := by
  induction h using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ a ha =>
    have e : IsUnit (a.eval 0) := ha.map (evalRingHom (0:ℤ))
    exact (Int.prime_three.not_isUnit (isUnit_of_dvd_unit h0 e)).elim
  | h₃ a f ha hp ih =>
    rw [eval_mul] at h0
    rcases Int.prime_three.dvd_or_dvd h0 with h|h
    · exact ⟨f,hp,dvd_mul_right _ _,h⟩
    · obtain ⟨v,hv,hd,hz⟩ := ih ha h
      exact ⟨v,hv,dvd_mul_of_dvd_right hd _,hz⟩

lemma clearPair (z w a b T : ℤ[X]) (hz : z ≠ 0)
    (he : w*(a-b)*(a+b)=z*T) :
    ∃ g h y : ℤ[X], z=g*h ∧ w=g*y ∧ IsRelPrime h y ∧ h ∣ (a-b)*(a+b) := by
  obtain ⟨h,y,hg,hy,hc⟩ := extract_gcd z w
  have hg' : gcd z w ≠ 0 := left_ne_zero_of_mul (hg ▸ hz : gcd z w*h ≠ 0)
  have hr : IsRelPrime h y := fun _ hu hv => isUnit_of_dvd_unit (dvd_gcd hu hv) hc
  refine ⟨gcd z w,h,y,hg,hy,hr,hr.dvd_of_dvd_mul_left ⟨T,?_⟩⟩
  apply mul_left_cancel₀ hg'
  rw [← mul_assoc,← hy,← mul_assoc,← mul_assoc,← hg,he]

/- A simple zero modulo three would give zeros to arbitrary precision
at nonnegative multiples of three, contradicting the central grid. -/

lemma evalDiff (u : ℤ[X]) (x y : ℤ) :
    y-x ∣ u.eval y-u.eval x := by
  induction u using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [eval_add,eval_add,add_sub_add_comm]
    exact dvd_add hf hg
  | monomial n a =>
    rw [eval_monomial,eval_monomial,← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow y x n) _

lemma firstOrder (u : ℤ[X]) (x y : ℤ) (n : ℕ) (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hd : 3^n ∣ y-x) :
    (3:ℤ)^(n+1) ∣ u.eval y-u.eval x-(y-x)*u.coeff 1 := by
  have h (t : ℤ) : u.eval t = t*u.divX.eval t + u.coeff 0 := by
    have e := congrArg (eval t) (X_mul_divX_add u)
    rwa [eval_add,eval_mul,eval_X,eval_C,eq_comm] at e
  have hy' : 3 ∣ u.divX.eval y-u.coeff 1 := by
    have h' := evalDiff u.divX 0 y
    rw [sub_zero,← coeff_zero_eq_eval_zero,coeff_divX,zero_add] at h'
    exact dvd_trans hy h'
  rw [show u.eval y-u.eval x-(y-x)*u.coeff 1 =
    (y-x)*(u.divX.eval y-u.coeff 1)+(u.divX.eval y-u.divX.eval x)*x by rw [h y,h x];ring,
    pow_succ]
  exact dvd_add (mul_dvd_mul hd hy') (mul_dvd_mul (dvd_trans hd (evalDiff _ _ _)) hx)

lemma liftDigit (u : ℤ[X]) (h0 : 3 ∣ u.eval 0) (h1 : ¬ 3 ∣ u.coeff 1) (n : ℕ) :
    ∃ j : ℕ, (3:ℤ)^(n+1) ∣ u.eval (3*(j:ℤ)) := by
  induction n with
  | zero => exact ⟨0,by simpa using h0⟩
  | succ n ih =>
    obtain ⟨j,v,hv⟩ := ih
    obtain ⟨k,hk⟩ : ∃ k : ℕ, 3 ∣ v+k*u.coeff 1 := by
      by_cases hz : 3 ∣ v
      · exact ⟨0,by simpa using hz⟩
      by_cases ho : 3 ∣ v+u.coeff 1
      · exact ⟨1,by simpa using ho⟩
      refine ⟨2,?_⟩
      have h3 : ∀ a b : ZMod 3, b ≠ 0 → a ≠ 0 → a+b ≠ 0 → a+2*b=0 := by decide
      have mod3 (r : ℤ) : (r:ZMod 3) = 0 ↔ (3:ℤ) ∣ r := by
        simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r 3
      rw [← mod3] at h1 hz ho ⊢
      push_cast at ho ⊢
      exact h3 _ _ h1 hz ho
    let i := j+3^n*k
    refine ⟨i,?_⟩
    have hd : 3*(i:ℤ)-3*j=3^(n+1)*k := by dsimp [i];ring
    have hh := firstOrder u (3*j) (3*i) (n+1) (dvd_mul_right _ _) (dvd_mul_right _ _) ⟨k,hd⟩
    rw [hd,hv] at hh
    obtain ⟨t,ht⟩ := hh
    obtain ⟨r,hr⟩ := hk
    refine ⟨t+r,?_⟩
    rw [pow_succ (3:ℤ) (n+1)] at ht ⊢
    linear_combination ht+(3:ℤ)^(n+1)*hr

lemma doubleAtZero (s f : ℤ[X]) (p : ℕ) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c)))
    (hf : f ∣ s) (hz : 3 ∣ f.eval 0) :
    3 ∣ f.coeff 1 := by
  by_contra h1
  obtain ⟨j,h⟩ := liftDigit f hz h1 p
  have hi := centerPower p 1 s c hc ht j
  rw [mul_one,pow_one] at hi
  obtain ⟨b,rfl⟩ := hf
  rw [eval_mul] at hi
  exact hi (dvd_mul_of_dvd_left h _)

lemma minMarked (s f : ℤ[X]) (p : ℕ) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c)))
    (hs : ¬ 3 ∣ s) (hf : f ∣ s) (hz : 3 ∣ f.eval 0) :
    2 ≤ f.natDegree := by
  have h1 := doubleAtZero s f p c hc ht hf hz
  by_contra! hd
  apply hs
  refine dvd_trans ((dvd3coeff f).mpr ?_) hf
  intro i
  rcases i with _|(_|i)
  · rwa [coeff_zero_eq_eval_zero]
  · exact h1
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)];exact dvd_zero _

/- Cancel gcd(z,w). The noTie lemma forces the remaining part of z to
vanish modulo three at zero. It divides the product of the contrasts. -/

lemma markContrast (p k n : ℕ) (s w a b t : ℤ[X]) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c)))
    (hs : ¬ 3 ∣ s) (ha : ¬ 3 ∣ a)
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (he : w*(a-b)*(a+b) = s^(k+1) *
      (2*3^(2*n+1)*s^(2*k-1)*(16*(3*X+4)*t^3-s^3)-
      (a^2+b^2+2*3^(2*n+2)*w^2))) :
    ∃ f : ℤ[X], Prime f ∧ f ∣ s ∧ 3 ∣ f.eval 0 ∧ 3 ∣ f.coeff 1 ∧ 2 ≤ f.natDegree ∧
      (f ∣ a-b ∨ f ∣ a+b) := by
  have hu := (primThree k n s w a b t hs ha he).2.1
  have hs' : s^(k+1) ≠ 0 := pow_ne_zero _ (fun e => hs (by rw [e];exact dvd_zero _))
  obtain ⟨g,h,y,hz,hy,_,hd⟩ := clearPair _ _ _ _ _ hs' he
  have ht0 := centerPower p (k+1) s c hc ht 0
  rw [Nat.cast_zero,mul_zero] at ht0
  have hh : 3 ∣ h.eval 0 := by
    apply reducedZero (t:=2*3^(2*n)*s^(2*k-1)*(16*(3*X+4)*t^3-s^3)-2*3^(2*n+1)*w^2)
      (p*(k+1)) hs' hu ht0 hw hz hy
    rw [pow_succ (3:ℤ[X]) (2*n+1),pow_succ (3:ℤ[X]) (2*n)] at he
    rw [pow_succ (3:ℤ[X]) (2*n)]
    linear_combination he
  obtain ⟨f,hf,hfh,hf0⟩ := markedPrime h (right_ne_zero_of_mul (hz ▸ hs' : g*h ≠ 0)) hh
  have hfs : f ∣ s := hf.dvd_of_dvd_pow (dvd_trans hfh (show h ∣ s^(k+1) by
    rw [hz];exact dvd_mul_left _ _))
  exact ⟨f,hf,hfs,hf0,doubleAtZero s f p c hc ht hfs hf0,minMarked s f p c hc ht hs hfs hf0,
    hf.dvd_or_dvd (dvd_trans hfh hd)⟩

/- Complete the square in w. The root congruent to the product of
the contrasts modulo three is unique whenever it exists. -/

lemma normCard (k n : ℕ) (s w a b t : ℤ[X])
    (he : w*(a-b)*(a+b)=s^(k+1)*
      (2*3^(2*n+1)*s^(2*k-1)*(16*(3*X+4)*t^3-s^3)-
      (a^2+b^2+2*3^(2*n+2)*w^2))) :
    let u := a-b
    let v := a+b
    let z := s^(k+1)
    let H := u^2+v^2+4*3^(2*n+1)*s^(2*k-1)*(s^3-16*(3*X+4)*t^3)
    (u*v+4*3^(2*n+2)*z*w)^2+4*3^(2*n+2)*z^2*H=(u*v)^2 := by
  dsimp only
  linear_combination 8*3^(2*n+2)*s^(k+1)*he

lemma normUnique (P T R B : ℤ[X]) (hb : ¬ 3 ∣ B)
    (hT : 3 ∣ T-B) (hR : 3 ∣ R-B) (ht : T^2=P) (hr : R^2=P) : T=R := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hr.symm) with he|he
  · exact he
  · rw [he] at hT
    have h : 3 ∣ 2*B := by
      rw [show 2*B= -((-R-B)+(R-B)) by ring]
      exact dvd_neg.mpr (dvd_add hT hR)
    exact (hb ((threePrime.dvd_or_dvd h).resolve_left ndThreeTwo)).elim

lemma plusPositive {f g : ℤ[X]} (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff) :
    (f+g).natDegree = max f.natDegree g.natDegree ∧ 0 < (f+g).leadingCoeff := by
  let d := max f.natDegree g.natDegree
  have h : 0 < (f+g).coeff d := by
    rw [coeff_add]
    dsimp only [d]
    rcases lt_trichotomy f.natDegree g.natDegree with h|h|h
    · rw [max_eq_right h.le,coeff_eq_zero_of_natDegree_lt h,coeff_natDegree,zero_add];exact hg
    · rw [max_eq_right h.le,coeff_natDegree,← h,coeff_natDegree];exact add_pos hf hg
    · rw [max_eq_left h.le,coeff_eq_zero_of_natDegree_lt h,coeff_natDegree,add_zero];exact hf
  have hd : (f+g).natDegree=d := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_add_le _ _) h.ne'
  exact ⟨hd,by rwa [← hd,coeff_natDegree] at h⟩

lemma minusLower {f g : ℤ[X]} (hf : 0 < f.leadingCoeff) (hg : g.natDegree < f.natDegree) :
    (f-g).natDegree = f.natDegree ∧ 0 < (f-g).leadingCoeff := by
  have he := natDegree_sub_eq_left_of_natDegree_lt hg
  refine ⟨he,?_⟩
  rw [← coeff_natDegree,he,coeff_sub,coeff_natDegree,coeff_eq_zero_of_natDegree_lt hg,sub_zero]
  exact hf

/- A sum of squares with positive weights cannot cancel at infinity.
Both contrast degrees must reach the degree of the centre. -/

lemma constD (n : ℕ) : (4*3^n:ℤ[X]).natDegree=0 ∧ 0 < (4*3^n:ℤ[X]).leadingCoeff := by
  have h : (4*3^n:ℤ[X]) = C ((4:ℤ)*3^n) := by rw [map_mul,map_pow,map_ofNat,map_ofNat]
  rw [h,natDegree_C,leadingCoeff_C]
  exact ⟨rfl,by positivity⟩

lemma sqPositive {a : ℤ[X]} (ha : a ≠ 0) : 0 < (a^2).leadingCoeff := by
  rw [leadingCoeff_pow]
  exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr ha)

lemma heightCard (k n : ℕ) (s : ℤ[X]) (t : ℤ) (hk : 0 < k) (hs : 0 < s.natDegree) :
    let z := s^(k+1)
    let L := 4*3^(2*n+1)*s^(2*k-1)*(s^3-16*(3*X+4)*C t^3)
    L.natDegree=2*z.natDegree ∧ 0 < L.leadingCoeff := by
  have hs' : s ≠ 0 := by intro e;rw [e,natDegree_zero] at hs;omega
  intro z L
  have hz : z ≠ 0 := pow_ne_zero _ hs'
  let b : ℤ[X] := 16*(3*X+4)*C t^3
  have hb : b.natDegree ≤ 1 := by
    have h' := natDegree_mul_le (p:=(16*(3*X+4):ℤ[X])) (q:=C t^3)
    have h'' := natDegree_mul_le (p:=(16:ℤ[X])) (q:=3*X+4)
    have h''' := natDegree_add_le (3*X:ℤ[X]) 4
    have h'''' := natDegree_mul_le (p:=(3:ℤ[X])) (q:=X)
    simp only [natDegree_pow,natDegree_C,natDegree_ofNat,natDegree_X] at h' h'' h''' h''''
    dsimp only [b];omega
  have hd : (s^(2*k-1)*b).natDegree < (z^2).natDegree := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow,natDegree_pow]
    dsimp only [z]
    rw [natDegree_pow,← mul_assoc,show 2*(k+1)=2*k-1+3 by omega,add_mul]
    omega
  have he : L=4*3^(2*n+1)*(z^2-s^(2*k-1)*b) := by
    dsimp only [L,z,b]
    rw [← pow_mul,show (k+1)*2=2*k-1+3 by omega,pow_add s (2*k-1)]
    ring
  obtain ⟨hh,hp⟩ := minusLower (sqPositive hz) hd
  obtain ⟨hd',hp'⟩ := constD (2*n+1)
  rw [he,natDegree_mul (leadingCoeff_ne_zero.mp hp'.ne') (leadingCoeff_ne_zero.mp hp.ne'),
    hd',zero_add,hh,natDegree_pow,leadingCoeff_mul]
  exact ⟨rfl,mul_pos hp' hp⟩

lemma degreeConstraint (u v z L T : ℤ[X]) (n : ℕ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (hl : L.natDegree=2*z.natDegree) (hp : 0 < L.leadingCoeff)
    (he : T^2+4*3^(2*n+2)*z^2*(u^2+v^2+L)=(u*v)^2) :
    z.natDegree ≤ u.natDegree ∧ z.natDegree ≤ v.natDegree := by
  let W := 4*3^(2*n+2)*z^2*(u^2+v^2+L)
  obtain ⟨h1,h2⟩ := plusPositive (sqPositive hu) (sqPositive hv)
  obtain ⟨h3,h4⟩ := plusPositive h2 hp
  obtain ⟨h5,h6⟩ := constD (2*n+2)
  have ht : 0 < W.leadingCoeff := by
    dsimp only [W]
    rw [leadingCoeff_mul,leadingCoeff_mul]
    exact mul_pos (mul_pos h6 (sqPositive hz)) h4
  have hd : W.natDegree = 2*z.natDegree +
      max (max (2*u.natDegree) (2*v.natDegree)) (2*z.natDegree) := by
    dsimp only [W]
    rw [natDegree_mul (mul_ne_zero (leadingCoeff_ne_zero.mp h6.ne') (pow_ne_zero _ hz))
      (leadingCoeff_ne_zero.mp h4.ne'),natDegree_mul (leadingCoeff_ne_zero.mp h6.ne')
      (pow_ne_zero _ hz),h5,zero_add,natDegree_pow,h3,h1,hl,natDegree_pow,natDegree_pow]
  have he' : W.natDegree ≤ ((u*v)^2).natDegree := by
    rw [← he]
    change W.natDegree ≤ (T^2+W).natDegree
    by_cases hT : T=0
    · simp [hT]
    · rw [(plusPositive (sqPositive hT) ht).1]
      exact le_max_right _ _
  rw [hd,natDegree_pow,natDegree_mul hu hv] at he'
  omega

lemma heightConsequences (k n : ℕ) (s u v T : ℤ[X]) (t : ℤ)
    (hk : 0 < k) (hs : 0 < s.natDegree) (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v)
    (he : T^2+4*3^(2*n+2)*(s^(k+1))^2*
      (u^2+v^2+4*3^(2*n+1)*s^(2*k-1)*(s^3-16*(3*X+4)*C t^3))=(u*v)^2) :
    (k+1)*s.natDegree ≤ u.natDegree ∧ (k+1)*s.natDegree ≤ v.natDegree := by
  have hz : s ≠ 0 := by intro e;rw [e,natDegree_zero] at hs;omega
  obtain ⟨hl,hp⟩ := heightCard k n s t hk hs
  have h := degreeConstraint _ _ _ _ _ n (fun e => hu (by rw [e];exact dvd_zero _))
    (fun e => hv (by rw [e];exact dvd_zero _)) (pow_ne_zero (k+1) hz) hl hp he
  rwa [natDegree_pow] at h

/- A square cannot have odd multiplicity at a prime. At a simple prime
of s the residual term has multiplicity 4k+1. Hence if both contrasts
contain the kth power, neither can contain a higher power. -/

lemma evenJump {f : ℤ[X]} (hf : Prime f) (i : ℕ) (y : ℤ[X])
    (h : f^(2*i+1) ∣ y^2) : f^(2*i+2) ∣ y^2 := by
  induction i generalizing y with
  | zero =>
    obtain ⟨t,rfl⟩ := hf.dvd_of_dvd_pow (dvd_trans (dvd_pow_self f (by decide : 2*0+1 ≠ 0)) h)
    rw [mul_pow]
    exact dvd_mul_right _ _
  | succ i ih =>
    have hy := hf.dvd_of_dvd_pow (dvd_trans (dvd_pow_self f (by omega : 2*(i+1)+1 ≠ 0)) h)
    obtain ⟨t,rfl⟩ := hy
    rw [show 2*(i+1)+1=2+(2*i+1) by omega,pow_add,mul_pow,
      mul_dvd_mul_iff_left (pow_ne_zero _ hf.ne_zero)] at h
    rw [show 2*(i+1)+2=2+(2*i+2) by omega,pow_add,mul_pow]
    exact mul_dvd_mul_left _ (ih _ h)

lemma oddObstruction (k : ℕ) (f r u v T C₁ C₂ E : ℤ[X]) (hk : 0 < k)
    (hf : Prime f) (hr : ¬ f ∣ r) (hc : ¬ f ∣ C₁*C₂) (hE : ¬ f ∣ E)
    (hu : f^k ∣ u) (hv : f^k ∣ v)
    (he : T^2+C₁*((f*r)^(k+1))^2*(u^2+v^2+C₂*(f*r)^(2*k-1)*E)=(u*v)^2) :
    ¬ f^(2*k+1) ∣ u*v := by
  intro hx
  have hp : f^(4*k+2) ∣ (u*v)^2 := by
    rw [show 4*k+2=(2*k+1)*2 by omega,pow_mul]
    exact pow_dvd_pow_of_dvd hx _
  have hq : f^(4*k+2) ∣ C₁*((f*r)^(k+1))^2*(u^2+v^2) := by
    rw [show 4*k+2=(k+1)*2+k*2 by omega,pow_add,pow_mul,pow_mul f k]
    exact mul_dvd_mul (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right f r) _) _) _)
      (dvd_add (pow_dvd_pow_of_dvd hu _) (pow_dvd_pow_of_dvd hv _))
  have he' : T^2+f^(4*k+1)*(C₁*C₂*r^(4*k+1)*E) =
      (u*v)^2-C₁*((f*r)^(k+1))^2*(u^2+v^2) := by
    rw [show f^(4*k+1)*(C₁*C₂*r^(4*k+1)*E) =
        C₁*C₂*(f*r)^(4*k+1)*E by rw [mul_pow];ring,
      show 4*k+1=(k+1)*2+(2*k-1) by omega,pow_add (f*r),pow_mul]
    linear_combination he
  have h' := dvd_sub hp hq
  rw [← he'] at h'
  have hd : f^(4*k+1) ∣ T^2 := by
    have hg : f^(4*k+1) ∣ T^2+f^(4*k+1)*(C₁*C₂*r^(4*k+1)*E) :=
      dvd_trans (pow_dvd_pow _ (by omega)) h'
    exact (dvd_add_left (dvd_mul_right _ _)).mp hg
  have ht : f^(4*k+2) ∣ T^2 := by
    rw [show 4*k+2=2*(2*k)+2 by omega]
    apply evenJump hf
    rwa [show 2*(2*k)+1=4*k+1 by omega]
  have hfin := (dvd_add_right ht).mp h'
  rw [show 4*k+2=4*k+1+1 by omega,pow_succ f (4*k+1),
    mul_dvd_mul_iff_left (pow_ne_zero _ hf.ne_zero)] at hfin
  have ha := (hf.dvd_or_dvd hfin).resolve_right hE
  exact hr (hf.dvd_of_dvd_pow ((hf.dvd_or_dvd ha).resolve_left hc))

/- Remove f² or f^(4k) from the discriminant. -/

lemma squareCancel {f : ℤ[X]} (hf : Prime f) (m : ℕ) (P t : ℤ[X])
    (h : t^2=f^(2*m)*P) : IsSquare P := by
  induction m generalizing t with
  | zero =>
    rw [mul_zero,pow_zero,one_mul] at h
    exact ⟨t,by rw [← h,sq]⟩
  | succ m ih =>
    rw [show 2*(m+1)=2+2*m by omega,pow_add,mul_assoc] at h
    have hd : f ∣ t^2 := by rw [h];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    obtain ⟨t,rfl⟩ := hf.dvd_of_dvd_pow hd
    rw [mul_pow] at h
    exact ih t (mul_left_cancel₀ (pow_ne_zero 2 hf.ne_zero) h)

lemma singleSquare (k n : ℕ) (f r u v T : ℤ[X]) (t : ℤ)
    (hf : Prime f)
    (he : T^2+4*3^(2*n+2)*((f*r)^(k+1))^2*
      ((f*u)^2+v^2+4*3^(2*n+1)*(f*r)^(2*k-1)*((f*r)^3-16*(3*X+4)*C t^3))=((f*u)*v)^2) :
    IsSquare ((u*v)^2-4*3^(2*n+2)*(f^k*r^(k+1))^2*
      ((f*u)^2+v^2+4*3^(2*n+1)*(f*r)^(2*k-1)*((f*r)^3-16*(3*X+4)*C t^3))) := by
  apply squareCancel hf 1 _ T
  rw [mul_pow f r (k+1),pow_succ f k] at he
  rw [mul_one]
  linear_combination he

lemma doubleSquare (k n : ℕ) (f r u v T : ℤ[X]) (t : ℤ)
    (hf : Prime f) (hk : 0 < k)
    (he : T^2+4*3^(2*n+2)*((f*r)^(k+1))^2*
      ((f^k*u)^2+(f^k*v)^2+4*3^(2*n+1)*(f*r)^(2*k-1)*((f*r)^3-16*(3*X+4)*C t^3))=
      (f^k*u*(f^k*v))^2) :
    IsSquare ((u*v)^2-4*3^(2*n+2)*f*(r^(k+1))^2*
      (f*(u^2+v^2)+4*3^(2*n+1)*r^(2*k-1)*((f*r)^3-16*(3*X+4)*C t^3))) := by
  apply squareCancel hf (2*k) _ T
  have eq : f*f^(2*k-1) = (f^k)^2 := by
    rw [← pow_succ',show 2*k-1+1=k*2 by omega,pow_mul]
  rw [mul_pow f r (k+1),pow_succ f k,mul_pow f r (2*k-1)] at he
  rw [show 2*(2*k)=k*4 by omega,pow_mul f]
  linear_combination he - 4*3^(2*n+2)*(f^k)^2*f*(r^(k+1))^2*
    (4*3^(2*n+1)*r^(2*k-1)*((f*r)^3-16*(3*X+4)*C t^3))*eq

lemma notConstantDvd (f : ℤ[X]) (hf : 2 ≤ f.natDegree) (a : ℤ) (ha : a ≠ 0) :
    ¬ f ∣ C a := by
  intro h
  have hd := natDegree_le_of_dvd h (C_ne_zero.mpr ha)
  rw [natDegree_C] at hd
  omega

lemma exactCommon (k n : ℕ) (f r u v T : ℤ[X]) (t : ℤ)
    (hf : Prime f) (hd : 2 ≤ f.natDegree) (hk : 0 < k) (ht : t ≠ 0)
    (he : T^2+4*3^(2*n+2)*((f*r)^(k+1))^2*
      ((f^k*u)^2+(f^k*v)^2+4*3^(2*n+1)*(f*r)^(2*k-1)*((f*r)^3-16*(3*X+4)*C t^3))=
      (f^k*u*(f^k*v))^2) :
    ¬ f ∣ r → ¬ f ∣ u*v := by
  intro hr
  have hc : ¬ f ∣ (4*3^(2*n+2))*(4*3^(2*n+1)) := by
    simpa only [map_mul,map_ofNat,map_pow] using
      notConstantDvd f hd ((4*3^(2*n+2))*(4*3^(2*n+1))) (by positivity)
  have hE : ¬ f ∣ (f*r)^3-16*(3*X+4)*C t^3 := by
    intro h
    have h3 := dvd_pow (dvd_mul_right f r) (by decide : 3 ≠ 0)
    have h' := (dvd_sub_right h3).mp h
    have hf' : ¬ f ∣ (16:ℤ[X]) := by simpa using notConstantDvd f hd 16 (by decide)
    have h'' := (hf.dvd_or_dvd ((hf.dvd_or_dvd h').resolve_right
      (fun e => notConstantDvd f hd t ht (hf.dvd_of_dvd_pow e)))).resolve_left hf'
    have he1 : (3*X+4:ℤ[X]).natDegree = 1 := by
      rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,← map_ofNat (C : ℤ →+* ℤ[X]) 4,
        natDegree_linear (by decide)]
    have hn : (3*X+4:ℤ[X]) ≠ 0 := by intro e;rw [e,natDegree_zero] at he1;omega
    have := natDegree_le_of_dvd h'' hn
    omega
  apply mt _ (oddObstruction k f r (f^k*u) (f^k*v) T _ _ _ hk hf hr hc hE
    (dvd_mul_right _ _) (dvd_mul_right _ _) he)
  rintro ⟨d,hd'⟩
  refine ⟨d,?_⟩
  rw [show 2*k+1=k+k+1 by omega,pow_succ,pow_add,show f^k*u*(f^k*v)=f^k*f^k*(u*v) by ring,hd']
  ring

lemma terminalNorm (h₁ : H1) (h₂ : H2) (p k n : ℕ) (c : ℤ) (f r a b T : ℤ[X])
    (hi : initial p k c (f*r) f)
    (ha : outer p k n (f*r) a) (hb : outer p k n (f*r) b)
    (hab : ¬ 3 ∣ a+b) (hab' : ¬ 3^(n+1) ∣ a-b)
    (hd : f ∣ a ∨ f ∣ b)
    (he : T^2+4*3^(2*n+2)*((f*r)^(k+1))^2*
      (a^2+b^2+4*3^(2*n+1)*(f*r)^(2*k-1)*((f*r)^3-16*(3*X+4)*C ((3:ℤ)^p*c)^3))=
      (a*b)^2) : False := by
  have hk := hi.2.1
  have hc : c ≠ 0 := fun e => hi.2.2.2.1 (by rw [e];exact dvd_zero _)
  have hf := hi.2.2.2.2.2.1
  have hf2 := hi.2.2.2.2.2.2.2.2.1
  by_cases h : f^k ∣ a ∧ f^k ∣ b
  · obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := h
    exact h₂ p k n c f r u v hi ha hb hab hab'
      (exactCommon k n f r u v T _ hf hf2 hk (by positivity) he)
      (doubleSquare k n f r u v T _ hf hk he)
  have halt : (f ∣ a ∧ ¬ f^k ∣ b) ∨ (f ∣ b ∧ ¬ f^k ∣ a) := by
    have h1 : f^k ∣ a → f ∣ a := dvd_trans (dvd_pow_self _ hk.ne')
    have h2 : f^k ∣ b → f ∣ b := dvd_trans (dvd_pow_self _ hk.ne')
    tauto
  rcases halt with ⟨⟨u,rfl⟩,hv⟩|⟨⟨v,rfl⟩,hu⟩
  · exact h₁ p k n c f r u b hi ha hb hab hab' hv (singleSquare k n f r u b T _ hf he)
  · rw [add_comm (a^2),mul_comm a (f*v)] at he
    rw [add_comm] at hab
    exact h₁ p k n c f r v a hi hb ha hab (by rwa [← neg_sub, dvd_neg]) hu
      (singleSquare k n f r v a T _ hf he)

theorem main : H1 → H2 → OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ p k n c s w a b m z D hk hq hp hc hs _ ha hb hi gs ht _ hw ga gb aa bb he
  have h := divideShape k n s w a b (3^p*C c) hk he
  obtain ⟨_,hu,hv⟩ := primThree k n s w a b _ hs ha h
  have h0 := hw 0
  rw [Nat.cast_zero,mul_zero] at h0
  obtain ⟨f,hf,hfs,hf0,hf1,hf2,hfab⟩ :=
    markContrast p k n s w a b _ c hc ht hs ha h0 h
  have hd : 0 < s.natDegree := by
    have hd' := natDegree_le_of_dvd hfs (fun e => hs (by rw [e];exact dvd_zero _))
    omega
  have hN := normCard k n s w a b _ h
  dsimp only at hN
  rw [show (3:ℤ[X])^p*C c = C ((3:ℤ)^p*c) by rw [map_mul,map_pow,map_ofNat]] at hN
  obtain ⟨du,dv⟩ := heightConsequences k n s _ _ _ _ hk hd hu hv hN
  have gu : outer p k n s (a-b) := by
    refine ⟨hu,du,?_,?_⟩
    · intro j
      obtain ⟨x,hx⟩ := ga j
      obtain ⟨y,hy⟩ := gb j
      exact ⟨x-y,by rw [eval₂_sub,hx,hy,Int.cast_sub,mul_sub]⟩
    · intro j
      rw [eval_sub]
      exact dvd_sub (aa j) (bb j)
  have gv : outer p k n s (a+b) := by
    refine ⟨hv,dv,?_,?_⟩
    · intro j
      obtain ⟨x,hx⟩ := ga j
      obtain ⟨y,hy⟩ := gb j
      exact ⟨x+y,by rw [eval₂_add,hx,hy,Int.cast_add,mul_add]⟩
    · intro j
      rw [eval_add]
      exact dvd_add (aa j) (bb j)
  have hsum : ¬ 3 ∣ (a-b)+(a+b) := by
    rw [show a-b+(a+b)=2*a by ring]
    exact fun e => ha ((threePrime.dvd_or_dvd e).resolve_left ndThreeTwo)
  have hdiff : ¬ 3^(n+1) ∣ (a-b)-(a+b) := by
    rw [show a-b-(a+b)= -(2*b) by ring,dvd_neg]
    exact fun e => hb (threePrime.pow_dvd_of_dvd_mul_left _ ndThreeTwo e)
  have hb0 : initial p k c s f := ⟨hp,hk,hq,hc,hs,hf,hf0,hf1,hf2,hi,gs,ht⟩
  obtain ⟨r,hr⟩ := hfs
  rw [hr] at hb0 gu gv hN
  exact terminalNorm h₁ h₂ p k n c f r _ _ _ hb0 gu gv hsum hdiff hfab hN

end OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H2_R1

