import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA_Helpers
open QuadraticAlgebra
abbrev R := QuadraticAlgebra ℤ 1 1

lemma nz (z : R) (h : z ≠ 0) : z.norm ≠ 0 := by
  intro hn
  rw [norm_def] at hn
  by_cases hi : z.im = 0
  · apply h
    ext
    · simp [hi] at hn
      simpa using hn
    · exact hi
  have he : (2 * z.re + z.im) ^ 2 = 5 * z.im ^ 2 := by linear_combination 4 * hn
  have hq : (2 * (z.re : ℚ) + z.im) ^ 2 = 5 * (z.im : ℚ) ^ 2 := by exact_mod_cast he
  have h5 : ¬ IsSquare (5 : ℚ) := by norm_num
  apply h5
  refine ⟨(2 * (z.re : ℚ) + z.im) / z.im, ?_⟩
  rw [← sq, div_pow, hq, mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hi))]

lemma near (a m : ℤ) (hm : m ≠ 0) : ∃ q : ℤ, 4 * (a - m*q)^2 ≤ m^2 := by
  have h := Int.emod_add_mul_ediv a m
  have hp := Int.emod_nonneg a hm
  have ht := Int.emod_lt_abs a hm
  have aux (q : ℤ) (h1 : -|m| ≤ 2*(a-m*q)) (h2 : 2*(a-m*q) ≤ |m|) :
      4 * (a-m*q)^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), sq_abs m]
  by_cases he : 2 * (a % m) ≤ |m|
  · exact ⟨a/m, aux _ (by omega) (by omega)⟩
  rcases lt_or_gt_of_ne hm with hneg|hpos
  · rw [abs_of_neg hneg] at ht he
    refine ⟨a/m - 1, aux _ ?_ ?_⟩ <;> rw [abs_of_neg hneg, mul_sub m (a/m) 1, mul_one] <;> omega
  · rw [abs_of_pos hpos] at ht he
    refine ⟨a/m + 1, aux _ ?_ ?_⟩ <;> rw [abs_of_pos hpos, mul_add m (a/m) 1, mul_one] <;> omega

lemma divide (x z : R) (hz : z ≠ 0) :
    ∃ q : R, (x-q*z).norm.natAbs < z.norm.natAbs := by
  have hm := nz z hz
  obtain ⟨a, ha⟩ := near (x * star z).re z.norm hm
  obtain ⟨b, hb⟩ := near (x * star z).im z.norm hm
  let q : R := ⟨a,b⟩
  refine ⟨q, ?_⟩
  let e := (x-q*z)*star z
  have he : e = x * star z - algebraMap ℤ R (z.norm)*q := by
    rw [algebraMap_norm_eq_mul_star]; dsimp [e]; ring
  have hr : 4 * e.re^2 ≤ z.norm^2 := by rw [he]; simpa [q] using ha
  have hi : 4 * e.im^2 ≤ z.norm^2 := by rw [he]; simpa [q] using hb
  have bound : |e.norm| < z.norm^2 := by
    rw [norm_def, abs_lt]
    constructor <;> nlinarith only [hr, hi, sq_pos_of_ne_zero hm, sq_nonneg (e.re + e.im),
      sq_nonneg (e.re - e.im), sq_nonneg e.re, sq_nonneg e.im]
  dsimp only [e] at bound
  rw [map_mul, QuadraticAlgebra.norm_star, abs_mul, ← sq_abs, sq] at bound
  have hl := lt_of_mul_lt_mul_right bound (abs_nonneg z.norm)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hl
  exact_mod_cast hl

lemma dom : IsDomain R := by
  let : NoZeroDivisors R := ⟨by
    intro x y he
    by_contra! h
    exact mul_ne_zero (nz x h.1) (nz y h.2) (by rw [← map_mul, he, QuadraticAlgebra.norm_zero])⟩
  exact NoZeroDivisors.to_isDomain R

lemma principal : IsPrincipalIdealRing R := by
  classical
  constructor
  intro I
  by_cases h : ∃ n : ℕ, ∃ z ∈ I, z ≠ (0 : R) ∧ z.norm.natAbs = n
  · obtain ⟨z, hz, hne, hmin⟩ := Nat.find_spec h
    refine ⟨⟨z, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem z I).mpr hz)⟩⟩
    intro x hx
    obtain ⟨q, hq⟩ := divide x z hne
    have hr : x - q*z = 0 := by
      by_contra hn
      have hh := Nat.find_min' h ⟨_, I.sub_mem hx (I.mul_mem_left q hz), hn, rfl⟩
      omega
    exact Ideal.mem_span_singleton.mpr ⟨q, by rw [mul_comm]; exact sub_eq_zero.mp hr⟩
  · have hi : I = ⊥ := by
      apply eq_bot_iff.mpr
      intro z hz
      change z = 0
      by_contra hn
      exact h ⟨_, z, hz, hn, rfl⟩
    rw [hi]
    infer_instance

lemma fifth_im (z : R) :
    (z^5).im = 5*z.im*(z.re^4 + 2*z.re^3*z.im + 4*z.re^2*z.im^2 +
      3*z.re*z.im^3 + z.im^4) := by
  rw [show z^5 = z*z*z*z*z by ring]
  simp only [im_mul, re_mul]
  ring

lemma small (a b : ℤ) (h : a*a + 1*a*b - 1*b*b = 1 ∨ a*a + 1*a*b - 1*b*b = -1)
    (hb : 5 ∣ b) (hne : b ≠ 0) :
    (5*a + 8*b).natAbs < b.natAbs ∨ (5*a - 3*b).natAbs < b.natAbs := by
  have hb2 : 25 ≤ b^2 := by
    obtain ⟨j,hj⟩ := hb
    have hj0 : j ≠ 0 := by omega
    rw [hj, mul_pow]
    have hj1 : 1 ≤ j^2 := by have := sq_pos_of_ne_zero hj0; omega
    linarith
  have lo : (10*|b|)^2 < |5*(2*a+b)|^2 := by
    rw [mul_pow, sq_abs, sq_abs]
    rcases h with h|h <;> nlinarith
  have hi : |5*(2*a+b)|^2 < (12*|b|)^2 := by
    rw [mul_pow, sq_abs, sq_abs]
    rcases h with h|h <;> nlinarith
  have l := (sq_lt_sq₀ (by positivity : 0 ≤ 10*|b|) (abs_nonneg _)).mp lo
  have u := (sq_lt_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 12*|b|)).mp hi
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at l u
  omega

lemma unit_fifth (n : ℕ) : ∀ z : R, IsUnit z → 5 ∣ z.im → z.im.natAbs = n →
    ∃ w : R, z = w^5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hu hb hn
    have h := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hu)
    rw [norm_def] at h
    by_cases hz : z.im = 0
    · have ha : z.re = 1 ∨ z.re = -1 := by
        rw [hz] at h
        have hf : (z.re-1)*(z.re+1) = 0 := by
          rcases h with h|h <;> nlinarith [sq_nonneg z.re]
        rcases mul_eq_zero.mp hf with h|h <;> omega
      refine ⟨z, ?_⟩
      rw [show z^5 = z*z*z*z*z by ring]
      rcases ha with h1|h1 <;> ext <;> norm_num [hz, h1]
    have step (p q : R) (hp : p*q = 1) (hl : (z*p^5).im.natAbs < z.im.natAbs) :
        ∃ w : R, z = w^5 := by
      have hp' : IsUnit p := isUnit_of_dvd_one ⟨q,hp.symm⟩
      have hd : 5 ∣ (z*p^5).im := by
        have hd : 5 ∣ (p^5).im := by
          rw [fifth_im]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        rw [im_mul]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd _)
          (dvd_mul_of_dvd_left hb _)) (dvd_mul_of_dvd_right hd _)
      obtain ⟨w, hw⟩ := ih _ (hl.trans_eq hn) _ (hu.mul (hp'.pow 5)) hd rfl
      refine ⟨w*q, ?_⟩
      rw [mul_pow, ← hw, mul_assoc, ← mul_pow, hp, one_pow, mul_one]
    rcases small z.re z.im h hb hz with hl|hl
    · apply step ⟨0,1⟩ ⟨-1,1⟩ (by decide)
      have he : (z*(⟨0,1⟩ : R)^5).im = 5*z.re + 8*z.im := by
        rw [show (⟨0,1⟩ : R)^5 = ⟨3,5⟩ by decide, im_mul]
        simp; ring
      rw [he]; exact hl
    · apply step ⟨-1,1⟩ ⟨0,1⟩ (by decide)
      have he : (z*(⟨-1,1⟩ : R)^5).im = 5*z.re - 3*z.im := by
        rw [show (⟨-1,1⟩ : R)^5 = ⟨-8,5⟩ by decide, im_mul]
        simp; ring
      rw [he]; exact hl

lemma cop_prime {p z : ℤ} (hp : Nat.Prime p.natAbs) (hz : ¬ p ∣ z) : IsCoprime z p :=
  ((Int.prime_iff_natAbs_prime.mpr hp).coprime_iff_not_dvd.mpr hz).symm

lemma extract (a : R) (y : ℤ) (h : a.norm = y^5) (hc : IsCoprime y (5*a.im))
    (hd : 5 ∣ a.im) : ∃ w : R, a = w^5 := by
  let : IsDomain R := dom
  let : IsPrincipalIdealRing R := principal
  have he : a * star a = (algebraMap ℤ R y)^5 := by
    rw [← algebraMap_norm_eq_mul_star, h, map_pow]
  have hcop : IsCoprime a (star a) := by
    have hc' : IsCoprime (a * star a) (algebraMap ℤ R (5*a.im)) := by
      rw [he]
      exact (hc.map (algebraMap ℤ R)).pow_left
    let d : R := ⟨-1,2⟩
    have ed : algebraMap ℤ R (5*a.im) = (a - star a)*d := by
      ext <;> simp [d] <;> ring
    obtain ⟨p,q,hpq⟩ := hc'.of_mul_left_left
    rw [ed] at hpq
    exact ⟨p+q*d, -q*d, by linear_combination hpq⟩
  obtain ⟨w, e, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop he
  have h5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hw5 : 5 ∣ (w^5).im := by
    rw [fifth_im]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hnr : ¬ 5 ∣ (w^5).re := by
    intro hr
    have dd : 5 ∣ a.norm := by
      rw [← hw, map_mul]
      apply dvd_mul_of_dvd_left
      rw [norm_def]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_right hw5 _))
        (dvd_mul_of_dvd_right hw5 _)
    rw [h] at dd
    exact h5.not_isUnit (hc.isUnit_of_dvd' (h5.dvd_of_dvd_pow dd) (by simp))
  have hi : 5 ∣ (e : R).im := by
    rw [← hw, im_mul] at hd
    refine (h5.dvd_mul.mp (show 5 ∣ (w^5).re * (e : R).im from ?_)).resolve_left hnr
    have t := dvd_sub (dvd_sub hd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw5 1) (e : R).im))
        (dvd_mul_of_dvd_left hw5 (e : R).re)
    simpa only [add_sub_cancel_right] using t
  obtain ⟨v,hv⟩ := unit_fifth _ e e.isUnit hi rfl
  exact ⟨w*v, by rw [mul_pow, ← hv, hw]⟩

lemma split_pow {A B C X : ℤ} {k : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hcop : IsCoprime A B) (hc : IsCoprime A C)
    (he : A * B = C * X^k) :
    ∃ M N : ℤ, A = M^k ∧ B = C*N^k := by
  obtain ⟨D, hd⟩ := hc.symm.dvd_of_dvd_mul_left (show C ∣ A*B from ⟨_, he⟩)
  rw [hd] at he hB hcop
  have hdpos : 0 < D := pos_of_mul_pos_right hB hC.le
  have h : A * D = X^k := by
    apply mul_left_cancel₀ hC.ne'
    linear_combination he
  have hn : A.natAbs * D.natAbs = X.natAbs^k := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hnd : A.natAbs.Coprime D.natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_right_right
  obtain ⟨m, hm⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hnd.gcd_eq_one) hn
  obtain ⟨n, hn'⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hnd.symm.gcd_eq_one)
    ((Nat.mul_comm _ _).trans hn)
  refine ⟨m,n,?_,?_⟩
  · have t := Int.natAbs_of_nonneg hA.le
    rw [hm, Nat.cast_pow] at t
    exact t.symm
  · have t := Int.natAbs_of_nonneg hdpos.le
    rw [hn', Nat.cast_pow] at t
    rw [hd,t]

lemma finish25 (M N z : ℤ)
    (h : M^40 - 5*34171875^4*N^40 = 4*z^5 ∨
         M^40 - 5*34171875^4*N^40 = -(4*z^5))
    (ha : ¬ 5 ∣ M^40) : False := by
  have p : ∀ t : ZMod 25, t^40 = 0 ∨ t^40 = 1 := by decide
  have q : ∀ t : ZMod 25, 1 ≠ 4*t^5 ∧ 1 ≠ -(4*t^5) := by decide
  have hm : (M : ZMod 25)^40 = 1 := by
    rcases p (M : ZMod 25) with h0|h1
    · have hd : (25:ℤ) ∣ M^40 := (ZMod.intCast_zmod_eq_zero_iff_dvd (M^40) 25).mp
        (by push_cast; exact h0)
      exact False.elim (ha (dvd_trans (by decide : (5:ℤ) ∣ 25) hd))
    · exact h1
  have he : ((5*34171875^4 : ℤ) : ZMod 25) = 0 := by decide
  push_cast at he
  rcases h with h|h
  · apply (q (z : ZMod 25)).1
    have hh := congrArg (fun t : ℤ => (t : ZMod 25)) h
    push_cast at hh
    rw [hm,he] at hh
    linear_combination hh
  · apply (q (z : ZMod 25)).2
    have hh := congrArg (fun t : ℤ => (t : ZMod 25)) h
    push_cast at hh
    rw [hm,he] at hh
    linear_combination hh

lemma factors (A B y s X z : ℤ)
    (hy : y % 3 = 1) (hs : s = 34171875*X^10)
    (ha : 0 < A) (hb : 0 < B) (ha5 : ¬ 5 ∣ A)
    (hcop : IsCoprime A B)
    (hm : A*B = 5*s^4) (hp : A+B = 4*y+10*s^2)
    (hd : A-B = 4*z^5 ∨ A-B = -(4*z^5)) : False := by
  have hc5 : IsCoprime A 5 := cop_prime (by decide) ha5
  obtain ⟨_,n,_,hn⟩ := split_pow ha hb (by norm_num : (0:ℤ) < 5) hcop hc5 hm
  have hc3 : IsCoprime A 3 := by
    apply cop_prime (p := 3) (by decide)
    intro h3
    have hs3 : (3 : ℤ) ∣ s^2 := by
      rw [hs]
      exact dvd_pow (dvd_mul_of_dvd_left (by decide : (3:ℤ) ∣ 34171875) _) (by decide)
    have hB : B % 3 = 0 ∨ B % 3 = 2 := by
      have hh := congrArg (fun t : ℤ => (t : ZMod 3)) hn
      push_cast at hh
      have he : (B : ZMod 3) = 0 ∨ (B : ZMod 3) = 2 :=
        by rw [hh]; exact (by decide : ∀ t : ZMod 3, 5*t^4 = 0 ∨ 5*t^4 = 2) (n : ZMod 3)
      rcases he with he|he
      · have := (ZMod.intCast_zmod_eq_zero_iff_dvd B 3).mp he
        omega
      · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (B-2) 3).mp (by push_cast; rw [he]; ring)
        omega
    omega
  have hcc : IsCoprime A (5*34171875^4) := by
    rw [show (34171875 : ℤ) = 3^7*5^6 by norm_num]
    exact hc5.mul_right (hc3.pow_right.mul_right hc5.pow_right).pow_right
  have he : A*B = 5*34171875^4*X^40 := by rw [hm,hs]; ring
  obtain ⟨M,N,hM,hN⟩ := split_pow ha hb (by positivity) hcop hcc he
  rw [hM,hN] at hd
  rw [hM] at ha5
  exact finish25 M N z hd ha5

lemma last_step (y s X z : ℤ)
    (hy : y % 3 = 1) (hs : s = 34171875*X^10)
    (hys : IsCoprime y s) (h5y : ¬ 5 ∣ y) (hs2 : ¬ 2 ∣ s)
    (hp : 0 < 4*y+10*s^2)
    (he : y^2+5*y*s^2+5*s^4 = z^10) : False := by
  let A := 2*y+5*s^2+2*z^5
  let B := 2*y+5*s^2-2*z^5
  have sum : A+B = 4*y+10*s^2 := by dsimp [A,B]; ring
  have mul : A*B = 5*s^4 := by dsimp [A,B]; linear_combination 4*he
  have hs0 : s ≠ 0 := by omega
  have hm : 0 < A*B := by rw [mul]; positivity
  have pos : 0 < A ∧ 0 < B := by
    rcases mul_pos_iff.mp hm with h|h
    · exact h
    · omega
  have h5 : IsCoprime (A+B) 5 := by
    have h45 : IsCoprime (4:ℤ) 5 := ⟨-1,1,by norm_num⟩
    obtain ⟨c,d,hcd⟩ := h45.mul_left (cop_prime (by decide) h5y)
    rw [sum]
    exact ⟨c,d-2*c*s^2,by linear_combination hcd⟩
  have hc : IsCoprime (A+B) (A*B) := by
    rw [mul]
    apply h5.mul_right
    rw [sum]
    · have h2 : IsCoprime 2 s := (cop_prime (by decide) hs2).symm
      have h4 : IsCoprime (4*y) s := by
        rw [show (4:ℤ) = 2^2 by norm_num]
        exact h2.pow_left.mul_left hys
      obtain ⟨c,d,hcd⟩ := h4
      exact IsCoprime.pow_right (show IsCoprime (4*y+10*s^2) s from
        ⟨c,d-10*c*s, by linear_combination hcd⟩)
  have hc' : IsCoprime A B := by
    obtain ⟨c,d,hcd⟩ := hc.of_mul_right_left
    exact ⟨c+d,c,by linear_combination hcd⟩
  by_cases ha5 : 5 ∣ A
  · have hb5 : ¬ 5 ∣ B := fun hb =>
      (show ¬ IsUnit (5:ℤ) by rw [Int.isUnit_iff]; decide)
        (h5.symm.isUnit_of_dvd (dvd_add ha5 hb))
    apply factors B A y s X z hy hs pos.2 pos.1 hb5 hc'.symm
    · rw [mul_comm,mul]
    · rw [add_comm,sum]
    · right; dsimp [A,B]; ring
  · apply factors A B y s X z hy hs pos.1 pos.2 ha5 hc' mul sum
    left; dsimp [A,B]; ring

lemma descend (x y s : ℤ)
    (hy : y % 30 = 1) (hx : x % 2 = 1)
    (hys : IsCoprime y s) (hpos : 0 ≤ 4*y+5*s^2)
    (he : (y^2+5*y*s^2+5*s^4)*s = 34171875*x^10) : False := by
  let F := y^2+5*y*s^2+5*s^4
  have h5y : ¬ 5 ∣ y := by omega
  have hs2 : ¬ 2 ∣ s := by
    intro hs2
    have d : (2 : ℤ) ∣ 34171875*x^10 := by rw [← he]; exact dvd_mul_of_dvd_right hs2 _
    have hp : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp d).resolve_left (by decide))
    omega
  have hs0 : s ≠ 0 := by omega
  have hp : 0 < 4*y+10*s^2 := by nlinarith [sq_pos_of_ne_zero hs0]
  have hF : 0 < F := by
    have h : 0 < 16*F := by
      rw [show 16*F = (4*y+5*s^2)^2 + 10*(4*y+5*s^2)*s^2+5*s^4 by dsimp [F]; ring]
      positivity
    omega
  have hs : 0 < s := by
    have hx0 : x ≠ 0 := by omega
    exact pos_of_mul_pos_right (show 0 < F*s by rw [show F*s = _ from he]; positivity) hF.le
  have hcop : IsCoprime F s := by
    obtain ⟨i,j,hij⟩ := (show IsCoprime (y^2) s from hys.pow_left)
    exact ⟨i,j-i*(5*y*s+5*s^3),by dsimp [F]; linear_combination hij⟩
  have h3 : IsCoprime F 3 := by
    apply cop_prime (p := 3) (by decide)
    intro hd
    have hu : (y : ZMod 3) = 1 := by
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (y-1) 3).mpr (by omega)
      push_cast at hh
      exact sub_eq_zero.mp hh
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mpr hd
    dsimp [F] at hh
    push_cast at hh
    rw [hu] at hh
    exact (by decide : ∀ t : ZMod 3, 1^2+5*1*t^2+5*t^4 ≠ 0) _ hh
  have h5 : IsCoprime F 5 := by
    apply cop_prime (p := 5) (by decide)
    intro hd
    have d : (5:ℤ) ∣ y^2 := by
      obtain ⟨k,hk⟩ := hd
      exact ⟨k-y*s^2-s^4,by dsimp [F] at hk; linear_combination hk⟩
    exact h5y ((Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5:ℤ).natAbs)).dvd_of_dvd_pow d)
  have hc : IsCoprime F 34171875 := by
    rw [show (34171875:ℤ) = 3^7*5^6 by norm_num]
    exact h3.pow_right.mul_right h5.pow_right
  obtain ⟨z,X,hz,hX⟩ := split_pow hF hs (by norm_num) hcop hc he
  exact last_step y s X z (by omega) hX hys h5y hs2 hp hz

lemma impossible (b x y : ℤ) (hx : x % 2 = 1) (hy : y % 30 = 1)
    (hxy : IsCoprime x y)
    (he : y^5 = b^2 - 854296875*b*x^10 + 145964630126953125*x^20) : False := by
  let a : R := ⟨b-512578125*x^10,170859375*x^10⟩
  have hn : a.norm = y^5 := by rw [norm_def, he]; dsimp [a]; ring
  have hc3 : IsCoprime y 3 := cop_prime (by decide) (by omega)
  have hc5 : IsCoprime y 5 := cop_prime (by decide) (by omega)
  have hc : IsCoprime y (5*a.im) := by
    change IsCoprime y (5*(170859375*x^10))
    rw [show (170859375:ℤ) = 3^7*5^7 by norm_num]
    exact hc5.mul_right ((hc3.pow_right.mul_right hc5.pow_right).mul_right hxy.symm.pow_right)
  have hd : 5 ∣ a.im := dvd_mul_of_dvd_left (by decide : (5:ℤ) ∣ 170859375) _
  obtain ⟨w, hw⟩ := extract a y hn hc hd
  have hyw : w.norm = y := by
    rw [hw,map_pow] at hn
    exact (show Odd 5 by decide).pow_inj.mp hn
  have hi := congrArg (fun z : R => z.im) hw
  change 170859375*x^10 = (w^5).im at hi
  rw [fifth_im] at hi
  have hys : IsCoprime y w.im := by
    apply hc.of_isCoprime_of_dvd_right
    rw [hw,fifth_im]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  apply descend x y w.im hy hx hys
  · rw [← hyw,norm_def]
    nlinarith [sq_nonneg (2*w.re+w.im)]
  · rw [← hyw,norm_def]
    apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
    linear_combination -hi

end OMA_Helpers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro a b t u x y _ _ _ _ _ _ _ _ _ hxy _ _ _ _ hx hy _ _ _ _ _ _ _ _ _ _ _ _ he _
  exact OMA_Helpers.impossible b x y hx hy hxy he
