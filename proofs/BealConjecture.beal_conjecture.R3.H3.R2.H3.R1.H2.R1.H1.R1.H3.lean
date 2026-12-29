import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1.H3 states the same proposition as OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1.H3,
-- solved in proofs/BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H1.R1.H3.lean (LTS 6c6f8a2). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H1.R1.H3.lean (via LTS Wiki)

namespace OMA_Helpers

open QuadraticAlgebra

abbrev G := QuadraticAlgebra ℤ 1 1

private theorem sq_five (x y : ℤ) (h : x ^ 2 = 5 * y ^ 2) : y = 0 := by
  by_contra hy
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow (show (5 : ℤ) ∣ x ^ 2 from ⟨y ^ 2, h⟩)
  have he : y ^ 2 = 5 * k ^ 2 := by rw [hk] at h; nlinarith
  have ht : k.natAbs < y.natAbs := by
    have : k ^ 2 < y ^ 2 := by nlinarith [sq_pos_of_ne_zero hy]
    by_contra hn
    have hle : |y| ≤ |k| := by simp only [Int.abs_eq_natAbs]; omega
    nlinarith [sq_le_sq.mpr hle]
  have hk0 := sq_five y k he
  rw [hk0] at he
  exact hy (eq_zero_of_pow_eq_zero (by simpa using he : y ^ 2 = 0))
termination_by y.natAbs
decreasing_by exact ht

private theorem norm_zero_aux (z : G) (hz : z.norm = 0) : z = 0 := by
  rw [norm_def] at hz
  have h := sq_five (2 * z.re + z.im) z.im (by linear_combination 4 * hz)
  rw [h] at hz
  ext <;> simp [h]
  nlinarith

private theorem closest (x n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 4 * (x - q * n) ^ 2 ≤ n ^ 2 := by
  let q := (x + |n| / 2) / n
  have h := Int.emod_add_mul_ediv (x + |n| / 2) n
  have h₁ := Int.emod_nonneg (x + |n| / 2) hn
  have h₂ := Int.emod_lt_abs (x + |n| / 2) hn
  have h₃ : |2 * (x - q * n)| ≤ |n| := by
    rw [abs_le, mul_comm q]; unfold q; constructor <;> omega
  exact ⟨q, by nlinarith [sq_le_sq.mpr h₃]⟩

-- Round both coefficients of x times the conjugate of y, divided by the norm of y.
private theorem reduce_norm (x y : G) (hy : y.norm ≠ 0) :
    ∃ q : G, (x - q * y).norm.natAbs < y.norm.natAbs := by
  let p := x * star y
  obtain ⟨a, ha⟩ := closest p.re y.norm hy
  obtain ⟨b, hb⟩ := closest p.im y.norm hy
  let q : G := ⟨a,b⟩
  let r := x - q * y
  have he : r * star y = p - q * algebraMap ℤ G y.norm := by
    rw [algebraMap_norm_eq_mul_star]
    unfold r p; ring
  have hn : r.norm * y.norm =
      (p.re - a * y.norm) ^ 2 + (p.re - a * y.norm) * (p.im - b * y.norm) -
      (p.im - b * y.norm) ^ 2 := by
    have h := congrArg (fun z : G => z.norm) he
    rw [map_mul, QuadraticAlgebra.norm_star, norm_def (p - _)] at h
    simp only [re_sub, im_sub, re_mul, im_mul, algebraMap_re, algebraMap_im,
      mul_zero, add_zero, zero_add, q] at h
    linear_combination h
  have hlt : |r.norm * y.norm| < y.norm ^ 2 := by
    rw [hn, abs_lt]
    constructor <;> linarith only [ha,hb,sq_pos_of_ne_zero hy,
      sq_nonneg (p.re - a * y.norm + (p.im - b * y.norm)),
      sq_nonneg (p.re - a * y.norm - (p.im - b * y.norm))]
  rw [abs_mul, ← sq_abs y.norm, sq] at hlt
  have : |r.norm| < |y.norm| := lt_of_mul_lt_mul_right hlt (abs_nonneg _)
  simp only [Int.abs_eq_natAbs] at this
  exact ⟨q, show r.norm.natAbs < y.norm.natAbs by omega⟩

private theorem bezout (x y : G) :
    ∃ g a b : G, g ∣ x ∧ g ∣ y ∧ g = a * x + b * y := by
  by_cases hy : y.norm = 0
  · rw [norm_zero_aux y hy]
    exact ⟨x,1,0,dvd_refl _,dvd_zero _,by ring⟩
  obtain ⟨q, hq⟩ := reduce_norm x y hy
  obtain ⟨g,a,b,h₁,h₂,h₃⟩ := bezout y (x - q * y)
  refine ⟨g,b,a - b * q,?_,h₁,?_⟩
  · simpa using dvd_add h₂ (dvd_mul_of_dvd_right h₁ q)
  · linear_combination h₃
termination_by y.norm.natAbs
decreasing_by exact hq

-- Multiplication by one of the two reciprocal fifth powers reduces the coefficient.
private theorem unit_step (u : G) (hu : IsUnit u.norm) (h5 : 5 ∣ u.im) (h0 : u.im ≠ 0) :
    ∃ q r : G, q * r = 1 ∧ q.norm = -1 ∧
      5 ∣ (u * q ^ 5).im ∧ (u * q ^ 5).im.natAbs < u.im.natAbs := by
  have hn := Int.isUnit_iff.mp hu
  rw [norm_def] at hn
  have hs : 25 ≤ u.im ^ 2 := by
    rcases (show u.im ≤ -5 ∨ 5 ≤ u.im by omega) with h | h <;> nlinarith
  have h₁ : |10 * u.im| < |5 * (2 * u.re + u.im)| := by
    apply sq_lt_sq.mp
    rcases hn with h | h <;> linarith only [h, hs]
  have h₂ : |5 * (2 * u.re + u.im)| < |12 * u.im| := by
    apply sq_lt_sq.mp
    rcases hn with h | h <;> linarith only [h, hs]
  simp only [Int.abs_eq_natAbs] at h₁ h₂
  let f : G := ⟨0,1⟩
  let g : G := ⟨-1,1⟩
  have hfg : f * g = 1 := by ext <;> norm_num [f,g]
  have hf : f ^ 5 = (⟨3,5⟩ : G) := by
    rw [show f ^ 5 = f * f * f * f * f by ring]
    ext <;> norm_num [f]
  have hg : g ^ 5 = (⟨-8,5⟩ : G) := by
    rw [show g ^ 5 = g * g * g * g * g by ring]
    ext <;> norm_num [g]
  by_cases h : (5 * u.re - 3 * u.im).natAbs < u.im.natAbs
  · refine ⟨g,f,(mul_comm _ _).trans hfg,by norm_num [norm_def,g],?_⟩
    have eg : (u * g ^ 5).im = 5 * u.re - 3 * u.im := by rw [hg,im_mul]; dsimp only; ring
    rw [eg]; exact ⟨by omega,h⟩
  · refine ⟨f,g,hfg,by norm_num [norm_def,f],?_⟩
    have ef : (u * f ^ 5).im = 5 * u.re + 8 * u.im := by rw [hf,im_mul]; dsimp only; ring
    rw [ef]; constructor <;> omega

private theorem unit_root (u : G) (hu : IsUnit u.norm) (h5 : 5 ∣ u.im) :
    ∃ v : G, u = v ^ 5 := by
  by_cases h : u.im = 0
  · have hn := Int.isUnit_iff.mp hu
    rw [norm_def,h] at hn
    have hr : u.re = 1 ∨ u.re = -1 := by
      have hp : (u.re - 1) * (u.re + 1) = 0 := by
        rcases hn with hn | hn <;> nlinarith [sq_nonneg u.re]
      rcases mul_eq_zero.mp hp with he | he <;> omega
    have he : u = 1 ∨ u = -1 := by
      rcases hr with hr | hr
      · left; ext <;> simp [h,hr]
      · right; ext <;> simp [h,hr]
    exact ⟨u, by rcases he with rfl | rfl <;> ring⟩
  obtain ⟨q,r,hqr,hq,hdiv,hle⟩ := unit_step u hu h5 h
  have hm : IsUnit (u * q ^ 5).norm := by
    rw [map_mul,map_pow,hq]; exact hu.mul (isUnit_neg_one.pow _)
  obtain ⟨v,hv⟩ := unit_root (u * q ^ 5) hm hdiv
  refine ⟨v * r, ?_⟩
  rw [mul_pow, ← hv, mul_assoc, ← mul_pow, hqr, one_pow, mul_one]
termination_by u.im.natAbs
decreasing_by exact hle

private theorem coprime_conj (z : G) (hc : IsCoprime z.norm z.im) (h5 : 5 ∣ z.im) :
    IsCoprime z (star z) := by
  have h : IsCoprime z.norm (5 * z.im ^ 2) :=
    (hc.of_isCoprime_of_dvd_right h5).mul_right hc.pow_right
  have hd : (star z - z) ^ 2 = algebraMap ℤ G (5 * z.im ^ 2) := by
    ext <;> simp only [sq, re_mul, im_mul, re_sub, im_sub, re_star, im_star,
      algebraMap_re, algebraMap_im] <;> ring
  have hc' := h.map (algebraMap ℤ G)
  rw [algebraMap_norm_eq_mul_star, ← hd] at hc'
  obtain ⟨a,b,he⟩ := hc'.of_mul_left_left.of_isCoprime_of_dvd_right
    (dvd_pow_self (star z - z) (by decide : 2 ≠ 0))
  exact ⟨a-b,b,by linear_combination he⟩

-- The fifth power of a gcd of z and d divides z and is divisible by z.
private theorem factor (z : G) (d : ℤ) (hn : z.norm = d ^ 5) (hne : z.norm ≠ 0)
    (hc : IsCoprime z (star z)) : ∃ w u : G, z = w ^ 5 * u ∧ IsUnit u.norm := by
  let t := algebraMap ℤ G d
  have ht : t ^ 5 = z * star z := by
    unfold t; rw [← map_pow, ← hn, algebraMap_norm_eq_mul_star]
  obtain ⟨w,a,b,hwz,hwt,hw⟩ := bezout z t
  have h₁ : w ^ 5 ∣ z := by
    apply (hc.of_isCoprime_of_dvd_left hwz).pow_left.dvd_of_dvd_mul_right
    rw [← ht]
    exact pow_dvd_pow_of_dvd hwt _
  have h₂ : z ∣ w ^ 5 := by
    rw [hw]
    have h : z ∣ (b * t) ^ 5 := by
      rw [mul_pow,ht]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    apply (dvd_sub_left h).mp
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow (a * z + b * t) (b * t) 5)
    rw [add_sub_cancel_right]; exact dvd_mul_left _ _
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  refine ⟨w,u,hu,?_⟩
  have he : z.norm = z.norm * (u.norm * v.norm) := by
    calc
      z.norm = (w ^ 5 * u).norm := congrArg (fun x : G => x.norm) hu
      _ = z.norm * (u.norm * v.norm) := by rw [hv,map_mul,map_mul]; ring
  exact isUnit_iff_exists_inv.mpr ⟨v.norm, (mul_left_cancel₀ hne ((mul_one z.norm).trans he)).symm⟩

private theorem fifth_im (w : G) :
    (w ^ 5).im = 5 * w.im * (w.norm ^ 2 + 5 * w.norm * w.im ^ 2 + 5 * w.im ^ 4) := by
  rw [show w ^ 5 = w * w * w * w * w by ring]
  simp only [im_mul, re_mul, norm_def]
  ring

private theorem extract (z : G) (d : ℤ) (hn : z.norm = d ^ 5) (hne : z.norm ≠ 0)
    (hc : IsCoprime z.norm z.im) (h5 : 5 ∣ z.im) : ∃ w : G, z = w ^ 5 := by
  obtain ⟨w,u,he,hu⟩ := factor z d hn hne (coprime_conj z hc h5)
  have hc5 : IsCoprime (5 : ℤ) (w ^ 5).norm := by
    apply (hc.symm.of_isCoprime_of_dvd_left h5).of_isCoprime_of_dvd_right
    rw [he,map_mul]; exact dvd_mul_right _ _
  have hwi : (5 : ℤ) ∣ (w ^ 5).im := by
    rw [fifth_im,mul_assoc]; exact dvd_mul_right _ _
  have hui : (5 : ℤ) ∣ u.im := by
    apply hc5.dvd_of_dvd_mul_left
    obtain ⟨i,hi⟩ := hwi
    obtain ⟨j,hj⟩ := h5
    rw [he,im_mul] at hj
    let x := (w ^ 5).re
    refine ⟨x * j - i * x * u.re - 5 * i ^ 2 * u.im,?_⟩
    rw [norm_def,hi]
    rw [hi] at hj
    unfold x
    linear_combination (w ^ 5).re * hj
  obtain ⟨v,hv⟩ := unit_root u hu hui
  exact ⟨w*v,by rw [mul_pow,← hv,← he]⟩

private theorem split_power (y Q c : ℤ) (k : ℕ)
    (hc : IsCoprime Q (5 * y)) (he : 5 * y * Q = 5 ^ (k + 2) * c ^ 5) :
    ∃ m n : ℤ, y ^ 2 = 5 ^ (k + k + 2) * m ^ 5 ∧ Q = n ^ 5 := by
  have eq : y * Q = 5 ^ (k + 1) * c ^ 5 := by
    apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by decide)
    rw [pow_succ (5 : ℤ) (k+1)] at he
    linear_combination he
  have hdiv : 5 ^ (k + 1) ∣ y :=
    hc.of_mul_right_left.symm.pow_left.dvd_of_dvd_mul_right ⟨c ^ 5,eq⟩
  obtain ⟨r, hr⟩ := hdiv
  have e : r * Q = c ^ 5 := by
    rw [hr,mul_assoc] at eq
    exact mul_left_cancel₀ (by positivity : (5 : ℤ) ^ (k+1) ≠ 0) eq
  have hcop := hc.of_mul_right_right
  rw [hr] at hcop
  have hp := hcop.of_mul_right_right
  obtain ⟨m,hm⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hp.symm (by decide : Odd 5) e
  obtain ⟨n,hn⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hp (by decide : Odd 5)
    ((mul_comm _ _).trans e)
  refine ⟨m ^ 2,n,?_,hn⟩
  rw [hr,hm,show k+k+2 = (k+1)+(k+1) by omega,pow_add (5 : ℤ) (k+1) (k+1)]
  ring

private theorem decrease (w : G) (Q : ℤ) (hy : w.im ≠ 0)
    (hQ : Q = w.norm ^ 2 + 5 * w.norm * w.im ^ 2 + 5 * w.im ^ 4) :
    0 < Q ∧ (w.im ^ 2).natAbs < (5 * w.im * Q).natAbs := by
  have h : 16 * Q = (2 * w.re + w.im) ^ 4 +
      10 * ((2 * w.re + w.im) * w.im) ^ 2 + 5 * w.im ^ 4 := by
    rw [hQ,norm_def]; ring
  have h₁ : 1 ≤ w.im ^ 2 := by have := sq_pos_of_ne_zero hy; omega
  have h₂ : |w.im| ≤ w.im ^ 2 := by
    rw [abs_le]; constructor <;> linarith only [h₁,sq_nonneg (w.im - 1),sq_nonneg (w.im + 1)]
  have h₃ : |w.im| < 5 * Q := by
    linarith only [h,h₁,h₂,sq_nonneg ((2 * w.re + w.im) ^ 2),
      sq_nonneg ((2 * w.re + w.im) * w.im),sq_nonneg (w.im ^ 2 - 1)]
  have hpos : 0 < Q := by linarith only [h₃,abs_nonneg w.im]
  have hlt : |w.im ^ 2| < |5 * w.im * Q| := by
    rw [abs_pow, sq, abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (by decide : (0:ℤ) < 5)]
    linarith only [mul_lt_mul_of_pos_left h₃ (abs_pos.mpr hy)]
  simp only [Int.abs_eq_natAbs] at hlt
  exact ⟨hpos,by omega⟩

-- If z = w ^ 5, the new norm is Q and the new coefficient is w.im ^ 2.
private theorem descent (z : G) (d c : ℤ) (k : ℕ) (hn : z.norm = d ^ 5)
    (hne : z.norm ≠ 0) (hc : IsCoprime z.norm z.im)
    (hi : z.im = 5 ^ (k+2) * c ^ 5) (hz : z.im ≠ 0) : False := by
  have h5 : 5 ∣ z.im := by
    rw [hi]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨w, hw⟩ := extract z d hn hne hc h5
  let Q := w.norm ^ 2 + 5 * w.norm * w.im ^ 2 + 5 * w.im ^ 4
  have he : z.im = 5 * w.im * Q := by rw [hw]; exact fifth_im w
  have hy : w.im ≠ 0 := by intro h; rw [he,h] at hz; simp at hz
  have hcop : IsCoprime w.norm (5 * w.im) := by
    rw [he, hw, map_pow] at hc
    exact hc.of_mul_right_left.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 5 ≠ 0))
  have hq : IsCoprime Q (5 * w.im) := by
    have hh : Q = w.norm ^ 2 + (5 * w.im) * (w.norm * w.im + w.im ^ 3) := by
      unfold Q; ring
    rw [hh]; exact hcop.pow_left.add_mul_left_left _
  obtain ⟨m,n,hm,hqpow⟩ := split_power w.im Q c k hq (he.symm.trans hi)
  obtain ⟨hqpos,hlt⟩ := decrease w Q hy rfl
  let v : G := ⟨w.norm + 2 * w.im ^ 2, w.im ^ 2⟩
  have hv : v.norm = Q := by
    rw [norm_def]; dsimp only [v,Q]; ring
  have hlt' : v.im.natAbs < z.im.natAbs := by rw [he]; exact hlt
  exact descent v n m (k+k) (hv.trans hqpow) (by rw [hv]; exact hqpos.ne')
    (by rw [hv]; exact hq.of_mul_right_right.pow_right) hm (pow_ne_zero 2 hy)
termination_by z.im.natAbs
decreasing_by exact hlt'

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1.H3 := by
  intro a b t u v c d _ _ _ _ _ _ _ _ _ _ hb hcd hc hd _ hs _ _ _ _ _ _ _ _ hQ
  let L := (5 : ℤ) ^ 7 * (c ^ 2) ^ 5
  let z : G := ⟨(b : ℤ) - 3 * L, L⟩
  have hL : 4 * (b : ℤ) = 5 * L + 3 * v ^ 2 := by
    rw [← hb]
    have h : (2 * u - v) ^ 2 = 5 * L := by rw [hs]; unfold L; ring
    linear_combination h
  have hn : z.norm = d ^ 5 := by
    rw [QuadraticAlgebra.norm_def]
    dsimp only [z]
    apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
    linear_combination hQ + ((b : ℤ) - 5 * L + 3 * v ^ 2) * hL
  have hd0 : d ≠ 0 := by omega
  have hcop : IsCoprime z.norm z.im := by
    rw [hn]
    change IsCoprime (d ^ 5) (5 ^ 7 * (c ^ 2) ^ 5)
    exact (hcd.of_mul_left_left.symm.pow_right.mul_right
      hcd.of_mul_left_right.symm.pow_right.pow_right).pow_left
  exact descent z d (c ^ 2) 5 hn (by rw [hn]; exact pow_ne_zero 5 hd0) hcop rfl
    (by change L ≠ 0; unfold L; positivity)
