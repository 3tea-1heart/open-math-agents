import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1
import Mathlib

namespace OMA_Helpers
open QuadraticAlgebra

abbrev G := QuadraticAlgebra ℤ 1 1

lemma p5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

lemma nonsq (a b : ℤ) (h : a ^ 2 = 5 * b ^ 2) : b = 0 := by
  by_contra hb
  obtain ⟨k, hk⟩ := p5.dvd_of_dvd_pow (show (5 : ℤ) ∣ a ^ 2 from ⟨_, h⟩)
  rw [hk] at h
  have he : b ^ 2 = 5 * k ^ 2 := by linarith
  have hl : k.natAbs < b.natAbs := by
    have := sq_pos_of_ne_zero hb
    have hs : k ^ 2 < b ^ 2 := by linarith
    rw [sq_lt_sq, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hs
    exact Int.ofNat_lt.mp hs
  have hk0 := nonsq b k he
  rw [hk0] at he
  exact hb (sq_eq_zero_iff.mp (by simpa using he))
termination_by b.natAbs
decreasing_by exact hl

lemma nz (y : G) (hy : y ≠ 0) : y.norm ≠ 0 := by
  intro h
  rw [norm_def] at h
  have hi := nonsq (2*y.re+y.im) y.im (by linear_combination 4*h)
  rw [hi] at h
  apply hy
  ext
  · simp at h
    simpa using h
  · exact hi

lemma divG (x y : G) (hy : y ≠ 0) :
    ∃ q : G, (x - y*q).norm.natAbs < y.norm.natAbs := by
  let m := y.norm.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (nz y hy)
  let c : G := if 0 ≤ y.norm then star y else -star y
  have hc : c.norm.natAbs = m := by unfold c; split <;> simp [m]
  have hcy : c * y = algebraMap ℤ G (m : ℤ) := by
    unfold c m
    rw [mul_comm]
    split
    · rw [Int.natAbs_of_nonneg (by assumption), algebraMap_norm_eq_mul_star]
    · rw [← Int.abs_eq_natAbs, abs_of_nonpos (by omega), map_neg,
        algebraMap_norm_eq_mul_star, mul_neg]
  let e := c * x
  let q : G := ⟨e.re.bdiv m, e.im.bdiv m⟩
  let r := c * (x - y*q)
  have he : r = e - algebraMap ℤ G (m : ℤ) * q := by
    unfold r e
    rw [mul_sub, ← mul_assoc, hcy]
  have bound (z : ℤ) : 4 * (z - m * z.bdiv m)^2 ≤ (m : ℤ)^2 := by
    rw [← Int.bmod_eq_self_sub_mul_bdiv]
    have := Int.le_bmod (x := z) hm
    have := Int.bmod_le (x := z) hm
    have h1 : -(m : ℤ) ≤ 2 * z.bmod m := by omega
    have h2 : 2 * z.bmod m ≤ m := by omega
    nlinarith
  have hr : 4*r.re^2 ≤ (m : ℤ)^2 := by rw [he]; simpa [q] using bound e.re
  have hi : 4*r.im^2 ≤ (m : ℤ)^2 := by rw [he]; simpa [q] using bound e.im
  have hl : |r.norm| < (m : ℤ)^2 := by
    rw [norm_def, abs_lt]
    have hp : (0 : ℤ) < m := by omega
    constructor <;> nlinarith [sq_nonneg (r.re + r.im), sq_nonneg (r.re - r.im),
      sq_nonneg r.re, sq_nonneg r.im, sq_pos_of_pos hp]
  have hn : r.norm.natAbs < m * m := by
    rw [sq, ← Int.natCast_mul, Int.abs_eq_natAbs] at hl
    exact_mod_cast hl
  unfold r at hn
  rw [map_mul, Int.natAbs_mul, hc] at hn
  exact ⟨q, Nat.lt_of_mul_lt_mul_left hn⟩

noncomputable abbrev ed : EuclideanDomain G := by
  classical
  let q (x y : G) : G := if h : y = 0 then 0 else (divG x y h).choose
  exact {
    quotient := q, quotient_zero := fun _ => dif_pos rfl
    remainder := fun x y => x - y * q x y, quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure fun x : G => x.norm.natAbs).wf
    remainder_lt := fun x y hy => by simp only [q, dif_neg hy]; exact (divG x y hy).choose_spec
    mul_left_not_lt := fun x y hy => by
      rw [map_mul, Int.natAbs_mul]
      have h : 1 ≤ y.norm.natAbs := Int.natAbs_pos.mpr (nz y hy)
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.norm.natAbs h)
  }

lemma smaller (a b : ℤ) (hu : IsUnit (a*a + 1*a*b - 1*b*b))
    (h5 : 5 ∣ b) (hb : b ≠ 0) :
    (5*a + 8*b).natAbs < b.natAbs ∨ (5*a - 3*b).natAbs < b.natAbs := by
  have hb2 : 25 ≤ b^2 := by
    rcases (by omega : b ≥ 5 ∨ b ≤ -5) with h | h <;> nlinarith
  have hl : (9*b)^2 < (10*a+5*b)^2 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> linarith
  have hr : (10*a+5*b)^2 < (13*b)^2 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> linarith
  rw [sq_lt_sq, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hl hr
  omega

lemma unit5 (z : G) (hu : IsUnit z) (h5 : 5 ∣ z.im) :
    ∃ d : G, z = d^5 := by
  have hn := isUnit_iff_norm_isUnit.mp hu
  rw [norm_def] at hn
  by_cases h : z.im = 0
  · have h1 : z.re * z.re = 1 := by
      rw [h] at hn
      rcases Int.isUnit_iff.mp hn with he | he <;> nlinarith
    have hz : z*z = 1 := by ext <;> simp [h, h1]
    exact ⟨z, by rw [show z^5 = z*z*(z*z)*z by ring, hz, one_mul, one_mul]⟩
  have step : ∃ c d : G, c*d = 1 ∧ 5 ∣ (z*c^5).im ∧
      (z*c^5).im.natAbs < z.im.natAbs := by
    rcases smaller z.re z.im hn h5 h with hl | hl
    · refine ⟨⟨0,1⟩, ⟨-1,1⟩, by decide, ?_⟩
      rw [show (⟨0,1⟩ : G)^5 = ⟨3,5⟩ by decide, im_mul]
      simp only [one_mul]
      constructor <;> omega
    · refine ⟨⟨-1,1⟩, ⟨0,1⟩, by decide, ?_⟩
      rw [show (⟨-1,1⟩ : G)^5 = ⟨-8,5⟩ by decide, im_mul]
      simp only [one_mul]
      constructor <;> omega
  obtain ⟨c,d,hcd,hc,hl⟩ := step
  have hc' : IsUnit c := isUnit_of_dvd_one ⟨d,hcd.symm⟩
  obtain ⟨v,hv⟩ := unit5 (z*c^5) (hu.mul (hc'.pow 5)) hc
  exact ⟨v*d, by rw [mul_pow, ← hv, mul_assoc, ← mul_pow, hcd, one_pow, mul_one]⟩
termination_by z.im.natAbs
decreasing_by exact hl

def F (m n : ℤ) := (m^2+m*n)^2 + 3*(m^2+m*n)*n^2 + n^4

lemma im5 (z : G) : (z^5).im = 5 * z.im * F z.re z.im := by
  rw [show z^5 = z*z*(z*z)*z by ring]
  simp only [im_mul, re_mul, F]
  ring

lemma normcop (z : G) (h : IsCoprime z.norm z.im) (h5 : 5 ∣ z.im) :
    IsCoprime z (star z) := by
  have hc : IsCoprime z.norm (5*z.im) :=
    (h.of_isCoprime_of_dvd_right h5).mul_right h
  obtain ⟨r,s,hrs⟩ := hc.map (algebraMap ℤ G)
  have he : algebraMap ℤ G (5*z.im) = (⟨-1,2⟩ : G)*(z - star z) := by
    ext <;> simp <;> ring
  rw [algebraMap_norm_eq_mul_star, he] at hrs
  exact ⟨r*star z + s*(⟨-1,2⟩ : G), -(s*(⟨-1,2⟩ : G)), by linear_combination hrs⟩

lemma unit_im (z v u : G) (h : IsCoprime z.norm z.im) (h5 : 5 ∣ z.im)
    (he : v^5 * u = z) : 5 ∣ u.im := by
  have hn : v.norm^5 ∣ z.norm := ⟨u.norm, by rw [← he, map_mul, map_pow]⟩
  have hc : IsCoprime (5 : ℤ) (v.norm^5) :=
    (h.symm.of_isCoprime_of_dvd_left h5).of_isCoprime_of_dvd_right hn
  apply hc.dvd_of_dvd_mul_left
  have hh : algebraMap ℤ G (v.norm^5) * u = z * star (v^5) := by
    rw [← map_pow, algebraMap_norm_eq_mul_star, ← he]
    ring
  have hi := congrArg (fun x : G => x.im) hh
  simp only [im_mul, algebraMap_re, algebraMap_im, im_star, zero_mul,
    one_mul, add_zero, im5] at hi
  rw [hi]
  obtain ⟨k,hk⟩ := h5
  rw [hk]
  exact ⟨-z.re*v.im*F v.re v.im + k*(star (v^5)).re - 5*k*v.im*F v.re v.im,
    by ring⟩

lemma extract (z : G) (e : ℤ) (h : IsCoprime z.norm z.im) (h5 : 5 ∣ z.im)
    (he : z.norm = e^5) : ∃ v : G, v^5 = z := by
  have hmul : z * star z = (algebraMap ℤ G e)^5 := by
    rw [← algebraMap_norm_eq_mul_star, he, map_pow]
  let _ : EuclideanDomain G := ed
  let _ := IsBezout.toGCDDomain G
  have ha : ∃ v : G, Associated (v^5) z :=
    exists_associated_pow_of_mul_eq_pow
      (gcd_isUnit_iff_isRelPrime.mpr (normcop z h h5).isRelPrime) hmul
  obtain ⟨v,u,hu⟩ := ha
  obtain ⟨d,hd⟩ := unit5 u.val u.isUnit (unit_im z v u.val h h5 hu)
  exact ⟨v*d, by rw [mul_pow, ← hd]; exact hu⟩

lemma copF (v : G) (h : IsCoprime v.norm (5*v.im)) :
    IsCoprime (F v.re v.im) (5*v.im) := by
  have he : F v.re v.im = v.norm^2 + 5*v.im*(v.im*(v.re^2+v.re*v.im)) := by
    rw [norm_def, F]
    ring
  rw [he]
  exact (h.pow_left (m := 2)).add_mul_left_left _

lemma cop3 (m n : ℤ) (hc : IsCoprime (F m n) n) :
    IsCoprime (F m n) 3 := by
  have h3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  apply IsCoprime.symm
  apply h3.coprime_iff_not_dvd.mpr
  intro hd
  have ht : ∀ a b : ZMod 3, (a^2+a*b)^2 + 3*(a^2+a*b)*b^2 + b^4 = 0 → b = 0 := by
    decide
  have hn : (3 : ℤ) ∣ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (F m n) 3).mpr hd
    unfold F at he
    push_cast at he
    exact ht m n he
  exact h3.not_isUnit (hc.isUnit_of_dvd' hd hn)

lemma shrink (m n : ℤ) (hn : n ≠ 0) :
    (n^2).natAbs < (5*n*F m n).natAbs := by
  have hf : 5*n^4 ≤ 16*F m n := by
    have he : 16*F m n = (2*m+n)^4 + 10*((2*m+n)*n)^2 + 5*n^4 := by
      unfold F
      ring
    rw [he]
    linarith [sq_nonneg ((2*m+n)*n), show 0 ≤ (2*m+n)^4 by positivity]
  have hk : n^2 ≤ n^4 := by
    have h : (1 : ℤ) ≤ n^2 := sq_pos_of_ne_zero hn
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg n)]
  have hh : |n| < 5*|F m n| := by
    have hle : |n| ≤ n^2 := by
      have := abs_pos.mpr hn
      have h : (1 : ℤ) ≤ |n| := by omega
      nlinarith [sq_abs n]
    linarith [le_abs_self (F m n), abs_pos.mpr hn]
  rw [← Int.ofNat_lt, ← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_pow, abs_mul,
    abs_mul, abs_of_pos (by decide : (0 : ℤ) < 5)]
  simpa only [sq, mul_left_comm, mul_assoc, mul_comm] using
    (mul_lt_mul_of_pos_left hh (abs_pos.mpr hn))

lemma descent (z : G) (e d : ℤ) (i j : ℕ)
    (hc : IsCoprime z.norm z.im) (h25 : 25 ∣ z.im) (hz : z.im ≠ 0)
    (he : z.norm = e^5) (hd : z.im * (3^i * 5^j) = d^5) : False := by
  have h5 : 5 ∣ z.im := dvd_trans (by decide : (5 : ℤ) ∣ 25) h25
  obtain ⟨v,hv⟩ := extract z e hc h5 he
  have hi : z.im = 5*v.im*F v.re v.im := by rw [← hv, im5]
  have hn : v.im ≠ 0 := by intro h; rw [hi, h, mul_zero, zero_mul] at hz; contradiction
  have hvn : v.norm ∣ z.norm := by
    rw [← hv, map_pow]
    exact dvd_pow_self _ (by decide)
  have hc' := copF v (hc.mono hvn (show 5*v.im ∣ z.im from ⟨_,hi⟩))
  have hf := hc'.of_mul_right_right
  have hn5 : 5 ∣ v.im := by
    have h : (5 : ℤ)*5 ∣ 5*(v.im*F v.re v.im) := by
      rw [← mul_assoc, ← hi]
      exact h25
    exact hc'.of_mul_right_left.symm.dvd_of_dvd_mul_right
      ((mul_dvd_mul_iff_left (by decide : (5 : ℤ) ≠ 0)).mp h)
  have hco : IsCoprime (F v.re v.im) (5*v.im*(3^i * 5^j)) :=
    hc'.mul_right ((cop3 _ _ hf).pow_right.mul_right hc'.of_mul_right_left.pow_right)
  have hm : F v.re v.im * (5*v.im*(3^i * 5^j)) = d^5 := by
    rw [← hd, hi]
    ring
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hco (show Odd 5 from ⟨2,rfl⟩) hm
  let w : G := ⟨v.re^2 + v.re*v.im + v.im^2, v.im^2⟩
  have hw : w.norm = F v.re v.im := by simp only [w,norm_def,F]; ring
  have hl : w.im.natAbs < z.im.natAbs := by rw [hi]; exact shrink _ _ hn
  refine descent w a (b^2) (i*2) ((j+1)*2) ?_ ?_ (pow_ne_zero 2 hn) (hw.trans ha) ?_
  · rw [hw]
    exact hf.pow_right
  · exact pow_dvd_pow_of_dvd hn5 2
  · change v.im^2 * _ = _
    rw [pow_mul, pow_mul, pow_succ (5 : ℤ) j, pow_right_comm b, ← hb]
    ring
termination_by z.im.natAbs
decreasing_by exact hl

lemma obstruction (a u w : ℤ)
    (he : a ^ 5 = w * (5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4)) :
    5 ∣ w := by
  by_contra hn
  have hc : IsCoprime w 25 := (p5.coprime_iff_not_dvd.mpr hn).symm.pow_right (n := 2)
  obtain ⟨i,j,hij⟩ := hc
  have hinv := congrArg (Int.cast (R := ZMod 25)) hij
  push_cast at hinv
  rw [show (25 : ZMod 25) = 0 by decide, mul_zero, add_zero] at hinv
  have h := congrArg (Int.cast (R := ZMod 25)) he
  push_cast at h
  have he' : ((i : ZMod 25)*a)^5 = 5*((i : ZMod 25)*u)^4 - 270*((i : ZMod 25)*u)^3 +
      98415*((i : ZMod 25)*u) - 531441 := by
    calc
      _ = ((i : ZMod 25)*w) * (5*((i : ZMod 25)*u)^4 -
          270*((i : ZMod 25)*u)^3*((i : ZMod 25)*w) +
          98415*((i : ZMod 25)*u)*((i : ZMod 25)*w)^3 -
          531441*((i : ZMod 25)*w)^4) := by rw [mul_pow, h]; ring
      _ = _ := by rw [hinv]; ring
  have hp : ∀ x : ZMod 25, x^5 = 0 ∨ x^5 = 1 ∨ x^5 = 7 ∨ x^5 = 18 ∨ x^5 = 24 := by
    decide
  have hq : ∀ y : ZMod 25, 5*y^4-270*y^3+98415*y-531441 = 9 ∨
      5*y^4-270*y^3+98415*y-531441 = 19 := by decide
  have ht := hp ((i : ZMod 25)*a)
  rw [he'] at ht
  rcases hq ((i : ZMod 25)*u) with h1 | h1 <;> rw [h1] at ht <;> revert ht <;> decide

lemma finish (a b k : ℤ) (hk : k ≠ 0) (hb : IsCoprime b (5*k))
    (h3 : IsCoprime b 3)
    (he : a^5 = 25*k*(b^2+5*(10935*k^2)*(10935*k^2-b))) : False := by
  let y := 10935*k^2
  let z : G := ⟨b-3*y,y⟩
  have hz : z.norm = b^2 + 5*y*(y-b) := by simp only [z,norm_def]; ring
  have hy : IsCoprime b y := by
    rw [show y = 3^7 * 5 * k^2 by unfold y; ring]
    exact (h3.pow_right.mul_right hb.of_mul_right_left).mul_right hb.of_mul_right_right.pow_right
  have hc : IsCoprime z.norm z.im := by
    rw [hz, show 5*y*(y-b) = y*(5*(y-b)) by ring]
    exact hy.pow_left.add_mul_left_left _
  have h25 : IsCoprime z.norm (25*k) := by
    have h5 := hc.of_isCoprime_of_dvd_right (show (5 : ℤ) ∣ z.im from ⟨2187*k^2, by
      change y = _
      unfold y
      ring⟩)
    have hkk := hc.of_isCoprime_of_dvd_right (show k ∣ z.im from ⟨10935*k, by
      change y = _
      unfold y
      ring⟩)
    exact (h5.pow_right (n := 2)).mul_right hkk
  have hm : z.norm * (25*k) = a^5 := by rw [hz, mul_comm]; exact he.symm
  obtain ⟨⟨e,he'⟩,⟨d,hd⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd h25 (show Odd 5 from ⟨2,rfl⟩) hm
  obtain ⟨l,hl⟩ := p5.dvd_of_dvd_pow (show (5 : ℤ) ∣ d^5 from
    ⟨5*k, by rw [← hd]; ring⟩)
  have hk5 : k = 125*l^5 := by rw [hl] at hd; linarith
  refine descent z e (9*d^2) 3 3 hc ?_ ?_ he' ?_
  · change 25 ∣ 10935*k^2
    rw [hk5]
    exact ⟨10935*625*l^10, by ring⟩
  · change 10935*k^2 ≠ 0
    exact mul_ne_zero (by decide) (pow_ne_zero _ hk)
  · change 10935*k^2 * _ = _
    rw [mul_pow (9 : ℤ), pow_right_comm d, ← hd]
    ring

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro a b t u w _ _ _ _ _ _ hb3 _ _ _ _ _ huw _ hw hb _ _ he
  obtain ⟨k,rfl⟩ := obstruction a u w he
  have hk : k ≠ 0 := by intro h; apply hw; rw [h,mul_zero]
  have hc : IsCoprime (b : ℤ) (5*k) := by
    rw [hb, show u^2 - 27*u*(5*k) + 729*(5*k)^2 =
      u^2 + 5*k*(-27*u + 729*(5*k)) by ring]
    exact huw.pow_left.add_mul_left_left _
  have h3 : IsCoprime (b : ℤ) 3 := by
    exact ((show Prime (3 : ℤ) from Int.prime_iff_natAbs_prime.mpr Nat.prime_three).coprime_iff_not_dvd.mpr
      (fun h => hb3 (Int.natCast_dvd_natCast.mp h))).symm
  apply finish a b k hk hc h3
  rw [hb, he]
  ring
