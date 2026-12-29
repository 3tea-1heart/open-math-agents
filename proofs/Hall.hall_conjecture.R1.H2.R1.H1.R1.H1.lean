import OMAReductions.R_Hall_hall_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Hall_hall_conjecture_R1_H2_R1_H1_R1_H1

private lemma small (n d : ℤ) (hn : 1024 ≤ n) (hd : |d|^5 ≤ n^4) :
    4*|d| ≤ n := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (by omega) (by decide : (5 : ℕ) ≠ 0)
  have h2 := mul_le_mul_of_nonneg_right hn (sq_nonneg (n^2))
  nlinarith only [hd, h1, h2]

private lemma control (n d k t V : ℤ) (hk : 0 < k) (hn : 1024*k ≤ n)
    (hd : 4*|d| ≤ n) (hv : 7*n^4 ≤ V)
    (he : t*V = d^3*(8*n^2+9*d) - 64*n^2*k) :
    n^2*|t| ≤ 2*|d|^3 + 10*k ∧ (0 ≤ d → 0 ≤ t) ∧ (d < 0 → t ≤ 0) := by
  have hn' : 1024 ≤ n := by omega
  have hsq : 1024*n ≤ n^2 := by nlinarith
  have hl : 7*n^2 ≤ 8*n^2+9*d := by linarith [neg_le_abs d]
  have hu : 8*n^2+9*d ≤ 9*n^2 := by linarith [le_abs_self d]
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hv
  have hs : 64*n^2*k < V := by
    have h : 64*k < 7*n^2 := by linarith
    linarith only [mul_lt_mul_of_pos_left h (show 0 < n^2 by positivity), hv]
  refine ⟨?_, ?_, ?_⟩
  · have ha := abs_sub (d^3*(8*n^2+9*d)) (64*n^2*k)
    rw [← he, abs_mul, abs_of_pos hV, abs_mul, abs_pow,
      abs_of_nonneg (show 0 ≤ 8*n^2+9*d by linarith [sq_nonneg n]),
      abs_of_pos (show 0 < 64*n^2*k by positivity)] at ha
    apply le_of_mul_le_mul_left _ (show 0 < 7*n^2 by positivity)
    linarith only [ha, mul_le_mul_of_nonneg_left hv (abs_nonneg t),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ |d|^3 by positivity),
      show 0 ≤ n^2*|d|^3 by positivity, show 0 ≤ n^2*k by positivity]
  · intro h
    by_contra! ht
    have hb := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hV.le
    have hp : 0 ≤ d^3*(8*n^2+9*d) := by
      have : 0 ≤ 8*n^2+9*d := by positivity
      positivity
    linarith only [hb, hp, he, hs]
  · intro h
    by_contra! ht
    have hp := mul_nonneg (show 0 ≤ (-d)^3 by exact pow_nonneg (by omega) 3)
      (show 0 ≤ 8*n^2+9*d by linarith [sq_nonneg n])
    linarith only [hp, he, mul_pos ht hV, show 0 < n^2*k by positivity]

private lemma force_zero (n d t k f : ℤ) (hk : 0 < k) (hn : 1024*k ≤ n)
    (hd : 4*|d| ≤ n) (hw : |d|^5 ≤ n^4)
    (ht : n^2*|t| ≤ 2*|d|^3 + 10*k)
    (hf : (8*n^2+9*d)*f = 4*t^2+3*d^2*t+288*d*k) : f = 0 := by
  have hn' : 1024 ≤ n := by omega
  have hs : 1024*n ≤ n^2 := by nlinarith
  have hD : 7*n^2 ≤ 8*n^2+9*d := by linarith [neg_le_abs d]
  have ht' : 4*|t| ≤ n := by
    have h := pow_le_pow_left₀ (by positivity) hd 3
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    linarith only [ht, h, hn, hk, show n ≤ n^3 by
      nlinarith [show 0 ≤ n*(n^2-1) by
        have : 0 ≤ n^2-1 := by linarith
        positivity]]
  have hdt : |d|^2*|t| ≤ n^2 + n^2 + 10*k := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    have h := pow_le_pow_left₀ (abs_nonneg d) (show |d| ≤ n by omega) 2
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg |d|), hw,
      mul_le_mul_of_nonneg_right h hk.le]
  have ha : |(8*n^2+9*d)*f| ≤ 4*|t|^2+3*|d|^2*|t|+288*|d| * k := by
    rw [hf]
    refine (abs_add_le _ _).trans ?_
    have h := add_le_add (abs_add_le (4*t^2) (3*d^2*t)) (le_refl |288*d*k|)
    simpa only [abs_mul, abs_pow, abs_of_pos hk, abs_of_pos (by norm_num : (0:ℤ) < 3),
      abs_of_pos (by norm_num : (0:ℤ) < 4), abs_of_pos (by norm_num : (0:ℤ) < 288)] using h
  by_contra hne
  have h1 : 1 ≤ |f| := by have := abs_pos.mpr hne; omega
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 8*n^2+9*d by linarith [sq_nonneg n])] at ha
  linarith only [ha, mul_le_mul hD h1 (by norm_num) (by linarith [sq_nonneg n]),
    pow_le_pow_left₀ (by positivity) ht' 2, hdt,
    mul_le_mul_of_nonneg_right hd hk.le, mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega),
    hs, hn, hk]


private lemma impossible (n d t k V : ℤ) (hk : 0 < k) (hn : 1024*k ≤ n)
    (hd : 4*|d| ≤ n) (hv : 7*n^4 ≤ V)
    (he : t*V = d^3*(8*n^2+9*d) - 64*n^2*k)
    (hf : 0 = 4*t^2+3*d^2*t+288*d*k) : False := by
  obtain ⟨ht, hp, hm⟩ := control n d k t V hk hn hd hv he
  have hn' : 1024 ≤ n := by omega
  rcases lt_trichotomy d 0 with h|h|h
  · have h1 : 1 ≤ |d|^2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1)
        (show 1 ≤ |d| by rw [abs_of_neg h]; omega) 2
    have h2 : 4*|t| ≤ 3*|d|^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
      have hsq : 1024*n ≤ n^2 := by nlinarith
      linarith only [ht, mul_le_mul_of_nonneg_right hd (sq_nonneg |d|),
        mul_le_mul_of_nonneg_right hsq (sq_nonneg |d|),
        mul_le_mul_of_nonneg_left h1 (show 0 ≤ n by omega), hn, hk]
    rw [sq_abs, abs_of_nonpos (hm h)] at h2
    linarith only [hf, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*t+3*d^2 by linarith only [h2])
      (hm h), mul_neg_of_neg_of_pos h hk]
  · subst d
    have := mul_nonneg (hp le_rfl) (show 0 ≤ V by linarith [show 0 ≤ n^4 by positivity])
    linarith only [this, he, show 0 < n^2*k by positivity]
  · linarith only [hf, sq_nonneg t, mul_nonneg (sq_nonneg d) (hp h.le), mul_pos h hk]

theorem wedge : OMA.R_Hall_hall_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n d y k hk hn hy h
  by_contra! hw
  have hn' : 1024 ≤ n := by omega
  have hd := small n d hn' hw
  let m := 2*y-2*n^3-3*n*d
  let t := 3*d^2-4*n*m
  let V := 8*n^4+12*n^2*d+3*d^2+8*n*y
  let f := 8*m^2-9*d*t
  have hv : 7*n^4 ≤ V := by
    have hs : 1024*n ≤ n^2 := by nlinarith
    have hl : 0 ≤ n^2 + 12*d := by linarith [neg_le_abs d]
    unfold V
    linarith only [mul_nonneg (sq_nonneg n) hl, sq_nonneg d,
      mul_nonneg (show 0 ≤ n by omega) hy]
  have he : t*V = d^3*(8*n^2+9*d) - 64*n^2*k := by
    unfold V t m
    linear_combination -64*n^2*h
  have hf : (8*n^2+9*d)*f = 4*t^2+3*d^2*t+288*d*k := by
    unfold f t m
    linear_combination 288*d*h
  have hz := force_zero n d t k f hk hn hd hw (control n d k t V hk hn hd hv he).1 hf
  rw [hz, mul_zero] at hf
  exact impossible n d t k V hk hn hd hv he hf

end OMA.P_Hall_hall_conjecture_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Hall_hall_conjecture_R1_H2_R1_H1_R1_H1.wedge
