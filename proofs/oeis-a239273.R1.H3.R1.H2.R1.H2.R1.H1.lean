import OMAReductions.R_oeis_a239273_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
Two telescoping bounds control a mixed difference over a rectangle.
Use offsets n and 2n to compare consecutive length-n blocks with the
first block. Their errors add up to 3 n² E, attained by d i = i² and E = 2.
-/

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_oeis_a239273_R1_H3_R1_H2_R1_H2_R1_H1

lemma span (f : ℕ → ℝ) (a k : ℕ) (B : ℝ)
    (h : ∀ i, a ≤ i → i < a+k → |f (i+1) - f i| ≤ B) :
    |f (a+k) - f a| ≤ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ |f (a+k+1) - f (a+k)| + |f (a+k) - f a| :=
        abs_sub_le _ _ _
      _ ≤ B + k * B := add_le_add (h _ (by omega) (by omega))
        (ih fun i hi hj => h i hi (by omega))
      _ = _ := by push_cast; ring

lemma three (d : ℕ → ℝ) (n : ℕ) (E : ℝ)
    (h : ∀ i : ℕ, n ≤ i → i < 4*n → |d (i+2)-2*d (i+1)+d i| ≤ E) :
    |d (4*n)-3*d (2*n)+2*d n| ≤ 3*(n:ℝ)^2*E := by
  have rect (s : ℕ) (hs : s ≤ 2*n) :
      |(d (2*n+s) - d (2*n)) - (d (n+s) - d n)| ≤ n * (s * E) := by
    have step (i : ℕ) (hi : n ≤ i) (hj : i < n+n) :
        |(d (i+1+s) - d (i+1)) - (d (i+s) - d i)| ≤ s * E := by
      rw [show i+1+s = i+s+1 by omega, show
        (d (i+s+1) - d (i+1)) - (d (i+s) - d i) =
        (d (i+s+1) - d (i+s)) - (d (i+1) - d i) by ring]
      apply span (fun j => d (j+1) - d j) i s E
      intro j h₁ h₂
      change |(d (j+2) - d (j+1)) - (d (j+1) - d j)| ≤ E
      rw [show (d (j+2) - d (j+1)) - (d (j+1) - d j) =
        d (j+2)-2*d (j+1)+d j by ring]
      exact h j (by omega) (by omega)
    simpa only [two_mul] using span (fun i => d (i+s) - d i) n n (s * E) step
  have a := abs_le.mp (rect n (by omega))
  have b := abs_le.mp (rect (2*n) le_rfl)
  rw [show n+n = 2*n by omega] at a
  rw [show 2*n+2*n = 4*n by omega, show n+2*n = 2*n+n by omega] at b
  push_cast at b
  rw [abs_le]
  constructor <;> linarith

theorem main : OMA.R_oeis_a239273_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro d n E hE h
  exact (three d n E h).trans (by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) hE])

end OMA.P_oeis_a239273_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a239273_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a239273_R1_H3_R1_H2_R1_H2_R1_H1.main
