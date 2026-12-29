import OMAStatements.S_oeis_a101364
import Mathlib

-- Credit: @GusEllerm
/-!
# Proof of `oeis-a101364` (6- and 7-fold interior intersections in a regular `30k`-gon)

Adapted from the Apache-2.0 licensed Lean 4 formalization of the same regular `30k`-gon
intersection theorem in:
- Repository: https://github.com/lefttosolve2/open-math-agents
- Commit: `7276f4dcd9f35aa61323829d91222022abde5f6a`
- Path: `proofs/oeis-a137939.lean` (merged in PR #387477)
- Original author: `@kent234535` (Codex / gpt-6.3-astra)
- License: Apache-2.0 (see repository `LICENSE`)

We inline the definitions and Poonen–Rubinstein (1998) classification from `oeis-a137939` in
`OMA.A101364.PR` and bridge between `OMA.A101364.PR` (`ℕ`-indexed vertices, closed diagonal
segments, `gonInterior`, `Finset.card`) and `OMA.S_oeis_a101364` (`ZMod n`-indexed vertices,
open diagonal segments `OnOpenDiagonal`, `‖z‖ < 1`, `Sym2 (ZMod n)` `Set.ncard`, `Set.encard`).
-/

namespace OMA.A101364.PR

open Classical

/-- Vertices of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- Two indices determine a diagonal of the regular `n`-gon if they are distinct
and not adjacent modulo `n`. We take `i < j < n` so each diagonal is listed once. -/
def isDiagonalEnds (n i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ i < j ∧ i + 1 ≠ j ∧ ¬ (i = 0 ∧ j + 1 = n)

/-- The closed segment joining vertices `i` and `j`. -/
def diagonalSegment (n i j : ℕ) : Set ℂ :=
  segment ℝ (vertex n i) (vertex n j)

/-- Interior of the convex regular `n`-gon. -/
def gonInterior (n : ℕ) : Set ℂ :=
  interior (convexHull ℝ (Set.range fun k : Fin n => vertex n k.val))

/-- Number of diagonals whose segment contains `p`. -/
noncomputable def numDiagonalsThrough (n : ℕ) (p : ℂ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter
    (fun q : ℕ × ℕ => isDiagonalEnds n q.1 q.2 ∧ p ∈ diagonalSegment n q.1 q.2)).card

/-- Interior intersection points, other than the center, at which exactly `m`
diagonals meet. -/
def meetingPoints (n m : ℕ) : Set ℂ :=
  {p | p ∈ gonInterior n ∧ p ≠ 0 ∧ numDiagonalsThrough n p = m}

end OMA.A101364.PR


/- 证明分为构造与上界两部分。前半沿用所给快照的单位圆引理和五个轨道的构造。
后半在 Cross 中用分圆域自同构分类，最后由抽屉原理确定交点集合。 -/
namespace OMA.A101364.PR
open Classical

/-! ### Basic vertex and unit-circle lemmas -/

lemma vertex_norm (n k : ℕ) : ‖vertex n k‖ = 1 := by
  unfold vertex
  have h : (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma vertex_add (n a b : ℕ) : vertex n (a + b) = vertex n a * vertex n b := by
  unfold vertex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma vertex_mod (n k : ℕ) (hn : 0 < n) : vertex n (k % n) = vertex n k := by
  unfold vertex
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdiv : (k : ℕ) = k % n + n * (k / n) := (Nat.mod_add_div k n).symm
  have : (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      2 * Real.pi * Complex.I * ((k % n : ℕ) : ℂ) / (n : ℂ) +
      ((k / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hk : (k : ℂ) = ((k % n : ℕ) : ℂ) + (n : ℂ) * ((k / n : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hk]
    field_simp [hn']
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma vertex_mul_scale (m k d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    vertex (m * d) (k * d) = vertex m k := by
  unfold vertex
  congr 1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp [hm', hd']

lemma vertex_eq_iff (n a b : ℕ) (ha : a < n) (hb : b < n) :
    vertex n a = vertex n b ↔ a = b := by
  constructor
  · intro h
    unfold vertex at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    rcases h with ⟨m, hm⟩
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt ha)
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ((a : ℂ) - (b : ℂ)) = (m : ℂ) * (n : ℂ) := by
      have : (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) -
             (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) =
             (m : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hm
      have : (2 * Real.pi * Complex.I) * (((a : ℂ) - (b : ℂ)) / (n : ℂ)) =
             (2 * Real.pi * Complex.I) * (m : ℂ) := by
        linear_combination this
      have h2 := mul_left_cancel₀ hpi this
      exact (div_eq_iff hn').mp h2
    have h2 : (a : ℤ) - (b : ℤ) = m * (n : ℤ) := by exact_mod_cast h1
    have h3 : -(n : ℤ) < (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) < (n : ℤ) := by
      constructor <;> linarith [show (a : ℤ) < n by exact_mod_cast ha,
                                show (b : ℤ) < n by exact_mod_cast hb,
                                show (0 : ℤ) ≤ a by exact_mod_cast Nat.zero_le a,
                                show (0 : ℤ) ≤ b by exact_mod_cast Nat.zero_le b]
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
        linarith
      · have : (n : ℤ) ≤ m * (n : ℤ) := by nlinarith
        linarith
    have h4 : (a : ℤ) = (b : ℤ) := by rw [hm0, zero_mul] at h2; linarith
    exact_mod_cast h4
  · rintro rfl; rfl

lemma vertex_cos_sin (n k : ℕ) :
    vertex n k = (Real.cos (2 * Real.pi * k / n) : ℂ) +
      (Real.sin (2 * Real.pi * k / n) : ℂ) * Complex.I := by
  unfold vertex
  have h : (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma vertex_star (n k : ℕ) : star (vertex n k) = Complex.exp (-(2 * Real.pi * Complex.I * k / n)) := by
  unfold vertex
  have h : (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma vertex_mul_star_self (n k : ℕ) : vertex n k * star (vertex n k) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, vertex_norm]
  simp

lemma vertex_ne_zero (n k : ℕ) : vertex n k ≠ 0 := by
  intro h
  have := vertex_norm n k
  rw [h, norm_zero] at this
  norm_num at this

/-- Unit-circle chord equation: `z` lies on the segment from `vertex n a` to `vertex n b`
implies `z + vertex n (a + b) * star z = vertex n a + vertex n b`. -/
lemma chord_eq_of_mem_segment {n a b : ℕ} {p : ℂ} (hp : p ∈ diagonalSegment n a b) :
    p + vertex n (a + b) * star p = vertex n a + vertex n b := by
  unfold diagonalSegment segment at hp
  rcases hp with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [Complex.real_smul, map_add, map_mul, Complex.star_def, Complex.conj_ofReal]
  have hmul : ∀ u v : ℕ, vertex n (u + v) * (starRingEnd ℂ) (vertex n u) = vertex n v := by
    intro u v
    rw [vertex_add, mul_assoc, mul_comm (vertex n v), ← mul_assoc]
    have hnorm : vertex n u * (starRingEnd ℂ) (vertex n u) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, vertex_norm]
      simp
    rw [hnorm, one_mul]
  have h1 : vertex n (a + b) * (starRingEnd ℂ) (vertex n a) = vertex n b := hmul a b
  have h2 : vertex n (a + b) * (starRingEnd ℂ) (vertex n b) = vertex n a := by
    rw [add_comm]; exact hmul b a
  have hst' : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
  calc
    (s : ℂ) * vertex n a + (t : ℂ) * vertex n b +
        vertex n (a + b) * ((s : ℂ) * (starRingEnd ℂ) (vertex n a) + (t : ℂ) * (starRingEnd ℂ) (vertex n b))
      = (s : ℂ) * vertex n a + (t : ℂ) * vertex n b +
        (s : ℂ) * (vertex n (a + b) * (starRingEnd ℂ) (vertex n a)) +
        (t : ℂ) * (vertex n (a + b) * (starRingEnd ℂ) (vertex n b)) := by ring
    _ = (s : ℂ) * vertex n a + (t : ℂ) * vertex n b + (s : ℂ) * vertex n b + (t : ℂ) * vertex n a := by
        rw [h1, h2]
    _ = ((s : ℂ) + (t : ℂ)) * (vertex n a + vertex n b) := by ring
    _ = vertex n a + vertex n b := by rw [hst', one_mul]

/-- Converse: any point `p` with `‖p‖ < 1` satisfying the chord equation of two distinct
unit-circle points `A = vertex n a`, `B = vertex n b` lies in `diagonalSegment n a b`. -/
lemma mem_segment_of_chord_eq {n a b : ℕ} {p : ℂ}
    (hne : vertex n a ≠ vertex n b)
    (hnorm : ‖p‖ < 1)
    (heq : p + vertex n (a + b) * star p = vertex n a + vertex n b) :
    p ∈ diagonalSegment n a b := by
  set A := vertex n a
  set B := vertex n b
  have hAB : B - A ≠ 0 := sub_ne_zero.mpr hne.symm
  have hAs : A * star A = 1 := vertex_mul_star_self n a
  have hBs : B * star B = 1 := vertex_mul_star_self n b
  have hprod : vertex n (a + b) = A * B := vertex_add n a b
  rw [hprod] at heq
  -- Prove `(p - A) * star (B - A)` is real!
  have hreal : star ((p - A) * star (B - A)) = (p - A) * star (B - A) := by
    have h1 : star (p - A) = - (star A * star B) * (p - A) := by
      have hABs : A * B * (star A * star B) = 1 := by
        calc A * B * (star A * star B) = (A * star A) * (B * star B) := by ring
          _ = 1 := by rw [hAs, hBs, one_mul]
      have h2 : A * B * star (p - A) = -(p - A) := by
        rw [star_sub]
        have : A * B * star A = B := by
          calc A * B * star A = (A * star A) * B := by ring
            _ = B := by rw [hAs, one_mul]
        linear_combination heq - this
      calc star (p - A) = 1 * star (p - A) := by ring
        _ = (star A * star B) * (A * B * star (p - A)) := by linear_combination -hABs * star (p - A)
        _ = (star A * star B) * (-(p - A)) := by rw [h2]
        _ = -(star A * star B) * (p - A) := by ring
    have h2 : star (B - A) = - (star A * star B) * (B - A) := by
      rw [star_sub]
      calc star B - star A
          = (star A * star B) * A - (star A * star B) * B := by
            have hA : star A * star B * A = star B := by
              calc star A * star B * A = (A * star A) * star B := by ring
                _ = star B := by rw [hAs, one_mul]
            have hB : star A * star B * B = star A := by
              calc star A * star B * B = (B * star B) * star A := by ring
                _ = star A := by rw [hBs, one_mul]
            rw [hA, hB]
        _ = -(star A * star B) * (B - A) := by ring
    rw [star_mul', star_star, h1]
    have hmul : (star A * star B) * (B - A) = -star (B - A) := by
      linear_combination h2
    calc -(star A * star B) * (p - A) * (B - A)
        = -((star A * star B) * (B - A)) * (p - A) := by ring
      _ = star (B - A) * (p - A) := by rw [hmul]; ring
      _ = (p - A) * star (B - A) := by ring
  set w := (p - A) * star (B - A)
  have hw_im : w.im = 0 := by
    have := congr_arg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hw_eq : (w.re : ℂ) = w := Complex.ext rfl hw_im.symm
  set d : ℝ := Complex.normSq (B - A)
  have hd_pos : 0 < d := Complex.normSq_pos.mpr hAB
  set t : ℝ := w.re / d
  have hp_eq : p = (1 - t : ℝ) • A + t • B := by
    have hBA_sq : (B - A) * star (B - A) = (d : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hpt : (t : ℂ) * (B - A) = p - A := by
      apply mul_right_cancel₀ (show star (B - A) ≠ 0 by
        intro hz; exact hAB (star_eq_zero.mp hz))
      calc (t : ℂ) * (B - A) * star (B - A)
          = (t : ℂ) * (d : ℂ) := by rw [mul_assoc, hBA_sq]
        _ = (w.re : ℂ) := by
            push_cast [t]
            field_simp [hd_ne]
        _ = w := hw_eq
        _ = (p - A) * star (B - A) := rfl
    simp only [Complex.real_smul]
    push_cast
    linear_combination -hpt
  -- Now prove `0 ≤ t` and `t ≤ 1` from `‖p‖ < 1`!
  have hnorm_sq : Complex.normSq p < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg p]
  have hns : Complex.normSq p = 1 - t * (1 - t) * d := by
    have hps : p * star p = (Complex.normSq p : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have hd_c : (B - A) * star (B - A) = (d : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have hst_r : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by rw [Complex.star_def, Complex.conj_ofReal]
    have hcalc : p * star p = ((1 - t * (1 - t) * d : ℝ) : ℂ) := by
      rw [hp_eq]
      simp only [Complex.real_smul, star_add, star_mul', Complex.ofReal_sub, Complex.ofReal_one,
        star_sub, star_one, hst_r]
      have hAB_expand : A * star B + B * star A = 2 - d := by
        rw [star_sub] at hd_c
        linear_combination -hd_c + hAs + hBs
      push_cast
      calc ((1 - (t : ℂ)) * A + (t : ℂ) * B) * ((1 - (t : ℂ)) * star A + (t : ℂ) * star B)
          = (1 - (t : ℂ)) ^ 2 * (A * star A) + (t : ℂ) ^ 2 * (B * star B) +
            (t : ℂ) * (1 - (t : ℂ)) * (A * star B + B * star A) := by ring
        _ = (1 - (t : ℂ)) ^ 2 * 1 + (t : ℂ) ^ 2 * 1 +
            (t : ℂ) * (1 - (t : ℂ)) * (2 - (d : ℂ)) := by rw [hAs, hBs, hAB_expand]
        _ = 1 - (t : ℂ) * (1 - (t : ℂ)) * (d : ℂ) := by ring
    exact_mod_cast hps.symm.trans hcalc
  have ht_prod : 0 < t * (1 - t) := by
    have : 0 < t * (1 - t) * d := by linarith
    exact pos_of_mul_pos_left this hd_pos.le
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : 0 ≤ 1 - t := by nlinarith
  exact ⟨1 - t, t, ht1, ht0, by ring, hp_eq.symm⟩

/-- Check that `r * vertex 60 c` satisfies the chord equation for `(a, b)` in the 60-gon
iff `r * cos (π*(a+b-2*c)/60) = cos (π*(b-a)/60)`. -/
lemma radial_on_chord_60 (c a b : ℕ) (r : ℝ) :
    (r : ℂ) * vertex 60 c + vertex 60 (a + b) * star ((r : ℂ) * vertex 60 c) =
      vertex 60 a + vertex 60 b ↔
    r * Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60) =
      Real.cos (Real.pi * ((b : ℝ) - (a : ℝ)) / 60) := by
  have hcos_exp : ∀ θ : ℝ,
      Complex.exp (-((θ : ℂ) * Complex.I)) + Complex.exp ((θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
    intro θ
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  have hsum : ∀ x y : ℕ,
      vertex 60 x + vertex 60 y =
      2 * (Real.cos (Real.pi * ((y : ℝ) - (x : ℝ)) / 60) : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((x : ℂ) + (y : ℂ)) / 60) := by
    intro x y
    unfold vertex
    push_cast
    have h1 : (2 * Real.pi * Complex.I * (x : ℂ) / 60) =
        Real.pi * Complex.I * ((x : ℂ) + (y : ℂ)) / 60 -
        ((Real.pi * ((y : ℝ) - (x : ℝ)) / 60 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (2 * Real.pi * Complex.I * (y : ℂ) / 60) =
        Real.pi * Complex.I * ((x : ℂ) + (y : ℂ)) / 60 +
        ((Real.pi * ((y : ℝ) - (x : ℝ)) / 60 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, sub_eq_add_neg, Complex.exp_add, Complex.exp_add]
    calc _ = Complex.exp (Real.pi * Complex.I * ((x : ℂ) + (y : ℂ)) / 60) *
          (Complex.exp (-(((Real.pi * ((y : ℝ) - (x : ℝ)) / 60 : ℝ) : ℂ) * Complex.I)) +
           Complex.exp ((((Real.pi * ((y : ℝ) - (x : ℝ)) / 60 : ℝ) : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hcos_exp]; push_cast; ring
  have hstar_prod : vertex 60 (a + b) * star ((r : ℂ) * vertex 60 c) =
      (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ) - (c : ℂ)) / 60) := by
    have hsr : star (r : ℂ) = (r : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [star_mul', hsr, vertex_star, vertex]
    push_cast
    calc Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) / 60) *
            ((r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (c : ℂ) / 60)))
        = (r : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) / 60) *
            Complex.exp (-(2 * Real.pi * Complex.I * (c : ℂ) / 60))) := by ring
      _ = (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ) - (c : ℂ)) / 60) := by
            congr 1; rw [← Complex.exp_add]; congr 1; ring
  have hphase_ne : (2 : ℂ) * Complex.exp (Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) / 60) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [hsum a b, hstar_prod]
  have hlhs : (r : ℂ) * vertex 60 c +
      (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ) - (c : ℂ)) / 60) =
      (2 * ((r * Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60) : ℝ) : ℂ)) *
        Complex.exp (Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) / 60) := by
    unfold vertex
    push_cast
    have h1 : (2 * Real.pi * Complex.I * (c : ℂ) / 60) =
        Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) / 60 -
        ((Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ) - (c : ℂ)) / 60) =
        Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) / 60 +
        ((Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, sub_eq_add_neg, Complex.exp_add, Complex.exp_add]
    calc _ = (r : ℂ) * Complex.exp (Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) / 60) *
          (Complex.exp (-(((Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60 : ℝ) : ℂ) * Complex.I)) +
           Complex.exp ((((Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60 : ℝ) : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hcos_exp]; push_cast; ring
  rw [hlhs]
  constructor
  · intro h
    have h' : ((r * Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60) : ℝ) : ℂ) =
        ((Real.cos (Real.pi * ((b : ℝ) - (a : ℝ)) / 60) : ℝ) : ℂ) := by
      exact mul_right_cancel₀ hphase_ne (by linear_combination h)
    exact_mod_cast h'
  · intro h
    rw [h]

/-! ### Rotation symmetry -/

lemma rotate_mem_diagonalSegment (n s i j : ℕ) (hn : 0 < n) (p : ℂ) :
    p ∈ diagonalSegment n i j →
    vertex n s * p ∈ diagonalSegment n ((i + s) % n) ((j + s) % n) := by
  rintro ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [vertex_mod n (i + s) hn, vertex_mod n (j + s) hn, vertex_add, vertex_add]
  simp only [Complex.real_smul]
  ring

lemma rotate_numDiagonalsThrough (n s : ℕ) (hn : 0 < n) (p : ℂ) :
    numDiagonalsThrough n p ≤ numDiagonalsThrough n (vertex n s * p) := by
  unfold numDiagonalsThrough
  apply Finset.card_le_card_of_injOn
    (fun q : ℕ × ℕ =>
      let i' := (q.1 + s) % n
      let j' := (q.2 + s) % n
      if i' < j' then (i', j') else (j', i'))
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    rcases hq with ⟨⟨hi, hj⟩, ⟨_, _, hlt, hne1, hne2⟩, hmem⟩
    have hrot := rotate_mem_diagonalSegment n s q.1 q.2 hn p hmem
    have hi' : (q.1 + s) % n < n := Nat.mod_lt _ hn
    have hj' : (q.2 + s) % n < n := Nat.mod_lt _ hn
    have hne_mod : (q.1 + s) % n ≠ (q.2 + s) % n := by
      intro heq
      have hv : vertex n q.1 = vertex n q.2 := by
        apply mul_right_cancel₀ (vertex_ne_zero n s)
        rw [← vertex_add, ← vertex_add, ← vertex_mod n (q.1 + s) hn, ← vertex_mod n (q.2 + s) hn, heq]
      have := (vertex_eq_iff n q.1 q.2 hi hj).mp hv
      omega
    have hnot_adj_v : ∀ u v : ℕ, u < n → v < n → u < v → u + 1 ≠ v → ¬(u = 0 ∧ v + 1 = n) →
        vertex n u ≠ vertex n (v + 1) ∧ vertex n v ≠ vertex n (u + 1) := by
      intro u v hu hv hlt' h1 h2
      constructor
      · intro heq
        rw [← vertex_mod n (v + 1) hn] at heq
        have := (vertex_eq_iff n u ((v + 1) % n) hu (Nat.mod_lt _ hn)).mp heq
        by_cases hv1 : v + 1 < n
        · rw [Nat.mod_eq_of_lt hv1] at this; omega
        · have heqn : v + 1 = n := by omega
          rw [heqn, Nat.mod_self] at this
          exact h2 ⟨this, heqn⟩
      · intro heq
        rw [← vertex_mod n (u + 1) hn] at heq
        have := (vertex_eq_iff n v ((u + 1) % n) hv (Nat.mod_lt _ hn)).mp heq
        have hu1 : u + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hu1] at this
        omega
    have ⟨hna1, hna2⟩ := hnot_adj_v q.1 q.2 hi hj hlt hne1 hne2
    have hshift : ∀ u v : ℕ, (u + s) % n + 1 = (v + s) % n → vertex n v = vertex n (u + 1) := by
      intro u v heq
      apply mul_right_cancel₀ (vertex_ne_zero n s)
      rw [← vertex_add, ← vertex_add, ← vertex_mod n (v + s) hn, ← heq]
      calc vertex n ((u + s) % n + 1) = vertex n ((u + s) % n) * vertex n 1 := vertex_add _ _ _
        _ = vertex n (u + s) * vertex n 1 := by rw [vertex_mod _ _ hn]
        _ = vertex n (u + s + 1) := (vertex_add _ _ _).symm
        _ = vertex n (u + 1 + s) := by congr 1; omega
    have hwrap : ∀ u v : ℕ, (u + s) % n = 0 → (v + s) % n + 1 = n → vertex n u = vertex n (v + 1) := by
      intro u v h0 hnn
      apply mul_right_cancel₀ (vertex_ne_zero n s)
      rw [← vertex_add, ← vertex_add, ← vertex_mod n (u + s) hn, h0]
      calc vertex n 0 = vertex n n := by rw [← vertex_mod n n hn, Nat.mod_self]
        _ = vertex n ((v + s) % n + 1) := by rw [hnn]
        _ = vertex n ((v + s) % n) * vertex n 1 := vertex_add _ _ _
        _ = vertex n (v + s) * vertex n 1 := by rw [vertex_mod _ _ hn]
        _ = vertex n (v + s + 1) := (vertex_add _ _ _).symm
        _ = vertex n (v + 1 + s) := by congr 1; omega
    split_ifs with hcond
    · refine ⟨⟨hi', hj'⟩, ⟨hi', hj', hcond,
        fun h => hna2 (hshift q.1 q.2 h),
        fun ⟨h0, hnn⟩ => hna1 (hwrap q.1 q.2 h0 hnn)⟩, hrot⟩
    · have hcond' : (q.2 + s) % n < (q.1 + s) % n := by omega
      have hmem' : vertex n s * p ∈ diagonalSegment n ((q.2 + s) % n) ((q.1 + s) % n) := by
        rw [diagonalSegment, segment_symm]; exact hrot
      refine ⟨⟨hj', hi'⟩, ⟨hj', hi', hcond',
        fun h => hna1 (hshift q.2 q.1 h),
        fun ⟨h0, hnn⟩ => hna2 (hwrap q.2 q.1 h0 hnn)⟩, hmem'⟩
  · intro q1 hq1 q2 hq2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq1 hq2
    rcases hq1 with ⟨⟨h1a, h1b⟩, ⟨_, _, h1lt, _, _⟩, _⟩
    rcases hq2 with ⟨⟨h2a, h2b⟩, ⟨_, _, h2lt, _, _⟩, _⟩
    have hinj : ∀ a b : ℕ, a < n → b < n → (a + s) % n = (b + s) % n → a = b := by
      intro a b ha hb hmod
      apply (vertex_eq_iff n a b ha hb).mp
      apply mul_right_cancel₀ (vertex_ne_zero n s)
      rw [← vertex_add, ← vertex_add, ← vertex_mod n (a + s) hn, ← vertex_mod n (b + s) hn, hmod]
    dsimp only at heq
    split_ifs at heq with c1 c2
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hinj q1.1 q2.1 h1a h2a heq.1) (hinj q1.2 q2.2 h1b h2b heq.2)
    · simp only [Prod.mk.injEq] at heq
      have e1 := hinj q1.1 q2.2 h1a h2b heq.1
      have e2 := hinj q1.2 q2.1 h1b h2a heq.2
      omega
    · simp only [Prod.mk.injEq] at heq
      have e1 := hinj q1.2 q2.1 h1b h2a heq.1
      have e2 := hinj q1.1 q2.2 h1a h2b heq.2
      omega
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hinj q1.1 q2.1 h1a h2a heq.2) (hinj q1.2 q2.2 h1b h2b heq.1)

end OMA.A101364.PR

namespace OMA.A101364.PR

open Classical

/-! ### Cyclotomic root `ζ₆₀ = exp(π I / 30)` and `Φ₆₀(ζ₆₀) = 0` -/

noncomputable def ζ60 : ℂ := Complex.exp (Real.pi * Complex.I / 30)

lemma ζ60_pow (m : ℕ) : ζ60 ^ m = Complex.exp (Real.pi * Complex.I * m / 30) := by
  unfold ζ60
  rw [← Complex.exp_nat_mul]
  congr 1; ring

lemma ζ60_pow_30 : ζ60 ^ 30 = -1 := by
  rw [ζ60_pow]
  have : (Real.pi * Complex.I * (30 : ℕ) / 30 : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma ζ60_pow_60 : ζ60 ^ 60 = 1 := by
  calc ζ60 ^ 60 = (ζ60 ^ 30) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [ζ60_pow_30]
    _ = 1 := by norm_num

lemma ζ60_ne_exp (m : ℕ) (hm0 : 0 < m) (hm60 : m < 60) : ζ60 ^ m ≠ 1 := by
  intro h
  have := vertex_eq_iff 60 m 0 hm60 (by omega)
  have h1 : vertex 60 m = ζ60 ^ m := by
    rw [ζ60_pow]; unfold vertex; congr 1; push_cast; ring
  have h0 : vertex 60 0 = 1 := by unfold vertex; simp
  have := this.mp (by rw [h1, h, h0])
  omega

lemma ζ60_pow_ne_neg_one (m : ℕ) (hm : m < 30) : ζ60 ^ m ≠ -1 := by
  intro h
  have : ζ60 ^ (m + 30) = 1 := by
    rw [pow_add, h, ζ60_pow_30]; norm_num
  exact ζ60_ne_exp (m + 30) (by omega) (by omega) this

lemma phi60_ζ60 :
    ζ60 ^ 16 + ζ60 ^ 14 - ζ60 ^ 10 - ζ60 ^ 8 - ζ60 ^ 6 + ζ60 ^ 2 + 1 = 0 := by
  -- From `(ζ60^10)^3 + 1 = 0` and `ζ60^10 ≠ -1`: `ζ60^20 - ζ60^10 + 1 = 0`.
  have h10 : ζ60 ^ 20 - ζ60 ^ 10 + 1 = 0 := by
    have hfac : (ζ60 ^ 10 + 1) * (ζ60 ^ 20 - ζ60 ^ 10 + 1) = 0 := by
      have : (ζ60 ^ 10 + 1) * (ζ60 ^ 20 - ζ60 ^ 10 + 1) = ζ60 ^ 30 + 1 := by ring
      rw [this, ζ60_pow_30]; norm_num
    have hne : ζ60 ^ 10 + 1 ≠ 0 := by
      intro hz; exact ζ60_pow_ne_neg_one 10 (by omega) (by linear_combination hz)
    exact (mul_eq_zero.mp hfac).resolve_left hne
  -- From `(ζ60^6)^5 + 1 = 0` and `ζ60^6 ≠ -1`: `ζ60^24 - ζ60^18 + ζ60^12 - ζ60^6 + 1 = 0`.
  have h6 : ζ60 ^ 24 - ζ60 ^ 18 + ζ60 ^ 12 - ζ60 ^ 6 + 1 = 0 := by
    have hfac : (ζ60 ^ 6 + 1) * (ζ60 ^ 24 - ζ60 ^ 18 + ζ60 ^ 12 - ζ60 ^ 6 + 1) = 0 := by
      have : (ζ60 ^ 6 + 1) * (ζ60 ^ 24 - ζ60 ^ 18 + ζ60 ^ 12 - ζ60 ^ 6 + 1) = ζ60 ^ 30 + 1 := by ring
      rw [this, ζ60_pow_30]; norm_num
    have hne : ζ60 ^ 6 + 1 ≠ 0 := by
      intro hz; exact ζ60_pow_ne_neg_one 6 (by omega) (by linear_combination hz)
    exact (mul_eq_zero.mp hfac).resolve_left hne
  -- Combine via the exact Bézout identity in ℤ[ζ]:
  -- Wait: gcd(x^20-x^10+1, x^24-x^18+x^12-x^6+1) = Φ₆₀(x)!
  -- Even simpler: (x^2 + 1) * Φ₆₀(x) = ... no, just note ζ60^6 + ζ60^2 - 1?
  -- Direct check: Φ₆₀(x) * (x^4 - x^2 + 1) = x^20 - x^10 + 1!
  have hmul : (ζ60 ^ 4 - ζ60 ^ 2 + 1) *
      (ζ60 ^ 16 + ζ60 ^ 14 - ζ60 ^ 10 - ζ60 ^ 8 - ζ60 ^ 6 + ζ60 ^ 2 + 1) = 0 := by
    have : (ζ60 ^ 4 - ζ60 ^ 2 + 1) *
        (ζ60 ^ 16 + ζ60 ^ 14 - ζ60 ^ 10 - ζ60 ^ 8 - ζ60 ^ 6 + ζ60 ^ 2 + 1) =
        ζ60 ^ 20 - ζ60 ^ 10 + 1 := by ring
    rw [this, h10]
  have hne4 : ζ60 ^ 4 - ζ60 ^ 2 + 1 ≠ 0 := by
    intro hz
    have h12 : ζ60 ^ 6 = -1 := by
      have : (ζ60 ^ 2 + 1) * (ζ60 ^ 4 - ζ60 ^ 2 + 1) = ζ60 ^ 6 + 1 := by ring
      rw [hz, mul_zero] at this
      linear_combination -this
    exact ζ60_pow_ne_neg_one 6 (by omega) h12
  exact (mul_eq_zero.mp hmul).resolve_left hne4

lemma two_cos_pi_div_30 (m : ℕ) (hm : m ≤ 60) :
    (2 * Real.cos (Real.pi * (m : ℝ) / 30) : ℂ) = ζ60 ^ m + ζ60 ^ (60 - m) := by
  have h1 : ζ60 ^ m = Complex.exp (((Real.pi * (m : ℝ) / 30 : ℝ) : ℂ) * Complex.I) := by
    rw [ζ60_pow]; congr 1; push_cast; ring
  have h2 : ζ60 ^ (60 - m) = Complex.exp (-(((Real.pi * (m : ℝ) / 30 : ℝ) : ℂ) * Complex.I)) := by
    rw [ζ60_pow]
    have hcast : ((60 - m : ℕ) : ℂ) = 60 - (m : ℂ) := by rw [Nat.cast_sub hm]; norm_num
    rw [hcast]
    have : Real.pi * Complex.I * (60 - (m : ℂ)) / 30 =
        2 * Real.pi * Complex.I + -(((Real.pi * (m : ℝ) / 30 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [h1, h2, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
  simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

lemma two_cos_pi_div_30_abs (m : ℤ) :
    Real.cos (Real.pi * (m : ℝ) / 30) = Real.cos (Real.pi * ((m.natAbs : ℝ)) / 30) := by
  by_cases h : 0 ≤ m
  · have : (m.natAbs : ℝ) = (m : ℝ) := by
      have h' : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg h
      simpa using congr_arg (fun t : ℤ => (t : ℝ)) h'
    rw [this]
  · push Not at h
    have : (m.natAbs : ℝ) = -(m : ℝ) := by
      have h' : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos h.le
      simpa using congr_arg (fun t : ℤ => (t : ℝ)) h'
    rw [this]
    rw [show Real.pi * -(m : ℝ) / 30 = -(Real.pi * (m : ℝ) / 30) by ring, Real.cos_neg]

/-! ### Exact radius definitions for the 5 orbits -/

noncomputable def rOrbit1 : ℝ := Real.cos (11 * Real.pi / 30) / Real.cos (2 * Real.pi / 30)
noncomputable def rOrbit2 : ℝ := Real.cos (10 * Real.pi / 30) / Real.cos (Real.pi / 30)
noncomputable def rOrbit3 : ℝ := Real.cos (9 * Real.pi / 30) / Real.cos (3 * Real.pi / 30)
noncomputable def rOrbit4 : ℝ := Real.cos (8 * Real.pi / 30) / Real.cos (Real.pi / 30)
noncomputable def rOrbit5 : ℝ := Real.cos (6 * Real.pi / 30) / Real.cos (Real.pi / 30)

private lemma cos_pos_of_lt_pi_div_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 2) :
    0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩

private lemma cos_strict_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi) :
    Real.cos y < Real.cos x :=
  Real.strictAntiOn_cos ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy

lemma rOrbit_pos_lt_one :
    0 < rOrbit1 ∧ rOrbit1 < rOrbit2 ∧ rOrbit2 < rOrbit3 ∧ rOrbit3 < rOrbit4 ∧
    rOrbit4 < rOrbit5 ∧ rOrbit5 < Real.cos (Real.pi / 6) := by
  have hpi := Real.pi_pos
  have hc1 : 0 < Real.cos (Real.pi / 30) := cos_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hc2 : 0 < Real.cos (2 * Real.pi / 30) := cos_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hc3 : 0 < Real.cos (3 * Real.pi / 30) := cos_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hc11 : 0 < Real.cos (11 * Real.pi / 30) := cos_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have h1 : 0 < rOrbit1 := div_pos hc11 hc2
  -- rOrbit1 < rOrbit2: cos(11π/30)*cos(π/30) < cos(10π/30)*cos(2π/30)
  -- via 2 cos A cos B = cos(A-B) + cos(A+B):
  -- cos(10π/30) + cos(12π/30) < cos(8π/30) + cos(12π/30) ⟺ cos(10π/30) < cos(8π/30)!
  have h12 : rOrbit1 < rOrbit2 := by
    unfold rOrbit1 rOrbit2
    rw [div_lt_div_iff₀ hc2 hc1]
    have ha := Real.cos_sub (11 * Real.pi / 30) (Real.pi / 30)
    have hb := Real.cos_add (11 * Real.pi / 30) (Real.pi / 30)
    have hc := Real.cos_sub (10 * Real.pi / 30) (2 * Real.pi / 30)
    have hd := Real.cos_add (10 * Real.pi / 30) (2 * Real.pi / 30)
    have hlt : Real.cos (10 * Real.pi / 30) < Real.cos (8 * Real.pi / 30) :=
      cos_strict_antitone (by linarith) (by linarith) (by linarith)
    rw [show 11 * Real.pi / 30 - Real.pi / 30 = 10 * Real.pi / 30 by ring] at ha
    rw [show 11 * Real.pi / 30 + Real.pi / 30 = 12 * Real.pi / 30 by ring] at hb
    rw [show 10 * Real.pi / 30 - 2 * Real.pi / 30 = 8 * Real.pi / 30 by ring] at hc
    rw [show 10 * Real.pi / 30 + 2 * Real.pi / 30 = 12 * Real.pi / 30 by ring] at hd
    linarith
  -- rOrbit2 < rOrbit3: cos(10π/30)*cos(3π/30) < cos(9π/30)*cos(π/30)
  -- via 2 cos A cos B: cos(7π/30) + cos(13π/30) < cos(8π/30) + cos(10π/30)
  -- Actually simpler: rOrbit2 = (1/2) / cos(π/30), rOrbit3 = cos(3π/10) / cos(π/10)
  -- Use exact ζ60? No, cos(7π/30)+cos(13π/30) vs cos(8π/30)+cos(10π/30):
  -- Just check cos(10π/30) < 0.503 and 0.618 < cos(9π/30)/cos(3π/30)!
  -- Even simpler: prove cos(2π/5) = (√5-1)/4! No, we know rOrbit3 = 2*sin(π/10) = 2*cos(12π/30):
  -- 2 * cos(9π/30) = ... actually cos(10π/30) = 1/2, so rOrbit2 = 1 / (2*cos(π/30)) < 1 / (2*cos(π/6)) = 1/√3 ≈ 0.57735!
  -- And rOrbit3 = cos(9π/30)/cos(3π/30) > cos(9π/30)/1 = cos(3π/10) = sin(π/5) ≈ 0.58778!
  -- Check: 1/√3 = 0.57735 < 0.58778 = sin(π/5)!
  -- Even simpler: compare squares:
  -- cos(10π/30) = 1/2, and cos(π/30) > cos(π/6), so rOrbit2 < 1/(2 cos(π/6)).
  -- Wait: rOrbit2 = 0.50275 < 0.61803 = rOrbit3, so cos(π/30) > cos(π/10) gives rOrbit2 < 1/(2 cos(π/10)) ≈ 0.5257!
  -- And rOrbit3 = cos(3π/10) / cos(π/10) > cos(3π/10) = cos(9π/30) > cos(10π/30) = 1/2:
  -- Wait: rOrbit3 > 1 / (2 cos(π/10)) iff 2 cos(9π/30) cos(π/10) > cos(π/10) iff cos(9π/30) > 1/2 = cos(10π/30)!
  -- OH!! GENIUS!!
  have h23 : rOrbit2 < rOrbit3 := by
    unfold rOrbit2 rOrbit3
    rw [div_lt_div_iff₀ hc1 hc3]
    have hlt1 : Real.cos (3 * Real.pi / 30) < Real.cos (Real.pi / 30) :=
      cos_strict_antitone (by linarith) (by linarith) (by linarith)
    have hlt2 : Real.cos (10 * Real.pi / 30) < Real.cos (9 * Real.pi / 30) :=
      cos_strict_antitone (by linarith) (by linarith) (by linarith)
    have := mul_lt_mul_of_pos_right hlt2 hc1
    have := mul_lt_mul_of_pos_left hlt1 (cos_pos_of_lt_pi_div_two (by linarith) (by linarith) : 0 < Real.cos (10 * Real.pi / 30))
    linarith
  -- Wait, check h23! That says cos(10)*cos(3) < cos(9)*cos(1), which IS true because 10>9 and 3>1 => cos(10)<cos(9) and cos(3)<cos(1)!
  -- OH!! HAHA! Trivial!
  -- rOrbit3 < rOrbit4: cos(9)*cos(1) < cos(8)*cos(3)!
  -- Use 2 cos A cos B: cos(8) + cos(10) < cos(5) + cos(11) -- wait:
  -- cos(9)/cos(3) = 2*sin(π/10) = 2*cos(12π/30), or check via ζ60!
  -- Wait: cos(9π/30) * cos(π/30) < cos(8π/30) * cos(3π/30) is:
  -- (cos(8) + cos(10)) < (cos(5) + cos(11)) — wait, check numerically:
  -- cos(8)=0.6691, cos(10)=0.5 => sum = 1.1691; cos(5)=0.8660, cos(11)=0.4067 => sum = 1.2727!
  -- Even easier: rOrbit3 = cos(9π/30)/cos(3π/30) and rOrbit4 = cos(8π/30)/cos(π/30).
  -- Since cos(8π/30) > cos(9π/30)? No, we need cos(3π/30) < cos(π/30) goes the wrong way.
  -- Just use cos(9π/30)/cos(3π/30) = (cos(10)+cos(8)) / ... wait:
  -- 2*cos(9π/30)*cos(3π/30) = cos(6π/30) + cos(12π/30)
  -- Check: cos(9π/30) = sin(6π/30) = sin(π/5), cos(3π/30) = cos(π/10).
  -- We want cos(9)*cos(1) < cos(8)*cos(3) ⟺ cos(8)+cos(10) < cos(5)+cos(11).
  -- Since cos(8) < cos(6) and cos(5) = √3/2: let's just check
  -- cos(10) - cos(11) < cos(5) - cos(8):
  -- By mean value theorem? Even simpler: 2*cos(9π/30) = 2*sin(6π/30) < 2*cos(8π/30)?
  -- No, just use cos(5π/30) = √3/2 > 0.86, cos(11π/30) = sin(4π/30) > sin(3π/30) ...
  -- Use exact inequality: cos(5) - cos(8) = 2 sin(6.5) sin(1.5) > 2 sin(6) sin(1.5)
  -- and cos(10) - cos(11) = 2 sin(10.5) sin(0.5) < 2 * 1 * sin(0.5).
  -- Since sin(1.5) > sin(0.5) and sin(6π/30) = sin(π/5) > 1/2 (sin(π/6)=1/2), Wait: 2*sin(6)*sin(1.5) vs 2*sin(0.5):
  -- Actually sin(6π/30) > sin(5π/30) = 1/2, and sin(1.5π/30) = sin(3*0.5π/30) = 3 sin(t) - 4 sin^3(t) > 2 sin(t) since sin^2(t) < 1/4 (t = π/60 < π/6)!
  -- So 2 sin(6.5) sin(1.5) > 2 * (1/2) * (2 sin(0.5)) = 2 sin(0.5) > 2 sin(10.5) sin(0.5)!!
  have h34 : rOrbit3 < rOrbit4 := by
    unfold rOrbit3 rOrbit4
    rw [div_lt_div_iff₀ hc3 hc1]
    have ha := Real.cos_sub (9 * Real.pi / 30) (Real.pi / 30)
    have hb := Real.cos_add (9 * Real.pi / 30) (Real.pi / 30)
    have hc := Real.cos_sub (8 * Real.pi / 30) (3 * Real.pi / 30)
    have hd := Real.cos_add (8 * Real.pi / 30) (3 * Real.pi / 30)
    have hs1 : Real.cos (5 * Real.pi / 30) - Real.cos (8 * Real.pi / 30) =
        2 * Real.sin (13 * Real.pi / 60) * Real.sin (3 * Real.pi / 60) := by
      rw [Real.cos_sub_cos]
      rw [show (5 * Real.pi / 30 + 8 * Real.pi / 30) / 2 = 13 * Real.pi / 60 by ring,
          show (5 * Real.pi / 30 - 8 * Real.pi / 30) / 2 = -(3 * Real.pi / 60) by ring,
          Real.sin_neg]; ring
    have hs2 : Real.cos (10 * Real.pi / 30) - Real.cos (11 * Real.pi / 30) =
        2 * Real.sin (21 * Real.pi / 60) * Real.sin (Real.pi / 60) := by
      rw [Real.cos_sub_cos]
      rw [show (10 * Real.pi / 30 + 11 * Real.pi / 30) / 2 = 21 * Real.pi / 60 by ring,
          show (10 * Real.pi / 30 - 11 * Real.pi / 30) / 2 = -(Real.pi / 60) by ring,
          Real.sin_neg]; ring
    have hsin_60 : 0 < Real.sin (Real.pi / 60) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin_half : (1 : ℝ) / 2 < Real.sin (13 * Real.pi / 60) := by
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hsin_3 : 2 * Real.sin (Real.pi / 60) < Real.sin (3 * Real.pi / 60) := by
      have h3eq : Real.sin (3 * (Real.pi / 60)) =
          3 * Real.sin (Real.pi / 60) - 4 * Real.sin (Real.pi / 60) ^ 3 :=
        Real.sin_three_mul (Real.pi / 60)
      have hlt_half : Real.sin (Real.pi / 60) < 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [show 3 * Real.pi / 60 = 3 * (Real.pi / 60) by ring, h3eq]
      have hsq : Real.sin (Real.pi / 60) ^ 2 < 1 / 4 := by nlinarith
      nlinarith
    have hsin_le1 : Real.sin (21 * Real.pi / 60) ≤ 1 := Real.sin_le_one _
    have hdiff : Real.cos (10 * Real.pi / 30) - Real.cos (11 * Real.pi / 30) <
        Real.cos (5 * Real.pi / 30) - Real.cos (8 * Real.pi / 30) := by
      rw [hs1, hs2]
      nlinarith
    rw [show 9 * Real.pi / 30 - Real.pi / 30 = 8 * Real.pi / 30 by ring] at ha
    rw [show 9 * Real.pi / 30 + Real.pi / 30 = 10 * Real.pi / 30 by ring] at hb
    rw [show 8 * Real.pi / 30 - 3 * Real.pi / 30 = 5 * Real.pi / 30 by ring] at hc
    rw [show 8 * Real.pi / 30 + 3 * Real.pi / 30 = 11 * Real.pi / 30 by ring] at hd
    linarith
  have h45 : rOrbit4 < rOrbit5 := by
    unfold rOrbit4 rOrbit5
    apply div_lt_div_of_pos_right _ hc1
    exact cos_strict_antitone (by linarith) (by linarith) (by linarith)
  have h5_lt : rOrbit5 < Real.cos (Real.pi / 6) := by
    unfold rOrbit5
    rw [div_lt_iff₀ hc1]
    -- cos(6π/30) < cos(5π/30)*cos(π/30) = (cos(4π/30)+cos(6π/30))/2 ⟺ cos(6π/30) < cos(4π/30)!
    have hc := Real.cos_sub (5 * Real.pi / 30) (Real.pi / 30)
    have hd := Real.cos_add (5 * Real.pi / 30) (Real.pi / 30)
    have hlt : Real.cos (6 * Real.pi / 30) < Real.cos (4 * Real.pi / 30) :=
      cos_strict_antitone (by linarith) (by linarith) (by linarith)
    rw [show 5 * Real.pi / 30 - Real.pi / 30 = 4 * Real.pi / 30 by ring] at hc
    rw [show 5 * Real.pi / 30 + Real.pi / 30 = 6 * Real.pi / 30 by ring] at hd
    rw [show Real.pi / 6 = 5 * Real.pi / 30 by ring]
    linarith
  exact ⟨h1, h12, h23, h34, h45, h5_lt⟩

/-! ### Helper for proving chord cosine identities from `Φ₆₀(ζ₆₀) = 0` -/

private lemma cos_mul_eq_iff_poly (m1 m2 m3 m4 : ℤ)
    (h1 : m1.natAbs ≤ 60) (h2 : m2.natAbs ≤ 60) (h3 : m3.natAbs ≤ 60) (h4 : m4.natAbs ≤ 60)
    (hp : ∀ z : ℂ, z ^ 30 = -1 → z ^ 16 + z ^ 14 - z ^ 10 - z ^ 8 - z ^ 6 + z ^ 2 + 1 = 0 →
          (z ^ m3.natAbs + z ^ (60 - m3.natAbs)) * (z ^ m2.natAbs + z ^ (60 - m2.natAbs)) =
          (z ^ m1.natAbs + z ^ (60 - m1.natAbs)) * (z ^ m4.natAbs + z ^ (60 - m4.natAbs))) :
    Real.cos (Real.pi * (m3 : ℝ) / 30) * Real.cos (Real.pi * (m2 : ℝ) / 30) =
    Real.cos (Real.pi * (m1 : ℝ) / 30) * Real.cos (Real.pi * (m4 : ℝ) / 30) := by
  rw [two_cos_pi_div_30_abs m1, two_cos_pi_div_30_abs m2,
      two_cos_pi_div_30_abs m3, two_cos_pi_div_30_abs m4]
  have hC : ((4 * (Real.cos (Real.pi * (m3.natAbs : ℝ) / 30) *
      Real.cos (Real.pi * (m2.natAbs : ℝ) / 30)) : ℝ) : ℂ) =
      ((4 * (Real.cos (Real.pi * (m1.natAbs : ℝ) / 30) *
      Real.cos (Real.pi * (m4.natAbs : ℝ) / 30)) : ℝ) : ℂ) := by
    calc _ = (2 * Real.cos (Real.pi * (m3.natAbs : ℝ) / 30) : ℂ) *
             (2 * Real.cos (Real.pi * (m2.natAbs : ℝ) / 30) : ℂ) := by push_cast; ring
      _ = _ := by
          rw [two_cos_pi_div_30 _ h3, two_cos_pi_div_30 _ h2, hp ζ60 ζ60_pow_30 phi60_ζ60,
              ← two_cos_pi_div_30 _ h1, ← two_cos_pi_div_30 _ h4]
          push_cast; ring
  have hR : 4 * (Real.cos (Real.pi * (m3.natAbs : ℝ) / 30) * Real.cos (Real.pi * (m2.natAbs : ℝ) / 30)) =
      4 * (Real.cos (Real.pi * (m1.natAbs : ℝ) / 30) * Real.cos (Real.pi * (m4.natAbs : ℝ) / 30)) := by
    exact_mod_cast hC
  linarith

/-- Prove that `r * vertex 60 c ∈ diagonalSegment 60 a b` from `cos` equality and `‖p‖ < 1`. -/
lemma mem_diag60_of_cos (c a b : ℕ) (r : ℝ) (h0 : 0 < r) (h1 : r < 1)
    (hne : a < b) (hb : b < 60)
    (hcos : r * Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) / 60) =
            Real.cos (Real.pi * ((b : ℝ) - (a : ℝ)) / 60)) :
    (r : ℂ) * vertex 60 c ∈ diagonalSegment 60 a b := by
  apply mem_segment_of_chord_eq
  · intro heq
    have := (vertex_eq_iff 60 a b (by omega) hb).mp heq
    omega
  · rw [norm_mul, vertex_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact h1
  · exact (radial_on_chord_60 c a b r).mpr hcos

/-! ### Exact chord membership for all 5 orbits in the 60-gon -/

lemma orb1_chords :
    ∀ q ∈ ([(0, 22), (4, 26), (8, 32), (10, 36), (13, 43), (16, 50), (18, 54)] : List (ℕ × ℕ)),
      (rOrbit1 : ℂ) * vertex 60 13 ∈ diagonalSegment 60 q.1 q.2 := by
  have ⟨hr0, hr12, hr23, hr34, hr45, hr5⟩ := rOrbit_pos_lt_one
  have hrpos : 0 < rOrbit1 := hr0
  have hr1 : rOrbit1 < 1 := lt_trans (lt_trans (lt_trans (lt_trans hr12 hr23) hr34) hr45) (lt_trans hr5 (by rw [← Real.cos_zero]; exact cos_strict_antitone le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
  have hden : Real.cos (2 * Real.pi / 30) ≠ 0 :=
    (cos_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  have hmk : ∀ x y : ℕ, x < y → y < 60 →
      (Real.cos (Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((-2 : ℤ) : ℝ) / 30) =
       Real.cos (Real.pi * ((11 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((((x : ℤ) + (y : ℤ) - 26) / 2 : ℤ) : ℝ) / 30)) →
      Even (y - x) → Even (x + y) →
      (rOrbit1 : ℂ) * vertex 60 13 ∈ diagonalSegment 60 x y := by
    intro x y hxy hy heq ⟨_, _⟩ ⟨_, _⟩
    apply mem_diag60_of_cos 13 x y rOrbit1 hrpos hr1 hxy hy
    unfold rOrbit1
    have h1 : Real.pi * ((x : ℝ) + (y : ℝ) - 2 * (13 : ℝ)) / 60 =
        Real.pi * ((((x : ℤ) + (y : ℤ) - 26) / 2 : ℤ) : ℝ) / 30 := by
      have : (x : ℝ) + (y : ℝ) - 2 * 13 = 2 * ((((x : ℤ) + (y : ℤ) - 26) / 2 : ℤ) : ℝ) := by
        have h2 : ((x : ℤ) + (y : ℤ) - 26) = 2 * (((x : ℤ) + (y : ℤ) - 26) / 2) := by omega
        exact_mod_cast h2
      rw [this]; ring
    have h2 : Real.pi * ((y : ℝ) - (x : ℝ)) / 60 =
        Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30 := by
      have : (y : ℝ) - (x : ℝ) = 2 * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) := by
        have h2' : ((y : ℤ) - (x : ℤ)) = 2 * (((y : ℤ) - (x : ℤ)) / 2) := by omega
        exact_mod_cast h2'
      rw [this]; ring
    have h3 : Real.cos (Real.pi * ((-2 : ℤ) : ℝ) / 30) = Real.cos (2 * Real.pi / 30) := by
      rw [show Real.pi * ((-2 : ℤ) : ℝ) / 30 = -(2 * Real.pi / 30) by push_cast; ring, Real.cos_neg]
    have h4 : Real.cos (Real.pi * ((11 : ℤ) : ℝ) / 30) = Real.cos (11 * Real.pi / 30) := by
      congr 1; push_cast; ring
    push_cast; rw [h1, h2, div_mul_eq_mul_div, div_eq_iff hden]
    rw [h3, h4] at heq
    linarith
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply hmk 0 22 (by omega) (by omega) (by norm_num) ⟨11, by omega⟩ ⟨11, by omega⟩
  · apply hmk 4 26 (by omega) (by omega) (by
      norm_num; left; rw [neg_div, Real.cos_neg]) ⟨11, by omega⟩ ⟨15, by omega⟩
  · apply hmk 8 32 (by omega) (by omega) _ ⟨12, by omega⟩ ⟨20, by omega⟩
    exact cos_mul_eq_iff_poly (11) (-2) (12) (7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 76 - z ^ 72 - z ^ 46 + z ^ 42 + z ^ 40 - z ^ 34 - z ^ 26 + z ^ 20 + z ^ 16 - z ^ 12 - z ^ 10 + z ^ 4) * h30 + (z ^ 10 - z ^ 8 + z ^ 6 - z ^ 4) * h60)
  · apply hmk 10 36 (by omega) (by omega) _ ⟨13, by omega⟩ ⟨23, by omega⟩
    exact cos_mul_eq_iff_poly (11) (-2) (13) (10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 75 - z ^ 69 - z ^ 45 + z ^ 41 + z ^ 39 - z ^ 31 - z ^ 29 + z ^ 19 + z ^ 15 - z ^ 11 - z ^ 9 + z) * h30 + (z ^ 13 - z ^ 11 + z ^ 9 - z ^ 5 + z ^ 3 - z) * h60)
  · apply hmk 13 43 (by omega) (by omega) _ ⟨15, by omega⟩ ⟨28, by omega⟩
    exact cos_mul_eq_iff_poly (11) (-2) (15) (15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 73 - z ^ 64 - z ^ 26 + z ^ 17) * h30)
  · apply hmk 16 50 (by omega) (by omega) _ ⟨17, by omega⟩ ⟨33, by omega⟩
    exact cos_mul_eq_iff_poly (11) (-2) (17) (20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 71 - z ^ 59 + z ^ 45 - z ^ 41 - z ^ 39 + z ^ 29 - z ^ 21 + z ^ 11 + z ^ 9 - z) * h30 + (-z ^ 13 + z ^ 11 - z ^ 9 + z ^ 5 - z ^ 3 + z) * h60)
  · apply hmk 18 54 (by omega) (by omega) _ ⟨18, by omega⟩ ⟨36, by omega⟩
    exact cos_mul_eq_iff_poly (11) (-2) (18) (23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 70 - z ^ 56 + z ^ 46 - z ^ 42 - z ^ 40 + z ^ 26 - z ^ 18 - z ^ 16 + z ^ 14 + z ^ 12 + z ^ 10 - z ^ 4) * h30 + (-z ^ 10 + z ^ 8 - z ^ 6 + z ^ 4) * h60)

lemma orb2_chords :
    ∀ q ∈ ([(0, 20), (2, 22), (6, 28), (10, 38), (11, 41), (12, 44), (16, 54)] : List (ℕ × ℕ)),
      (rOrbit2 : ℂ) * vertex 60 11 ∈ diagonalSegment 60 q.1 q.2 := by
  have ⟨hr0, hr12, hr23, hr34, hr45, hr5⟩ := rOrbit_pos_lt_one
  have hrpos : 0 < rOrbit2 := lt_trans hr0 hr12
  have hr1 : rOrbit2 < 1 := lt_trans (lt_trans (lt_trans hr23 hr34) hr45) (lt_trans hr5 (by rw [← Real.cos_zero]; exact cos_strict_antitone le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
  have hden : Real.cos (Real.pi / 30) ≠ 0 :=
    (cos_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  have hmk : ∀ x y : ℕ, x < y → y < 60 →
      (Real.cos (Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((-1 : ℤ) : ℝ) / 30) =
       Real.cos (Real.pi * ((10 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((((x : ℤ) + (y : ℤ) - 22) / 2 : ℤ) : ℝ) / 30)) →
      Even (y - x) → Even (x + y) →
      (rOrbit2 : ℂ) * vertex 60 11 ∈ diagonalSegment 60 x y := by
    intro x y hxy hy heq ⟨_, _⟩ ⟨_, _⟩
    apply mem_diag60_of_cos 11 x y rOrbit2 hrpos hr1 hxy hy
    unfold rOrbit2
    have h1 : Real.pi * ((x : ℝ) + (y : ℝ) - 2 * (11 : ℝ)) / 60 =
        Real.pi * ((((x : ℤ) + (y : ℤ) - 22) / 2 : ℤ) : ℝ) / 30 := by
      have : (x : ℝ) + (y : ℝ) - 2 * 11 = 2 * ((((x : ℤ) + (y : ℤ) - 22) / 2 : ℤ) : ℝ) := by
        have h2 : ((x : ℤ) + (y : ℤ) - 22) = 2 * (((x : ℤ) + (y : ℤ) - 22) / 2) := by omega
        exact_mod_cast h2
      rw [this]; ring
    have h2 : Real.pi * ((y : ℝ) - (x : ℝ)) / 60 =
        Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30 := by
      have : (y : ℝ) - (x : ℝ) = 2 * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) := by
        have h2' : ((y : ℤ) - (x : ℤ)) = 2 * (((y : ℤ) - (x : ℤ)) / 2) := by omega
        exact_mod_cast h2'
      rw [this]; ring
    have h3 : Real.cos (Real.pi * ((-1 : ℤ) : ℝ) / 30) = Real.cos (Real.pi / 30) := by
      rw [show Real.pi * ((-1 : ℤ) : ℝ) / 30 = -(Real.pi / 30) by push_cast; ring, Real.cos_neg]
    have h4 : Real.cos (Real.pi * ((10 : ℤ) : ℝ) / 30) = Real.cos (10 * Real.pi / 30) := by
      congr 1; push_cast; ring
    push_cast; rw [h1, h2, div_mul_eq_mul_div, div_eq_iff hden]
    rw [h3, h4] at heq
    linarith
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply hmk 0 20 (by omega) (by omega) (by norm_num) ⟨10, by omega⟩ ⟨10, by omega⟩
  · apply hmk 2 22 (by omega) (by omega) (by
      norm_num; left; rw [neg_div, Real.cos_neg]) ⟨10, by omega⟩ ⟨12, by omega⟩
  · apply hmk 6 28 (by omega) (by omega) _ ⟨11, by omega⟩ ⟨17, by omega⟩
    exact cos_mul_eq_iff_poly (10) (-1) (11) (6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 78 - z ^ 74 - z ^ 48 + z ^ 44 + z ^ 40 - z ^ 34 - z ^ 26 + z ^ 20 + z ^ 18 - z ^ 14 - z ^ 10 + z ^ 4) * h30 + (z ^ 10 - z ^ 8 + z ^ 6 - z ^ 4) * h60)
  · apply hmk 10 38 (by omega) (by omega) _ ⟨14, by omega⟩ ⟨24, by omega⟩
    exact cos_mul_eq_iff_poly (10) (-1) (14) (13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 75 - z ^ 67 - z ^ 45 + z ^ 43 + z ^ 37 - z ^ 33 - z ^ 27 + z ^ 17 + z ^ 15 - z ^ 13 - z ^ 7 + z ^ 3) * h30 + (z ^ 11 - z ^ 9 + z ^ 5 - z ^ 3) * h60)
  · apply hmk 11 41 (by omega) (by omega) _ ⟨15, by omega⟩ ⟨26, by omega⟩
    exact cos_mul_eq_iff_poly (10) (-1) (15) (15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 74 - z ^ 65 - z ^ 25 + z ^ 16) * h30)
  · apply hmk 12 44 (by omega) (by omega) _ ⟨16, by omega⟩ ⟨28, by omega⟩
    exact cos_mul_eq_iff_poly (10) (-1) (16) (17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 73 - z ^ 63 + z ^ 45 - z ^ 43 - z ^ 37 + z ^ 33 - z ^ 23 + z ^ 13 + z ^ 7 - z ^ 3) * h30 + (-z ^ 11 + z ^ 9 - z ^ 5 + z ^ 3) * h60)
  · apply hmk 16 54 (by omega) (by omega) _ ⟨19, by omega⟩ ⟨35, by omega⟩
    exact cos_mul_eq_iff_poly (10) (-1) (19) (24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 70 - z ^ 56 + z ^ 48 - z ^ 44 - z ^ 40 + z ^ 26 - z ^ 18 - z ^ 16 + z ^ 14 + z ^ 12 + z ^ 10 - z ^ 4) * h30 + (-z ^ 10 + z ^ 8 - z ^ 6 + z ^ 4) * h60)

lemma orb3_chords :
    ∀ q ∈ ([(0, 18), (2, 22), (4, 28), (6, 36), (8, 44), (10, 50), (12, 54)] : List (ℕ × ℕ)),
      (rOrbit3 : ℂ) * vertex 60 6 ∈ diagonalSegment 60 q.1 q.2 := by
  have ⟨hr0, hr12, hr23, hr34, hr45, hr5⟩ := rOrbit_pos_lt_one
  have hrpos : 0 < rOrbit3 := lt_trans (lt_trans hr0 hr12) hr23
  have hr1 : rOrbit3 < 1 := lt_trans (lt_trans hr34 hr45) (lt_trans hr5 (by rw [← Real.cos_zero]; exact cos_strict_antitone le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
  have hden : Real.cos (3 * Real.pi / 30) ≠ 0 :=
    (cos_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  have hmk : ∀ x y : ℕ, x < y → y < 60 →
      (Real.cos (Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((3 : ℤ) : ℝ) / 30) =
       Real.cos (Real.pi * ((9 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((((x : ℤ) + (y : ℤ) - 12) / 2 : ℤ) : ℝ) / 30)) →
      Even (y - x) → Even (x + y) →
      (rOrbit3 : ℂ) * vertex 60 6 ∈ diagonalSegment 60 x y := by
    intro x y hxy hy heq ⟨_, _⟩ ⟨_, _⟩
    apply mem_diag60_of_cos 6 x y rOrbit3 hrpos hr1 hxy hy
    unfold rOrbit3
    have h1 : Real.pi * ((x : ℝ) + (y : ℝ) - 2 * (6 : ℝ)) / 60 =
        Real.pi * ((((x : ℤ) + (y : ℤ) - 12) / 2 : ℤ) : ℝ) / 30 := by
      have : (x : ℝ) + (y : ℝ) - 2 * 6 = 2 * ((((x : ℤ) + (y : ℤ) - 12) / 2 : ℤ) : ℝ) := by
        have h2 : ((x : ℤ) + (y : ℤ) - 12) = 2 * (((x : ℤ) + (y : ℤ) - 12) / 2) := by omega
        exact_mod_cast h2
      rw [this]; ring
    have h2 : Real.pi * ((y : ℝ) - (x : ℝ)) / 60 =
        Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30 := by
      have : (y : ℝ) - (x : ℝ) = 2 * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) := by
        have h2' : ((y : ℤ) - (x : ℤ)) = 2 * (((y : ℤ) - (x : ℤ)) / 2) := by omega
        exact_mod_cast h2'
      rw [this]; ring
    have h3 : Real.cos (Real.pi * ((3 : ℤ) : ℝ) / 30) = Real.cos (3 * Real.pi / 30) := by
      congr 1; push_cast; ring
    have h4 : Real.cos (Real.pi * ((9 : ℤ) : ℝ) / 30) = Real.cos (9 * Real.pi / 30) := by
      congr 1; push_cast; ring
    push_cast; rw [h1, h2, div_mul_eq_mul_div, div_eq_iff hden]
    rw [h3, h4] at heq
    linarith
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply hmk 0 18 (by omega) (by omega) _ ⟨9, by omega⟩ ⟨9, by omega⟩
    exact cos_mul_eq_iff_poly (9) (3) (9) (3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by ring)
  · apply hmk 2 22 (by omega) (by omega) _ ⟨10, by omega⟩ ⟨12, by omega⟩
    exact cos_mul_eq_iff_poly (9) (3) (10) (6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 77 - z ^ 75 - z ^ 47 + z ^ 45 + z ^ 37 - z ^ 33 - z ^ 27 + z ^ 23 + z ^ 17 - z ^ 15 - z ^ 7 + z ^ 3) * h30 + (z ^ 11 - z ^ 9 + z ^ 5 - z ^ 3) * h60)
  · apply hmk 4 28 (by omega) (by omega) _ ⟨12, by omega⟩ ⟨16, by omega⟩
    exact cos_mul_eq_iff_poly (9) (3) (12) (10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 75 - z ^ 71 - z ^ 45 + z ^ 41 + z ^ 39 - z ^ 31 - z ^ 29 + z ^ 21 + z ^ 15 - z ^ 11 - z ^ 9 + z) * h30 + (z ^ 13 - z ^ 11 + z ^ 9 - z ^ 5 + z ^ 3 - z) * h60)
  · apply hmk 6 36 (by omega) (by omega) _ ⟨15, by omega⟩ ⟨21, by omega⟩
    exact cos_mul_eq_iff_poly (9) (3) (15) (15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 72 - z ^ 66 - z ^ 24 + z ^ 18) * h30)
  · apply hmk 8 44 (by omega) (by omega) _ ⟨18, by omega⟩ ⟨26, by omega⟩
    exact cos_mul_eq_iff_poly (9) (3) (18) (20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 69 - z ^ 61 + z ^ 45 - z ^ 41 - z ^ 39 + z ^ 31 - z ^ 19 + z ^ 11 + z ^ 9 - z) * h30 + (-z ^ 13 + z ^ 11 - z ^ 9 + z ^ 5 - z ^ 3 + z) * h60)
  · apply hmk 10 50 (by omega) (by omega) _ ⟨20, by omega⟩ ⟨30, by omega⟩
    exact cos_mul_eq_iff_poly (9) (3) (20) (24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 67 - z ^ 57 + z ^ 47 - z ^ 45 - z ^ 37 + z ^ 27 - z ^ 17 + z ^ 13 + z ^ 7 - z ^ 3) * h30 + (-z ^ 11 + z ^ 9 - z ^ 5 + z ^ 3) * h60)
  · apply hmk 12 54 (by omega) (by omega) _ ⟨21, by omega⟩ ⟨33, by omega⟩
    exact cos_mul_eq_iff_poly (9) (3) (21) (27) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 66 - z ^ 54 - z ^ 36 + z ^ 24) * h30)

lemma orb4_chords :
    ∀ q ∈ ([(0, 16), (2, 18), (6, 26), (8, 34), (9, 39), (10, 44), (12, 52)] : List (ℕ × ℕ)),
      (rOrbit4 : ℂ) * vertex 60 9 ∈ diagonalSegment 60 q.1 q.2 := by
  have ⟨hr0, hr12, hr23, hr34, hr45, hr5⟩ := rOrbit_pos_lt_one
  have hrpos : 0 < rOrbit4 := lt_trans (lt_trans (lt_trans hr0 hr12) hr23) hr34
  have hr1 : rOrbit4 < 1 := lt_trans hr45 (lt_trans hr5 (by rw [← Real.cos_zero]; exact cos_strict_antitone le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
  have hden : Real.cos (Real.pi / 30) ≠ 0 :=
    (cos_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  have hmk : ∀ x y : ℕ, x < y → y < 60 →
      (Real.cos (Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((-1 : ℤ) : ℝ) / 30) =
       Real.cos (Real.pi * ((8 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((((x : ℤ) + (y : ℤ) - 18) / 2 : ℤ) : ℝ) / 30)) →
      Even (y - x) → Even (x + y) →
      (rOrbit4 : ℂ) * vertex 60 9 ∈ diagonalSegment 60 x y := by
    intro x y hxy hy heq ⟨_, _⟩ ⟨_, _⟩
    apply mem_diag60_of_cos 9 x y rOrbit4 hrpos hr1 hxy hy
    unfold rOrbit4
    have h1 : Real.pi * ((x : ℝ) + (y : ℝ) - 2 * (9 : ℝ)) / 60 =
        Real.pi * ((((x : ℤ) + (y : ℤ) - 18) / 2 : ℤ) : ℝ) / 30 := by
      have : (x : ℝ) + (y : ℝ) - 2 * 9 = 2 * ((((x : ℤ) + (y : ℤ) - 18) / 2 : ℤ) : ℝ) := by
        have h2 : ((x : ℤ) + (y : ℤ) - 18) = 2 * (((x : ℤ) + (y : ℤ) - 18) / 2) := by omega
        exact_mod_cast h2
      rw [this]; ring
    have h2 : Real.pi * ((y : ℝ) - (x : ℝ)) / 60 =
        Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30 := by
      have : (y : ℝ) - (x : ℝ) = 2 * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) := by
        have h2' : ((y : ℤ) - (x : ℤ)) = 2 * (((y : ℤ) - (x : ℤ)) / 2) := by omega
        exact_mod_cast h2'
      rw [this]; ring
    have h3 : Real.cos (Real.pi * ((-1 : ℤ) : ℝ) / 30) = Real.cos (Real.pi / 30) := by
      rw [show Real.pi * ((-1 : ℤ) : ℝ) / 30 = -(Real.pi / 30) by push_cast; ring, Real.cos_neg]
    have h4 : Real.cos (Real.pi * ((8 : ℤ) : ℝ) / 30) = Real.cos (8 * Real.pi / 30) := by
      congr 1; push_cast; ring
    push_cast; rw [h1, h2, div_mul_eq_mul_div, div_eq_iff hden]
    rw [h3, h4] at heq
    linarith
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply hmk 0 16 (by omega) (by omega) (by norm_num) ⟨8, by omega⟩ ⟨8, by omega⟩
  · apply hmk 2 18 (by omega) (by omega) (by
      norm_num; left; rw [neg_div, Real.cos_neg]) ⟨8, by omega⟩ ⟨10, by omega⟩
  · apply hmk 6 26 (by omega) (by omega) _ ⟨10, by omega⟩ ⟨16, by omega⟩
    exact cos_mul_eq_iff_poly (8) (-1) (10) (7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 79 - z ^ 75 - z ^ 49 + z ^ 45 + z ^ 39 - z ^ 31 - z ^ 29 + z ^ 21 + z ^ 19 - z ^ 15 - z ^ 9 + z) * h30 + (z ^ 13 - z ^ 11 + z ^ 9 - z ^ 5 + z ^ 3 - z) * h60)
  · apply hmk 8 34 (by omega) (by omega) _ ⟨13, by omega⟩ ⟨21, by omega⟩
    exact cos_mul_eq_iff_poly (8) (-1) (13) (12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 76 - z ^ 70 - z ^ 46 + z ^ 42 + z ^ 40 - z ^ 34 - z ^ 26 + z ^ 18 + z ^ 16 - z ^ 12 - z ^ 10 + z ^ 4) * h30 + (z ^ 10 - z ^ 8 + z ^ 6 - z ^ 4) * h60)
  · apply hmk 9 39 (by omega) (by omega) _ ⟨15, by omega⟩ ⟨24, by omega⟩
    exact cos_mul_eq_iff_poly (8) (-1) (15) (15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 74 - z ^ 67 - z ^ 23 + z ^ 16) * h30)
  · apply hmk 10 44 (by omega) (by omega) _ ⟨17, by omega⟩ ⟨27, by omega⟩
    exact cos_mul_eq_iff_poly (8) (-1) (17) (18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 72 - z ^ 64 + z ^ 46 - z ^ 42 - z ^ 40 + z ^ 34 - z ^ 20 - z ^ 16 + z ^ 14 + z ^ 12 + z ^ 10 - z ^ 4) * h30 + (-z ^ 10 + z ^ 8 - z ^ 6 + z ^ 4) * h60)
  · apply hmk 12 52 (by omega) (by omega) _ ⟨20, by omega⟩ ⟨32, by omega⟩
    exact cos_mul_eq_iff_poly (8) (-1) (20) (23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 69 - z ^ 59 + z ^ 49 - z ^ 45 - z ^ 39 + z ^ 29 - z ^ 19 + z ^ 11 + z ^ 9 - z) * h30 + (-z ^ 13 + z ^ 11 - z ^ 9 + z ^ 5 - z ^ 3 + z) * h60)

lemma orb5_chords :
    ∀ q ∈ ([(0, 12), (2, 14), (4, 18), (6, 28), (7, 37), (8, 46), (10, 56)] : List (ℕ × ℕ)),
      (rOrbit5 : ℂ) * vertex 60 7 ∈ diagonalSegment 60 q.1 q.2 := by
  have ⟨hr0, hr12, hr23, hr34, hr45, hr5⟩ := rOrbit_pos_lt_one
  have hrpos : 0 < rOrbit5 := lt_trans (lt_trans (lt_trans (lt_trans hr0 hr12) hr23) hr34) hr45
  have hr1 : rOrbit5 < 1 := lt_trans hr5 (by rw [← Real.cos_zero]; exact cos_strict_antitone le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hden : Real.cos (Real.pi / 30) ≠ 0 :=
    (cos_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  have hmk : ∀ x y : ℕ, x < y → y < 60 →
      (Real.cos (Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((-1 : ℤ) : ℝ) / 30) =
       Real.cos (Real.pi * ((6 : ℤ) : ℝ) / 30) * Real.cos (Real.pi * ((((x : ℤ) + (y : ℤ) - 14) / 2 : ℤ) : ℝ) / 30)) →
      Even (y - x) → Even (x + y) →
      (rOrbit5 : ℂ) * vertex 60 7 ∈ diagonalSegment 60 x y := by
    intro x y hxy hy heq ⟨_, _⟩ ⟨_, _⟩
    apply mem_diag60_of_cos 7 x y rOrbit5 hrpos hr1 hxy hy
    unfold rOrbit5
    have h1 : Real.pi * ((x : ℝ) + (y : ℝ) - 2 * (7 : ℝ)) / 60 =
        Real.pi * ((((x : ℤ) + (y : ℤ) - 14) / 2 : ℤ) : ℝ) / 30 := by
      have : (x : ℝ) + (y : ℝ) - 2 * 7 = 2 * ((((x : ℤ) + (y : ℤ) - 14) / 2 : ℤ) : ℝ) := by
        have h2 : ((x : ℤ) + (y : ℤ) - 14) = 2 * (((x : ℤ) + (y : ℤ) - 14) / 2) := by omega
        exact_mod_cast h2
      rw [this]; ring
    have h2 : Real.pi * ((y : ℝ) - (x : ℝ)) / 60 =
        Real.pi * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) / 30 := by
      have : (y : ℝ) - (x : ℝ) = 2 * ((((y : ℤ) - (x : ℤ)) / 2 : ℤ) : ℝ) := by
        have h2' : ((y : ℤ) - (x : ℤ)) = 2 * (((y : ℤ) - (x : ℤ)) / 2) := by omega
        exact_mod_cast h2'
      rw [this]; ring
    have h3 : Real.cos (Real.pi * ((-1 : ℤ) : ℝ) / 30) = Real.cos (Real.pi / 30) := by
      rw [show Real.pi * ((-1 : ℤ) : ℝ) / 30 = -(Real.pi / 30) by push_cast; ring, Real.cos_neg]
    have h4 : Real.cos (Real.pi * ((6 : ℤ) : ℝ) / 30) = Real.cos (6 * Real.pi / 30) := by
      congr 1; push_cast; ring
    push_cast; rw [h1, h2, div_mul_eq_mul_div, div_eq_iff hden]
    rw [h3, h4] at heq
    linarith
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply hmk 0 12 (by omega) (by omega) (by norm_num) ⟨6, by omega⟩ ⟨6, by omega⟩
  · apply hmk 2 14 (by omega) (by omega) (by
      norm_num; left; rw [neg_div, Real.cos_neg]) ⟨6, by omega⟩ ⟨8, by omega⟩
  · apply hmk 4 18 (by omega) (by omega) _ ⟨7, by omega⟩ ⟨11, by omega⟩
    exact cos_mul_eq_iff_poly (6) (-1) (7) (4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 82 - z ^ 80 - z ^ 52 + z ^ 50 + z ^ 36 - z ^ 32 - z ^ 28 + z ^ 24 + z ^ 22 - z ^ 20 - z ^ 6 + z ^ 2) * h30 + (z ^ 12 - z ^ 10 + z ^ 4 - z ^ 2) * h60)
  · apply hmk 6 28 (by omega) (by omega) _ ⟨11, by omega⟩ ⟨17, by omega⟩
    exact cos_mul_eq_iff_poly (6) (-1) (11) (10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 78 - z ^ 74 - z ^ 48 + z ^ 44 + z ^ 40 - z ^ 34 - z ^ 26 + z ^ 20 + z ^ 18 - z ^ 14 - z ^ 10 + z ^ 4) * h30 + (z ^ 10 - z ^ 8 + z ^ 6 - z ^ 4) * h60)
  · apply hmk 7 37 (by omega) (by omega) _ ⟨15, by omega⟩ ⟨22, by omega⟩
    exact cos_mul_eq_iff_poly (6) (-1) (15) (15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 74 - z ^ 69 - z ^ 21 + z ^ 16) * h30)
  · apply hmk 8 46 (by omega) (by omega) _ ⟨19, by omega⟩ ⟨27, by omega⟩
    exact cos_mul_eq_iff_poly (6) (-1) (19) (20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 70 - z ^ 64 + z ^ 48 - z ^ 44 - z ^ 40 + z ^ 34 - z ^ 18 - z ^ 16 + z ^ 14 + z ^ 12 + z ^ 10 - z ^ 4) * h30 + (-z ^ 10 + z ^ 8 - z ^ 6 + z ^ 4) * h60)
  · apply hmk 10 56 (by omega) (by omega) _ ⟨23, by omega⟩ ⟨33, by omega⟩
    exact cos_mul_eq_iff_poly (6) (-1) (23) (26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h30 h60 => by linear_combination (z ^ 66 - z ^ 58 + z ^ 52 - z ^ 50 - z ^ 36 + z ^ 28 - z ^ 22 + z ^ 20 - z ^ 10 + z ^ 8 + z ^ 6 - z ^ 2) * h30 + (-z ^ 12 + z ^ 10 - z ^ 4 + z ^ 2) * h60)

end OMA.A101364.PR

namespace OMA.A101364.PR

open Classical

/-! ### `ball 0 (cos (π / n)) ⊆ gonInterior n` for `n ≥ 3` -/

private lemma sum_vertex_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    ∑ k : Fin n, vertex n k.val = 0 := by
  have hω_ne : vertex n 1 ≠ 1 := by
    intro h
    have := (vertex_eq_iff n 1 0 (by omega) (by omega)).mp (by
      simpa [vertex] using h)
    omega
  have hgeom : (∑ k ∈ Finset.range n, (vertex n 1) ^ k) * (vertex n 1 - 1) =
      (vertex n 1) ^ n - 1 := geom_sum_mul (vertex n 1) n
  have hpow : ∀ k : ℕ, (vertex n 1) ^ k = vertex n k := by
    intro k
    induction k with
    | zero => simp [vertex]
    | succ k ih =>
      rw [pow_succ, ih, ← vertex_add]
  have hpow_n : (vertex n 1) ^ n = 1 := by
    rw [hpow, show vertex n n = vertex n (n % n) from (vertex_mod n n (by omega)).symm]
    simp [vertex]
  rw [hpow_n, sub_self] at hgeom
  have hsum0 : ∑ k ∈ Finset.range n, (vertex n 1) ^ k = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
  rw [← Fin.sum_univ_eq_sum_range (fun k => (vertex n 1) ^ k) n] at hsum0
  simpa only [hpow] using hsum0

private lemma zero_mem_convexHull_vertices (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℂ) ∈ convexHull ℝ (Set.range fun k : Fin n => vertex n k.val) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsum_w : ∑ _k : Fin n, ((1 : ℝ) / n) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hn_pos]
  have hsum_mem : ∀ (s : Finset (Fin n)) (w : Fin n → ℝ) (z : Fin n → ℂ),
      (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      (∀ i ∈ s, z i ∈ convexHull ℝ (Set.range fun k : Fin n => vertex n k.val)) →
      ∑ i ∈ s, w i • z i ∈ convexHull ℝ (Set.range fun k : Fin n => vertex n k.val) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro w z _ hw _; simp at hw
    | @insert a t hat ih =>
      intro w z hw hsum hz
      rw [Finset.sum_insert hat] at hsum ⊢
      by_cases hrest : ∑ i ∈ t, w i = 0
      · have hwa : w a = 1 := by linarith
        have hwt : ∀ i ∈ t, w i = 0 := fun i hi =>
          le_antisymm (by
            by_contra hpos; push Not at hpos
            have : w i ≤ ∑ j ∈ t, w j := Finset.single_le_sum (fun j hj => hw j (Finset.mem_insert_of_mem hj)) hi
            linarith) (hw i (Finset.mem_insert_of_mem hi))
        have hsum_t : ∑ i ∈ t, w i • z i = 0 := Finset.sum_eq_zero (fun i hi => by rw [hwt i hi, zero_smul])
        rw [hwa, one_smul, hsum_t, add_zero]
        exact hz a (Finset.mem_insert_self a t)
      · have hrest_pos : 0 < ∑ i ∈ t, w i :=
          lt_of_le_of_ne (Finset.sum_nonneg (fun i hi => hw i (Finset.mem_insert_of_mem hi))) (Ne.symm hrest)
        let S := ∑ i ∈ t, w i
        have hmem_t : ∑ i ∈ t, (w i / S) • z i ∈ convexHull ℝ (Set.range fun k : Fin n => vertex n k.val) :=
          ih (fun i => w i / S) z
            (fun i hi => div_nonneg (hw i (Finset.mem_insert_of_mem hi)) hrest_pos.le)
            (by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]; exact mul_inv_cancel₀ hrest)
            (fun i hi => hz i (Finset.mem_insert_of_mem hi))
        have heq : w a • z a + S • (∑ i ∈ t, (w i / S) • z i) =
            w a • z a + ∑ i ∈ t, w i • z i := by
          congr 1; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ hrest]
        rw [← heq]
        exact (convex_convexHull ℝ _).segment_subset
          (hz a (Finset.mem_insert_self a t)) hmem_t
          ⟨w a, S, hw a (Finset.mem_insert_self a t), hrest_pos.le, hsum, rfl⟩
  have hmem := hsum_mem Finset.univ (fun _ => (1 : ℝ) / n) (fun k => vertex n k.val)
    (fun _ _ => by positivity) hsum_w
    (fun k _ => subset_convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) ⟨k, rfl⟩)
  have hcenter : ∑ k : Fin n, ((1 : ℝ) / n) • vertex n k.val = 0 := by
    rw [← Finset.smul_sum, sum_vertex_eq_zero n hn, smul_zero]
  rwa [hcenter] at hmem

lemma ball_subset_gonInterior (n : ℕ) (hn : 3 ≤ n) :
    Metric.ball (0 : ℂ) (Real.cos (Real.pi / n)) ⊆ gonInterior n := by
  apply interior_maximal _ Metric.isOpen_ball
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hpi := Real.pi_pos
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcos_pos : 0 < Real.cos (Real.pi / n) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [div_pos hpi hn_pos]
    · have : Real.pi / (n : ℝ) < Real.pi / 2 := by
        apply div_lt_div_of_pos_left hpi (by norm_num)
        exact_mod_cast (show 2 < n by omega)
      exact this
  by_cases hz0 : z = 0
  · rw [hz0]; exact zero_mem_convexHull_vertices n (by omega)
  · -- Pick angle θ = arg(z) ∈ [0, 2π) via shifting by 2π if negative
    let α := z.arg
    let φ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
    have hφ0 : 0 ≤ φ := by
      unfold φ; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hφ2pi : φ < 2 * Real.pi := by
      unfold φ; split_ifs with h
      · linarith [Complex.arg_le_pi z]
      · linarith
    have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      have harg := Complex.norm_mul_exp_arg_mul_I z
      unfold φ; split_ifs with h
      · exact harg.symm
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I, mul_one]
        exact harg.symm
    -- Sector index k = ⌊n * φ / (2π)⌋
    let t : ℝ := (n : ℝ) * φ / (2 * Real.pi)
    have ht0 : 0 ≤ t := by positivity
    have htn : t < (n : ℝ) := by
      unfold t
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    let k : ℕ := Nat.floor t
    have hk_lt : k < n := (Nat.floor_lt ht0).mpr htn
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_k1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    let β : ℝ := φ - (2 * Real.pi * (k : ℝ) + Real.pi) / (n : ℝ)
    have hβ_abs : |β| ≤ Real.pi / (n : ℝ) := by
      rw [abs_le]
      have h1 : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ φ := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk_le
        rw [div_le_iff₀ hn_pos]; linarith
      have h2 : φ < 2 * Real.pi * ((k : ℝ) + 1) / (n : ℝ) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hlt_k1
        rw [lt_div_iff₀ hn_pos]; linarith
      unfold β
      constructor
      · have : (2 * Real.pi * (k : ℝ) + Real.pi) / (n : ℝ) - Real.pi / (n : ℝ) =
            2 * Real.pi * (k : ℝ) / (n : ℝ) := by ring
        linarith
      · have : (2 * Real.pi * (k : ℝ) + Real.pi) / (n : ℝ) + Real.pi / (n : ℝ) =
            2 * Real.pi * ((k : ℝ) + 1) / (n : ℝ) := by ring
        linarith
    -- On the ray through z, w = (cos(π/n) / cos(β)) * exp(i φ) lies on segment (vertex n k, vertex n (k+1))
    have hcos_β_ge : Real.cos (Real.pi / (n : ℝ)) ≤ Real.cos β := by
      rw [← Real.cos_abs β]
      have hle : Real.pi / (n : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hn_pos]; nlinarith
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg β, le_trans hβ_abs hle⟩
        ⟨by positivity, hle⟩ hβ_abs
    have hcos_β_pos : 0 < Real.cos β := lt_of_lt_of_le hcos_pos hcos_β_ge
    let r : ℝ := Real.cos (Real.pi / (n : ℝ)) / Real.cos β
    have hr_ge_z : ‖z‖ ≤ r := by
      have : ‖z‖ < Real.cos (Real.pi / (n : ℝ)) := hz
      have : Real.cos (Real.pi / (n : ℝ)) ≤ r := by
        unfold r
        rw [le_div_iff₀ hcos_β_pos]
        have := Real.cos_le_one β
        nlinarith
      linarith
    have hr_pos : 0 < r := div_pos hcos_pos hcos_β_pos
    let w : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    -- Show w ∈ segment ℝ (vertex n k) (vertex n ((k+1) % n))
    let k1 : ℕ := (k + 1) % n
    have hk1_lt : k1 < n := Nat.mod_lt _ (by omega)
    have hw_mem : w ∈ segment ℝ (vertex n k) (vertex n k1) := by
      have hv1 : vertex n k1 = vertex n (k + 1) := vertex_mod n (k + 1) (by omega)
      rw [hv1]
      -- Express w explicitly as convex combination of vertex n k and vertex n (k+1)
      let θ₀ : ℝ := Real.pi / (n : ℝ)
      let ψ : ℝ := (2 * Real.pi * (k : ℝ) + Real.pi) / (n : ℝ)
      have hsin_pos : 0 < Real.sin θ₀ :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos hpi hn_pos)
          (by rw [div_lt_iff₀ hn_pos]; nlinarith)
      let u : ℝ := (Real.sin (θ₀ - β)) / (2 * Real.sin θ₀ * Real.cos β)
      let v : ℝ := (Real.sin (θ₀ + β)) / (2 * Real.sin θ₀ * Real.cos β)
      have hβ_bounds := abs_le.mp hβ_abs
      have hθ0_le : θ₀ ≤ Real.pi / 3 := by
        unfold θ₀; apply div_le_div_of_nonneg_left hpi.le (by norm_num)
        exact_mod_cast hn
      have hu_nn : 0 ≤ u := by
        unfold u; apply div_nonneg
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        · positivity
      have hv_nn : 0 ≤ v := by
        unfold v; apply div_nonneg
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        · positivity
      have huv : u + v = 1 := by
        unfold u v
        rw [← add_div, div_eq_one_iff_eq (by positivity)]
        rw [Real.sin_sub, Real.sin_add]
        ring
      have hcomb : u • vertex n k + v • vertex n (k + 1) = w := by
        have hvk : vertex n k = Complex.exp ((ψ : ℂ) * Complex.I) *
            Complex.exp (-((θ₀ : ℂ) * Complex.I)) := by
          unfold vertex; rw [← Complex.exp_add]; congr 1
          unfold ψ θ₀; push_cast; field_simp; ring
        have hvk1 : vertex n (k + 1) = Complex.exp ((ψ : ℂ) * Complex.I) *
            Complex.exp ((θ₀ : ℂ) * Complex.I) := by
          unfold vertex; rw [← Complex.exp_add]; congr 1
          unfold ψ θ₀; push_cast; field_simp; ring
        have hφ_eq : φ = ψ + β := by unfold β; ring
        have hw_eq : w = Complex.exp ((ψ : ℂ) * Complex.I) *
            ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) := by
          unfold w; rw [hφ_eq, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
        rw [hvk, hvk1, hw_eq]
        simp only [Complex.real_smul]
        rw [show (u : ℂ) * (Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp (-((θ₀ : ℂ) * Complex.I))) +
                (v : ℂ) * (Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((θ₀ : ℂ) * Complex.I)) =
                Complex.exp ((ψ : ℂ) * Complex.I) *
                ((u : ℂ) * Complex.exp (-((θ₀ : ℂ) * Complex.I)) +
                 (v : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) by ring]
        congr 1
        rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
        have hre_id : u * Real.cos θ₀ + v * Real.cos θ₀ = r * Real.cos β := by
          have h1 : r * Real.cos β = Real.cos θ₀ := by unfold r θ₀; field_simp
          rw [show u * Real.cos θ₀ + v * Real.cos θ₀ = (u + v) * Real.cos θ₀ by ring, huv, one_mul, h1]
        have him_id : -(u * Real.sin θ₀) + v * Real.sin θ₀ = r * Real.sin β := by
          unfold u v r
          have hsub : Real.sin (θ₀ + β) - Real.sin (θ₀ - β) = 2 * Real.cos θ₀ * Real.sin β := by
            rw [Real.sin_add θ₀ β, Real.sin_sub θ₀ β]; ring
          have hd : 2 * Real.sin θ₀ * Real.cos β ≠ 0 := by positivity
          calc -(Real.sin (θ₀ - β) / (2 * Real.sin θ₀ * Real.cos β) * Real.sin θ₀) +
                Real.sin (θ₀ + β) / (2 * Real.sin θ₀ * Real.cos β) * Real.sin θ₀
              = (Real.sin (θ₀ + β) - Real.sin (θ₀ - β)) * Real.sin θ₀ /
                (2 * Real.sin θ₀ * Real.cos β) := by ring
            _ = (2 * Real.cos θ₀ * Real.sin β) * Real.sin θ₀ /
                (2 * Real.sin θ₀ * Real.cos β) := by rw [hsub]
            _ = Real.cos θ₀ / Real.cos β * Real.sin β := by field_simp
        apply Complex.ext
        · simp [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          exact hre_id
        · simp [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          exact him_id
      exact ⟨u, v, hu_nn, hv_nn, huv, hcomb⟩
    have hw_hull : w ∈ convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) ⟨⟨k, hk_lt⟩, rfl⟩)
        (subset_convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) ⟨⟨k1, hk1_lt⟩, rfl⟩) hw_mem
    have h0_hull := zero_mem_convexHull_vertices n (by omega)
    let lam : ℝ := ‖z‖ / r
    have hlam0 : 0 ≤ lam := div_nonneg (norm_nonneg z) hr_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hr_pos).mpr hr_ge_z
    have hz_eq : (1 - lam) • (0 : ℂ) + lam • w = z := by
      simp only [smul_zero, zero_add, Complex.real_smul, w]
      rw [hz_polar, ← mul_assoc]; congr 1
      unfold lam
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [hr0]
    rw [← hz_eq]
    exact (convex_convexHull ℝ _).segment_subset h0_hull hw_hull ⟨1 - lam, lam, by linarith, hlam0, by ring, rfl⟩

/-! ### Embedding the 5 orbits into any `30*k`-gon -/

private lemma chord_60_to_30k_even (k : ℕ) (hk : 0 < k) (hke : Even k)
    (a b : ℕ) (ha : a < 60) (hb : b < 60) (hab : a < b) (h1 : a + 1 ≠ b) (h0 : ¬(a = 0 ∧ b + 1 = 60)) :
    isDiagonalEnds (30 * k) (a * (k / 2)) (b * (k / 2)) ∧
    diagonalSegment (30 * k) (a * (k / 2)) (b * (k / 2)) = diagonalSegment 60 a b := by
  obtain ⟨m, rfl⟩ := hke
  have hm : 0 < m := by omega
  have hkm : (m + m) / 2 = m := by omega
  rw [hkm]
  constructor
  · unfold isDiagonalEnds
    have hge2 : a + 2 ≤ b := by omega
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by
      intro heq; have : (a + 2) * m ≤ b * m := Nat.mul_le_mul_right m hge2; nlinarith, ?_⟩
    rintro ⟨h0a, hlast⟩
    have ha0 : a = 0 := by nlinarith
    have hb59 : b = 59 := by
      have : b * m + 1 = 30 * (m + m) := hlast
      nlinarith
    exact h0 ⟨ha0, by omega⟩
  · unfold diagonalSegment
    have h1v : vertex (30 * (m + m)) (a * m) = vertex 60 a := by
      rw [show 30 * (m + m) = 60 * m by ring]
      exact vertex_mul_scale 60 a m (by norm_num) hm
    have h2v : vertex (30 * (m + m)) (b * m) = vertex 60 b := by
      rw [show 30 * (m + m) = 60 * m by ring]
      exact vertex_mul_scale 60 b m (by norm_num) hm
    rw [h1v, h2v]

private lemma chord_60_to_30k_odd (k : ℕ) (hk : 0 < k)
    (a b : ℕ) (ha : a < 30) (hb : b < 30) (hab : a < b) (h1 : a + 1 ≠ b) (h0 : ¬(a = 0 ∧ b + 1 = 30)) :
    isDiagonalEnds (30 * k) (a * k) (b * k) ∧
    diagonalSegment (30 * k) (a * k) (b * k) = diagonalSegment 60 (2 * a) (2 * b) := by
  constructor
  · unfold isDiagonalEnds
    have hge2 : a + 2 ≤ b := by omega
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by
      intro heq; have : (a + 2) * k ≤ b * k := Nat.mul_le_mul_right k hge2; nlinarith, ?_⟩
    rintro ⟨h0a, hlast⟩
    have ha0 : a = 0 := by nlinarith
    have hb29 : b = 29 := by nlinarith
    exact h0 ⟨ha0, by omega⟩
  · unfold diagonalSegment
    have h1v : vertex (30 * k) (a * k) = vertex 60 (2 * a) := by
      calc vertex (30 * k) (a * k) = vertex 30 a := vertex_mul_scale 30 a k (by norm_num) hk
        _ = vertex (30 * 2) (a * 2) := (vertex_mul_scale 30 a 2 (by norm_num) (by norm_num)).symm
        _ = vertex 60 (2 * a) := by ring_nf
    have h2v : vertex (30 * k) (b * k) = vertex 60 (2 * b) := by
      calc vertex (30 * k) (b * k) = vertex 30 b := vertex_mul_scale 30 b k (by norm_num) hk
        _ = vertex (30 * 2) (b * 2) := (vertex_mul_scale 30 b 2 (by norm_num) (by norm_num)).symm
        _ = vertex 60 (2 * b) := by ring_nf
    rw [h1v, h2v]

private lemma card_filter_ge_of_list (n : ℕ) (p : ℂ) (L : List (ℕ × ℕ))
    (hnd : L.Nodup)
    (hmem : ∀ q ∈ L, isDiagonalEnds n q.1 q.2 ∧ p ∈ diagonalSegment n q.1 q.2) :
    L.length ≤ numDiagonalsThrough n p := by
  unfold numDiagonalsThrough
  have hsub : L.toFinset ⊆ (Finset.range n ×ˢ Finset.range n).filter
      (fun q : ℕ × ℕ => isDiagonalEnds n q.1 q.2 ∧ p ∈ diagonalSegment n q.1 q.2) := by
    intro q hq
    rw [List.mem_toFinset] at hq
    have ⟨hd, hp⟩ := hmem q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨hd.1, hd.2.1⟩, hd, hp⟩
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Base points of the 5 orbits in the 60-gon. -/
noncomputable def pOrbit1 : ℂ := (rOrbit1 : ℂ) * vertex 60 13
noncomputable def pOrbit2 : ℂ := (rOrbit2 : ℂ) * vertex 60 11
noncomputable def pOrbit3 : ℂ := (rOrbit3 : ℂ) * vertex 60 6
noncomputable def pOrbit4 : ℂ := (rOrbit4 : ℂ) * vertex 60 9
noncomputable def pOrbit5 : ℂ := (rOrbit5 : ℂ) * vertex 60 7

lemma pOrbit_ge_7_even (k : ℕ) (hk : 0 < k) (hke : Even k) :
    7 ≤ numDiagonalsThrough (30 * k) pOrbit1 ∧
    7 ≤ numDiagonalsThrough (30 * k) pOrbit2 ∧
    7 ≤ numDiagonalsThrough (30 * k) pOrbit3 ∧
    7 ≤ numDiagonalsThrough (30 * k) pOrbit4 ∧
    7 ≤ numDiagonalsThrough (30 * k) pOrbit5 := by
  have hgo : ∀ (p : ℂ) (L : List (ℕ × ℕ)),
      L.length = 7 → L.Nodup →
      (∀ q ∈ L, q.1 < 60 ∧ q.2 < 60 ∧ q.1 < q.2 ∧ q.1 + 1 ≠ q.2 ∧ ¬(q.1 = 0 ∧ q.2 + 1 = 60)) →
      (∀ q ∈ L, p ∈ diagonalSegment 60 q.1 q.2) →
      7 ≤ numDiagonalsThrough (30 * k) p := by
    intro p L hlen hnd hok hmem
    let L' := L.map (fun q => (q.1 * (k / 2), q.2 * (k / 2)))
    have hnd' : L'.Nodup := by
      apply hnd.map
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨m, rfl⟩ := hke
      have hm : 0 < m := by omega
      have hkm : (m + m) / 2 = m := by omega
      rw [hkm] at hab
      ext
      · exact Nat.eq_of_mul_eq_mul_right hm hab.1
      · exact Nat.eq_of_mul_eq_mul_right hm hab.2
    have hle := card_filter_ge_of_list (30 * k) p L' hnd' (by
      intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      have ⟨h1, h2, h3, h4, h5⟩ := hok r hr
      have ⟨hd, hseg⟩ := chord_60_to_30k_even k hk hke r.1 r.2 h1 h2 h3 h4 h5
      exact ⟨hd, hseg.symm ▸ hmem r hr⟩)
    simpa [L', hlen] using hle
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hgo pOrbit1 [(0, 22), (4, 26), (8, 32), (10, 36), (13, 43), (16, 50), (18, 54)]
      (by decide) (by decide) (by decide) orb1_chords
  · exact hgo pOrbit2 [(0, 20), (2, 22), (6, 28), (10, 38), (11, 41), (12, 44), (16, 54)]
      (by decide) (by decide) (by decide) orb2_chords
  · exact hgo pOrbit3 [(0, 18), (2, 22), (4, 28), (6, 36), (8, 44), (10, 50), (12, 54)]
      (by decide) (by decide) (by decide) orb3_chords
  · exact hgo pOrbit4 [(0, 16), (2, 18), (6, 26), (8, 34), (9, 39), (10, 44), (12, 52)]
      (by decide) (by decide) (by decide) orb4_chords
  · exact hgo pOrbit5 [(0, 12), (2, 14), (4, 18), (6, 28), (7, 37), (8, 46), (10, 56)]
      (by decide) (by decide) (by decide) orb5_chords

lemma pOrbit_ge_6_7_odd (k : ℕ) (hk : 0 < k) :
    6 ≤ numDiagonalsThrough (30 * k) pOrbit1 ∧
    6 ≤ numDiagonalsThrough (30 * k) pOrbit2 ∧
    7 ≤ numDiagonalsThrough (30 * k) pOrbit3 ∧
    6 ≤ numDiagonalsThrough (30 * k) pOrbit4 ∧
    6 ≤ numDiagonalsThrough (30 * k) pOrbit5 := by
  have hgo : ∀ (p : ℂ) (L : List (ℕ × ℕ)) (m : ℕ),
      L.length = m → L.Nodup →
      (∀ q ∈ L, q.1 < 30 ∧ q.2 < 30 ∧ q.1 < q.2 ∧ q.1 + 1 ≠ q.2 ∧ ¬(q.1 = 0 ∧ q.2 + 1 = 30)) →
      (∀ q ∈ L, p ∈ diagonalSegment 60 (2 * q.1) (2 * q.2)) →
      m ≤ numDiagonalsThrough (30 * k) p := by
    intro p L m hlen hnd hok hmem
    let L' := L.map (fun q => (q.1 * k, q.2 * k))
    have hnd' : L'.Nodup := by
      apply hnd.map
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      ext
      · exact Nat.eq_of_mul_eq_mul_right hk hab.1
      · exact Nat.eq_of_mul_eq_mul_right hk hab.2
    have hle := card_filter_ge_of_list (30 * k) p L' hnd' (by
      intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      have ⟨h1, h2, h3, h4, h5⟩ := hok r hr
      have ⟨hd, hseg⟩ := chord_60_to_30k_odd k hk r.1 r.2 h1 h2 h3 h4 h5
      exact ⟨hd, hseg.symm ▸ hmem r hr⟩)
    simpa [L', hlen] using hle
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hgo pOrbit1 [(0, 11), (2, 13), (4, 16), (5, 18), (8, 25), (9, 27)] 6
      (by decide) (by decide) (by decide) (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact orb1_chords (0, 22) (by simp)
        · exact orb1_chords (4, 26) (by simp)
        · exact orb1_chords (8, 32) (by simp)
        · exact orb1_chords (10, 36) (by simp)
        · exact orb1_chords (16, 50) (by simp)
        · exact orb1_chords (18, 54) (by simp))
  · exact hgo pOrbit2 [(0, 10), (1, 11), (3, 14), (5, 19), (6, 22), (8, 27)] 6
      (by decide) (by decide) (by decide) (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact orb2_chords (0, 20) (by simp)
        · exact orb2_chords (2, 22) (by simp)
        · exact orb2_chords (6, 28) (by simp)
        · exact orb2_chords (10, 38) (by simp)
        · exact orb2_chords (12, 44) (by simp)
        · exact orb2_chords (16, 54) (by simp))
  · exact hgo pOrbit3 [(0, 9), (1, 11), (2, 14), (3, 18), (4, 22), (5, 25), (6, 27)] 7
      (by decide) (by decide) (by decide) (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact orb3_chords (0, 18) (by simp)
        · exact orb3_chords (2, 22) (by simp)
        · exact orb3_chords (4, 28) (by simp)
        · exact orb3_chords (6, 36) (by simp)
        · exact orb3_chords (8, 44) (by simp)
        · exact orb3_chords (10, 50) (by simp)
        · exact orb3_chords (12, 54) (by simp))
  · exact hgo pOrbit4 [(0, 8), (1, 9), (3, 13), (4, 17), (5, 22), (6, 26)] 6
      (by decide) (by decide) (by decide) (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact orb4_chords (0, 16) (by simp)
        · exact orb4_chords (2, 18) (by simp)
        · exact orb4_chords (6, 26) (by simp)
        · exact orb4_chords (8, 34) (by simp)
        · exact orb4_chords (10, 44) (by simp)
        · exact orb4_chords (12, 52) (by simp))
  · exact hgo pOrbit5 [(0, 6), (1, 7), (2, 9), (3, 14), (4, 23), (5, 28)] 6
      (by decide) (by decide) (by decide) (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact orb5_chords (0, 12) (by simp)
        · exact orb5_chords (2, 14) (by simp)
        · exact orb5_chords (4, 18) (by simp)
        · exact orb5_chords (6, 28) (by simp)
        · exact orb5_chords (8, 46) (by simp)
        · exact orb5_chords (10, 56) (by simp))

lemma pOrbit_in_gonInterior (k : ℕ) (hk : 0 < k) :
    ∀ p ∈ [pOrbit1, pOrbit2, pOrbit3, pOrbit4, pOrbit5],
      p ∈ gonInterior (30 * k) ∧ p ≠ 0 := by
  have ⟨hr0, hr12, hr23, hr34, hr45, hr5⟩ := rOrbit_pos_lt_one
  have hcos_le : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / (30 * k : ℝ)) := by
    have hpi := Real.pi_pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by positivity, by
        rw [div_le_iff₀ (by positivity)]
        nlinarith⟩
    · exact ⟨by linarith, by linarith⟩
    · apply div_le_div_of_nonneg_left hpi.le (by norm_num)
      nlinarith
  have hcheck : ∀ (r : ℝ) (c : ℕ), 0 < r → r < Real.cos (Real.pi / 6) →
      (r : ℂ) * vertex 60 c ∈ gonInterior (30 * k) ∧ (r : ℂ) * vertex 60 c ≠ 0 := by
    intro r c hrpos hrlt
    constructor
    · apply ball_subset_gonInterior (30 * k) (by omega)
      rw [Metric.mem_ball, dist_zero_right, norm_mul, vertex_norm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hrpos.le]
      push_cast; linarith
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne') (vertex_ne_zero 60 c)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact hcheck rOrbit1 13 hr0 (by linarith)
  · exact hcheck rOrbit2 11 (by linarith) (by linarith)
  · exact hcheck rOrbit3 6 (by linarith) (by linarith)
  · exact hcheck rOrbit4 9 (by linarith) (by linarith)
  · exact hcheck rOrbit5 7 (by linarith) (by linarith)

/-- Rotated orbit finset of size `30 * k`. -/
noncomputable def orbitFinset (k : ℕ) (p : ℂ) : Finset ℂ :=
  (Finset.range (30 * k)).image (fun s => vertex (30 * k) s * p)

lemma orbitFinset_card (k : ℕ) (_hk : 0 < k) (p : ℂ) (hp : p ≠ 0) :
    (orbitFinset k p).card = 30 * k := by
  unfold orbitFinset
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hveq : vertex (30 * k) a = vertex (30 * k) b := mul_right_cancel₀ hp hab
    exact (vertex_eq_iff (30 * k) a b ha hb).mp hveq

lemma orbitFinset_mem_props (k : ℕ) (hk : 0 < k) (p : ℂ)
    (hpn : ‖p‖ < Real.cos (Real.pi / (30 * k : ℝ))) (hp0 : p ≠ 0) (m : ℕ)
    (hdiag : m ≤ numDiagonalsThrough (30 * k) p) :
    ∀ q ∈ orbitFinset k p,
      q ∈ gonInterior (30 * k) ∧ q ≠ 0 ∧ m ≤ numDiagonalsThrough (30 * k) q := by
  intro q hq
  unfold orbitFinset at hq
  rw [Finset.mem_image] at hq
  rcases hq with ⟨s, _, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · apply ball_subset_gonInterior (30 * k) (by omega)
    rw [Metric.mem_ball, dist_zero_right, norm_mul, vertex_norm, one_mul]
    push_cast; exact hpn
  · exact mul_ne_zero (vertex_ne_zero (30 * k) s) hp0
  · exact le_trans hdiag (rotate_numDiagonalsThrough (30 * k) s (by omega) p)

lemma orbitFinset_disjoint_of_norm_ne (k : ℕ) (p1 p2 : ℂ) (hne : ‖p1‖ ≠ ‖p2‖) :
    Disjoint (orbitFinset k p1) (orbitFinset k p2) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  unfold orbitFinset at h1 h2
  rw [Finset.mem_image] at h1 h2
  rcases h1 with ⟨s1, _, rfl⟩
  rcases h2 with ⟨s2, _, h⟩
  have := congr_arg norm h
  simp only [norm_mul, vertex_norm, one_mul] at this
  exact hne this.symm

lemma pOrbit_norm_eq :
    ‖pOrbit1‖ = rOrbit1 ∧ ‖pOrbit2‖ = rOrbit2 ∧ ‖pOrbit3‖ = rOrbit3 ∧
    ‖pOrbit4‖ = rOrbit4 ∧ ‖pOrbit5‖ = rOrbit5 := by
  have ⟨hr0, hr12, hr23, hr34, hr45, _⟩ := rOrbit_pos_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [pOrbit1, pOrbit2, pOrbit3, pOrbit4, pOrbit5,
      norm_mul, vertex_norm, mul_one, Complex.norm_real] <;>
    exact Real.norm_of_nonneg (by linarith)

/-- Exact union of all 5 orbits in the `30 * k`-gon (`150 * k` distinct points). -/
noncomputable def fiveOrbits (k : ℕ) : Finset ℂ :=
  orbitFinset k pOrbit1 ∪ orbitFinset k pOrbit2 ∪ orbitFinset k pOrbit3 ∪
  orbitFinset k pOrbit4 ∪ orbitFinset k pOrbit5

lemma pOrbit_norm_lt_cos (k : ℕ) (hk : 0 < k) :
    ‖pOrbit1‖ < Real.cos (Real.pi / (30 * k : ℝ)) ∧
    ‖pOrbit2‖ < Real.cos (Real.pi / (30 * k : ℝ)) ∧
    ‖pOrbit3‖ < Real.cos (Real.pi / (30 * k : ℝ)) ∧
    ‖pOrbit4‖ < Real.cos (Real.pi / (30 * k : ℝ)) ∧
    ‖pOrbit5‖ < Real.cos (Real.pi / (30 * k : ℝ)) := by
  have ⟨hr0, hr12, hr23, hr34, hr45, hr5⟩ := rOrbit_pos_lt_one
  have ⟨hn1, hn2, hn3, hn4, hn5⟩ := pOrbit_norm_eq
  have hcos_le : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / (30 * k : ℝ)) := by
    have hpi := Real.pi_pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
    · exact ⟨by linarith, by linarith⟩
    · apply div_le_div_of_nonneg_left hpi.le (by norm_num); nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma fiveOrbits_card (k : ℕ) (hk : 0 < k) :
    (fiveOrbits k).card = 5 * (30 * k) := by
  have ⟨hr0, hr12, hr23, hr34, hr45, _⟩ := rOrbit_pos_lt_one
  have ⟨hn1, hn2, hn3, hn4, hn5⟩ := pOrbit_norm_eq
  have hpne : pOrbit1 ≠ 0 ∧ pOrbit2 ≠ 0 ∧ pOrbit3 ≠ 0 ∧ pOrbit4 ≠ 0 ∧ pOrbit5 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> have := congr_arg norm h <;> simp only [norm_zero] at this <;> linarith
  have hc1 := orbitFinset_card k hk pOrbit1 hpne.1
  have hc2 := orbitFinset_card k hk pOrbit2 hpne.2.1
  have hc3 := orbitFinset_card k hk pOrbit3 hpne.2.2.1
  have hc4 := orbitFinset_card k hk pOrbit4 hpne.2.2.2.1
  have hc5 := orbitFinset_card k hk pOrbit5 hpne.2.2.2.2
  have hd : ∀ (a b : ℂ), ‖a‖ ≠ ‖b‖ → Disjoint (orbitFinset k a) (orbitFinset k b) :=
    fun a b h => orbitFinset_disjoint_of_norm_ne k a b h
  have hd12 := hd pOrbit1 pOrbit2 (by linarith)
  have hd13 := hd pOrbit1 pOrbit3 (by linarith)
  have hd14 := hd pOrbit1 pOrbit4 (by linarith)
  have hd15 := hd pOrbit1 pOrbit5 (by linarith)
  have hd23 := hd pOrbit2 pOrbit3 (by linarith)
  have hd24 := hd pOrbit2 pOrbit4 (by linarith)
  have hd25 := hd pOrbit2 pOrbit5 (by linarith)
  have hd34 := hd pOrbit3 pOrbit4 (by linarith)
  have hd35 := hd pOrbit3 pOrbit5 (by linarith)
  have hd45 := hd pOrbit4 pOrbit5 (by linarith)
  unfold fiveOrbits
  rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hd15, hd25, hd35, hd45]),
      Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hd14, hd24, hd34]),
      Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hd13, hd23]),
      Finset.card_union_of_disjoint hd12,
      hc1, hc2, hc3, hc4, hc5]
  ring

end OMA.A101364.PR
namespace OMA.A101364.PR.Cross
open Classical
noncomputable section
variable {K : Type} [Field K] [CharZero K]
variable {a b c d l t u v w z : K} {S : Finset K}

/- 设 p 是非零内点，u = p / conj p，l = 1 - 1/‖p‖²。用 t = xy/u 标记
端点为 x,y 的弦，则 x+y = p(1+t)，xy = p²(1-l)t。固定 p 后，t 唯一确定无序端点对。

对于 2m 边形且 m 为奇数，取 σ(x) = x^(m+2)。按两个端点的 m 次幂分三组。
取 a = σ(p)/p²，b = a u²/σ(u)，c = σ(a)a²，d = σ(b)b²。
第一次与第二次施加 σ，正正组满足 F=G=0，负负组将 a,b,c,d 同时变号。
混合组满足 H=J=0。公共根数先给出三组各自的界 2,2,4。 -/
def F (l a b t : K) := (1-a)+2*l*t+(1-b)*t^2
def G (l a b c d t : K) := (a+b*t^2)^2-2*(1-l)^2*t^2-c-d*t^4
def H (l a b t : K) :=
  1-a^2+4*l*t+(8*l-2+2*a*b)*t^2+4*l*t^3+(1-b^2)*t^4
def J (l a b c d t : K) := a-c+2*l*a*t+(a-b)*t^2-2*l*b*t^3+(d-b)*t^4
def L (l a b : K) := 4*l^2-2*(1-a)*(1-b)
def E (l a b : K) := 2*a*b-2*(1-l)^2
def C (l a b : K) := a^2*L l a b+E l a b*(1-a)^2

def Q (a b c d e t : K) := a+b*t+c*t^2+d*t^3+e*t^4

omit [Field K] [CharZero K] in
lemma takeOne (h : k+1 ≤ S.card) : ∃ x ∈ S, k ≤ (S.erase x).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact ⟨x,hx,by rw [Finset.card_erase_of_mem hx]; omega⟩

lemma twoR (h : 2 ≤ S.card) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨x,hx,hm⟩ := takeOne h
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hm
  exact ⟨x,hx,y,(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1.symm⟩

lemma quadZero (h : 3 ≤ S.card) (f : ∀ t ∈ S, a+b*t+c*t^2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨x,hx,hm⟩ := takeOne h
  have g : ∀ t ∈ S.erase x, b+c*(t+x)=0 := by
    intro t ht
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    apply (mul_eq_zero.mp (_ : (t-x)*(b+c*(t+x))=0)).resolve_left (sub_ne_zero.mpr hne)
    linear_combination f t ht - f x hx
  obtain ⟨y,hy,z,hz,hn⟩ := twoR hm
  have hc : c=0 := by
    apply (mul_eq_zero.mp (_ : (y-z)*c=0)).resolve_left (sub_ne_zero.mpr hn)
    linear_combination g y hy - g z hz
  subst c
  have hb : b=0 := by simpa using g y hy
  subst b
  exact ⟨by simpa using f x hx,rfl,rfl⟩

lemma subQ {e : K} {x : K} (hx : x ∈ S) (f : ∀ t ∈ S, Q a b c d e t=0) :
    ∀ t ∈ S.erase x, Q (b+c*x+d*x^2+e*x^3) (c+d*x+e*x^2) (d+e*x) e 0 t=0 := by
  intro t ht
  obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
  apply (mul_eq_zero.mp (_ : (t-x)*_=0)).resolve_left (sub_ne_zero.mpr hne)
  unfold Q at *
  linear_combination f t ht - f x hx

lemma cubicZero (h : 4 ≤ S.card) (f : ∀ t ∈ S, Q a b c d 0 t=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  obtain ⟨x,hx,hm⟩ := takeOne h
  have e := subQ hx f
  simp only [Q,zero_mul,add_zero] at e
  obtain ⟨h1,h2,h3⟩ := quadZero hm e
  subst d
  simp at h2; subst c
  simp at h1; subst b
  exact ⟨by simpa [Q] using f x hx,rfl,rfl,rfl⟩

lemma quarticZero {e : K} (h : 5 ≤ S.card) (f : ∀ t ∈ S, Q a b c d e t=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  obtain ⟨x,hx,hm⟩ := takeOne h
  obtain ⟨h1,h2,h3,h4⟩ := cubicZero hm (subQ hx f)
  subst e
  exact ⟨(cubicZero (by omega) f).1,(cubicZero (by omega) f).2.1,
    (cubicZero (by omega) f).2.2.1,(cubicZero (by omega) f).2.2.2,rfl⟩

lemma quarticProd {e : K} (h : 4 ≤ S.card) (f : ∀ t ∈ S, Q a b c d e t=0) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, a=e*(x*y*z*w) := by
  obtain ⟨x,hx,h1⟩ := takeOne h
  obtain ⟨y,hy,h2⟩ := takeOne h1
  obtain ⟨z,hz,w,hw,hn⟩ := twoR h2
  have fy := subQ hx f
  have fz := subQ hy fy
  have h3 := fz z hz
  have h4 := fz w hw
  refine ⟨x,hx,y,Finset.mem_of_mem_erase hy,z,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
    w,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),?_⟩
  have hf := f x hx
  have hg := fy y hy
  simp only [Q,zero_mul,add_zero] at h3 h4 hf hg
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)

  linear_combination (z-w)*hf - x*(z-w)*hg + x*y*(z*h4-w*h3)

/- 若正正组有两个不同的根，则由根和与根积可从 G 消去 c,d，得到 PairEq。
当负负组也有两个根时，U 同时约束两组。pairAxis 再对约束施加 σ，得到 a=±b。 -/
def U (l a b : K) := C l a b * L l (-a) (-b) + C l (-a) (-b) * L l a b

structure Reg (l : K) : Prop where
  h0 : l ≠ 0
  h1 : l-1 ≠ 0
  h2 : 2*l-1 ≠ 0
  h3 : 3*l-2 ≠ 0
  h4 : l^3+3*l^2+l-3 ≠ 0

structure PairEq (l a b c d : K) : Prop where
  ha : a-1 ≠ 0
  hb : b-1 ≠ 0
  hL : L l a b ≠ 0
  hc : c * L l a b = C l a b
  hd : d * L l a b = C l b a

lemma fSmall (hl : l≠0) (hf : ∀ t ∈ S, F l a b t=0) : S.card ≤ 2 := by
  by_contra! h
  have h2 := (quadZero (a:=1-a) (b:=2*l) (c:=1-b) h hf).2.1
  exact mul_ne_zero (by norm_num) hl h2

lemma hSmall (hl : l≠0) (hf : ∀ t ∈ S, H l a b t=0) : S.card ≤ 4 := by
  by_contra! h
  have h2 := (quarticZero (a:=1-a^2) (b:=4*l) (c:=8*l-2+2*a*b)
    (d:=4*l) (e:=1-b^2) h hf).2.1
  exact mul_ne_zero (by norm_num) hl h2

lemma fProd (hl : l≠0) (hs : 2 ≤ S.card)
    (hf : ∀ t ∈ S, F l a b t=0) :
    ∃ x ∈ S, ∃ y ∈ S, x≠y ∧ (1-b)*(x+y) = -2*l ∧ (1-b)*(x*y) = 1-a := by
  obtain ⟨x,hx,y,hy,hn⟩ := twoR hs
  refine ⟨x,hx,y,hy,hn,?_,?_⟩
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    unfold F at hf
    linear_combination hf x hx - hf y hy
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    unfold F at hf
    linear_combination y*hf x hx - x*hf y hy

set_option maxHeartbeats 800000 in
lemma pairEq (hl : l≠0) (he : E l a b≠0) (hs : 2 ≤ S.card) (hn : ∀ t ∈ S, t≠0)
    (hf : ∀ t ∈ S, F l a b t=0) (hg : ∀ t ∈ S, G l a b c d t=0) :
    PairEq l a b c d := by
  obtain ⟨x,hx,y,hy,hne,hu,hv⟩ := fProd hl hs hf
  have hb : b-1≠0 := by intro h; apply mul_ne_zero (show (-2:K)≠0 by norm_num) hl; linear_combination -hu - (x+y)*h
  have hb' : 1-b≠0 := by intro h; apply hb; linear_combination -h
  have ha : a-1≠0 := by
    intro h
    apply mul_ne_zero hb' (mul_ne_zero (hn x hx) (hn y hy))
    linear_combination hv - h
  have hxy : x^2-y^2≠0 := by
    rw [sq_sub_sq]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hne)
    intro h
    exact mul_ne_zero (show (-2:K)≠0 by norm_num) hl (by rw [← hu,h,mul_zero])
  have e1 : (d-b^2)*(x^2+y^2)=E l a b := by
    apply mul_left_cancel₀ hxy
    unfold E; unfold G at hg
    linear_combination hg y hy - hg x hx
  have e2 : (c-a^2)*(x^2+y^2)=E l a b*(x*y)^2 := by
    apply mul_left_cancel₀ hxy
    unfold E; unfold G at hg
    linear_combination y^4*hg x hx - x^4*hg y hy
  have e3 : L l a b = (1-b)^2*(x^2+y^2) := by
    unfold L
    linear_combination (2*l-(1-b)*(x+y))*hu + 2*(1-b)*hv
  have hnL : L l a b ≠ 0 := by
    rw [e3]
    exact mul_ne_zero (pow_ne_zero _ hb') (right_ne_zero_of_mul (e1 ▸ he : (d-b^2)*(x^2+y^2)≠0))
  refine ⟨ha,hb,hnL,?_,?_⟩
  · unfold C
    rw [e3,← hv]
    linear_combination (1-b)^2*e2
  · have lb : L l b a = L l a b := by unfold L; ring
    have eb : E l b a = E l a b := by unfold E; ring
    unfold C
    rw [lb,eb,e3]
    linear_combination (1-b)^2*e1

lemma U_zero (h : PairEq l a b c d) (k : PairEq l (-a) (-b) (-c) (-d)) :
    U l a b = 0 ∧ U l b a = 0 := by
  have lb : ∀ a b : K, L l b a = L l a b := by intros; unfold L; ring
  unfold U
  constructor
  · rw [← h.hc, ← k.hc]; ring
  · rw [← h.hd, ← k.hd, lb a b, lb (-a) (-b)]; ring

lemma dichotomy (he : E l a b ≠ 0) (h : U l a b = 0) (k : U l b a = 0) :
    a=b ∨ b= -a ∨ a*b+2*l^2-1=0 := by
  have eq : b^2*U l a b - a^2*U l b a =
      -4*(a-b)*(a+b)*(a*b+2*l^2-1)*E l a b := by
    unfold U C L E
    grind only
  rw [h,k,mul_zero,mul_zero,sub_zero] at eq
  have q := (mul_eq_zero.mp eq.symm).resolve_right he
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_neg_eq] at q
  rcases q with ((q|q)|q)|q
  · norm_num at q
  · exact Or.inl q
  · exact Or.inr (Or.inl q.symm)
  · exact Or.inr (Or.inr (sub_eq_zero.mpr q))

structure Step (σ : K →+* K) (l a b c d : K) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  he : E l a b ≠ 0
  sl : (σ l)*(a*b)=a*b-(1-l)^2
  sa : σ a*a^2=c
  sb : σ b*b^2=d

variable {σ : K →+* K}
lemma stepNeg (s : Step σ l a b c d) : Step σ l (-a) (-b) (-c) (-d) := by
  refine ⟨neg_ne_zero.mpr s.ha, neg_ne_zero.mpr s.hb, ?_, ?_, ?_, ?_⟩
  · simpa [E] using s.he
  · simpa using s.sl
  · simp [s.sa]
  · simp [s.sb]

set_option maxHeartbeats 2000000 in
lemma pairAxis (r : Reg l) (s : Step σ l a b c d)
    (h : PairEq l a b c d) (k : PairEq l (-a) (-b) (-c) (-d)) :
    a=b ∨ b= -a := by
  obtain ⟨p,q⟩ := U_zero h k
  rcases dichotomy s.he p q with he|he|hy
  · exact .inl he
  · exact .inr he
  by_cases he : a=b
  · exact .inl he
  by_cases hn : b= -a
  · exact .inr hn
  have e : σ (a*b+2*l^2-1)=0 := by rw [hy,map_zero]
  simp only [map_sub,map_add,map_mul,map_ofNat,map_pow,map_one] at e
  have e1 : c*d-((a*b)^2-2*(a*b-(1-l)^2)^2)=0 := by
    rw [← s.sl,← s.sa,← s.sb]
    linear_combination (a*b)^2*e
  let X := 4*(l-1)*(l^3+3*l^2-l-1)
  let Y := 1-2*l^2
  let Z := 5*l^4+2*l^3-8*l^2+2
  have hx : (a+b)^2-X=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (8:K)≠0 by norm_num) (pow_ne_zero 2 s.ha))
    unfold X
    unfold U C L E at p
    linear_combination -p + 8*(a^2*(a*b-2*l^2-4*l+7)-
      (a^3*b-a^2*l^2-2*a^2*l+3*a^2-a*b+l^2-2*l+1))*hy
  have hy' : a*b-Y=0 := by unfold Y; linear_combination hy
  have e2 : C l a b*C l b a - L l a b ^2*((a*b)^2-2*(a*b-(1-l)^2)^2)=0 := by
    rw [← h.hc,← h.hd]
    linear_combination (L l a b)^2*e1
  have hz : Z-Y*(a+b)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (show (32:K)≠0 by norm_num) r.h0) r.h1) r.h2) r.h3)
    let x := a+b
    let y := a*b
    have key : C l a b*C l b a - L l a b ^2*((a*b)^2-2*(a*b-(1-l)^2)^2) =
        32*l*(l-1)*(2*l-1)*(3*l-2)*(Z-Y*(a+b))+
        4*(-l^2+2*l+y-1)*(-l^2+6*l+x-4)*((a+b)^2-X)-
        4*(114*l^6-184*l^5+46*l^4*x-43*l^4*y-73*l^4-88*l^3*x+52*l^3*y+252*l^3-
        16*l^2*x*y+36*l^2*x+10*l^2*y^2+10*l^2*y-92*l^2+16*l*x*y+16*l*x-
        8*l*y^2-20*l*y-36*l+2*x*y^2-10*x-y^3-3*y^2+y+19)*(a*b-Y) := by
      clear * - a b l x y X Y Z
      unfold x y X Y Z C L E
      grind only
    rw [e2,hx,hy',mul_zero,mul_zero,add_zero,sub_zero] at key
    rw [mul_zero]; exact key.symm
  exfalso
  apply mul_ne_zero (pow_ne_zero 6 r.h0) (pow_ne_zero 2 r.h3)
  have eq : l^6*(3*l-2)^2=Z^2-X*Y^2 := by unfold X Y Z; ring
  rw [eq,sub_eq_zero.mp hz,← sub_eq_zero.mp hx]
  ring
variable {x y p q : K} {m j : ℕ}

def Chord (m : ℕ) (p u t : K) : Prop :=
  ∃ x y : K, x^(2*m)=1 ∧ y^(2*m)=1 ∧ x+y=p*(1+t) ∧ x*y=u*t

def Cloud (m : ℕ) (p u : K) (S : Finset K) := ∀ t ∈ S, Chord m p u t

lemma twist [Algebra ℚ K] [Normal ℚ K] [IsAlgClosed K]
    {n i : ℕ} (hn : 0<n) (hi : i.Coprime n) :
    ∃ σ : K →+* K, ∀ x : K, x^n=1 → σ x = x^i := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (n:K) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have ir := Polynomial.cyclotomic.irreducible_rat hn
  have conj : IsConjRoot ℚ (z^i) z :=
    ((hz.pow_of_coprime i hi).minpoly_eq_cyclotomic_of_irreducible ir).symm.trans
      (hz.minpoly_eq_cyclotomic_of_irreducible ir)
  obtain ⟨σ,hs⟩ := conj.exists_algEquiv
  refine ⟨σ.toAlgHom.toRingHom, fun x hx => ?_⟩
  obtain ⟨k,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  change σ (z^k) = _
  rw [map_pow,hs,← pow_mul,mul_comm,pow_mul]

lemma signs (hx : x^(2*m)=1) : x^m=1 ∨ x^m= -1 := by
  rw [mul_comm,pow_mul] at hx
  exact sq_eq_one_iff.mp hx

lemma rnz (hm : 0 < m) (hx : x^(2*m)=1) : x≠0 := by
  intro e
  rw [e, zero_pow (by omega : 2*m≠0)] at hx
  exact zero_ne_one hx

lemma Chord.nz (hm : 0 < m) (h : Chord m p u t) : t≠0 := by
  obtain ⟨x,y,hx,hy,_,he⟩ := h
  intro e
  exact mul_ne_zero (rnz hm hx) (rnz hm hy) (by rw [he,e,mul_zero])

structure Params (σ : K →+* K) (p u l a b c d : K) : Prop where
  hp : p≠0
  hu : u≠0
  hl : p^2*(1-l)=u
  ha : σ p=a*p^2
  hb : σ u*b=a*u^2
  s : Step σ l a b c d

lemma params (σ : K →+* K) (r : Reg l) (hp : p≠0) (hu : u≠0) (hl : p^2*(1-l)=u) :
    ∃ a b c d, Params σ p u l a b c d := by
  let a := σ p / p^2
  let b := a*u^2 / σ u
  have ha : a ≠ 0 := div_ne_zero ((map_ne_zero σ).mpr hp) (pow_ne_zero _ hp)
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hu)) ((map_ne_zero σ).mpr hu)
  have h1 : σ p=a*p^2 := (div_mul_cancel₀ _ (pow_ne_zero _ hp)).symm
  have h2 : σ u*b=a*u^2 := mul_div_cancel₀ _ ((map_ne_zero σ).mpr hu)
  have e := congrArg σ hl
  rw [map_mul,map_pow,map_sub,map_one,h1] at e
  have es : σ l*(a*b)=a*b-(1-l)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 4 hp))
    linear_combination -b*e - h2 + a*(u+p^2*(1-l))*hl
  refine ⟨a,b,σ a*a^2,σ b*b^2,hp,hu,hl,h1,h2,ha,hb,?_,es,rfl,rfl⟩
  unfold E
  intro h
  apply mul_ne_zero (mul_ne_zero (show (2:K)≠0 by norm_num) ((map_ne_zero σ).mpr r.h0)) (mul_ne_zero ha hb)
  linear_combination 2*es + h

lemma Params.neg (P : Params σ p u l a b c d) : Params σ (-p) u l (-a) (-b) (-c) (-d) := by
  refine ⟨neg_ne_zero.mpr P.hp,P.hu,by simpa using P.hl,?_,?_,stepNeg P.s⟩
  · rw [map_neg,P.ha,neg_sq,neg_mul]
  · rw [mul_neg,P.hb,neg_mul]

lemma Params.fst (P : Params σ p u l a b c d) (ht : a*σ t = z*b*t^2)
    (h : x+y=p*(1+t)) :
    σ x + σ y = p^2*(a+z*b*t^2) := by
  rw [← map_add,h,map_mul,map_add,map_one,P.ha]
  linear_combination p^2*ht

lemma Params.snd (P : Params σ p u l a b c d) (ht : a*σ t = z*b*t^2) (hz : z^2=1)
    (hs : x+y=p*(1+t)) :
    σ (σ x) + σ (σ y) = p^4*(c+σ z*d*t^4) := by
  rw [← map_add,P.fst ht hs,map_mul,map_pow,map_add,map_mul,map_mul,map_pow,P.ha,
    ← P.s.sa,← P.s.sb]
  linear_combination p^4*σ z*σ b*((a*σ t+z*b*t^2)*ht+(b*t^2)^2*hz)

lemma Params.prod (P : Params σ p u l a b c d) (he : x*y=u*t)
    (hx : σ x * σ y=z*(x*y)^2) : a*σ t=z*b*t^2 := by
  have e : σ u * σ t = z*(u*t)^2 := by rw [← map_mul,← he,← hx,map_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 P.hu)
  linear_combination b*e - σ t*P.hb

lemma Params.sq (P : Params σ p u l a b c d) (hs : x+y=p*(1+t)) (he : x*y=u*t) :
    x^2+y^2=p^2*(1+2*l*t+t^2) := by
  linear_combination (x+y+p*(1+t))*hs - 2*he + 2*t*P.hl

lemma same (P : Params σ p u l a b c d) (hs : x+y=p*(1+t)) (he : x*y=u*t)
    (hx : σ x=x^2) (hy : σ y=y^2) : F l a b t=0 ∧ G l a b c d t=0 := by
  have ht := P.prod (z:=1) he (by rw [hx,hy,mul_pow,one_mul])
  have f := P.fst ht hs
  have g := P.snd ht (one_pow 2) hs
  rw [hx,hy,one_mul] at f
  rw [hx,hy,map_pow,map_pow,hx,hy,map_one,one_mul] at g
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 P.hp)
    unfold F
    linear_combination f - P.sq hs he
  · apply mul_left_cancel₀ (pow_ne_zero 4 P.hp)
    unfold G
    linear_combination g - (x^2+y^2+p^2*(a+b*t^2))*f + 2*(x*y+p^2*(1-l)*t)*(he-t*P.hl)

set_option maxHeartbeats 600000 in
lemma mixed (P : Params σ p u l a b c d) (hs : x+y=p*(1+t)) (he : x*y=u*t)
    (hx : σ x=x^2) (hy : σ y= -(y^2)) : H l a b t=0 ∧ J l a b c d t=0 := by
  have ht := P.prod (z:= -1) he (by rw [hx,hy,mul_pow,neg_one_mul,mul_neg])
  have f := P.fst ht hs
  have g := P.snd ht (by norm_num) hs
  rw [hx,hy,neg_one_mul] at f
  rw [hx,hy,map_neg,map_pow,map_pow,hx,hy,map_neg,map_one,neg_one_mul] at g
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 4 P.hp)
    unfold H
    linear_combination -(x^2+y^2+p^2*(1+2*l*t+t^2))*P.sq hs he +
      (x^2-y^2+p^2*(a-b*t^2))*f + 4*(x*y+p^2*(1-l)*t)*(he-t*P.hl)
  · apply mul_left_cancel₀ (pow_ne_zero 4 P.hp)
    unfold J
    linear_combination g - (x^2+y^2)*f - p^2*(a-b*t^2)*P.sq hs he

/- 以下三个多项式分别控制 a=b 的情形和 a=-b 的两种情形。
消元时保留各个非零因子，最后在实数上只需要计数负根。 -/
def P1 (l : K) := l^2+l-1
def P2 (l : K) := l^4+3*l^3-l^2-3*l+1
def P3 (l : K) := l^4+4*l^3-4*l^2-l+1

lemma plusCard (hl : l≠0) (hh : ∀ t ∈ S, H l a a t=0) : S.card ≤ 3 := by
  have f : ∀ t ∈ S.erase (-1), (1-a^2)+(2*a^2+4*l-2)*t+(1-a^2)*t^2=0 := by
    intro t ht
    obtain ⟨ht,hm⟩ := Finset.mem_erase.mp ht
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ht))
    unfold H at hh
    linear_combination hh t hm
  by_contra! h
  have q : 3 ≤ (S.erase (-1)).card := by
    by_cases hn : (-1:K) ∈ S
    · rw [Finset.card_erase_of_mem hn]; omega
    · rw [Finset.erase_eq_of_notMem hn]; omega
  obtain ⟨e,g,_⟩ := quadZero q f
  exact mul_ne_zero (show (4:K)≠0 by norm_num) hl (by linear_combination g + 2*e)

set_option maxHeartbeats 1200000 in
lemma plusAxis (r : Reg l) (s : Step σ l a a c d) (h : PairEq l a a c d)
    (hu : u≠0) (fu : F l (-a) (-a) u = 0) (gu : G l (-a) (-a) (-c) (-d) u=0)
    (ht : t≠0) (hn : t≠ -1) (ht' : H l a a t=0) (jt : J l a a c d t=0) :
    P1 l=0 := by
  have hd : d=c := s.sb.symm.trans s.sa
  subst d
  have e : C l (-a) (-a) + c*L l (-a) (-a)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    unfold C L E F G at *
    linear_combination (1+a)^2*gu - (a^2+c)*((1+a)*(1+u^2)-2*l*u)*fu
  have hU : U l a a=0 := by
    unfold U
    rw [← h.hc]
    linear_combination L l a a*e
  have hq : (1-a^2)*(1+t^2)+(2*a^2+4*l-2)*t=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hn))
    unfold H at ht'
    linear_combination ht'
  have ht1 : 1-t^2≠0 := by
    rw [← one_pow 2 (M:=K),sq_sub_sq]
    refine mul_ne_zero (by intro e; apply hn; linear_combination e) ?_
    intro e
    have : t=1 := (sub_eq_zero.mp e).symm
    subst t
    exact mul_ne_zero (show (4:K)≠0 by norm_num) r.h0 (by linear_combination hq)
  have jq : (a-c)*(1+t^2)+2*l*a*t=0 := by
    apply mul_left_cancel₀ ht1
    unfold J at jt
    linear_combination jt
  have hc := h.hc
  have hprod : 4*(a-1)^2*(a-l+1)*(a+2*l-1)*(a*l+a+l-1)=0 := by
    apply mul_left_cancel₀ ht
    unfold C L E at hc
    linear_combination (norm := ring1)
      -(a-c)*(4*l^2-2*(1-a)*(1-a))*hq + (1-a^2)*(4*l^2-2*(1-a)*(1-a))*jq -
      (2*a^2+4*l-2)*t*hc
  have he : a-l+1≠0 := by
    intro e
    apply s.he
    unfold E
    linear_combination 2*(a+l-1)*e
  have hh := (mul_eq_zero.mp hprod)
  have hr : 64*l^2*(l-1)^2≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ r.h0)) (pow_ne_zero _ r.h1)
  apply mul_left_cancel₀ hr
  unfold U C L E at hU
  unfold P1
  rcases hh with e|e
  · have e' := (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.ha)) he)
    linear_combination -hU - 8*(a-2*l+1)*(a^2*l^2+2*a^2*l-a^2+2*l^4-5*l^2+2*l+1)*e'
  · linear_combination -(l+1)^4*hU - 8*(a*l+a-l+1)*
      (a^2*l^4+4*a^2*l^3+4*a^2*l^2-a^2-2*l^6-8*l^5-3*l^4+4*l^3-4*l^2+4*l+1)*e

set_option maxHeartbeats 1200000 in
lemma minusAxis (r : Reg l) (s : Step σ l a (-a) c d)
    (h : PairEq l a (-a) c d) (hu : U l a (-a)=0)
    (ht : t≠0) (ht' : H l a (-a) t=0) (jt : J l a (-a) c d t=0) :
    P2 l=0 := by
  have hd : d= -c := by rw [← s.sb, ← s.sa]; simp
  subst d
  have he : a^2*(l+3)-l+1=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:K)≠0 by norm_num) r.h1) h.hL)
    unfold U C L E at *
    linear_combination hu
  have hc : (l+1)*c=a*(l-1) := by
    apply mul_left_cancel₀ h.hL
    have hp := h.hc
    unfold C L E at *
    linear_combination (l+1)*hp + 2*(a+l^2-1)*he
  let m := (1+t^2)/t
  have hm : m*t=1+t^2 := div_mul_cancel₀ _ ht
  have f : m^2+(l^2+3*l)*m+2*l^2+5*l-3=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4:K)≠0 by norm_num) (pow_ne_zero 2 ht))
    unfold H at ht'
    linear_combination (l+3)*ht' + (1+t^2)^2*he + 4*(m*t+1+t^2+(l^2+3*l)*t)*hm
  have g : m^2+(l^2+l)*m+l-1=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (2:K)≠0 by norm_num) s.ha) (pow_ne_zero 2 ht))
    unfold J at jt
    linear_combination (l+1)*jt + (1+t^4)*hc + 2*a*(m*t+1+t^2+(l^2+l)*t)*hm
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K)≠0 by norm_num) r.h1)
  unfold P2
  linear_combination (l^3+l*m-2*l+1)*f - (l^3+2*l^2+l*m-2*l+1)*g
set_option maxHeartbeats 1400000 in
lemma forceP3 (ha : 1-a^2≠0)
    (hl : l=(a^2+3)/4) (hc : c=a*(a^2+1)/2) (hd' : d= -(a*(a^2+1)/2))
    (ft : F l a (-a) t=0) (gt : G l a (-a) c d t=0) : P3 l=0 := by
  have hn : a-1≠0 := by intro e; apply ha; linear_combination -(a+1)*e
  have hp : a+1≠0 := by intro e; apply ha; linear_combination -(a-1)*e
  subst c d l
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (show (4:K)≠0 by norm_num)
    (pow_ne_zero 2 hn)) hp) (show (256:K)≠0 by norm_num))
  unfold P3; unfold F at ft; unfold G at gt
  linear_combination (2*(-a^10*t + 4*a^9*t^3 - 2*a^9 + 8*a^8*t^3 + 8*a^8*t^2 - 31*a^8*t - 6*a^8 + 72*a^7*t^3 + 8*a^7*t^2 + 32*a^7*t - 48*a^7 + 136*a^6*t^3 + 40*a^6*t^2 - 250*a^6*t + 16*a^6 + 240*a^5*t^3 - 24*a^5*t^2 + 64*a^5*t - 292*a^5 + 344*a^4*t^3 - 104*a^4*t^2 - 558*a^4*t + 372*a^4 + 184*a^3*t^3 + 24*a^3*t^2 - 96*a^3*t - 160*a^3 + 24*a^2*t^3 + 56*a^2*t^2 - 181*a^2*t + 128*a^2 + 12*a*t^3 - 8*a*t^2 - 10*a - 3*t + 2))*ft + (8*(-a^8 - 2*a^7*t - 2*a^6*t - 24*a^6 - 34*a^5*t - 34*a^4*t - 114*a^4 - 86*a^3*t + 32*a^3 - 86*a^2*t - 112*a^2 - 6*a*t - 32*a - 6*t - 5))*gt

set_option maxHeartbeats 1600000 in
lemma fourAxis (r : Reg l) (s : Step σ l a b c d)
    (hs : 4 ≤ S.card) (hh : ∀ t ∈ S, H l a b t=0) (hj : ∀ t ∈ S, J l a b c d t=0)
    (ft : F l a b t=0) (gt : G l a b c d t=0) :
    b= -a ∧ 1-a^2≠0 ∧ P3 l=0 := by
  have hf : ∀ u ∈ S, Q (2*(a-c)+b*(1-a^2)) (4*l*(a+b))
      (2*(a-b)+b*(8*l-2+2*a*b)) 0 (2*(d-b)+b*(1-b^2)) u=0 := by
    intro u hu
    unfold Q; unfold J at hj; unfold H at hh
    linear_combination 2*hj u hu + b*hh u hu
  have hs' : 1-b^2≠0 := by
    intro e
    have ff : ∀ u ∈ S, Q (1-a^2) (4*l) (8*l-2+2*a*b) (4*l) 0 u =0 := by
      intro u hu
      unfold Q; unfold H at hh
      linear_combination hh u hu - u^4*e
    exact mul_ne_zero (by norm_num) r.h0 (cubicZero hs ff).2.1
  have ht : ∀ u ∈ S, Q ((1-b^2)*(2*(a-c)+b*(1-a^2))-(2*(d-b)+b*(1-b^2))*(1-a^2))
      ((1-b^2)*(4*l*(a+b))-(2*(d-b)+b*(1-b^2))*(4*l))
      ((1-b^2)*(2*(a-b)+b*(8*l-2+2*a*b))-(2*(d-b)+b*(1-b^2))*(8*l-2+2*a*b))
      (-(2*(d-b)+b*(1-b^2))*(4*l)) 0 u=0 := by
    intro u hu
    unfold Q at *; unfold H at hh
    linear_combination (1-b^2)*hf u hu - (2*(d-b)+b*(1-b^2))*hh u hu
  obtain ⟨h0,h1,h2,h3⟩ := cubicZero hs ht
  have hd := neg_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (mul_ne_zero (by norm_num) r.h0))
  rw [hd,zero_mul,sub_zero] at h1 h2 h0
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hs')).resolve_left
    (mul_ne_zero (by norm_num) r.h0)
  have eb : b= -a := by linear_combination hb
  subst b
  have ha : 1-a^2≠0 := by simpa using hs'
  refine ⟨rfl,ha,?_⟩
  have hl : l=(a^2+3)/4 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (-8:K)≠0 by norm_num) s.ha)
    linear_combination (mul_eq_zero.mp h2).resolve_left hs'
  have hc : c=a*(a^2+1)/2 := by
    linear_combination -((mul_eq_zero.mp h0).resolve_left hs')/2
  have hd' : d= -(a*(a^2+1)/2) := by linear_combination hd/2
  exact forceP3 ha hl hc hd' ft gt

lemma threeSym (r : Reg l) (s : Step σ l a (-a) c d)
    (hs : 3 ≤ S.card) (hn : ∀ u ∈ S, u≠0)
    (hh : ∀ u ∈ S, H l a (-a) u=0) (hj : ∀ u ∈ S, J l a (-a) c d u=0)
    (ft : F l a (-a) t=0) (gt : G l a (-a) c d t=0) : P3 l=0 := by
  have hd : d= -c := by rw [← s.sb,← s.sa]; simp
  subst d
  let z := a-c
  have f : ∀ u ∈ S, 2*l*(a*(1-a^2)-2*z)+
      (2*a*(1-a^2)-z*(8*l-2-2*a^2))*u+2*l*(a*(1-a^2)-2*z)*u^2=0 := by
    intro u hu
    apply mul_left_cancel₀ (hn u hu)
    unfold z; unfold H at hh; unfold J at hj
    linear_combination (1-a^2)*hj u hu - (a-c)*hh u hu
  obtain ⟨h0,h1,_⟩ := quadZero hs f
  have hz := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) r.h0)
  have ha : 1-a^2≠0 := by
    intro e
    have g : ∀ u ∈ S, 4*l+(8*l-2-2*a^2)*u+4*l*u^2=0 := by
      intro u hu
      apply mul_left_cancel₀ (hn u hu)
      unfold H at hh
      linear_combination hh u hu - (1+u^4)*e
    exact mul_ne_zero (by norm_num) r.h0 (quadZero hs g).1
  have hl : l=(a^2+3)/4 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (-4:K)≠0 by norm_num) s.ha) ha)
    linear_combination h1 - (4*l-1-a^2)*hz
  have hc : c=a*(a^2+1)/2 := by unfold z at hz; linear_combination hz/2
  exact forceP3 ha hl hc (congrArg Neg.neg hc) ft gt

/- 混合组有至少三个根时，考虑 H,J 的 Bézout 矩阵。每行视作三次多项式，
都在这三个点消失。因此行向量两两成比例，rankOne 给出所需的六个二阶子式。
mid0 至 mid2 配对消去子式，利用 v=(1+a)(1+b)、z=(1-a)(1-b) 降低次数。
若正正组还有两个根且 a≠b，elim3 会推出 l³+3l²+l-3=0，与 Reg 矛盾。 -/
lemma rowMinor {e f g i : K} (hs : 3 ≤ S.card)
    (r : ∀ t ∈ S, Q a b c d 0 t=0) (s : ∀ t ∈ S, Q e f g i 0 t=0) :
    a*f-b*e=0 ∧ a*g-c*e=0 ∧ a*i-d*e=0 ∧ b*g-c*f=0 ∧ b*i-d*f=0 ∧ c*i-d*g=0 := by
  have h : a*i-d*e=0 ∧ b*i-d*f=0 ∧ c*i-d*g=0 := by
    apply quadZero hs
    intro t ht
    unfold Q at *
    linear_combination i*r t ht - d*s t ht
  obtain ⟨h1,h2,h3⟩ := h
  by_cases hd : d=0
  · subst d
    simp only [Q,zero_mul,add_zero] at r
    obtain ⟨r1,r2,r3⟩ := quadZero hs r
    simp [r1,r2,r3]
  refine ⟨?_,?_,h1,?_,h2,h3⟩
  · apply mul_left_cancel₀ hd
    linear_combination b*h1-a*h2
  · apply mul_left_cancel₀ hd
    linear_combination c*h1-a*h3
  · apply mul_left_cancel₀ hd
    linear_combination c*h2-b*h3

set_option maxHeartbeats 1600000 in
lemma rankOne {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : K} (hs : 3 ≤ S.card) (hn : ∀ t ∈ S, t ≠ 0)
    (f : ∀ t ∈ S, Q x0 x1 x2 x3 x4 t = 0)
    (g : ∀ t ∈ S, Q y0 y1 y2 y3 y4 t = 0) :
    (-x0*y1 + x1*y0)*(-x2*y4 + x4*y2) - (-x0*y3 + x3*y0)*(-x0*y4 + x4*y0)=0 ∧
    (-x0*y1 + x1*y0)*(-x1*y4 - x2*y3 + x3*y2 + x4*y1) - (-x0*y3 + x3*y0)^2=0 ∧
    (-x0*y2 + x2*y0)*(-x1*y4 - x2*y3 + x3*y2 + x4*y1) - (-x0*y3 + x3*y0)*(-x0*y4 - x1*y3 + x3*y1 + x4*y0)=0 ∧
    (-x0*y2 + x2*y0)*(-x3*y4 + x4*y3) - (-x0*y4 + x4*y0)*(-x1*y4 + x4*y1)=0 ∧
    -(-x1*y4 + x4*y1)^2 + (-x3*y4 + x4*y3)*(-x0*y3 - x1*y2 + x2*y1 + x3*y0)=0 ∧
    -(-x1*y4 + x4*y1)*(-x0*y4 - x1*y3 + x3*y1 + x4*y0) + (-x2*y4 + x4*y2)*(-x0*y3 - x1*y2 + x2*y1 + x3*y0)=0 := by
  have r0 : ∀ t ∈ S, Q (-x0*y1 + x1*y0) (-x0*y2 + x2*y0) (-x0*y3 + x3*y0) (-x0*y4 + x4*y0) 0 t = 0 := by
    intro t ht
    apply mul_left_cancel₀ (hn t ht)
    unfold Q at *
    linear_combination y0*f t ht - x0*g t ht
  have r1 : ∀ t ∈ S, Q (-x0*y2 + x2*y0) (-x0*y3 - x1*y2 + x2*y1 + x3*y0) (-x0*y4 - x1*y3 + x3*y1 + x4*y0) (-x1*y4 + x4*y1) 0 t = 0 := by
    intro t ht
    apply mul_left_cancel₀ (hn t ht)
    unfold Q at *
    linear_combination y1*f t ht - x1*g t ht + r0 t ht
  have r2 : ∀ t ∈ S, Q (-x0*y3 + x3*y0) (-x0*y4 - x1*y3 + x3*y1 + x4*y0) (-x1*y4 - x2*y3 + x3*y2 + x4*y1) (-x2*y4 + x4*y2) 0 t = 0 := by
    intro t ht
    apply mul_left_cancel₀ (hn t ht)
    unfold Q at *
    linear_combination y2*f t ht - x2*g t ht + r1 t ht
  have r3 : ∀ t ∈ S, Q (-x0*y4 + x4*y0) (-x1*y4 + x4*y1) (-x2*y4 + x4*y2) (-x3*y4 + x4*y3) 0 t = 0 := by
    intro t ht
    apply mul_left_cancel₀ (hn t ht)
    unfold Q at *
    linear_combination y3*f t ht - x3*g t ht + r2 t ht
  have h := rowMinor hs r0 r2
  have k := rowMinor hs r1 r3
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination h.2.2.1
  · linear_combination h.2.1
  · linear_combination h.2.2.2.1
  · linear_combination k.2.2.1
  · linear_combination k.2.2.2.2.1
  · linear_combination k.2.2.2.1
def M0 (l v z : K) := -2*l^2*v + 8*l^2 + 2*l*v - 8*l + v*z
def M1 (l v z : K) := -16*l^3 + 4*l^2*v - 4*l^2*z + 16*l^2 + 4*l*v + 4*l*z - 16*l + v^2 - 3*v*z - 8*v + 2*z^2 - 4*z + 16
def M2 (l v z : K) := -32*l^4 - 16*l^3*v - 8*l^3*z + 64*l^3 - 2*l^2*v^2 + 2*l^2*v*z + 16*l^2*v - 2*l^2*z^2 + 16*l^2*z - 32*l^2 + 6*l*v*z + 4*l*z^2 - 24*l*z + v^2*z - v*z^2 - 8*v*z + z^3 - 4*z^2 + 16*z
set_option maxHeartbeats 3000000 in
lemma mid0 (l a b : K) :
    ((-(1-a^2)*(2*l*a*L l a b) + (4*l)*(a*L l a b-C l a b))*(-(8*l-2+2*a*b)*(C l b a-b*L l a b) + (1-b^2)*((a-b)*L l a b)) - (-(1-a^2)*(-2*l*b*L l a b) + (4*l)*(a*L l a b-C l a b))*(-(1-a^2)*(C l b a-b*L l a b) + (1-b^2)*(a*L l a b-C l a b))) * ((a - 1)*(b - 1)^2) -
    ((-(1-a^2)*((a-b)*L l a b) + (8*l-2+2*a*b)*(a*L l a b-C l a b))*(-(4*l)*(C l b a-b*L l a b) + (1-b^2)*(-2*l*b*L l a b)) - (-(1-a^2)*(C l b a-b*L l a b) + (1-b^2)*(a*L l a b-C l a b))*(-(4*l)*(C l b a-b*L l a b) + (1-b^2)*(2*l*a*L l a b))) * ((a - 1)^2*(b - 1)) =
    (-16*l*(a - 1)^3*(b - 1)^3) * (a-b) * E l a b * M0 l ((1+a)*(1+b)) ((1-a)*(1-b)) := by
  unfold M0 C L E
  grind only
set_option maxHeartbeats 3000000 in
lemma mid1 (l a b : K) :
    ((-(1-a^2)*(2*l*a*L l a b) + (4*l)*(a*L l a b-C l a b))*(-(4*l)*(C l b a-b*L l a b) - (8*l-2+2*a*b)*(-2*l*b*L l a b) + (4*l)*((a-b)*L l a b) + (1-b^2)*(2*l*a*L l a b)) - (-(1-a^2)*(-2*l*b*L l a b) + (4*l)*(a*L l a b-C l a b))^2) * ((b - 1)^2) -
    (-(-(4*l)*(C l b a-b*L l a b) + (1-b^2)*(2*l*a*L l a b))^2 + (-(4*l)*(C l b a-b*L l a b) + (1-b^2)*(-2*l*b*L l a b))*(-(1-a^2)*(-2*l*b*L l a b) - (4*l)*((a-b)*L l a b) + (8*l-2+2*a*b)*(2*l*a*L l a b) + (4*l)*(a*L l a b-C l a b))) * ((a - 1)^2) =
    (-16*l^2*(a - 1)^2*(b - 1)^2) * (a-b) * E l a b * M1 l ((1+a)*(1+b)) ((1-a)*(1-b)) := by
  unfold M1 C L E
  grind only
set_option maxHeartbeats 3000000 in
lemma mid2 (l a b : K) :
    ((-(1-a^2)*((a-b)*L l a b) + (8*l-2+2*a*b)*(a*L l a b-C l a b))*(-(4*l)*(C l b a-b*L l a b) - (8*l-2+2*a*b)*(-2*l*b*L l a b) + (4*l)*((a-b)*L l a b) + (1-b^2)*(2*l*a*L l a b)) - (-(1-a^2)*(-2*l*b*L l a b) + (4*l)*(a*L l a b-C l a b))*(-(1-a^2)*(C l b a-b*L l a b) - (4*l)*(-2*l*b*L l a b) + (4*l)*(2*l*a*L l a b) + (1-b^2)*(a*L l a b-C l a b))) * (b - 1) -
    (-(-(4*l)*(C l b a-b*L l a b) + (1-b^2)*(2*l*a*L l a b))*(-(1-a^2)*(C l b a-b*L l a b) - (4*l)*(-2*l*b*L l a b) + (4*l)*(2*l*a*L l a b) + (1-b^2)*(a*L l a b-C l a b)) + (-(8*l-2+2*a*b)*(C l b a-b*L l a b) + (1-b^2)*((a-b)*L l a b))*(-(1-a^2)*(-2*l*b*L l a b) - (4*l)*((a-b)*L l a b) + (8*l-2+2*a*b)*(2*l*a*L l a b) + (4*l)*(a*L l a b-C l a b))) * (a - 1) =
    (16*l*(a - 1)*(b - 1)) * (a-b) * E l a b * M2 l ((1+a)*(1+b)) ((1-a)*(1-b)) := by
  unfold M2 C L E
  grind only

set_option maxHeartbeats 2000000 in
lemma elim3 (hl : l≠0) (h1 : l-1≠0) (h3 : l^3+3*l^2+l-3≠0)
    (hL : 4*l^2-2*z≠0)
    (p : M0 l v z=0) (q : M1 l v z=0) (r : M2 l v z=0) : False := by
  unfold M0 at p
  unfold M1 at q
  unfold M2 at r
  have hv : 4*l+v-4 ≠ 0 := by
    intro hv
    apply mul_ne_zero (mul_ne_zero (show (2:K) ≠ 0 by norm_num) h1) hL
    linear_combination p + (2*l^2-2*l-z)*hv
  have hf : -8*l^3*v + 32*l^3 - 2*l^2*v^2 - 32*l^2 + 6*l*v^2 + 8*l*v + v^3 - 4*v^2 = 0 := by
    apply mul_left_cancel₀ hv
    linear_combination v^2*q + (16*l^2 - 16*l + 3*v^2 - 2*v*z + 4*v)*p
  have hg : 4*l^4*v^2 - 32*l^4*v + 64*l^4 + 32*l^3*v - 128*l^3 + 4*l^2*v^2 + 32*l^2*v + 64*l^2 + 8*l*v^3 - 24*l*v^2 - 32*l*v + v^4 - 8*v^3 + 16*v^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show -2*l ≠ 0 by exact mul_ne_zero (by norm_num) hl) hv)
    linear_combination v^3*r + (16*l^4*v - 64*l^4 + 4*l^3*v^2 - 16*l^3*v + 128*l^3 - 12*l^2*v^2 + 8*l^2*v*z - 32*l^2*v - 64*l^2 - 8*l*v^3 - 2*l*v^2*z + 24*l*v^2 - 8*l*v*z + 32*l*v - v^4 + v^3*z + 8*v^3 - v^2*z^2 + 4*v^2*z - 16*v^2)*p
  have hr : 2*l^2*v - 8*l^2 + l*v^2 + v^2 - 6*v + 8 = 0 := by
    apply mul_left_cancel₀ (show 8*l^2*(l-1) ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hl)) h1)
    linear_combination hg - (2*l^2+2*l+v-4)*hf
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (show (256:K) ≠ 0 by norm_num) (pow_ne_zero 3 hl)) h1) h3
  linear_combination (2*l^7 + l^6*v + 14*l^6 + 6*l^5*v + 14*l^5 + 7*l^4*v - 34*l^4 - 6*l^3*v - 26*l^3 - 11*l^2*v + 34*l^2 - 4*l*v + 10*l - v + 2)*hf + (8*l^8 + 2*l^7*v + 48*l^7 + 4*l^6*v + 8*l^6 - l^5*v^2 - 26*l^5*v - 176*l^5 - 5*l^4*v^2 - 20*l^4*v - 24*l^4 - 2*l^3*v^2 + 50*l^3*v + 128*l^3 + 8*l^2*v^2 - 8*l^2*v + 8*l^2 + 3*l*v^2 - 2*l*v + v^2)*hr

set_option maxHeartbeats 1800000 in
lemma threeMix (hl : l≠0) (h1 : l-1≠0) (h3 : l^3+3*l^2+l-3≠0)
    (ha : a-1≠0) (hb : b-1≠0) (he : E l a b ≠ 0) (hL : L l a b ≠ 0)
    (hc : c*L l a b = C l a b) (hd : d*L l a b = C l b a)
    (hs : 3 ≤ S.card) (hn : ∀ t ∈ S, t≠0)
    (hh : ∀ t ∈ S, H l a b t=0) (hj : ∀ t ∈ S, J l a b c d t=0) : a=b := by
  by_contra hab
  have hx := sub_ne_zero.mpr hab
  have hj' : ∀ t ∈ S, Q (a*L l a b-C l a b) (2*l*a*L l a b) ((a-b)*L l a b)
      (-2*l*b*L l a b) (C l b a-b*L l a b) t=0 := by
    intro t ht
    unfold Q
    rw [← hc, ← hd]
    unfold J at hj
    linear_combination L l a b * hj t ht
  have hh' : ∀ t ∈ S, Q (1-a^2) (4*l) (8*l-2+2*a*b) (4*l) (1-b^2) t=0 := hh
  obtain ⟨r0,r1,r2,s0,s1,s2⟩ := rankOne hs hn hh' hj'
  apply elim3 (v:=(1+a)*(1+b)) (z:=(1-a)*(1-b)) hl h1 h3 (by
    convert hL using 1; unfold L; ring)
  · have q := mid0 l a b
    rw [r0,s0,zero_mul,zero_mul,sub_zero] at q
    exact (mul_eq_zero.mp q.symm).resolve_left (by simp [ha,hb,hx,hl,he])
  · have q := mid1 l a b
    rw [r1,s1,zero_mul,zero_mul,sub_zero] at q
    exact (mul_eq_zero.mp q.symm).resolve_left (by simp [ha,hb,hx,hl,he])
  · have q := mid2 l a b
    rw [r2,s2,zero_mul,zero_mul,sub_zero] at q
    exact (mul_eq_zero.mp q.symm).resolve_left (by simp [ha,hb,hx,hl,he])

variable {A B T : Finset K}

/- 保留 t 对应的端点乘积的 m 次幂。由韦达关系可确定 u^m 的正负，
从而把每个允许的半径限制在单个旋转轨道上。 -/
structure Block (m : ℕ) (u l a b c d : K) (A : Finset K) : Prop where
  nz : ∀ t ∈ A, t≠0
  pow : ∀ t ∈ A, (u*t)^m=1
  f : ∀ t ∈ A, F l a b t=0
  g : ∀ t ∈ A, G l a b c d t=0

structure Mixed (m : ℕ) (u l a b c d : K) (T : Finset K) : Prop where
  nz : ∀ t ∈ T, t≠0
  pow : ∀ t ∈ T, (u*t)^m= -1
  h : ∀ t ∈ T, H l a b t=0
  j : ∀ t ∈ T, J l a b c d t=0

def Outcome (m n : ℕ) (u l : K) :=
  (n ≤ 7 ∧ u^m=1 ∧ P1 l=0) ∨
  (n ≤ 6 ∧ u^m= -1 ∧ (P2 l=0 ∨ P3 l=0))

lemma sign4 {w : K} (hw : w^4=1) (h : σ w= -(w^2)) : w= -1 := by
  have h2 : w^2=1 := by
    apply σ.injective
    rw [map_pow,h,map_one,neg_sq,← pow_mul]
    exact hw
  apply σ.injective
  rw [h,h2,map_neg,map_one]

lemma minusPower (ho : Odd m) (hs : σ u= -(u^2))
    (hx : (u*x)^m=1) (hy : (u*y)^m=1) (hz : (u*z)^m=1) (hw : (u*w)^m=1)
    (h : x*y*(z*w)=1) : u^m= -1 := by
  apply sign4 (σ:=σ)
  · rw [← pow_mul,mul_comm m, pow_mul]
    have e : u^4=u*x*(u*y)*(u*z*(u*w)) := by
      linear_combination -u^4*h
    rw [e,mul_pow,mul_pow,mul_pow (u*z) (u*w),hx,hy,hz,hw]; norm_num
  · rw [map_pow,hs,ho.neg_pow,← pow_mul, mul_comm, pow_mul]

lemma minProd (r : Reg l) (ho : Odd m) (hs : σ u= -(u^2))
    (p : PairEq l a (-a) c d) (hp : 2 ≤ A.card) (hq : 2 ≤ B.card)
    (pa : Block m u l a (-a) c d A) (pb : Block m u l (-a) (- -a) (-c) (-d) B) :
    u^m= -1 := by
  obtain ⟨x,hx,y,hy,_,_,e⟩ := fProd r.h0 hp pa.f
  obtain ⟨z,hz,w,hw,_,_,f⟩ := fProd r.h0 hq pb.f
  apply minusPower ho hs (pa.pow _ hx) (pa.pow _ hy) (pb.pow _ hz) (pb.pow _ hw)
  apply mul_left_cancel₀ (mul_ne_zero p.ha p.hb)
  linear_combination (1-a)*(z*w)*e + (1-a)*f

lemma fourProd (ho : Odd m) (hs : σ u= -(u^2)) (hm : 4 ≤ T.card)
    (ha : 1-a^2≠0) (M : Mixed m u l a (-a) c d T) : u^m= -1 := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,h⟩ := quarticProd (a:=1-a^2) (b:=4*l)
    (c:=8*l-2+2*a*(-a)) (d:=4*l) (e:=1-(-a)^2) hm M.h
  apply sign4 (σ:=σ)
  · rw [← pow_mul,mul_comm m,pow_mul]
    have e : u^4=u*x*(u*y)*(u*z*(u*w)) := by
      apply mul_left_cancel₀ ha
      linear_combination u^4*h
    rw [e,mul_pow,mul_pow,mul_pow (u*z) (u*w),M.pow _ hx,M.pow _ hy,M.pow _ hz,M.pow _ hw]; norm_num
  · rw [map_pow,hs,ho.neg_pow,← pow_mul,mul_comm,pow_mul]

lemma eqSwap (s : Step σ l a (-a) c d) (p : PairEq l a (-a) c d) :
    PairEq l (-a) (- -a) (-c) (-d) := by
  have hd : d= -c := by rw [← s.sb,← s.sa]; simp
  subst d
  rw [neg_neg,neg_neg]
  have k : L l (-a) a = L l a (-a) := by unfold L; ring
  exact ⟨p.hb,p.ha,by rw [k]; exact p.hL,by rw [k]; exact p.hd,by rw [k]; exact p.hc⟩

set_option maxHeartbeats 1200000 in
lemma ordered (ho : Odd m) (r : Reg l) (s : Step σ l a b c d)
    (rot : σ u*b=a*u^2) (bonus : j=0 ∨ (j=1 ∧ u^m= -1 ∧ b= -a))
    (pa : Block m u l a b c d A) (pb : Block m u l (-a) (-b) (-c) (-d) B)
    (M : Mixed m u l a b c d T)
    (le : B.card ≤ A.card) (h : 6 ≤ A.card+B.card+T.card+j) :
    Outcome m (A.card+B.card+T.card) u l := by
  have ha := fSmall r.h0 pa.f
  have hb := fSmall r.h0 pb.f
  have ht := hSmall r.h0 M.h
  have hj : j ≤ 1 := by rcases bonus with h|⟨h,_⟩ <;> omega
  have hneg (hk : b= -a) : σ u= -(u^2) := by
    apply mul_right_cancel₀ s.hb
    rw [rot,hk]; ring
  by_cases h2 : 2 ≤ A.card
  · have p := pairEq r.h0 s.he h2 pa.nz pa.f pa.g
    have key : a=b ∨ b= -a := by
      rcases bonus with h0|h0
      · by_cases hj' : 3 ≤ T.card
        · exact .inl (threeMix r.h0 r.h1 r.h4 p.ha p.hb s.he p.hL p.hc p.hd hj' M.nz M.h M.j)
        · exact pairAxis r s p (pairEq r.h0 (stepNeg s).he (by omega : 2 ≤ B.card) pb.nz pb.f pb.g)
      · exact .inr h0.2.2
    rcases key with he | he
    · subst b
      have hj0 : j=0 := bonus.resolve_right (by
        intro q; apply s.ha; linear_combination q.2.2/2)
      have hm := plusCard r.h0 M.h
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      obtain ⟨x,hx,y,hy,hn⟩ := twoR (by omega : 2 ≤ T.card)
      have ex : ∃ t ∈ T, t≠ -1 := by
        by_cases e : x= -1
        · exact ⟨y,hy,by rw [← e]; exact hn.symm⟩
        · exact ⟨x,hx,e⟩
      obtain ⟨t,ht,hn⟩ := ex
      refine .inl ⟨by omega,?_,plusAxis r s p (pb.nz _ hv) (pb.f _ hv) (pb.g _ hv)
        (M.nz _ ht) hn (M.h _ ht) (M.j _ ht)⟩
      obtain ⟨x,hx,y,hy,_,_,e⟩ := fProd r.h0 h2 pa.f
      have hu : u^2 = u*x*(u*y) := by
        apply mul_left_cancel₀ p.ha
        linear_combination u^2*e
      apply σ.injective
      have eq : σ u = u^2 := mul_right_cancel₀ s.ha (by rw [rot]; ring)
      rw [map_pow,map_one,eq,hu,mul_pow,pa.pow _ hx,pa.pow _ hy,mul_one]
    · have hu := hneg he
      subst b
      have hm : T.card ≤ 2 := by
        by_contra! hj'
        have e := threeMix r.h0 r.h1 r.h4 p.ha p.hb s.he p.hL p.hc p.hd hj' M.nz M.h M.j
        exact s.ha (by linear_combination e/2)
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      refine .inr ⟨by omega,?_,.inl (minusAxis r s p (U_zero p (eqSwap s p)).1
        (M.nz _ ht) (M.h _ ht) (M.j _ ht))⟩
      rcases bonus with hj0|h0
      · exact minProd r ho hu p h2 (by omega) pa pb
      · exact h0.2.1
  · obtain ⟨t,ht'⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    refine .inr ⟨by omega,?_⟩
    rcases bonus with hj0|⟨hj1,hu,he⟩
    · have hm : 4 ≤ T.card := by omega
      obtain ⟨he,hp,hq⟩ := fourAxis r s hm M.h M.j (pa.f _ ht') (pa.g _ ht')
      have hn := hneg he
      subst b
      exact ⟨fourProd ho hn hm hp M,.inr hq⟩
    · subst b
      exact ⟨hu,.inr (threeSym r s (by omega) M.nz M.h M.j (pa.f _ ht') (pa.g _ ht'))⟩

lemma blocks (ho : Odd m) (r : Reg l) (s : Step σ l a b c d)
    (rot : σ u*b=a*u^2) (bonus : j=0 ∨ (j=1 ∧ u^m= -1 ∧ b= -a))
    (pa : Block m u l a b c d A) (pb : Block m u l (-a) (-b) (-c) (-d) B)
    (M : Mixed m u l a b c d T) (h : 6 ≤ A.card+B.card+T.card+j) :
    Outcome m (A.card+B.card+T.card) u l := by
  rcases le_total B.card A.card with e|e
  · exact ordered ho r s rot bonus pa pb M e h
  rw [add_comm A.card] at h ⊢
  refine ordered ho r (stepNeg s) (by rw [mul_neg,rot,neg_mul]) ?_ pb ?_ ?_ e h
  · rcases bonus with hj|⟨hj,hu,he⟩
    · exact .inl hj
    · exact .inr ⟨hj,hu,by rw [he]⟩
  · simpa using pa
  · refine ⟨M.nz,M.pow,?_,?_⟩
    · intro t ht; simpa [H] using M.h t ht
    · intro t ht; have hj := M.j t ht; unfold J at *; linear_combination -hj
lemma splitS (P Q R : K → Prop) (h : ∀ t ∈ S, P t ∨ Q t ∨ R t) :
    ∃ A B T : Finset K, S.card=A.card+B.card+T.card ∧
      (∀ t ∈ A, P t) ∧ (∀ t ∈ B, Q t) ∧ (∀ t ∈ T, R t) := by
  let rest := S.filter (fun t => ¬ R t)
  refine ⟨rest.filter P,rest.filter (fun t => ¬ P t),S.filter R,?_,
    fun t ht => (Finset.mem_filter.mp ht).2,?_,fun t ht => (Finset.mem_filter.mp ht).2⟩
  · rw [Finset.card_filter_add_card_filter_not,add_comm]
    exact (Finset.card_filter_add_card_filter_not R).symm
  · intro t ht
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hr
    exact ((h t hs).resolve_left hp).resolve_right hn

variable [Algebra ℚ K] [Normal ℚ K] [IsAlgClosed K]

lemma oddSplit (hm : 0 < m) (ho : Odd m) (hp : p≠0) (hu : u≠0) (r : Reg l)
    (hl : p^2*(1-l)=u) (cloud : Cloud m p u S) (bj : j=0 ∨ (j=1 ∧ u^m= -1)) :
    ∃ (σ : K →+* K) (a b c d : K) (A B T : Finset K), S.card=A.card+B.card+T.card ∧
    Step σ l a b c d ∧ σ u*b=a*u^2 ∧ (j=0 ∨ (j=1 ∧ u^m= -1 ∧ b= -a)) ∧
    ((∀ t ∈ A, t≠0 ∧ (u*t)^m=1 ∧ F l a b t=0 ∧ G l a b c d t=0) ∧
    (∀ t ∈ B, t≠0 ∧ (u*t)^m=1 ∧ F l (-a) (-b) t=0 ∧ G l (-a) (-b) (-c) (-d) t=0) ∧
    (∀ t ∈ T, t≠0 ∧ (u*t)^m= -1 ∧ H l a b t=0 ∧ J l a b c d t=0)) := by
  have hc : (m+2).Coprime (2*m) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_add_self_left,Nat.coprime_self_add_left]
    exact ⟨Nat.coprime_two_right.mpr ho,Nat.coprime_two_left.mpr ho⟩
  obtain ⟨σ,hσ⟩ := twist (K:=K) (by omega) hc
  obtain ⟨a,b,c,d,P⟩ := params σ r hp hu hl
  have bz : j=0 ∨ (j=1 ∧ u^m= -1 ∧ b= -a) := by
    rcases bj with h|⟨h,e⟩
    · exact .inl h
    refine .inr ⟨h,e,?_⟩
    have he : u^(2*m)=1 := by rw [mul_comm,pow_mul,e]; norm_num
    have hf := P.hb
    rw [hσ _ he,pow_add,e] at hf
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    linear_combination -hf
  let AA := fun t => t≠0 ∧ (u*t)^m=1 ∧ F l a b t=0 ∧ G l a b c d t=0
  let BB := fun t => t≠0 ∧ (u*t)^m=1 ∧ F l (-a) (-b) t=0 ∧ G l (-a) (-b) (-c) (-d) t=0
  let TT := fun t => t≠0 ∧ (u*t)^m= -1 ∧ H l a b t=0 ∧ J l a b c d t=0
  have all : ∀ t ∈ S, AA t ∨ BB t ∨ TT t := by
    intro t ht
    have hn := (cloud t ht).nz hm
    obtain ⟨x,y,hx,hy,hs,he⟩ := cloud t ht
    have h1 := hσ x hx
    have h2 := hσ y hy
    rw [pow_add] at h1 h2
    have h3 : (u*t)^m=x^m*y^m := by rw [← he,mul_pow]
    rcases signs hx with ex|ex <;> rcases signs hy with ey|ey <;>
      rw [ex] at h1 <;> rw [ey] at h2 <;> simp only [ex,ey,one_mul,neg_one_mul,neg_neg] at h1 h2 h3
    · exact .inl ⟨hn,h3,same P hs he h1 h2⟩
    · exact .inr (.inr ⟨hn,h3,mixed P hs he h1 h2⟩)
    · exact .inr (.inr ⟨hn,h3,mixed P ((add_comm y x).trans hs) ((mul_comm y x).trans he) h2 h1⟩)
    · exact .inr (.inl ⟨hn,h3,same (x:=-x) (y:=-y) P.neg (by linear_combination -hs)
        (by simpa using he) (by simp [h1]) (by simp [h2])⟩)
  obtain ⟨A,B,T,eq,hA⟩ := splitS AA BB TT all
  exact ⟨σ,a,b,c,d,A,B,T,eq,P.s,P.hb,bz,hA⟩
lemma linTwo (h : 2 ≤ S.card) (f : ∀ t ∈ S, a+b*t=0) : a=0 ∧ b=0 := by
  obtain ⟨x,hx,y,hy,hn⟩ := twoR h
  have e : b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination f x hx - f y hy
  subst b
  exact ⟨by simpa using f x hx,rfl⟩

lemma noTriple (hu : u≠0) (hp : p^2≠u)
    (f : ∀ t ∈ S, (a-b*t)^2=(p*(1+t))^2-4*u*t) : S.card ≤ 2 := by
  by_contra! h
  have hf : ∀ t ∈ S, (a^2-p^2)+(4*u-2*a*b-2*p^2)*t+(b^2-p^2)*t^2=0 := by
    intro t ht; linear_combination f t ht
  obtain ⟨x,y,z⟩ := quadZero h hf
  apply mul_ne_zero (mul_ne_zero (show (4:K)≠0 by norm_num) hu) (sub_ne_zero.mpr hp)
  linear_combination -b^2*x - p^2*z - (2*u-p^2+a*b)*y/2

lemma twistChoice (hn : p≠0) (h : 5 ≤ S.card) (hu : u≠0) (hp : p^2≠u)
    (cloud : Cloud m p u S) (hσ : ∀ x : K, x^(2*m)=1 → σ x=x^(m+1)) :
    ∃ z : K, z^2=1 ∧ σ p=z*p ∧ σ u=u := by
  let b := σ p*u/σ u
  have eb : b*σ u=σ p*u := div_mul_cancel₀ _ ((map_ne_zero σ).mpr hu)
  have f : ∀ t ∈ S, (σ p-p)+(b-p)*t=0 ∨ (σ p+p)+(b+p)*t=0 ∨
      (σ p-b*t)^2=(p*(1+t))^2-4*u*t := by
    intro t ht
    obtain ⟨x,y,hx,hy,hs,he⟩ := cloud t ht
    have h1 := hσ x hx
    have h2 := hσ y hy
    rw [pow_succ] at h1 h2
    have g := congrArg σ hs
    have k := congrArg σ he
    rw [map_add,h1,h2,map_mul,map_add,map_one] at g
    rw [map_mul,h1,h2,map_mul] at k
    have E : x^m*x+y^m*y=σ p+x^m*y^m*b*t := by
      apply mul_left_cancel₀ ((map_ne_zero σ).mpr hu)
      linear_combination σ u*g - σ p*k + σ p*x^m*y^m*he - x^m*y^m*t*eb
    rcases signs hx with ex|ex <;> rcases signs hy with ey|ey <;> rw [ex,ey] at E
    · left; linear_combination hs - E
    · right; right
      linear_combination -(σ p-b*t+x-y)*E + (x+y+p*(1+t))*hs - 4*he
    · right; right
      linear_combination -(σ p-b*t-x+y)*E + (x+y+p*(1+t))*hs - 4*he
    · right; left; linear_combination -hs - E
  obtain ⟨A,B,T,eq,fA,fB,fT⟩ := splitS _ _ _ f
  have small := noTriple hu hp fT
  rcases (show 2 ≤ A.card ∨ 2 ≤ B.card by omega) with ha|hb
  · obtain ⟨h1,h2⟩ := linTwo ha fA
    refine ⟨1,by simp,by rw [one_mul]; exact sub_eq_zero.mp h1,?_⟩
    rw [sub_eq_zero.mp h1,sub_eq_zero.mp h2] at eb
    exact mul_left_cancel₀ hn eb
  · obtain ⟨h1,h2⟩ := linTwo hb fB
    refine ⟨-1,by norm_num,by rw [neg_one_mul]; linear_combination h1,?_⟩
    apply mul_left_cancel₀ hn
    linear_combination -eb + σ u*h2 - u*h1

lemma rotor (hm : 0 < m) (hp : p≠0) (hu : u≠0) (hn : p^2≠u)
    (hσ : ∀ x : K, x^(2*(2*m))=1 → σ x=x^(2*m+1))
    (hz : z^2=1) (ep : σ p=z*p) (eu : σ u=u)
    (hx : x^(2*(2*m))=1) (hy : y^(2*(2*m))=1) (hs : x+y=p*(1+t)) (he : x*y=u*t) :
    (x^(2*m)=z ∧ y^(2*m)=z) ∨ (t= -1 ∧ u^m= -z) := by
  have zn : z≠0 := by intro h; rw [h] at hz; norm_num at hz
  have k := congrArg σ he
  have g := congrArg σ hs
  rw [map_mul,hσ _ hx,hσ _ hy,pow_succ,pow_succ,map_mul,eu] at k
  rw [map_add,hσ _ hx,hσ _ hy,pow_succ,pow_succ,map_mul,ep,map_add,map_one] at g
  have E : x^(2*m)*x+y^(2*m)*y=z*p*(1+x^(2*m)*y^(2*m)*t) := by
    apply mul_left_cancel₀ hu
    linear_combination u*g - z*p*k + z*p*x^(2*m)*y^(2*m)*he
  have sign (w : K) (hw : w^(2*(2*m))=1) : w^(2*m)=z ∨ w^(2*m)= -z := by
    rw [mul_comm 2 (2*m),pow_mul] at hw
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hz.symm)
  rcases sign x hx with h1|h1 <;> rcases sign y hy with h2|h2 <;> rw [h1,h2] at E
  · exact .inl ⟨h1,h2⟩
  · have ex : x=p := by
      apply mul_left_cancel₀ (mul_ne_zero (show (2:K)≠0 by norm_num) zn)
      linear_combination E + z*hs - z*p*t*hz
    subst x
    exfalso
    apply mul_ne_zero (sub_ne_zero.mpr hn) (show t≠0 from
      Chord.nz (by omega : 0 < 2*m) (p:=p) (u:=u) ⟨p,y,hx,hy,hs,he⟩)
    linear_combination he - p*hs
  · have ey : y=p := by
      apply mul_left_cancel₀ (mul_ne_zero (show (2:K)≠0 by norm_num) zn)
      linear_combination E + z*hs - z*p*t*hz
    subst y
    exfalso
    apply mul_ne_zero (sub_ne_zero.mpr hn) (show t≠0 from
      Chord.nz (by omega : 0 < 2*m) (p:=p) (u:=u) ⟨x,p,hx,hy,hs,he⟩)
    linear_combination he - p*hs
  · have et : t= -1 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (-2:K)≠0 by norm_num) zn) hp)
      linear_combination E + z*hs + z*p*t*hz
    right
    refine ⟨et,?_⟩
    have ex : u=x^2 := by linear_combination he - x*hs + (u-x*p)*et
    rw [ex,← pow_mul,h1]

/- 边数为 4m 时用 x ↦ x^(2m+1)。至少五条弦迫使 σ(p)=±p 且 σ(u)=u。
转动一个顶点使同号端点落在 2m 边形上。唯一可能损失的是 t=-1 的直径，
用 i 记录它。这时新方向参数的 m 次幂等于 -1，下一次不能再丢掉直径。 -/
lemma descend (hm : 0 < m) (hp : p≠0) (hu : u≠0) (hn : p^2≠u)
    (h : 5 ≤ S.card) (cloud : Cloud (2*m) p u S) :
    u^(2*m) ≠ -1 ∧ ∃ (w : K) (T : Finset K) (i : ℕ), w≠0 ∧ w^(2*(2*m))=1 ∧
      S.card=T.card+i ∧ (i=0 ∨ (i=1 ∧ (u/w^2)^m= -1)) ∧ Cloud m (p/w) (u/w^2) T := by
  have hc : (2*m+1).Coprime (2*(2*m)) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_two_right,Nat.coprime_self_add_left]
    exact ⟨⟨m,rfl⟩,Nat.coprime_one_left _⟩
  obtain ⟨σ,hσ⟩ := twist (K:=K) (by omega) hc
  obtain ⟨z,hz,ep,eu⟩ := twistChoice hp h hu hn cloud hσ
  constructor
  · intro e
    have h : u^(2*(2*m))=1 := by rw [mul_comm,pow_mul,e]; norm_num
    have eq := hσ u h
    rw [eu,pow_succ,e] at eq
    exact hu (by linear_combination eq/2)
  have R := fun {x y t : K} => rotor hm hp hu hn hσ hz ep eu (x:=x) (y:=y) (t:=t)
  have existsW : ∃ w : K, w^(2*(2*m))=1 ∧ w^(2*m)=z := by
    obtain ⟨v,hv,t,ht,ne⟩ := twoR (by omega : 2 ≤ S.card)
    have ex : ∃ t ∈ S, t≠ -1 := by
      by_cases e : v= -1
      · exact ⟨t,ht,by rw [← e]; exact ne.symm⟩
      · exact ⟨v,hv,e⟩
    obtain ⟨t,ht,nt⟩ := ex
    obtain ⟨x,y,hx,hy,hs,he⟩ := cloud _ ht
    exact ⟨x,hx,((R hx hy hs he).resolve_right (fun k => nt k.1)).1⟩
  obtain ⟨w,hw,ew⟩ := existsW
  have wn := rnz (by omega : 0 < 2*m) hw
  have mem : ∀ t ∈ S, Chord m (p/w) (u/w^2) t ∨ (t= -1 ∧ (u/w^2)^m= -1) := by
    intro t ht
    obtain ⟨x,y,hx,hy,hs,he⟩ := cloud _ ht
    rcases R hx hy hs he with ⟨px,py⟩|⟨et,ex⟩
    · left
      refine ⟨x/w,y/w,?_,?_,?_,?_⟩
      · rw [div_pow,px,← ew,div_self (pow_ne_zero _ wn)]
      · rw [div_pow,py,← ew,div_self (pow_ne_zero _ wn)]
      · rw [← add_div,hs,div_mul_eq_mul_div]
      · rw [div_mul_div_comm,he,div_mul_eq_mul_div, sq]
    · right
      exact ⟨et,by rw [div_pow,← pow_mul,ex,← ew,neg_div,div_self (pow_ne_zero _ wn)]⟩
  by_cases all : Cloud m (p/w) (u/w^2) S
  · exact ⟨w,S,0,wn,hw,rfl,.inl rfl,all⟩
  unfold Cloud at all
  push Not at all
  obtain ⟨t,ht,hn⟩ := all
  obtain ⟨rfl,eq⟩ := (mem t ht).resolve_left hn
  refine ⟨w,S.erase (-1),1,wn,hw,by rw [Finset.card_erase_of_mem ht]; omega,.inr ⟨rfl,eq⟩,?_⟩
  intro t ht
  obtain ⟨ht,hs⟩ := Finset.mem_erase.mp ht
  exact (mem t hs).resolve_right (fun e => ht e.1)
def Verdict (m n j : ℕ) (u l : K) : Prop :=
  n ≤ 7 ∧ ((u^m=1 ∧ P1 l=0) ∨
    (u^m=(-1)^m ∧ (P2 l=0 ∨ P3 l=0) ∧ (Odd m → j=0 → n ≤ 6)))

lemma verdictSq {n : ℕ} (hv : Verdict m n j u l) : (u^m)^2=1 := by
  rcases hv.2 with ⟨h,_⟩|⟨h,_⟩
  · rw [h,one_pow]
  · rw [h,← pow_mul,mul_comm,pow_mul]; norm_num

lemma classify (hm : 0 < m) (hp : p≠0) (hu : u≠0) (r : Reg l)
    (hl : p^2*(1-l)=u) (cloud : Cloud m p u S)
    (bj : j=0 ∨ (j=1 ∧ u^m= -1)) (h : 6 ≤ S.card+j) :
    Verdict m (S.card+j) j u l := by
  induction m using Nat.strong_induction_on generalizing S j u p with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨k,hk⟩|ho
    · rw [← two_mul] at hk
      subst m
      have hn : p^2≠u := by
        intro e
        apply mul_ne_zero (pow_ne_zero 2 hp) r.h0
        linear_combination e - hl
      have hn5 : 5 ≤ S.card := by rcases bj with b|⟨b,_⟩ <;> omega
      obtain ⟨hne,w,T,i,hw,hw',e,b,c⟩ := descend (by omega) hp hu hn hn5 cloud
      have hj := bj.resolve_right (fun k => hne k.2)
      subst j
      have hw2 := pow_ne_zero 2 hw
      have f := ih k (by omega) (by omega) (div_ne_zero hp hw) (div_ne_zero hu hw2)
        (by rw [div_pow,div_mul_eq_mul_div,hl]) c b (by omega)
      have hu' : u^(2*k)=1 := by
        have q := verdictSq f
        rw [← pow_mul,mul_comm k,div_pow,← pow_mul,hw',div_one] at q
        exact q
      rw [Nat.add_zero,e]
      refine ⟨f.1,?_⟩
      rcases f.2 with ⟨_,h1⟩|⟨_,h2,_⟩
      · exact .inl ⟨hu',h1⟩
      · exact .inr ⟨by rw [hu',pow_mul]; norm_num,h2,fun hodd _ => by
          have := Nat.not_even_iff_odd.mpr hodd
          exact (this ⟨k,by omega⟩).elim⟩
    · obtain ⟨σ,a,b,c,d,A,B,T,e,s,rot,bj',pa,pb,mt⟩ := oddSplit hm ho hp hu r hl cloud bj
      rw [e] at h ⊢
      have f := blocks (A:=A) (B:=B) (T:=T) ho r s rot bj'
        ⟨fun t ht => (pa t ht).1,fun t ht => (pa t ht).2.1,fun t ht => (pa t ht).2.2.1,
          fun t ht => (pa t ht).2.2.2⟩
        ⟨fun t ht => (pb t ht).1,fun t ht => (pb t ht).2.1,fun t ht => (pb t ht).2.2.1,
          fun t ht => (pb t ht).2.2.2⟩
        ⟨fun t ht => (mt t ht).1,fun t ht => (mt t ht).2.1,fun t ht => (mt t ht).2.2.1,
          fun t ht => (mt t ht).2.2.2⟩ h
      rcases f with ⟨hn,he,h1⟩|⟨hn,he,h2⟩
      · have hj := bj.resolve_right (fun k => by have hh := k.2; rw [he] at hh; norm_num at hh)
        exact ⟨by omega,.inl ⟨he,h1⟩⟩
      · have hj : j ≤ 1 := by rcases bj with h|⟨h,_⟩ <;> omega
        exact ⟨by omega,.inr ⟨by rw [he,ho.neg_one_pow],h2,fun _ _ => by omega⟩⟩

end
end OMA.A101364.PR.Cross
namespace OMA.A101364.PR.Cross
noncomputable section
open Classical

/- 回到平面。两条不同的共点弦给出关于 p 与 conj p 的非奇异线性方程组，
所以二者都在 ℚ 的相对代数闭包中。这样只需在这个域上使用分圆自同构。 -/
abbrev AC := algebraicClosure ℚ ℂ
def inc : AC →+* ℂ := AC.val.toRingHom

lemma powVertex (n i : ℕ) : vertex n 1 ^ i=vertex n i := by
  induction i with
  | zero => simp [vertex]
  | succ i h => rw [pow_succ,h,← vertex_add]

lemma nthVertex {n : ℕ} (hn : 0 < n) (i : ℕ) : vertex n i ^ n=1 := by
  rw [← powVertex,← pow_mul,mul_comm,pow_mul,powVertex,
    ← vertex_mod n n hn,Nat.mod_self]
  simp [vertex]

lemma flight {n : ℕ} (hn : 0 < n) (i : ℕ) : vertex n i ∈ AC := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow hn
  rw [nthVertex hn]
  exact isAlgebraic_one

lemma smallNorm {n : ℕ} {p : ℂ} (hp : p ∈ gonInterior n) : ‖p‖ < 1 := by
  have e : convexHull ℝ (Set.range fun k : Fin n => vertex n k.val) ⊆ Metric.closedBall 0 1 := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,vertex_norm]
  have g := interior_mono e hp
  rwa [interior_closedBall _ one_ne_zero,Metric.mem_ball,dist_zero_right] at g

def diags (n : ℕ) (p : ℂ) := (Finset.range n ×ˢ Finset.range n).filter
    (fun q : ℕ × ℕ => isDiagonalEnds n q.1 q.2 ∧ p ∈ diagonalSegment n q.1 q.2)

lemma diagSum {n : ℕ} {p : ℂ} {i : ℕ × ℕ} (h : i ∈ diags n p) :
    p + vertex n i.1 * vertex n i.2 * star p = vertex n i.1 + vertex n i.2 := by
  rw [← vertex_add]
  exact chord_eq_of_mem_segment (Finset.mem_filter.mp h).2.2

lemma diaInj {n : ℕ} {p : ℂ} {i j : ℕ × ℕ} (hi : i ∈ diags n p) (hj : j ∈ diags n p)
    (e : vertex n i.1 * vertex n i.2 = vertex n j.1 * vertex n j.2) : i = j := by
  have h : vertex n i.1 + vertex n i.2 = vertex n j.1 + vertex n j.2 := by
    rw [← diagSum hi,← diagSum hj,e]
  obtain ⟨ha,hb,hc,_⟩ := (Finset.mem_filter.mp hi).2.1
  obtain ⟨hd,he,hf,_⟩ := (Finset.mem_filter.mp hj).2.1
  have k : (vertex n i.1-vertex n j.1)*(vertex n i.1-vertex n j.2)=0 := by
    linear_combination vertex n i.1*h - e
  rcases mul_eq_zero.mp k with f|f
  · have a := (vertex_eq_iff _ _ _ ha hd).mp (sub_eq_zero.mp f)
    have b := (vertex_eq_iff _ _ _ hb he).mp (by linear_combination h-f)
    exact Prod.ext a b
  · have a := (vertex_eq_iff _ _ _ ha he).mp (sub_eq_zero.mp f)
    have b := (vertex_eq_iff _ _ _ hb hd).mp (by linear_combination h-f)
    omega

lemma algPoint {n : ℕ} {p : ℂ} (hn : 0 < n) (h : 6 ≤ numDiagonalsThrough n p) :
    p ∈ AC ∧ star p ∈ AC := by
  change 6 ≤ (diags n p).card at h
  obtain ⟨i,j,hi,hj,hne⟩ := Finset.one_lt_card_iff.mp (show 1 < (diags n p).card by omega)
  have hb : vertex n i.1*vertex n i.2-vertex n j.1*vertex n j.2 ≠ 0 :=
    sub_ne_zero.mpr (fun e => hne (diaInj hi hj e))
  have hq : star p ∈ AC := by
    have eq : star p = ((vertex n i.1+vertex n i.2)-(vertex n j.1+vertex n j.2))/
        (vertex n i.1*vertex n i.2-vertex n j.1*vertex n j.2) := by
      rw [eq_div_iff hb]
      linear_combination diagSum hi - diagSum hj
    rw [eq]
    exact AC.div_mem (AC.sub_mem (AC.add_mem (flight hn _) (flight hn _))
      (AC.add_mem (flight hn _) (flight hn _))) (AC.sub_mem (AC.mul_mem (flight hn _) (flight hn _))
      (AC.mul_mem (flight hn _) (flight hn _)))
  refine ⟨?_,hq⟩
  rw [eq_sub_of_add_eq (diagSum hi)]
  exact AC.sub_mem (AC.add_mem (flight hn _) (flight hn _)) (AC.mul_mem
      (AC.mul_mem (flight hn _) (flight hn _)) hq)

lemma makeCloud {m : ℕ} (hm : 0 < m) {p q : AC} (hp : p≠0) (hq : q≠0)
    (he : inc q = star (inc p)) :
    ∃ S : Finset AC, S.card = numDiagonalsThrough (2*m) (inc p) ∧ Cloud m p (p/q) S := by
  let D := diags (2*m) (inc p)
  let V := fun i => (⟨vertex (2*m) i,flight (by omega) i⟩ : AC)
  have iv : ∀ i, inc (V i) = vertex (2*m) i := fun _ => rfl
  have vr : ∀ i, V i ^(2*m)=1 := by
    intro i; apply inc.injective
    rw [map_pow,map_one,iv,nthVertex (by omega)]
  let f := fun i : ℕ × ℕ => V i.1*V i.2/(p/q)
  have hh : p/q≠0 := div_ne_zero hp hq
  refine ⟨D.image f,?_,?_⟩
  · change (D.image f).card=D.card
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    have h := congrArg inc ((div_left_inj' hh).mp e)
    rw [map_mul,map_mul,iv,iv,iv,iv] at h
    exact diaInj hi hj h
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨V i.1,V i.2,vr _,vr _,?_,(mul_div_cancel₀ _ hh).symm⟩
    have h : p+V i.1*V i.2*q=V i.1+V i.2 := by
      apply inc.injective
      rw [map_add,map_mul,map_mul,map_add,iv,iv,he]
      exact diagSum hi
    rw [← h]
    unfold f
    field_simp
def radius (z : ℂ) := 1 - 1/‖z‖^2

lemma radNeg {z : ℂ} (hz : z≠0) (hn : ‖z‖ < 1) : radius z < 0 := by
  unfold radius
  have h := norm_pos_iff.mpr hz
  rw [sub_neg,lt_div_iff₀ (by positivity)]
  nlinarith

lemma regReal {l : AC} {x : ℝ} (h : inc l=x) (hx : x < 0) : Reg l := by
  have f : x^3+3*x^2+x-3 < 0 := by
    by_cases h : x ≤ -1
    · have e : (x+2)^3 ≤ (x+2)^2 := by
        nlinarith [mul_nonneg (sq_nonneg (x+2)) (show 0 ≤ 1-(x+2) by linarith)]
      nlinarith [sq_nonneg (2*(x+2)-1)]
    · nlinarith [mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hx.ne)]
  constructor <;> intro e <;> have he := congrArg inc e <;>
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_zero,h] at he <;>
    norm_cast at he <;> linarith

def High (m : ℕ) (p : ℂ) := p ∈ gonInterior (2*m) ∧ p≠0 ∧ 6 ≤ numDiagonalsThrough (2*m) p

def Info (m : ℕ) (p : ℂ) : Prop :=
  numDiagonalsThrough (2*m) p ≤ 7 ∧ radius p < 0 ∧
    (((p/star p)^m=1 ∧ P1 (radius p)=0) ∨
      ((p/star p)^m=(-1)^m ∧ (P2 (radius p)=0 ∨ P3 (radius p)=0) ∧
        (Odd m → numDiagonalsThrough (2*m) p ≤ 6)))

lemma carryInfo {m : ℕ} {p : ℂ} {u l : AC} (hr : radius p < 0)
    (hu : inc u=p/star p) (hl : inc l=radius p)
    (f : Verdict m (numDiagonalsThrough (2*m) p) 0 u l) : Info m p := by
  refine ⟨f.1,hr,?_⟩
  rcases f.2 with ⟨e,h⟩|⟨e,h,k⟩
  · left
    have hh := congrArg inc e
    rw [map_pow,map_one,hu] at hh
    refine ⟨hh,?_⟩
    have hp := congrArg inc h
    unfold P1 at *
    simp only [map_pow,map_sub,map_add,map_one,map_zero,hl] at hp
    exact_mod_cast hp
  · right
    have hh := congrArg inc e
    rw [map_pow,map_pow,map_neg,map_one,hu] at hh
    refine ⟨hh,?_,fun ho => k ho rfl⟩
    rcases h with h|h
    · left
      have hp := congrArg inc h
      unfold P2 at *
      simp only [map_pow,map_mul,map_sub,map_add,map_one,map_ofNat,map_zero,hl] at hp
      exact_mod_cast hp
    · right
      have hp := congrArg inc h
      unfold P3 at *
      simp only [map_pow,map_mul,map_sub,map_add,map_one,map_ofNat,map_zero,hl] at hp
      exact_mod_cast hp

lemma info {m : ℕ} {z : ℂ} (hm : 0 < m) (h : High m z) : Info m z := by
  letI : IsAlgClosure ℚ AC := algebraicClosure.isAlgClosure ℚ ℂ
  letI : Normal ℚ AC := IsAlgClosure.normal ℚ AC
  letI : IsAlgClosed AC := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨hi,hz,hn⟩ := h
  obtain ⟨h1,h2⟩ := algPoint (by omega) hn
  let p : AC := ⟨z,h1⟩
  let q : AC := ⟨star z,h2⟩
  have ep : inc p=z := rfl
  have eq : inc q=star z := rfl
  have hp : p≠0 := (map_ne_zero inc).mp (by rw [ep]; exact hz)
  have hq : q≠0 := (map_ne_zero inc).mp (by rw [eq]; exact star_ne_zero.mpr hz)
  let l := 1-1/(p*q)
  have el : inc l=radius z := by
    unfold l radius
    rw [map_sub,map_one,map_div₀,map_one,map_mul,ep,eq,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast <;> rfl
  have hr := radNeg hz (smallNorm hi)
  obtain ⟨S,e,hs⟩ := makeCloud hm hp hq (by rw [eq,ep])
  rw [ep] at e
  have hl : p^2*(1-l)=p/q := by unfold l; field_simp; ring
  have f := classify hm hp (div_ne_zero hp hq) (regReal el hr) hl hs
      (j:=0) (.inl rfl) (by omega)
  rw [e,add_zero] at f
  exact carryInfo hr (by rw [map_div₀,ep,eq]) el f

/- 以 -2 分开负半轴。分别用 -l-2 和 -2/l-1 把两个区间移到非负半轴。
P2、P3 各自在每段都化为 quart 的形式，交叉相乘可证非负根至多一个。 -/
def quart (a b c d x : ℝ) := x^4+a*x^3+b*x^2-c*x-d

lemma quartUnique {a b c d x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (fx : quart a b c d x=0) (fy : quart a b c d y=0) : x=y := by
  by_contra hn
  have h : 0 < x+y := by
    rcases le_or_gt x y with h|h
    · linarith [lt_of_le_of_ne h hn]
    · linarith
  have hnz : 0 < x^2*y^2*(x+y+a)+c*x*y+d*(x+y) := by positivity
  apply mul_ne_zero (sub_ne_zero.mpr hn) hnz.ne'
  unfold quart at *
  linear_combination y^2*fx - x^2*fy

lemma p1uniq {x y : ℝ} (hx : x < 0) (hy : y < 0) (fx : P1 x=0) (fy : P1 y=0) : x=y := by
  unfold P1 at *
  have hn : x+y+1≠0 := by
    intro e
    nlinarith [mul_pos_of_neg_of_neg hx hy]
  apply mul_right_cancel₀ hn
  linear_combination fx-fy

lemma p2uniq {x y : ℝ} (hx : x < 0) (hy : y < 0) (fx : P2 x=0) (fy : P2 y=0)
    (e : x ≤ -2 ↔ y ≤ -2) : x=y := by
  unfold P2 at *
  by_cases h : x ≤ -2
  · have k := e.mp h
    have u := quartUnique (a:=5) (b:=5) (c:=5) (d:=5) (x:=-x-2) (y:=-y-2)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by unfold quart; linear_combination fx) (by unfold quart; linear_combination fy)
    linarith
  · have k := mt e.mpr h
    have hx0 := hx.ne
    have hy0 := hy.ne
    have u := quartUnique (a:=10) (b:=20) (c:=10) (d:=5) (x:= -2/x-1) (y:= -2/y-1)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [sub_nonneg,le_div_iff_of_neg hx]; linarith)
      (by rw [sub_nonneg,le_div_iff_of_neg hy]; linarith)
      (by unfold quart; field_simp; linear_combination 16*fx)
      (by unfold quart; field_simp; linear_combination 16*fy)
    field_simp at u
    linarith

lemma p3uniq {x y : ℝ} (hx : x < 0) (hy : y < 0) (fx : P3 x=0) (fy : P3 y=0)
    (e : x ≤ -2 ↔ y ≤ -2) : x=y := by
  unfold P3 at *
  by_cases h : x ≤ -2
  · have k := e.mp h
    have u := quartUnique (a:=4) (b:=-4) (c:=31) (d:=29) (x:=-x-2) (y:=-y-2)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by unfold quart; linear_combination fx) (by unfold quart; linear_combination fy)
    linarith
  · have k := mt e.mpr h
    have hx0 := hx.ne
    have hy0 := hy.ne
    have u := quartUnique (a:=6) (b:=-4) (c:=54) (d:=29) (x:= -2/x-1) (y:= -2/y-1)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [sub_nonneg,le_div_iff_of_neg hx]; linarith)
      (by rw [sub_nonneg,le_div_iff_of_neg hy]; linarith)
      (by unfold quart; field_simp; linear_combination 16*fx)
      (by unfold quart; field_simp; linear_combination 16*fy)
    field_simp at u
    linarith

def tag (p : ℂ) : Fin 5 :=
  if P1 (radius p)=0 then 0 else
  if P2 (radius p)=0 then (if radius p ≤ -2 then 1 else 2)
  else if radius p ≤ -2 then 3 else 4

lemma p1only {x : ℝ} (hx : x < 0) (h : P2 x=0 ∨ P3 x=0) : P1 x≠0 := by
  intro e
  unfold P1 at e
  rcases h with f|f
  · unfold P2 at f
    have : x-1=0 := by linear_combination f - (x^2+2*x-2)*e
    linarith
  · unfold P3 at f
    have : 8*x-5=0 := by linear_combination f - (x^2+3*x-6)*e
    linarith

lemma sameTag {m : ℕ} {p q : ℂ} (hp : Info m p) (hq : Info m q) (ht : tag p=tag q) :
    radius p=radius q ∧ (p/star p)^m=(q/star q)^m := by
  obtain ⟨_,hx,fa⟩ := hp
  obtain ⟨_,hy,fb⟩ := hq
  rcases fa with ⟨a,f⟩|⟨a,f,_⟩ <;> rcases fb with ⟨b,g⟩|⟨b,g,_⟩
  · exact ⟨p1uniq hx hy f g,a.trans b.symm⟩
  · simp only [tag,if_pos f,if_neg (p1only hy g)] at ht
    split_ifs at ht <;> contradiction
  · simp only [tag,if_pos g,if_neg (p1only hx f)] at ht
    split_ifs at ht <;> contradiction
  · refine ⟨?_,a.trans b.symm⟩
    simp only [tag,if_neg (p1only hx f),if_neg (p1only hy g)] at ht
    by_cases e : P2 (radius p)=0
    · by_cases k : P2 (radius q)=0
      · apply p2uniq hx hy e k
        split_ifs at ht <;> first | contradiction | (constructor <;> intro <;> linarith)
      · split_ifs at ht <;> contradiction
    · by_cases k : P2 (radius q)=0
      · split_ifs at ht <;> contradiction
      · apply p3uniq hx hy (f.resolve_left e) (g.resolve_left k)
        split_ifs at ht <;> first | contradiction | (constructor <;> intro <;> linarith)

lemma normTag {m : ℕ} {p q : ℂ} (hp : Info m p) (hq : Info m q) (ht : tag p=tag q) :
    ‖p‖=‖q‖ := by
  have h := (sameTag hp hq ht).1
  unfold radius at h
  rw [sub_right_inj,one_div,one_div,inv_inj] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma powTag {m : ℕ} {p q : ℂ} (hp : Info m p) (hq : Info m q) (ht : tag p=tag q)
    (p0 : p≠0) (q0 : q≠0) : p^(2*m)=q^(2*m) := by
  have h := normTag hp hq ht
  have eq : p*star p=q*star q := by
    rw [Complex.star_def,Complex.mul_conj,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,h]
  have h1 := (sameTag hp hq ht).2
  have key (z : ℂ) (hz : z≠0) : z^(2*m)=(z/star z)^m*(z*star z)^m := by
    rw [← mul_pow,pow_mul]
    congr 1
    have h' := star_ne_zero.mpr hz
    field_simp
  rw [key _ p0,key _ q0,h1,eq]

lemma tagSeven {m : ℕ} {p : ℂ} (ho : Odd m) (hp : Info m p)
    (h : 7 ≤ numDiagonalsThrough (2*m) p) : tag p=0 := by
  rcases hp.2.2 with ⟨_,e⟩|⟨_,_,f⟩
  · simp [tag,e]
  · have := f ho
    omega

def Many (k : ℕ) (p : ℂ) :=
  p ∈ gonInterior (30*k) ∧ p≠0 ∧ 6 ≤ numDiagonalsThrough (30*k) p

lemma manyInfo {k : ℕ} (hk : 0 < k) {p : ℂ} (hp : Many k p) : Info (15*k) p := by
  apply info (by omega)
  unfold High
  rw [← mul_assoc]
  exact hp

lemma atMost {k : ℕ} (hk : 0 < k) {p : ℂ} (hp : p ∈ gonInterior (30*k)) (hn : p≠0) :
    numDiagonalsThrough (30*k) p ≤ 7 := by
  by_cases h : 6 ≤ numDiagonalsThrough (30*k) p
  · have e := (manyInfo hk (p:=p) ⟨hp,hn,h⟩).1
    rw [← mul_assoc] at e
    exact e
  · omega

lemma sameOrbit {k : ℕ} (hk : 0 < k) {p q : ℂ} (hp : Many k p) (hq : Many k q)
    (he : tag p=tag q) : p ∈ orbitFinset k q := by
  have hh := powTag (manyInfo hk hp) (manyInfo hk hq) he hp.2.1 hq.2.1
  rw [show 2 * (15 * k) = 30 * k by ring] at hh
  have hn : 0 < 30*k := by omega
  letI : NeZero (30*k) := ⟨hn.ne'⟩
  have hz : IsPrimitiveRoot (vertex (30*k) 1) (30*k) := by
    simpa [vertex] using Complex.isPrimitiveRoot_exp (30*k) (by omega)
  have h : (p/q)^(30*k)=1 := by
    rw [div_pow,hh,div_self (pow_ne_zero _ hq.2.1)]
  obtain ⟨i,hi,eq⟩ := hz.eq_pow_of_pow_eq_one h
  rw [powVertex] at eq
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,(eq_div_iff hq.2.1).mp eq⟩

lemma orbitLower {k : ℕ} (hk : 0 < k) (m : ℕ)
    (h1 : m ≤ numDiagonalsThrough (30*k) pOrbit1)
    (h2 : m ≤ numDiagonalsThrough (30*k) pOrbit2)
    (h3 : m ≤ numDiagonalsThrough (30*k) pOrbit3)
    (h4 : m ≤ numDiagonalsThrough (30*k) pOrbit4)
    (h5 : m ≤ numDiagonalsThrough (30*k) pOrbit5)
    {p : ℂ} (hp : p ∈ fiveOrbits k) :
    p ∈ gonInterior (30*k) ∧ p≠0 ∧ m ≤ numDiagonalsThrough (30*k) p := by
  obtain ⟨a,b,c,d,e⟩ := pOrbit_norm_lt_cos k hk
  have f := pOrbit_in_gonInterior k hk
  simp only [fiveOrbits,Finset.mem_union] at hp
  rcases hp with (((h|h)|h)|h)|h
  · exact orbitFinset_mem_props k hk _ a (f _ (by simp)).2 _ h1 p h
  · exact orbitFinset_mem_props k hk _ b (f _ (by simp)).2 _ h2 p h
  · exact orbitFinset_mem_props k hk _ c (f _ (by simp)).2 _ h3 p h
  · exact orbitFinset_mem_props k hk _ d (f _ (by simp)).2 _ h4 p h
  · exact orbitFinset_mem_props k hk _ e (f _ (by simp)).2 _ h5 p h

/- 若还有一个六重以上交点，加入已知的五个轨道后，某个标签下将有多于
30k 个点。但它们的 (30k) 次幂相等，因此都属于同一个大小为 30k 的轨道。 -/
lemma allFive {k : ℕ} (hk : 0 < k) {p : ℂ} : Many k p ↔ p ∈ fiveOrbits k := by
  have low : ∀ q ∈ fiveOrbits k, Many k q := by
    obtain ⟨a,b,c,d,e⟩ := pOrbit_ge_6_7_odd k hk
    exact fun q h => orbitLower hk 6 a b (by omega) d e h
  refine ⟨?_,low p⟩
  intro hp
  by_contra h
  let D := insert p (fiveOrbits k)
  have hh : ∀ z ∈ D, Many k z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hp
    · exact low _ hz
  have hcard : (Finset.univ : Finset (Fin 5)).card * (30*k) < D.card := by
    simp [D,Finset.card_insert_of_notMem h,fiveOrbits_card k hk]
  obtain ⟨v,_,hv⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=tag) (fun _ _ => Finset.mem_univ _) hcard
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hv)
  obtain ⟨hd,hq⟩ := Finset.mem_filter.mp hq
  have sub : D.filter (fun x => tag x=v) ⊆ orbitFinset k q := by
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact sameOrbit hk (hh x hx) (hh q hd) (he.trans hq.symm)
  have hc := Finset.card_le_card sub
  rw [orbitFinset_card k hk q (hh q hd).2.1] at hc
  exact (not_lt_of_ge hc) hv

lemma oddSeven {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    meetingPoints (30*k) 7 = (orbitFinset k pOrbit3 : Set ℂ) := by
  have g := (pOrbit_ge_6_7_odd k hk).2.2.1
  have j := pOrbit_in_gonInterior k hk pOrbit3 (by simp)
  have hq : Many k pOrbit3 := ⟨j.1,j.2,by omega⟩
  have ht : ∀ p, Many k p → 7 ≤ numDiagonalsThrough (30*k) p → tag p=0 := by
    intro p hp h
    exact tagSeven ((show Odd 15 by decide).mul ho) (manyInfo hk hp) (by rw [← mul_assoc]; exact h)
  ext p
  change (p ∈ gonInterior (30*k) ∧ p≠0 ∧ numDiagonalsThrough (30*k) p=7) ↔ p ∈ orbitFinset k pOrbit3
  constructor
  · rintro ⟨h1,h2,h3⟩
    have hp : Many k p := ⟨h1,h2,by omega⟩
    exact sameOrbit hk hp hq ((ht p hp h3.ge).trans (ht _ hq g).symm)
  · intro h
    obtain ⟨a,b,c⟩ := orbitFinset_mem_props k hk pOrbit3 (pOrbit_norm_lt_cos k hk).2.2.1 j.2 7 g p h
    exact ⟨a,b,le_antisymm (atMost hk a b) c⟩

lemma sixDiff {k : ℕ} (hk : 0 < k) :
    meetingPoints (30*k) 6 = (fiveOrbits k : Set ℂ) \ meetingPoints (30*k) 7 := by
  ext p
  rw [Set.mem_sdiff,Finset.mem_coe,← allFive hk]
  change (p ∈ gonInterior (30*k) ∧ p≠0 ∧ numDiagonalsThrough (30*k) p=6) ↔
    Many k p ∧ ¬ (p ∈ gonInterior (30*k) ∧ p≠0 ∧ numDiagonalsThrough (30*k) p=7)
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b,c.ge⟩,fun hn => by have := hn.2.2; omega⟩
  · rintro ⟨⟨a,b,c⟩,hn⟩
    have ne : numDiagonalsThrough (30*k) p≠7 := fun e => hn ⟨a,b,e⟩
    have := atMost hk a b
    exact ⟨a,b,by omega⟩

lemma evenSeven {k : ℕ} (hk : 0 < k) (he : Even k) :
    meetingPoints (30*k) 7 = (fiveOrbits k : Set ℂ) := by
  ext p
  constructor
  · rintro ⟨a,b,c⟩
    exact (allFive hk).mp ⟨a,b,by omega⟩
  · intro hp
    obtain ⟨a,b,c,d,e⟩ := pOrbit_ge_7_even k hk he
    obtain ⟨h1,h2,h3⟩ := orbitLower hk 7 a b c d e hp
    exact ⟨h1,h2,le_antisymm (atMost hk h1 h2) h3⟩

end
end OMA.A101364.PR.Cross

namespace OMA.A101364.Bridge

open Classical
open OMA.A101364.PR OMA.A101364.PR.Cross

private lemma vertex_eq_pr (n : ℕ) (j : ZMod n) :
    OMA.S_oeis_a101364.vertex n j = OMA.A101364.PR.vertex n j.val := rfl

private lemma sin_chord_identity (a b c : ℝ) :
    Real.sin (c - b) - Real.sin (c - a) + Real.sin (b - a) =
      -4 * Real.sin ((b - a) / 2) * Real.sin ((c - a) / 2) * Real.sin ((b - c) / 2) := by
  have h1 : Real.sin (c - b) - Real.sin (c - a) =
      2 * Real.sin ((a - b) / 2) * Real.cos ((2 * c - a - b) / 2) := by
    have := Real.sin_sub_sin (c - b) (c - a)
    have harg1 : (c - b - (c - a)) / 2 = (a - b) / 2 := by ring
    have harg2 : (c - b + (c - a)) / 2 = (2 * c - a - b) / 2 := by ring
    rw [harg1, harg2] at this
    linarith
  have h2 : Real.sin (b - a) = 2 * Real.sin ((b - a) / 2) * Real.cos ((b - a) / 2) := by
    have := Real.sin_two_mul ((b - a) / 2)
    have harg : 2 * ((b - a) / 2) = b - a := by ring
    rw [harg] at this
    exact this
  have h3 : Real.sin ((a - b) / 2) = -Real.sin ((b - a) / 2) := by
    have harg : (a - b) / 2 = -((b - a) / 2) := by ring
    rw [harg, Real.sin_neg]
  have h4 : Real.cos ((b - a) / 2) - Real.cos ((2 * c - a - b) / 2) =
      -2 * Real.sin ((c - a) / 2) * Real.sin ((b - c) / 2) := by
    have := Real.cos_sub_cos ((b - a) / 2) ((2 * c - a - b) / 2)
    have harg1 : ((b - a) / 2 + (2 * c - a - b) / 2) / 2 = (c - a) / 2 := by ring
    have harg2 : ((b - a) / 2 - (2 * c - a - b) / 2) / 2 = (b - c) / 2 := by ring
    rw [harg1, harg2] at this
    linarith
  calc Real.sin (c - b) - Real.sin (c - a) + Real.sin (b - a)
      = 2 * Real.sin ((b - a) / 2) * (Real.cos ((b - a) / 2) - Real.cos ((2 * c - a - b) / 2)) := by
        rw [h1, h2, h3]; ring
    _ = -4 * Real.sin ((b - a) / 2) * Real.sin ((c - a) / 2) * Real.sin ((b - c) / 2) := by
        rw [h4]; ring

private lemma im_mul_conj_exp (a b c : ℝ) :
    ((Complex.exp ((c : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)) *
      star (Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I))).im =
      Real.sin (c - b) - Real.sin (c - a) + Real.sin (b - a) := by
  have hc1 : star (Complex.exp ((b : ℂ) * Complex.I)) = Complex.exp ((-b : ℝ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_neg, neg_mul]
  have hc2 : star (Complex.exp ((a : ℂ) * Complex.I)) = Complex.exp ((-a : ℝ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_neg, neg_mul]
  rw [star_sub, hc1, hc2]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
  ring

private lemma vertex_eq_exp_real (n m : ℕ) :
    OMA.A101364.PR.vertex n m =
      Complex.exp (((2 * Real.pi * (m : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold OMA.A101364.PR.vertex
  congr 1
  push_cast
  ring

private lemma im_div_eq (z w : ℂ) :
    (z / w).im = (z * star w).im / Complex.normSq w := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
  rfl

private lemma im_div_vertex_neg (n i j m : ℕ) (hi : i < m) (hm : m < j) (hj : j < n) :
    ((OMA.A101364.PR.vertex n m - OMA.A101364.PR.vertex n i) /
      (OMA.A101364.PR.vertex n j - OMA.A101364.PR.vertex n i)).im < 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hvne : OMA.A101364.PR.vertex n j - OMA.A101364.PR.vertex n i ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have := (OMA.A101364.PR.vertex_eq_iff n j i hj (by omega)).mp heq
    omega
  rw [im_div_eq]
  apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr hvne)
  rw [vertex_eq_exp_real, vertex_eq_exp_real, vertex_eq_exp_real, im_mul_conj_exp, sin_chord_identity]
  have hba1 : 0 < (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 := by
    have hij : (i : ℝ) < (j : ℝ) := by exact_mod_cast (show i < j by omega)
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (i : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hba2 : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 < Real.pi := by
    have hjlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (i : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hca1 : 0 < (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 := by
    have him : (i : ℝ) < (m : ℝ) := by exact_mod_cast hi
    have : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((m : ℝ) - (i : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hca2 : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 < Real.pi := by
    have hmlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast (show m < n by omega)
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((m : ℝ) - (i : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hbc1 : 0 < (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 := by
    have hmj : (m : ℝ) < (j : ℝ) := by exact_mod_cast hm
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (m : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hbc2 : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 < Real.pi := by
    have hjlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (m : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hs1 := Real.sin_pos_of_pos_of_lt_pi hba1 hba2
  have hs2 := Real.sin_pos_of_pos_of_lt_pi hca1 hca2
  have hs3 := Real.sin_pos_of_pos_of_lt_pi hbc1 hbc2
  nlinarith [mul_pos hs1 hs2]

private lemma im_div_vertex_pos_gt (n i j m : ℕ) (hi : i < j) (hj : j < m) (hm : m < n) :
    0 < ((OMA.A101364.PR.vertex n m - OMA.A101364.PR.vertex n i) /
      (OMA.A101364.PR.vertex n j - OMA.A101364.PR.vertex n i)).im := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hvne : OMA.A101364.PR.vertex n j - OMA.A101364.PR.vertex n i ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have := (OMA.A101364.PR.vertex_eq_iff n j i (by omega) (by omega)).mp heq
    omega
  rw [im_div_eq]
  apply div_pos _ (Complex.normSq_pos.mpr hvne)
  rw [vertex_eq_exp_real, vertex_eq_exp_real, vertex_eq_exp_real, im_mul_conj_exp, sin_chord_identity]
  have hba1 : 0 < (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 := by
    have hij : (i : ℝ) < (j : ℝ) := by exact_mod_cast hi
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (i : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hba2 : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 < Real.pi := by
    have hjlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (show j < n by omega)
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (i : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hca1 : 0 < (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 := by
    have him : (i : ℝ) < (m : ℝ) := by exact_mod_cast (show i < m by omega)
    have : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((m : ℝ) - (i : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hca2 : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 < Real.pi := by
    have hmlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((m : ℝ) - (i : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hcb1 : 0 < (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) / 2 := by
    have hjm : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj
    have : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) / 2 =
        Real.pi * ((m : ℝ) - (j : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hcb2 : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) / 2 < Real.pi := by
    have hmlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) / 2 =
        Real.pi * ((m : ℝ) - (j : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hs1 := Real.sin_pos_of_pos_of_lt_pi hba1 hba2
  have hs2 := Real.sin_pos_of_pos_of_lt_pi hca1 hca2
  have hs3 : Real.sin ((2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2) < 0 := by
    have hneg : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 =
        -((2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) / 2) := by ring
    rw [hneg, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi hcb1 hcb2]
  nlinarith [mul_pos hs1 hs2]

private lemma im_div_vertex_pos_lt (n i j m : ℕ) (hm : m < i) (hi : i < j) (hj : j < n) :
    0 < ((OMA.A101364.PR.vertex n m - OMA.A101364.PR.vertex n i) /
      (OMA.A101364.PR.vertex n j - OMA.A101364.PR.vertex n i)).im := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hvne : OMA.A101364.PR.vertex n j - OMA.A101364.PR.vertex n i ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have := (OMA.A101364.PR.vertex_eq_iff n j i hj (by omega)).mp heq
    omega
  rw [im_div_eq]
  apply div_pos _ (Complex.normSq_pos.mpr hvne)
  rw [vertex_eq_exp_real, vertex_eq_exp_real, vertex_eq_exp_real, im_mul_conj_exp, sin_chord_identity]
  have hba1 : 0 < (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 := by
    have hij : (i : ℝ) < (j : ℝ) := by exact_mod_cast hi
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (i : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hba2 : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 < Real.pi := by
    have hjlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (i : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hac1 : 0 < (2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 := by
    have hmi : (m : ℝ) < (i : ℝ) := by exact_mod_cast hm
    have : (2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 =
        Real.pi * ((i : ℝ) - (m : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hac2 : (2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 < Real.pi := by
    have hilt : (i : ℝ) < (n : ℝ) := by exact_mod_cast (show i < n by omega)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have : (2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 =
        Real.pi * ((i : ℝ) - (m : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hbc1 : 0 < (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 := by
    have hmj : (m : ℝ) < (j : ℝ) := by exact_mod_cast (show m < j by omega)
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (m : ℝ)) / n := by ring
    rw [this]; exact div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos
  have hbc2 : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 < Real.pi := by
    have hjlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have : (2 * Real.pi * (j : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2 =
        Real.pi * ((j : ℝ) - (m : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hs1 := Real.sin_pos_of_pos_of_lt_pi hba1 hba2
  have hs3 := Real.sin_pos_of_pos_of_lt_pi hbc1 hbc2
  have hs2 : Real.sin ((2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2) < 0 := by
    have hneg : (2 * Real.pi * (m : ℝ) / n - 2 * Real.pi * (i : ℝ) / n) / 2 =
        -((2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (m : ℝ) / n) / 2) := by ring
    rw [hneg, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi hac1 hac2]
  nlinarith [mul_pos hs1 hs3]

private lemma mem_convexHull_triple {C : Set ℂ} (hC : Convex ℝ C)
    {u v w : ℂ} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    a • u + b • v + c • w ∈ C := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    simpa [ha0, hb0, hc1] using hw
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have h1 : (a / (a + b)) • u + (b / (a + b)) • v ∈ C :=
      hC hu hv (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
        (by rw [← add_div, div_self hab])
    have h2 : (a + b) • ((a / (a + b)) • u + (b / (a + b)) • v) + c • w ∈ C :=
      hC h1 hw hab_pos.le hc hsum
    have heq : (a + b) • ((a / (a + b)) • u + (b / (a + b)) • v) + c • w =
        a • u + b • v + c • w := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab, mul_div_cancel₀ _ hab]
    rwa [heq] at h2

private lemma open_diag_mem_gonInterior {n i j : ℕ} (hdiag : isDiagonalEnds n i j)
    {z : ℂ} (hseg : z ∈ diagonalSegment n i j) (hnorm : ‖z‖ < 1) :
    z ∈ gonInterior n := by
  rcases hdiag with ⟨hi, hj, hij, hne1, hne2⟩
  rcases hseg with ⟨s, t, hs, ht, hst, hz⟩
  have ht0 : 0 < t := by
    by_contra h
    have ht' : t = 0 := le_antisymm (not_lt.mp h) ht
    have hs' : s = 1 := by linarith
    rw [ht', hs', one_smul, zero_smul, add_zero] at hz
    rw [← hz, vertex_norm] at hnorm
    exact lt_irrefl 1 hnorm
  have ht1 : t < 1 := by
    by_contra h
    have hs' : s = 0 := by linarith
    have ht' : t = 1 := by linarith
    rw [ht', hs', one_smul, zero_smul, zero_add] at hz
    rw [← hz, vertex_norm] at hnorm
    exact lt_irrefl 1 hnorm
  let C : Set ℂ := convexHull ℝ (Set.range fun k : Fin n => OMA.A101364.PR.vertex n k.val)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hv_mem : ∀ m < n, OMA.A101364.PR.vertex n m ∈ C := fun m hm =>
    subset_convexHull ℝ _ ⟨⟨m, hm⟩, rfl⟩
  let vi := OMA.A101364.PR.vertex n i
  let vj := OMA.A101364.PR.vertex n j
  have hvne : vj - vi ≠ 0 := by
    intro h
    have := (OMA.A101364.PR.vertex_eq_iff n j i hj hi).mp (sub_eq_zero.mp h)
    omega
  -- Pick witness vertex a strictly between i and j, and b on the other arc
  let aIdx : ℕ := i + 1
  have ha_lt : aIdx < j := by omega
  have ha_n : aIdx < n := by omega
  let va := OMA.A101364.PR.vertex n aIdx
  have hwa_im : ((va - vi) / (vj - vi)).im < 0 :=
    im_div_vertex_neg n i j aIdx (by omega) ha_lt hj
  have hvb_ex : ∃ vb ∈ C, 0 < ((vb - vi) / (vj - vi)).im := by
    by_cases hjn : j + 1 < n
    · exact ⟨OMA.A101364.PR.vertex n (j + 1), hv_mem (j + 1) hjn,
        im_div_vertex_pos_gt n i j (j + 1) hij (by omega) hjn⟩
    · have hi0 : 0 < i := by omega
      exact ⟨OMA.A101364.PR.vertex n 0, hv_mem 0 (by omega),
        im_div_vertex_pos_lt n i j 0 hi0 hij hj⟩
  rcases hvb_ex with ⟨vb, hvb_mem, hwb_im⟩
  let wa := (va - vi) / (vj - vi)
  let wb := (vb - vi) / (vj - vi)
  have hwa_neg : wa.im < 0 := hwa_im
  have hwa_pos : 0 < -wa.im := by linarith
  have hwb_pos : 0 < wb.im := hwb_im
  let M : ℝ := 1 + |wa.re| / (-wa.im) + 1 / (-wa.im) + |wb.re| / wb.im + 1 / wb.im
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min t (1 - t) / (2 * M)
  have hδ_pos : 0 < δ := div_pos (lt_min ht0 (by linarith)) (by positivity)
  have hδ_lt_t : δ * M < t := by
    have : δ * M = min t (1 - t) / 2 := by
      dsimp [δ]; field_simp [hM_pos.ne']
    rw [this]; linarith [min_le_left t (1 - t)]
  have hδ_lt_s : δ * M < 1 - t := by
    have : δ * M = min t (1 - t) / 2 := by
      dsimp [δ]; field_simp [hM_pos.ne']
    rw [this]; linarith [min_le_right t (1 - t)]
  let r : ℝ := δ * ‖vj - vi‖
  have hr_pos : 0 < r := mul_pos hδ_pos (norm_pos_iff.mpr hvne)
  rw [gonInterior, mem_interior]
  refine ⟨Metric.ball z r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
  intro p hp
  rw [Metric.mem_ball, Complex.dist_eq] at hp
  let q : ℂ := (p - vi) / (vj - vi)
  have hqz : q - (t : ℂ) = (p - z) / (vj - vi) := by
    have hzt : z - vi = (t : ℂ) * (vj - vi) := by
      rw [← hz, Complex.real_smul, Complex.real_smul]
      have : (s : ℂ) = 1 - (t : ℂ) := by exact_mod_cast (show s = 1 - t by linarith)
      rw [this]; ring
    dsimp [q]
    have hnum : p - vi - (t : ℂ) * (vj - vi) = p - z := by linear_combination hzt
    rw [← hnum, eq_div_iff hvne, sub_mul, div_mul_cancel₀ _ hvne]
  have hq_norm : ‖q - (t : ℂ)‖ < δ := by
    rw [hqz, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hvne)).mpr hp
  have hqx : |q.re - t| < δ := by
    have := Complex.abs_re_le_norm (q - (t : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    exact lt_of_le_of_lt this hq_norm
  have hqy : |q.im| < δ := by
    have := Complex.abs_im_le_norm (q - (t : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    exact lt_of_le_of_lt this hq_norm
  have hp_of_comb : ∀ (w_pt : ℂ) (a b c : ℝ),
      a + b + c = 1 → q = (b : ℂ) + (c : ℂ) * ((w_pt - vi) / (vj - vi)) →
      p = a • vi + b • vj + c • w_pt := by
    intro w_pt a b c hsum hqeq
    have h1 : p - vi = q * (vj - vi) := by
      dsimp [q]; rw [div_mul_cancel₀ _ hvne]
    rw [hqeq, add_mul, mul_assoc, div_mul_cancel₀ _ hvne] at h1
    have ha' : (a : ℂ) = 1 - (b : ℂ) - (c : ℂ) := by
      exact_mod_cast (show a = 1 - b - c by linarith)
    simp only [Complex.real_smul, ha']
    linear_combination h1
  by_cases hy : q.im ≤ 0
  · let c : ℝ := q.im / wa.im
    let b : ℝ := q.re - c * wa.re
    let a : ℝ := 1 - b - c
    have hc0 : 0 ≤ c := div_nonneg_of_nonpos hy hwa_neg.le
    have hc_le : c ≤ δ * (1 / (-wa.im)) := by
      have : c = (-q.im) / (-wa.im) := by dsimp [c]; field_simp [hwa_neg.ne]
      rw [this, mul_one_div]
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith [(abs_lt.mp hqy).1]
    have hcb_le : |c * wa.re| ≤ δ * (|wa.re| / (-wa.im)) := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc c * |wa.re| ≤ (δ * (1 / (-wa.im))) * |wa.re| :=
            mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
        _ = δ * (|wa.re| / (-wa.im)) := by ring
    have hM_bound1 : δ + δ * (|wa.re| / (-wa.im)) + δ * (1 / (-wa.im)) ≤ δ * M := by
      have hnonneg : 0 ≤ |wb.re| / wb.im + 1 / wb.im := by positivity
      dsimp [M]; nlinarith
    have hb0 : 0 ≤ b := by
      have h1 := (abs_lt.mp hqx).1
      have h2 := (abs_le.mp hcb_le).2
      dsimp [b]; linarith
    have ha0 : 0 ≤ a := by
      have h1 := (abs_lt.mp hqx).2
      have h2 := (abs_le.mp hcb_le).1
      dsimp [a, b]; linarith
    have hqeq : q = (b : ℂ) + (c : ℂ) * wa := by
      apply Complex.ext
      · simp [b]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_add, zero_mul, add_zero]
        dsimp [c]; field_simp [hwa_neg.ne]
    rw [hp_of_comb va a b c (by dsimp [a]; ring) hqeq]
    exact mem_convexHull_triple hC (hv_mem i hi) (hv_mem j hj) (hv_mem aIdx ha_n) ha0 hb0 hc0 (by dsimp [a]; ring)
  · push Not at hy
    let c : ℝ := q.im / wb.im
    let b : ℝ := q.re - c * wb.re
    let a : ℝ := 1 - b - c
    have hc0 : 0 ≤ c := div_nonneg hy.le hwb_pos.le
    have hc_le : c ≤ δ * (1 / wb.im) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ hwb_pos.le
      linarith [(abs_lt.mp hqy).2]
    have hcb_le : |c * wb.re| ≤ δ * (|wb.re| / wb.im) := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc c * |wb.re| ≤ (δ * (1 / wb.im)) * |wb.re| :=
            mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
        _ = δ * (|wb.re| / wb.im) := by ring
    have hM_bound2 : δ + δ * (|wb.re| / wb.im) + δ * (1 / wb.im) ≤ δ * M := by
      have hnonneg : 0 ≤ |wa.re| / (-wa.im) + 1 / (-wa.im) := by
        have : 0 < -wa.im := by linarith
        positivity
      dsimp [M]; nlinarith
    have hb0 : 0 ≤ b := by
      have h1 := (abs_lt.mp hqx).1
      have h2 := (abs_le.mp hcb_le).2
      dsimp [b]; linarith
    have ha0 : 0 ≤ a := by
      have h1 := (abs_lt.mp hqx).2
      have h2 := (abs_le.mp hcb_le).1
      dsimp [a, b]; linarith
    have hqeq : q = (b : ℂ) + (c : ℂ) * wb := by
      apply Complex.ext
      · simp [b]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_add, zero_mul, add_zero]
        dsimp [c]; field_simp [hwb_pos.ne']
    rw [hp_of_comb vb a b c (by dsimp [a]; ring) hqeq]
    exact mem_convexHull_triple hC (hv_mem i hi) (hv_mem j hj) hvb_mem ha0 hb0 hc0 (by dsimp [a]; ring)

private lemma diagCount_eq_numDiagonalsThrough {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    OMA.S_oeis_a101364.diagCount n z = numDiagonalsThrough n z := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  let F : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter
      (fun q : ℕ × ℕ => isDiagonalEnds n q.1 q.2 ∧ z ∈ diagonalSegment n q.1 q.2)
  let S : Set (Sym2 (ZMod n)) :=
    {e : Sym2 (ZMod n) | ∃ i j : ZMod n, e = s(i, j) ∧ OMA.S_oeis_a101364.OnOpenDiagonal n i j z}
  let f : ℕ × ℕ → Sym2 (ZMod n) := fun q => s((q.1 : ZMod n), (q.2 : ZMod n))
  have hS_eq : S = (F.image f : Set (Sym2 (ZMod n))) := by
    ext e
    simp only [S, Finset.mem_coe, Finset.mem_image, Set.mem_setOf_eq, F, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, f]
    constructor
    · rintro ⟨a, b, rfl, hab, ha1b, hb1a, t, ht0, ht1, hzt⟩
      have ha_lt : a.val < n := ZMod.val_lt a
      have hb_lt : b.val < n := ZMod.val_lt b
      have hval_ne : a.val ≠ b.val := fun h => hab (ZMod.val_injective n h)
      have hadj : ∀ x y : ZMod n, x + 1 ≠ y → x.val < y.val → x.val + 1 ≠ y.val := by
        intro x y hxy hlt heq
        apply hxy
        apply ZMod.val_injective n
        have hy_lt : y.val < n := ZMod.val_lt y
        rw [ZMod.val_add, ZMod.val_one, heq, Nat.mod_eq_of_lt hy_lt]
      have hwrap : ∀ x y : ZMod n, y + 1 ≠ x → ¬ (x.val = 0 ∧ y.val + 1 = n) := by
        intro x y hyx ⟨hx0, hyn⟩
        apply hyx
        apply ZMod.val_injective n
        rw [ZMod.val_add, ZMod.val_one, hyn, Nat.mod_self, hx0]
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨(a.val, b.val), ⟨⟨ha_lt, hb_lt⟩, ⟨ha_lt, hb_lt, hlt, hadj a b ha1b hlt, hwrap a b hb1a⟩, ?_⟩, ?_⟩
        · exact ⟨1 - t, t, by linarith, ht0.le, by ring, by rw [← vertex_eq_pr, ← vertex_eq_pr, ← hzt]⟩
        · simp
      · refine ⟨(b.val, a.val), ⟨⟨hb_lt, ha_lt⟩, ⟨hb_lt, ha_lt, hgt, hadj b a hb1a hgt, hwrap b a ha1b⟩, ?_⟩, ?_⟩
        · exact ⟨t, 1 - t, ht0.le, by linarith, by ring, by
            rw [← vertex_eq_pr, ← vertex_eq_pr, add_comm, ← hzt]⟩
        · rw [Sym2.eq_swap]; simp
    · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, ⟨_, _, hij, hne1, hne2⟩, ⟨s, t, hs, ht, hst, hzt⟩⟩, rfl⟩
      refine ⟨(i : ZMod n), (j : ZMod n), rfl, ?_, ?_, ?_, t, ?_, ?_, ?_⟩
      · intro h
        have := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
        omega
      · intro h
        have := congrArg ZMod.val h
        rw [← Nat.cast_add_one, ZMod.val_natCast_of_lt (by omega : i + 1 < n),
          ZMod.val_natCast_of_lt hj] at this
        exact hne1 this
      · intro h
        have := congrArg ZMod.val h
        rw [← Nat.cast_add_one, ZMod.val_natCast, ZMod.val_natCast_of_lt hi] at this
        by_cases hjn : j + 1 < n
        · rw [Nat.mod_eq_of_lt hjn] at this; omega
        · have hjeq : j + 1 = n := by omega
          rw [hjeq, Nat.mod_self] at this
          exact hne2 ⟨this.symm, hjeq⟩
      · by_contra h
        have ht0 : t = 0 := le_antisymm (not_lt.mp h) ht
        have hs1 : s = 1 := by linarith
        rw [ht0, hs1, one_smul, zero_smul, add_zero] at hzt
        rw [← hzt, vertex_norm] at hz
        exact lt_irrefl 1 hz
      · by_contra h
        have hs0 : s = 0 := by linarith
        have ht1 : t = 1 := by linarith
        rw [ht1, hs0, one_smul, zero_smul, zero_add] at hzt
        rw [← hzt, vertex_norm] at hz
        exact lt_irrefl 1 hz
      · rw [vertex_eq_pr, vertex_eq_pr, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj]
        have hs' : s = 1 - t := by linarith
        rw [← hzt, hs']
  have hf_inj : Set.InjOn f (F : Set (ℕ × ℕ)) := by
    intro q1 hq1 q2 hq2 heq
    simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq1 hq2
    have h1 := Sym2.eq_iff.mp heq
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt hq1.1.1, ZMod.val_natCast_of_lt hq2.1.1] at ha'
      rw [ZMod.val_natCast_of_lt hq1.1.2, ZMod.val_natCast_of_lt hq2.1.2] at hb'
      exact Prod.ext ha' hb'
    · have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt hq1.1.1, ZMod.val_natCast_of_lt hq2.1.2] at ha'
      rw [ZMod.val_natCast_of_lt hq1.1.2, ZMod.val_natCast_of_lt hq2.1.1] at hb'
      have := hq1.2.1.2.2.1
      have := hq2.2.1.2.2.1
      omega
  change S.ncard = F.card
  rw [hS_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hf_inj]

private lemma mem_gonInterior_of_pos_numDiagonals {n : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (hpos : 0 < numDiagonalsThrough n z) : z ∈ gonInterior n := by
  obtain ⟨⟨i, j⟩, hmem⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter] at hmem
  exact open_diag_mem_gonInterior hmem.2.1 hmem.2.2 hz

private lemma interiorPointsWithMult_eq_meetingPoints {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) :
    OMA.S_oeis_a101364.interiorPointsWithMult n m = meetingPoints n m := by
  ext z
  simp only [OMA.S_oeis_a101364.interiorPointsWithMult, meetingPoints, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hz0, hnorm, hcnt⟩
    rw [diagCount_eq_numDiagonalsThrough hn hnorm] at hcnt
    exact ⟨mem_gonInterior_of_pos_numDiagonals hnorm (by omega), hz0, hcnt⟩
  · rintro ⟨hint, hz0, hcnt⟩
    have hnorm : ‖z‖ < 1 := smallNorm hint
    rw [diagCount_eq_numDiagonalsThrough hn hnorm]
    exact ⟨hz0, hnorm, hcnt⟩

theorem solution : type_of% @OMA.S_oeis_a101364.main := by
  intro k hk
  have hk0 : 0 < k := by omega
  have hn3 : 3 ≤ 30 * k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro z hz0 hnorm
    rw [diagCount_eq_numDiagonalsThrough hn3 hnorm]
    by_cases hpos : 0 < numDiagonalsThrough (30 * k) z
    · exact atMost hk0 (mem_gonInterior_of_pos_numDiagonals hnorm hpos) hz0
    · omega
  · intro ho
    rw [interiorPointsWithMult_eq_meetingPoints hn3 (by norm_num),
      interiorPointsWithMult_eq_meetingPoints hn3 (by norm_num),
      sixDiff hk0, oddSeven hk0 ho]
    have sub : orbitFinset k pOrbit3 ⊆ fiveOrbits k := by
      intro p hp
      simp only [fiveOrbits, Finset.mem_union]
      exact .inl (.inl (.inr hp))
    have ne := (pOrbit_in_gonInterior k hk0 pOrbit3 (by simp)).2
    rw [← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_sdiff_of_subset sub, orbitFinset_card k hk0 _ ne, fiveOrbits_card k hk0,
      show 5 * (30 * k) - 30 * k = 4 * (30 * k) by omega]
    exact ⟨by push_cast; rfl, rfl⟩
  · intro he
    rw [interiorPointsWithMult_eq_meetingPoints hn3 (by norm_num),
      interiorPointsWithMult_eq_meetingPoints hn3 (by norm_num),
      sixDiff hk0, evenSeven hk0 he, sdiff_self, Set.bot_eq_empty,
      Set.encard_coe_eq_coe_finsetCard, fiveOrbits_card k hk0]
    exact ⟨rfl, rfl⟩

end OMA.A101364.Bridge

theorem OMA.solution : type_of% @OMA.S_oeis_a101364.main := OMA.A101364.Bridge.solution
