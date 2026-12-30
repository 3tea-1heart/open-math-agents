import OMAReductions.R_oeis_a084827_R1

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A084827
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/175412
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384237

/-!
A finite obstruction for packing unit balls inside another ball.

A reflection puts a farthest center on the negative vertical axis. Sort
by height. It is enough to enumerate the horizontal grid cells, with
the first pair of indices fixed to zero. A half-open cell [x,x+1)
has distance max x (-1-x) to the origin, understood as an infimum.

Scale by M and bound the available radius strictly by D. A label is a
strict lower bound on the scaled height. It can start at the lower
surface, copy an earlier bound, or advance by an integer distance. An
obstruction ends when a label reaches the upper surface of its column.
All label and cell variables at a fixed M,D lie in finite intervals.
-/

namespace OMA.R_oeis_a084827_R1_H2_R2

open OMA.S_oeis_a084827
open scoped RealInnerProductSpace

private lemma arrange (K : ℕ) (R : ℝ) (pack : Packable R (K+1)) :
    ∃ c : Fin (K+1) → EuclideanSpace ℝ (Fin 3),
      c 0 0 = 0 ∧ c 0 1 = 0 ∧ Monotone (fun i => c i 2) ∧
      (∀ i, ‖c i‖ + 1 ≤ R) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) := by
  obtain ⟨c,hc,hs⟩ := pack
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) Finset.univ_nonempty
  let b : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 2 (-‖c a‖)
  have hb : ‖c a‖ = ‖b‖ := by simp [b]
  let f := (Submodule.span ℝ {c a - b})ᗮ.reflection
  have turn : f (c a) = b := Submodule.reflection_sub hb
  let order := Tuple.sort (fun i => f (c i) 2)
  let d (i) := f (c (order i))
  have sorted : Monotone (fun i => d i 2) := Tuple.monotone_sort (fun i => f (c i) 2)
  have hz : d 0 2 ≤ -‖c a‖ := by
    have h := sorted (show (0 : Fin (K+1)) ≤ order.symm a from Fin.zero_le _)
    simpa [d, turn, b] using h
  have hn : ‖d 0‖ ≤ ‖c a‖ := by
    simpa only [d, LinearIsometryEquiv.norm_map] using ha (order 0) (Finset.mem_univ _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  have hz2 : ‖c a‖^2 ≤ (d 0 2)^2 := by
    rw [← neg_sq (d 0 2)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  refine ⟨d, ?_, ?_, sorted, ?_, ?_⟩
  · nlinarith [sq_nonneg (d 0 1)]
  · nlinarith [sq_nonneg (d 0 0)]
  · intro i
    simpa only [d, LinearIsometryEquiv.norm_map] using hc (order i)
  · intro i j h
    dsimp only [d]
    rw [f.isometry.dist_eq]
    exact hs (order i) (order j) (order.injective.ne h)

private lemma near (u : ℝ) : (↑(max ⌊u⌋ (-1 - ⌊u⌋)) : ℝ)^2 ≤ u^2 := by
  have hl := Int.floor_le u
  have hu := Int.lt_floor_add_one u
  have h : 0 ≤ max ⌊u⌋ (-1 - ⌊u⌋) := by omega
  rw [← sq_abs u]
  apply pow_le_pow_left₀ (by exact_mod_cast h)
  push_cast
  exact max_le (hl.trans (le_abs_self _)) (by linarith [neg_le_abs u])

private lemma far (u v : ℝ) :
    (u-v)^2 < ((↑(|⌊u⌋ - ⌊v⌋| : ℤ) : ℝ) + 1)^2 := by
  have ha := Int.floor_le u
  have hb := Int.lt_floor_add_one u
  have hc := Int.floor_le v
  have hd := Int.lt_floor_add_one v
  push_cast
  apply sq_lt_sq.mpr
  rw [abs_of_pos (by positivity : 0 < |(⌊u⌋ : ℝ) - ⌊v⌋| + 1), abs_lt]
  constructor <;> linarith [le_abs_self ((⌊u⌋:ℝ) - ⌊v⌋), neg_le_abs ((⌊u⌋:ℝ) - ⌊v⌋)]

private lemma exclude (v K : ℕ)
    (cert : ∃ M D : ℕ, 0 < M ∧ v * M^3 < (M+D)^3 ∧
      ∀ x y : Fin (K+1) → ℤ, x 0 = 0 → y 0 = 0 →
        (∀ i, (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 < (D:ℤ)^2) →
        ∃ w : Fin (K+1) → ℤ, (∀ i, |w i| ≤ (D:ℤ)) ∧
          (∃ i, 0 ≤ w i ∧ (D:ℤ)^2 ≤
            (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 + (w i)^2) ∧
          ∀ i, (w i ≤ 0 ∧ (D:ℤ)^2 ≤
            (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 + (w i)^2) ∨
            ∃ j, j < i ∧ (w j = w i ∨ w j < w i ∧
              (|x i - x j| + 1)^2 + (|y i - y j| + 1)^2 + (w i-w j)^2 ≤ (2*(M:ℤ))^2)) :
    ¬ Packable ((v:ℝ)^((1:ℝ)/3)) (K+1) := by
  obtain ⟨M,D,hm,hd,C⟩ := cert
  intro pack
  obtain ⟨c,hx,hy,mono,hc,hs⟩ := arrange _ _ pack
  let e := (v:ℝ)^((1:ℝ)/3)
  have he : e^3 = v := by
    simpa only [e, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (v:ℝ)) (by positivity) (by decide : (3:ℕ) ≠ 0)
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have size : e*M < (M:ℝ)+D := by
    have h : (e*M)^3 < ((M:ℝ)+D)^3 := by
      rw [mul_pow, he]
      exact_mod_cast hd
    exact lt_of_not_ge (fun bad => h.not_ge (pow_le_pow_left₀ (by positivity) bad 3))
  let p (i : Fin (K+1)) (t : Fin 3) := c i t * (M:ℝ)
  let x i := ⌊p i 0⌋
  let y i := ⌊p i 1⌋
  let r i := (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2
  have cap (i) : (r i : ℝ) + (p i 2)^2 < (D:ℝ)^2 := by
    have h : ‖c i‖ * M < D := by
      have t : ‖c i‖ + 1 ≤ e := hc i
      linarith [mul_le_mul_of_nonneg_right t hm'.le]
    have u := pow_lt_pow_left₀ h (mul_nonneg (norm_nonneg _) hm'.le) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at u
    have b : (p i 0)^2 + (p i 1)^2 + (p i 2)^2 < (D:ℝ)^2 := by
      dsimp only [p]
      linear_combination u
    unfold r x y
    rw [Int.cast_add, Int.cast_pow, Int.cast_pow]
    linarith only [b, near (p i 0), near (p i 1)]
  have valid (i) : r i < (D:ℤ)^2 := by
    have t : (r i:ℝ) < (D:ℝ)^2 := by linarith [cap i, sq_nonneg (p i 2)]
    exact_mod_cast t
  obtain ⟨w,_,⟨a,ha,top⟩,step⟩ := C x y (by simp [x,p,hx]) (by simp [y,p,hy]) valid
  have face (i) (bound : (D:ℤ)^2 ≤ r i + (w i)^2) :
      (p i 2)^2 < (w i:ℝ)^2 := by
    have t : (D:ℝ)^2 ≤ (r i:ℝ) + (w i:ℝ)^2 := by exact_mod_cast bound
    linarith only [cap i,t]
  have lower (i) : (w i:ℝ) < p i 2 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases step i with ⟨hi,bot⟩ | ⟨j,hj,opt⟩
      · have hi' : (w i:ℝ) ≤ 0 := by exact_mod_cast hi
        have := sq_lt_sq.mp (face i bot)
        rw [abs_of_nonpos hi', abs_lt] at this
        linarith [this.1]
      have vz : p j 2 ≤ p i 2 := mul_le_mul_of_nonneg_right (mono hj.le) hm'.le
      rcases opt with equal|⟨inc,gap⟩
      · rw [← equal]
        exact (ih j hj).trans_le vz
      have sep := pow_le_pow_left₀ (by norm_num) (hs i j hj.ne') 2
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at sep
      simp only [Real.dist_eq, sq_abs] at sep
      have dist : (2*(M:ℝ))^2 ≤ (p i 0 - p j 0)^2 + (p i 1 - p j 1)^2 + (p i 2 - p j 2)^2 := by
        dsimp only [p]
        linear_combination (M:ℝ)^2 * sep
      have h : (↑(|x i - x j|:ℤ) + (1:ℝ))^2 + (↑(|y i - y j|:ℤ) + (1:ℝ))^2 +
          ((w i:ℝ) - w j)^2 ≤ (2*(M:ℝ))^2 := by exact_mod_cast gap
      have rise : ((w i:ℝ) - w j)^2 < (p i 2 - p j 2)^2 := by
        dsimp only [x,y] at h
        linarith only [h,dist,far (p i 0) (p j 0),far (p i 1) (p j 1)]
      have grow := sq_lt_sq.mp rise
      rw [abs_of_nonneg (sub_nonneg.mpr vz), abs_lt] at grow
      linarith only [ih j hj, grow.2]
  have t : 0 ≤ (w a:ℝ) := by exact_mod_cast ha
  exact (face a top).not_ge (pow_le_pow_left₀ t (lower a).le 2)

def H1 : Prop := ∀ v ∈ ([29, 31, 33, 35, 36, 38, 41, 42, 45, 47, 50] : List ℕ),
    ∃ M D : ℕ, 0 < M ∧ v * M^3 < (M+D)^3 ∧
      ∀ x y : Fin (data.getD (v-1) 0 + 1) → ℤ, x 0 = 0 → y 0 = 0 →
        (∀ i, (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 < (D:ℤ)^2) →
        ∃ w : Fin (data.getD (v-1) 0 + 1) → ℤ, (∀ i, |w i| ≤ (D:ℤ)) ∧
          (∃ i, 0 ≤ w i ∧ (D:ℤ)^2 ≤
            (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 + (w i)^2) ∧
          ∀ i, (w i ≤ 0 ∧ (D:ℤ)^2 ≤
            (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 + (w i)^2) ∨
            ∃ j, j < i ∧ (w j = w i ∨ w j < w i ∧
              (|x i - x j| + 1)^2 + (|y i - y j| + 1)^2 + (w i-w j)^2 ≤ (2*(M:ℤ))^2)

def H2 : Prop := ∀ v ∈ ([52, 55, 56, 58, 60, 61, 63, 64, 66, 68, 69, 71, 75, 77, 79, 82, 84, 85] : List ℕ),
    ∃ M D : ℕ, 0 < M ∧ v * M^3 < (M+D)^3 ∧
      ∀ x y : Fin (data.getD (v-1) 0 + 1) → ℤ, x 0 = 0 → y 0 = 0 →
        (∀ i, (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 < (D:ℤ)^2) →
        ∃ w : Fin (data.getD (v-1) 0 + 1) → ℤ, (∀ i, |w i| ≤ (D:ℤ)) ∧
          (∃ i, 0 ≤ w i ∧ (D:ℤ)^2 ≤
            (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 + (w i)^2) ∧
          ∀ i, (w i ≤ 0 ∧ (D:ℤ)^2 ≤
            (max (x i) (-1 - x i))^2 + (max (y i) (-1 - y i))^2 + (w i)^2) ∨
            ∃ j, j < i ∧ (w j = w i ∨ w j < w i ∧
              (|x i - x j| + 1)^2 + (|y i - y j| + 1)^2 + (w i-w j)^2 ≤ (2*(M:ℤ))^2)

theorem main : H1 → H2 → OMA.R_oeis_a084827_R1.H2 := by
  intro a b v hv
  have e : v ∈ ([29, 31, 33, 35, 36, 38, 41, 42, 45, 47, 50] : List ℕ) ++ ([52, 55, 56, 58, 60, 61, 63, 64, 66, 68, 69, 71, 75, 77, 79, 82, 84, 85] : List ℕ) := hv
  rcases List.mem_append.mp e with h|h
  · exact exclude v (data.getD (v-1) 0) (a v h)
  exact exclude v (data.getD (v-1) 0) (b v h)

end OMA.R_oeis_a084827_R1_H2_R2
