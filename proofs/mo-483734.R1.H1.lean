import OMAReductions.R_mo_483734_R1

-- Credit: @jarrettbranch
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/483734
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251710
/-!
Formalize the periodic cube bound in the reduction. At unit distance
equal residues would force equal floors. The sum of squared coordinate
differences after scaling by n+1 would then be at most n.
-/

namespace UnitCubeBound
open OMA.S_mo_483734

private theorem floors (n : ℕ) (x y : ℝ)
    (h : (⌊x⌋ : ZMod (n+2)) = (⌊y⌋ : ZMod (n+2)))
    (hb : y - x ≤ (n : ℝ) + 1) : ⌊y⌋ ≤ ⌊x⌋ := by
  by_contra! lt
  have hd := ((ZMod.intCast_eq_intCast_iff _ _ _).mp h).dvd
  have hz : ((n+2 : ℕ) : ℤ) ≤ ⌊y⌋ - ⌊x⌋ := Int.le_of_dvd (sub_pos.mpr lt) hd
  have hr : (n:ℝ)+2 ≤ (⌊y⌋:ℝ) - (⌊x⌋:ℝ) := by exact_mod_cast hz
  linarith only [hb,hr,Int.floor_le y,Int.lt_floor_add_one x]

private noncomputable def shade (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ZMod (n+2) :=
  (⌊((n : ℝ)+1)*x i⌋ : ℤ)

private theorem different (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (h : dist x y = 1) :
    shade n x ≠ shade n y := by
  intro same
  rw [dist_eq_norm] at h
  have sq (i : Fin n) : ((n:ℝ)+1)^2 * ((x-y) i)^2 ≤ 1 := by
    have hc : |x i-y i| ≤ 1 := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs,h] using PiLp.norm_apply_le (x-y) i
    obtain ⟨low,high⟩ := abs_le.mp hc
    let X := ((n : ℝ)+1)*x i
    let Y := ((n : ℝ)+1)*y i
    have hxy : (⌊X⌋ : ZMod (n+2)) = (⌊Y⌋ : ZMod (n+2)) := congrFun same i
    have hs : (0 : ℝ) ≤ (n:ℝ)+1 := by positivity
    have he : ⌊X⌋ = ⌊Y⌋ := by
      apply le_antisymm
      · apply floors n Y X hxy.symm
        dsimp [X,Y]
        linarith only [mul_le_mul_of_nonneg_left high hs]
      · apply floors n X Y hxy
        dsimp [X,Y]
        linarith only [mul_le_mul_of_nonneg_left low hs]
    have he' : (⌊X⌋:ℝ) = ⌊Y⌋ := by rw [he]
    have left : X-Y < 1 := by linarith only [he',Int.lt_floor_add_one X,Int.floor_le Y]
    have right : -1 < X-Y := by linarith only [he',Int.lt_floor_add_one Y,Int.floor_le X]
    rw [PiLp.sub_apply, ← mul_pow, mul_sub]
    change (X-Y)^2 ≤ 1
    nlinarith only [mul_pos (sub_pos.mpr left) (sub_pos.mpr right)]
  have hu : ((n:ℝ)+1)^2 * ‖x-y‖^2 ≤ (n:ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => sq i)
      _ = _ := by simp
  rw [h] at hu
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem all (n : ℕ) : (unitDistanceGraph n).Colorable ((n+2)^n) := by
  let pack := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin n → ZMod (n+2)) = (n+2)^n by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card])
  refine ⟨SimpleGraph.Coloring.mk (fun x => pack (shade n x)) ?_⟩
  intro x y h hs
  have hd : dist x y = 1 := h.2.elim id (fun he => (dist_comm x y).trans he)
  exact different n x y hd (pack.injective hs)

end UnitCubeBound

theorem OMA.solution : OMA.R_mo_483734_R1.H1 := by
  intro n s
  obtain ⟨c⟩ := UnitCubeBound.all n
  exact ⟨SimpleGraph.Coloring.mk (fun v => c v.val) (fun h => c.valid h)⟩
