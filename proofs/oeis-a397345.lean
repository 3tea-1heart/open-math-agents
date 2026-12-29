import OMAStatements.S_oeis_a397345
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A397345
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26889
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/515b0d1a03f00bf578cb30b077893210844a2697/proofs/oeis-a397345.lean

namespace OMA.P_oeis_a397345

open PowerSeries OMA.S_oeis_a397345

private noncomputable def U : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).1
private noncomputable def L : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).2
private noncomputable def E (F : PowerSeries (ZMod 2)) := X * derivative (ZMod 2) F

private lemma coeff_E (F : PowerSeries (ZMod 2)) (n : ℕ) : (E F).coeff n = (n : ZMod 2) * F.coeff n := by
  cases n with
  | zero => simp [E]
  | succ n => rw [E, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma pair_rule (n : ℕ) :
    terms n = (let s := (U * L).coeff n
               let u := (if n = 1 then 1 else 0) + 5 * (n : ℤ) * s
               (u, (n : ℤ) * u - s)) := by
  have h0 : terms 0 = (0, 0) := by rw [terms]; simp
  have htr : ((PowerSeries.mk fun k => if _h : k < n then (terms k).1 else 0) *
      (PowerSeries.mk fun k => if _h : k < n then (terms k).2 else 0)).coeff n = (U * L).coeff n := by
    rw [coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun ⟨i,j⟩ h => ?_
    have := Finset.mem_antidiagonal.mp h
    simp only [U,L,coeff_mk]
    split <;> split <;> first | rfl | simp [show i = 0 by omega,h0] | simp [show j = 0 by omega,h0]
  cases n with
  | zero => simp [h0,U,L]
  | succ k =>
    conv_lhs => rw [terms]
    rw [if_neg (by omega)]
    dsimp only
    rw [htr]

set_option maxHeartbeats 400000 in
private lemma reduced_eq :
    series.map (Int.castRingHom (ZMod 2)) = 1 + X * (series.map (Int.castRingHom (ZMod 2))) ^ 2 := by
  let φ := Int.castRingHom (ZMod 2)
  let u := U.map φ
  let l := L.map φ
  have hE2 : ∀ F, E (E F) = E F := fun F => by
    ext n; rw [coeff_E, coeff_E, ← mul_assoc, ← pow_two, ZMod.pow_card]
  have hu : u = X + E (u * l) := by
    ext n
    have h := congrArg (fun p : ℤ × ℤ => φ p.1) (pair_rule n)
    dsimp only at h
    rw [map_add, coeff_X, coeff_E, ← map_mul, coeff_map, coeff_map]
    simp only [U, coeff_mk, map_add, map_mul, map_natCast,
      show φ 5 = 1 by decide, one_mul, apply_ite φ, map_one, map_zero] at h ⊢
    exact h
  have hl : l = E u - u*l := by
    ext n
    rw [map_sub,coeff_E,← map_mul,coeff_map,coeff_map,coeff_map]
    have h := congrArg Prod.snd (pair_rule n)
    change (terms n).2 = _ at h
    simp only [L,U,coeff_mk,h,map_sub,map_mul,map_natCast]
    rw [pair_rule]
    simp [U,L]
  have eu : E u = u := by
    calc
      _ = E (X + E (u*l)) := congrArg E hu
      _ = u := by
        simp only [E,map_add,mul_add,derivative_X,mul_one]
        exact (congrArg (X + ·) (hE2 _)).trans hu.symm
  rw [eu] at hl
  have el : E l = X := by
    rw [hl]
    change X * _ = _
    rw [map_sub, mul_sub]
    exact (congrArg (· - E (u*l)) eu).trans (sub_eq_of_eq_add hu)
  have product : E (u*l) = E u*l + u*E l := by
    simp only [E, Derivation.leibniz, smul_eq_mul]
    ring
  rw [eu,el] at product
  rw [product] at hu
  have eq : l = X*(1+u) := by linear_combination hl + hu
  rw [eq] at hl
  have t : 1+u = 1+X*(1+u)^2 := by linear_combination -hl
  simpa only [series,map_add,map_one,u,U] using t

end OMA.P_oeis_a397345

open PowerSeries OMA.S_oeis_a397345 OMA.P_oeis_a397345 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397345.main := by
  intro n
  let F := series.map (Int.castRingHom (ZMod 2))
  have hF : F = 1 + X * F ^ 2 := reduced_eq
  have sq : F ^ 2 = expand 2 (by decide) F := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm
  -- A coefficient at n+1 comes from exactly one coefficient at n/2
  -- when n is even. In the reverse direction the witness forces evenness.
  rw [← ZMod.intCast_eq_one_iff_odd]
  change F.coeff n = 1 ↔ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) hF
    cases n with
    | zero => exact iff_of_true (by simpa [coeff_one] using h) ⟨0,rfl⟩
    | succ n =>
      rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, sq, coeff_expand] at h
      rw [h]
      constructor
      · intro hn
        split at hn
        · obtain ⟨k,hk⟩ := (ih (n/2) (by omega)).mp hn
          exact ⟨k+1,by rw [pow_succ];omega⟩
        · simp at hn
      · rintro ⟨_|k,hk⟩
        · simp at hk
        rw [pow_succ] at hk
        rw [if_pos (by omega)]
        exact (ih (n/2) (by omega)).mpr ⟨k,by omega⟩
