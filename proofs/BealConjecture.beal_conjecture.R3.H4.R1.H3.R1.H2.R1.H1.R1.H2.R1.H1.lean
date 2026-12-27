import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic.Ring

namespace BealBatch8_14c

private def okD (d : ℤ) : Bool :=
  if 29 ≤ d.natAbs && d % 30 == 1 && d ^ 5 % 11 == 1 then
    d == -299 || d == -239 || d == -149 || d == -29 || d == 31 || d == 91 || d == 181
  else true

private theorem okD_all : ∀ di : Fin 601, okD ((di.val : ℤ) - 300) = true := by
  decide +kernel

private def okCD (c d : ℤ) : Bool :=
  if c != 0 && 0 < c * d && c * d ≤ 300 && c % 3 != 0 && c % 5 != 0 && Nat.gcd c.natAbs d.natAbs == 1 then
    let v : ℤ := c ^ 20 + 4 * d ^ 5
    if 0 ≤ v && v % 5 == 0 then
      let q := (v / 5).toNat
      let r := Nat.sqrt q
      r * r != q
    else true
  else true

private def validDs : List ℤ := [-299, -239, -149, -29, 31, 91, 181]

private theorem okCD_all : ∀ (ci : Fin 23), ∀ d ∈ validDs, okCD ((ci.val : ℤ) - 11) d = true := by
  decide +kernel

end BealBatch8_14c

open BealBatch8_14c

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a b t ha u v c d ha0 _ _ _ _ _ _ _ _ _ _ huv hcopcd hc0 hd29 hacd h2uv hc3 hc5 hd30 hd11 _ _ _ _ heq
  have h4b : 3 * v ^ 2 = 4 * (b : ℤ) - c ^ 10 := by
    calc 3 * v ^ 2 = 4 * (u ^ 2 - u * v + v ^ 2) - (2 * u - v) ^ 2 := by ring
      _ = 4 * (b : ℤ) - (c ^ 5) ^ 2 := by rw [huv, h2uv]
      _ = 4 * (b : ℤ) - c ^ 10 := by ring
  have h5sq : 5 * (2 * (b : ℤ) - c ^ 10) ^ 2 = c ^ 20 + 4 * d ^ 5 := by
    have hpoly : 5 * (b : ℤ) ^ 2 - 5 * (b : ℤ) * c ^ 10 + c ^ 20 = d ^ 5 := by
      calc 5 * (b : ℤ) ^ 2 - 5 * (b : ℤ) * c ^ 10 + c ^ 20
          = (b : ℤ) ^ 2 - 3 * (b : ℤ) * (4 * (b : ℤ) - c ^ 10) + (4 * (b : ℤ) - c ^ 10) ^ 2 := by ring
        _ = (b : ℤ) ^ 2 - 3 * (b : ℤ) * (3 * v ^ 2) + (3 * v ^ 2) ^ 2 := by rw [← h4b]
        _ = (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 := by ring
        _ = d ^ 5 := heq
    calc 5 * (2 * (b : ℤ) - c ^ 10) ^ 2
        = 4 * (5 * (b : ℤ) ^ 2 - 5 * (b : ℤ) * c ^ 10 + c ^ 20) + c ^ 20 := by ring
      _ = c ^ 20 + 4 * d ^ 5 := by rw [hpoly]; ring
  have habs : a = c.natAbs * d.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hacd
  have hc_abs_pos : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  have hd_abs_le : d.natAbs ≤ 300 := by
    have : 1 * d.natAbs ≤ c.natAbs * d.natAbs := Nat.mul_le_mul_right d.natAbs hc_abs_pos
    omega
  have hc_abs_le : c.natAbs ≤ 10 := by
    by_contra hgt
    have : 11 * 29 ≤ c.natAbs * d.natAbs := Nat.mul_le_mul (by omega) hd29
    omega
  have hd_mem : d ∈ validDs := by
    have hdi : (d + 300).toNat < 601 := by omega
    have hdchk := okD_all ⟨(d + 300).toNat, hdi⟩
    have hde : ((d + 300).toNat : ℤ) - 300 = d := by omega
    rw [hde] at hdchk
    have hdcond : (29 ≤ d.natAbs && d % 30 == 1 && d ^ 5 % 11 == 1) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨hd29, hd30⟩, hd11⟩
    simp only [okD, hdcond, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hdchk
    simp only [validDs, List.mem_cons, List.not_mem_nil, or_false]
    rcases hdchk with (((((h | h) | h) | h) | h) | h) | h <;> simp [h]
  have hci : (c + 11).toNat < 23 := by omega
  have hchk := okCD_all ⟨(c + 11).toNat, hci⟩ d hd_mem
  have hce : ((c + 11).toNat : ℤ) - 11 = c := by omega
  rw [hce] at hchk
  have hgcd : Nat.gcd c.natAbs d.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcopcd
  have hcond : (c != 0 && 0 < c * d && c * d ≤ 300 && c % 3 != 0 && c % 5 != 0 && Nat.gcd c.natAbs d.natAbs == 1) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hc0, by omega⟩, by omega⟩,
      fun h => hc3 (Int.dvd_of_emod_eq_zero h)⟩,
      fun h => hc5 (Int.dvd_of_emod_eq_zero h)⟩, hgcd⟩
  have hv_nonneg : 0 ≤ c ^ 20 + 4 * d ^ 5 := by
    rw [← h5sq]; exact mul_nonneg (by decide) (sq_nonneg _)
  have hv_mod5 : (c ^ 20 + 4 * d ^ 5) % 5 = 0 := by omega
  have hv_cond2 : (0 ≤ c ^ 20 + 4 * d ^ 5 && (c ^ 20 + 4 * d ^ 5) % 5 == 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨hv_nonneg, hv_mod5⟩
  have hv_div5 : ((c ^ 20 + 4 * d ^ 5) / 5).toNat = (2 * (b : ℤ) - c ^ 10).natAbs ^ 2 := by
    have hq : (c ^ 20 + 4 * d ^ 5) / 5 = (2 * (b : ℤ) - c ^ 10) ^ 2 := by omega
    rw [hq, ← Int.natAbs_sq]
    exact Int.toNat_natCast _
  simp only [okCD, hcond, hv_cond2, ↓reduceIte, bne_iff_ne] at hchk
  rw [hv_div5, Nat.pow_two, Nat.sqrt_eq] at hchk
  exact hchk rfl
