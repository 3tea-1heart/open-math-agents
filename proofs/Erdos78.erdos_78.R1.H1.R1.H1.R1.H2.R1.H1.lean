import OMAReductions.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1

-- Proof Erdos78.erdos_78.R1.H1.R1.H1.R1.H2.R1.H1:
-- Double count pairs (R, S) with R ∈ F, S ∈ T.powersetCard (2^d), R ⊆ S in ZMod 2.
-- By Frobenius in (ZMod 2)[X]:
--   * ((2^(d+1) - 1).choose (2^d) : ZMod 2) = 1
--   * ((2^(d+1) - 1 - r).choose (2^d - r) : ZMod 2) = 0 for all 0 < r < 2^d.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1_H1

open Finset Polynomial

private lemma one_add_X_pow_two_pow (d : ℕ) :
    (1 + X : (ZMod 2)[X]) ^ (2 ^ d) = 1 + X ^ (2 ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul]

private lemma neg_one_eq_one_poly : (-1 : (ZMod 2)[X]) = 1 := by
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [← map_one C, ← map_neg C, h]

private lemma choose_two_pow_sub_one (m j : ℕ) (hj : j < 2 ^ m) :
    (((2 ^ m - 1).choose j : ℕ) : ZMod 2) = 1 := by
  have hgeom : (1 + X : (ZMod 2)[X]) * ∑ i ∈ range (2 ^ m), X ^ i = 1 + X ^ (2 ^ m) := by
    have h := geom_sum_mul (X : (ZMod 2)[X]) (2 ^ m)
    have heq : (X : (ZMod 2)[X]) - 1 = 1 + X := by
      rw [sub_eq_add_neg, neg_one_eq_one_poly, add_comm]
    have heq2 : (X : (ZMod 2)[X]) ^ (2 ^ m) - 1 = 1 + X ^ (2 ^ m) := by
      rw [sub_eq_add_neg, neg_one_eq_one_poly, add_comm]
    rw [mul_comm, ← heq, h, heq2]
  have hpow : (1 + X : (ZMod 2)[X]) * (1 + X) ^ (2 ^ m - 1) = 1 + X ^ (2 ^ m) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow), one_add_X_pow_two_pow]
  have hne : (1 + X : (ZMod 2)[X]) ≠ 0 := by
    intro h
    have := congrArg (coeff · 1) h
    simp [coeff_one] at this
  have hpoly : (1 + X : (ZMod 2)[X]) ^ (2 ^ m - 1) = ∑ i ∈ range (2 ^ m), X ^ i :=
    mul_left_cancel₀ hne (hpow.trans hgeom.symm)
  have hcoeff := congrArg (coeff · j) hpoly
  rw [add_comm (1 : (ZMod 2)[X]) X, coeff_X_add_one_pow, finsetSum_coeff] at hcoeff
  simp [coeff_X_pow, hj] at hcoeff
  exact hcoeff

private lemma choose_two_pow_sub_r (d r : ℕ) (hr0 : 0 < r) (hrk : r < 2 ^ d) :
    (((2 * 2 ^ d - 1 - r).choose (2 ^ d - r) : ℕ) : ZMod 2) = 0 := by
  have hsplit : 2 * 2 ^ d - 1 - r = (2 ^ d - 1 - r) + 2 ^ d := by omega
  have hpoly : (1 + X : (ZMod 2)[X]) ^ (2 * 2 ^ d - 1 - r) =
      (1 + X) ^ (2 ^ d - 1 - r) * (1 + X ^ (2 ^ d)) := by
    rw [hsplit, pow_add, one_add_X_pow_two_pow]
  have hcoeff := congrArg (coeff · (2 ^ d - r)) hpoly
  rw [add_comm (1 : (ZMod 2)[X]) X, coeff_X_add_one_pow] at hcoeff
  rw [hcoeff, mul_add, mul_one, coeff_add]
  have h1 : coeff ((X + 1 : (ZMod 2)[X]) ^ (2 ^ d - 1 - r)) (2 ^ d - r) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    calc ((X + 1 : (ZMod 2)[X]) ^ (2 ^ d - 1 - r)).natDegree
        ≤ (2 ^ d - 1 - r) * (X + 1 : (ZMod 2)[X]).natDegree := natDegree_pow_le
      _ ≤ (2 ^ d - 1 - r) * 1 := by
          gcongr
          exact (natDegree_add_le _ _).trans (by simp)
      _ < 2 ^ d - r := by omega
  have h2 : coeff ((X + 1 : (ZMod 2)[X]) ^ (2 ^ d - 1 - r) * X ^ (2 ^ d)) (2 ^ d - r) = 0 := by
    rw [mul_comm, coeff_X_pow_mul']
    split_ifs with hle
    · omega
    · rfl
  rw [h1, h2, add_zero]

private lemma card_supersets {n : ℕ} (T R : Finset (Fin n)) (k : ℕ)
    (hRT : R ⊆ T) (hRk : R.card ≤ k) :
    ((T.powersetCard k).filter (R ⊆ ·)).card = (T.card - R.card).choose (k - R.card) := by
  have hbij : ((T.powersetCard k).filter (R ⊆ ·)).card =
      ((T \ R).powersetCard (k - R.card)).card := by
    refine Finset.card_bij (fun S _ => S \ R) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSp, hRS⟩ := mem_filter.mp hS
      obtain ⟨hST, hSk⟩ := mem_powersetCard.mp hSp
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff hST Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset hRS, hSk]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (mem_filter.mp hS₁).2
      have h2 := (mem_filter.mp hS₂).2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
    · intro U hU
      obtain ⟨hUT, hUc⟩ := mem_powersetCard.mp hU
      have hdisj : Disjoint U R := disjoint_sdiff_self_left.mono_left hUT
      refine ⟨U ∪ R, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, subset_union_right⟩, ?_⟩
      · exact union_subset (hUT.trans sdiff_subset) hRT
      · rw [card_union_of_disjoint hdisj, hUc, Nat.sub_add_cancel hRk]
      · exact union_sdiff_cancel_right hdisj
  rw [hbij, card_powersetCard, card_sdiff_of_subset hRT]

end OMA.P_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1_H1

open Finset OMA.P_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n d T F hT hF hall
  let k := 2 ^ d
  have hsum : (∑ S ∈ T.powersetCard k, ((F.filter (· ⊆ S)).card : ZMod 2)) =
      ∑ _S ∈ T.powersetCard k, (1 : ZMod 2) :=
    sum_congr rfl fun S hS => hall S hS
  have hRHS : (∑ _S ∈ T.powersetCard k, (1 : ZMod 2)) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one, card_powersetCard, hT]
    have hpow : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
    rw [hpow]
    exact choose_two_pow_sub_one (d + 1) (2 ^ d) (by rw [pow_succ']; exact lt_mul_of_one_lt_left (by positivity) (by decide))
  have hLHS : (∑ S ∈ T.powersetCard k, ((F.filter (· ⊆ S)).card : ZMod 2)) = 0 := by
    have hstep : ∀ S ∈ T.powersetCard k,
        ((F.filter (· ⊆ S)).card : ZMod 2) =
          ∑ R ∈ F.filter (· ⊆ T), if R ⊆ S then (1 : ZMod 2) else 0 := by
      intro S hS
      have hST := (mem_powersetCard.mp hS).1
      rw [← sum_boole, ← sum_filter]
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext R
      simp only [mem_filter]
      exact ⟨fun ⟨hRF, hRS⟩ => ⟨⟨hRF, hRS.trans hST⟩, hRS⟩, fun ⟨⟨hRF, _⟩, hRS⟩ => ⟨hRF, hRS⟩⟩
    rw [sum_congr rfl hstep, sum_comm]
    refine sum_eq_zero fun R hR => ?_
    obtain ⟨hRF, hRT⟩ := mem_filter.mp hR
    obtain ⟨hr0, hrk⟩ := hF R hRF
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_supersets T R k hRT hrk.le, hT]
    exact choose_two_pow_sub_r d R.card hr0 hrk
  rw [hLHS, hRHS] at hsum
  exact zero_ne_one hsum
