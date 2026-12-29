import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2

-- Step wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H2: hypothesis H2 of reduction wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2
-- Credit: @benfavre

section Helpers

open Finset
open scoped BigOperators

private lemma choose_step (k r : ℕ) :
    (r + 1) * Nat.choose (r + k + 2) (k + 1) = (r + k + 2) * Nat.choose (r + k + 1) (k + 1) := by
  have hA := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ r + k + 2 by omega)
  have hB := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ r + k + 1 by omega)
  have hsubA : r + k + 2 - (k + 1) = r + 1 := by omega
  have hsubB : r + k + 1 - (k + 1) = r := by omega
  rw [hsubA, Nat.factorial_succ r, Nat.factorial_succ (r + k + 1)] at hA
  rw [hsubB] at hB
  have hpos : 0 < (k + 1).factorial * r.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (r + 1) * Nat.choose (r + k + 2) (k + 1) * ((k + 1).factorial * r.factorial)
      = Nat.choose (r + k + 2) (k + 1) * (k + 1).factorial * ((r + 1) * r.factorial) := by ring
    _ = (r + k + 2) * (r + k + 1).factorial := hA
    _ = (r + k + 2) * (Nat.choose (r + k + 1) (k + 1) * (k + 1).factorial * r.factorial) := by rw [← hB]
    _ = (r + k + 2) * Nat.choose (r + k + 1) (k + 1) * ((k + 1).factorial * r.factorial) := by ring

private lemma choose_ge_linear {k : ℕ} (hk : 2 ≤ k) :
    ∀ l : ℕ, 1 ≤ l → (k + 2) * l ≤ Nat.choose (l + k + 1) (k + 1) := by
  intro l hl
  induction l with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have heq : 0 + 1 + k + 1 = (k + 1) + 1 := by omega
      rw [heq, Nat.choose_succ_self_right]
      omega
    | succ r =>
      have ihr := ih (by omega)
      have hstep := choose_step k (r + 1)
      have hmul : (r + 2) * ((k + 2) * (r + 2)) ≤ (r + 2) * Nat.choose (r + 1 + k + 2) (k + 1) := by
        rw [hstep]
        have hmul2 : (r + 1 + k + 2) * ((k + 2) * (r + 1)) ≤
            (r + 1 + k + 2) * Nat.choose (r + 1 + k + 1) (k + 1) :=
          Nat.mul_le_mul_left _ ihr
        have hquad : (r + 2) * (r + 2) ≤ (r + 1 + k + 2) * (r + 1) := by nlinarith
        have hpoly : (r + 2) * ((k + 2) * (r + 2)) ≤ (r + 1 + k + 2) * ((k + 2) * (r + 1)) := by
          calc (r + 2) * ((k + 2) * (r + 2))
              = (k + 2) * ((r + 2) * (r + 2)) := by ring
            _ ≤ (k + 2) * ((r + 1 + k + 2) * (r + 1)) := Nat.mul_le_mul_left (k + 2) hquad
            _ = (r + 1 + k + 2) * ((k + 2) * (r + 1)) := by ring
        exact hpoly.trans hmul2
      have hpos : 0 < r + 2 := by omega
      have hres := Nat.le_of_mul_le_mul_left hmul hpos
      have heq1 : r + 1 + 1 = r + 2 := by omega
      have heq2 : r + 1 + 1 + k + 1 = r + 1 + k + 2 := by omega
      rw [heq1, heq2]
      exact hres

private lemma pow_le_factorial_mul_choose (m k : ℕ) :
    m ^ (k + 1) ≤ (k + 1).factorial * Nat.choose (m + k + 1) (k + 1) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hgen : ∀ r : ℕ, r ≤ k + 1 → m ^ r ≤ (m + k + 1).descFactorial r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Nat.descFactorial_succ]
      have hle1 : m ≤ m + k + 1 - r := by omega
      exact Nat.mul_le_mul hle1 (ih (by omega))
  exact hgen (k + 1) le_rfl

private lemma choose_pos_k (l k : ℕ) : 0 < Nat.choose (l + k + 1) (k + 1) :=
  Nat.choose_pos (by omega)

end Helpers

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2.H2 := by
  intro k hk
  refine ⟨((k + 2).factorial : ℝ), ?_, ?_⟩
  · exact_mod_cast Nat.factorial_pos (k + 2)
  intro N m h a e hm hh ha he hmom
  let S : ℕ → ℝ := fun r => ∑ j : Fin N, if h j ≤ r then a j else 0
  let T : ℕ → ℝ := fun l => ∑ r ∈ Finset.Icc 1 l, S r
  let c : ℕ → ℝ := fun l => (Nat.choose (l + k + 1) (k + 1) : ℝ)
  have hc_pos : ∀ l : ℕ, 0 < c l := fun l => by
    dsimp [c]
    exact_mod_cast choose_pos_k l k
  have hc1 : c 1 = (k : ℝ) + 2 := by
    dsimp [c]
    have h1 : Nat.choose (1 + k + 1) (k + 1) = k + 2 := by
      have heq : 1 + k + 1 = (k + 1) + 1 := by omega
      rw [heq, Nat.choose_succ_self_right]
    rw [h1]
    push_cast
    ring
  have hT1 : T 1 = S 1 := by
    simp [T]
  have hS_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → S r₁ ≤ S r₂ := by
    intro r₁ r₂ hr
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact ha j
    · exact le_rfl
  have hS_nonneg : ∀ r : ℕ, 0 ≤ S r := by
    intro r
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact ha j
    · exact le_rfl
  have hTm_le : T m ≤ (m : ℝ) * S m := by
    calc T m = ∑ r ∈ Finset.Icc 1 m, S r := rfl
      _ ≤ ∑ _r ∈ Finset.Icc 1 m, S m :=
          Finset.sum_le_sum fun r hr => hS_mono r m (Finset.mem_Icc.mp hr).2
      _ = (m : ℝ) * S m := by
          simp [Finset.sum_const, Nat.card_Icc]
  have hpart : ∀ l : ℕ, 2 ≤ l →
      (∑ j : Fin N, if h j ≤ l then a j * ((k : ℝ) * (l : ℝ) - ((k : ℝ) + 1) * (h j : ℝ)) else 0) =
      ((k : ℝ) + 1) * T (l - 1) - (l : ℝ) * S l := by
    intro l hl
    have hT_swap : T (l - 1) = ∑ j : Fin N, if h j ≤ l then ((l : ℝ) - (h j : ℝ)) * a j else 0 := by
      dsimp [T, S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : h j ≤ l
      · rw [if_pos hj]
        have hfilt : (Finset.Icc 1 (l - 1)).filter (fun r => h j ≤ r) = Finset.Icc (h j) (l - 1) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have := hh j
          omega
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.Icc (h j) (l - 1)).card = l - h j := by
          rw [Nat.card_Icc]
          omega
        rw [hcard, Nat.cast_sub hj]
      · rw [if_neg hj]
        apply Finset.sum_eq_zero
        intro r hr
        have hr2 := (Finset.mem_Icc.mp hr).2
        rw [if_neg (by omega)]
    rw [hT_swap]
    dsimp [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hrec : ∀ l : ℕ, 1 ≤ l → l + 1 ≤ m →
      T l / c l - e / (((l : ℝ) + 1) * c (l + 1)) ≤ T (l + 1) / c (l + 1) := by
    intro l hl hlm
    have hmom' := hmom (l + 1) (by omega) hlm
    rw [hpart (l + 1) (by omega)] at hmom'
    have hTsucc : T (l + 1) = T l + S (l + 1) := by
      dsimp [T]
      have hIcc : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
    have hsub_eq : l + 1 - 1 = l := by omega
    rw [hsub_eq] at hmom'
    have hSl : S (l + 1) = T (l + 1) - T l := by linarith
    rw [hSl] at hmom'
    have hineq : ((l : ℝ) + 1 + (k : ℝ) + 1) * T l - e ≤ ((l : ℝ) + 1) * T (l + 1) := by
      push_cast at hmom'
      linarith
    have hstep_nat := choose_step k l
    have hstep_real : ((l : ℝ) + 1) * c (l + 1) = ((l : ℝ) + (k : ℝ) + 2) * c l := by
      dsimp [c]
      have hcast : (((l + 1) * Nat.choose (l + k + 2) (k + 1) : ℕ) : ℝ) =
          (((l + k + 2) * Nat.choose (l + k + 1) (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hstep_nat
      have heq1 : l + 1 + k + 1 = l + k + 2 := by omega
      rw [heq1]
      push_cast at hcast
      linarith
    have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have hcl1_pos : (0 : ℝ) < c (l + 1) := hc_pos (l + 1)
    have hcl_pos : (0 : ℝ) < c l := hc_pos l
    have hden_pos : (0 : ℝ) < ((l : ℝ) + 1) * c (l + 1) := mul_pos hl1_pos hcl1_pos
    rw [le_div_iff₀ hcl1_pos]
    have hgoal : (((l : ℝ) + 1) * (T l / c l - e / (((l : ℝ) + 1) * c (l + 1)))) * c (l + 1) ≤
        ((l : ℝ) + 1) * T (l + 1) := by
      have hleft : (((l : ℝ) + 1) * (T l / c l - e / (((l : ℝ) + 1) * c (l + 1)))) * c (l + 1) =
          ((l : ℝ) + 1 + (k : ℝ) + 1) * T l - e := by
        have h1 : ((l : ℝ) + 1) * c (l + 1) ≠ 0 := ne_of_gt hden_pos
        have h2 : c l ≠ 0 := ne_of_gt hcl_pos
        field_simp
        linear_combination T l * hstep_real
      rw [hleft]
      exact hineq
    nlinarith
  have hind : ∀ n : ℕ, 1 ≤ n → n ≤ m →
      T 1 / c 1 - (e / c 1) * (1 - 1 / (n : ℝ)) ≤ T n / c n := by
    intro n hn hnm
    induction n with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        simp
      | succ r =>
        have hr1 : 1 ≤ r + 1 := by omega
        have ihr := ih hr1 (by omega)
        have hstep := hrec (r + 1) hr1 hnm
        have hlin_nat := choose_ge_linear hk (r + 2) (by omega)
        have hlin : c 1 * ((r : ℝ) + 2) ≤ c (r + 2) := by
          rw [hc1]
          dsimp [c]
          have hcast : (((k + 2) * (r + 2) : ℕ) : ℝ) ≤ (Nat.choose (r + 2 + k + 1) (k + 1) : ℝ) := by
            exact_mod_cast hlin_nat
          push_cast at hcast
          linarith
        have hc1_pos : 0 < c 1 := hc_pos 1
        have hc2_pos : 0 < c (r + 2) := hc_pos (r + 2)
        have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
        have hinv_le : 1 / (((r : ℝ) + 2) * c (r + 2)) ≤ (1 / c 1) * (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) := by
          have hdiff : (1 / c 1) * (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) =
              1 / (c 1 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
            field_simp
            ring
          rw [hdiff]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have he_step : e / (((r : ℝ) + 2) * c (r + 2)) ≤
            (e / c 1) * (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) := by
          have h1 : e / (((r : ℝ) + 2) * c (r + 2)) = e * (1 / (((r : ℝ) + 2) * c (r + 2))) := by ring
          have h2 : (e / c 1) * (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) =
              e * ((1 / c 1) * (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2))) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hinv_le he
        have hstep' : T (r + 1) / c (r + 1) - e / (((r : ℝ) + 2) * c (r + 2)) ≤ T (r + 2) / c (r + 2) := by
          have h12 : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
          rw [h12] at hstep
          exact hstep
        have ihr' : T 1 / c 1 - (e / c 1) * (1 - 1 / ((r : ℝ) + 1)) ≤ T (r + 1) / c (r + 1) := by
          simpa [Nat.cast_add, Nat.cast_one] using ihr
        have hgoal' : T 1 / c 1 - (e / c 1) * (1 - 1 / ((r : ℝ) + 2)) ≤ T (r + 2) / c (r + 2) := by
          linarith
        have hcast2 : ((r + 1 + 1 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
        rw [hcast2]
        exact hgoal'
  have hmain := hind m hm le_rfl
  rw [hT1] at hmain
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hc1_pos : 0 < c 1 := hc_pos 1
  have hcm_pos : 0 < c m := hc_pos m
  have hbound : (S 1 - e) / c 1 ≤ T m / c m := by
    rw [sub_div]
    have he_term : 0 ≤ (e / c 1) * (1 / (m : ℝ)) := by positivity
    linarith
  by_cases hse : S 1 - e ≤ 0
  · have hleft_nonpos : (m : ℝ) ^ k * (S 1 - e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hse
    have hright_nonneg : 0 ≤ ((k + 2).factorial : ℝ) * S m :=
      mul_nonneg (by positivity) (hS_nonneg m)
    exact hleft_nonpos.trans hright_nonneg
  · push Not at hse
    have hcm_mul : c m * (S 1 - e) ≤ c 1 * ((m : ℝ) * S m) := by
      have h1 : (S 1 - e) / c 1 ≤ ((m : ℝ) * S m) / c m :=
        hbound.trans (div_le_div_of_nonneg_right hTm_le (le_of_lt hcm_pos))
      rw [div_le_div_iff₀ hc1_pos hcm_pos] at h1
      linarith
    have hpow_nat := pow_le_factorial_mul_choose m k
    have hpow_real : (m : ℝ) ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * c m := by
      dsimp [c]
      exact_mod_cast hpow_nat
    have hfac_eq : ((k + 2).factorial : ℝ) = ((k + 1).factorial : ℝ) * c 1 := by
      rw [hc1]
      have hf : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
      have hcast : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        exact_mod_cast hf
      push_cast at hcast
      linarith
    have hstep1 : (m : ℝ) ^ (k + 1) * (S 1 - e) ≤ ((k + 1).factorial : ℝ) * c m * (S 1 - e) :=
      mul_le_mul_of_nonneg_right hpow_real (le_of_lt hse)
    have hstep2 : ((k + 1).factorial : ℝ) * c m * (S 1 - e) ≤
        ((k + 1).factorial : ℝ) * (c 1 * ((m : ℝ) * S m)) := by
      have hnn : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hcm_mul hnn
      linarith
    have hcomb : (m : ℝ) * ((m : ℝ) ^ k * (S 1 - e)) ≤ (m : ℝ) * (((k + 2).factorial : ℝ) * S m) := by
      have hL : (m : ℝ) * ((m : ℝ) ^ k * (S 1 - e)) = (m : ℝ) ^ (k + 1) * (S 1 - e) := by
        rw [pow_succ']
        ring
      have hR : (m : ℝ) * (((k + 2).factorial : ℝ) * S m) =
          ((k + 1).factorial : ℝ) * (c 1 * ((m : ℝ) * S m)) := by
        rw [hfac_eq]
        ring
      rw [hL, hR]
      exact hstep1.trans hstep2
    exact le_of_mul_le_mul_left hcomb hm_pos
