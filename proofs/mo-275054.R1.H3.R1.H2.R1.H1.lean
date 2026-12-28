import OMAReductions.R_mo_275054_R1_H3_R1_H2_R1
import Mathlib


-- Credit: @bigdegenenergy
namespace OMA.P_mo_275054_R1_H3_R1_H2_R1_H1

open Finset

private theorem two_mul_add_one_le_pow : ∀ m : ℕ, 3 ≤ m → 2 * m + 1 ≤ 2 ^ m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    by_cases hm' : 3 ≤ m
    · have h := ih hm'
      rw [pow_succ]
      omega
    · have : m = 2 := by omega
      subst m
      decide

private theorem alternating_degree {n d : ℕ}
    (hc : ∀ g : alternatingGroup (Fin d), orderOf g ≤ n) :
    d ≤ 2 * (2 * (Nat.log 2 n + 3)) ^ 2 := by
  let m := Nat.log 2 n + 3
  let k := 2 * m
  change d ≤ 2 * k ^ 2
  by_contra! hd
  let s : Multiset ℕ := (Icc 2 k).val
  have hmem : ∀ a ∈ s, 2 ≤ a ∧ a ≤ k := fun a ha => mem_Icc.mp (show a ∈ Icc 2 k from ha)
  have hsum : s.sum ≤ k * k := by
    calc
      s.sum ≤ s.card • k := Multiset.sum_le_card_nsmul _ _ fun a ha => (hmem a ha).2
      _ ≤ k * k := by
        rw [nsmul_eq_mul]
        apply Nat.mul_le_mul_right
        change (Icc 2 k).card ≤ k
        simp
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin d)).mpr ⟨by
    rw [Multiset.sum_add, Fintype.card_fin]
    nlinarith, by simpa [Multiset.mem_add] using fun a ha => (hmem a ha).1⟩
  have hs : g ∈ alternatingGroup (Fin d) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hg,
      Multiset.sum_add, Multiset.card_add]
    rw [show s.sum + s.sum + (s.card + s.card) = (s.sum + s.card) * 2 by omega, pow_mul]
    simp
  have ho : orderOf g ≤ n := by simpa using hc ⟨g, hs⟩
  have hdiv : Nat.lcmUpto k ∣ orderOf g := by
    unfold Nat.lcmUpto
    apply Finset.lcm_dvd
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
    by_cases h : a = 1
    · simp [h]
    · apply Equiv.Perm.dvd_of_mem_cycleType
      rw [hg, Multiset.mem_add]
      exact Or.inl (show a ∈ Icc 2 k from mem_Icc.mpr ⟨by omega, ha₂⟩)
  have hlcm : Nat.lcmUpto k ≤ n :=
    (Nat.le_of_dvd (orderOf_pos g) hdiv).trans ho
  have hpow : 2 ^ m ≤ Nat.lcmUpto k := by
    have h := Chebyshev.two_pow_le_mul_lcmUpto k
    have h₁ : k + 1 ≤ 2 ^ m := two_mul_add_one_le_pow m (by dsimp [m]; omega)
    rw [show 2 ^ k = 2 ^ m * 2 ^ m by rw [show k = m + m by dsimp [k]; omega, pow_add]] at h
    exact Nat.le_of_mul_le_mul_left
      (h.trans (Nat.mul_le_mul_right _ h₁)) (by positivity)
  have hlt : n < 2 ^ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
  exact hlt.not_ge (hpow.trans hlcm)

private theorem alt_prime_support (d : ℕ) :
    (Nat.card (alternatingGroup (Fin d))).primeFactors.card ≤ d := by
  have hdiv : Nat.card (alternatingGroup (Fin d)) ∣ d.factorial := by
    have h := (alternatingGroup (Fin d)).card_subgroup_dvd_card
    rwa [Nat.card_perm, Nat.card_fin] at h
  have hsub : (Nat.card (alternatingGroup (Fin d))).primeFactors ⊆ Icc 1 d := by
    intro p hp
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hp.one_lt.le, hp.dvd_factorial.mp (hpd.trans hdiv)⟩
  simpa using card_le_card hsub

theorem alternating_support {n d : ℕ} (hn : 8 < n)
    (hc : ∀ g : alternatingGroup (Fin d), orderOf g ≤ n) :
    ((Nat.card (alternatingGroup (Fin d))).primeFactors.card : ℝ) ≤
      (128 / Real.log 2 ^ 2) * Real.log n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hbase : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog, one_mul]
    exact Real.log_le_log (by norm_num) hn'
  have hk : (Nat.log 2 n : ℝ) + 3 ≤ 4 * Real.logb 2 (n : ℝ) := by
    have hnat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      simpa using Real.natLog_le_logb n 2
    linarith
  have hd : (d : ℝ) ≤ 2 * (2 * ((Nat.log 2 n : ℝ) + 3)) ^ 2 := by
    exact_mod_cast alternating_degree hc
  have hs : ((Nat.card (alternatingGroup (Fin d))).primeFactors.card : ℝ) ≤ d :=
    Nat.cast_le.mpr (alt_prime_support d)
  refine hs.trans (hd.trans ?_)
  calc
    2 * (2 * ((Nat.log 2 n : ℝ) + 3)) ^ 2 ≤ 2 * (8 * Real.logb 2 (n : ℝ)) ^ 2 := by
      have hm : 2 * ((Nat.log 2 n : ℝ) + 3) ≤ 8 * Real.logb 2 (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (by norm_num)
    _ = (128 / Real.log 2 ^ 2) * Real.log n ^ 2 := by rw [Real.logb]; ring

end OMA.P_mo_275054_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_275054_R1_H3_R1_H2_R1.H1 := by
  refine ⟨128 / Real.log 2 ^ 2, by positivity, ?_⟩
  intro n d hn hc
  exact OMA.P_mo_275054_R1_H3_R1_H2_R1_H1.alternating_support hn hc
