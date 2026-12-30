import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1

-- Step Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @benfavre

open Arxiv.«1601.03081»

private def checkCrystal300_600 : Bool :=
  ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] : List ℕ).all fun a =>
    (List.range' (300 / a + 1) (600 / a - 300 / a)).all fun b =>
      b % 2 == 0 || (a + b) ^ 2 % ((a + 1) * (b + 1)) != 0 ||
        (a == 17 && b == 31) || (a == 11 && b == 49)

private lemma checkCrystal300_600_eq : checkCrystal300_600 = true := by decide

private lemma crystal_pair_300_600 {n a b : ℕ} (h300 : 300 < n) (h600 : n ≤ 600)
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hcr : IsCrystalWithComponents n a b) :
    (a = 17 ∧ b = 31) ∨ (a = 11 ∧ b = 49) := by
  obtain ⟨ho, _, _, hn, hd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hcr
  have ha24 : a ≤ 24 := by nlinarith
  have ha_odd : a % 2 = 1 := by
    rcases ho with ⟨k, hk⟩
    by_contra h
    have hae : a % 2 = 0 := by omega
    have hmul : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hae]; simp
    omega
  have hb_odd : b % 2 = 1 := by
    rcases ho with ⟨k, hk⟩
    by_contra h
    have hbe : b % 2 = 0 := by omega
    have hmul : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hbe]; simp
    omega
  have ha_mem : a ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hlo : 300 / a < b := by
    have h1 : a * (300 / a) ≤ 300 := Nat.mul_div_le 300 a
    nlinarith
  have hhi : b ≤ 600 / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hdiv_le : 300 / a ≤ 600 / a := Nat.div_le_div_right (by omega)
  have hb_mem : b ∈ List.range' (300 / a + 1) (600 / a - 300 / a) := by
    rw [List.mem_range']
    exact ⟨b - (300 / a + 1), by omega, by omega⟩
  have hall := List.all_eq_true.mp checkCrystal300_600_eq a ha_mem
  have hstep := List.all_eq_true.mp hall b hb_mem
  have hmod : (a + b) ^ 2 % ((a + 1) * (b + 1)) = 0 := Nat.mod_eq_zero_of_dvd hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hstep
  rcases hstep with ((h1 | h2) | h3) | h4
  · omega
  · exact absurd hmod h2
  · exact Or.inl h3
  · exact Or.inr h4

theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n a b c e h300 h600 hab_cr hce_cr hab hce hncop
  obtain ⟨_, ha0, _, hnab, _⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hab_cr
  obtain ⟨_, hc0, _, hnce, _⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n c e).mp hce_cr
  have ha2 : 2 ≤ a := by
    by_contra h
    have ha1 : a = 1 := by omega
    subst ha1
    exact hncop (Nat.coprime_one_left c)
  have hc2 : 2 ≤ c := by
    by_contra h
    have hc1 : c = 1 := by omega
    subst hc1
    exact hncop (Nat.coprime_one_right a)
  have hab_cases := crystal_pair_300_600 h300 h600 ha2 hab hab_cr
  have hce_cases := crystal_pair_300_600 h300 h600 hc2 hce hce_cr
  rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hce_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(17 + 1) * (31 + 1), by norm_num⟩
  · omega
  · omega
  · exact ⟨(11 + 1) * (49 + 1), by norm_num⟩
