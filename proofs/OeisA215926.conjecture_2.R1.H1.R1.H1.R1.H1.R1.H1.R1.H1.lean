import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step OeisA215926.conjecture_2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA215926.conjecture_2.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @koganei
-- H1 := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p%24=5 ∨ p%24=23)) →     (∀ p ∈ S, p ≤ 16000) →     (∀ p ∈ S, ∀ d : ℕ, d ≤ 512 → d ∣ p^2+p+1 → d%8=1 ∨ d%8=7) →     ∏ p ∈ S, (1 + 1/(p:ℚ) + 1/(p:ℚ)^2) ≤ 149/100

def OMA_Q : List ℕ := [5, 23, 53, 71, 101, 149, 167, 173, 293, 317, 383, 389, 557, 599, 677, 701, 719, 743, 773, 839, 863, 911, 941, 983, 1013, 1031, 1061, 1103, 1181, 1229, 1301, 1319, 1367, 1373, 1487, 1559, 1583, 1613, 1709, 1733, 1847, 1973, 1997, 2069, 2111, 2207, 2237, 2309, 2333, 2351, 2381, 2399, 2423, 2621, 2663, 2693, 2741, 2789, 2903, 2909, 2927, 2957, 3167, 3191, 3221, 3407, 3413, 3557, 3581, 3671, 3677, 3719, 3767, 3797, 3989, 4079, 4157, 4253, 4373, 4391, 4421, 4463, 4493, 4517, 4583, 4679, 4703, 4733, 4751, 4877, 4919, 4967, 4973, 5039, 5087, 5189, 5231, 5237, 5279, 5303, 5309, 5351, 5399, 5477, 5501, 5519, 5591, 5693, 5717, 5813, 5861, 5981, 6029, 6047, 6101, 6143, 6173, 6221, 6287, 6311, 6359, 6389, 6551, 6599, 6653, 6719, 6791, 6869, 6911, 6917, 6983, 7013, 7103, 7109, 7229, 7247, 7253, 7349, 7487, 7559, 7583, 7589, 7727, 7823, 7853, 7901, 7919, 8087, 8093, 8231, 8237, 8423, 8429, 8501, 8543, 8597, 8663, 8669, 8741, 8807, 8837, 8933, 9029, 9173, 9221, 9293, 9479, 9533, 9719, 9743, 9749, 9791, 9839, 10007, 10061, 10103, 10133, 10151, 10223, 10301, 10391, 10463, 10589, 10607, 10631, 10733, 10781, 10847, 10853, 10973, 11093, 11213, 11279, 11447, 11471, 11519, 11549, 11621, 11717, 11783, 11789, 11909, 11927, 11933, 12143, 12149, 12239, 12263, 12269, 12503, 12527, 12647, 12653, 12917, 12941, 12959, 13037, 13103, 13109, 13127, 13229, 13397, 13469, 13487, 13613, 13709, 13751, 13781, 13829, 13967, 14087, 14159, 14207, 14327, 14423, 14519, 14549, 14591, 14639, 14741, 14759, 14783, 14813, 14879, 14951, 15077, 15101, 15149, 15269, 15383, 15413, 15461, 15527, 15647, 15671, 15767, 15773, 15797, 15887]

theorem OMA_nodup : OMA_Q.Nodup := by decide +kernel

theorem OMA_val : (OMA_Q.map (fun p : ℕ => 1 + 1/(p:ℚ) + 1/(p:ℚ)^2)).prod ≤ 149/100 := by
  decide +kernel

def OMA_sp : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

def OMA_bp : List ℕ := [3, 5, 11, 13, 19, 29, 37, 43, 53, 59, 61, 67, 83, 101, 107, 109, 131, 139, 149, 157, 163, 173, 179, 181, 197, 211, 227, 229, 251, 269, 277, 283, 293, 307, 317, 331, 347, 349, 373, 379, 389, 397, 419, 421, 443, 461, 467, 491, 499, 509]

theorem OMA_sp_ok : OMA_sp.all (fun f => decide (2 ≤ f)) = true := by decide +kernel

theorem OMA_bp_ok : OMA_bp.all (fun d => decide (d ≤ 512 ∧ (d % 8 = 3 ∨ d % 8 = 5))) = true := by
  decide +kernel

def OMA_ok (p : ℕ) : Bool :=
  decide (p % 24 ≠ 5 ∧ p % 24 ≠ 23) || decide (p < 2) ||
  OMA_sp.any (fun f => decide (f < p ∧ p % f = 0)) ||
  OMA_bp.any (fun d => decide ((p^2+p+1) % d = 0)) ||
  decide (p ∈ OMA_Q)

theorem OMA_cov : (List.range 16001).all OMA_ok = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro S h1 h2 h3
  have hsub : S ⊆ OMA_Q.toFinset := by
    intro p hp
    obtain ⟨hpr, hmod⟩ := h1 p hp
    have hle := h2 p hp
    have hdiv := h3 p hp
    have hc := List.all_eq_true.mp OMA_cov p (List.mem_range.mpr (by omega))
    simp only [OMA_ok, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
    rcases hc with ((((h | h) | ⟨f, hf, hf2⟩) | ⟨d, hd, hd2⟩) | h)
    · omega
    · exact absurd hpr.two_le (by omega)
    · have h2f := of_decide_eq_true (List.all_eq_true.mp OMA_sp_ok f hf)
      rcases hpr.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hf2.2) with h | h <;> omega
    · have hdb := of_decide_eq_true (List.all_eq_true.mp OMA_bp_ok d hd)
      rcases hdiv d hdb.1 (Nat.dvd_of_mod_eq_zero hd2) with h | h <;> omega
    · exact List.mem_toFinset.mpr h
  calc ∏ p ∈ S, (1 + 1/(p:ℚ) + 1/(p:ℚ)^2)
      ≤ ∏ p ∈ OMA_Q.toFinset, (1 + 1/(p:ℚ) + 1/(p:ℚ)^2) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun i _ => by positivity)
          (fun i _ _ => by
            have h1 : (0:ℚ) ≤ 1/(i:ℚ) := by positivity
            have h2 : (0:ℚ) ≤ 1/(i:ℚ)^2 := by positivity
            linarith)
    _ = (OMA_Q.map (fun p : ℕ => 1 + 1/(p:ℚ) + 1/(p:ℚ)^2)).prod := List.prod_toFinset _ OMA_nodup
    _ ≤ 149/100 := OMA_val

