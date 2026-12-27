import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1

private def Check (k q : ℕ) : Prop :=
  let p := (260^2-1)/(q*k^2)
  let e := 260^2-p*q*k^2
  let u := p*(260+k*q)
  let v := q*(260+k*p)
  let X := u/e
  let Y := v/e
  let s := 130*X
  let n := 260*k*X*Y-1
  let R := (s^2-n).sqrt
  q < p → u%e=0 → v%e=0 → X.Coprime Y → p ≤ k*Y →
    2 ≤ k*(X-Y) → R^2+n=s^2 → False

private instance (k q : ℕ) : Decidable (Check k q) := by
  unfold Check
  dsimp only
  infer_instance

private theorem use_check {k start len q : ℕ}
    (h : ∀ i : Fin len, Check k (start+i.val))
    (hlo : start ≤ q := by omega) (hhi : q < start+len := by omega) : Check k q := by
  let i : Fin len := ⟨q-start,by omega⟩
  have he : start+i.val=q := by dsimp [i]; omega
  exact he ▸ h i

theorem ckm1 (ν0 ν1 ν2 : _) (h : ∀ i : Fin ν0, Check ν1 (ν2+i.val) := by
    decide +kernel) :
    ∀ i : Fin ν0, Check ν1 (ν2+i.val) := h

private def check_1_4 := ckm1 32 1 4

private def check_1_36 := ckm1 32 1 36

private def check_1_68 := ckm1 32 1 68

private def check_1_100 := ckm1 32 1 100

private def check_1_132 := ckm1 32 1 132

private def check_1_164 := ckm1 32 1 164

private def check_1_196 := ckm1 32 1 196

private def check_1_228 := ckm1 32 1 228

private def check_3_4 := ckm1 32 3 4

private def check_3_36 := ckm1 32 3 36

private def check_3_68 := ckm1 19 3 68

private def check_5_4 := ckm1 32 5 4

private def check_5_36 := ckm1 16 5 36

private def check_7_4 := ckm1 32 7 4

private def check_7_36 := ckm1 2 7 36

private def check_9_4 := ckm1 25 9 4

private def check_11_4 := ckm1 20 11 4

private def check_13_4 := ckm1 16 13 4

private def check_15_4 := ckm1 14 15 4

private def check_17_4 := ckm1 12 17 4

private def check_19_4 := ckm1 10 19 4

private def check_21_4 := ckm1 9 21 4

private def check_23_4 := ckm1 8 23 4

private def check_25_4 := ckm1 7 25 4

private def check_27_4 := ckm1 6 27 4

private def check_29_4 := ckm1 5 29 4

private def check_31_4 := ckm1 5 31 4

private def check_33_4 := ckm1 4 33 4

private def check_35_4 := ckm1 4 35 4

private def check_37_4 := ckm1 4 37 4

private def check_39_4 := ckm1 3 39 4

private def check_41_4 := ckm1 3 41 4

private def check_43_4 := ckm1 3 43 4

private def check_45_4 := ckm1 2 45 4

private def check_47_4 := ckm1 2 47 4

private def check_49_4 := ckm1 2 49 4

private def check_51_4 := ckm1 2 51 4

private def check_53_4 := ckm1 1 53 4

private def check_55_4 := ckm1 1 55 4

private def check_57_4 := ckm1 1 57 4

private def check_59_4 := ckm1 1 59 4

private def check_61_4 := ckm1 1 61 4

private def check_63_4 := ckm1 1 63 4

private theorem grid (k q : ℕ) (hk : k%2=1) (hq : 4 ≤ q) (h : k*q < 260) :
    Check k q := by
  have hkpos : 1 ≤ k := by omega
  have hfour := Nat.mul_le_mul_left k hq
  rw [mul_comm k 4] at hfour
  have hkmax : k ≤ 64 := by omega
  interval_cases k <;> norm_num at hk
  · by_cases ht : q < 36
    · exact use_check check_1_4
    · by_cases ht : q < 68
      · exact use_check check_1_36
      · by_cases ht : q < 100
        · exact use_check check_1_68
        · by_cases ht : q < 132
          · exact use_check check_1_100
          · by_cases ht : q < 164
            · exact use_check check_1_132
            · by_cases ht : q < 196
              · exact use_check check_1_164
              · by_cases ht : q < 228
                · exact use_check check_1_196
                · exact use_check check_1_228
  · by_cases ht : q < 36
    · exact use_check check_3_4
    · by_cases ht : q < 68
      · exact use_check check_3_36
      · exact use_check check_3_68
  · by_cases ht : q < 36
    · exact use_check check_5_4
    · exact use_check check_5_36
  · by_cases ht : q < 36
    · exact use_check check_7_4
    · exact use_check check_7_36
  exacts [use_check check_9_4, use_check check_11_4, use_check check_13_4, use_check check_15_4, use_check check_17_4, use_check check_19_4, use_check check_21_4, use_check check_23_4, use_check check_25_4, use_check check_27_4, use_check check_29_4, use_check check_31_4, use_check check_33_4, use_check check_35_4, use_check check_37_4, use_check check_39_4, use_check check_41_4, use_check check_43_4, use_check check_45_4, use_check check_47_4, use_check check_49_4, use_check check_51_4, use_check check_53_4, use_check check_55_4, use_check check_57_4, use_check check_59_4, use_check check_61_4, use_check check_63_4]

theorem finite_proof : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro k q hk hq hbound
  dsimp only
  intro hp _ hC
  obtain ⟨_,_,hu,hv,hcop,hpr,hgap,hR,_,_⟩ := hC
  exact grid k q hk hq hbound hp hu hv hcop hpr hgap hR

end OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1.finite_proof
