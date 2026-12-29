import OMAReductions.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282585.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3200 (cases in [3051, 3200]). -/

namespace OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282585

private theorem exists_3051 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3051 :=
  ⟨1, 101, 727, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3052 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3052 :=
  ⟨1, 11, 818, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3053 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3053 :=
  ⟨1, 33, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3054 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3054 :=
  ⟨1, 303, 979, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3055 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3055 :=
  ⟨1, 55, 777, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3056 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3056 :=
  ⟨1, 66, 767, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3057 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3057 :=
  ⟨1, 77, 757, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3058 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3058 :=
  ⟨1, 66, 989, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3059 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3059 :=
  ⟨1, 55, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3060 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3060 :=
  ⟨1, 191, 646, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3061 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3061 :=
  ⟨1, 101, 737, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3062 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3062 :=
  ⟨1, 1, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3063 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3063 :=
  ⟨1, 2, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3064 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3064 :=
  ⟨1, 3, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3065 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3065 :=
  ⟨1, 55, 787, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3066 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3066 :=
  ⟨1, 5, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3067 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3067 :=
  ⟨1, 6, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3068 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3068 :=
  ⟨1, 7, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3069 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3069 :=
  ⟨1, 77, 989, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3070 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3070 :=
  ⟨1, 66, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3071 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3071 :=
  ⟨1, 111, 737, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3072 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3072 :=
  ⟨1, 11, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3073 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3073 :=
  ⟨1, 101, 969, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3074 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3074 :=
  ⟨1, 33, 818, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3075 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3075 :=
  ⟨1, 55, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3076 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3076 :=
  ⟨1, 66, 787, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3077 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3077 :=
  ⟨1, 77, 777, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3078 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3078 :=
  ⟨1, 707, 929, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3079 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3079 :=
  ⟨1, 878, 979, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3080 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3080 :=
  ⟨1, 262, 595, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3081 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3081 :=
  ⟨1, 77, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3082 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3082 :=
  ⟨1, 1, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3083 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3083 :=
  ⟨1, 2, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3084 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3084 :=
  ⟨1, 3, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3085 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3085 :=
  ⟨1, 202, 1111, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3086 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3086 :=
  ⟨1, 5, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3087 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3087 :=
  ⟨1, 6, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3088 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3088 :=
  ⟨1, 7, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3089 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3089 :=
  ⟨1, 646, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3090 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3090 :=
  ⟨1, 373, 494, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3091 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3091 :=
  ⟨1, 101, 767, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3092 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3092 :=
  ⟨1, 11, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3093 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3093 :=
  ⟨1, 101, 989, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3094 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3094 :=
  ⟨1, 33, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3095 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3095 :=
  ⟨1, 454, 979, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3096 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3096 :=
  ⟨1, 55, 818, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3097 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3097 :=
  ⟨1, 77, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3098 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3098 :=
  ⟨1, 545, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3099 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3099 :=
  ⟨1, 898, 979, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3100 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3100 :=
  ⟨1, 282, 595, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3101 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3101 :=
  ⟨1, 101, 777, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3102 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3102 :=
  ⟨1, 1, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3103 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3103 :=
  ⟨1, 2, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3104 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3104 :=
  ⟨1, 1, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3105 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3105 :=
  ⟨1, 2, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3106 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3106 :=
  ⟨1, 3, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3107 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3107 :=
  ⟨1, 6, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3108 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3108 :=
  ⟨1, 5, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3109 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3109 :=
  ⟨1, 6, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3110 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3110 :=
  ⟨1, 7, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3111 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3111 :=
  ⟨1, 101, 787, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3112 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3112 :=
  ⟨1, 11, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3113 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3113 :=
  ⟨1, 131, 979, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3114 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3114 :=
  ⟨1, 11, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3115 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3115 :=
  ⟨1, 1, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3116 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3116 :=
  ⟨1, 2, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3117 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3117 :=
  ⟨1, 3, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3118 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3118 :=
  ⟨1, 77, 818, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3119 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3119 :=
  ⟨1, 5, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3120 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3120 :=
  ⟨1, 6, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3121 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3121 :=
  ⟨1, 7, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3122 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3122 :=
  ⟨1, 1, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3123 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3123 :=
  ⟨1, 2, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3124 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3124 :=
  ⟨1, 3, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3125 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3125 :=
  ⟨1, 11, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3126 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3126 :=
  ⟨1, 5, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3127 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3127 :=
  ⟨1, 6, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3128 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3128 :=
  ⟨1, 7, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3129 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3129 :=
  ⟨2, 7, 898, 2222, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3130 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3130 :=
  ⟨1, 797, 1111, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3131 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3131 :=
  ⟨1, 111, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3132 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3132 :=
  ⟨1, 11, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3133 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3133 :=
  ⟨1, 141, 989, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3134 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3134 :=
  ⟨1, 33, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3135 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3135 :=
  ⟨1, 131, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3136 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3136 :=
  ⟨1, 22, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3137 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3137 :=
  ⟨1, 474, 1001, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3138 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3138 :=
  ⟨1, 77, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3139 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3139 :=
  ⟨2, 77, 838, 2222, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3140 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3140 :=
  ⟨1, 929, 989, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3141 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3141 :=
  ⟨1, 131, 787, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3142 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3142 :=
  ⟨1, 101, 818, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3143 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3143 :=
  ⟨1, 1, 919, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3144 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3144 :=
  ⟨1, 2, 919, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3145 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3145 :=
  ⟨1, 3, 919, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3146 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3146 :=
  ⟨1, 373, 1001, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3147 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3147 :=
  ⟨1, 5, 919, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3148 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3148 :=
  ⟨1, 6, 919, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3149 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3149 :=
  ⟨1, 7, 919, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3150 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3150 :=
  ⟨1, 707, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3151 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3151 :=
  ⟨1, 131, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3152 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3152 :=
  ⟨1, 111, 818, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3153 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3153 :=
  ⟨1, 1, 929, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3154 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3154 :=
  ⟨1, 2, 929, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3155 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3155 :=
  ⟨1, 3, 929, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3156 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3156 :=
  ⟨1, 55, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3157 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3157 :=
  ⟨1, 5, 929, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3158 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3158 :=
  ⟨1, 6, 929, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3159 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3159 :=
  ⟨1, 7, 929, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3160 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3160 :=
  ⟨1, 717, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3161 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3161 :=
  ⟨1, 141, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3162 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3162 :=
  ⟨1, 101, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3163 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3163 :=
  ⟨1, 1, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3164 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3164 :=
  ⟨1, 2, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3165 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3165 :=
  ⟨1, 3, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3166 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3166 :=
  ⟨1, 393, 1001, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3167 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3167 :=
  ⟨1, 5, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3168 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3168 :=
  ⟨1, 6, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3169 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3169 :=
  ⟨1, 7, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3170 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3170 :=
  ⟨1, 727, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3171 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3171 :=
  ⟨1, 151, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 151).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3172 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3172 :=
  ⟨1, 111, 838, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3173 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3173 :=
  ⟨1, 1, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3174 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3174 :=
  ⟨1, 2, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3175 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3175 :=
  ⟨1, 3, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3176 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3176 :=
  ⟨1, 55, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3177 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3177 :=
  ⟨1, 5, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3178 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3178 :=
  ⟨1, 6, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3179 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3179 :=
  ⟨1, 7, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3180 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3180 :=
  ⟨1, 66, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3181 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3181 :=
  ⟨1, 161, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3182 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3182 :=
  ⟨1, 101, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3183 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3183 :=
  ⟨1, 1, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3184 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3184 :=
  ⟨1, 2, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3185 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3185 :=
  ⟨1, 3, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3186 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3186 :=
  ⟨1, 303, 1111, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3187 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3187 :=
  ⟨1, 5, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3188 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3188 :=
  ⟨1, 6, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3189 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3189 :=
  ⟨1, 7, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3190 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3190 :=
  ⟨1, 979, 989, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3191 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3191 :=
  ⟨1, 77, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3192 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3192 :=
  ⟨1, 111, 858, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3193 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3193 :=
  ⟨1, 1, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3194 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3194 :=
  ⟨1, 2, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3195 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3195 :=
  ⟨1, 3, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3196 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3196 :=
  ⟨1, 313, 1111, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 313).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3197 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3197 :=
  ⟨1, 5, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3198 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3198 :=
  ⟨1, 6, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3199 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3199 :=
  ⟨1, 7, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3200 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3200 :=
  ⟨1, 757, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩

private theorem block_3051_3075 (n : ℕ) (hlo : 3051 ≤ n) (hhi : n ≤ 3075) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3051
  · exact exists_3052
  · exact exists_3053
  · exact exists_3054
  · exact exists_3055
  · exact exists_3056
  · exact exists_3057
  · exact exists_3058
  · exact exists_3059
  · exact exists_3060
  · exact exists_3061
  · exact exists_3062
  · exact exists_3063
  · exact exists_3064
  · exact exists_3065
  · exact exists_3066
  · exact exists_3067
  · exact exists_3068
  · exact exists_3069
  · exact exists_3070
  · exact exists_3071
  · exact exists_3072
  · exact exists_3073
  · exact exists_3074
  · exact exists_3075
private theorem block_3076_3100 (n : ℕ) (hlo : 3076 ≤ n) (hhi : n ≤ 3100) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3076
  · exact exists_3077
  · exact exists_3078
  · exact exists_3079
  · exact exists_3080
  · exact exists_3081
  · exact exists_3082
  · exact exists_3083
  · exact exists_3084
  · exact exists_3085
  · exact exists_3086
  · exact exists_3087
  · exact exists_3088
  · exact exists_3089
  · exact exists_3090
  · exact exists_3091
  · exact exists_3092
  · exact exists_3093
  · exact exists_3094
  · exact exists_3095
  · exact exists_3096
  · exact exists_3097
  · exact exists_3098
  · exact exists_3099
  · exact exists_3100
private theorem block_3101_3125 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3125) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3101
  · exact exists_3102
  · exact exists_3103
  · exact exists_3104
  · exact exists_3105
  · exact exists_3106
  · exact exists_3107
  · exact exists_3108
  · exact exists_3109
  · exact exists_3110
  · exact exists_3111
  · exact exists_3112
  · exact exists_3113
  · exact exists_3114
  · exact exists_3115
  · exact exists_3116
  · exact exists_3117
  · exact exists_3118
  · exact exists_3119
  · exact exists_3120
  · exact exists_3121
  · exact exists_3122
  · exact exists_3123
  · exact exists_3124
  · exact exists_3125
private theorem block_3126_3150 (n : ℕ) (hlo : 3126 ≤ n) (hhi : n ≤ 3150) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3126
  · exact exists_3127
  · exact exists_3128
  · exact exists_3129
  · exact exists_3130
  · exact exists_3131
  · exact exists_3132
  · exact exists_3133
  · exact exists_3134
  · exact exists_3135
  · exact exists_3136
  · exact exists_3137
  · exact exists_3138
  · exact exists_3139
  · exact exists_3140
  · exact exists_3141
  · exact exists_3142
  · exact exists_3143
  · exact exists_3144
  · exact exists_3145
  · exact exists_3146
  · exact exists_3147
  · exact exists_3148
  · exact exists_3149
  · exact exists_3150
private theorem block_3151_3175 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3175) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3151
  · exact exists_3152
  · exact exists_3153
  · exact exists_3154
  · exact exists_3155
  · exact exists_3156
  · exact exists_3157
  · exact exists_3158
  · exact exists_3159
  · exact exists_3160
  · exact exists_3161
  · exact exists_3162
  · exact exists_3163
  · exact exists_3164
  · exact exists_3165
  · exact exists_3166
  · exact exists_3167
  · exact exists_3168
  · exact exists_3169
  · exact exists_3170
  · exact exists_3171
  · exact exists_3172
  · exact exists_3173
  · exact exists_3174
  · exact exists_3175
private theorem block_3176_3200 (n : ℕ) (hlo : 3176 ≤ n) (hhi : n ≤ 3200) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3176
  · exact exists_3177
  · exact exists_3178
  · exact exists_3179
  · exact exists_3180
  · exact exists_3181
  · exact exists_3182
  · exact exists_3183
  · exact exists_3184
  · exact exists_3185
  · exact exists_3186
  · exact exists_3187
  · exact exists_3188
  · exact exists_3189
  · exact exists_3190
  · exact exists_3191
  · exact exists_3192
  · exact exists_3193
  · exact exists_3194
  · exact exists_3195
  · exact exists_3196
  · exact exists_3197
  · exact exists_3198
  · exact exists_3199
  · exact exists_3200

private theorem of_range (n : ℕ) (hlo : 3051 ≤ n) (hN : n ≤ 3200) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 3076 with h3076 | h3076
  · exact block_3051_3075 n hlo (Nat.lt_succ_iff.mp h3076)
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact block_3076_3100 n h3076 (Nat.lt_succ_iff.mp h3101)
  rcases Nat.lt_or_ge n 3126 with h3126 | h3126
  · exact block_3101_3125 n h3101 (Nat.lt_succ_iff.mp h3126)
  rcases Nat.lt_or_ge n 3151 with h3151 | h3151
  · exact block_3126_3150 n h3126 (Nat.lt_succ_iff.mp h3151)
  rcases Nat.lt_or_ge n 3176 with h3176 | h3176
  · exact block_3151_3175 n h3151 (Nat.lt_succ_iff.mp h3176)
  exact block_3176_3200 n h3176 hN

def H1 : Prop := ∀ n : ℕ, 3050 < n → n ≤ 3200 → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 3200 < n → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
