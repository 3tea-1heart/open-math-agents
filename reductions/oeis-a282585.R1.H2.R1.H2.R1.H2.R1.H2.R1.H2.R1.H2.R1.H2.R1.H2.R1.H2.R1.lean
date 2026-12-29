import OMAReductions.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282585.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3350 (cases in [3201, 3350]). -/

namespace OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282585

private theorem exists_3201 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3201 :=
  ⟨1, 181, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3202 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3202 :=
  ⟨1, 101, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3203 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3203 :=
  ⟨1, 1, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3204 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3204 :=
  ⟨1, 2, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3205 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3205 :=
  ⟨1, 3, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3206 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3206 :=
  ⟨1, 202, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3207 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3207 :=
  ⟨1, 5, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3208 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3208 :=
  ⟨1, 6, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3209 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3209 :=
  ⟨1, 7, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3210 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3210 :=
  ⟨1, 767, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3211 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3211 :=
  ⟨1, 191, 797, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3212 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3212 :=
  ⟨1, 111, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3213 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3213 :=
  ⟨1, 1, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3214 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3214 :=
  ⟨1, 1, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3215 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3215 :=
  ⟨1, 2, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3216 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3216 :=
  ⟨1, 3, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3217 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3217 :=
  ⟨1, 5, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3218 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3218 :=
  ⟨1, 5, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3219 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3219 :=
  ⟨1, 6, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3220 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3220 :=
  ⟨1, 7, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3221 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3221 :=
  ⟨2, 7, 1221, 1991, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3222 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3222 :=
  ⟨1, 101, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3223 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3223 :=
  ⟨1, 11, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3224 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3224 :=
  ⟨1, 11, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3225 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3225 :=
  ⟨1, 1, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3226 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3226 :=
  ⟨1, 2, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3227 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3227 :=
  ⟨1, 3, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3228 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3228 :=
  ⟨1, 66, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3229 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3229 :=
  ⟨1, 5, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3230 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3230 :=
  ⟨1, 6, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3231 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3231 :=
  ⟨1, 7, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3232 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3232 :=
  ⟨1, 111, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3233 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3233 :=
  ⟨1, 262, 979, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3234 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3234 :=
  ⟨1, 22, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3235 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3235 :=
  ⟨1, 11, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3236 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3236 :=
  ⟨1, 353, 1111, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3237 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3237 :=
  ⟨1, 55, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3238 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3238 :=
  ⟨1, 66, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3239 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3239 :=
  ⟨1, 77, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3240 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3240 :=
  ⟨1, 797, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3241 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3241 :=
  ⟨2, 797, 1001, 1441, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3242 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3242 :=
  ⟨1, 141, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3243 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3243 :=
  ⟨1, 101, 919, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3244 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3244 :=
  ⟨1, 141, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3245 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3245 :=
  ⟨1, 33, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3246 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3246 :=
  ⟨1, 22, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3247 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3247 :=
  ⟨1, 55, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3248 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3248 :=
  ⟨1, 66, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3249 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3249 :=
  ⟨1, 77, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3250 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3250 :=
  ⟨2, 77, 949, 2222, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3251 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3251 :=
  ⟨3, 77, 949, 2222, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3252 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3252 :=
  ⟨1, 131, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3253 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3253 :=
  ⟨1, 101, 929, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3254 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3254 :=
  ⟨1, 151, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 151).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3255 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3255 :=
  ⟨1, 141, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3256 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3256 :=
  ⟨1, 373, 1111, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3257 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3257 :=
  ⟨1, 33, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3258 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3258 :=
  ⟨1, 66, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3259 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3259 :=
  ⟨1, 77, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3260 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3260 :=
  ⟨1, 707, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3261 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3261 :=
  ⟨1, 818, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3262 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3262 :=
  ⟨1, 141, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3263 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3263 :=
  ⟨1, 101, 939, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3264 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3264 :=
  ⟨1, 161, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3265 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3265 :=
  ⟨1, 151, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 151).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3266 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3266 :=
  ⟨1, 262, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3267 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3267 :=
  ⟨1, 55, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3268 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3268 :=
  ⟨1, 55, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3269 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3269 :=
  ⟨1, 77, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3270 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3270 :=
  ⟨1, 717, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3271 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3271 :=
  ⟨2, 717, 1001, 1551, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3272 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3272 :=
  ⟨1, 151, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 151).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3273 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3273 :=
  ⟨1, 101, 949, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3274 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3274 :=
  ⟨1, 282, 989, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3275 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3275 :=
  ⟨1, 161, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3276 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3276 :=
  ⟨1, 393, 1111, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3277 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3277 :=
  ⟨1, 626, 989, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3278 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3278 :=
  ⟨1, 66, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3279 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3279 :=
  ⟨1, 55, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3280 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3280 :=
  ⟨1, 727, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3281 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3281 :=
  ⟨1, 838, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3282 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3282 :=
  ⟨1, 161, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3283 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3283 :=
  ⟨1, 101, 959, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3284 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3284 :=
  ⟨1, 181, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3285 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3285 :=
  ⟨1, 303, 979, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3286 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3286 :=
  ⟨1, 282, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3287 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3287 :=
  ⟨1, 646, 979, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3288 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3288 :=
  ⟨1, 515, 1001, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 103).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3289 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3289 :=
  ⟨1, 77, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3290 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3290 :=
  ⟨1, 66, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3291 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3291 :=
  ⟨2, 66, 1001, 2222, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3292 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3292 :=
  ⟨1, 191, 878, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3293 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3293 :=
  ⟨1, 101, 969, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3294 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3294 :=
  ⟨1, 191, 1111, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3295 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3295 :=
  ⟨1, 181, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3296 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3296 :=
  ⟨1, 303, 1001, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3297 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3297 :=
  ⟨1, 606, 919, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3298 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3298 :=
  ⟨1, 707, 929, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3299 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3299 :=
  ⟨1, 818, 929, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3300 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3300 :=
  ⟨1, 919, 939, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3301 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3301 :=
  ⟨1, 77, 1001, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3302 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3302 :=
  ⟨1, 181, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3303 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3303 :=
  ⟨1, 101, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3304 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3304 :=
  ⟨1, 323, 989, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3305 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3305 :=
  ⟨1, 191, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3306 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3306 :=
  ⟨1, 313, 1001, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 313).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3307 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3307 :=
  ⟨1, 303, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3308 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3308 :=
  ⟨1, 535, 1001, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 107).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3309 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3309 :=
  ⟨1, 646, 1001, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3310 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3310 :=
  ⟨1, 757, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3311 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3311 :=
  ⟨2, 757, 1001, 1551, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3312 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3312 :=
  ⟨1, 191, 898, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3313 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3313 :=
  ⟨1, 101, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3314 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3314 :=
  ⟨1, 101, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3315 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3315 :=
  ⟨1, 323, 989, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3316 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3316 :=
  ⟨1, 202, 1111, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3317 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3317 :=
  ⟨1, 313, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 313).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3318 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3318 :=
  ⟨1, 545, 1001, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3319 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3319 :=
  ⟨1, 818, 949, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3320 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3320 :=
  ⟨1, 767, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3321 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3321 :=
  ⟨1, 878, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3322 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3322 :=
  ⟨1, 989, 1111, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3323 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3323 :=
  ⟨1, 111, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3324 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3324 :=
  ⟨1, 1, 1551, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3325 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3325 :=
  ⟨1, 2, 1551, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3326 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3326 :=
  ⟨1, 3, 1551, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3327 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3327 :=
  ⟨1, 323, 1001, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3328 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3328 :=
  ⟨1, 5, 1551, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3329 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3329 :=
  ⟨1, 6, 1551, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3330 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3330 :=
  ⟨1, 7, 1551, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3331 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3331 :=
  ⟨2, 7, 1551, 1771, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3332 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3332 :=
  ⟨3, 7, 1551, 1771, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3333 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3333 :=
  ⟨1, 131, 979, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3334 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3334 :=
  ⟨1, 11, 1551, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3335 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3335 :=
  ⟨1, 1, 1111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3336 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3336 :=
  ⟨1, 2, 1111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3337 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3337 :=
  ⟨1, 3, 1111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3338 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3338 :=
  ⟨1, 565, 1001, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3339 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3339 :=
  ⟨1, 5, 1111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3340 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3340 :=
  ⟨1, 6, 1111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3341 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3341 :=
  ⟨1, 7, 1111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3342 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3342 :=
  ⟨2, 7, 1111, 2222, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3343 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3343 :=
  ⟨1, 131, 989, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3344 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3344 :=
  ⟨1, 131, 1221, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3345 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3345 :=
  ⟨1, 11, 1111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3346 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3346 :=
  ⟨1, 353, 1001, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3347 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3347 :=
  ⟨1, 606, 969, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3348 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3348 :=
  ⟨1, 707, 979, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_3349 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3349 :=
  ⟨1, 818, 979, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_3350 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 3350 :=
  ⟨1, 797, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩

private theorem block_3201_3225 (n : ℕ) (hlo : 3201 ≤ n) (hhi : n ≤ 3225) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3201
  · exact exists_3202
  · exact exists_3203
  · exact exists_3204
  · exact exists_3205
  · exact exists_3206
  · exact exists_3207
  · exact exists_3208
  · exact exists_3209
  · exact exists_3210
  · exact exists_3211
  · exact exists_3212
  · exact exists_3213
  · exact exists_3214
  · exact exists_3215
  · exact exists_3216
  · exact exists_3217
  · exact exists_3218
  · exact exists_3219
  · exact exists_3220
  · exact exists_3221
  · exact exists_3222
  · exact exists_3223
  · exact exists_3224
  · exact exists_3225
private theorem block_3226_3250 (n : ℕ) (hlo : 3226 ≤ n) (hhi : n ≤ 3250) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3226
  · exact exists_3227
  · exact exists_3228
  · exact exists_3229
  · exact exists_3230
  · exact exists_3231
  · exact exists_3232
  · exact exists_3233
  · exact exists_3234
  · exact exists_3235
  · exact exists_3236
  · exact exists_3237
  · exact exists_3238
  · exact exists_3239
  · exact exists_3240
  · exact exists_3241
  · exact exists_3242
  · exact exists_3243
  · exact exists_3244
  · exact exists_3245
  · exact exists_3246
  · exact exists_3247
  · exact exists_3248
  · exact exists_3249
  · exact exists_3250
private theorem block_3251_3275 (n : ℕ) (hlo : 3251 ≤ n) (hhi : n ≤ 3275) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3251
  · exact exists_3252
  · exact exists_3253
  · exact exists_3254
  · exact exists_3255
  · exact exists_3256
  · exact exists_3257
  · exact exists_3258
  · exact exists_3259
  · exact exists_3260
  · exact exists_3261
  · exact exists_3262
  · exact exists_3263
  · exact exists_3264
  · exact exists_3265
  · exact exists_3266
  · exact exists_3267
  · exact exists_3268
  · exact exists_3269
  · exact exists_3270
  · exact exists_3271
  · exact exists_3272
  · exact exists_3273
  · exact exists_3274
  · exact exists_3275
private theorem block_3276_3300 (n : ℕ) (hlo : 3276 ≤ n) (hhi : n ≤ 3300) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3276
  · exact exists_3277
  · exact exists_3278
  · exact exists_3279
  · exact exists_3280
  · exact exists_3281
  · exact exists_3282
  · exact exists_3283
  · exact exists_3284
  · exact exists_3285
  · exact exists_3286
  · exact exists_3287
  · exact exists_3288
  · exact exists_3289
  · exact exists_3290
  · exact exists_3291
  · exact exists_3292
  · exact exists_3293
  · exact exists_3294
  · exact exists_3295
  · exact exists_3296
  · exact exists_3297
  · exact exists_3298
  · exact exists_3299
  · exact exists_3300
private theorem block_3301_3325 (n : ℕ) (hlo : 3301 ≤ n) (hhi : n ≤ 3325) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3301
  · exact exists_3302
  · exact exists_3303
  · exact exists_3304
  · exact exists_3305
  · exact exists_3306
  · exact exists_3307
  · exact exists_3308
  · exact exists_3309
  · exact exists_3310
  · exact exists_3311
  · exact exists_3312
  · exact exists_3313
  · exact exists_3314
  · exact exists_3315
  · exact exists_3316
  · exact exists_3317
  · exact exists_3318
  · exact exists_3319
  · exact exists_3320
  · exact exists_3321
  · exact exists_3322
  · exact exists_3323
  · exact exists_3324
  · exact exists_3325
private theorem block_3326_3350 (n : ℕ) (hlo : 3326 ≤ n) (hhi : n ≤ 3350) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_3326
  · exact exists_3327
  · exact exists_3328
  · exact exists_3329
  · exact exists_3330
  · exact exists_3331
  · exact exists_3332
  · exact exists_3333
  · exact exists_3334
  · exact exists_3335
  · exact exists_3336
  · exact exists_3337
  · exact exists_3338
  · exact exists_3339
  · exact exists_3340
  · exact exists_3341
  · exact exists_3342
  · exact exists_3343
  · exact exists_3344
  · exact exists_3345
  · exact exists_3346
  · exact exists_3347
  · exact exists_3348
  · exact exists_3349
  · exact exists_3350

private theorem of_range (n : ℕ) (hlo : 3201 ≤ n) (hN : n ≤ 3350) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 3226 with h3226 | h3226
  · exact block_3201_3225 n hlo (Nat.lt_succ_iff.mp h3226)
  rcases Nat.lt_or_ge n 3251 with h3251 | h3251
  · exact block_3226_3250 n h3226 (Nat.lt_succ_iff.mp h3251)
  rcases Nat.lt_or_ge n 3276 with h3276 | h3276
  · exact block_3251_3275 n h3251 (Nat.lt_succ_iff.mp h3276)
  rcases Nat.lt_or_ge n 3301 with h3301 | h3301
  · exact block_3276_3300 n h3276 (Nat.lt_succ_iff.mp h3301)
  rcases Nat.lt_or_ge n 3326 with h3326 | h3326
  · exact block_3301_3325 n h3301 (Nat.lt_succ_iff.mp h3326)
  exact block_3326_3350 n h3326 hN

def H1 : Prop := ∀ n : ℕ, 3200 < n → n ≤ 3350 → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 3350 < n → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
