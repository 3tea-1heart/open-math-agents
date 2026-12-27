import OMAReductions.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hpos : 0 < 901) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 901)) (h69984 : 901 % 69984 ≠ 0) (h64 : 901 % 64 ≠ 0) (h22a : 901 % 22 ≠ 1) (h22b : 901 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (901:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hpos : 0 < 902) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 902)) (h69984 : 902 % 69984 ≠ 0) (h64 : 902 % 64 ≠ 0) (h22a : 902 % 22 ≠ 1) (h22b : 902 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (902:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hpos : 0 < 903) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 903)) (h69984 : 903 % 69984 ≠ 0) (h64 : 903 % 64 ≠ 0) (h22a : 903 % 22 ≠ 1) (h22b : 903 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (903:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_904 (hpos : 0 < 904) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 904)) (h69984 : 904 % 69984 ≠ 0) (h64 : 904 % 64 ≠ 0) (h22a : 904 % 22 ≠ 1) (h22b : 904 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (904:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hpos : 0 < 905) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 905)) (h69984 : 905 % 69984 ≠ 0) (h64 : 905 % 64 ≠ 0) (h22a : 905 % 22 ≠ 1) (h22b : 905 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (905:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨194, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hpos : 0 < 906) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 906)) (h69984 : 906 % 69984 ≠ 0) (h64 : 906 % 64 ≠ 0) (h22a : 906 % 22 ≠ 1) (h22b : 906 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (906:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hpos : 0 < 907) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 907)) (h69984 : 907 % 69984 ≠ 0) (h64 : 907 % 64 ≠ 0) (h22a : 907 % 22 ≠ 1) (h22b : 907 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (907:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hpos : 0 < 908) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 908)) (h69984 : 908 % 69984 ≠ 0) (h64 : 908 % 64 ≠ 0) (h22a : 908 % 22 ≠ 1) (h22b : 908 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (908:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hpos : 0 < 909) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 909)) (h69984 : 909 % 69984 ≠ 0) (h64 : 909 % 64 ≠ 0) (h22a : 909 % 22 ≠ 1) (h22b : 909 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (909:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hpos : 0 < 910) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 910)) (h69984 : 910 % 69984 ≠ 0) (h64 : 910 % 64 ≠ 0) (h22a : 910 % 22 ≠ 1) (h22b : 910 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (910:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hpos : 0 < 911) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 911)) (h69984 : 911 % 69984 ≠ 0) (h64 : 911 % 64 ≠ 0) (h22a : 911 % 22 ≠ 1) (h22b : 911 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (911:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hpos : 0 < 912) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 912)) (h69984 : 912 % 69984 ≠ 0) (h64 : 912 % 64 ≠ 0) (h22a : 912 % 22 ≠ 1) (h22b : 912 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (912:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (hpos : 0 < 913) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 913)) (h69984 : 913 % 69984 ≠ 0) (h64 : 913 % 64 ≠ 0) (h22a : 913 % 22 ≠ 1) (h22b : 913 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (913:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hpos : 0 < 914) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 914)) (h69984 : 914 % 69984 ≠ 0) (h64 : 914 % 64 ≠ 0) (h22a : 914 % 22 ≠ 1) (h22b : 914 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (914:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨68, 17, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hpos : 0 < 915) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 915)) (h69984 : 915 % 69984 ≠ 0) (h64 : 915 % 64 ≠ 0) (h22a : 915 % 22 ≠ 1) (h22b : 915 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (915:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨137, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hpos : 0 < 916) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 916)) (h69984 : 916 % 69984 ≠ 0) (h64 : 916 % 64 ≠ 0) (h22a : 916 % 22 ≠ 1) (h22b : 916 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (916:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hpos : 0 < 917) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 917)) (h69984 : 917 % 69984 ≠ 0) (h64 : 917 % 64 ≠ 0) (h22a : 917 % 22 ≠ 1) (h22b : 917 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (917:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hpos : 0 < 918) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 918)) (h69984 : 918 % 69984 ≠ 0) (h64 : 918 % 64 ≠ 0) (h22a : 918 % 22 ≠ 1) (h22b : 918 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (918:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨430, 57, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hpos : 0 < 919) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 919)) (h69984 : 919 % 69984 ≠ 0) (h64 : 919 % 64 ≠ 0) (h22a : 919 % 22 ≠ 1) (h22b : 919 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (919:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hpos : 0 < 920) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 920)) (h69984 : 920 % 69984 ≠ 0) (h64 : 920 % 64 ≠ 0) (h22a : 920 % 22 ≠ 1) (h22b : 920 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (920:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hpos : 0 < 921) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 921)) (h69984 : 921 % 69984 ≠ 0) (h64 : 921 % 64 ≠ 0) (h22a : 921 % 22 ≠ 1) (h22b : 921 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (921:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_922 (hpos : 0 < 922) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 922)) (h69984 : 922 % 69984 ≠ 0) (h64 : 922 % 64 ≠ 0) (h22a : 922 % 22 ≠ 1) (h22b : 922 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (922:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨208, 25, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hpos : 0 < 923) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 923)) (h69984 : 923 % 69984 ≠ 0) (h64 : 923 % 64 ≠ 0) (h22a : 923 % 22 ≠ 1) (h22b : 923 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (923:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hpos : 0 < 924) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 924)) (h69984 : 924 % 69984 ≠ 0) (h64 : 924 % 64 ≠ 0) (h22a : 924 % 22 ≠ 1) (h22b : 924 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (924:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 12, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hpos : 0 < 925) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 925)) (h69984 : 925 % 69984 ≠ 0) (h64 : 925 % 64 ≠ 0) (h22a : 925 % 22 ≠ 1) (h22b : 925 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (925:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_926 (hpos : 0 < 926) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 926)) (h69984 : 926 % 69984 ≠ 0) (h64 : 926 % 64 ≠ 0) (h22a : 926 % 22 ≠ 1) (h22b : 926 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (926:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hpos : 0 < 927) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 927)) (h69984 : 927 % 69984 ≠ 0) (h64 : 927 % 64 ≠ 0) (h22a : 927 % 22 ≠ 1) (h22b : 927 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (927:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hpos : 0 < 928) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 928)) (h69984 : 928 % 69984 ≠ 0) (h64 : 928 % 64 ≠ 0) (h22a : 928 % 22 ≠ 1) (h22b : 928 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (928:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hpos : 0 < 929) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 929)) (h69984 : 929 % 69984 ≠ 0) (h64 : 929 % 64 ≠ 0) (h22a : 929 % 22 ≠ 1) (h22b : 929 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (929:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨154, 29, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hpos : 0 < 930) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 930)) (h69984 : 930 % 69984 ≠ 0) (h64 : 930 % 64 ≠ 0) (h22a : 930 % 22 ≠ 1) (h22b : 930 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (930:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 19, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hpos : 0 < 931) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 931)) (h69984 : 931 % 69984 ≠ 0) (h64 : 931 % 64 ≠ 0) (h22a : 931 % 22 ≠ 1) (h22b : 931 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (931:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨77, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hpos : 0 < 932) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 932)) (h69984 : 932 % 69984 ≠ 0) (h64 : 932 % 64 ≠ 0) (h22a : 932 % 22 ≠ 1) (h22b : 932 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (932:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hpos : 0 < 933) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 933)) (h69984 : 933 % 69984 ≠ 0) (h64 : 933 % 64 ≠ 0) (h22a : 933 % 22 ≠ 1) (h22b : 933 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (933:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 18, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hpos : 0 < 934) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 934)) (h69984 : 934 % 69984 ≠ 0) (h64 : 934 % 64 ≠ 0) (h22a : 934 % 22 ≠ 1) (h22b : 934 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (934:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨97, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hpos : 0 < 935) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 935)) (h69984 : 935 % 69984 ≠ 0) (h64 : 935 % 64 ≠ 0) (h22a : 935 % 22 ≠ 1) (h22b : 935 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (935:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hpos : 0 < 936) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 936)) (h69984 : 936 % 69984 ≠ 0) (h64 : 936 % 64 ≠ 0) (h22a : 936 % 22 ≠ 1) (h22b : 936 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (936:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hpos : 0 < 937) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 937)) (h69984 : 937 % 69984 ≠ 0) (h64 : 937 % 64 ≠ 0) (h22a : 937 % 22 ≠ 1) (h22b : 937 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (937:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hpos : 0 < 938) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 938)) (h69984 : 938 % 69984 ≠ 0) (h64 : 938 % 64 ≠ 0) (h22a : 938 % 22 ≠ 1) (h22b : 938 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (938:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨67, 11, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hpos : 0 < 939) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 939)) (h69984 : 939 % 69984 ≠ 0) (h64 : 939 % 64 ≠ 0) (h22a : 939 % 22 ≠ 1) (h22b : 939 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (939:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2880, 179, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hpos : 0 < 940) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 940)) (h69984 : 940 % 69984 ≠ 0) (h64 : 940 % 64 ≠ 0) (h22a : 940 % 22 ≠ 1) (h22b : 940 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (940:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨182, 32, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hpos : 0 < 941) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 941)) (h69984 : 941 % 69984 ≠ 0) (h64 : 941 % 64 ≠ 0) (h22a : 941 % 22 ≠ 1) (h22b : 941 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (941:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hpos : 0 < 942) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 942)) (h69984 : 942 % 69984 ≠ 0) (h64 : 942 % 64 ≠ 0) (h22a : 942 % 22 ≠ 1) (h22b : 942 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (942:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨730, 81, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hpos : 0 < 943) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 943)) (h69984 : 943 % 69984 ≠ 0) (h64 : 943 % 64 ≠ 0) (h22a : 943 % 22 ≠ 1) (h22b : 943 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (943:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_944 (hpos : 0 < 944) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 944)) (h69984 : 944 % 69984 ≠ 0) (h64 : 944 % 64 ≠ 0) (h22a : 944 % 22 ≠ 1) (h22b : 944 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (944:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hpos : 0 < 945) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 945)) (h69984 : 945 % 69984 ≠ 0) (h64 : 945 % 64 ≠ 0) (h22a : 945 % 22 ≠ 1) (h22b : 945 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (945:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hpos : 0 < 946) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 946)) (h69984 : 946 % 69984 ≠ 0) (h64 : 946 % 64 ≠ 0) (h22a : 946 % 22 ≠ 1) (h22b : 946 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (946:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hpos : 0 < 947) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 947)) (h69984 : 947 % 69984 ≠ 0) (h64 : 947 % 64 ≠ 0) (h22a : 947 % 22 ≠ 1) (h22b : 947 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (947:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_948 (hpos : 0 < 948) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 948)) (h69984 : 948 % 69984 ≠ 0) (h64 : 948 % 64 ≠ 0) (h22a : 948 % 22 ≠ 1) (h22b : 948 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (948:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hpos : 0 < 949) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 949)) (h69984 : 949 % 69984 ≠ 0) (h64 : 949 % 64 ≠ 0) (h22a : 949 % 22 ≠ 1) (h22b : 949 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (949:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hpos : 0 < 950) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 950)) (h69984 : 950 % 69984 ≠ 0) (h64 : 950 % 64 ≠ 0) (h22a : 950 % 22 ≠ 1) (h22b : 950 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (950:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 15, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hpos : 0 < 951) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 951)) (h69984 : 951 % 69984 ≠ 0) (h64 : 951 % 64 ≠ 0) (h22a : 951 % 22 ≠ 1) (h22b : 951 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (951:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨129, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hpos : 0 < 952) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 952)) (h69984 : 952 % 69984 ≠ 0) (h64 : 952 % 64 ≠ 0) (h22a : 952 % 22 ≠ 1) (h22b : 952 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (952:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hpos : 0 < 953) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 953)) (h69984 : 953 % 69984 ≠ 0) (h64 : 953 % 64 ≠ 0) (h22a : 953 % 22 ≠ 1) (h22b : 953 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (953:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨98, 21, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hpos : 0 < 954) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 954)) (h69984 : 954 % 69984 ≠ 0) (h64 : 954 % 64 ≠ 0) (h22a : 954 % 22 ≠ 1) (h22b : 954 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (954:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hpos : 0 < 955) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 955)) (h69984 : 955 % 69984 ≠ 0) (h64 : 955 % 64 ≠ 0) (h22a : 955 % 22 ≠ 1) (h22b : 955 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (955:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨100, 19, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hpos : 0 < 956) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 956)) (h69984 : 956 % 69984 ≠ 0) (h64 : 956 % 64 ≠ 0) (h22a : 956 % 22 ≠ 1) (h22b : 956 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (956:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hpos : 0 < 957) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 957)) (h69984 : 957 % 69984 ≠ 0) (h64 : 957 % 64 ≠ 0) (h22a : 957 % 22 ≠ 1) (h22b : 957 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (957:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨166, 28, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (hpos : 0 < 958) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 958)) (h69984 : 958 % 69984 ≠ 0) (h64 : 958 % 64 ≠ 0) (h22a : 958 % 22 ≠ 1) (h22b : 958 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (958:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hpos : 0 < 959) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 959)) (h69984 : 959 % 69984 ≠ 0) (h64 : 959 % 64 ≠ 0) (h22a : 959 % 22 ≠ 1) (h22b : 959 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (959:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hpos : 0 < 960) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 960)) (h69984 : 960 % 69984 ≠ 0) (h64 : 960 % 64 ≠ 0) (h22a : 960 % 22 ≠ 1) (h22b : 960 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (960:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_961 (hpos : 0 < 961) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 961)) (h69984 : 961 % 69984 ≠ 0) (h64 : 961 % 64 ≠ 0) (h22a : 961 % 22 ≠ 1) (h22b : 961 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (961:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hpos : 0 < 962) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 962)) (h69984 : 962 % 69984 ≠ 0) (h64 : 962 % 64 ≠ 0) (h22a : 962 % 22 ≠ 1) (h22b : 962 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (962:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hpos : 0 < 963) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 963)) (h69984 : 963 % 69984 ≠ 0) (h64 : 963 % 64 ≠ 0) (h22a : 963 % 22 ≠ 1) (h22b : 963 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (963:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hpos : 0 < 964) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 964)) (h69984 : 964 % 69984 ≠ 0) (h64 : 964 % 64 ≠ 0) (h22a : 964 % 22 ≠ 1) (h22b : 964 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (964:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hpos : 0 < 965) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 965)) (h69984 : 965 % 69984 ≠ 0) (h64 : 965 % 64 ≠ 0) (h22a : 965 % 22 ≠ 1) (h22b : 965 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (965:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_966 (hpos : 0 < 966) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 966)) (h69984 : 966 % 69984 ≠ 0) (h64 : 966 % 64 ≠ 0) (h22a : 966 % 22 ≠ 1) (h22b : 966 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (966:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨228, 29, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hpos : 0 < 967) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 967)) (h69984 : 967 % 69984 ≠ 0) (h64 : 967 % 64 ≠ 0) (h22a : 967 % 22 ≠ 1) (h22b : 967 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (967:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hpos : 0 < 968) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 968)) (h69984 : 968 % 69984 ≠ 0) (h64 : 968 % 64 ≠ 0) (h22a : 968 % 22 ≠ 1) (h22b : 968 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (968:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hpos : 0 < 969) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 969)) (h69984 : 969 % 69984 ≠ 0) (h64 : 969 % 64 ≠ 0) (h22a : 969 % 22 ≠ 1) (h22b : 969 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (969:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_970 (hpos : 0 < 970) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 970)) (h69984 : 970 % 69984 ≠ 0) (h64 : 970 % 64 ≠ 0) (h22a : 970 % 22 ≠ 1) (h22b : 970 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (970:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨120, 9, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hpos : 0 < 971) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 971)) (h69984 : 971 % 69984 ≠ 0) (h64 : 971 % 64 ≠ 0) (h22a : 971 % 22 ≠ 1) (h22b : 971 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (971:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hpos : 0 < 972) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 972)) (h69984 : 972 % 69984 ≠ 0) (h64 : 972 % 64 ≠ 0) (h22a : 972 % 22 ≠ 1) (h22b : 972 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (972:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hpos : 0 < 973) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 973)) (h69984 : 973 % 69984 ≠ 0) (h64 : 973 % 64 ≠ 0) (h22a : 973 % 22 ≠ 1) (h22b : 973 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (973:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hpos : 0 < 974) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 974)) (h69984 : 974 % 69984 ≠ 0) (h64 : 974 % 64 ≠ 0) (h22a : 974 % 22 ≠ 1) (h22b : 974 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (974:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨107, 23, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hpos : 0 < 975) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 975)) (h69984 : 975 % 69984 ≠ 0) (h64 : 975 % 64 ≠ 0) (h22a : 975 % 22 ≠ 1) (h22b : 975 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (975:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (hpos : 0 < 976) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 976)) (h69984 : 976 % 69984 ≠ 0) (h64 : 976 % 64 ≠ 0) (h22a : 976 % 22 ≠ 1) (h22b : 976 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (976:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hpos : 0 < 977) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 977)) (h69984 : 977 % 69984 ≠ 0) (h64 : 977 % 64 ≠ 0) (h22a : 977 % 22 ≠ 1) (h22b : 977 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (977:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 8, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hpos : 0 < 978) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 978)) (h69984 : 978 % 69984 ≠ 0) (h64 : 978 % 64 ≠ 0) (h22a : 978 % 22 ≠ 1) (h22b : 978 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (978:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨151, 27, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hpos : 0 < 979) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 979)) (h69984 : 979 % 69984 ≠ 0) (h64 : 979 % 64 ≠ 0) (h22a : 979 % 22 ≠ 1) (h22b : 979 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (979:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨91, 19, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hpos : 0 < 980) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 980)) (h69984 : 980 % 69984 ≠ 0) (h64 : 980 % 64 ≠ 0) (h22a : 980 % 22 ≠ 1) (h22b : 980 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (980:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hpos : 0 < 981) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 981)) (h69984 : 981 % 69984 ≠ 0) (h64 : 981 % 64 ≠ 0) (h22a : 981 % 22 ≠ 1) (h22b : 981 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (981:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hpos : 0 < 982) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 982)) (h69984 : 982 % 69984 ≠ 0) (h64 : 982 % 64 ≠ 0) (h22a : 982 % 22 ≠ 1) (h22b : 982 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (982:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hpos : 0 < 983) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 983)) (h69984 : 983 % 69984 ≠ 0) (h64 : 983 % 64 ≠ 0) (h22a : 983 % 22 ≠ 1) (h22b : 983 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (983:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hpos : 0 < 984) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 984)) (h69984 : 984 % 69984 ≠ 0) (h64 : 984 % 64 ≠ 0) (h22a : 984 % 22 ≠ 1) (h22b : 984 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (984:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (hpos : 0 < 985) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 985)) (h69984 : 985 % 69984 ≠ 0) (h64 : 985 % 64 ≠ 0) (h22a : 985 % 22 ≠ 1) (h22b : 985 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (985:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hpos : 0 < 986) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 986)) (h69984 : 986 % 69984 ≠ 0) (h64 : 986 % 64 ≠ 0) (h22a : 986 % 22 ≠ 1) (h22b : 986 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (986:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hpos : 0 < 987) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 987)) (h69984 : 987 % 69984 ≠ 0) (h64 : 987 % 64 ≠ 0) (h22a : 987 % 22 ≠ 1) (h22b : 987 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (987:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_988 (hpos : 0 < 988) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 988)) (h69984 : 988 % 69984 ≠ 0) (h64 : 988 % 64 ≠ 0) (h22a : 988 % 22 ≠ 1) (h22b : 988 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (988:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hpos : 0 < 989) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 989)) (h69984 : 989 % 69984 ≠ 0) (h64 : 989 % 64 ≠ 0) (h22a : 989 % 22 ≠ 1) (h22b : 989 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (989:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨78, 8, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hpos : 0 < 990) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 990)) (h69984 : 990 % 69984 ≠ 0) (h64 : 990 % 64 ≠ 0) (h22a : 990 % 22 ≠ 1) (h22b : 990 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (990:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hpos : 0 < 991) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 991)) (h69984 : 991 % 69984 ≠ 0) (h64 : 991 % 64 ≠ 0) (h22a : 991 % 22 ≠ 1) (h22b : 991 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (991:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_992 (hpos : 0 < 992) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 992)) (h69984 : 992 % 69984 ≠ 0) (h64 : 992 % 64 ≠ 0) (h22a : 992 % 22 ≠ 1) (h22b : 992 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (992:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hpos : 0 < 993) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 993)) (h69984 : 993 % 69984 ≠ 0) (h64 : 993 % 64 ≠ 0) (h22a : 993 % 22 ≠ 1) (h22b : 993 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (993:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hpos : 0 < 994) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 994)) (h69984 : 994 % 69984 ≠ 0) (h64 : 994 % 64 ≠ 0) (h22a : 994 % 22 ≠ 1) (h22b : 994 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (994:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨252, 33, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hpos : 0 < 995) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 995)) (h69984 : 995 % 69984 ≠ 0) (h64 : 995 % 64 ≠ 0) (h22a : 995 % 22 ≠ 1) (h22b : 995 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (995:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hpos : 0 < 996) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 996)) (h69984 : 996 % 69984 ≠ 0) (h64 : 996 % 64 ≠ 0) (h22a : 996 % 22 ≠ 1) (h22b : 996 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (996:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 14, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hpos : 0 < 997) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 997)) (h69984 : 997 % 69984 ≠ 0) (h64 : 997 % 64 ≠ 0) (h22a : 997 % 22 ≠ 1) (h22b : 997 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (997:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hpos : 0 < 998) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 998)) (h69984 : 998 % 69984 ≠ 0) (h64 : 998 % 64 ≠ 0) (h22a : 998 % 22 ≠ 1) (h22b : 998 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (998:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨60, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hpos : 0 < 999) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 999)) (h69984 : 999 % 69984 ≠ 0) (h64 : 999 % 64 ≠ 0) (h22a : 999 % 22 ≠ 1) (h22b : 999 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (999:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hpos : 0 < 1000) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1000)) (h69984 : 1000 % 69984 ≠ 0) (h64 : 1000 % 64 ≠ 0) (h22a : 1000 % 22 ≠ 1) (h22b : 1000 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1000:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hpos : 0 < 1001) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1001)) (h69984 : 1001 % 69984 ≠ 0) (h64 : 1001 % 64 ≠ 0) (h22a : 1001 % 22 ≠ 1) (h22b : 1001 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1001:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hpos : 0 < 1002) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1002)) (h69984 : 1002 % 69984 ≠ 0) (h64 : 1002 % 64 ≠ 0) (h22a : 1002 % 22 ≠ 1) (h22b : 1002 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1002:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨95, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hpos : 0 < 1003) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1003)) (h69984 : 1003 % 69984 ≠ 0) (h64 : 1003 % 64 ≠ 0) (h22a : 1003 % 22 ≠ 1) (h22b : 1003 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1003:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨83, 11, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hpos : 0 < 1004) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1004)) (h69984 : 1004 % 69984 ≠ 0) (h64 : 1004 % 64 ≠ 0) (h22a : 1004 % 22 ≠ 1) (h22b : 1004 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1004:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2292, 163, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hpos : 0 < 1005) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1005)) (h69984 : 1005 % 69984 ≠ 0) (h64 : 1005 % 64 ≠ 0) (h22a : 1005 % 22 ≠ 1) (h22b : 1005 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1005:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hpos : 0 < 1006) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1006)) (h69984 : 1006 % 69984 ≠ 0) (h64 : 1006 % 64 ≠ 0) (h22a : 1006 % 22 ≠ 1) (h22b : 1006 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1006:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨166, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hpos : 0 < 1007) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1007)) (h69984 : 1007 % 69984 ≠ 0) (h64 : 1007 % 64 ≠ 0) (h22a : 1007 % 22 ≠ 1) (h22b : 1007 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1007:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hpos : 0 < 1008) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1008)) (h69984 : 1008 % 69984 ≠ 0) (h64 : 1008 % 64 ≠ 0) (h22a : 1008 % 22 ≠ 1) (h22b : 1008 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1008:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (hpos : 0 < 1009) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1009)) (h69984 : 1009 % 69984 ≠ 0) (h64 : 1009 % 64 ≠ 0) (h22a : 1009 % 22 ≠ 1) (h22b : 1009 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1009:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1010 (hpos : 0 < 1010) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1010)) (h69984 : 1010 % 69984 ≠ 0) (h64 : 1010 % 64 ≠ 0) (h22a : 1010 % 22 ≠ 1) (h22b : 1010 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1010:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨463, 59, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hpos : 0 < 1011) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1011)) (h69984 : 1011 % 69984 ≠ 0) (h64 : 1011 % 64 ≠ 0) (h22a : 1011 % 22 ≠ 1) (h22b : 1011 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1011:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hpos : 0 < 1012) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1012)) (h69984 : 1012 % 69984 ≠ 0) (h64 : 1012 % 64 ≠ 0) (h22a : 1012 % 22 ≠ 1) (h22b : 1012 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1012:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hpos : 0 < 1013) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1013)) (h69984 : 1013 % 69984 ≠ 0) (h64 : 1013 % 64 ≠ 0) (h22a : 1013 % 22 ≠ 1) (h22b : 1013 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1013:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1014 (hpos : 0 < 1014) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1014)) (h69984 : 1014 % 69984 ≠ 0) (h64 : 1014 % 64 ≠ 0) (h22a : 1014 % 22 ≠ 1) (h22b : 1014 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1014:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hpos : 0 < 1015) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1015)) (h69984 : 1015 % 69984 ≠ 0) (h64 : 1015 % 64 ≠ 0) (h22a : 1015 % 22 ≠ 1) (h22b : 1015 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1015:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hpos : 0 < 1016) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1016)) (h69984 : 1016 % 69984 ≠ 0) (h64 : 1016 % 64 ≠ 0) (h22a : 1016 % 22 ≠ 1) (h22b : 1016 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1016:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hpos : 0 < 1017) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1017)) (h69984 : 1017 % 69984 ≠ 0) (h64 : 1017 % 64 ≠ 0) (h22a : 1017 % 22 ≠ 1) (h22b : 1017 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1017:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hpos : 0 < 1018) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1018)) (h69984 : 1018 % 69984 ≠ 0) (h64 : 1018 % 64 ≠ 0) (h22a : 1018 % 22 ≠ 1) (h22b : 1018 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1018:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨315, 43, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hpos : 0 < 1019) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1019)) (h69984 : 1019 % 69984 ≠ 0) (h64 : 1019 % 64 ≠ 0) (h22a : 1019 % 22 ≠ 1) (h22b : 1019 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1019:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨369, 19, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hpos : 0 < 1020) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1020)) (h69984 : 1020 % 69984 ≠ 0) (h64 : 1020 % 64 ≠ 0) (h22a : 1020 % 22 ≠ 1) (h22b : 1020 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1020:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨130, 24, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hpos : 0 < 1021) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1021)) (h69984 : 1021 % 69984 ≠ 0) (h64 : 1021 % 64 ≠ 0) (h22a : 1021 % 22 ≠ 1) (h22b : 1021 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1021:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hpos : 0 < 1022) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1022)) (h69984 : 1022 % 69984 ≠ 0) (h64 : 1022 % 64 ≠ 0) (h22a : 1022 % 22 ≠ 1) (h22b : 1022 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1022:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1466, 113, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hpos : 0 < 1023) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1023)) (h69984 : 1023 % 69984 ≠ 0) (h64 : 1023 % 64 ≠ 0) (h22a : 1023 % 22 ≠ 1) (h22b : 1023 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1023:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hpos : 0 < 1024) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1024)) (h69984 : 1024 % 69984 ≠ 0) (h64 : 1024 % 64 ≠ 0) (h22a : 1024 % 22 ≠ 1) (h22b : 1024 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1024:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_1025 (hpos : 0 < 1025) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1025)) (h69984 : 1025 % 69984 ≠ 0) (h64 : 1025 % 64 ≠ 0) (h22a : 1025 % 22 ≠ 1) (h22b : 1025 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1025:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hpos : 0 < 1026) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1026)) (h69984 : 1026 % 69984 ≠ 0) (h64 : 1026 % 64 ≠ 0) (h22a : 1026 % 22 ≠ 1) (h22b : 1026 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1026:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨163, 19, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hpos : 0 < 1027) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1027)) (h69984 : 1027 % 69984 ≠ 0) (h64 : 1027 % 64 ≠ 0) (h22a : 1027 % 22 ≠ 1) (h22b : 1027 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1027:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hpos : 0 < 1028) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1028)) (h69984 : 1028 % 69984 ≠ 0) (h64 : 1028 % 64 ≠ 0) (h22a : 1028 % 22 ≠ 1) (h22b : 1028 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1028:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hpos : 0 < 1029) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1029)) (h69984 : 1029 % 69984 ≠ 0) (h64 : 1029 % 64 ≠ 0) (h22a : 1029 % 22 ≠ 1) (h22b : 1029 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1029:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨148, 13, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hpos : 0 < 1030) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1030)) (h69984 : 1030 % 69984 ≠ 0) (h64 : 1030 % 64 ≠ 0) (h22a : 1030 % 22 ≠ 1) (h22b : 1030 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1030:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hpos : 0 < 1031) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1031)) (h69984 : 1031 % 69984 ≠ 0) (h64 : 1031 % 64 ≠ 0) (h22a : 1031 % 22 ≠ 1) (h22b : 1031 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1031:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1032 (hpos : 0 < 1032) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1032)) (h69984 : 1032 % 69984 ≠ 0) (h64 : 1032 % 64 ≠ 0) (h22a : 1032 % 22 ≠ 1) (h22b : 1032 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1032:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hpos : 0 < 1033) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1033)) (h69984 : 1033 % 69984 ≠ 0) (h64 : 1033 % 64 ≠ 0) (h22a : 1033 % 22 ≠ 1) (h22b : 1033 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1033:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hpos : 0 < 1034) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1034)) (h69984 : 1034 % 69984 ≠ 0) (h64 : 1034 % 64 ≠ 0) (h22a : 1034 % 22 ≠ 1) (h22b : 1034 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1034:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hpos : 0 < 1035) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1035)) (h69984 : 1035 % 69984 ≠ 0) (h64 : 1035 % 64 ≠ 0) (h22a : 1035 % 22 ≠ 1) (h22b : 1035 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1035:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1036 (hpos : 0 < 1036) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1036)) (h69984 : 1036 % 69984 ≠ 0) (h64 : 1036 % 64 ≠ 0) (h22a : 1036 % 22 ≠ 1) (h22b : 1036 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1036:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hpos : 0 < 1037) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1037)) (h69984 : 1037 % 69984 ≠ 0) (h64 : 1037 % 64 ≠ 0) (h22a : 1037 % 22 ≠ 1) (h22b : 1037 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1037:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hpos : 0 < 1038) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1038)) (h69984 : 1038 % 69984 ≠ 0) (h64 : 1038 % 64 ≠ 0) (h22a : 1038 % 22 ≠ 1) (h22b : 1038 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1038:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨321, 47, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hpos : 0 < 1039) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1039)) (h69984 : 1039 % 69984 ≠ 0) (h64 : 1039 % 64 ≠ 0) (h22a : 1039 % 22 ≠ 1) (h22b : 1039 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1039:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨95, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hpos : 0 < 1040) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1040)) (h69984 : 1040 % 69984 ≠ 0) (h64 : 1040 % 64 ≠ 0) (h22a : 1040 % 22 ≠ 1) (h22b : 1040 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1040:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (hpos : 0 < 1041) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1041)) (h69984 : 1041 % 69984 ≠ 0) (h64 : 1041 % 64 ≠ 0) (h22a : 1041 % 22 ≠ 1) (h22b : 1041 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1041:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hpos : 0 < 1042) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1042)) (h69984 : 1042 % 69984 ≠ 0) (h64 : 1042 % 64 ≠ 0) (h22a : 1042 % 22 ≠ 1) (h22b : 1042 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1042:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hpos : 0 < 1043) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1043)) (h69984 : 1043 % 69984 ≠ 0) (h64 : 1043 % 64 ≠ 0) (h22a : 1043 % 22 ≠ 1) (h22b : 1043 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1043:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hpos : 0 < 1044) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1044)) (h69984 : 1044 % 69984 ≠ 0) (h64 : 1044 % 64 ≠ 0) (h22a : 1044 % 22 ≠ 1) (h22b : 1044 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1044:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨78, 18, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hpos : 0 < 1045) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1045)) (h69984 : 1045 % 69984 ≠ 0) (h64 : 1045 % 64 ≠ 0) (h22a : 1045 % 22 ≠ 1) (h22b : 1045 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1045:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hpos : 0 < 1046) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1046)) (h69984 : 1046 % 69984 ≠ 0) (h64 : 1046 % 64 ≠ 0) (h22a : 1046 % 22 ≠ 1) (h22b : 1046 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1046:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨392, 29, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hpos : 0 < 1047) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1047)) (h69984 : 1047 % 69984 ≠ 0) (h64 : 1047 % 64 ≠ 0) (h22a : 1047 % 22 ≠ 1) (h22b : 1047 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1047:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨71, 18, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hpos : 0 < 1048) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1048)) (h69984 : 1048 % 69984 ≠ 0) (h64 : 1048 % 64 ≠ 0) (h22a : 1048 % 22 ≠ 1) (h22b : 1048 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1048:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hpos : 0 < 1049) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1049)) (h69984 : 1049 % 69984 ≠ 0) (h64 : 1049 % 64 ≠ 0) (h22a : 1049 % 22 ≠ 1) (h22b : 1049 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1049:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hpos : 0 < 1050) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1050)) (h69984 : 1050 % 69984 ≠ 0) (h64 : 1050 % 64 ≠ 0) (h22a : 1050 % 22 ≠ 1) (h22b : 1050 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1050:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨94, 21, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_901 h0 h1 h2 h3 h4 h5
  · exact exists_902 h0 h1 h2 h3 h4 h5
  · exact exists_903 h0 h1 h2 h3 h4 h5
  · exact exists_904 h0 h1 h2 h3 h4 h5
  · exact exists_905 h0 h1 h2 h3 h4 h5
  · exact exists_906 h0 h1 h2 h3 h4 h5
  · exact exists_907 h0 h1 h2 h3 h4 h5
  · exact exists_908 h0 h1 h2 h3 h4 h5
  · exact exists_909 h0 h1 h2 h3 h4 h5
  · exact exists_910 h0 h1 h2 h3 h4 h5
  · exact exists_911 h0 h1 h2 h3 h4 h5
  · exact exists_912 h0 h1 h2 h3 h4 h5
  · exact exists_913 h0 h1 h2 h3 h4 h5
  · exact exists_914 h0 h1 h2 h3 h4 h5
  · exact exists_915 h0 h1 h2 h3 h4 h5
  · exact exists_916 h0 h1 h2 h3 h4 h5
  · exact exists_917 h0 h1 h2 h3 h4 h5
  · exact exists_918 h0 h1 h2 h3 h4 h5
  · exact exists_919 h0 h1 h2 h3 h4 h5
  · exact exists_920 h0 h1 h2 h3 h4 h5
  · exact exists_921 h0 h1 h2 h3 h4 h5
  · exact exists_922 h0 h1 h2 h3 h4 h5
  · exact exists_923 h0 h1 h2 h3 h4 h5
  · exact exists_924 h0 h1 h2 h3 h4 h5
  · exact exists_925 h0 h1 h2 h3 h4 h5
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_926 h0 h1 h2 h3 h4 h5
  · exact exists_927 h0 h1 h2 h3 h4 h5
  · exact exists_928 h0 h1 h2 h3 h4 h5
  · exact exists_929 h0 h1 h2 h3 h4 h5
  · exact exists_930 h0 h1 h2 h3 h4 h5
  · exact exists_931 h0 h1 h2 h3 h4 h5
  · exact exists_932 h0 h1 h2 h3 h4 h5
  · exact exists_933 h0 h1 h2 h3 h4 h5
  · exact exists_934 h0 h1 h2 h3 h4 h5
  · exact exists_935 h0 h1 h2 h3 h4 h5
  · exact exists_936 h0 h1 h2 h3 h4 h5
  · exact exists_937 h0 h1 h2 h3 h4 h5
  · exact exists_938 h0 h1 h2 h3 h4 h5
  · exact exists_939 h0 h1 h2 h3 h4 h5
  · exact exists_940 h0 h1 h2 h3 h4 h5
  · exact exists_941 h0 h1 h2 h3 h4 h5
  · exact exists_942 h0 h1 h2 h3 h4 h5
  · exact exists_943 h0 h1 h2 h3 h4 h5
  · exact exists_944 h0 h1 h2 h3 h4 h5
  · exact exists_945 h0 h1 h2 h3 h4 h5
  · exact exists_946 h0 h1 h2 h3 h4 h5
  · exact exists_947 h0 h1 h2 h3 h4 h5
  · exact exists_948 h0 h1 h2 h3 h4 h5
  · exact exists_949 h0 h1 h2 h3 h4 h5
  · exact exists_950 h0 h1 h2 h3 h4 h5
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_951 h0 h1 h2 h3 h4 h5
  · exact exists_952 h0 h1 h2 h3 h4 h5
  · exact exists_953 h0 h1 h2 h3 h4 h5
  · exact exists_954 h0 h1 h2 h3 h4 h5
  · exact exists_955 h0 h1 h2 h3 h4 h5
  · exact exists_956 h0 h1 h2 h3 h4 h5
  · exact exists_957 h0 h1 h2 h3 h4 h5
  · exact exists_958 h0 h1 h2 h3 h4 h5
  · exact exists_959 h0 h1 h2 h3 h4 h5
  · exact exists_960 h0 h1 h2 h3 h4 h5
  · exact exists_961 h0 h1 h2 h3 h4 h5
  · exact exists_962 h0 h1 h2 h3 h4 h5
  · exact exists_963 h0 h1 h2 h3 h4 h5
  · exact exists_964 h0 h1 h2 h3 h4 h5
  · exact exists_965 h0 h1 h2 h3 h4 h5
  · exact exists_966 h0 h1 h2 h3 h4 h5
  · exact exists_967 h0 h1 h2 h3 h4 h5
  · exact exists_968 h0 h1 h2 h3 h4 h5
  · exact exists_969 h0 h1 h2 h3 h4 h5
  · exact exists_970 h0 h1 h2 h3 h4 h5
  · exact exists_971 h0 h1 h2 h3 h4 h5
  · exact exists_972 h0 h1 h2 h3 h4 h5
  · exact exists_973 h0 h1 h2 h3 h4 h5
  · exact exists_974 h0 h1 h2 h3 h4 h5
  · exact exists_975 h0 h1 h2 h3 h4 h5
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_976 h0 h1 h2 h3 h4 h5
  · exact exists_977 h0 h1 h2 h3 h4 h5
  · exact exists_978 h0 h1 h2 h3 h4 h5
  · exact exists_979 h0 h1 h2 h3 h4 h5
  · exact exists_980 h0 h1 h2 h3 h4 h5
  · exact exists_981 h0 h1 h2 h3 h4 h5
  · exact exists_982 h0 h1 h2 h3 h4 h5
  · exact exists_983 h0 h1 h2 h3 h4 h5
  · exact exists_984 h0 h1 h2 h3 h4 h5
  · exact exists_985 h0 h1 h2 h3 h4 h5
  · exact exists_986 h0 h1 h2 h3 h4 h5
  · exact exists_987 h0 h1 h2 h3 h4 h5
  · exact exists_988 h0 h1 h2 h3 h4 h5
  · exact exists_989 h0 h1 h2 h3 h4 h5
  · exact exists_990 h0 h1 h2 h3 h4 h5
  · exact exists_991 h0 h1 h2 h3 h4 h5
  · exact exists_992 h0 h1 h2 h3 h4 h5
  · exact exists_993 h0 h1 h2 h3 h4 h5
  · exact exists_994 h0 h1 h2 h3 h4 h5
  · exact exists_995 h0 h1 h2 h3 h4 h5
  · exact exists_996 h0 h1 h2 h3 h4 h5
  · exact exists_997 h0 h1 h2 h3 h4 h5
  · exact exists_998 h0 h1 h2 h3 h4 h5
  · exact exists_999 h0 h1 h2 h3 h4 h5
  · exact exists_1000 h0 h1 h2 h3 h4 h5
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1001 h0 h1 h2 h3 h4 h5
  · exact exists_1002 h0 h1 h2 h3 h4 h5
  · exact exists_1003 h0 h1 h2 h3 h4 h5
  · exact exists_1004 h0 h1 h2 h3 h4 h5
  · exact exists_1005 h0 h1 h2 h3 h4 h5
  · exact exists_1006 h0 h1 h2 h3 h4 h5
  · exact exists_1007 h0 h1 h2 h3 h4 h5
  · exact exists_1008 h0 h1 h2 h3 h4 h5
  · exact exists_1009 h0 h1 h2 h3 h4 h5
  · exact exists_1010 h0 h1 h2 h3 h4 h5
  · exact exists_1011 h0 h1 h2 h3 h4 h5
  · exact exists_1012 h0 h1 h2 h3 h4 h5
  · exact exists_1013 h0 h1 h2 h3 h4 h5
  · exact exists_1014 h0 h1 h2 h3 h4 h5
  · exact exists_1015 h0 h1 h2 h3 h4 h5
  · exact exists_1016 h0 h1 h2 h3 h4 h5
  · exact exists_1017 h0 h1 h2 h3 h4 h5
  · exact exists_1018 h0 h1 h2 h3 h4 h5
  · exact exists_1019 h0 h1 h2 h3 h4 h5
  · exact exists_1020 h0 h1 h2 h3 h4 h5
  · exact exists_1021 h0 h1 h2 h3 h4 h5
  · exact exists_1022 h0 h1 h2 h3 h4 h5
  · exact exists_1023 h0 h1 h2 h3 h4 h5
  · exact exists_1024 h0 h1 h2 h3 h4 h5
  · exact exists_1025 h0 h1 h2 h3 h4 h5
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1026 h0 h1 h2 h3 h4 h5
  · exact exists_1027 h0 h1 h2 h3 h4 h5
  · exact exists_1028 h0 h1 h2 h3 h4 h5
  · exact exists_1029 h0 h1 h2 h3 h4 h5
  · exact exists_1030 h0 h1 h2 h3 h4 h5
  · exact exists_1031 h0 h1 h2 h3 h4 h5
  · exact exists_1032 h0 h1 h2 h3 h4 h5
  · exact exists_1033 h0 h1 h2 h3 h4 h5
  · exact exists_1034 h0 h1 h2 h3 h4 h5
  · exact exists_1035 h0 h1 h2 h3 h4 h5
  · exact exists_1036 h0 h1 h2 h3 h4 h5
  · exact exists_1037 h0 h1 h2 h3 h4 h5
  · exact exists_1038 h0 h1 h2 h3 h4 h5
  · exact exists_1039 h0 h1 h2 h3 h4 h5
  · exact exists_1040 h0 h1 h2 h3 h4 h5
  · exact exists_1041 h0 h1 h2 h3 h4 h5
  · exact exists_1042 h0 h1 h2 h3 h4 h5
  · exact exists_1043 h0 h1 h2 h3 h4 h5
  · exact exists_1044 h0 h1 h2 h3 h4 h5
  · exact exists_1045 h0 h1 h2 h3 h4 h5
  · exact exists_1046 h0 h1 h2 h3 h4 h5
  · exact exists_1047 h0 h1 h2 h3 h4 h5
  · exact exists_1048 h0 h1 h2 h3 h4 h5
  · exact exists_1049 h0 h1 h2 h3 h4 h5
  · exact exists_1050 h0 h1 h2 h3 h4 h5

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1 h2 h3 h4 h5
  exact block_1026_1050 n h1026 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 1050 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4 a5
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
