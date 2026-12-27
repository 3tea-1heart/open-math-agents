import OMAReductions.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hpos : 0 < 901) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 901)) (h69984 : 901 % 69984 ≠ 0) (h8 : 901 % 8 ≠ 0) (h26 : 901 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(901:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨924, 35, 30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hpos : 0 < 902) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 902)) (h69984 : 902 % 69984 ≠ 0) (h8 : 902 % 8 ≠ 0) (h26 : 902 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(902:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨871, 67, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hpos : 0 < 903) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 903)) (h69984 : 903 % 69984 ≠ 0) (h8 : 903 % 8 ≠ 0) (h26 : 903 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(903:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨92, 10, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hpos : 0 < 904) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 904)) (h69984 : 904 % 69984 ≠ 0) (h8 : 904 % 8 ≠ 0) (h26 : 904 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(904:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_905 (hpos : 0 < 905) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 905)) (h69984 : 905 % 69984 ≠ 0) (h8 : 905 % 8 ≠ 0) (h26 : 905 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(905:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_906 (hpos : 0 < 906) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 906)) (h69984 : 906 % 69984 ≠ 0) (h8 : 906 % 8 ≠ 0) (h26 : 906 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(906:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨265, 39, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hpos : 0 < 907) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 907)) (h69984 : 907 % 69984 ≠ 0) (h8 : 907 % 8 ≠ 0) (h26 : 907 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(907:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨161, 29, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hpos : 0 < 908) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 908)) (h69984 : 908 % 69984 ≠ 0) (h8 : 908 % 8 ≠ 0) (h26 : 908 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(908:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨626, 7, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hpos : 0 < 909) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 909)) (h69984 : 909 % 69984 ≠ 0) (h8 : 909 % 8 ≠ 0) (h26 : 909 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(909:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1027, 99, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hpos : 0 < 910) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 910)) (h69984 : 910 % 69984 ≠ 0) (h8 : 910 % 8 ≠ 0) (h26 : 910 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(910:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨314, 45, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hpos : 0 < 911) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 911)) (h69984 : 911 % 69984 ≠ 0) (h8 : 911 % 8 ≠ 0) (h26 : 911 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(911:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hpos : 0 < 912) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 912)) (h69984 : 912 % 69984 ≠ 0) (h8 : 912 % 8 ≠ 0) (h26 : 912 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(912:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_913 (hpos : 0 < 913) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 913)) (h69984 : 913 % 69984 ≠ 0) (h8 : 913 % 8 ≠ 0) (h26 : 913 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(913:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hpos : 0 < 914) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 914)) (h69984 : 914 % 69984 ≠ 0) (h8 : 914 % 8 ≠ 0) (h26 : 914 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(914:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨703, 79, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hpos : 0 < 915) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 915)) (h69984 : 915 % 69984 ≠ 0) (h8 : 915 % 8 ≠ 0) (h26 : 915 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(915:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hpos : 0 < 916) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 916)) (h69984 : 916 % 69984 ≠ 0) (h8 : 916 % 8 ≠ 0) (h26 : 916 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(916:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hpos : 0 < 917) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 917)) (h69984 : 917 % 69984 ≠ 0) (h8 : 917 % 8 ≠ 0) (h26 : 917 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(917:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨877, 91, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hpos : 0 < 918) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 918)) (h69984 : 918 % 69984 ≠ 0) (h8 : 918 % 8 ≠ 0) (h26 : 918 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(918:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hpos : 0 < 919) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 919)) (h69984 : 919 % 69984 ≠ 0) (h8 : 919 % 8 ≠ 0) (h26 : 919 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(919:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨136, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hpos : 0 < 920) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 920)) (h69984 : 920 % 69984 ≠ 0) (h8 : 920 % 8 ≠ 0) (h26 : 920 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(920:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_921 (hpos : 0 < 921) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 921)) (h69984 : 921 % 69984 ≠ 0) (h8 : 921 % 8 ≠ 0) (h26 : 921 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(921:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨315, 32, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hpos : 0 < 922) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 922)) (h69984 : 922 % 69984 ≠ 0) (h8 : 922 % 8 ≠ 0) (h26 : 922 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(922:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hpos : 0 < 923) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 923)) (h69984 : 923 % 69984 ≠ 0) (h8 : 923 % 8 ≠ 0) (h26 : 923 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(923:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hpos : 0 < 924) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 924)) (h69984 : 924 % 69984 ≠ 0) (h8 : 924 % 8 ≠ 0) (h26 : 924 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(924:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hpos : 0 < 925) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 925)) (h69984 : 925 % 69984 ≠ 0) (h8 : 925 % 8 ≠ 0) (h26 : 925 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(925:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨148, 27, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hpos : 0 < 926) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 926)) (h69984 : 926 % 69984 ≠ 0) (h8 : 926 % 8 ≠ 0) (h26 : 926 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(926:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨109, 19, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hpos : 0 < 927) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 927)) (h69984 : 927 % 69984 ≠ 0) (h8 : 927 % 8 ≠ 0) (h26 : 927 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(927:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨96, 12, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hpos : 0 < 928) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 928)) (h69984 : 928 % 69984 ≠ 0) (h8 : 928 % 8 ≠ 0) (h26 : 928 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(928:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_929 (hpos : 0 < 929) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 929)) (h69984 : 929 % 69984 ≠ 0) (h8 : 929 % 8 ≠ 0) (h26 : 929 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(929:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨71, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hpos : 0 < 930) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 930)) (h69984 : 930 % 69984 ≠ 0) (h8 : 930 % 8 ≠ 0) (h26 : 930 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(930:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨104, 21, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hpos : 0 < 931) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 931)) (h69984 : 931 % 69984 ≠ 0) (h8 : 931 % 8 ≠ 0) (h26 : 931 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(931:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_932 (hpos : 0 < 932) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 932)) (h69984 : 932 % 69984 ≠ 0) (h8 : 932 % 8 ≠ 0) (h26 : 932 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(932:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hpos : 0 < 933) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 933)) (h69984 : 933 % 69984 ≠ 0) (h8 : 933 % 8 ≠ 0) (h26 : 933 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(933:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hpos : 0 < 934) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 934)) (h69984 : 934 % 69984 ≠ 0) (h8 : 934 % 8 ≠ 0) (h26 : 934 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(934:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨530, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hpos : 0 < 935) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 935)) (h69984 : 935 % 69984 ≠ 0) (h8 : 935 % 8 ≠ 0) (h26 : 935 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(935:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hpos : 0 < 936) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 936)) (h69984 : 936 % 69984 ≠ 0) (h8 : 936 % 8 ≠ 0) (h26 : 936 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(936:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_937 (hpos : 0 < 937) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 937)) (h69984 : 937 % 69984 ≠ 0) (h8 : 937 % 8 ≠ 0) (h26 : 937 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(937:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hpos : 0 < 938) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 938)) (h69984 : 938 % 69984 ≠ 0) (h8 : 938 % 8 ≠ 0) (h26 : 938 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(938:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hpos : 0 < 939) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 939)) (h69984 : 939 % 69984 ≠ 0) (h8 : 939 % 8 ≠ 0) (h26 : 939 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(939:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hpos : 0 < 940) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 940)) (h69984 : 940 % 69984 ≠ 0) (h8 : 940 % 8 ≠ 0) (h26 : 940 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(940:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨486, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hpos : 0 < 941) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 941)) (h69984 : 941 % 69984 ≠ 0) (h8 : 941 % 8 ≠ 0) (h26 : 941 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(941:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨101, 19, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hpos : 0 < 942) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 942)) (h69984 : 942 % 69984 ≠ 0) (h8 : 942 % 8 ≠ 0) (h26 : 942 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(942:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hpos : 0 < 943) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 943)) (h69984 : 943 % 69984 ≠ 0) (h8 : 943 % 8 ≠ 0) (h26 : 943 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(943:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨481, 33, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (hpos : 0 < 944) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 944)) (h69984 : 944 % 69984 ≠ 0) (h8 : 944 % 8 ≠ 0) (h26 : 944 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(944:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_945 (hpos : 0 < 945) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 945)) (h69984 : 945 % 69984 ≠ 0) (h8 : 945 % 8 ≠ 0) (h26 : 945 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(945:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hpos : 0 < 946) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 946)) (h69984 : 946 % 69984 ≠ 0) (h8 : 946 % 8 ≠ 0) (h26 : 946 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(946:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨227, 23, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hpos : 0 < 947) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 947)) (h69984 : 947 % 69984 ≠ 0) (h8 : 947 % 8 ≠ 0) (h26 : 947 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(947:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨236, 37, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hpos : 0 < 948) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 948)) (h69984 : 948 % 69984 ≠ 0) (h8 : 948 % 8 ≠ 0) (h26 : 948 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(948:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hpos : 0 < 949) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 949)) (h69984 : 949 % 69984 ≠ 0) (h8 : 949 % 8 ≠ 0) (h26 : 949 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(949:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨215, 35, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hpos : 0 < 950) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 950)) (h69984 : 950 % 69984 ≠ 0) (h8 : 950 % 8 ≠ 0) (h26 : 950 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(950:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hpos : 0 < 951) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 951)) (h69984 : 951 % 69984 ≠ 0) (h8 : 951 % 8 ≠ 0) (h26 : 951 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(951:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hpos : 0 < 952) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 952)) (h69984 : 952 % 69984 ≠ 0) (h8 : 952 % 8 ≠ 0) (h26 : 952 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(952:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_953 (hpos : 0 < 953) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 953)) (h69984 : 953 % 69984 ≠ 0) (h8 : 953 % 8 ≠ 0) (h26 : 953 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(953:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hpos : 0 < 954) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 954)) (h69984 : 954 % 69984 ≠ 0) (h8 : 954 % 8 ≠ 0) (h26 : 954 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(954:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hpos : 0 < 955) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 955)) (h69984 : 955 % 69984 ≠ 0) (h8 : 955 % 8 ≠ 0) (h26 : 955 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(955:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hpos : 0 < 956) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 956)) (h69984 : 956 % 69984 ≠ 0) (h8 : 956 % 8 ≠ 0) (h26 : 956 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(956:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨361, 29, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hpos : 0 < 957) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 957)) (h69984 : 957 % 69984 ≠ 0) (h8 : 957 % 8 ≠ 0) (h26 : 957 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(957:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_958 (hpos : 0 < 958) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 958)) (h69984 : 958 % 69984 ≠ 0) (h8 : 958 % 8 ≠ 0) (h26 : 958 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(958:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨561, 43, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hpos : 0 < 959) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 959)) (h69984 : 959 % 69984 ≠ 0) (h8 : 959 % 8 ≠ 0) (h26 : 959 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(959:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hpos : 0 < 960) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 960)) (h69984 : 960 % 69984 ≠ 0) (h8 : 960 % 8 ≠ 0) (h26 : 960 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(960:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_961 (hpos : 0 < 961) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 961)) (h69984 : 961 % 69984 ≠ 0) (h8 : 961 % 8 ≠ 0) (h26 : 961 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(961:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hpos : 0 < 962) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 962)) (h69984 : 962 % 69984 ≠ 0) (h8 : 962 % 8 ≠ 0) (h26 : 962 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(962:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨51, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hpos : 0 < 963) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 963)) (h69984 : 963 % 69984 ≠ 0) (h8 : 963 % 8 ≠ 0) (h26 : 963 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(963:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hpos : 0 < 964) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 964)) (h69984 : 964 % 69984 ≠ 0) (h8 : 964 % 8 ≠ 0) (h26 : 964 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(964:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨258, 4, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hpos : 0 < 965) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 965)) (h69984 : 965 % 69984 ≠ 0) (h8 : 965 % 8 ≠ 0) (h26 : 965 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(965:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hpos : 0 < 966) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 966)) (h69984 : 966 % 69984 ≠ 0) (h8 : 966 % 8 ≠ 0) (h26 : 966 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(966:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨64, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hpos : 0 < 967) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 967)) (h69984 : 967 % 69984 ≠ 0) (h8 : 967 % 8 ≠ 0) (h26 : 967 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(967:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hpos : 0 < 968) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 968)) (h69984 : 968 % 69984 ≠ 0) (h8 : 968 % 8 ≠ 0) (h26 : 968 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(968:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_969 (hpos : 0 < 969) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 969)) (h69984 : 969 % 69984 ≠ 0) (h8 : 969 % 8 ≠ 0) (h26 : 969 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(969:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨63, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (hpos : 0 < 970) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 970)) (h69984 : 970 % 69984 ≠ 0) (h8 : 970 % 8 ≠ 0) (h26 : 970 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(970:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨200, 29, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hpos : 0 < 971) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 971)) (h69984 : 971 % 69984 ≠ 0) (h8 : 971 % 8 ≠ 0) (h26 : 971 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(971:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hpos : 0 < 972) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 972)) (h69984 : 972 % 69984 ≠ 0) (h8 : 972 % 8 ≠ 0) (h26 : 972 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(972:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hpos : 0 < 973) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 973)) (h69984 : 973 % 69984 ≠ 0) (h8 : 973 % 8 ≠ 0) (h26 : 973 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(973:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨60, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hpos : 0 < 974) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 974)) (h69984 : 974 % 69984 ≠ 0) (h8 : 974 % 8 ≠ 0) (h26 : 974 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(974:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hpos : 0 < 975) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 975)) (h69984 : 975 % 69984 ≠ 0) (h8 : 975 % 8 ≠ 0) (h26 : 975 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(975:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (hpos : 0 < 976) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 976)) (h69984 : 976 % 69984 ≠ 0) (h8 : 976 % 8 ≠ 0) (h26 : 976 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(976:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_977 (hpos : 0 < 977) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 977)) (h69984 : 977 % 69984 ≠ 0) (h8 : 977 % 8 ≠ 0) (h26 : 977 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(977:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hpos : 0 < 978) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 978)) (h69984 : 978 % 69984 ≠ 0) (h8 : 978 % 8 ≠ 0) (h26 : 978 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(978:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50432, 1365, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hpos : 0 < 979) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 979)) (h69984 : 979 % 69984 ≠ 0) (h8 : 979 % 8 ≠ 0) (h26 : 979 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(979:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hpos : 0 < 980) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 980)) (h69984 : 980 % 69984 ≠ 0) (h8 : 980 % 8 ≠ 0) (h26 : 980 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(980:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hpos : 0 < 981) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 981)) (h69984 : 981 % 69984 ≠ 0) (h8 : 981 % 8 ≠ 0) (h26 : 981 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(981:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hpos : 0 < 982) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 982)) (h69984 : 982 % 69984 ≠ 0) (h8 : 982 % 8 ≠ 0) (h26 : 982 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(982:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1157, 11, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hpos : 0 < 983) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 983)) (h69984 : 983 % 69984 ≠ 0) (h8 : 983 % 8 ≠ 0) (h26 : 983 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(983:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_984 (hpos : 0 < 984) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 984)) (h69984 : 984 % 69984 ≠ 0) (h8 : 984 % 8 ≠ 0) (h26 : 984 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(984:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_985 (hpos : 0 < 985) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 985)) (h69984 : 985 % 69984 ≠ 0) (h8 : 985 % 8 ≠ 0) (h26 : 985 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(985:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨90, 19, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hpos : 0 < 986) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 986)) (h69984 : 986 % 69984 ≠ 0) (h8 : 986 % 8 ≠ 0) (h26 : 986 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(986:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨174, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hpos : 0 < 987) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 987)) (h69984 : 987 % 69984 ≠ 0) (h8 : 987 % 8 ≠ 0) (h26 : 987 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(987:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 14, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hpos : 0 < 988) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 988)) (h69984 : 988 % 69984 ≠ 0) (h8 : 988 % 8 ≠ 0) (h26 : 988 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(988:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hpos : 0 < 989) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 989)) (h69984 : 989 % 69984 ≠ 0) (h8 : 989 % 8 ≠ 0) (h26 : 989 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(989:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hpos : 0 < 990) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 990)) (h69984 : 990 % 69984 ≠ 0) (h8 : 990 % 8 ≠ 0) (h26 : 990 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(990:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨111, 11, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hpos : 0 < 991) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 991)) (h69984 : 991 % 69984 ≠ 0) (h8 : 991 % 8 ≠ 0) (h26 : 991 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(991:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨91, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hpos : 0 < 992) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 992)) (h69984 : 992 % 69984 ≠ 0) (h8 : 992 % 8 ≠ 0) (h26 : 992 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(992:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_993 (hpos : 0 < 993) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 993)) (h69984 : 993 % 69984 ≠ 0) (h8 : 993 % 8 ≠ 0) (h26 : 993 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(993:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hpos : 0 < 994) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 994)) (h69984 : 994 % 69984 ≠ 0) (h8 : 994 % 8 ≠ 0) (h26 : 994 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(994:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨736, 21, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hpos : 0 < 995) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 995)) (h69984 : 995 % 69984 ≠ 0) (h8 : 995 % 8 ≠ 0) (h26 : 995 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(995:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨530, 4, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hpos : 0 < 996) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 996)) (h69984 : 996 % 69984 ≠ 0) (h8 : 996 % 8 ≠ 0) (h26 : 996 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(996:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hpos : 0 < 997) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 997)) (h69984 : 997 % 69984 ≠ 0) (h8 : 997 % 8 ≠ 0) (h26 : 997 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(997:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨293, 11, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hpos : 0 < 998) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 998)) (h69984 : 998 % 69984 ≠ 0) (h8 : 998 % 8 ≠ 0) (h26 : 998 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(998:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨105, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hpos : 0 < 999) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 999)) (h69984 : 999 % 69984 ≠ 0) (h8 : 999 % 8 ≠ 0) (h26 : 999 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(999:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hpos : 0 < 1000) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1000)) (h69984 : 1000 % 69984 ≠ 0) (h8 : 1000 % 8 ≠ 0) (h26 : 1000 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1000:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1001 (hpos : 0 < 1001) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1001)) (h69984 : 1001 % 69984 ≠ 0) (h8 : 1001 % 8 ≠ 0) (h26 : 1001 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1001:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hpos : 0 < 1002) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1002)) (h69984 : 1002 % 69984 ≠ 0) (h8 : 1002 % 8 ≠ 0) (h26 : 1002 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1002:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨227, 31, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hpos : 0 < 1003) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1003)) (h69984 : 1003 % 69984 ≠ 0) (h8 : 1003 % 8 ≠ 0) (h26 : 1003 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1003:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨204, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hpos : 0 < 1004) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1004)) (h69984 : 1004 % 69984 ≠ 0) (h8 : 1004 % 8 ≠ 0) (h26 : 1004 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1004:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨314, 46, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hpos : 0 < 1005) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1005)) (h69984 : 1005 % 69984 ≠ 0) (h8 : 1005 % 8 ≠ 0) (h26 : 1005 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1005:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5591, 315, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hpos : 0 < 1006) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1006)) (h69984 : 1006 % 69984 ≠ 0) (h8 : 1006 % 8 ≠ 0) (h26 : 1006 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1006:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨757, 83, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hpos : 0 < 1007) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1007)) (h69984 : 1007 % 69984 ≠ 0) (h8 : 1007 % 8 ≠ 0) (h26 : 1007 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1007:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hpos : 0 < 1008) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1008)) (h69984 : 1008 % 69984 ≠ 0) (h8 : 1008 % 8 ≠ 0) (h26 : 1008 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1008:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1009 (hpos : 0 < 1009) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1009)) (h69984 : 1009 % 69984 ≠ 0) (h8 : 1009 % 8 ≠ 0) (h26 : 1009 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1009:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1010 (hpos : 0 < 1010) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1010)) (h69984 : 1010 % 69984 ≠ 0) (h8 : 1010 % 8 ≠ 0) (h26 : 1010 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1010:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hpos : 0 < 1011) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1011)) (h69984 : 1011 % 69984 ≠ 0) (h8 : 1011 % 8 ≠ 0) (h26 : 1011 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1011:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hpos : 0 < 1012) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1012)) (h69984 : 1012 % 69984 ≠ 0) (h8 : 1012 % 8 ≠ 0) (h26 : 1012 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1012:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨434, 47, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hpos : 0 < 1013) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1013)) (h69984 : 1013 % 69984 ≠ 0) (h8 : 1013 % 8 ≠ 0) (h26 : 1013 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1013:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hpos : 0 < 1014) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1014)) (h69984 : 1014 % 69984 ≠ 0) (h8 : 1014 % 8 ≠ 0) (h26 : 1014 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1014:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hpos : 0 < 1015) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1015)) (h69984 : 1015 % 69984 ≠ 0) (h8 : 1015 % 8 ≠ 0) (h26 : 1015 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1015:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hpos : 0 < 1016) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1016)) (h69984 : 1016 % 69984 ≠ 0) (h8 : 1016 % 8 ≠ 0) (h26 : 1016 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1016:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1017 (hpos : 0 < 1017) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1017)) (h69984 : 1017 % 69984 ≠ 0) (h8 : 1017 % 8 ≠ 0) (h26 : 1017 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1017:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨73, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hpos : 0 < 1018) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1018)) (h69984 : 1018 % 69984 ≠ 0) (h8 : 1018 % 8 ≠ 0) (h26 : 1018 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1018:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨138, 25, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hpos : 0 < 1019) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1019)) (h69984 : 1019 % 69984 ≠ 0) (h8 : 1019 % 8 ≠ 0) (h26 : 1019 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1019:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hpos : 0 < 1020) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1020)) (h69984 : 1020 % 69984 ≠ 0) (h8 : 1020 % 8 ≠ 0) (h26 : 1020 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1020:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hpos : 0 < 1021) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1021)) (h69984 : 1021 % 69984 ≠ 0) (h8 : 1021 % 8 ≠ 0) (h26 : 1021 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1021:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨211, 35, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hpos : 0 < 1022) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1022)) (h69984 : 1022 % 69984 ≠ 0) (h8 : 1022 % 8 ≠ 0) (h26 : 1022 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1022:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hpos : 0 < 1023) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1023)) (h69984 : 1023 % 69984 ≠ 0) (h8 : 1023 % 8 ≠ 0) (h26 : 1023 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1023:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨81, 17, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hpos : 0 < 1024) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1024)) (h69984 : 1024 % 69984 ≠ 0) (h8 : 1024 % 8 ≠ 0) (h26 : 1024 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1024:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1025 (hpos : 0 < 1025) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1025)) (h69984 : 1025 % 69984 ≠ 0) (h8 : 1025 % 8 ≠ 0) (h26 : 1025 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1025:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hpos : 0 < 1026) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1026)) (h69984 : 1026 % 69984 ≠ 0) (h8 : 1026 % 8 ≠ 0) (h26 : 1026 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1026:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨982, 97, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hpos : 0 < 1027) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1027)) (h69984 : 1027 % 69984 ≠ 0) (h8 : 1027 % 8 ≠ 0) (h26 : 1027 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1027:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨75, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hpos : 0 < 1028) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1028)) (h69984 : 1028 % 69984 ≠ 0) (h8 : 1028 % 8 ≠ 0) (h26 : 1028 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1028:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hpos : 0 < 1029) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1029)) (h69984 : 1029 % 69984 ≠ 0) (h8 : 1029 % 8 ≠ 0) (h26 : 1029 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1029:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hpos : 0 < 1030) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1030)) (h69984 : 1030 % 69984 ≠ 0) (h8 : 1030 % 8 ≠ 0) (h26 : 1030 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1030:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hpos : 0 < 1031) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1031)) (h69984 : 1031 % 69984 ≠ 0) (h8 : 1031 % 8 ≠ 0) (h26 : 1031 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1031:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨499, 49, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hpos : 0 < 1032) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1032)) (h69984 : 1032 % 69984 ≠ 0) (h8 : 1032 % 8 ≠ 0) (h26 : 1032 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1032:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1033 (hpos : 0 < 1033) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1033)) (h69984 : 1033 % 69984 ≠ 0) (h8 : 1033 % 8 ≠ 0) (h26 : 1033 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1033:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨67, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hpos : 0 < 1034) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1034)) (h69984 : 1034 % 69984 ≠ 0) (h8 : 1034 % 8 ≠ 0) (h26 : 1034 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1034:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hpos : 0 < 1035) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1035)) (h69984 : 1035 % 69984 ≠ 0) (h8 : 1035 % 8 ≠ 0) (h26 : 1035 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1035:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1036 (hpos : 0 < 1036) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1036)) (h69984 : 1036 % 69984 ≠ 0) (h8 : 1036 % 8 ≠ 0) (h26 : 1036 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1036:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hpos : 0 < 1037) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1037)) (h69984 : 1037 % 69984 ≠ 0) (h8 : 1037 % 8 ≠ 0) (h26 : 1037 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1037:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hpos : 0 < 1038) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1038)) (h69984 : 1038 % 69984 ≠ 0) (h8 : 1038 % 8 ≠ 0) (h26 : 1038 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1038:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨256, 33, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hpos : 0 < 1039) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1039)) (h69984 : 1039 % 69984 ≠ 0) (h8 : 1039 % 8 ≠ 0) (h26 : 1039 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1039:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hpos : 0 < 1040) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1040)) (h69984 : 1040 % 69984 ≠ 0) (h8 : 1040 % 8 ≠ 0) (h26 : 1040 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1040:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1041 (hpos : 0 < 1041) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1041)) (h69984 : 1041 % 69984 ≠ 0) (h8 : 1041 % 8 ≠ 0) (h26 : 1041 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1041:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hpos : 0 < 1042) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1042)) (h69984 : 1042 % 69984 ≠ 0) (h8 : 1042 % 8 ≠ 0) (h26 : 1042 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1042:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨115, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hpos : 0 < 1043) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1043)) (h69984 : 1043 % 69984 ≠ 0) (h8 : 1043 % 8 ≠ 0) (h26 : 1043 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1043:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨99, 13, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hpos : 0 < 1044) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1044)) (h69984 : 1044 % 69984 ≠ 0) (h8 : 1044 % 8 ≠ 0) (h26 : 1044 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1044:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨122, 24, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hpos : 0 < 1045) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1045)) (h69984 : 1045 % 69984 ≠ 0) (h8 : 1045 % 8 ≠ 0) (h26 : 1045 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1045:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨507, 59, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hpos : 0 < 1046) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1046)) (h69984 : 1046 % 69984 ≠ 0) (h8 : 1046 % 8 ≠ 0) (h26 : 1046 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1046:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hpos : 0 < 1047) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1047)) (h69984 : 1047 % 69984 ≠ 0) (h8 : 1047 % 8 ≠ 0) (h26 : 1047 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1047:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hpos : 0 < 1048) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1048)) (h69984 : 1048 % 69984 ≠ 0) (h8 : 1048 % 8 ≠ 0) (h26 : 1048 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1048:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1049 (hpos : 0 < 1049) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1049)) (h69984 : 1049 % 69984 ≠ 0) (h8 : 1049 % 8 ≠ 0) (h26 : 1049 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1049:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hpos : 0 < 1050) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1050)) (h69984 : 1050 % 69984 ≠ 0) (h8 : 1050 % 8 ≠ 0) (h26 : 1050 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1050:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1366, 105, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_901 h0 h1 h2 h3 h4
  · exact exists_902 h0 h1 h2 h3 h4
  · exact exists_903 h0 h1 h2 h3 h4
  · exact exists_904 h0 h1 h2 h3 h4
  · exact exists_905 h0 h1 h2 h3 h4
  · exact exists_906 h0 h1 h2 h3 h4
  · exact exists_907 h0 h1 h2 h3 h4
  · exact exists_908 h0 h1 h2 h3 h4
  · exact exists_909 h0 h1 h2 h3 h4
  · exact exists_910 h0 h1 h2 h3 h4
  · exact exists_911 h0 h1 h2 h3 h4
  · exact exists_912 h0 h1 h2 h3 h4
  · exact exists_913 h0 h1 h2 h3 h4
  · exact exists_914 h0 h1 h2 h3 h4
  · exact exists_915 h0 h1 h2 h3 h4
  · exact exists_916 h0 h1 h2 h3 h4
  · exact exists_917 h0 h1 h2 h3 h4
  · exact exists_918 h0 h1 h2 h3 h4
  · exact exists_919 h0 h1 h2 h3 h4
  · exact exists_920 h0 h1 h2 h3 h4
  · exact exists_921 h0 h1 h2 h3 h4
  · exact exists_922 h0 h1 h2 h3 h4
  · exact exists_923 h0 h1 h2 h3 h4
  · exact exists_924 h0 h1 h2 h3 h4
  · exact exists_925 h0 h1 h2 h3 h4
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_926 h0 h1 h2 h3 h4
  · exact exists_927 h0 h1 h2 h3 h4
  · exact exists_928 h0 h1 h2 h3 h4
  · exact exists_929 h0 h1 h2 h3 h4
  · exact exists_930 h0 h1 h2 h3 h4
  · exact exists_931 h0 h1 h2 h3 h4
  · exact exists_932 h0 h1 h2 h3 h4
  · exact exists_933 h0 h1 h2 h3 h4
  · exact exists_934 h0 h1 h2 h3 h4
  · exact exists_935 h0 h1 h2 h3 h4
  · exact exists_936 h0 h1 h2 h3 h4
  · exact exists_937 h0 h1 h2 h3 h4
  · exact exists_938 h0 h1 h2 h3 h4
  · exact exists_939 h0 h1 h2 h3 h4
  · exact exists_940 h0 h1 h2 h3 h4
  · exact exists_941 h0 h1 h2 h3 h4
  · exact exists_942 h0 h1 h2 h3 h4
  · exact exists_943 h0 h1 h2 h3 h4
  · exact exists_944 h0 h1 h2 h3 h4
  · exact exists_945 h0 h1 h2 h3 h4
  · exact exists_946 h0 h1 h2 h3 h4
  · exact exists_947 h0 h1 h2 h3 h4
  · exact exists_948 h0 h1 h2 h3 h4
  · exact exists_949 h0 h1 h2 h3 h4
  · exact exists_950 h0 h1 h2 h3 h4
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_951 h0 h1 h2 h3 h4
  · exact exists_952 h0 h1 h2 h3 h4
  · exact exists_953 h0 h1 h2 h3 h4
  · exact exists_954 h0 h1 h2 h3 h4
  · exact exists_955 h0 h1 h2 h3 h4
  · exact exists_956 h0 h1 h2 h3 h4
  · exact exists_957 h0 h1 h2 h3 h4
  · exact exists_958 h0 h1 h2 h3 h4
  · exact exists_959 h0 h1 h2 h3 h4
  · exact exists_960 h0 h1 h2 h3 h4
  · exact exists_961 h0 h1 h2 h3 h4
  · exact exists_962 h0 h1 h2 h3 h4
  · exact exists_963 h0 h1 h2 h3 h4
  · exact exists_964 h0 h1 h2 h3 h4
  · exact exists_965 h0 h1 h2 h3 h4
  · exact exists_966 h0 h1 h2 h3 h4
  · exact exists_967 h0 h1 h2 h3 h4
  · exact exists_968 h0 h1 h2 h3 h4
  · exact exists_969 h0 h1 h2 h3 h4
  · exact exists_970 h0 h1 h2 h3 h4
  · exact exists_971 h0 h1 h2 h3 h4
  · exact exists_972 h0 h1 h2 h3 h4
  · exact exists_973 h0 h1 h2 h3 h4
  · exact exists_974 h0 h1 h2 h3 h4
  · exact exists_975 h0 h1 h2 h3 h4
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_976 h0 h1 h2 h3 h4
  · exact exists_977 h0 h1 h2 h3 h4
  · exact exists_978 h0 h1 h2 h3 h4
  · exact exists_979 h0 h1 h2 h3 h4
  · exact exists_980 h0 h1 h2 h3 h4
  · exact exists_981 h0 h1 h2 h3 h4
  · exact exists_982 h0 h1 h2 h3 h4
  · exact exists_983 h0 h1 h2 h3 h4
  · exact exists_984 h0 h1 h2 h3 h4
  · exact exists_985 h0 h1 h2 h3 h4
  · exact exists_986 h0 h1 h2 h3 h4
  · exact exists_987 h0 h1 h2 h3 h4
  · exact exists_988 h0 h1 h2 h3 h4
  · exact exists_989 h0 h1 h2 h3 h4
  · exact exists_990 h0 h1 h2 h3 h4
  · exact exists_991 h0 h1 h2 h3 h4
  · exact exists_992 h0 h1 h2 h3 h4
  · exact exists_993 h0 h1 h2 h3 h4
  · exact exists_994 h0 h1 h2 h3 h4
  · exact exists_995 h0 h1 h2 h3 h4
  · exact exists_996 h0 h1 h2 h3 h4
  · exact exists_997 h0 h1 h2 h3 h4
  · exact exists_998 h0 h1 h2 h3 h4
  · exact exists_999 h0 h1 h2 h3 h4
  · exact exists_1000 h0 h1 h2 h3 h4
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1001 h0 h1 h2 h3 h4
  · exact exists_1002 h0 h1 h2 h3 h4
  · exact exists_1003 h0 h1 h2 h3 h4
  · exact exists_1004 h0 h1 h2 h3 h4
  · exact exists_1005 h0 h1 h2 h3 h4
  · exact exists_1006 h0 h1 h2 h3 h4
  · exact exists_1007 h0 h1 h2 h3 h4
  · exact exists_1008 h0 h1 h2 h3 h4
  · exact exists_1009 h0 h1 h2 h3 h4
  · exact exists_1010 h0 h1 h2 h3 h4
  · exact exists_1011 h0 h1 h2 h3 h4
  · exact exists_1012 h0 h1 h2 h3 h4
  · exact exists_1013 h0 h1 h2 h3 h4
  · exact exists_1014 h0 h1 h2 h3 h4
  · exact exists_1015 h0 h1 h2 h3 h4
  · exact exists_1016 h0 h1 h2 h3 h4
  · exact exists_1017 h0 h1 h2 h3 h4
  · exact exists_1018 h0 h1 h2 h3 h4
  · exact exists_1019 h0 h1 h2 h3 h4
  · exact exists_1020 h0 h1 h2 h3 h4
  · exact exists_1021 h0 h1 h2 h3 h4
  · exact exists_1022 h0 h1 h2 h3 h4
  · exact exists_1023 h0 h1 h2 h3 h4
  · exact exists_1024 h0 h1 h2 h3 h4
  · exact exists_1025 h0 h1 h2 h3 h4
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1026 h0 h1 h2 h3 h4
  · exact exists_1027 h0 h1 h2 h3 h4
  · exact exists_1028 h0 h1 h2 h3 h4
  · exact exists_1029 h0 h1 h2 h3 h4
  · exact exists_1030 h0 h1 h2 h3 h4
  · exact exists_1031 h0 h1 h2 h3 h4
  · exact exists_1032 h0 h1 h2 h3 h4
  · exact exists_1033 h0 h1 h2 h3 h4
  · exact exists_1034 h0 h1 h2 h3 h4
  · exact exists_1035 h0 h1 h2 h3 h4
  · exact exists_1036 h0 h1 h2 h3 h4
  · exact exists_1037 h0 h1 h2 h3 h4
  · exact exists_1038 h0 h1 h2 h3 h4
  · exact exists_1039 h0 h1 h2 h3 h4
  · exact exists_1040 h0 h1 h2 h3 h4
  · exact exists_1041 h0 h1 h2 h3 h4
  · exact exists_1042 h0 h1 h2 h3 h4
  · exact exists_1043 h0 h1 h2 h3 h4
  · exact exists_1044 h0 h1 h2 h3 h4
  · exact exists_1045 h0 h1 h2 h3 h4
  · exact exists_1046 h0 h1 h2 h3 h4
  · exact exists_1047 h0 h1 h2 h3 h4
  · exact exists_1048 h0 h1 h2 h3 h4
  · exact exists_1049 h0 h1 h2 h3 h4
  · exact exists_1050 h0 h1 h2 h3 h4

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1 h2 h3 h4
  exact block_1026_1050 n h1026 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 1050 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1 a2 a3 a4
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
