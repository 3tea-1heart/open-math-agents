import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275471.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at b = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hs : ¬ (∃ u v : ℕ, 901 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 901 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 901 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 30, by decide⟩ hs
private theorem exists_902 (hs : ¬ (∃ u v : ℕ, 902 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 902 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 902 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 60, 15, by decide⟩ hb
private theorem exists_903 (hs : ¬ (∃ u v : ℕ, 903 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 903 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 903 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 59, 33, by decide⟩ hb
private theorem exists_904 (hs : ¬ (∃ u v : ℕ, 904 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 904 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 904 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 30, by decide⟩ hs
private theorem exists_905 (hs : ¬ (∃ u v : ℕ, 905 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 905 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 905 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 29, by decide⟩ hs
private theorem exists_906 (hs : ¬ (∃ u v : ℕ, 906 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 906 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 906 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 58, 15, by decide⟩ hb
private theorem exists_907 (hs : ¬ (∃ u v : ℕ, 907 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 907 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 907 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 60, 31, by decide⟩ hb
private theorem exists_908 (hs : ¬ (∃ u v : ℕ, 908 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 908 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 908 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 49, 17, by decide⟩ hb
private theorem exists_909 (hs : ¬ (∃ u v : ℕ, 909 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 909 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 909 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 30, by decide⟩ hs
private theorem exists_910 (hs : ¬ (∃ u v : ℕ, 910 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 910 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 910 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 60, 15, by decide⟩ hb
private theorem exists_911 (hs : ¬ (∃ u v : ℕ, 911 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 911 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 911 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨41, 44, 31, by decide⟩ hb
private theorem exists_912 (hs : ¬ (∃ u v : ℕ, 912 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 912 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 912 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨41, 44, 33, by decide⟩ hb
private theorem exists_913 (hs : ¬ (∃ u v : ℕ, 913 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 913 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 913 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 60, 31, by decide⟩ hb
private theorem exists_914 (hs : ¬ (∃ u v : ℕ, 914 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 914 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 914 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 25, by decide⟩ hs
private theorem exists_915 (hs : ¬ (∃ u v : ℕ, 915 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 915 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 915 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 50, 15, by decide⟩ hb
private theorem exists_916 (hs : ¬ (∃ u v : ℕ, 916 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 916 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 916 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 30, by decide⟩ hs
private theorem exists_917 (hs : ¬ (∃ u v : ℕ, 917 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 917 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 917 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 60, 15, by decide⟩ hb
private theorem exists_918 (hs : ¬ (∃ u v : ℕ, 918 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 918 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 918 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 54, 31, by decide⟩ hb
private theorem exists_919 (hs : ¬ (∃ u v : ℕ, 919 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 919 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 919 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 60, 31, by decide⟩ hb
private theorem exists_920 (hs : ¬ (∃ u v : ℕ, 920 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 920 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 920 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 58, 31, by decide⟩ hb
private theorem exists_921 (hs : ¬ (∃ u v : ℕ, 921 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 921 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 921 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 58, 33, by decide⟩ hb
private theorem exists_922 (hs : ¬ (∃ u v : ℕ, 922 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 922 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 922 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 29, by decide⟩ hs
private theorem exists_923 (hs : ¬ (∃ u v : ℕ, 923 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 923 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 923 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 58, 15, by decide⟩ hb
private theorem exists_924 (hs : ¬ (∃ u v : ℕ, 924 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 924 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 924 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 57, 17, by decide⟩ hb
private theorem exists_925 (hs : ¬ (∃ u v : ℕ, 925 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 925 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 925 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 30, by decide⟩ hs
private theorem exists_926 (hs : ¬ (∃ u v : ℕ, 926 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 926 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 926 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 60, 15, by decide⟩ hb
private theorem exists_927 (hs : ¬ (∃ u v : ℕ, 927 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 927 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 927 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 60, 31, by decide⟩ hb
private theorem exists_928 (hs : ¬ (∃ u v : ℕ, 928 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 928 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 928 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 28, by decide⟩ hs
private theorem exists_929 (hs : ¬ (∃ u v : ℕ, 929 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 929 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 929 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 23, by decide⟩ hs
private theorem exists_930 (hs : ¬ (∃ u v : ℕ, 930 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 930 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 930 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨40, 46, 15, by decide⟩ hb
private theorem exists_931 (hs : ¬ (∃ u v : ℕ, 931 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 931 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 931 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨36, 49, 31, by decide⟩ hb
private theorem exists_932 (hs : ¬ (∃ u v : ℕ, 932 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 932 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 932 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 26, by decide⟩ hs
private theorem exists_933 (hs : ¬ (∃ u v : ℕ, 933 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 933 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 933 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨32, 52, 15, by decide⟩ hb
private theorem exists_934 (hs : ¬ (∃ u v : ℕ, 934 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 934 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 934 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 61, 17, by decide⟩ hb
private theorem exists_935 (hs : ¬ (∃ u v : ℕ, 935 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 935 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 935 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 53, 33, by decide⟩ hb
private theorem exists_936 (hs : ¬ (∃ u v : ℕ, 936 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 936 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 936 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 30, by decide⟩ hs
private theorem exists_937 (hs : ¬ (∃ u v : ℕ, 937 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 937 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 937 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 24, by decide⟩ hs
private theorem exists_938 (hs : ¬ (∃ u v : ℕ, 938 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 938 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 938 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨38, 48, 15, by decide⟩ hb
private theorem exists_939 (hs : ¬ (∃ u v : ℕ, 939 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 939 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 939 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 61, 33, by decide⟩ hb
private theorem exists_940 (hs : ¬ (∃ u v : ℕ, 940 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 940 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 940 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 55, 17, by decide⟩ hb
private theorem exists_941 (hs : ¬ (∃ u v : ℕ, 941 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 941 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 941 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 29, by decide⟩ hs
private theorem exists_942 (hs : ¬ (∃ u v : ℕ, 942 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 942 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 942 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 58, 15, by decide⟩ hb
private theorem exists_943 (hs : ¬ (∃ u v : ℕ, 943 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 943 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 943 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 59, 47, by decide⟩ hb
private theorem exists_944 (hs : ¬ (∃ u v : ℕ, 944 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 944 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 944 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 61, 17, by decide⟩ hb
private theorem exists_945 (hs : ¬ (∃ u v : ℕ, 945 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 945 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 945 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 47, 81, by decide⟩ hb
private theorem exists_946 (hs : ¬ (∃ u v : ℕ, 946 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 946 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 946 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 57, 17, by decide⟩ hb
private theorem exists_947 (hs : ¬ (∃ u v : ℕ, 947 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 947 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 947 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 56, 31, by decide⟩ hb
private theorem exists_948 (hs : ¬ (∃ u v : ℕ, 948 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 948 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 948 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 56, 33, by decide⟩ hb
private theorem exists_949 (hs : ¬ (∃ u v : ℕ, 949 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 949 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 949 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 30, by decide⟩ hs
private theorem exists_950 (hs : ¬ (∃ u v : ℕ, 950 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 950 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 950 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 60, 15, by decide⟩ hb
private theorem exists_951 (hs : ¬ (∃ u v : ℕ, 951 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 951 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 951 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 59, 81, by decide⟩ hb
private theorem exists_952 (hs : ¬ (∃ u v : ℕ, 952 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 952 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 952 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 61, 17, by decide⟩ hb
private theorem exists_953 (hs : ¬ (∃ u v : ℕ, 953 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 953 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 953 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 28, by decide⟩ hs
private theorem exists_954 (hs : ¬ (∃ u v : ℕ, 954 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 954 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 954 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 27, by decide⟩ hs
private theorem exists_955 (hs : ¬ (∃ u v : ℕ, 955 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 955 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 955 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 54, 15, by decide⟩ hb
private theorem exists_956 (hs : ¬ (∃ u v : ℕ, 956 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 956 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 956 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨41, 46, 31, by decide⟩ hb
private theorem exists_957 (hs : ¬ (∃ u v : ℕ, 957 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 957 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 957 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨41, 46, 33, by decide⟩ hb
private theorem exists_958 (hs : ¬ (∃ u v : ℕ, 958 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 958 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 958 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 51, 17, by decide⟩ hb
private theorem exists_959 (hs : ¬ (∃ u v : ℕ, 959 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 959 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 959 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 55, 31, by decide⟩ hb
private theorem exists_960 (hs : ¬ (∃ u v : ℕ, 960 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 960 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 960 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 55, 33, by decide⟩ hb
private theorem exists_961 (hs : ¬ (∃ u v : ℕ, 961 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 961 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 961 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 31, by decide⟩ hs
private theorem exists_962 (hs : ¬ (∃ u v : ℕ, 962 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 962 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 962 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 31, by decide⟩ hs
private theorem exists_963 (hs : ¬ (∃ u v : ℕ, 963 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 963 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 963 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 62, 15, by decide⟩ hb
private theorem exists_964 (hs : ¬ (∃ u v : ℕ, 964 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 964 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 964 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 30, by decide⟩ hs
private theorem exists_965 (hs : ¬ (∃ u v : ℕ, 965 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 965 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 965 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 31, by decide⟩ hs
private theorem exists_966 (hs : ¬ (∃ u v : ℕ, 966 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 966 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 966 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 62, 15, by decide⟩ hb
private theorem exists_967 (hs : ¬ (∃ u v : ℕ, 967 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 967 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 967 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 61, 47, by decide⟩ hb
private theorem exists_968 (hs : ¬ (∃ u v : ℕ, 968 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 968 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 968 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 22, by decide⟩ hs
private theorem exists_969 (hs : ¬ (∃ u v : ℕ, 969 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 969 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 969 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨44, 44, 15, by decide⟩ hb
private theorem exists_970 (hs : ¬ (∃ u v : ℕ, 970 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 970 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 970 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 31, by decide⟩ hs
private theorem exists_971 (hs : ¬ (∃ u v : ℕ, 971 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 971 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 971 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 62, 15, by decide⟩ hb
private theorem exists_972 (hs : ¬ (∃ u v : ℕ, 972 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 972 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 972 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 54, 49, by decide⟩ hb
private theorem exists_973 (hs : ¬ (∃ u v : ℕ, 973 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 973 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 973 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 61, 31, by decide⟩ hb
private theorem exists_974 (hs : ¬ (∃ u v : ℕ, 974 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 974 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 974 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 61, 17, by decide⟩ hb
private theorem exists_975 (hs : ¬ (∃ u v : ℕ, 975 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 975 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 975 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 62, 33, by decide⟩ hb
private theorem exists_976 (hs : ¬ (∃ u v : ℕ, 976 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 976 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 976 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 24, by decide⟩ hs
private theorem exists_977 (hs : ¬ (∃ u v : ℕ, 977 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 977 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 977 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 31, by decide⟩ hs
private theorem exists_978 (hs : ¬ (∃ u v : ℕ, 978 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 978 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 978 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 62, 15, by decide⟩ hb
private theorem exists_979 (hs : ¬ (∃ u v : ℕ, 979 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 979 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 979 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 60, 31, by decide⟩ hb
private theorem exists_980 (hs : ¬ (∃ u v : ℕ, 980 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 980 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 980 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 28, by decide⟩ hs
private theorem exists_981 (hs : ¬ (∃ u v : ℕ, 981 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 981 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 981 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 30, by decide⟩ hs
private theorem exists_982 (hs : ¬ (∃ u v : ℕ, 982 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 982 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 982 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 60, 15, by decide⟩ hb
private theorem exists_983 (hs : ¬ (∃ u v : ℕ, 983 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 983 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 983 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨29, 55, 47, by decide⟩ hb
private theorem exists_984 (hs : ¬ (∃ u v : ℕ, 984 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 984 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 984 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 60, 79, by decide⟩ hb
private theorem exists_985 (hs : ¬ (∃ u v : ℕ, 985 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 985 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 985 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 29, by decide⟩ hs
private theorem exists_986 (hs : ¬ (∃ u v : ℕ, 986 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 986 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 986 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 31, by decide⟩ hs
private theorem exists_987 (hs : ¬ (∃ u v : ℕ, 987 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 987 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 987 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 62, 15, by decide⟩ hb
private theorem exists_988 (hs : ¬ (∃ u v : ℕ, 988 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 988 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 988 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 61, 17, by decide⟩ hb
private theorem exists_989 (hs : ¬ (∃ u v : ℕ, 989 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 989 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 989 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 52, 31, by decide⟩ hb
private theorem exists_990 (hs : ¬ (∃ u v : ℕ, 990 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 990 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 990 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 52, 33, by decide⟩ hb
private theorem exists_991 (hs : ¬ (∃ u v : ℕ, 991 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 991 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 991 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨33, 53, 47, by decide⟩ hb
private theorem exists_992 (hs : ¬ (∃ u v : ℕ, 992 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 992 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 992 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 59, 97, by decide⟩ hb
private theorem exists_993 (hs : ¬ (∃ u v : ℕ, 993 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 993 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 993 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 61, 81, by decide⟩ hb
private theorem exists_994 (hs : ¬ (∃ u v : ℕ, 994 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 994 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 994 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 63, 17, by decide⟩ hb
private theorem exists_995 (hs : ¬ (∃ u v : ℕ, 995 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 995 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 995 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 62, 49, by decide⟩ hb
private theorem exists_996 (hs : ¬ (∃ u v : ℕ, 996 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 996 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 996 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 63, 17, by decide⟩ hb
private theorem exists_997 (hs : ¬ (∃ u v : ℕ, 997 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 997 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 997 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 31, by decide⟩ hs
private theorem exists_998 (hs : ¬ (∃ u v : ℕ, 998 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 998 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 998 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 62, 15, by decide⟩ hb
private theorem exists_999 (hs : ¬ (∃ u v : ℕ, 999 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 999 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 999 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 63, 31, by decide⟩ hb
private theorem exists_1000 (hs : ¬ (∃ u v : ℕ, 1000 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1000 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1000 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 30, by decide⟩ hs
private theorem exists_1001 (hs : ¬ (∃ u v : ℕ, 1001 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1001 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1001 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 60, 15, by decide⟩ hb
private theorem exists_1002 (hs : ¬ (∃ u v : ℕ, 1002 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1002 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1002 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 61, 33, by decide⟩ hb
private theorem exists_1003 (hs : ¬ (∃ u v : ℕ, 1003 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1003 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1003 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 63, 31, by decide⟩ hb
private theorem exists_1004 (hs : ¬ (∃ u v : ℕ, 1004 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1004 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1004 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 61, 17, by decide⟩ hb
private theorem exists_1005 (hs : ¬ (∃ u v : ℕ, 1005 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1005 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1005 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 58, 33, by decide⟩ hb
private theorem exists_1006 (hs : ¬ (∃ u v : ℕ, 1006 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1006 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1006 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 63, 17, by decide⟩ hb
private theorem exists_1007 (hs : ¬ (∃ u v : ℕ, 1007 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1007 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1007 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨40, 49, 31, by decide⟩ hb
private theorem exists_1008 (hs : ¬ (∃ u v : ℕ, 1008 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1008 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1008 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 63, 31, by decide⟩ hb
private theorem exists_1009 (hs : ¬ (∃ u v : ℕ, 1009 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1009 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1009 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 28, by decide⟩ hs
private theorem exists_1010 (hs : ¬ (∃ u v : ℕ, 1010 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1010 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1010 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 31, by decide⟩ hs
private theorem exists_1011 (hs : ¬ (∃ u v : ℕ, 1011 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1011 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1011 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 62, 15, by decide⟩ hb
private theorem exists_1012 (hs : ¬ (∃ u v : ℕ, 1012 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1012 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1012 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨39, 50, 31, by decide⟩ hb
private theorem exists_1013 (hs : ¬ (∃ u v : ℕ, 1013 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1013 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1013 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 23, by decide⟩ hs
private theorem exists_1014 (hs : ¬ (∃ u v : ℕ, 1014 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1014 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1014 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨44, 46, 15, by decide⟩ hb
private theorem exists_1015 (hs : ¬ (∃ u v : ℕ, 1015 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1015 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1015 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 63, 31, by decide⟩ hb
private theorem exists_1016 (hs : ¬ (∃ u v : ℕ, 1016 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1016 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1016 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨43, 47, 17, by decide⟩ hb
private theorem exists_1017 (hs : ¬ (∃ u v : ℕ, 1017 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1017 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1017 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 24, by decide⟩ hs
private theorem exists_1018 (hs : ¬ (∃ u v : ℕ, 1018 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1018 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1018 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 27, by decide⟩ hs
private theorem exists_1019 (hs : ¬ (∃ u v : ℕ, 1019 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1019 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1019 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 54, 15, by decide⟩ hb
private theorem exists_1020 (hs : ¬ (∃ u v : ℕ, 1020 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1020 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1020 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨32, 55, 33, by decide⟩ hb
private theorem exists_1021 (hs : ¬ (∃ u v : ℕ, 1021 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1021 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1021 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 30, by decide⟩ hs
private theorem exists_1022 (hs : ¬ (∃ u v : ℕ, 1022 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1022 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1022 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 60, 15, by decide⟩ hb
private theorem exists_1023 (hs : ¬ (∃ u v : ℕ, 1023 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1023 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1023 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 61, 81, by decide⟩ hb
private theorem exists_1024 (hs : ¬ (∃ u v : ℕ, 1024 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1024 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1024 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 32, by decide⟩ hs
private theorem exists_1025 (hs : ¬ (∃ u v : ℕ, 1025 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1025 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1025 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 32, by decide⟩ hs
private theorem exists_1026 (hs : ¬ (∃ u v : ℕ, 1026 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1026 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1026 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 64, 15, by decide⟩ hb
private theorem exists_1027 (hs : ¬ (∃ u v : ℕ, 1027 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1027 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1027 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 56, 49, by decide⟩ hb
private theorem exists_1028 (hs : ¬ (∃ u v : ℕ, 1028 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1028 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1028 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 32, by decide⟩ hs
private theorem exists_1029 (hs : ¬ (∃ u v : ℕ, 1029 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1029 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1029 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 64, 15, by decide⟩ hb
private theorem exists_1030 (hs : ¬ (∃ u v : ℕ, 1030 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1030 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1030 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨33, 55, 17, by decide⟩ hb
private theorem exists_1031 (hs : ¬ (∃ u v : ℕ, 1031 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1031 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1031 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 64, 31, by decide⟩ hb
private theorem exists_1032 (hs : ¬ (∃ u v : ℕ, 1032 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1032 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1032 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨39, 51, 17, by decide⟩ hb
private theorem exists_1033 (hs : ¬ (∃ u v : ℕ, 1033 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1033 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1033 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 32, by decide⟩ hs
private theorem exists_1034 (hs : ¬ (∃ u v : ℕ, 1034 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1034 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1034 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 64, 15, by decide⟩ hb
private theorem exists_1035 (hs : ¬ (∃ u v : ℕ, 1035 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1035 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1035 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 63, 31, by decide⟩ hb
private theorem exists_1036 (hs : ¬ (∃ u v : ℕ, 1036 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1036 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1036 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 63, 17, by decide⟩ hb
private theorem exists_1037 (hs : ¬ (∃ u v : ℕ, 1037 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1037 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1037 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 29, by decide⟩ hs
private theorem exists_1038 (hs : ¬ (∃ u v : ℕ, 1038 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1038 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1038 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 58, 15, by decide⟩ hb
private theorem exists_1039 (hs : ¬ (∃ u v : ℕ, 1039 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1039 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1039 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 60, 31, by decide⟩ hb
private theorem exists_1040 (hs : ¬ (∃ u v : ℕ, 1040 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1040 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1040 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 32, by decide⟩ hs
private theorem exists_1041 (hs : ¬ (∃ u v : ℕ, 1041 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1041 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1041 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 64, 15, by decide⟩ hb
private theorem exists_1042 (hs : ¬ (∃ u v : ℕ, 1042 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1042 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1042 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 31, by decide⟩ hs
private theorem exists_1043 (hs : ¬ (∃ u v : ℕ, 1043 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1043 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1043 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 62, 15, by decide⟩ hb
private theorem exists_1044 (hs : ¬ (∃ u v : ℕ, 1044 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1044 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1044 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 30, by decide⟩ hs
private theorem exists_1045 (hs : ¬ (∃ u v : ℕ, 1045 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1045 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1045 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 60, 15, by decide⟩ hb
private theorem exists_1046 (hs : ¬ (∃ u v : ℕ, 1046 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1046 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1046 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 53, 17, by decide⟩ hb
private theorem exists_1047 (hs : ¬ (∃ u v : ℕ, 1047 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1047 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1047 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 59, 33, by decide⟩ hb
private theorem exists_1048 (hs : ¬ (∃ u v : ℕ, 1048 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1048 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1048 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 63, 31, by decide⟩ hb
private theorem exists_1049 (hs : ¬ (∃ u v : ℕ, 1049 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1049 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1049 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 32, by decide⟩ hs
private theorem exists_1050 (hs : ¬ (∃ u v : ℕ, 1050 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1050 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1050 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 64, 15, by decide⟩ hb

private theorem block_901_925 (b : ℕ) (hlo : 901 ≤ b) (hhi : b ≤ 925) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
private theorem block_926_950 (b : ℕ) (hlo : 926 ≤ b) (hhi : b ≤ 950) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1
private theorem block_951_975 (b : ℕ) (hlo : 951 ≤ b) (hhi : b ≤ 975) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_951 h0 h1
  · exact exists_952 h0 h1
  · exact exists_953 h0 h1
  · exact exists_954 h0 h1
  · exact exists_955 h0 h1
  · exact exists_956 h0 h1
  · exact exists_957 h0 h1
  · exact exists_958 h0 h1
  · exact exists_959 h0 h1
  · exact exists_960 h0 h1
  · exact exists_961 h0 h1
  · exact exists_962 h0 h1
  · exact exists_963 h0 h1
  · exact exists_964 h0 h1
  · exact exists_965 h0 h1
  · exact exists_966 h0 h1
  · exact exists_967 h0 h1
  · exact exists_968 h0 h1
  · exact exists_969 h0 h1
  · exact exists_970 h0 h1
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
private theorem block_976_1000 (b : ℕ) (hlo : 976 ≤ b) (hhi : b ≤ 1000) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_976 h0 h1
  · exact exists_977 h0 h1
  · exact exists_978 h0 h1
  · exact exists_979 h0 h1
  · exact exists_980 h0 h1
  · exact exists_981 h0 h1
  · exact exists_982 h0 h1
  · exact exists_983 h0 h1
  · exact exists_984 h0 h1
  · exact exists_985 h0 h1
  · exact exists_986 h0 h1
  · exact exists_987 h0 h1
  · exact exists_988 h0 h1
  · exact exists_989 h0 h1
  · exact exists_990 h0 h1
  · exact exists_991 h0 h1
  · exact exists_992 h0 h1
  · exact exists_993 h0 h1
  · exact exists_994 h0 h1
  · exact exists_995 h0 h1
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
private theorem block_1001_1025 (b : ℕ) (hlo : 1001 ≤ b) (hhi : b ≤ 1025) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1001 h0 h1
  · exact exists_1002 h0 h1
  · exact exists_1003 h0 h1
  · exact exists_1004 h0 h1
  · exact exists_1005 h0 h1
  · exact exists_1006 h0 h1
  · exact exists_1007 h0 h1
  · exact exists_1008 h0 h1
  · exact exists_1009 h0 h1
  · exact exists_1010 h0 h1
  · exact exists_1011 h0 h1
  · exact exists_1012 h0 h1
  · exact exists_1013 h0 h1
  · exact exists_1014 h0 h1
  · exact exists_1015 h0 h1
  · exact exists_1016 h0 h1
  · exact exists_1017 h0 h1
  · exact exists_1018 h0 h1
  · exact exists_1019 h0 h1
  · exact exists_1020 h0 h1
  · exact exists_1021 h0 h1
  · exact exists_1022 h0 h1
  · exact exists_1023 h0 h1
  · exact exists_1024 h0 h1
  · exact exists_1025 h0 h1
private theorem block_1026_1050 (b : ℕ) (hlo : 1026 ≤ b) (hhi : b ≤ 1050) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1026 h0 h1
  · exact exists_1027 h0 h1
  · exact exists_1028 h0 h1
  · exact exists_1029 h0 h1
  · exact exists_1030 h0 h1
  · exact exists_1031 h0 h1
  · exact exists_1032 h0 h1
  · exact exists_1033 h0 h1
  · exact exists_1034 h0 h1
  · exact exists_1035 h0 h1
  · exact exists_1036 h0 h1
  · exact exists_1037 h0 h1
  · exact exists_1038 h0 h1
  · exact exists_1039 h0 h1
  · exact exists_1040 h0 h1
  · exact exists_1041 h0 h1
  · exact exists_1042 h0 h1
  · exact exists_1043 h0 h1
  · exact exists_1044 h0 h1
  · exact exists_1045 h0 h1
  · exact exists_1046 h0 h1
  · exact exists_1047 h0 h1
  · exact exists_1048 h0 h1
  · exact exists_1049 h0 h1
  · exact exists_1050 h0 h1

private theorem of_range (b : ℕ) (hlo : 901 ≤ b) (hN : b ≤ 1050) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 926 with h926 | h926
  · exact block_901_925 b hlo (Nat.lt_succ_iff.mp h926) h0 h1
  rcases Nat.lt_or_ge b 951 with h951 | h951
  · exact block_926_950 b h926 (Nat.lt_succ_iff.mp h951) h0 h1
  rcases Nat.lt_or_ge b 976 with h976 | h976
  · exact block_951_975 b h951 (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge b 1001 with h1001 | h1001
  · exact block_976_1000 b h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge b 1026 with h1026 | h1026
  · exact block_1001_1025 b h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  exact block_1026_1050 b h1026 hN h0 h1

def H1 : Prop := ∀ b : ℕ, 900 < b → b ≤ 1050 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop := ∀ b : ℕ, 1050 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hlo hhi h0 h1
  have hl : 901 ≤ b := by omega
  exact of_range b hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo a0 a1
  by_cases hle : b ≤ 1050
  · exact h1 b hlo hle a0 a1
  · exact h2 b (by omega) a0 a1

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
