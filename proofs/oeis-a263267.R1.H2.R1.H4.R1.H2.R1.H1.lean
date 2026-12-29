import OMAReductions.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371252
-- Divisor bound and induction adapted from @Wrosoly.
-- Credit: @vavo

open OMA.S_oeis_a263267

/-- Each divisor is at most `r`, or its cofactor is at most `m / (r + 1)`. -/
private theorem divisor_bound (r m : ℕ) (hm : 0 < m) :
    (Nat.divisors m).card ≤ r + m / (r + 1) := by
  classical
  have hsplit : Nat.divisors m ⊆
      Finset.Icc 1 r ∪ (Finset.Icc 1 (m / (r + 1))).image (fun e => m / e) := by
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rcases le_or_gt d r with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd0, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Nat.div_div_self hdm hm.ne'⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hm hdm) hd0
      · exact Nat.div_le_div_left (by omega) (by omega)
  calc (Nat.divisors m).card
      ≤ (Finset.Icc 1 r ∪ (Finset.Icc 1 (m / (r + 1))).image (fun e => m / e)).card :=
        Finset.card_le_card hsplit
    _ ≤ (Finset.Icc 1 r).card + ((Finset.Icc 1 (m / (r + 1))).image (fun e => m / e)).card :=
        Finset.card_union_le _ _
    _ ≤ r + m / (r + 1) := by
        apply Nat.add_le_add
        · simp
        · exact Finset.card_image_le.trans (by simp)


private def reaches (m : ℕ) := ∃ j ≤ m, A049820^[j] m = 782

private lemma advance {m n : ℕ} (lt : n < m) (e : A049820 m = n)
    (h : reaches n) : reaches m := by
  obtain ⟨j, hj, eq⟩ := h
  exact ⟨j+1, by omega, by rw [Function.iterate_succ_apply, e, eq]⟩

private theorem r782 : reaches 782 := ⟨0, by decide, rfl⟩
private theorem r798 : reaches 798 := advance (by decide : 782 < 798) (by decide +kernel) r782
private theorem r800 : reaches 800 := advance (by decide : 782 < 800) (by decide +kernel) r782
private theorem r806 : reaches 806 := advance (by decide : 798 < 806) (by decide +kernel) r798
private theorem r808 : reaches 808 := advance (by decide : 800 < 808) (by decide +kernel) r800
private theorem r814 : reaches 814 := advance (by decide : 806 < 814) (by decide +kernel) r806
private theorem r818 : reaches 818 := advance (by decide : 814 < 818) (by decide +kernel) r814
private theorem r826 : reaches 826 := advance (by decide : 818 < 826) (by decide +kernel) r818
private theorem r834 : reaches 834 := advance (by decide : 826 < 834) (by decide +kernel) r826
private theorem r838 : reaches 838 := advance (by decide : 834 < 838) (by decide +kernel) r834
private theorem r840 : reaches 840 := advance (by decide : 808 < 840) (by decide +kernel) r808
private theorem r841 : reaches 841 := advance (by decide : 838 < 841) (by decide +kernel) r838
private theorem r847 : reaches 847 := advance (by decide : 841 < 847) (by decide +kernel) r841
private theorem r848 : reaches 848 := advance (by decide : 838 < 848) (by decide +kernel) r838
private theorem r851 : reaches 851 := advance (by decide : 847 < 851) (by decide +kernel) r847
private theorem r853 : reaches 853 := advance (by decide : 851 < 853) (by decide +kernel) r851
private theorem r860 : reaches 860 := advance (by decide : 848 < 860) (by decide +kernel) r848
private theorem r861 : reaches 861 := advance (by decide : 853 < 861) (by decide +kernel) r853
private theorem r864 : reaches 864 := advance (by decide : 840 < 864) (by decide +kernel) r840
private theorem r867 : reaches 867 := advance (by decide : 861 < 867) (by decide +kernel) r861
private theorem r873 : reaches 873 := advance (by decide : 867 < 873) (by decide +kernel) r867
private theorem r875 : reaches 875 := advance (by decide : 867 < 875) (by decide +kernel) r867
private theorem r877 : reaches 877 := advance (by decide : 875 < 877) (by decide +kernel) r875
private theorem r879 : reaches 879 := advance (by decide : 875 < 879) (by decide +kernel) r875
private theorem r880 : reaches 880 := advance (by decide : 860 < 880) (by decide +kernel) r860
private theorem r881 : reaches 881 := advance (by decide : 879 < 881) (by decide +kernel) r879
private theorem r882 : reaches 882 := advance (by decide : 864 < 882) (by decide +kernel) r864
private theorem r885 : reaches 885 := advance (by decide : 877 < 885) (by decide +kernel) r877
private theorem r886 : reaches 886 := advance (by decide : 882 < 886) (by decide +kernel) r882
private theorem r889 : reaches 889 := advance (by decide : 885 < 889) (by decide +kernel) r885
private theorem r891 : reaches 891 := advance (by decide : 881 < 891) (by decide +kernel) r881
private theorem r892 : reaches 892 := advance (by decide : 886 < 892) (by decide +kernel) r886
private theorem r894 : reaches 894 := advance (by decide : 886 < 894) (by decide +kernel) r886
private theorem r895 : reaches 895 := advance (by decide : 891 < 895) (by decide +kernel) r891
private theorem r896 : reaches 896 := advance (by decide : 880 < 896) (by decide +kernel) r880
private theorem r897 : reaches 897 := advance (by decide : 889 < 897) (by decide +kernel) r889
private theorem r898 : reaches 898 := advance (by decide : 894 < 898) (by decide +kernel) r894
private theorem r900 : reaches 900 := advance (by decide : 873 < 900) (by decide +kernel) r873
private theorem r901 : reaches 901 := advance (by decide : 897 < 901) (by decide +kernel) r897
private theorem r902 : reaches 902 := advance (by decide : 894 < 902) (by decide +kernel) r894
private theorem r903 : reaches 903 := advance (by decide : 895 < 903) (by decide +kernel) r895
private theorem r904 : reaches 904 := advance (by decide : 896 < 904) (by decide +kernel) r896
private theorem r905 : reaches 905 := advance (by decide : 901 < 905) (by decide +kernel) r901
private theorem r906 : reaches 906 := advance (by decide : 898 < 906) (by decide +kernel) r898
private theorem r907 : reaches 907 := advance (by decide : 905 < 907) (by decide +kernel) r905
private theorem r908 : reaches 908 := advance (by decide : 902 < 908) (by decide +kernel) r902
private theorem r909 : reaches 909 := advance (by decide : 903 < 909) (by decide +kernel) r903
private theorem r910 : reaches 910 := advance (by decide : 894 < 910) (by decide +kernel) r894
private theorem r911 : reaches 911 := advance (by decide : 909 < 911) (by decide +kernel) r909
private theorem r912 : reaches 912 := advance (by decide : 892 < 912) (by decide +kernel) r892
private theorem r913 : reaches 913 := advance (by decide : 909 < 913) (by decide +kernel) r909
private theorem r914 : reaches 914 := advance (by decide : 910 < 914) (by decide +kernel) r910
private theorem r915 : reaches 915 := advance (by decide : 907 < 915) (by decide +kernel) r907
private theorem r916 : reaches 916 := advance (by decide : 910 < 916) (by decide +kernel) r910
private theorem r917 : reaches 917 := advance (by decide : 913 < 917) (by decide +kernel) r913
private theorem r918 : reaches 918 := advance (by decide : 902 < 918) (by decide +kernel) r902
private theorem r919 : reaches 919 := advance (by decide : 917 < 919) (by decide +kernel) r917
private theorem r920 : reaches 920 := advance (by decide : 904 < 920) (by decide +kernel) r904
private theorem r921 : reaches 921 := advance (by decide : 917 < 921) (by decide +kernel) r917
private theorem r922 : reaches 922 := advance (by decide : 918 < 922) (by decide +kernel) r918
private theorem r923 : reaches 923 := advance (by decide : 919 < 923) (by decide +kernel) r919
private theorem r924 : reaches 924 := advance (by decide : 900 < 924) (by decide +kernel) r900
private theorem r925 : reaches 925 := advance (by decide : 919 < 925) (by decide +kernel) r919
private theorem r926 : reaches 926 := advance (by decide : 922 < 926) (by decide +kernel) r922
private theorem r927 : reaches 927 := advance (by decide : 921 < 927) (by decide +kernel) r921
private theorem r928 : reaches 928 := advance (by decide : 916 < 928) (by decide +kernel) r916
private theorem r929 : reaches 929 := advance (by decide : 927 < 929) (by decide +kernel) r927
private theorem r930 : reaches 930 := advance (by decide : 914 < 930) (by decide +kernel) r914
private theorem r931 : reaches 931 := advance (by decide : 925 < 931) (by decide +kernel) r925
private theorem r932 : reaches 932 := advance (by decide : 926 < 932) (by decide +kernel) r926
private theorem r933 : reaches 933 := advance (by decide : 929 < 933) (by decide +kernel) r929
private theorem r934 : reaches 934 := advance (by decide : 930 < 934) (by decide +kernel) r930
private theorem r935 : reaches 935 := advance (by decide : 927 < 935) (by decide +kernel) r927
private theorem r936 : reaches 936 := advance (by decide : 912 < 936) (by decide +kernel) r912
private theorem r937 : reaches 937 := advance (by decide : 935 < 937) (by decide +kernel) r935
private theorem r938 : reaches 938 := advance (by decide : 930 < 938) (by decide +kernel) r930
private theorem r939 : reaches 939 := advance (by decide : 935 < 939) (by decide +kernel) r935
private theorem r940 : reaches 940 := advance (by decide : 928 < 940) (by decide +kernel) r928
private theorem r941 : reaches 941 := advance (by decide : 939 < 941) (by decide +kernel) r939
private theorem r942 : reaches 942 := advance (by decide : 934 < 942) (by decide +kernel) r934
private theorem r943 : reaches 943 := advance (by decide : 939 < 943) (by decide +kernel) r939
private theorem r944 : reaches 944 := advance (by decide : 934 < 944) (by decide +kernel) r934
private theorem r945 : reaches 945 := advance (by decide : 929 < 945) (by decide +kernel) r929
private theorem r946 : reaches 946 := advance (by decide : 938 < 946) (by decide +kernel) r938
private theorem r947 : reaches 947 := advance (by decide : 945 < 947) (by decide +kernel) r945
private theorem r948 : reaches 948 := advance (by decide : 936 < 948) (by decide +kernel) r936
private theorem r949 : reaches 949 := advance (by decide : 945 < 949) (by decide +kernel) r945
private theorem r950 : reaches 950 := advance (by decide : 938 < 950) (by decide +kernel) r938
private theorem r951 : reaches 951 := advance (by decide : 947 < 951) (by decide +kernel) r947
private theorem r952 : reaches 952 := advance (by decide : 936 < 952) (by decide +kernel) r936
private theorem r953 : reaches 953 := advance (by decide : 951 < 953) (by decide +kernel) r951
private theorem r954 : reaches 954 := advance (by decide : 942 < 954) (by decide +kernel) r942
private theorem r955 : reaches 955 := advance (by decide : 951 < 955) (by decide +kernel) r951
private theorem r956 : reaches 956 := advance (by decide : 950 < 956) (by decide +kernel) r950
private theorem r957 : reaches 957 := advance (by decide : 949 < 957) (by decide +kernel) r949
private theorem r958 : reaches 958 := advance (by decide : 954 < 958) (by decide +kernel) r954
private theorem r959 : reaches 959 := advance (by decide : 955 < 959) (by decide +kernel) r955
private theorem r960 : reaches 960 := advance (by decide : 932 < 960) (by decide +kernel) r932

private lemma window (m : ℕ) (lo : 900 ≤ m) (hi : m < 961) : reaches m := by
  interval_cases m
  · exact r900
  · exact r901
  · exact r902
  · exact r903
  · exact r904
  · exact r905
  · exact r906
  · exact r907
  · exact r908
  · exact r909
  · exact r910
  · exact r911
  · exact r912
  · exact r913
  · exact r914
  · exact r915
  · exact r916
  · exact r917
  · exact r918
  · exact r919
  · exact r920
  · exact r921
  · exact r922
  · exact r923
  · exact r924
  · exact r925
  · exact r926
  · exact r927
  · exact r928
  · exact r929
  · exact r930
  · exact r931
  · exact r932
  · exact r933
  · exact r934
  · exact r935
  · exact r936
  · exact r937
  · exact r938
  · exact r939
  · exact r940
  · exact r941
  · exact r942
  · exact r943
  · exact r944
  · exact r945
  · exact r946
  · exact r947
  · exact r948
  · exact r949
  · exact r950
  · exact r951
  · exact r952
  · exact r953
  · exact r954
  · exact r955
  · exact r956
  · exact r957
  · exact r958
  · exact r959
  · exact r960

private theorem tail_reaches (m : ℕ) (lo : 900 ≤ m) : reaches m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases b : m < 961
    · exact window m lo b
    have bound := divisor_bound 30 m (by omega)
    have pos : 0 < (Nat.divisors m).card :=
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    have lt : A049820 m < m := by unfold A049820; omega
    exact advance lt rfl (ih _ lt (by unfold A049820; omega))

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z B _ hz _
  exact ⟨782, 899, by omega, fun m hm => tail_reaches m (by omega)⟩
