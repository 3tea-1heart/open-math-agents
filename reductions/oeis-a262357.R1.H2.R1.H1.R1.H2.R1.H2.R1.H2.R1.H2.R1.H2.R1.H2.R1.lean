import OMAReductions.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262357.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a262357

private theorem exists_901 (hpos : 0<901) (h4 : ¬4∣901) (hc : (∀ u v : ℕ, 0<u → 901≠u^2+v^2 ∧ 901≠2*u^2+v^2 ∧ 901≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 901 w x y z :=
  have h := hc 1 30 (by decide)
  absurd rfl (h.1 : 901≠1*1^2+30^2)
private theorem exists_902 (hpos : 0<902) (h4 : ¬4∣902) (hc : (∀ u v : ℕ, 0<u → 902≠u^2+v^2 ∧ 902≠2*u^2+v^2 ∧ 902≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 902 w x y z :=
  have h := hc 1 30 (by decide)
  absurd rfl (h.2.1 : 902≠2*1^2+30^2)
private theorem exists_903 (hpos : 0<903) (h4 : ¬4∣903) (hc : (∀ u v : ℕ, 0<u → 903≠u^2+v^2 ∧ 903≠2*u^2+v^2 ∧ 903≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 903 w x y z :=
  ⟨2, 23, 3, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨561, by norm_num⟩⟩⟩
private theorem exists_904 (hpos : 0<904) (h4 : ¬4∣904) (hc : (∀ u v : ℕ, 0<u → 904≠u^2+v^2 ∧ 904≠2*u^2+v^2 ∧ 904≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 904 w x y z :=
  absurd (by decide) h4
private theorem exists_905 (hpos : 0<905) (h4 : ¬4∣905) (hc : (∀ u v : ℕ, 0<u → 905≠u^2+v^2 ∧ 905≠2*u^2+v^2 ∧ 905≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 905 w x y z :=
  have h := hc 1 30 (by decide)
  absurd rfl (h.2.2 : 905≠5*1^2+30^2)
private theorem exists_906 (hpos : 0<906) (h4 : ¬4∣906) (hc : (∀ u v : ℕ, 0<u → 906≠u^2+v^2 ∧ 906≠2*u^2+v^2 ∧ 906≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 906 w x y z :=
  ⟨1, 12, 20, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3442, by norm_num⟩⟩⟩
private theorem exists_907 (hpos : 0<907) (h4 : ¬4∣907) (hc : (∀ u v : ℕ, 0<u → 907≠u^2+v^2 ∧ 907≠2*u^2+v^2 ∧ 907≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 907 w x y z :=
  have h := hc 21 5 (by decide)
  absurd rfl (h.2.1 : 907≠2*21^2+5^2)
private theorem exists_908 (hpos : 0<908) (h4 : ¬4∣908) (hc : (∀ u v : ℕ, 0<u → 908≠u^2+v^2 ∧ 908≠2*u^2+v^2 ∧ 908≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 908 w x y z :=
  absurd (by decide) h4
private theorem exists_909 (hpos : 0<909) (h4 : ¬4∣909) (hc : (∀ u v : ℕ, 0<u → 909≠u^2+v^2 ∧ 909≠2*u^2+v^2 ∧ 909≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 909 w x y z :=
  have h := hc 3 30 (by decide)
  absurd rfl (h.1 : 909≠1*3^2+30^2)
private theorem exists_910 (hpos : 0<910) (h4 : ¬4∣910) (hc : (∀ u v : ℕ, 0<u → 910≠u^2+v^2 ∧ 910≠2*u^2+v^2 ∧ 910≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 910 w x y z :=
  ⟨1, 24, 3, 18, by unfold P; exact ⟨by norm_num, by norm_num, ⟨516, by norm_num⟩⟩⟩
private theorem exists_911 (hpos : 0<911) (h4 : ¬4∣911) (hc : (∀ u v : ℕ, 0<u → 911≠u^2+v^2 ∧ 911≠2*u^2+v^2 ∧ 911≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 911 w x y z :=
  ⟨2, 21, 5, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨987, by norm_num⟩⟩⟩
private theorem exists_912 (hpos : 0<912) (h4 : ¬4∣912) (hc : (∀ u v : ℕ, 0<u → 912≠u^2+v^2 ∧ 912≠2*u^2+v^2 ∧ 912≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 912 w x y z :=
  absurd (by decide) h4
private theorem exists_913 (hpos : 0<913) (h4 : ¬4∣913) (hc : (∀ u v : ℕ, 0<u → 913≠u^2+v^2 ∧ 913≠2*u^2+v^2 ∧ 913≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 913 w x y z :=
  have h := hc 6 29 (by decide)
  absurd rfl (h.2.1 : 913≠2*6^2+29^2)
private theorem exists_914 (hpos : 0<914) (h4 : ¬4∣914) (hc : (∀ u v : ℕ, 0<u → 914≠u^2+v^2 ∧ 914≠2*u^2+v^2 ∧ 914≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 914 w x y z :=
  have h := hc 13 24 (by decide)
  absurd rfl (h.2.1 : 914≠2*13^2+24^2)
private theorem exists_915 (hpos : 0<915) (h4 : ¬4∣915) (hc : (∀ u v : ℕ, 0<u → 915≠u^2+v^2 ∧ 915≠2*u^2+v^2 ∧ 915≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 915 w x y z :=
  ⟨1, 24, 13, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1666, by norm_num⟩⟩⟩
private theorem exists_916 (hpos : 0<916) (h4 : ¬4∣916) (hc : (∀ u v : ℕ, 0<u → 916≠u^2+v^2 ∧ 916≠2*u^2+v^2 ∧ 916≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 916 w x y z :=
  absurd (by decide) h4
private theorem exists_917 (hpos : 0<917) (h4 : ¬4∣917) (hc : (∀ u v : ℕ, 0<u → 917≠u^2+v^2 ∧ 917≠2*u^2+v^2 ∧ 917≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 917 w x y z :=
  ⟨1, 24, 4, 18, by unfold P; exact ⟨by norm_num, by norm_num, ⟨684, by norm_num⟩⟩⟩
private theorem exists_918 (hpos : 0<918) (h4 : ¬4∣918) (hc : (∀ u v : ℕ, 0<u → 918≠u^2+v^2 ∧ 918≠2*u^2+v^2 ∧ 918≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 918 w x y z :=
  have h := hc 3 30 (by decide)
  absurd rfl (h.2.1 : 918≠2*3^2+30^2)
private theorem exists_919 (hpos : 0<919) (h4 : ¬4∣919) (hc : (∀ u v : ℕ, 0<u → 919≠u^2+v^2 ∧ 919≠2*u^2+v^2 ∧ 919≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 919 w x y z :=
  ⟨5, 17, 22, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2335, by norm_num⟩⟩⟩
private theorem exists_920 (hpos : 0<920) (h4 : ¬4∣920) (hc : (∀ u v : ℕ, 0<u → 920≠u^2+v^2 ∧ 920≠2*u^2+v^2 ∧ 920≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 920 w x y z :=
  absurd (by decide) h4
private theorem exists_921 (hpos : 0<921) (h4 : ¬4∣921) (hc : (∀ u v : ℕ, 0<u → 921≠u^2+v^2 ∧ 921≠2*u^2+v^2 ∧ 921≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 921 w x y z :=
  have h := hc 4 29 (by decide)
  absurd rfl (h.2.2 : 921≠5*4^2+29^2)
private theorem exists_922 (hpos : 0<922) (h4 : ¬4∣922) (hc : (∀ u v : ℕ, 0<u → 922≠u^2+v^2 ∧ 922≠2*u^2+v^2 ∧ 922≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 922 w x y z :=
  have h := hc 9 29 (by decide)
  absurd rfl (h.1 : 922≠1*9^2+29^2)
private theorem exists_923 (hpos : 0<923) (h4 : ¬4∣923) (hc : (∀ u v : ℕ, 0<u → 923≠u^2+v^2 ∧ 923≠2*u^2+v^2 ∧ 923≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 923 w x y z :=
  ⟨7, 24, 17, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1038, by norm_num⟩⟩⟩
private theorem exists_924 (hpos : 0<924) (h4 : ¬4∣924) (hc : (∀ u v : ℕ, 0<u → 924≠u^2+v^2 ∧ 924≠2*u^2+v^2 ∧ 924≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 924 w x y z :=
  absurd (by decide) h4
private theorem exists_925 (hpos : 0<925) (h4 : ¬4∣925) (hc : (∀ u v : ℕ, 0<u → 925≠u^2+v^2 ∧ 925≠2*u^2+v^2 ∧ 925≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 925 w x y z :=
  have h := hc 5 30 (by decide)
  absurd rfl (h.1 : 925≠1*5^2+30^2)
private theorem exists_926 (hpos : 0<926) (h4 : ¬4∣926) (hc : (∀ u v : ℕ, 0<u → 926≠u^2+v^2 ∧ 926≠2*u^2+v^2 ∧ 926≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 926 w x y z :=
  have h := hc 13 9 (by decide)
  absurd rfl (h.2.2 : 926≠5*13^2+9^2)
private theorem exists_927 (hpos : 0<927) (h4 : ¬4∣927) (hc : (∀ u v : ℕ, 0<u → 927≠u^2+v^2 ∧ 927≠2*u^2+v^2 ∧ 927≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 927 w x y z :=
  ⟨2, 19, 21, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2253, by norm_num⟩⟩⟩
private theorem exists_928 (hpos : 0<928) (h4 : ¬4∣928) (hc : (∀ u v : ℕ, 0<u → 928≠u^2+v^2 ∧ 928≠2*u^2+v^2 ∧ 928≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 928 w x y z :=
  absurd (by decide) h4
private theorem exists_929 (hpos : 0<929) (h4 : ¬4∣929) (hc : (∀ u v : ℕ, 0<u → 929≠u^2+v^2 ∧ 929≠2*u^2+v^2 ∧ 929≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 929 w x y z :=
  have h := hc 10 27 (by decide)
  absurd rfl (h.2.1 : 929≠2*10^2+27^2)
private theorem exists_930 (hpos : 0<930) (h4 : ¬4∣930) (hc : (∀ u v : ℕ, 0<u → 930≠u^2+v^2 ∧ 930≠2*u^2+v^2 ∧ 930≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 930 w x y z :=
  ⟨2, 6, 29, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1858, by norm_num⟩⟩⟩
private theorem exists_931 (hpos : 0<931) (h4 : ¬4∣931) (hc : (∀ u v : ℕ, 0<u → 931≠u^2+v^2 ∧ 931≠2*u^2+v^2 ∧ 931≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 931 w x y z :=
  have h := hc 21 7 (by decide)
  absurd rfl (h.2.1 : 931≠2*21^2+7^2)
private theorem exists_932 (hpos : 0<932) (h4 : ¬4∣932) (hc : (∀ u v : ℕ, 0<u → 932≠u^2+v^2 ∧ 932≠2*u^2+v^2 ∧ 932≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 932 w x y z :=
  absurd (by decide) h4
private theorem exists_933 (hpos : 0<933) (h4 : ¬4∣933) (hc : (∀ u v : ℕ, 0<u → 933≠u^2+v^2 ∧ 933≠2*u^2+v^2 ∧ 933≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 933 w x y z :=
  ⟨2, 12, 1, 28, by unfold P; exact ⟨by norm_num, by norm_num, ⟨356, by norm_num⟩⟩⟩
private theorem exists_934 (hpos : 0<934) (h4 : ¬4∣934) (hc : (∀ u v : ℕ, 0<u → 934≠u^2+v^2 ∧ 934≠2*u^2+v^2 ∧ 934≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 934 w x y z :=
  have h := hc 9 23 (by decide)
  absurd rfl (h.2.2 : 934≠5*9^2+23^2)
private theorem exists_935 (hpos : 0<935) (h4 : ¬4∣935) (hc : (∀ u v : ℕ, 0<u → 935≠u^2+v^2 ∧ 935≠2*u^2+v^2 ∧ 935≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 935 w x y z :=
  ⟨5, 27, 10, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1035, by norm_num⟩⟩⟩
private theorem exists_936 (hpos : 0<936) (h4 : ¬4∣936) (hc : (∀ u v : ℕ, 0<u → 936≠u^2+v^2 ∧ 936≠2*u^2+v^2 ∧ 936≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 936 w x y z :=
  absurd (by decide) h4
private theorem exists_937 (hpos : 0<937) (h4 : ¬4∣937) (hc : (∀ u v : ℕ, 0<u → 937≠u^2+v^2 ∧ 937≠2*u^2+v^2 ∧ 937≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 937 w x y z :=
  have h := hc 18 17 (by decide)
  absurd rfl (h.2.1 : 937≠2*18^2+17^2)
private theorem exists_938 (hpos : 0<938) (h4 : ¬4∣938) (hc : (∀ u v : ℕ, 0<u → 938≠u^2+v^2 ∧ 938≠2*u^2+v^2 ∧ 938≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 938 w x y z :=
  ⟨1, 0, 19, 24, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4080, by norm_num⟩⟩⟩
private theorem exists_939 (hpos : 0<939) (h4 : ¬4∣939) (hc : (∀ u v : ℕ, 0<u → 939≠u^2+v^2 ∧ 939≠2*u^2+v^2 ∧ 939≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 939 w x y z :=
  have h := hc 7 29 (by decide)
  absurd rfl (h.2.1 : 939≠2*7^2+29^2)
private theorem exists_940 (hpos : 0<940) (h4 : ¬4∣940) (hc : (∀ u v : ℕ, 0<u → 940≠u^2+v^2 ∧ 940≠2*u^2+v^2 ∧ 940≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 940 w x y z :=
  absurd (by decide) h4
private theorem exists_941 (hpos : 0<941) (h4 : ¬4∣941) (hc : (∀ u v : ℕ, 0<u → 941≠u^2+v^2 ∧ 941≠2*u^2+v^2 ∧ 941≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 941 w x y z :=
  have h := hc 10 29 (by decide)
  absurd rfl (h.1 : 941≠1*10^2+29^2)
private theorem exists_942 (hpos : 0<942) (h4 : ¬4∣942) (hc : (∀ u v : ℕ, 0<u → 942≠u^2+v^2 ∧ 942≠2*u^2+v^2 ∧ 942≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 942 w x y z :=
  ⟨1, 21, 20, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2021, by norm_num⟩⟩⟩
private theorem exists_943 (hpos : 0<943) (h4 : ¬4∣943) (hc : (∀ u v : ℕ, 0<u → 943≠u^2+v^2 ∧ 943≠2*u^2+v^2 ∧ 943≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 943 w x y z :=
  ⟨9, 15, 14, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2805, by norm_num⟩⟩⟩
private theorem exists_944 (hpos : 0<944) (h4 : ¬4∣944) (hc : (∀ u v : ℕ, 0<u → 944≠u^2+v^2 ∧ 944≠2*u^2+v^2 ∧ 944≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 944 w x y z :=
  absurd (by decide) h4
private theorem exists_945 (hpos : 0<945) (h4 : ¬4∣945) (hc : (∀ u v : ℕ, 0<u → 945≠u^2+v^2 ∧ 945≠2*u^2+v^2 ∧ 945≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 945 w x y z :=
  have h := hc 3 30 (by decide)
  absurd rfl (h.2.2 : 945≠5*3^2+30^2)
private theorem exists_946 (hpos : 0<946) (h4 : ¬4∣946) (hc : (∀ u v : ℕ, 0<u → 946≠u^2+v^2 ∧ 946≠2*u^2+v^2 ∧ 946≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 946 w x y z :=
  have h := hc 9 28 (by decide)
  absurd rfl (h.2.1 : 946≠2*9^2+28^2)
private theorem exists_947 (hpos : 0<947) (h4 : ¬4∣947) (hc : (∀ u v : ℕ, 0<u → 947≠u^2+v^2 ∧ 947≠2*u^2+v^2 ∧ 947≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 947 w x y z :=
  have h := hc 19 15 (by decide)
  absurd rfl (h.2.1 : 947≠2*19^2+15^2)
private theorem exists_948 (hpos : 0<948) (h4 : ¬4∣948) (hc : (∀ u v : ℕ, 0<u → 948≠u^2+v^2 ∧ 948≠2*u^2+v^2 ∧ 948≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 948 w x y z :=
  absurd (by decide) h4
private theorem exists_949 (hpos : 0<949) (h4 : ¬4∣949) (hc : (∀ u v : ℕ, 0<u → 949≠u^2+v^2 ∧ 949≠2*u^2+v^2 ∧ 949≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 949 w x y z :=
  have h := hc 7 30 (by decide)
  absurd rfl (h.1 : 949≠1*7^2+30^2)
private theorem exists_950 (hpos : 0<950) (h4 : ¬4∣950) (hc : (∀ u v : ℕ, 0<u → 950≠u^2+v^2 ∧ 950≠2*u^2+v^2 ∧ 950≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 950 w x y z :=
  have h := hc 5 30 (by decide)
  absurd rfl (h.2.1 : 950≠2*5^2+30^2)
private theorem exists_951 (hpos : 0<951) (h4 : ¬4∣951) (hc : (∀ u v : ℕ, 0<u → 951≠u^2+v^2 ∧ 951≠2*u^2+v^2 ∧ 951≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 951 w x y z :=
  ⟨2, 9, 29, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1423, by norm_num⟩⟩⟩
private theorem exists_952 (hpos : 0<952) (h4 : ¬4∣952) (hc : (∀ u v : ℕ, 0<u → 952≠u^2+v^2 ∧ 952≠2*u^2+v^2 ∧ 952≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 952 w x y z :=
  absurd (by decide) h4
private theorem exists_953 (hpos : 0<953) (h4 : ¬4∣953) (hc : (∀ u v : ℕ, 0<u → 953≠u^2+v^2 ∧ 953≠2*u^2+v^2 ∧ 953≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 953 w x y z :=
  have h := hc 13 28 (by decide)
  absurd rfl (h.1 : 953≠1*13^2+28^2)
private theorem exists_954 (hpos : 0<954) (h4 : ¬4∣954) (hc : (∀ u v : ℕ, 0<u → 954≠u^2+v^2 ∧ 954≠2*u^2+v^2 ∧ 954≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 954 w x y z :=
  have h := hc 15 27 (by decide)
  absurd rfl (h.1 : 954≠1*15^2+27^2)
private theorem exists_955 (hpos : 0<955) (h4 : ¬4∣955) (hc : (∀ u v : ℕ, 0<u → 955≠u^2+v^2 ∧ 955≠2*u^2+v^2 ∧ 955≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 955 w x y z :=
  ⟨7, 8, 1, 29, by unfold P; exact ⟨by norm_num, by norm_num, ⟨946, by norm_num⟩⟩⟩
private theorem exists_956 (hpos : 0<956) (h4 : ¬4∣956) (hc : (∀ u v : ℕ, 0<u → 956≠u^2+v^2 ∧ 956≠2*u^2+v^2 ∧ 956≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 956 w x y z :=
  absurd (by decide) h4
private theorem exists_957 (hpos : 0<957) (h4 : ¬4∣957) (hc : (∀ u v : ℕ, 0<u → 957≠u^2+v^2 ∧ 957≠2*u^2+v^2 ∧ 957≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 957 w x y z :=
  ⟨2, 24, 11, 16, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1688, by norm_num⟩⟩⟩
private theorem exists_958 (hpos : 0<958) (h4 : ¬4∣958) (hc : (∀ u v : ℕ, 0<u → 958≠u^2+v^2 ∧ 958≠2*u^2+v^2 ∧ 958≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 958 w x y z :=
  ⟨5, 28, 10, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨910, by norm_num⟩⟩⟩
private theorem exists_959 (hpos : 0<959) (h4 : ¬4∣959) (hc : (∀ u v : ℕ, 0<u → 959≠u^2+v^2 ∧ 959≠2*u^2+v^2 ∧ 959≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 959 w x y z :=
  ⟨1, 27, 2, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨303, by norm_num⟩⟩⟩
private theorem exists_960 (hpos : 0<960) (h4 : ¬4∣960) (hc : (∀ u v : ℕ, 0<u → 960≠u^2+v^2 ∧ 960≠2*u^2+v^2 ∧ 960≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 960 w x y z :=
  absurd (by decide) h4
private theorem exists_961 (hpos : 0<961) (h4 : ¬4∣961) (hc : (∀ u v : ℕ, 0<u → 961≠u^2+v^2 ∧ 961≠2*u^2+v^2 ∧ 961≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 961 w x y z :=
  have h := hc 31 0 (by decide)
  absurd rfl (h.1 : 961≠1*31^2+0^2)
private theorem exists_962 (hpos : 0<962) (h4 : ¬4∣962) (hc : (∀ u v : ℕ, 0<u → 962≠u^2+v^2 ∧ 962≠2*u^2+v^2 ∧ 962≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 962 w x y z :=
  have h := hc 1 31 (by decide)
  absurd rfl (h.1 : 962≠1*1^2+31^2)
private theorem exists_963 (hpos : 0<963) (h4 : ¬4∣963) (hc : (∀ u v : ℕ, 0<u → 963≠u^2+v^2 ∧ 963≠2*u^2+v^2 ∧ 963≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 963 w x y z :=
  have h := hc 1 31 (by decide)
  absurd rfl (h.2.1 : 963≠2*1^2+31^2)
private theorem exists_964 (hpos : 0<964) (h4 : ¬4∣964) (hc : (∀ u v : ℕ, 0<u → 964≠u^2+v^2 ∧ 964≠2*u^2+v^2 ∧ 964≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 964 w x y z :=
  absurd (by decide) h4
private theorem exists_965 (hpos : 0<965) (h4 : ¬4∣965) (hc : (∀ u v : ℕ, 0<u → 965≠u^2+v^2 ∧ 965≠2*u^2+v^2 ∧ 965≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 965 w x y z :=
  have h := hc 2 31 (by decide)
  absurd rfl (h.1 : 965≠1*2^2+31^2)
private theorem exists_966 (hpos : 0<966) (h4 : ¬4∣966) (hc : (∀ u v : ℕ, 0<u → 966≠u^2+v^2 ∧ 966≠2*u^2+v^2 ∧ 966≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 966 w x y z :=
  have h := hc 1 31 (by decide)
  absurd rfl (h.2.2 : 966≠5*1^2+31^2)
private theorem exists_967 (hpos : 0<967) (h4 : ¬4∣967) (hc : (∀ u v : ℕ, 0<u → 967≠u^2+v^2 ∧ 967≠2*u^2+v^2 ∧ 967≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 967 w x y z :=
  ⟨6, 21, 21, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1659, by norm_num⟩⟩⟩
private theorem exists_968 (hpos : 0<968) (h4 : ¬4∣968) (hc : (∀ u v : ℕ, 0<u → 968≠u^2+v^2 ∧ 968≠2*u^2+v^2 ∧ 968≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 968 w x y z :=
  absurd (by decide) h4
private theorem exists_969 (hpos : 0<969) (h4 : ¬4∣969) (hc : (∀ u v : ℕ, 0<u → 969≠u^2+v^2 ∧ 969≠2*u^2+v^2 ∧ 969≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 969 w x y z :=
  have h := hc 2 31 (by decide)
  absurd rfl (h.2.1 : 969≠2*2^2+31^2)
private theorem exists_970 (hpos : 0<970) (h4 : ¬4∣970) (hc : (∀ u v : ℕ, 0<u → 970≠u^2+v^2 ∧ 970≠2*u^2+v^2 ∧ 970≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 970 w x y z :=
  have h := hc 3 31 (by decide)
  absurd rfl (h.1 : 970≠1*3^2+31^2)
private theorem exists_971 (hpos : 0<971) (h4 : ¬4∣971) (hc : (∀ u v : ℕ, 0<u → 971≠u^2+v^2 ∧ 971≠2*u^2+v^2 ∧ 971≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 971 w x y z :=
  have h := hc 11 27 (by decide)
  absurd rfl (h.2.1 : 971≠2*11^2+27^2)
private theorem exists_972 (hpos : 0<972) (h4 : ¬4∣972) (hc : (∀ u v : ℕ, 0<u → 972≠u^2+v^2 ∧ 972≠2*u^2+v^2 ∧ 972≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 972 w x y z :=
  absurd (by decide) h4
private theorem exists_973 (hpos : 0<973) (h4 : ¬4∣973) (hc : (∀ u v : ℕ, 0<u → 973≠u^2+v^2 ∧ 973≠2*u^2+v^2 ∧ 973≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 973 w x y z :=
  ⟨1, 22, 2, 22, by unfold P; exact ⟨by norm_num, by norm_num, ⟨418, by norm_num⟩⟩⟩
private theorem exists_974 (hpos : 0<974) (h4 : ¬4∣974) (hc : (∀ u v : ℕ, 0<u → 974≠u^2+v^2 ∧ 974≠2*u^2+v^2 ∧ 974≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 974 w x y z :=
  have h := hc 7 27 (by decide)
  absurd rfl (h.2.2 : 974≠5*7^2+27^2)
private theorem exists_975 (hpos : 0<975) (h4 : ¬4∣975) (hc : (∀ u v : ℕ, 0<u → 975≠u^2+v^2 ∧ 975≠2*u^2+v^2 ∧ 975≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 975 w x y z :=
  ⟨3, 19, 22, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2363, by norm_num⟩⟩⟩
private theorem exists_976 (hpos : 0<976) (h4 : ¬4∣976) (hc : (∀ u v : ℕ, 0<u → 976≠u^2+v^2 ∧ 976≠2*u^2+v^2 ∧ 976≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 976 w x y z :=
  absurd (by decide) h4
private theorem exists_977 (hpos : 0<977) (h4 : ¬4∣977) (hc : (∀ u v : ℕ, 0<u → 977≠u^2+v^2 ∧ 977≠2*u^2+v^2 ∧ 977≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 977 w x y z :=
  have h := hc 4 31 (by decide)
  absurd rfl (h.1 : 977≠1*4^2+31^2)
private theorem exists_978 (hpos : 0<978) (h4 : ¬4∣978) (hc : (∀ u v : ℕ, 0<u → 978≠u^2+v^2 ∧ 978≠2*u^2+v^2 ∧ 978≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 978 w x y z :=
  have h := hc 17 20 (by decide)
  absurd rfl (h.2.1 : 978≠2*17^2+20^2)
private theorem exists_979 (hpos : 0<979) (h4 : ¬4∣979) (hc : (∀ u v : ℕ, 0<u → 979≠u^2+v^2 ∧ 979≠2*u^2+v^2 ∧ 979≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 979 w x y z :=
  have h := hc 3 31 (by decide)
  absurd rfl (h.2.1 : 979≠2*3^2+31^2)
private theorem exists_980 (hpos : 0<980) (h4 : ¬4∣980) (hc : (∀ u v : ℕ, 0<u → 980≠u^2+v^2 ∧ 980≠2*u^2+v^2 ∧ 980≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 980 w x y z :=
  absurd (by decide) h4
private theorem exists_981 (hpos : 0<981) (h4 : ¬4∣981) (hc : (∀ u v : ℕ, 0<u → 981≠u^2+v^2 ∧ 981≠2*u^2+v^2 ∧ 981≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 981 w x y z :=
  have h := hc 2 31 (by decide)
  absurd rfl (h.2.2 : 981≠5*2^2+31^2)
private theorem exists_982 (hpos : 0<982) (h4 : ¬4∣982) (hc : (∀ u v : ℕ, 0<u → 982≠u^2+v^2 ∧ 982≠2*u^2+v^2 ∧ 982≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 982 w x y z :=
  have h := hc 21 10 (by decide)
  absurd rfl (h.2.1 : 982≠2*21^2+10^2)
private theorem exists_983 (hpos : 0<983) (h4 : ¬4∣983) (hc : (∀ u v : ℕ, 0<u → 983≠u^2+v^2 ∧ 983≠2*u^2+v^2 ∧ 983≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 983 w x y z :=
  ⟨2, 31, 3, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨233, by norm_num⟩⟩⟩
private theorem exists_984 (hpos : 0<984) (h4 : ¬4∣984) (hc : (∀ u v : ℕ, 0<u → 984≠u^2+v^2 ∧ 984≠2*u^2+v^2 ∧ 984≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 984 w x y z :=
  absurd (by decide) h4
private theorem exists_985 (hpos : 0<985) (h4 : ¬4∣985) (hc : (∀ u v : ℕ, 0<u → 985≠u^2+v^2 ∧ 985≠2*u^2+v^2 ∧ 985≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 985 w x y z :=
  have h := hc 12 29 (by decide)
  absurd rfl (h.1 : 985≠1*12^2+29^2)
private theorem exists_986 (hpos : 0<986) (h4 : ¬4∣986) (hc : (∀ u v : ℕ, 0<u → 986≠u^2+v^2 ∧ 986≠2*u^2+v^2 ∧ 986≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 986 w x y z :=
  have h := hc 5 31 (by decide)
  absurd rfl (h.1 : 986≠1*5^2+31^2)
private theorem exists_987 (hpos : 0<987) (h4 : ¬4∣987) (hc : (∀ u v : ℕ, 0<u → 987≠u^2+v^2 ∧ 987≠2*u^2+v^2 ∧ 987≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 987 w x y z :=
  ⟨1, 0, 19, 25, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4250, by norm_num⟩⟩⟩
private theorem exists_988 (hpos : 0<988) (h4 : ¬4∣988) (hc : (∀ u v : ℕ, 0<u → 988≠u^2+v^2 ∧ 988≠2*u^2+v^2 ∧ 988≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 988 w x y z :=
  absurd (by decide) h4
private theorem exists_989 (hpos : 0<989) (h4 : ¬4∣989) (hc : (∀ u v : ℕ, 0<u → 989≠u^2+v^2 ∧ 989≠2*u^2+v^2 ∧ 989≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 989 w x y z :=
  have h := hc 13 12 (by decide)
  absurd rfl (h.2.2 : 989≠5*13^2+12^2)
private theorem exists_990 (hpos : 0<990) (h4 : ¬4∣990) (hc : (∀ u v : ℕ, 0<u → 990≠u^2+v^2 ∧ 990≠2*u^2+v^2 ∧ 990≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 990 w x y z :=
  ⟨2, 3, 31, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1129, by norm_num⟩⟩⟩
private theorem exists_991 (hpos : 0<991) (h4 : ¬4∣991) (hc : (∀ u v : ℕ, 0<u → 991≠u^2+v^2 ∧ 991≠2*u^2+v^2 ∧ 991≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 991 w x y z :=
  ⟨11, 25, 14, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1255, by norm_num⟩⟩⟩
private theorem exists_992 (hpos : 0<992) (h4 : ¬4∣992) (hc : (∀ u v : ℕ, 0<u → 992≠u^2+v^2 ∧ 992≠2*u^2+v^2 ∧ 992≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 992 w x y z :=
  absurd (by decide) h4
private theorem exists_993 (hpos : 0<993) (h4 : ¬4∣993) (hc : (∀ u v : ℕ, 0<u → 993≠u^2+v^2 ∧ 993≠2*u^2+v^2 ∧ 993≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 993 w x y z :=
  have h := hc 4 31 (by decide)
  absurd rfl (h.2.1 : 993≠2*4^2+31^2)
private theorem exists_994 (hpos : 0<994) (h4 : ¬4∣994) (hc : (∀ u v : ℕ, 0<u → 994≠u^2+v^2 ∧ 994≠2*u^2+v^2 ∧ 994≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 994 w x y z :=
  ⟨2, 2, 5, 31, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1414, by norm_num⟩⟩⟩
private theorem exists_995 (hpos : 0<995) (h4 : ¬4∣995) (hc : (∀ u v : ℕ, 0<u → 995≠u^2+v^2 ∧ 995≠2*u^2+v^2 ∧ 995≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 995 w x y z :=
  ⟨9, 28, 3, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨618, by norm_num⟩⟩⟩
private theorem exists_996 (hpos : 0<996) (h4 : ¬4∣996) (hc : (∀ u v : ℕ, 0<u → 996≠u^2+v^2 ∧ 996≠2*u^2+v^2 ∧ 996≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 996 w x y z :=
  absurd (by decide) h4
private theorem exists_997 (hpos : 0<997) (h4 : ¬4∣997) (hc : (∀ u v : ℕ, 0<u → 997≠u^2+v^2 ∧ 997≠2*u^2+v^2 ∧ 997≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 997 w x y z :=
  have h := hc 6 31 (by decide)
  absurd rfl (h.1 : 997≠1*6^2+31^2)
private theorem exists_998 (hpos : 0<998) (h4 : ¬4∣998) (hc : (∀ u v : ℕ, 0<u → 998≠u^2+v^2 ∧ 998≠2*u^2+v^2 ∧ 998≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 998 w x y z :=
  have h := hc 7 30 (by decide)
  absurd rfl (h.2.1 : 998≠2*7^2+30^2)
private theorem exists_999 (hpos : 0<999) (h4 : ¬4∣999) (hc : (∀ u v : ℕ, 0<u → 999≠u^2+v^2 ∧ 999≠2*u^2+v^2 ∧ 999≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 999 w x y z :=
  ⟨3, 27, 6, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨909, by norm_num⟩⟩⟩
private theorem exists_1000 (hpos : 0<1000) (h4 : ¬4∣1000) (hc : (∀ u v : ℕ, 0<u → 1000≠u^2+v^2 ∧ 1000≠2*u^2+v^2 ∧ 1000≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1000 w x y z :=
  absurd (by decide) h4
private theorem exists_1001 (hpos : 0<1001) (h4 : ¬4∣1001) (hc : (∀ u v : ℕ, 0<u → 1001≠u^2+v^2 ∧ 1001≠2*u^2+v^2 ∧ 1001≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1001 w x y z :=
  ⟨2, 24, 14, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2028, by norm_num⟩⟩⟩
private theorem exists_1002 (hpos : 0<1002) (h4 : ¬4∣1002) (hc : (∀ u v : ℕ, 0<u → 1002≠u^2+v^2 ∧ 1002≠2*u^2+v^2 ∧ 1002≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1002 w x y z :=
  ⟨2, 13, 27, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2541, by norm_num⟩⟩⟩
private theorem exists_1003 (hpos : 0<1003) (h4 : ¬4∣1003) (hc : (∀ u v : ℕ, 0<u → 1003≠u^2+v^2 ∧ 1003≠2*u^2+v^2 ∧ 1003≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1003 w x y z :=
  have h := hc 9 29 (by decide)
  absurd rfl (h.2.1 : 1003≠2*9^2+29^2)
private theorem exists_1004 (hpos : 0<1004) (h4 : ¬4∣1004) (hc : (∀ u v : ℕ, 0<u → 1004≠u^2+v^2 ∧ 1004≠2*u^2+v^2 ∧ 1004≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1004 w x y z :=
  absurd (by decide) h4
private theorem exists_1005 (hpos : 0<1005) (h4 : ¬4∣1005) (hc : (∀ u v : ℕ, 0<u → 1005≠u^2+v^2 ∧ 1005≠2*u^2+v^2 ∧ 1005≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1005 w x y z :=
  have h := hc 11 20 (by decide)
  absurd rfl (h.2.2 : 1005≠5*11^2+20^2)
private theorem exists_1006 (hpos : 0<1006) (h4 : ¬4∣1006) (hc : (∀ u v : ℕ, 0<u → 1006≠u^2+v^2 ∧ 1006≠2*u^2+v^2 ∧ 1006≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1006 w x y z :=
  have h := hc 3 31 (by decide)
  absurd rfl (h.2.2 : 1006≠5*3^2+31^2)
private theorem exists_1007 (hpos : 0<1007) (h4 : ¬4∣1007) (hc : (∀ u v : ℕ, 0<u → 1007≠u^2+v^2 ∧ 1007≠2*u^2+v^2 ∧ 1007≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1007 w x y z :=
  ⟨5, 21, 10, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1995, by norm_num⟩⟩⟩
private theorem exists_1008 (hpos : 0<1008) (h4 : ¬4∣1008) (hc : (∀ u v : ℕ, 0<u → 1008≠u^2+v^2 ∧ 1008≠2*u^2+v^2 ∧ 1008≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1008 w x y z :=
  absurd (by decide) h4
private theorem exists_1009 (hpos : 0<1009) (h4 : ¬4∣1009) (hc : (∀ u v : ℕ, 0<u → 1009≠u^2+v^2 ∧ 1009≠2*u^2+v^2 ∧ 1009≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1009 w x y z :=
  have h := hc 12 17 (by decide)
  absurd rfl (h.2.2 : 1009≠5*12^2+17^2)
private theorem exists_1010 (hpos : 0<1010) (h4 : ¬4∣1010) (hc : (∀ u v : ℕ, 0<u → 1010≠u^2+v^2 ∧ 1010≠2*u^2+v^2 ∧ 1010≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1010 w x y z :=
  have h := hc 7 31 (by decide)
  absurd rfl (h.1 : 1010≠1*7^2+31^2)
private theorem exists_1011 (hpos : 0<1011) (h4 : ¬4∣1011) (hc : (∀ u v : ℕ, 0<u → 1011≠u^2+v^2 ∧ 1011≠2*u^2+v^2 ∧ 1011≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1011 w x y z :=
  have h := hc 5 31 (by decide)
  absurd rfl (h.2.1 : 1011≠2*5^2+31^2)
private theorem exists_1012 (hpos : 0<1012) (h4 : ¬4∣1012) (hc : (∀ u v : ℕ, 0<u → 1012≠u^2+v^2 ∧ 1012≠2*u^2+v^2 ∧ 1012≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1012 w x y z :=
  absurd (by decide) h4
private theorem exists_1013 (hpos : 0<1013) (h4 : ¬4∣1013) (hc : (∀ u v : ℕ, 0<u → 1013≠u^2+v^2 ∧ 1013≠2*u^2+v^2 ∧ 1013≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1013 w x y z :=
  have h := hc 22 23 (by decide)
  absurd rfl (h.1 : 1013≠1*22^2+23^2)
private theorem exists_1014 (hpos : 0<1014) (h4 : ¬4∣1014) (hc : (∀ u v : ℕ, 0<u → 1014≠u^2+v^2 ∧ 1014≠2*u^2+v^2 ∧ 1014≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1014 w x y z :=
  have h := hc 13 26 (by decide)
  absurd rfl (h.2.1 : 1014≠2*13^2+26^2)
private theorem exists_1015 (hpos : 0<1015) (h4 : ¬4∣1015) (hc : (∀ u v : ℕ, 0<u → 1015≠u^2+v^2 ∧ 1015≠2*u^2+v^2 ∧ 1015≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1015 w x y z :=
  ⟨2, 19, 17, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2983, by norm_num⟩⟩⟩
private theorem exists_1016 (hpos : 0<1016) (h4 : ¬4∣1016) (hc : (∀ u v : ℕ, 0<u → 1016≠u^2+v^2 ∧ 1016≠2*u^2+v^2 ∧ 1016≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1016 w x y z :=
  absurd (by decide) h4
private theorem exists_1017 (hpos : 0<1017) (h4 : ¬4∣1017) (hc : (∀ u v : ℕ, 0<u → 1017≠u^2+v^2 ∧ 1017≠2*u^2+v^2 ∧ 1017≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1017 w x y z :=
  have h := hc 12 27 (by decide)
  absurd rfl (h.2.1 : 1017≠2*12^2+27^2)
private theorem exists_1018 (hpos : 0<1018) (h4 : ¬4∣1018) (hc : (∀ u v : ℕ, 0<u → 1018≠u^2+v^2 ∧ 1018≠2*u^2+v^2 ∧ 1018≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1018 w x y z :=
  have h := hc 17 27 (by decide)
  absurd rfl (h.1 : 1018≠1*17^2+27^2)
private theorem exists_1019 (hpos : 0<1019) (h4 : ¬4∣1019) (hc : (∀ u v : ℕ, 0<u → 1019≠u^2+v^2 ∧ 1019≠2*u^2+v^2 ∧ 1019≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1019 w x y z :=
  have h := hc 17 21 (by decide)
  absurd rfl (h.2.1 : 1019≠2*17^2+21^2)
private theorem exists_1020 (hpos : 0<1020) (h4 : ¬4∣1020) (hc : (∀ u v : ℕ, 0<u → 1020≠u^2+v^2 ∧ 1020≠2*u^2+v^2 ∧ 1020≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1020 w x y z :=
  absurd (by decide) h4
private theorem exists_1021 (hpos : 0<1021) (h4 : ¬4∣1021) (hc : (∀ u v : ℕ, 0<u → 1021≠u^2+v^2 ∧ 1021≠2*u^2+v^2 ∧ 1021≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1021 w x y z :=
  have h := hc 6 29 (by decide)
  absurd rfl (h.2.2 : 1021≠5*6^2+29^2)
private theorem exists_1022 (hpos : 0<1022) (h4 : ¬4∣1022) (hc : (∀ u v : ℕ, 0<u → 1022≠u^2+v^2 ∧ 1022≠2*u^2+v^2 ∧ 1022≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1022 w x y z :=
  ⟨1, 27, 16, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1293, by norm_num⟩⟩⟩
private theorem exists_1023 (hpos : 0<1023) (h4 : ¬4∣1023) (hc : (∀ u v : ℕ, 0<u → 1023≠u^2+v^2 ∧ 1023≠2*u^2+v^2 ∧ 1023≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1023 w x y z :=
  ⟨1, 27, 2, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨337, by norm_num⟩⟩⟩
private theorem exists_1024 (hpos : 0<1024) (h4 : ¬4∣1024) (hc : (∀ u v : ℕ, 0<u → 1024≠u^2+v^2 ∧ 1024≠2*u^2+v^2 ∧ 1024≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1024 w x y z :=
  absurd (by decide) h4
private theorem exists_1025 (hpos : 0<1025) (h4 : ¬4∣1025) (hc : (∀ u v : ℕ, 0<u → 1025≠u^2+v^2 ∧ 1025≠2*u^2+v^2 ∧ 1025≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1025 w x y z :=
  have h := hc 1 32 (by decide)
  absurd rfl (h.1 : 1025≠1*1^2+32^2)
private theorem exists_1026 (hpos : 0<1026) (h4 : ¬4∣1026) (hc : (∀ u v : ℕ, 0<u → 1026≠u^2+v^2 ∧ 1026≠2*u^2+v^2 ∧ 1026≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1026 w x y z :=
  have h := hc 1 32 (by decide)
  absurd rfl (h.2.1 : 1026≠2*1^2+32^2)
private theorem exists_1027 (hpos : 0<1027) (h4 : ¬4∣1027) (hc : (∀ u v : ℕ, 0<u → 1027≠u^2+v^2 ∧ 1027≠2*u^2+v^2 ∧ 1027≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1027 w x y z :=
  ⟨1, 24, 3, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨594, by norm_num⟩⟩⟩
private theorem exists_1028 (hpos : 0<1028) (h4 : ¬4∣1028) (hc : (∀ u v : ℕ, 0<u → 1028≠u^2+v^2 ∧ 1028≠2*u^2+v^2 ∧ 1028≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1028 w x y z :=
  absurd (by decide) h4
private theorem exists_1029 (hpos : 0<1029) (h4 : ¬4∣1029) (hc : (∀ u v : ℕ, 0<u → 1029≠u^2+v^2 ∧ 1029≠2*u^2+v^2 ∧ 1029≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1029 w x y z :=
  have h := hc 1 32 (by decide)
  absurd rfl (h.2.2 : 1029≠5*1^2+32^2)
private theorem exists_1030 (hpos : 0<1030) (h4 : ¬4∣1030) (hc : (∀ u v : ℕ, 0<u → 1030≠u^2+v^2 ∧ 1030≠2*u^2+v^2 ∧ 1030≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1030 w x y z :=
  have h := hc 9 25 (by decide)
  absurd rfl (h.2.2 : 1030≠5*9^2+25^2)
private theorem exists_1031 (hpos : 0<1031) (h4 : ¬4∣1031) (hc : (∀ u v : ℕ, 0<u → 1031≠u^2+v^2 ∧ 1031≠2*u^2+v^2 ∧ 1031≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1031 w x y z :=
  ⟨9, 1, 18, 25, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4149, by norm_num⟩⟩⟩
private theorem exists_1032 (hpos : 0<1032) (h4 : ¬4∣1032) (hc : (∀ u v : ℕ, 0<u → 1032≠u^2+v^2 ∧ 1032≠2*u^2+v^2 ∧ 1032≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1032 w x y z :=
  absurd (by decide) h4
private theorem exists_1033 (hpos : 0<1033) (h4 : ¬4∣1033) (hc : (∀ u v : ℕ, 0<u → 1033≠u^2+v^2 ∧ 1033≠2*u^2+v^2 ∧ 1033≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1033 w x y z :=
  have h := hc 3 32 (by decide)
  absurd rfl (h.1 : 1033≠1*3^2+32^2)
private theorem exists_1034 (hpos : 0<1034) (h4 : ¬4∣1034) (hc : (∀ u v : ℕ, 0<u → 1034≠u^2+v^2 ∧ 1034≠2*u^2+v^2 ∧ 1034≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1034 w x y z :=
  ⟨1, 4, 24, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4514, by norm_num⟩⟩⟩
private theorem exists_1035 (hpos : 0<1035) (h4 : ¬4∣1035) (hc : (∀ u v : ℕ, 0<u → 1035≠u^2+v^2 ∧ 1035≠2*u^2+v^2 ∧ 1035≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1035 w x y z :=
  ⟨1, 12, 23, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3958, by norm_num⟩⟩⟩
private theorem exists_1036 (hpos : 0<1036) (h4 : ¬4∣1036) (hc : (∀ u v : ℕ, 0<u → 1036≠u^2+v^2 ∧ 1036≠2*u^2+v^2 ∧ 1036≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1036 w x y z :=
  absurd (by decide) h4
private theorem exists_1037 (hpos : 0<1037) (h4 : ¬4∣1037) (hc : (∀ u v : ℕ, 0<u → 1037≠u^2+v^2 ∧ 1037≠2*u^2+v^2 ∧ 1037≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1037 w x y z :=
  have h := hc 14 29 (by decide)
  absurd rfl (h.1 : 1037≠1*14^2+29^2)
private theorem exists_1038 (hpos : 0<1038) (h4 : ¬4∣1038) (hc : (∀ u v : ℕ, 0<u → 1038≠u^2+v^2 ∧ 1038≠2*u^2+v^2 ∧ 1038≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1038 w x y z :=
  ⟨1, 0, 19, 26, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4420, by norm_num⟩⟩⟩
private theorem exists_1039 (hpos : 0<1039) (h4 : ¬4∣1039) (hc : (∀ u v : ℕ, 0<u → 1039≠u^2+v^2 ∧ 1039≠2*u^2+v^2 ∧ 1039≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1039 w x y z :=
  ⟨1, 19, 26, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1129, by norm_num⟩⟩⟩
private theorem exists_1040 (hpos : 0<1040) (h4 : ¬4∣1040) (hc : (∀ u v : ℕ, 0<u → 1040≠u^2+v^2 ∧ 1040≠2*u^2+v^2 ∧ 1040≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1040 w x y z :=
  absurd (by decide) h4
private theorem exists_1041 (hpos : 0<1041) (h4 : ¬4∣1041) (hc : (∀ u v : ℕ, 0<u → 1041≠u^2+v^2 ∧ 1041≠2*u^2+v^2 ∧ 1041≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1041 w x y z :=
  have h := hc 4 31 (by decide)
  absurd rfl (h.2.2 : 1041≠5*4^2+31^2)
private theorem exists_1042 (hpos : 0<1042) (h4 : ¬4∣1042) (hc : (∀ u v : ℕ, 0<u → 1042≠u^2+v^2 ∧ 1042≠2*u^2+v^2 ∧ 1042≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1042 w x y z :=
  have h := hc 3 32 (by decide)
  absurd rfl (h.2.1 : 1042≠2*3^2+32^2)
private theorem exists_1043 (hpos : 0<1043) (h4 : ¬4∣1043) (hc : (∀ u v : ℕ, 0<u → 1043≠u^2+v^2 ∧ 1043≠2*u^2+v^2 ∧ 1043≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1043 w x y z :=
  ⟨13, 28, 9, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨734, by norm_num⟩⟩⟩
private theorem exists_1044 (hpos : 0<1044) (h4 : ¬4∣1044) (hc : (∀ u v : ℕ, 0<u → 1044≠u^2+v^2 ∧ 1044≠2*u^2+v^2 ∧ 1044≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1044 w x y z :=
  absurd (by decide) h4
private theorem exists_1045 (hpos : 0<1045) (h4 : ¬4∣1045) (hc : (∀ u v : ℕ, 0<u → 1045≠u^2+v^2 ∧ 1045≠2*u^2+v^2 ∧ 1045≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1045 w x y z :=
  ⟨2, 20, 4, 25, by unfold P; exact ⟨by norm_num, by norm_num, ⟨940, by norm_num⟩⟩⟩
private theorem exists_1046 (hpos : 0<1046) (h4 : ¬4∣1046) (hc : (∀ u v : ℕ, 0<u → 1046≠u^2+v^2 ∧ 1046≠2*u^2+v^2 ∧ 1046≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1046 w x y z :=
  have h := hc 11 21 (by decide)
  absurd rfl (h.2.2 : 1046≠5*11^2+21^2)
private theorem exists_1047 (hpos : 0<1047) (h4 : ¬4∣1047) (hc : (∀ u v : ℕ, 0<u → 1047≠u^2+v^2 ∧ 1047≠2*u^2+v^2 ∧ 1047≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1047 w x y z :=
  ⟨1, 21, 22, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2399, by norm_num⟩⟩⟩
private theorem exists_1048 (hpos : 0<1048) (h4 : ¬4∣1048) (hc : (∀ u v : ℕ, 0<u → 1048≠u^2+v^2 ∧ 1048≠2*u^2+v^2 ∧ 1048≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1048 w x y z :=
  absurd (by decide) h4
private theorem exists_1049 (hpos : 0<1049) (h4 : ¬4∣1049) (hc : (∀ u v : ℕ, 0<u → 1049≠u^2+v^2 ∧ 1049≠2*u^2+v^2 ∧ 1049≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1049 w x y z :=
  have h := hc 5 32 (by decide)
  absurd rfl (h.1 : 1049≠1*5^2+32^2)
private theorem exists_1050 (hpos : 0<1050) (h4 : ¬4∣1050) (hc : (∀ u v : ℕ, 0<u → 1050≠u^2+v^2 ∧ 1050≠2*u^2+v^2 ∧ 1050≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1050 w x y z :=
  ⟨2, 26, 19, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1218, by norm_num⟩⟩⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_901 h0 h1 h2
  · exact exists_902 h0 h1 h2
  · exact exists_903 h0 h1 h2
  · exact exists_904 h0 h1 h2
  · exact exists_905 h0 h1 h2
  · exact exists_906 h0 h1 h2
  · exact exists_907 h0 h1 h2
  · exact exists_908 h0 h1 h2
  · exact exists_909 h0 h1 h2
  · exact exists_910 h0 h1 h2
  · exact exists_911 h0 h1 h2
  · exact exists_912 h0 h1 h2
  · exact exists_913 h0 h1 h2
  · exact exists_914 h0 h1 h2
  · exact exists_915 h0 h1 h2
  · exact exists_916 h0 h1 h2
  · exact exists_917 h0 h1 h2
  · exact exists_918 h0 h1 h2
  · exact exists_919 h0 h1 h2
  · exact exists_920 h0 h1 h2
  · exact exists_921 h0 h1 h2
  · exact exists_922 h0 h1 h2
  · exact exists_923 h0 h1 h2
  · exact exists_924 h0 h1 h2
  · exact exists_925 h0 h1 h2
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_926 h0 h1 h2
  · exact exists_927 h0 h1 h2
  · exact exists_928 h0 h1 h2
  · exact exists_929 h0 h1 h2
  · exact exists_930 h0 h1 h2
  · exact exists_931 h0 h1 h2
  · exact exists_932 h0 h1 h2
  · exact exists_933 h0 h1 h2
  · exact exists_934 h0 h1 h2
  · exact exists_935 h0 h1 h2
  · exact exists_936 h0 h1 h2
  · exact exists_937 h0 h1 h2
  · exact exists_938 h0 h1 h2
  · exact exists_939 h0 h1 h2
  · exact exists_940 h0 h1 h2
  · exact exists_941 h0 h1 h2
  · exact exists_942 h0 h1 h2
  · exact exists_943 h0 h1 h2
  · exact exists_944 h0 h1 h2
  · exact exists_945 h0 h1 h2
  · exact exists_946 h0 h1 h2
  · exact exists_947 h0 h1 h2
  · exact exists_948 h0 h1 h2
  · exact exists_949 h0 h1 h2
  · exact exists_950 h0 h1 h2
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_951 h0 h1 h2
  · exact exists_952 h0 h1 h2
  · exact exists_953 h0 h1 h2
  · exact exists_954 h0 h1 h2
  · exact exists_955 h0 h1 h2
  · exact exists_956 h0 h1 h2
  · exact exists_957 h0 h1 h2
  · exact exists_958 h0 h1 h2
  · exact exists_959 h0 h1 h2
  · exact exists_960 h0 h1 h2
  · exact exists_961 h0 h1 h2
  · exact exists_962 h0 h1 h2
  · exact exists_963 h0 h1 h2
  · exact exists_964 h0 h1 h2
  · exact exists_965 h0 h1 h2
  · exact exists_966 h0 h1 h2
  · exact exists_967 h0 h1 h2
  · exact exists_968 h0 h1 h2
  · exact exists_969 h0 h1 h2
  · exact exists_970 h0 h1 h2
  · exact exists_971 h0 h1 h2
  · exact exists_972 h0 h1 h2
  · exact exists_973 h0 h1 h2
  · exact exists_974 h0 h1 h2
  · exact exists_975 h0 h1 h2
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_976 h0 h1 h2
  · exact exists_977 h0 h1 h2
  · exact exists_978 h0 h1 h2
  · exact exists_979 h0 h1 h2
  · exact exists_980 h0 h1 h2
  · exact exists_981 h0 h1 h2
  · exact exists_982 h0 h1 h2
  · exact exists_983 h0 h1 h2
  · exact exists_984 h0 h1 h2
  · exact exists_985 h0 h1 h2
  · exact exists_986 h0 h1 h2
  · exact exists_987 h0 h1 h2
  · exact exists_988 h0 h1 h2
  · exact exists_989 h0 h1 h2
  · exact exists_990 h0 h1 h2
  · exact exists_991 h0 h1 h2
  · exact exists_992 h0 h1 h2
  · exact exists_993 h0 h1 h2
  · exact exists_994 h0 h1 h2
  · exact exists_995 h0 h1 h2
  · exact exists_996 h0 h1 h2
  · exact exists_997 h0 h1 h2
  · exact exists_998 h0 h1 h2
  · exact exists_999 h0 h1 h2
  · exact exists_1000 h0 h1 h2
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_1001 h0 h1 h2
  · exact exists_1002 h0 h1 h2
  · exact exists_1003 h0 h1 h2
  · exact exists_1004 h0 h1 h2
  · exact exists_1005 h0 h1 h2
  · exact exists_1006 h0 h1 h2
  · exact exists_1007 h0 h1 h2
  · exact exists_1008 h0 h1 h2
  · exact exists_1009 h0 h1 h2
  · exact exists_1010 h0 h1 h2
  · exact exists_1011 h0 h1 h2
  · exact exists_1012 h0 h1 h2
  · exact exists_1013 h0 h1 h2
  · exact exists_1014 h0 h1 h2
  · exact exists_1015 h0 h1 h2
  · exact exists_1016 h0 h1 h2
  · exact exists_1017 h0 h1 h2
  · exact exists_1018 h0 h1 h2
  · exact exists_1019 h0 h1 h2
  · exact exists_1020 h0 h1 h2
  · exact exists_1021 h0 h1 h2
  · exact exists_1022 h0 h1 h2
  · exact exists_1023 h0 h1 h2
  · exact exists_1024 h0 h1 h2
  · exact exists_1025 h0 h1 h2
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_1026 h0 h1 h2
  · exact exists_1027 h0 h1 h2
  · exact exists_1028 h0 h1 h2
  · exact exists_1029 h0 h1 h2
  · exact exists_1030 h0 h1 h2
  · exact exists_1031 h0 h1 h2
  · exact exists_1032 h0 h1 h2
  · exact exists_1033 h0 h1 h2
  · exact exists_1034 h0 h1 h2
  · exact exists_1035 h0 h1 h2
  · exact exists_1036 h0 h1 h2
  · exact exists_1037 h0 h1 h2
  · exact exists_1038 h0 h1 h2
  · exact exists_1039 h0 h1 h2
  · exact exists_1040 h0 h1 h2
  · exact exists_1041 h0 h1 h2
  · exact exists_1042 h0 h1 h2
  · exact exists_1043 h0 h1 h2
  · exact exists_1044 h0 h1 h2
  · exact exists_1045 h0 h1 h2
  · exact exists_1046 h0 h1 h2
  · exact exists_1047 h0 h1 h2
  · exact exists_1048 h0 h1 h2
  · exact exists_1049 h0 h1 h2
  · exact exists_1050 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0 h1 h2
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0 h1 h2
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0 h1 h2
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1 h2
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1 h2
  exact block_1026_1050 n h1026 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 1050 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
