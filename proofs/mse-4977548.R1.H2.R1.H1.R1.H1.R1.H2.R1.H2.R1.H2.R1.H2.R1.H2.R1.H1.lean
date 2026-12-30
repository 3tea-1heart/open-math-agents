import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

def F : Nat := 7193025062137078890644881613115701376954374091642866077816070009074713004369341502971732149281096431193923277372751433821597086444229598334729063843343877252340444556488998379464636510650623038798360573362596453403006653813986056967391088838919208157168428545678568241737356658368984349071770414019470392662926562905865274845810793597267640195714782572536359567049124085068051609171293633105444417361285409712675061752232489987951680000

def isPr (x : Nat) : Bool := Nat.blt 1010 x && Nat.blt x 1022121 && Nat.beq (Nat.gcd x F) 1

def plist : List Nat := [1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467]

def okP (k p : Nat) : Bool :=
  isPr p && isPr ((2 * k + 1 + p) / 2) && Nat.beq (2 * ((2 * k + 1 + p) / 2)) (2 * k + 1 + p)

def okK (k : Nat) : Bool := plist.any (okP k)

def allOk (lo : Nat) : Nat → Bool := fun c => Nat.rec true (fun i acc => acc && okK (lo + i)) c

theorem dvd_foldl_lcm : ∀ (l : List Nat) (acc : Nat),
    acc ∣ l.foldl Nat.lcm acc ∧ ∀ m ∈ l, m ∣ l.foldl Nat.lcm acc
  | [], acc => ⟨dvd_rfl, fun m hm => by simp at hm⟩
  | a :: t, acc => by
    obtain ⟨h1, h2⟩ := dvd_foldl_lcm t (Nat.lcm acc a)
    rw [List.foldl_cons]
    refine ⟨(Nat.dvd_lcm_left acc a).trans h1, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (Nat.dvd_lcm_right acc m).trans h1
    · exact h2 m hm

theorem allOk_sound (lo : Nat) : ∀ c : Nat, allOk lo c = true → ∀ i, i < c → okK (lo + i) = true := by
  intro c
  induction c with
  | zero => intro _ i hi; omega
  | succ c ih =>
    intro h i hi
    have h' : (allOk lo c && okK (lo + c)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.1 i hi
    · rw [hi]; exact h'.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk0 :
    (F = (List.range' 1 1010).foldl Nat.lcm 1) ∧
    (allOk 403001 1000 = true) ∧
    (allOk 407001 1000 = true) ∧
    (allOk 411001 1000 = true) ∧
    (allOk 415001 1000 = true) ∧
    (allOk 419001 1000 = true) ∧
    (allOk 423001 1000 = true) ∧
    (allOk 427001 1000 = true) ∧
    (allOk 431001 1000 = true) ∧
    (allOk 435001 1000 = true) ∧
    (allOk 439001 1000 = true) ∧
    (allOk 443001 1000 = true) ∧
    (allOk 447001 1000 = true) ∧
    (allOk 451001 1000 = true) ∧
    (allOk 455001 1000 = true) ∧
    (allOk 459001 1000 = true) ∧
    (allOk 463001 1000 = true) ∧
    (allOk 467001 1000 = true) ∧
    (allOk 471001 1000 = true) ∧
    (allOk 475001 1000 = true) ∧
    (allOk 479001 1000 = true) ∧
    (allOk 483001 1000 = true) ∧
    (allOk 487001 1000 = true) ∧
    (allOk 491001 1000 = true) ∧
    (allOk 495001 1000 = true) ∧
    (allOk 499001 1000 = true) ∧
    (allOk 503001 1000 = true) ∧
    (allOk 507001 1000 = true) ∧
    (allOk 511001 1000 = true) ∧
    (allOk 515001 1000 = true) ∧
    (allOk 519001 1000 = true) ∧
    (allOk 523001 1000 = true) ∧
    (allOk 527001 1000 = true) ∧
    (allOk 531001 1000 = true) ∧
    (allOk 535001 1000 = true) ∧
    (allOk 539001 1000 = true) ∧
    (allOk 543001 1000 = true) ∧
    (allOk 547001 1000 = true) ∧
    (allOk 551001 1000 = true) ∧
    (allOk 555001 1000 = true) ∧
    (allOk 559001 1000 = true) ∧
    (allOk 563001 1000 = true) ∧
    (allOk 567001 1000 = true) ∧
    (allOk 571001 1000 = true) ∧
    (allOk 575001 1000 = true) ∧
    (allOk 579001 1000 = true) ∧
    (allOk 583001 1000 = true) ∧
    (allOk 587001 1000 = true) ∧
    (allOk 591001 1000 = true) ∧
    (allOk 595001 1000 = true) ∧
    (allOk 599001 1000 = true) ∧
    (allOk 603001 1000 = true) ∧
    (allOk 607001 1000 = true) ∧
    (allOk 611001 1000 = true) ∧
    (allOk 615001 1000 = true) ∧
    (allOk 619001 1000 = true) ∧
    (allOk 623001 1000 = true) ∧
    (allOk 627001 1000 = true) ∧
    (allOk 631001 1000 = true) ∧
    (allOk 635001 1000 = true) ∧
    (allOk 639001 1000 = true) ∧
    (allOk 643001 1000 = true) ∧
    (allOk 647001 1000 = true) ∧
    (allOk 651001 1000 = true) ∧
    (allOk 655001 1000 = true) ∧
    (allOk 659001 1000 = true) ∧
    (allOk 663001 1000 = true) ∧
    (allOk 667001 1000 = true) ∧
    (allOk 671001 1000 = true) ∧
    (allOk 675001 1000 = true) ∧
    (allOk 679001 1000 = true) ∧
    (allOk 683001 1000 = true) ∧
    (allOk 687001 1000 = true) ∧
    (allOk 691001 1000 = true) ∧
    (allOk 695001 1000 = true) ∧
    (allOk 699001 1000 = true) ∧
    (allOk 703001 1000 = true) ∧
    (allOk 707001 1000 = true) ∧
    (allOk 711001 1000 = true) ∧
    (allOk 715001 1000 = true) ∧
    (allOk 719001 1000 = true) ∧
    (allOk 723001 1000 = true) ∧
    (allOk 727001 1000 = true) ∧
    (allOk 731001 1000 = true) ∧
    (allOk 735001 1000 = true) ∧
    (allOk 739001 1000 = true) ∧
    (allOk 743001 1000 = true) ∧
    (allOk 747001 1000 = true) ∧
    (allOk 751001 1000 = true) ∧
    (allOk 755001 1000 = true) ∧
    (allOk 759001 1000 = true) ∧
    (allOk 763001 1000 = true) ∧
    (allOk 767001 1000 = true) ∧
    (allOk 771001 1000 = true) ∧
    (allOk 775001 1000 = true) ∧
    (allOk 779001 1000 = true) ∧
    (allOk 783001 1000 = true) ∧
    (allOk 787001 1000 = true) ∧
    (allOk 791001 1000 = true) ∧
    (allOk 795001 1000 = true) ∧
    (allOk 799001 1000 = true) ∧
    (allOk 803001 1000 = true) ∧
    (allOk 807001 1000 = true) ∧
    (allOk 811001 1000 = true) ∧
    (allOk 815001 1000 = true) ∧
    (allOk 819001 1000 = true) ∧
    (allOk 823001 1000 = true) ∧
    (allOk 827001 1000 = true) ∧
    (allOk 831001 1000 = true) ∧
    (allOk 835001 1000 = true) ∧
    (allOk 839001 1000 = true) ∧
    (allOk 843001 1000 = true) ∧
    (allOk 847001 1000 = true) ∧
    (allOk 851001 1000 = true) ∧
    (allOk 855001 1000 = true) ∧
    (allOk 859001 1000 = true) ∧
    (allOk 863001 1000 = true) ∧
    (allOk 867001 1000 = true) ∧
    (allOk 871001 1000 = true) ∧
    (allOk 875001 1000 = true) ∧
    (allOk 879001 1000 = true) ∧
    (allOk 883001 1000 = true) ∧
    (allOk 887001 1000 = true) ∧
    (allOk 891001 1000 = true) ∧
    (allOk 895001 1000 = true) ∧
    (allOk 899001 1000 = true) ∧
    (allOk 903001 1000 = true) ∧
    (allOk 907001 1000 = true) ∧
    (allOk 911001 1000 = true) ∧
    (allOk 915001 1000 = true) ∧
    (allOk 919001 1000 = true) ∧
    (allOk 923001 1000 = true) ∧
    (allOk 927001 1000 = true) ∧
    (allOk 931001 1000 = true) ∧
    (allOk 935001 1000 = true) ∧
    (allOk 939001 1000 = true) ∧
    (allOk 943001 1000 = true) ∧
    (allOk 947001 1000 = true) ∧
    (allOk 951001 1000 = true) ∧
    (allOk 955001 1000 = true) ∧
    (allOk 959001 1000 = true) ∧
    (allOk 963001 1000 = true) ∧
    (allOk 967001 1000 = true) ∧
    (allOk 971001 1000 = true) ∧
    (allOk 975001 1000 = true) ∧
    (allOk 979001 1000 = true) ∧
    (allOk 983001 1000 = true) ∧
    (allOk 987001 1000 = true) ∧
    (allOk 991001 1000 = true) ∧
    (allOk 995001 1000 = true) ∧
    (allOk 999001 1000 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk1 :
    (allOk 400001 1000 = true) ∧
    (allOk 404001 1000 = true) ∧
    (allOk 408001 1000 = true) ∧
    (allOk 412001 1000 = true) ∧
    (allOk 416001 1000 = true) ∧
    (allOk 420001 1000 = true) ∧
    (allOk 424001 1000 = true) ∧
    (allOk 428001 1000 = true) ∧
    (allOk 432001 1000 = true) ∧
    (allOk 436001 1000 = true) ∧
    (allOk 440001 1000 = true) ∧
    (allOk 444001 1000 = true) ∧
    (allOk 448001 1000 = true) ∧
    (allOk 452001 1000 = true) ∧
    (allOk 456001 1000 = true) ∧
    (allOk 460001 1000 = true) ∧
    (allOk 464001 1000 = true) ∧
    (allOk 468001 1000 = true) ∧
    (allOk 472001 1000 = true) ∧
    (allOk 476001 1000 = true) ∧
    (allOk 480001 1000 = true) ∧
    (allOk 484001 1000 = true) ∧
    (allOk 488001 1000 = true) ∧
    (allOk 492001 1000 = true) ∧
    (allOk 496001 1000 = true) ∧
    (allOk 500001 1000 = true) ∧
    (allOk 504001 1000 = true) ∧
    (allOk 508001 1000 = true) ∧
    (allOk 512001 1000 = true) ∧
    (allOk 516001 1000 = true) ∧
    (allOk 520001 1000 = true) ∧
    (allOk 524001 1000 = true) ∧
    (allOk 528001 1000 = true) ∧
    (allOk 532001 1000 = true) ∧
    (allOk 536001 1000 = true) ∧
    (allOk 540001 1000 = true) ∧
    (allOk 544001 1000 = true) ∧
    (allOk 548001 1000 = true) ∧
    (allOk 552001 1000 = true) ∧
    (allOk 556001 1000 = true) ∧
    (allOk 560001 1000 = true) ∧
    (allOk 564001 1000 = true) ∧
    (allOk 568001 1000 = true) ∧
    (allOk 572001 1000 = true) ∧
    (allOk 576001 1000 = true) ∧
    (allOk 580001 1000 = true) ∧
    (allOk 584001 1000 = true) ∧
    (allOk 588001 1000 = true) ∧
    (allOk 592001 1000 = true) ∧
    (allOk 596001 1000 = true) ∧
    (allOk 600001 1000 = true) ∧
    (allOk 604001 1000 = true) ∧
    (allOk 608001 1000 = true) ∧
    (allOk 612001 1000 = true) ∧
    (allOk 616001 1000 = true) ∧
    (allOk 620001 1000 = true) ∧
    (allOk 624001 1000 = true) ∧
    (allOk 628001 1000 = true) ∧
    (allOk 632001 1000 = true) ∧
    (allOk 636001 1000 = true) ∧
    (allOk 640001 1000 = true) ∧
    (allOk 644001 1000 = true) ∧
    (allOk 648001 1000 = true) ∧
    (allOk 652001 1000 = true) ∧
    (allOk 656001 1000 = true) ∧
    (allOk 660001 1000 = true) ∧
    (allOk 664001 1000 = true) ∧
    (allOk 668001 1000 = true) ∧
    (allOk 672001 1000 = true) ∧
    (allOk 676001 1000 = true) ∧
    (allOk 680001 1000 = true) ∧
    (allOk 684001 1000 = true) ∧
    (allOk 688001 1000 = true) ∧
    (allOk 692001 1000 = true) ∧
    (allOk 696001 1000 = true) ∧
    (allOk 700001 1000 = true) ∧
    (allOk 704001 1000 = true) ∧
    (allOk 708001 1000 = true) ∧
    (allOk 712001 1000 = true) ∧
    (allOk 716001 1000 = true) ∧
    (allOk 720001 1000 = true) ∧
    (allOk 724001 1000 = true) ∧
    (allOk 728001 1000 = true) ∧
    (allOk 732001 1000 = true) ∧
    (allOk 736001 1000 = true) ∧
    (allOk 740001 1000 = true) ∧
    (allOk 744001 1000 = true) ∧
    (allOk 748001 1000 = true) ∧
    (allOk 752001 1000 = true) ∧
    (allOk 756001 1000 = true) ∧
    (allOk 760001 1000 = true) ∧
    (allOk 764001 1000 = true) ∧
    (allOk 768001 1000 = true) ∧
    (allOk 772001 1000 = true) ∧
    (allOk 776001 1000 = true) ∧
    (allOk 780001 1000 = true) ∧
    (allOk 784001 1000 = true) ∧
    (allOk 788001 1000 = true) ∧
    (allOk 792001 1000 = true) ∧
    (allOk 796001 1000 = true) ∧
    (allOk 800001 1000 = true) ∧
    (allOk 804001 1000 = true) ∧
    (allOk 808001 1000 = true) ∧
    (allOk 812001 1000 = true) ∧
    (allOk 816001 1000 = true) ∧
    (allOk 820001 1000 = true) ∧
    (allOk 824001 1000 = true) ∧
    (allOk 828001 1000 = true) ∧
    (allOk 832001 1000 = true) ∧
    (allOk 836001 1000 = true) ∧
    (allOk 840001 1000 = true) ∧
    (allOk 844001 1000 = true) ∧
    (allOk 848001 1000 = true) ∧
    (allOk 852001 1000 = true) ∧
    (allOk 856001 1000 = true) ∧
    (allOk 860001 1000 = true) ∧
    (allOk 864001 1000 = true) ∧
    (allOk 868001 1000 = true) ∧
    (allOk 872001 1000 = true) ∧
    (allOk 876001 1000 = true) ∧
    (allOk 880001 1000 = true) ∧
    (allOk 884001 1000 = true) ∧
    (allOk 888001 1000 = true) ∧
    (allOk 892001 1000 = true) ∧
    (allOk 896001 1000 = true) ∧
    (allOk 900001 1000 = true) ∧
    (allOk 904001 1000 = true) ∧
    (allOk 908001 1000 = true) ∧
    (allOk 912001 1000 = true) ∧
    (allOk 916001 1000 = true) ∧
    (allOk 920001 1000 = true) ∧
    (allOk 924001 1000 = true) ∧
    (allOk 928001 1000 = true) ∧
    (allOk 932001 1000 = true) ∧
    (allOk 936001 1000 = true) ∧
    (allOk 940001 1000 = true) ∧
    (allOk 944001 1000 = true) ∧
    (allOk 948001 1000 = true) ∧
    (allOk 952001 1000 = true) ∧
    (allOk 956001 1000 = true) ∧
    (allOk 960001 1000 = true) ∧
    (allOk 964001 1000 = true) ∧
    (allOk 968001 1000 = true) ∧
    (allOk 972001 1000 = true) ∧
    (allOk 976001 1000 = true) ∧
    (allOk 980001 1000 = true) ∧
    (allOk 984001 1000 = true) ∧
    (allOk 988001 1000 = true) ∧
    (allOk 992001 1000 = true) ∧
    (allOk 996001 1000 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk2 :
    (allOk 401001 1000 = true) ∧
    (allOk 405001 1000 = true) ∧
    (allOk 409001 1000 = true) ∧
    (allOk 413001 1000 = true) ∧
    (allOk 417001 1000 = true) ∧
    (allOk 421001 1000 = true) ∧
    (allOk 425001 1000 = true) ∧
    (allOk 429001 1000 = true) ∧
    (allOk 433001 1000 = true) ∧
    (allOk 437001 1000 = true) ∧
    (allOk 441001 1000 = true) ∧
    (allOk 445001 1000 = true) ∧
    (allOk 449001 1000 = true) ∧
    (allOk 453001 1000 = true) ∧
    (allOk 457001 1000 = true) ∧
    (allOk 461001 1000 = true) ∧
    (allOk 465001 1000 = true) ∧
    (allOk 469001 1000 = true) ∧
    (allOk 473001 1000 = true) ∧
    (allOk 477001 1000 = true) ∧
    (allOk 481001 1000 = true) ∧
    (allOk 485001 1000 = true) ∧
    (allOk 489001 1000 = true) ∧
    (allOk 493001 1000 = true) ∧
    (allOk 497001 1000 = true) ∧
    (allOk 501001 1000 = true) ∧
    (allOk 505001 1000 = true) ∧
    (allOk 509001 1000 = true) ∧
    (allOk 513001 1000 = true) ∧
    (allOk 517001 1000 = true) ∧
    (allOk 521001 1000 = true) ∧
    (allOk 525001 1000 = true) ∧
    (allOk 529001 1000 = true) ∧
    (allOk 533001 1000 = true) ∧
    (allOk 537001 1000 = true) ∧
    (allOk 541001 1000 = true) ∧
    (allOk 545001 1000 = true) ∧
    (allOk 549001 1000 = true) ∧
    (allOk 553001 1000 = true) ∧
    (allOk 557001 1000 = true) ∧
    (allOk 561001 1000 = true) ∧
    (allOk 565001 1000 = true) ∧
    (allOk 569001 1000 = true) ∧
    (allOk 573001 1000 = true) ∧
    (allOk 577001 1000 = true) ∧
    (allOk 581001 1000 = true) ∧
    (allOk 585001 1000 = true) ∧
    (allOk 589001 1000 = true) ∧
    (allOk 593001 1000 = true) ∧
    (allOk 597001 1000 = true) ∧
    (allOk 601001 1000 = true) ∧
    (allOk 605001 1000 = true) ∧
    (allOk 609001 1000 = true) ∧
    (allOk 613001 1000 = true) ∧
    (allOk 617001 1000 = true) ∧
    (allOk 621001 1000 = true) ∧
    (allOk 625001 1000 = true) ∧
    (allOk 629001 1000 = true) ∧
    (allOk 633001 1000 = true) ∧
    (allOk 637001 1000 = true) ∧
    (allOk 641001 1000 = true) ∧
    (allOk 645001 1000 = true) ∧
    (allOk 649001 1000 = true) ∧
    (allOk 653001 1000 = true) ∧
    (allOk 657001 1000 = true) ∧
    (allOk 661001 1000 = true) ∧
    (allOk 665001 1000 = true) ∧
    (allOk 669001 1000 = true) ∧
    (allOk 673001 1000 = true) ∧
    (allOk 677001 1000 = true) ∧
    (allOk 681001 1000 = true) ∧
    (allOk 685001 1000 = true) ∧
    (allOk 689001 1000 = true) ∧
    (allOk 693001 1000 = true) ∧
    (allOk 697001 1000 = true) ∧
    (allOk 701001 1000 = true) ∧
    (allOk 705001 1000 = true) ∧
    (allOk 709001 1000 = true) ∧
    (allOk 713001 1000 = true) ∧
    (allOk 717001 1000 = true) ∧
    (allOk 721001 1000 = true) ∧
    (allOk 725001 1000 = true) ∧
    (allOk 729001 1000 = true) ∧
    (allOk 733001 1000 = true) ∧
    (allOk 737001 1000 = true) ∧
    (allOk 741001 1000 = true) ∧
    (allOk 745001 1000 = true) ∧
    (allOk 749001 1000 = true) ∧
    (allOk 753001 1000 = true) ∧
    (allOk 757001 1000 = true) ∧
    (allOk 761001 1000 = true) ∧
    (allOk 765001 1000 = true) ∧
    (allOk 769001 1000 = true) ∧
    (allOk 773001 1000 = true) ∧
    (allOk 777001 1000 = true) ∧
    (allOk 781001 1000 = true) ∧
    (allOk 785001 1000 = true) ∧
    (allOk 789001 1000 = true) ∧
    (allOk 793001 1000 = true) ∧
    (allOk 797001 1000 = true) ∧
    (allOk 801001 1000 = true) ∧
    (allOk 805001 1000 = true) ∧
    (allOk 809001 1000 = true) ∧
    (allOk 813001 1000 = true) ∧
    (allOk 817001 1000 = true) ∧
    (allOk 821001 1000 = true) ∧
    (allOk 825001 1000 = true) ∧
    (allOk 829001 1000 = true) ∧
    (allOk 833001 1000 = true) ∧
    (allOk 837001 1000 = true) ∧
    (allOk 841001 1000 = true) ∧
    (allOk 845001 1000 = true) ∧
    (allOk 849001 1000 = true) ∧
    (allOk 853001 1000 = true) ∧
    (allOk 857001 1000 = true) ∧
    (allOk 861001 1000 = true) ∧
    (allOk 865001 1000 = true) ∧
    (allOk 869001 1000 = true) ∧
    (allOk 873001 1000 = true) ∧
    (allOk 877001 1000 = true) ∧
    (allOk 881001 1000 = true) ∧
    (allOk 885001 1000 = true) ∧
    (allOk 889001 1000 = true) ∧
    (allOk 893001 1000 = true) ∧
    (allOk 897001 1000 = true) ∧
    (allOk 901001 1000 = true) ∧
    (allOk 905001 1000 = true) ∧
    (allOk 909001 1000 = true) ∧
    (allOk 913001 1000 = true) ∧
    (allOk 917001 1000 = true) ∧
    (allOk 921001 1000 = true) ∧
    (allOk 925001 1000 = true) ∧
    (allOk 929001 1000 = true) ∧
    (allOk 933001 1000 = true) ∧
    (allOk 937001 1000 = true) ∧
    (allOk 941001 1000 = true) ∧
    (allOk 945001 1000 = true) ∧
    (allOk 949001 1000 = true) ∧
    (allOk 953001 1000 = true) ∧
    (allOk 957001 1000 = true) ∧
    (allOk 961001 1000 = true) ∧
    (allOk 965001 1000 = true) ∧
    (allOk 969001 1000 = true) ∧
    (allOk 973001 1000 = true) ∧
    (allOk 977001 1000 = true) ∧
    (allOk 981001 1000 = true) ∧
    (allOk 985001 1000 = true) ∧
    (allOk 989001 1000 = true) ∧
    (allOk 993001 1000 = true) ∧
    (allOk 997001 1000 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk3 :
    (allOk 402001 1000 = true) ∧
    (allOk 406001 1000 = true) ∧
    (allOk 410001 1000 = true) ∧
    (allOk 414001 1000 = true) ∧
    (allOk 418001 1000 = true) ∧
    (allOk 422001 1000 = true) ∧
    (allOk 426001 1000 = true) ∧
    (allOk 430001 1000 = true) ∧
    (allOk 434001 1000 = true) ∧
    (allOk 438001 1000 = true) ∧
    (allOk 442001 1000 = true) ∧
    (allOk 446001 1000 = true) ∧
    (allOk 450001 1000 = true) ∧
    (allOk 454001 1000 = true) ∧
    (allOk 458001 1000 = true) ∧
    (allOk 462001 1000 = true) ∧
    (allOk 466001 1000 = true) ∧
    (allOk 470001 1000 = true) ∧
    (allOk 474001 1000 = true) ∧
    (allOk 478001 1000 = true) ∧
    (allOk 482001 1000 = true) ∧
    (allOk 486001 1000 = true) ∧
    (allOk 490001 1000 = true) ∧
    (allOk 494001 1000 = true) ∧
    (allOk 498001 1000 = true) ∧
    (allOk 502001 1000 = true) ∧
    (allOk 506001 1000 = true) ∧
    (allOk 510001 1000 = true) ∧
    (allOk 514001 1000 = true) ∧
    (allOk 518001 1000 = true) ∧
    (allOk 522001 1000 = true) ∧
    (allOk 526001 1000 = true) ∧
    (allOk 530001 1000 = true) ∧
    (allOk 534001 1000 = true) ∧
    (allOk 538001 1000 = true) ∧
    (allOk 542001 1000 = true) ∧
    (allOk 546001 1000 = true) ∧
    (allOk 550001 1000 = true) ∧
    (allOk 554001 1000 = true) ∧
    (allOk 558001 1000 = true) ∧
    (allOk 562001 1000 = true) ∧
    (allOk 566001 1000 = true) ∧
    (allOk 570001 1000 = true) ∧
    (allOk 574001 1000 = true) ∧
    (allOk 578001 1000 = true) ∧
    (allOk 582001 1000 = true) ∧
    (allOk 586001 1000 = true) ∧
    (allOk 590001 1000 = true) ∧
    (allOk 594001 1000 = true) ∧
    (allOk 598001 1000 = true) ∧
    (allOk 602001 1000 = true) ∧
    (allOk 606001 1000 = true) ∧
    (allOk 610001 1000 = true) ∧
    (allOk 614001 1000 = true) ∧
    (allOk 618001 1000 = true) ∧
    (allOk 622001 1000 = true) ∧
    (allOk 626001 1000 = true) ∧
    (allOk 630001 1000 = true) ∧
    (allOk 634001 1000 = true) ∧
    (allOk 638001 1000 = true) ∧
    (allOk 642001 1000 = true) ∧
    (allOk 646001 1000 = true) ∧
    (allOk 650001 1000 = true) ∧
    (allOk 654001 1000 = true) ∧
    (allOk 658001 1000 = true) ∧
    (allOk 662001 1000 = true) ∧
    (allOk 666001 1000 = true) ∧
    (allOk 670001 1000 = true) ∧
    (allOk 674001 1000 = true) ∧
    (allOk 678001 1000 = true) ∧
    (allOk 682001 1000 = true) ∧
    (allOk 686001 1000 = true) ∧
    (allOk 690001 1000 = true) ∧
    (allOk 694001 1000 = true) ∧
    (allOk 698001 1000 = true) ∧
    (allOk 702001 1000 = true) ∧
    (allOk 706001 1000 = true) ∧
    (allOk 710001 1000 = true) ∧
    (allOk 714001 1000 = true) ∧
    (allOk 718001 1000 = true) ∧
    (allOk 722001 1000 = true) ∧
    (allOk 726001 1000 = true) ∧
    (allOk 730001 1000 = true) ∧
    (allOk 734001 1000 = true) ∧
    (allOk 738001 1000 = true) ∧
    (allOk 742001 1000 = true) ∧
    (allOk 746001 1000 = true) ∧
    (allOk 750001 1000 = true) ∧
    (allOk 754001 1000 = true) ∧
    (allOk 758001 1000 = true) ∧
    (allOk 762001 1000 = true) ∧
    (allOk 766001 1000 = true) ∧
    (allOk 770001 1000 = true) ∧
    (allOk 774001 1000 = true) ∧
    (allOk 778001 1000 = true) ∧
    (allOk 782001 1000 = true) ∧
    (allOk 786001 1000 = true) ∧
    (allOk 790001 1000 = true) ∧
    (allOk 794001 1000 = true) ∧
    (allOk 798001 1000 = true) ∧
    (allOk 802001 1000 = true) ∧
    (allOk 806001 1000 = true) ∧
    (allOk 810001 1000 = true) ∧
    (allOk 814001 1000 = true) ∧
    (allOk 818001 1000 = true) ∧
    (allOk 822001 1000 = true) ∧
    (allOk 826001 1000 = true) ∧
    (allOk 830001 1000 = true) ∧
    (allOk 834001 1000 = true) ∧
    (allOk 838001 1000 = true) ∧
    (allOk 842001 1000 = true) ∧
    (allOk 846001 1000 = true) ∧
    (allOk 850001 1000 = true) ∧
    (allOk 854001 1000 = true) ∧
    (allOk 858001 1000 = true) ∧
    (allOk 862001 1000 = true) ∧
    (allOk 866001 1000 = true) ∧
    (allOk 870001 1000 = true) ∧
    (allOk 874001 1000 = true) ∧
    (allOk 878001 1000 = true) ∧
    (allOk 882001 1000 = true) ∧
    (allOk 886001 1000 = true) ∧
    (allOk 890001 1000 = true) ∧
    (allOk 894001 1000 = true) ∧
    (allOk 898001 1000 = true) ∧
    (allOk 902001 1000 = true) ∧
    (allOk 906001 1000 = true) ∧
    (allOk 910001 1000 = true) ∧
    (allOk 914001 1000 = true) ∧
    (allOk 918001 1000 = true) ∧
    (allOk 922001 1000 = true) ∧
    (allOk 926001 1000 = true) ∧
    (allOk 930001 1000 = true) ∧
    (allOk 934001 1000 = true) ∧
    (allOk 938001 1000 = true) ∧
    (allOk 942001 1000 = true) ∧
    (allOk 946001 1000 = true) ∧
    (allOk 950001 1000 = true) ∧
    (allOk 954001 1000 = true) ∧
    (allOk 958001 1000 = true) ∧
    (allOk 962001 1000 = true) ∧
    (allOk 966001 1000 = true) ∧
    (allOk 970001 1000 = true) ∧
    (allOk 974001 1000 = true) ∧
    (allOk 978001 1000 = true) ∧
    (allOk 982001 1000 = true) ∧
    (allOk 986001 1000 = true) ∧
    (allOk 990001 1000 = true) ∧
    (allOk 994001 1000 = true) ∧
    (allOk 998001 1000 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

theorem F_eq : F = (List.range' 1 1010).foldl Nat.lcm 1 := grpChk0.1
theorem shard0 : allOk 400001 1000 = true := grpChk1.1
theorem shard1 : allOk 401001 1000 = true := grpChk2.1
theorem shard2 : allOk 402001 1000 = true := grpChk3.1
theorem shard3 : allOk 403001 1000 = true := grpChk0.2.1
theorem shard4 : allOk 404001 1000 = true := grpChk1.2.1
theorem shard5 : allOk 405001 1000 = true := grpChk2.2.1
theorem shard6 : allOk 406001 1000 = true := grpChk3.2.1
theorem shard7 : allOk 407001 1000 = true := grpChk0.2.2.1
theorem shard8 : allOk 408001 1000 = true := grpChk1.2.2.1
theorem shard9 : allOk 409001 1000 = true := grpChk2.2.2.1
theorem shard10 : allOk 410001 1000 = true := grpChk3.2.2.1
theorem shard11 : allOk 411001 1000 = true := grpChk0.2.2.2.1
theorem shard12 : allOk 412001 1000 = true := grpChk1.2.2.2.1
theorem shard13 : allOk 413001 1000 = true := grpChk2.2.2.2.1
theorem shard14 : allOk 414001 1000 = true := grpChk3.2.2.2.1
theorem shard15 : allOk 415001 1000 = true := grpChk0.2.2.2.2.1
theorem shard16 : allOk 416001 1000 = true := grpChk1.2.2.2.2.1
theorem shard17 : allOk 417001 1000 = true := grpChk2.2.2.2.2.1
theorem shard18 : allOk 418001 1000 = true := grpChk3.2.2.2.2.1
theorem shard19 : allOk 419001 1000 = true := grpChk0.2.2.2.2.2.1
theorem shard20 : allOk 420001 1000 = true := grpChk1.2.2.2.2.2.1
theorem shard21 : allOk 421001 1000 = true := grpChk2.2.2.2.2.2.1
theorem shard22 : allOk 422001 1000 = true := grpChk3.2.2.2.2.2.1
theorem shard23 : allOk 423001 1000 = true := grpChk0.2.2.2.2.2.2.1
theorem shard24 : allOk 424001 1000 = true := grpChk1.2.2.2.2.2.2.1
theorem shard25 : allOk 425001 1000 = true := grpChk2.2.2.2.2.2.2.1
theorem shard26 : allOk 426001 1000 = true := grpChk3.2.2.2.2.2.2.1
theorem shard27 : allOk 427001 1000 = true := grpChk0.2.2.2.2.2.2.2.1
theorem shard28 : allOk 428001 1000 = true := grpChk1.2.2.2.2.2.2.2.1
theorem shard29 : allOk 429001 1000 = true := grpChk2.2.2.2.2.2.2.2.1
theorem shard30 : allOk 430001 1000 = true := grpChk3.2.2.2.2.2.2.2.1
theorem shard31 : allOk 431001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.1
theorem shard32 : allOk 432001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.1
theorem shard33 : allOk 433001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.1
theorem shard34 : allOk 434001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.1
theorem shard35 : allOk 435001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.1
theorem shard36 : allOk 436001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.1
theorem shard37 : allOk 437001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.1
theorem shard38 : allOk 438001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.1
theorem shard39 : allOk 439001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.1
theorem shard40 : allOk 440001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.1
theorem shard41 : allOk 441001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.1
theorem shard42 : allOk 442001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.1
theorem shard43 : allOk 443001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard44 : allOk 444001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard45 : allOk 445001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard46 : allOk 446001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard47 : allOk 447001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard48 : allOk 448001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard49 : allOk 449001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard50 : allOk 450001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard51 : allOk 451001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard52 : allOk 452001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard53 : allOk 453001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard54 : allOk 454001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard55 : allOk 455001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard56 : allOk 456001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard57 : allOk 457001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard58 : allOk 458001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard59 : allOk 459001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard60 : allOk 460001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard61 : allOk 461001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard62 : allOk 462001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard63 : allOk 463001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard64 : allOk 464001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard65 : allOk 465001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard66 : allOk 466001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard67 : allOk 467001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard68 : allOk 468001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard69 : allOk 469001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard70 : allOk 470001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard71 : allOk 471001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard72 : allOk 472001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard73 : allOk 473001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard74 : allOk 474001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard75 : allOk 475001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard76 : allOk 476001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard77 : allOk 477001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard78 : allOk 478001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard79 : allOk 479001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard80 : allOk 480001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard81 : allOk 481001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard82 : allOk 482001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard83 : allOk 483001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard84 : allOk 484001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard85 : allOk 485001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard86 : allOk 486001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard87 : allOk 487001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard88 : allOk 488001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard89 : allOk 489001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard90 : allOk 490001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard91 : allOk 491001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard92 : allOk 492001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard93 : allOk 493001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard94 : allOk 494001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard95 : allOk 495001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard96 : allOk 496001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard97 : allOk 497001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard98 : allOk 498001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard99 : allOk 499001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard100 : allOk 500001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard101 : allOk 501001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard102 : allOk 502001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard103 : allOk 503001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard104 : allOk 504001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard105 : allOk 505001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard106 : allOk 506001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard107 : allOk 507001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard108 : allOk 508001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard109 : allOk 509001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard110 : allOk 510001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard111 : allOk 511001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard112 : allOk 512001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard113 : allOk 513001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard114 : allOk 514001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard115 : allOk 515001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard116 : allOk 516001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard117 : allOk 517001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard118 : allOk 518001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard119 : allOk 519001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard120 : allOk 520001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard121 : allOk 521001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard122 : allOk 522001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard123 : allOk 523001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard124 : allOk 524001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard125 : allOk 525001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard126 : allOk 526001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard127 : allOk 527001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard128 : allOk 528001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard129 : allOk 529001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard130 : allOk 530001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard131 : allOk 531001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard132 : allOk 532001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard133 : allOk 533001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard134 : allOk 534001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard135 : allOk 535001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard136 : allOk 536001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard137 : allOk 537001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard138 : allOk 538001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard139 : allOk 539001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard140 : allOk 540001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard141 : allOk 541001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard142 : allOk 542001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard143 : allOk 543001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard144 : allOk 544001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard145 : allOk 545001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard146 : allOk 546001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard147 : allOk 547001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard148 : allOk 548001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard149 : allOk 549001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard150 : allOk 550001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard151 : allOk 551001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard152 : allOk 552001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard153 : allOk 553001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard154 : allOk 554001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard155 : allOk 555001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard156 : allOk 556001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard157 : allOk 557001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard158 : allOk 558001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard159 : allOk 559001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard160 : allOk 560001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard161 : allOk 561001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard162 : allOk 562001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard163 : allOk 563001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard164 : allOk 564001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard165 : allOk 565001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard166 : allOk 566001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard167 : allOk 567001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard168 : allOk 568001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard169 : allOk 569001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard170 : allOk 570001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard171 : allOk 571001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard172 : allOk 572001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard173 : allOk 573001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard174 : allOk 574001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard175 : allOk 575001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard176 : allOk 576001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard177 : allOk 577001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard178 : allOk 578001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard179 : allOk 579001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard180 : allOk 580001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard181 : allOk 581001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard182 : allOk 582001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard183 : allOk 583001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard184 : allOk 584001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard185 : allOk 585001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard186 : allOk 586001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard187 : allOk 587001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard188 : allOk 588001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard189 : allOk 589001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard190 : allOk 590001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard191 : allOk 591001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard192 : allOk 592001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard193 : allOk 593001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard194 : allOk 594001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard195 : allOk 595001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard196 : allOk 596001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard197 : allOk 597001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard198 : allOk 598001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard199 : allOk 599001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard200 : allOk 600001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard201 : allOk 601001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard202 : allOk 602001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard203 : allOk 603001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard204 : allOk 604001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard205 : allOk 605001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard206 : allOk 606001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard207 : allOk 607001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard208 : allOk 608001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard209 : allOk 609001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard210 : allOk 610001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard211 : allOk 611001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard212 : allOk 612001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard213 : allOk 613001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard214 : allOk 614001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard215 : allOk 615001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard216 : allOk 616001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard217 : allOk 617001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard218 : allOk 618001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard219 : allOk 619001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard220 : allOk 620001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard221 : allOk 621001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard222 : allOk 622001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard223 : allOk 623001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard224 : allOk 624001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard225 : allOk 625001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard226 : allOk 626001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard227 : allOk 627001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard228 : allOk 628001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard229 : allOk 629001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard230 : allOk 630001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard231 : allOk 631001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard232 : allOk 632001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard233 : allOk 633001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard234 : allOk 634001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard235 : allOk 635001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard236 : allOk 636001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard237 : allOk 637001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard238 : allOk 638001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard239 : allOk 639001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard240 : allOk 640001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard241 : allOk 641001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard242 : allOk 642001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard243 : allOk 643001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard244 : allOk 644001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard245 : allOk 645001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard246 : allOk 646001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard247 : allOk 647001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard248 : allOk 648001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard249 : allOk 649001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard250 : allOk 650001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard251 : allOk 651001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard252 : allOk 652001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard253 : allOk 653001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard254 : allOk 654001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard255 : allOk 655001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard256 : allOk 656001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard257 : allOk 657001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard258 : allOk 658001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard259 : allOk 659001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard260 : allOk 660001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard261 : allOk 661001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard262 : allOk 662001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard263 : allOk 663001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard264 : allOk 664001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard265 : allOk 665001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard266 : allOk 666001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard267 : allOk 667001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard268 : allOk 668001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard269 : allOk 669001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard270 : allOk 670001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard271 : allOk 671001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard272 : allOk 672001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard273 : allOk 673001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard274 : allOk 674001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard275 : allOk 675001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard276 : allOk 676001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard277 : allOk 677001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard278 : allOk 678001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard279 : allOk 679001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard280 : allOk 680001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard281 : allOk 681001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard282 : allOk 682001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard283 : allOk 683001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard284 : allOk 684001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard285 : allOk 685001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard286 : allOk 686001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard287 : allOk 687001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard288 : allOk 688001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard289 : allOk 689001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard290 : allOk 690001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard291 : allOk 691001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard292 : allOk 692001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard293 : allOk 693001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard294 : allOk 694001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard295 : allOk 695001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard296 : allOk 696001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard297 : allOk 697001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard298 : allOk 698001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard299 : allOk 699001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard300 : allOk 700001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard301 : allOk 701001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard302 : allOk 702001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard303 : allOk 703001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard304 : allOk 704001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard305 : allOk 705001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard306 : allOk 706001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard307 : allOk 707001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard308 : allOk 708001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard309 : allOk 709001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard310 : allOk 710001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard311 : allOk 711001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard312 : allOk 712001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard313 : allOk 713001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard314 : allOk 714001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard315 : allOk 715001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard316 : allOk 716001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard317 : allOk 717001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard318 : allOk 718001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard319 : allOk 719001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard320 : allOk 720001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard321 : allOk 721001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard322 : allOk 722001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard323 : allOk 723001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard324 : allOk 724001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard325 : allOk 725001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard326 : allOk 726001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard327 : allOk 727001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard328 : allOk 728001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard329 : allOk 729001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard330 : allOk 730001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard331 : allOk 731001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard332 : allOk 732001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard333 : allOk 733001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard334 : allOk 734001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard335 : allOk 735001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard336 : allOk 736001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard337 : allOk 737001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard338 : allOk 738001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard339 : allOk 739001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard340 : allOk 740001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard341 : allOk 741001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard342 : allOk 742001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard343 : allOk 743001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard344 : allOk 744001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard345 : allOk 745001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard346 : allOk 746001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard347 : allOk 747001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard348 : allOk 748001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard349 : allOk 749001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard350 : allOk 750001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard351 : allOk 751001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard352 : allOk 752001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard353 : allOk 753001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard354 : allOk 754001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard355 : allOk 755001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard356 : allOk 756001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard357 : allOk 757001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard358 : allOk 758001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard359 : allOk 759001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard360 : allOk 760001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard361 : allOk 761001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard362 : allOk 762001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard363 : allOk 763001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard364 : allOk 764001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard365 : allOk 765001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard366 : allOk 766001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard367 : allOk 767001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard368 : allOk 768001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard369 : allOk 769001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard370 : allOk 770001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard371 : allOk 771001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard372 : allOk 772001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard373 : allOk 773001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard374 : allOk 774001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard375 : allOk 775001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard376 : allOk 776001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard377 : allOk 777001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard378 : allOk 778001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard379 : allOk 779001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard380 : allOk 780001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard381 : allOk 781001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard382 : allOk 782001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard383 : allOk 783001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard384 : allOk 784001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard385 : allOk 785001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard386 : allOk 786001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard387 : allOk 787001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard388 : allOk 788001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard389 : allOk 789001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard390 : allOk 790001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard391 : allOk 791001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard392 : allOk 792001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard393 : allOk 793001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard394 : allOk 794001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard395 : allOk 795001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard396 : allOk 796001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard397 : allOk 797001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard398 : allOk 798001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard399 : allOk 799001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard400 : allOk 800001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard401 : allOk 801001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard402 : allOk 802001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard403 : allOk 803001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard404 : allOk 804001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard405 : allOk 805001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard406 : allOk 806001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard407 : allOk 807001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard408 : allOk 808001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard409 : allOk 809001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard410 : allOk 810001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard411 : allOk 811001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard412 : allOk 812001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard413 : allOk 813001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard414 : allOk 814001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard415 : allOk 815001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard416 : allOk 816001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard417 : allOk 817001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard418 : allOk 818001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard419 : allOk 819001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard420 : allOk 820001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard421 : allOk 821001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard422 : allOk 822001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard423 : allOk 823001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard424 : allOk 824001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard425 : allOk 825001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard426 : allOk 826001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard427 : allOk 827001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard428 : allOk 828001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard429 : allOk 829001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard430 : allOk 830001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard431 : allOk 831001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard432 : allOk 832001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard433 : allOk 833001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard434 : allOk 834001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard435 : allOk 835001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard436 : allOk 836001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard437 : allOk 837001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard438 : allOk 838001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard439 : allOk 839001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard440 : allOk 840001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard441 : allOk 841001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard442 : allOk 842001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard443 : allOk 843001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard444 : allOk 844001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard445 : allOk 845001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard446 : allOk 846001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard447 : allOk 847001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard448 : allOk 848001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard449 : allOk 849001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard450 : allOk 850001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard451 : allOk 851001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard452 : allOk 852001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard453 : allOk 853001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard454 : allOk 854001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard455 : allOk 855001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard456 : allOk 856001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard457 : allOk 857001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard458 : allOk 858001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard459 : allOk 859001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard460 : allOk 860001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard461 : allOk 861001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard462 : allOk 862001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard463 : allOk 863001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard464 : allOk 864001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard465 : allOk 865001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard466 : allOk 866001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard467 : allOk 867001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard468 : allOk 868001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard469 : allOk 869001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard470 : allOk 870001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard471 : allOk 871001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard472 : allOk 872001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard473 : allOk 873001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard474 : allOk 874001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard475 : allOk 875001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard476 : allOk 876001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard477 : allOk 877001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard478 : allOk 878001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard479 : allOk 879001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard480 : allOk 880001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard481 : allOk 881001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard482 : allOk 882001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard483 : allOk 883001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard484 : allOk 884001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard485 : allOk 885001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard486 : allOk 886001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard487 : allOk 887001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard488 : allOk 888001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard489 : allOk 889001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard490 : allOk 890001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard491 : allOk 891001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard492 : allOk 892001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard493 : allOk 893001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard494 : allOk 894001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard495 : allOk 895001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard496 : allOk 896001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard497 : allOk 897001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard498 : allOk 898001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard499 : allOk 899001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard500 : allOk 900001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard501 : allOk 901001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard502 : allOk 902001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard503 : allOk 903001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard504 : allOk 904001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard505 : allOk 905001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard506 : allOk 906001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard507 : allOk 907001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard508 : allOk 908001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard509 : allOk 909001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard510 : allOk 910001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard511 : allOk 911001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard512 : allOk 912001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard513 : allOk 913001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard514 : allOk 914001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard515 : allOk 915001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard516 : allOk 916001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard517 : allOk 917001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard518 : allOk 918001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard519 : allOk 919001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard520 : allOk 920001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard521 : allOk 921001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard522 : allOk 922001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard523 : allOk 923001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard524 : allOk 924001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard525 : allOk 925001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard526 : allOk 926001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard527 : allOk 927001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard528 : allOk 928001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard529 : allOk 929001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard530 : allOk 930001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard531 : allOk 931001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard532 : allOk 932001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard533 : allOk 933001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard534 : allOk 934001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard535 : allOk 935001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard536 : allOk 936001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard537 : allOk 937001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard538 : allOk 938001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard539 : allOk 939001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard540 : allOk 940001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard541 : allOk 941001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard542 : allOk 942001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard543 : allOk 943001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard544 : allOk 944001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard545 : allOk 945001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard546 : allOk 946001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard547 : allOk 947001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard548 : allOk 948001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard549 : allOk 949001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard550 : allOk 950001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard551 : allOk 951001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard552 : allOk 952001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard553 : allOk 953001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard554 : allOk 954001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard555 : allOk 955001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard556 : allOk 956001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard557 : allOk 957001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard558 : allOk 958001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard559 : allOk 959001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard560 : allOk 960001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard561 : allOk 961001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard562 : allOk 962001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard563 : allOk 963001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard564 : allOk 964001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard565 : allOk 965001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard566 : allOk 966001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard567 : allOk 967001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard568 : allOk 968001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard569 : allOk 969001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard570 : allOk 970001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard571 : allOk 971001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard572 : allOk 972001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard573 : allOk 973001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard574 : allOk 974001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard575 : allOk 975001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard576 : allOk 976001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard577 : allOk 977001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard578 : allOk 978001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard579 : allOk 979001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard580 : allOk 980001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard581 : allOk 981001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard582 : allOk 982001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard583 : allOk 983001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard584 : allOk 984001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard585 : allOk 985001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard586 : allOk 986001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard587 : allOk 987001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard588 : allOk 988001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard589 : allOk 989001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard590 : allOk 990001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard591 : allOk 991001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard592 : allOk 992001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard593 : allOk 993001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard594 : allOk 994001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard595 : allOk 995001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shard596 : allOk 996001 1000 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem shard597 : allOk 997001 1000 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem shard598 : allOk 998001 1000 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem shard599 : allOk 999001 1000 = true := grpChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hx0 : 0 < x := by omega
  have hsq := Nat.minFac_sq_le_self hx0 hp
  have hm : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < Nat.minFac x := hm.pos
  have hmle : Nat.minFac x ≤ 1010 := by
    by_contra hc
    have hc' : 1011 ≤ Nat.minFac x := by omega
    have : 1011 ^ 2 ≤ Nat.minFac x ^ 2 := Nat.pow_le_pow_left hc' 2
    omega
  have hdF : Nat.minFac x ∣ F := by
    rw [F_eq]
    exact (dvd_foldl_lcm _ 1).2 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have hdx : Nat.minFac x ∣ x := Nat.minFac_dvd x
  have hg : Nat.minFac x ∣ Nat.gcd x F := Nat.dvd_gcd hdx hdF
  rw [h3] at hg
  exact hm.one_lt.ne' (Nat.dvd_one.mp hg)

theorem okK_sound (k : Nat) (h : okK k = true) :
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p := by
  unfold okK at h
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
  simp only [okP, Bool.and_eq_true, Nat.beq_eq] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  exact ⟨(2 * k + 1 + p) / 2, p, isPr_sound _ hp2, isPr_sound _ hp1, hp3⟩

theorem range_ok (k : Nat) (h1 : 400001 ≤ k) (h2 : k ≤ 1000000) : okK k = true := by
  by_cases hc0 : k < 700001
  · by_cases hc1 : k < 550001
    · by_cases hc2 : k < 475001
      · by_cases hc3 : k < 437001
        · by_cases hc4 : k < 418001
          · by_cases hc5 : k < 409001
            · by_cases hc6 : k < 404001
              · by_cases hc7 : k < 402001
                · by_cases hc8 : k < 401001
                  · have := allOk_sound 400001 1000 shard0 (k - 400001) (by omega)
                    rwa [show 400001 + (k - 400001) = k by omega] at this
                  · have := allOk_sound 401001 1000 shard1 (k - 401001) (by omega)
                    rwa [show 401001 + (k - 401001) = k by omega] at this
                · by_cases hc8 : k < 403001
                  · have := allOk_sound 402001 1000 shard2 (k - 402001) (by omega)
                    rwa [show 402001 + (k - 402001) = k by omega] at this
                  · have := allOk_sound 403001 1000 shard3 (k - 403001) (by omega)
                    rwa [show 403001 + (k - 403001) = k by omega] at this
              · by_cases hc7 : k < 406001
                · by_cases hc8 : k < 405001
                  · have := allOk_sound 404001 1000 shard4 (k - 404001) (by omega)
                    rwa [show 404001 + (k - 404001) = k by omega] at this
                  · have := allOk_sound 405001 1000 shard5 (k - 405001) (by omega)
                    rwa [show 405001 + (k - 405001) = k by omega] at this
                · by_cases hc8 : k < 407001
                  · have := allOk_sound 406001 1000 shard6 (k - 406001) (by omega)
                    rwa [show 406001 + (k - 406001) = k by omega] at this
                  · by_cases hc9 : k < 408001
                    · have := allOk_sound 407001 1000 shard7 (k - 407001) (by omega)
                      rwa [show 407001 + (k - 407001) = k by omega] at this
                    · have := allOk_sound 408001 1000 shard8 (k - 408001) (by omega)
                      rwa [show 408001 + (k - 408001) = k by omega] at this
            · by_cases hc6 : k < 413001
              · by_cases hc7 : k < 411001
                · by_cases hc8 : k < 410001
                  · have := allOk_sound 409001 1000 shard9 (k - 409001) (by omega)
                    rwa [show 409001 + (k - 409001) = k by omega] at this
                  · have := allOk_sound 410001 1000 shard10 (k - 410001) (by omega)
                    rwa [show 410001 + (k - 410001) = k by omega] at this
                · by_cases hc8 : k < 412001
                  · have := allOk_sound 411001 1000 shard11 (k - 411001) (by omega)
                    rwa [show 411001 + (k - 411001) = k by omega] at this
                  · have := allOk_sound 412001 1000 shard12 (k - 412001) (by omega)
                    rwa [show 412001 + (k - 412001) = k by omega] at this
              · by_cases hc7 : k < 415001
                · by_cases hc8 : k < 414001
                  · have := allOk_sound 413001 1000 shard13 (k - 413001) (by omega)
                    rwa [show 413001 + (k - 413001) = k by omega] at this
                  · have := allOk_sound 414001 1000 shard14 (k - 414001) (by omega)
                    rwa [show 414001 + (k - 414001) = k by omega] at this
                · by_cases hc8 : k < 416001
                  · have := allOk_sound 415001 1000 shard15 (k - 415001) (by omega)
                    rwa [show 415001 + (k - 415001) = k by omega] at this
                  · by_cases hc9 : k < 417001
                    · have := allOk_sound 416001 1000 shard16 (k - 416001) (by omega)
                      rwa [show 416001 + (k - 416001) = k by omega] at this
                    · have := allOk_sound 417001 1000 shard17 (k - 417001) (by omega)
                      rwa [show 417001 + (k - 417001) = k by omega] at this
          · by_cases hc5 : k < 427001
            · by_cases hc6 : k < 422001
              · by_cases hc7 : k < 420001
                · by_cases hc8 : k < 419001
                  · have := allOk_sound 418001 1000 shard18 (k - 418001) (by omega)
                    rwa [show 418001 + (k - 418001) = k by omega] at this
                  · have := allOk_sound 419001 1000 shard19 (k - 419001) (by omega)
                    rwa [show 419001 + (k - 419001) = k by omega] at this
                · by_cases hc8 : k < 421001
                  · have := allOk_sound 420001 1000 shard20 (k - 420001) (by omega)
                    rwa [show 420001 + (k - 420001) = k by omega] at this
                  · have := allOk_sound 421001 1000 shard21 (k - 421001) (by omega)
                    rwa [show 421001 + (k - 421001) = k by omega] at this
              · by_cases hc7 : k < 424001
                · by_cases hc8 : k < 423001
                  · have := allOk_sound 422001 1000 shard22 (k - 422001) (by omega)
                    rwa [show 422001 + (k - 422001) = k by omega] at this
                  · have := allOk_sound 423001 1000 shard23 (k - 423001) (by omega)
                    rwa [show 423001 + (k - 423001) = k by omega] at this
                · by_cases hc8 : k < 425001
                  · have := allOk_sound 424001 1000 shard24 (k - 424001) (by omega)
                    rwa [show 424001 + (k - 424001) = k by omega] at this
                  · by_cases hc9 : k < 426001
                    · have := allOk_sound 425001 1000 shard25 (k - 425001) (by omega)
                      rwa [show 425001 + (k - 425001) = k by omega] at this
                    · have := allOk_sound 426001 1000 shard26 (k - 426001) (by omega)
                      rwa [show 426001 + (k - 426001) = k by omega] at this
            · by_cases hc6 : k < 432001
              · by_cases hc7 : k < 429001
                · by_cases hc8 : k < 428001
                  · have := allOk_sound 427001 1000 shard27 (k - 427001) (by omega)
                    rwa [show 427001 + (k - 427001) = k by omega] at this
                  · have := allOk_sound 428001 1000 shard28 (k - 428001) (by omega)
                    rwa [show 428001 + (k - 428001) = k by omega] at this
                · by_cases hc8 : k < 430001
                  · have := allOk_sound 429001 1000 shard29 (k - 429001) (by omega)
                    rwa [show 429001 + (k - 429001) = k by omega] at this
                  · by_cases hc9 : k < 431001
                    · have := allOk_sound 430001 1000 shard30 (k - 430001) (by omega)
                      rwa [show 430001 + (k - 430001) = k by omega] at this
                    · have := allOk_sound 431001 1000 shard31 (k - 431001) (by omega)
                      rwa [show 431001 + (k - 431001) = k by omega] at this
              · by_cases hc7 : k < 434001
                · by_cases hc8 : k < 433001
                  · have := allOk_sound 432001 1000 shard32 (k - 432001) (by omega)
                    rwa [show 432001 + (k - 432001) = k by omega] at this
                  · have := allOk_sound 433001 1000 shard33 (k - 433001) (by omega)
                    rwa [show 433001 + (k - 433001) = k by omega] at this
                · by_cases hc8 : k < 435001
                  · have := allOk_sound 434001 1000 shard34 (k - 434001) (by omega)
                    rwa [show 434001 + (k - 434001) = k by omega] at this
                  · by_cases hc9 : k < 436001
                    · have := allOk_sound 435001 1000 shard35 (k - 435001) (by omega)
                      rwa [show 435001 + (k - 435001) = k by omega] at this
                    · have := allOk_sound 436001 1000 shard36 (k - 436001) (by omega)
                      rwa [show 436001 + (k - 436001) = k by omega] at this
        · by_cases hc4 : k < 456001
          · by_cases hc5 : k < 446001
            · by_cases hc6 : k < 441001
              · by_cases hc7 : k < 439001
                · by_cases hc8 : k < 438001
                  · have := allOk_sound 437001 1000 shard37 (k - 437001) (by omega)
                    rwa [show 437001 + (k - 437001) = k by omega] at this
                  · have := allOk_sound 438001 1000 shard38 (k - 438001) (by omega)
                    rwa [show 438001 + (k - 438001) = k by omega] at this
                · by_cases hc8 : k < 440001
                  · have := allOk_sound 439001 1000 shard39 (k - 439001) (by omega)
                    rwa [show 439001 + (k - 439001) = k by omega] at this
                  · have := allOk_sound 440001 1000 shard40 (k - 440001) (by omega)
                    rwa [show 440001 + (k - 440001) = k by omega] at this
              · by_cases hc7 : k < 443001
                · by_cases hc8 : k < 442001
                  · have := allOk_sound 441001 1000 shard41 (k - 441001) (by omega)
                    rwa [show 441001 + (k - 441001) = k by omega] at this
                  · have := allOk_sound 442001 1000 shard42 (k - 442001) (by omega)
                    rwa [show 442001 + (k - 442001) = k by omega] at this
                · by_cases hc8 : k < 444001
                  · have := allOk_sound 443001 1000 shard43 (k - 443001) (by omega)
                    rwa [show 443001 + (k - 443001) = k by omega] at this
                  · by_cases hc9 : k < 445001
                    · have := allOk_sound 444001 1000 shard44 (k - 444001) (by omega)
                      rwa [show 444001 + (k - 444001) = k by omega] at this
                    · have := allOk_sound 445001 1000 shard45 (k - 445001) (by omega)
                      rwa [show 445001 + (k - 445001) = k by omega] at this
            · by_cases hc6 : k < 451001
              · by_cases hc7 : k < 448001
                · by_cases hc8 : k < 447001
                  · have := allOk_sound 446001 1000 shard46 (k - 446001) (by omega)
                    rwa [show 446001 + (k - 446001) = k by omega] at this
                  · have := allOk_sound 447001 1000 shard47 (k - 447001) (by omega)
                    rwa [show 447001 + (k - 447001) = k by omega] at this
                · by_cases hc8 : k < 449001
                  · have := allOk_sound 448001 1000 shard48 (k - 448001) (by omega)
                    rwa [show 448001 + (k - 448001) = k by omega] at this
                  · by_cases hc9 : k < 450001
                    · have := allOk_sound 449001 1000 shard49 (k - 449001) (by omega)
                      rwa [show 449001 + (k - 449001) = k by omega] at this
                    · have := allOk_sound 450001 1000 shard50 (k - 450001) (by omega)
                      rwa [show 450001 + (k - 450001) = k by omega] at this
              · by_cases hc7 : k < 453001
                · by_cases hc8 : k < 452001
                  · have := allOk_sound 451001 1000 shard51 (k - 451001) (by omega)
                    rwa [show 451001 + (k - 451001) = k by omega] at this
                  · have := allOk_sound 452001 1000 shard52 (k - 452001) (by omega)
                    rwa [show 452001 + (k - 452001) = k by omega] at this
                · by_cases hc8 : k < 454001
                  · have := allOk_sound 453001 1000 shard53 (k - 453001) (by omega)
                    rwa [show 453001 + (k - 453001) = k by omega] at this
                  · by_cases hc9 : k < 455001
                    · have := allOk_sound 454001 1000 shard54 (k - 454001) (by omega)
                      rwa [show 454001 + (k - 454001) = k by omega] at this
                    · have := allOk_sound 455001 1000 shard55 (k - 455001) (by omega)
                      rwa [show 455001 + (k - 455001) = k by omega] at this
          · by_cases hc5 : k < 465001
            · by_cases hc6 : k < 460001
              · by_cases hc7 : k < 458001
                · by_cases hc8 : k < 457001
                  · have := allOk_sound 456001 1000 shard56 (k - 456001) (by omega)
                    rwa [show 456001 + (k - 456001) = k by omega] at this
                  · have := allOk_sound 457001 1000 shard57 (k - 457001) (by omega)
                    rwa [show 457001 + (k - 457001) = k by omega] at this
                · by_cases hc8 : k < 459001
                  · have := allOk_sound 458001 1000 shard58 (k - 458001) (by omega)
                    rwa [show 458001 + (k - 458001) = k by omega] at this
                  · have := allOk_sound 459001 1000 shard59 (k - 459001) (by omega)
                    rwa [show 459001 + (k - 459001) = k by omega] at this
              · by_cases hc7 : k < 462001
                · by_cases hc8 : k < 461001
                  · have := allOk_sound 460001 1000 shard60 (k - 460001) (by omega)
                    rwa [show 460001 + (k - 460001) = k by omega] at this
                  · have := allOk_sound 461001 1000 shard61 (k - 461001) (by omega)
                    rwa [show 461001 + (k - 461001) = k by omega] at this
                · by_cases hc8 : k < 463001
                  · have := allOk_sound 462001 1000 shard62 (k - 462001) (by omega)
                    rwa [show 462001 + (k - 462001) = k by omega] at this
                  · by_cases hc9 : k < 464001
                    · have := allOk_sound 463001 1000 shard63 (k - 463001) (by omega)
                      rwa [show 463001 + (k - 463001) = k by omega] at this
                    · have := allOk_sound 464001 1000 shard64 (k - 464001) (by omega)
                      rwa [show 464001 + (k - 464001) = k by omega] at this
            · by_cases hc6 : k < 470001
              · by_cases hc7 : k < 467001
                · by_cases hc8 : k < 466001
                  · have := allOk_sound 465001 1000 shard65 (k - 465001) (by omega)
                    rwa [show 465001 + (k - 465001) = k by omega] at this
                  · have := allOk_sound 466001 1000 shard66 (k - 466001) (by omega)
                    rwa [show 466001 + (k - 466001) = k by omega] at this
                · by_cases hc8 : k < 468001
                  · have := allOk_sound 467001 1000 shard67 (k - 467001) (by omega)
                    rwa [show 467001 + (k - 467001) = k by omega] at this
                  · by_cases hc9 : k < 469001
                    · have := allOk_sound 468001 1000 shard68 (k - 468001) (by omega)
                      rwa [show 468001 + (k - 468001) = k by omega] at this
                    · have := allOk_sound 469001 1000 shard69 (k - 469001) (by omega)
                      rwa [show 469001 + (k - 469001) = k by omega] at this
              · by_cases hc7 : k < 472001
                · by_cases hc8 : k < 471001
                  · have := allOk_sound 470001 1000 shard70 (k - 470001) (by omega)
                    rwa [show 470001 + (k - 470001) = k by omega] at this
                  · have := allOk_sound 471001 1000 shard71 (k - 471001) (by omega)
                    rwa [show 471001 + (k - 471001) = k by omega] at this
                · by_cases hc8 : k < 473001
                  · have := allOk_sound 472001 1000 shard72 (k - 472001) (by omega)
                    rwa [show 472001 + (k - 472001) = k by omega] at this
                  · by_cases hc9 : k < 474001
                    · have := allOk_sound 473001 1000 shard73 (k - 473001) (by omega)
                      rwa [show 473001 + (k - 473001) = k by omega] at this
                    · have := allOk_sound 474001 1000 shard74 (k - 474001) (by omega)
                      rwa [show 474001 + (k - 474001) = k by omega] at this
      · by_cases hc3 : k < 512001
        · by_cases hc4 : k < 493001
          · by_cases hc5 : k < 484001
            · by_cases hc6 : k < 479001
              · by_cases hc7 : k < 477001
                · by_cases hc8 : k < 476001
                  · have := allOk_sound 475001 1000 shard75 (k - 475001) (by omega)
                    rwa [show 475001 + (k - 475001) = k by omega] at this
                  · have := allOk_sound 476001 1000 shard76 (k - 476001) (by omega)
                    rwa [show 476001 + (k - 476001) = k by omega] at this
                · by_cases hc8 : k < 478001
                  · have := allOk_sound 477001 1000 shard77 (k - 477001) (by omega)
                    rwa [show 477001 + (k - 477001) = k by omega] at this
                  · have := allOk_sound 478001 1000 shard78 (k - 478001) (by omega)
                    rwa [show 478001 + (k - 478001) = k by omega] at this
              · by_cases hc7 : k < 481001
                · by_cases hc8 : k < 480001
                  · have := allOk_sound 479001 1000 shard79 (k - 479001) (by omega)
                    rwa [show 479001 + (k - 479001) = k by omega] at this
                  · have := allOk_sound 480001 1000 shard80 (k - 480001) (by omega)
                    rwa [show 480001 + (k - 480001) = k by omega] at this
                · by_cases hc8 : k < 482001
                  · have := allOk_sound 481001 1000 shard81 (k - 481001) (by omega)
                    rwa [show 481001 + (k - 481001) = k by omega] at this
                  · by_cases hc9 : k < 483001
                    · have := allOk_sound 482001 1000 shard82 (k - 482001) (by omega)
                      rwa [show 482001 + (k - 482001) = k by omega] at this
                    · have := allOk_sound 483001 1000 shard83 (k - 483001) (by omega)
                      rwa [show 483001 + (k - 483001) = k by omega] at this
            · by_cases hc6 : k < 488001
              · by_cases hc7 : k < 486001
                · by_cases hc8 : k < 485001
                  · have := allOk_sound 484001 1000 shard84 (k - 484001) (by omega)
                    rwa [show 484001 + (k - 484001) = k by omega] at this
                  · have := allOk_sound 485001 1000 shard85 (k - 485001) (by omega)
                    rwa [show 485001 + (k - 485001) = k by omega] at this
                · by_cases hc8 : k < 487001
                  · have := allOk_sound 486001 1000 shard86 (k - 486001) (by omega)
                    rwa [show 486001 + (k - 486001) = k by omega] at this
                  · have := allOk_sound 487001 1000 shard87 (k - 487001) (by omega)
                    rwa [show 487001 + (k - 487001) = k by omega] at this
              · by_cases hc7 : k < 490001
                · by_cases hc8 : k < 489001
                  · have := allOk_sound 488001 1000 shard88 (k - 488001) (by omega)
                    rwa [show 488001 + (k - 488001) = k by omega] at this
                  · have := allOk_sound 489001 1000 shard89 (k - 489001) (by omega)
                    rwa [show 489001 + (k - 489001) = k by omega] at this
                · by_cases hc8 : k < 491001
                  · have := allOk_sound 490001 1000 shard90 (k - 490001) (by omega)
                    rwa [show 490001 + (k - 490001) = k by omega] at this
                  · by_cases hc9 : k < 492001
                    · have := allOk_sound 491001 1000 shard91 (k - 491001) (by omega)
                      rwa [show 491001 + (k - 491001) = k by omega] at this
                    · have := allOk_sound 492001 1000 shard92 (k - 492001) (by omega)
                      rwa [show 492001 + (k - 492001) = k by omega] at this
          · by_cases hc5 : k < 502001
            · by_cases hc6 : k < 497001
              · by_cases hc7 : k < 495001
                · by_cases hc8 : k < 494001
                  · have := allOk_sound 493001 1000 shard93 (k - 493001) (by omega)
                    rwa [show 493001 + (k - 493001) = k by omega] at this
                  · have := allOk_sound 494001 1000 shard94 (k - 494001) (by omega)
                    rwa [show 494001 + (k - 494001) = k by omega] at this
                · by_cases hc8 : k < 496001
                  · have := allOk_sound 495001 1000 shard95 (k - 495001) (by omega)
                    rwa [show 495001 + (k - 495001) = k by omega] at this
                  · have := allOk_sound 496001 1000 shard96 (k - 496001) (by omega)
                    rwa [show 496001 + (k - 496001) = k by omega] at this
              · by_cases hc7 : k < 499001
                · by_cases hc8 : k < 498001
                  · have := allOk_sound 497001 1000 shard97 (k - 497001) (by omega)
                    rwa [show 497001 + (k - 497001) = k by omega] at this
                  · have := allOk_sound 498001 1000 shard98 (k - 498001) (by omega)
                    rwa [show 498001 + (k - 498001) = k by omega] at this
                · by_cases hc8 : k < 500001
                  · have := allOk_sound 499001 1000 shard99 (k - 499001) (by omega)
                    rwa [show 499001 + (k - 499001) = k by omega] at this
                  · by_cases hc9 : k < 501001
                    · have := allOk_sound 500001 1000 shard100 (k - 500001) (by omega)
                      rwa [show 500001 + (k - 500001) = k by omega] at this
                    · have := allOk_sound 501001 1000 shard101 (k - 501001) (by omega)
                      rwa [show 501001 + (k - 501001) = k by omega] at this
            · by_cases hc6 : k < 507001
              · by_cases hc7 : k < 504001
                · by_cases hc8 : k < 503001
                  · have := allOk_sound 502001 1000 shard102 (k - 502001) (by omega)
                    rwa [show 502001 + (k - 502001) = k by omega] at this
                  · have := allOk_sound 503001 1000 shard103 (k - 503001) (by omega)
                    rwa [show 503001 + (k - 503001) = k by omega] at this
                · by_cases hc8 : k < 505001
                  · have := allOk_sound 504001 1000 shard104 (k - 504001) (by omega)
                    rwa [show 504001 + (k - 504001) = k by omega] at this
                  · by_cases hc9 : k < 506001
                    · have := allOk_sound 505001 1000 shard105 (k - 505001) (by omega)
                      rwa [show 505001 + (k - 505001) = k by omega] at this
                    · have := allOk_sound 506001 1000 shard106 (k - 506001) (by omega)
                      rwa [show 506001 + (k - 506001) = k by omega] at this
              · by_cases hc7 : k < 509001
                · by_cases hc8 : k < 508001
                  · have := allOk_sound 507001 1000 shard107 (k - 507001) (by omega)
                    rwa [show 507001 + (k - 507001) = k by omega] at this
                  · have := allOk_sound 508001 1000 shard108 (k - 508001) (by omega)
                    rwa [show 508001 + (k - 508001) = k by omega] at this
                · by_cases hc8 : k < 510001
                  · have := allOk_sound 509001 1000 shard109 (k - 509001) (by omega)
                    rwa [show 509001 + (k - 509001) = k by omega] at this
                  · by_cases hc9 : k < 511001
                    · have := allOk_sound 510001 1000 shard110 (k - 510001) (by omega)
                      rwa [show 510001 + (k - 510001) = k by omega] at this
                    · have := allOk_sound 511001 1000 shard111 (k - 511001) (by omega)
                      rwa [show 511001 + (k - 511001) = k by omega] at this
        · by_cases hc4 : k < 531001
          · by_cases hc5 : k < 521001
            · by_cases hc6 : k < 516001
              · by_cases hc7 : k < 514001
                · by_cases hc8 : k < 513001
                  · have := allOk_sound 512001 1000 shard112 (k - 512001) (by omega)
                    rwa [show 512001 + (k - 512001) = k by omega] at this
                  · have := allOk_sound 513001 1000 shard113 (k - 513001) (by omega)
                    rwa [show 513001 + (k - 513001) = k by omega] at this
                · by_cases hc8 : k < 515001
                  · have := allOk_sound 514001 1000 shard114 (k - 514001) (by omega)
                    rwa [show 514001 + (k - 514001) = k by omega] at this
                  · have := allOk_sound 515001 1000 shard115 (k - 515001) (by omega)
                    rwa [show 515001 + (k - 515001) = k by omega] at this
              · by_cases hc7 : k < 518001
                · by_cases hc8 : k < 517001
                  · have := allOk_sound 516001 1000 shard116 (k - 516001) (by omega)
                    rwa [show 516001 + (k - 516001) = k by omega] at this
                  · have := allOk_sound 517001 1000 shard117 (k - 517001) (by omega)
                    rwa [show 517001 + (k - 517001) = k by omega] at this
                · by_cases hc8 : k < 519001
                  · have := allOk_sound 518001 1000 shard118 (k - 518001) (by omega)
                    rwa [show 518001 + (k - 518001) = k by omega] at this
                  · by_cases hc9 : k < 520001
                    · have := allOk_sound 519001 1000 shard119 (k - 519001) (by omega)
                      rwa [show 519001 + (k - 519001) = k by omega] at this
                    · have := allOk_sound 520001 1000 shard120 (k - 520001) (by omega)
                      rwa [show 520001 + (k - 520001) = k by omega] at this
            · by_cases hc6 : k < 526001
              · by_cases hc7 : k < 523001
                · by_cases hc8 : k < 522001
                  · have := allOk_sound 521001 1000 shard121 (k - 521001) (by omega)
                    rwa [show 521001 + (k - 521001) = k by omega] at this
                  · have := allOk_sound 522001 1000 shard122 (k - 522001) (by omega)
                    rwa [show 522001 + (k - 522001) = k by omega] at this
                · by_cases hc8 : k < 524001
                  · have := allOk_sound 523001 1000 shard123 (k - 523001) (by omega)
                    rwa [show 523001 + (k - 523001) = k by omega] at this
                  · by_cases hc9 : k < 525001
                    · have := allOk_sound 524001 1000 shard124 (k - 524001) (by omega)
                      rwa [show 524001 + (k - 524001) = k by omega] at this
                    · have := allOk_sound 525001 1000 shard125 (k - 525001) (by omega)
                      rwa [show 525001 + (k - 525001) = k by omega] at this
              · by_cases hc7 : k < 528001
                · by_cases hc8 : k < 527001
                  · have := allOk_sound 526001 1000 shard126 (k - 526001) (by omega)
                    rwa [show 526001 + (k - 526001) = k by omega] at this
                  · have := allOk_sound 527001 1000 shard127 (k - 527001) (by omega)
                    rwa [show 527001 + (k - 527001) = k by omega] at this
                · by_cases hc8 : k < 529001
                  · have := allOk_sound 528001 1000 shard128 (k - 528001) (by omega)
                    rwa [show 528001 + (k - 528001) = k by omega] at this
                  · by_cases hc9 : k < 530001
                    · have := allOk_sound 529001 1000 shard129 (k - 529001) (by omega)
                      rwa [show 529001 + (k - 529001) = k by omega] at this
                    · have := allOk_sound 530001 1000 shard130 (k - 530001) (by omega)
                      rwa [show 530001 + (k - 530001) = k by omega] at this
          · by_cases hc5 : k < 540001
            · by_cases hc6 : k < 535001
              · by_cases hc7 : k < 533001
                · by_cases hc8 : k < 532001
                  · have := allOk_sound 531001 1000 shard131 (k - 531001) (by omega)
                    rwa [show 531001 + (k - 531001) = k by omega] at this
                  · have := allOk_sound 532001 1000 shard132 (k - 532001) (by omega)
                    rwa [show 532001 + (k - 532001) = k by omega] at this
                · by_cases hc8 : k < 534001
                  · have := allOk_sound 533001 1000 shard133 (k - 533001) (by omega)
                    rwa [show 533001 + (k - 533001) = k by omega] at this
                  · have := allOk_sound 534001 1000 shard134 (k - 534001) (by omega)
                    rwa [show 534001 + (k - 534001) = k by omega] at this
              · by_cases hc7 : k < 537001
                · by_cases hc8 : k < 536001
                  · have := allOk_sound 535001 1000 shard135 (k - 535001) (by omega)
                    rwa [show 535001 + (k - 535001) = k by omega] at this
                  · have := allOk_sound 536001 1000 shard136 (k - 536001) (by omega)
                    rwa [show 536001 + (k - 536001) = k by omega] at this
                · by_cases hc8 : k < 538001
                  · have := allOk_sound 537001 1000 shard137 (k - 537001) (by omega)
                    rwa [show 537001 + (k - 537001) = k by omega] at this
                  · by_cases hc9 : k < 539001
                    · have := allOk_sound 538001 1000 shard138 (k - 538001) (by omega)
                      rwa [show 538001 + (k - 538001) = k by omega] at this
                    · have := allOk_sound 539001 1000 shard139 (k - 539001) (by omega)
                      rwa [show 539001 + (k - 539001) = k by omega] at this
            · by_cases hc6 : k < 545001
              · by_cases hc7 : k < 542001
                · by_cases hc8 : k < 541001
                  · have := allOk_sound 540001 1000 shard140 (k - 540001) (by omega)
                    rwa [show 540001 + (k - 540001) = k by omega] at this
                  · have := allOk_sound 541001 1000 shard141 (k - 541001) (by omega)
                    rwa [show 541001 + (k - 541001) = k by omega] at this
                · by_cases hc8 : k < 543001
                  · have := allOk_sound 542001 1000 shard142 (k - 542001) (by omega)
                    rwa [show 542001 + (k - 542001) = k by omega] at this
                  · by_cases hc9 : k < 544001
                    · have := allOk_sound 543001 1000 shard143 (k - 543001) (by omega)
                      rwa [show 543001 + (k - 543001) = k by omega] at this
                    · have := allOk_sound 544001 1000 shard144 (k - 544001) (by omega)
                      rwa [show 544001 + (k - 544001) = k by omega] at this
              · by_cases hc7 : k < 547001
                · by_cases hc8 : k < 546001
                  · have := allOk_sound 545001 1000 shard145 (k - 545001) (by omega)
                    rwa [show 545001 + (k - 545001) = k by omega] at this
                  · have := allOk_sound 546001 1000 shard146 (k - 546001) (by omega)
                    rwa [show 546001 + (k - 546001) = k by omega] at this
                · by_cases hc8 : k < 548001
                  · have := allOk_sound 547001 1000 shard147 (k - 547001) (by omega)
                    rwa [show 547001 + (k - 547001) = k by omega] at this
                  · by_cases hc9 : k < 549001
                    · have := allOk_sound 548001 1000 shard148 (k - 548001) (by omega)
                      rwa [show 548001 + (k - 548001) = k by omega] at this
                    · have := allOk_sound 549001 1000 shard149 (k - 549001) (by omega)
                      rwa [show 549001 + (k - 549001) = k by omega] at this
    · by_cases hc2 : k < 625001
      · by_cases hc3 : k < 587001
        · by_cases hc4 : k < 568001
          · by_cases hc5 : k < 559001
            · by_cases hc6 : k < 554001
              · by_cases hc7 : k < 552001
                · by_cases hc8 : k < 551001
                  · have := allOk_sound 550001 1000 shard150 (k - 550001) (by omega)
                    rwa [show 550001 + (k - 550001) = k by omega] at this
                  · have := allOk_sound 551001 1000 shard151 (k - 551001) (by omega)
                    rwa [show 551001 + (k - 551001) = k by omega] at this
                · by_cases hc8 : k < 553001
                  · have := allOk_sound 552001 1000 shard152 (k - 552001) (by omega)
                    rwa [show 552001 + (k - 552001) = k by omega] at this
                  · have := allOk_sound 553001 1000 shard153 (k - 553001) (by omega)
                    rwa [show 553001 + (k - 553001) = k by omega] at this
              · by_cases hc7 : k < 556001
                · by_cases hc8 : k < 555001
                  · have := allOk_sound 554001 1000 shard154 (k - 554001) (by omega)
                    rwa [show 554001 + (k - 554001) = k by omega] at this
                  · have := allOk_sound 555001 1000 shard155 (k - 555001) (by omega)
                    rwa [show 555001 + (k - 555001) = k by omega] at this
                · by_cases hc8 : k < 557001
                  · have := allOk_sound 556001 1000 shard156 (k - 556001) (by omega)
                    rwa [show 556001 + (k - 556001) = k by omega] at this
                  · by_cases hc9 : k < 558001
                    · have := allOk_sound 557001 1000 shard157 (k - 557001) (by omega)
                      rwa [show 557001 + (k - 557001) = k by omega] at this
                    · have := allOk_sound 558001 1000 shard158 (k - 558001) (by omega)
                      rwa [show 558001 + (k - 558001) = k by omega] at this
            · by_cases hc6 : k < 563001
              · by_cases hc7 : k < 561001
                · by_cases hc8 : k < 560001
                  · have := allOk_sound 559001 1000 shard159 (k - 559001) (by omega)
                    rwa [show 559001 + (k - 559001) = k by omega] at this
                  · have := allOk_sound 560001 1000 shard160 (k - 560001) (by omega)
                    rwa [show 560001 + (k - 560001) = k by omega] at this
                · by_cases hc8 : k < 562001
                  · have := allOk_sound 561001 1000 shard161 (k - 561001) (by omega)
                    rwa [show 561001 + (k - 561001) = k by omega] at this
                  · have := allOk_sound 562001 1000 shard162 (k - 562001) (by omega)
                    rwa [show 562001 + (k - 562001) = k by omega] at this
              · by_cases hc7 : k < 565001
                · by_cases hc8 : k < 564001
                  · have := allOk_sound 563001 1000 shard163 (k - 563001) (by omega)
                    rwa [show 563001 + (k - 563001) = k by omega] at this
                  · have := allOk_sound 564001 1000 shard164 (k - 564001) (by omega)
                    rwa [show 564001 + (k - 564001) = k by omega] at this
                · by_cases hc8 : k < 566001
                  · have := allOk_sound 565001 1000 shard165 (k - 565001) (by omega)
                    rwa [show 565001 + (k - 565001) = k by omega] at this
                  · by_cases hc9 : k < 567001
                    · have := allOk_sound 566001 1000 shard166 (k - 566001) (by omega)
                      rwa [show 566001 + (k - 566001) = k by omega] at this
                    · have := allOk_sound 567001 1000 shard167 (k - 567001) (by omega)
                      rwa [show 567001 + (k - 567001) = k by omega] at this
          · by_cases hc5 : k < 577001
            · by_cases hc6 : k < 572001
              · by_cases hc7 : k < 570001
                · by_cases hc8 : k < 569001
                  · have := allOk_sound 568001 1000 shard168 (k - 568001) (by omega)
                    rwa [show 568001 + (k - 568001) = k by omega] at this
                  · have := allOk_sound 569001 1000 shard169 (k - 569001) (by omega)
                    rwa [show 569001 + (k - 569001) = k by omega] at this
                · by_cases hc8 : k < 571001
                  · have := allOk_sound 570001 1000 shard170 (k - 570001) (by omega)
                    rwa [show 570001 + (k - 570001) = k by omega] at this
                  · have := allOk_sound 571001 1000 shard171 (k - 571001) (by omega)
                    rwa [show 571001 + (k - 571001) = k by omega] at this
              · by_cases hc7 : k < 574001
                · by_cases hc8 : k < 573001
                  · have := allOk_sound 572001 1000 shard172 (k - 572001) (by omega)
                    rwa [show 572001 + (k - 572001) = k by omega] at this
                  · have := allOk_sound 573001 1000 shard173 (k - 573001) (by omega)
                    rwa [show 573001 + (k - 573001) = k by omega] at this
                · by_cases hc8 : k < 575001
                  · have := allOk_sound 574001 1000 shard174 (k - 574001) (by omega)
                    rwa [show 574001 + (k - 574001) = k by omega] at this
                  · by_cases hc9 : k < 576001
                    · have := allOk_sound 575001 1000 shard175 (k - 575001) (by omega)
                      rwa [show 575001 + (k - 575001) = k by omega] at this
                    · have := allOk_sound 576001 1000 shard176 (k - 576001) (by omega)
                      rwa [show 576001 + (k - 576001) = k by omega] at this
            · by_cases hc6 : k < 582001
              · by_cases hc7 : k < 579001
                · by_cases hc8 : k < 578001
                  · have := allOk_sound 577001 1000 shard177 (k - 577001) (by omega)
                    rwa [show 577001 + (k - 577001) = k by omega] at this
                  · have := allOk_sound 578001 1000 shard178 (k - 578001) (by omega)
                    rwa [show 578001 + (k - 578001) = k by omega] at this
                · by_cases hc8 : k < 580001
                  · have := allOk_sound 579001 1000 shard179 (k - 579001) (by omega)
                    rwa [show 579001 + (k - 579001) = k by omega] at this
                  · by_cases hc9 : k < 581001
                    · have := allOk_sound 580001 1000 shard180 (k - 580001) (by omega)
                      rwa [show 580001 + (k - 580001) = k by omega] at this
                    · have := allOk_sound 581001 1000 shard181 (k - 581001) (by omega)
                      rwa [show 581001 + (k - 581001) = k by omega] at this
              · by_cases hc7 : k < 584001
                · by_cases hc8 : k < 583001
                  · have := allOk_sound 582001 1000 shard182 (k - 582001) (by omega)
                    rwa [show 582001 + (k - 582001) = k by omega] at this
                  · have := allOk_sound 583001 1000 shard183 (k - 583001) (by omega)
                    rwa [show 583001 + (k - 583001) = k by omega] at this
                · by_cases hc8 : k < 585001
                  · have := allOk_sound 584001 1000 shard184 (k - 584001) (by omega)
                    rwa [show 584001 + (k - 584001) = k by omega] at this
                  · by_cases hc9 : k < 586001
                    · have := allOk_sound 585001 1000 shard185 (k - 585001) (by omega)
                      rwa [show 585001 + (k - 585001) = k by omega] at this
                    · have := allOk_sound 586001 1000 shard186 (k - 586001) (by omega)
                      rwa [show 586001 + (k - 586001) = k by omega] at this
        · by_cases hc4 : k < 606001
          · by_cases hc5 : k < 596001
            · by_cases hc6 : k < 591001
              · by_cases hc7 : k < 589001
                · by_cases hc8 : k < 588001
                  · have := allOk_sound 587001 1000 shard187 (k - 587001) (by omega)
                    rwa [show 587001 + (k - 587001) = k by omega] at this
                  · have := allOk_sound 588001 1000 shard188 (k - 588001) (by omega)
                    rwa [show 588001 + (k - 588001) = k by omega] at this
                · by_cases hc8 : k < 590001
                  · have := allOk_sound 589001 1000 shard189 (k - 589001) (by omega)
                    rwa [show 589001 + (k - 589001) = k by omega] at this
                  · have := allOk_sound 590001 1000 shard190 (k - 590001) (by omega)
                    rwa [show 590001 + (k - 590001) = k by omega] at this
              · by_cases hc7 : k < 593001
                · by_cases hc8 : k < 592001
                  · have := allOk_sound 591001 1000 shard191 (k - 591001) (by omega)
                    rwa [show 591001 + (k - 591001) = k by omega] at this
                  · have := allOk_sound 592001 1000 shard192 (k - 592001) (by omega)
                    rwa [show 592001 + (k - 592001) = k by omega] at this
                · by_cases hc8 : k < 594001
                  · have := allOk_sound 593001 1000 shard193 (k - 593001) (by omega)
                    rwa [show 593001 + (k - 593001) = k by omega] at this
                  · by_cases hc9 : k < 595001
                    · have := allOk_sound 594001 1000 shard194 (k - 594001) (by omega)
                      rwa [show 594001 + (k - 594001) = k by omega] at this
                    · have := allOk_sound 595001 1000 shard195 (k - 595001) (by omega)
                      rwa [show 595001 + (k - 595001) = k by omega] at this
            · by_cases hc6 : k < 601001
              · by_cases hc7 : k < 598001
                · by_cases hc8 : k < 597001
                  · have := allOk_sound 596001 1000 shard196 (k - 596001) (by omega)
                    rwa [show 596001 + (k - 596001) = k by omega] at this
                  · have := allOk_sound 597001 1000 shard197 (k - 597001) (by omega)
                    rwa [show 597001 + (k - 597001) = k by omega] at this
                · by_cases hc8 : k < 599001
                  · have := allOk_sound 598001 1000 shard198 (k - 598001) (by omega)
                    rwa [show 598001 + (k - 598001) = k by omega] at this
                  · by_cases hc9 : k < 600001
                    · have := allOk_sound 599001 1000 shard199 (k - 599001) (by omega)
                      rwa [show 599001 + (k - 599001) = k by omega] at this
                    · have := allOk_sound 600001 1000 shard200 (k - 600001) (by omega)
                      rwa [show 600001 + (k - 600001) = k by omega] at this
              · by_cases hc7 : k < 603001
                · by_cases hc8 : k < 602001
                  · have := allOk_sound 601001 1000 shard201 (k - 601001) (by omega)
                    rwa [show 601001 + (k - 601001) = k by omega] at this
                  · have := allOk_sound 602001 1000 shard202 (k - 602001) (by omega)
                    rwa [show 602001 + (k - 602001) = k by omega] at this
                · by_cases hc8 : k < 604001
                  · have := allOk_sound 603001 1000 shard203 (k - 603001) (by omega)
                    rwa [show 603001 + (k - 603001) = k by omega] at this
                  · by_cases hc9 : k < 605001
                    · have := allOk_sound 604001 1000 shard204 (k - 604001) (by omega)
                      rwa [show 604001 + (k - 604001) = k by omega] at this
                    · have := allOk_sound 605001 1000 shard205 (k - 605001) (by omega)
                      rwa [show 605001 + (k - 605001) = k by omega] at this
          · by_cases hc5 : k < 615001
            · by_cases hc6 : k < 610001
              · by_cases hc7 : k < 608001
                · by_cases hc8 : k < 607001
                  · have := allOk_sound 606001 1000 shard206 (k - 606001) (by omega)
                    rwa [show 606001 + (k - 606001) = k by omega] at this
                  · have := allOk_sound 607001 1000 shard207 (k - 607001) (by omega)
                    rwa [show 607001 + (k - 607001) = k by omega] at this
                · by_cases hc8 : k < 609001
                  · have := allOk_sound 608001 1000 shard208 (k - 608001) (by omega)
                    rwa [show 608001 + (k - 608001) = k by omega] at this
                  · have := allOk_sound 609001 1000 shard209 (k - 609001) (by omega)
                    rwa [show 609001 + (k - 609001) = k by omega] at this
              · by_cases hc7 : k < 612001
                · by_cases hc8 : k < 611001
                  · have := allOk_sound 610001 1000 shard210 (k - 610001) (by omega)
                    rwa [show 610001 + (k - 610001) = k by omega] at this
                  · have := allOk_sound 611001 1000 shard211 (k - 611001) (by omega)
                    rwa [show 611001 + (k - 611001) = k by omega] at this
                · by_cases hc8 : k < 613001
                  · have := allOk_sound 612001 1000 shard212 (k - 612001) (by omega)
                    rwa [show 612001 + (k - 612001) = k by omega] at this
                  · by_cases hc9 : k < 614001
                    · have := allOk_sound 613001 1000 shard213 (k - 613001) (by omega)
                      rwa [show 613001 + (k - 613001) = k by omega] at this
                    · have := allOk_sound 614001 1000 shard214 (k - 614001) (by omega)
                      rwa [show 614001 + (k - 614001) = k by omega] at this
            · by_cases hc6 : k < 620001
              · by_cases hc7 : k < 617001
                · by_cases hc8 : k < 616001
                  · have := allOk_sound 615001 1000 shard215 (k - 615001) (by omega)
                    rwa [show 615001 + (k - 615001) = k by omega] at this
                  · have := allOk_sound 616001 1000 shard216 (k - 616001) (by omega)
                    rwa [show 616001 + (k - 616001) = k by omega] at this
                · by_cases hc8 : k < 618001
                  · have := allOk_sound 617001 1000 shard217 (k - 617001) (by omega)
                    rwa [show 617001 + (k - 617001) = k by omega] at this
                  · by_cases hc9 : k < 619001
                    · have := allOk_sound 618001 1000 shard218 (k - 618001) (by omega)
                      rwa [show 618001 + (k - 618001) = k by omega] at this
                    · have := allOk_sound 619001 1000 shard219 (k - 619001) (by omega)
                      rwa [show 619001 + (k - 619001) = k by omega] at this
              · by_cases hc7 : k < 622001
                · by_cases hc8 : k < 621001
                  · have := allOk_sound 620001 1000 shard220 (k - 620001) (by omega)
                    rwa [show 620001 + (k - 620001) = k by omega] at this
                  · have := allOk_sound 621001 1000 shard221 (k - 621001) (by omega)
                    rwa [show 621001 + (k - 621001) = k by omega] at this
                · by_cases hc8 : k < 623001
                  · have := allOk_sound 622001 1000 shard222 (k - 622001) (by omega)
                    rwa [show 622001 + (k - 622001) = k by omega] at this
                  · by_cases hc9 : k < 624001
                    · have := allOk_sound 623001 1000 shard223 (k - 623001) (by omega)
                      rwa [show 623001 + (k - 623001) = k by omega] at this
                    · have := allOk_sound 624001 1000 shard224 (k - 624001) (by omega)
                      rwa [show 624001 + (k - 624001) = k by omega] at this
      · by_cases hc3 : k < 662001
        · by_cases hc4 : k < 643001
          · by_cases hc5 : k < 634001
            · by_cases hc6 : k < 629001
              · by_cases hc7 : k < 627001
                · by_cases hc8 : k < 626001
                  · have := allOk_sound 625001 1000 shard225 (k - 625001) (by omega)
                    rwa [show 625001 + (k - 625001) = k by omega] at this
                  · have := allOk_sound 626001 1000 shard226 (k - 626001) (by omega)
                    rwa [show 626001 + (k - 626001) = k by omega] at this
                · by_cases hc8 : k < 628001
                  · have := allOk_sound 627001 1000 shard227 (k - 627001) (by omega)
                    rwa [show 627001 + (k - 627001) = k by omega] at this
                  · have := allOk_sound 628001 1000 shard228 (k - 628001) (by omega)
                    rwa [show 628001 + (k - 628001) = k by omega] at this
              · by_cases hc7 : k < 631001
                · by_cases hc8 : k < 630001
                  · have := allOk_sound 629001 1000 shard229 (k - 629001) (by omega)
                    rwa [show 629001 + (k - 629001) = k by omega] at this
                  · have := allOk_sound 630001 1000 shard230 (k - 630001) (by omega)
                    rwa [show 630001 + (k - 630001) = k by omega] at this
                · by_cases hc8 : k < 632001
                  · have := allOk_sound 631001 1000 shard231 (k - 631001) (by omega)
                    rwa [show 631001 + (k - 631001) = k by omega] at this
                  · by_cases hc9 : k < 633001
                    · have := allOk_sound 632001 1000 shard232 (k - 632001) (by omega)
                      rwa [show 632001 + (k - 632001) = k by omega] at this
                    · have := allOk_sound 633001 1000 shard233 (k - 633001) (by omega)
                      rwa [show 633001 + (k - 633001) = k by omega] at this
            · by_cases hc6 : k < 638001
              · by_cases hc7 : k < 636001
                · by_cases hc8 : k < 635001
                  · have := allOk_sound 634001 1000 shard234 (k - 634001) (by omega)
                    rwa [show 634001 + (k - 634001) = k by omega] at this
                  · have := allOk_sound 635001 1000 shard235 (k - 635001) (by omega)
                    rwa [show 635001 + (k - 635001) = k by omega] at this
                · by_cases hc8 : k < 637001
                  · have := allOk_sound 636001 1000 shard236 (k - 636001) (by omega)
                    rwa [show 636001 + (k - 636001) = k by omega] at this
                  · have := allOk_sound 637001 1000 shard237 (k - 637001) (by omega)
                    rwa [show 637001 + (k - 637001) = k by omega] at this
              · by_cases hc7 : k < 640001
                · by_cases hc8 : k < 639001
                  · have := allOk_sound 638001 1000 shard238 (k - 638001) (by omega)
                    rwa [show 638001 + (k - 638001) = k by omega] at this
                  · have := allOk_sound 639001 1000 shard239 (k - 639001) (by omega)
                    rwa [show 639001 + (k - 639001) = k by omega] at this
                · by_cases hc8 : k < 641001
                  · have := allOk_sound 640001 1000 shard240 (k - 640001) (by omega)
                    rwa [show 640001 + (k - 640001) = k by omega] at this
                  · by_cases hc9 : k < 642001
                    · have := allOk_sound 641001 1000 shard241 (k - 641001) (by omega)
                      rwa [show 641001 + (k - 641001) = k by omega] at this
                    · have := allOk_sound 642001 1000 shard242 (k - 642001) (by omega)
                      rwa [show 642001 + (k - 642001) = k by omega] at this
          · by_cases hc5 : k < 652001
            · by_cases hc6 : k < 647001
              · by_cases hc7 : k < 645001
                · by_cases hc8 : k < 644001
                  · have := allOk_sound 643001 1000 shard243 (k - 643001) (by omega)
                    rwa [show 643001 + (k - 643001) = k by omega] at this
                  · have := allOk_sound 644001 1000 shard244 (k - 644001) (by omega)
                    rwa [show 644001 + (k - 644001) = k by omega] at this
                · by_cases hc8 : k < 646001
                  · have := allOk_sound 645001 1000 shard245 (k - 645001) (by omega)
                    rwa [show 645001 + (k - 645001) = k by omega] at this
                  · have := allOk_sound 646001 1000 shard246 (k - 646001) (by omega)
                    rwa [show 646001 + (k - 646001) = k by omega] at this
              · by_cases hc7 : k < 649001
                · by_cases hc8 : k < 648001
                  · have := allOk_sound 647001 1000 shard247 (k - 647001) (by omega)
                    rwa [show 647001 + (k - 647001) = k by omega] at this
                  · have := allOk_sound 648001 1000 shard248 (k - 648001) (by omega)
                    rwa [show 648001 + (k - 648001) = k by omega] at this
                · by_cases hc8 : k < 650001
                  · have := allOk_sound 649001 1000 shard249 (k - 649001) (by omega)
                    rwa [show 649001 + (k - 649001) = k by omega] at this
                  · by_cases hc9 : k < 651001
                    · have := allOk_sound 650001 1000 shard250 (k - 650001) (by omega)
                      rwa [show 650001 + (k - 650001) = k by omega] at this
                    · have := allOk_sound 651001 1000 shard251 (k - 651001) (by omega)
                      rwa [show 651001 + (k - 651001) = k by omega] at this
            · by_cases hc6 : k < 657001
              · by_cases hc7 : k < 654001
                · by_cases hc8 : k < 653001
                  · have := allOk_sound 652001 1000 shard252 (k - 652001) (by omega)
                    rwa [show 652001 + (k - 652001) = k by omega] at this
                  · have := allOk_sound 653001 1000 shard253 (k - 653001) (by omega)
                    rwa [show 653001 + (k - 653001) = k by omega] at this
                · by_cases hc8 : k < 655001
                  · have := allOk_sound 654001 1000 shard254 (k - 654001) (by omega)
                    rwa [show 654001 + (k - 654001) = k by omega] at this
                  · by_cases hc9 : k < 656001
                    · have := allOk_sound 655001 1000 shard255 (k - 655001) (by omega)
                      rwa [show 655001 + (k - 655001) = k by omega] at this
                    · have := allOk_sound 656001 1000 shard256 (k - 656001) (by omega)
                      rwa [show 656001 + (k - 656001) = k by omega] at this
              · by_cases hc7 : k < 659001
                · by_cases hc8 : k < 658001
                  · have := allOk_sound 657001 1000 shard257 (k - 657001) (by omega)
                    rwa [show 657001 + (k - 657001) = k by omega] at this
                  · have := allOk_sound 658001 1000 shard258 (k - 658001) (by omega)
                    rwa [show 658001 + (k - 658001) = k by omega] at this
                · by_cases hc8 : k < 660001
                  · have := allOk_sound 659001 1000 shard259 (k - 659001) (by omega)
                    rwa [show 659001 + (k - 659001) = k by omega] at this
                  · by_cases hc9 : k < 661001
                    · have := allOk_sound 660001 1000 shard260 (k - 660001) (by omega)
                      rwa [show 660001 + (k - 660001) = k by omega] at this
                    · have := allOk_sound 661001 1000 shard261 (k - 661001) (by omega)
                      rwa [show 661001 + (k - 661001) = k by omega] at this
        · by_cases hc4 : k < 681001
          · by_cases hc5 : k < 671001
            · by_cases hc6 : k < 666001
              · by_cases hc7 : k < 664001
                · by_cases hc8 : k < 663001
                  · have := allOk_sound 662001 1000 shard262 (k - 662001) (by omega)
                    rwa [show 662001 + (k - 662001) = k by omega] at this
                  · have := allOk_sound 663001 1000 shard263 (k - 663001) (by omega)
                    rwa [show 663001 + (k - 663001) = k by omega] at this
                · by_cases hc8 : k < 665001
                  · have := allOk_sound 664001 1000 shard264 (k - 664001) (by omega)
                    rwa [show 664001 + (k - 664001) = k by omega] at this
                  · have := allOk_sound 665001 1000 shard265 (k - 665001) (by omega)
                    rwa [show 665001 + (k - 665001) = k by omega] at this
              · by_cases hc7 : k < 668001
                · by_cases hc8 : k < 667001
                  · have := allOk_sound 666001 1000 shard266 (k - 666001) (by omega)
                    rwa [show 666001 + (k - 666001) = k by omega] at this
                  · have := allOk_sound 667001 1000 shard267 (k - 667001) (by omega)
                    rwa [show 667001 + (k - 667001) = k by omega] at this
                · by_cases hc8 : k < 669001
                  · have := allOk_sound 668001 1000 shard268 (k - 668001) (by omega)
                    rwa [show 668001 + (k - 668001) = k by omega] at this
                  · by_cases hc9 : k < 670001
                    · have := allOk_sound 669001 1000 shard269 (k - 669001) (by omega)
                      rwa [show 669001 + (k - 669001) = k by omega] at this
                    · have := allOk_sound 670001 1000 shard270 (k - 670001) (by omega)
                      rwa [show 670001 + (k - 670001) = k by omega] at this
            · by_cases hc6 : k < 676001
              · by_cases hc7 : k < 673001
                · by_cases hc8 : k < 672001
                  · have := allOk_sound 671001 1000 shard271 (k - 671001) (by omega)
                    rwa [show 671001 + (k - 671001) = k by omega] at this
                  · have := allOk_sound 672001 1000 shard272 (k - 672001) (by omega)
                    rwa [show 672001 + (k - 672001) = k by omega] at this
                · by_cases hc8 : k < 674001
                  · have := allOk_sound 673001 1000 shard273 (k - 673001) (by omega)
                    rwa [show 673001 + (k - 673001) = k by omega] at this
                  · by_cases hc9 : k < 675001
                    · have := allOk_sound 674001 1000 shard274 (k - 674001) (by omega)
                      rwa [show 674001 + (k - 674001) = k by omega] at this
                    · have := allOk_sound 675001 1000 shard275 (k - 675001) (by omega)
                      rwa [show 675001 + (k - 675001) = k by omega] at this
              · by_cases hc7 : k < 678001
                · by_cases hc8 : k < 677001
                  · have := allOk_sound 676001 1000 shard276 (k - 676001) (by omega)
                    rwa [show 676001 + (k - 676001) = k by omega] at this
                  · have := allOk_sound 677001 1000 shard277 (k - 677001) (by omega)
                    rwa [show 677001 + (k - 677001) = k by omega] at this
                · by_cases hc8 : k < 679001
                  · have := allOk_sound 678001 1000 shard278 (k - 678001) (by omega)
                    rwa [show 678001 + (k - 678001) = k by omega] at this
                  · by_cases hc9 : k < 680001
                    · have := allOk_sound 679001 1000 shard279 (k - 679001) (by omega)
                      rwa [show 679001 + (k - 679001) = k by omega] at this
                    · have := allOk_sound 680001 1000 shard280 (k - 680001) (by omega)
                      rwa [show 680001 + (k - 680001) = k by omega] at this
          · by_cases hc5 : k < 690001
            · by_cases hc6 : k < 685001
              · by_cases hc7 : k < 683001
                · by_cases hc8 : k < 682001
                  · have := allOk_sound 681001 1000 shard281 (k - 681001) (by omega)
                    rwa [show 681001 + (k - 681001) = k by omega] at this
                  · have := allOk_sound 682001 1000 shard282 (k - 682001) (by omega)
                    rwa [show 682001 + (k - 682001) = k by omega] at this
                · by_cases hc8 : k < 684001
                  · have := allOk_sound 683001 1000 shard283 (k - 683001) (by omega)
                    rwa [show 683001 + (k - 683001) = k by omega] at this
                  · have := allOk_sound 684001 1000 shard284 (k - 684001) (by omega)
                    rwa [show 684001 + (k - 684001) = k by omega] at this
              · by_cases hc7 : k < 687001
                · by_cases hc8 : k < 686001
                  · have := allOk_sound 685001 1000 shard285 (k - 685001) (by omega)
                    rwa [show 685001 + (k - 685001) = k by omega] at this
                  · have := allOk_sound 686001 1000 shard286 (k - 686001) (by omega)
                    rwa [show 686001 + (k - 686001) = k by omega] at this
                · by_cases hc8 : k < 688001
                  · have := allOk_sound 687001 1000 shard287 (k - 687001) (by omega)
                    rwa [show 687001 + (k - 687001) = k by omega] at this
                  · by_cases hc9 : k < 689001
                    · have := allOk_sound 688001 1000 shard288 (k - 688001) (by omega)
                      rwa [show 688001 + (k - 688001) = k by omega] at this
                    · have := allOk_sound 689001 1000 shard289 (k - 689001) (by omega)
                      rwa [show 689001 + (k - 689001) = k by omega] at this
            · by_cases hc6 : k < 695001
              · by_cases hc7 : k < 692001
                · by_cases hc8 : k < 691001
                  · have := allOk_sound 690001 1000 shard290 (k - 690001) (by omega)
                    rwa [show 690001 + (k - 690001) = k by omega] at this
                  · have := allOk_sound 691001 1000 shard291 (k - 691001) (by omega)
                    rwa [show 691001 + (k - 691001) = k by omega] at this
                · by_cases hc8 : k < 693001
                  · have := allOk_sound 692001 1000 shard292 (k - 692001) (by omega)
                    rwa [show 692001 + (k - 692001) = k by omega] at this
                  · by_cases hc9 : k < 694001
                    · have := allOk_sound 693001 1000 shard293 (k - 693001) (by omega)
                      rwa [show 693001 + (k - 693001) = k by omega] at this
                    · have := allOk_sound 694001 1000 shard294 (k - 694001) (by omega)
                      rwa [show 694001 + (k - 694001) = k by omega] at this
              · by_cases hc7 : k < 697001
                · by_cases hc8 : k < 696001
                  · have := allOk_sound 695001 1000 shard295 (k - 695001) (by omega)
                    rwa [show 695001 + (k - 695001) = k by omega] at this
                  · have := allOk_sound 696001 1000 shard296 (k - 696001) (by omega)
                    rwa [show 696001 + (k - 696001) = k by omega] at this
                · by_cases hc8 : k < 698001
                  · have := allOk_sound 697001 1000 shard297 (k - 697001) (by omega)
                    rwa [show 697001 + (k - 697001) = k by omega] at this
                  · by_cases hc9 : k < 699001
                    · have := allOk_sound 698001 1000 shard298 (k - 698001) (by omega)
                      rwa [show 698001 + (k - 698001) = k by omega] at this
                    · have := allOk_sound 699001 1000 shard299 (k - 699001) (by omega)
                      rwa [show 699001 + (k - 699001) = k by omega] at this
  · by_cases hc1 : k < 850001
    · by_cases hc2 : k < 775001
      · by_cases hc3 : k < 737001
        · by_cases hc4 : k < 718001
          · by_cases hc5 : k < 709001
            · by_cases hc6 : k < 704001
              · by_cases hc7 : k < 702001
                · by_cases hc8 : k < 701001
                  · have := allOk_sound 700001 1000 shard300 (k - 700001) (by omega)
                    rwa [show 700001 + (k - 700001) = k by omega] at this
                  · have := allOk_sound 701001 1000 shard301 (k - 701001) (by omega)
                    rwa [show 701001 + (k - 701001) = k by omega] at this
                · by_cases hc8 : k < 703001
                  · have := allOk_sound 702001 1000 shard302 (k - 702001) (by omega)
                    rwa [show 702001 + (k - 702001) = k by omega] at this
                  · have := allOk_sound 703001 1000 shard303 (k - 703001) (by omega)
                    rwa [show 703001 + (k - 703001) = k by omega] at this
              · by_cases hc7 : k < 706001
                · by_cases hc8 : k < 705001
                  · have := allOk_sound 704001 1000 shard304 (k - 704001) (by omega)
                    rwa [show 704001 + (k - 704001) = k by omega] at this
                  · have := allOk_sound 705001 1000 shard305 (k - 705001) (by omega)
                    rwa [show 705001 + (k - 705001) = k by omega] at this
                · by_cases hc8 : k < 707001
                  · have := allOk_sound 706001 1000 shard306 (k - 706001) (by omega)
                    rwa [show 706001 + (k - 706001) = k by omega] at this
                  · by_cases hc9 : k < 708001
                    · have := allOk_sound 707001 1000 shard307 (k - 707001) (by omega)
                      rwa [show 707001 + (k - 707001) = k by omega] at this
                    · have := allOk_sound 708001 1000 shard308 (k - 708001) (by omega)
                      rwa [show 708001 + (k - 708001) = k by omega] at this
            · by_cases hc6 : k < 713001
              · by_cases hc7 : k < 711001
                · by_cases hc8 : k < 710001
                  · have := allOk_sound 709001 1000 shard309 (k - 709001) (by omega)
                    rwa [show 709001 + (k - 709001) = k by omega] at this
                  · have := allOk_sound 710001 1000 shard310 (k - 710001) (by omega)
                    rwa [show 710001 + (k - 710001) = k by omega] at this
                · by_cases hc8 : k < 712001
                  · have := allOk_sound 711001 1000 shard311 (k - 711001) (by omega)
                    rwa [show 711001 + (k - 711001) = k by omega] at this
                  · have := allOk_sound 712001 1000 shard312 (k - 712001) (by omega)
                    rwa [show 712001 + (k - 712001) = k by omega] at this
              · by_cases hc7 : k < 715001
                · by_cases hc8 : k < 714001
                  · have := allOk_sound 713001 1000 shard313 (k - 713001) (by omega)
                    rwa [show 713001 + (k - 713001) = k by omega] at this
                  · have := allOk_sound 714001 1000 shard314 (k - 714001) (by omega)
                    rwa [show 714001 + (k - 714001) = k by omega] at this
                · by_cases hc8 : k < 716001
                  · have := allOk_sound 715001 1000 shard315 (k - 715001) (by omega)
                    rwa [show 715001 + (k - 715001) = k by omega] at this
                  · by_cases hc9 : k < 717001
                    · have := allOk_sound 716001 1000 shard316 (k - 716001) (by omega)
                      rwa [show 716001 + (k - 716001) = k by omega] at this
                    · have := allOk_sound 717001 1000 shard317 (k - 717001) (by omega)
                      rwa [show 717001 + (k - 717001) = k by omega] at this
          · by_cases hc5 : k < 727001
            · by_cases hc6 : k < 722001
              · by_cases hc7 : k < 720001
                · by_cases hc8 : k < 719001
                  · have := allOk_sound 718001 1000 shard318 (k - 718001) (by omega)
                    rwa [show 718001 + (k - 718001) = k by omega] at this
                  · have := allOk_sound 719001 1000 shard319 (k - 719001) (by omega)
                    rwa [show 719001 + (k - 719001) = k by omega] at this
                · by_cases hc8 : k < 721001
                  · have := allOk_sound 720001 1000 shard320 (k - 720001) (by omega)
                    rwa [show 720001 + (k - 720001) = k by omega] at this
                  · have := allOk_sound 721001 1000 shard321 (k - 721001) (by omega)
                    rwa [show 721001 + (k - 721001) = k by omega] at this
              · by_cases hc7 : k < 724001
                · by_cases hc8 : k < 723001
                  · have := allOk_sound 722001 1000 shard322 (k - 722001) (by omega)
                    rwa [show 722001 + (k - 722001) = k by omega] at this
                  · have := allOk_sound 723001 1000 shard323 (k - 723001) (by omega)
                    rwa [show 723001 + (k - 723001) = k by omega] at this
                · by_cases hc8 : k < 725001
                  · have := allOk_sound 724001 1000 shard324 (k - 724001) (by omega)
                    rwa [show 724001 + (k - 724001) = k by omega] at this
                  · by_cases hc9 : k < 726001
                    · have := allOk_sound 725001 1000 shard325 (k - 725001) (by omega)
                      rwa [show 725001 + (k - 725001) = k by omega] at this
                    · have := allOk_sound 726001 1000 shard326 (k - 726001) (by omega)
                      rwa [show 726001 + (k - 726001) = k by omega] at this
            · by_cases hc6 : k < 732001
              · by_cases hc7 : k < 729001
                · by_cases hc8 : k < 728001
                  · have := allOk_sound 727001 1000 shard327 (k - 727001) (by omega)
                    rwa [show 727001 + (k - 727001) = k by omega] at this
                  · have := allOk_sound 728001 1000 shard328 (k - 728001) (by omega)
                    rwa [show 728001 + (k - 728001) = k by omega] at this
                · by_cases hc8 : k < 730001
                  · have := allOk_sound 729001 1000 shard329 (k - 729001) (by omega)
                    rwa [show 729001 + (k - 729001) = k by omega] at this
                  · by_cases hc9 : k < 731001
                    · have := allOk_sound 730001 1000 shard330 (k - 730001) (by omega)
                      rwa [show 730001 + (k - 730001) = k by omega] at this
                    · have := allOk_sound 731001 1000 shard331 (k - 731001) (by omega)
                      rwa [show 731001 + (k - 731001) = k by omega] at this
              · by_cases hc7 : k < 734001
                · by_cases hc8 : k < 733001
                  · have := allOk_sound 732001 1000 shard332 (k - 732001) (by omega)
                    rwa [show 732001 + (k - 732001) = k by omega] at this
                  · have := allOk_sound 733001 1000 shard333 (k - 733001) (by omega)
                    rwa [show 733001 + (k - 733001) = k by omega] at this
                · by_cases hc8 : k < 735001
                  · have := allOk_sound 734001 1000 shard334 (k - 734001) (by omega)
                    rwa [show 734001 + (k - 734001) = k by omega] at this
                  · by_cases hc9 : k < 736001
                    · have := allOk_sound 735001 1000 shard335 (k - 735001) (by omega)
                      rwa [show 735001 + (k - 735001) = k by omega] at this
                    · have := allOk_sound 736001 1000 shard336 (k - 736001) (by omega)
                      rwa [show 736001 + (k - 736001) = k by omega] at this
        · by_cases hc4 : k < 756001
          · by_cases hc5 : k < 746001
            · by_cases hc6 : k < 741001
              · by_cases hc7 : k < 739001
                · by_cases hc8 : k < 738001
                  · have := allOk_sound 737001 1000 shard337 (k - 737001) (by omega)
                    rwa [show 737001 + (k - 737001) = k by omega] at this
                  · have := allOk_sound 738001 1000 shard338 (k - 738001) (by omega)
                    rwa [show 738001 + (k - 738001) = k by omega] at this
                · by_cases hc8 : k < 740001
                  · have := allOk_sound 739001 1000 shard339 (k - 739001) (by omega)
                    rwa [show 739001 + (k - 739001) = k by omega] at this
                  · have := allOk_sound 740001 1000 shard340 (k - 740001) (by omega)
                    rwa [show 740001 + (k - 740001) = k by omega] at this
              · by_cases hc7 : k < 743001
                · by_cases hc8 : k < 742001
                  · have := allOk_sound 741001 1000 shard341 (k - 741001) (by omega)
                    rwa [show 741001 + (k - 741001) = k by omega] at this
                  · have := allOk_sound 742001 1000 shard342 (k - 742001) (by omega)
                    rwa [show 742001 + (k - 742001) = k by omega] at this
                · by_cases hc8 : k < 744001
                  · have := allOk_sound 743001 1000 shard343 (k - 743001) (by omega)
                    rwa [show 743001 + (k - 743001) = k by omega] at this
                  · by_cases hc9 : k < 745001
                    · have := allOk_sound 744001 1000 shard344 (k - 744001) (by omega)
                      rwa [show 744001 + (k - 744001) = k by omega] at this
                    · have := allOk_sound 745001 1000 shard345 (k - 745001) (by omega)
                      rwa [show 745001 + (k - 745001) = k by omega] at this
            · by_cases hc6 : k < 751001
              · by_cases hc7 : k < 748001
                · by_cases hc8 : k < 747001
                  · have := allOk_sound 746001 1000 shard346 (k - 746001) (by omega)
                    rwa [show 746001 + (k - 746001) = k by omega] at this
                  · have := allOk_sound 747001 1000 shard347 (k - 747001) (by omega)
                    rwa [show 747001 + (k - 747001) = k by omega] at this
                · by_cases hc8 : k < 749001
                  · have := allOk_sound 748001 1000 shard348 (k - 748001) (by omega)
                    rwa [show 748001 + (k - 748001) = k by omega] at this
                  · by_cases hc9 : k < 750001
                    · have := allOk_sound 749001 1000 shard349 (k - 749001) (by omega)
                      rwa [show 749001 + (k - 749001) = k by omega] at this
                    · have := allOk_sound 750001 1000 shard350 (k - 750001) (by omega)
                      rwa [show 750001 + (k - 750001) = k by omega] at this
              · by_cases hc7 : k < 753001
                · by_cases hc8 : k < 752001
                  · have := allOk_sound 751001 1000 shard351 (k - 751001) (by omega)
                    rwa [show 751001 + (k - 751001) = k by omega] at this
                  · have := allOk_sound 752001 1000 shard352 (k - 752001) (by omega)
                    rwa [show 752001 + (k - 752001) = k by omega] at this
                · by_cases hc8 : k < 754001
                  · have := allOk_sound 753001 1000 shard353 (k - 753001) (by omega)
                    rwa [show 753001 + (k - 753001) = k by omega] at this
                  · by_cases hc9 : k < 755001
                    · have := allOk_sound 754001 1000 shard354 (k - 754001) (by omega)
                      rwa [show 754001 + (k - 754001) = k by omega] at this
                    · have := allOk_sound 755001 1000 shard355 (k - 755001) (by omega)
                      rwa [show 755001 + (k - 755001) = k by omega] at this
          · by_cases hc5 : k < 765001
            · by_cases hc6 : k < 760001
              · by_cases hc7 : k < 758001
                · by_cases hc8 : k < 757001
                  · have := allOk_sound 756001 1000 shard356 (k - 756001) (by omega)
                    rwa [show 756001 + (k - 756001) = k by omega] at this
                  · have := allOk_sound 757001 1000 shard357 (k - 757001) (by omega)
                    rwa [show 757001 + (k - 757001) = k by omega] at this
                · by_cases hc8 : k < 759001
                  · have := allOk_sound 758001 1000 shard358 (k - 758001) (by omega)
                    rwa [show 758001 + (k - 758001) = k by omega] at this
                  · have := allOk_sound 759001 1000 shard359 (k - 759001) (by omega)
                    rwa [show 759001 + (k - 759001) = k by omega] at this
              · by_cases hc7 : k < 762001
                · by_cases hc8 : k < 761001
                  · have := allOk_sound 760001 1000 shard360 (k - 760001) (by omega)
                    rwa [show 760001 + (k - 760001) = k by omega] at this
                  · have := allOk_sound 761001 1000 shard361 (k - 761001) (by omega)
                    rwa [show 761001 + (k - 761001) = k by omega] at this
                · by_cases hc8 : k < 763001
                  · have := allOk_sound 762001 1000 shard362 (k - 762001) (by omega)
                    rwa [show 762001 + (k - 762001) = k by omega] at this
                  · by_cases hc9 : k < 764001
                    · have := allOk_sound 763001 1000 shard363 (k - 763001) (by omega)
                      rwa [show 763001 + (k - 763001) = k by omega] at this
                    · have := allOk_sound 764001 1000 shard364 (k - 764001) (by omega)
                      rwa [show 764001 + (k - 764001) = k by omega] at this
            · by_cases hc6 : k < 770001
              · by_cases hc7 : k < 767001
                · by_cases hc8 : k < 766001
                  · have := allOk_sound 765001 1000 shard365 (k - 765001) (by omega)
                    rwa [show 765001 + (k - 765001) = k by omega] at this
                  · have := allOk_sound 766001 1000 shard366 (k - 766001) (by omega)
                    rwa [show 766001 + (k - 766001) = k by omega] at this
                · by_cases hc8 : k < 768001
                  · have := allOk_sound 767001 1000 shard367 (k - 767001) (by omega)
                    rwa [show 767001 + (k - 767001) = k by omega] at this
                  · by_cases hc9 : k < 769001
                    · have := allOk_sound 768001 1000 shard368 (k - 768001) (by omega)
                      rwa [show 768001 + (k - 768001) = k by omega] at this
                    · have := allOk_sound 769001 1000 shard369 (k - 769001) (by omega)
                      rwa [show 769001 + (k - 769001) = k by omega] at this
              · by_cases hc7 : k < 772001
                · by_cases hc8 : k < 771001
                  · have := allOk_sound 770001 1000 shard370 (k - 770001) (by omega)
                    rwa [show 770001 + (k - 770001) = k by omega] at this
                  · have := allOk_sound 771001 1000 shard371 (k - 771001) (by omega)
                    rwa [show 771001 + (k - 771001) = k by omega] at this
                · by_cases hc8 : k < 773001
                  · have := allOk_sound 772001 1000 shard372 (k - 772001) (by omega)
                    rwa [show 772001 + (k - 772001) = k by omega] at this
                  · by_cases hc9 : k < 774001
                    · have := allOk_sound 773001 1000 shard373 (k - 773001) (by omega)
                      rwa [show 773001 + (k - 773001) = k by omega] at this
                    · have := allOk_sound 774001 1000 shard374 (k - 774001) (by omega)
                      rwa [show 774001 + (k - 774001) = k by omega] at this
      · by_cases hc3 : k < 812001
        · by_cases hc4 : k < 793001
          · by_cases hc5 : k < 784001
            · by_cases hc6 : k < 779001
              · by_cases hc7 : k < 777001
                · by_cases hc8 : k < 776001
                  · have := allOk_sound 775001 1000 shard375 (k - 775001) (by omega)
                    rwa [show 775001 + (k - 775001) = k by omega] at this
                  · have := allOk_sound 776001 1000 shard376 (k - 776001) (by omega)
                    rwa [show 776001 + (k - 776001) = k by omega] at this
                · by_cases hc8 : k < 778001
                  · have := allOk_sound 777001 1000 shard377 (k - 777001) (by omega)
                    rwa [show 777001 + (k - 777001) = k by omega] at this
                  · have := allOk_sound 778001 1000 shard378 (k - 778001) (by omega)
                    rwa [show 778001 + (k - 778001) = k by omega] at this
              · by_cases hc7 : k < 781001
                · by_cases hc8 : k < 780001
                  · have := allOk_sound 779001 1000 shard379 (k - 779001) (by omega)
                    rwa [show 779001 + (k - 779001) = k by omega] at this
                  · have := allOk_sound 780001 1000 shard380 (k - 780001) (by omega)
                    rwa [show 780001 + (k - 780001) = k by omega] at this
                · by_cases hc8 : k < 782001
                  · have := allOk_sound 781001 1000 shard381 (k - 781001) (by omega)
                    rwa [show 781001 + (k - 781001) = k by omega] at this
                  · by_cases hc9 : k < 783001
                    · have := allOk_sound 782001 1000 shard382 (k - 782001) (by omega)
                      rwa [show 782001 + (k - 782001) = k by omega] at this
                    · have := allOk_sound 783001 1000 shard383 (k - 783001) (by omega)
                      rwa [show 783001 + (k - 783001) = k by omega] at this
            · by_cases hc6 : k < 788001
              · by_cases hc7 : k < 786001
                · by_cases hc8 : k < 785001
                  · have := allOk_sound 784001 1000 shard384 (k - 784001) (by omega)
                    rwa [show 784001 + (k - 784001) = k by omega] at this
                  · have := allOk_sound 785001 1000 shard385 (k - 785001) (by omega)
                    rwa [show 785001 + (k - 785001) = k by omega] at this
                · by_cases hc8 : k < 787001
                  · have := allOk_sound 786001 1000 shard386 (k - 786001) (by omega)
                    rwa [show 786001 + (k - 786001) = k by omega] at this
                  · have := allOk_sound 787001 1000 shard387 (k - 787001) (by omega)
                    rwa [show 787001 + (k - 787001) = k by omega] at this
              · by_cases hc7 : k < 790001
                · by_cases hc8 : k < 789001
                  · have := allOk_sound 788001 1000 shard388 (k - 788001) (by omega)
                    rwa [show 788001 + (k - 788001) = k by omega] at this
                  · have := allOk_sound 789001 1000 shard389 (k - 789001) (by omega)
                    rwa [show 789001 + (k - 789001) = k by omega] at this
                · by_cases hc8 : k < 791001
                  · have := allOk_sound 790001 1000 shard390 (k - 790001) (by omega)
                    rwa [show 790001 + (k - 790001) = k by omega] at this
                  · by_cases hc9 : k < 792001
                    · have := allOk_sound 791001 1000 shard391 (k - 791001) (by omega)
                      rwa [show 791001 + (k - 791001) = k by omega] at this
                    · have := allOk_sound 792001 1000 shard392 (k - 792001) (by omega)
                      rwa [show 792001 + (k - 792001) = k by omega] at this
          · by_cases hc5 : k < 802001
            · by_cases hc6 : k < 797001
              · by_cases hc7 : k < 795001
                · by_cases hc8 : k < 794001
                  · have := allOk_sound 793001 1000 shard393 (k - 793001) (by omega)
                    rwa [show 793001 + (k - 793001) = k by omega] at this
                  · have := allOk_sound 794001 1000 shard394 (k - 794001) (by omega)
                    rwa [show 794001 + (k - 794001) = k by omega] at this
                · by_cases hc8 : k < 796001
                  · have := allOk_sound 795001 1000 shard395 (k - 795001) (by omega)
                    rwa [show 795001 + (k - 795001) = k by omega] at this
                  · have := allOk_sound 796001 1000 shard396 (k - 796001) (by omega)
                    rwa [show 796001 + (k - 796001) = k by omega] at this
              · by_cases hc7 : k < 799001
                · by_cases hc8 : k < 798001
                  · have := allOk_sound 797001 1000 shard397 (k - 797001) (by omega)
                    rwa [show 797001 + (k - 797001) = k by omega] at this
                  · have := allOk_sound 798001 1000 shard398 (k - 798001) (by omega)
                    rwa [show 798001 + (k - 798001) = k by omega] at this
                · by_cases hc8 : k < 800001
                  · have := allOk_sound 799001 1000 shard399 (k - 799001) (by omega)
                    rwa [show 799001 + (k - 799001) = k by omega] at this
                  · by_cases hc9 : k < 801001
                    · have := allOk_sound 800001 1000 shard400 (k - 800001) (by omega)
                      rwa [show 800001 + (k - 800001) = k by omega] at this
                    · have := allOk_sound 801001 1000 shard401 (k - 801001) (by omega)
                      rwa [show 801001 + (k - 801001) = k by omega] at this
            · by_cases hc6 : k < 807001
              · by_cases hc7 : k < 804001
                · by_cases hc8 : k < 803001
                  · have := allOk_sound 802001 1000 shard402 (k - 802001) (by omega)
                    rwa [show 802001 + (k - 802001) = k by omega] at this
                  · have := allOk_sound 803001 1000 shard403 (k - 803001) (by omega)
                    rwa [show 803001 + (k - 803001) = k by omega] at this
                · by_cases hc8 : k < 805001
                  · have := allOk_sound 804001 1000 shard404 (k - 804001) (by omega)
                    rwa [show 804001 + (k - 804001) = k by omega] at this
                  · by_cases hc9 : k < 806001
                    · have := allOk_sound 805001 1000 shard405 (k - 805001) (by omega)
                      rwa [show 805001 + (k - 805001) = k by omega] at this
                    · have := allOk_sound 806001 1000 shard406 (k - 806001) (by omega)
                      rwa [show 806001 + (k - 806001) = k by omega] at this
              · by_cases hc7 : k < 809001
                · by_cases hc8 : k < 808001
                  · have := allOk_sound 807001 1000 shard407 (k - 807001) (by omega)
                    rwa [show 807001 + (k - 807001) = k by omega] at this
                  · have := allOk_sound 808001 1000 shard408 (k - 808001) (by omega)
                    rwa [show 808001 + (k - 808001) = k by omega] at this
                · by_cases hc8 : k < 810001
                  · have := allOk_sound 809001 1000 shard409 (k - 809001) (by omega)
                    rwa [show 809001 + (k - 809001) = k by omega] at this
                  · by_cases hc9 : k < 811001
                    · have := allOk_sound 810001 1000 shard410 (k - 810001) (by omega)
                      rwa [show 810001 + (k - 810001) = k by omega] at this
                    · have := allOk_sound 811001 1000 shard411 (k - 811001) (by omega)
                      rwa [show 811001 + (k - 811001) = k by omega] at this
        · by_cases hc4 : k < 831001
          · by_cases hc5 : k < 821001
            · by_cases hc6 : k < 816001
              · by_cases hc7 : k < 814001
                · by_cases hc8 : k < 813001
                  · have := allOk_sound 812001 1000 shard412 (k - 812001) (by omega)
                    rwa [show 812001 + (k - 812001) = k by omega] at this
                  · have := allOk_sound 813001 1000 shard413 (k - 813001) (by omega)
                    rwa [show 813001 + (k - 813001) = k by omega] at this
                · by_cases hc8 : k < 815001
                  · have := allOk_sound 814001 1000 shard414 (k - 814001) (by omega)
                    rwa [show 814001 + (k - 814001) = k by omega] at this
                  · have := allOk_sound 815001 1000 shard415 (k - 815001) (by omega)
                    rwa [show 815001 + (k - 815001) = k by omega] at this
              · by_cases hc7 : k < 818001
                · by_cases hc8 : k < 817001
                  · have := allOk_sound 816001 1000 shard416 (k - 816001) (by omega)
                    rwa [show 816001 + (k - 816001) = k by omega] at this
                  · have := allOk_sound 817001 1000 shard417 (k - 817001) (by omega)
                    rwa [show 817001 + (k - 817001) = k by omega] at this
                · by_cases hc8 : k < 819001
                  · have := allOk_sound 818001 1000 shard418 (k - 818001) (by omega)
                    rwa [show 818001 + (k - 818001) = k by omega] at this
                  · by_cases hc9 : k < 820001
                    · have := allOk_sound 819001 1000 shard419 (k - 819001) (by omega)
                      rwa [show 819001 + (k - 819001) = k by omega] at this
                    · have := allOk_sound 820001 1000 shard420 (k - 820001) (by omega)
                      rwa [show 820001 + (k - 820001) = k by omega] at this
            · by_cases hc6 : k < 826001
              · by_cases hc7 : k < 823001
                · by_cases hc8 : k < 822001
                  · have := allOk_sound 821001 1000 shard421 (k - 821001) (by omega)
                    rwa [show 821001 + (k - 821001) = k by omega] at this
                  · have := allOk_sound 822001 1000 shard422 (k - 822001) (by omega)
                    rwa [show 822001 + (k - 822001) = k by omega] at this
                · by_cases hc8 : k < 824001
                  · have := allOk_sound 823001 1000 shard423 (k - 823001) (by omega)
                    rwa [show 823001 + (k - 823001) = k by omega] at this
                  · by_cases hc9 : k < 825001
                    · have := allOk_sound 824001 1000 shard424 (k - 824001) (by omega)
                      rwa [show 824001 + (k - 824001) = k by omega] at this
                    · have := allOk_sound 825001 1000 shard425 (k - 825001) (by omega)
                      rwa [show 825001 + (k - 825001) = k by omega] at this
              · by_cases hc7 : k < 828001
                · by_cases hc8 : k < 827001
                  · have := allOk_sound 826001 1000 shard426 (k - 826001) (by omega)
                    rwa [show 826001 + (k - 826001) = k by omega] at this
                  · have := allOk_sound 827001 1000 shard427 (k - 827001) (by omega)
                    rwa [show 827001 + (k - 827001) = k by omega] at this
                · by_cases hc8 : k < 829001
                  · have := allOk_sound 828001 1000 shard428 (k - 828001) (by omega)
                    rwa [show 828001 + (k - 828001) = k by omega] at this
                  · by_cases hc9 : k < 830001
                    · have := allOk_sound 829001 1000 shard429 (k - 829001) (by omega)
                      rwa [show 829001 + (k - 829001) = k by omega] at this
                    · have := allOk_sound 830001 1000 shard430 (k - 830001) (by omega)
                      rwa [show 830001 + (k - 830001) = k by omega] at this
          · by_cases hc5 : k < 840001
            · by_cases hc6 : k < 835001
              · by_cases hc7 : k < 833001
                · by_cases hc8 : k < 832001
                  · have := allOk_sound 831001 1000 shard431 (k - 831001) (by omega)
                    rwa [show 831001 + (k - 831001) = k by omega] at this
                  · have := allOk_sound 832001 1000 shard432 (k - 832001) (by omega)
                    rwa [show 832001 + (k - 832001) = k by omega] at this
                · by_cases hc8 : k < 834001
                  · have := allOk_sound 833001 1000 shard433 (k - 833001) (by omega)
                    rwa [show 833001 + (k - 833001) = k by omega] at this
                  · have := allOk_sound 834001 1000 shard434 (k - 834001) (by omega)
                    rwa [show 834001 + (k - 834001) = k by omega] at this
              · by_cases hc7 : k < 837001
                · by_cases hc8 : k < 836001
                  · have := allOk_sound 835001 1000 shard435 (k - 835001) (by omega)
                    rwa [show 835001 + (k - 835001) = k by omega] at this
                  · have := allOk_sound 836001 1000 shard436 (k - 836001) (by omega)
                    rwa [show 836001 + (k - 836001) = k by omega] at this
                · by_cases hc8 : k < 838001
                  · have := allOk_sound 837001 1000 shard437 (k - 837001) (by omega)
                    rwa [show 837001 + (k - 837001) = k by omega] at this
                  · by_cases hc9 : k < 839001
                    · have := allOk_sound 838001 1000 shard438 (k - 838001) (by omega)
                      rwa [show 838001 + (k - 838001) = k by omega] at this
                    · have := allOk_sound 839001 1000 shard439 (k - 839001) (by omega)
                      rwa [show 839001 + (k - 839001) = k by omega] at this
            · by_cases hc6 : k < 845001
              · by_cases hc7 : k < 842001
                · by_cases hc8 : k < 841001
                  · have := allOk_sound 840001 1000 shard440 (k - 840001) (by omega)
                    rwa [show 840001 + (k - 840001) = k by omega] at this
                  · have := allOk_sound 841001 1000 shard441 (k - 841001) (by omega)
                    rwa [show 841001 + (k - 841001) = k by omega] at this
                · by_cases hc8 : k < 843001
                  · have := allOk_sound 842001 1000 shard442 (k - 842001) (by omega)
                    rwa [show 842001 + (k - 842001) = k by omega] at this
                  · by_cases hc9 : k < 844001
                    · have := allOk_sound 843001 1000 shard443 (k - 843001) (by omega)
                      rwa [show 843001 + (k - 843001) = k by omega] at this
                    · have := allOk_sound 844001 1000 shard444 (k - 844001) (by omega)
                      rwa [show 844001 + (k - 844001) = k by omega] at this
              · by_cases hc7 : k < 847001
                · by_cases hc8 : k < 846001
                  · have := allOk_sound 845001 1000 shard445 (k - 845001) (by omega)
                    rwa [show 845001 + (k - 845001) = k by omega] at this
                  · have := allOk_sound 846001 1000 shard446 (k - 846001) (by omega)
                    rwa [show 846001 + (k - 846001) = k by omega] at this
                · by_cases hc8 : k < 848001
                  · have := allOk_sound 847001 1000 shard447 (k - 847001) (by omega)
                    rwa [show 847001 + (k - 847001) = k by omega] at this
                  · by_cases hc9 : k < 849001
                    · have := allOk_sound 848001 1000 shard448 (k - 848001) (by omega)
                      rwa [show 848001 + (k - 848001) = k by omega] at this
                    · have := allOk_sound 849001 1000 shard449 (k - 849001) (by omega)
                      rwa [show 849001 + (k - 849001) = k by omega] at this
    · by_cases hc2 : k < 925001
      · by_cases hc3 : k < 887001
        · by_cases hc4 : k < 868001
          · by_cases hc5 : k < 859001
            · by_cases hc6 : k < 854001
              · by_cases hc7 : k < 852001
                · by_cases hc8 : k < 851001
                  · have := allOk_sound 850001 1000 shard450 (k - 850001) (by omega)
                    rwa [show 850001 + (k - 850001) = k by omega] at this
                  · have := allOk_sound 851001 1000 shard451 (k - 851001) (by omega)
                    rwa [show 851001 + (k - 851001) = k by omega] at this
                · by_cases hc8 : k < 853001
                  · have := allOk_sound 852001 1000 shard452 (k - 852001) (by omega)
                    rwa [show 852001 + (k - 852001) = k by omega] at this
                  · have := allOk_sound 853001 1000 shard453 (k - 853001) (by omega)
                    rwa [show 853001 + (k - 853001) = k by omega] at this
              · by_cases hc7 : k < 856001
                · by_cases hc8 : k < 855001
                  · have := allOk_sound 854001 1000 shard454 (k - 854001) (by omega)
                    rwa [show 854001 + (k - 854001) = k by omega] at this
                  · have := allOk_sound 855001 1000 shard455 (k - 855001) (by omega)
                    rwa [show 855001 + (k - 855001) = k by omega] at this
                · by_cases hc8 : k < 857001
                  · have := allOk_sound 856001 1000 shard456 (k - 856001) (by omega)
                    rwa [show 856001 + (k - 856001) = k by omega] at this
                  · by_cases hc9 : k < 858001
                    · have := allOk_sound 857001 1000 shard457 (k - 857001) (by omega)
                      rwa [show 857001 + (k - 857001) = k by omega] at this
                    · have := allOk_sound 858001 1000 shard458 (k - 858001) (by omega)
                      rwa [show 858001 + (k - 858001) = k by omega] at this
            · by_cases hc6 : k < 863001
              · by_cases hc7 : k < 861001
                · by_cases hc8 : k < 860001
                  · have := allOk_sound 859001 1000 shard459 (k - 859001) (by omega)
                    rwa [show 859001 + (k - 859001) = k by omega] at this
                  · have := allOk_sound 860001 1000 shard460 (k - 860001) (by omega)
                    rwa [show 860001 + (k - 860001) = k by omega] at this
                · by_cases hc8 : k < 862001
                  · have := allOk_sound 861001 1000 shard461 (k - 861001) (by omega)
                    rwa [show 861001 + (k - 861001) = k by omega] at this
                  · have := allOk_sound 862001 1000 shard462 (k - 862001) (by omega)
                    rwa [show 862001 + (k - 862001) = k by omega] at this
              · by_cases hc7 : k < 865001
                · by_cases hc8 : k < 864001
                  · have := allOk_sound 863001 1000 shard463 (k - 863001) (by omega)
                    rwa [show 863001 + (k - 863001) = k by omega] at this
                  · have := allOk_sound 864001 1000 shard464 (k - 864001) (by omega)
                    rwa [show 864001 + (k - 864001) = k by omega] at this
                · by_cases hc8 : k < 866001
                  · have := allOk_sound 865001 1000 shard465 (k - 865001) (by omega)
                    rwa [show 865001 + (k - 865001) = k by omega] at this
                  · by_cases hc9 : k < 867001
                    · have := allOk_sound 866001 1000 shard466 (k - 866001) (by omega)
                      rwa [show 866001 + (k - 866001) = k by omega] at this
                    · have := allOk_sound 867001 1000 shard467 (k - 867001) (by omega)
                      rwa [show 867001 + (k - 867001) = k by omega] at this
          · by_cases hc5 : k < 877001
            · by_cases hc6 : k < 872001
              · by_cases hc7 : k < 870001
                · by_cases hc8 : k < 869001
                  · have := allOk_sound 868001 1000 shard468 (k - 868001) (by omega)
                    rwa [show 868001 + (k - 868001) = k by omega] at this
                  · have := allOk_sound 869001 1000 shard469 (k - 869001) (by omega)
                    rwa [show 869001 + (k - 869001) = k by omega] at this
                · by_cases hc8 : k < 871001
                  · have := allOk_sound 870001 1000 shard470 (k - 870001) (by omega)
                    rwa [show 870001 + (k - 870001) = k by omega] at this
                  · have := allOk_sound 871001 1000 shard471 (k - 871001) (by omega)
                    rwa [show 871001 + (k - 871001) = k by omega] at this
              · by_cases hc7 : k < 874001
                · by_cases hc8 : k < 873001
                  · have := allOk_sound 872001 1000 shard472 (k - 872001) (by omega)
                    rwa [show 872001 + (k - 872001) = k by omega] at this
                  · have := allOk_sound 873001 1000 shard473 (k - 873001) (by omega)
                    rwa [show 873001 + (k - 873001) = k by omega] at this
                · by_cases hc8 : k < 875001
                  · have := allOk_sound 874001 1000 shard474 (k - 874001) (by omega)
                    rwa [show 874001 + (k - 874001) = k by omega] at this
                  · by_cases hc9 : k < 876001
                    · have := allOk_sound 875001 1000 shard475 (k - 875001) (by omega)
                      rwa [show 875001 + (k - 875001) = k by omega] at this
                    · have := allOk_sound 876001 1000 shard476 (k - 876001) (by omega)
                      rwa [show 876001 + (k - 876001) = k by omega] at this
            · by_cases hc6 : k < 882001
              · by_cases hc7 : k < 879001
                · by_cases hc8 : k < 878001
                  · have := allOk_sound 877001 1000 shard477 (k - 877001) (by omega)
                    rwa [show 877001 + (k - 877001) = k by omega] at this
                  · have := allOk_sound 878001 1000 shard478 (k - 878001) (by omega)
                    rwa [show 878001 + (k - 878001) = k by omega] at this
                · by_cases hc8 : k < 880001
                  · have := allOk_sound 879001 1000 shard479 (k - 879001) (by omega)
                    rwa [show 879001 + (k - 879001) = k by omega] at this
                  · by_cases hc9 : k < 881001
                    · have := allOk_sound 880001 1000 shard480 (k - 880001) (by omega)
                      rwa [show 880001 + (k - 880001) = k by omega] at this
                    · have := allOk_sound 881001 1000 shard481 (k - 881001) (by omega)
                      rwa [show 881001 + (k - 881001) = k by omega] at this
              · by_cases hc7 : k < 884001
                · by_cases hc8 : k < 883001
                  · have := allOk_sound 882001 1000 shard482 (k - 882001) (by omega)
                    rwa [show 882001 + (k - 882001) = k by omega] at this
                  · have := allOk_sound 883001 1000 shard483 (k - 883001) (by omega)
                    rwa [show 883001 + (k - 883001) = k by omega] at this
                · by_cases hc8 : k < 885001
                  · have := allOk_sound 884001 1000 shard484 (k - 884001) (by omega)
                    rwa [show 884001 + (k - 884001) = k by omega] at this
                  · by_cases hc9 : k < 886001
                    · have := allOk_sound 885001 1000 shard485 (k - 885001) (by omega)
                      rwa [show 885001 + (k - 885001) = k by omega] at this
                    · have := allOk_sound 886001 1000 shard486 (k - 886001) (by omega)
                      rwa [show 886001 + (k - 886001) = k by omega] at this
        · by_cases hc4 : k < 906001
          · by_cases hc5 : k < 896001
            · by_cases hc6 : k < 891001
              · by_cases hc7 : k < 889001
                · by_cases hc8 : k < 888001
                  · have := allOk_sound 887001 1000 shard487 (k - 887001) (by omega)
                    rwa [show 887001 + (k - 887001) = k by omega] at this
                  · have := allOk_sound 888001 1000 shard488 (k - 888001) (by omega)
                    rwa [show 888001 + (k - 888001) = k by omega] at this
                · by_cases hc8 : k < 890001
                  · have := allOk_sound 889001 1000 shard489 (k - 889001) (by omega)
                    rwa [show 889001 + (k - 889001) = k by omega] at this
                  · have := allOk_sound 890001 1000 shard490 (k - 890001) (by omega)
                    rwa [show 890001 + (k - 890001) = k by omega] at this
              · by_cases hc7 : k < 893001
                · by_cases hc8 : k < 892001
                  · have := allOk_sound 891001 1000 shard491 (k - 891001) (by omega)
                    rwa [show 891001 + (k - 891001) = k by omega] at this
                  · have := allOk_sound 892001 1000 shard492 (k - 892001) (by omega)
                    rwa [show 892001 + (k - 892001) = k by omega] at this
                · by_cases hc8 : k < 894001
                  · have := allOk_sound 893001 1000 shard493 (k - 893001) (by omega)
                    rwa [show 893001 + (k - 893001) = k by omega] at this
                  · by_cases hc9 : k < 895001
                    · have := allOk_sound 894001 1000 shard494 (k - 894001) (by omega)
                      rwa [show 894001 + (k - 894001) = k by omega] at this
                    · have := allOk_sound 895001 1000 shard495 (k - 895001) (by omega)
                      rwa [show 895001 + (k - 895001) = k by omega] at this
            · by_cases hc6 : k < 901001
              · by_cases hc7 : k < 898001
                · by_cases hc8 : k < 897001
                  · have := allOk_sound 896001 1000 shard496 (k - 896001) (by omega)
                    rwa [show 896001 + (k - 896001) = k by omega] at this
                  · have := allOk_sound 897001 1000 shard497 (k - 897001) (by omega)
                    rwa [show 897001 + (k - 897001) = k by omega] at this
                · by_cases hc8 : k < 899001
                  · have := allOk_sound 898001 1000 shard498 (k - 898001) (by omega)
                    rwa [show 898001 + (k - 898001) = k by omega] at this
                  · by_cases hc9 : k < 900001
                    · have := allOk_sound 899001 1000 shard499 (k - 899001) (by omega)
                      rwa [show 899001 + (k - 899001) = k by omega] at this
                    · have := allOk_sound 900001 1000 shard500 (k - 900001) (by omega)
                      rwa [show 900001 + (k - 900001) = k by omega] at this
              · by_cases hc7 : k < 903001
                · by_cases hc8 : k < 902001
                  · have := allOk_sound 901001 1000 shard501 (k - 901001) (by omega)
                    rwa [show 901001 + (k - 901001) = k by omega] at this
                  · have := allOk_sound 902001 1000 shard502 (k - 902001) (by omega)
                    rwa [show 902001 + (k - 902001) = k by omega] at this
                · by_cases hc8 : k < 904001
                  · have := allOk_sound 903001 1000 shard503 (k - 903001) (by omega)
                    rwa [show 903001 + (k - 903001) = k by omega] at this
                  · by_cases hc9 : k < 905001
                    · have := allOk_sound 904001 1000 shard504 (k - 904001) (by omega)
                      rwa [show 904001 + (k - 904001) = k by omega] at this
                    · have := allOk_sound 905001 1000 shard505 (k - 905001) (by omega)
                      rwa [show 905001 + (k - 905001) = k by omega] at this
          · by_cases hc5 : k < 915001
            · by_cases hc6 : k < 910001
              · by_cases hc7 : k < 908001
                · by_cases hc8 : k < 907001
                  · have := allOk_sound 906001 1000 shard506 (k - 906001) (by omega)
                    rwa [show 906001 + (k - 906001) = k by omega] at this
                  · have := allOk_sound 907001 1000 shard507 (k - 907001) (by omega)
                    rwa [show 907001 + (k - 907001) = k by omega] at this
                · by_cases hc8 : k < 909001
                  · have := allOk_sound 908001 1000 shard508 (k - 908001) (by omega)
                    rwa [show 908001 + (k - 908001) = k by omega] at this
                  · have := allOk_sound 909001 1000 shard509 (k - 909001) (by omega)
                    rwa [show 909001 + (k - 909001) = k by omega] at this
              · by_cases hc7 : k < 912001
                · by_cases hc8 : k < 911001
                  · have := allOk_sound 910001 1000 shard510 (k - 910001) (by omega)
                    rwa [show 910001 + (k - 910001) = k by omega] at this
                  · have := allOk_sound 911001 1000 shard511 (k - 911001) (by omega)
                    rwa [show 911001 + (k - 911001) = k by omega] at this
                · by_cases hc8 : k < 913001
                  · have := allOk_sound 912001 1000 shard512 (k - 912001) (by omega)
                    rwa [show 912001 + (k - 912001) = k by omega] at this
                  · by_cases hc9 : k < 914001
                    · have := allOk_sound 913001 1000 shard513 (k - 913001) (by omega)
                      rwa [show 913001 + (k - 913001) = k by omega] at this
                    · have := allOk_sound 914001 1000 shard514 (k - 914001) (by omega)
                      rwa [show 914001 + (k - 914001) = k by omega] at this
            · by_cases hc6 : k < 920001
              · by_cases hc7 : k < 917001
                · by_cases hc8 : k < 916001
                  · have := allOk_sound 915001 1000 shard515 (k - 915001) (by omega)
                    rwa [show 915001 + (k - 915001) = k by omega] at this
                  · have := allOk_sound 916001 1000 shard516 (k - 916001) (by omega)
                    rwa [show 916001 + (k - 916001) = k by omega] at this
                · by_cases hc8 : k < 918001
                  · have := allOk_sound 917001 1000 shard517 (k - 917001) (by omega)
                    rwa [show 917001 + (k - 917001) = k by omega] at this
                  · by_cases hc9 : k < 919001
                    · have := allOk_sound 918001 1000 shard518 (k - 918001) (by omega)
                      rwa [show 918001 + (k - 918001) = k by omega] at this
                    · have := allOk_sound 919001 1000 shard519 (k - 919001) (by omega)
                      rwa [show 919001 + (k - 919001) = k by omega] at this
              · by_cases hc7 : k < 922001
                · by_cases hc8 : k < 921001
                  · have := allOk_sound 920001 1000 shard520 (k - 920001) (by omega)
                    rwa [show 920001 + (k - 920001) = k by omega] at this
                  · have := allOk_sound 921001 1000 shard521 (k - 921001) (by omega)
                    rwa [show 921001 + (k - 921001) = k by omega] at this
                · by_cases hc8 : k < 923001
                  · have := allOk_sound 922001 1000 shard522 (k - 922001) (by omega)
                    rwa [show 922001 + (k - 922001) = k by omega] at this
                  · by_cases hc9 : k < 924001
                    · have := allOk_sound 923001 1000 shard523 (k - 923001) (by omega)
                      rwa [show 923001 + (k - 923001) = k by omega] at this
                    · have := allOk_sound 924001 1000 shard524 (k - 924001) (by omega)
                      rwa [show 924001 + (k - 924001) = k by omega] at this
      · by_cases hc3 : k < 962001
        · by_cases hc4 : k < 943001
          · by_cases hc5 : k < 934001
            · by_cases hc6 : k < 929001
              · by_cases hc7 : k < 927001
                · by_cases hc8 : k < 926001
                  · have := allOk_sound 925001 1000 shard525 (k - 925001) (by omega)
                    rwa [show 925001 + (k - 925001) = k by omega] at this
                  · have := allOk_sound 926001 1000 shard526 (k - 926001) (by omega)
                    rwa [show 926001 + (k - 926001) = k by omega] at this
                · by_cases hc8 : k < 928001
                  · have := allOk_sound 927001 1000 shard527 (k - 927001) (by omega)
                    rwa [show 927001 + (k - 927001) = k by omega] at this
                  · have := allOk_sound 928001 1000 shard528 (k - 928001) (by omega)
                    rwa [show 928001 + (k - 928001) = k by omega] at this
              · by_cases hc7 : k < 931001
                · by_cases hc8 : k < 930001
                  · have := allOk_sound 929001 1000 shard529 (k - 929001) (by omega)
                    rwa [show 929001 + (k - 929001) = k by omega] at this
                  · have := allOk_sound 930001 1000 shard530 (k - 930001) (by omega)
                    rwa [show 930001 + (k - 930001) = k by omega] at this
                · by_cases hc8 : k < 932001
                  · have := allOk_sound 931001 1000 shard531 (k - 931001) (by omega)
                    rwa [show 931001 + (k - 931001) = k by omega] at this
                  · by_cases hc9 : k < 933001
                    · have := allOk_sound 932001 1000 shard532 (k - 932001) (by omega)
                      rwa [show 932001 + (k - 932001) = k by omega] at this
                    · have := allOk_sound 933001 1000 shard533 (k - 933001) (by omega)
                      rwa [show 933001 + (k - 933001) = k by omega] at this
            · by_cases hc6 : k < 938001
              · by_cases hc7 : k < 936001
                · by_cases hc8 : k < 935001
                  · have := allOk_sound 934001 1000 shard534 (k - 934001) (by omega)
                    rwa [show 934001 + (k - 934001) = k by omega] at this
                  · have := allOk_sound 935001 1000 shard535 (k - 935001) (by omega)
                    rwa [show 935001 + (k - 935001) = k by omega] at this
                · by_cases hc8 : k < 937001
                  · have := allOk_sound 936001 1000 shard536 (k - 936001) (by omega)
                    rwa [show 936001 + (k - 936001) = k by omega] at this
                  · have := allOk_sound 937001 1000 shard537 (k - 937001) (by omega)
                    rwa [show 937001 + (k - 937001) = k by omega] at this
              · by_cases hc7 : k < 940001
                · by_cases hc8 : k < 939001
                  · have := allOk_sound 938001 1000 shard538 (k - 938001) (by omega)
                    rwa [show 938001 + (k - 938001) = k by omega] at this
                  · have := allOk_sound 939001 1000 shard539 (k - 939001) (by omega)
                    rwa [show 939001 + (k - 939001) = k by omega] at this
                · by_cases hc8 : k < 941001
                  · have := allOk_sound 940001 1000 shard540 (k - 940001) (by omega)
                    rwa [show 940001 + (k - 940001) = k by omega] at this
                  · by_cases hc9 : k < 942001
                    · have := allOk_sound 941001 1000 shard541 (k - 941001) (by omega)
                      rwa [show 941001 + (k - 941001) = k by omega] at this
                    · have := allOk_sound 942001 1000 shard542 (k - 942001) (by omega)
                      rwa [show 942001 + (k - 942001) = k by omega] at this
          · by_cases hc5 : k < 952001
            · by_cases hc6 : k < 947001
              · by_cases hc7 : k < 945001
                · by_cases hc8 : k < 944001
                  · have := allOk_sound 943001 1000 shard543 (k - 943001) (by omega)
                    rwa [show 943001 + (k - 943001) = k by omega] at this
                  · have := allOk_sound 944001 1000 shard544 (k - 944001) (by omega)
                    rwa [show 944001 + (k - 944001) = k by omega] at this
                · by_cases hc8 : k < 946001
                  · have := allOk_sound 945001 1000 shard545 (k - 945001) (by omega)
                    rwa [show 945001 + (k - 945001) = k by omega] at this
                  · have := allOk_sound 946001 1000 shard546 (k - 946001) (by omega)
                    rwa [show 946001 + (k - 946001) = k by omega] at this
              · by_cases hc7 : k < 949001
                · by_cases hc8 : k < 948001
                  · have := allOk_sound 947001 1000 shard547 (k - 947001) (by omega)
                    rwa [show 947001 + (k - 947001) = k by omega] at this
                  · have := allOk_sound 948001 1000 shard548 (k - 948001) (by omega)
                    rwa [show 948001 + (k - 948001) = k by omega] at this
                · by_cases hc8 : k < 950001
                  · have := allOk_sound 949001 1000 shard549 (k - 949001) (by omega)
                    rwa [show 949001 + (k - 949001) = k by omega] at this
                  · by_cases hc9 : k < 951001
                    · have := allOk_sound 950001 1000 shard550 (k - 950001) (by omega)
                      rwa [show 950001 + (k - 950001) = k by omega] at this
                    · have := allOk_sound 951001 1000 shard551 (k - 951001) (by omega)
                      rwa [show 951001 + (k - 951001) = k by omega] at this
            · by_cases hc6 : k < 957001
              · by_cases hc7 : k < 954001
                · by_cases hc8 : k < 953001
                  · have := allOk_sound 952001 1000 shard552 (k - 952001) (by omega)
                    rwa [show 952001 + (k - 952001) = k by omega] at this
                  · have := allOk_sound 953001 1000 shard553 (k - 953001) (by omega)
                    rwa [show 953001 + (k - 953001) = k by omega] at this
                · by_cases hc8 : k < 955001
                  · have := allOk_sound 954001 1000 shard554 (k - 954001) (by omega)
                    rwa [show 954001 + (k - 954001) = k by omega] at this
                  · by_cases hc9 : k < 956001
                    · have := allOk_sound 955001 1000 shard555 (k - 955001) (by omega)
                      rwa [show 955001 + (k - 955001) = k by omega] at this
                    · have := allOk_sound 956001 1000 shard556 (k - 956001) (by omega)
                      rwa [show 956001 + (k - 956001) = k by omega] at this
              · by_cases hc7 : k < 959001
                · by_cases hc8 : k < 958001
                  · have := allOk_sound 957001 1000 shard557 (k - 957001) (by omega)
                    rwa [show 957001 + (k - 957001) = k by omega] at this
                  · have := allOk_sound 958001 1000 shard558 (k - 958001) (by omega)
                    rwa [show 958001 + (k - 958001) = k by omega] at this
                · by_cases hc8 : k < 960001
                  · have := allOk_sound 959001 1000 shard559 (k - 959001) (by omega)
                    rwa [show 959001 + (k - 959001) = k by omega] at this
                  · by_cases hc9 : k < 961001
                    · have := allOk_sound 960001 1000 shard560 (k - 960001) (by omega)
                      rwa [show 960001 + (k - 960001) = k by omega] at this
                    · have := allOk_sound 961001 1000 shard561 (k - 961001) (by omega)
                      rwa [show 961001 + (k - 961001) = k by omega] at this
        · by_cases hc4 : k < 981001
          · by_cases hc5 : k < 971001
            · by_cases hc6 : k < 966001
              · by_cases hc7 : k < 964001
                · by_cases hc8 : k < 963001
                  · have := allOk_sound 962001 1000 shard562 (k - 962001) (by omega)
                    rwa [show 962001 + (k - 962001) = k by omega] at this
                  · have := allOk_sound 963001 1000 shard563 (k - 963001) (by omega)
                    rwa [show 963001 + (k - 963001) = k by omega] at this
                · by_cases hc8 : k < 965001
                  · have := allOk_sound 964001 1000 shard564 (k - 964001) (by omega)
                    rwa [show 964001 + (k - 964001) = k by omega] at this
                  · have := allOk_sound 965001 1000 shard565 (k - 965001) (by omega)
                    rwa [show 965001 + (k - 965001) = k by omega] at this
              · by_cases hc7 : k < 968001
                · by_cases hc8 : k < 967001
                  · have := allOk_sound 966001 1000 shard566 (k - 966001) (by omega)
                    rwa [show 966001 + (k - 966001) = k by omega] at this
                  · have := allOk_sound 967001 1000 shard567 (k - 967001) (by omega)
                    rwa [show 967001 + (k - 967001) = k by omega] at this
                · by_cases hc8 : k < 969001
                  · have := allOk_sound 968001 1000 shard568 (k - 968001) (by omega)
                    rwa [show 968001 + (k - 968001) = k by omega] at this
                  · by_cases hc9 : k < 970001
                    · have := allOk_sound 969001 1000 shard569 (k - 969001) (by omega)
                      rwa [show 969001 + (k - 969001) = k by omega] at this
                    · have := allOk_sound 970001 1000 shard570 (k - 970001) (by omega)
                      rwa [show 970001 + (k - 970001) = k by omega] at this
            · by_cases hc6 : k < 976001
              · by_cases hc7 : k < 973001
                · by_cases hc8 : k < 972001
                  · have := allOk_sound 971001 1000 shard571 (k - 971001) (by omega)
                    rwa [show 971001 + (k - 971001) = k by omega] at this
                  · have := allOk_sound 972001 1000 shard572 (k - 972001) (by omega)
                    rwa [show 972001 + (k - 972001) = k by omega] at this
                · by_cases hc8 : k < 974001
                  · have := allOk_sound 973001 1000 shard573 (k - 973001) (by omega)
                    rwa [show 973001 + (k - 973001) = k by omega] at this
                  · by_cases hc9 : k < 975001
                    · have := allOk_sound 974001 1000 shard574 (k - 974001) (by omega)
                      rwa [show 974001 + (k - 974001) = k by omega] at this
                    · have := allOk_sound 975001 1000 shard575 (k - 975001) (by omega)
                      rwa [show 975001 + (k - 975001) = k by omega] at this
              · by_cases hc7 : k < 978001
                · by_cases hc8 : k < 977001
                  · have := allOk_sound 976001 1000 shard576 (k - 976001) (by omega)
                    rwa [show 976001 + (k - 976001) = k by omega] at this
                  · have := allOk_sound 977001 1000 shard577 (k - 977001) (by omega)
                    rwa [show 977001 + (k - 977001) = k by omega] at this
                · by_cases hc8 : k < 979001
                  · have := allOk_sound 978001 1000 shard578 (k - 978001) (by omega)
                    rwa [show 978001 + (k - 978001) = k by omega] at this
                  · by_cases hc9 : k < 980001
                    · have := allOk_sound 979001 1000 shard579 (k - 979001) (by omega)
                      rwa [show 979001 + (k - 979001) = k by omega] at this
                    · have := allOk_sound 980001 1000 shard580 (k - 980001) (by omega)
                      rwa [show 980001 + (k - 980001) = k by omega] at this
          · by_cases hc5 : k < 990001
            · by_cases hc6 : k < 985001
              · by_cases hc7 : k < 983001
                · by_cases hc8 : k < 982001
                  · have := allOk_sound 981001 1000 shard581 (k - 981001) (by omega)
                    rwa [show 981001 + (k - 981001) = k by omega] at this
                  · have := allOk_sound 982001 1000 shard582 (k - 982001) (by omega)
                    rwa [show 982001 + (k - 982001) = k by omega] at this
                · by_cases hc8 : k < 984001
                  · have := allOk_sound 983001 1000 shard583 (k - 983001) (by omega)
                    rwa [show 983001 + (k - 983001) = k by omega] at this
                  · have := allOk_sound 984001 1000 shard584 (k - 984001) (by omega)
                    rwa [show 984001 + (k - 984001) = k by omega] at this
              · by_cases hc7 : k < 987001
                · by_cases hc8 : k < 986001
                  · have := allOk_sound 985001 1000 shard585 (k - 985001) (by omega)
                    rwa [show 985001 + (k - 985001) = k by omega] at this
                  · have := allOk_sound 986001 1000 shard586 (k - 986001) (by omega)
                    rwa [show 986001 + (k - 986001) = k by omega] at this
                · by_cases hc8 : k < 988001
                  · have := allOk_sound 987001 1000 shard587 (k - 987001) (by omega)
                    rwa [show 987001 + (k - 987001) = k by omega] at this
                  · by_cases hc9 : k < 989001
                    · have := allOk_sound 988001 1000 shard588 (k - 988001) (by omega)
                      rwa [show 988001 + (k - 988001) = k by omega] at this
                    · have := allOk_sound 989001 1000 shard589 (k - 989001) (by omega)
                      rwa [show 989001 + (k - 989001) = k by omega] at this
            · by_cases hc6 : k < 995001
              · by_cases hc7 : k < 992001
                · by_cases hc8 : k < 991001
                  · have := allOk_sound 990001 1000 shard590 (k - 990001) (by omega)
                    rwa [show 990001 + (k - 990001) = k by omega] at this
                  · have := allOk_sound 991001 1000 shard591 (k - 991001) (by omega)
                    rwa [show 991001 + (k - 991001) = k by omega] at this
                · by_cases hc8 : k < 993001
                  · have := allOk_sound 992001 1000 shard592 (k - 992001) (by omega)
                    rwa [show 992001 + (k - 992001) = k by omega] at this
                  · by_cases hc9 : k < 994001
                    · have := allOk_sound 993001 1000 shard593 (k - 993001) (by omega)
                      rwa [show 993001 + (k - 993001) = k by omega] at this
                    · have := allOk_sound 994001 1000 shard594 (k - 994001) (by omega)
                      rwa [show 994001 + (k - 994001) = k by omega] at this
              · by_cases hc7 : k < 997001
                · by_cases hc8 : k < 996001
                  · have := allOk_sound 995001 1000 shard595 (k - 995001) (by omega)
                    rwa [show 995001 + (k - 995001) = k by omega] at this
                  · have := allOk_sound 996001 1000 shard596 (k - 996001) (by omega)
                    rwa [show 996001 + (k - 996001) = k by omega] at this
                · by_cases hc8 : k < 998001
                  · have := allOk_sound 997001 1000 shard597 (k - 997001) (by omega)
                    rwa [show 997001 + (k - 997001) = k by omega] at this
                  · by_cases hc9 : k < 999001
                    · have := allOk_sound 998001 1000 shard598 (k - 998001) (by omega)
                      rwa [show 998001 + (k - 998001) = k by omega] at this
                    · have := allOk_sound 999001 1000 shard599 (k - 999001) (by omega)
                      rwa [show 999001 + (k - 999001) = k by omega] at this

end OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2 _
  exact OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.okK_sound k
    (OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.range_ok k (by omega) hk2)
