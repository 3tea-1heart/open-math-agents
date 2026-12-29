import OMAReductions.R_oeis_a356378_R1_H2_R1_H1_R1

-- Step oeis-a356378.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a356378.R1.H2.R1.H1.R1
-- Credit: @amp2600
-- H2 := ∀ x : ℕ → ℕ, x 0 = 251 →     (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (251 + j) + 3)) →     x 5136020 = 5136271

-- Credit: @Alex-Bouchet for the block recursion adapted from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a356378.R1.H2.R1.H1.R1.lean
-- Source: https://oeis.org/A356378

/- The kernel checks 157 independent transitions. Each transition consists
of blocks of 256 steps followed by the remaining steps. The advance lemma
identifies the computed endpoint with the recurrence at the new index. -/
namespace Return251

private def runBlock (r z steps : Nat) : Nat :=
  let block := fun (a b : Nat) => Nat.rec (motive := fun _ => Nat) b
    (fun i v => (2 * v + 1) % (2 * (a + i) + 3)) 256
  let y := Nat.rec (motive := fun _ => Nat) z
    (fun i v => block (251 + (r + 256 * i)) v) (steps / 256)
  Nat.rec (motive := fun _ => Nat) y
    (fun i v => (2 * v + 1) % (2 * (251 + (r + 256 * (steps / 256)) + i) + 3)) (steps % 256)

private theorem advance (x : ℕ → ℕ)
    (hs : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (251 + j) + 3))
    (k t u v : ℕ) (hk : x k = u) (ok : runBlock k u t = v) : x (k + t) = v := by
  have slice (r m : ℕ) :
      Nat.rec (motive := fun _ => ℕ) (x r)
        (fun i a => (2 * a + 1) % (2 * (251 + r + i) + 3)) m = x (r + m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [ih, Nat.add_succ, hs, Nat.add_assoc 251 r m]
  have blocks (q : ℕ) :
      Nat.rec (motive := fun _ => ℕ) (x k)
        (fun i z => Nat.rec (motive := fun _ => ℕ) z
          (fun j a => (2 * a + 1) % (2 * (251 + (k + 256 * i) + j) + 3)) 256) q =
        x (k + 256 * q) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      simp only [ih, slice, Nat.mul_succ, Nat.add_assoc k]
  rw [← hk] at ok
  unfold runBlock at ok
  dsimp only at ok
  rw [blocks, slice, Nat.add_assoc k, Nat.div_add_mod] at ok
  exact ok

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_0 : runBlock 0 251 32768 = 42056 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_1 : runBlock 32768 42056 32768 = 111686 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_2 : runBlock 65536 111686 32768 = 5801 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_3 : runBlock 98304 5801 32768 = 162868 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_4 : runBlock 131072 162868 32768 = 41952 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_5 : runBlock 163840 41952 32768 = 306306 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_6 : runBlock 196608 306306 32768 = 341469 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_7 : runBlock 229376 341469 32768 = 173197 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_8 : runBlock 262144 173197 32768 = 152678 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_9 : runBlock 294912 152678 32768 = 256240 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_10 : runBlock 327680 256240 32768 = 462898 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_11 : runBlock 360448 462898 32768 = 184372 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_12 : runBlock 393216 184372 32768 = 555783 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_13 : runBlock 425984 555783 32768 = 420705 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_14 : runBlock 458752 420705 32768 = 592661 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_15 : runBlock 491520 592661 32768 = 448651 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_16 : runBlock 524288 448651 32768 = 874541 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_17 : runBlock 557056 874541 32768 = 939564 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_18 : runBlock 589824 939564 32768 = 313945 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_19 : runBlock 622592 313945 32768 = 670435 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_20 : runBlock 655360 670435 32768 = 711442 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_21 : runBlock 688128 711442 32768 = 865073 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_22 : runBlock 720896 865073 32768 = 1137683 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_23 : runBlock 753664 1137683 32768 = 1394674 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_24 : runBlock 786432 1394674 32768 = 674832 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_25 : runBlock 819200 674832 32768 = 1482990 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_26 : runBlock 851968 1482990 32768 = 393401 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_27 : runBlock 884736 393401 32768 = 1743298 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_28 : runBlock 917504 1743298 32768 = 1472699 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_29 : runBlock 950272 1472699 32768 = 686281 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_30 : runBlock 983040 686281 32768 = 721165 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_31 : runBlock 1015808 721165 32768 = 1733840 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_32 : runBlock 1048576 1733840 32768 = 1026388 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_33 : runBlock 1081344 1026388 32768 = 106103 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_34 : runBlock 1114112 106103 32768 = 395892 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_35 : runBlock 1146880 395892 32768 = 2287702 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_36 : runBlock 1179648 2287702 32768 = 844358 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_37 : runBlock 1212416 844358 32768 = 2373457 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_38 : runBlock 1245184 2373457 32768 = 2224158 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_39 : runBlock 1277952 2224158 32768 = 1692536 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_40 : runBlock 1310720 1692536 32768 = 149472 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_41 : runBlock 1343488 149472 32768 = 2381109 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_42 : runBlock 1376256 2381109 32768 = 281736 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_43 : runBlock 1409024 281736 32768 = 1333823 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_44 : runBlock 1441792 1333823 32768 = 1406584 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_45 : runBlock 1474560 1406584 32768 = 1924070 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_46 : runBlock 1507328 1924070 32768 = 728579 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_47 : runBlock 1540096 728579 32768 = 3095859 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_48 : runBlock 1572864 3095859 32768 = 367752 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_49 : runBlock 1605632 367752 32768 = 811931 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_50 : runBlock 1638400 811931 32768 = 1690693 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_51 : runBlock 1671168 1690693 32768 = 2465864 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_52 : runBlock 1703936 2465864 32768 = 1334808 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_53 : runBlock 1736704 1334808 32768 = 3369125 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_54 : runBlock 1769472 3369125 32768 = 648878 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_55 : runBlock 1802240 648878 32768 = 2706854 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_56 : runBlock 1835008 2706854 32768 = 3531841 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_57 : runBlock 1867776 3531841 32768 = 2444609 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_58 : runBlock 1900544 2444609 32768 = 1455092 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_59 : runBlock 1933312 1455092 32768 = 760463 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_60 : runBlock 1966080 760463 32768 = 3246929 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_61 : runBlock 1998848 3246929 32768 = 1860102 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_62 : runBlock 2031616 1860102 32768 = 2007224 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_63 : runBlock 2064384 2007224 32768 = 3457896 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_64 : runBlock 2097152 3457896 32768 = 2572465 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_65 : runBlock 2129920 2572465 32768 = 2724684 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_66 : runBlock 2162688 2724684 32768 = 2824792 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_67 : runBlock 2195456 2824792 32768 = 3430797 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_68 : runBlock 2228224 3430797 32768 = 2102843 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_69 : runBlock 2260992 2102843 32768 = 2303785 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_70 : runBlock 2293760 2303785 32768 = 4466414 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_71 : runBlock 2326528 4466414 32768 = 3776271 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_72 : runBlock 2359296 3776271 32768 = 1763976 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_73 : runBlock 2392064 1763976 32768 = 354895 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_74 : runBlock 2424832 354895 32768 = 763520 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_75 : runBlock 2457600 763520 32768 = 4506903 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_76 : runBlock 2490368 4506903 32768 = 1480702 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_77 : runBlock 2523136 1480702 32768 = 2969045 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_78 : runBlock 2555904 2969045 32768 = 2606816 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_79 : runBlock 2588672 2606816 32768 = 2999823 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_80 : runBlock 2621440 2999823 32768 = 1238232 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_81 : runBlock 2654208 1238232 32768 = 2401376 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_82 : runBlock 2686976 2401376 32768 = 610035 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_83 : runBlock 2719744 610035 32768 = 274334 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_84 : runBlock 2752512 274334 32768 = 820914 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_85 : runBlock 2785280 820914 32768 = 4043034 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_86 : runBlock 2818048 4043034 32768 = 3063634 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_87 : runBlock 2850816 3063634 32768 = 630210 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_88 : runBlock 2883584 630210 32768 = 2058264 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_89 : runBlock 2916352 2058264 32768 = 2768289 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_90 : runBlock 2949120 2768289 32768 = 1300530 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_91 : runBlock 2981888 1300530 32768 = 739248 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_92 : runBlock 3014656 739248 32768 = 4556857 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_93 : runBlock 3047424 4556857 32768 = 1670858 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_94 : runBlock 3080192 1670858 32768 = 339261 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_95 : runBlock 3112960 339261 32768 = 4417253 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_96 : runBlock 3145728 4417253 32768 = 4957538 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_97 : runBlock 3178496 4957538 32768 = 3661349 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_98 : runBlock 3211264 3661349 32768 = 6046009 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_99 : runBlock 3244032 6046009 32768 = 4415999 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_100 : runBlock 3276800 4415999 32768 = 4105788 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_101 : runBlock 3309568 4105788 32768 = 674947 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_102 : runBlock 3342336 674947 32768 = 6347233 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_103 : runBlock 3375104 6347233 32768 = 3615539 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_104 : runBlock 3407872 3615539 32768 = 3157738 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_105 : runBlock 3440640 3157738 32768 = 3982835 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_106 : runBlock 3473408 3982835 32768 = 789185 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_107 : runBlock 3506176 789185 32768 = 2887377 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_108 : runBlock 3538944 2887377 32768 = 5913488 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_109 : runBlock 3571712 5913488 32768 = 1181983 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_110 : runBlock 3604480 1181983 32768 = 2179410 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_111 : runBlock 3637248 2179410 32768 = 7132654 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_112 : runBlock 3670016 7132654 32768 = 5236361 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_113 : runBlock 3702784 5236361 32768 = 6048061 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_114 : runBlock 3735552 6048061 32768 = 6343354 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_115 : runBlock 3768320 6343354 32768 = 6509435 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_116 : runBlock 3801088 6509435 32768 = 6809327 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_117 : runBlock 3833856 6809327 32768 = 7721286 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_118 : runBlock 3866624 7721286 32768 = 3814925 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_119 : runBlock 3899392 3814925 32768 = 5736337 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_120 : runBlock 3932160 5736337 32768 = 6222213 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_121 : runBlock 3964928 6222213 32768 = 4718467 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_122 : runBlock 3997696 4718467 32768 = 1120291 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_123 : runBlock 4030464 1120291 32768 = 2966819 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_124 : runBlock 4063232 2966819 32768 = 244201 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_125 : runBlock 4096000 244201 32768 = 4121204 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_126 : runBlock 4128768 4121204 32768 = 7305407 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_127 : runBlock 4161536 7305407 32768 = 3812802 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_128 : runBlock 4194304 3812802 32768 = 7701003 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_129 : runBlock 4227072 7701003 32768 = 3781752 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_130 : runBlock 4259840 3781752 32768 = 1035665 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_131 : runBlock 4292608 1035665 32768 = 6078446 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_132 : runBlock 4325376 6078446 32768 = 480473 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_133 : runBlock 4358144 480473 32768 = 3713200 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_134 : runBlock 4390912 3713200 32768 = 5396952 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_135 : runBlock 4423680 5396952 32768 = 4859817 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_136 : runBlock 4456448 4859817 32768 = 3813208 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_137 : runBlock 4489216 3813208 32768 = 184479 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_138 : runBlock 4521984 184479 32768 = 1726401 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_139 : runBlock 4554752 1726401 32768 = 5313083 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_140 : runBlock 4587520 5313083 32768 = 8031703 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_141 : runBlock 4620288 8031703 32768 = 6671832 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_142 : runBlock 4653056 6671832 32768 = 3314607 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_143 : runBlock 4685824 3314607 32768 = 7673219 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_144 : runBlock 4718592 7673219 32768 = 8410057 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_145 : runBlock 4751360 8410057 32768 = 3175418 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_146 : runBlock 4784128 3175418 32768 = 3320807 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_147 : runBlock 4816896 3320807 32768 = 6355126 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_148 : runBlock 4849664 6355126 32768 = 6435134 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_149 : runBlock 4882432 6435134 32768 = 475821 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_150 : runBlock 4915200 475821 32768 = 4433843 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_151 : runBlock 4947968 4433843 32768 = 9936453 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_152 : runBlock 4980736 9936453 32768 = 3285457 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_153 : runBlock 5013504 3285457 32768 = 6550056 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_154 : runBlock 5046272 6550056 32768 = 7861945 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_155 : runBlock 5079040 7861945 32768 = 2208289 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem block_156 : runBlock 5111808 2208289 24212 = 5136271 := by decide +kernel

end Return251

open Return251

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a356378_R1_H2_R1_H1_R1.H2 := by
  intro x h0 hs
  have h1 : x 32768 = 42056 := advance x hs 0 32768 _ _ h0 block_0
  have h2 : x 65536 = 111686 := advance x hs 32768 32768 _ _ h1 block_1
  have h3 : x 98304 = 5801 := advance x hs 65536 32768 _ _ h2 block_2
  have h4 : x 131072 = 162868 := advance x hs 98304 32768 _ _ h3 block_3
  have h5 : x 163840 = 41952 := advance x hs 131072 32768 _ _ h4 block_4
  have h6 : x 196608 = 306306 := advance x hs 163840 32768 _ _ h5 block_5
  have h7 : x 229376 = 341469 := advance x hs 196608 32768 _ _ h6 block_6
  have h8 : x 262144 = 173197 := advance x hs 229376 32768 _ _ h7 block_7
  have h9 : x 294912 = 152678 := advance x hs 262144 32768 _ _ h8 block_8
  have h10 : x 327680 = 256240 := advance x hs 294912 32768 _ _ h9 block_9
  have h11 : x 360448 = 462898 := advance x hs 327680 32768 _ _ h10 block_10
  have h12 : x 393216 = 184372 := advance x hs 360448 32768 _ _ h11 block_11
  have h13 : x 425984 = 555783 := advance x hs 393216 32768 _ _ h12 block_12
  have h14 : x 458752 = 420705 := advance x hs 425984 32768 _ _ h13 block_13
  have h15 : x 491520 = 592661 := advance x hs 458752 32768 _ _ h14 block_14
  have h16 : x 524288 = 448651 := advance x hs 491520 32768 _ _ h15 block_15
  have h17 : x 557056 = 874541 := advance x hs 524288 32768 _ _ h16 block_16
  have h18 : x 589824 = 939564 := advance x hs 557056 32768 _ _ h17 block_17
  have h19 : x 622592 = 313945 := advance x hs 589824 32768 _ _ h18 block_18
  have h20 : x 655360 = 670435 := advance x hs 622592 32768 _ _ h19 block_19
  have h21 : x 688128 = 711442 := advance x hs 655360 32768 _ _ h20 block_20
  have h22 : x 720896 = 865073 := advance x hs 688128 32768 _ _ h21 block_21
  have h23 : x 753664 = 1137683 := advance x hs 720896 32768 _ _ h22 block_22
  have h24 : x 786432 = 1394674 := advance x hs 753664 32768 _ _ h23 block_23
  have h25 : x 819200 = 674832 := advance x hs 786432 32768 _ _ h24 block_24
  have h26 : x 851968 = 1482990 := advance x hs 819200 32768 _ _ h25 block_25
  have h27 : x 884736 = 393401 := advance x hs 851968 32768 _ _ h26 block_26
  have h28 : x 917504 = 1743298 := advance x hs 884736 32768 _ _ h27 block_27
  have h29 : x 950272 = 1472699 := advance x hs 917504 32768 _ _ h28 block_28
  have h30 : x 983040 = 686281 := advance x hs 950272 32768 _ _ h29 block_29
  have h31 : x 1015808 = 721165 := advance x hs 983040 32768 _ _ h30 block_30
  have h32 : x 1048576 = 1733840 := advance x hs 1015808 32768 _ _ h31 block_31
  have h33 : x 1081344 = 1026388 := advance x hs 1048576 32768 _ _ h32 block_32
  have h34 : x 1114112 = 106103 := advance x hs 1081344 32768 _ _ h33 block_33
  have h35 : x 1146880 = 395892 := advance x hs 1114112 32768 _ _ h34 block_34
  have h36 : x 1179648 = 2287702 := advance x hs 1146880 32768 _ _ h35 block_35
  have h37 : x 1212416 = 844358 := advance x hs 1179648 32768 _ _ h36 block_36
  have h38 : x 1245184 = 2373457 := advance x hs 1212416 32768 _ _ h37 block_37
  have h39 : x 1277952 = 2224158 := advance x hs 1245184 32768 _ _ h38 block_38
  have h40 : x 1310720 = 1692536 := advance x hs 1277952 32768 _ _ h39 block_39
  have h41 : x 1343488 = 149472 := advance x hs 1310720 32768 _ _ h40 block_40
  have h42 : x 1376256 = 2381109 := advance x hs 1343488 32768 _ _ h41 block_41
  have h43 : x 1409024 = 281736 := advance x hs 1376256 32768 _ _ h42 block_42
  have h44 : x 1441792 = 1333823 := advance x hs 1409024 32768 _ _ h43 block_43
  have h45 : x 1474560 = 1406584 := advance x hs 1441792 32768 _ _ h44 block_44
  have h46 : x 1507328 = 1924070 := advance x hs 1474560 32768 _ _ h45 block_45
  have h47 : x 1540096 = 728579 := advance x hs 1507328 32768 _ _ h46 block_46
  have h48 : x 1572864 = 3095859 := advance x hs 1540096 32768 _ _ h47 block_47
  have h49 : x 1605632 = 367752 := advance x hs 1572864 32768 _ _ h48 block_48
  have h50 : x 1638400 = 811931 := advance x hs 1605632 32768 _ _ h49 block_49
  have h51 : x 1671168 = 1690693 := advance x hs 1638400 32768 _ _ h50 block_50
  have h52 : x 1703936 = 2465864 := advance x hs 1671168 32768 _ _ h51 block_51
  have h53 : x 1736704 = 1334808 := advance x hs 1703936 32768 _ _ h52 block_52
  have h54 : x 1769472 = 3369125 := advance x hs 1736704 32768 _ _ h53 block_53
  have h55 : x 1802240 = 648878 := advance x hs 1769472 32768 _ _ h54 block_54
  have h56 : x 1835008 = 2706854 := advance x hs 1802240 32768 _ _ h55 block_55
  have h57 : x 1867776 = 3531841 := advance x hs 1835008 32768 _ _ h56 block_56
  have h58 : x 1900544 = 2444609 := advance x hs 1867776 32768 _ _ h57 block_57
  have h59 : x 1933312 = 1455092 := advance x hs 1900544 32768 _ _ h58 block_58
  have h60 : x 1966080 = 760463 := advance x hs 1933312 32768 _ _ h59 block_59
  have h61 : x 1998848 = 3246929 := advance x hs 1966080 32768 _ _ h60 block_60
  have h62 : x 2031616 = 1860102 := advance x hs 1998848 32768 _ _ h61 block_61
  have h63 : x 2064384 = 2007224 := advance x hs 2031616 32768 _ _ h62 block_62
  have h64 : x 2097152 = 3457896 := advance x hs 2064384 32768 _ _ h63 block_63
  have h65 : x 2129920 = 2572465 := advance x hs 2097152 32768 _ _ h64 block_64
  have h66 : x 2162688 = 2724684 := advance x hs 2129920 32768 _ _ h65 block_65
  have h67 : x 2195456 = 2824792 := advance x hs 2162688 32768 _ _ h66 block_66
  have h68 : x 2228224 = 3430797 := advance x hs 2195456 32768 _ _ h67 block_67
  have h69 : x 2260992 = 2102843 := advance x hs 2228224 32768 _ _ h68 block_68
  have h70 : x 2293760 = 2303785 := advance x hs 2260992 32768 _ _ h69 block_69
  have h71 : x 2326528 = 4466414 := advance x hs 2293760 32768 _ _ h70 block_70
  have h72 : x 2359296 = 3776271 := advance x hs 2326528 32768 _ _ h71 block_71
  have h73 : x 2392064 = 1763976 := advance x hs 2359296 32768 _ _ h72 block_72
  have h74 : x 2424832 = 354895 := advance x hs 2392064 32768 _ _ h73 block_73
  have h75 : x 2457600 = 763520 := advance x hs 2424832 32768 _ _ h74 block_74
  have h76 : x 2490368 = 4506903 := advance x hs 2457600 32768 _ _ h75 block_75
  have h77 : x 2523136 = 1480702 := advance x hs 2490368 32768 _ _ h76 block_76
  have h78 : x 2555904 = 2969045 := advance x hs 2523136 32768 _ _ h77 block_77
  have h79 : x 2588672 = 2606816 := advance x hs 2555904 32768 _ _ h78 block_78
  have h80 : x 2621440 = 2999823 := advance x hs 2588672 32768 _ _ h79 block_79
  have h81 : x 2654208 = 1238232 := advance x hs 2621440 32768 _ _ h80 block_80
  have h82 : x 2686976 = 2401376 := advance x hs 2654208 32768 _ _ h81 block_81
  have h83 : x 2719744 = 610035 := advance x hs 2686976 32768 _ _ h82 block_82
  have h84 : x 2752512 = 274334 := advance x hs 2719744 32768 _ _ h83 block_83
  have h85 : x 2785280 = 820914 := advance x hs 2752512 32768 _ _ h84 block_84
  have h86 : x 2818048 = 4043034 := advance x hs 2785280 32768 _ _ h85 block_85
  have h87 : x 2850816 = 3063634 := advance x hs 2818048 32768 _ _ h86 block_86
  have h88 : x 2883584 = 630210 := advance x hs 2850816 32768 _ _ h87 block_87
  have h89 : x 2916352 = 2058264 := advance x hs 2883584 32768 _ _ h88 block_88
  have h90 : x 2949120 = 2768289 := advance x hs 2916352 32768 _ _ h89 block_89
  have h91 : x 2981888 = 1300530 := advance x hs 2949120 32768 _ _ h90 block_90
  have h92 : x 3014656 = 739248 := advance x hs 2981888 32768 _ _ h91 block_91
  have h93 : x 3047424 = 4556857 := advance x hs 3014656 32768 _ _ h92 block_92
  have h94 : x 3080192 = 1670858 := advance x hs 3047424 32768 _ _ h93 block_93
  have h95 : x 3112960 = 339261 := advance x hs 3080192 32768 _ _ h94 block_94
  have h96 : x 3145728 = 4417253 := advance x hs 3112960 32768 _ _ h95 block_95
  have h97 : x 3178496 = 4957538 := advance x hs 3145728 32768 _ _ h96 block_96
  have h98 : x 3211264 = 3661349 := advance x hs 3178496 32768 _ _ h97 block_97
  have h99 : x 3244032 = 6046009 := advance x hs 3211264 32768 _ _ h98 block_98
  have h100 : x 3276800 = 4415999 := advance x hs 3244032 32768 _ _ h99 block_99
  have h101 : x 3309568 = 4105788 := advance x hs 3276800 32768 _ _ h100 block_100
  have h102 : x 3342336 = 674947 := advance x hs 3309568 32768 _ _ h101 block_101
  have h103 : x 3375104 = 6347233 := advance x hs 3342336 32768 _ _ h102 block_102
  have h104 : x 3407872 = 3615539 := advance x hs 3375104 32768 _ _ h103 block_103
  have h105 : x 3440640 = 3157738 := advance x hs 3407872 32768 _ _ h104 block_104
  have h106 : x 3473408 = 3982835 := advance x hs 3440640 32768 _ _ h105 block_105
  have h107 : x 3506176 = 789185 := advance x hs 3473408 32768 _ _ h106 block_106
  have h108 : x 3538944 = 2887377 := advance x hs 3506176 32768 _ _ h107 block_107
  have h109 : x 3571712 = 5913488 := advance x hs 3538944 32768 _ _ h108 block_108
  have h110 : x 3604480 = 1181983 := advance x hs 3571712 32768 _ _ h109 block_109
  have h111 : x 3637248 = 2179410 := advance x hs 3604480 32768 _ _ h110 block_110
  have h112 : x 3670016 = 7132654 := advance x hs 3637248 32768 _ _ h111 block_111
  have h113 : x 3702784 = 5236361 := advance x hs 3670016 32768 _ _ h112 block_112
  have h114 : x 3735552 = 6048061 := advance x hs 3702784 32768 _ _ h113 block_113
  have h115 : x 3768320 = 6343354 := advance x hs 3735552 32768 _ _ h114 block_114
  have h116 : x 3801088 = 6509435 := advance x hs 3768320 32768 _ _ h115 block_115
  have h117 : x 3833856 = 6809327 := advance x hs 3801088 32768 _ _ h116 block_116
  have h118 : x 3866624 = 7721286 := advance x hs 3833856 32768 _ _ h117 block_117
  have h119 : x 3899392 = 3814925 := advance x hs 3866624 32768 _ _ h118 block_118
  have h120 : x 3932160 = 5736337 := advance x hs 3899392 32768 _ _ h119 block_119
  have h121 : x 3964928 = 6222213 := advance x hs 3932160 32768 _ _ h120 block_120
  have h122 : x 3997696 = 4718467 := advance x hs 3964928 32768 _ _ h121 block_121
  have h123 : x 4030464 = 1120291 := advance x hs 3997696 32768 _ _ h122 block_122
  have h124 : x 4063232 = 2966819 := advance x hs 4030464 32768 _ _ h123 block_123
  have h125 : x 4096000 = 244201 := advance x hs 4063232 32768 _ _ h124 block_124
  have h126 : x 4128768 = 4121204 := advance x hs 4096000 32768 _ _ h125 block_125
  have h127 : x 4161536 = 7305407 := advance x hs 4128768 32768 _ _ h126 block_126
  have h128 : x 4194304 = 3812802 := advance x hs 4161536 32768 _ _ h127 block_127
  have h129 : x 4227072 = 7701003 := advance x hs 4194304 32768 _ _ h128 block_128
  have h130 : x 4259840 = 3781752 := advance x hs 4227072 32768 _ _ h129 block_129
  have h131 : x 4292608 = 1035665 := advance x hs 4259840 32768 _ _ h130 block_130
  have h132 : x 4325376 = 6078446 := advance x hs 4292608 32768 _ _ h131 block_131
  have h133 : x 4358144 = 480473 := advance x hs 4325376 32768 _ _ h132 block_132
  have h134 : x 4390912 = 3713200 := advance x hs 4358144 32768 _ _ h133 block_133
  have h135 : x 4423680 = 5396952 := advance x hs 4390912 32768 _ _ h134 block_134
  have h136 : x 4456448 = 4859817 := advance x hs 4423680 32768 _ _ h135 block_135
  have h137 : x 4489216 = 3813208 := advance x hs 4456448 32768 _ _ h136 block_136
  have h138 : x 4521984 = 184479 := advance x hs 4489216 32768 _ _ h137 block_137
  have h139 : x 4554752 = 1726401 := advance x hs 4521984 32768 _ _ h138 block_138
  have h140 : x 4587520 = 5313083 := advance x hs 4554752 32768 _ _ h139 block_139
  have h141 : x 4620288 = 8031703 := advance x hs 4587520 32768 _ _ h140 block_140
  have h142 : x 4653056 = 6671832 := advance x hs 4620288 32768 _ _ h141 block_141
  have h143 : x 4685824 = 3314607 := advance x hs 4653056 32768 _ _ h142 block_142
  have h144 : x 4718592 = 7673219 := advance x hs 4685824 32768 _ _ h143 block_143
  have h145 : x 4751360 = 8410057 := advance x hs 4718592 32768 _ _ h144 block_144
  have h146 : x 4784128 = 3175418 := advance x hs 4751360 32768 _ _ h145 block_145
  have h147 : x 4816896 = 3320807 := advance x hs 4784128 32768 _ _ h146 block_146
  have h148 : x 4849664 = 6355126 := advance x hs 4816896 32768 _ _ h147 block_147
  have h149 : x 4882432 = 6435134 := advance x hs 4849664 32768 _ _ h148 block_148
  have h150 : x 4915200 = 475821 := advance x hs 4882432 32768 _ _ h149 block_149
  have h151 : x 4947968 = 4433843 := advance x hs 4915200 32768 _ _ h150 block_150
  have h152 : x 4980736 = 9936453 := advance x hs 4947968 32768 _ _ h151 block_151
  have h153 : x 5013504 = 3285457 := advance x hs 4980736 32768 _ _ h152 block_152
  have h154 : x 5046272 = 6550056 := advance x hs 5013504 32768 _ _ h153 block_153
  have h155 : x 5079040 = 7861945 := advance x hs 5046272 32768 _ _ h154 block_154
  have h156 : x 5111808 = 2208289 := advance x hs 5079040 32768 _ _ h155 block_155
  have h157 : x 5136020 = 5136271 := advance x hs 5111808 24212 _ _ h156 block_156
  exact h157
