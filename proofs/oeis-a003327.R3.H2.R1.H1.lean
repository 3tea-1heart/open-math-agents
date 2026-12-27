import OMAReductions.R_oeis_a003327_R3_H2_R1

-- Step oeis-a003327.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a003327.R3.H2.R1
-- Credit: @AlexZander-666
-- H1 := ∀ n : ℕ, 7373170279850 < n → n ≤ 7373170280150 → (∃ a b c : ℕ, n = a^3 + b^3 + c^3) →     (∀ q d : ℕ, 1 < d → n = q * d^3 → q ≤ 7373170279850) →     IsSumOfFourPositiveCubes n

-- Each leaf supplies four positive roots. Adjacent closed intervals join
-- without any assumption about a representation by three cubes.
private def Covered (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n ≤ hi → OMA.S_oeis_a003327.IsSumOfFourPositiveCubes n

private theorem leaf (n a b c d : ℕ)
    (h : n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : Covered n n := by
  intro k hk hk'
  exact ⟨a, b, c, d, ha, hb, hc, hd, (Nat.le_antisymm hk' hk).trans h⟩

private theorem joinIntervals {l m k r : ℕ} (left : Covered l m)
    (right : Covered k r) (adj : m + 1 = k) : Covered l r := by
  intro n hn hn'
  rcases Nat.lt_or_ge m n with h | h
  · apply right n _ hn'
    rw [← adj]
    exact Nat.succ_le_of_lt h
  · exact left n hn h

private theorem block1 : Covered 7373170279851 7373170279865 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279851 563 776 15012 15860 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279852 87 2324 15270 15605 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279853 573 752 15346 15548 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279854 365 2276 15148 15721 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279855 727 912 15380 15514 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279856 1538 2362 15364 15508 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279857 1825 1882 14154 16540 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279858 160 2308 14587 16207 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279859 11 350 14579 16229 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279860 846 2333 13676 16871 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279861 581 1016 15221 15667 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279862 969 2412 15390 15485 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279863 1695 1862 15388 15492 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279864 16 58 15411 15485 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279865 145 1762 15380 15508 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block16 : Covered 7373170279866 7373170279880 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279866 73 1801 12696 17458 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279867 307 1990 14725 16099 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279868 2129 2177 10523 18359 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279869 1253 2150 15330 15548 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279870 1508 2064 15347 15531 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279871 280 1301 15291 15599 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279872 252 472 15440 15456 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279873 1028 1237 15435 15457 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279874 235 2421 15303 15571 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279875 220 340 15355 15540 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279876 940 1381 9871 18574 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279877 779 2135 14954 15899 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279878 894 2096 15035 15827 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279879 258 1373 15305 15585 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279880 48 366 15419 15477 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block31 : Covered 7373170279881 7373170279895 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279881 848 2358 15436 15441 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279882 7 645 15329 15565 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279883 400 589 15329 15565 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279884 34 2239 11940 17821 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279885 358 1240 6661 19198 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279886 404 1286 9893 18569 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279887 710 917 14963 15903 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279888 431 1172 15298 15593 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279889 1380 1577 15244 15638 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279890 134 2164 15431 15451 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279891 308 1576 15331 15558 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279892 232 1506 15009 15859 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279893 109 663 14146 16561 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279894 145 1939 6385 19225 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279895 857 2027 13880 16739 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block46 : Covered 7373170279896 7373170279910 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279896 284 854 15012 15860 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279897 1544 1905 15167 15705 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279898 757 1274 15234 15653 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279899 1129 1446 15003 15863 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279900 341 2203 15115 15753 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279901 213 2205 15403 15478 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279902 837 2401 14959 15889 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279903 88 1768 13786 16807 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279904 1367 2066 15089 15776 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279905 1001 1061 15003 15866 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279906 315 1574 15167 15714 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279907 408 563 15328 15566 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279908 834 1141 15399 15494 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279909 420 2107 15353 15529 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279910 819 1983 15379 15505 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block61 : Covered 7373170279911 7373170279925 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279911 303 358 15424 15472 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279912 829 1753 13891 16735 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279913 1370 2393 15134 15728 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279914 1160 2145 14576 16217 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279915 56 1532 15411 15480 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279916 611 921 15370 15524 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279917 938 1719 15321 15565 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279918 483 666 15379 15516 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279919 306 1753 15301 15585 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279920 232 946 14284 16458 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279921 1753 1993 6700 19183 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279922 1211 2306 13919 16706 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279923 1442 2483 14172 16520 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279924 1019 2345 15208 15662 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279925 1040 1332 15397 15494 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block76 : Covered 7373170279926 7373170279940 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279926 134 1866 15351 15535 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279927 570 1111 15442 15452 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279928 220 1096 15223 15665 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279929 132 145 14296 16450 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279930 73 1969 15334 15550 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279931 371 1262 13448 17030 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279932 596 2135 15341 15540 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279933 707 2494 15437 15437 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279934 1315 1410 15419 15470 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279935 885 1614 15203 15679 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279936 371 1635 15445 15445 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279937 754 2217 15388 15492 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279938 1006 1453 14989 15876 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279939 346 2083 13630 16906 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279940 1022 1334 7151 19133 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block91 : Covered 7373170279941 7373170279955 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279941 68 2135 15251 15627 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279942 446 1833 14997 15866 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279943 226 335 15419 15477 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279944 985 1267 15443 15449 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279945 1465 2367 15393 15480 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279946 247 424 15248 15643 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279947 967 975 14770 16069 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279948 1600 2284 10285 18439 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279949 2063 2417 15230 15629 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279950 903 2396 14951 15896 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279951 431 676 14972 15896 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279952 882 2231 15366 15513 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279953 722 1330 15204 15681 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279954 59 346 15210 15679 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279955 918 1303 15439 15453 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block106 : Covered 7373170279956 7373170279970 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279956 1350 1933 14839 16000 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279957 40 2002 13948 16693 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279958 272 1934 15425 15461 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279959 1217 1740 15395 15491 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279960 284 1476 15332 15558 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279961 1430 2296 15401 15474 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279962 1251 2100 14839 15998 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279963 848 1438 15315 15574 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279964 48 2016 15367 15517 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279965 127 313 15354 15541 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279966 862 895 14392 16375 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279967 287 872 5258 19334 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279968 41 845 14957 15909 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279969 1652 2337 15420 15452 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279970 972 1301 15366 15525 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block121 : Covered 7373170279971 7373170279985 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279971 307 2450 15133 15731 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279972 1738 2094 15431 15445 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279973 715 777 15438 15457 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279974 1951 2430 13735 16822 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279975 52 52 7486 19087 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279976 1718 2114 14978 15872 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279977 909 1100 15347 15545 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279978 315 1838 15384 15503 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279979 1398 1658 15355 15530 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279980 2201 2251 15331 15533 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279981 205 941 15444 15451 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279982 442 487 14183 16534 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279983 958 1410 15022 15847 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279984 217 622 12775 17422 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279985 461 2381 2414 19439 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block136 : Covered 7373170279986 7373170280000 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170279986 1115 1256 14639 16176 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170279987 1175 1409 15148 15731 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279988 2059 2184 15248 15617 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279989 1613 1910 15298 15580 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279990 1213 1521 15124 15752 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279991 1945 2056 15265 15605 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279992 801 2491 15103 15757 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170279993 1108 2083 14965 15889 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279994 65 2441 11930 17822 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279995 548 1412 15075 15800 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279996 611 1043 15401 15493 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170279997 524 1463 15235 15651 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170279998 87 1113 15403 15491 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170279999 202 1889 15367 15519 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280000 515 2074 15301 15580 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block151 : Covered 7373170280001 7373170280015 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280001 1264 1351 13761 16825 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280002 559 1828 15388 15499 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280003 242 308 3875 19412 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280004 573 1400 15032 15839 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280005 140 2478 15221 15648 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280006 699 1651 15092 15782 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280007 387 2418 15387 15489 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280008 930 1296 15436 15456 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280009 730 1661 15241 15643 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280010 978 1480 9313 18721 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280011 352 1051 14074 16612 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280012 215 1853 15203 15677 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280013 1085 1325 14915 15942 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280014 376 887 15416 15479 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280015 95 2119 15320 15561 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block166 : Covered 7373170280016 7373170280030 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280016 1214 1534 15374 15514 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280017 30 828 15393 15502 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280018 1711 2100 14899 15942 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280019 52 598 15214 15675 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280020 1459 2113 10864 18250 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280021 653 1880 15056 15812 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280022 416 2118 14231 16487 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280023 1279 1472 15296 15590 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280024 1686 2028 15224 15648 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280025 1086 1404 15236 15649 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280026 115 1195 15167 15717 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280027 163 1126 15410 15484 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280028 1051 2428 14865 15970 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280029 25 1681 14584 16219 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280030 737 1667 15095 15779 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block181 : Covered 7373170280031 7373170280045 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280031 860 1826 14663 16152 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280032 90 1679 15036 15833 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280033 401 2064 15041 15823 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280034 77 2125 15364 15518 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280035 852 862 15283 15608 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280036 435 1801 15193 15687 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280037 433 1969 14835 16006 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280038 490 673 13414 17053 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280039 1082 1199 15446 15446 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280040 650 2036 15440 15444 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280041 497 972 15254 15636 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280042 927 2142 15390 15491 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280043 1043 2076 15313 15567 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280044 442 911 15445 15450 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280045 573 787 15405 15490 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block196 : Covered 7373170280046 7373170280060 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280046 913 1372 13677 16882 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280047 1489 2089 15082 15781 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280048 356 1718 14876 15974 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280049 929 2354 15243 15629 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280050 1475 2219 15381 15495 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280051 8 645 15329 15565 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280052 833 2116 15171 15702 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280053 288 757 15338 15556 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280054 796 1734 15313 15573 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280055 1084 1831 15228 15652 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280056 736 1588 14812 16030 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280057 245 521 11582 17987 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280058 1754 2279 13514 16971 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280059 1049 2078 15427 15455 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280060 38 2364 15323 15553 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block211 : Covered 7373170280061 7373170280075 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280061 768 2250 15370 15509 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280062 789 1225 15249 15639 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280063 1086 1791 15103 15769 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280064 91 2269 14694 16120 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280065 961 1351 10873 18256 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280066 224 725 14597 16214 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280067 603 1520 15149 15731 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280068 1286 2252 14211 16497 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280069 501 1088 15134 15748 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280070 582 1515 15427 15464 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280071 175 948 15360 15534 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280072 344 418 15436 15460 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280073 354 1198 14896 15961 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280074 289 457 15439 15457 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280075 230 1436 12683 17468 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block226 : Covered 7373170280076 7373170280090 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280076 117 1127 14498 16292 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280077 413 2402 15364 15512 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280078 351 449 15323 15571 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280079 1010 2479 15272 15598 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280080 1035 1900 15424 15461 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280081 1537 2095 14534 16249 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280082 535 1839 15283 15601 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280083 937 1249 15145 15736 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280084 1007 1037 15350 15542 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280085 1589 1640 15056 15810 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280086 375 1929 15419 15467 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280087 34 1986 15104 15767 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280088 1197 1587 15405 15483 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280089 433 1334 15370 15522 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280090 1789 2112 15078 15781 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block241 : Covered 7373170280091 7373170280105 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280091 1300 1432 15438 15451 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280092 637 2479 7930 19000 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280093 218 653 13994 16670 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280094 104 825 14948 15917 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280095 887 2000 15316 15566 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280096 2198 2310 15405 15459 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280097 1078 1244 15370 15521 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280098 2277 2470 15261 15594 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280099 148 155 15412 15484 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280100 523 2101 13689 16867 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280101 2050 2413 11770 17884 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280102 1547 1739 15272 15608 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280103 1560 2138 15398 15479 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280104 129 1002 15140 15743 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280105 241 470 15438 15458 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block256 : Covered 7373170280106 7373170280120 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280106 811 1247 15253 15635 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280107 1131 2454 15228 15640 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280108 992 1081 15427 15466 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280109 687 2332 15439 15439 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280110 649 1357 15040 15832 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280111 812 1679 11120 18164 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280112 62 410 15423 15473 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280113 455 2324 13815 16779 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280114 443 799 15146 15738 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280115 1624 2472 15411 15458 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280116 632 1360 15397 15495 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280117 261 1230 15028 15844 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280118 466 1867 15267 15616 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280119 1306 1780 14962 15895 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280120 1019 1799 15377 15509 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block271 : Covered 7373170280121 7373170280135 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280121 1847 2468 15381 15485 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280122 800 1325 14805 16038 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280123 51 254 15318 15576 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280124 141 1216 15375 15518 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280125 778 1932 15384 15501 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280126 1153 2200 15405 15474 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280127 874 2263 14086 16590 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280128 1726 1996 15223 15649 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280129 1088 2336 12353 17624 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280130 170 1640 15437 15453 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280131 1403 1855 15386 15497 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280132 1484 2196 15359 15517 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280133 1464 1583 15399 15487 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280134 1995 2295 15397 15471 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280135 631 2146 15430 15452 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

private theorem block286 : Covered 7373170280136 7373170280150 :=
  (joinIntervals
    (joinIntervals
      (joinIntervals
        (leaf 7373170280136 348 418 14815 16033 rfl (by decide) (by decide) (by decide) (by decide))
        (joinIntervals
          (leaf 7373170280137 1444 2137 8257 18943 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280138 965 1109 13019 17285 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280139 1067 2259 15197 15674 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280140 347 787 15173 15713 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280141 441 2384 15345 15531 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280142 431 913 15359 15535 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (leaf 7373170280143 207 393 14268 16471 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280144 1693 2071 15351 15525 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280145 829 2175 15436 15445 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280146 2116 2275 12190 17695 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl)
      (joinIntervals
        (joinIntervals
          (leaf 7373170280147 758 1907 14771 16061 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280148 840 1229 15167 15716 rfl (by decide) (by decide) (by decide) (by decide)) rfl)
        (joinIntervals
          (leaf 7373170280149 1298 1590 15381 15506 rfl (by decide) (by decide) (by decide) (by decide))
          (leaf 7373170280150 435 583 15275 15617 rfl (by decide) (by decide) (by decide) (by decide)) rfl) rfl) rfl) rfl)

theorem OMA.solution : OMA.R_oeis_a003327_R3_H2_R1.H1 := by
  intro n hlow hhigh _ _
  exact (joinIntervals
    (joinIntervals
      (joinIntervals
        (joinIntervals
          block1
          block16 rfl)
        (joinIntervals
          block31
          (joinIntervals
            block46
            block61 rfl) rfl) rfl)
      (joinIntervals
        (joinIntervals
          block76
          block91 rfl)
        (joinIntervals
          block106
          (joinIntervals
            block121
            block136 rfl) rfl) rfl) rfl)
    (joinIntervals
      (joinIntervals
        (joinIntervals
          block151
          block166 rfl)
        (joinIntervals
          block181
          (joinIntervals
            block196
            block211 rfl) rfl) rfl)
      (joinIntervals
        (joinIntervals
          block226
          block241 rfl)
        (joinIntervals
          block256
          (joinIntervals
            block271
            block286 rfl) rfl) rfl) rfl) rfl) n (Nat.succ_le_of_lt hlow) hhigh
