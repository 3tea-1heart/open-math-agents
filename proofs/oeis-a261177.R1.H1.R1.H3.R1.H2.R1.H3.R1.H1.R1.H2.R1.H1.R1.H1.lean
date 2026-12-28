import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
/- OEIS A261177, Delacorte number-placement problem. Follows the registered physical-corner normalization of @thehalvo and original contributors. The bound is proved independently from the actual board, not by assuming stationarity. -/
namespace PhysicalTile24
namespace ExactSeatDeletions
abbrev Cell := Fin 64
def eraseAt (i:Cell) : List (Cell×Cell)→Nat
 | [] => 0
 | (j,p)::tail => (if i=j then 2^p.val else 0) ||| eraseAt i tail
theorem test (i p:Cell)(ls:List (Cell×Cell)):
 (eraseAt i ls).testBit p.val=decide ((i,p)∈ls) := by
 induction ls with
 | nil => simp [eraseAt]
 | cons x ls ih =>
    obtain ⟨j,t⟩:=x
    by_cases id:i=j
    · subst j
      by_cases pos:p=t
      · subst t
        simp [eraseAt,Nat.testBit_or,Nat.testBit_two_pow,ih]
      · have diff:p.val≠t.val:=fun h=>pos (Fin.ext h)
        simp [eraseAt,Nat.testBit_or,Nat.testBit_two_pow,ih,diff,Ne.symm diff,pos,Ne.symm pos]
    · simp [eraseAt,id,Nat.testBit_or,ih,Ne.symm id]
theorem exact (old new_:Array Nat)(ban:List (Cell×Cell))
    (certificate:∀i:Cell,(new_[i.val]! ||| eraseAt i ban)=old[i.val]! ∧
                   (new_[i.val]! &&& eraseAt i ban)=0)(i p:Cell):
 ((new_[i.val]!).testBit p.val=true) ↔ ((old[i.val]!).testBit p.val=true ∧ (i,p)∉ban):=by
 have A:=congrArg (fun n:Nat=>n.testBit p.val) (certificate i).1
 have B:=congrArg (fun n:Nat=>n.testBit p.val) (certificate i).2
 simp only [Nat.testBit_or,test] at A
 simp only [Nat.testBit_and,test] at B
 by_cases excl:(i,p)∈ban
 · simp_all
 · simp_all
end ExactSeatDeletions
def genuineWageRow0 : Array Int := #[0,0,0,0,0,0,0,0]
def genuineWageRow1 : Array Int := #[47664,23584,7696,0,0,0,0,0]
def genuineWageRow2 : Array Int := #[260096,12288,0,0,0,0,12288,260096]
def genuineWageRow3 : Array Int := #[75601,44336,8192,8192,0,0,0,0]
def genuineWageRow4 : Array Int := #[260096,0,0,0,0,0,0,0]
def genuineWageRow5 : Array Int := #[0,0,0,23534,0,0,0,0]
def genuineWageRow6 : Array Int := #[210944,0,0,0,0,0,0,0]
def genuineWageRow7 : Array Int := #[0,0,0,2048,0,0,0,0]
def genuineWageRow8 : Array Int := #[0,0,29104,0,0,29105,0,0]
def genuineWageRow9 : Array Int := #[0,0,0,73296,74108,0,0,0]
def genuineWageRow10 : Array Int := #[0,0,0,0,49152,0,0,0]
def genuineWageRow11 : Array Int := #[57344,0,0,6144,6144,0,0,0]
def genuineWageRow12 : Array Int := #[47664,23584,164795,311818,0,0,0,0]
def genuineWageRow13 : Array Int := #[4608,0,0,0,0,0,0,0]
def genuineWageRow14 : Array Int := #[16384,0,0,16384,0,0,0,0]
def genuineWageRow15 : Array Int := #[927,0,0,212385,0,0,0,0]
def genuineWageRow16 : Array Int := #[0,0,0,281707,283446,1796,0,0]
def genuineWageRow17 : Array Int := #[0,0,0,9808,0,0,0,0]
def genuineWageRow18 : Array Int := #[0,0,10240,0,0,10240,0,0]
def genuineWageRow19 : Array Int := #[0,0,0,24144,0,0,44006,0]
def genuineWageRow20 : Array Int := #[0,0,0,16384,16384,0,0,0]
def genuineWageRow21 : Array Int := #[0,618,0,11856,11856,0,0,0]
def genuineWageRow22 : Array Int := #[0,0,0,141438,0,33944,0,0]
def genuineWageRow23 : Array Int := #[0,0,155163,6144,6144,1796,0,0]
def genuineWageRow24 : Array Int := #[0,0,8192,0,0,0,0,0]
def genuineWageRow25 : Array Int := #[0,0,6144,0,0,0,0,0]
def genuineWageRow26 : Array Int := #[0,0,0,0,77391,0,0,0]
def genuineWageRow27 : Array Int := #[0,0,0,432,49152,0,0,0]
def genuineWageRow28 : Array Int := #[48672,24256,8032,0,0,0,0,0]
def genuineWageRow29 : Array Int := #[0,12288,0,0,0,0,0,0]
def genuineWageRow30 : Array Int := #[804,0,0,0,0,0,0,0]
def genuineWageRow31 : Array Int := #[0,0,1,1,1,1,0,0]
def genuineWageRow32 : Array Int := #[0,0,0,0,8192,19862,48699,75436]
def genuineWageRow33 : Array Int := #[0,12288,0,0,0,0,12288,260096]
def genuineWageRow34 : Array Int := #[0,53935,0,48605,2190,0,52548,0]
def genuineWageRow35 : Array Int := #[210944,0,0,0,0,0,0,210944]
def genuineWageRow36 : Array Int := #[0,41135,0,0,56911,0,41947,0]
def genuineWageRow37 : Array Int := #[0,27127,8624,0,0,0,0,0]
def genuineWageRow38 : Array Int := #[0,0,32768,0,0,0,1,0]
def genuineWageRow39 : Array Int := #[0,6144,0,0,0,0,0,0]
def genuineWageRow40 : Array Int := #[0,0,28672,0,0,28672,0,0]
def genuineWageRow41 : Array Int := #[0,0,0,51588,0,0,0,0]
def genuineWageRow42 : Array Int := #[0,0,0,0,0,26551,0,0]
def genuineWageRow43 : Array Int := #[0,0,4096,0,0,0,0,0]
def genuineWageRow44 : Array Int := #[0,0,0,0,0,4096,0,0]
def genuineWageRow45 : Array Int := #[0,0,0,0,69767,0,0,0]
def genuineWageRow46 : Array Int := #[48673,24257,8032,9860,0,155418,0,0]
def genuineWageRow47 : Array Int := #[32768,0,0,0,0,0,0,0]
def genuineWageRow48 : Array Int := #[0,0,89937,212385,0,0,812,0]
def genuineWageRow49 : Array Int := #[0,1,0,0,0,0,0,0]
def genuineWageRow50 : Array Int := #[0,812,1,74186,72929,1,0,0]
def genuineWageRow51 : Array Int := #[0,0,10240,0,0,0,0,53248]
def genuineWageRow52 : Array Int := #[0,0,0,20048,20048,0,0,0]
def genuineWageRow53 : Array Int := #[0,0,0,11856,0,0,0,0]
def genuineWageRow54 : Array Int := #[0,1,1,180223,189663,71291,0,1]
def genuineWageRow55 : Array Int := #[0,0,3232,246337,3355,0,0,0]
def genuineWageRow56 : Array Int := #[0,0,574,574,574,574,0,0]
def genuineWageRow57 : Array Int := #[802816,409600,147456,16384,16384,147456,409600,802816]
def genuineWageRow58 : Array Int := #[1204224,614400,221184,24576,24576,221184,614400,1204224]
def genuineWageRow59 : Array Int := #[1329664,678400,244224,27136,27136,244224,678400,1329664]
def genuineWageRow60 : Array Int := #[1605632,819200,294912,32768,32768,294912,819200,1605632]
def genuineWageRow61 : Array Int := #[1404928,716800,258048,28672,28672,258048,716800,1404928]
def genuineWageRow62 : Array Int := #[1981952,1011200,364032,40448,40448,364032,1011200,1981952]
def genuineWageRow63 : Array Int := #[1480192,755200,271872,30208,30208,271872,755200,1480192]
def genuineWageRow64 : Array Int := #[2007040,1024000,368640,40960,40960,368640,1024000,2007040]
def genuineWageRow65 : Array Int := #[1856512,947200,340992,37888,37888,340992,947200,1856512]
def genuineWageRow66 : Array Int := #[2107392,1075200,387072,43008,43008,387072,1075200,2107392]
def genuineWageRow67 : Array Int := #[1430016,729600,262656,29184,29184,262656,729600,1430016]
def genuineWageRow68 : Array Int := #[2632504,1342760,483096,53512,54008,484584,1345240,2635976]
def genuineWageRow69 : Array Int := #[-1340812,-2276748,-2747788,-2977164,-2977164,-2747788,-2276748,-1340812]
def genuineWageRow70 : Array Int := #[-1354018,-2424813,-3136705,-3494796,-3494796,-3132300,-2421335,-1354018]
def genuineWageRow71 : Array Int := #[2333184,1182208,413262,24142,24142,415638,1185686,2336662]
def genuineWageRow72 : Array Int := #[2484049,1292731,478347,104726,104726,490182,1296209,2484049]
def genuineWageRow73 : Array Int := #[1660928,712704,253952,24576,24576,253952,712704,1400832]
def genuineWageRow74 : Array Int := #[2674036,1358186,488448,77806,54272,488448,1358178,2674380]
def genuineWageRow75 : Array Int := #[1686528,750592,267264,25600,25600,267264,750592,1475584]
def genuineWageRow76 : Array Int := #[2709504,1382400,497664,57344,55296,497664,1382400,2713909]
def genuineWageRow77 : Array Int := #[2341542,1182817,427414,50582,50582,427414,1186470,2341542]
def genuineWageRow78 : Array Int := #[2082304,1052160,382464,32256,32256,382464,1052160,2082304]
def genuineWageRow79 : Array Int := #[1354752,691200,226304,-3072,-3072,226304,691200,1332224]
def genuineWageRow80 : Array Int := #[3236352,1651200,594432,66048,66048,594432,1651200,3236352]
def genuineWageRow81 : Array Int := #[1906688,952320,309248,2048,-18432,309248,952320,1906688]
def genuineWageRow82 : Array Int := #[-1342860,-2375052,-3034076,-3419532,-3419532,-3034075,-2387340,-1342860]
def genuineWageRow83 : Array Int := #[11251703,10102775,9330679,8898551,8902029,9334157,10106253,11255181]
def genuineWageRow84 : Array Int := #[-1467472,-2891141,-3815273,-4200729,-4200729,-3815273,-2887663,-1463994]
def genuineWageRow85 : Array Int := #[1505280,770048,249856,-24576,-24576,249856,770048,1505280]
def genuineWageRow86 : Array Int := #[3487232,1779200,640512,71168,71168,640512,1779200,3487232]
def genuineWageRow87 : Array Int := #[1555456,762880,232448,-52224,-52224,232448,762880,1547264]
def genuineWageRow88 : Array Int := #[2734255,1361210,439744,-15797,54288,439744,1364688,2734738]
def genuineWageRow89 : Array Int := #[1956864,998400,359424,39936,39936,359424,998400,1956864]
def genuineWageRow90 : Array Int := #[1863680,921600,331776,43008,43008,331776,921600,1806336]
def genuineWageRow91 : Array Int := #[2082304,1062400,382464,42496,42496,382464,1062400,2082304]
def genuineWageRow92 : Array Int := #[3385144,1749950,825167,439710,128388,669556,1752774,3388616]
def genuineWageRow93 : Array Int := #[1886208,960000,345600,38400,38400,345600,960000,1881600]
def genuineWageRow94 : Array Int := #[1948160,985600,354816,55808,39424,354816,985600,1931776]
def genuineWageRow95 : Array Int := #[3207786,1683147,667339,371820,159435,667339,1683147,3211264]
def genuineWageRow96 : Array Int := #[3408490,1784560,724005,473232,473232,724874,1786299,3411968]
def genuineWageRow97 : Array Int := #[2483712,1277440,456192,70736,60928,456192,1277440,2483712]
def genuineWageRow98 : Array Int := #[2856554,1463914,540594,81842,81842,540594,1467392,2860032]
def genuineWageRow99 : Array Int := #[1778688,896000,355328,66560,66560,355328,896000,1756160]
def genuineWageRow100 : Array Int := #[3637760,1856000,668160,74240,74240,668160,1856000,3637760]
def genuineWageRow101 : Array Int := #[2609152,1351680,520192,134736,90112,520192,1395686,2609152]
def genuineWageRow102 : Array Int := #[1931776,985600,354816,55808,55808,354816,985600,1931776]
def genuineWageRow103 : Array Int := #[5514636,4298742,3466636,3081180,3081180,3466636,4285836,5514636]
def genuineWageRow104 : Array Int := #[-5760909,-7279855,-8241409,-8589443,-8727403,-8203987,-7276377,-5757431]
def genuineWageRow105 : Array Int := #[2032128,1036800,373248,41472,41472,373248,1036800,2032128]
def genuineWageRow106 : Array Int := #[7635642,6036463,5112330,4414004,4413192,4958520,6039941,7639120]
def genuineWageRow107 : Array Int := #[2007040,1024000,376832,40960,40960,368640,1024000,2007040]
def genuineWageRow108 : Array Int := #[1906688,970752,382976,94208,94208,376832,970752,1906688]
def genuineWageRow109 : Array Int := #[4440576,2265600,815616,90624,90624,815616,2265600,4440576]
def genuineWageRow110 : Array Int := #[1965056,1029120,412672,123904,123904,412672,1029120,1956864]
def genuineWageRow111 : Array Int := #[2981994,1567135,641264,178416,255807,641264,1568874,2985472]
def genuineWageRow112 : Array Int := #[2809373,1438314,516847,61738,131391,516847,1441792,2809856]
def genuineWageRow113 : Array Int := #[1856113,946915,340821,37831,37945,341163,947485,1856911]
def genuineWageRow114 : Array Int := #[2633680,1343600,483600,53680,53840,484080,1344400,2634800]
def genuineWageRow115 : Array Int := #[1404928,729088,258048,28672,28672,258048,716800,1404928]
def genuineWageRow116 : Array Int := #[2182656,1112673,399846,41878,41878,401142,1113723,2182656]
def genuineWageRow117 : Array Int := #[-1343372,-2494348,-3264005,-3653125,-3651983,-3262863,-2493298,-1342322]
def genuineWageRow118 : Array Int := #[-1416865,-2604870,-3410732,-3796188,-3796188,-3410732,-2603820,-1416865]
def genuineWageRow119 : Array Int := #[-1596812,-2272652,-2743692,-2973068,-2973068,-2743692,-2272652,-1336716]
def genuineWageRow120 : Array Int := #[-1415129,-2678324,-3601062,-3986519,-4032820,-3600720,-2677516,-1415134]
def genuineWageRow121 : Array Int := #[-1337740,-2273676,-2757004,-2998668,-2998668,-2757004,-2273676,-1337740]
def genuineWageRow122 : Array Int := #[-1428752,-2714721,-3640592,-4082960,-4026049,-3640592,-2713909,-1424347]
def genuineWageRow123 : Array Int := #[-1362722,-2495132,-3268226,-3653682,-3653682,-3276850,-2518483,-1362722]
def genuineWageRow124 : Array Int := #[-1344396,-2374540,-3011468,-3394444,-3394444,-3044236,-2374107,-1344396]
def genuineWageRow125 : Array Int := #[-1610124,-2245004,-2716044,-2945420,-2945420,-2716044,-2251148,-1610124]
def genuineWageRow126 : Array Int := #[-1314188,-2268556,-2911628,-3243404,-3243404,-2911628,-2268556,-1314188]
def genuineWageRow127 : Array Int := #[2107392,1062912,415744,30720,30720,415744,1063962,2107392]
def genuineWageRow128 : Array Int := #[-10266098,-11414912,-12186894,-12567320,-12576761,-12181383,-11413866,-10264824]
def genuineWageRow129 : Array Int := #[2885924,1463182,511726,3822,3461,537793,1463994,2888590]
def genuineWageRow130 : Array Int := #[-1488268,-2223500,-2739596,-3018124,-3018124,-2743692,-2223500,-1488268]
def genuineWageRow131 : Array Int := #[-1403276,-2195852,-2726284,-3010956,-3010956,-2722188,-2195852,-1411468]
def genuineWageRow132 : Array Int := #[-1366427,-2738545,-3661421,-4128797,-4046878,-3660939,-2737733,-1366427]
def genuineWageRow133 : Array Int := #[1806336,921600,331776,36864,36864,331776,921600,1806336]
def genuineWageRow134 : Array Int := #[3384535,1750267,668631,138093,128507,824871,1751071,3387839]
def genuineWageRow135 : Array Int := #[1914368,960000,345600,38400,38400,345600,960000,1881600]
def genuineWageRow136 : Array Int := #[1931776,985600,354816,39424,39424,354816,985600,1931776]
def genuineWageRow137 : Array Int := #[3206859,1683147,757276,371820,159435,667339,1683959,3211264]
def genuineWageRow138 : Array Int := #[7111950,5488947,4425972,3893492,3893369,4425726,5489759,7116355]
def genuineWageRow139 : Array Int := #[2483712,1277008,456192,60928,60928,456192,1277440,2483712]
def genuineWageRow140 : Array Int := #[2858583,1466869,539993,155540,155539,541477,1467677,2860431]
def genuineWageRow141 : Array Int := #[1702912,820224,279552,-9216,-9216,269312,820224,1756160]
def genuineWageRow142 : Array Int := #[2609152,1351680,520192,134736,134736,520192,1351680,2609152]
def genuineWageRow143 : Array Int := #[4929420,3983244,3352460,3037068,3037068,3352460,3983244,4929420]
def genuineWageRow144 : Array Int := #[2508800,1291238,460800,75344,63488,460800,1292288,2508800]
def genuineWageRow145 : Array Int := #[7274640,5756621,4754428,4445292,4445291,4831229,5757429,7277301]
def genuineWageRow146 : Array Int := #[3283862,1685610,655466,374283,130940,651750,1686422,3286528]
def genuineWageRow147 : Array Int := #[5031308,4048268,3392908,3065228,3065228,3392908,4048268,5031308]
def genuineWageRow148 : Array Int := #[1906688,970752,376832,94208,94208,376832,970752,1906688]
def genuineWageRow149 : Array Int := #[2981472,1567539,641667,178933,179047,642009,1568347,2985871]
def genuineWageRow150 : Array Int := #[10811617,9441484,8518609,8087961,8096153,8519091,9442296,10811617]
open Finset
namespace SeatSets
def masks : Array Nat := #[36028797018963838,9151314442816847742,4539628424389459838,72057594037927936,9223372036854775808,72057594037927804,216172782113783672,504403158265495408,1080863910568918880,128,9151314442816847740,2233785415175765824,4539628424389459712,1,9151314442816847360,26646985310208,66125924401152,6821809940600832,17000933370510336,1764921512537783832,17027476873952256,4352381050895427132,4341612429696827424,4342175383962075708,4342034094562017792,4323598035499155836,7386326700872794470,4342175381797814836,2774641236496187750,16961350949551104,4792111478498951232,4792111478498951490,4792253315507388738,1758165828521584152,1746344164074863640,9115709511833846140,9054799265792,8020277619211264,9054798741504,17027476873951232,26646984785920,258706243584,258705719296,258704670720,9054797692928,26646983737344,121267290112,121266765824,121265717248,121198608384,258637561856,9054730584064,26646916628480,52547813376,52547289088,52546240512,52479131648,121064390656,258503344128,9054596366336,26646782410752,18188075008,18187550720,18186502144,258234908672,9054327930880,26646513975296,1008205824,1007681536,9053791059968,26645977104384,471334912,26628797235200,2594215222373777440,4342175381797814820,2774640682445406566,4792111478507405634,7386326700872794468,26543503441920,6795266437158912,1747960161588232728,4324019696052535296,2594215222373842980,2594214122862149632,4323598035499155516,28783572718593024,2612792570836763172,4792111478498951168,4323597479284113468,202899456,2318210313230336,470810624,6821809940598784,9036611190784,26594437496832,6755684016199680,10205666933351424,2018176686838775808,1729382813125313048,1729382813125329432,8487270,1739588480058680856,4791830003522240512,4323598035499172412,4647996290423062850,7386326700864307200]
def read (indices:Array Nat) : Array Nat := indices.map fun i=>masks[i]?.getD 0
end SeatSets
namespace DelAxisTolls
section
def axisProgress (pick : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | j+1 => axisProgress pick j + pick j
def paid (price : ℕ → ℕ → ℤ) (pick : ℕ → ℕ) : ℕ → ℤ
 | 0 => 0
 | j+1 => paid price pick j + price j (pick j)
structure Axis (n : ℕ) where
  allow : ℕ → ℕ → Bool
  seen : ℕ → ℕ → Bool
  price : ℕ → ℕ → ℤ
  F : ℕ → ℕ → ℤ
  B : ℕ → ℕ → ℤ
  endCost : ℕ → ℤ
  initSeen : seen 0 0 = true
  initF : F 0 0 ≤ 0
  nextSeen : ∀j<n, ∀z, seen j z = true → ∀x, allow j x = true → seen (j+1) (z+x) = true
  front : ∀j<n, ∀z, seen j z = true → ∀x, allow j x = true →
    F (j+1) (z+x) ≤ F j z + price j x
  back : ∀j<n, ∀z, seen j z = true → ∀x, allow j x = true →
    B j z ≤ price j x + B (j+1) (z+x)
  finish : ∀z, seen n z = true → B n z ≤ endCost z
theorem frontBounds {n : ℕ} (a : Axis n) (p : ℕ → ℕ) (fits : ∀ j<n,a.allow j (p j)=true) :
    ∀ j≤n, a.seen j (axisProgress p j)=true ∧ a.F j (axisProgress p j) ≤ paid a.price p j := by
 intro j hj
 induction j with
 | zero => exact ⟨a.initSeen,a.initF⟩
 | succ j ih =>
   have h : j < n := by omega
   obtain ⟨s,v⟩:=ih (by omega)
   exact ⟨a.nextSeen j h _ s _ (fits j h),
          (a.front j h _ s _ (fits j h)).trans (add_le_add_left v _)⟩
theorem backBounds {n : ℕ} (a : Axis n) (p : ℕ → ℕ) (fits : ∀ j<n,a.allow j (p j)=true)
    (j : ℕ) (hj : j≤n) :
    paid a.price p j + a.B j (axisProgress p j) ≤ paid a.price p n + a.endCost (axisProgress p n) := by
 have general : ∀ d j, j+d=n →
     paid a.price p j+a.B j (axisProgress p j) ≤ paid a.price p n+a.endCost (axisProgress p n) := by
   intro d
   induction d with
   | zero =>
     intro j h
     have e : j=n := by omega
     subst j
     exact add_le_add_right (a.finish _ ((frontBounds a p fits n (by omega)).1)) _
   | succ d ih =>
     intro k h
     have hk : k<n := by omega
     have v := a.back k hk _ (frontBounds a p fits k (by omega)).1 _ (fits k hk)
     have z := ih (k+1) (by omega)
     simp only [axisProgress,paid] at z
     linarith
 exact general (n-j) j (by omega)
theorem conditional {n : ℕ} (a : Axis n) (p : ℕ → ℕ) (fits : ∀ j<n,a.allow j (p j)=true)
    (j : ℕ) (hj : j<n) (lower : ℤ)
    (cut : ∀ z, a.seen j z=true → lower ≤ a.F j z+a.price j (p j)+a.B (j+1) (z+p j)) :
    lower ≤ paid a.price p n + a.endCost (axisProgress p n) := by
  obtain ⟨s,v⟩:=frontBounds a p fits j (by omega)
  have f:=cut _ s
  have b:=backBounds a p fits (j+1) (by omega)
  simp only [paid,axisProgress] at b
  linarith
end
section
structure PhysicalSheet where
  n : ℕ
  allowedMask : Array ℕ
  seenMask : Array ℕ
  forward : Array ℤ
  backward : Array ℤ
  wages : Array ℤ
  finalCost : Array ℤ
  forcedFloor : Array ℤ
namespace PhysicalSheet
theorem both {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by cases a <;> cases b <;> simp_all
def width (t : PhysicalSheet) := 7*t.n+1
def allowed (t : PhysicalSheet) (j x : ℕ) := decide (x<8) && (t.allowedMask[j]?.getD 0).testBit x
def reached (t : PhysicalSheet) (j z : ℕ) := decide (z<t.width) && (t.seenMask[j]?.getD 0).testBit z
def f (t : PhysicalSheet) (j z : ℕ) := t.forward[j*t.width+z]?.getD 0
def b (t : PhysicalSheet) (j z : ℕ) := t.backward[j*t.width+z]?.getD 0
def pay (t : PhysicalSheet) (j x : ℕ) := t.wages[j*8+x]?.getD 0
def terminal (t : PhysicalSheet) (z : ℕ) := t.finalCost[z]?.getD 0
def floorAt (t : PhysicalSheet) (j x : ℕ) := t.forcedFloor[j*8+x]?.getD 0
def edgeOK (t : PhysicalSheet) (j z x : ℕ) : Bool :=
  if t.reached j z && t.allowed j x then
    t.reached (j+1) (z+x) &&
      decide (t.f (j+1) (z+x) ≤ t.f j z + t.pay j x) &&
      decide (t.b j z ≤ t.pay j x + t.b (j+1) (z+x)) &&
      decide (t.floorAt j x ≤ t.f j z + t.pay j x + t.b (j+1) (z+x))
  else true
def check (t : PhysicalSheet) : Bool :=
   t.reached 0 0 && decide (t.f 0 0 ≤ 0) &&
   ((List.range t.width).all fun z => !(t.reached t.n z) || decide (t.b t.n z ≤ t.terminal z)) &&
   ((List.range t.n).all fun j => (List.range t.width).all fun z => (List.range 8).all fun x => t.edgeOK j z x)
theorem localFacts (t : PhysicalSheet) (ht : t.check=true) (j z x : ℕ) (hj : j<t.n)
    (hz : t.reached j z=true) (hx : t.allowed j x=true) :
    t.reached (j+1) (z+x)=true ∧ t.f (j+1) (z+x) ≤ t.f j z+t.pay j x ∧
    t.b j z ≤ t.pay j x+t.b (j+1) (z+x) ∧ t.floorAt j x ≤ t.f j z+t.pay j x+t.b (j+1) (z+x) := by
  have zz : z<t.width := of_decide_eq_true ((both hz).1)
  have xx : x<8 := of_decide_eq_true ((both hx).1)
  have hh := (both ht).2
  have h1 := List.all_eq_true.mp hh j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 z (List.mem_range.mpr zz)
  have h3 := List.all_eq_true.mp h2 x (List.mem_range.mpr xx)
  simpa [edgeOK,hz,hx,and_assoc] using h3
def toAxis (t : PhysicalSheet) (h : t.check=true) : Axis t.n where
 allow := t.allowed
 seen := t.reached
 price := t.pay
 F := t.f
 B := t.b
 endCost := t.terminal
 initSeen := (both ((both ((both h).1)).1)).1
 initF := of_decide_eq_true (both ((both ((both h).1)).1)).2
 nextSeen := fun j hj z hz x hx => (t.localFacts h j z x hj hz hx).1
 front := fun j hj z hz x hx => (t.localFacts h j z x hj hz hx).2.1
 back := fun j hj z hz x hx => (t.localFacts h j z x hj hz hx).2.2.1
 finish := by
   intro z hz
   have zz : z<t.width := of_decide_eq_true ((both hz).1)
   have h1 := (both ((both h).1)).2
   have h2 := List.all_eq_true.mp h1 z (List.mem_range.mpr zz)
   simpa [hz] using h2
theorem exactBill (t : PhysicalSheet) (h : t.check=true) (p : ℕ→ℕ)
    (hp : ∀j<t.n, t.allowed j (p j)=true) (j : ℕ) (hj : j<t.n) :
    t.floorAt j (p j) ≤ paid t.pay p t.n + t.terminal (axisProgress p t.n) := by
  exact conditional (t.toAxis h) p hp j hj _ (fun z hz => (t.localFacts h j z (p j) hj hz (hp j hj)).2.2.2)
end PhysicalSheet
end
end DelAxisTolls
section
namespace Del8
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
def y (s : Cell) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 32, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 32, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)
theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 32, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 32, w d i (q i)) =
    ∑ d ∈ Icc 1 32, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel
end Del8
namespace GridScore
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 8 : ℕ)
def row (s : Cell) : ℤ := (s.val / 8 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem translateThenDouble (s : Finset Cell) (f : Cell → ℤ) :
    dispersion s (fun i => 2 * f i - 7) = 4 * dispersion s f := by
  have ha : (∑ i ∈ s, (2 * f i - 7)) = 2 * (∑ i ∈ s, f i) - (s.card : ℤ)*7 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  have hb : (∑ i ∈ s, (2 * f i - 7)^2) =
      4 * (∑ i ∈ s,(f i)^2) - 28 * (∑ i ∈ s,f i) + (s.card : ℤ)*49 := by
    calc
      _ = ∑ i ∈ s, (4*(f i)^2 - 28*f i + 49) := by apply Finset.sum_congr rfl;intro i hi;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum];simp
  unfold dispersion
  change (s.card:ℤ)*(∑ i ∈ s,(2*f i-7)^2)-(∑i ∈ s,(2*f i-7))^2 = _
  rw [ha,hb]
  ring
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
def original (q : Board) : ℤ :=
  ∑ d ∈ Icc 1 32, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
theorem genuineCenteredValueIsFourTimesAnInteger (q : Board) : registered q = 4 * original q := by
  unfold registered
  change (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((2*row (q i)-7)^2+(2*column (q i)-7)^2)) -
       (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, (2*row (q i)-7))^2+(∑ i ∈ labels d,(2*column (q i)-7))^2)) = _
  rw [interchange,←Finset.sum_sub_distrib]
  unfold original
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have a:=translateThenDouble (labels d) (fun i => row (q i))
  have b:=translateThenDouble (labels d) (fun i => column (q i))
  simp only [dispersion] at a b ⊢
  rw [Finset.sum_add_distrib]
  linear_combination (d.totient : ℤ)*a + (d.totient : ℤ)*b
end GridScore
namespace DelacortePhysicalChannels
end DelacortePhysicalChannels
end
namespace SignedDonors
section
open DelAxisTolls
open DelAxisTolls.PhysicalSheet
abbrev Cell := Del8.Cell
abbrev Board := Del8.Board
def rx (q : Board) (o : ℕ→Cell) (j : ℕ) := (q (o j)).val/8
def cy (q : Board) (o : ℕ→Cell) (j : ℕ) := (q (o j)).val%8
theorem priceSum (pr : ℕ→ℕ→ℤ) (p : ℕ→ℕ) (n : ℕ) :
    paid pr p n=∑j∈range n,pr j (p j) := by
  induction n with
  | zero=>simp [paid]
  | succ n ih=>simp [paid,ih,sum_range_succ]
theorem freeAxis (p : ℕ→ℕ) (n : ℕ) :
    ∑j∈range n,(2*(p j:ℤ)-7) = 2*((axisProgress p n:ℕ):ℤ)-7*(n:ℤ) := by
  induction n with
  | zero=>simp [axisProgress]
  | succ n ih=>rw [sum_range_succ,ih];simp only [axisProgress,Nat.cast_succ,Nat.cast_add];ring
theorem oneOriginalBank (q : Board) (d n : ℕ) (K : ℤ)
    (w : Del8.Wage) (frozen : Finset Cell) (o : ℕ→Cell)
    (cover : Del8.labels d = frozen ∪ (range n).image o)
    (apart : Disjoint frozen ((range n).image o))
    (inj : ∀ a∈range n, ∀ b∈range n, o a=o b → a=b)
    (xt yt : PhysicalSheet) (xn : xt.n=n) (yn : yt.n=n)
    (xc : xt.check=true) (yc : yt.check=true)
    (ox oy : ℤ) (fx : ∑ i∈frozen,Del8.x (q i)=ox) (fy : ∑ i∈frozen,Del8.y (q i)=oy)
    (xe : ∀z, xt.reached n z=true → xt.terminal z=K*(d.totient:ℤ)*(ox+2*(z:ℤ)-7*(n:ℤ))^2)
    (ye : ∀z, yt.reached n z=true → yt.terminal z=K*(d.totient:ℤ)*(oy+2*(z:ℤ)-7*(n:ℤ))^2)
    (xa : ∀j<n,xt.allowed j (rx q o j)=true) (ya : ∀j<n,yt.allowed j (cy q o j)=true)
    (rest : ∀i∉(range n).image o,w d i (q i)=0)
    (inside : ∀j<n, w d (o j) (q (o j))=xt.pay j (rx q o j)+yt.pay j (cy q o j))
    (j : ℕ) (hj : j<n) :
    xt.floorAt j (rx q o j)+yt.floorAt j (cy q o j) ≤ Del8.bank K w q d := by
  have xa' : ∀j<xt.n,xt.allowed j (rx q o j)=true := by simpa [xn] using xa
  have ya' : ∀j<yt.n,yt.allowed j (cy q o j)=true := by simpa [yn] using ya
  have X := xt.exactBill xc (rx q o) xa' j (by omega)
  have Y := yt.exactBill yc (cy q o) ya' j (by omega)
  have xz := (frontBounds (xt.toAxis xc) (rx q o) xa' n (by omega)).1
  have yz := (frontBounds (yt.toAxis yc) (cy q o) ya' n (by omega)).1
  rw [xn,xe _ xz] at X
  rw [yn,ye _ yz] at Y
  have partition (g : Cell→ℤ) : (∑ i∈Del8.labels d,g i) =
      (∑i∈frozen,g i)+∑j∈range n,g (o j) := by rw [cover,sum_union apart,sum_image inj]
  have sumX : (∑i∈Del8.labels d,Del8.x (q i))=ox+2*((axisProgress (rx q o) n:ℕ):ℤ)-7*(n:ℤ) := by
    rw [partition,fx]
    change ox + (∑i∈range n,(2*((rx q o i:ℕ):ℤ)-7))=_
    rw [freeAxis];ring
  have sumY : (∑i∈Del8.labels d,Del8.y (q i))=oy+2*((axisProgress (cy q o) n:ℕ):ℤ)-7*(n:ℤ) := by
    rw [partition,fy]
    change oy + (∑i∈range n,(2*((cy q o i:ℕ):ℤ)-7))=_
    rw [freeAxis];ring
  have sw : (∑i,w d i (q i))=(∑ i∈(range n).image o,w d i (q i)) :=
    (sum_subset (subset_univ _) (fun i _ h => rest i h)).symm
  rw [sum_image inj] at sw
  have si : (∑j∈range n,w d (o j) (q (o j)))=
      paid xt.pay (rx q o) n+paid yt.pay (cy q o) n := by
    rw [priceSum,priceSum,←sum_add_distrib]
    apply sum_congr rfl;intro a ha;exact inside a (mem_range.mp ha)
  rw [Del8.bank,Del8.scatter,sumX,sumY,sw,si]
  linear_combination X+Y
end
end SignedDonors
section
open Finset
namespace SignedDonors
open DelAxisTolls DelAxisTolls.PhysicalSheet
def namedWage (d n:ℕ)(o:ℕ→Cell)(rank:ℕ→ℕ)(X Y:PhysicalSheet):Del8.Wage :=
 fun k i s => if k=d ∧ i∈(range n).image o then X.pay (rank i.val) (s.val/8)+Y.pay (rank i.val) (s.val%8) else 0
def termOK (t:PhysicalSheet)(d n:ℕ)(base:ℤ):Bool :=
 (List.range (7*n+1)).all fun z=>decide (t.terminal z=256*(Nat.totient d:ℤ)*(base+2*(z:ℤ)-7*(n:ℤ))^2)
def fullRows (t:PhysicalSheet)(n:ℕ):Bool :=
 (List.range n).all fun j => (List.range 8).all fun x=>t.allowed j x
theorem genericPhysicalBank (q:Board)(d n:ℕ)(o:ℕ→Cell)(rank:ℕ→ℕ)(f:Finset Cell)(p:ℕ→Cell)
 (ox oy:ℤ)(X Y:PhysicalSheet)(xn:X.n=n)(yn:Y.n=n)
 (cov:Del8.labels d=f∪(range n).image o)(sep:Disjoint f ((range n).image o))
 (idx:(List.range n).all (fun j=>decide (rank (o j).val=j))=true)
 (xc:X.check=true)(yc:Y.check=true)(xe:termOK X d n ox=true)(ye:termOK Y d n oy=true)
 (xa:fullRows X n=true)(ya:fullRows Y n=true)
 (ox0:(∑i∈f,Del8.x (p i.val))=ox)(oy0:(∑i∈f,Del8.y (p i.val))=oy)
 (hq:∀i∈f,q i=p i.val)(j:Fin n):
 X.floorAt j (rx q o j)+Y.floorAt j (cy q o j) ≤ Del8.bank 256 (namedWage d n o rank X Y) q d := by
 have inv (i:ℕ)(h:i<n):rank (o i).val=i:=of_decide_eq_true (List.all_eq_true.mp idx i (List.mem_range.mpr h))
 apply oneOriginalBank q d n 256 _ f o cov sep _ X Y xn yn xc yc ox oy _ _ _ _ _ _ _ _ j j.isLt
 · intro a ha b hb h
   simpa [inv a (mem_range.mp ha),inv b (mem_range.mp hb)] using congrArg (fun c:Cell=>rank c.val) h
 · rw [←ox0];apply sum_congr rfl;intro i hi;rw [hq i hi]
 · rw [←oy0];apply sum_congr rfl;intro i hi;rw [hq i hi]
 · intro z hz
   have b:z<X.width:=of_decide_eq_true (both hz).1
   have b':z<7*n+1:=by simpa only [width,xn] using b
   exact of_decide_eq_true (List.all_eq_true.mp xe z (List.mem_range.mpr b'))
 · intro z hz
   have b:z<Y.width:=of_decide_eq_true (both hz).1
   have b':z<7*n+1:=by simpa only [width,yn] using b
   exact of_decide_eq_true (List.all_eq_true.mp ye z (List.mem_range.mpr b'))
 · intro i hi
   have b:rx q o i<8:=by have h:=(q (o i)).isLt;unfold rx;omega
   exact List.all_eq_true.mp (List.all_eq_true.mp xa i (List.mem_range.mpr hi)) _ (List.mem_range.mpr b)
 · intro i hi
   exact List.all_eq_true.mp (List.all_eq_true.mp ya i (List.mem_range.mpr hi)) _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
 · intro i hi;simp [namedWage,hi]
 · intro i hi
   have m:o i∈(range n).image o:=mem_image_of_mem o (mem_range.mpr hi)
   simp [namedWage,m,inv i hi,rx,cy]
end SignedDonors

namespace DelAxisTolls.PhysicalSheet
def rangeArray {α:Type} (n:Nat)(f:Nat→α):Array α:=((List.range n).map f).toArray
def triangle (j:Nat):Nat:=7*(j*(j-1)/2)+j
def salarySheet (n d:Nat)(base:Int)(wag forced fp bp:Array Int):PhysicalSheet:=
 let W:=7*n+1
 let last:=rangeArray W (fun z=>256*(d.totient:Int)*(base+2*(z:Int)-7*(n:Int))^2)
 let f:=rangeArray ((n+1)*W) fun k=>
  let j:=k/W
  let z:=k%W
  if z>7*j || j=0 then 0 else if j=n then -1000000000000000 else if j=1 then wag[z]?.getD 0 else fp[triangle j-9+z]?.getD 0
 let b:=rangeArray ((n+1)*W) fun k=>
  let j:=k/W
  let z:=k%W
  if z>7*j then 0 else if j=0 then -1000000000000000 else if j=n then last[z]?.getD 0 else bp[triangle j-1+z]?.getD 0
 {n:=n,allowedMask:=Array.replicate n 255,seenMask:=rangeArray (n+1) (fun j=>2^(7*j+1)-1),
  forward:=f,backward:=b,wages:=wag,finalCost:=last,forcedFloor:=forced}

end DelAxisTolls.PhysicalSheet

namespace Tariff12
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 11
  | 1 => 35
  | _ => 0
def rankOf : ℕ → ℕ
  | 11 => 0
  | 35 => 1
  | _ => 0
def frozen : Finset Cell := {23,47,59}
def pinnedChair : ℕ → Cell
  | 23 => 56
  | 47 => 7
  | 59 => 0
  | _ => 0
theorem covers : Del8.labels 12=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 12 (-7) #[-1736,-1240,-744,-248,248,744,1240,1736,-1736,-1240,-744,-248,248,744,1240,1736] #[50176,26096,10208,2512,2512,2512,2512,2512,50176,26096,10208,2512,2512,2512,2512,2512] #[] #[51912,27336,10952,2760,2264,1768,1272,776]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 12:ℤ)*((-7:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 12 (-7) #[-560,-400,-240,-80,80,240,400,560,-560,-400,-240,-80,80,240,400,560] #[50176,25760,9536,1504,1504,1504,1504,1504,50176,25760,9536,1504,1504,1504,1504,1504] #[] #[50736,26160,9776,1584,1424,1264,1104,944]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 12:ℤ)*((-7:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=12 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 12 :=
 genericPhysicalBank q 12 2 owner rankOf frozen pinnedChair (-7) (-7) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end Tariff12
end
namespace Tariff13
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 12
  | 1 => 25
  | 2 => 38
  | 3 => 51
  | _ => 0
def rankOf : ℕ → ℕ
  | 12 => 0
  | 25 => 1
  | 38 => 2
  | 51 => 3
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 13=frozen ∪ (range 4).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 4).image owner) := by decide +kernel
theorem ind : (List.range 4).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 4 13 (0) #[-2745740,-2993548,-3005836,-3005836,-3005836,-3005836,-2993548,-2745740,0,0,29104,0,0,0,0,0,16384,0,0,16384,0,0,0,0,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836] #[260096,12288,0,0,0,0,12288,260096,0,0,29104,0,0,0,0,0,16384,0,0,16384,0,0,0,0,0,0,0,0,0,0,0,0] #[(-2745740),(-2993548),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-2993548),(-2745740),(-2729356),(-2977164),(-2993548),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-3005836),(-2993548),(-2745740)] #[3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3018124,3607948,3448204,3313036,3202444,3116428,3054988,3018124,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3005836,3018124,3054988,3116428,3202444,3313036,3448204,3607948]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 29).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 13:ℤ)*((0:ℤ)+2*(z:ℤ)-7*4)^2))=true := by decide +kernel
theorem rowAllow : (List.range 4).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 4 13 (0) #[0,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11856,0,0,0,0] #[0,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11856,0,0,0,0] #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,602112,442368,307200,196608,110592,49152,12288,0,0,0,0,11856,0,0,0,12288,49152,110592,196608,307200,442368,602112]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 29).all (fun z=>decide (colT.terminal z=256*(Nat.totient 13:ℤ)*((0:ℤ)+2*(z:ℤ)-7*4)^2))=true := by decide +kernel
theorem colAllow : (List.range 4).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=13 ∧ i∈(range 4).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 4) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 13 :=
 genericPhysicalBank q 13 4 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff13
namespace Tariff14
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 13
  | 1 => 27
  | 2 => 41
  | 3 => 55
  | _ => 0
def rankOf : ℕ → ℕ
  | 13 => 0
  | 27 => 1
  | 41 => 2
  | 55 => 3
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 14=frozen ∪ (range 4).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 4).image owner) := by decide +kernel
theorem ind : (List.range 4).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 4 14 (0) #[-3536674,-3538413,-3537601,-3539340,-3539340,-3533196,-3534935,-3536674,0,-1739,4405,4405,2666,3478,1739,0,0,-1739,4405,286112,286112,5274,1739,0,0,-1739,4405,10549,8810,5274,1739,0] #[-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3536674,-3254967,-3253228,-3534878,-3536674,-3536674,-3536674,-3536674,-3536674,-3530530,-3530530,-3534878,-3536674,-3536674] #[(-3536674),(-3538413),(-3540152),(-3539340),(-3541079),(-3541079),(-3534935),(-3536674),(-3538413),(-3537601),(-3539340),(-3539340),(-3533196),(-3534935),(-3536674),(-3536674),(-3538413),(-3540152),(-3541891),(-3541079),(-3542818),(-3542818),(-3536674),(-3538413),(-3540152),(-3539340),(-3541079),(-3541079),(-3534935),(-3536674),(-3538413),(-3537601),(-3539340),(-3539340),(-3533196),(-3534935),(-3536674)] #[0,1739,927,2666,2666,(-3478),(-1739),0,0,1739,3478,7013,10548,4405,(-1739),0,1739,5274,8810,2666,(-3478),(-1739),0,301056,221184,153600,98304,55296,24576,6144,0,1739,5274,8810,10549,4405,(-1739),0,6144,24576,55296,98304,153600,221184,301056]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 29).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 14:ℤ)*((0:ℤ)+2*(z:ℤ)-7*4)^2))=true := by decide +kernel
theorem rowAllow : (List.range 4).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 4 14 (0) #[0,-927,-1050,-2666,-2666,246,123,0,804,681,3593,3593,3470,3347,1731,1608,-804,-927,1985,1985,1862,1739,123,0,-804,-927,5217,248322,5217,1739,123,0] #[804,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3232,246337,3355,0,0,0] #[804,(-123),(-246),(-1862),(-1985),(-1985),927,804,681,(-935),(-1058),(-1058),1854,1731,1608,0,(-927),(-1050),(-2666),(-2789),(-2912),(-2912),0,(-123),(-1739),(-1862),(-1985),(-1985),927,804,(-812),(-935),(-1058),(-1058),1854,1731,1608] #[804,927,1050,2666,2666,(-246),(-123),0,0,123,246,1862,1985,1985,(-927),(-804),(-681),935,1058,1058,(-1854),(-1731),(-1608),301056,221184,153600,98304,55296,24576,6144,0,123,1739,5217,11361,5217,(-927),(-804),5340,23772,54492,97500,152796,220380,300252]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 29).all (fun z=>decide (colT.terminal z=256*(Nat.totient 14:ℤ)*((0:ℤ)+2*(z:ℤ)-7*4)^2))=true := by decide +kernel
theorem colAllow : (List.range 4).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=14 ∧ i∈(range 4).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 4) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 14 :=
 genericPhysicalBank q 14 4 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff14
namespace Tariff15
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 14
  | 1 => 44
  | _ => 0
def rankOf : ℕ → ℕ
  | 14 => 0
  | 44 => 1
  | _ => 0
def frozen : Finset Cell := {29,59}
def pinnedChair : ℕ → Cell
  | 29 => 63
  | 59 => 0
  | _ => 0
theorem covers : Del8.labels 15=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 15 (0) #[0,-8192,-15282,-23474,-23474,-12906,-4714,3478,-3478,4714,15282,23474,23474,15282,8192,0] #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[] #[0,8192,15282,23474,23474,12906,4714,(-3478)]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 15:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 15 (0) #[-3676556,-3684748,-3692549,-3700741,-3699599,-3691407,-3683698,-3675506,-1050,7954,14852,97229,97114,15994,8192,0] #[-3676556,-3676556,-3676555,-3676555,-3676555,-3676555,-3676556,-3676556,-3676556,-3675744,-3676555,-3602370,-3603627,-3676555,-3676556,-3676556] #[] #[0,8192,15994,24186,23044,14852,7142,(-1050)]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 15:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=15 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 15 :=
 genericPhysicalBank q 15 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff15
namespace Tariff16
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 15
  | 1 => 31
  | 2 => 63
  | _ => 0
def rankOf : ℕ → ℕ
  | 15 => 0
  | 31 => 1
  | 63 => 2
  | _ => 0
def frozen : Finset Cell := {47}
def pinnedChair : ℕ → Cell
  | 47 => 7
  | _ => 0
theorem covers : Del8.labels 16=frozen ∪ (range 3).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 3).image owner) := by decide +kernel
theorem ind : (List.range 3).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 3 16 (-7) #[75601,63931,35979,55574,55574,47814,67409,75601,-75601,-56006,-47814,-28219,-20027,-27787,-8192,0,-75601,-56006,-47814,-27787,29125,-27787,-8192,0] #[75601,44336,8192,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,432,49152,0,0,0] #[0,(-11670),(-39622),(-20027),(-20027),(-27787),(-8192),0,19595,27787,20027,39622,47814,67409,75601] #[0,(-19595),(-27787),(-47382),(-55574),(-47814),(-67409),(-75601),401408,294912,204800,131072,73728,32768,8192,0,(-19595),(-27787),(-19595),(-39622),(-47814),(-67409),(-75601)]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 22).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 16:ℤ)*((-7:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem rowAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 3 16 (7) #[-3825313,-3833670,-3853100,-3845340,-3845340,-3853100,-3832620,-3825313,-4176283,-4184640,-4204070,-4196310,-4134735,-4223932,-4232289,-4251719,8077197,8068840,8049410,8057170,8048978,8029548,8021191,8001761] #[0,0,0,0,8192,19862,48699,75436,0,0,0,0,69767,0,0,0,0,0,0,0,0,0,0,0] #[(-8001596),(-8009953),(-8029383),(-8037740),(-8057170),(-8049410),(-8057602),(-8077032),(-8085389),(-8104819),(-8097059),(-8097059),(-8104819),(-8084339),(-8077032)] #[3825313,3833670,3853100,3845340,3853532,3872962,3881319,3900749,8001761,8009953,8029383,8037740,8057170,8049410,8057602,8077032,8085389,8109965,8150925,8208269,8281997,8372109,8478605]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 22).all (fun z=>decide (colT.terminal z=256*(Nat.totient 16:ℤ)*((7:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem colAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=16 ∧ i∈(range 3).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 3) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 16 :=
 genericPhysicalBank q 16 3 owner rankOf frozen pinnedChair (-7) (7) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff16
namespace Tariff17
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 16
  | 1 => 33
  | 2 => 50
  | _ => 0
def rankOf : ℕ → ℕ
  | 16 => 0
  | 33 => 1
  | 50 => 2
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 17=frozen ∪ (range 3).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 3).image owner) := by decide +kernel
theorem ind : (List.range 3).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 3 17 (0) #[256000,-4096,-4096,-4096,-4096,-4096,-4096,-4096,57344,0,0,6144,6144,0,0,0,0,0,0,16384,16384,0,0,0] #[260096,0,0,0,0,0,0,0,57344,0,0,6144,6144,0,0,0,0,0,0,16384,16384,0,0,0] #[313344,53248,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)] #[4096,4096,4096,4096,4096,4096,4096,4096,200704,102400,36864,4096,4096,4096,4096,20480,4096,4096,4096,4096,36864,102400,200704]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 22).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 17:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem rowAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 3 17 (0) #[-3001740,-2989452,-3001740,-3001740,-3001740,-3001740,-2989452,-2741644,0,0,0,0,0,0,0,0,2997644,2997644,2997644,2997644,2997644,2997644,2997644,2997644] #[0,12288,0,0,0,0,12288,260096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-3001740),(-2989452),(-2741644)] #[3001740,3001740,3001740,3001740,3001740,3001740,3001740,3001740,3198348,3100044,3034508,3001740,3001740,3001740,3001740,3001740,3001740,3001740,3001740,3001740,3034508,3100044,3198348]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 22).all (fun z=>decide (colT.terminal z=256*(Nat.totient 17:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem colAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=17 ∧ i∈(range 3).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 3) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 17 :=
 genericPhysicalBank q 17 3 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff17
namespace Tariff18
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 17
  | 1 => 35
  | 2 => 53
  | _ => 0
def rankOf : ℕ → ℕ
  | 17 => 0
  | 35 => 1
  | 53 => 2
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 18=frozen ∪ (range 3).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 3).image owner) := by decide +kernel
theorem ind : (List.range 3).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 3 18 (0) #[-60556,-37014,-13824,21998,-1536,-13824,-37022,-60212,0,23190,203831,370838,59020,46732,23534,0,0,23198,46732,59020,59020,46732,23198,0] #[0,0,0,23534,0,0,0,0,0,0,157099,311818,0,0,0,0,0,0,0,0,0,0,0,0] #[(-60556),(-37366),(-13824),9366,(-1536),(-13824),(-37022),(-60556),(-37022),(-13824),21998,(-1536),(-13824),(-37022),(-60212)] #[60556,37014,13824,1536,1536,13824,37022,60212,75264,38400,13824,1536,1536,13824,37022,60556,37022,13824,1536,1536,13824,38400,75264]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 22).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 18:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem rowAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 3 18 (0) #[-4149322,-4073239,-4103163,-4042270,-4088685,-4103163,-4073001,-4150125,-1386,22952,46962,69110,59250,202380,22386,0,4089339,4113350,4137688,4149976,4149976,4137688,4113112,4090726] #[0,53935,0,48605,2190,0,52548,0,1,1,0,9860,0,155418,0,0,0,1,1,1,1,1,0,1] #[(-4150708),(-4126370),(-4104549),(-4080212),(-4090072),(-4104549),(-4126936),(-4151511),(-4127173),(-4103163),(-4081015),(-4090875),(-4103163),(-4127739),(-4150125)] #[4149322,4127174,4103163,4090875,4090875,4103163,4125549,4150125,4165990,4129126,4104550,4092262,4092262,4104550,4126936,4151512,4127174,4103163,4090875,4090875,4103163,4127739,4164603]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 22).all (fun z=>decide (colT.terminal z=256*(Nat.totient 18:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem colAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=18 ∧ i∈(range 3).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 3) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 18 :=
 genericPhysicalBank q 18 3 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff18
namespace Tariff19
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 18
  | 1 => 37
  | 2 => 56
  | _ => 0
def rankOf : ℕ → ℕ
  | 18 => 0
  | 37 => 1
  | 56 => 2
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 19=frozen ∪ (range 3).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 3).image owner) := by decide +kernel
theorem ind : (List.range 3).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 3 19 (0) #[206336,-4608,-4608,-4608,-4608,-4608,-4608,-4608,4608,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0] #[210944,0,0,0,0,0,0,0,4608,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0] #[210944,0,(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)] #[4608,4608,4608,4608,4608,4608,4608,4608,225792,115200,41472,4608,4608,4608,4608,4608,4608,4608,4608,4608,41472,115200,225792]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 22).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 19:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem rowAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 3 19 (0) #[-2817932,-3028876,-3028876,-3028876,-3028876,-3028876,-3028876,-2817932,32768,0,0,0,0,0,0,0,3024268,3024268,3024268,3024268,3024268,3024268,3024268,3024268] #[210944,0,0,0,0,0,0,210944,32768,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[(-2785164),(-2996108),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-3028876),(-2817932)] #[3028876,3028876,3028876,3028876,3028876,3028876,3028876,3028876,3250060,3139468,3065740,3028876,3028876,3028876,3028876,3028876,3028876,3028876,3028876,3028876,3065740,3139468,3250060]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 22).all (fun z=>decide (colT.terminal z=256*(Nat.totient 19:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem colAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=19 ∧ i∈(range 3).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 3) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 19 :=
 genericPhysicalBank q 19 3 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff19
namespace Tariff20
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 19
  | 1 => 39
  | _ => 0
def rankOf : ℕ → ℕ
  | 19 => 0
  | 39 => 1
  | _ => 0
def frozen : Finset Cell := {59}
def pinnedChair : ℕ → Cell
  | 59 => 0
  | _ => 0
theorem covers : Del8.labels 20=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 20 (-7) #[-100352,-51200,-18432,0,-2048,-18432,-51200,-95947,-3478,44747,77515,306284,93899,77515,44747,0] #[0,0,0,2048,0,0,0,0,927,0,0,212385,0,0,0,0] #[] #[100352,51200,18432,2048,2048,18432,51200,95947]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 20:ℤ)*((-7:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 20 (-7) #[-4238608,-4148321,-4156688,-4140304,-4083393,-4156688,-4147509,-4234203,-4405,44747,167452,306284,93899,77515,45559,0] #[-4138256,-4097121,-4138256,-4138256,-4081345,-4138256,-4096309,-4138256,-4138256,-4138256,-4048319,-3925871,-4138256,-4138256,-4137444,-4138256] #[] #[100352,51200,18432,2048,2048,18432,51200,95947]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 20:ℤ)*((-7:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=20 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 20 :=
 genericPhysicalBank q 20 2 owner rankOf frozen pinnedChair (-7) (-7) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff20
namespace Tariff21
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 20
  | 1 => 41
  | 2 => 62
  | _ => 0
def rankOf : ℕ → ℕ
  | 20 => 0
  | 41 => 1
  | 62 => 2
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 21=frozen ∪ (range 3).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 3).image owner) := by decide +kernel
theorem ind : (List.range 3).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 3 21 (0) #[-117082,-71583,-24170,406,406,-24170,-67930,-117082,-3478,45499,92912,117488,117488,92912,43760,0,-3478,43935,92912,117488,194879,92912,45674,0] #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77391,0,0,0] #[(-120560),(-75061),(-27648),(-3072),(-3072),(-27648),(-73322),(-120560),(-71583),(-24170),406,406,(-24170),(-73322),(-117082)] #[117082,71583,24170,(-406),(-406),24170,67930,117082,150528,76800,27648,3072,3072,27648,73322,120560,71583,24170,(-406),(-406),24170,73322,147050]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 22).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 21:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem rowAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 3 21 (0) #[-3821346,-3749532,-3719810,-3703858,-3703858,-3728434,-3772883,-3821346,3700786,3749074,3797299,3821875,3821875,3797299,3748836,3704387,-3601,44624,93486,118062,118062,93486,44862,0] #[0,27127,8624,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,574,574,574,574,0,0] #[(-120560),(-72272),(-24047),(-3072),(-3072),(-27648),(-72510),(-120560),(-72272),(-24047),529,529,(-24047),(-72510),(-116959)] #[3821346,3776659,3728434,3703858,3703858,3728434,3772883,3821346,150528,76800,27648,3072,3072,27648,72510,121134,72272,24047,(-529),(-529),24047,73199,146927]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 22).all (fun z=>decide (colT.terminal z=256*(Nat.totient 21:ℤ)*((0:ℤ)+2*(z:ℤ)-7*3)^2))=true := by decide +kernel
theorem colAllow : (List.range 3).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=21 ∧ i∈(range 3).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 3) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 21 :=
 genericPhysicalBank q 21 3 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff21
namespace Tariff22
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 21
  | 1 => 43
  | _ => 0
def rankOf : ℕ → ℕ
  | 21 => 0
  | 43 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 22=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 22 (0) #[0,-10240,0,-10240,-10240,0,-10240,0,0,10240,0,20048,10240,0,10240,0] #[0,0,0,0,0,0,0,0,0,0,0,9808,0,0,0,0] #[] #[0,10240,0,10240,10240,0,10240,0]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 22:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 22 (0) #[-3426700,-3436940,-3393932,-3436940,-3436940,-3426700,-3436507,-3426700,0,9808,0,10240,10240,0,10240,0] #[-3426700,-3426700,-3393932,-3426700,-3426700,-3426700,-3426699,-3426700,-3426700,-3426699,-3426700,-3426700,-3426700,-3426700,-3426700,-3426700] #[] #[0,10240,0,10240,10240,0,9808,0]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 22:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=22 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 22 :=
 genericPhysicalBank q 22 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff22
namespace Tariff23
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 22
  | 1 => 45
  | _ => 0
def rankOf : ℕ → ℕ
  | 22 => 0
  | 45 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 23=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 23 (0) #[0,0,-22528,-30720,-30720,-22528,0,-22528,22528,0,32768,30720,30720,32768,0,0] #[0,0,0,0,0,0,0,0,0,0,10240,0,0,10240,0,0] #[] #[0,0,22528,30720,30720,22528,0,22528]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 23:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 23 (0) #[-2964876,-2936204,-2964876,-2973068,-2973068,-2964876,-2942348,-2964876,-53248,-75776,-43008,-45056,-45056,-53248,-75776,0] #[-3018124,-3011980,-3018124,-3018124,-3018124,-3018124,-3018124,-3018124,-3018124,-3018124,-3007884,-3018124,-3018124,-3018124,-3018124,-2964876] #[] #[(-53248),(-75776),(-53248),(-45056),(-45056),(-53248),(-75776),(-53248)]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 23:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=23 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 23 :=
 genericPhysicalBank q 23 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff23
namespace Tariff25
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 24
  | 1 => 49
  | _ => 0
def rankOf : ℕ → ℕ
  | 24 => 0
  | 49 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 25=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 25 (0) #[0,-20480,-40960,-36864,-57344,-40960,-20480,0,0,20480,40960,81488,36864,40960,64486,0] #[0,0,0,0,0,0,0,0,0,0,0,24144,0,0,44006,0] #[] #[0,20480,40960,36864,57344,40960,20480,0]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 25:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 25 (0) #[-3220876,-3241356,-3261836,-3282316,-3282316,-3261836,-3241356,-3220876,0,20480,40960,81488,81488,40960,20480,0] #[-3220876,-3220876,-3220876,-3220876,-3220876,-3220876,-3220876,-3220876,-3220876,-3220876,-3220876,-3200828,-3200828,-3220876,-3220876,-3220876] #[] #[0,20480,40960,61440,61440,40960,20480,0]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 25:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=25 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 25 :=
 genericPhysicalBank q 25 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff25
namespace Tariff26
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 25
  | 1 => 51
  | _ => 0
def rankOf : ℕ → ℕ
  | 25 => 0
  | 51 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 26=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 26 (0) #[-3450252,-3450252,-3450252,-3462540,-3462540,-3421147,-3462540,-3450252,0,12906,0,24144,24144,0,0,0] #[-3450252,-3450252,-3450252,-3450252,-3450252,-3421147,-3450252,-3450252,-3450252,-3449634,-3450252,-3438396,-3438396,-3450252,-3450252,-3450252] #[] #[0,0,0,12288,12288,0,12288,0]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 26:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 26 (0) #[0,-12288,28672,-12288,-12288,28672,-11238,0,0,11238,0,12288,12288,0,12288,0] #[0,0,28672,0,0,28672,0,0,0,0,0,0,0,0,0,0] #[] #[0,12288,0,12288,12288,0,11238,0]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 26:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=26 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 26 :=
 genericPhysicalBank q 26 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff26
namespace Tariff27
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 26
  | 1 => 53
  | _ => 0
def rankOf : ℕ → ℕ
  | 26 => 0
  | 53 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 27=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 27 (0) #[8943607,8925175,8906743,8851447,8854925,8910221,8928653,8947085,-8947085,-8928653,-8873357,-8713487,-8851447,-8835935,-8925175,-8943607] #[0,0,0,0,0,0,0,0,0,0,0,141438,0,33944,0,0] #[] #[(-8943607),(-8925175),(-8906743),(-8851447),(-8854925),(-8910221),(-8928653),(-8947085)]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 27:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 27 (0) #[-12573795,-12592227,-12610659,-12614367,-12623922,-12605490,-12591751,-12573319,-476,17956,31695,230349,230234,108154,18432,0] #[-12573795,-12573795,-12573795,-12522207,-12573795,-12573795,-12573795,-12573795,-12573795,-12573795,-12573795,-12393573,-12384133,-12502505,-12573795,-12573795] #[] #[0,18432,36864,92160,50127,31695,17956,(-476)]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 27:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=27 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 27 :=
 genericPhysicalBank q 27 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff27
namespace Tariff28
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 27
  | 1 => 55
  | _ => 0
def rankOf : ℕ → ℕ
  | 27 => 0
  | 55 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 28=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 28 (0) #[-4352592,-4361402,-4349598,-4264014,-4262275,-4348671,-4361402,-4349114,4349114,4361402,4504277,4336383,4337310,4349598,4361402,4352592] #[0,0,0,73296,74108,0,0,0,0,0,155163,0,0,0,0,0] #[] #[4352592,4361402,4349598,4337310,4336383,4348671,4361402,4349114]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 28:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 28 (0) #[0,-9499,-21787,-58651,-58889,4526,-9737,1862,-1862,9737,46601,58889,58651,46363,9499,0] #[0,0,0,0,0,26551,0,0,0,0,0,0,0,0,0,0] #[] #[0,9499,21787,58651,58889,22025,9737,(-1862)]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 28:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=28 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 28 :=
 genericPhysicalBank q 28 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff28
namespace Tariff29
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 28
  | 1 => 57
  | _ => 0
def rankOf : ℕ → ℕ
  | 28 => 0
  | 57 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 29=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 29 (0) #[0,2048,-26624,-55296,-55296,-26624,2048,0,0,-2048,32768,55296,55296,26624,-2048,0] #[0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0] #[] #[0,(-2048),26624,55296,55296,26624,(-2048),0]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 29:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 29 (0) #[-2993548,-2991500,-3016076,-3048844,-3048844,-3020172,-2991500,-2993548,0,-2048,26624,55296,55296,26624,-2048,0] #[-2993548,-2993548,-2989452,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548,-2993548] #[] #[0,(-2048),26624,55296,55296,26624,(-2048),0]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 29:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=29 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 29 :=
 genericPhysicalBank q 29 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff29
namespace Tariff31
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 30
  | 1 => 61
  | _ => 0
def rankOf : ℕ → ℕ
  | 30 => 0
  | 61 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 31=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 31 (0) #[0,-30720,-53248,-83968,-83968,-53248,-30720,-8192,8192,30720,53248,83968,83968,53248,30720,0] #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[] #[0,30720,53248,83968,83968,53248,30720,8192]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 31:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 31 (0) #[-2958732,-2989452,-3011980,-3042700,-3042700,-3007884,-2989452,-2966924,8192,30720,53248,83968,83968,53248,30720,0] #[-2958732,-2958732,-2958732,-2958732,-2958732,-2954636,-2958732,-2958732,-2958732,-2958732,-2958732,-2958732,-2958732,-2958732,-2958732,-2958732] #[] #[0,30720,53248,83968,83968,53248,30720,8192]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 31:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=31 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 31 :=
 genericPhysicalBank q 31 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff31
namespace Tariff32
section
open DelAxisTolls DelAxisTolls.PhysicalSheet
open SignedDonors
def owner : ℕ → Cell
  | 0 => 31
  | 1 => 63
  | _ => 0
def rankOf : ℕ → ℕ
  | 31 => 0
  | 63 => 1
  | _ => 0
def frozen : Finset Cell := ∅
def pinnedChair : ℕ → Cell
  | _ => 0
theorem covers : Del8.labels 32=frozen ∪ (range 2).image owner := by decide +kernel
theorem separate : Disjoint frozen ((range 2).image owner) := by decide +kernel
theorem ind : (List.range 2).all (fun j=>decide (rankOf (owner j).val=j))=true := by decide +kernel
def rowT : PhysicalSheet := salarySheet 2 32 (0) #[0,-16384,-28538,-44922,16971,-48565,-60720,-75118,75118,60720,48565,32181,44922,28538,16384,0] #[0,0,0,0,49152,0,0,0,0,0,0,0,0,0,0,0] #[] #[0,16384,28538,44922,32181,48565,60720,75118]
theorem rowOK : rowT.check=true := by decide +kernel
theorem rowEnd : (List.range 15).all (fun z=>decide (rowT.terminal z=256*(Nat.totient 32:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem rowAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>rowT.allowed j x)=true := by decide +kernel
def colT : PhysicalSheet := salarySheet 2 32 (0) #[0,12495,26553,10169,30513,46897,60956,75436,-75436,-60956,-46897,-26553,-10169,-26553,-12495,0] #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[] #[0,(-12495),(-26553),(-10169),(-30513),(-46897),(-60956),(-75436)]
theorem colOK : colT.check=true := by decide +kernel
theorem colEnd : (List.range 15).all (fun z=>decide (colT.terminal z=256*(Nat.totient 32:ℤ)*((0:ℤ)+2*(z:ℤ)-7*2)^2))=true := by decide +kernel
theorem colAllow : (List.range 2).all (fun j => (List.range 8).all fun x=>colT.allowed j x)=true := by decide +kernel
def wage : Del8.Wage := fun k i s => if k=32 ∧ i∈(range 2).image owner then
   rowT.pay (rankOf i.val) (s.val/8)+colT.pay (rankOf i.val) (s.val%8) else 0
theorem actualBank (q : Board) (hq : ∀i∈frozen, q i=pinnedChair i.val) (j : Fin 2) :
 rowT.floorAt j (rx q owner j)+colT.floorAt j (cy q owner j) ≤ Del8.bank 256 wage q 32 :=
 genericPhysicalBank q 32 2 owner rankOf frozen pinnedChair (0) (0) rowT colT rfl rfl covers separate ind rowOK colOK rowEnd colEnd rowAllow colAllow (by decide +kernel) (by decide +kernel) hq j
end
end Tariff32
namespace DonorBills
section
abbrev Cell := Del8.Cell
abbrev Board := Del8.Board
def wages : Del8.Wage := fun d i s => if d=9 ∧ i∈Del8.labels 9 then 57*Del8.y s else 0
def lower : ℕ→ℤ
 | 3 => 1024
 | 7 => 3072
 | 9 => 3015
 | 11 => 5120
 | _ => 0
theorem centroid (S : Finset Cell) (v : Cell→ℤ) :
    (∑i∈S,(2*v i-7)) = 2*(∑i∈S,v i)-7*(S.card:ℤ) := by
  rw [sum_sub_distrib,←mul_sum]
  simp [mul_comm]
theorem unitOdd (k : ℤ) : 1≤(2*k+1)^2 := by
  by_cases h : k≥0
  · have hh:=mul_nonneg h (by omega : 0≤k+1)
    nlinarith
  · have hh:=mul_nonneg_of_nonpos_of_nonpos (by omega : k≤0) (by omega : k+1≤0)
    nlinarith
theorem anyOdd (q : Board) (d : ℕ) (k : ℤ)
    (card : ((Del8.labels d).card:ℤ)=2*k+1) :
    (∃a : ℤ, (∑i∈Del8.labels d, Del8.x (q i))=2*a+1) ∧
    (∃b : ℤ, (∑i∈Del8.labels d, Del8.y (q i))=2*b+1) := by
  constructor
  · let z : Cell→ℤ := fun i=>((q i).val/8:ℕ)
    refine ⟨(∑i∈Del8.labels d,z i)-7*k-4,?_⟩
    change (∑i∈Del8.labels d,(2*z i-7))=_
    rw [centroid,card];ring
  · let z : Cell→ℤ := fun i=>((q i).val%8:ℕ)
    refine ⟨(∑i∈Del8.labels d,z i)-7*k-4,?_⟩
    change (∑i∈Del8.labels d,(2*z i-7))=_
    rw [centroid,card];ring
theorem oddFund (q : Board) (d : ℕ) (k : ℤ) (no : d≠9)
    (hk : ((Del8.labels d).card:ℤ)=2*k+1) :
    512*(d.totient:ℤ) ≤ Del8.bank 256 wages q d := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=anyOdd q d k hk
  simp [Del8.bank,Del8.scatter,wages,no,ha,hb]
  have hs : 2≤(2*a+1)^2+(2*b+1)^2 := by linarith [unitOdd a,unitOdd b]
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0≤(d.totient:ℤ))
  linarith
theorem nineFund (q : Board) : 3015 ≤ Del8.bank 256 wages q 9 := by
  have hh : ((Del8.labels 9).card:ℤ) = 2*(3:ℤ)+1 := by decide +kernel
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=anyOdd q 9 3 hh
  have wy : (∑i,wages 9 i (q i))=57*∑i∈Del8.labels 9,Del8.y (q i) := by
    have e : (∑i,wages 9 i (q i))=∑i∈Del8.labels 9,wages 9 i (q i) :=
      (sum_subset (subset_univ _) (fun i _ h=>by simp [wages,h])).symm
    rw [e,mul_sum]
    apply sum_congr rfl;intro i hi;simp [wages,hi]
  have t : Nat.totient 9=6 := by decide +kernel
  rw [Del8.bank,wy,Del8.scatter,t,ha,hb]
  have cost : 1479 ≤ 1536*(2*b+1)^2+57*(2*b+1) := by
    by_cases h : b<0
    · have hp := mul_nonneg_of_nonpos_of_nonpos (by omega : (2*b+1)+1≤0) (by omega : 1536*(2*b+1)-1479≤0)
      nlinarith only [hp]
    · have hp := mul_nonneg (by omega : 0≤(2*b+1)+1) (by omega : 0≤1536*(2*b+1)-1479)
      nlinarith only [hp]
  norm_num
  nlinarith only [cost,unitOdd a]
theorem everyLowAndEmptyDonor (q : Board) (d : ℕ) :
   lower d ≤ Del8.bank 256 wages q d := by
  by_cases h3 : d=3
  · subst d;exact (by convert oddFund q 3 10 (by decide) (by decide +kernel) using 1; decide +kernel)
  by_cases h7 : d=7
  · subst d;exact (by convert oddFund q 7 4 (by decide) (by decide +kernel) using 1; decide +kernel)
  by_cases h9 : d=9
  · subst d;exact nineFund q
  by_cases h11 : d=11
  · subst d;exact (by convert oddFund q 11 2 (by decide) (by decide +kernel) using 1; decide +kernel)
  have L : lower d=0 := by unfold lower;split <;> omega
  rw [L,Del8.bank,Del8.scatter]
  simp [wages,h9]
  positivity
end
end DonorBills
namespace Payroll
section
abbrev Cell := Del8.Cell
def allMass : Array ℕ := #[16384,24576,27136,32768,28672,40448,30208,40960,37888,43008,29184,53760,28672,44544,47616,49152,28672,55808,30208,57344,50176,42496,27648,66048,38912,43008,47104,58880,30720,71168,31744,57344,39936,36864,42496,69120,16384,38400,39424,65536,16384,69632,16384,50688,58368,35840,16384,74240,30208,53248,39424,51200,16384,65024,41472,67072,40960,38912,16384,90624,16384,39936,60928,57344]
def memberDivs (i : Cell) : List Nat := match i.val with
  | 0 => [1]
  | 1 => [1, 2]
  | 2 => [1, 3]
  | 3 => [1, 2, 4]
  | 4 => [1, 5]
  | 5 => [1, 2, 3, 6]
  | 6 => [1, 7]
  | 7 => [1, 2, 4, 8]
  | 8 => [1, 3, 9]
  | 9 => [1, 2, 5, 10]
  | 10 => [1, 11]
  | 11 => [1, 2, 3, 4, 6, 12]
  | 12 => [1, 13]
  | 13 => [1, 2, 7, 14]
  | 14 => [1, 3, 5, 15]
  | 15 => [1, 2, 4, 8, 16]
  | 16 => [1, 17]
  | 17 => [1, 2, 3, 6, 9, 18]
  | 18 => [1, 19]
  | 19 => [1, 2, 4, 5, 10, 20]
  | 20 => [1, 3, 7, 21]
  | 21 => [1, 2, 11, 22]
  | 22 => [1, 23]
  | 23 => [1, 2, 3, 4, 6, 8, 12, 24]
  | 24 => [1, 5, 25]
  | 25 => [1, 2, 13, 26]
  | 26 => [1, 3, 9, 27]
  | 27 => [1, 2, 4, 7, 14, 28]
  | 28 => [1, 29]
  | 29 => [1, 2, 3, 5, 6, 10, 15, 30]
  | 30 => [1, 31]
  | 31 => [1, 2, 4, 8, 16, 32]
  | 32 => [1, 3, 11]
  | 33 => [1, 2, 17]
  | 34 => [1, 5, 7]
  | 35 => [1, 2, 3, 4, 6, 9, 12, 18]
  | 36 => [1]
  | 37 => [1, 2, 19]
  | 38 => [1, 3, 13]
  | 39 => [1, 2, 4, 5, 8, 10, 20]
  | 40 => [1]
  | 41 => [1, 2, 3, 6, 7, 14, 21]
  | 42 => [1]
  | 43 => [1, 2, 4, 11, 22]
  | 44 => [1, 3, 5, 9, 15]
  | 45 => [1, 2, 23]
  | 46 => [1]
  | 47 => [1, 2, 3, 4, 6, 8, 12, 16, 24]
  | 48 => [1, 7]
  | 49 => [1, 2, 5, 10, 25]
  | 50 => [1, 3, 17]
  | 51 => [1, 2, 4, 13, 26]
  | 52 => [1]
  | 53 => [1, 2, 3, 6, 9, 18, 27]
  | 54 => [1, 5, 11]
  | 55 => [1, 2, 4, 7, 8, 14, 28]
  | 56 => [1, 3, 19]
  | 57 => [1, 2, 29]
  | 58 => [1]
  | 59 => [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30]
  | 60 => [1]
  | 61 => [1, 2, 31]
  | 62 => [1, 3, 7, 9, 21]
  | 63 => [1, 2, 4, 8, 16, 32]
  | _ => []
theorem exactMembers : ∀i:Cell, (memberDivs i).Nodup ∧ (memberDivs i).toFinset=(Icc 1 32).filter (fun d=>d∣i.val+1) := by decide +kernel
theorem sizesOfDivisors : ∀ j:Fin 32, (Del8.labels (j.val+1)).card=64/(j.val+1) := by decide +kernel
theorem cardExact (d:Nat) (hd:d∈Icc 1 32) : (Del8.labels d).card=64/d := by
  obtain ⟨hl,hu⟩:=mem_Icc.mp hd
  let j:Fin 32:=⟨d-1,by omega⟩
  have he:j.val+1=d:=by dsimp [j]; omega
  simpa only [he] using sizesOfDivisors j
theorem paidMassTable : ∀i:Cell, (256:Int)*((memberDivs i).map (fun d=>(d.totient:Int)*(64/d:Nat))).sum=(allMass[i.val]! : ℤ) := by decide +kernel
theorem trueMass (i:Cell) : (256:Int)*Del8.mass i=(allMass[i.val]! : ℤ) := by
  rw [←paidMassTable i]
  congr 1
  unfold Del8.mass
  simp only [Del8.labels,mem_filter,mem_univ,true_and]
  have changeCard : (∑d∈Icc 1 32,if d∣i.val+1 then (d.totient:Int)*((univ.filter (fun j:Cell=>d∣j.val+1)).card:Int) else 0) = ∑d∈Icc 1 32,if d∣i.val+1 then (d.totient:Int)*(64/d:Nat) else 0 := by
    apply sum_congr rfl; intro d hd; change _ = _; rw [show (univ.filter (fun j:Cell=>d∣j.val+1)).card=64/d from cardExact d hd]
  rw [changeCard,←sum_filter,←(exactMembers i).2,List.sum_toFinset _ (exactMembers i).1]
def payoff (w : Del8.Wage) (i s : Cell) :=
  ((allMass[i.val]! : ℤ))*(Del8.x s^2+Del8.y s^2)+((memberDivs i).map (fun d=>w d i s)).sum
def gated (w : Del8.Wage) : Del8.Wage := fun d i s=>if d∣i.val+1 then w d i s else 0
theorem trueCost (i s : Cell) (w : Del8.Wage) : Del8.prize 256 (gated w) i s=payoff w i s := by
  unfold Del8.prize payoff Del8.moment
  rw [←mul_assoc,trueMass]
  congr 1
  unfold gated
  rw [←sum_filter,←(exactMembers i).2,List.sum_toFinset _ (exactMembers i).1]
end
end Payroll
namespace AllDonors
section
open Payroll
abbrev Cell := Del8.Cell
abbrev Board := Del8.Board
def raw : Del8.Wage := fun d i s => match d with
  | 12 => Tariff12.wage 12 i s
  | 13 => Tariff13.wage 13 i s
  | 14 => Tariff14.wage 14 i s
  | 15 => Tariff15.wage 15 i s
  | 16 => Tariff16.wage 16 i s
  | 17 => Tariff17.wage 17 i s
  | 18 => Tariff18.wage 18 i s
  | 19 => Tariff19.wage 19 i s
  | 20 => Tariff20.wage 20 i s
  | 21 => Tariff21.wage 21 i s
  | 22 => Tariff22.wage 22 i s
  | 23 => Tariff23.wage 23 i s
  | 25 => Tariff25.wage 25 i s
  | 26 => Tariff26.wage 26 i s
  | 27 => Tariff27.wage 27 i s
  | 28 => Tariff28.wage 28 i s
  | 29 => Tariff29.wage 29 i s
  | 31 => Tariff31.wage 31 i s
  | 32 => Tariff32.wage 32 i s
  | n => DonorBills.wages n i s
theorem bank12 (q : Board) : Del8.bank 256 (gated raw) q 12 = Del8.bank 256 Tariff12.wage q 12 := by
  unfold Del8.bank
  congr 1
theorem bank13 (q : Board) : Del8.bank 256 (gated raw) q 13 = Del8.bank 256 Tariff13.wage q 13 := by
  unfold Del8.bank
  congr 1
theorem bank14 (q : Board) : Del8.bank 256 (gated raw) q 14 = Del8.bank 256 Tariff14.wage q 14 := by
  unfold Del8.bank
  congr 1
theorem bank15 (q : Board) : Del8.bank 256 (gated raw) q 15 = Del8.bank 256 Tariff15.wage q 15 := by
  unfold Del8.bank
  congr 1
theorem bank16 (q : Board) : Del8.bank 256 (gated raw) q 16 = Del8.bank 256 Tariff16.wage q 16 := by
  unfold Del8.bank
  congr 1
theorem bank17 (q : Board) : Del8.bank 256 (gated raw) q 17 = Del8.bank 256 Tariff17.wage q 17 := by
  unfold Del8.bank
  congr 1
theorem bank18 (q : Board) : Del8.bank 256 (gated raw) q 18 = Del8.bank 256 Tariff18.wage q 18 := by
  unfold Del8.bank
  congr 1
theorem bank19 (q : Board) : Del8.bank 256 (gated raw) q 19 = Del8.bank 256 Tariff19.wage q 19 := by
  unfold Del8.bank
  congr 1
theorem bank20 (q : Board) : Del8.bank 256 (gated raw) q 20 = Del8.bank 256 Tariff20.wage q 20 := by
  unfold Del8.bank
  congr 1
theorem bank21 (q : Board) : Del8.bank 256 (gated raw) q 21 = Del8.bank 256 Tariff21.wage q 21 := by
  unfold Del8.bank
  congr 1
theorem bank22 (q : Board) : Del8.bank 256 (gated raw) q 22 = Del8.bank 256 Tariff22.wage q 22 := by
  unfold Del8.bank
  congr 1
theorem bank23 (q : Board) : Del8.bank 256 (gated raw) q 23 = Del8.bank 256 Tariff23.wage q 23 := by
  unfold Del8.bank
  congr 1
theorem bank25 (q : Board) : Del8.bank 256 (gated raw) q 25 = Del8.bank 256 Tariff25.wage q 25 := by
  unfold Del8.bank
  congr 1
theorem bank26 (q : Board) : Del8.bank 256 (gated raw) q 26 = Del8.bank 256 Tariff26.wage q 26 := by
  unfold Del8.bank
  congr 1
theorem bank27 (q : Board) : Del8.bank 256 (gated raw) q 27 = Del8.bank 256 Tariff27.wage q 27 := by
  unfold Del8.bank
  congr 1
theorem bank28 (q : Board) : Del8.bank 256 (gated raw) q 28 = Del8.bank 256 Tariff28.wage q 28 := by
  unfold Del8.bank
  congr 1
theorem bank29 (q : Board) : Del8.bank 256 (gated raw) q 29 = Del8.bank 256 Tariff29.wage q 29 := by
  unfold Del8.bank
  congr 1
theorem bank31 (q : Board) : Del8.bank 256 (gated raw) q 31 = Del8.bank 256 Tariff31.wage q 31 := by
  unfold Del8.bank
  congr 1
theorem bank32 (q : Board) : Del8.bank 256 (gated raw) q 32 = Del8.bank 256 Tariff32.wage q 32 := by
  unfold Del8.bank
  congr 1
theorem remaining (q : Board) (d : ℕ)
    (rawEQ : ∀ i s,raw d i s=DonorBills.wages d i s) :
    Del8.bank 256 (gated raw) q d = Del8.bank 256 DonorBills.wages q d := by
  unfold Del8.bank
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : d∣i.val+1
  · simp [gated,h,rawEQ]
  · rw [gated,if_neg h]
    by_cases h9 : d=9
    · subst d
      have hi : i∉Del8.labels 9 := by simpa [Del8.labels] using h
      simp [DonorBills.wages,hi]
    · simp [DonorBills.wages,h9]
end
end AllDonors
namespace Tariff12
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 4016
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((2512:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((1504:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (h60 : q 59=0) (_h30 : q 29=63) (h48 : q 47=7) (h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 12 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
    rcases hk with h | h | h <;> subst k <;> first | exact h24 | exact h48 | exact h60
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (1504:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff12
namespace Tariff13
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 4).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 13 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 4).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 4)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff13
namespace Tariff14
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -3536674
def demand (i s : Cell) :=
  if i∈(range 4).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((-3536674:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 14 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 4).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 4)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff14
namespace Tariff15
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -3676556
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-3676556:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (h60 : q 59=0) (h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 15 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
    rcases hk with h | h <;> subst k <;> first | exact h30 | exact h60
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-3676556:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff15
namespace Tariff16
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 3).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 16 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
    subst k
    exact h48
  by_cases hm : i∈(range 3).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 3)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff16
namespace Tariff17
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 3).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 17 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 3).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 3)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff17
namespace Tariff18
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 3).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 18 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 3).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 3)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff18
namespace Tariff19
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 3).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 19 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 3).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 3)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff19
namespace Tariff20
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -4138256
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-4138256:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 20 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
    subst k
    exact h60
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-4138256:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff20
namespace Tariff21
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 3).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 21 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 3).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 3)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff21
namespace Tariff22
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -3426700
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-3426700:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 22 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-3426700:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff22
namespace Tariff23
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -3018124
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-3018124:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 23 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-3018124:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff23
namespace Tariff25
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -3220876
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-3220876:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 25 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-3220876:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff25
namespace Tariff26
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -3450252
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((-3450252:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 26 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff26
namespace Tariff27
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -12573795
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-12573795:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 27 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-12573795:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff27
namespace Tariff28
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 28 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff28
namespace Tariff29
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -2993548
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-2993548:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 29 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-2993548:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff29
namespace Tariff31
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := -2958732
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((-2958732:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 31 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (-2958732:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff31
namespace Tariff32
section
open DelAxisTolls DelAxisTolls.PhysicalSheet SignedDonors
def basic : ℤ := 0
def demand (i s : Cell) :=
  if i∈(range 2).image owner then rowT.floorAt (rankOf i.val) (s.val/8)+colT.floorAt (rankOf i.val) (s.val%8) else basic
theorem baselines :
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ rowT.floorAt 0 x))=true ∧
  ((List.range 8).all fun x=>decide ((0:ℤ) ≤ colT.floorAt 0 x))=true := by constructor <;> decide +kernel
theorem demandPaidForEveryOwner (q : Board) (_h60 : q 59=0) (_h30 : q 29=63) (_h48 : q 47=7) (_h24 : q 23=56)
    (i : Cell) : demand i (q i) ≤ Del8.bank 256 wage q 32 := by
  have fix : ∀k∈frozen,q k=pinnedChair k.val := by
    intro k hk
    simp [frozen] at hk
  by_cases hm : i∈(range 2).image owner
  · obtain ⟨j,hj,e⟩:=mem_image.mp hm
    have pos : rankOf i.val=j := by
      rw [←e]
      exact of_decide_eq_true (List.all_eq_true.mp ind j hj)
    rw [demand,if_pos hm,pos,←e]
    exact actualBank q fix ⟨j,mem_range.mp hj⟩
  · rw [demand,if_neg hm]
    have w:=actualBank q fix (0:Fin 2)
    have rr : rx q owner 0 < 8 := by have v:=(q (owner 0)).isLt;unfold rx;omega
    have x:=of_decide_eq_true (List.all_eq_true.mp baselines.1 _ (List.mem_range.mpr rr))
    have y:=of_decide_eq_true (List.all_eq_true.mp baselines.2 _ (List.mem_range.mpr (Nat.mod_lt (q (owner 0)).val (by decide : 0<8))))
    change rowT.floorAt 0 (rx q owner 0)+colT.floorAt 0 (cy q owner 0) ≤ _ at w
    change (0:ℤ) ≤ colT.floorAt 0 (cy q owner 0) at y
    unfold basic
    linarith
end
end Tariff32
namespace AllDonors
section
open Payroll
section
def base : ℕ→ℤ
 | 12 => Tariff12.basic
 | 13 => Tariff13.basic
 | 14 => Tariff14.basic
 | 15 => Tariff15.basic
 | 16 => Tariff16.basic
 | 17 => Tariff17.basic
 | 18 => Tariff18.basic
 | 19 => Tariff19.basic
 | 20 => Tariff20.basic
 | 21 => Tariff21.basic
 | 22 => Tariff22.basic
 | 23 => Tariff23.basic
 | 25 => Tariff25.basic
 | 26 => Tariff26.basic
 | 27 => Tariff27.basic
 | 28 => Tariff28.basic
 | 29 => Tariff29.basic
 | 31 => Tariff31.basic
 | 32 => Tariff32.basic
 | d => DonorBills.lower d
def priceDemand : ℕ → Cell → Cell → ℤ
 | 12,i,s => Tariff12.demand i s
 | 13,i,s => Tariff13.demand i s
 | 14,i,s => Tariff14.demand i s
 | 15,i,s => Tariff15.demand i s
 | 16,i,s => Tariff16.demand i s
 | 17,i,s => Tariff17.demand i s
 | 18,i,s => Tariff18.demand i s
 | 19,i,s => Tariff19.demand i s
 | 20,i,s => Tariff20.demand i s
 | 21,i,s => Tariff21.demand i s
 | 22,i,s => Tariff22.demand i s
 | 23,i,s => Tariff23.demand i s
 | 25,i,s => Tariff25.demand i s
 | 26,i,s => Tariff26.demand i s
 | 27,i,s => Tariff27.demand i s
 | 28,i,s => Tariff28.demand i s
 | 29,i,s => Tariff29.demand i s
 | 31,i,s => Tariff31.demand i s
 | 32,i,s => Tariff32.demand i s
 | d,_,_ => DonorBills.lower d
def premium (d : ℕ) (i s : Cell) := priceDemand d i s - base d
theorem allBills (q : Board) (h60 : q 59=0) (h30 : q 29=63) (h48 : q 47=7) (h24 : q 23=56)
    (who : Cell) : ∀d∈Icc 1 32, base d+premium d who (q who) ≤ Del8.bank 256 (gated raw) q d := by
  intro d hd
  have E : base d+premium d who (q who) = priceDemand d who (q who) := by unfold premium; ring
  rw [E]
  have lo := (mem_Icc.mp hd).1
  have hi := (mem_Icc.mp hd).2
  interval_cases d
  · rw [remaining q 1 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 1
  · rw [remaining q 2 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 2
  · rw [remaining q 3 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 3
  · rw [remaining q 4 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 4
  · rw [remaining q 5 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 5
  · rw [remaining q 6 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 6
  · rw [remaining q 7 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 7
  · rw [remaining q 8 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 8
  · rw [remaining q 9 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 9
  · rw [remaining q 10 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 10
  · rw [remaining q 11 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 11
  · rw [bank12];exact Tariff12.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank13];exact Tariff13.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank14];exact Tariff14.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank15];exact Tariff15.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank16];exact Tariff16.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank17];exact Tariff17.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank18];exact Tariff18.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank19];exact Tariff19.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank20];exact Tariff20.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank21];exact Tariff21.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank22];exact Tariff22.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank23];exact Tariff23.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [remaining q 24 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 24
  · rw [bank25];exact Tariff25.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank26];exact Tariff26.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank27];exact Tariff27.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank28];exact Tariff28.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank29];exact Tariff29.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [remaining q 30 (by intro i s;rfl)];exact DonorBills.everyLowAndEmptyDonor q 30
  · rw [bank31];exact Tariff31.demandPaidForEveryOwner q h60 h30 h48 h24 who
  · rw [bank32];exact Tariff32.demandPaidForEveryOwner q h60 h30 h48 h24 who
end
section
def axisDebt (a:Bool)(d:ℕ)(i:Cell)(v:ℕ):ℤ := match d with
 | 12 => if i∈(range 2).image Tariff12.owner then (if a then Tariff12.colT.floorAt (Tariff12.rankOf i.val) v-(1504:ℤ) else Tariff12.rowT.floorAt (Tariff12.rankOf i.val) v-(2512:ℤ)) else 0
 | 13 => if i∈(range 4).image Tariff13.owner then (if a then Tariff13.colT.floorAt (Tariff13.rankOf i.val) v-(0:ℤ) else Tariff13.rowT.floorAt (Tariff13.rankOf i.val) v-(0:ℤ)) else 0
 | 14 => if i∈(range 4).image Tariff14.owner then (if a then Tariff14.colT.floorAt (Tariff14.rankOf i.val) v-(0:ℤ) else Tariff14.rowT.floorAt (Tariff14.rankOf i.val) v-(-3536674:ℤ)) else 0
 | 15 => if i∈(range 2).image Tariff15.owner then (if a then Tariff15.colT.floorAt (Tariff15.rankOf i.val) v-(-3676556:ℤ) else Tariff15.rowT.floorAt (Tariff15.rankOf i.val) v-(0:ℤ)) else 0
 | 16 => if i∈(range 3).image Tariff16.owner then (if a then Tariff16.colT.floorAt (Tariff16.rankOf i.val) v-(0:ℤ) else Tariff16.rowT.floorAt (Tariff16.rankOf i.val) v-(0:ℤ)) else 0
 | 17 => if i∈(range 3).image Tariff17.owner then (if a then Tariff17.colT.floorAt (Tariff17.rankOf i.val) v-(0:ℤ) else Tariff17.rowT.floorAt (Tariff17.rankOf i.val) v-(0:ℤ)) else 0
 | 18 => if i∈(range 3).image Tariff18.owner then (if a then Tariff18.colT.floorAt (Tariff18.rankOf i.val) v-(0:ℤ) else Tariff18.rowT.floorAt (Tariff18.rankOf i.val) v-(0:ℤ)) else 0
 | 19 => if i∈(range 3).image Tariff19.owner then (if a then Tariff19.colT.floorAt (Tariff19.rankOf i.val) v-(0:ℤ) else Tariff19.rowT.floorAt (Tariff19.rankOf i.val) v-(0:ℤ)) else 0
 | 20 => if i∈(range 2).image Tariff20.owner then (if a then Tariff20.colT.floorAt (Tariff20.rankOf i.val) v-(-4138256:ℤ) else Tariff20.rowT.floorAt (Tariff20.rankOf i.val) v-(0:ℤ)) else 0
 | 21 => if i∈(range 3).image Tariff21.owner then (if a then Tariff21.colT.floorAt (Tariff21.rankOf i.val) v-(0:ℤ) else Tariff21.rowT.floorAt (Tariff21.rankOf i.val) v-(0:ℤ)) else 0
 | 22 => if i∈(range 2).image Tariff22.owner then (if a then Tariff22.colT.floorAt (Tariff22.rankOf i.val) v-(-3426700:ℤ) else Tariff22.rowT.floorAt (Tariff22.rankOf i.val) v-(0:ℤ)) else 0
 | 23 => if i∈(range 2).image Tariff23.owner then (if a then Tariff23.colT.floorAt (Tariff23.rankOf i.val) v-(-3018124:ℤ) else Tariff23.rowT.floorAt (Tariff23.rankOf i.val) v-(0:ℤ)) else 0
 | 25 => if i∈(range 2).image Tariff25.owner then (if a then Tariff25.colT.floorAt (Tariff25.rankOf i.val) v-(-3220876:ℤ) else Tariff25.rowT.floorAt (Tariff25.rankOf i.val) v-(0:ℤ)) else 0
 | 26 => if i∈(range 2).image Tariff26.owner then (if a then Tariff26.colT.floorAt (Tariff26.rankOf i.val) v-(0:ℤ) else Tariff26.rowT.floorAt (Tariff26.rankOf i.val) v-(-3450252:ℤ)) else 0
 | 27 => if i∈(range 2).image Tariff27.owner then (if a then Tariff27.colT.floorAt (Tariff27.rankOf i.val) v-(-12573795:ℤ) else Tariff27.rowT.floorAt (Tariff27.rankOf i.val) v-(0:ℤ)) else 0
 | 28 => if i∈(range 2).image Tariff28.owner then (if a then Tariff28.colT.floorAt (Tariff28.rankOf i.val) v-(0:ℤ) else Tariff28.rowT.floorAt (Tariff28.rankOf i.val) v-(0:ℤ)) else 0
 | 29 => if i∈(range 2).image Tariff29.owner then (if a then Tariff29.colT.floorAt (Tariff29.rankOf i.val) v-(-2993548:ℤ) else Tariff29.rowT.floorAt (Tariff29.rankOf i.val) v-(0:ℤ)) else 0
 | 31 => if i∈(range 2).image Tariff31.owner then (if a then Tariff31.colT.floorAt (Tariff31.rankOf i.val) v-(-2958732:ℤ) else Tariff31.rowT.floorAt (Tariff31.rankOf i.val) v-(0:ℤ)) else 0
 | 32 => if i∈(range 2).image Tariff32.owner then (if a then Tariff32.colT.floorAt (Tariff32.rankOf i.val) v-(0:ℤ) else Tariff32.rowT.floorAt (Tariff32.rankOf i.val) v-(0:ℤ)) else 0
 | _ => 0
theorem exactPremiumAxes (d:ℕ)(dh:d∈Icc 1 32)(i s:Cell) : premium d i s =
   if d∣i.val+1 then axisDebt false d i (s.val/8)+axisDebt true d i (s.val%8) else 0 := by
  have dl:= (mem_Icc.mp dh).1
  have du:= (mem_Icc.mp dh).2
  interval_cases d
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · simp [premium,priceDemand,base,axisDebt]
  · by_cases hi:i∈(range 2).image Tariff12.owner
    · have hlabel:i∈Del8.labels 12:=by rw [Tariff12.covers]; exact mem_union_right _ hi
      have hd:12∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff12.demand,Tariff12.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff12.demand,axisDebt,hi]
  · by_cases hi:i∈(range 4).image Tariff13.owner
    · have hlabel:i∈Del8.labels 13:=by rw [Tariff13.covers]; exact mem_union_right _ hi
      have hd:13∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff13.demand,Tariff13.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff13.demand,axisDebt,hi]
  · by_cases hi:i∈(range 4).image Tariff14.owner
    · have hlabel:i∈Del8.labels 14:=by rw [Tariff14.covers]; exact mem_union_right _ hi
      have hd:14∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff14.demand,Tariff14.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff14.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff15.owner
    · have hlabel:i∈Del8.labels 15:=by rw [Tariff15.covers]; exact mem_union_right _ hi
      have hd:15∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff15.demand,Tariff15.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff15.demand,axisDebt,hi]
  · by_cases hi:i∈(range 3).image Tariff16.owner
    · have hlabel:i∈Del8.labels 16:=by rw [Tariff16.covers]; exact mem_union_right _ hi
      have hd:16∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff16.demand,Tariff16.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff16.demand,axisDebt,hi]
  · by_cases hi:i∈(range 3).image Tariff17.owner
    · have hlabel:i∈Del8.labels 17:=by rw [Tariff17.covers]; exact mem_union_right _ hi
      have hd:17∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff17.demand,Tariff17.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff17.demand,axisDebt,hi]
  · by_cases hi:i∈(range 3).image Tariff18.owner
    · have hlabel:i∈Del8.labels 18:=by rw [Tariff18.covers]; exact mem_union_right _ hi
      have hd:18∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff18.demand,Tariff18.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff18.demand,axisDebt,hi]
  · by_cases hi:i∈(range 3).image Tariff19.owner
    · have hlabel:i∈Del8.labels 19:=by rw [Tariff19.covers]; exact mem_union_right _ hi
      have hd:19∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff19.demand,Tariff19.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff19.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff20.owner
    · have hlabel:i∈Del8.labels 20:=by rw [Tariff20.covers]; exact mem_union_right _ hi
      have hd:20∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff20.demand,Tariff20.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff20.demand,axisDebt,hi]
  · by_cases hi:i∈(range 3).image Tariff21.owner
    · have hlabel:i∈Del8.labels 21:=by rw [Tariff21.covers]; exact mem_union_right _ hi
      have hd:21∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff21.demand,Tariff21.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff21.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff22.owner
    · have hlabel:i∈Del8.labels 22:=by rw [Tariff22.covers]; exact mem_union_right _ hi
      have hd:22∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff22.demand,Tariff22.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff22.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff23.owner
    · have hlabel:i∈Del8.labels 23:=by rw [Tariff23.covers]; exact mem_union_right _ hi
      have hd:23∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff23.demand,Tariff23.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff23.demand,axisDebt,hi]
  · simp [premium,priceDemand,base,axisDebt]
  · by_cases hi:i∈(range 2).image Tariff25.owner
    · have hlabel:i∈Del8.labels 25:=by rw [Tariff25.covers]; exact mem_union_right _ hi
      have hd:25∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff25.demand,Tariff25.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff25.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff26.owner
    · have hlabel:i∈Del8.labels 26:=by rw [Tariff26.covers]; exact mem_union_right _ hi
      have hd:26∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff26.demand,Tariff26.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff26.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff27.owner
    · have hlabel:i∈Del8.labels 27:=by rw [Tariff27.covers]; exact mem_union_right _ hi
      have hd:27∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff27.demand,Tariff27.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff27.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff28.owner
    · have hlabel:i∈Del8.labels 28:=by rw [Tariff28.covers]; exact mem_union_right _ hi
      have hd:28∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff28.demand,Tariff28.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff28.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff29.owner
    · have hlabel:i∈Del8.labels 29:=by rw [Tariff29.covers]; exact mem_union_right _ hi
      have hd:29∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff29.demand,Tariff29.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff29.demand,axisDebt,hi]
  · simp [premium,priceDemand,base,axisDebt]
  · by_cases hi:i∈(range 2).image Tariff31.owner
    · have hlabel:i∈Del8.labels 31:=by rw [Tariff31.covers]; exact mem_union_right _ hi
      have hd:31∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff31.demand,Tariff31.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff31.demand,axisDebt,hi]
  · by_cases hi:i∈(range 2).image Tariff32.owner
    · have hlabel:i∈Del8.labels 32:=by rw [Tariff32.covers]; exact mem_union_right _ hi
      have hd:32∣i.val+1:=by simpa [Del8.labels] using hlabel
      simp [hd,premium,priceDemand,base,Tariff32.demand,Tariff32.basic,axisDebt,hi] <;> ring
    · simp [premium,priceDemand,base,Tariff32.demand,axisDebt,hi]
def axisSurplus (a:Bool)(i:Cell)(v:ℕ):ℤ := ((memberDivs i).map (fun d=>axisDebt a d i v)).sum
private theorem addPartsOfMember51 (T:List ℕ)(f g:ℕ→ℤ):
    (T.map (fun d=>f d+g d)).sum=(T.map f).sum+(T.map g).sum := by
  induction T with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih];ring
theorem truePremiumSum (i s:Cell):
   (∑d∈Icc 1 32,premium d i s)=axisSurplus false i (s.val/8)+axisSurplus true i (s.val%8) := by
  calc (∑d∈Icc 1 32,premium d i s)=∑d∈Icc 1 32,(if d∣i.val+1 then axisDebt false d i (s.val/8)+axisDebt true d i (s.val%8) else 0) := by
         apply sum_congr rfl;intro d hd;exact exactPremiumAxes d hd i s
       _ = _ := by
         unfold axisSurplus
         rw [←sum_filter,←(exactMembers i).2,List.sum_toFinset _ (exactMembers i).1,addPartsOfMember51]
end
end
end AllDonors
namespace CoinDebt
section
open AllDonors
def rowDebt : Array (Array ℤ) := #[genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow1,genuineWageRow2,genuineWageRow0,genuineWageRow0,genuineWageRow3,genuineWageRow4,genuineWageRow5,genuineWageRow6,genuineWageRow7,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow8,genuineWageRow0,genuineWageRow9,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow10,genuineWageRow0,genuineWageRow11,genuineWageRow0,genuineWageRow12,genuineWageRow0,genuineWageRow13,genuineWageRow14,genuineWageRow15,genuineWageRow0,genuineWageRow16,genuineWageRow0,genuineWageRow17,genuineWageRow0,genuineWageRow18,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow19,genuineWageRow20,genuineWageRow21,genuineWageRow0,genuineWageRow22,genuineWageRow0,genuineWageRow23,genuineWageRow24,genuineWageRow25,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow26,genuineWageRow27]
def colDebt : Array (Array ℤ) := #[genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow28,genuineWageRow29,genuineWageRow30,genuineWageRow31,genuineWageRow32,genuineWageRow33,genuineWageRow34,genuineWageRow35,genuineWageRow36,genuineWageRow37,genuineWageRow38,genuineWageRow39,genuineWageRow0,genuineWageRow0,genuineWageRow40,genuineWageRow41,genuineWageRow42,genuineWageRow43,genuineWageRow0,genuineWageRow44,genuineWageRow45,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow46,genuineWageRow0,genuineWageRow47,genuineWageRow0,genuineWageRow48,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow49,genuineWageRow50,genuineWageRow51,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow52,genuineWageRow0,genuineWageRow53,genuineWageRow0,genuineWageRow54,genuineWageRow0,genuineWageRow55,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow0,genuineWageRow56,genuineWageRow0]
def claim (i:ℕ) := (List.range 8).all fun h => decide (
  axisSurplus false (⟨i%64,Nat.mod_lt _ (by decide : 0<64)⟩:Fin 64) h = (rowDebt[i]!)[h]! ∧
  axisSurplus true (⟨i%64,Nat.mod_lt _ (by decide : 0<64)⟩:Fin 64) h = (colDebt[i]!)[h]!)
end
section
theorem c0 : claim 0=true := by decide +kernel
theorem c1 : claim 1=true := by decide +kernel
theorem c2 : claim 2=true := by decide +kernel
theorem c3 : claim 3=true := by decide +kernel
theorem c4 : claim 4=true := by decide +kernel
theorem c5 : claim 5=true := by decide +kernel
theorem c6 : claim 6=true := by decide +kernel
theorem c7 : claim 7=true := by decide +kernel
end
section
theorem c8 : claim 8=true := by decide +kernel
theorem c9 : claim 9=true := by decide +kernel
theorem c10 : claim 10=true := by decide +kernel
theorem c11 : claim 11=true := by decide +kernel
theorem c12 : claim 12=true := by decide +kernel
theorem c13 : claim 13=true := by decide +kernel
theorem c14 : claim 14=true := by decide +kernel
theorem c15 : claim 15=true := by decide +kernel
end
section
theorem c16 : claim 16=true := by decide +kernel
theorem c17 : claim 17=true := by decide +kernel
theorem c18 : claim 18=true := by decide +kernel
theorem c19 : claim 19=true := by decide +kernel
theorem c20 : claim 20=true := by decide +kernel
theorem c21 : claim 21=true := by decide +kernel
theorem c22 : claim 22=true := by decide +kernel
theorem c23 : claim 23=true := by decide +kernel
end
section
theorem c24 : claim 24=true := by decide +kernel
theorem c25 : claim 25=true := by decide +kernel
theorem c26 : claim 26=true := by decide +kernel
theorem c27 : claim 27=true := by decide +kernel
theorem c28 : claim 28=true := by decide +kernel
theorem c29 : claim 29=true := by decide +kernel
theorem c30 : claim 30=true := by decide +kernel
theorem c31 : claim 31=true := by decide +kernel
end
section
theorem c32 : claim 32=true := by decide +kernel
theorem c33 : claim 33=true := by decide +kernel
theorem c34 : claim 34=true := by decide +kernel
theorem c35 : claim 35=true := by decide +kernel
theorem c36 : claim 36=true := by decide +kernel
theorem c37 : claim 37=true := by decide +kernel
theorem c38 : claim 38=true := by decide +kernel
theorem c39 : claim 39=true := by decide +kernel
end
section
theorem c40 : claim 40=true := by decide +kernel
theorem c41 : claim 41=true := by decide +kernel
theorem c42 : claim 42=true := by decide +kernel
theorem c43 : claim 43=true := by decide +kernel
theorem c44 : claim 44=true := by decide +kernel
theorem c45 : claim 45=true := by decide +kernel
theorem c46 : claim 46=true := by decide +kernel
theorem c47 : claim 47=true := by decide +kernel
end
section
theorem c48 : claim 48=true := by decide +kernel
theorem c49 : claim 49=true := by decide +kernel
theorem c50 : claim 50=true := by decide +kernel
theorem c51 : claim 51=true := by decide +kernel
theorem c52 : claim 52=true := by decide +kernel
theorem c53 : claim 53=true := by decide +kernel
theorem c54 : claim 54=true := by decide +kernel
theorem c55 : claim 55=true := by decide +kernel
end
section
theorem c56 : claim 56=true := by decide +kernel
theorem c57 : claim 57=true := by decide +kernel
theorem c58 : claim 58=true := by decide +kernel
theorem c59 : claim 59=true := by decide +kernel
theorem c60 : claim 60=true := by decide +kernel
theorem c61 : claim 61=true := by decide +kernel
theorem c62 : claim 62=true := by decide +kernel
theorem c63 : claim 63=true := by decide +kernel
end
end CoinDebt
namespace FirstChart
section
def masks : Array Nat := (SeatSets.read #[0,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,4,1,2,1,1,1,1,5,1,1,1,6,1,7,1,1,1,8,9,10,1,1,1,11,1,1,1,1,1,12,13,14,1,1,10])
def owner : Array Int := #[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1196071,-2850188,-2850188,-2850188,-2850187,-2850188,-2850185,-2850188,-2850187,-2850188,-2850188,-2850188,6472704,-2850188,-2850187,-2850185,-2850187,-2850188,6974464,-2850188,-2850187,466944,362496,586752,2289514,32768,414720,449536,2045036,32768,6051540,32768,1016400,1477526,284672,32768,7275520,183296,1205840,3447180,4051932,32768,-2850185,535552,6475355,3534220,462848,32768,8881152,32768,550912,1703636,9404960]
def seat : Array Int := #[0,2845897,1923504,1538048,1538048,1923504,2846709,0,2844971,1538048,890880,602112,602112,890880,1539098,2849375,1923504,890880,360448,131072,131072,360448,890880,1923504,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1923504,890880,360448,131072,131072,360448,890880,1923504,2848449,1541526,890880,602112,602112,890880,1542576,2851114,0,2849375,1923505,1538048,1538048,1923987,2850187,0]
end
end FirstChart
namespace AllDonors
section
open Payroll
def axis (a : Bool) (d : ℕ) (i : Cell) (v : ℕ) : ℤ := match d with
  | 12 => if i∈(range 2).image Tariff12.owner then (if a then Tariff12.colT else Tariff12.rowT).pay (Tariff12.rankOf i.val) v else 0
  | 13 => if i∈(range 4).image Tariff13.owner then (if a then Tariff13.colT else Tariff13.rowT).pay (Tariff13.rankOf i.val) v else 0
  | 14 => if i∈(range 4).image Tariff14.owner then (if a then Tariff14.colT else Tariff14.rowT).pay (Tariff14.rankOf i.val) v else 0
  | 15 => if i∈(range 2).image Tariff15.owner then (if a then Tariff15.colT else Tariff15.rowT).pay (Tariff15.rankOf i.val) v else 0
  | 16 => if i∈(range 3).image Tariff16.owner then (if a then Tariff16.colT else Tariff16.rowT).pay (Tariff16.rankOf i.val) v else 0
  | 17 => if i∈(range 3).image Tariff17.owner then (if a then Tariff17.colT else Tariff17.rowT).pay (Tariff17.rankOf i.val) v else 0
  | 18 => if i∈(range 3).image Tariff18.owner then (if a then Tariff18.colT else Tariff18.rowT).pay (Tariff18.rankOf i.val) v else 0
  | 19 => if i∈(range 3).image Tariff19.owner then (if a then Tariff19.colT else Tariff19.rowT).pay (Tariff19.rankOf i.val) v else 0
  | 20 => if i∈(range 2).image Tariff20.owner then (if a then Tariff20.colT else Tariff20.rowT).pay (Tariff20.rankOf i.val) v else 0
  | 21 => if i∈(range 3).image Tariff21.owner then (if a then Tariff21.colT else Tariff21.rowT).pay (Tariff21.rankOf i.val) v else 0
  | 22 => if i∈(range 2).image Tariff22.owner then (if a then Tariff22.colT else Tariff22.rowT).pay (Tariff22.rankOf i.val) v else 0
  | 23 => if i∈(range 2).image Tariff23.owner then (if a then Tariff23.colT else Tariff23.rowT).pay (Tariff23.rankOf i.val) v else 0
  | 25 => if i∈(range 2).image Tariff25.owner then (if a then Tariff25.colT else Tariff25.rowT).pay (Tariff25.rankOf i.val) v else 0
  | 26 => if i∈(range 2).image Tariff26.owner then (if a then Tariff26.colT else Tariff26.rowT).pay (Tariff26.rankOf i.val) v else 0
  | 27 => if i∈(range 2).image Tariff27.owner then (if a then Tariff27.colT else Tariff27.rowT).pay (Tariff27.rankOf i.val) v else 0
  | 28 => if i∈(range 2).image Tariff28.owner then (if a then Tariff28.colT else Tariff28.rowT).pay (Tariff28.rankOf i.val) v else 0
  | 29 => if i∈(range 2).image Tariff29.owner then (if a then Tariff29.colT else Tariff29.rowT).pay (Tariff29.rankOf i.val) v else 0
  | 31 => if i∈(range 2).image Tariff31.owner then (if a then Tariff31.colT else Tariff31.rowT).pay (Tariff31.rankOf i.val) v else 0
  | 32 => if i∈(range 2).image Tariff32.owner then (if a then Tariff32.colT else Tariff32.rowT).pay (Tariff32.rankOf i.val) v else 0
  | k => if a && decide (k=9 ∧ i∈Del8.labels 9) then 57*(2*(v:ℤ)-7) else 0
theorem wageSplit (d : ℕ) (hd : d∈Icc 1 32) (i s : Cell) :
  raw d i s = axis false d i (s.val/8) + axis true d i (s.val%8) := by
  have dlo:1≤d:=(mem_Icc.mp hd).1
  have dhi:d≤32:=(mem_Icc.mp hd).2
  interval_cases d
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · by_cases e:i∈Del8.labels 9 <;> simp [raw,axis,DonorBills.wages,Del8.y,e]
  · simp [raw,axis,DonorBills.wages]
  · simp [raw,axis,DonorBills.wages]
  · by_cases h : i∈(range 2).image Tariff12.owner <;> simp [raw,axis,Tariff12.wage,h]
  · by_cases h : i∈(range 4).image Tariff13.owner <;> simp [raw,axis,Tariff13.wage,h]
  · by_cases h : i∈(range 4).image Tariff14.owner <;> simp [raw,axis,Tariff14.wage,h]
  · by_cases h : i∈(range 2).image Tariff15.owner <;> simp [raw,axis,Tariff15.wage,h]
  · by_cases h : i∈(range 3).image Tariff16.owner <;> simp [raw,axis,Tariff16.wage,h]
  · by_cases h : i∈(range 3).image Tariff17.owner <;> simp [raw,axis,Tariff17.wage,h]
  · by_cases h : i∈(range 3).image Tariff18.owner <;> simp [raw,axis,Tariff18.wage,h]
  · by_cases h : i∈(range 3).image Tariff19.owner <;> simp [raw,axis,Tariff19.wage,h]
  · by_cases h : i∈(range 2).image Tariff20.owner <;> simp [raw,axis,Tariff20.wage,h]
  · by_cases h : i∈(range 3).image Tariff21.owner <;> simp [raw,axis,Tariff21.wage,h]
  · by_cases h : i∈(range 2).image Tariff22.owner <;> simp [raw,axis,Tariff22.wage,h]
  · by_cases h : i∈(range 2).image Tariff23.owner <;> simp [raw,axis,Tariff23.wage,h]
  · simp [raw,axis,DonorBills.wages]
  · by_cases h : i∈(range 2).image Tariff25.owner <;> simp [raw,axis,Tariff25.wage,h]
  · by_cases h : i∈(range 2).image Tariff26.owner <;> simp [raw,axis,Tariff26.wage,h]
  · by_cases h : i∈(range 2).image Tariff27.owner <;> simp [raw,axis,Tariff27.wage,h]
  · by_cases h : i∈(range 2).image Tariff28.owner <;> simp [raw,axis,Tariff28.wage,h]
  · by_cases h : i∈(range 2).image Tariff29.owner <;> simp [raw,axis,Tariff29.wage,h]
  · simp [raw,axis,DonorBills.wages]
  · by_cases h : i∈(range 2).image Tariff31.owner <;> simp [raw,axis,Tariff31.wage,h]
  · by_cases h : i∈(range 2).image Tariff32.owner <;> simp [raw,axis,Tariff32.wage,h]
def axisPrize (a : Bool) (i : Cell) (v : ℕ) :=
  (allMass[i.val]! : ℤ)*(2*(v:ℤ)-7)^2+((memberDivs i).map (fun d=>axis a d i v)).sum
private theorem sumPartsOfMember61 {T:List ℕ} {u v w:ℕ→ℤ} (h:∀d∈T,u d=v d+w d) :
    (T.map u).sum=(T.map v).sum+(T.map w).sum := by
  induction T with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [h a (by simp),ih (fun d hd=>h d (by simp [hd]))]
    ring
theorem trueAxes (i s:Cell) : Del8.prize 256 (gated raw) i s =
    axisPrize false i (s.val/8)+axisPrize true i (s.val%8) := by
  rw [trueCost]
  unfold payoff axisPrize
  have K : ∀d∈memberDivs i,raw d i s=axis false d i (s.val/8)+axis true d i (s.val%8) := by
    intro d hd
    apply wageSplit
    have H:d∈(memberDivs i).toFinset:=List.mem_toFinset.mpr hd
    rw [(exactMembers i).2] at H
    exact (mem_filter.mp H).1
  rw [sumPartsOfMember61 K]
  unfold Del8.x Del8.y
  ring
end
end AllDonors
namespace PhysicalCoins
section
open AllDonors
def rowCash : Array (Array ℤ) := #[genuineWageRow57,genuineWageRow58,genuineWageRow59,genuineWageRow60,genuineWageRow61,genuineWageRow62,genuineWageRow63,genuineWageRow64,genuineWageRow65,genuineWageRow66,genuineWageRow67,genuineWageRow68,genuineWageRow69,genuineWageRow70,genuineWageRow71,genuineWageRow72,genuineWageRow73,genuineWageRow74,genuineWageRow75,genuineWageRow76,genuineWageRow77,genuineWageRow78,genuineWageRow79,genuineWageRow80,genuineWageRow81,genuineWageRow82,genuineWageRow83,genuineWageRow84,genuineWageRow85,genuineWageRow86,genuineWageRow87,genuineWageRow88,genuineWageRow89,genuineWageRow90,genuineWageRow91,genuineWageRow92,genuineWageRow57,genuineWageRow93,genuineWageRow94,genuineWageRow95,genuineWageRow57,genuineWageRow96,genuineWageRow57,genuineWageRow97,genuineWageRow98,genuineWageRow99,genuineWageRow57,genuineWageRow100,genuineWageRow63,genuineWageRow101,genuineWageRow102,genuineWageRow103,genuineWageRow57,genuineWageRow104,genuineWageRow105,genuineWageRow106,genuineWageRow107,genuineWageRow108,genuineWageRow57,genuineWageRow109,genuineWageRow57,genuineWageRow110,genuineWageRow111,genuineWageRow112]
def colCash : Array (Array ℤ) := #[genuineWageRow57,genuineWageRow58,genuineWageRow59,genuineWageRow60,genuineWageRow61,genuineWageRow62,genuineWageRow63,genuineWageRow64,genuineWageRow113,genuineWageRow66,genuineWageRow67,genuineWageRow114,genuineWageRow115,genuineWageRow116,genuineWageRow117,genuineWageRow118,genuineWageRow119,genuineWageRow120,genuineWageRow121,genuineWageRow122,genuineWageRow123,genuineWageRow124,genuineWageRow125,genuineWageRow80,genuineWageRow126,genuineWageRow127,genuineWageRow128,genuineWageRow129,genuineWageRow130,genuineWageRow86,genuineWageRow131,genuineWageRow132,genuineWageRow89,genuineWageRow133,genuineWageRow91,genuineWageRow134,genuineWageRow57,genuineWageRow135,genuineWageRow136,genuineWageRow137,genuineWageRow57,genuineWageRow138,genuineWageRow57,genuineWageRow139,genuineWageRow140,genuineWageRow141,genuineWageRow57,genuineWageRow100,genuineWageRow63,genuineWageRow142,genuineWageRow143,genuineWageRow144,genuineWageRow57,genuineWageRow145,genuineWageRow105,genuineWageRow146,genuineWageRow147,genuineWageRow148,genuineWageRow57,genuineWageRow109,genuineWageRow57,genuineWageRow110,genuineWageRow149,genuineWageRow150]
def claim (i : ℕ) := (List.range 8).all fun h => decide (
  axisPrize false (⟨i%64,Nat.mod_lt _ (by decide : 0<64)⟩:Fin 64) h = (rowCash[i]!)[h]! ∧
  axisPrize true (⟨i%64,Nat.mod_lt _ (by decide : 0<64)⟩:Fin 64) h = (colCash[i]!)[h]!)
end
section
theorem c0 : claim 0=true := by decide +kernel
theorem c1 : claim 1=true := by decide +kernel
theorem c2 : claim 2=true := by decide +kernel
theorem c3 : claim 3=true := by decide +kernel
theorem c4 : claim 4=true := by decide +kernel
theorem c5 : claim 5=true := by decide +kernel
theorem c6 : claim 6=true := by decide +kernel
theorem c7 : claim 7=true := by decide +kernel
end
section
theorem c8 : claim 8=true := by decide +kernel
theorem c9 : claim 9=true := by decide +kernel
theorem c10 : claim 10=true := by decide +kernel
theorem c11 : claim 11=true := by decide +kernel
theorem c12 : claim 12=true := by decide +kernel
theorem c13 : claim 13=true := by decide +kernel
theorem c14 : claim 14=true := by decide +kernel
theorem c15 : claim 15=true := by decide +kernel
end
section
theorem c16 : claim 16=true := by decide +kernel
theorem c17 : claim 17=true := by decide +kernel
theorem c18 : claim 18=true := by decide +kernel
theorem c19 : claim 19=true := by decide +kernel
theorem c20 : claim 20=true := by decide +kernel
theorem c21 : claim 21=true := by decide +kernel
theorem c22 : claim 22=true := by decide +kernel
theorem c23 : claim 23=true := by decide +kernel
end
section
theorem c24 : claim 24=true := by decide +kernel
theorem c25 : claim 25=true := by decide +kernel
theorem c26 : claim 26=true := by decide +kernel
theorem c27 : claim 27=true := by decide +kernel
theorem c28 : claim 28=true := by decide +kernel
theorem c29 : claim 29=true := by decide +kernel
theorem c30 : claim 30=true := by decide +kernel
theorem c31 : claim 31=true := by decide +kernel
end
section
theorem c32 : claim 32=true := by decide +kernel
theorem c33 : claim 33=true := by decide +kernel
theorem c34 : claim 34=true := by decide +kernel
theorem c35 : claim 35=true := by decide +kernel
theorem c36 : claim 36=true := by decide +kernel
theorem c37 : claim 37=true := by decide +kernel
theorem c38 : claim 38=true := by decide +kernel
theorem c39 : claim 39=true := by decide +kernel
end
section
theorem c40 : claim 40=true := by decide +kernel
theorem c41 : claim 41=true := by decide +kernel
theorem c42 : claim 42=true := by decide +kernel
theorem c43 : claim 43=true := by decide +kernel
theorem c44 : claim 44=true := by decide +kernel
theorem c45 : claim 45=true := by decide +kernel
theorem c46 : claim 46=true := by decide +kernel
theorem c47 : claim 47=true := by decide +kernel
end
section
theorem c48 : claim 48=true := by decide +kernel
theorem c49 : claim 49=true := by decide +kernel
theorem c50 : claim 50=true := by decide +kernel
theorem c51 : claim 51=true := by decide +kernel
theorem c52 : claim 52=true := by decide +kernel
theorem c53 : claim 53=true := by decide +kernel
theorem c54 : claim 54=true := by decide +kernel
theorem c55 : claim 55=true := by decide +kernel
end
section
theorem c56 : claim 56=true := by decide +kernel
theorem c57 : claim 57=true := by decide +kernel
theorem c58 : claim 58=true := by decide +kernel
theorem c59 : claim 59=true := by decide +kernel
theorem c60 : claim 60=true := by decide +kernel
theorem c61 : claim 61=true := by decide +kernel
theorem c62 : claim 62=true := by decide +kernel
theorem c63 : claim 63=true := by decide +kernel
end
section
open AllDonors
open Payroll
open FirstChart
def physicalGood (i s:ℕ) : Bool := !((masks[i]!).testBit s) ||
    decide ((rowCash[i]!)[s/8]!+(colCash[i]!)[s%8]!≤owner[i]!+seat[s]!)
def physicalRow (i:ℕ) := (List.range 64).all (physicalGood i)
theorem edge0 : (List.range 8).all (fun t=>physicalRow (0+t))=true := by decide +kernel
theorem edge1 : (List.range 8).all (fun t=>physicalRow (8+t))=true := by decide +kernel
theorem edge2 : (List.range 8).all (fun t=>physicalRow (16+t))=true := by decide +kernel
theorem edge3 : (List.range 8).all (fun t=>physicalRow (24+t))=true := by decide +kernel
theorem edge4 : (List.range 8).all (fun t=>physicalRow (32+t))=true := by decide +kernel
theorem edge5 : (List.range 8).all (fun t=>physicalRow (40+t))=true := by decide +kernel
theorem edge6 : (List.range 8).all (fun t=>physicalRow (48+t))=true := by decide +kernel
theorem edge7 : (List.range 8).all (fun t=>physicalRow (56+t))=true := by decide +kernel
theorem truePrizesPaid (i s:Del8.Cell) (v:(masks[i.val]!).testBit s.val=true) :
    Del8.prize 256 (gated raw) i s ≤ owner[i.val]!+seat[s.val]! := by
  have K : ∀j:Fin 64, claim j.val=true := by
    intro j
    fin_cases j
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
    · exact c15
    · exact c16
    · exact c17
    · exact c18
    · exact c19
    · exact c20
    · exact c21
    · exact c22
    · exact c23
    · exact c24
    · exact c25
    · exact c26
    · exact c27
    · exact c28
    · exact c29
    · exact c30
    · exact c31
    · exact c32
    · exact c33
    · exact c34
    · exact c35
    · exact c36
    · exact c37
    · exact c38
    · exact c39
    · exact c40
    · exact c41
    · exact c42
    · exact c43
    · exact c44
    · exact c45
    · exact c46
    · exact c47
    · exact c48
    · exact c49
    · exact c50
    · exact c51
    · exact c52
    · exact c53
    · exact c54
    · exact c55
    · exact c56
    · exact c57
    · exact c58
    · exact c59
    · exact c60
    · exact c61
    · exact c62
    · exact c63
  have expected (h:ℕ) (hh:h<8) :=
    of_decide_eq_true (List.all_eq_true.mp (K i) h (List.mem_range.mpr hh))
  have rx : s.val/8<8 := by have t:=s.isLt; omega
  have cy : s.val%8<8 := Nat.mod_lt _ (by decide)
  have ex:= (expected (s.val/8) rx).1
  have ey:= (expected (s.val%8) cy).2
  have xc : (⟨i.val%64,Nat.mod_lt _ (by decide : 0<64)⟩:Fin 64)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [xc] at ex ey
  rw [trueAxes,ex,ey]
  have chunk (b : ℕ) (Hb : (List.range 8).all (fun t=>physicalRow (b+t))=true)
      (lo : b ≤ i.val) (hi : i.val < b+8) : physicalRow i.val=true := by
    have := List.all_eq_true.mp Hb (i.val-b) (List.mem_range.mpr (by omega))
    simpa only [show b+(i.val-b)=i.val by omega] using this
  have allgood : physicalRow i.val=true := by
    have cap:=i.isLt
    by_cases h0:i.val < 8
    · exact chunk 0 edge0 (by omega) (by omega)
    by_cases h1:i.val < 16
    · exact chunk 8 edge1 (by omega) (by omega)
    by_cases h2:i.val < 24
    · exact chunk 16 edge2 (by omega) (by omega)
    by_cases h3:i.val < 32
    · exact chunk 24 edge3 (by omega) (by omega)
    by_cases h4:i.val < 40
    · exact chunk 32 edge4 (by omega) (by omega)
    by_cases h5:i.val < 48
    · exact chunk 40 edge5 (by omega) (by omega)
    by_cases h6:i.val < 56
    · exact chunk 48 edge6 (by omega) (by omega)
    exact chunk 56 edge7 (by omega) (by omega)
  have actual:=List.all_eq_true.mp allgood s.val (List.mem_range.mpr s.isLt)
  simpa [physicalGood,v] using actual
def salary (i:Del8.Cell) := owner[i.val]!
def rent (s:Del8.Cell) := seat[s.val]!
theorem total : (∑i,salary i)+(∑s,rent s)-(∑d∈Icc 1 32,base d)=140974052 := by decide +kernel
end
end PhysicalCoins
section
namespace Del8.TrueNames
def PreservesDivisors (σ:Equiv.Perm Cell):Prop:=
 ∀d∈Icc 1 32,∀ i:Cell, σ i∈labels d ↔ i∈labels d
theorem mass_swap {σ:Equiv.Perm Cell}(h:PreservesDivisors σ)(i:Cell):mass (σ i)=mass i:=by
 unfold mass
 exact sum_congr rfl fun d hd=>by simp only [h d hd i]
theorem club_swap {σ:Equiv.Perm Cell}(h:PreservesDivisors σ)(d:Nat)(hd:d∈Icc 1 32)(f:Cell→Int):
 (∑i∈labels d,f (σ i))=∑i∈labels d,f i:=by
 classical
 have v:=Equiv.sum_comp σ (fun i=>if d∣i.val+1 then f i else 0)
 change (∑i∈univ.filter (fun i:Cell=>d∣i.val+1),f (σ i))=∑i∈univ.filter (fun i:Cell=>d∣i.val+1),f i
 rw [sum_filter,sum_filter]
 convert v using 1
 apply sum_congr rfl
 intro i hi
 have a:d∣(σ i).val+1 ↔ d∣i.val+1:=by simpa [labels] using h d hd i
 simp only [a]
theorem genuineScoreFixedByRelabeling {σ:Equiv.Perm Cell}(h:PreservesDivisors σ)(q:Board):
 original (σ.trans q)=original q:=by
 unfold original
 congr 1
 · calc (∑i,moment i ((σ.trans q) i))=∑i,moment (σ i) (q (σ i)):=by
          apply sum_congr rfl
          intro i _
          simp only [Equiv.trans_apply,moment,mass_swap h]
        _=∑i,moment i (q i):=Equiv.sum_comp σ (fun i=>moment i (q i))
 · apply sum_congr rfl
   intro d hd
   unfold scatter
   simp only [Equiv.trans_apply]
   rw [club_swap h d hd (fun i=>x (q i)),club_swap h d hd (fun i=>y (q i))]
def alike (i j:Cell):Prop:=∀d∈Icc 1 32,i∈labels d ↔ j∈labels d
theorem trueSwap {i j:Cell}(h:alike i j):PreservesDivisors (Equiv.swap i j):=by
 intro d hd k
 by_cases a:k=i
 · subst k
   simpa using (h d hd).symm
 by_cases b:k=j
 · subst k
   simpa using h d hd
 simp only [Equiv.swap_apply_of_ne_of_ne a b]
def potential (q:Board):ℤ:=∑i:Cell,(i.val:ℤ)*((q i).val:ℤ)
theorem twoChairExchange {i j:Cell}(ne:i≠j)(q:Board):
 potential ((Equiv.swap i j).trans q)-potential q=
 ((j.val:ℤ)-(i.val:ℤ))*(((q i).val:ℤ)-((q j).val:ℤ)):=by
 classical
 let A:ℤ:=(i.val:ℤ)*(((q j).val:ℤ)-((q i).val:ℤ))
 let B:ℤ:=(j.val:ℤ)*(((q i).val:ℤ)-((q j).val:ℤ))
 have hs (k:Cell):
   (k.val:ℤ)*((q (Equiv.swap i j k)).val:ℤ)-(k.val:ℤ)*((q k).val:ℤ)=
   (if k=i then A else 0)+(if k=j then B else 0):=by
    by_cases a:k=i
    · subst k;simp [ne,A] <;> ring
    by_cases b:k=j
    · subst k;simp [ne.symm,B] <;> ring
    simp [Equiv.swap_apply_of_ne_of_ne a b,a,b]
 simp only [potential,Equiv.trans_apply,←sum_sub_distrib]
 calc _ = ∑k:Cell,((if k=i then A else 0)+(if k=j then B else 0)):=sum_congr rfl fun k _=>hs k
      _ = A+B:=by simp [sum_add_distrib]
      _ = _:=by dsimp [A,B];ring
theorem canonicalOriginalBoard (q:Board)(pins:Finset Cell):
 ∃q':Board, original q'=original q ∧ (∀i∈pins,q' i=q i) ∧
  ∀i j:Cell,i∉pins→j∉pins→alike i j→i<j→q' i<q' j:=by
 classical
 let S:Finset Board:=univ.filter fun p=>original p=original q ∧ ∀i∈pins,p i=q i
 have hq:q∈S:=by simp [S]
 obtain ⟨p,hp,best⟩:=S.exists_max_image potential ⟨q,hq⟩
 have hy:original p=original q ∧ ∀i∈pins,p i=q i:=(mem_filter.mp hp).2
 refine ⟨p,hy.1,hy.2,?_⟩
 intro i j hi hj same ltij
 by_contra bad
 have diff:i≠j:=ne_of_lt ltij
 have neq:p i≠p j:=fun e=>diff (p.injective e)
 have strict:p j<p i:=lt_of_le_of_ne (le_of_not_gt bad) (Ne.symm neq)
 let v:Board:=(Equiv.swap i j).trans p
 have hv:v∈S:=by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · exact (genuineScoreFixedByRelabeling (trueSwap same) p).trans hy.1
  · intro k hk
    have ni:k≠i:=fun e=>hi (e▸hk)
    have nj:k≠j:=fun e=>hj (e▸hk)
    simpa [v,Equiv.swap_apply_of_ne_of_ne ni nj] using hy.2 k hk
 have b:=best v hv
 have eq:=twoChairExchange diff p
 have pos1:(0:ℤ)<(j.val:ℤ)-(i.val:ℤ):=by
  have t:(↑i.val:ℤ)<↑j.val:=by exact_mod_cast (show i.val<j.val from ltij)
  omega
 have pos2:(0:ℤ)<((p i).val:ℤ)-((p j).val:ℤ):=by
  have t:(↑(p j).val:ℤ)<↑(p i).val:=by exact_mod_cast (show (p j).val<(p i).val from strict)
  omega
 have g:=mul_pos pos1 pos2
 change potential ((Equiv.swap i j).trans p)≤potential p at b
 omega
def representative (i:Cell):Cell:=
 if i.val∈([0,36,40,42,46,52,58,60]:List Nat) then 0
 else if i.val=48 then 6 else if i.val=63 then 31 else i
theorem trueNameEntry : ∀ i:Cell,∀j:Fin 32,
 (j.val+1∣i.val+1 ↔ j.val+1∣(representative i).val+1):=by decide +kernel
theorem packAlike {i j:Cell}(h:representative i=representative j):alike i j:=by
 intro d hd
 obtain ⟨lo,hi⟩:=mem_Icc.mp hd
 let k:Fin 32:=⟨d-1,by omega⟩
 have hk:k.val+1=d:=by dsimp [k];omega
 have ha:=trueNameEntry i k
 have hb:=trueNameEntry j k
 rw [hk,h] at ha
 rw [hk] at hb
 simpa [labels] using ha.trans hb.symm
theorem matchPreservingAtAllRealCornerPins (q:Board)(t:Cell):
 ∃p:Board,original p=original q ∧ p 59=q 59 ∧ p 29=q 29 ∧ p 47=q 47 ∧ p t=q t ∧
 (∀i j:Cell,i∉({59,29,47,t}:Finset Cell)→j∉({59,29,47,t}:Finset Cell)→
 representative i=representative j→i<j→p i<p j):=by
 let pins:Finset Cell:={59,29,47,t}
 obtain ⟨p,h,fix,order⟩:=canonicalOriginalBoard q pins
 refine ⟨p,h,fix 59 (by simp [pins]),fix 29 (by simp [pins]),fix 47 (by simp [pins]),fix t (by simp [pins]),?_⟩
 intro i j fi fj rep lt
 exact order i j fi fj (packAlike rep) lt
end Del8.TrueNames
namespace CanonicalRows
abbrev Cell := Del8.Cell
abbrev Board := Del8.Board
def pins : Finset Cell := {59,29,47,23}
def edges : List (Cell×Cell) := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
def hasRoom (s:Cell) : Bool := decide (s≠0 ∧ s≠63 ∧ s≠7 ∧ s≠56)
def slot (s:Cell) : ℕ := if s.val < 7 then s.val-1 else if s.val < 56 then s.val-2 else s.val-3
def low (i:Cell) : ℕ := match i.val with
 | 0 => 0
 | 36 => 1
 | 40 => 2
 | 42 => 3
 | 46 => 4
 | 52 => 5
 | 58 => 6
 | 60 => 7
 | 6 => 0
 | 48 => 1
 | 31 => 0
 | 63 => 1
 | _ => 0
def high (i:Cell) : ℕ := match i.val with
 | 0 => 52
 | 36 => 53
 | 40 => 54
 | 42 => 55
 | 46 => 56
 | 52 => 57
 | 58 => 58
 | 60 => 59
 | 6 => 58
 | 48 => 59
 | 31 => 58
 | 63 => 59
 | _ => 59
def valid (i s:Cell) : Bool :=
 if i=59 then decide (s=0) else if i=29 then decide (s=63) else if i=47 then decide (s=7) else if i=23 then decide (s=56) else hasRoom s && decide (low i ≤ slot s ∧ slot s ≤ high i)
theorem actualMasks : ∀ i s:Cell, (FirstChart.masks[i.val]!).testBit s.val=valid i s := by decide +kernel
theorem increasing : ∀ a b:Cell, hasRoom a=true → hasRoom b=true → a < b → slot a < slot b := by decide +kernel
theorem maxSlot : ∀a:Cell,hasRoom a=true→slot a ≤ 59 := by decide +kernel
theorem edgesGood : (edges.all fun p=>decide (p.1∉pins ∧ p.2∉pins ∧ Del8.TrueNames.representative p.1=Del8.TrueNames.representative p.2 ∧ p.1 < p.2))=true := by decide +kernel
theorem actualFit (q:Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (ord:∀e∈edges,q e.1 < q e.2) : ∀i:Cell,(FirstChart.masks[i.val]!).testBit (q i).val=true := by
  have room (i:Cell) (h:i∉pins) : hasRoom (q i)=true := by
    have H:i≠59∧i≠29∧i≠47∧i≠23 := by simpa [pins] using h
    exact decide_eq_true ⟨fun e=>H.1 (q.injective (e.trans h60.symm)),fun e=>H.2.1 (q.injective (e.trans h30.symm)),fun e=>H.2.2.1 (q.injective (e.trans h48.symm)),fun e=>H.2.2.2 (q.injective (e.trans h24.symm))⟩
  have edgeSlot (e:Cell×Cell)(he:e∈edges) : slot (q e.1) < slot (q e.2) := by
    obtain ⟨a,b,_,_⟩:=of_decide_eq_true (List.all_eq_true.mp edgesGood e he)
    exact increasing _ _ (room _ a) (room _ b) (ord _ he)
  have e0t36:slot (q 0) < slot (q 36):=edgeSlot (0,36) (by decide)
  have e36t40:slot (q 36) < slot (q 40):=edgeSlot (36,40) (by decide)
  have e40t42:slot (q 40) < slot (q 42):=edgeSlot (40,42) (by decide)
  have e42t46:slot (q 42) < slot (q 46):=edgeSlot (42,46) (by decide)
  have e46t52:slot (q 46) < slot (q 52):=edgeSlot (46,52) (by decide)
  have e52t58:slot (q 52) < slot (q 58):=edgeSlot (52,58) (by decide)
  have e58t60:slot (q 58) < slot (q 60):=edgeSlot (58,60) (by decide)
  have e6t48:slot (q 6) < slot (q 48):=edgeSlot (6,48) (by decide)
  have e31t63:slot (q 31) < slot (q 63):=edgeSlot (31,63) (by decide)
  have max60:slot (q 60) ≤ 59:=maxSlot _ (room _ (by decide))
  have max48:slot (q 48) ≤ 59:=maxSlot _ (room _ (by decide))
  have max63:slot (q 63) ≤ 59:=maxSlot _ (room _ (by decide))
  intro i
  rw [actualMasks]
  by_cases p59:i=59
  · subst i;rw [h60];decide
  by_cases p29:i=29
  · subst i;rw [h30];decide
  by_cases p47:i=47
  · subst i;rw [h48];decide
  by_cases p23:i=23
  · subst i;rw [h24];decide
  have ni:i∉pins:=by simp [pins,p59,p29,p47,p23]
  simp only [valid,if_neg p59,if_neg p29,if_neg p47,if_neg p23,room i ni,Bool.true_and,decide_eq_true_eq]
  by_cases g0:i=0
  · subst i;change 0 ≤ slot (q 0) ∧ slot (q 0) ≤ 52;omega
  by_cases g36:i=36
  · subst i;change 1 ≤ slot (q 36) ∧ slot (q 36) ≤ 53;omega
  by_cases g40:i=40
  · subst i;change 2 ≤ slot (q 40) ∧ slot (q 40) ≤ 54;omega
  by_cases g42:i=42
  · subst i;change 3 ≤ slot (q 42) ∧ slot (q 42) ≤ 55;omega
  by_cases g46:i=46
  · subst i;change 4 ≤ slot (q 46) ∧ slot (q 46) ≤ 56;omega
  by_cases g52:i=52
  · subst i;change 5 ≤ slot (q 52) ∧ slot (q 52) ≤ 57;omega
  by_cases g58:i=58
  · subst i;change 6 ≤ slot (q 58) ∧ slot (q 58) ≤ 58;omega
  by_cases g60:i=60
  · subst i;change 7 ≤ slot (q 60) ∧ slot (q 60) ≤ 59;omega
  by_cases g6:i=6
  · subst i;change 0 ≤ slot (q 6) ∧ slot (q 6) ≤ 58;omega
  by_cases g48:i=48
  · subst i;change 1 ≤ slot (q 48) ∧ slot (q 48) ≤ 59;omega
  by_cases g31:i=31
  · subst i;change 0 ≤ slot (q 31) ∧ slot (q 31) ≤ 58;omega
  by_cases g63:i=63
  · subst i;change 1 ≤ slot (q 63) ∧ slot (q 63) ≤ 59;omega
  have fallback : ∀j:Cell,j≠0→j≠36→j≠40→j≠42→j≠46→j≠52→j≠58→j≠60→j≠6→j≠48→j≠31→j≠63→low j=0 ∧ high j=59 := by decide +kernel
  obtain ⟨l,h⟩:=fallback i g0 g36 g40 g42 g46 g52 g58 g60 g6 g48 g31 g63
  rw [l,h];exact ⟨Nat.zero_le _,maxSlot _ (room i ni)⟩
end CanonicalRows
end
namespace PhysicalCoins
section
open CanonicalRows
open AllDonors Payroll
def actualDebit (i s:Del8.Cell) := salary i+rent s-Del8.prize 256 (gated raw) i s
theorem actualConditionalDebt (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:∀i:Del8.Cell,(FirstChart.masks[i.val]!).testBit (q i).val=true) (who:Del8.Cell) :
    1024*GridScore.original q + actualDebit who (q who) +
    (∑d∈Icc 1 32,premium d who (q who)) ≤ 140974052 := by
  have nonneg (i:Del8.Cell) : 0 ≤ actualDebit i (q i) := by
    have H:=truePrizesPaid i (q i) (fit i)
    change 0 ≤ salary i+rent (q i)-Del8.prize 256 (gated raw) i (q i)
    exact sub_nonneg.mpr H
  have indiv : actualDebit who (q who) ≤ ∑i,actualDebit i (q i) := by
    exact single_le_sum (fun i _=>nonneg i) (mem_univ who)
  have ss : (∑i,actualDebit i (q i)) = (∑i,salary i)+(∑s,rent s)-(∑i,Del8.prize 256 (gated raw) i (q i)) := by
    simp only [actualDebit,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp q rent]
  have pay:=Del8.exactPayroll q 256 (gated raw)
  have H:=sum_le_sum (s:=Icc 1 32) (allBills q h60 h30 h48 h24 who)
  rw [sum_add_distrib] at H
  have origin:=GridScore.genuineCenteredValueIsFourTimesAnInteger q
  change Del8.original q=4*GridScore.original q at origin
  have exacttotal:=total
  omega
end
end PhysicalCoins
namespace TheFirstPhysicalTwentyFourConfinement
section
open AllDonors Payroll FirstChart
open PhysicalCoins
open CoinDebt (rowDebt colDebt)
def rooms : Array ℕ := (SeatSets.read #[15,16,17,18,17,19,20,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,15,19,19,31,15,31,15,23,26,18,15,9,20,23,19,23,15,32,33,31,19,34,15,13,15,19,26,35])
def survives (i s:ℕ) : Bool := decide (owner[i]!+seat[s]! - ((rowCash[i]!)[s/8]!+(colCash[i]!)[s%8]!) + ((rowDebt[i]!)[s/8]!+(colDebt[i]!)[s%8]!) ≤ 53220)
def accounted (i s:ℕ):Bool:=decide ((rooms[i]!).testBit s=((masks[i]!).testBit s && survives i s))
def completeRow (i:ℕ) := (List.range 64).all (accounted i)
theorem block0 : (List.range 8).all (fun t=>completeRow (0+t))=true := by decide +kernel
theorem block1 : (List.range 8).all (fun t=>completeRow (8+t))=true := by decide +kernel
theorem block2 : (List.range 8).all (fun t=>completeRow (16+t))=true := by decide +kernel
theorem block3 : (List.range 8).all (fun t=>completeRow (24+t))=true := by decide +kernel
theorem block4 : (List.range 8).all (fun t=>completeRow (32+t))=true := by decide +kernel
theorem block5 : (List.range 8).all (fun t=>completeRow (40+t))=true := by decide +kernel
theorem block6 : (List.range 8).all (fun t=>completeRow (48+t))=true := by decide +kernel
theorem block7 : (List.range 8).all (fun t=>completeRow (56+t))=true := by decide +kernel
theorem table (i s:Del8.Cell) : (rooms[i.val]!).testBit s.val=((masks[i.val]!).testBit s.val && survives i.val s.val) := by
  have H (b:ℕ) (H:(List.range 8).all (fun t=>completeRow (b+t))=true)
      (lo : b ≤ i.val)(hi : i.val < b+8):completeRow i.val=true := by
    have := List.all_eq_true.mp H (i.val-b) (List.mem_range.mpr (by omega))
    simpa only [show b+(i.val-b)=i.val by omega] using this
  have good : completeRow i.val=true := by
    have cap:=i.isLt
    by_cases h0:i.val < 8
    · exact H 0 block0 (by omega) (by omega)
    by_cases h1:i.val < 16
    · exact H 8 block1 (by omega) (by omega)
    by_cases h2:i.val < 24
    · exact H 16 block2 (by omega) (by omega)
    by_cases h3:i.val < 32
    · exact H 24 block3 (by omega) (by omega)
    by_cases h4:i.val < 40
    · exact H 32 block4 (by omega) (by omega)
    by_cases h5:i.val < 48
    · exact H 40 block5 (by omega) (by omega)
    by_cases h6:i.val < 56
    · exact H 48 block6 (by omega) (by omega)
    exact H 56 block7 (by omega) (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp good s.val (List.mem_range.mpr s.isLt))
theorem allPrinted : ∀i:Fin 64,PhysicalCoins.claim i.val=true ∧ CoinDebt.claim i.val=true := by
  intro i
  fin_cases i
  · exact ⟨PhysicalCoins.c0,CoinDebt.c0⟩
  · exact ⟨PhysicalCoins.c1,CoinDebt.c1⟩
  · exact ⟨PhysicalCoins.c2,CoinDebt.c2⟩
  · exact ⟨PhysicalCoins.c3,CoinDebt.c3⟩
  · exact ⟨PhysicalCoins.c4,CoinDebt.c4⟩
  · exact ⟨PhysicalCoins.c5,CoinDebt.c5⟩
  · exact ⟨PhysicalCoins.c6,CoinDebt.c6⟩
  · exact ⟨PhysicalCoins.c7,CoinDebt.c7⟩
  · exact ⟨PhysicalCoins.c8,CoinDebt.c8⟩
  · exact ⟨PhysicalCoins.c9,CoinDebt.c9⟩
  · exact ⟨PhysicalCoins.c10,CoinDebt.c10⟩
  · exact ⟨PhysicalCoins.c11,CoinDebt.c11⟩
  · exact ⟨PhysicalCoins.c12,CoinDebt.c12⟩
  · exact ⟨PhysicalCoins.c13,CoinDebt.c13⟩
  · exact ⟨PhysicalCoins.c14,CoinDebt.c14⟩
  · exact ⟨PhysicalCoins.c15,CoinDebt.c15⟩
  · exact ⟨PhysicalCoins.c16,CoinDebt.c16⟩
  · exact ⟨PhysicalCoins.c17,CoinDebt.c17⟩
  · exact ⟨PhysicalCoins.c18,CoinDebt.c18⟩
  · exact ⟨PhysicalCoins.c19,CoinDebt.c19⟩
  · exact ⟨PhysicalCoins.c20,CoinDebt.c20⟩
  · exact ⟨PhysicalCoins.c21,CoinDebt.c21⟩
  · exact ⟨PhysicalCoins.c22,CoinDebt.c22⟩
  · exact ⟨PhysicalCoins.c23,CoinDebt.c23⟩
  · exact ⟨PhysicalCoins.c24,CoinDebt.c24⟩
  · exact ⟨PhysicalCoins.c25,CoinDebt.c25⟩
  · exact ⟨PhysicalCoins.c26,CoinDebt.c26⟩
  · exact ⟨PhysicalCoins.c27,CoinDebt.c27⟩
  · exact ⟨PhysicalCoins.c28,CoinDebt.c28⟩
  · exact ⟨PhysicalCoins.c29,CoinDebt.c29⟩
  · exact ⟨PhysicalCoins.c30,CoinDebt.c30⟩
  · exact ⟨PhysicalCoins.c31,CoinDebt.c31⟩
  · exact ⟨PhysicalCoins.c32,CoinDebt.c32⟩
  · exact ⟨PhysicalCoins.c33,CoinDebt.c33⟩
  · exact ⟨PhysicalCoins.c34,CoinDebt.c34⟩
  · exact ⟨PhysicalCoins.c35,CoinDebt.c35⟩
  · exact ⟨PhysicalCoins.c36,CoinDebt.c36⟩
  · exact ⟨PhysicalCoins.c37,CoinDebt.c37⟩
  · exact ⟨PhysicalCoins.c38,CoinDebt.c38⟩
  · exact ⟨PhysicalCoins.c39,CoinDebt.c39⟩
  · exact ⟨PhysicalCoins.c40,CoinDebt.c40⟩
  · exact ⟨PhysicalCoins.c41,CoinDebt.c41⟩
  · exact ⟨PhysicalCoins.c42,CoinDebt.c42⟩
  · exact ⟨PhysicalCoins.c43,CoinDebt.c43⟩
  · exact ⟨PhysicalCoins.c44,CoinDebt.c44⟩
  · exact ⟨PhysicalCoins.c45,CoinDebt.c45⟩
  · exact ⟨PhysicalCoins.c46,CoinDebt.c46⟩
  · exact ⟨PhysicalCoins.c47,CoinDebt.c47⟩
  · exact ⟨PhysicalCoins.c48,CoinDebt.c48⟩
  · exact ⟨PhysicalCoins.c49,CoinDebt.c49⟩
  · exact ⟨PhysicalCoins.c50,CoinDebt.c50⟩
  · exact ⟨PhysicalCoins.c51,CoinDebt.c51⟩
  · exact ⟨PhysicalCoins.c52,CoinDebt.c52⟩
  · exact ⟨PhysicalCoins.c53,CoinDebt.c53⟩
  · exact ⟨PhysicalCoins.c54,CoinDebt.c54⟩
  · exact ⟨PhysicalCoins.c55,CoinDebt.c55⟩
  · exact ⟨PhysicalCoins.c56,CoinDebt.c56⟩
  · exact ⟨PhysicalCoins.c57,CoinDebt.c57⟩
  · exact ⟨PhysicalCoins.c58,CoinDebt.c58⟩
  · exact ⟨PhysicalCoins.c59,CoinDebt.c59⟩
  · exact ⟨PhysicalCoins.c60,CoinDebt.c60⟩
  · exact ⟨PhysicalCoins.c61,CoinDebt.c61⟩
  · exact ⟨PhysicalCoins.c62,CoinDebt.c62⟩
  · exact ⟨PhysicalCoins.c63,CoinDebt.c63⟩
theorem firstCompleteConfinement (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:∀i:Del8.Cell,(masks[i.val]!).testBit (q i).val=true) (hi:137617 < GridScore.original q) :
    ∀i:Del8.Cell,(rooms[i.val]!).testBit (q i).val=true := by
  intro i
  let s:=q i
  have rx : s.val/8 < 8 := by have t:=s.isLt;omega
  have cy : s.val%8 < 8 := Nat.mod_lt _ (by decide)
  have xc : (⟨i.val%64,Nat.mod_lt _ (by decide : 0<64)⟩:Fin 64)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have uw (h:ℕ)(v:h < 8):=of_decide_eq_true (List.all_eq_true.mp (allPrinted i).1 h (List.mem_range.mpr v))
  have ud (h:ℕ)(v:h < 8):=of_decide_eq_true (List.all_eq_true.mp (allPrinted i).2 h (List.mem_range.mpr v))
  have xx:=(uw (s.val/8) rx).1
  have yy:=(uw (s.val%8) cy).2
  have dx:=(ud (s.val/8) rx).1
  have dy:=(ud (s.val%8) cy).2
  rw [xc] at xx yy dx dy
  have H:=actualConditionalDebt q h60 h30 h48 h24 fit i
  change 1024*GridScore.original q + actualDebit i s + (∑d∈Icc 1 32,premium d i s) ≤ 140974052 at H
  rw [actualDebit,trueAxes,truePremiumSum,xx,yy,dx,dy] at H
  change (rooms[i.val]!).testBit s.val=true
  rw [table,show (masks[i.val]!).testBit s.val=true from fit i,Bool.true_and]
  unfold survives
  apply decide_eq_true
  unfold salary rent at H
  omega
end
end TheFirstPhysicalTwentyFourConfinement
namespace Menus
section
abbrev Cell := Del8.Cell
abbrev Board := Del8.Board
def allowed (D:Array ℕ)(i s:Cell) : Prop := (D[i.val]!).testBit s.val=true
instance (D:Array ℕ)(i s:Cell) : Decidable (allowed D i s) := by unfold allowed;infer_instance
def fits (D:Array ℕ)(q:Board):Prop := ∀i,allowed D i (q i)
inductive Reason where
  | smaller
  | greater
  | occupied
  | forced
  deriving DecidableEq, Repr
structure Cut where
  owner : Cell
  seat : Cell
  witness : Cell
  why : Reason
  deriving DecidableEq, Repr
def valid (D:Array ℕ)(es:List (Cell×Cell))(e:Cut):Prop := match e.why with
 | .smaller => (e.owner,e.witness)∈es ∧ ∀t:Cell, allowed D e.witness t → t ≤ e.seat
 | .greater => (e.witness,e.owner)∈es ∧ ∀t:Cell, allowed D e.witness t → e.seat ≤ t
 | .occupied => e.witness ≠ e.owner ∧ ∀t:Cell, allowed D e.witness t → t=e.seat
 | .forced => e.witness ≠ e.seat ∧ ∀j:Cell, allowed D j e.witness → j=e.owner
instance (D:Array ℕ)(es:List (Cell×Cell))(e:Cut):Decidable (valid D es e) := by
  unfold valid
  cases e.why <;> infer_instance
theorem sound (q:Board)(D:Array ℕ)(es:List (Cell×Cell))(e:Cut)(v:valid D es e)
    (fit:fits D q)(ord:∀p∈es,q p.1 < q p.2) : q e.owner ≠ e.seat := by
  intro bad
  rcases e with ⟨i,s,k,w⟩
  change q i=s at bad
  cases w with
  | smaller =>
    obtain ⟨e,h⟩:=v
    have H:q i < q k:=ord (i,k) e
    have Z:q k ≤ s:=h (q k) (fit k)
    rw [bad] at H
    exact (not_lt_of_ge Z) H
  | greater =>
    obtain ⟨e,h⟩:=v
    have H:q k < q i:=ord (k,i) e
    have Z:s ≤ q k:=h (q k) (fit k)
    rw [bad] at H
    exact (not_lt_of_ge Z) H
  | occupied =>
    obtain ⟨different,h⟩:=v
    have K:q k=s:=h (q k) (fit k)
    exact different (q.injective (K.trans bad.symm))
  | forced =>
    obtain ⟨different,h⟩:=v
    obtain ⟨j,hj⟩:=q.surjective k
    have jk:allowed D j k:=by rw [←hj];exact fit j
    have ji:j=i:=h j jk
    exact different (hj.symm.trans ((congrArg q ji).trans bad))
def kills (L:List Cut)(i s:Cell):Bool:=L.any (fun e=>decide (e.owner=i ∧ e.seat=s))
theorem shorten (q:Board)(D E:Array ℕ)(es:List (Cell×Cell))(L:List Cut)
    (fit:fits D q)(ord:∀p∈es,q p.1 < q p.2)
    (correct:L.all (fun e=>decide (valid D es e))=true)
    (account:∀i s:Cell,allowed D i s → ¬allowed E i s → kills L i s=true) : fits E q := by
  intro i
  by_contra bad
  have K:=account i (q i) (fit i) bad
  obtain ⟨e,he,wit⟩:=List.any_eq_true.mp K
  obtain ⟨hi,hs⟩:=of_decide_eq_true wit
  have v:=of_decide_eq_true (List.all_eq_true.mp correct e he)
  exact sound q D es e v fit ord ((congrArg q hi).trans hs.symm)
end
end Menus
namespace FiniteBoardMaskProof
open Menus
def removed (i:Cell):List Cut→Nat
 | [] => 0
 | e::es => if e.owner=i then 2^e.seat.val ||| removed i es else removed i es
theorem trueBit (i s:Cell)(L:List Cut):(removed i L).testBit s.val = kills L i s := by
 induction L with
 | nil => simp [removed,kills]
 | cons e es ih =>
   by_cases who:e.owner=i
   · by_cases seat:e.seat=s
     · simp [removed,kills,who,seat,Nat.testBit_or,Nat.testBit_two_pow]
     · have diff : e.seat.val≠s.val := fun h=>seat (Fin.ext h)
       simp [removed,kills,who,seat,Nat.testBit_or,Nat.testBit_two_pow,diff,Ne.symm diff,ih]
       <;> rfl
   · simp [removed,kills,who,ih]
     <;> rfl
theorem isCovered (D E:Array Nat)(L:List Cut)
    (test:∀i:Cell,(D[i.val]! &&& (E[i.val]! ||| removed i L))=D[i.val]!)
    (i s:Cell)(old:allowed D i s)(no:¬allowed E i s):kills L i s=true:=by
 have oldBit : (D[i.val]!).testBit s.val = true := old
 have noBit : (E[i.val]!).testBit s.val = false := by
   cases h:(E[i.val]!).testBit s.val
   · rfl
   · exact (no h).elim
 have z:=congrArg (fun a:Nat=>a.testBit s.val) (test i)
 simpa only [Nat.testBit_and,Nat.testBit_or,oldBit,noBit,Bool.false_or,Bool.true_and,trueBit] using z
end FiniteBoardMaskProof
namespace RankCuts
section
open Menus
open CanonicalRows (edges)
abbrev menu0 := TheFirstPhysicalTwentyFourConfinement.rooms
def cuts0 : List Cut := [⟨0,44,36,.smaller⟩,⟨6,53,48,.smaller⟩,⟨36,19,0,.greater⟩,⟨36,44,40,.smaller⟩,⟨40,19,36,.greater⟩,⟨40,44,42,.smaller⟩,⟨42,19,40,.greater⟩,⟨42,44,46,.smaller⟩,⟨46,19,42,.greater⟩,⟨46,44,52,.smaller⟩,⟨48,10,6,.greater⟩,⟨52,19,46,.greater⟩,⟨52,44,58,.smaller⟩,⟨58,19,52,.greater⟩,⟨58,44,60,.smaller⟩,⟨60,19,58,.greater⟩]
def menu1 : Array ℕ := (SeatSets.read #[36,16,17,18,17,19,37,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,38,19,19,31,38,31,38,23,26,18,38,9,39,23,19,23,38,32,33,31,19,34,38,13,40,19,26,35])
theorem real0 : cuts0.all (fun e=>decide (valid menu0 edges e))=true := by decide +kernel
theorem covers0 : ∀i s:Cell,allowed menu0 i s → ¬allowed menu1 i s → kills cuts0 i s=true := FiniteBoardMaskProof.isCovered menu0 menu1 cuts0 (by decide +kernel)
theorem travel0 (q:Board)(fit:fits menu0 q)(ord:∀p∈edges,q p.1 < q p.2):fits menu1 q :=
  shorten q menu0 menu1 edges cuts0 fit ord real0 covers0
def cuts1 : List Cut := [⟨0,43,36,.smaller⟩,⟨36,43,40,.smaller⟩,⟨40,20,36,.greater⟩,⟨40,43,42,.smaller⟩,⟨42,20,40,.greater⟩,⟨42,43,46,.smaller⟩,⟨46,20,42,.greater⟩,⟨46,43,52,.smaller⟩,⟨52,20,46,.greater⟩,⟨52,43,58,.smaller⟩,⟨58,20,52,.greater⟩,⟨60,20,58,.greater⟩]
def menu2 : Array ℕ := (SeatSets.read #[41,16,17,18,17,19,37,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,42,19,19,31,43,31,43,23,26,18,43,9,39,23,19,23,43,32,33,31,19,34,44,13,45,19,26,35])
theorem real1 : cuts1.all (fun e=>decide (valid menu1 edges e))=true := by decide +kernel
theorem covers1 : ∀i s:Cell,allowed menu1 i s → ¬allowed menu2 i s → kills cuts1 i s=true := FiniteBoardMaskProof.isCovered menu1 menu2 cuts1 (by decide +kernel)
theorem travel1 (q:Board)(fit:fits menu1 q)(ord:∀p∈edges,q p.1 < q p.2):fits menu2 q :=
  shorten q menu1 menu2 edges cuts1 fit ord real1 covers1
def cuts2 : List Cut := [⟨0,37,36,.smaller⟩,⟨36,37,40,.smaller⟩,⟨40,37,42,.smaller⟩,⟨42,26,40,.greater⟩,⟨42,37,46,.smaller⟩,⟨46,26,42,.greater⟩,⟨46,37,52,.smaller⟩,⟨52,26,46,.greater⟩,⟨58,26,52,.greater⟩,⟨60,26,58,.greater⟩]
def menu3 : Array ℕ := (SeatSets.read #[46,16,17,18,17,19,37,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,47,19,19,31,48,31,49,23,26,18,49,9,39,23,19,23,50,32,33,31,19,34,51,13,52,19,26,35])
theorem real2 : cuts2.all (fun e=>decide (valid menu2 edges e))=true := by decide +kernel
theorem covers2 : ∀i s:Cell,allowed menu2 i s → ¬allowed menu3 i s → kills cuts2 i s=true := FiniteBoardMaskProof.isCovered menu2 menu3 cuts2 (by decide +kernel)
theorem travel2 (q:Board)(fit:fits menu2 q)(ord:∀p∈edges,q p.1 < q p.2):fits menu3 q :=
  shorten q menu2 menu3 edges cuts2 fit ord real2 covers2
def cuts3 : List Cut := [⟨0,36,36,.smaller⟩,⟨36,36,40,.smaller⟩,⟨40,36,42,.smaller⟩,⟨42,36,46,.smaller⟩,⟨46,27,42,.greater⟩,⟨52,27,46,.greater⟩,⟨58,27,52,.greater⟩,⟨60,27,58,.greater⟩]
def menu4 : Array ℕ := (SeatSets.read #[53,16,17,18,17,19,37,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,54,19,19,31,55,31,56,23,26,18,57,9,39,23,19,23,58,32,33,31,19,34,59,13,60,19,26,35])
theorem real3 : cuts3.all (fun e=>decide (valid menu3 edges e))=true := by decide +kernel
theorem covers3 : ∀i s:Cell,allowed menu3 i s → ¬allowed menu4 i s → kills cuts3 i s=true := FiniteBoardMaskProof.isCovered menu3 menu4 cuts3 (by decide +kernel)
theorem travel3 (q:Board)(fit:fits menu3 q)(ord:∀p∈edges,q p.1 < q p.2):fits menu4 q :=
  shorten q menu3 menu4 edges cuts3 fit ord real3 covers3
def cuts4 : List Cut := [⟨0,35,36,.smaller⟩,⟨36,35,40,.smaller⟩,⟨40,35,42,.smaller⟩,⟨52,28,46,.greater⟩,⟨58,28,52,.greater⟩,⟨60,28,58,.greater⟩]
def menu5 : Array ℕ := (SeatSets.read #[61,16,17,18,17,19,37,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,62,19,19,31,63,31,56,23,26,18,57,9,39,23,19,23,64,32,33,31,19,34,65,13,66,19,26,35])
theorem real4 : cuts4.all (fun e=>decide (valid menu4 edges e))=true := by decide +kernel
theorem covers4 : ∀i s:Cell,allowed menu4 i s → ¬allowed menu5 i s → kills cuts4 i s=true := FiniteBoardMaskProof.isCovered menu4 menu5 cuts4 (by decide +kernel)
theorem travel4 (q:Board)(fit:fits menu4 q)(ord:∀p∈edges,q p.1 < q p.2):fits menu5 q :=
  shorten q menu4 menu5 edges cuts4 fit ord real4 covers4
def cuts5 : List Cut := [⟨0,34,36,.smaller⟩,⟨36,34,40,.smaller⟩,⟨58,29,52,.greater⟩,⟨60,29,58,.greater⟩]
def menu6 : Array ℕ := (SeatSets.read #[67,16,17,18,17,19,37,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,68,19,19,31,63,31,56,23,26,18,57,9,39,23,19,23,64,32,33,31,19,34,69,13,70,19,26,35])
theorem real5 : cuts5.all (fun e=>decide (valid menu5 edges e))=true := by decide +kernel
theorem covers5 : ∀i s:Cell,allowed menu5 i s → ¬allowed menu6 i s → kills cuts5 i s=true := FiniteBoardMaskProof.isCovered menu5 menu6 cuts5 (by decide +kernel)
theorem travel5 (q:Board)(fit:fits menu5 q)(ord:∀p∈edges,q p.1 < q p.2):fits menu6 q :=
  shorten q menu5 menu6 edges cuts5 fit ord real5 covers5
def cuts6 : List Cut := [⟨0,29,36,.smaller⟩,⟨60,34,58,.greater⟩]
def menu7 : Array ℕ := (SeatSets.read #[71,16,17,18,17,19,37,19,19,21,17,22,17,23,23,24,17,25,20,26,23,21,17,3,19,21,27,26,20,4,18,28,19,29,21,30,68,19,19,31,63,31,56,23,26,18,57,9,39,23,19,23,64,32,33,31,19,34,69,13,72,19,26,35])
theorem real6 : cuts6.all (fun e=>decide (valid menu6 edges e))=true := by decide +kernel
theorem covers6 : ∀i s:Cell,allowed menu6 i s → ¬allowed menu7 i s → kills cuts6 i s=true := FiniteBoardMaskProof.isCovered menu6 menu7 cuts6 (by decide +kernel)
theorem travel6 (q:Board)(fit:fits menu6 q)(ord:∀p∈edges,q p.1 < q p.2):fits menu7 q :=
  shorten q menu6 menu7 edges cuts6 fit ord real6 covers6
theorem trueTwentyFourFirstRankedClosure (q:Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (hi:137617 < GridScore.original q) :
    ∃p:Board,GridScore.original p=GridScore.original q ∧ p 59=0 ∧ p 29=63 ∧ p 47=7 ∧ p 23=56 ∧
    (∀e∈edges,p e.1<p e.2) ∧ fits menu7 p := by
  obtain ⟨p,h,a,b,c,d,sort⟩:=Del8.TrueNames.matchPreservingAtAllRealCornerPins q 23
  have ord:∀e∈edges,p e.1 < p e.2 := by
    intro e he
    obtain ⟨left,right,rep,lt⟩:=of_decide_eq_true (List.all_eq_true.mp CanonicalRows.edgesGood e he)
    exact sort _ _ left right rep lt
  have ap:=a.trans h60
  have bp:=b.trans h30
  have cp:=c.trans h48
  have dp:=d.trans h24
  have fit:=CanonicalRows.actualFit p ap bp cp dp ord
  have A:=GridScore.genuineCenteredValueIsFourTimesAnInteger q
  have B:=GridScore.genuineCenteredValueIsFourTimesAnInteger p
  change Del8.original q=4*GridScore.original q at A
  change Del8.original p=4*GridScore.original p at B
  have E:GridScore.original p=GridScore.original q:=by omega
  have fit0:fits menu0 p:=TheFirstPhysicalTwentyFourConfinement.firstCompleteConfinement p ap bp cp dp fit (by omega)
  have fit1:fits menu1 p:=travel0 p fit0 ord
  have fit2:fits menu2 p:=travel1 p fit1 ord
  have fit3:fits menu3 p:=travel2 p fit2 ord
  have fit4:fits menu4 p:=travel3 p fit3 ord
  have fit5:fits menu5 p:=travel4 p fit4 ord
  have fit6:fits menu6 p:=travel5 p fit5 ord
  have fit7:fits menu7 p:=travel6 p fit6 ord
  exact ⟨p,E,ap,bp,cp,dp,ord,fit7⟩
end
end RankCuts
namespace TwoNamedReceivers
open Finset
theorem supportedPair (q:Del8.Board)(w:Del8.Wage)(d:ℕ)(a b:Del8.Cell)(sep:a≠b)
    (support:∀i,i∉({a,b}:Finset Del8.Cell)→w d i (q i)=0):
    (∑i,w d i (q i))=w d a (q a)+w d b (q b):=by
 have S : (∑i,w d i (q i)) = ∑i∈({a,b}:Finset Del8.Cell),w d i (q i) := by
   apply Eq.symm
   exact sum_subset (subset_univ _) (fun i _ h=>support i h)
 rw [S,sum_insert (by simpa only [mem_singleton] using sep),sum_singleton]
theorem joinedSquare(q:Del8.Board)(w:Del8.Wage)(d:ℕ)(a b:Del8.Cell)(ox oy K:ℤ)
    (sx:(∑i∈Del8.labels d,Del8.x (q i))=Del8.x (q a)+Del8.x (q b)+ox)
    (sy:(∑i∈Del8.labels d,Del8.y (q i))=Del8.y (q a)+Del8.y (q b)+oy)
    (paid:(∑i,w d i (q i))=w d a (q a)+w d b (q b))(rate:256*(d.totient:ℤ)=K):
    Del8.bank 256 w q d = K*((Del8.x (q a)+Del8.x (q b)+ox)^2+(Del8.y (q a)+Del8.y (q b)+oy)^2)+w d a (q a)+w d b (q b):=by
  simp only [Del8.bank,Del8.scatter,sx,sy,paid,←mul_assoc,rate,add_assoc]
end TwoNamedReceivers
namespace SecondIncome
section
open Payroll AllDonors PhysicalCoins
section
theorem trueExtraDebit (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:∀i:Del8.Cell,(FirstChart.masks[i.val]!).testBit (q i).val=true) (who:Del8.Cell)
    (k:ℕ)(hk:k∈Icc 1 32)(gain:ℤ)(improved:priceDemand k who (q who)+gain ≤ Del8.bank 256 (gated raw) q k) :
    1024*GridScore.original q + actualDebit who (q who) +
    (∑d∈Icc 1 32,premium d who (q who))+gain ≤ 140974052 := by
  have nonneg (i:Del8.Cell) : 0 ≤ actualDebit i (q i) := sub_nonneg.mpr (truePrizesPaid i (q i) (fit i))
  have indiv : actualDebit who (q who) ≤ ∑i,actualDebit i (q i) :=
    single_le_sum (fun i _=>nonneg i) (mem_univ who)
  have ss : (∑i,actualDebit i (q i)) = (∑i,salary i)+(∑s,rent s)-(∑i,Del8.prize 256 (gated raw) i (q i)) := by
    simp only [actualDebit,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp q rent]
  have pay:=Del8.exactPayroll q 256 (gated raw)
  have W (j:ℕ)(hj:j∈Icc 1 32) :
    base j+premium j who (q who)+(if j=k then gain else 0) ≤ Del8.bank 256 (gated raw) q j := by
    by_cases h : j=k
    · rw [if_pos h]
      subst j
      calc base k+premium k who (q who)+gain = priceDemand k who (q who)+gain := by unfold premium;ring
           _ ≤ _ := improved
    · simpa only [if_neg h,add_zero] using allBills q h60 h30 h48 h24 who j hj
  have H:=sum_le_sum (s:=Icc 1 32) W
  rw [sum_add_distrib,sum_add_distrib] at H
  have one : (∑j∈Icc 1 32,if j=k then gain else 0)=gain:=by simp [hk]
  rw [one] at H
  have origin:=GridScore.genuineCenteredValueIsFourTimesAnInteger q
  change Del8.original q=4*GridScore.original q at origin
  have exacttotal:=total
  omega
theorem trueSubset : ∀i s:Del8.Cell, Menus.allowed RankCuts.menu7 i s →
    (FirstChart.masks[i.val]!).testBit s.val=true := by decide +kernel
end
section
def bill12 (s t:Del8.Cell):ℤ := 1024*((Del8.x s+Del8.x t+(-7:ℤ))^2+(Del8.y s+Del8.y t+(-7:ℤ))^2)+Tariff12.wage 12 11 s+Tariff12.wage 12 35 t
theorem exactBill12 (q:Del8.Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56):
  Del8.bank 256 (gated raw) q 12 = bill12 (q 11) (q 35) := by
  rw [bank12]
  have L : Del8.labels 12=({11,23,35,47,59}:Finset Del8.Cell) := by decide +kernel
  have W : (range 2).image Tariff12.owner=({11,35}:Finset Del8.Cell) := by decide +kernel
  have remaining0 : (11:Del8.Cell)∉({23,35,47,59}:Finset Del8.Cell) := by decide
  have remaining1 : (23:Del8.Cell)∉({35,47,59}:Finset Del8.Cell) := by decide
  have remaining2 : (35:Del8.Cell)∉({47,59}:Finset Del8.Cell) := by decide
  have remaining3 : (47:Del8.Cell)∉({59}:Finset Del8.Cell) := by decide
  apply TwoNamedReceivers.joinedSquare
  · simp only [L, sum_insert remaining0, sum_insert remaining1, sum_insert remaining2, sum_insert remaining3, sum_singleton, h24, show Del8.x (56:Del8.Cell)=7 by decide, h48, show Del8.x (7:Del8.Cell)=(-7) by decide, h60, show Del8.x (0:Del8.Cell)=(-7) by decide]
    <;> abel
  · simp only [L, sum_insert remaining0, sum_insert remaining1, sum_insert remaining2, sum_insert remaining3, sum_singleton, h24, show Del8.y (56:Del8.Cell)=(-7) by decide, h48, show Del8.y (7:Del8.Cell)=7 by decide, h60, show Del8.y (0:Del8.Cell)=(-7) by decide]
    <;> abel
  · apply TwoNamedReceivers.supportedPair _ _ _ _ _ (by decide)
    intro i miss
    change (if 12=12 ∧ i∈(range 2).image Tariff12.owner then _ else 0) = 0
    rw [if_neg (fun h => miss (W ▸ h.2))]
  · decide +kernel
end
section
def bill27 (s t:Del8.Cell):ℤ := 4608*((Del8.x s+Del8.x t+(0:ℤ))^2+(Del8.y s+Del8.y t+(0:ℤ))^2)+Tariff27.wage 27 26 s+Tariff27.wage 27 53 t
theorem exactBill27 (q:Del8.Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56):
  Del8.bank 256 (gated raw) q 27 = bill27 (q 26) (q 53) := by
  rw [bank27]
  have L : Del8.labels 27=({26,53}:Finset Del8.Cell) := by decide +kernel
  have W : (range 2).image Tariff27.owner=({26,53}:Finset Del8.Cell) := by decide +kernel
  have remaining0 : (26:Del8.Cell)∉({53}:Finset Del8.Cell) := by decide
  apply TwoNamedReceivers.joinedSquare
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · apply TwoNamedReceivers.supportedPair _ _ _ _ _ (by decide)
    intro i miss
    change (if 27=27 ∧ i∈(range 2).image Tariff27.owner then _ else 0) = 0
    rw [if_neg (fun h => miss (W ▸ h.2))]
  · decide +kernel
end
section
def bill32 (s t:Del8.Cell):ℤ := 4096*((Del8.x s+Del8.x t+(0:ℤ))^2+(Del8.y s+Del8.y t+(0:ℤ))^2)+Tariff32.wage 32 31 s+Tariff32.wage 32 63 t
theorem exactBill32 (q:Del8.Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56):
  Del8.bank 256 (gated raw) q 32 = bill32 (q 31) (q 63) := by
  rw [bank32]
  have L : Del8.labels 32=({31,63}:Finset Del8.Cell) := by decide +kernel
  have W : (range 2).image Tariff32.owner=({31,63}:Finset Del8.Cell) := by decide +kernel
  have remaining0 : (31:Del8.Cell)∉({63}:Finset Del8.Cell) := by decide
  apply TwoNamedReceivers.joinedSquare
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · apply TwoNamedReceivers.supportedPair _ _ _ _ _ (by decide)
    intro i miss
    change (if 32=32 ∧ i∈(range 2).image Tariff32.owner then _ else 0) = 0
    rw [if_neg (fun h => miss (W ▸ h.2))]
  · decide +kernel
end
end
section
open Payroll AllDonors PhysicalCoins
open Menus (allowed fits)
open RankCuts (menu7)
section
theorem invoices12at31 : ∀other:Del8.Cell,allowed menu7 35 other →
     priceDemand 12 11 31+(24256:ℤ) ≤ bill12 31 other := by decide +kernel
theorem arithmetics12at31 : (53220:ℤ) < actualDebit 11 31 + (∑d∈Icc 1 32,premium d 11 31) + 24256 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects12at31 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 11 ≠ 31 := by
  intro bad
  have pay : priceDemand 12 11 (q 11)+(24256:ℤ) ≤ Del8.bank 256 (gated raw) q 12 := by
    rw [exactBill12 q h60 h30 h48 h24,bad]
    exact invoices12at31 (q 35) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 11 12 (by decide) 24256 pay
  rw [bad] at old
  have actual:=arithmetics12at31
  omega
end
section
theorem invoices12at39 : ∀other:Del8.Cell,allowed menu7 35 other →
     priceDemand 12 11 39+(24256:ℤ) ≤ bill12 39 other := by decide +kernel
theorem arithmetics12at39 : (53220:ℤ) < actualDebit 11 39 + (∑d∈Icc 1 32,premium d 11 39) + 24256 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects12at39 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 11 ≠ 39 := by
  intro bad
  have pay : priceDemand 12 11 (q 11)+(24256:ℤ) ≤ Del8.bank 256 (gated raw) q 12 := by
    rw [exactBill12 q h60 h30 h48 h24,bad]
    exact invoices12at39 (q 35) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 11 12 (by decide) 24256 pay
  rw [bad] at old
  have actual:=arithmetics12at39
  omega
end
section
theorem invoices12at54 : ∀other:Del8.Cell,allowed menu7 35 other →
     priceDemand 12 11 54+(17696:ℤ) ≤ bill12 54 other := by decide +kernel
theorem arithmetics12at54 : (53220:ℤ) < actualDebit 11 54 + (∑d∈Icc 1 32,premium d 11 54) + 17696 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects12at54 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 11 ≠ 54 := by
  intro bad
  have pay : priceDemand 12 11 (q 11)+(17696:ℤ) ≤ Del8.bank 256 (gated raw) q 12 := by
    rw [exactBill12 q h60 h30 h48 h24,bad]
    exact invoices12at54 (q 35) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 11 12 (by decide) 17696 pay
  rw [bad] at old
  have actual:=arithmetics12at54
  omega
end
section
theorem invoices12at59 : ∀other:Del8.Cell,allowed menu7 35 other →
     priceDemand 12 11 59+(23584:ℤ) ≤ bill12 59 other := by decide +kernel
theorem arithmetics12at59 : (53220:ℤ) < actualDebit 11 59 + (∑d∈Icc 1 32,premium d 11 59) + 23584 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects12at59 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 11 ≠ 59 := by
  intro bad
  have pay : priceDemand 12 11 (q 11)+(23584:ℤ) ≤ Del8.bank 256 (gated raw) q 12 := by
    rw [exactBill12 q h60 h30 h48 h24,bad]
    exact invoices12at59 (q 35) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 11 12 (by decide) 23584 pay
  rw [bad] at old
  have actual:=arithmetics12at59
  omega
end
section
theorem invoices12at60 : ∀other:Del8.Cell,allowed menu7 35 other →
     priceDemand 12 11 60+(23584:ℤ) ≤ bill12 60 other := by decide +kernel
theorem arithmetics12at60 : (53220:ℤ) < actualDebit 11 60 + (∑d∈Icc 1 32,premium d 11 60) + 23584 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects12at60 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 11 ≠ 60 := by
  intro bad
  have pay : priceDemand 12 11 (q 11)+(23584:ℤ) ≤ Del8.bank 256 (gated raw) q 12 := by
    rw [exactBill12 q h60 h30 h48 h24,bad]
    exact invoices12at60 (q 35) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 11 12 (by decide) 23584 pay
  rw [bad] at old
  have actual:=arithmetics12at60
  omega
end
section
theorem invoices27at4 : ∀other:Del8.Cell,allowed menu7 53 other →
     priceDemand 27 26 4+(41557:ℤ) ≤ bill27 4 other := by decide +kernel
theorem arithmetics27at4 : (53220:ℤ) < actualDebit 26 4 + (∑d∈Icc 1 32,premium d 26 4) + 41557 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects27at4 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 26 ≠ 4 := by
  intro bad
  have pay : priceDemand 27 26 (q 26)+(41557:ℤ) ≤ Del8.bank 256 (gated raw) q 27 := by
    rw [exactBill27 q h60 h30 h48 h24,bad]
    exact invoices27at4 (q 53) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 26 27 (by decide) 41557 pay
  rw [bad] at old
  have actual:=arithmetics27at4
  omega
end
section
theorem invoices32at32 : ∀other:Del8.Cell,allowed menu7 63 other →
     priceDemand 32 31 32+(29125:ℤ) ≤ bill32 32 other := by decide +kernel
theorem arithmetics32at32 : (53220:ℤ) < actualDebit 31 32 + (∑d∈Icc 1 32,premium d 31 32) + 29125 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects32at32 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 31 ≠ 32 := by
  intro bad
  have pay : priceDemand 32 31 (q 31)+(29125:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices32at32 (q 63) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 31 32 (by decide) 29125 pay
  rw [bad] at old
  have actual:=arithmetics32at32
  omega
end
section
theorem invoices32at39 : ∀other:Del8.Cell,allowed menu7 63 other →
     priceDemand 32 31 39+(29125:ℤ) ≤ bill32 39 other := by decide +kernel
theorem arithmetics32at39 : (53220:ℤ) < actualDebit 31 39 + (∑d∈Icc 1 32,premium d 31 39) + 29125 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects32at39 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 31 ≠ 39 := by
  intro bad
  have pay : priceDemand 32 31 (q 31)+(29125:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices32at39 (q 63) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 31 32 (by decide) 29125 pay
  rw [bad] at old
  have actual:=arithmetics32at39
  omega
end
section
theorem invoices54at40 : ∀other:Del8.Cell,allowed menu7 26 other →
     priceDemand 27 53 40+(36864:ℤ) ≤ bill27 other 40 := by decide +kernel
theorem arithmetics54at40 : (53220:ℤ) < actualDebit 53 40 + (∑d∈Icc 1 32,premium d 53 40) + 36864 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects54at40 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 53 ≠ 40 := by
  intro bad
  have pay : priceDemand 27 53 (q 53)+(36864:ℤ) ≤ Del8.bank 256 (gated raw) q 27 := by
    rw [exactBill27 q h60 h30 h48 h24,bad]
    exact invoices54at40 (q 26) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 53 27 (by decide) 36864 pay
  rw [bad] at old
  have actual:=arithmetics54at40
  omega
end
section
theorem invoices54at47 : ∀other:Del8.Cell,allowed menu7 26 other →
     priceDemand 27 53 47+(36864:ℤ) ≤ bill27 other 47 := by decide +kernel
theorem arithmetics54at47 : (53220:ℤ) < actualDebit 53 47 + (∑d∈Icc 1 32,premium d 53 47) + 36864 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects54at47 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 53 ≠ 47 := by
  intro bad
  have pay : priceDemand 27 53 (q 53)+(36864:ℤ) ≤ Del8.bank 256 (gated raw) q 27 := by
    rw [exactBill27 q h60 h30 h48 h24,bad]
    exact invoices54at47 (q 26) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 53 27 (by decide) 36864 pay
  rw [bad] at old
  have actual:=arithmetics54at47
  omega
end
section
theorem invoices64at3 : ∀other:Del8.Cell,allowed menu7 31 other →
     priceDemand 32 63 3+(36728:ℤ) ≤ bill32 other 3 := by decide +kernel
theorem arithmetics64at3 : (53220:ℤ) < actualDebit 63 3 + (∑d∈Icc 1 32,premium d 63 3) + 36728 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects64at3 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 63 ≠ 3 := by
  intro bad
  have pay : priceDemand 32 63 (q 63)+(36728:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices64at3 (q 31) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 63 32 (by decide) 36728 pay
  rw [bad] at old
  have actual:=arithmetics64at3
  omega
end
section
theorem invoices64at32 : ∀other:Del8.Cell,allowed menu7 31 other →
     priceDemand 32 63 32+(32768:ℤ) ≤ bill32 other 32 := by decide +kernel
theorem arithmetics64at32 : (53220:ℤ) < actualDebit 63 32 + (∑d∈Icc 1 32,premium d 63 32) + 32768 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects64at32 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 63 ≠ 32 := by
  intro bad
  have pay : priceDemand 32 63 (q 63)+(32768:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices64at32 (q 31) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 63 32 (by decide) 32768 pay
  rw [bad] at old
  have actual:=arithmetics64at32
  omega
end
section
theorem invoices64at39 : ∀other:Del8.Cell,allowed menu7 31 other →
     priceDemand 32 63 39+(32768:ℤ) ≤ bill32 other 39 := by decide +kernel
theorem arithmetics64at39 : (53220:ℤ) < actualDebit 63 39 + (∑d∈Icc 1 32,premium d 63 39) + 32768 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects64at39 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 63 ≠ 39 := by
  intro bad
  have pay : priceDemand 32 63 (q 63)+(32768:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices64at39 (q 31) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 63 32 (by decide) 32768 pay
  rw [bad] at old
  have actual:=arithmetics64at39
  omega
end
section
theorem invoices64at4 : ∀other:Del8.Cell,allowed menu7 31 other →
     priceDemand 32 63 4+(32768:ℤ) ≤ bill32 other 4 := by decide +kernel
theorem arithmetics64at4 : (53220:ℤ) < actualDebit 63 4 + (∑d∈Icc 1 32,premium d 63 4) + 32768 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects64at4 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 63 ≠ 4 := by
  intro bad
  have pay : priceDemand 32 63 (q 63)+(32768:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices64at4 (q 31) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 63 32 (by decide) 32768 pay
  rw [bad] at old
  have actual:=arithmetics64at4
  omega
end
section
theorem invoices64at59 : ∀other:Del8.Cell,allowed menu7 31 other →
     priceDemand 32 63 59+(36728:ℤ) ≤ bill32 other 59 := by decide +kernel
theorem arithmetics64at59 : (53220:ℤ) < actualDebit 63 59 + (∑d∈Icc 1 32,premium d 63 59) + 36728 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects64at59 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 63 ≠ 59 := by
  intro bad
  have pay : priceDemand 32 63 (q 63)+(36728:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices64at59 (q 31) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 63 32 (by decide) 36728 pay
  rw [bad] at old
  have actual:=arithmetics64at59
  omega
end
section
theorem invoices64at60 : ∀other:Del8.Cell,allowed menu7 31 other →
     priceDemand 32 63 60+(32768:ℤ) ≤ bill32 other 60 := by decide +kernel
theorem arithmetics64at60 : (53220:ℤ) < actualDebit 63 60 + (∑d∈Icc 1 32,premium d 63 60) + 32768 := by
  rw [actualDebit,trueAxes,truePremiumSum]
  decide +kernel
theorem rejects64at60 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits menu7 q)(high:137617 < GridScore.original q) : q 63 ≠ 60 := by
  intro bad
  have pay : priceDemand 32 63 (q 63)+(32768:ℤ) ≤ Del8.bank 256 (gated raw) q 32 := by
    rw [exactBill32 q h60 h30 h48 h24,bad]
    exact invoices64at60 (q 31) (fit _)
  have old:=trueExtraDebit q h60 h30 h48 h24 (fun i=>trueSubset i (q i) (fit i)) 63 32 (by decide) 32768 pay
  rw [bad] at old
  have actual:=arithmetics64at60
  omega
end
section
def next : Array ℕ := (SeatSets.read #[71,16,17,18,17,19,37,19,19,21,17,73,17,23,23,24,17,25,20,26,23,21,17,3,19,21,74,26,20,4,18,75,19,29,21,30,68,19,19,31,63,31,56,23,26,18,57,9,39,23,19,23,64,76,33,31,19,34,69,13,72,19,26,77])
def ban : List (Del8.Cell×Del8.Cell) := [(11,31),(11,39),(11,54),(11,59),(11,60),(26,4),(31,32),(31,39),(53,40),(53,47),(63,3),(63,4),(63,32),(63,39),(63,59),(63,60)]
theorem allChanges : ∀i s:Del8.Cell,allowed menu7 i s → ¬allowed next i s → (i,s)∈ban := by
 intro i p old bad
 by_contra miss
 exact bad ((ExactSeatDeletions.exact menu7 next ban (by decide +kernel) i p).2 ⟨old,miss⟩)
theorem secondFunctional (q:Del8.Board)(a:q 59=0)(b:q 29=63)(c:q 47=7)(d:q 23=56)(fit:fits menu7 q)
    (high:137617 < GridScore.original q) : fits next q := by
  have none : ∀e∈ban,q e.1≠e.2 := by
    intro e he
    simp only [ban,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rejects12at31 q a b c d fit high
    · exact rejects12at39 q a b c d fit high
    · exact rejects12at54 q a b c d fit high
    · exact rejects12at59 q a b c d fit high
    · exact rejects12at60 q a b c d fit high
    · exact rejects27at4 q a b c d fit high
    · exact rejects32at32 q a b c d fit high
    · exact rejects32at39 q a b c d fit high
    · exact rejects54at40 q a b c d fit high
    · exact rejects54at47 q a b c d fit high
    · exact rejects64at3 q a b c d fit high
    · exact rejects64at4 q a b c d fit high
    · exact rejects64at32 q a b c d fit high
    · exact rejects64at39 q a b c d fit high
    · exact rejects64at59 q a b c d fit high
    · exact rejects64at60 q a b c d fit high
  intro i
  by_contra no
  have bad:=allChanges i (q i) (fit i) no
  exact none (i,q i) bad rfl
theorem rawPinsAlone (q:Del8.Board)(a:q 59=0)(b:q 29=63)(c:q 47=7)(d:q 23=56)
    (high:137617 < GridScore.original q) :
    ∃p:Del8.Board,GridScore.original p=GridScore.original q ∧ p 59=0 ∧ p 29=63 ∧ p 47=7 ∧ p 23=56 ∧
    (∀e∈CanonicalRows.edges,p e.1 < p e.2) ∧ fits next p := by
  obtain ⟨p,h,ap,bp,cp,dp,ord,fit⟩:=RankCuts.trueTwentyFourFirstRankedClosure q a b c d high
  exact ⟨p,h,ap,bp,cp,dp,ord,secondFunctional p ap bp cp dp fit (by omega)⟩
end
end
end SecondIncome
namespace Ledgers
section
open Del8 (Cell Board Wage)
structure Slip where
 owners : Finset Cell
 atSeat : Cell→Cell
end
namespace Tile24
section
open Del8 (Cell Board Wage)
def corners : Finset Cell := {59,29,47,23}
def assigned : Cell→Cell := fun i=>if i=59 then 0 else if i=29 then 63 else if i=47 then 7 else 56
def anchors (d:ℕ) : Finset Cell := Del8.labels d ∩ corners
end
namespace DataRows
section
open Del8 (Cell Board Wage)
def wage (d:ℕ)(i s:Cell) : ℤ := match d,i.val with
 | 9,8 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,17 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,26 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,35 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,44 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,53 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,62 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 12,11 => ((#[-1736,-1240,-744,-248,248,744,1240,1736] : Array ℤ)[s.val / 8]!)+((#[-560,-400,-240,-80,80,240,400,560] : Array ℤ)[s.val % 8]!)
 | 12,35 => ((#[-1736,-1240,-744,-248,248,744,1240,1736] : Array ℤ)[s.val / 8]!)+((#[-560,-400,-240,-80,80,240,400,560] : Array ℤ)[s.val % 8]!)
 | 13,12 => ((#[-2745740,-2993548,-3005836,-3005836,-3005836,-3005836,-2993548,-2745740] : Array ℤ)[s.val / 8]!)+((#[0,12288,0,0,0,0,0,0] : Array ℤ)[s.val % 8]!)
 | 13,25 => ((#[0,0,29104,0,0,0,0,0] : Array ℤ)[s.val / 8]!)
 | 13,38 => ((#[16384,0,0,16384,0,0,0,0] : Array ℤ)[s.val / 8]!)
 | 13,51 => (3005836:ℤ)+((#[0,0,0,11856,0,0,0,0] : Array ℤ)[s.val % 8]!)
 | 14,13 => ((#[-3536674,-3538413,-3537601,-3539340,-3539340,-3533196,-3534935,-3536674] : Array ℤ)[s.val / 8]!)+((#[0,-927,-1050,-2666,-2666,246,123,0] : Array ℤ)[s.val % 8]!)
 | 14,27 => ((#[0,-1739,4405,4405,2666,3478,1739,0] : Array ℤ)[s.val / 8]!)+((#[804,681,3593,3593,3470,3347,1731,1608] : Array ℤ)[s.val % 8]!)
 | 14,41 => ((#[0,-1739,4405,286112,286112,5274,1739,0] : Array ℤ)[s.val / 8]!)+((#[-804,-927,1985,1985,1862,1739,123,0] : Array ℤ)[s.val % 8]!)
 | 14,55 => ((#[0,-1739,4405,10549,8810,5274,1739,0] : Array ℤ)[s.val / 8]!)+((#[-804,-927,5217,248322,5217,1739,123,0] : Array ℤ)[s.val % 8]!)
 | 15,14 => ((#[0,-8192,-15282,-23474,-23474,-12906,-4714,3478] : Array ℤ)[s.val / 8]!)+((#[-3676556,-3684748,-3692549,-3700741,-3699599,-3691407,-3683698,-3675506] : Array ℤ)[s.val % 8]!)
 | 15,44 => ((#[-3478,4714,15282,23474,23474,15282,8192,0] : Array ℤ)[s.val / 8]!)+((#[-1050,7954,14852,97229,97114,15994,8192,0] : Array ℤ)[s.val % 8]!)
 | 16,15 => ((#[75601,63931,35979,55574,55574,47814,67409,75601] : Array ℤ)[s.val / 8]!)+((#[-3825313,-3833670,-3853100,-3845340,-3845340,-3853100,-3832620,-3825313] : Array ℤ)[s.val % 8]!)
 | 16,31 => ((#[-75601,-56006,-47814,-28219,-20027,-27787,-8192,0] : Array ℤ)[s.val / 8]!)+((#[-4176283,-4184640,-4204070,-4196310,-4134735,-4223932,-4232289,-4251719] : Array ℤ)[s.val % 8]!)
 | 16,63 => ((#[-75601,-56006,-47814,-27787,29125,-27787,-8192,0] : Array ℤ)[s.val / 8]!)+((#[8077197,8068840,8049410,8057170,8048978,8029548,8021191,8001761] : Array ℤ)[s.val % 8]!)
 | 17,16 => ((#[256000,-4096,-4096,-4096,-4096,-4096,-4096,-4096] : Array ℤ)[s.val / 8]!)+((#[-3001740,-2989452,-3001740,-3001740,-3001740,-3001740,-2989452,-2741644] : Array ℤ)[s.val % 8]!)
 | 17,33 => ((#[57344,0,0,6144,6144,0,0,0] : Array ℤ)[s.val / 8]!)
 | 17,50 => ((#[0,0,0,16384,16384,0,0,0] : Array ℤ)[s.val / 8]!)+(2997644:ℤ)
 | 18,17 => ((#[-60556,-37014,-13824,21998,-1536,-13824,-37022,-60212] : Array ℤ)[s.val / 8]!)+((#[-4149322,-4073239,-4103163,-4042270,-4088685,-4103163,-4073001,-4150125] : Array ℤ)[s.val % 8]!)
 | 18,35 => ((#[0,23190,203831,370838,59020,46732,23534,0] : Array ℤ)[s.val / 8]!)+((#[-1386,22952,46962,69110,59250,202380,22386,0] : Array ℤ)[s.val % 8]!)
 | 18,53 => ((#[0,23198,46732,59020,59020,46732,23198,0] : Array ℤ)[s.val / 8]!)+((#[4089339,4113350,4137688,4149976,4149976,4137688,4113112,4090726] : Array ℤ)[s.val % 8]!)
 | 19,18 => ((#[206336,-4608,-4608,-4608,-4608,-4608,-4608,-4608] : Array ℤ)[s.val / 8]!)+((#[-2817932,-3028876,-3028876,-3028876,-3028876,-3028876,-3028876,-2817932] : Array ℤ)[s.val % 8]!)
 | 19,37 => ((#[4608,0,0,0,0,0,0,0] : Array ℤ)[s.val / 8]!)+((#[32768,0,0,0,0,0,0,0] : Array ℤ)[s.val % 8]!)
 | 19,56 => ((#[0,0,8192,0,0,0,0,0] : Array ℤ)[s.val / 8]!)+(3024268:ℤ)
 | 20,19 => ((#[-100352,-51200,-18432,0,-2048,-18432,-51200,-95947] : Array ℤ)[s.val / 8]!)+((#[-4238608,-4148321,-4156688,-4140304,-4083393,-4156688,-4147509,-4234203] : Array ℤ)[s.val % 8]!)
 | 20,39 => ((#[-3478,44747,77515,306284,93899,77515,44747,0] : Array ℤ)[s.val / 8]!)+((#[-4405,44747,167452,306284,93899,77515,45559,0] : Array ℤ)[s.val % 8]!)
 | 21,20 => ((#[-117082,-71583,-24170,406,406,-24170,-67930,-117082] : Array ℤ)[s.val / 8]!)+((#[-3821346,-3749532,-3719810,-3703858,-3703858,-3728434,-3772883,-3821346] : Array ℤ)[s.val % 8]!)
 | 21,41 => ((#[-3478,45499,92912,117488,117488,92912,43760,0] : Array ℤ)[s.val / 8]!)+((#[3700786,3749074,3797299,3821875,3821875,3797299,3748836,3704387] : Array ℤ)[s.val % 8]!)
 | 21,62 => ((#[-3478,43935,92912,117488,194879,92912,45674,0] : Array ℤ)[s.val / 8]!)+((#[-3601,44624,93486,118062,118062,93486,44862,0] : Array ℤ)[s.val % 8]!)
 | 22,21 => ((#[0,-10240,0,-10240,-10240,0,-10240,0] : Array ℤ)[s.val / 8]!)+((#[-3426700,-3436940,-3393932,-3436940,-3436940,-3426700,-3436507,-3426700] : Array ℤ)[s.val % 8]!)
 | 22,43 => ((#[0,10240,0,20048,10240,0,10240,0] : Array ℤ)[s.val / 8]!)+((#[0,9808,0,10240,10240,0,10240,0] : Array ℤ)[s.val % 8]!)
 | 23,22 => ((#[0,0,-22528,-30720,-30720,-22528,0,-22528] : Array ℤ)[s.val / 8]!)+((#[-2964876,-2936204,-2964876,-2973068,-2973068,-2964876,-2942348,-2964876] : Array ℤ)[s.val % 8]!)
 | 23,45 => ((#[22528,0,32768,30720,30720,32768,0,0] : Array ℤ)[s.val / 8]!)+((#[-53248,-75776,-43008,-45056,-45056,-53248,-75776,0] : Array ℤ)[s.val % 8]!)
 | 25,24 => ((#[0,-20480,-40960,-36864,-57344,-40960,-20480,0] : Array ℤ)[s.val / 8]!)+((#[-3220876,-3241356,-3261836,-3282316,-3282316,-3261836,-3241356,-3220876] : Array ℤ)[s.val % 8]!)
 | 25,49 => ((#[0,20480,40960,81488,36864,40960,64486,0] : Array ℤ)[s.val / 8]!)+((#[0,20480,40960,81488,81488,40960,20480,0] : Array ℤ)[s.val % 8]!)
 | 26,25 => ((#[-3450252,-3450252,-3450252,-3462540,-3462540,-3421147,-3462540,-3450252] : Array ℤ)[s.val / 8]!)+((#[0,-12288,28672,-12288,-12288,28672,-11238,0] : Array ℤ)[s.val % 8]!)
 | 26,51 => ((#[0,12906,0,24144,24144,0,0,0] : Array ℤ)[s.val / 8]!)+((#[0,11238,0,12288,12288,0,12288,0] : Array ℤ)[s.val % 8]!)
 | 27,26 => ((#[8943607,8925175,8906743,8851447,8854925,8910221,8928653,8947085] : Array ℤ)[s.val / 8]!)+((#[-12573795,-12592227,-12610659,-12614367,-12623922,-12605490,-12591751,-12573319] : Array ℤ)[s.val % 8]!)
 | 27,53 => ((#[-8947085,-8928653,-8873357,-8713487,-8851447,-8835935,-8925175,-8943607] : Array ℤ)[s.val / 8]!)+((#[-476,17956,31695,230349,230234,108154,18432,0] : Array ℤ)[s.val % 8]!)
 | 28,27 => ((#[-4352592,-4361402,-4349598,-4264014,-4262275,-4348671,-4361402,-4349114] : Array ℤ)[s.val / 8]!)+((#[0,-9499,-21787,-58651,-58889,4526,-9737,1862] : Array ℤ)[s.val % 8]!)
 | 28,55 => ((#[4349114,4361402,4504277,4336383,4337310,4349598,4361402,4352592] : Array ℤ)[s.val / 8]!)+((#[-1862,9737,46601,58889,58651,46363,9499,0] : Array ℤ)[s.val % 8]!)
 | 29,28 => ((#[0,2048,-26624,-55296,-55296,-26624,2048,0] : Array ℤ)[s.val / 8]!)+((#[-2993548,-2991500,-3016076,-3048844,-3048844,-3020172,-2991500,-2993548] : Array ℤ)[s.val % 8]!)
 | 29,57 => ((#[0,-2048,32768,55296,55296,26624,-2048,0] : Array ℤ)[s.val / 8]!)+((#[0,-2048,26624,55296,55296,26624,-2048,0] : Array ℤ)[s.val % 8]!)
 | 31,30 => ((#[0,-30720,-53248,-83968,-83968,-53248,-30720,-8192] : Array ℤ)[s.val / 8]!)+((#[-2958732,-2989452,-3011980,-3042700,-3042700,-3007884,-2989452,-2966924] : Array ℤ)[s.val % 8]!)
 | 31,61 => ((#[8192,30720,53248,83968,83968,53248,30720,0] : Array ℤ)[s.val / 8]!)+((#[8192,30720,53248,83968,83968,53248,30720,0] : Array ℤ)[s.val % 8]!)
 | 32,31 => ((#[0,-16384,-28538,-44922,16971,-48565,-60720,-75118] : Array ℤ)[s.val / 8]!)+((#[0,12495,26553,10169,30513,46897,60956,75436] : Array ℤ)[s.val % 8]!)
 | 32,63 => ((#[75118,60720,48565,32181,44922,28538,16384,0] : Array ℤ)[s.val / 8]!)+((#[-75436,-60956,-46897,-26553,-10169,-26553,-12495,0] : Array ℤ)[s.val % 8]!)
 | _,_ => 0
def owners (d:ℕ) : List Cell := match d with
 | 10 => [9,19,39,49]
 | 12 => [11,35]
 | 13 => [12,25,38,51]
 | 14 => [13,27,41,55]
 | 15 => [14,44]
 | 16 => [15,31,63]
 | 17 => [16,33,50]
 | 18 => [17,35,53]
 | 19 => [18,37,56]
 | 20 => [19,39]
 | 21 => [20,41,62]
 | 22 => [21,43]
 | 23 => [22,45]
 | 25 => [24,49]
 | 26 => [25,51]
 | 27 => [26,53]
 | 28 => [27,55]
 | 29 => [28,57]
 | 31 => [30,61]
 | 32 => [31,63]
 | _ => []
def rx (d:ℕ) : ℤ := match d with
 | 12 | 16 | 20 => -7
 | _ => 0
end
namespace TwoNeighbors
section
open Del8 (Cell Board)
def energy (r sl off z:ℤ):ℤ:=r*z^2-sl*(z-off)
end
end TwoNeighbors
namespace LongParity
section
open Del8 (Cell Board)
end
end LongParity
namespace LongBoundary
section
open Del8 (Cell Board)
open TwoNeighbors (energy)
def slope (d:ℕ) : ℤ := if d=9 then -57 else 0
def anchor (d:ℕ)(v:Cell→ℤ) : ℤ := ∑i∈anchors d,v (assigned i)
def rt (d:ℕ):ℤ := 256*(d.totient:ℤ)
end
end LongBoundary
section
open Del8 (Cell Board)
end
namespace PhysicalPayroll
section
open Del8 (Cell Board Wage)
open Payroll (memberDivs allMass)
end
section
open Del8 (Cell Board)
def ownersCentre : Array Int := #[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5143271,32768,414720,449536,2036609,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535]
def ownersLevel8 (seat:Nat) : Int := ownersCentre[seat]!
def ownersLevel2 (seat:Nat) : Int := match seat with
 | 35 => 2285469
 | _ => ownersLevel8 seat
def ownersLevel1 (seat:Nat) : Int := match seat with
 | 39 => 2040999
 | _ => ownersLevel2 seat
def ownersLevel3 (seat:Nat) : Int := match seat with
 | 35 => 5141489
 | _ => ownersLevel2 seat
def ownersLevel6 (seat:Nat) : Int := match seat with
 | 35 => 5143727
 | _ => ownersLevel2 seat
def ownersLevel12 (seat:Nat) : Int := match seat with
 | 13 => -2846489
 | 14 => -2850029
 | 41 => 8899143
 | 53 => -7058
 | 62 => 4545081
 | _ => ownersLevel8 seat
def ownersLevel4 (seat:Nat) : Int := match seat with
 | 27 => -4290
 | 39 => 4884775
 | 41 => 8902227
 | 44 => 4318073
 | 53 => -7514
 | 55 => 9321252
 | 62 => 4549443
 | _ => ownersLevel3 seat
def ownersLevel5 (seat:Nat) : Int := match seat with
 | 13 => -2846489
 | 27 => 5346
 | 39 => 4894411
 | _ => ownersLevel4 seat
def ownersLevel7 (seat:Nat) : Int := match seat with
 | 13 => -1304072
 | 26 => -1312089
 | 35 => 5143727
 | 41 => 8899561
 | 53 => -5276
 | 62 => 4552935
 | _ => ownersLevel4 seat
def ownersLevel9 (seat:Nat) : Int := match seat with
 | 11 => 1189892
 | 14 => -2851027
 | 15 => -2854687
 | 17 => -2854690
 | 19 => -2854687
 | 26 => -2851028
 | 27 => -2852418
 | 31 => -2858266
 | 39 => 2036647
 | 41 => 8900915
 | 43 => 1011900
 | 44 => 1469945
 | 49 => 1201340
 | 51 => 4047432
 | 53 => -9638
 | 55 => 6473124
 | 62 => 4547661
 | 63 => 9395573
 | _ => ownersLevel8 seat
def ownersLevel10 (seat:Nat) : Int := match seat with
 | 8 => 397483
 | 11 => 1193553
 | 13 => -1312140
 | 15 => -1309621
 | 17 => -2851029
 | 19 => -2851026
 | 27 => -2848757
 | 31 => -2854605
 | 39 => 2040308
 | 41 => 8907073
 | 43 => 1015561
 | 44 => 1473606
 | 49 => 1205001
 | 51 => 4051093
 | 55 => 6476785
 | 63 => 9399234
 | _ => ownersLevel9 seat
def ownersLevel11 (seat:Nat) : Int := match seat with
 | 27 => -2166
 | 39 => 4886899
 | 44 => 4320197
 | 55 => 9323376
 | _ => ownersLevel10 seat
def ownersLevel0 (seat:Nat) : Int := match seat with
 | 11 => 1194392
 | 13 => -2846648
 | 14 => -2850188
 | 15 => -2850187
 | 17 => -2849688
 | 19 => -2850187
 | 25 => -2846648
 | 26 => -2850187
 | 27 => -2847918
 | 31 => -2853766
 | 35 => 2290007
 | 39 => 2045963
 | 41 => 6053809
 | 43 => 1016400
 | 44 => 1474445
 | 49 => 1205840
 | 51 => 4051932
 | 53 => -2853266
 | 55 => 6477624
 | 62 => 1701453
 | 63 => 9400073
 | _ => ownersLevel1 seat
def ownersPay (round seat:Nat) : Int := match round with
 | 0 => ownersLevel0 seat
 | 1 => ownersLevel1 seat
 | 2 => ownersLevel2 seat
 | 3 => ownersLevel2 seat
 | 4 => ownersLevel3 seat
 | 5 => ownersLevel4 seat
 | 6 => ownersLevel5 seat
 | 7 => ownersLevel5 seat
 | 8 => ownersLevel6 seat
 | 9 => ownersLevel7 seat
 | 10 => ownersLevel8 seat
 | 11 => ownersLevel9 seat
 | 12 => ownersLevel10 seat
 | 13 => ownersLevel11 seat
 | 14 => ownersLevel8 seat
 | 15 => ownersLevel12 seat
 | _ => 0
def seatsCentre : Array Int := #[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,2858258,0,0,1928042,1538048,1538048,1928042,2857802,0]
def seatsLevel7 (seat:Nat) : Int := seatsCentre[seat]!
def seatsLevel1 (seat:Nat) : Int := match seat with
 | 57 => 2857802
 | _ => seatsLevel7 seat
def seatsLevel2 (seat:Nat) : Int := match seat with
 | 15 => 0
 | _ => seatsLevel1 seat
def seatsLevel5 (seat:Nat) : Int := match seat with
 | 55 => 0
 | _ => seatsLevel1 seat
def seatsLevel11 (seat:Nat) : Int := match seat with
 | 62 => 0
 | _ => seatsLevel1 seat
def seatsLevel12 (seat:Nat) : Int := match seat with
 | 1 => 0
 | 6 => 0
 | 14 => 1538939
 | 54 => 1542417
 | 57 => 7930
 | _ => seatsLevel11 seat
def seatsLevel3 (seat:Nat) : Int := match seat with
 | 1 => 0
 | 6 => 2580
 | 8 => 0
 | 48 => 0
 | 55 => 5302
 | 57 => 9636
 | 62 => 9636
 | _ => seatsLevel2 seat
def seatsLevel4 (seat:Nat) : Int := match seat with
 | 14 => 1538939
 | 57 => 0
 | 62 => 0
 | _ => seatsLevel3 seat
def seatsLevel6 (seat:Nat) : Int := match seat with
 | 14 => 0
 | 54 => 0
 | 55 => 0
 | _ => seatsLevel3 seat
def seatsLevel10 (seat:Nat) : Int := match seat with
 | 2 => 1924343
 | 5 => 1924343
 | 6 => 0
 | 9 => 0
 | 15 => 5730
 | 16 => 1924343
 | 23 => 1924343
 | 40 => 1924343
 | 47 => 1924343
 | 48 => 2238
 | 49 => 0
 | 54 => 1543415
 | 55 => 7968
 | 58 => 1924343
 | 61 => 1924343
 | _ => seatsLevel4 seat
def seatsLevel9 (seat:Nat) : Int := match seat with
 | 8 => 2846591
 | 15 => 2852321
 | 48 => 2848829
 | 55 => 2854559
 | _ => seatsLevel10 seat
def seatsLevel8 (seat:Nat) : Int := match seat with
 | 2 => 1928004
 | 5 => 1928004
 | 8 => 2850252
 | 9 => 1538048
 | 15 => 2855982
 | 16 => 1928004
 | 23 => 1928004
 | 40 => 1928004
 | 47 => 1928004
 | 48 => 2852490
 | 49 => 1545066
 | 55 => 2858220
 | 58 => 1928004
 | 61 => 1928004
 | 62 => 6158
 | _ => seatsLevel9 seat
def seatsLevel0 (seat:Nat) : Int := match seat with
 | 1 => 2844970
 | 2 => 1923504
 | 5 => 1923504
 | 6 => 2846208
 | 8 => 2845752
 | 14 => 1539098
 | 15 => 2851482
 | 16 => 1923504
 | 23 => 1923504
 | 40 => 1923504
 | 47 => 1923504
 | 48 => 2847990
 | 49 => 1541526
 | 54 => 1542576
 | 55 => 2853720
 | 57 => 2853264
 | 58 => 1923504
 | 61 => 1923504
 | 62 => 2853264
 | _ => seatsLevel1 seat
def seatsPay (round seat:Nat) : Int := match round with
 | 0 => seatsLevel0 seat
 | 1 => seatsLevel1 seat
 | 2 => seatsLevel1 seat
 | 3 => seatsLevel1 seat
 | 4 => seatsLevel2 seat
 | 5 => seatsLevel3 seat
 | 6 => seatsLevel4 seat
 | 7 => seatsLevel4 seat
 | 8 => seatsLevel5 seat
 | 9 => seatsLevel6 seat
 | 10 => seatsLevel7 seat
 | 11 => seatsLevel8 seat
 | 12 => seatsLevel9 seat
 | 13 => seatsLevel10 seat
 | 14 => seatsLevel11 seat
 | 15 => seatsLevel12 seat
 | _ => 0
def a (j:ℕ)(i:Cell):ℤ := ownersPay j i.val
def r (j:ℕ)(s:Cell):ℤ := seatsPay j s.val
end
end PhysicalPayroll
namespace OriginalFinitePage
section
open Del8 (Cell Board)
open LongBoundary (anchor rt slope)
end
end OriginalFinitePage
namespace SeatScreen
section
open Del8 (Cell Board)
abbrev Pair := Cell×Cell
def physical (T:List Pair) (q:Board):Prop := ∀e∈T,q e.1=e.2
end
end SeatScreen
namespace Seats
section
open Del8 (Cell Board)
structure Row where
  seat : Cell
  x : ℤ
  y : ℤ
  net : ℤ
  bonus : ℤ
deriving DecidableEq, Repr, Inhabited
def premium (L:List Row) : ℤ := L.foldr (fun r z=>max r.bonus z) 0
end
end Seats
end DataRows
end Tile24
end Ledgers
namespace JointOwner
section
open SecondIncome Payroll AllDonors PhysicalCoins
open Menus (allowed fits)
def row12 : Array ℤ := #[0,0,0,0,0,160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,496,0,0,0,0,0,0,33440,0,0,0,0,0,0,0,0,0,0,23584,0,0,32096,0,0]
def col12 : Array ℤ := #[0,0,0,0,0,0,160,0,0,0,0,0,0,0,0,8032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,496,0,0,0,0,0,0,34096,0,7696,0,0,0,0,32752,0]
def extra12 (i s:Del8.Cell):ℤ := if i=11 then row12[s.val]! else if i=35 then col12[s.val]! else (31616:ℤ)
def actualRows12 : List Del8.Cell := [5,23,40,47,58,61]
def actualCols12 : List Del8.Cell := [6,15,48,55,57,62]
theorem coverRows12 : ∀u:Del8.Cell,allowed SecondIncome.next 11 u → u∈actualRows12 := by decide +kernel
theorem coverCols12 : ∀v:Del8.Cell,allowed SecondIncome.next 35 v → v∈actualCols12 := by decide +kernel
theorem realPairTariffs12 : actualRows12.all (fun u => actualCols12.all (fun v => decide (u≠v → priceDemand 12 11 u+row12[u.val]! ≤ bill12 u v ∧ priceDemand 12 35 v+col12[v.val]! ≤ bill12 u v ∧ base 12+(31616:ℤ) ≤ bill12 u v))) = true := by decide +kernel
theorem finiteBill12 : ∀u v:Del8.Cell,allowed SecondIncome.next 11 u → allowed SecondIncome.next 35 v → u≠v →
    priceDemand 12 11 u+row12[u.val]! ≤ bill12 u v ∧ priceDemand 12 35 v+col12[v.val]! ≤ bill12 u v ∧ base 12+(31616:ℤ) ≤ bill12 u v := by
  intro u v hu hv different
  have B := List.all_eq_true.mp (List.all_eq_true.mp realPairTariffs12 u (coverRows12 u hu)) v (coverCols12 v hv)
  exact (of_decide_eq_true B) different
theorem fullBill12 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits SecondIncome.next q)(who:Del8.Cell) :
    priceDemand 12 who (q who)+extra12 who (q who) ≤ Del8.bank 256 (gated raw) q 12 := by
  rw [exactBill12 q h60 h30 h48 h24]
  have sep : q 11 ≠ q 35 := fun h => (by decide : (11:Del8.Cell)≠35) (q.injective h)
  obtain ⟨A,B,C⟩:=finiteBill12 (q 11) (q 35) (fit _) (fit _) sep
  by_cases ha:who=11
  · subst who;simpa only [extra12,if_pos rfl,if_true] using A
  by_cases hb:who=35
  · subst who;simpa only [extra12,if_neg ha,if_pos rfl,if_true] using B
  have owners : (range 2).image Tariff12.owner=({11,35}:Finset Del8.Cell):=by decide +kernel
  have notIn : who∉(range 2).image Tariff12.owner := by simpa [owners,Finset.mem_insert,ha,hb]
  simpa only [extra12,if_neg ha,if_neg hb,priceDemand,Tariff12.demand,if_neg notIn,base] using C
end
end JointOwner
namespace SecondIncome
section
open Payroll AllDonors PhysicalCoins
def bill20 (s t:Del8.Cell):ℤ := 2048*((Del8.x s+Del8.x t+(-7:ℤ))^2+(Del8.y s+Del8.y t+(-7:ℤ))^2)+Tariff20.wage 20 19 s+Tariff20.wage 20 39 t
theorem exactBill20 (q:Del8.Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56):
  Del8.bank 256 (gated raw) q 20 = bill20 (q 19) (q 39) := by
  rw [bank20]
  have L : Del8.labels 20=({19,39,59}:Finset Del8.Cell) := by decide +kernel
  have W : (range 2).image Tariff20.owner=({19,39}:Finset Del8.Cell) := by decide +kernel
  have remaining0 : (19:Del8.Cell)∉({39,59}:Finset Del8.Cell) := by decide
  have remaining1 : (39:Del8.Cell)∉({59}:Finset Del8.Cell) := by decide
  apply TwoNamedReceivers.joinedSquare
  · simp only [L, sum_insert remaining0, sum_insert remaining1, sum_singleton, h60, show Del8.x (0:Del8.Cell)=(-7) by decide]
    <;> abel
  · simp only [L, sum_insert remaining0, sum_insert remaining1, sum_singleton, h60, show Del8.y (0:Del8.Cell)=(-7) by decide]
    <;> abel
  · apply TwoNamedReceivers.supportedPair _ _ _ _ _ (by decide)
    intro i miss
    change (if 20=20 ∧ i∈(range 2).image Tariff20.owner then _ else 0) = 0
    rw [if_neg (fun h => miss (W ▸ h.2))]
  · decide +kernel
end
end SecondIncome
namespace JointOwner
section
open SecondIncome Payroll AllDonors PhysicalCoins
open Menus (allowed fits)
def row20 : Array ℤ := #[0,94711,78327,0,0,29175,12791,0,93899,0,0,0,0,0,0,0,77515,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28363,0,0,0,0,0,0,0,11979,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def col20 : Array ℤ := #[0,110283,0,0,0,0,28363,0,93899,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11979,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def extra20 (i s:Del8.Cell):ℤ := if i=19 then row20[s.val]! else if i=39 then col20[s.val]! else (0:ℤ)
def actualRows20 : List Del8.Cell := [1,2,5,6,8,15,16,23,40,47,48,55,57,58,61,62]
def actualCols20 : List Del8.Cell := [1,6,8,15,48,55,57,62]
theorem coverRows20 : ∀u:Del8.Cell,allowed SecondIncome.next 19 u → u∈actualRows20 := by decide +kernel
theorem coverCols20 : ∀v:Del8.Cell,allowed SecondIncome.next 39 v → v∈actualCols20 := by decide +kernel
theorem realPairTariffs20 : actualRows20.all (fun u => actualCols20.all (fun v => decide (u≠v → priceDemand 20 19 u+row20[u.val]! ≤ bill20 u v ∧ priceDemand 20 39 v+col20[v.val]! ≤ bill20 u v ∧ base 20+(0:ℤ) ≤ bill20 u v))) = true := by decide +kernel
theorem finiteBill20 : ∀u v:Del8.Cell,allowed SecondIncome.next 19 u → allowed SecondIncome.next 39 v → u≠v →
    priceDemand 20 19 u+row20[u.val]! ≤ bill20 u v ∧ priceDemand 20 39 v+col20[v.val]! ≤ bill20 u v ∧ base 20+(0:ℤ) ≤ bill20 u v := by
  intro u v hu hv different
  have B := List.all_eq_true.mp (List.all_eq_true.mp realPairTariffs20 u (coverRows20 u hu)) v (coverCols20 v hv)
  exact (of_decide_eq_true B) different
theorem fullBill20 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits SecondIncome.next q)(who:Del8.Cell) :
    priceDemand 20 who (q who)+extra20 who (q who) ≤ Del8.bank 256 (gated raw) q 20 := by
  rw [exactBill20 q h60 h30 h48 h24]
  have sep : q 19 ≠ q 39 := fun h => (by decide : (19:Del8.Cell)≠39) (q.injective h)
  obtain ⟨A,B,C⟩:=finiteBill20 (q 19) (q 39) (fit _) (fit _) sep
  by_cases ha:who=19
  · subst who;simpa only [extra20,if_pos rfl,if_true] using A
  by_cases hb:who=39
  · subst who;simpa only [extra20,if_neg ha,if_pos rfl,if_true] using B
  have owners : (range 2).image Tariff20.owner=({19,39}:Finset Del8.Cell):=by decide +kernel
  have notIn : who∉(range 2).image Tariff20.owner := by simpa [owners,Finset.mem_insert,ha,hb]
  simpa only [extra20,if_neg ha,if_neg hb,priceDemand,Tariff20.demand,if_neg notIn,base] using C
end
end JointOwner
namespace SecondIncome
section
open Payroll AllDonors PhysicalCoins
def bill25 (s t:Del8.Cell):ℤ := 5120*((Del8.x s+Del8.x t+(0:ℤ))^2+(Del8.y s+Del8.y t+(0:ℤ))^2)+Tariff25.wage 25 24 s+Tariff25.wage 25 49 t
theorem exactBill25 (q:Del8.Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56):
  Del8.bank 256 (gated raw) q 25 = bill25 (q 24) (q 49) := by
  rw [bank25]
  have L : Del8.labels 25=({24,49}:Finset Del8.Cell) := by decide +kernel
  have W : (range 2).image Tariff25.owner=({24,49}:Finset Del8.Cell) := by decide +kernel
  have remaining0 : (24:Del8.Cell)∉({49}:Finset Del8.Cell) := by decide
  apply TwoNamedReceivers.joinedSquare
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · apply TwoNamedReceivers.supportedPair _ _ _ _ _ (by decide)
    intro i miss
    change (if 25=25 ∧ i∈(range 2).image Tariff25.owner then _ else 0) = 0
    rw [if_neg (fun h => miss (W ▸ h.2))]
  · decide +kernel
end
end SecondIncome
namespace JointOwner
section
open SecondIncome Payroll AllDonors PhysicalCoins
open Menus (allowed fits)
section
def row25 : Array ℤ := #[0,0,0,0,0,0,0,0,0,40960,0,0,0,0,40960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def col25 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def extra25 (i s:Del8.Cell):ℤ := if i=24 then row25[s.val]! else if i=49 then col25[s.val]! else (0:ℤ)
def actualRows25 : List Del8.Cell := [3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60]
def actualCols25 : List Del8.Cell := [2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61]
theorem coverRows25 : ∀u:Del8.Cell,allowed SecondIncome.next 24 u → u∈actualRows25 := by decide +kernel
theorem coverCols25 : ∀v:Del8.Cell,allowed SecondIncome.next 49 v → v∈actualCols25 := by decide +kernel
theorem realPairTariffs25 : actualRows25.all (fun u => actualCols25.all (fun v => decide (u≠v → priceDemand 25 24 u+row25[u.val]! ≤ bill25 u v ∧ priceDemand 25 49 v+col25[v.val]! ≤ bill25 u v ∧ base 25+(0:ℤ) ≤ bill25 u v))) = true := by decide +kernel
theorem finiteBill25 : ∀u v:Del8.Cell,allowed SecondIncome.next 24 u → allowed SecondIncome.next 49 v → u≠v →
    priceDemand 25 24 u+row25[u.val]! ≤ bill25 u v ∧ priceDemand 25 49 v+col25[v.val]! ≤ bill25 u v ∧ base 25+(0:ℤ) ≤ bill25 u v := by
  intro u v hu hv different
  have B := List.all_eq_true.mp (List.all_eq_true.mp realPairTariffs25 u (coverRows25 u hu)) v (coverCols25 v hv)
  exact (of_decide_eq_true B) different
theorem fullBill25 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits SecondIncome.next q)(who:Del8.Cell) :
    priceDemand 25 who (q who)+extra25 who (q who) ≤ Del8.bank 256 (gated raw) q 25 := by
  rw [exactBill25 q h60 h30 h48 h24]
  have sep : q 24 ≠ q 49 := fun h => (by decide : (24:Del8.Cell)≠49) (q.injective h)
  obtain ⟨A,B,C⟩:=finiteBill25 (q 24) (q 49) (fit _) (fit _) sep
  by_cases ha:who=24
  · subst who;simpa only [extra25,if_pos rfl,if_true] using A
  by_cases hb:who=49
  · subst who;simpa only [extra25,if_neg ha,if_pos rfl,if_true] using B
  have owners : (range 2).image Tariff25.owner=({24,49}:Finset Del8.Cell):=by decide +kernel
  have notIn : who∉(range 2).image Tariff25.owner := by simpa [owners,Finset.mem_insert,ha,hb]
  simpa only [extra25,if_neg ha,if_neg hb,priceDemand,Tariff25.demand,if_neg notIn,base] using C
end
section
def row27 : Array ℤ := #[0,0,0,0,0,4693,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41557,4693,0,0]
def col27 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def extra27 (i s:Del8.Cell):ℤ := if i=26 then row27[s.val]! else if i=53 then col27[s.val]! else (0:ℤ)
def actualRows27 : List Del8.Cell := [2,5,9,14,16,23,32,39,40,47,49,54,58,59,60,61]
def actualCols27 : List Del8.Cell := [1,6,8,15,16,23,48,55,57,62]
theorem coverRows27 : ∀u:Del8.Cell,allowed SecondIncome.next 26 u → u∈actualRows27 := by decide +kernel
theorem coverCols27 : ∀v:Del8.Cell,allowed SecondIncome.next 53 v → v∈actualCols27 := by decide +kernel
theorem realPairTariffs27 : actualRows27.all (fun u => actualCols27.all (fun v => decide (u≠v → priceDemand 27 26 u+row27[u.val]! ≤ bill27 u v ∧ priceDemand 27 53 v+col27[v.val]! ≤ bill27 u v ∧ base 27+(0:ℤ) ≤ bill27 u v))) = true := by decide +kernel
theorem finiteBill27 : ∀u v:Del8.Cell,allowed SecondIncome.next 26 u → allowed SecondIncome.next 53 v → u≠v →
    priceDemand 27 26 u+row27[u.val]! ≤ bill27 u v ∧ priceDemand 27 53 v+col27[v.val]! ≤ bill27 u v ∧ base 27+(0:ℤ) ≤ bill27 u v := by
  intro u v hu hv different
  have B := List.all_eq_true.mp (List.all_eq_true.mp realPairTariffs27 u (coverRows27 u hu)) v (coverCols27 v hv)
  exact (of_decide_eq_true B) different
theorem fullBill27 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits SecondIncome.next q)(who:Del8.Cell) :
    priceDemand 27 who (q who)+extra27 who (q who) ≤ Del8.bank 256 (gated raw) q 27 := by
  rw [exactBill27 q h60 h30 h48 h24]
  have sep : q 26 ≠ q 53 := fun h => (by decide : (26:Del8.Cell)≠53) (q.injective h)
  obtain ⟨A,B,C⟩:=finiteBill27 (q 26) (q 53) (fit _) (fit _) sep
  by_cases ha:who=26
  · subst who;simpa only [extra27,if_pos rfl,if_true] using A
  by_cases hb:who=53
  · subst who;simpa only [extra27,if_neg ha,if_pos rfl,if_true] using B
  have owners : (range 2).image Tariff27.owner=({26,53}:Finset Del8.Cell):=by decide +kernel
  have notIn : who∉(range 2).image Tariff27.owner := by simpa [owners,Finset.mem_insert,ha,hb]
  simpa only [extra27,if_neg ha,if_neg hb,priceDemand,Tariff27.demand,if_neg notIn,base] using C
end
end
end JointOwner
namespace SecondIncome
section
open Payroll AllDonors PhysicalCoins
def bill28 (s t:Del8.Cell):ℤ := 3072*((Del8.x s+Del8.x t+(0:ℤ))^2+(Del8.y s+Del8.y t+(0:ℤ))^2)+Tariff28.wage 28 27 s+Tariff28.wage 28 55 t
theorem exactBill28 (q:Del8.Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56):
  Del8.bank 256 (gated raw) q 28 = bill28 (q 27) (q 55) := by
  rw [bank28]
  have L : Del8.labels 28=({27,55}:Finset Del8.Cell) := by decide +kernel
  have W : (range 2).image Tariff28.owner=({27,55}:Finset Del8.Cell) := by decide +kernel
  have remaining0 : (27:Del8.Cell)∉({55}:Finset Del8.Cell) := by decide
  apply TwoNamedReceivers.joinedSquare
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · apply TwoNamedReceivers.supportedPair _ _ _ _ _ (by decide)
    intro i miss
    change (if 28=28 ∧ i∈(range 2).image Tariff28.owner then _ else 0) = 0
    rw [if_neg (fun h => miss (W ▸ h.2))]
  · decide +kernel
end
end SecondIncome
namespace JointOwner
section
open SecondIncome Payroll AllDonors PhysicalCoins
open Menus (allowed fits)
def row28 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24092,0,0,0,0,0,0,24092,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25019,0,0,0,0,0,0,25019,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def col28 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def extra28 (i s:Del8.Cell):ℤ := if i=27 then row28[s.val]! else if i=55 then col28[s.val]! else (0:ℤ)
def actualRows28 : List Del8.Cell := [1,2,5,6,8,15,16,23,40,47,48,55,57,58,61,62]
def actualCols28 : List Del8.Cell := [1,6,8,15,48,55,57,62]
theorem coverRows28 : ∀u:Del8.Cell,allowed SecondIncome.next 27 u → u∈actualRows28 := by decide +kernel
theorem coverCols28 : ∀v:Del8.Cell,allowed SecondIncome.next 55 v → v∈actualCols28 := by decide +kernel
theorem realPairTariffs28 : actualRows28.all (fun u => actualCols28.all (fun v => decide (u≠v → priceDemand 28 27 u+row28[u.val]! ≤ bill28 u v ∧ priceDemand 28 55 v+col28[v.val]! ≤ bill28 u v ∧ base 28+(0:ℤ) ≤ bill28 u v))) = true := by decide +kernel
theorem finiteBill28 : ∀u v:Del8.Cell,allowed SecondIncome.next 27 u → allowed SecondIncome.next 55 v → u≠v →
    priceDemand 28 27 u+row28[u.val]! ≤ bill28 u v ∧ priceDemand 28 55 v+col28[v.val]! ≤ bill28 u v ∧ base 28+(0:ℤ) ≤ bill28 u v := by
  intro u v hu hv different
  have B := List.all_eq_true.mp (List.all_eq_true.mp realPairTariffs28 u (coverRows28 u hu)) v (coverCols28 v hv)
  exact (of_decide_eq_true B) different
theorem fullBill28 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits SecondIncome.next q)(who:Del8.Cell) :
    priceDemand 28 who (q who)+extra28 who (q who) ≤ Del8.bank 256 (gated raw) q 28 := by
  rw [exactBill28 q h60 h30 h48 h24]
  have sep : q 27 ≠ q 55 := fun h => (by decide : (27:Del8.Cell)≠55) (q.injective h)
  obtain ⟨A,B,C⟩:=finiteBill28 (q 27) (q 55) (fit _) (fit _) sep
  by_cases ha:who=27
  · subst who;simpa only [extra28,if_pos rfl,if_true] using A
  by_cases hb:who=55
  · subst who;simpa only [extra28,if_neg ha,if_pos rfl,if_true] using B
  have owners : (range 2).image Tariff28.owner=({27,55}:Finset Del8.Cell):=by decide +kernel
  have notIn : who∉(range 2).image Tariff28.owner := by simpa [owners,Finset.mem_insert,ha,hb]
  simpa only [extra28,if_neg ha,if_neg hb,priceDemand,Tariff28.demand,if_neg notIn,base] using C
end
end JointOwner
namespace SecondIncome
section
open Payroll AllDonors PhysicalCoins
def bill29 (s t:Del8.Cell):ℤ := 7168*((Del8.x s+Del8.x t+(0:ℤ))^2+(Del8.y s+Del8.y t+(0:ℤ))^2)+Tariff29.wage 29 28 s+Tariff29.wage 29 57 t
theorem exactBill29 (q:Del8.Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56):
  Del8.bank 256 (gated raw) q 29 = bill29 (q 28) (q 57) := by
  rw [bank29]
  have L : Del8.labels 29=({28,57}:Finset Del8.Cell) := by decide +kernel
  have W : (range 2).image Tariff29.owner=({28,57}:Finset Del8.Cell) := by decide +kernel
  have remaining0 : (28:Del8.Cell)∉({57}:Finset Del8.Cell) := by decide
  apply TwoNamedReceivers.joinedSquare
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · simp only [L, sum_insert remaining0, sum_singleton]
    <;> abel
  · apply TwoNamedReceivers.supportedPair _ _ _ _ _ (by decide)
    intro i miss
    change (if 29=29 ∧ i∈(range 2).image Tariff29.owner then _ else 0) = 0
    rw [if_neg (fun h => miss (W ▸ h.2))]
  · decide +kernel
end
end SecondIncome
namespace JointOwner
section
open SecondIncome Payroll AllDonors PhysicalCoins
open Menus (allowed fits)
section
def row29 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def col29 : Array ℤ := #[0,0,0,30720,30720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30720,0,0,0,0,0,0,30720,30720,0,0,0,0,0,0,30720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30720,30720,0,0,0]
def extra29 (i s:Del8.Cell):ℤ := if i=28 then row29[s.val]! else if i=57 then col29[s.val]! else (0:ℤ)
def actualRows29 : List Del8.Cell := [10,11,12,13,17,18,19,20,21,22,25,26,29,30,33,34,37,38,41,42,43,44,45,46,50,51,52,53]
def actualCols29 : List Del8.Cell := [3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60]
theorem coverRows29 : ∀u:Del8.Cell,allowed SecondIncome.next 28 u → u∈actualRows29 := by decide +kernel
theorem coverCols29 : ∀v:Del8.Cell,allowed SecondIncome.next 57 v → v∈actualCols29 := by decide +kernel
theorem realPairTariffs29 : actualRows29.all (fun u => actualCols29.all (fun v => decide (u≠v → priceDemand 29 28 u+row29[u.val]! ≤ bill29 u v ∧ priceDemand 29 57 v+col29[v.val]! ≤ bill29 u v ∧ base 29+(0:ℤ) ≤ bill29 u v))) = true := by decide +kernel
theorem finiteBill29 : ∀u v:Del8.Cell,allowed SecondIncome.next 28 u → allowed SecondIncome.next 57 v → u≠v →
    priceDemand 29 28 u+row29[u.val]! ≤ bill29 u v ∧ priceDemand 29 57 v+col29[v.val]! ≤ bill29 u v ∧ base 29+(0:ℤ) ≤ bill29 u v := by
  intro u v hu hv different
  have B := List.all_eq_true.mp (List.all_eq_true.mp realPairTariffs29 u (coverRows29 u hu)) v (coverCols29 v hv)
  exact (of_decide_eq_true B) different
theorem fullBill29 (q:Del8.Board) (h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h24:q 23=56)
    (fit:fits SecondIncome.next q)(who:Del8.Cell) :
    priceDemand 29 who (q who)+extra29 who (q who) ≤ Del8.bank 256 (gated raw) q 29 := by
  rw [exactBill29 q h60 h30 h48 h24]
  have sep : q 28 ≠ q 57 := fun h => (by decide : (28:Del8.Cell)≠57) (q.injective h)
  obtain ⟨A,B,C⟩:=finiteBill29 (q 28) (q 57) (fit _) (fit _) sep
  by_cases ha:who=28
  · subst who;simpa only [extra29,if_pos rfl,if_true] using A
  by_cases hb:who=57
  · subst who;simpa only [extra29,if_neg ha,if_pos rfl,if_true] using B
  have owners : (range 2).image Tariff29.owner=({28,57}:Finset Del8.Cell):=by decide +kernel
  have notIn : who∉(range 2).image Tariff29.owner := by simpa [owners,Finset.mem_insert,ha,hb]
  simpa only [extra29,if_neg ha,if_neg hb,priceDemand,Tariff29.demand,if_neg notIn,base] using C
end
section
theorem strengthenedOriginalPayroll (q:Del8.Board)
    (fit:∀i:Del8.Cell,(FirstChart.masks[i.val]!).testBit (q i).val=true) (who:Del8.Cell)
    (g:ℕ→ℤ)(improved:∀j∈Icc 1 32,priceDemand j who (q who)+g j ≤ Del8.bank 256 (gated raw) q j) :
    1024*GridScore.original q + actualDebit who (q who) +
    (∑j∈Icc 1 32,premium j who (q who))+(∑j∈Icc 1 32,g j) ≤ 140974052 := by
  have nonneg (i:Del8.Cell) : 0 ≤ actualDebit i (q i) := sub_nonneg.mpr (truePrizesPaid i (q i) (fit i))
  have indiv : actualDebit who (q who) ≤ ∑i,actualDebit i (q i) :=
    single_le_sum (fun i _=>nonneg i) (mem_univ who)
  have ss : (∑i,actualDebit i (q i)) = (∑i,salary i)+(∑s,rent s)-(∑i,Del8.prize 256 (gated raw) i (q i)) := by
    simp only [actualDebit,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp q rent]
  have pay:=Del8.exactPayroll q 256 (gated raw)
  have W (j:ℕ)(hj:j∈Icc 1 32) : base j + premium j who (q who) +g j ≤ Del8.bank 256 (gated raw) q j := by
    calc base j+premium j who (q who)+g j = priceDemand j who (q who)+g j := by unfold premium;ring
         _ ≤ _ := improved j hj
  have H:=sum_le_sum (s:=Icc 1 32) W
  rw [sum_add_distrib,sum_add_distrib] at H
  have origin:=GridScore.genuineCenteredValueIsFourTimesAnInteger q
  change Del8.original q=4*GridScore.original q at origin
  have exacttotal:=total
  omega
end
end
section
open SecondIncome Payroll AllDonors PhysicalCoins
open FirstChart
open CoinDebt (rowDebt colDebt)
open Menus (allowed fits)
section
def flatCost (i s:ℕ) : ℤ := FirstChart.owner[i]!+FirstChart.seat[s]! - ((rowCash[i]!)[s/8]!+(colCash[i]!)[s%8]!) + ((rowDebt[i]!)[s/8]!+(colDebt[i]!)[s%8]!)
theorem originalCostAgrees (i s:Del8.Cell) :
   actualDebit i s+(∑d∈Icc 1 32,premium d i s)=flatCost i.val s.val := by
  have rx : s.val/8 < 8 := by have t:=s.isLt;omega
  have cy : s.val%8 < 8 := Nat.mod_lt _ (by decide)
  have xc : (⟨i.val%64,Nat.mod_lt _ (by decide : 0<64)⟩:Fin 64)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have uw (h:ℕ)(v:h < 8):=of_decide_eq_true (List.all_eq_true.mp (TheFirstPhysicalTwentyFourConfinement.allPrinted i).1 h (List.mem_range.mpr v))
  have ud (h:ℕ)(v:h < 8):=of_decide_eq_true (List.all_eq_true.mp (TheFirstPhysicalTwentyFourConfinement.allPrinted i).2 h (List.mem_range.mpr v))
  have xx:=(uw (s.val/8) rx).1
  have yy:=(uw (s.val%8) cy).2
  have dx:=(ud (s.val/8) rx).1
  have dy:=(ud (s.val%8) cy).2
  rw [xc] at xx yy dx dy
  rw [actualDebit,trueAxes,truePremiumSum,xx,yy,dx,dy]
  rfl
theorem refinedSubsetInitial (i s:Del8.Cell)(h:allowed SecondIncome.next i s) : (FirstChart.masks[i.val]!).testBit s.val=true := by
  apply trueSubset i s
  have K : ∀i s:Del8.Cell,allowed SecondIncome.next i s → allowed RankCuts.menu7 i s := by decide +kernel
  exact K i s h
end
section
def totalBoost (i s:Del8.Cell):ℤ := extra12 i s + extra20 i s + extra25 i s + extra27 i s + extra28 i s + extra29 i s
def byDonor : ℕ → Del8.Cell → Del8.Cell → ℤ
  | 12,i,s => extra12 i s
  | 20,i,s => extra20 i s
  | 25,i,s => extra25 i s
  | 27,i,s => extra27 i s
  | 28,i,s => extra28 i s
  | 29,i,s => extra29 i s
  | _,_,_ => 0
theorem sumOfSix (i s:Del8.Cell) : (∑j∈Icc 1 32,byDonor j i s)=totalBoost i s := by
  have split (j:ℕ)(hj:j∈Icc 1 32) : byDonor j i s = (if j=12 then extra12 i s else 0) + (if j=20 then extra20 i s else 0) + (if j=25 then extra25 i s else 0) + (if j=27 then extra27 i s else 0) + (if j=28 then extra28 i s else 0) + (if j=29 then extra29 i s else 0) := by
    obtain ⟨hl,hu⟩:=mem_Icc.mp hj
    interval_cases j <;> simp [byDonor]
  rw [sum_congr rfl split]
  simp [sum_add_distrib,totalBoost]
theorem trueCostPlusSix (q:Del8.Board) (a:q 59=0)(b:q 29=63)(c:q 47=7)(d:q 23=56)
    (fit:fits SecondIncome.next q)(high:137617<GridScore.original q)(who:Del8.Cell):
    flatCost who.val (q who).val+totalBoost who (q who) ≤ 53220 := by
  have charges (j:ℕ)(hj:j∈Icc 1 32): priceDemand j who (q who)+byDonor j who (q who) ≤ Del8.bank 256 (gated raw) q j := by
    have old:=allBills q a b c d who j hj
    have eq:base j+premium j who (q who)=priceDemand j who (q who):=by unfold premium;ring
    rw [eq] at old
    obtain ⟨hl,hu⟩:=mem_Icc.mp hj
    interval_cases j
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · exact fullBill12 q a b c d fit who
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · exact fullBill20 q a b c d fit who
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · exact fullBill25 q a b c d fit who
    · simpa only [byDonor,add_zero] using old
    · exact fullBill27 q a b c d fit who
    · exact fullBill28 q a b c d fit who
    · exact fullBill29 q a b c d fit who
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
    · simpa only [byDonor,add_zero] using old
  have main:=strengthenedOriginalPayroll q (fun i=>refinedSubsetInitial i (q i) (fit i)) who (fun j=>byDonor j who (q who)) charges
  rw [sumOfSix] at main
  have honest:=originalCostAgrees who (q who)
  omega
end
section
def tightGrid : Array ℕ := (SeatSets.read #[71,78,16,79,17,33,17,33,29,80,17,73,17,80,23,81,17,82,17,83,84,80,17,3,85,80,86,31,18,4,18,75,33,29,80,30,68,29,33,87,63,31,56,23,26,29,57,9,17,88,33,23,64,31,33,31,33,29,69,13,72,34,26,77])
def changedMask : List Del8.Cell→Nat
 | [] => 0
 | s::L => 2^s.val ||| changedMask L
theorem changedBit (s:Del8.Cell)(L:List Del8.Cell) : (changedMask L).testBit s.val=decide (s∈L) := by
 induction L with
 | nil => simp [changedMask]
 | cons x L ih =>
   by_cases e:x=s
   · simp [changedMask,e,Nat.testBit_or,Nat.testBit_two_pow]
   · have different : x.val≠s.val:=fun h=>e (Fin.ext h)
     simp [changedMask,Nat.testBit_or,Nat.testBit_two_pow,ih,e,Ne.symm e,different,Ne.symm different]
def exactExcluded : Array (List Del8.Cell) := #[[],[18,21,42,45],[11,12,25,30,33,38,51,52],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50],[3,4,9,14,24,31,32,39,49,54,59,60],[2,5,10,13,16,17,22,23,40,41,46,47,50,53,58,61],[2,5,16,23,40,47,58,61],[9,54],[3,4,6,8,24,31,32,39,59,60],[1,2,5,6,8,15,16,40,48,55,57,62],[9,14,49,54],[3,4,9,11,12,14,33,38,51,52,59,60],[32,39,59,60],[19,20,26,29,34,37,43,44],[1,6,8],[13,17,22,41,46,50,53],[9,14,24,31,32,39,49,54],[16,23],[3,4,24,31,32,39,59,60]]
def excluded (i:Del8.Cell):List Del8.Cell:=exactExcluded[(#[0,1,2,3,0,2,4,2,5,6,0,0,0,7,0,8,0,9,3,10,11,6,0,0,12,6,13,7,14,0,0,0,2,0,6,0,0,5,2,15,0,0,0,0,0,1,0,0,16,17,2,0,0,18,0,0,2,19,0,0,0,11,0,0] : Array Nat)[i.val]!]!
theorem trueChairDifference : ∀i:Del8.Cell,((SecondIncome.next[i.val]!) &&& ((tightGrid[i.val]!) ||| changedMask (excluded i))) = SecondIncome.next[i.val]! := by decide +kernel
theorem onlyTheseLosses (i s:Del8.Cell)(a:(SecondIncome.next[i.val]!).testBit s.val=true)(b:(tightGrid[i.val]!).testBit s.val=false): s∈excluded i :=by
 have H:=congrArg (fun w:Nat=>w.testBit s.val) (trueChairDifference i)
 apply of_decide_eq_true
 simpa only [Nat.testBit_and,Nat.testBit_or,a,b,Bool.true_and,Bool.false_or,changedBit] using H
theorem theActualExtraCharges : ∀i:Del8.Cell,(excluded i).all (fun s=>decide (53220<flatCost i.val s.val+totalBoost i s))=true := by decide +kernel
theorem physicalKeepingRule(i s:Del8.Cell)(a:(SecondIncome.next[i.val]!).testBit s.val=true)
   (actual:flatCost i.val s.val+totalBoost i s≤53220):(tightGrid[i.val]!).testBit s.val=true:=by
 cases h:(tightGrid[i.val]!).testBit s.val
 · have rejected:=List.all_eq_true.mp (theActualExtraCharges i) s (onlyTheseLosses i s a h)
   exact (not_lt_of_ge actual (of_decide_eq_true rejected)).elim
 · rfl
theorem rawPins (q:Del8.Board) (a:q 59=0)(b:q 29=63)(c:q 47=7)(d:q 23=56)(high:137617 < GridScore.original q) :
    ∃p:Del8.Board,GridScore.original p=GridScore.original q ∧ p 59=0 ∧ p 29=63 ∧ p 47=7 ∧ p 23=56 ∧
    (∀e∈CanonicalRows.edges,p e.1 < p e.2) ∧ fits tightGrid p := by
  obtain ⟨p,h,ap,bp,cp,dp,ord,fit⟩:=SecondIncome.rawPinsAlone q a b c d high
  refine ⟨p,h,ap,bp,cp,dp,ord,?_⟩
  intro i
  have genuine:=trueCostPlusSix p ap bp cp dp fit (by omega) i
  exact physicalKeepingRule i (p i) (fit i) genuine
end
end
end JointOwner
namespace CentralChairs
section
open Menus
open JointOwner (tightGrid)
abbrev Cell := Fin 64
def owners : Finset Cell := {0,36,40,42,46,52,58,60}
def forced : Finset Cell := {27,28,35,36}
def options : Finset Cell := {19,20,26,29,34,37,43,44}
theorem locationTable : ∀ i s : Cell, allowed tightGrid i s →
 (i∈owners → s∈forced ∪ options) ∧ (s∈forced → i∈owners) := by decide +kernel
end
end CentralChairs
namespace EightTwentyTwo
section
open Menus
open JointOwner (tightGrid)
open CentralChairs (owners forced locationTable)
abbrev Cell := Fin 64
def tight : Array ℕ := (SeatSets.read #[89,78,16,79,17,33,90,33,29,80,17,73,17,80,23,81,17,82,17,83,84,80,17,3,85,80,86,31,18,4,18,75,33,29,80,30,91,29,33,87,63,31,56,23,26,29,57,9,92,88,33,23,64,31,33,31,33,29,93,13,94,34,26,77])
def taboo : Finset (Cell×Cell) := {(0,28),(6,52),(36,29),(48,11),(58,34),(60,35)}
def sixLost : List (Cell×Cell) := [(0,28),(6,52),(36,29),(48,11),(58,34),(60,35)]
theorem table : ∀ i s : Cell, allowed tight i s ↔ allowed tightGrid i s ∧ (i,s)∉taboo := by
 intro i p
 have a:=ExactSeatDeletions.exact tightGrid tight sixLost (by decide +kernel) i p
 simpa only [allowed,sixLost,taboo,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using a
theorem sharpen (p : Del8.Board) (fit:fits tightGrid p)
    (ord:∀e∈CanonicalRows.edges,p e.1<p e.2) : fits tight p := by
  have filled (s:Cell) (hs:s∈forced) : s=p 0 ∨ s=p 36 ∨ s=p 40 ∨ s=p 42 ∨ s=p 46 ∨ s=p 52 ∨ s=p 58 ∨ s=p 60 := by
    obtain ⟨i,rfl⟩:=p.surjective s
    have hh: i∈owners:=(locationTable i _ (fit i)).2 hs
    simp [CentralChairs.owners] at hh
    rcases hh with h|h|h|h|h|h|h|h <;> subst i <;> simp
  have o0 : (p 0).val < (p 36).val := ord (0,36) (by decide)
  have o1 : (p 36).val < (p 40).val := ord (36,40) (by decide)
  have o2 : (p 40).val < (p 42).val := ord (40,42) (by decide)
  have o3 : (p 42).val < (p 46).val := ord (42,46) (by decide)
  have o4 : (p 46).val < (p 52).val := ord (46,52) (by decide)
  have o5 : (p 52).val < (p 58).val := ord (52,58) (by decide)
  have o6 : (p 58).val < (p 60).val := ord (58,60) (by decide)
  have o7 : (p 6).val < (p 48).val := ord (6,48) (by decide)
  have m27 : 27 = (p 0).val ∨ 27 = (p 36).val ∨ 27 = (p 40).val ∨ 27 = (p 42).val ∨ 27 = (p 46).val ∨ 27 = (p 52).val ∨ 27 = (p 58).val ∨ 27 = (p 60).val := by
    have hx:= filled 27 (by decide)
    simp only [Fin.ext_iff] at hx
    norm_num [Fin.val_ofNat] at hx
    exact hx
  have m28 : 28 = (p 0).val ∨ 28 = (p 36).val ∨ 28 = (p 40).val ∨ 28 = (p 42).val ∨ 28 = (p 46).val ∨ 28 = (p 52).val ∨ 28 = (p 58).val ∨ 28 = (p 60).val := by
    have hx:= filled 28 (by decide)
    simp only [Fin.ext_iff] at hx
    norm_num [Fin.val_ofNat] at hx
    exact hx
  have m35 : 35 = (p 0).val ∨ 35 = (p 36).val ∨ 35 = (p 40).val ∨ 35 = (p 42).val ∨ 35 = (p 46).val ∨ 35 = (p 52).val ∨ 35 = (p 58).val ∨ 35 = (p 60).val := by
    have hx:= filled 35 (by decide)
    simp only [Fin.ext_iff] at hx
    norm_num [Fin.val_ofNat] at hx
    exact hx
  have m36 : 36 = (p 0).val ∨ 36 = (p 36).val ∨ 36 = (p 40).val ∨ 36 = (p 42).val ∨ 36 = (p 46).val ∨ 36 = (p 52).val ∨ 36 = (p 58).val ∨ 36 = (p 60).val := by
    have hx:= filled 36 (by decide)
    simp only [Fin.ext_iff] at hx
    norm_num [Fin.val_ofNat] at hx
    exact hx
  have rang : ∀ i s:Cell,i=6 ∨ i=48 → allowed tightGrid i s → 11 ≤ s.val ∧ s.val ≤ 52 := by decide +kernel
  have b6 := rang 6 _ (Or.inl rfl) (fit 6)
  have b48 := rang 48 _ (Or.inr rfl) (fit 48)
  have n0 : p 0 ≠ 28 := by
    intro eq
    have H : (p 0).val = 28 := congrArg Fin.val eq
    rcases m27 with h|h|h|h|h|h|h|h <;> omega
  have n6 : p 6 ≠ 52 := by
    intro eq
    have H : (p 6).val = 52 := congrArg Fin.val eq
    omega
  have n36 : p 36 ≠ 29 := by
    intro eq
    have H : (p 36).val = 29 := congrArg Fin.val eq
    have A : 27 = (p 0).val := by rcases m27 with h|h|h|h|h|h|h|h <;> omega
    have B : 28 = (p 0).val := by rcases m28 with h|h|h|h|h|h|h|h <;> omega
    omega
  have n48 : p 48 ≠ 11 := by
    intro eq
    have H : (p 48).val = 11 := congrArg Fin.val eq
    omega
  have n58 : p 58 ≠ 34 := by
    intro eq
    have H : (p 58).val = 34 := congrArg Fin.val eq
    have A : 35 = (p 60).val := by rcases m35 with h|h|h|h|h|h|h|h <;> omega
    have B : 36 = (p 60).val := by rcases m36 with h|h|h|h|h|h|h|h <;> omega
    omega
  have n60 : p 60 ≠ 35 := by
    intro eq
    have H : (p 60).val = 35 := congrArg Fin.val eq
    rcases m36 with h|h|h|h|h|h|h|h <;> omega
  intro i
  apply (table i _).2
  refine ⟨fit i,?_⟩
  simp only [taboo,mem_insert,mem_singleton,Prod.mk.injEq,not_or]
  aesop
end
end EightTwentyTwo
end PhysicalTile24
open PhysicalTile24
open Finset
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
theorem literalChairMask (i : Fin 64) : ((#[202899456,26543503441920,66125924401152,6795266437158912,6821809940600832,1758165828521584152,2318210313230336,16961350949551104,1747960161588232728,2594215222373777440,4342175383962075708,4324019696052535296,2594215222373842980,2594214122862149632,4323598035499155516,72057594037927936,28783572718593024,2612792570836763172,4792111478498951490,17000933370510336,9223372036854775808,2774640682445406566,4792111478498951232,470810624,4792111478498951168,18186502144,52479131648,7386326700872794470,121064390656,128,6821809940598784,4323597479284113468,258234908672,9036611190784,1,26594437496832,1746344164074863640,7386326700872794468] : Array Nat)[((#[0,1,2,3,4,5,6,5,7,8,4,9,4,8,10,11,4,12,4,13,14,8,4,15,16,8,17,18,19,20,19,21,5,7,8,22,23,7,5,24,25,18,26,10,27,7,28,29,30,31,5,10,32,18,5,18,5,7,33,34,35,36,27,37] : Array Nat)[i.val]!)]!) = EightTwentyTwo.tight[i.val]! := by
  exact (by decide +kernel : ∀j:Fin 64, ((#[202899456,26543503441920,66125924401152,6795266437158912,6821809940600832,1758165828521584152,2318210313230336,16961350949551104,1747960161588232728,2594215222373777440,4342175383962075708,4324019696052535296,2594215222373842980,2594214122862149632,4323598035499155516,72057594037927936,28783572718593024,2612792570836763172,4792111478498951490,17000933370510336,9223372036854775808,2774640682445406566,4792111478498951232,470810624,4792111478498951168,18186502144,52479131648,7386326700872794470,121064390656,128,6821809940598784,4323597479284113468,258234908672,9036611190784,1,26594437496832,1746344164074863640,7386326700872794468] : Array Nat)[((#[0,1,2,3,4,5,6,5,7,8,4,9,4,8,10,11,4,12,4,13,14,8,4,15,16,8,17,18,19,20,19,21,5,7,8,22,23,7,5,24,25,18,26,10,27,7,28,29,30,31,5,10,32,18,5,18,5,7,33,34,35,36,27,37] : Array Nat)[j.val]!)]!) = EightTwentyTwo.tight[j.val]!) i
theorem firstCutIsAnActualLocalization : H1 := by
  intro q h60 h30 h48 h24 high
  change 550468 < GridScore.registered q at high
  have parity := GridScore.genuineCenteredValueIsFourTimesAnInteger q
  obtain ⟨p,hp,a,b,c,d,he,hm⟩ := JointOwner.rawPins q h60 h30 h48 h24 (by omega)
  refine ⟨p,?_,a,b,c,d,he,?_⟩
  · change GridScore.registered p=GridScore.registered q
    rw [GridScore.genuineCenteredValueIsFourTimesAnInteger,parity,hp]
  · intro i
    rw [literalChairMask]
    exact EightTwentyTwo.sharpen p hm he i
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.firstCutIsAnActualLocalization
