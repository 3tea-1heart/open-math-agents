import OMAReductions.R_three_equal_sums_of_cubes_R3

/-!
Extend the quartic sieve from R3 across the first-gap range 1501 to 6000.
The check covers both gap bands, and the reduction applies it to the band
where the second gap is at most half the first.

Source: Applegate and Pratt, arXiv:2609.20505, Conjecture 5.2.
-/

-- Reduction three-equal-sums-of-cubes.R3.H1.R2 of step three-equal-sums-of-cubes.R3.H1
-- Credit: @konradsiebor

namespace OMA.R_three_equal_sums_of_cubes_R3_H1_R2

private def lowerDifference (d b : ℤ) : ℤ :=
  b ^ 3 - (b - d) ^ 3

private def upperDifference (e b : ℤ) : ℤ :=
  (b + e) ^ 3 - b ^ 3

private def gapPolynomial (d e b : ℤ) : ℤ :=
  let g := lowerDifference d b
  let h := upperDifference e b
  (g - h + 3) ^ 2 + 3 - 12 * g

private theorem gapPolynomial_mod {d e b m : ℕ} :
    gapPolynomial (d % m : ℕ) (e % m : ℕ) (b % m : ℕ) ≡
      gapPolynomial d e b [ZMOD (m : ℤ)] := by
  have hd : ((d % m : ℕ) : ℤ) ≡ d [ZMOD (m : ℤ)] := by
    simpa only [Int.natCast_mod] using Int.mod_modEq (d : ℤ) (m : ℤ)
  have he : ((e % m : ℕ) : ℤ) ≡ e [ZMOD (m : ℤ)] := by
    simpa only [Int.natCast_mod] using Int.mod_modEq (e : ℤ) (m : ℤ)
  have hb : ((b % m : ℕ) : ℤ) ≡ b [ZMOD (m : ℤ)] := by
    simpa only [Int.natCast_mod] using Int.mod_modEq (b : ℤ) (m : ℤ)
  unfold gapPolynomial lowerDifference upperDifference
  dsimp only
  have hg := (hb.pow 3).sub ((hb.sub hd).pow 3)
  have hh := ((hb.add he).pow 3).sub (hb.pow 3)
  exact ((((hg.sub hh).add (Int.ModEq.refl 3)).pow 2).add (Int.ModEq.refl 3)).sub
    ((Int.ModEq.refl 12).mul hg)

private def blocked (rows : Array ℕ) (d e : ℕ) : Bool :=
  (rows[d]?.getD 0).testBit e

private def validTable (m : ℕ) (rows : Array ℕ) : Bool :=
  (0 < m) && (List.range m).all (fun d =>
    (List.range m).all (fun e =>
      !blocked rows d e || (List.range m).all (fun b =>
        gapPolynomial d e b % (m : ℤ) != 0)))

private theorem table_sound {m : ℕ} {rows : Array ℕ} (hv : validTable m rows = true)
    {d e b : ℕ} (hz : gapPolynomial d e b = 0) :
    blocked rows (d % m) (e % m) = false := by
  unfold validTable at hv
  obtain ⟨hpos, ht⟩ := Bool.and_eq_true_iff.mp hv
  have hm : 0 < m := of_decide_eq_true hpos
  have hd := List.all_eq_true.mp ht (d % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have he := List.all_eq_true.mp hd (e % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  cases hbit : blocked rows (d % m) (e % m) with
  | false => rfl
  | true =>
    simp only [hbit, Bool.not_true, Bool.false_or] at he
    have hb := List.all_eq_true.mp he (b % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    have hp := (gapPolynomial_mod (d := d) (e := e) (b := b) (m := m)).eq
    simp only [hz, Int.zero_emod] at hp
    change (gapPolynomial (d % m : ℕ) (e % m : ℕ) (b % m : ℕ) % (m : ℤ) != 0) = true at hb
    rw [hp] at hb
    contradiction

private def table5 : Array ℕ :=
  #[31, 17, 9, 5, 19]

private def table7 : Array ℕ :=
  #[1, 0, 0, 0, 0, 0, 0]

private def table11 : Array ℕ :=
  #[2047, 1065, 517, 307, 713, 75, 113, 145, 265, 1045,
    1539]

private def table13 : Array ℕ :=
  #[5137, 0, 4, 0, 129, 32, 64, 144, 4352, 0,
    2049, 3072, 257]

private def table17 : Array ℕ :=
  #[131071, 100945, 49797, 88065, 8755, 37969, 6435, 15365, 15169, 17175,
    98465, 459, 489, 24977, 74253, 33831, 82955]

private def table19 : Array ℕ :=
  #[196641, 0, 181576, 127492, 21072, 316449, 262740, 0, 229892, 856,
    385060, 0, 73784, 250888, 271420, 140588, 79113, 434437, 148576]

private def table23 : Array ℕ :=
  #[8388607, 4397901, 2694211, 5378563, 2766593, 827489, 3080231, 6363521, 4505747, 5394459,
    1139733, 3160199, 4237983, 613425, 288513, 2396449, 4465863, 131675, 115041, 1581173,
    5770761, 2132181, 5313419]

private def table29 : Array ℕ :=
  #[536870911, 495982417, 526582313, 337119301, 104925523, 83920037, 159394267, 24316129, 203455571, 5906951,
    8984867, 15992281, 141968643, 9282369, 75796737, 465592353, 37954709, 136123013, 313161729, 478553609,
    303176331, 8657285, 12688021, 82635843, 16810215, 102072341, 42484031, 692551, 270303247]

private def table31 : Array ℕ :=
  #[58121, 0, 678956244, 1007745281, 8938772, 0, 805470980, 706180, 345411929, 1892786881,
    1094327444, 33804, 340272392, 1227149849, 1147625625, 555822025, 1879425536, 549471680, 337993984, 764941460,
    5768972, 1082450948, 76698116, 1080689424, 566272, 0, 5001480, 532492, 268768072, 754252,
    10577408]

private def table37 : Array ℕ :=
  #[41360441345, 0, 19469961748, 3506268368, 21391090540, 11828218160, 2323685720, 27935637512, 70341624176, 68740534292,
    0, 36539748396, 7516424704, 90731470936, 119733774889, 79054278720, 35032142344, 73721581585, 118430834729, 8212971656,
    68720609672, 40047364360, 6899632649, 1351108940, 39248988849, 70621986896, 0, 7252705364, 40984903704, 89842770193,
    116545605944, 3092011261, 22975246337, 18253922464, 13421781140, 104440612865, 36005405440]

private def table41 : Array ℕ :=
  #[2199023255551, 1868559069701, 1841642374663, 293975646545, 191227773017, 765101883425, 380424946329, 570501498177, 1090988943241, 1654036396871,
    1694904653189, 33291141633, 24645797379, 1221215781643, 103758791225, 116972866567, 1515097509889, 296940743041, 113607313411, 1336276093123,
    1396018578525, 1168402588709, 1385406466575, 1434666221731, 1718726561889, 1718023037055, 86184604563, 4591768071, 556940964553, 1359926313,
    857383200909, 570429611221, 5773105667, 198655642915, 1386277910941, 1108110271829, 206278812003, 764504768823, 18267439433, 690734761895,
    1151117895175]

private def table43 : Array ℕ :=
  #[4654089, 0, 726453842432, 421746255889, 1008269447736, 2181138960, 0, 2766244419584, 3298560213504, 981859321652,
    575931725313, 3312513095848, 2508937758868, 879310973964, 744154483204, 7183764860212, 279702994989, 1714300782865, 584478367877, 7593968998424,
    2613496599552, 3334272716288, 6356686508545, 7734810214672, 276841753488, 1099556282920, 833383497732, 8657613312, 990554990216, 4701135450124,
    25185296, 5521995244080, 7183332886532, 35366505496, 2199828719232, 871894020116, 0, 270024732, 3608130695704, 5536553561748,
    1926341200128, 2495404874112, 556748275712]

private def table47 : Array ℕ :=
  #[116273329436063, 103436263778305, 40151672736192, 44534084157696, 108997715906920, 36284960243955, 22748036375605, 16502908752420, 34919829997660, 92668765397010,
    86500745216064, 284021631254, 75214680522897, 5792841359882, 134778792190478, 35481547871941, 17733353871024, 386568391347, 3165257376257, 114667182145537,
    55113242646284, 18727475611249, 4425205887496, 3309438501473, 384811960323, 284277425308, 31961334682625, 1914509791493, 97654760374272, 18022253578946,
    8796246585832, 73003925069837, 105570631680032, 5678001439121, 31201461071876, 112193138475521, 71228224325702, 3876880385113, 35545972259585, 54666813505865,
    98552531394993, 2377274638800, 8925030134247, 5516149933211, 1650143085386, 36047698845753, 71509326972434]

private def table49 : Array ℕ :=
  #[460981138891840, 0, 17729624997892, 34628173953, 70368777732096, 4398314963073, 34359754881, 140748310324232, 4194304, 0,
    4398317060225, 70373039147008, 34361852032, 4398048624769, 319960098418696, 8796093022208, 512, 4398314946560, 0, 4398314946689,
    4432676782208, 319144072458240, 4194304, 17592194433536, 4432676782209, 16, 4432406265857, 34628173952, 423320719336520, 8864812498944,
    0, 16385, 549755815936, 34359754881, 4398048624769, 459615406526536, 69256347904, 137439019012, 34630287489, 554084335616,
    4432676798465, 34359738497, 458515894902888, 536870912, 17592186044420, 270532609, 2064, 4432674701441, 4432676798465]

private def table53 : Array ℕ :=
  #[6189889647521695, 161802155550504, 6760658630869035, 4609429836136482, 844429398114306, 4836149953038, 1424967108461056, 4099116789792896, 2253999240290304, 4588005281108512,
    1134764723666946, 6631855249472, 4577954109915136, 564079530351936, 7320017251076096, 6920601096984844, 1141434837643296, 8022724702109953, 427229091794948, 4785418377625860,
    5139735831904601, 296419863681, 18702452129874, 4925817764725184, 21990233080451, 70542196211784, 855437226278937, 142975233575256, 316797434216704, 351969216000,
    6755489636057267, 4605381763399680, 2322187088298692, 2251800083177504, 2291005352075296, 18229988952064, 68720590848, 580559588045985, 352668424339988, 9105344702980,
    1056785293164544, 4645179132053763, 3742740001096201, 6771413293729296, 334391407018727, 1152322629533704, 281634931785, 54984364523715, 22265387941904, 281492226072592,
    35185043308744, 4530015286886852, 2814820647731204]

private def table59 : Array ℕ :=
  #[216789408171573648, 24776689368170496, 144124542514626560, 567348000260112, 5647096016273408, 316659348811776, 24807181345882720, 2251801021644816, 42784196460544032, 105557078016002,
    36028934497765410, 27021598370304000, 2199560651008, 36170084263920130, 2252074691592192, 291188096790167554, 4548748474598024, 292805530068975616, 36662254246307873, 36046423600595264,
    9592156624781312, 72343604500104196, 281475052307458, 8822000222336, 360290170019548416, 72636554035209, 9570698963976448, 180143993685213184, 36593981429121024, 73675868995600,
    1144729316622336, 8520192, 13796672442204164, 146384614670336032, 9218305487437826, 5630745074761856, 144150372481503266, 144124155967700992, 39481813287059458, 36029484301811972,
    282575028457472, 17644532072448, 985437575446538, 90364619406708736, 138516889866, 36031270920208642, 2217276997632, 220817207347914752, 117103488097386496, 9007201469595688,
    20401160706, 26800598123648, 40533496166547600, 95138550718136400, 11833081610633362, 4503599629730816, 9007199275713536, 281483735468036, 12800]

private def table61 : Array ℕ :=
  #[68719476737, 0, 34363932672, 37383530643456, 148618789851758592, 42788594510725120, 64, 262144, 2256747624398848, 283743123144704,
    288230376189460480, 1125904202334208, 549797756928, 0, 2348810368, 19153561308889600, 72057868953583624, 146366987890589712, 87960930222208, 44032014155776,
    137439056128, 319755573544353792, 35184843096064, 290482179186626688, 9007271212224512, 293861112643354624, 13473647951880, 4294967680, 16384, 1152997373597716480,
    1238024589824, 19791209300224, 1747396810579640320, 577586669394329600, 2533274907941120, 4294967296, 1171499952598679552, 4336912384, 1073807360, 2251868533166080,
    288231475663601664, 576460752438198304, 8590199040, 137438953472, 33936, 864691821018615817, 84486473478308480, 0, 1125936414130176, 2533274790396928,
    2149580816, 288301020847538432, 2251872832393232, 144185556820066368, 1261007964383221760, 138512695328, 565166156546064, 9007268150378624, 0, 6597069766656,
    576531328279773184]

private def table67 : Array ℕ :=
  #[9236882835737804801, 0, 9261652638032732160, 16384, 18447025548686262272, 4611826755932602368, 1099511627776, 9227946007373807904, 4295032836, 72057604779541024,
    274877906944, 4611686020574871576, 364791569817010177, 1153625192048628352, 2251886787919912, 1152921504615235588, 576461031476592704, 1056773, 10135298184839169, 288793338990559880,
    74111235468011012672, 5044031582654955584, 1374389535232, 1074794496, 274880004096, 2199023288324, 288230376151974080, 8, 1161092868898816, 0,
    9007203549708296, 144118486610739200, 1649267474436, 74075216016839278592, 73786976296985690113, 17596481011712, 292733975779116032, 0, 33554432, 1152921504606846976,
    9223372036856872960, 32, 74219462597711757313, 288231475696893952, 9223372036863172608, 274882101248, 36893488147419103296, 1130297953353736, 275951648769, 0,
    1152921506754332704, 18879091837230907392, 72057662757404928, 1152930300699869184, 0, 9150135766351872, 9223372311799793664, 9799867973540806656, 9223653512938782720, 72620543991349248,
    9223372036854777856, 0, 68721836096, 2534374303596672, 2251799813693440, 36894616246349201416, 9223530400888913921]

private def table71 : Array ℕ :=
  #[618475814912, 2201707610112, 8192, 0, 8796093284352, 2097152, 4503599627370496, 35184372088832, 17592186044416, 36893505739606720516,
    0, 72057598332895250, 72059810241053696, 288230376151711744, 70388071530496, 0, 16777216, 72057594046447618, 590874522910822760448, 17592187101190,
    18014398509481984, 590296940656667394048, 8208, 256, 73786976844594020352, 65536, 18446746272732807296, 18446744073709551616, 8798240505856, 73786976844661391362,
    281474976710656, 0, 1180591620717411303424, 8589934592, 256, 0, 4608, 288230378299457536, 9007207844675584, 0,
    1154328881638932480, 35185512939592, 576460752303423488, 0, 295156931104664998144, 140739636363264, 71827456, 0, 35467034624, 2151677954,
    4503599627370496, 18014407099416576, 2048, 147573952589676412928, 48, 274877907008, 0, 2748779069440, 0, 137573171200,
    8589934656, 140737488355360, 2147614720, 1048576, 0, 137438953536, 8606711808, 2251799813685248, 590295810358705659904, 576460752303423488,
    2199023779840]

private def table73 : Array ℕ :=
  #[524289, 0, 131072, 36893488147419103232, 16384, 17179869184, 8454144, 216172816473522176, 0, 131072,
    0, 8589934592, 16777216, 32, 0, 8796093022208, 0, 9288676379066368, 2260613086576640, 0,
    281474976710656, 590296373308659073024, 0, 1099511627776, 4611686018427389952, 0, 0, 0, 288230376151711744, 4194304,
    262144, 0, 536870912, 0, 8192, 140737488355329, 144115188075855872, 36893523340381126660, 1180591761454899660800, 140737488355392,
    1073741856, 295147905179352825856, 4311744520, 149015104470452142144, 0, 72057594042122240, 4259968, 128, 0, 18031990699720704,
    0, 1024, 0, 0, 368970910271209996288, 0, 294920, 4722366482869645213696, 2251799813685248, 3458764513820540928,
    576469548396445696, 0, 0, 4722366482871792730112, 0, 576460760893358080, 0, 540676, 70373039144960, 9223372036854775808,
    4503599627370496, 1125899906842624, 0]

private def table79 : Array ℕ :=
  #[184467440737095516160, 0, 0, 0, 295147905179352825856, 0, 0, 8192, 0, 0,
    0, 1152921504606846976, 268435456, 4294967296, 2199023255552, 0, 0, 0, 137438953472, 70368746274816,
    4504699138998272, 144115188612743168, 16384, 0, 1024, 0, 0, 0, 0, 9444732965739290427392,
    34896609280, 0, 17592187092992, 0, 0, 0, 0, 0, 4, 0,
    0, 0, 0, 281474976710656, 0, 0, 2322168557862912, 512, 70368744243200, 0,
    137438953472, 70368744177680, 0, 8, 0, 0, 10625324586456701730816, 288371113640198144, 35184372092928, 2305843009213693952,
    140737488355328, 17592186044416, 4722366482869645213700, 0, 16384, 2251799813685249, 0, 0, 8796093022208, 0,
    0, 2449958197289549824, 0, 67108864, 0, 8589934592, 18446744073709551616, 2286984185774080, 1024]

private def table83 : Array ℕ :=
  #[0, 0, 2305843009213693952, 0, 0, 0, 16, 2147483648, 0, 35184372088832,
    75557863725914323419136, 562949953421312, 0, 0, 68719476736, 73786976294838206464, 0, 37778931862957161709568, 0, 0,
    0, 0, 0, 0, 0, 562949953421344, 0, 0, 4722366482869645213696, 0,
    0, 0, 0, 0, 0, 18014398509481984, 2251799813685248, 0, 1125934266580992, 18014398509481984,
    9223372036854775808, 551903313920, 0, 0, 0, 0, 0, 0, 144115188075855872, 0,
    18446744073710075904, 16, 0, 0, 0, 0, 0, 0, 0, 0,
    288793326105133056, 0, 0, 524288, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1048578, 0, 0, 0, 0, 0, 32,
    0, 562949953421312, 0]

private def table89 : Array ℕ :=
  #[0, 0, 0, 1208925819614629174706176, 0, 274877906944, 0, 0, 0, 140737488355328,
    0, 0, 262144, 0, 1208925819614629175230464, 0, 0, 0, 0, 0,
    0, 0, 8192, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 64, 0, 0, 0, 262144, 1152921504606846976, 8589934592, 0,
    4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 2305843009213693952,
    2199023255552, 0, 0, 0, 0, 1152921504606846976, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 281474976710656, 0, 0, 0, 0,
    590295810358705651776, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    8589934592, 0, 0, 0, 0, 295147909577399336960, 576460752303423488, 0, 0]

private def table97 : Array ℕ :=
  #[549755813888, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 131072, 0, 281474976710656,
    0, 0, 131072, 0, 0, 0, 0, 576460752303423488, 0, 0,
    0, 2475880078588774948307764224, 0, 0, 0, 0, 0, 2251799813685248, 4611686018427387904, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 4611686018427387904, 0, 0,
    0, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0,
    144115188075855872, 0, 4611686018427387904, 0, 0, 0, 0]

private def table101 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 8388608, 0, 0, 0, 0, 0,
    0, 0, 4, 0, 0, 0, 0, 2251799813685248, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 36028797018963968, 0, 0, 0, 604462909807314587353088, 0, 0,
    0, 32768, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 73786976294838206464, 0, 0, 0, 16777216, 0, 0,
    0, 0, 0, 0, 0, 2097152, 65536, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]

private def table103 : Array ℕ :=
  #[302231454903657293676544, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 9367487224930631680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 131072,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2048, 0,
    0, 67108864, 0, 0, 0, 0, 0, 0, 8, 0,
    0, 0, 0, 0, 37778931862957161709568, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]

private def table107 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2305843009213693952,
    0, 0, 131072, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 512, 0, 0,
    0, 0, 0, 0, 0, 281474976710656, 0, 0, 0, 0,
    0, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0]

private def table113 : Array ℕ :=
  #[0, 0, 0, 0, 16, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 4194304, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 9007199254740992]

private def table127 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 72057594037927936, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0]

private def table131 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 4722366482869645213696, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]

private def table137 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 302231454903657293676544, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0]

private def tables : List (ℕ × Array ℕ) :=
  [(5, table5), (7, table7), (11, table11), (13, table13), (17, table17), (19, table19), (23, table23), (29, table29), (31, table31), (37, table37), (41, table41), (43, table43), (47, table47), (49, table49), (53, table53), (59, table59), (61, table61), (67, table67), (71, table71), (73, table73), (79, table79), (83, table83), (89, table89), (97, table97), (101, table101), (103, table103), (107, table107), (113, table113), (127, table127), (131, table131), (137, table137)]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert5 : validTable 5 table5 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert7 : validTable 7 table7 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert11 : validTable 11 table11 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert13 : validTable 13 table13 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert17 : validTable 17 table17 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert19 : validTable 19 table19 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert23 : validTable 23 table23 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert29 : validTable 29 table29 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert31 : validTable 31 table31 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert37 : validTable 37 table37 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert41 : validTable 41 table41 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert43 : validTable 43 table43 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert47 : validTable 47 table47 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert49 : validTable 49 table49 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert53 : validTable 53 table53 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert59 : validTable 59 table59 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert61 : validTable 61 table61 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert67 : validTable 67 table67 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert71 : validTable 71 table71 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert73 : validTable 73 table73 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert79 : validTable 79 table79 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert83 : validTable 83 table83 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert89 : validTable 89 table89 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert97 : validTable 97 table97 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert101 : validTable 101 table101 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert103 : validTable 103 table103 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert107 : validTable 107 table107 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert113 : validTable 113 table113 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert127 : validTable 127 table127 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert131 : validTable 131 table131 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem cert137 : validTable 137 table137 = true := by
  decide +kernel

private theorem allTablesValid : tables.all (fun entry => validTable entry.1 entry.2) = true := by
  simp only [tables, List.all_cons, List.all_nil,
    cert5, cert7, cert11, cert13, cert17, cert19, cert23, cert29, cert31, cert37, cert41, cert43, cert47, cert49, cert53, cert59, cert61, cert67, cert71, cert73, cert79, cert83, cert89, cert97, cert101, cert103, cert107, cert113, cert127, cert131, cert137, Bool.and_self]

private def rowPasses (i : ℕ) : Bool :=
  (List.range i).all (fun j =>
    tables.any (fun entry => blocked entry.2 ((6 * i + 7) % entry.1) ((6 * j + 7) % entry.1)))

private def sweep (start count : ℕ) : Bool :=
  (List.range' start count).all rowPasses

private theorem sweep_append {start count extra : ℕ}
    (h1 : sweep start count = true) (h2 : sweep (start + count) extra = true) :
    sweep start (count + extra) = true := by
  unfold sweep at *
  rw [← List.range'_append_1, List.all_append, h1, h2]
  rfl


set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_249 : sweep 249 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_259 : sweep 259 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_269 : sweep 269 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_279 : sweep 279 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_289 : sweep 289 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_299 : sweep 299 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_309 : sweep 309 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_319 : sweep 319 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_329 : sweep 329 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_339 : sweep 339 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_349 : sweep 349 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_359 : sweep 359 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_369 : sweep 369 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_379 : sweep 379 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_389 : sweep 389 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_399 : sweep 399 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_409 : sweep 409 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_419 : sweep 419 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_429 : sweep 429 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_439 : sweep 439 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_449 : sweep 449 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_459 : sweep 459 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_469 : sweep 469 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_479 : sweep 479 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_489 : sweep 489 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_499 : sweep 499 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_509 : sweep 509 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_519 : sweep 519 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_529 : sweep 529 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_539 : sweep 539 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_549 : sweep 549 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_559 : sweep 559 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_569 : sweep 569 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_579 : sweep 579 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_589 : sweep 589 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_599 : sweep 599 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_609 : sweep 609 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_619 : sweep 619 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_629 : sweep 629 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_639 : sweep 639 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_649 : sweep 649 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_659 : sweep 659 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_669 : sweep 669 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_679 : sweep 679 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_689 : sweep 689 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_699 : sweep 699 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_709 : sweep 709 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_719 : sweep 719 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_729 : sweep 729 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_739 : sweep 739 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_749 : sweep 749 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_759 : sweep 759 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_769 : sweep 769 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_779 : sweep 779 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_789 : sweep 789 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_799 : sweep 799 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_809 : sweep 809 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_819 : sweep 819 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_829 : sweep 829 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_839 : sweep 839 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_849 : sweep 849 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_859 : sweep 859 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_869 : sweep 869 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_879 : sweep 879 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_889 : sweep 889 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_899 : sweep 899 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_909 : sweep 909 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_919 : sweep 919 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_929 : sweep 929 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_939 : sweep 939 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_949 : sweep 949 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_959 : sweep 959 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_969 : sweep 969 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_979 : sweep 979 10 = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 20000 in
private theorem rows_989 : sweep 989 10 = true := by
  decide +kernel

private theorem checkedSweep : sweep 249 750 = true := by
  have up_to_10 : sweep 249 10 = true := rows_249
  have up_to_20 : sweep 249 20 = true :=
    sweep_append (count := 10) (extra := 10) up_to_10 rows_259
  have up_to_30 : sweep 249 30 = true :=
    sweep_append (count := 20) (extra := 10) up_to_20 rows_269
  have up_to_40 : sweep 249 40 = true :=
    sweep_append (count := 30) (extra := 10) up_to_30 rows_279
  have up_to_50 : sweep 249 50 = true :=
    sweep_append (count := 40) (extra := 10) up_to_40 rows_289
  have up_to_60 : sweep 249 60 = true :=
    sweep_append (count := 50) (extra := 10) up_to_50 rows_299
  have up_to_70 : sweep 249 70 = true :=
    sweep_append (count := 60) (extra := 10) up_to_60 rows_309
  have up_to_80 : sweep 249 80 = true :=
    sweep_append (count := 70) (extra := 10) up_to_70 rows_319
  have up_to_90 : sweep 249 90 = true :=
    sweep_append (count := 80) (extra := 10) up_to_80 rows_329
  have up_to_100 : sweep 249 100 = true :=
    sweep_append (count := 90) (extra := 10) up_to_90 rows_339
  have up_to_110 : sweep 249 110 = true :=
    sweep_append (count := 100) (extra := 10) up_to_100 rows_349
  have up_to_120 : sweep 249 120 = true :=
    sweep_append (count := 110) (extra := 10) up_to_110 rows_359
  have up_to_130 : sweep 249 130 = true :=
    sweep_append (count := 120) (extra := 10) up_to_120 rows_369
  have up_to_140 : sweep 249 140 = true :=
    sweep_append (count := 130) (extra := 10) up_to_130 rows_379
  have up_to_150 : sweep 249 150 = true :=
    sweep_append (count := 140) (extra := 10) up_to_140 rows_389
  have up_to_160 : sweep 249 160 = true :=
    sweep_append (count := 150) (extra := 10) up_to_150 rows_399
  have up_to_170 : sweep 249 170 = true :=
    sweep_append (count := 160) (extra := 10) up_to_160 rows_409
  have up_to_180 : sweep 249 180 = true :=
    sweep_append (count := 170) (extra := 10) up_to_170 rows_419
  have up_to_190 : sweep 249 190 = true :=
    sweep_append (count := 180) (extra := 10) up_to_180 rows_429
  have up_to_200 : sweep 249 200 = true :=
    sweep_append (count := 190) (extra := 10) up_to_190 rows_439
  have up_to_210 : sweep 249 210 = true :=
    sweep_append (count := 200) (extra := 10) up_to_200 rows_449
  have up_to_220 : sweep 249 220 = true :=
    sweep_append (count := 210) (extra := 10) up_to_210 rows_459
  have up_to_230 : sweep 249 230 = true :=
    sweep_append (count := 220) (extra := 10) up_to_220 rows_469
  have up_to_240 : sweep 249 240 = true :=
    sweep_append (count := 230) (extra := 10) up_to_230 rows_479
  have up_to_250 : sweep 249 250 = true :=
    sweep_append (count := 240) (extra := 10) up_to_240 rows_489
  have up_to_260 : sweep 249 260 = true :=
    sweep_append (count := 250) (extra := 10) up_to_250 rows_499
  have up_to_270 : sweep 249 270 = true :=
    sweep_append (count := 260) (extra := 10) up_to_260 rows_509
  have up_to_280 : sweep 249 280 = true :=
    sweep_append (count := 270) (extra := 10) up_to_270 rows_519
  have up_to_290 : sweep 249 290 = true :=
    sweep_append (count := 280) (extra := 10) up_to_280 rows_529
  have up_to_300 : sweep 249 300 = true :=
    sweep_append (count := 290) (extra := 10) up_to_290 rows_539
  have up_to_310 : sweep 249 310 = true :=
    sweep_append (count := 300) (extra := 10) up_to_300 rows_549
  have up_to_320 : sweep 249 320 = true :=
    sweep_append (count := 310) (extra := 10) up_to_310 rows_559
  have up_to_330 : sweep 249 330 = true :=
    sweep_append (count := 320) (extra := 10) up_to_320 rows_569
  have up_to_340 : sweep 249 340 = true :=
    sweep_append (count := 330) (extra := 10) up_to_330 rows_579
  have up_to_350 : sweep 249 350 = true :=
    sweep_append (count := 340) (extra := 10) up_to_340 rows_589
  have up_to_360 : sweep 249 360 = true :=
    sweep_append (count := 350) (extra := 10) up_to_350 rows_599
  have up_to_370 : sweep 249 370 = true :=
    sweep_append (count := 360) (extra := 10) up_to_360 rows_609
  have up_to_380 : sweep 249 380 = true :=
    sweep_append (count := 370) (extra := 10) up_to_370 rows_619
  have up_to_390 : sweep 249 390 = true :=
    sweep_append (count := 380) (extra := 10) up_to_380 rows_629
  have up_to_400 : sweep 249 400 = true :=
    sweep_append (count := 390) (extra := 10) up_to_390 rows_639
  have up_to_410 : sweep 249 410 = true :=
    sweep_append (count := 400) (extra := 10) up_to_400 rows_649
  have up_to_420 : sweep 249 420 = true :=
    sweep_append (count := 410) (extra := 10) up_to_410 rows_659
  have up_to_430 : sweep 249 430 = true :=
    sweep_append (count := 420) (extra := 10) up_to_420 rows_669
  have up_to_440 : sweep 249 440 = true :=
    sweep_append (count := 430) (extra := 10) up_to_430 rows_679
  have up_to_450 : sweep 249 450 = true :=
    sweep_append (count := 440) (extra := 10) up_to_440 rows_689
  have up_to_460 : sweep 249 460 = true :=
    sweep_append (count := 450) (extra := 10) up_to_450 rows_699
  have up_to_470 : sweep 249 470 = true :=
    sweep_append (count := 460) (extra := 10) up_to_460 rows_709
  have up_to_480 : sweep 249 480 = true :=
    sweep_append (count := 470) (extra := 10) up_to_470 rows_719
  have up_to_490 : sweep 249 490 = true :=
    sweep_append (count := 480) (extra := 10) up_to_480 rows_729
  have up_to_500 : sweep 249 500 = true :=
    sweep_append (count := 490) (extra := 10) up_to_490 rows_739
  have up_to_510 : sweep 249 510 = true :=
    sweep_append (count := 500) (extra := 10) up_to_500 rows_749
  have up_to_520 : sweep 249 520 = true :=
    sweep_append (count := 510) (extra := 10) up_to_510 rows_759
  have up_to_530 : sweep 249 530 = true :=
    sweep_append (count := 520) (extra := 10) up_to_520 rows_769
  have up_to_540 : sweep 249 540 = true :=
    sweep_append (count := 530) (extra := 10) up_to_530 rows_779
  have up_to_550 : sweep 249 550 = true :=
    sweep_append (count := 540) (extra := 10) up_to_540 rows_789
  have up_to_560 : sweep 249 560 = true :=
    sweep_append (count := 550) (extra := 10) up_to_550 rows_799
  have up_to_570 : sweep 249 570 = true :=
    sweep_append (count := 560) (extra := 10) up_to_560 rows_809
  have up_to_580 : sweep 249 580 = true :=
    sweep_append (count := 570) (extra := 10) up_to_570 rows_819
  have up_to_590 : sweep 249 590 = true :=
    sweep_append (count := 580) (extra := 10) up_to_580 rows_829
  have up_to_600 : sweep 249 600 = true :=
    sweep_append (count := 590) (extra := 10) up_to_590 rows_839
  have up_to_610 : sweep 249 610 = true :=
    sweep_append (count := 600) (extra := 10) up_to_600 rows_849
  have up_to_620 : sweep 249 620 = true :=
    sweep_append (count := 610) (extra := 10) up_to_610 rows_859
  have up_to_630 : sweep 249 630 = true :=
    sweep_append (count := 620) (extra := 10) up_to_620 rows_869
  have up_to_640 : sweep 249 640 = true :=
    sweep_append (count := 630) (extra := 10) up_to_630 rows_879
  have up_to_650 : sweep 249 650 = true :=
    sweep_append (count := 640) (extra := 10) up_to_640 rows_889
  have up_to_660 : sweep 249 660 = true :=
    sweep_append (count := 650) (extra := 10) up_to_650 rows_899
  have up_to_670 : sweep 249 670 = true :=
    sweep_append (count := 660) (extra := 10) up_to_660 rows_909
  have up_to_680 : sweep 249 680 = true :=
    sweep_append (count := 670) (extra := 10) up_to_670 rows_919
  have up_to_690 : sweep 249 690 = true :=
    sweep_append (count := 680) (extra := 10) up_to_680 rows_929
  have up_to_700 : sweep 249 700 = true :=
    sweep_append (count := 690) (extra := 10) up_to_690 rows_939
  have up_to_710 : sweep 249 710 = true :=
    sweep_append (count := 700) (extra := 10) up_to_700 rows_949
  have up_to_720 : sweep 249 720 = true :=
    sweep_append (count := 710) (extra := 10) up_to_710 rows_959
  have up_to_730 : sweep 249 730 = true :=
    sweep_append (count := 720) (extra := 10) up_to_720 rows_969
  have up_to_740 : sweep 249 740 = true :=
    sweep_append (count := 730) (extra := 10) up_to_730 rows_979
  have up_to_750 : sweep 249 750 = true :=
    sweep_append (count := 740) (extra := 10) up_to_740 rows_989
  exact up_to_750

private theorem no_gap_root {d e b : ℕ}
    (hdlo : 1500 < d) (hdhi : d ≤ 6000) (he : 7 ≤ e) (hed : e < d)
    (hdm : d % 6 = 1) (hem : e % 6 = 1) : gapPolynomial d e b ≠ 0 := by
  intro hz
  let i := (d - 7) / 6
  let j := (e - 7) / 6
  have di : d = 6 * i + 7 := by dsimp [i]; omega
  have ej : e = 6 * j + 7 := by dsimp [j]; omega
  have hi : i ∈ List.range' 249 750 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hj : j ∈ List.range i := List.mem_range.mpr (by omega)
  have hr := List.all_eq_true.mp checkedSweep i hi
  have htest := List.all_eq_true.mp hr j hj
  obtain ⟨⟨m, rows⟩, hmem, hreject⟩ := List.any_eq_true.mp htest
  have hv := List.all_eq_true.mp allTablesValid (m, rows) hmem
  change blocked rows ((6 * i + 7) % m) ((6 * j + 7) % m) = true at hreject
  rw [← di, ← ej, table_sound hv hz] at hreject
  contradiction


private theorem exclude_small {d e b : ℤ}
    (hdlo : 1500 < d) (hdhi : d ≤ 6000) (he : 7 ≤ e) (hed : e < d) (hdb : d < b)
    (hdm : d % 6 = 1) (hem : e % 6 = 1) : gapPolynomial d e b ≠ 0 := by
  let u := d.toNat
  let v := e.toNat
  let w := b.toNat
  have hc₁ : (u : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hc₂ : (v : ℤ) = e := Int.toNat_of_nonneg (by omega)
  have hc₃ : (w : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hl : 1500 < u := by exact_mod_cast (show (1500 : ℤ) < (u : ℤ) by omega)
  have hh : u ≤ 6000 := by exact_mod_cast (show (u : ℤ) ≤ 6000 by omega)
  have hv : 7 ≤ v := by exact_mod_cast (show (7 : ℤ) ≤ (v : ℤ) by omega)
  have hvu : v < u := by exact_mod_cast (show (v : ℤ) < (u : ℤ) by omega)
  have hu6 : u % 6 = 1 := by exact_mod_cast (show (u : ℤ) % 6 = 1 by rwa [hc₁])
  have hv6 : v % 6 = 1 := by exact_mod_cast (show (v : ℤ) % 6 = 1 by rwa [hc₂])
  simpa only [hc₁, hc₂, hc₃] using no_gap_root (b := w) hl hh hv hvu hu6 hv6

private theorem localFive : ∀ d e b : Fin 5,
    gapPolynomial (d.val : ℕ) (e.val : ℕ) (b.val : ℕ) % 5 = 0 →
    d.val ≠ 0 ∧ e.val ≠ 0 := by
  decide +kernel

private theorem gaps_not_divisible_by_five {d e b : ℤ} (hz : gapPolynomial d e b = 0) :
    d % 5 ≠ 0 ∧ e % 5 ≠ 0 := by
  let u : Fin 5 := ⟨(d % 5).toNat, by omega⟩
  let v : Fin 5 := ⟨(e % 5).toNat, by omega⟩
  let w : Fin 5 := ⟨(b % 5).toNat, by omega⟩
  have hu : (u.val : ℤ) = d % 5 := Int.toNat_of_nonneg (by omega)
  have hv : (v.val : ℤ) = e % 5 := Int.toNat_of_nonneg (by omega)
  have hw : (w.val : ℤ) = b % 5 := Int.toNat_of_nonneg (by omega)
  have cue : (u.val : ℤ) ≡ d [ZMOD 5] := hu ▸ Int.mod_modEq d 5
  have cve : (v.val : ℤ) ≡ e [ZMOD 5] := hv ▸ Int.mod_modEq e 5
  have cwe : (w.val : ℤ) ≡ b [ZMOD 5] := hw ▸ Int.mod_modEq b 5
  have c : gapPolynomial (u.val : ℕ) (v.val : ℕ) (w.val : ℕ) ≡ gapPolynomial d e b [ZMOD 5] := by
    unfold gapPolynomial lowerDifference upperDifference
    dsimp only
    have cg := (cwe.pow 3).sub ((cwe.sub cue).pow 3)
    have ch := ((cwe.add cve).pow 3).sub (cwe.pow 3)
    exact ((((cg.sub ch).add (Int.ModEq.refl 3)).pow 2).add (Int.ModEq.refl 3)).sub
      ((Int.ModEq.refl 12).mul cg)
  have hmod := c.eq
  rw [hz, Int.zero_emod] at hmod
  obtain ⟨dnz, enz⟩ := localFive u v w hmod
  exact ⟨by omega, by omega⟩

/-- Larger first gaps congruent to 1 or 2 modulo five. -/
def H1 : Prop :=
  ∀ d e b : ℤ, 6000 < d → 7 ≤ e → 2 * e ≤ d →
    d % 6 = 1 → e % 6 = 1 → d < b →
    (d % 5 = 1 ∨ d % 5 = 2) → e % 5 ≠ 0 →
    upperDifference e b < lowerDifference d b → gapPolynomial d e b ≠ 0

/-- Larger first gaps congruent to 3 or 4 modulo five. -/
def H2 : Prop :=
  ∀ d e b : ℤ, 6000 < d → 7 ≤ e → 2 * e ≤ d →
    d % 6 = 1 → e % 6 = 1 → d < b →
    (d % 5 = 3 ∨ d % 5 = 4) → e % 5 ≠ 0 →
    upperDifference e b < lowerDifference d b → gapPolynomial d e b ≠ 0

theorem main : H1 → H2 → OMA.R_three_equal_sums_of_cubes_R3.H1 := by
  intro hlow hhigh d e b hd he hed hdm hem hdb hineq
  change gapPolynomial d e b ≠ 0
  intro hz
  by_cases hbound : d ≤ 6000
  · exact exclude_small hd hbound he (by omega) hdb hdm hem hz
  · have hlarge : 6000 < d := by omega
    obtain ⟨hd5, he5⟩ := gaps_not_divisible_by_five hz
    by_cases hlo : d % 5 = 1 ∨ d % 5 = 2
    · exact hlow d e b hlarge he hed hdm hem hdb hlo he5 hineq hz
    · exact hhigh d e b hlarge he hed hdm hem hdb (by omega) he5 hineq hz

end OMA.R_three_equal_sums_of_cubes_R3_H1_R2
