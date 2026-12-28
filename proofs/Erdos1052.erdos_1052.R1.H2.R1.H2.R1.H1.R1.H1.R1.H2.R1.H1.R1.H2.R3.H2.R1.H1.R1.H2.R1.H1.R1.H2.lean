import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of z25000.H2 via 48k+1 certificate and orderOf witnesses. -/
namespace OMA.P_Erdos1052_z25000_H2

open Finset
open scoped BigOperators

private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m =>
    let r := powMod b ((n + 1) / 2) m
    let sq := r * r % m
    if (n + 1) % 2 = 0 then sq else sq * b % m
termination_by n _ => n + 1
decreasing_by omega

private theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ n =>
      unfold powMod
      have ih' : powMod b ((n + 1) / 2) m = b ^ ((n + 1) / 2) % m := ih _ (by omega)
      rw [ih']
      have hsq : b ^ ((n + 1) / 2) % m * (b ^ ((n + 1) / 2) % m) % m = b ^ (2 * ((n + 1) / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      dsimp only
      rw [hsq]
      split_ifs with he
      · congr 2; omega
      · rw [Nat.mod_mul_mod, ← pow_succ]
        congr 2; omega

private theorem dvd_two_pow_add_one_of_powMod {r m : ℕ} (h : powMod 2 m r = r - 1) (hr : 1 < r) :
    r ∣ 2 ^ m + 1 := by
  rw [powMod_eq] at h
  have : (2 ^ m + 1) % r = 0 := by
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hr, Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero this

private theorem dvd_two_pow_add_one_of_odd_mul {r m a : ℕ} (hm : r ∣ 2 ^ m + 1)
    (hdiv : m ∣ a) (hodd : Odd (a / m)) : r ∣ 2 ^ a + 1 := by
  obtain ⟨u, hu⟩ := hdiv
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hu; subst hu; simp at hodd
  have : a / m = u := by rw [hu, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]
  rw [this] at hodd
  rw [hu, pow_mul]
  simpa using dvd_trans hm (by simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ m) 1 hodd)

private theorem odd_div_lcm_odd {h k a : ℕ} (hh : h ∣ a) (hodd : Odd (a / h))
    (hk : k ∣ a) (_hkodd : Odd k) : Odd (a / Nat.lcm h k) := by
  have hlcm : Nat.lcm h k ∣ a := Nat.lcm_dvd hh hk
  have hh0 : 0 < h := by
    rcases eq_or_ne h 0 with rfl | h0
    · simp at hh; subst hh; simp at hodd
    · exact Nat.pos_of_ne_zero h0
  have hlcm_eq : h * (Nat.lcm h k / h) = Nat.lcm h k := Nat.mul_div_cancel' (Nat.dvd_lcm_left h k)
  have hmul : (Nat.lcm h k / h) * (a / Nat.lcm h k) = a / h := by
    apply Nat.eq_of_mul_eq_mul_left hh0
    rw [← mul_assoc, hlcm_eq, Nat.mul_div_cancel' hlcm, Nat.mul_div_cancel' hh]
  rw [← hmul] at hodd
  exact (Nat.odd_mul.mp hodd).2

private theorem two_pow_v2_of_neg {q a t u : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (ha : a = 2 ^ t * u) (hu : Odd u) (hd : q ∣ 2 ^ a + 1) :
    2 ^ (t + 1) ∣ orderOf (2 : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have ha_neg : (2 : ZMod q) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ha_2 : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, ha_neg]; norm_num
  have ha_ne : (2 : ZMod q) ^ a ≠ 1 := by
    rw [ha_neg]; intro heq
    have hz : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -heq
    exact (not_le.mpr hq2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  set o := orderOf (2 : ZMod q)
  have h1 : o ∣ 2 ^ (t + 1) * u := by
    have : 2 * a = 2 ^ (t + 1) * u := by rw [ha, pow_succ]; ring
    rw [← this]; exact orderOf_dvd_of_pow_eq_one ha_2
  have h2 : ¬ o ∣ 2 ^ t * u := by
    rw [← ha]; exact fun hd' => ha_ne (orderOf_dvd_iff_pow_eq_one.mp hd')
  have hodd_u : Nat.Coprime (2 ^ (t + 1)) u := (Nat.coprime_two_left.mpr hu).pow_left _
  set s := padicValNat 2 o
  have ho_pos : 0 < o := by
    by_contra h0; push Not at h0
    have : o = 0 := by omega
    rw [this, zero_dvd_iff] at h1
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    exact absurd h1 (mul_ne_zero (by positivity) hu0)
  have ho_split : o = 2 ^ s * (o / 2 ^ s) := (Nat.mul_div_cancel' (pow_padicValNat_dvd)).symm
  have hs_le : s ≤ t + 1 := by
    by_contra hgt; push Not at hgt
    have : 2 ^ (t + 2) ∣ 2 ^ (t + 1) * u :=
      dvd_trans (Nat.pow_dvd_pow 2 hgt) (dvd_trans pow_padicValNat_dvd h1)
    have : 2 ∣ u := by
      have : 2 ^ (t + 1) * 2 ∣ 2 ^ (t + 1) * u := by rwa [← pow_succ]
      exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp this
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)
  have hnot_le : ¬ s ≤ t := by
    intro hle
    apply h2
    have hodd_o : Nat.Coprime (o / 2 ^ s) (2 ^ (t + 1)) := by
      refine (Nat.coprime_two_right.mpr ?_).pow_right _
      rw [Nat.odd_iff]
      by_contra he
      have hd2 : 2 ∣ o / 2 ^ s := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow2 : 2 ^ (s + 1) ∣ o := by
        rw [ho_split, pow_succ]
        exact Nat.mul_dvd_mul_left _ hd2
      have := (padicValNat_dvd_iff_le (Nat.ne_of_gt ho_pos)).mp hpow2
      omega
    have hv_dvd_u : o / 2 ^ s ∣ u := by
      have : o / 2 ^ s ∣ 2 ^ (t + 1) * u := dvd_trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd) h1
      exact hodd_o.dvd_of_dvd_mul_left this
    rw [ho_split]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hle) hv_dvd_u
  have hs_eq : s = t + 1 := by omega
  rw [← hs_eq]
  exact pow_padicValNat_dvd

private theorem two_pow_dvd_of_neg {q a h : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hh : 0 < h)
    (hdiv : q ∣ 2 ^ a + 1) (hpow : powMod 2 h q = q - 1) (ps : List ℕ)
    (hprod : ps.prod = 2 * h) (hprimes : ∀ p ∈ ps, p.Prime)
    (hcheck : ps.all (fun p => decide (powMod 2 (2 * h / p) q ≠ 1)) = true) :
    h ∣ a ∧ Odd (a / h) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hneg : (2 : ZMod q) ^ h = -1 := by
    have hd : q ∣ 2 ^ h + 1 := dvd_two_pow_add_one_of_powMod hpow (by omega)
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h2h : (2 : ZMod q) ^ (2 * h) = 1 := by
    rw [mul_comm, pow_mul, hneg]; norm_num
  have hord : orderOf (2 : ZMod q) = 2 * h := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by omega) h2h (fun p hp hpd => ?_)
    have hpmem : p ∈ ps := by
      rw [← hprod] at hpd
      have haux : ∀ l : List ℕ, (∀ r ∈ l, r.Prime) → p ∣ l.prod → p ∈ l := by
        intro l; induction l with
        | nil => intro _ hd; simp at hd; exact absurd hd hp.ne_one
        | cons x xs ih =>
          intro hpr hd
          simp only [List.prod_cons] at hd
          rcases hp.dvd_mul.mp hd with hx | hxs
          · have := (Nat.prime_dvd_prime_iff_eq hp (hpr x (by simp))).mp hx
            simp [this]
          · exact List.mem_cons_of_mem _ (ih (fun r hr => hpr r (by simp [hr])) hxs)
      exact haux ps hprimes hpd
    have hne : powMod 2 (2 * h / p) q ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hcheck p hpmem)
    rw [powMod_eq] at hne
    intro heq
    apply hne
    have hcast : ((2 ^ (2 * h / p) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using heq
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rwa [Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
  have ha_neg : (2 : ZMod q) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have ha_2 : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, ha_neg]; norm_num
  have ha_ne : (2 : ZMod q) ^ a ≠ 1 := by
    rw [ha_neg]; intro heq
    have hz : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -heq
    exact (not_le.mpr hq2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hdvd2a : 2 * h ∣ 2 * a := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one ha_2
  have hndvda : ¬ 2 * h ∣ a := by
    rw [← hord]; exact fun hd => ha_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hda : h ∣ a := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd2a
  refine ⟨hda, ?_⟩
  rw [Nat.odd_iff]
  by_contra hne
  have hev : 2 ∣ a / h := Nat.dvd_of_mod_eq_zero (by omega)
  apply hndvda
  obtain ⟨u, hu⟩ := hev
  refine ⟨u, ?_⟩
  have hmul : a = h * (a / h) := (Nat.mul_div_cancel' hda).symm
  rw [hmul, hu]; ring

private theorem pair_thin_contra {S : Finset ℕ} {z r : ℕ}
    (hz : z ∈ S) (hr : r ∈ S) (hne : z ≠ r)
    (hthin : (∏ t ∈ S, (1 + 5 / (t : ℚ))) ≤ 5001 / 5000)
    (hgt : (5001 / 5000 : ℚ) < (1 + 5 / (z : ℚ)) * (1 + 5 / (r : ℚ))) : False := by
  have hsub : ({z, r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpos_pair : (0 : ℚ) ≤ ∏ t ∈ ({z, r} : Finset ℕ), (1 + 5 / (t : ℚ)) :=
    Finset.prod_nonneg (fun t _ => add_nonneg (by norm_num) (by positivity))
  have h1_rem : (1 : ℚ) ≤ ∏ t ∈ S \ ({z, r} : Finset ℕ), (1 + 5 / (t : ℚ)) :=
    Finset.one_le_prod (fun t _ => le_add_of_nonneg_right (by positivity))
  have hprod_le : (∏ t ∈ ({z, r} : Finset ℕ), (1 + 5 / (t : ℚ))) ≤ ∏ t ∈ S, (1 + 5 / (t : ℚ)) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
    exact le_mul_of_one_le_right hpos_pair h1_rem
  rw [Finset.prod_pair hne] at hprod_le
  linarith

private def okRow (r : ℕ × ℕ × ℕ) : Bool :=
  let z := 48 * r.1 + 1
  let q := 2 * z - 1
  match r.2.1 with
  | 0 => [32257, 33889, 39937, 43777, 44257, 44449, 45697, 47809, 53857, 55009, 59809, 60289].contains z
  | 1 => decide (1 < r.2.2 ∧ r.2.2 < z ∧ z % r.2.2 = 0)
  | 2 => decide (1 < r.2.2 ∧ r.2.2 < q ∧ q % r.2.2 = 0)
  | 3 => decide ((q - 1) % r.2.2 = 0 ∧ r.2.2 % 2 = 1 ∧ powMod 2 (16 * r.2.2) q = 1)
  | 4 => decide ((q - 1) % r.2.2 = 0 ∧ r.2.2 % 2 = 1 ∧ powMod 2 (32 * r.2.2) q = q - 1)
  | _ => false

private def rows0 : List (ℕ × ℕ × ℕ) := [
  (521,1,89), (522,2,7), (523,1,5), (524,2,5), (525,1,11), (526,1,7), (527,1,41), (528,1,5),
  (529,1,67), (530,1,13), (531,1,71), (532,2,11), (533,1,5), (534,2,5), (535,1,61), (536,1,11),
  (537,1,149), (538,1,5), (539,2,5), (540,1,7), (541,2,167), (542,2,61), (543,1,5), (544,2,5),
  (545,3,1635), (546,2,23), (547,1,7), (548,1,5), (549,1,19), (550,1,17), (551,2,13), (552,2,197),
  (553,1,5), (554,1,7), (555,3,1665), (556,1,13), (557,2,7), (558,1,5), (559,2,5), (560,2,37),
  (561,1,7), (562,1,53), (563,1,5), (564,2,5), (565,1,37), (566,1,101), (567,1,17), (568,1,5),
  (569,1,11), (570,3,855), (571,2,7), (572,2,89), (573,1,5), (574,1,59), (575,1,7), (576,1,43),
  (577,2,13), (578,1,5), (579,2,5), (580,1,11), (581,1,167), (582,1,7), (583,1,5), (584,1,17),
  (585,2,7), (586,1,23), (587,1,19), (588,1,5), (589,1,7), (590,1,127), (591,1,11), (592,1,157),
  (593,1,5), (594,2,5), (595,1,13), (596,1,7), (597,2,37), (598,1,5), (599,2,5), (600,1,83),
  (601,1,17), (602,1,11), (603,1,5), (604,1,79), (605,1,113), (606,1,19), (607,2,19), (608,1,5),
  (609,1,23), (610,1,7), (611,1,139), (612,1,29), (613,1,5), (614,2,5), (615,1,53), (616,2,13),
  (617,1,7), (618,1,5), (619,1,43), (620,2,7), (621,1,13), (622,1,73), (623,1,5), (624,1,7),
  (625,1,19), (626,1,151), (627,2,7), (628,1,5), (629,1,109), (630,2,31), (631,1,7), (632,1,23),
  (633,1,5), (634,1,13), (635,1,11), (636,4,477), (637,3,1911), (638,1,5), (639,1,37), (640,1,31),
  (641,1,29), (642,2,11), (643,1,5), (644,1,19), (645,1,7), (646,1,11), (647,1,13), (648,1,5),
  (649,2,5), (650,1,41), (651,3,1953), (652,1,7), (653,1,5), (654,2,5), (655,1,23), (656,2,71),
  (657,1,11), (658,1,5), (659,1,7), (660,1,13), (661,2,23), (662,1,43), (663,1,5), (664,2,5),
  (665,1,137), (666,1,7), (667,1,101), (668,1,5), (669,1,17), (670,1,29), (671,1,31), (672,0,0),
  (673,1,5), (674,2,5), (675,2,11), (676,1,37), (677,2,103), (678,1,5), (679,1,11), (680,1,7),
  (681,1,97), (682,1,19), (683,1,5), (684,2,5), (685,1,131), (686,1,13), (687,1,7), (688,1,5),
  (689,2,5), (690,1,11), (691,1,41), (692,1,59), (693,1,5), (694,1,7), (695,1,73), (696,2,109),
  (697,2,7), (698,1,5), (699,1,13), (700,2,17), (701,1,7), (702,1,31), (703,1,5), (704,1,47),
  (705,1,43), (706,0,0), (707,2,13), (708,1,5), (709,2,5), (710,1,173), (711,2,7), (712,1,11),
  (713,1,5), (714,2,5), (715,1,7), (716,4,537), (717,1,127), (718,1,5), (719,2,5), (720,1,17)
]

private theorem rows0_keys : rows0.map (·.1) = List.range' 521 200 := by
  decide +kernel

private theorem rows0_ok : rows0.all okRow = true := by
  decide +kernel
private def rows1 : List (ℕ × ℕ × ℕ) := [
  (721,1,53), (722,1,7), (723,1,5), (724,1,23), (725,1,13), (726,3,1089), (727,2,71), (728,1,5),
  (729,1,7), (730,1,67), (731,3,2193), (732,1,41), (733,1,5), (734,1,11), (735,2,41), (736,1,7),
  (737,1,17), (738,1,5), (739,1,19), (740,2,19), (741,2,11), (742,3,1113), (743,1,5), (744,1,71),
  (745,1,11), (746,2,7), (747,1,23), (748,1,5), (749,1,157), (750,1,7), (751,1,13), (752,2,11),
  (753,1,5), (754,1,17), (755,3,2265), (756,1,11), (757,1,7), (758,1,5), (759,2,5), (760,1,191),
  (761,2,43), (762,1,79), (763,1,5), (764,1,7), (765,2,271), (766,1,83), (767,1,11), (768,1,5),
  (769,2,5), (770,1,23), (771,1,7), (772,2,13), (773,1,5), (774,1,53), (775,2,47), (776,1,193),
  (777,1,13), (778,1,5), (779,1,61), (780,2,103), (781,2,7), (782,2,37), (783,1,5), (784,2,5),
  (785,1,7), (786,1,29), (787,1,37), (788,1,5), (789,1,11), (790,1,13), (791,1,43), (792,1,7),
  (793,1,5), (794,2,5), (795,1,31), (796,1,19), (797,1,67), (798,1,5), (799,1,7), (800,1,11),
  (801,2,131), (802,1,137), (803,1,5), (804,2,5), (805,1,17), (806,1,7), (807,2,11), (808,1,5),
  (809,2,5), (810,1,59), (811,1,11), (812,2,137), (813,1,5), (814,1,41), (815,1,19), (816,1,13),
  (817,2,41), (818,1,5), (819,2,5), (820,1,7), (821,2,269), (822,1,11), (823,1,5), (824,1,37),
  (825,1,199), (826,1,31), (827,1,7), (828,1,5), (829,1,13), (830,2,7), (831,1,113), (832,0,0),
  (833,1,5), (834,1,7), (835,1,149), (836,2,17), (837,2,7), (838,1,5), (839,1,17), (840,1,61),
  (841,1,7), (842,1,13), (843,1,5), (844,1,11), (845,1,47), (846,2,241), (847,1,109), (848,1,5),
  (849,1,83), (850,2,13), (851,2,7), (852,2,263), (853,1,5), (854,2,5), (855,1,7), (856,1,17),
  (857,1,31), (858,1,5), (859,2,5), (860,4,645), (861,1,37), (862,1,7), (863,1,5), (864,1,67),
  (865,2,7), (866,1,11), (867,3,2601), (868,1,5), (869,1,7), (870,2,17), (871,3,2613), (872,1,19),
  (873,1,5), (874,2,5), (875,1,97), (876,1,7), (877,1,11), (878,1,5), (879,2,5), (880,1,53),
  (881,1,13), (882,3,1323), (883,1,5), (884,2,5), (885,1,23), (886,1,71), (887,2,17), (888,1,5),
  (889,1,139), (890,1,7), (891,1,19), (892,1,47), (893,1,5), (894,1,13), (895,2,11), (896,1,41),
  (897,1,7), (898,1,5), (899,1,11), (900,2,7), (901,1,61), (902,1,29), (903,1,5), (904,1,7),
  (905,2,283), (906,1,157), (907,1,13), (908,1,5), (909,2,5), (910,1,11), (911,1,7), (912,0,0),
  (913,1,5), (914,1,73), (915,1,167), (916,2,47), (917,2,11), (918,1,5), (919,1,31), (920,1,13)
]

private theorem rows1_keys : rows1.map (·.1) = List.range' 721 200 := by
  decide +kernel

private theorem rows1_ok : rows1.all okRow = true := by
  decide +kernel
private def rows2 : List (ℕ × ℕ × ℕ) := [
  (921,1,11), (922,0,0), (923,1,5), (924,1,17), (925,1,7), (926,0,0), (927,3,2781), (928,1,5),
  (929,1,19), (930,2,19), (931,1,23), (932,1,7), (933,1,5), (934,1,107), (935,1,37), (936,1,179),
  (937,1,41), (938,1,5), (939,1,7), (940,2,31), (941,1,17), (942,1,103), (943,1,5), (944,1,113),
  (945,2,257), (946,1,7), (947,1,131), (948,1,5), (949,2,5), (950,1,31), (951,1,191), (952,0,0),
  (953,1,5), (954,1,11), (955,2,17), (956,1,109), (957,1,71), (958,1,5), (959,1,13), (960,1,7),
  (961,1,163), (962,1,61), (963,1,5), (964,2,5), (965,1,11), (966,1,89), (967,1,7), (968,1,5),
  (969,1,193), (970,1,101), (971,1,127), (972,1,13), (973,1,5), (974,1,7), (975,1,17), (976,1,11),
  (977,1,23), (978,1,5), (979,2,5), (980,2,13), (981,1,7), (982,3,1473), (983,1,5), (984,1,149),
  (985,1,13), (986,1,19), (987,1,11), (988,1,5), (989,1,29), (990,2,101), (991,2,7), (992,1,17),
  (993,1,5), (994,2,5), (995,1,7), (996,0,0), (997,3,2991), (998,1,5), (999,1,79), (1000,1,23),
  (1001,3,3003), (1002,1,7), (1003,1,5), (1004,2,5), (1005,1,19), (1006,1,43), (1007,2,277), (1008,1,5),
  (1009,1,7), (1010,2,47), (1011,1,13), (1012,1,31), (1013,1,5), (1014,2,5), (1015,1,83), (1016,1,7),
  (1017,2,89), (1018,1,5), (1019,1,41), (1020,1,11), (1021,3,3063), (1022,2,41), (1023,1,5), (1024,1,13),
  (1025,2,19), (1026,1,17), (1027,2,11), (1028,1,5), (1029,2,5), (1030,1,7), (1031,1,11), (1032,2,13),
  (1033,1,5), (1034,2,5), (1035,2,67), (1036,1,223), (1037,1,7), (1038,1,5), (1039,1,53), (1040,2,7),
  (1041,1,107), (1042,1,11), (1043,1,5), (1044,1,7), (1045,1,103), (1046,1,23), (1047,1,29), (1048,1,5),
  (1049,1,43), (1050,1,13), (1051,1,7), (1052,2,23), (1053,1,5), (1054,2,5), (1055,1,89), (1056,1,173),
  (1057,1,113), (1058,1,5), (1059,2,5), (1060,1,17), (1061,2,7), (1062,1,19), (1063,1,5), (1064,1,11),
  (1065,1,7), (1066,3,1599), (1067,3,3201), (1068,1,5), (1069,1,23), (1070,2,139), (1071,1,101), (1072,1,7),
  (1073,1,5), (1074,1,31), (1075,1,11), (1076,1,13), (1077,1,17), (1078,1,5), (1079,1,7), (1080,1,47),
  (1081,1,19), (1082,1,167), (1083,1,5), (1084,1,61), (1085,3,3255), (1086,1,7), (1087,2,241), (1088,1,5),
  (1089,1,13), (1090,2,269), (1091,2,17), (1092,1,23), (1093,1,5), (1094,1,17), (1095,2,31), (1096,2,7),
  (1097,1,11), (1098,1,5), (1099,1,71), (1100,1,7), (1101,1,41), (1102,1,13), (1103,1,5), (1104,1,197),
  (1105,1,29), (1106,2,89), (1107,1,7), (1108,1,5), (1109,2,5), (1110,2,7), (1111,1,17), (1112,4,417),
  (1113,1,5), (1114,1,7), (1115,1,13), (1116,3,837), (1117,2,7), (1118,1,5), (1119,1,11), (1120,1,37)
]

private theorem rows2_keys : rows2.map (·.1) = List.range' 921 200 := by
  decide +kernel

private theorem rows2_ok : rows2.all okRow = true := by
  decide +kernel
private def rows3 : List (ℕ × ℕ × ℕ) := [
  (1121,1,7), (1122,0,0), (1123,1,5), (1124,1,163), (1125,2,17), (1126,2,11), (1127,1,47), (1128,1,5),
  (1129,2,5), (1130,1,11), (1131,1,233), (1132,1,67), (1133,1,5), (1134,1,29), (1135,1,7), (1136,1,31),
  (1137,2,11), (1138,1,5), (1139,2,5), (1140,3,855), (1141,1,11), (1142,1,7), (1143,1,5), (1144,1,89),
  (1145,1,17), (1146,0,0), (1147,2,29), (1148,1,5), (1149,1,7), (1150,2,113), (1151,2,47), (1152,1,11),
  (1153,1,5), (1154,1,13), (1155,3,3465), (1156,1,7), (1157,1,19), (1158,1,5), (1159,2,5), (1160,2,193),
  (1161,1,23), (1162,1,17), (1163,1,5), (1164,1,59), (1165,2,97), (1166,1,97), (1167,1,13), (1168,1,5),
  (1169,2,5), (1170,1,7), (1171,2,79), (1172,1,101), (1173,1,5), (1174,1,11), (1175,2,13), (1176,1,19),
  (1177,1,7), (1178,1,5), (1179,1,17), (1180,1,13), (1181,1,83), (1182,2,53), (1183,1,5), (1184,1,7),
  (1185,1,11), (1186,2,41), (1187,1,227), (1188,1,5), (1189,2,5), (1190,1,239), (1191,1,7), (1192,1,29),
  (1193,1,5), (1194,1,37), (1195,1,19), (1196,1,11), (1197,3,3591), (1198,1,5), (1199,1,67), (1200,3,225),
  (1201,2,7), (1202,2,257), (1203,1,5), (1204,2,5), (1205,1,7), (1206,1,13), (1207,1,11), (1208,1,5),
  (1209,1,131), (1210,1,241), (1211,3,3633), (1212,1,7), (1213,1,5), (1214,1,19), (1215,2,7), (1216,2,107),
  (1217,3,3651), (1218,1,5), (1219,1,7), (1220,1,157), (1221,1,29), (1222,2,7), (1223,1,5), (1224,1,41),
  (1225,1,127), (1226,1,7), (1227,2,13), (1228,1,5), (1229,1,11), (1230,1,17), (1231,1,37), (1232,1,13),
  (1233,1,5), (1234,2,5), (1235,2,53), (1236,1,79), (1237,2,149), (1238,1,5), (1239,2,5), (1240,1,7),
  (1241,1,71), (1242,3,1863), (1243,1,5), (1244,1,211), (1245,1,13), (1246,0,0), (1247,1,7), (1248,1,5),
  (1249,1,167), (1250,1,29), (1251,1,11), (1252,1,19), (1253,1,5), (1254,1,7), (1255,1,107), (1256,0,0),
  (1257,2,7), (1258,1,5), (1259,1,223), (1260,1,31), (1261,1,7), (1262,1,11), (1263,1,5), (1264,1,17),
  (1265,1,41), (1266,1,67), (1267,1,61), (1268,1,5), (1269,2,5), (1270,3,1905), (1271,1,13), (1272,2,19),
  (1273,1,5), (1274,2,5), (1275,1,7), (1276,1,23), (1277,2,43), (1278,1,5), (1279,1,29), (1280,2,11),
  (1281,1,17), (1282,1,7), (1283,1,5), (1284,1,11), (1285,2,7), (1286,3,1929), (1287,1,163), (1288,1,5),
  (1289,1,7), (1290,1,19), (1291,1,31), (1292,2,7), (1293,1,5), (1294,1,179), (1295,1,11), (1296,1,7),
  (1297,1,13), (1298,1,5), (1299,1,23), (1300,2,37), (1301,1,197), (1302,2,11), (1303,1,5), (1304,1,53),
  (1305,1,37), (1306,1,11), (1307,1,43), (1308,1,5), (1309,1,19), (1310,1,7), (1311,2,127), (1312,1,71),
  (1313,1,5), (1314,2,5), (1315,1,17), (1316,1,181), (1317,1,7), (1318,1,5), (1319,2,5), (1320,2,7),
  (1321,2,29), (1322,1,23)
]

private theorem rows3_keys : rows3.map (·.1) = List.range' 1121 202 := by
  decide +kernel

private theorem rows3_ok : rows3.all okRow = true := by
  decide +kernel

private theorem row_sound {k tag w a : ℕ} (ht : 4 ≤ padicValNat 2 a) (h64 : a % 64 ≠ 32)
    (ha_pos : 0 < a) (hzp : (48 * k + 1).Prime) (hqp : (2 * (48 * k + 1) - 1).Prime)
    (hd : 2 * (48 * k + 1) - 1 ∣ 2 ^ a + 1) (hok : okRow (k, tag, w) = true) :
    48 * k + 1 ∈ ([32257, 33889, 39937, 43777, 44257, 44449, 45697, 47809, 53857, 55009, 59809, 60289] : List ℕ) := by
  set z := 48 * k + 1
  set q := 2 * z - 1
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : 2 < q := by have := hzp.two_le; omega
  have hsplit : a = 2 ^ padicValNat 2 a * (a / 2 ^ padicValNat 2 a) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hu_odd : Odd (a / 2 ^ padicValNat 2 a) := by
    rw [Nat.odd_iff]; by_contra hne
    have h2u : 2 ∣ a / 2 ^ padicValNat 2 a := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow : 2 ^ (padicValNat 2 a + 1) ∣ a := by
      rw [pow_succ]
      conv_rhs => rw [hsplit]
      exact Nat.mul_dvd_mul_left _ h2u
    have := (padicValNat_dvd_iff_le (Nat.ne_of_gt ha_pos)).mp hpow
    omega
  have hv2_ord : 2 ^ (padicValNat 2 a + 1) ∣ orderOf (2 : ZMod q) :=
    two_pow_v2_of_neg hqp hq2 hsplit hu_odd hd
  match tag with
  | 0 =>
    simp only [okRow, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hok ⊢
    omega
  | 1 =>
    have hc0 : 1 < w ∧ w ≤ 48 * k ∧ (48 * k + 1) % w = 0 := of_decide_eq_true (by simpa [okRow] using hok)
    have hc : 1 < w ∧ w < z ∧ z % w = 0 := ⟨hc0.1, by omega, hc0.2.2⟩
    rcases hzp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hc.2.2) with h | h <;> omega
  | 2 =>
    have hc : 1 < w ∧ w < q ∧ q % w = 0 := of_decide_eq_true (by simpa [okRow] using hok)
    rcases hqp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hc.2.2) with h | h <;> omega
  | 3 =>
    have hc : (q - 1) % w = 0 ∧ w % 2 = 1 ∧ powMod 2 (16 * w) q = 1 :=
      of_decide_eq_true (by simpa [okRow] using hok)
    have hpow1 : (2 : ZMod q) ^ (16 * w) = 1 := by
      have hm := hc.2.2; rw [powMod_eq] at hm
      have hcast : ((2 ^ (16 * w) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rwa [Nat.mod_eq_of_lt (by omega : 1 < q)])
      simpa using hcast
    have hdvd_o : 2 ^ (padicValNat 2 a + 1) ∣ 16 * w := dvd_trans hv2_ord (orderOf_dvd_of_pow_eq_one hpow1)
    have hcop : Nat.Coprime (2 ^ (padicValNat 2 a + 1)) w :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hc.2.1)).pow_left _
    have h32 : 2 ^ 5 ∣ 16 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 5 ≤ padicValNat 2 a + 1)) (hcop.dvd_of_dvd_mul_right hdvd_o)
    norm_num at h32
  | 4 =>
    have hc : (q - 1) % w = 0 ∧ w % 2 = 1 ∧ powMod 2 (32 * w) q = q - 1 :=
      of_decide_eq_true (by simpa [okRow] using hok)
    have hneg_w : (2 : ZMod q) ^ (32 * w) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_two_pow_add_one_of_powMod hc.2.2 (by omega))
    have h1_w : (2 : ZMod q) ^ (64 * w) = 1 := by
      have : 64 * w = (32 * w) * 2 := by ring
      rw [this, pow_mul, hneg_w]; norm_num
    have hne_w : (2 : ZMod q) ^ (32 * w) ≠ 1 := by
      rw [hneg_w]; intro heq
      have hz : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -heq
      exact (not_le.mpr hq2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    have hdvd_64 : 2 ^ (padicValNat 2 a + 1) ∣ 64 * w := dvd_trans hv2_ord (orderOf_dvd_of_pow_eq_one h1_w)
    have hcop : Nat.Coprime (2 ^ (padicValNat 2 a + 1)) w :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hc.2.1)).pow_left _
    have hle64 : 2 ^ (padicValNat 2 a + 1) ∣ 2 ^ 6 := by
      simpa using hcop.dvd_of_dvd_mul_right hdvd_64
    have ht_le : padicValNat 2 a ≤ 5 := by
      by_contra hgt; push Not at hgt
      have := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 7 ≤ padicValNat 2 a + 1)) hle64
      norm_num at this
    by_cases ht5 : padicValNat 2 a = 5
    · rw [ht5] at hsplit
      have huo := hu_odd; rw [ht5] at huo
      obtain ⟨v, hv⟩ := huo
      rw [hsplit, hv] at h64; omega
    · have ht4 : padicValNat 2 a = 4 := by omega
      have : ¬ 2 ^ 5 ∣ orderOf (2 : ZMod q) := by
        intro h5
        have hq_o := h5
        rw [ht4] at hv2_ord
        -- Wait: we also need 2^6 ∣ orderOf from 2^(32*w) = -1!
        have h6 : 2 ^ 6 ∣ orderOf (2 : ZMod q) :=
          two_pow_v2_of_neg hqp hq2 (t := 5) (u := w) (by ring) (Nat.odd_iff.mpr hc.2.1) (dvd_two_pow_add_one_of_powMod hc.2.2 (by omega))
        have h64_2a : 2 ^ 6 ∣ 2 ^ 5 * (a / 2 ^ 4) := by
          have : 2 * a = 2 ^ 5 * (a / 2 ^ 4) := by
            rw [ht4] at hsplit
            conv_lhs => rw [hsplit]
            ring
          rw [← this]; exact dvd_trans h6 (orderOf_dvd_of_pow_eq_one (by
            have han : (2 : ZMod q) ^ a = -1 := by
              apply eq_neg_of_add_eq_zero_left
              exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
            rw [mul_comm, pow_mul, han]; norm_num))
        have h2u : 2 ∣ a / 2 ^ 4 := by
          have : 2 ^ 5 * 2 ∣ 2 ^ 5 * (a / 2 ^ 4) := by simpa [← pow_succ] using h64_2a
          exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp this
        rw [ht4] at hu_odd
        exact (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr h2u)
      rw [ht4] at hv2_ord; exact absurd hv2_ord this
  | _ + 5 => simp [okRow] at hok

private theorem mem_candidates {z a : ℕ} (hzlo : 25000 ≤ z) (hzhi : z < 63473)
    (hzp : z.Prime) (hqp : (2 * z - 1).Prime) (hmod3 : z % 3 = 1)
    (ha16 : 16 ∣ a) (h64 : a % 64 ≠ 32) (hd : 2 * z - 1 ∣ 2 ^ a + 1) :
    z ∈ ([32257, 33889, 39937, 43777, 44257, 44449, 45697, 47809, 53857, 55009, 59809, 60289] : List ℕ) := by
  have ha_pos : 0 < a := by
    by_contra h0; push Not at h0
    have : a = 0 := by omega
    subst this; norm_num at hd
    have := Nat.le_of_dvd (by decide) hd; omega
  have ht4 : 4 ≤ padicValNat 2 a := (padicValNat_dvd_iff_le (Nat.ne_of_gt ha_pos)).mp (by simpa using ha16)
  have hsplit : a = 2 ^ padicValNat 2 a * (a / 2 ^ padicValNat 2 a) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hu_odd : Odd (a / 2 ^ padicValNat 2 a) := by
    rw [Nat.odd_iff]; by_contra hne
    have h2u : 2 ∣ a / 2 ^ padicValNat 2 a := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow : 2 ^ (padicValNat 2 a + 1) ∣ a := by
      rw [pow_succ]
      conv_rhs => rw [hsplit]
      exact Nat.mul_dvd_mul_left _ h2u
    have := (padicValNat_dvd_iff_le (Nat.ne_of_gt ha_pos)).mp hpow
    omega
  haveI : Fact (2 * z - 1).Prime := ⟨hqp⟩
  have hq2 : 2 < 2 * z - 1 := by omega
  have hv2_ord : 2 ^ (padicValNat 2 a + 1) ∣ orderOf (2 : ZMod (2 * z - 1)) :=
    two_pow_v2_of_neg hqp hq2 hsplit hu_odd hd
  have h32_dvd : 32 ∣ 2 * z - 2 := by
    have hflt : orderOf (2 : ZMod (2 * z - 1)) ∣ (2 * z - 1) - 1 := by
      have h20 : (2 : ZMod (2 * z - 1)) ≠ 0 := by
        intro he
        have : 2 * z - 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * z - 1)).mp (by simpa using he)
        have := Nat.le_of_dvd (by decide) this; omega
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h20)
    have h32o : 32 ∣ orderOf (2 : ZMod (2 * z - 1)) :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : 5 ≤ padicValNat 2 a + 1)) hv2_ord
    have hsub : (2 * z - 1) - 1 = 2 * z - 2 := by omega
    rw [hsub] at hflt
    exact dvd_trans h32o hflt
  have hmod16 : z % 16 = 1 := by obtain ⟨m, hm⟩ := h32_dvd; omega
  set k := z / 48
  have hz_eq : 48 * k + 1 = z := by omega
  have hmem_all : k ∈ (rows0 ++ rows1 ++ rows2 ++ rows3).map (·.1) := by
    simp only [List.map_append, rows0_keys, rows1_keys, rows2_keys, rows3_keys, List.mem_append, List.mem_range']
    by_cases h1 : k < 721
    · exact Or.inl (Or.inl (Or.inl ⟨k - 521, by omega, by omega⟩))
    · by_cases h2 : k < 921
      · exact Or.inl (Or.inl (Or.inr ⟨k - 721, by omega, by omega⟩))
      · by_cases h3 : k < 1121
        · exact Or.inl (Or.inr ⟨k - 921, by omega, by omega⟩)
        · exact Or.inr ⟨k - 1121, by omega, by omega⟩
  obtain ⟨row, hrow_mem, hrow_k⟩ := List.mem_map.mp hmem_all
  have hrow_ok : okRow row = true := by
    simp only [List.mem_append] at hrow_mem
    rcases hrow_mem with ((h | h) | h) | h
    · exact List.all_eq_true.mp rows0_ok row h
    · exact List.all_eq_true.mp rows1_ok row h
    · exact List.all_eq_true.mp rows2_ok row h
    · exact List.all_eq_true.mp rows3_ok row h
  have hres := row_sound (k := row.1) (tag := row.2.1) (w := row.2.2) ht4 h64 ha_pos
    (by rwa [hrow_k, hz_eq]) (by rwa [hrow_k, hz_eq]) (by rwa [hrow_k, hz_eq]) hrow_ok
  rwa [hrow_k, hz_eq] at hres

set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z a _ S hzS hzp hqp hzlo hzhi hmod3 ha16 h64 hthin hexcl hfor hq_dvd0
  have hmem := mem_candidates hzlo hzhi hzp hqp hmod3 ha16 h64 hq_dvd0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- z = 32257, forced r = 101377 violates thinness
    have hq_dvd : 64513 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 64513) (a := a) (h := 16128) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 101377 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 101377) (m := 16128) (by decide +kernel) (by omega)) hdvd hodd
    have hrS : 101377 ∈ S := hfor 101377 (by norm_num) (by omega) (by omega) (by omega) hr_dvd
    exact (pair_thin_contra hzS hrS (by decide) hthin (by norm_num)).elim
  · -- z = 33889, forced r = 65537 violates thinness
    have hq_dvd : 67777 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 67777) (a := a) (h := 5648) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 353] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 65537 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 65537) (m := 5648) (by decide +kernel) (by omega)) hdvd hodd
    have hrS : 65537 ∈ S := hfor 65537 (by norm_num) (by omega) (by omega) (by omega) hr_dvd
    exact (pair_thin_contra hzS hrS (by decide) hthin (by norm_num)).elim
  · -- z = 39937 (survivor 1)
    have hq_dvd : 79873 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 79873) (a := a) (h := 19968) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hdvd
      have hu_eq : a / 19968 = u := by rw [hu, Nat.mul_div_cancel_left _ (by omega)]
      rw [hu_eq] at hodd
      obtain ⟨v, hv⟩ := hodd
      rw [hu, hv]; omega
    · intro h5
      have hm : 99840 ∣ a := Nat.lcm_dvd hdvd h5
      have hmo : Odd (a / 99840) := odd_div_lcm_odd hdvd hodd h5 (by decide)
      have hr_dvd : 61441 ∣ 2 ^ a + 1 :=
        dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 61441) (m := 99840) (by decide +kernel) (by omega)) hm hmo
      have hrS : 61441 ∈ S := hfor 61441 (by norm_num) (by omega) (by omega) (by omega) hr_dvd
      exact pair_thin_contra hzS hrS (by decide) hthin (by norm_num)
  · -- z = 43777, killed by excluded r = 769
    have hq_dvd : 87553 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 87553) (a := a) (h := 10944) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 2, 2, 3, 3, 19] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 769 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 769) (m := 10944) (by decide +kernel) (by omega)) hdvd hodd
    exact absurd hr_dvd (hexcl 769 (by simp))
  · -- z = 44257, killed by excluded r = 193
    have hq_dvd : 88513 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 88513) (a := a) (h := 22128) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 3, 461] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 193 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 193) (m := 22128) (by decide +kernel) (by omega)) hdvd hodd
    exact absurd hr_dvd (hexcl 193 (by simp))
  · -- z = 44449, forced r = 65537 violates thinness
    have hq_dvd : 88897 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 88897) (a := a) (h := 7408) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 463] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 29633 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 29633) (m := 7408) (by decide +kernel) (by omega)) hdvd hodd
    have hrS : 29633 ∈ S := hfor 29633 (by norm_num) (by omega) (by omega) (by omega) hr_dvd
    exact (pair_thin_contra hzS hrS (by decide) hthin (by norm_num)).elim
  · -- z = 45697 (survivor 2)
    have hq_dvd : 91393 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 91393) (a := a) (h := 7616) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 2, 2, 7, 17] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hdvd
      have hu_eq : a / 7616 = u := by rw [hu, Nat.mul_div_cancel_left _ (by omega)]
      rw [hu_eq] at hodd
      obtain ⟨v, hv⟩ := hodd
      rw [hu, hv]; omega
    · intro k hkm hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
      rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hm : 22848 ∣ a := Nat.lcm_dvd hdvd hk
        have hmo : Odd (a / 22848) := odd_div_lcm_odd hdvd hodd hk (by decide)
        exact absurd (dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 769) (m := 22848) (by decide +kernel) (by omega)) hm hmo) (hexcl 769 (by simp))
      · have hm : 99008 ∣ a := Nat.lcm_dvd hdvd hk
        have hmo : Odd (a / 99008) := odd_div_lcm_odd hdvd hodd hk (by decide)
        exact absurd (dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 3329) (m := 99008) (by decide +kernel) (by omega)) hm hmo) (hexcl 3329 (by simp))
      · have hm : 175168 ∣ a := Nat.lcm_dvd hdvd hk
        have hmo : Odd (a / 175168) := odd_div_lcm_odd hdvd hodd hk (by decide)
        exact absurd (dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 11777) (m := 175168) (by decide +kernel) (by omega)) hm hmo) (hexcl 11777 (by simp))
      · have hm : 236096 ∣ a := Nat.lcm_dvd hdvd hk
        have hmo : Odd (a / 236096) := odd_div_lcm_odd hdvd hodd hk (by decide)
        exact absurd (dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 7937) (m := 236096) (by decide +kernel) (by omega)) hm hmo) (hexcl 7937 (by simp))
      · have hm : 418880 ∣ a := Nat.lcm_dvd hdvd hk
        have hmo : Odd (a / 418880) := odd_div_lcm_odd hdvd hodd hk (by decide)
        exact absurd (dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 14081) (m := 418880) (by decide +kernel) (by omega)) hm hmo) (hexcl 14081 (by simp))
      · have hm : 1195712 ∣ a := Nat.lcm_dvd hdvd hk
        have hmo : Odd (a / 1195712) := odd_div_lcm_odd hdvd hodd hk (by decide)
        have hrS : 40193 ∈ S := hfor 40193 (by norm_num) (by omega) (by omega) (by omega) (dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 40193) (m := 1195712) (by decide +kernel) (by omega)) hm hmo)
        exact pair_thin_contra hzS hrS (by decide) hthin (by norm_num)
      · have hm : 1378496 ∣ a := Nat.lcm_dvd hdvd hk
        have hmo : Odd (a / 1378496) := odd_div_lcm_odd hdvd hodd hk (by decide)
        have hrS : 46337 ∈ S := hfor 46337 (by norm_num) (by omega) (by omega) (by omega) (dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 46337) (m := 1378496) (by decide +kernel) (by omega)) hm hmo)
        exact pair_thin_contra hzS hrS (by decide) hthin (by norm_num)
  · -- z = 47809, killed by excluded r = 193
    have hq_dvd : 95617 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 95617) (a := a) (h := 11952) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 3, 3, 83] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 193 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 193) (m := 11952) (by decide +kernel) (by omega)) hdvd hodd
    exact absurd hr_dvd (hexcl 193 (by simp))
  · -- z = 53857, killed by excluded r = 193
    have hq_dvd : 107713 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 107713) (a := a) (h := 26928) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 3, 3, 11, 17] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 193 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 193) (m := 26928) (by decide +kernel) (by omega)) hdvd hodd
    exact absurd hr_dvd (hexcl 193 (by simp))
  · -- z = 55009, forced r = 65537 violates thinness
    have hq_dvd : 110017 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 110017) (a := a) (h := 3056) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 191] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr1_dvd : 61121 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 61121) (m := 3056) (by decide +kernel) (by omega)) hdvd hodd
    have hr2_dvd : 65537 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 65537) (m := 3056) (by decide +kernel) (by omega)) hdvd hodd
    have hr1S : 61121 ∈ S := hfor 61121 (by norm_num) (by omega) (by omega) (by omega) hr1_dvd
    have hr2S : 65537 ∈ S := hfor 65537 (by norm_num) (by omega) (by omega) (by omega) hr2_dvd
    have hsub : ({55009, 61121, 65537} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hpos3 : (0 : ℚ) ≤ ∏ t ∈ ({55009, 61121, 65537} : Finset ℕ), (1 + 5 / (t : ℚ)) :=
      Finset.prod_nonneg (fun t _ => add_nonneg (by norm_num) (by positivity))
    have h1rem3 : (1 : ℚ) ≤ ∏ t ∈ S \ ({55009, 61121, 65537} : Finset ℕ), (1 + 5 / (t : ℚ)) :=
      Finset.one_le_prod (fun t _ => le_add_of_nonneg_right (by positivity))
    have hle3 : (∏ t ∈ ({55009, 61121, 65537} : Finset ℕ), (1 + 5 / (t : ℚ))) ≤ ∏ t ∈ S, (1 + 5 / (t : ℚ)) := by
      rw [← Finset.prod_sdiff hsub, mul_comm]; exact le_mul_of_one_le_right hpos3 h1rem3
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at hle3
    norm_num at hle3; linarith
  · -- z = 59809, killed by excluded r = 449
    have hq_dvd : 119617 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 119617) (a := a) (h := 9968) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 7, 89] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 449 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 449) (m := 9968) (by decide +kernel) (by omega)) hdvd hodd
    exact absurd hr_dvd (hexcl 449 (by simp))
  · -- z = 60289, killed by excluded r = 769
    have hq_dvd : 120577 ∣ 2 ^ a + 1 := hq_dvd0
    have ⟨hdvd, hodd⟩ := two_pow_dvd_of_neg (q := 120577) (a := a) (h := 30144) (by norm_num) (by omega) (by omega) hq_dvd (by decide +kernel) [2, 2, 2, 2, 2, 2, 2, 3, 157] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide +kernel)
    have hr_dvd : 769 ∣ 2 ^ a + 1 :=
      dvd_two_pow_add_one_of_odd_mul (dvd_two_pow_add_one_of_powMod (r := 769) (m := 30144) (by decide +kernel) (by omega)) hdvd hodd
    exact absurd hr_dvd (hexcl 769 (by simp))

end OMA.P_Erdos1052_z25000_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1.H2 := OMA.P_Erdos1052_z25000_H2.solved
