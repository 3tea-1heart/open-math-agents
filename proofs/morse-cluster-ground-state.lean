import OMAStatements.S_morse_cluster_ground_state

open Finset OMA.S_morse_cluster_ground_state

namespace MorseCounterexample

private abbrev Grid := ℕ × ℕ × ℕ
private abbrev Point := EuclideanSpace ℝ (Fin 3)

-- 剑桥团簇数据库的 38E，整体平移 (2,2,2)，以 10⁻¹⁵ 为坐标单位。
-- https://www-wales.ch.cam.ac.uk/~wales/CCD/jon/structures/Morse/points/38E
private def sites : Fin 38 → Grid :=
  ![(2000000782963265, 1999997459144313, 2079818368422682),
    (2271818519341332, 1163427200410923, 2453107354640793),
    (1288370247881006, 1482968896402678, 2453104845121944),
    (1288370231115954, 2517027597887744, 2453102630275670),
    (2271818492214908, 2836569325776342, 2453103770944242),
    (2879622960516095, 1999998272950299, 2453106690762463),
    (1742626647336347, 1207877505799173, 1599837942135938),
    (1167118551076234, 1999996417566794, 1599835177465533),
    (1742626621651315, 2792115348000259, 1599834548863123),
    (2673818266326700, 2489552858372732, 1599836925035873),
    (2673818282200923, 1510440025628669, 1599839022193806),
    (2000002613373976, 1999995346563750, 1093505064995041),
    (2969532986114190, 660994796642973, 1970125579535255),
    (2002679055595591, 346844893903240, 1970124458113889),
    (1026135866947326, 664142992609035, 1970121966215119),
    (428587259248237, 1486598064804803, 1970119095664796),
    (428587242600897, 2513396332596002, 1970116896369617),
    (1026135823631282, 3335851424172468, 1970116243693317),
    (2002679001990925, 3653149554551150, 1970117376352916),
    (2969532942696063, 3338999683170045, 1970119843527101),
    (3573069835051513, 2508302444519667, 1970122742844410),
    (3573069851533679, 1491692054868271, 1970124920318213),
    (2427291619079426, 684934955064876, 1128685906533034),
    (1473856796509388, 380685185792848, 1124994028001982),
    (881345306220319, 1187243333714691, 1128681961657107),
    (297359029624397, 1999995386393003, 1124988376250809),
    (881345279866242, 2812747473822588, 1128678479996170),
    (1473856744002077, 3619305625151304, 1124987091213576),
    (2427291576437634, 3315055902613125, 1128680273087301),
    (3377470086059040, 3000784190434488, 1124991948768062),
    (3382738958854856, 1999995444333336, 1128684862939501),
    (3377470118510342, 999206682250844, 1124996235939070),
    (1736913535895675, 1190286616494356, 614377531510653),
    (1148626443784752, 1999994306513068, 614374705451517),
    (1736913509640314, 2809702015612093, 614374062891167),
    (2688782003591921, 2500421210769391, 614376491826167),
    (2688782019818626, 1499567452209653, 614378635550904),
    (2000004459521146, 1999993215820849, 98712200774613)]

private def S : ℕ := 1000000000000000
-- M 是指数估计的分母，L 是逐对能量估计的分母。
private def M : ℕ := S * 2 ^ 40
private def L : ℕ := 1000000000000

private def gapSq (a b : ℕ) := (a - b + (b - a)) ^ 2

private def gridSq (a b : Grid) :=
  gapSq a.1 b.1 + gapSq a.2.1 b.2.1 + gapSq a.2.2 b.2.2

private def radius (i j : Fin 38) : ℕ := Nat.sqrt (gridSq (sites i) (sites j))

-- 对 exp(-6|1-r|) 给出向下舍入的定点下界，分母为 M。
private def offset (t : ℕ) := 6 * (if t < S then S - t else t + 1 - S)

private def squaring (v n : ℕ) : ℕ :=
  Nat.rec v (fun _ b => b ^ 2 / M) n

private def approx (t : ℕ) := squaring (M - offset t) 40

private def denom (t : ℕ) := if t < S then approx t else M

-- 势能等于 (exp(6(1-r)) - 1)² - 1。将平方项乘以 L 后向上取整。
private def loss (t : ℕ) := (M - approx t) ^ 2 * L / (denom t) ^ 2 + 1

private def credit (i j : Fin 38) := if i < j then L - loss (radius i j) else 0

set_option maxHeartbeats 4000000 in
private lemma checks : ∀ i j : Fin 38, i < j →
    0 < radius i j ∧ offset (radius i j) ≤ M ∧ 0 < approx (radius i j) ∧
    loss (radius i j) ≤ L := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma total : (∑ i, ∑ j, credit i j) = 157477108107212 := by
  simp_rw [← Fin.sum_ofFn]
  decide +kernel

private lemma s_pos : (0 : ℝ) < S := by norm_num [S]
private lemma m_pos : (0 : ℝ) < M := by
  unfold M
  push_cast
  exact mul_pos s_pos (by positivity)

private lemma l_pos : (0 : ℝ) < L := by norm_num [L]

private noncomputable def position (a : Grid) : Point :=
  WithLp.toLp 2 ![(a.1 : ℝ) / S, (a.2.1 : ℝ) / S, (a.2.2 : ℝ) / S]

private lemma gapSq_real (a b : ℕ) : (gapSq a b : ℝ) = ((a : ℝ) - b) ^ 2 := by
  unfold gapSq
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

private lemma grid_dist (a b : Grid) :
    (dist (position a) (position b) * (S : ℝ)) ^ 2 = gridSq a b := by
  rw [mul_pow, EuclideanSpace.dist_sq_eq]
  simp [position, gridSq, Fin.sum_univ_succ, Real.dist_eq, sq_abs, gapSq_real]
  have hs := s_pos
  field_simp
  ring

private noncomputable def points : Fin 38 → Point := position ∘ sites

private lemma radius_bounds (i j : Fin 38) :
    (radius i j : ℝ) ≤ dist (points i) (points j) * S ∧
    dist (points i) (points j) * S ≤ (radius i j : ℝ) + 1 := by
  have h := grid_dist (sites i) (sites j)
  have hp := mul_nonneg (dist_nonneg (x := points i) (y := points j)) s_pos.le
  constructor
  · apply (sq_le_sq₀ (by positivity) hp).mp
    rw [show (dist (points i) (points j) * (S : ℝ)) ^ 2 = _ from h]
    exact_mod_cast Nat.sqrt_le' (gridSq (sites i) (sites j))
  · apply (sq_le_sq₀ hp (by positivity)).mp
    rw [show (dist (points i) (points j) * (S : ℝ)) ^ 2 = _ from h]
    exact_mod_cast (Nat.lt_succ_sqrt' (gridSq (sites i) (sites j))).le

-- 每次平方向下取整时，除法丢弃的余数只会降低估计值。
private lemma squaring_le (v n : ℕ) (x : ℝ) (h : (v : ℝ) / M ≤ Real.exp x) :
    (squaring v n : ℝ) / M ≤ Real.exp (2 ^ n * x) := by
  induction n with
  | zero => simpa [squaring] using h
  | succ n ih =>
    rw [pow_succ, show (2 : ℝ) ^ n * 2 * x = 2 ^ n * x + 2 ^ n * x by ring,
      Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) ih)
    rw [div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right m_pos, le_div_iff₀ m_pos,
      ← pow_two]
    exact_mod_cast (show squaring v (n + 1) * M ≤ squaring v n ^ 2 from
      Nat.div_mul_le_self (squaring v n ^ 2) M)

private lemma approx_le (t : ℕ) (ha : offset t ≤ M) :
    (approx t : ℝ) / M ≤ Real.exp (-(offset t : ℝ) / S) := by
  have he : ((M - offset t : ℕ) : ℝ) / M ≤ Real.exp (-(offset t : ℝ) / M) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [Nat.cast_sub ha, sub_div, div_self m_pos.ne', neg_div]
    exact le_of_eq (by ring)
  have h := squaring_le _ 40 _ he
  rw [show (2 : ℝ) ^ 40 * (-(offset t : ℝ) / M) = -(offset t : ℝ) / S by
    unfold M
    push_cast
    have hs := s_pos
    field_simp
    ring] at h
  exact h

-- r < 1 时需要指数的上界，因而倒转 exp(-6(1-r)) 的正下界。
-- r ≥ 1 时直接使用 exp(6(1-r)) 的下界。
private lemma deviation (t : ℕ) (r : ℝ) (hr : (t : ℝ) ≤ r * S)
    (hu : r * S ≤ (t : ℝ) + 1) (ha : offset t ≤ M) (hb : 0 < approx t) :
    |Real.exp (6 * (1 - r)) - 1| ≤ ((M - approx t : ℕ) : ℝ) / denom t := by
  have hq := approx_le t ha
  have hM : (approx t : ℝ) ≤ M := by
    apply (div_le_one m_pos).mp
    exact hq.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) s_pos.le))
  rw [Nat.cast_sub (show approx t ≤ M by exact_mod_cast hM)]
  by_cases ht : t < S
  · have ht' : (t : ℝ) + 1 ≤ S := by exact_mod_cast Nat.succ_le_of_lt ht
    have hr' : r ≤ 1 := by nlinarith only [hu, ht', s_pos]
    have hex : 1 ≤ Real.exp (6 * (1 - r)) := Real.one_le_exp_iff.mpr (by linarith)
    have hlow : (approx t : ℝ) / M ≤ Real.exp (-(6 * (1 - r))) := by
      refine hq.trans (Real.exp_le_exp.mpr ((div_le_iff₀ s_pos).mpr ?_))
      rw [offset, if_pos ht, Nat.cast_mul, Nat.cast_sub ht.le]
      push_cast
      linarith
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ m_pos (Real.exp_pos _)] at hlow
    rw [abs_of_nonneg (sub_nonneg.mpr hex), denom, if_pos ht,
      le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < approx t)]
    linarith
  · have ht' : (S : ℝ) ≤ t := by exact_mod_cast le_of_not_gt ht
    have hr' : 1 ≤ r := by nlinarith only [hr, ht', s_pos]
    have hex : Real.exp (6 * (1 - r)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlow : (approx t : ℝ) / M ≤ Real.exp (6 * (1 - r)) := by
      refine hq.trans (Real.exp_le_exp.mpr ((div_le_iff₀ s_pos).mpr ?_))
      rw [offset, if_neg ht, Nat.cast_mul, Nat.cast_sub (show S ≤ t + 1 by omega)]
      push_cast
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hex), denom, if_neg ht, sub_div, div_self m_pos.ne']
    linarith

private lemma round_up (u d : ℕ) (hd : 0 < d) :
    ((u : ℝ) / d) ^ 2 ≤ ((u ^ 2 * L / d ^ 2 + 1 : ℕ) : ℝ) / L := by
  rw [div_pow, div_le_div_iff₀ (by positivity) l_pos]
  have h : u ^ 2 * L < (u ^ 2 * L / d ^ 2 + 1) * d ^ 2 :=
    (Nat.div_lt_iff_lt_mul (pow_pos hd 2)).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le

private lemma pair_bound (i j : Fin 38) (hij : i < j) :
    Real.exp (2 * 6 * (1 - dist (points i) (points j))) -
      2 * Real.exp (6 * (1 - dist (points i) (points j))) ≤ -(credit i j : ℝ) / L := by
  obtain ⟨_, ha, hb, hc⟩ := checks i j hij
  obtain ⟨hr, hu⟩ := radius_bounds i j
  have hd : 0 < denom (radius i j) := by
    unfold denom
    split
    · exact hb
    · exact_mod_cast m_pos
  have h := (pow_le_pow_left₀ (abs_nonneg _) (deviation _ _ hr hu ha hb) 2).trans
    (round_up _ _ hd)
  rw [sq_abs] at h
  change (Real.exp (6 * (1 - dist (points i) (points j))) - 1) ^ 2 ≤
    (loss (radius i j) : ℝ) / L at h
  rw [mul_assoc, two_mul, Real.exp_add, credit, if_pos hij,
    Nat.cast_sub hc, neg_div, sub_div, div_self l_pos.ne']
  linarith only [h]

private lemma distinct : Function.Injective points := by
  have hne (i j : Fin 38) (hij : i < j) : points i ≠ points j := by
    intro e
    have h := (radius_bounds i j).1
    rw [e, dist_self, zero_mul] at h
    exact (not_le_of_gt (show (0 : ℝ) < radius i j by exact_mod_cast (checks i j hij).1)) h
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => hne j i h e.symm)
    (le_of_not_gt fun h => hne i j h e)

private lemma energy_bound : morseEnergy points < -157.477108 := by
  have hp (i j : Fin 38) :
      (if i < j then Real.exp (2 * 6 * (1 - dist (points i) (points j))) -
        2 * Real.exp (6 * (1 - dist (points i) (points j))) else 0) ≤
        -(credit i j : ℝ) / L := by
    by_cases h : i < j
    · rw [if_pos h]
      exact pair_bound i j h
    · simp [credit, h]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hp i j
  simp only [← sum_div, sum_neg_distrib, ← Nat.cast_sum, total] at hs
  have hf (i : Fin 38) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  unfold morseEnergy
  simp_rw [hf, sum_filter]
  exact hs.trans_lt (by norm_num [L])

end MorseCounterexample

open MorseCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_morse_cluster_ground_state.main) := by
  intro h
  exact energy_bound.not_ge (h.1 (show morseEnergy points ∈
    {e : ℝ | ∃ x : Fin 38 → EuclideanSpace ℝ (Fin 3), Function.Injective x ∧ e = morseEnergy x}
    from ⟨points, distinct, rfl⟩))
