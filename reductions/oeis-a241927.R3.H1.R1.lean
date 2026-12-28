import OMAReductions.R_oeis_a241927_R3

-- Reduction oeis-a241927.R3.H1.R1
-- Source: https://oeis.org/A241927, conjecture of Vladimir Shevelev
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225935 (26 classes)
-- Credit: @kumagi
-- The real series identity adapts Michael Stoll's proof of LSeries_residueClass_lower_bound
-- in Mathlib (copyright 2024 Michael Stoll, Apache 2.0).
-- Source: Mathlib/NumberTheory/LSeries/PrimesInAP.lean

namespace OMA.R_oeis_a241927_R3_H1_R1
open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology Finset

/- The polynomial is nonpositive outside (1/3,1/2) for nonnegative x.
At x = p^(-1/t), its positive part can only come from primes in (2^t,3^t).
Its integral after division by x is 57959/272. -/
set_option maxHeartbeats 1600000 in
lemma test_poly :
    ∃ c : ℕ → ℝ, (∑ j ∈ range 17, c j / (↑j+1)) = 57959/272 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1/3 ∨ 1/2 ≤ x →
        (∑ j ∈ range 17, c j * x^(j+1)) ≤ 0 := by
  let c : ℕ → ℝ := fun j =>
    ([-6724, 1255256, -84902313, 2672485131, -46759327683, 504206677755, -3579880672731,
      17496757453263, -60665851480707, 152101543397661, -278397944905509, 371973039968673,
      -358737592828329, 243130400646705, -109850223682485, 29707350698025, -3637634779350] :
      List ℝ).getD j 0
  refine ⟨c,?_,?_⟩
  · norm_num [sum_range_succ,c,List.getD]
  intro x hx h
  have he : (∑ j ∈ range 17, c j * x^(j+1)) =
      x * ((1-2*x)*(3*x-1)) *
        (778635*x^7 - 2854995*x^6 + 4078503*x^5 - 2830113*x^4 +
          962511*x^3 - 141867*x^2 + 7449*x - 82)^2 := by
    norm_num [sum_range_succ,c,List.getD]
    ring
  rw [he]
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply mul_nonpos_of_nonneg_of_nonpos hx
  rcases h with h|h
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

variable {q : ℕ} [NeZero q] {a : ZMod q}

open Complex LSeries in
lemma real_series (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    ∑' n, residueClass a n / (n : ℝ)^x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x-1) := by
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hx,
    eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
    LSeries, term]
  refine tsum_congr fun n => ?_
  split_ifs with hn
  · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
  · rfl

lemma moment (ha : IsUnit a) (j : ℕ) :
    Tendsto (fun t : ℕ => (∑' n, residueClass a n / (n:ℝ)^(1 + (↑j+1)/(t:ℝ))) / t)
      atTop (𝓝 ((q.totient : ℝ)⁻¹/(↑j+1))) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun t : ℕ => (1:ℝ) + (↑j+1)/(t:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (j:ℝ)+1)).div_atTop ht)
  have hcont : ContinuousOn (fun x : ℝ => (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ => trivial) |>.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hx.1
  have hmem : ∀ᶠ t : ℕ in atTop, (1:ℝ)+(↑j+1)/(t:ℝ) ∈ Set.Icc (1:ℝ) 2 := by
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with t h
    exact ⟨le_add_of_nonneg_right (by positivity),le_of_lt h⟩
  have hh := (hcont.continuousWithinAt (show (1:ℝ) ∈ Set.Icc (1:ℝ) 2 by norm_num)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim,hmem⟩)
  have hh' := (hh.div_atTop ht).add (tendsto_const_nhds (x := (q.totient : ℝ)⁻¹/(↑j+1)))
  rw [zero_add] at hh'
  apply hh'.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht'
  simp only [Function.comp_apply]
  rw [real_series ha (by exact lt_add_of_pos_right _ (by positivity)),add_sub_cancel_left,add_div]
  field_simp

omit [NeZero q] in
lemma weighted_sum (a : ZMod q) (c : ℕ → ℝ) (t : ℕ) (ht : 0 < t) :
    HasSum (fun n : ℕ => residueClass a n / (n:ℝ) *
        (∑ j ∈ range 17, c j * ((n:ℝ)^((t:ℝ)⁻¹))⁻¹^(j+1)))
      (∑ j ∈ range 17, c j *
        (∑' n, residueClass a n / (n:ℝ)^(1 + (↑j+1)/(t:ℝ)))) := by
  have hh (j : ℕ) : Summable fun n : ℕ => residueClass a n / (n:ℝ)^(1 + (↑j+1)/(t:ℝ)) := by
    have hx : (1:ℝ) < 1 + (↑j+1)/(t:ℝ) := lt_add_of_pos_right _ (by positivity)
    exact LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx
  have hs := hasSum_sum (s := range 17) (fun j _ => (hh j).hasSum.mul_left (c j))
  apply hs.congr_fun
  intro n
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0:ℝ) < n := by positivity
  rw [Real.rpow_add hp, Real.rpow_one, inv_pow, ← Real.rpow_mul_natCast hp.le,
      Nat.cast_add, Nat.cast_one, show (↑j+1)/(t:ℝ) = (t:ℝ)⁻¹*(↑j+1) by ring]
  ring

omit [NeZero q] in
lemma localized (P : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ x : ℝ, 0 ≤ x → x ≤ 1/3 ∨ 1/2 ≤ x → P x ≤ 0)
    (hbound : ∀ x ∈ Set.Icc (0:ℝ) 1, P x ≤ M)
    (a : ZMod q) (t : ℕ) (ht : 0 < t) (n : ℕ) :
    residueClass a n / (n:ℝ) * P ((n:ℝ)^((t:ℝ)⁻¹))⁻¹ ≤
      M * ((if n.Prime then 0 else residueClass a n) / n) +
      if n ∈ (Ioo (2^t) (3^t)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)
        then M * (t * Real.log 3) / (2:ℝ)^t else 0 := by
  have hr := residueClass_nonneg a n
  by_cases hn : n=0
  · simp [hn]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn' : (0:ℝ) < n := by positivity
  let z := (n:ℝ)^((t:ℝ)⁻¹)
  have hz : 1 ≤ z := Real.one_le_rpow h1 (by positivity)
  have hz' : 0 < z := by linarith
  have hzpow : z^t = n := by
    unfold z
    rw [← Real.rpow_mul_natCast hn'.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hB := hbound z⁻¹ ⟨by positivity,inv_le_one_of_one_le₀ hz⟩
  have hle := mul_le_mul_of_nonneg_left hB (div_nonneg hr hn'.le)
  simp only [mem_filter,mem_Ioo]
  split_ifs with hp he he
  · rw [zero_div,mul_zero,zero_add]
    apply hle.trans
    rw [mul_comm, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hM
    apply (div_le_div_of_nonneg_left hr (by positivity : (0:ℝ) < 2^t) (by exact_mod_cast he.1.1.le : (2:ℝ)^t ≤ n)).trans
    apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 2^t)
    have hlog := Real.log_le_log hn' (show (n:ℝ) ≤ 3^t by exact_mod_cast he.1.2.le)
    rw [Real.log_pow] at hlog
    exact (residueClass_le a n).trans (vonMangoldt_le_log.trans hlog)
  · rw [zero_div,mul_zero,zero_add]
    by_cases hna : (n : ZMod q) = a
    · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      apply hP _ (by positivity)
      by_cases h2 : n ≤ 2^t
      · right
        have h2' : z ≤ 2 := by
          apply le_of_not_gt
          intro h
          have hpow := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 2) ht.ne'
          rw [hzpow] at hpow
          exact hpow.not_ge (by exact_mod_cast h2)
        simpa only [one_div] using one_div_le_one_div_of_le hz' h2'
      left
      have h3 : 3^t ≤ n := le_of_not_gt fun h => he ⟨⟨lt_of_not_ge h2,h⟩,hp,hna⟩
      have h3' : 3 ≤ z := by
        apply le_of_not_gt
        intro h
        have hpow := pow_lt_pow_left₀ h hz'.le ht.ne'
        rw [hzpow] at hpow
        exact hpow.not_ge (by exact_mod_cast h3)
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) h3'
    simp [residueClass,hna]
  · exact (hp he.2.1).elim
  · rw [add_zero,mul_comm M]
    exact hle

/-- Simultaneous scales are important here. Mere infinitude in
each progression would not give enough collisions between sums. -/
theorem many_primes (ha : IsUnit a) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      2^t ≤ C * ((Ioo (2^t) (3^t)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card := by
  obtain ⟨c,hc,hneg⟩ := test_poly
  let P := fun x : ℝ => ∑ j ∈ range 17, c j * x^(j+1)
  have cont : Continuous P := by unfold P; fun_prop
  obtain ⟨M,hM⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image
    (cont.continuousOn : ContinuousOn P (Set.Icc (0:ℝ) 1)))
  have hbound (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : P x ≤ M := hM _ ⟨x,hx,rfl⟩
  have hm : 0 ≤ M := by simpa [P] using hbound 0 (by simp)
  let F := fun j t : ℕ => ∑' n, residueClass a n / (n:ℝ)^(1 + (↑j+1)/(t:ℝ))
  let B := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n:ℝ)
  let R := (q.totient : ℝ)⁻¹
  have hr : 0 < R := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q.totient))
  have hlim : Tendsto (fun t : ℕ => ∑ j ∈ range 17, c j * (F j t / t))
      atTop (𝓝 (R * (57959/272))) := by
    rw [← hc,mul_sum]
    apply tendsto_finsetSum
    intro j _
    rw [show R * (c j / (↑j+1)) = c j * (R/(↑j+1)) by ring]
    exact (moment ha j).const_mul _
  have hzero : Tendsto (fun t : ℕ => M*B / (t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨C,hC⟩ := exists_nat_gt (M * Real.log 3 / R)
  have hcp : 0 < C := by
    have hpos : (0:ℝ) < C := lt_of_le_of_lt (by positivity) hC
    exact_mod_cast hpos
  refine ⟨C,hcp,?_⟩
  filter_upwards [eventually_gt_atTop 0,(hlim.sub hzero).eventually
      (lt_mem_nhds (show R < R*(57959/272)-0 by linarith))] with t ht h
  let S := (Ioo (2^t) (3^t)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)
  let w := M * (t * Real.log 3) / (2:ℝ)^t
  have hfin : HasSum (fun n : ℕ => if n ∈ S then w else 0) (S.card * w) := by
    have hh : HasSum (fun n : ℕ => if n ∈ S then w else 0)
        (∑ n ∈ S, if n ∈ S then w else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn => if_neg hn
    simpa [sum_ite_mem,nsmul_eq_mul] using hh
  have hbig : (∑ j ∈ range 17, c j * F j t) ≤ M*B + S.card*w := by
    have hl := weighted_sum a c t ht
    have hu := ((summable_residueClass_non_primes_div a).hasSum.mul_left M).add hfin
    rw [← hl.tsum_eq, ← hu.tsum_eq]
    exact hl.summable.tsum_le_tsum (fun n => localized P M hm hneg hbound a t ht n) hu.summable
  change R < (∑ j ∈ range 17, c j * (F j t / t)) - M*B / t at h
  simp_rw [← mul_div_assoc] at h
  rw [← sum_div, ← sub_div, lt_div_iff₀ (by positivity)] at h
  have hh : R * t < S.card * w := by linarith
  unfold w at hh
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)] at hh
  rw [div_lt_iff₀ hr] at hC
  have ht' : (0:ℝ) < t := by positivity
  have key : (2:ℝ)^t < C * (S.card:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hr ht').le
    calc
      _ < _ := hh
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hC.le (show 0 ≤ (S.card:ℝ)*t by positivity)
        linarith
  exact_mod_cast key.le

lemma supply (C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, (C*D)^4 * (2*3^t)^5 < (2^t*2^t)^4 := by
  have hh := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<256/243)
  filter_upwards [hh.eventually (eventually_gt_atTop (↑(((C*D)^4 * 2^5) : ℕ) : ℝ))] with t ht
  change (↑(((C*D)^4 * 2^5) : ℕ) : ℝ) < ((256:ℝ)/243)^t at ht
  rw [div_pow,lt_div_iff₀ (by positivity)] at ht
  have h : (C*D)^4 * 2^5 * 243^t < 256^t := by exact_mod_cast ht
  rw [mul_pow 2 _ 5, ← mul_assoc, ← pow_mul, Nat.mul_comm t 5, pow_mul,
    ← mul_pow 2 2 t, ← pow_mul (2*2), Nat.mul_comm t 4, pow_mul]
  exact h

lemma peak (S : Finset (ℕ × ℕ)) (Y : ℕ) (hy : 0 < Y)
    (hs : ∀ v ∈ S, v.1+v.2 < Y) (hl : Y^5 < S.card^4) :
    ∃ n < Y, ∃ T ⊆ S, n < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=n := by
  let f := fun v : ℕ × ℕ => v.1+v.2
  let F := fun n => S.filter fun v => f v=n
  obtain ⟨n,hn,hmax⟩ := exists_max_image (range Y) (fun n => (F n).card)
    (nonempty_range_iff.mpr hy.ne')
  refine ⟨n,mem_range.mp hn,F n,filter_subset _ _,?_,fun v hv => (mem_filter.mp hv).2⟩
  have hh : S.card ≤ Y*(F n).card := by
    calc
      _ = ∑ i ∈ range Y, (F i).card := card_eq_sum_card_fiberwise
        (f := f) (fun v hv => mem_range.mpr (hs v hv))
      _ ≤ ∑ _i ∈ range Y, (F n).card := sum_le_sum hmax
      _ = _ := by simp
  apply (mem_range.mp hn).trans
  by_contra! h
  have hw := Nat.pow_le_pow_left hh 4
  rw [mul_pow] at hw
  exact (hl.trans_le (hw.trans (Nat.mul_le_mul_left _ h))).not_ge (by rw [pow_succ Y 4])

/-- Discarding all pairs above the popular sums still leaves
too many pairs for every remaining fiber to be small, unless
the popular sums already number at least half the first set. -/
lemma peaks (A B : Finset ℕ) (Y : ℕ) (hy : 0 < Y)
    (hs : ∀ v ∈ A ×ˢ B, v.1+v.2 < Y)
    (hl : 2^4 * Y^5 < (A ×ˢ B).card^4) :
    ∃ G : Finset ℕ, A.card ≤ 2*G.card ∧ ∀ n ∈ G, n < Y ∧
      ∃ T ⊆ A ×ˢ B, n < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=n := by
  let S := A ×ˢ B
  let G := (range Y).filter fun n =>
    ∃ T ⊆ S, n < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=n
  refine ⟨G,?_,fun n h => ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
  by_contra! hc
  let U := S.filter fun v => v.1+v.2 ∈ G
  have hu : U.card ≤ (G ×ˢ B).card := by
    apply card_le_card_of_injOn (fun v => (v.1+v.2,v.2))
    · intro v hv
      exact mem_product.mpr ⟨(mem_filter.mp hv).2,(mem_product.mp (mem_filter.mp hv).1).2⟩
    intro v _ w _ he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact Prod.ext (by omega) h2
  have hleft : S.card ≤ 2*(S \ U).card := by
    have htot := card_sdiff_add_card_eq_card (show U ⊆ S from filter_subset _ _)
    have h2 : 2*U.card ≤ S.card := by
      apply (Nat.mul_le_mul_left _ hu).trans
      unfold S
      rw [card_product,card_product,← mul_assoc]
      exact Nat.mul_le_mul_right _ hc.le
    omega
  have hsize : Y^5 < (S \ U).card^4 := by
    have h := hl.trans_le (Nat.pow_le_pow_left hleft 4)
    rw [mul_pow] at h
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  obtain ⟨n,hn,T,ht,hc',he⟩ := peak _ _ hy (fun v hv => hs v (mem_sdiff.mp hv).1) hsize
  have hg : n ∈ G := mem_filter.mpr ⟨mem_range.mpr hn,T,ht.trans sdiff_subset,hc',he⟩
  have hne : T.Nonempty := by by_contra! hh; simp [hh] at hc'
  obtain ⟨v,hv⟩ := hne
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (ht hv)
  exact h2 (mem_filter.mpr ⟨h1,by rw [he v hv]; exact hg⟩)

/-- On every sufficiently large scale there are at least 2^t/C sums
with more than their fourth root in ordered prime representations,
even with separate progression conditions on the two primes. -/
theorem many_pairs (Q r s : ℕ) [NeZero Q] (hr : r.Coprime Q) (hs : s.Coprime Q) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∃ G : Finset ℕ,
      2^t ≤ K*G.card ∧ ∀ n ∈ G, 2*2^t < n ∧ n < 2*3^t ∧ n%Q=(r+s)%Q ∧
      ∃ T : Finset (ℕ × ℕ), n < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=n ∧
        v.1.Prime ∧ v.2.Prime ∧ 2^t < v.1 ∧ 2^t < v.2 ∧
        v.1%Q=r%Q ∧ v.2%Q=s%Q := by
  obtain ⟨C,hC,h1⟩ := many_primes ((ZMod.isUnit_iff_coprime r Q).mpr hr)
  obtain ⟨D,hD,h2⟩ := many_primes ((ZMod.isUnit_iff_coprime s Q).mpr hs)
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [h1,h2,supply (2*C) D] with t ha hb hw
  let A := fun b : ℕ => (Ioo (2^t) (3^t)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod Q) = b)
  let S := A r ×ˢ A s
  have hprod : 2^t*2^t ≤ C*D*S.card := by
    unfold S
    rw [card_product, mul_mul_mul_comm]
    exact Nat.mul_le_mul ha hb
  have hsize : 2^4 * (2*3^t)^5 < S.card^4 := by
    have hh := hw.trans_le (Nat.pow_le_pow_left hprod 4)
    rw [mul_pow (C*D),show 2*C*D= C*D*2 by ring,mul_pow (C*D) 2,mul_assoc] at hh
    exact lt_of_mul_lt_mul_left hh (Nat.zero_le _)
  have info (v : ℕ × ℕ) (hv : v ∈ S) : 2*2^t < v.1+v.2 ∧ v.1+v.2 < 2*3^t ∧
      v.1.Prime ∧ v.2.Prime ∧ 2^t < v.1 ∧ 2^t < v.2 ∧ v.1%Q=r%Q ∧ v.2%Q=s%Q := by
    obtain ⟨h1,h2⟩ := mem_product.mp hv
    obtain ⟨hi,hp,hr'⟩ := mem_filter.mp h1
    obtain ⟨hj,hq,hs'⟩ := mem_filter.mp h2
    obtain ⟨h3,h4⟩ := mem_Ioo.mp hi
    obtain ⟨h5,h6⟩ := mem_Ioo.mp hj
    exact ⟨by omega,by omega,hp,hq,h3,h5,(ZMod.natCast_eq_natCast_iff ..).mp hr',
      (ZMod.natCast_eq_natCast_iff ..).mp hs'⟩
  obtain ⟨G,hg,hG⟩ := peaks (A r) (A s) _ (by positivity) (fun v hv => (info v hv).2.1) hsize
  refine ⟨G,?_,?_⟩
  · rw [mul_assoc]
    exact ha.trans (Nat.mul_le_mul_left _ hg)
  intro n hn'
  obtain ⟨hn,T,hT,hcard,hval⟩ := hG n hn'
  have ht : T.Nonempty := by
    by_contra! h
    simp [h] at hcard
  obtain ⟨v,hv⟩ := ht
  obtain ⟨hx,_,_,_,_,_,hu,hw⟩ := info v (hT hv)
  refine ⟨(hval v hv) ▸ hx,hn,?_,T,hcard,fun u h => ⟨hval u h,(info u (hT h)).2.2⟩⟩
  rw [← hval v hv]
  exact Nat.ModEq.add (show v.1 ≡ r [MOD Q] from hu) (show v.2 ≡ s [MOD Q] from hw)

/-- Split any even residue into two units, without assuming
the half-residue is a unit. -/
lemma unit_pair (m L : ℕ) (hl : 0 < L) :
    ∃ a b : ℕ, a.Coprime L ∧ b.Coprime L ∧
      a+b=2*m+L ∧ m ≤ a ∧ m ≤ b := by
  let F := L.primeFactors.filter fun p => ¬ p ∣ m
  let u := ∏ p ∈ F, p
  have he : u.primeFactors = F := Nat.primeFactors_prod fun _ h =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hp : 0 < u := prod_pos fun _ h => Nat.pos_of_mem_primeFactors (mem_filter.mp h).1
  have hu : u ≤ L := Nat.le_of_dvd hl
    ((prod_dvd_prod_of_subset F L.primeFactors (fun p => p) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd L))
  have hiff (p : ℕ) (h : p.Prime) (hd : p ∣ L) : p ∣ u ↔ ¬ p ∣ m := by
    have hf : p ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨h,hd,hl.ne'⟩
    have hh := congrArg (fun S : Finset ℕ => p ∈ S) he
    simp only [Nat.mem_primeFactors,h,true_and] at hh
    simpa [F,hf,hp.ne'] using hh.to_iff
  refine ⟨m+u,m+L-u,?_,?_,by omega,by omega,by omega⟩
  · apply Nat.coprime_of_dvd
    intro p h h1 h2
    have hx := hiff p h h2
    by_cases h3 : p ∣ m
    · exact hx.mp ((Nat.dvd_add_right h3).mp h1) h3
    exact h3 ((Nat.dvd_add_left (hx.mpr h3)).mp h1)
  apply Nat.coprime_of_dvd
  intro p h h1 h2
  have hx := hiff p h h2
  have h3 : p ∣ m ↔ p ∣ u := by
    have hh : p ∣ m+L ↔ p ∣ u := by
      simpa [Nat.sub_add_cancel (show u ≤ m+L by omega)] using (Nat.dvd_add_right h1 : p ∣ m+L-u+u ↔ p ∣ u)
    exact (Nat.dvd_add_left h2).symm.trans hh
  tauto

/-- Unconditional large multiplicities in every even progression. -/
theorem progression (Q m : ℕ) (hQ : 0 < Q) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∃ G : Finset ℕ,
      2^t ≤ K*G.card ∧ ∀ n ∈ G, 2*2^t < n ∧ n < 2*3^t ∧ n%Q=(2*m)%Q ∧
      ∃ T : Finset (ℕ × ℕ), n < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=n ∧
        v.1.Prime ∧ v.2.Prime ∧ 2^t < v.1 ∧ 2^t < v.2 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨r,s,hr,hs,hval,_,_⟩ := unit_pair m Q hQ
  obtain ⟨K,hK,hscale⟩ := many_pairs Q r s hr hs
  refine ⟨K,hK,?_⟩
  filter_upwards [hscale] with t h
  obtain ⟨G,hg,hG⟩ := h
  refine ⟨G,hg,?_⟩
  intro n hmemG
  obtain ⟨hn,hu,hmod,T,hc,ht⟩ := hG n hmemG
  rw [hval,Nat.add_mod_right] at hmod
  refine ⟨hn,hu,hmod,T,hc,?_⟩
  intro v hv
  obtain ⟨e,hp,hq,ha,hb,_⟩ := ht v hv
  exact ⟨e,hp,hq,ha,hb⟩

lemma wheel_size (n : ℕ) :
    n < n.sqrt.factorial * 2^n := by
  exact (Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))

lemma small_unit (n x : ℕ) (hn : 4 ≤ n) (hx : x.Prime) (hl : n.sqrt < x) :
    x.Coprime (n.sqrt.factorial * 2^n) := by
  have h2 : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  refine (hx.coprime_factorial_of_lt hl).mul_right (Nat.Coprime.pow_right n ?_)
  exact hx.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega

lemma ample (n : ℕ) : n < n.sqrt.factorial * 2^n * 4 :=
  (wheel_size n).trans_le (Nat.le_mul_of_pos_right _ (by decide))

lemma four_unit (x L : ℕ) (he : 2 ∣ L) (hx : x.Coprime L) : x.Coprime (L*4) := by
  have h := hx.of_dvd_right he
  exact hx.mul_right (h.mul_right h)

/-- For any even n, many pairs exist unconditionally with the desired
sum modulo M, but both residues can be above n. Their sum is n+M. -/
theorem carry (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    let M := n.sqrt.factorial * 2^n * 4
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∃ G : Finset ℕ,
      2^t ≤ K*G.card ∧ ∀ s ∈ G, 2*2^t < s ∧ s < 2*3^t ∧ s%M=n ∧
      ∃ T : Finset (ℕ × ℕ), s < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=s ∧
        v.1.Prime ∧ v.2.Prime ∧ 2^t < v.1 ∧ 2^t < v.2 ∧
        n < v.1%M ∧ n < v.2%M ∧ v.1%M+v.2%M=n+M := by
  intro M
  let L := n.sqrt.factorial * 2^n
  have hL : n < L := wheel_size n
  have hM : n < M := ample n
  have h2 : 2 ∣ L := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  obtain ⟨m,hm⟩ := he
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := unit_pair m L (by omega)
  have hr : (a+L).Coprime M := four_unit _ L h2 (by simpa using ha)
  have hs : (b+2*L).Coprime M := four_unit _ L h2 (by simpa using hb)
  have hsum : a+L+(b+2*L)=n+M := by change a+L+(b+2*L)=n+L*4; omega
  have : NeZero M := ⟨by omega⟩
  obtain ⟨K,hK,hscale⟩ := many_pairs M _ _ hr hs
  refine ⟨K,hK,?_⟩
  filter_upwards [hscale] with t h
  obtain ⟨G,hg,hG⟩ := h
  refine ⟨G,hg,?_⟩
  intro s hmemG
  obtain ⟨h1,h2,h3,T,hc,ht⟩ := hG s hmemG
  rw [hsum,Nat.add_mod_right,Nat.mod_eq_of_lt hM] at h3
  refine ⟨h1,h2,h3,T,hc,?_⟩
  intro v hv
  obtain ⟨e,hp,hq,hx,hy,hu,hw⟩ := ht v hv
  rw [Nat.mod_eq_of_lt (show a+L<M by omega)] at hu
  rw [Nat.mod_eq_of_lt (show b+2*L<M by omega)] at hw
  exact ⟨e,hp,hq,hx,hy,by omega,by omega,by omega⟩

/-- A test on one coordinate alone recovers a representation at n.
The second residue is forced by the sum. -/
lemma descend (n : ℕ) :
    let M := n.sqrt.factorial * 2^n * 4
    ∀ p r : ℕ, p.Prime → r.Prime → M < p → M < r → (p+r)%M=n →
      1 < p%M → p%M < n-1 →
      ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ n=x+y := by
  intro M p r hp hr hbp hbr he h1 h2
  have hm : n < M := ample n
  have hpr : p%M + r%M ≡ n [MOD M] := by
    unfold Nat.ModEq
    rw [← Nat.add_mod, he, Nat.mod_eq_of_lt hm]
  have heq : r%M = n-p%M := by
    have hh : r%M ≡ n-p%M [MOD M] := Nat.ModEq.add_left_cancel' (p%M)
      (by rw [Nat.add_sub_of_le (by omega : p%M ≤ n)]; exact hpr)
    unfold Nat.ModEq at hh
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt (by omega : n-p%M<M)] at hh
  have hp' (x : ℕ) (hx : x.Prime) (hb : M < x) (hl : 1 < x%M) (hu : x%M < n) :
      Nat.Prime (x%M) := by
    have hc : x.Coprime M := hx.coprime_iff_not_dvd.mpr fun h =>
      hb.not_ge (Nat.le_of_dvd (by omega) h)
    have hcop : (x%M).Coprime n.sqrt.factorial := by
      apply Nat.coprime_of_dvd
      intro d hd hd1 hd2
      have hd3 : d ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 _) _
      exact hd.ne_one (Nat.eq_one_of_dvd_coprimes hc ((Nat.dvd_mod_iff hd3).mp hd1) hd3)
    have hmin := (Nat.coprime_factorial_iff hl.ne').mp hcop
    by_contra h
    have hs := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hl) h
    exact hmin.not_ge (Nat.le_sqrt.mpr (by simpa [sq] using hs.trans hu.le))
  exact ⟨p%M,r%M,hp' p hp hbp h1 (by omega),hp' r hr hbr (by omega) (by omega),by omega⟩

/-- Exact alternative after the small-prime test. Either there is
no such lifted pair above M or there are large families on every
sufficiently large exponential scale. -/
theorem lift_iff (n : ℕ) (hn : 4 ≤ n) (hsmall : (∀ p ≤ n.sqrt, Nat.Prime p → ¬ Nat.Prime (n-p))) :
    (∃ x y : ℕ, x.Prime ∧ y.Prime ∧ n=x+y) ↔
    (let M := n.sqrt.factorial * 2^n * 4
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∃ G : Finset ℕ,
      2^t ≤ K*G.card ∧ ∀ s ∈ G, 2*2^t < s ∧ s < 2*3^t ∧ s%M=n ∧
      ∃ T : Finset (ℕ × ℕ), s < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=s ∧
        v.1.Prime ∧ v.2.Prime ∧ 2^t < v.1 ∧ 2^t < v.2 ∧
        1 < v.1%M ∧ v.1%M < n-1) := by
  let L := n.sqrt.factorial * 2^n
  let M := L*4
  have hm : n < M := ample n
  have hnz : NeZero M := ⟨by omega⟩
  constructor
  · rintro ⟨p,r,hp,hr,he⟩
    have h1 : n.sqrt < p := by
      by_contra! hl
      exact hsmall p hl hp (by rwa [he,Nat.add_sub_cancel_left])
    have h2 : n.sqrt < r := by
      by_contra! hl
      exact hsmall r hl hr (by rwa [he,Nat.add_sub_cancel])
    have hd : 2 ∣ L := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    have hu : p.Coprime M := four_unit _ L hd (small_unit n p hn hp h1)
    have hv : r.Coprime M := four_unit _ L hd (small_unit n r hn hr h2)
    obtain ⟨K,hK,hscale⟩ := many_pairs M p r hu hv
    refine ⟨K,hK,?_⟩
    filter_upwards [hscale] with t h
    obtain ⟨G,hg,hG⟩ := h
    refine ⟨G,hg,?_⟩
    intro s hmemG
    obtain ⟨hs,ht,heq,T,hc,hT⟩ := hG s hmemG
    rw [← he,Nat.mod_eq_of_lt hm] at heq
    refine ⟨hs,ht,heq,T,hc,?_⟩
    intro v hmem
    obtain ⟨e,hx,hy,hx',hy',hmod,_⟩ := hT v hmem
    rw [Nat.mod_eq_of_lt (show p < M by omega)] at hmod
    have := hp.two_le
    have := hr.two_le
    exact ⟨e,hx,hy,hx',hy',by change 1 < v.1%M; omega,by change v.1%M<n-1; omega⟩
  intro h
  have hpow : ∀ᶠ t : ℕ in atTop, M ≤ 2^t :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually (eventually_ge_atTop M)
  obtain ⟨K,_,hh⟩ := h
  obtain ⟨t,⟨G,hg,hG⟩,ht⟩ := (hh.and hpow).exists
  have hgne : G.Nonempty := by
    by_contra! hz
    simp [hz] at hg
  obtain ⟨s,hmemG⟩ := hgne
  obtain ⟨_,_,hmod,T,hc,hT⟩ := hG s hmemG
  have hne : T.Nonempty := by
    by_contra! h
    simp [h] at hc
  obtain ⟨v,hv⟩ := hne
  obtain ⟨e,hx,hy,hx',hy',h1,h2⟩ := hT v hv
  exact descend n v.1 v.2 hx hy (ht.trans_lt hx') (ht.trans_lt hy') (by rw [e]; exact hmod) h1 h2

/-- The 22 classes with a unit half-residue modulo 1365. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
    n%2730 ∈ ([16,226,256,436,562,646,802,856,1276,1348,1426,1486,
      1654,1696,1816,1894,1906,2116,2206,2326,2536,2596] : List ℕ) →
    (∀ p ≤ n.sqrt, Nat.Prime p → ¬ Nat.Prime (n-p)) →
    let M := n.sqrt.factorial * 2^n * 4
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∃ G : Finset ℕ,
      2^t ≤ K*G.card ∧ ∀ s ∈ G, 2*2^t < s ∧ s < 2*3^t ∧ s%M=n ∧
      ∃ T : Finset (ℕ × ℕ), s < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=s ∧
        v.1.Prime ∧ v.2.Prime ∧ 2^t < v.1 ∧ 2^t < v.2 ∧
        1 < v.1%M ∧ v.1%M < n-1

/-- The four classes requiring distinct unit residues in the two
prime progressions, modulo 2730. The half-residue is a nonunit modulo 1365. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
    n%2730 ∈ ([1036,1066,2200,2440] : List ℕ) →
    (∀ p ≤ n.sqrt, Nat.Prime p → ¬ Nat.Prime (n-p)) →
    let M := n.sqrt.factorial * 2^n * 4
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∃ G : Finset ℕ,
      2^t ≤ K*G.card ∧ ∀ s ∈ G, 2*2^t < s ∧ s < 2*3^t ∧ s%M=n ∧
      ∃ T : Finset (ℕ × ℕ), s < T.card^4 ∧ ∀ v ∈ T, v.1+v.2=s ∧
        v.1.Prime ∧ v.2.Prime ∧ 2^t < v.1 ∧ 2^t < v.2 ∧
        1 < v.1%M ∧ v.1%M < n-1

theorem main : H1 → H2 → OMA.R_oeis_a241927_R3.H1 := by
  intro h1 h2 n hn h
  change n%2730 ∈ ([16,226,256,436,562,646,802,856,1036,1066,1276,1348,1426,1486,
    1654,1696,1816,1894,1906,2116,2200,2206,2326,2440,2536,2596] : List ℕ) at h
  by_cases hs : (∀ p ≤ n.sqrt, Nat.Prime p → ¬ Nat.Prime (n-p))
  · apply (lift_iff n hn hs).mpr
    have hh : n%2730 ∈ ([16,226,256,436,562,646,802,856,1276,1348,1426,1486,
        1654,1696,1816,1894,1906,2116,2206,2326,2536,2596] : List ℕ) ∨
        n%2730 ∈ ([1036,1066,2200,2440] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      tauto
    exact hh.elim (fun h => h1 n hn h hs) (fun h => h2 n hn h hs)
  push Not at hs
  obtain ⟨p,hp,pr,qr⟩ := hs
  exact ⟨p,n-p,pr,qr,(Nat.add_sub_of_le (hp.trans (show n.sqrt ≤ n by nlinarith [Nat.sqrt_le n]))).symm⟩

theorem exact_reduction : (H1 ∧ H2) ↔ OMA.R_oeis_a241927_R3.H1 := by
  constructor
  · exact fun ⟨h1,h2⟩ => main h1 h2
  intro h
  constructor <;> intro n hn hm hs <;> apply (lift_iff n hn hs).mp <;> apply h n hn <;>
    change n%2730 ∈ ([16,226,256,436,562,646,802,856,1036,1066,1276,1348,1426,1486,
      1654,1696,1816,1894,1906,2116,2200,2206,2326,2440,2536,2596] : List ℕ) <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm ⊢ <;> tauto

end OMA.R_oeis_a241927_R3_H1_R1
