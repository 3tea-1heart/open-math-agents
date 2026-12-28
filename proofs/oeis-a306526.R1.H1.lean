import OMAReductions.R_oeis_a306526_R1

-- Step oeis-a306526.R1.H1 from PR 390265.
-- Credit: @Falcury
-- Sources: https://oeis.org/A306526 and https://oeis.org/A306521
/-
For log n ≤ u ≤ v ≤ n the inequality log(v/u) ≤ v/u - 1 gives
  v - u ≤ (1 + 2/log log n) log n (F(v) - F(u)),   F(x) = x/log x.
Thus an interval of F-values controls the number of input integers.
Summing the widths up to d ≤ sqrt(F(n)) + 2 gives the upper bound.
For the reverse inequality apply the same bound to the closed gaps.
These have widths (2 - (b-a)) d + a. Index 0 covers the initial gap.
-/

open Filter Finset Real Topology

namespace PhaseCount
noncomputable def F (x : ℝ) := x / log x
noncomputable def amp (n : ℝ) := (1 + 2 / log (log n)) * log n

lemma amp_ge {n : ℝ} (hn : 2 ≤ log (log n)) (hl : 1 ≤ log n) : log n ≤ amp n := by
  unfold amp
  exact le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith)))

lemma spacing {u v n : ℝ} (hu : log n ≤ u) (hv : u ≤ v) (hn : v ≤ n)
    (hl : 1 ≤ log n) (hll : 2 ≤ log (log n)) :
    v - u ≤ amp n * (F v - F u) := by
  have lg : 0 < log n := by linarith
  have pu : 0 < u := lg.trans_le hu
  have pv := pu.trans_le hv
  have l1 := log_le_log lg hu
  have l2 := log_le_log pu hv
  have l3 := log_le_log pv hn
  have lpu : 0 < log u := by linarith
  have lpv : 0 < log v := by linarith
  have est : (log v - log u) * u ≤ v - u := by
    have H := log_le_sub_one_of_pos (div_pos pv pu)
    rw [log_div pv.ne' pu.ne'] at H
    exact (le_div_iff₀ pu).mp (by rw [sub_div, div_self pu.ne']; exact H)
  have diff : (v-u) * (log u-1) ≤ (log v * log u) * (F v - F u) := by
    rw [show (log v * log u) * (F v - F u) = log u * v - log v * u by
      unfold F; field_simp]
    linarith
  have pd : 0 ≤ F v - F u := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ log u - 1 by linarith)).trans diff) (mul_pos lpv lpu)
  have pa : 0 < log (log n) := by linarith
  have H : log u ≤ (1 + 2 / log (log n)) * (log u - 1) := by
    field_simp
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < log u - 1 by linarith)
  refine diff.trans ?_
  rw [mul_right_comm (amp n)]
  refine mul_le_mul_of_nonneg_right ?_ pd
  unfold amp
  rw [mul_comm _ (log n), mul_assoc]
  exact mul_le_mul l3 H lpu.le lg.le

lemma diam (s : Finset ℕ) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j : ℝ) - i ≤ z) : (s.card : ℝ) ≤ z+1 := by
  by_cases hs : s.Nonempty
  · have hh : s ⊆ Icc (s.min' hs) (s.max' hs) :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
    have hd := h _ (min'_mem s hs) _ (max'_mem s hs) (min'_le _ _ (max'_mem s hs))
    have hc := card_le_card hh
    rw [Nat.card_Icc] at hc
    have hn : s.card + s.min' hs ≤ s.max' hs + 1 := by
      have := min'_le s _ (max'_mem s hs)
      omega
    have hn' : (s.card : ℝ) + s.min' hs ≤ s.max' hs + (1:ℝ) := by exact_mod_cast hn
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]; linarith
end PhaseCount

namespace PhaseCount

lemma sum_width (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ d ∈ range m, (w*(d:ℝ) + 5) ≤ w/2 * (m:ℝ)^2 + 5*m := by
  have H : (∑ d ∈ range m, (d:ℝ))*2 ≤ (m:ℝ)*m := by
    have hh := (sum_range_id_mul_two m).le.trans
      (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    rw [← Nat.cast_sum]
    exact_mod_cast hh
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left H hw]

noncomputable def edge (a : ℝ) (d : ℕ) : ℝ := d * ((d:ℝ)-1) + a*d

lemma count (s : Finset ℕ) (n : ℕ) (a w : ℝ)
    (hl : 2 ≤ log n) (hll : 2 ≤ log (log n)) (hw : 0 ≤ w)
    (hs : ∀ b ∈ s, b ≤ n) (cover : ∀ b ∈ s, log n ≤ b →
      ∃ d : ℕ, (d:ℝ) ≤ √(F n) + 2 ∧ edge a d ≤ F b ∧ F b ≤ edge a d + w*d + 4) :
    (s.card : ℝ) ≤ amp n * (w/2 * (√(F n)+3)^2 + 7*(√(F n)+3)) := by
  classical
  let m := ⌊√(F n)⌋₊+3
  let short := s.filter (fun b : ℕ => (b:ℝ) < log n)
  let t (d : ℕ) := s.filter fun b : ℕ =>
    log n ≤ b ∧ edge a d ≤ F b ∧ F b ≤ edge a d + w*d + 4
  have H : s ⊆ short ∪ (range m).biUnion t := by
    intro b hb
    rcases lt_or_ge (b:ℝ) (log n) with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb,h⟩))
    obtain ⟨d,hd,h1,h2⟩ := cover b hb h
    have hh : (d:ℝ) < (m:ℝ) := by
      unfold m
      push_cast
      linarith [Nat.lt_floor_add_one (√(F n))]
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨d,mem_range.mpr (by exact_mod_cast hh),
      mem_filter.mpr ⟨hb,h,h1,h2⟩⟩))
  have A := amp_ge hll (show 1 ≤ log n by linarith)
  have An : 0 ≤ amp n := by linarith
  have U : (short.card:ℝ) ≤ log n + 1 := by
    apply diam _ (by linarith)
    intro i _ j hj _
    have hj' : (j:ℝ) < log n := (mem_filter.mp hj).2
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have V (d : ℕ) : ((t d).card : ℝ) ≤ amp n * (w*d + 5) := by
    have H' : ((t d).card : ℝ) ≤ amp n * (w*d + 4) + 1 := by
      apply diam _ (by positivity)
      intro i hi j hj hij
      obtain ⟨_,iL,il,_⟩ := mem_filter.mp hi
      obtain ⟨hj',_,_,ju⟩ := mem_filter.mp hj
      have jn : (j:ℝ) ≤ n := by exact_mod_cast hs j hj'
      exact (spacing iL (by exact_mod_cast hij) jn (by linarith) hll).trans
        (mul_le_mul_of_nonneg_left (by linarith) An)
    linarith
  have raw : s.card ≤ short.card + ∑ d ∈ range m, (t d).card :=
    (card_le_card H).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have rm : (m:ℝ) ≤ √(F n)+3 := by
    unfold m
    push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (F n))]
  calc
    _ ≤ (short.card:ℝ) + ∑ d ∈ range m, ((t d).card:ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast raw
    _ ≤ (log n+1) + ∑ d ∈ range m, amp n * (w*d + 5) :=
      add_le_add U (sum_le_sum (fun d _ => V d))
    _ ≤ (log n+1) + amp n * (w/2 * (m:ℝ)^2 + 5*m) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_width m hw) An)
    _ ≤ 2*amp n + amp n * (w/2 * (√(F n)+3)^2 + 5*(√(F n)+3)) := by
      apply add_le_add (by linarith)
      apply mul_le_mul_of_nonneg_left _ An
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg An (sqrt_nonneg (F n))]
end PhaseCount

namespace PhaseCount

def Good (a b x : ℝ) : Prop := ∃ d : ℕ, 2 ≤ d ∧ edge a d < x ∧ x < edge b d

lemma cut {a x y : ℝ} (ha : -(1/4:ℝ) ≤ a) (hy : x ≤ y) {d : ℕ} (hd : 2 ≤ d)
    (hx : edge a d < x) : (d:ℝ) ≤ √y + 2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have sq : ((d:ℝ)-2)^2 ≤ y := by
    unfold edge at hx
    nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg d)]
  linarith [Real.le_sqrt_of_sq_le sq]

lemma gap {a b x y : ℝ} (ha : -(1/4:ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hy : x ≤ y) (miss : ¬ Good a b x) :
    ∃ d : ℕ, (d:ℝ) ≤ √y + 2 ∧ edge b d ≤ x ∧ x ≤ edge b d + (2-(b-a))*d + 4 := by
  classical
  have ex : ∃ k : ℕ, 2 ≤ k ∧ x ≤ edge a k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (x + 4)
    refine ⟨k, ?_, ?_⟩
    · exact_mod_cast (show (2:ℝ) ≤ k by linarith)
    · unfold edge
      nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k)]
  let k := Nat.find ex
  have hk : 2 ≤ k ∧ x ≤ edge a k := Nat.find_spec ex
  by_cases h : k = 2
  · rw [h] at hk
    refine ⟨0, by simp; positivity, by simpa [edge] using hx, ?_⟩
    have := hk.2
    norm_num [edge] at this ⊢
    linarith
  let d := k-1
  have hd : 2 ≤ d := by unfold d; omega
  have hn := Nat.find_min ex (show d < k by unfold d; omega)
  have he : edge a d < x := lt_of_not_ge (fun hh => hn ⟨hd,hh⟩)
  refine ⟨d, cut ha hy hd he, le_of_not_gt (fun hm => miss ⟨d,hd,he,hm⟩), hk.2.trans ?_⟩
  rw [show k = d+1 by unfold d; omega]
  unfold edge
  push_cast
  linarith

lemma windowSum (n : ℕ) {a b : ℝ} (ha : -(1/4:ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hl : 2 ≤ log n) (hll : 2 ≤ log (log n)) (s : Finset ℕ)
    (hs : ∀ i, i ∈ s ↔ 2 ≤ i ∧ i ≤ n ∧ Good a b (F i)) :
    let upper := fun w : ℝ => amp n * (w/2 * (√(F n)+3)^2 + 7*(√(F n)+3))
    (n:ℝ) ≤ s.card + upper (2-(b-a)) ∧ (s.card:ℝ) ≤ upper (b-a) := by
  have inc (i : ℕ) (hin : i ≤ n) (hi : log n ≤ i) : F i ≤ F n := by
    have hv : (i:ℝ) ≤ n := by exact_mod_cast hin
    have A := amp_ge hll (show 1 ≤ log n by linarith)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((sub_nonneg.mpr hv).trans (spacing hi hv le_rfl (by linarith) hll)) (by linarith))
  constructor
  · let t := range n \ s
    have tc : (n:ℝ) ≤ s.card + (t.card:ℝ) := by
      have sub : range n ⊆ s ∪ t := by
        intro i hi
        by_cases h : i ∈ s
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      rw [card_range] at this
      exact_mod_cast this
    have ht (i : ℕ) (h : i ∈ t) : i ≤ n := (mem_range.mp (mem_sdiff.mp h).1).le
    apply tc.trans
    apply add_le_add le_rfl
    apply count t n b _ hl hll (by linarith) ht
    intro i hi hlo
    have h2 : (2:ℝ) ≤ i := hl.trans hlo
    have h2' : 2 ≤ i := by exact_mod_cast h2
    have hx : 0 ≤ F i := div_nonneg (by positivity) (log_nonneg (by linarith))
    exact gap ha hab hb hx (inc i (ht i hi) hlo) (fun good =>
      (mem_sdiff.mp hi).2 ((hs i).mpr ⟨h2',ht i hi,good⟩))
  · apply count s n a _ hl hll (by linarith) (fun i h => ((hs i).mp h).2.1)
    intro i hi hlo
    obtain ⟨_,hin,d,hd,he,hu⟩ := (hs i).mp hi
    refine ⟨d,cut ha (inc i hin hlo) hd he,he.le,?_⟩
    unfold edge at hu ⊢
    linarith
end PhaseCount

namespace PhaseCount

noncomputable def U (w : ℝ) (n : ℕ) :=
  amp n * (w/2 * (√(F n)+3)^2 + 7*(√(F n)+3)) / n

lemma root_top : Tendsto (fun n : ℕ => √(F n)) atTop atTop := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (log_pos hx) (by linarith)
  have ht : Tendsto F atTop atTop := by
    change Tendsto (fun x : ℝ => x / log x) atTop atTop
    simpa only [Pi.inv_def, inv_div] using h.inv_tendsto_nhdsGT_zero
  exact tendsto_sqrt_atTop.comp (ht.comp tendsto_natCast_atTop_atTop)

lemma log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma normalized (w : ℝ) : Tendsto (U w) atTop (𝓝 (w/2)) := by
  have ll := (tendsto_log_atTop.comp log_top).const_div_atTop (2:ℝ)
  have t3 := root_top.const_div_atTop (3:ℝ)
  have t1 := root_top.const_div_atTop (1:ℝ)
  have m : Tendsto (fun n : ℕ => 1 + 3 / √(F n)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add t3
  have r : Tendsto (fun n : ℕ => 1 + 2 / log (log n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add ll
  have b := r.mul (((tendsto_const_nhds (x := w/2)).mul (m.pow 2)).add
    (((tendsto_const_nhds (x := (7:ℝ))).mul m).mul t1))
  simp only [one_pow,mul_one,mul_zero,add_zero,one_mul] at b
  refine b.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := log_pos hn'
  have hx : 0 < F n := div_pos (by linarith) hp
  have hs : 0 < √(F n) := sqrt_pos.2 hx
  have e : (n:ℝ) = (√(F n))^2 * log n := by
    rw [sq_sqrt hx.le, F, div_mul_cancel₀ _ hp.ne']
  change (1+2/log (log n))*(w/2*(1+3/√(F n))^2+7*(1+3/√(F n))*(1/√(F n))) = U w n
  unfold U amp
  rw [div_eq_mul_inv _ (n:ℝ), congrArg Inv.inv e]
  field_simp

lemma density (a b : ℝ) (ha : -(1/4:ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun n : ℕ => ({i : ℕ | 2 ≤ i ∧ i ≤ n ∧ Good a b (F i)}.ncard:ℝ) / n)
      atTop (𝓝 ((b-a)/2)) := by
  classical
  have lower := (tendsto_const_nhds (x := (1:ℝ))).sub (normalized (2-(b-a)))
  rw [show (1:ℝ) - (2-(b-a))/2 = (b-a)/2 by ring] at lower
  have pair : ∀ᶠ n : ℕ in atTop,
      1-U (2-(b-a)) n ≤ ({i : ℕ | 2 ≤ i ∧ i ≤ n ∧ Good a b (F i)}.ncard:ℝ) / n ∧
      ({i : ℕ | 2 ≤ i ∧ i ≤ n ∧ Good a b (F i)}.ncard:ℝ) / n ≤ U (b-a) n := by
    filter_upwards [log_top.eventually (eventually_ge_atTop 2),
      (tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop 2),
      eventually_gt_atTop (0:ℕ)] with n hl hll hn
    let s := (Icc 2 n).filter (fun i : ℕ => Good a b (F i))
    have hs (i : ℕ) : i ∈ s ↔ 2 ≤ i ∧ i ≤ n ∧ Good a b (F i) := by
      simp only [s,mem_filter,mem_Icc,and_assoc]
    have eq : {i : ℕ | 2 ≤ i ∧ i ≤ n ∧ Good a b (F i)} = (s : Set ℕ) :=
      Set.ext (fun i => (hs i).symm)
    rw [eq, Set.ncard_coe_finset]
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨l,u⟩ := windowSum n ha hab hb hl hll s hs
    unfold U
    constructor
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ nn, one_mul]
      exact l
    · exact div_le_div_of_nonneg_right u nn.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (normalized (b-a))
    (pair.mono fun _ h => h.1) (pair.mono fun _ h => h.2)

end PhaseCount

theorem OMA.solution : OMA.R_oeis_a306526_R1.H1 := PhaseCount.density

