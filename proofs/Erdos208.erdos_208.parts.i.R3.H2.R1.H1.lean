import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

namespace Gap208
open Filter Finset

private def multiples (y H d : ℕ) : Finset ℕ :=
  (Ioc y (y+H)).filter (fun m => d^2 ∣ m)

private lemma count_multiples (y H d : ℕ) (hd : 0 < d) :
    ((multiples y H d).card : ℚ) ≤ H / (d : ℚ)^2 + 1 := by
  have h := Nat.Ioc_filter_modEq_card y (y+H) (show 0 < d^2 by positivity) 0
  simp only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_pow] at h
  have hc := congrArg (fun a : ℤ => (a : ℚ)) h
  simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_zero] at hc
  unfold multiples
  rw [hc]
  apply max_le _ (by positivity)
  refine (sub_le_sub (Int.floor_le _) (sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le)).trans ?_
  rw [add_div]
  exact le_of_eq (by ring)

private lemma small_sieve (y H N : ℕ) (hN : 2 ≤ N) :
    (((Icc 2 N).biUnion (multiples y H)).card : ℚ) ≤ 3 * H / 4 + N - H / (N : ℚ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Icc_self, singleton_biUnion]
    have h := count_multiples y H 2 (by decide)
    norm_num at h ⊢
    linarith
  | succ N hN ih =>
    have he : Icc 2 (N+1) = insert (N+1) (Icc 2 N) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, biUnion_insert]
    have hh : (H : ℚ) / (N+1 : ℚ)^2 ≤ H / (N : ℚ) - H / (N+1 : ℚ) := by
      have hn : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
      field_simp
      nlinarith
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add, Nat.cast_succ]
    have h := count_multiples y H (N+1) (by omega)
    rw [Nat.cast_succ] at h
    linarith only [h, hh, ih]

private lemma interval_sieve (y W N D : ℕ) (hW : W = 8*(D+1)) (hN : 2 ≤ N)
    (hb : ∀ j < N, ∀ T : Finset ℕ,
      (∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t) → T.card ≤ D) :
    ∃ m : ℕ, Squarefree m ∧ y < m ∧ m ≤ y+N*W := by
  classical
  by_contra hno
  have hw : 0 < W := by omega
  let T := fun j => (Icc 1 W).filter (fun t => ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t)
  let F := fun j => (T j).image (fun t => y+j*W+t)
  have hf : ((range N).biUnion F).card ≤ N*D := by
    refine (card_biUnion_le_card_mul (range N) F D ?_).trans_eq (by rw [card_range])
    exact (fun j hj => card_image_le.trans <|
      hb j (mem_range.mp hj) (T j) (fun t ht => by
        obtain ⟨ha, hc⟩ := mem_filter.mp ht
        exact ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2, hc⟩))
  have hs : Ioc y (y+N*W) ⊆
      ((Icc 2 N).biUnion (multiples y (N*W))) ∪ (range N).biUnion F := by
    intro m hm
    obtain ⟨hmy, hml⟩ := mem_Ioc.mp hm
    have hns : ¬ Squarefree m := fun h => hno ⟨m, h, hmy, hml⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hd⟩ := hns
    rw [← pow_two] at hd
    by_cases hpn : p ≤ N
    · exact mem_union.mpr <| Or.inl <| mem_biUnion.mpr
        ⟨p, mem_Icc.mpr ⟨hp.two_le, hpn⟩, mem_filter.mpr ⟨hm, hd⟩⟩
    let a := m-y-1
    let j := a/W
    let t := a%W+1
    have hj : j < N := (Nat.div_lt_iff_lt_mul hw).mpr (by unfold a; omega)
    have ht : t ∈ Icc 1 W := mem_Icc.mpr ⟨by unfold t; omega, Nat.mod_lt a hw⟩
    have he : y+j*W+t = m := by
      have eq : a%W + j*W = a := by rw [mul_comm]; exact Nat.mod_add_div _ _
      unfold t
      have ha : a = m-y-1 := rfl
      omega
    exact mem_union.mpr <| Or.inr <| mem_biUnion.mpr
      ⟨j, mem_range.mpr hj, mem_image.mpr
        ⟨t, mem_filter.mpr ⟨ht, p, lt_of_not_ge hpn, he.symm ▸ hd⟩, he⟩⟩
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hf _))
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hcard
  have hr := Nat.cast_le (α := ℚ) |>.mpr hcard
  rw [Nat.cast_add] at hr
  have hh := small_sieve y (N*W) N hN
  have hz : 0 ≤ ((N*W : ℕ) : ℚ) / (N : ℚ) := by positivity
  have hp : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  rw [hW] at hr hh hz
  push_cast at hr hh hz
  linarith only [hr, hh, hz, hp, show 0 ≤ (N : ℚ)*D by positivity]

/-- Granville's Theorem 3 via the rational joint radical bound. -/
theorem granville_short_intervals (sparse_large_squares : Sparse) : ShortIntervals := by
  intro δ hδ
  let ε := min δ 1 / 2
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε+ε ≤ 1 := by
    unfold ε
    linarith [min_le_right δ 1]
  have hed : ε+ε ≤ δ := by
    unfold ε
    linarith [min_le_left δ 1]
  obtain ⟨D, hs⟩ := sparse_large_squares ε he
  let W := 8 * (D+1)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hs W)
  have ht : Tendsto (fun y : ℕ => (y : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (3*(W : ℝ)+2))] with y hy hy1 hbig
  have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy1
  let N := ⌈(2 * (y : ℝ)) ^ ε⌉₊
  have hbase : (y : ℝ)^ε ≤ (2 * (y : ℝ)) ^ ε :=
    Real.rpow_le_rpow (by positivity) (by linarith) he.le
  have hN : 2 ≤ N := by
    have h : (2 : ℝ) ≤ N := (show (2 : ℝ) ≤ (y : ℝ)^ε by linarith).trans
      (hbase.trans (Nat.le_ceil _))
    exact_mod_cast h
  have hN' : (N : ℝ) ≤ 3*(y : ℝ)^ε := by
    have h2 : (2 : ℝ)^ε ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show ε ≤ 1 by linarith)
    have h := Nat.ceil_lt_add_one (show 0 ≤ (2 * (y : ℝ)) ^ ε by positivity)
    change (N : ℝ) < (2 * (y : ℝ)) ^ ε + 1 at h
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (y : ℝ)^ε by positivity)]
  have hwidth : ((N*W : ℕ) : ℝ) ≤ (y : ℝ) ^ (ε+ε) := by
    rw [Nat.cast_mul, Real.rpow_add (by linarith : 0 < (y : ℝ))]
    calc
      _ ≤ 3*(y : ℝ)^ε * W := mul_le_mul_of_nonneg_right hN' (by positivity)
      _ = (3*W : ℝ) * (y : ℝ)^ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hwy : N*W ≤ y := by
    have h : ((N*W : ℕ) : ℝ) ≤ (y : ℝ) :=
      hwidth.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hy' he1)
    exact_mod_cast h
  have hb (j : ℕ) (hj : j < N) (T : Finset ℕ)
      (hT : ∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t) :
      T.card ≤ D := by
    apply hU (y+j*W) (by omega) T
    intro t hmem
    obtain ⟨ht, hw, p, hp, hd⟩ := hT t hmem
    refine ⟨ht, hw, p, ?_, hd⟩
    have hle : ((y+j*W : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by
      exact_mod_cast (show y+j*W ≤ 2*y by have := Nat.mul_le_mul_right W hj.le; omega)
    exact (Real.rpow_le_rpow (by positivity) hle he.le).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hp.le))
  obtain ⟨m, hm, hy, hm'⟩ := interval_sieve y W N D rfl hN hb
  refine ⟨m, hm, hy, ?_⟩
  refine (Nat.cast_le.mpr hm').trans ?_
  rw [Nat.cast_add]
  exact add_le_add_right (hwidth.trans (Real.rpow_le_rpow_of_exponent_le hy' hed)) _

end Gap208

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1.H1 :=
  Gap208.granville_short_intervals
