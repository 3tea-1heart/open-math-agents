import OMAStatements.S_mo_411997_c2

namespace OMA.P_mo_411997_c2

open MeasureTheory Topology OMA.S_mo_411997_c2

lemma cross {r : ℕ} (K : Set (Fin r → ℝ)) (z p : Fin r → ℝ) (hz : z ∈ K) (hp : p ∉ K) :
    ∃ w ∈ frontier K, dist p w ≤ dist p z := by
  have h1 : (segment ℝ z p ∩ frontier K).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hnf : ∀ w ∈ segment ℝ z p, w ∉ frontier K := fun w hw hwf => by
      have : w ∈ segment ℝ z p ∩ frontier K := ⟨hw, hwf⟩
      rw [hne] at this; exact this
    have hpre := (convex_segment (𝕜 := ℝ) z p).isPreconnected
    have hzI : z ∈ interior K := by
      by_contra h
      exact hnf z (left_mem_segment ℝ z p) ⟨subset_closure hz, h⟩
    have hpI : p ∈ (closure K)ᶜ := by
      intro h
      exact hnf p (right_mem_segment ℝ z p) ⟨h, fun h' => hp (interior_subset h')⟩
    obtain ⟨w, _, hw1, hw2⟩ := hpre (interior K) (closure K)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl (fun w hw => by
        by_cases h : w ∈ closure K
        · left
          by_contra h'
          exact hnf w hw ⟨h, h'⟩
        · exact Or.inr h)
      ⟨z, left_mem_segment ℝ z p, hzI⟩ ⟨p, right_mem_segment ℝ z p, hpI⟩
    exact hw2 (subset_closure (interior_subset hw1))
  obtain ⟨w, hw, hwf⟩ := h1
  refine ⟨w, hwf, ?_⟩
  have := dist_add_dist_of_mem_segment hw
  have h2 := dist_nonneg (x := z) (y := w)
  rw [dist_comm p w, dist_comm p z]
  linarith

lemma lat_finite {r : ℕ} (K : Set (Fin r → ℝ)) (hK : Bornology.IsBounded K) (q : ℕ) (hq : 0 < q)
    (ρ : Fin r → ℤ) (m : ℕ) (hm' : (0 : ℝ) < m) :
    {y : Fin r → ℤ | (fun i => ((ρ i + q * y i : ℤ) : ℝ) / m) ∈ K}.Finite := by
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    apply (Set.finite_Icc (fun i => -(⌈R * m⌉ + |ρ i|)) (fun i => ⌈R * m⌉ + |ρ i|)).subset
    intro y hy
    have h1 := hR hy
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ∀ i, |y i| ≤ ⌈R * m⌉ + |ρ i| := by
      intro i
      have h3 := (norm_le_pi_norm (fun i => ((ρ i + q * y i : ℤ) : ℝ) / m) i).trans h1
      simp only [Real.norm_eq_abs, abs_div, Nat.abs_cast] at h3
      rw [div_le_iff₀ hm'] at h3
      have h4 : |ρ i + q * y i| ≤ ⌈R * m⌉ := by
        have := h3.trans (Int.le_ceil _)
        exact_mod_cast this
      have h5 : |(q : ℤ) * y i| ≤ |ρ i + q * y i| + |ρ i| := by
        have := abs_sub (ρ i + q * y i) (ρ i)
        simpa using this
      have h6 : |y i| ≤ |(q : ℤ) * y i| := by
        rw [abs_mul]
        have : (1 : ℤ) ≤ |(q : ℤ)| := by rw [Nat.abs_cast]; exact_mod_cast hq
        nlinarith [abs_nonneg (y i)]
      linarith
    exact ⟨fun i => (abs_le.1 (h2 i)).1, fun i => (abs_le.1 (h2 i)).2⟩

lemma count_bound {r : ℕ} (K : Set (Fin r → ℝ)) (hK : Bornology.IsBounded K) (q : ℕ) (hq : 0 < q)
    (ρ : Fin r → ℤ) (m : ℕ) (hm : 1 ≤ m) : |(Nat.card {y : Fin r → ℤ //
      (fun i => ((ρ i + q * y i : ℤ) : ℝ) / m) ∈ K} : ℝ) / (m : ℝ) ^ r - volume.real K / (q : ℝ) ^ r|
      ≤ volume.real (Metric.cthickening ((q : ℝ) / m) (frontier K)) / (q : ℝ) ^ r := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hfc : IsCompact (frontier K) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hK.closure.subset frontier_subset_closure)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set δ : ℝ := (q : ℝ) / m with hδdef
  have hδ0 : 0 < δ := by positivity
  set z : (Fin r → ℤ) → Fin r → ℝ := fun y i => ((ρ i + q * y i : ℤ) : ℝ) / m with hz
  have hzδ : ∀ y i, z y i = (ρ i : ℝ) / m + δ * y i := by
    intro y i; simp only [hz, hδdef]; push_cast; field_simp
  set Q : (Fin r → ℤ) → Set (Fin r → ℝ) := fun y =>
    Set.pi Set.univ fun i => Set.Ico (z y i) (z y i + δ) with hQ
  have hfin : {y | z y ∈ K}.Finite := by
    exact lat_finite K hK q hq ρ m hm'
  have hcard : Nat.card {y : Fin r → ℤ // z y ∈ K} = hfin.toFinset.card := by
    rw [← Nat.card_eq_card_finite_toFinset hfin]; rfl
  have hQm : ∀ y, MeasurableSet (Q y) := fun y => MeasurableSet.univ_pi fun i => measurableSet_Ico
  have hQv : ∀ y, volume (Q y) = ENNReal.ofReal (δ ^ r) := by
    intro y
    simp only [hQ]
    rw [Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hδ0.le]
  have hQd : ∀ y y', y ≠ y' → Disjoint (Q y) (Q y') := by
    intro y y' hne
    rw [Set.disjoint_left]
    intro p h1 h2
    apply hne
    funext i
    have h1 := h1 i trivial
    have h2 := h2 i trivial
    simp only [Set.mem_Ico, hzδ] at h1 h2
    have e1 : (y i : ℝ) < y' i + 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have e2 : (y' i : ℝ) < y i + 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have e1' : y i < y' i + 1 := by exact_mod_cast e1
    have e2' : y' i < y i + 1 := by exact_mod_cast e2
    omega
  have hQdist : ∀ y, ∀ p ∈ Q y, dist p (z y) ≤ δ := by
    intro y p hp
    rw [dist_pi_le_iff hδ0.le]
    intro i
    have := hp i trivial
    simp only [Set.mem_Ico] at this
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [this.1, this.2]
  have hcov : ∀ p : Fin r → ℝ, ∃ y, p ∈ Q y := by
    intro p
    refine ⟨fun i => ⌊(p i - (ρ i : ℝ) / m) / δ⌋, ?_⟩
    intro i _
    simp only [Set.mem_Ico, hzδ]
    have h1 := Int.floor_le ((p i - (ρ i : ℝ) / m) / δ)
    have h2 := Int.lt_floor_add_one ((p i - (ρ i : ℝ) / m) / δ)
    rw [le_div_iff₀ hδ0] at h1
    rw [div_lt_iff₀ hδ0] at h2
    constructor <;> nlinarith
  set T := Metric.cthickening δ (frontier K) with hTdef
  have hTfin : volume T ≠ ⊤ := (hfc.isBounded.cthickening).measure_lt_top.ne
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  set U := ⋃ y ∈ hfin.toFinset, Q y with hU
  have hUv : volume U = ENNReal.ofReal (hfin.toFinset.card * δ ^ r) := by
    rw [hU, measure_biUnion_finset (fun y _ y' _ h => hQd y y' h) (fun y _ => hQm y)]
    simp only [hQv, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hUr : volume.real U = hfin.toFinset.card * δ ^ r := by
    rw [Measure.real, hUv, ENNReal.toReal_ofReal (by positivity)]
  have hUfin : volume U ≠ ⊤ := by rw [hUv]; exact ENNReal.ofReal_ne_top
  have memT : ∀ x y : Fin r → ℝ, x ∈ K → y ∉ K → dist y x ≤ δ → y ∈ T := by
    intro x y hx hy hd
    obtain ⟨w, hw, hw'⟩ := cross K x y hx hy
    exact Metric.mem_cthickening_of_dist_le y w δ _ hw (hw'.trans hd)
  have hsub1 : U ⊆ K ∪ T := by
    intro p hp
    simp only [hU, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop] at hp
    obtain ⟨y, hy, hpy⟩ := hp
    by_cases hpK : p ∈ K
    · exact Or.inl hpK
    · exact Or.inr (memT _ _ hy hpK (hQdist y p hpy))
  have hsub2 : K ⊆ U ∪ T := by
    intro p hp
    obtain ⟨y, hy⟩ := hcov p
    by_cases hyK : z y ∈ K
    · left
      simp only [hU, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
      exact ⟨y, hyK, hy⟩
    · right
      obtain ⟨w, hw, hw'⟩ := cross Kᶜ (z y) p hyK (by simpa using hp)
      rw [frontier_compl] at hw
      exact Metric.mem_cthickening_of_dist_le p w δ _ hw (hw'.trans (hQdist y p hy))
  have i1 : volume.real U ≤ volume.real K + volume.real T :=
    (measureReal_mono hsub1 (measure_union_ne_top hKfin hTfin)).trans (measureReal_union_le _ _)
  have i2 : volume.real K ≤ volume.real U + volume.real T :=
    (measureReal_mono hsub2 (measure_union_ne_top hUfin hTfin)).trans (measureReal_union_le _ _)
  rw [hcard]
  have e : (hfin.toFinset.card : ℝ) / (m : ℝ) ^ r = volume.real U / (q : ℝ) ^ r := by
    rw [hUr, hδdef, div_pow]; field_simp
  rw [e, ← sub_div, abs_div, abs_of_pos (pow_pos hq' r)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]; constructor <;> linarith

lemma g_dvd {k : ℕ} (a : Fin k → ℤ) (i : Fin k) : (g a : ℤ) ∣ a i := by
  rw [Int.natCast_dvd]
  exact Finset.gcd_dvd (Finset.mem_univ i)

lemma g_bezout {k : ℕ} (a : Fin k → ℤ) : ∃ u : Fin k → ℤ, ∑ i, a i * u i = g a := by
  obtain ⟨u, hu⟩ := Finset.gcd_eq_sum_mul (Finset.univ) a
  have h1 : (g a : ℤ) ∣ Finset.univ.gcd a := Finset.dvd_gcd fun i _ => g_dvd a i
  have h2 : Finset.univ.gcd a ∣ (g a : ℤ) := by
    rw [← Int.dvd_natAbs, Int.natAbs_natCast]
    rw [← Int.natAbs_dvd]
    norm_cast
    apply Finset.dvd_gcd
    intro i hi
    exact Int.natAbs_dvd_natAbs.2 (Finset.gcd_dvd hi)
  obtain ⟨v, hv⟩ := h2
  refine ⟨fun i => u i * v, ?_⟩
  rw [hv, hu, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma g_pos {k : ℕ} (a : Fin (k + 1) → ℤ) (ha : ∀ i, a i ≠ 0) : 0 < g a := by
  apply Nat.pos_of_ne_zero
  intro h
  have := g_dvd a 0
  rw [h] at this
  exact ha 0 (by simpa using this)

/-- number of residue vectors -/
lemma fibre {r : ℕ} (a : Fin (r + 1) → ℤ) (q : ℕ) [NeZero q]
    (hq : (a (Fin.last r)).natAbs = q) (b : ℤ) :
    q * (Finset.univ.filter fun ρ : Fin r → ZMod q =>
      ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = (b : ZMod q)).card =
      if (g a : ℤ) ∣ b then g a * q ^ r else 0 := by
  classical
  let φ : (Fin r → ZMod q) →+ ZMod q :=
    { toFun := fun ρ => ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib] }
  have hφ : ∀ ρ, φ ρ = ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i := fun _ => rfl
  have hlast : (a (Fin.last r) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hq]; simp
  have hgq : g a ∣ q := by rw [← hq]; exact Finset.gcd_dvd (Finset.mem_univ _)
  have hrange : φ.range = AddSubgroup.zmultiples ((g a : ℕ) : ZMod q) := by
    apply le_antisymm
    · rintro _ ⟨ρ, rfl⟩
      rw [hφ]
      apply AddSubgroup.sum_mem
      intro i _
      obtain ⟨t, ht⟩ := g_dvd a i.castSucc
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨t * (ρ i).val, ?_⟩
      rw [ht]; push_cast; rw [zsmul_eq_mul]; push_cast
      rw [ZMod.natCast_zmod_val]; ring
    · rw [AddSubgroup.zmultiples_le]
      obtain ⟨u, hu⟩ := g_bezout a
      refine ⟨fun i => (u i.castSucc : ZMod q), ?_⟩
      rw [hφ]
      have := congrArg (fun x : ℤ => (x : ZMod q)) hu
      simp only [Fin.sum_univ_castSucc] at this
      push_cast at this
      rw [hlast, zero_mul, add_zero] at this
      exact this
  have hrc : Nat.card φ.range * g a = q := by
    rw [hrange, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne q),
      Nat.gcd_eq_right hgq]
    exact Nat.div_mul_cancel hgq
  have hk : Nat.card φ.ker * Nat.card φ.range = q ^ r := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]; simp
  have hmem : (b : ZMod q) ∈ φ.range ↔ (g a : ℤ) ∣ b := by
    rw [hrange, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨t, ht⟩
      rw [zsmul_eq_mul] at ht
      have h3 : ((t * g a - b : ℤ) : ZMod q) = 0 := by push_cast; rw [ht]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
      have h4 : (g a : ℤ) ∣ t * g a - b := (Int.natCast_dvd_natCast.2 hgq).trans h3
      have := dvd_sub (Dvd.intro_left t rfl : (g a : ℤ) ∣ t * g a) h4
      simpa using this
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht, zsmul_eq_mul]; push_cast; ring⟩
  split_ifs with h
  · have h1 : (Finset.univ.filter fun ρ : Fin r → ZMod q =>
      ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = (b : ZMod q)).card = Nat.card φ.ker := by
      obtain ⟨ρ₀, h0⟩ := hmem.2 h
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      refine ⟨fun x => ⟨x.1 - ρ₀, ?_⟩, fun x => ⟨x.1 + ρ₀, ?_⟩, ?_, ?_⟩
      · rw [AddMonoidHom.mem_ker, map_sub, h0, hφ, x.2, sub_self]
      · rw [← hφ, map_add, h0, x.2, zero_add]
      · intro x; simp
      · intro x; simp
    rw [h1]
    calc q * Nat.card φ.ker = (Nat.card φ.range * g a) * Nat.card φ.ker := by rw [hrc]
      _ = g a * (Nat.card φ.ker * Nat.card φ.range) := by ring
      _ = _ := by rw [hk]
  · rw [Finset.card_eq_zero.2, mul_zero]
    rw [Finset.filter_eq_empty_iff]
    intro ρ _ hρ
    exact h (hmem.1 ⟨ρ, hρ⟩)

lemma slice_convex {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (n : ℤ) :
    Convex ℝ (slice a c n) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun i => convex_Icc _ _ (hx.1 i) (hy.1 i) hs ht hst, ?_⟩
  have h := convex_Icc _ _ hx.2 hy.2 hs ht hst
  convert h using 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ i : Fin r, (a i.castSucc : ℝ) * (s * x i) = s * ∑ i : Fin r, (a i.castSucc : ℝ) * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i : Fin r, (a i.castSucc : ℝ) * (t * y i) = t * ∑ i : Fin r, (a i.castSucc : ℝ) * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  linear_combination (-(n : ℝ) / (a (Fin.last r) : ℝ)) * hst

lemma slice_bdd {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (n : ℤ) :
    Bornology.IsBounded (slice a c n) := by
  apply (Metric.isBounded_Icc (0 : Fin r → ℝ) (fun i => c i.castSucc)).subset
  intro x hx
  exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩

/-- the full point over a point of a slice -/
lemma slice_full {r : ℕ} (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0) (c : Fin (r + 1) → ℝ) (n : ℤ)
    (t : Fin r → ℝ) (ht : t ∈ slice a c n) :
    ∃ s : Fin (r + 1) → ℝ, (∀ i : Fin r, s i.castSucc = t i) ∧ (∀ i, s i ∈ Set.Icc 0 (c i)) ∧
      ∑ i, (a i : ℝ) * s i = n := by
  have hA : (a (Fin.last r) : ℝ) ≠ 0 := by exact_mod_cast ha _
  refine ⟨Fin.snoc (α := fun _ => ℝ) t
    (((n : ℝ) - ∑ i : Fin r, (a i.castSucc : ℝ) * t i) / (a (Fin.last r) : ℝ)), ?_, ?_, ?_⟩
  · intro i; simp
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using ht.2
    · simpa using ht.1 i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    field_simp
    ring

lemma abs_sum_le {k : ℕ} (a : Fin k → ℤ) (c s : Fin k → ℝ) (hs : ∀ i, s i ∈ Set.Icc 0 (c i)) :
    |∑ i, (a i : ℝ) * s i| ≤ ∑ i, |(a i : ℝ)| * c i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hs i).1]
  exact mul_le_mul_of_nonneg_left (hs i).2 (abs_nonneg _)

lemma slice_empty {r : ℕ} (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0) (c : Fin (r + 1) → ℝ)
    (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (n : ℤ)
    (hn : n ∉ Finset.Icc (-∑ i, |a i|) (∑ i, |a i|)) : slice a c n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨s, _, hs, hsum⟩ := slice_full a ha c n t ht
  apply hn
  have h := abs_sum_le a c s hs
  rw [hsum] at h
  have h2 : ∑ i, |(a i : ℝ)| * c i ≤ ∑ i, |(a i : ℝ)| :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (abs_nonneg _) (hc i).2.le
  have h3 : |n| ≤ ∑ i, |a i| := by exact_mod_cast h.trans h2
  rw [Finset.mem_Icc]
  exact abs_le.1 h3

lemma density_eq {r : ℕ} (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0) (c : Fin (r + 1) → ℝ)
    (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ) :
    density a c d = (g a : ℝ) / |(a (Fin.last r) : ℝ)| *
      ∑ n ∈ Finset.Icc (-∑ i, |a i|) (∑ i, |a i|),
        if (g a : ℤ) ∣ n * d then volume.real (slice a c n) else 0 := by
  unfold density
  rw [tsum_eq_sum]
  intro n hn
  rw [slice_empty a ha c hc n hn]; simp

lemma N_eq {r : ℕ} (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0) (c : Fin (r + 1) → ℝ)
    (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (q : ℕ) [NeZero q]
    (hq : (a (Fin.last r)).natAbs = q) (m : ℕ) (hm : 1 ≤ m) :
    N a c m = ∑ n ∈ Finset.Icc (-∑ i, |a i|) (∑ i, |a i|), ∑ ρ : Fin r → ZMod q,
      if ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = ((n * m : ℤ) : ZMod q) then
        Nat.card {y : Fin r → ℤ //
          (fun i => ((((ρ i).val : ℤ) + q * y i : ℤ) : ℝ) / m) ∈ slice a c n} else 0 := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hA : (a (Fin.last r) : ℝ) ≠ 0 := by exact_mod_cast ha _
  set I := Finset.Icc (-∑ i, |a i|) (∑ i, |a i|) with hI
  let R : (I × (Fin r → ZMod q)) → (Fin r → ℤ) → Prop := fun p y =>
    ∑ i : Fin r, (a i.castSucc : ZMod q) * p.2 i = ((p.1.1 * m : ℤ) : ZMod q) ∧
      (fun i => ((((p.2 i).val : ℤ) + q * y i : ℤ) : ℝ) / m) ∈ slice a c p.1.1
  let X : (I × (Fin r → ZMod q)) → (Fin r → ℤ) → Fin r → ℤ := fun p y i =>
    ((p.2 i).val : ℤ) + q * y i
  have hXc : ∀ p y i, (X p y i : ZMod q) = p.2 i := by
    intro p y i; simp [X]
  -- divisibility
  have hdiv : ∀ p y, R p y → a (Fin.last r) ∣ p.1.1 * m - ∑ i : Fin r, a i.castSucc * X p y i := by
    intro p y h
    rw [← Int.natAbs_dvd, hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [hXc]
    rw [h.1]; push_cast; ring
  let L : (I × (Fin r → ZMod q)) → (Fin r → ℤ) → ℤ := fun p y =>
    (p.1.1 * m - ∑ i : Fin r, a i.castSucc * X p y i) / a (Fin.last r)
  have hL : ∀ p y, R p y → a (Fin.last r) * L p y = p.1.1 * m - ∑ i : Fin r, a i.castSucc * X p y i :=
    fun p y h => Int.mul_ediv_cancel' (hdiv p y h)
  have hsum : ∀ p y, R p y → ∑ i, a i * (Fin.snoc (α := fun _ => ℤ) (X p y) (L p y) : Fin (r+1) → ℤ) i
      = p.1.1 * m := by
    intro p y h
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hL p y h]; ring
  -- scaling of the slice condition
  have hscale : ∀ (n l : ℤ) (x : Fin r → ℤ), a (Fin.last r) * l = n * m - ∑ i : Fin r, a i.castSucc * x i →
      ((fun i => (x i : ℝ) / m) ∈ slice a c n ↔
        (∀ i : Fin r, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ c i.castSucc * m) ∧
          0 ≤ (l : ℝ) ∧ (l : ℝ) ≤ c (Fin.last r) * m) := by
    intro n l x h
    have h' : (a (Fin.last r) : ℝ) * l = n * m - ∑ i : Fin r, (a i.castSucc : ℝ) * x i := by
      exact_mod_cast h
    have e : ((n : ℝ) - ∑ i : Fin r, (a i.castSucc : ℝ) * ((x i : ℝ) / m)) / (a (Fin.last r) : ℝ)
        = (l : ℝ) / m := by
      have e2 : ∑ i : Fin r, (a i.castSucc : ℝ) * ((x i : ℝ) / m)
          = (∑ i : Fin r, (a i.castSucc : ℝ) * x i) / m := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2, div_eq_div_iff hA hm'.ne', mul_comm (l : ℝ), h']
      field_simp
    simp only [slice, Set.mem_ofPred_eq, e, Set.mem_Icc, div_le_iff₀ hm']
    have e3 : ∀ z : ℝ, 0 ≤ z / m ↔ 0 ≤ z := fun z => by
      constructor
      · intro hz; have := mul_nonneg hz hm'.le; rwa [div_mul_cancel₀ _ hm'.ne'] at this
      · intro hz; positivity
    simp only [e3]
  have hsol : ∀ p y, R p y → (∑ i, a i * (Fin.snoc (α := fun _ => ℤ) (X p y) (L p y) : Fin (r+1) → ℤ) i
      ≡ 0 [ZMOD (m : ℤ)]) ∧
      ∀ i, 0 ≤ (((Fin.snoc (α := fun _ => ℤ) (X p y) (L p y) : Fin (r+1) → ℤ) i : ℤ) : ℝ) ∧
        (((Fin.snoc (α := fun _ => ℤ) (X p y) (L p y) : Fin (r+1) → ℤ) i : ℤ) : ℝ) ≤ c i * m := by
    intro p y h
    refine ⟨?_, ?_⟩
    · rw [hsum p y h, Int.modEq_zero_iff_dvd]; exact Dvd.intro_left _ rfl
    · have h2 := (hscale p.1.1 (L p y) (X p y) (hL p y h)).1 h.2
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h2.2
      · simpa using h2.1 i
  let f : {p : (I × (Fin r → ZMod q)) × (Fin r → ℤ) // R p.1 p.2} →
      {x : Fin (r + 1) → ℤ // (∑ i, a i * x i ≡ 0 [ZMOD (m : ℤ)]) ∧
        ∀ i, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ c i * m} := fun p =>
    ⟨Fin.snoc (α := fun _ => ℤ) (X p.1.1 p.1.2) (L p.1.1 p.1.2), hsol _ _ p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨⟨⟨n, hn⟩, ρ⟩, y⟩, h⟩ ⟨⟨⟨⟨n', hn'⟩, ρ'⟩, y'⟩, h'⟩ he
      have he := congrArg Subtype.val he
      simp only [f] at he
      have s1 := hsum _ _ h
      have s2 := hsum _ _ h'
      simp only at s1 s2
      rw [he, s2] at s1
      have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hnn : n' = n := mul_right_cancel₀ hmz s1
      have hX : ∀ i, X (⟨n, hn⟩, ρ) y i = X (⟨n', hn'⟩, ρ') y' i := by
        intro i
        have := congrFun he i.castSucc
        simpa using this
      have hρ : ρ = ρ' := by
        funext i
        have := congrArg (fun z : ℤ => (z : ZMod q)) (hX i)
        simpa only [hXc] using this
      subst hρ hnn
      have hy : y = y' := by
        funext i
        have := hX i
        simp only [X] at this
        have h3 : (q : ℤ) * y i = q * y' i := by linarith
        exact mul_left_cancel₀ (by exact_mod_cast hqpos.ne') h3
      subst hy
      rfl
    · rintro ⟨x, hx1, hx2⟩
      obtain ⟨n, hn⟩ := (Int.modEq_zero_iff_dvd.1 hx1)
      rw [Fin.sum_univ_castSucc] at hn
      have hlast : a (Fin.last r) * x (Fin.last r) = n * m - ∑ i : Fin r, a i.castSucc * x i.castSucc := by
        linarith
      have hsl : (fun i : Fin r => (x i.castSucc : ℝ) / m) ∈ slice a c n :=
        (hscale n (x (Fin.last r)) (fun i => x i.castSucc) hlast).2 ⟨fun i => hx2 _, hx2 _⟩
      have hnI : n ∈ I := by
        by_contra hcon
        rw [slice_empty a ha c hc n hcon] at hsl
        exact hsl
      let ρ : Fin r → ZMod q := fun i => (x i.castSucc : ZMod q)
      have hy : ∀ i : Fin r, ∃ y : ℤ, x i.castSucc = ((ρ i).val : ℤ) + q * y := by
        intro i
        have : (q : ℤ) ∣ x i.castSucc - ((ρ i).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [ρ]
        obtain ⟨y, hy⟩ := this
        exact ⟨y, by linarith⟩
      choose y hy using hy
      have hXx : X (⟨n, hnI⟩, ρ) y = fun i => x i.castSucc := by
        funext i; exact (hy i).symm
      have hlz : (a (Fin.last r) : ZMod q) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hq]; simp
      have hR : R (⟨n, hnI⟩, ρ) y := by
        refine ⟨?_, ?_⟩
        · have := congrArg (fun z : ℤ => (z : ZMod q)) hlast
          simp only [Int.cast_mul, hlz, zero_mul, Int.cast_sub, Int.cast_sum] at this
          simp only [ρ, Int.cast_mul]
          exact (sub_eq_zero.1 this.symm).symm
        · have : (fun i => ((((ρ i).val : ℤ) + q * y i : ℤ) : ℝ) / m) =
              (fun i : Fin r => (x i.castSucc : ℝ) / m) := by
            funext i; rw [← hy i]
          show (fun i => ((((ρ i).val : ℤ) + q * y i : ℤ) : ℝ) / m) ∈ slice a c n
          rw [this]; exact hsl
      refine ⟨⟨((⟨n, hnI⟩, ρ), y), hR⟩, ?_⟩
      apply Subtype.ext
      simp only [f]
      have hLx : L (⟨n, hnI⟩, ρ) y = x (Fin.last r) := by
        have h1 := hL _ _ hR
        rw [hXx] at h1
        exact mul_left_cancel₀ (ha _) (h1.trans hlast.symm)
      rw [hXx, hLx]
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  have hfinite : ∀ p, Finite {y // R p y} := by
    intro p
    have := lat_finite (slice a c p.1.1) (slice_bdd a c p.1.1) q hqpos (fun i => ((p.2 i).val : ℤ)) m hm'
    exact (this.subset fun y hy => hy.2).to_subtype
  unfold N
  rw [← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype R), Nat.card_sigma, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs with h
  · apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun y => ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · have : IsEmpty {y // R (n, ρ) y} := ⟨fun y => h y.2.1⟩
    exact Nat.card_of_isEmpty

lemma slab {r : ℕ} (l : Fin r → ℝ) (j : Fin r) (hl : l j ≠ 0) (b M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η →
      volume.real {p : Fin r → ℝ | (∀ i, |p i| ≤ M) ∧ |∑ i, l i * p i - b| ≤ η} ≤ C * η := by
  classical
  refine ⟨|(l j)⁻¹| * (2 * ∏ _i ∈ (Finset.univ \ {j} : Finset (Fin r)), (2 * M)), by positivity, ?_⟩
  intro η hη
  set f := Matrix.toLin' (Matrix.updateRow (1 : Matrix (Fin r) (Fin r) ℝ) j l) with hf
  have hdet : LinearMap.det f = l j := by
    rw [hf, LinearMap.det_toLin', ← Matrix.cramer_transpose_apply, Matrix.transpose_one,
      Matrix.cramer_one]
    rfl
  have hfj : ∀ p, f p j = ∑ i, l i * p i := by
    intro p; simp [hf, Matrix.mulVec, dotProduct]
  have hfi : ∀ p i, i ≠ j → f p i = p i := by
    intro p i hi
    simp [hf, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi, Matrix.one_apply]
  set lo : Fin r → ℝ := Function.update (fun _ => -M) j (b - η)
  set up : Fin r → ℝ := Function.update (fun _ => M) j (b + η)
  have hlu : lo ≤ up := by
    intro i
    by_cases hi : i = j
    · subst hi; simp [lo, up]; linarith
    · simp [lo, up, hi]; linarith
  have hsub : {p : Fin r → ℝ | (∀ i, |p i| ≤ M) ∧ |∑ i, l i * p i - b| ≤ η} ⊆ f ⁻¹' Set.Icc lo up := by
    intro p hp
    have h2 := abs_le.1 hp.2
    constructor
    · intro i
      by_cases hi : i = j
      · subst hi; rw [hfj]; simp only [lo, Function.update_self]; linarith
      · rw [hfi p i hi]; simp only [lo, Function.update_of_ne hi]; exact (abs_le.1 (hp.1 i)).1
    · intro i
      by_cases hi : i = j
      · subst hi; rw [hfj]; simp only [up, Function.update_self]; linarith
      · rw [hfi p i hi]; simp only [up, Function.update_of_ne hi]; exact (abs_le.1 (hp.1 i)).2
  have hvol : volume (f ⁻¹' Set.Icc lo up) = ENNReal.ofReal |(l j)⁻¹| * volume (Set.Icc lo up) := by
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact hl), hdet]
  have hfin : volume (Set.Icc lo up) ≠ ⊤ := (Metric.isBounded_Icc _ _).measure_lt_top.ne
  have hprod : volume.real (Set.Icc lo up) = 2 * η * ∏ _i ∈ (Finset.univ \ {j} : Finset (Fin r)), (2 * M) := by
    rw [Measure.real, Real.volume_Icc_pi_toReal hlu]
    rw [← Finset.prod_update_of_mem (Finset.mem_univ j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = j
    · subst hi; simp [lo, up]; ring
    · simp [lo, up, hi]; ring
  calc _ ≤ volume.real (f ⁻¹' Set.Icc lo up) :=
        measureReal_mono hsub (by rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    _ = |(l j)⁻¹| * volume.real (Set.Icc lo up) := by
        rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]; rfl
    _ = _ := by rw [hprod]; ring

lemma faces {r : ℕ} {J : Type} [Fintype J] (K : Set (Fin r → ℝ)) (hK : Bornology.IsBounded K)
    (l : J → Fin r → ℝ) (b : J → ℝ) (hl : ∀ j, ∃ i, l j i ≠ 0)
    (hf : ∀ t ∈ frontier K, ∃ j, ∑ i, l j i * t i = b j) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ q →
      volume.real (Metric.cthickening δ (frontier K)) ≤ C * δ := by
  have hfb : Bornology.IsBounded (frontier K) := hK.closure.subset frontier_subset_closure
  have hfc : IsCompact (frontier K) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier hfb
  obtain ⟨R, hR⟩ := hfb.subset_closedBall 0
  choose i hi using hl
  choose C hC0 hC using fun j => slab (l j) (i j) (hi j) (b j) (|R| + q) (by positivity)
  refine ⟨∑ j, C j * ∑ i, |l j i|, Finset.sum_nonneg fun j _ =>
    mul_nonneg (hC0 j) (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro δ h0 hδ
  have hsub : Metric.cthickening δ (frontier K) ⊆ ⋃ j, {p : Fin r → ℝ | (∀ i, |p i| ≤ |R| + q) ∧
      |∑ i, l j i * p i - b j| ≤ (∑ i, |l j i|) * δ} := by
    intro p hp
    rw [hfc.cthickening_eq_biUnion_closedBall h0] at hp
    simp only [Set.mem_iUnion, exists_prop] at hp
    obtain ⟨w, hw, hpw⟩ := hp
    rw [Metric.mem_closedBall, dist_pi_le_iff h0] at hpw
    obtain ⟨j, hj⟩ := hf w hw
    refine Set.mem_iUnion.2 ⟨j, ?_, ?_⟩
    · intro i
      have h1 := hR hw
      rw [mem_closedBall_zero_iff] at h1
      have h2 := (norm_le_pi_norm w i).trans h1
      have h3 := hpw i
      rw [Real.norm_eq_abs] at h2
      rw [Real.dist_eq] at h3
      have h4 : |p i| ≤ |p i - w i| + |w i| := by
        have := abs_add_le (p i - w i) (w i); simpa using this
      linarith [le_abs_self R]
    · rw [← hj, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hpw i) (abs_nonneg _)
  have hbd : ∀ j, volume {p : Fin r → ℝ | (∀ i, |p i| ≤ |R| + q) ∧
      |∑ i, l j i * p i - b j| ≤ (∑ i, |l j i|) * δ} ≠ ⊤ := by
    intro j
    apply ne_of_lt
    apply Bornology.IsBounded.measure_lt_top
    apply (Metric.isBounded_Icc (fun _ => -(|R| + q)) (fun _ => |R| + q)).subset
    intro p hp
    exact ⟨fun i => (abs_le.1 (hp.1 i)).1, fun i => (abs_le.1 (hp.1 i)).2⟩
  have hU : volume (⋃ j, {p : Fin r → ℝ | (∀ i, |p i| ≤ |R| + q) ∧
      |∑ i, l j i * p i - b j| ≤ (∑ i, |l j i|) * δ}) ≠ ⊤ := by
    apply ne_of_lt
    refine (measure_iUnion_fintype_le _ _).trans_lt ?_
    exact ENNReal.sum_lt_top.2 fun j _ => (hbd j).lt_top
  refine (measureReal_mono hsub hU).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact hC j _ (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) h0)

/-- the points of a slice with all inequalities strict -/
def oslice {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (n : ℤ) : Set (Fin r → ℝ) :=
  {t | (∀ i : Fin r, t i ∈ Set.Ioo 0 (c i.castSucc)) ∧
    ((n : ℝ) - ∑ i : Fin r, (a i.castSucc : ℝ) * t i) / (a (Fin.last r) : ℝ) ∈
      Set.Ioo 0 (c (Fin.last r))}

lemma oslice_open {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (n : ℤ) :
    IsOpen (oslice a c n) := by
  have h1 : IsOpen {t : Fin r → ℝ | ∀ i : Fin r, t i ∈ Set.Ioo 0 (c i.castSucc)} := by
    have : {t : Fin r → ℝ | ∀ i : Fin r, t i ∈ Set.Ioo 0 (c i.castSucc)} =
        Set.pi Set.univ fun i : Fin r => Set.Ioo 0 (c i.castSucc) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    rw [this]; exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
  have h2 : IsOpen {t : Fin r → ℝ | ((n : ℝ) - ∑ i : Fin r, (a i.castSucc : ℝ) * t i) /
      (a (Fin.last r) : ℝ) ∈ Set.Ioo 0 (c (Fin.last r))} := isOpen_Ioo.preimage (by fun_prop)
  exact h1.inter h2

lemma oslice_sub {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (n : ℤ) :
    oslice a c n ⊆ slice a c n :=
  fun _ ht => ⟨fun i => Set.Ioo_subset_Icc_self (ht.1 i), Set.Ioo_subset_Icc_self ht.2⟩

lemma slice_closed {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (n : ℤ) :
    IsClosed (slice a c n) := by
  have h1 : IsClosed {t : Fin r → ℝ | ∀ i : Fin r, t i ∈ Set.Icc 0 (c i.castSucc)} := by
    have : {t : Fin r → ℝ | ∀ i : Fin r, t i ∈ Set.Icc 0 (c i.castSucc)} =
        Set.pi Set.univ fun i : Fin r => Set.Icc 0 (c i.castSucc) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    rw [this]; exact isClosed_set_pi fun i _ => isClosed_Icc
  have h2 : IsClosed {t : Fin r → ℝ | ((n : ℝ) - ∑ i : Fin r, (a i.castSucc : ℝ) * t i) /
      (a (Fin.last r) : ℝ) ∈ Set.Icc 0 (c (Fin.last r))} := isClosed_Icc.preimage (by fun_prop)
  exact h1.inter h2

lemma slice_thick {r : ℕ} (hr : 1 ≤ r) (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0)
    (c : Fin (r + 1) → ℝ) (n : ℤ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ q →
      volume.real (Metric.cthickening δ (frontier (slice a c n))) ≤ C * δ := by
  classical
  have hA : (a (Fin.last r) : ℝ) ≠ 0 := by exact_mod_cast ha _
  apply faces (J := Option (Fin r) × Bool) _ (slice_bdd a c n)
    (fun j => match j with
      | (some i, _) => Pi.single i 1
      | (none, _) => fun i => (a i.castSucc : ℝ))
    (fun j => match j with
      | (some _, true) => 0
      | (some i, false) => c i.castSucc
      | (none, true) => n
      | (none, false) => n - a (Fin.last r) * c (Fin.last r)) _ _ q hq
  · rintro ⟨_ | i, _⟩
    · exact ⟨⟨0, hr⟩, by simpa using ha _⟩
    · exact ⟨i, by simp⟩
  · intro t ht
    have hts : t ∈ slice a c n := (slice_closed a c n).frontier_subset ht
    by_contra hcon
    push Not at hcon
    apply ht.2
    apply interior_maximal (oslice_sub a c n) (oslice_open a c n)
    refine ⟨fun i => ⟨lt_of_le_of_ne (hts.1 i).1 ?_, lt_of_le_of_ne (hts.1 i).2 ?_⟩,
      lt_of_le_of_ne hts.2.1 ?_, lt_of_le_of_ne hts.2.2 ?_⟩
    · intro h
      apply hcon (some i, true)
      simp [Pi.single_apply, ← h]
    · intro h
      apply hcon (some i, false)
      simp [Pi.single_apply, h]
    · intro h
      apply hcon (none, true)
      have := h.symm
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · simp only; linarith
      · exact absurd h hA
    · intro h
      apply hcon (none, false)
      rw [div_eq_iff hA] at h
      simp only; linarith

lemma asymp {r : ℕ} (hr : 1 ≤ r) (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (ha : ∀ i, a i ≠ 0)
    (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
        |(N a c m : ℝ) - density a c (Nat.gcd (g a) m) * (m : ℝ) ^ r| ≤ C * (m : ℝ) ^ (r - 1) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, (a (Fin.last r)).natAbs = q := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [← hq]; exact Int.natAbs_pos.2 (ha _)
  have : NeZero q := ⟨hqpos.ne'⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hqa : |(a (Fin.last r) : ℝ)| = q := by rw [← hq, Nat.cast_natAbs, Int.cast_abs]
  set I := Finset.Icc (-∑ i, |a i|) (∑ i, |a i|) with hI
  set F : ℤ → (Fin r → ZMod q) → ℕ → ℝ := fun n ρ m => (Nat.card {y : Fin r → ℤ //
          (fun i => ((((ρ i).val : ℤ) + q * y i : ℤ) : ℝ) / m) ∈ slice a c n} : ℝ) / (m : ℝ) ^ r with hF
  choose C0 hC0 hC using fun n => slice_thick hr a ha c n (q : ℝ) hq'.le
  have hterm : ∀ n ρ (m : ℕ), 1 ≤ m →
      |if ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = ((n * m : ℤ) : ZMod q) then
        F n ρ m - volume.real (slice a c n) / (q : ℝ) ^ r else 0| ≤ C0 n * q / (q : ℝ) ^ r / m := by
    intro n ρ m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm
    split_ifs
    · refine (count_bound _ (slice_bdd a c n) q hqpos _ m hm).trans ?_
      have h2 := hC n ((q : ℝ) / m) (by positivity) (div_le_self hq'.le h1m)
      calc _ ≤ C0 n * ((q : ℝ) / m) / (q : ℝ) ^ r := div_le_div_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    · rw [abs_zero]; have := hC0 n; positivity
  refine ⟨∑ n ∈ I, ∑ _ρ : Fin r → ZMod q, C0 n * q / (q : ℝ) ^ r, ?_⟩
  intro m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hred : |(N a c m : ℝ) / (m : ℝ) ^ r - density a c (Nat.gcd (g a) m)| ≤
      (∑ n ∈ I, ∑ _ρ : Fin r → ZMod q, C0 n * q / (q : ℝ) ^ r) / m → 
      |(N a c m : ℝ) - density a c (Nat.gcd (g a) m) * (m : ℝ) ^ r| ≤
      (∑ n ∈ I, ∑ _ρ : Fin r → ZMod q, C0 n * q / (q : ℝ) ^ r) * (m : ℝ) ^ (r - 1) := by
    intro h
    have e1 : (N a c m : ℝ) - density a c (Nat.gcd (g a) m) * (m : ℝ) ^ r =
        ((N a c m : ℝ) / (m : ℝ) ^ r - density a c (Nat.gcd (g a) m)) * (m : ℝ) ^ r := by
      field_simp
    have e2 : (m : ℝ) ^ r = m * (m : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [e1, abs_mul, abs_of_pos (pow_pos hm' r)]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
    rw [e2, ← mul_assoc, div_mul_cancel₀ _ hm'.ne']
  apply hred
  have hsumb : |∑ n ∈ I, ∑ ρ : Fin r → ZMod q,
      if ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = ((n * m : ℤ) : ZMod q) then
        F n ρ m - volume.real (slice a c n) / (q : ℝ) ^ r else 0| ≤
      (∑ n ∈ I, ∑ _ρ : Fin r → ZMod q, C0 n * q / (q : ℝ) ^ r) / m := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => hterm n ρ m hm)
  refine le_of_eq_of_le (congrArg abs ?_) hsumb
  symm
  rw [N_eq a ha c hc q hq m hm, density_eq a ha c hc, hqa, Nat.cast_sum, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hd : (g a : ℤ) ∣ n * (Nat.gcd (g a) m : ℕ) ↔ (g a : ℤ) ∣ n * m := by
    rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    rw [← Nat.gcd_mul_left, Nat.dvd_gcd_iff]
    exact ⟨fun h => h.2, fun h => ⟨Dvd.intro_left _ rfl, h⟩⟩
  have hfb := fibre a q hq (n * m)
  have h1 : (∑ ρ : Fin r → ZMod q,
      if ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = ((n * m : ℤ) : ZMod q) then
        F n ρ m - volume.real (slice a c n) / (q : ℝ) ^ r else 0) =
      (∑ ρ : Fin r → ZMod q,
        if ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = ((n * m : ℤ) : ZMod q) then F n ρ m else 0) -
      ((Finset.univ.filter fun ρ : Fin r → ZMod q =>
        ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = ((n * m : ℤ) : ZMod q)).card : ℝ) *
          (volume.real (slice a c n) / (q : ℝ) ^ r) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    split_ifs <;> simp
  rw [h1]
  congr 1
  · rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    split_ifs <;> simp [hF]
  · set C := (Finset.univ.filter fun ρ : Fin r → ZMod q =>
        ∑ i : Fin r, (a i.castSucc : ZMod q) * ρ i = ((n * m : ℤ) : ZMod q)).card
    simp only [hd]
    split_ifs at hfb ⊢ with h
    · have h2 : (q : ℝ) * C = g a * (q : ℝ) ^ r := by exact_mod_cast hfb
      have h3 : (C : ℝ) = g a * (q : ℝ) ^ r / q := by rw [← h2]; field_simp
      rw [h3]; field_simp
    · have : C = 0 := by
        rcases Nat.mul_eq_zero.1 hfb with h | h
        · omega
        · exact h
      rw [this]; simp

lemma slice_pos {r : ℕ} (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0) (c : Fin (r + 1) → ℝ) (n : ℤ)
    (s : Fin (r + 1) → ℝ) (hs : ∀ i, s i ∈ Set.Ioo 0 (c i)) (hsum : ∑ i, (a i : ℝ) * s i = n) :
    0 < volume.real (slice a c n) := by
  have hA : (a (Fin.last r) : ℝ) ≠ 0 := by exact_mod_cast ha _
  have hmem : (fun i : Fin r => s i.castSucc) ∈ oslice a c n := by
    refine ⟨fun i => hs _, ?_⟩
    have : ((n : ℝ) - ∑ i : Fin r, (a i.castSucc : ℝ) * s i.castSucc) / (a (Fin.last r) : ℝ) =
        s (Fin.last r) := by
      rw [div_eq_iff hA, ← hsum, Fin.sum_univ_castSucc]; ring
    rw [this]; exact hs _
  have h1 : 0 < volume (slice a c n) :=
    ((oslice_open a c n).measure_pos volume ⟨_, hmem⟩).trans_le (measure_mono (oslice_sub a c n))
  exact ENNReal.toReal_pos h1.ne' (slice_bdd a c n).measure_lt_top.ne

lemma density_pos_iff {r : ℕ} (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0) (c : Fin (r + 1) → ℝ)
    (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < density a c 1 ↔ ∃ n : ℤ, (g a : ℤ) ∣ n ∧ 0 < volume.real (slice a c n) := by
  have hA : (a (Fin.last r) : ℝ) ≠ 0 := by exact_mod_cast ha _
  have hg : (0 : ℝ) < g a := by exact_mod_cast g_pos a ha
  have hpre : (0 : ℝ) < (g a : ℝ) / |(a (Fin.last r) : ℝ)| := by positivity
  rw [density_eq a ha c hc, mul_pos_iff_of_pos_left hpre]
  simp only [Nat.cast_one, mul_one]
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := Finset.exists_lt_of_sum_lt (s := Finset.Icc (-∑ i, |a i|) (∑ i, |a i|))
      (f := fun _ => (0 : ℝ)) (by simpa using h)
    split_ifs at hn with h2
    · exact ⟨n, h2, hn⟩
    · exact absurd hn (lt_irrefl _)
  · rintro ⟨n, h1, h2⟩
    apply Finset.sum_pos'
    · intro i _; split_ifs
      · exact measureReal_nonneg
      · exact le_rfl
    · refine ⟨n, ?_, by rw [if_pos h1]; exact h2⟩
      by_contra hcon
      rw [slice_empty a ha c hc n hcon] at h2
      simp at h2

lemma pos_criterion {r : ℕ} (hr : 1 ≤ r) (a : Fin (r + 1) → ℤ) (ha : ∀ i, a i ≠ 0)
    (c : Fin (r + 1) → ℝ) (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < density a c 1 ↔
        (∃ i j, a i < 0 ∧ 0 < a j) ∨ (g a : ℝ) < ∑ i, |(a i : ℝ)| * c i := by
  have hg : (0 : ℝ) < g a := by exact_mod_cast g_pos a ha
  rw [density_pos_iff a ha c hc]
  -- constant sign
  have hsign : (¬ ∃ i j, a i < 0 ∧ 0 < a j) →
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ i, |a i| = e * a i := by
    intro h
    push Not at h
    by_cases h0 : ∃ i, a i < 0
    · obtain ⟨i, hi⟩ := h0
      exact ⟨-1, Or.inr rfl, fun j => by rw [abs_of_nonpos (h i j hi)]; ring⟩
    · push Not at h0
      exact ⟨1, Or.inl rfl, fun j => by rw [abs_of_nonneg (h0 j)]; ring⟩
  constructor
  · rintro ⟨n, hgn, hn⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨e, he, hae⟩ := hsign h1
    rw [not_lt] at h2
    have hsub : (slice a c n).Subsingleton := by
      have hgen : ∀ t ∈ slice a c n, (e * n = 0 ∧ ∀ i, t i = 0) ∨ (e * n = g a ∧ ∀ i, t i = c i.castSucc) := by
        intro t ht
        obtain ⟨s, hst, hs, hsum⟩ := slice_full a ha c n t ht
        have hs2 : ∑ i, |(a i : ℝ)| * s i = ((e * n : ℤ) : ℝ) := by
          push_cast
          rw [← hsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : |(a i : ℝ)| = e * a i := by exact_mod_cast hae i
          rw [this]; ring
        have hapos : ∀ i, 0 < |(a i : ℝ)| := fun i => abs_pos.2 (by exact_mod_cast ha i)
        have hle : ∑ i, |(a i : ℝ)| * s i ≤ ∑ i, |(a i : ℝ)| * c i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i).2 (hapos i).le
        have hnn : 0 ≤ ∑ i, |(a i : ℝ)| * s i :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hapos i).le (hs i).1
        have hdv : (g a : ℤ) ∣ e * n := hgn.mul_left e
        obtain ⟨z, hz⟩ := hdv
        have hz0 : (0 : ℤ) ≤ g a * z := by rw [← hz]; rw [hs2] at hnn; exact_mod_cast hnn
        have hz1 : (g a : ℤ) * z ≤ g a := by
          rw [← hz]; rw [hs2] at hle; exact_mod_cast hle.trans h2
        have hgz : (0 : ℤ) < g a := by exact_mod_cast hg
        have hz0' : 0 ≤ z := by
          by_contra h; push Not at h; nlinarith
        have hz1' : z ≤ 1 := by
          by_contra h; push Not at h; nlinarith
        have hz2 : z = 0 ∨ z = 1 := by omega
        rcases hz2 with rfl | rfl
        · left
          rw [mul_zero] at hz
          refine ⟨hz, fun i => ?_⟩
          rw [hz, Int.cast_zero] at hs2
          have := (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => mul_nonneg (hapos i).le (hs i).1)).1 hs2 i.castSucc (Finset.mem_univ _)
          rw [← hst i]
          exact (mul_eq_zero.1 this).resolve_left (hapos _).ne'
        · right
          rw [mul_one] at hz
          refine ⟨hz, fun i => ?_⟩
          have h3 : ∑ i, |(a i : ℝ)| * (c i - s i) = 0 := by
            apply le_antisymm
            · simp only [mul_sub, Finset.sum_sub_distrib]
              rw [hs2, hz]; push_cast; linarith
            · exact Finset.sum_nonneg fun i _ => mul_nonneg (hapos i).le (sub_nonneg.2 (hs i).2)
          have := (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => mul_nonneg (hapos i).le (sub_nonneg.2 (hs i).2))).1 h3 i.castSucc (Finset.mem_univ _)
          have := (mul_eq_zero.1 this).resolve_left (hapos _).ne'
          rw [← hst i]; linarith
      intro t ht t' ht'
      have hgz : (g a : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
      rcases hgen t ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hgen t' ht' with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · funext i; rw [h4, h6]
      · exact absurd (h5.symm.trans h3) hgz
      · exact absurd (h3.symm.trans h5) hgz
      · funext i; rw [h4, h6]
    have : NullSingletonClass (volume : Measure (Fin r → ℝ)) := by
      rw [volume_pi]; exact Measure.pi_nullSingletonClass (⟨0, hr⟩ : Fin r)
    rw [Measure.real, hsub.measure_zero] at hn
    simp at hn
  · intro h
    by_cases hmix : ∃ i j, a i < 0 ∧ 0 < a j
    · obtain ⟨i0, j0, hi0, hj0⟩ := hmix
      refine ⟨0, dvd_zero _, ?_⟩
      -- positive and negative weights
      set P : ℝ := ∑ i, max (a i : ℝ) 0 with hP
      set Q : ℝ := ∑ i, max (-(a i : ℝ)) 0 with hQ
      have hPpos : 0 < P := Finset.sum_pos' (fun i _ => le_max_right _ _)
        ⟨j0, Finset.mem_univ _, lt_max_of_lt_left (by exact_mod_cast hj0)⟩
      have hQpos : 0 < Q := Finset.sum_pos' (fun i _ => le_max_right _ _)
        ⟨i0, Finset.mem_univ _, lt_max_of_lt_left (by
          have : (a i0 : ℝ) < 0 := by exact_mod_cast hi0
          linarith)⟩
      obtain ⟨m0, _, hm0⟩ := Finset.exists_min_image Finset.univ c ⟨i0, Finset.mem_univ _⟩
      have hcm := (hc m0).1
      set ε : ℝ := c m0 / (2 * (P + Q)) with hε
      have hεpos : 0 < ε := by positivity
      have hεb : ε * (P + Q) < c m0 := by
        rw [hε]; field_simp; linarith
      refine slice_pos a ha c 0 (fun i => ε * if 0 < a i then Q else P) ?_ ?_
      · intro i
        have := hm0 i (Finset.mem_univ _)
        constructor
        · split_ifs <;> positivity
        · split_ifs <;> nlinarith [mul_pos hεpos hPpos, mul_pos hεpos hQpos]
      · have : ∀ i, (a i : ℝ) * (ε * if 0 < a i then Q else P) =
            ε * (Q * max (a i : ℝ) 0 - P * max (-(a i : ℝ)) 0) := by
          intro i
          split_ifs with h
          · have h' : (0 : ℝ) < a i := by exact_mod_cast h
            rw [max_eq_left h'.le, max_eq_right (by linarith)]; ring
          · have h' : (a i : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
            rw [max_eq_right h', max_eq_left (by linarith)]; ring
        simp only [this]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hP, ← hQ]
        push_cast; ring
    · have h2 := h.resolve_left hmix
      obtain ⟨e, he, hae⟩ := hsign hmix
      set T := ∑ i, |(a i : ℝ)| * c i with hT
      have hTpos : 0 < T := hg.trans h2
      refine ⟨e * g a, Dvd.intro_left _ rfl, ?_⟩
      have hlt : (g a : ℝ) / T < 1 := (div_lt_one hTpos).2 h2
      have hlt0 : 0 < (g a : ℝ) / T := by positivity
      refine slice_pos a ha c _ (fun i => (g a : ℝ) / T * c i) ?_ ?_
      · intro i
        have := (hc i).1
        exact ⟨by positivity, by nlinarith⟩
      · have hee : (e : ℝ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
        have : ∀ i, (a i : ℝ) * ((g a : ℝ) / T * c i) = (e * ((g a : ℝ) / T)) * (|(a i : ℝ)| * c i) := by
          intro i
          have h3 : |(a i : ℝ)| = e * a i := by exact_mod_cast hae i
          rw [h3]
          linear_combination (-(a i : ℝ) * ((g a : ℝ) / T * c i)) * hee
        simp only [this]
        rw [← Finset.mul_sum, ← hT]; push_cast; field_simp

lemma example_one (r : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    N (fun _ : Fin (r + 1) => (1 : ℤ)) (fun _ => 1 / ((r : ℝ) + 2)) m = 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold N
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp, fun i => ⟨by simp, by simp; positivity⟩⟩, ?_⟩
  rintro ⟨x, h1, h2⟩
  apply Subtype.ext
  have hnn : ∀ i, 0 ≤ x i := fun i => by exact_mod_cast (h2 i).1
  have hlt : (∑ i, x i : ℤ) < m := by
    have h3 : ∑ i, (x i : ℝ) ≤ ∑ _i : Fin (r + 1), 1 / ((r : ℝ) + 2) * m :=
      Finset.sum_le_sum fun i _ => (h2 i).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : ((r + 1 : ℕ) : ℝ) * (1 / ((r : ℝ) + 2) * m) < m := by
      push_cast
      rw [show ((r : ℝ) + 1) * (1 / ((r : ℝ) + 2) * m) = ((r : ℝ) + 1) * m / (r + 2) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast h3.trans_lt h4
  simp only [one_mul] at h1
  have h0 : ∑ i, x i = 0 := by
    apply Int.eq_zero_of_dvd_of_nonneg_of_lt _ _ (Int.modEq_zero_iff_dvd.1 h1)
    · exact Finset.sum_nonneg fun i _ => hnn i
    · exact hlt
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 h0 i (Finset.mem_univ _)

end OMA.P_mo_411997_c2

open OMA.P_mo_411997_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_411997_c2.main := by
  intro r hr
  refine ⟨fun a c ha hc => ⟨asymp hr a c ha hc, pos_criterion hr a ha c hc⟩, ?_⟩
  refine ⟨fun _ => 1, fun _ => 1 / ((r : ℝ) + 2), fun _ => one_ne_zero, fun _ => ⟨by positivity, ?_⟩,
    rfl, fun m hm => example_one r m hm⟩
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  linarith
