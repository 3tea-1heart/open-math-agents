import OMAStatements.S_mo_64517_c2

namespace OMA.P_mo_64517_c2
open OMA.S_mo_64517_c2

/-- The cross: two segments meeting at the origin. -/
def cross : Set (ℝ × ℝ) := {p | p.1 * p.2 = 0 ∧ |p.1| ≤ 1 ∧ |p.2| ≤ 1}

lemma star0 : StarConvex ℝ (0 : ℝ × ℝ) cross := by
  rw [starConvex_zero_iff]
  rintro ⟨a, b⟩ ⟨h, h1, h2⟩ t ht0 ht1
  simp only [cross, Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, abs_mul, abs_of_nonneg ht0] at *
  refine ⟨by linear_combination t * t * h, ?_, ?_⟩ <;> nlinarith [abs_nonneg a, abs_nonneg b]

lemma cross_compact : IsCompact cross := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {p : ℝ × ℝ | p.1 * p.2 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {p : ℝ × ℝ | |p.1| ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
    have h3 : IsClosed {p : ℝ × ℝ | |p.2| ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter h3)
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset ?_
    rintro ⟨a, b⟩ ⟨-, h1, h2⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le h1 h2

lemma mem_ball' (a b c d r : ℝ) :
    ((c, d) : ℝ × ℝ) ∈ Metric.ball ((a, b) : ℝ × ℝ) r ↔ |c - a| < r ∧ |d - b| < r := by
  simp [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]

lemma cross_ball (p : ℝ × ℝ) (hp : p ∈ cross) :
    ∃ e > 0, ∀ r, 0 < r → r ≤ e → IsPathConnected (Metric.ball p r ∩ cross) := by
  by_cases h0 : p = 0
  · subst h0
    refine ⟨1, one_pos, fun r hr _ => ?_⟩
    exact (((convex_ball (0 : ℝ × ℝ) r).starConvex (Metric.mem_ball_self hr)).inter
      star0).isPathConnected ⟨Metric.mem_ball_self hr, hp⟩
  · obtain ⟨a, b⟩ := p
    obtain ⟨h, h1, h2⟩ := hp
    simp only at h h1 h2
    rcases mul_eq_zero.1 h with ha | hb
    · subst ha
      have hb : b ≠ 0 := fun hb => h0 (by simp [hb])
      refine ⟨|b|, abs_pos.2 hb, fun r hr hle => ?_⟩
      have key : Metric.ball ((0, b) : ℝ × ℝ) r ∩ cross
          = Metric.ball ((0, b) : ℝ × ℝ) r ∩ (({0} : Set ℝ) ×ˢ Set.Icc (-1) 1) := by
        ext ⟨c, d⟩
        simp only [Set.mem_inter_iff, mem_ball', cross, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_Icc]
        constructor
        · rintro ⟨⟨h3, h4⟩, h5, h6, h7⟩
          refine ⟨⟨h3, h4⟩, ?_, abs_le.1 h7⟩
          rcases mul_eq_zero.1 h5 with h | h
          · exact h
          · subst h; simp at h4; linarith
        · rintro ⟨h3, rfl, h7⟩
          exact ⟨h3, by simp, by simp, abs_le.2 h7⟩
      rw [key]
      exact ((convex_ball _ r).inter ((convex_singleton 0).prod (convex_Icc _ _))).isPathConnected
        ⟨(0, b), Metric.mem_ball_self hr, rfl, abs_le.1 h2⟩
    · subst hb
      have ha : a ≠ 0 := fun hb => h0 (by simp [hb])
      refine ⟨|a|, abs_pos.2 ha, fun r hr hle => ?_⟩
      have key : Metric.ball ((a, 0) : ℝ × ℝ) r ∩ cross
          = Metric.ball ((a, 0) : ℝ × ℝ) r ∩ (Set.Icc (-1) 1 ×ˢ ({0} : Set ℝ)) := by
        ext ⟨c, d⟩
        simp only [Set.mem_inter_iff, mem_ball', cross, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_Icc]
        constructor
        · rintro ⟨⟨h3, h4⟩, h5, h6, h7⟩
          refine ⟨⟨h3, h4⟩, abs_le.1 h6, ?_⟩
          rcases mul_eq_zero.1 h5 with h | h
          · subst h; simp at h3; linarith
          · exact h
        · rintro ⟨h3, h7, rfl⟩
          exact ⟨h3, by simp, abs_le.2 h7, by simp⟩
      rw [key]
      exact ((convex_ball _ r).inter ((convex_Icc _ _).prod (convex_singleton 0))).isPathConnected
        ⟨(a, 0), Metric.mem_ball_self hr, abs_le.1 h1, rfl⟩

lemma cross_conn : ConnectedSpace cross :=
  isConnected_iff_connectedSpace.1
    (star0.isPathConnected (by simp [cross])).isConnected

lemma cross_lpc : LocallyPathConnectedSpace cross := by
  refine ⟨fun x => ⟨fun s => ⟨fun hs => ?_, fun ⟨t, ht, hts⟩ => Filter.mem_of_superset ht.1 hts⟩⟩⟩
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨e, he, H⟩ := cross_ball x.1 x.2
  have hm : 0 < min r e := lt_min hr he
  refine ⟨Metric.ball x (min r e), ⟨Metric.ball_mem_nhds _ hm, ?_⟩,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hrs⟩
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
  convert H _ hm (min_le_right _ _) using 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, q.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p, h2⟩, h1, rfl⟩

lemma flip_mem (u : ℤˣ) (p : cross) : (p.1.1, ((u : ℤ) : ℝ) * p.1.2) ∈ cross := by
  obtain ⟨⟨a, b⟩, h, h1, h2⟩ := p
  have h' : a * b = 0 := h
  have h1' : |a| ≤ 1 := h1
  have h2' : |b| ≤ 1 := h2
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨by simpa using h', h1', by simpa using h2'⟩
  · exact ⟨by simpa using h', h1', by simpa using h2'⟩

/-- The sign group acts on the cross by reflecting the second coordinate. -/
instance act : MulAction ℤˣ cross where
  smul u p := ⟨(p.1.1, ((u : ℤ) : ℝ) * p.1.2), flip_mem u p⟩
  one_smul p := by
    apply Subtype.ext
    change (p.1.1, (((1 : ℤˣ) : ℤ) : ℝ) * p.1.2) = p.1
    simp
  mul_smul u v p := by
    apply Subtype.ext
    change (p.1.1, (((u * v : ℤˣ) : ℤ) : ℝ) * p.1.2)
      = (p.1.1, ((u : ℤ) : ℝ) * (((v : ℤ) : ℝ) * p.1.2))
    push_cast
    rw [mul_assoc]

lemma smul_val (u : ℤˣ) (p : cross) : (u • p).1 = (p.1.1, ((u : ℤ) : ℝ) * p.1.2) := rfl

instance : ContinuousConstSMul ℤˣ cross where
  continuous_const_smul u := by
    refine Continuous.subtype_mk (f := fun p : cross => (p.1.1, ((u : ℤ) : ℝ) * p.1.2)) ?_ _
    fun_prop

instance : FaithfulSMul ℤˣ cross where
  eq_of_smul_eq_smul {u v} h := by
    have := congrArg (fun q : cross => q.1.2) (h ⟨(0, 1), by simp [cross]⟩)
    simp only [smul_val, mul_one] at this
    exact Units.ext (by exact_mod_cast this)

/-- The end point of the arm that is fixed pointwise. -/
def e : cross := ⟨(1, 0), by simp [cross]⟩

lemma near (u : ℤˣ) : ∀ᶠ y in nhds e, u • y = y := by
  have : ∀ᶠ y in nhds e, (0 : ℝ) < y.1.1 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun y : cross => y.1.1)).mem_nhds
      (by simp [e])
  filter_upwards [this] with y hy
  have h0 : y.1.2 = 0 := (mul_eq_zero.1 y.2.1).resolve_left hy.ne'
  apply Subtype.ext
  rw [smul_val, h0, mul_zero, ← h0]

end OMA.P_mo_64517_c2

open OMA.S_mo_64517_c2 OMA.P_mo_64517_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_64517_c2.main := by
  intro H
  have : CompactSpace cross := isCompact_iff_compactSpace.1 cross_compact
  have := cross_conn
  have := cross_lpc
  have hs : ∀ u : ℤˣ, u ∈ MulAction.stabilizer ℤˣ e := fun u => (near u).self_of_nhds
  have h := @H ℤˣ cross _ _ _ _ _ _ _ _ _ _ e ⟨1, hs 1⟩ ⟨-1, hs (-1)⟩ (by
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [near 1, near (-1)] with y h1 h2
    exact h1.trans h2.symm)
  have h' : (1 : ℤˣ) = -1 := congrArg Subtype.val h
  exact absurd h' (by decide)
