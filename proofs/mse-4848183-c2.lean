import OMAStatements.S_mse_4848183_c2

open OMA.S_mse_4848183_c2

namespace OMA.P_mse_4848183_c2

noncomputable def r : ℝ := Real.sqrt 2

lemma hr_sq : r * r = 2 := Real.mul_self_sqrt (by norm_num)

lemma hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)

lemma hr_lo : (141 / 100 : ℝ) < r := by
  nlinarith [hr_sq, hr_pos]

lemma hr_hi : r < (142 / 100 : ℝ) := by
  nlinarith [hr_sq, hr_pos]

noncomputable def segs : Fin 11 → Point × Point
  | 0 => (![0, 0, 0], ![0, 2 + r, 2 + r])
  | 1 => (![0, 0, 1], ![1 + r, 0, 1])
  | 2 => (![0, 0, 2], ![2, 2, 2])
  | 3 => (![0, 1, 0], ![2, 1, 2])
  | 4 => (![0, 2, 0], ![2 + r, -r, 0])
  | 5 => (![1, 2, 0], ![1, 2, 1 + r])
  | 6 => (![2, 0, 2], ![2, 2, 0])
  | 7 => (![0, 2 + r, 2 + r], ![2 + r, -r, 0])
  | 8 => (![0, 1, 2], ![0, 2, 1])
  | 9 => (![1, 0, 0], ![1, 0, 2])
  | 10 => (![2, 1, 0], ![2, 2, 1])

noncomputable def seg (i : Fin 11) : Set Point :=
  segment ℝ (segs i).1 (segs i).2

noncomputable def segUnion (S : Finset (Fin 11)) : Set Point :=
  ⋃ i ∈ S, seg i

lemma union_eq_segUnion : union segs = segUnion Finset.univ := by
  ext x
  simp [union, segUnion, seg]

lemma isClosed_seg (a b : Point) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

lemma isClosed_segUnion (S : Finset (Fin 11)) : IsClosed (segUnion S) :=
  isClosed_biUnion_finset fun i _ => isClosed_seg _ _

lemma mem_seg_of_param {a b p : Point} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : (1 - t) * a 0 + t * b 0 = p 0)
    (h1 : (1 - t) * a 1 + t * b 1 = p 1)
    (h2 : (1 - t) * a 2 + t * b 2 = p 2) :
    p ∈ segment ℝ a b := by
  rw [segment_eq_image]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  ext k
  fin_cases k <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> assumption

lemma mem_seg_iff_params {a b x : Point} :
    x ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * a 0 + t * b 0 = x 0 ∧
      (1 - t) * a 1 + t * b 1 = x 1 ∧
      (1 - t) * a 2 + t * b 2 = x 2 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ht0, ht1, rfl, rfl, rfl⟩
  · rintro ⟨t, ht0, ht1, h0, h1, h2⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    ext k
    fin_cases k <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> assumption

lemma seg_disj (c₀ c₁ c₂ : ℝ) {a₁ b₁ a₂ b₂ : Point}
    (h1 : c₀ * a₁ 0 + c₁ * a₁ 1 + c₂ * a₁ 2 < c₀ * a₂ 0 + c₁ * a₂ 1 + c₂ * a₂ 2)
    (h2 : c₀ * a₁ 0 + c₁ * a₁ 1 + c₂ * a₁ 2 < c₀ * b₂ 0 + c₁ * b₂ 1 + c₂ * b₂ 2)
    (h3 : c₀ * b₁ 0 + c₁ * b₁ 1 + c₂ * b₁ 2 < c₀ * a₂ 0 + c₁ * a₂ 1 + c₂ * a₂ 2)
    (h4 : c₀ * b₁ 0 + c₁ * b₁ 1 + c₂ * b₁ 2 < c₀ * b₂ 0 + c₁ * b₂ 1 + c₂ * b₂ 2) :
    Disjoint (segment ℝ a₁ b₁) (segment ℝ a₂ b₂) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx1, hx2⟩
  obtain ⟨t₁, ht10, ht11, e10, e11, e12⟩ := mem_seg_iff_params.mp hx1
  obtain ⟨t₂, ht20, ht21, e20, e21, e22⟩ := mem_seg_iff_params.mp hx2
  set L1a := c₀ * a₁ 0 + c₁ * a₁ 1 + c₂ * a₁ 2
  set L1b := c₀ * b₁ 0 + c₁ * b₁ 1 + c₂ * b₁ 2
  set L2a := c₀ * a₂ 0 + c₁ * a₂ 1 + c₂ * a₂ 2
  set L2b := c₀ * b₂ 0 + c₁ * b₂ 1 + c₂ * b₂ 2
  have hxL1 : c₀ * x 0 + c₁ * x 1 + c₂ * x 2 = (1 - t₁) * L1a + t₁ * L1b := by
    rw [← e10, ← e11, ← e12]
    ring
  have hxL2 : c₀ * x 0 + c₁ * x 1 + c₂ * x 2 = (1 - t₂) * L2a + t₂ * L2b := by
    rw [← e20, ← e21, ← e22]
    ring
  have hub : (1 - t₁) * L1a + t₁ * L1b ≤ max L1a L1b := by
    have ha : L1a ≤ max L1a L1b := le_max_left _ _
    have hb : L1b ≤ max L1a L1b := le_max_right _ _
    nlinarith
  have hlb : min L2a L2b ≤ (1 - t₂) * L2a + t₂ * L2b := by
    have ha : min L2a L2b ≤ L2a := min_le_left _ _
    have hb : min L2a L2b ≤ L2b := min_le_right _ _
    nlinarith
  have hsep : max L1a L1b < min L2a L2b := max_lt (lt_min h1 h2) (lt_min h3 h4)
  linarith

lemma no_inj_circle_real (g : Circle → ℝ) (hg : Continuous g) :
    ¬ Function.Injective g := by
  intro hinj
  let h : ℝ → ℝ := fun θ => g (Circle.exp θ) - g (Circle.exp (θ + Real.pi))
  have hcont : Continuous h :=
    (hg.comp Circle.exp.continuous).sub
      (hg.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const)))
  have hpi : h Real.pi = - h 0 := by
    simp only [h, zero_add]
    have h2pi : Circle.exp (Real.pi + Real.pi) = Circle.exp 0 := by
      rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]
    rw [h2pi]
    ring
  have h0_mem : (0 : ℝ) ∈ Set.Icc (h 0) (h Real.pi) ∪ Set.Icc (h Real.pi) (h 0) := by
    rcases le_total (h 0) 0 with hle | hle
    · left; refine ⟨hle, ?_⟩; linarith
    · right; refine ⟨?_, hle⟩; linarith
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Icc 0 Real.pi, h θ = 0 := by
    rcases h0_mem with hmem | hmem
    · exact intermediate_value_Icc Real.pi_pos.le hcont.continuousOn hmem
    · exact intermediate_value_Icc' Real.pi_pos.le hcont.continuousOn hmem
  have hge : g (Circle.exp θ) = g (Circle.exp (θ + Real.pi)) := sub_eq_zero.mp hθ
  have hexp : Circle.exp θ = Circle.exp (θ + Real.pi) := hinj hge
  have h1 : Circle.exp Real.pi = 1 := by
    have := (congrArg (fun z => (Circle.exp θ)⁻¹ * z) hexp).symm
    simpa [Circle.exp_add] using this
  exact Circle.exp_pi_ne_one h1

lemma no_circle_in_segment (a b : Point) (f : Circle → Point)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hf_range : Set.range f ⊆ segment ℝ a b) : False := by
  by_cases hab : a = b
  · subst hab
    have h1 : f 1 ∈ segment ℝ a a := hf_range ⟨1, rfl⟩
    have hpi : f (Circle.exp Real.pi) ∈ segment ℝ a a := hf_range ⟨Circle.exp Real.pi, rfl⟩
    rw [segment_same] at h1 hpi
    have heq : f 1 = f (Circle.exp Real.pi) := h1.symm ▸ hpi.symm ▸ rfl
    have hpi1 : Circle.exp Real.pi = 1 := (hf_inj heq).symm
    exact Circle.exp_pi_ne_one hpi1
  · let g : Circle → ℝ := fun z => ∑ k : Fin 3, (b k - a k) * (f z k - a k)
    have hg_cont : Continuous g := by
      refine continuous_finset_sum _ fun k _ => ?_
      exact continuous_const.mul (((continuous_apply k).comp hf_cont).sub continuous_const)
    have hg_inj : Function.Injective g := by
      intro z₁ z₂ hz
      obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp (hf_range ⟨z₁, rfl⟩)
      obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp (hf_range ⟨z₂, rfl⟩)
      have hnorm : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 := by
        have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 := by
          by_contra hcon
          push_neg at hcon
          apply hab
          ext k
          fin_cases k <;> [exact hcon.1; exact hcon.2.1; exact hcon.2.2]
        rcases hne with h | h | h
        · have : 0 < (b 0 - a 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)
          positivity
        · have : 0 < (b 1 - a 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)
          positivity
        · have : 0 < (b 2 - a 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)
          positivity
      have hg1 : g z₁ = t₁ * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2) := by
        simp only [g, Fin.sum_univ_three]
        rw [← h10, ← h11, ← h12]
        ring
      have hg2 : g z₂ = t₂ * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2) := by
        simp only [g, Fin.sum_univ_three]
        rw [← h20, ← h21, ← h22]
        ring
      have ht_eq : t₁ = t₂ := by
        have hmul : t₁ * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2) =
            t₂ * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2) := by
          rw [← hg1, ← hg2, hz]
        exact mul_right_cancel₀ hnorm.ne' hmul
      apply hf_inj
      ext k
      fin_cases k
      · dsimp; rw [← h10, ← h20, ht_eq]
      · dsimp; rw [← h11, ← h21, ht_eq]
      · dsimp; rw [← h12, ← h22, ht_eq]
    exact no_inj_circle_real g hg_cont hg_inj

lemma circle_diff_singleton_isPreconnected (z₀ : Circle) :
    IsPreconnected ({z₀}ᶜ : Set Circle) := by
  let θ₀ : ℝ := Complex.arg z₀
  have hθ₀ : Circle.exp θ₀ = z₀ := Circle.exp_arg z₀
  have him : Circle.exp '' Set.Ioo θ₀ (θ₀ + 2 * Real.pi) = ({z₀}ᶜ : Set Circle) := by
    ext w
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩ heq
      rw [← hθ₀, Circle.exp_eq_exp] at heq
      obtain ⟨m, hm⟩ := heq
      have hm_pos : (0 : ℝ) < (m : ℝ) * (2 * Real.pi) := by linarith
      have hm_lt : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
      have hm0 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
      have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hm0z : 0 < m := by exact_mod_cast hm0
      have hm1z : m < 1 := by exact_mod_cast hm1
      omega
    · intro hw
      let φ : ℝ := Complex.arg w
      have hφ_neg : -Real.pi < φ := Complex.neg_pi_lt_arg w
      have hφ_le : φ ≤ Real.pi := Complex.arg_le_pi w
      have hθ₀_neg : -Real.pi < θ₀ := Complex.neg_pi_lt_arg z₀
      have hθ₀_le : θ₀ ≤ Real.pi := Complex.arg_le_pi z₀
      have hφ_ne : φ ≠ θ₀ := by
        intro h
        apply hw
        rw [← Circle.exp_arg w, ← hθ₀]
        exact congrArg Circle.exp h
      rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
      · refine ⟨φ + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
        · linarith
        · linarith
        · rw [Circle.exp_add_two_pi, Circle.exp_arg]
      · refine ⟨φ, ⟨hgt, ?_⟩, Circle.exp_arg w⟩
        linarith
  rw [← him]
  exact isPreconnected_Ioo.image Circle.exp Circle.exp.continuous.continuousOn

lemma range_subset_of_inter_singleton {A B : Set Point} {p : Point} {f : Circle → Point}
    (hA : IsClosed A) (hB : IsClosed B)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hf_range : Set.range f ⊆ A ∪ B)
    (hinter : A ∩ B ⊆ {p}) :
    Set.range f ⊆ A ∨ Set.range f ⊆ B := by
  by_cases hp : ∃ z₀ : Circle, f z₀ = p ∧ p ∈ A ∧ p ∈ B
  · obtain ⟨z₀, hz₀, hpA, hpB⟩ := hp
    have hconn := circle_diff_singleton_isPreconnected z₀
    have hsub : ({z₀}ᶜ : Set Circle) ⊆ f ⁻¹' A ∪ f ⁻¹' B := by
      intro z _
      exact hf_range ⟨z, rfl⟩
    have hdisj : ({z₀}ᶜ : Set Circle) ∩ (f ⁻¹' A ∩ f ⁻¹' B) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hfzA hfzB
      have hfp : f z = p := hinter ⟨hfzA, hfzB⟩
      exact hz (hf_inj (hfp.trans hz₀.symm))
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn
        (f ⁻¹' A) (f ⁻¹' B) (hA.preimage hf_cont) (hB.preimage hf_cont) hsub hdisj with h1 | h2
    · left
      rintro _ ⟨z, rfl⟩
      by_cases hz : z = z₀
      · subst hz; rw [hz₀]; exact hpA
      · exact h1 hz
    · right
      rintro _ ⟨z, rfl⟩
      by_cases hz : z = z₀
      · subst hz; rw [hz₀]; exact hpB
      · exact h2 hz
  · have hdisj : Disjoint (f ⁻¹' A) (f ⁻¹' B) := by
      rw [Set.disjoint_iff]
      intro z ⟨hzA, hzB⟩
      have hfp : f z = p := hinter ⟨hzA, hzB⟩
      exact hp ⟨z, hfp, hfp ▸ hzA, hfp ▸ hzB⟩
    have hcov : f ⁻¹' A ∪ f ⁻¹' B = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hf_range ⟨z, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ
        (f ⁻¹' A) (f ⁻¹' B) (hA.preimage hf_cont) (hB.preimage hf_cont)
        (by rw [hcov]) (by simpa [Set.disjoint_iff] using hdisj) with h1 | h2
    · left; rintro _ ⟨z, rfl⟩; exact h1 (Set.mem_univ z)
    · right; rintro _ ⟨z, rfl⟩; exact h2 (Set.mem_univ z)

lemma peel_leaf {i : Fin 11} {S : Finset (Fin 11)} {p : Point} {f : Circle → Point}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hf_range : Set.range f ⊆ seg i ∪ segUnion S)
    (hinter : ∀ k ∈ S, seg i ∩ seg k ⊆ {p}) :
    Set.range f ⊆ segUnion S := by
  have hinter' : seg i ∩ segUnion S ⊆ {p} := by
    intro x ⟨hx1, hx2⟩
    simp only [segUnion, Set.mem_iUnion, exists_prop] at hx2
    obtain ⟨k, hk, hxk⟩ := hx2
    exact hinter k hk ⟨hx1, hxk⟩
  rcases range_subset_of_inter_singleton (isClosed_seg _ _) (isClosed_segUnion S)
      hf_cont hf_inj hf_range hinter' with hi | hS
  · exact False.elim (no_circle_in_segment _ _ f hf_cont hf_inj hi)
  · exact hS

lemma segUnion_insert (i : Fin 11) (S : Finset (Fin 11)) :
    segUnion (insert i S) = seg i ∪ segUnion S := by
  ext x
  simp [segUnion]

lemma segUnion_singleton (i : Fin 11) :
    segUnion {i} = seg i := by
  ext x
  simp [segUnion]

-- 45 pairwise disjointness lemmas
lemma d_0_1 : Disjoint (seg 0) (seg 1) := by
  refine seg_disj 0 (-1) 1 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_0_2 : Disjoint (seg 0) (seg 2) := by
  refine seg_disj 1 (-1) 1 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_0_3 : Disjoint (seg 0) (seg 3) := by
  refine seg_disj 1 1 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_0_4 : Disjoint (seg 0) (seg 4) := by
  refine seg_disj 1 1 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_0_5 : Disjoint (seg 0) (seg 5) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_0_6 : Disjoint (seg 0) (seg 6) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_0_9 : Disjoint (seg 0) (seg 9) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_0_10 : Disjoint (seg 0) (seg 10) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_1_2 : Disjoint (seg 1) (seg 2) := by
  refine seg_disj 0 0 1 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_1_3 : Disjoint (seg 1) (seg 3) := by
  refine seg_disj 0 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_1_4 : Disjoint (seg 1) (seg 4) := by
  refine seg_disj 0 0 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_1_5 : Disjoint (seg 1) (seg 5) := by
  refine seg_disj 0 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_1_6 : Disjoint (seg 1) (seg 6) := by
  refine seg_disj 0 1 1 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_1_8 : Disjoint (seg 1) (seg 8) := by
  refine seg_disj 0 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_1_10 : Disjoint (seg 1) (seg 10) := by
  refine seg_disj 0 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_2_3 : Disjoint (seg 2) (seg 3) := by
  refine seg_disj 1 (-1) (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_2_4 : Disjoint (seg 2) (seg 4) := by
  refine seg_disj 0 0 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_2_5 : Disjoint (seg 2) (seg 5) := by
  refine seg_disj (-1) 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_2_6 : Disjoint (seg 2) (seg 6) := by
  refine seg_disj 1 (-1) (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_2_8 : Disjoint (seg 2) (seg 8) := by
  refine seg_disj (-1) 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_2_9 : Disjoint (seg 2) (seg 9) := by
  refine seg_disj 1 (-1) 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_2_10 : Disjoint (seg 2) (seg 10) := by
  refine seg_disj 0 0 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_3_4 : Disjoint (seg 3) (seg 4) := by
  refine seg_disj 1 1 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_3_5 : Disjoint (seg 3) (seg 5) := by
  refine seg_disj 0 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_3_6 : Disjoint (seg 3) (seg 6) := by
  refine seg_disj 1 (-1) (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_3_8 : Disjoint (seg 3) (seg 8) := by
  refine seg_disj (-1) 0 1 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_3_9 : Disjoint (seg 3) (seg 9) := by
  refine seg_disj 0 (-1) 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_3_10 : Disjoint (seg 3) (seg 10) := by
  refine seg_disj 1 0 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_4_5 : Disjoint (seg 4) (seg 5) := by
  refine seg_disj 1 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_4_6 : Disjoint (seg 4) (seg 6) := by
  refine seg_disj 1 1 1 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_4_8 : Disjoint (seg 4) (seg 8) := by
  refine seg_disj 0 0 1 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_4_9 : Disjoint (seg 4) (seg 9) := by
  refine seg_disj (-1) (-1) 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_4_10 : Disjoint (seg 4) (seg 10) := by
  refine seg_disj 1 1 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_5_6 : Disjoint (seg 5) (seg 6) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_5_8 : Disjoint (seg 5) (seg 8) := by
  refine seg_disj (-1) 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_5_9 : Disjoint (seg 5) (seg 9) := by
  refine seg_disj 0 (-1) 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_5_10 : Disjoint (seg 5) (seg 10) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_6_8 : Disjoint (seg 6) (seg 8) := by
  refine seg_disj (-1) 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_6_9 : Disjoint (seg 6) (seg 9) := by
  refine seg_disj (-1) 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_7_8 : Disjoint (seg 7) (seg 8) := by
  refine seg_disj (-1) 0 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_7_9 : Disjoint (seg 7) (seg 9) := by
  refine seg_disj (-1) (-1) 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_7_10 : Disjoint (seg 7) (seg 10) := by
  refine seg_disj (-1) 0 (-1) ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_8_9 : Disjoint (seg 8) (seg 9) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_8_10 : Disjoint (seg 8) (seg 10) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])
lemma d_9_10 : Disjoint (seg 9) (seg 10) := by
  refine seg_disj 1 0 0 ?_ ?_ ?_ ?_ <;> (dsimp [seg, segs]; linarith [hr_lo, hr_hi])

-- 10 intersection witnesses and uniqueness
noncomputable def p_0_7 : Point := ![0, 2 + r, 2 + r]
noncomputable def p_1_7 : Point := ![1 + r, 0, 1]
noncomputable def p_2_7 : Point := ![r, r, 2]
noncomputable def p_3_7 : Point := ![(2 + r) / 2, 1, (2 + r) / 2]
noncomputable def p_4_7 : Point := ![2 + r, -r, 0]
noncomputable def p_5_7 : Point := ![1, 2, 1 + r]
noncomputable def p_6_7 : Point := ![2, 2 - r, r]
noncomputable def p_0_8 : Point := ![0, 3 / 2, 3 / 2]
noncomputable def p_1_9 : Point := ![1, 0, 1]
noncomputable def p_6_10 : Point := ![2, 3 / 2, 1 / 2]

lemma p_0_7_mem : p_0_7 ∈ seg 0 ∩ seg 7 := by
  refine ⟨?_, ?_⟩
  · exact mem_seg_of_param (t := 1) (by norm_num) (by norm_num)
      (by dsimp [segs, p_0_7]; ring) (by dsimp [segs, p_0_7]; ring) (by dsimp [segs, p_0_7]; ring)
  · exact mem_seg_of_param (t := 0) (by norm_num) (by norm_num)
      (by dsimp [segs, p_0_7]; ring) (by dsimp [segs, p_0_7]; ring) (by dsimp [segs, p_0_7]; ring)

lemma p_1_7_mem : p_1_7 ∈ seg 1 ∩ seg 7 := by
  have hrp : 0 < r := hr_pos
  have h2r : 2 + r ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · exact mem_seg_of_param (t := 1) (by norm_num) (by norm_num)
      (by dsimp [segs, p_1_7]; ring) (by dsimp [segs, p_1_7]; ring) (by dsimp [segs, p_1_7]; ring)
  · refine mem_seg_of_param (t := (1 + r) / (2 + r)) ?_ ?_ ?_ ?_ ?_
    · positivity
    · rw [div_le_one (by linarith)]; linarith
    · dsimp [segs, p_1_7]; field_simp; ring
    · dsimp [segs, p_1_7]; field_simp; ring_nf; rw [show r ^ 2 = 2 by nlinarith [hr_sq]]; ring
    · dsimp [segs, p_1_7]; field_simp; ring

lemma p_2_7_mem : p_2_7 ∈ seg 2 ∩ seg 7 := by
  refine ⟨?_, ?_⟩
  · refine mem_seg_of_param (t := r / 2) ?_ ?_ ?_ ?_ ?_
    · linarith [hr_pos]
    · linarith [hr_hi]
    · dsimp [segs, p_2_7]; ring
    · dsimp [segs, p_2_7]; ring
    · dsimp [segs, p_2_7]; ring
  · refine mem_seg_of_param (t := r - 1) ?_ ?_ ?_ ?_ ?_
    · linarith [hr_lo]
    · linarith [hr_hi]
    · dsimp [segs, p_2_7]; nlinarith [hr_sq]
    · dsimp [segs, p_2_7]; nlinarith [hr_sq]
    · dsimp [segs, p_2_7]; nlinarith [hr_sq]

lemma p_3_7_mem : p_3_7 ∈ seg 3 ∩ seg 7 := by
  refine ⟨?_, ?_⟩
  · refine mem_seg_of_param (t := (2 + r) / 4) ?_ ?_ ?_ ?_ ?_
    · linarith [hr_pos]
    · linarith [hr_hi]
    · dsimp [segs, p_3_7]; ring
    · dsimp [segs, p_3_7]; ring
    · dsimp [segs, p_3_7]; ring
  · refine mem_seg_of_param (t := 1 / 2) (by norm_num) (by norm_num) ?_ ?_ ?_
    · dsimp [segs, p_3_7]; ring
    · dsimp [segs, p_3_7]; ring
    · dsimp [segs, p_3_7]; ring

lemma p_4_7_mem : p_4_7 ∈ seg 4 ∩ seg 7 := by
  refine ⟨?_, ?_⟩
  · exact mem_seg_of_param (t := 1) (by norm_num) (by norm_num)
      (by dsimp [segs, p_4_7]; ring) (by dsimp [segs, p_4_7]; ring) (by dsimp [segs, p_4_7]; ring)
  · exact mem_seg_of_param (t := 1) (by norm_num) (by norm_num)
      (by dsimp [segs, p_4_7]; ring) (by dsimp [segs, p_4_7]; ring) (by dsimp [segs, p_4_7]; ring)

lemma p_5_7_mem : p_5_7 ∈ seg 5 ∩ seg 7 := by
  have hrp : 0 < r := hr_pos
  have h2r : 2 + r ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · exact mem_seg_of_param (t := 1) (by norm_num) (by norm_num)
      (by dsimp [segs, p_5_7]; ring) (by dsimp [segs, p_5_7]; ring) (by dsimp [segs, p_5_7]; ring)
  · refine mem_seg_of_param (t := 1 / (2 + r)) ?_ ?_ ?_ ?_ ?_
    · positivity
    · rw [div_le_one (by linarith)]; linarith
    · dsimp [segs, p_5_7]; field_simp; ring
    · dsimp [segs, p_5_7]; field_simp; ring_nf; rw [show r ^ 2 = 2 by nlinarith [hr_sq]]; ring
    · dsimp [segs, p_5_7]; field_simp; ring

lemma p_6_7_mem : p_6_7 ∈ seg 6 ∩ seg 7 := by
  refine ⟨?_, ?_⟩
  · refine mem_seg_of_param (t := (2 - r) / 2) ?_ ?_ ?_ ?_ ?_
    · linarith [hr_hi]
    · linarith [hr_pos]
    · dsimp [segs, p_6_7]; ring
    · dsimp [segs, p_6_7]; ring
    · dsimp [segs, p_6_7]; ring
  · refine mem_seg_of_param (t := 2 - r) ?_ ?_ ?_ ?_ ?_
    · linarith [hr_hi]
    · linarith [hr_lo]
    · dsimp [segs, p_6_7]; nlinarith [hr_sq]
    · dsimp [segs, p_6_7]; nlinarith [hr_sq]
    · dsimp [segs, p_6_7]; nlinarith [hr_sq]

lemma p_0_8_mem : p_0_8 ∈ seg 0 ∩ seg 8 := by
  have hrp : 0 < r := hr_pos
  have h2r : 2 + r ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · refine mem_seg_of_param (t := (3 / 2) / (2 + r)) ?_ ?_ ?_ ?_ ?_
    · positivity
    · rw [div_le_one (by linarith)]; linarith [hr_lo]
    · dsimp [segs, p_0_8]; ring
    · dsimp [segs, p_0_8]; field_simp; ring
    · dsimp [segs, p_0_8]; field_simp; ring
  · refine mem_seg_of_param (t := 1 / 2) (by norm_num) (by norm_num) ?_ ?_ ?_
    · dsimp [segs, p_0_8]; ring
    · dsimp [segs, p_0_8]; ring
    · dsimp [segs, p_0_8]; ring

lemma p_1_9_mem : p_1_9 ∈ seg 1 ∩ seg 9 := by
  have hrp : 0 < r := hr_pos
  have h1r : 1 + r ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · refine mem_seg_of_param (t := 1 / (1 + r)) ?_ ?_ ?_ ?_ ?_
    · positivity
    · rw [div_le_one (by linarith)]; linarith
    · dsimp [segs, p_1_9]; field_simp; ring
    · dsimp [segs, p_1_9]; ring
    · dsimp [segs, p_1_9]; ring
  · refine mem_seg_of_param (t := 1 / 2) (by norm_num) (by norm_num) ?_ ?_ ?_
    · dsimp [segs, p_1_9]; ring
    · dsimp [segs, p_1_9]; ring
    · dsimp [segs, p_1_9]; ring

lemma p_6_10_mem : p_6_10 ∈ seg 6 ∩ seg 10 := by
  refine ⟨?_, ?_⟩
  · refine mem_seg_of_param (t := 3 / 4) (by norm_num) (by norm_num) ?_ ?_ ?_
    · dsimp [segs, p_6_10]; ring
    · dsimp [segs, p_6_10]; ring
    · dsimp [segs, p_6_10]; ring
  · refine mem_seg_of_param (t := 1 / 2) (by norm_num) (by norm_num) ?_ ?_ ?_
    · dsimp [segs, p_6_10]; ring
    · dsimp [segs, p_6_10]; ring
    · dsimp [segs, p_6_10]; ring

lemma inter_0_7 : seg 0 ∩ seg 7 ⊆ {p_0_7} := by
  rintro x ⟨hx0, hx7⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx0
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx7
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  have ht2 : t₂ = 0 := by nlinarith [hr_pos, h10, h20]
  subst ht2
  ext k; fin_cases k <;> dsimp [p_0_7] <;> linarith

lemma inter_1_7 : seg 1 ∩ seg 7 ⊆ {p_1_7} := by
  rintro x ⟨hx1, hx7⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx1
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx7
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  have htr : t₂ * r = 1 := by linarith
  have ht2 : t₂ = r / 2 := by
    have : 2 * t₂ - r = 0 := by linarith
    linarith
  have hx0 : x 0 = 1 + r := by
    have hsq : r * r = 2 := hr_sq
    nlinarith [h20, ht2, hsq]
  ext k; fin_cases k <;> dsimp [p_1_7] <;> linarith

lemma inter_2_7 : seg 2 ∩ seg 7 ⊆ {p_2_7} := by
  rintro x ⟨hx2, hx7⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx2
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx7
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  have htr : t₂ + t₂ * r = 1 := by linarith
  have ht2 : t₂ = r - 1 := by
    have hmul : (t₂ - (r - 1)) * (1 + r) = 0 := by
      have hsq : r * r = 2 := hr_sq
      nlinarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith [hr_pos]
  have hx0 : x 0 = r := by
    have hsq : r * r = 2 := hr_sq
    nlinarith [h20, ht2, hsq]
  ext k; fin_cases k <;> dsimp [p_2_7] <;> linarith

lemma inter_3_7 : seg 3 ∩ seg 7 ⊆ {p_3_7} := by
  rintro x ⟨hx3, hx7⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx3
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx7
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  have ht2 : t₂ = 1 / 2 := by
    have hmul : (2 * t₂ - 1) * (1 + r) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith [hr_pos]
  subst ht2
  ext k; fin_cases k <;> dsimp [p_3_7] <;> linarith

lemma inter_4_7 : seg 4 ∩ seg 7 ⊆ {p_4_7} := by
  rintro x ⟨hx4, hx7⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx4
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx7
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  have ht2 : t₂ = 1 := by
    have hmul : (1 - t₂) * (2 + r) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith [hr_pos]
  subst ht2
  ext k; fin_cases k <;> dsimp [p_4_7] <;> linarith

lemma inter_5_7 : seg 5 ∩ seg 7 ⊆ {p_5_7} := by
  rintro x ⟨hx5, hx7⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx5
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx7
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  have hx2 : x 2 = 1 + r := by linarith
  ext k; fin_cases k <;> dsimp [p_5_7] <;> linarith

lemma inter_6_7 : seg 6 ∩ seg 7 ⊆ {p_6_7} := by
  rintro x ⟨hx6, hx7⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx6
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx7
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  have ht2 : t₂ = 2 - r := by
    have hmul : (t₂ - (2 - r)) * (2 + r) = 0 := by
      have hsq : r * r = 2 := hr_sq
      nlinarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith [hr_pos]
  have hx2 : x 2 = r := by
    have hsq : r * r = 2 := hr_sq
    nlinarith [h22, ht2, hsq]
  ext k; fin_cases k <;> dsimp [p_6_7] <;> linarith

lemma inter_8_0 : seg 8 ∩ seg 0 ⊆ {p_0_8} := by
  rintro x ⟨hx8, hx0⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx8
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx0
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  ext k; fin_cases k <;> dsimp [p_0_8] <;> linarith

lemma inter_9_1 : seg 9 ∩ seg 1 ⊆ {p_1_9} := by
  rintro x ⟨hx9, hx1⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx9
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx1
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  ext k; fin_cases k <;> dsimp [p_1_9] <;> linarith

lemma inter_10_6 : seg 10 ∩ seg 6 ⊆ {p_6_10} := by
  rintro x ⟨hx10, hx6⟩
  obtain ⟨t₁, _, _, h10, h11, h12⟩ := mem_seg_iff_params.mp hx10
  obtain ⟨t₂, _, _, h20, h21, h22⟩ := mem_seg_iff_params.mp hx6
  dsimp [segs] at h10 h11 h12 h20 h21 h22
  ext k; fin_cases k <;> dsimp [p_6_10] <;> linarith

lemma seg_isPreconnected (i : Fin 11) : IsPreconnected (seg i) :=
  (convex_segment _ _).isPreconnected

lemma tree_isConnected : IsConnected (union segs) := by
  rw [union_eq_segUnion]
  have hne : (segUnion Finset.univ).Nonempty := by
    refine ⟨(segs 0).1, ?_⟩
    simp only [segUnion, Set.mem_iUnion, exists_prop]
    exact ⟨0, Finset.mem_univ 0, left_mem_segment ℝ _ _⟩
  refine ⟨hne, ?_⟩
  have h7 : IsPreconnected (seg 7) := seg_isPreconnected 7
  have h07 : IsPreconnected (seg 0 ∪ seg 7) :=
    IsPreconnected.union' ⟨p_0_7, p_0_7_mem⟩ (seg_isPreconnected 0) h7
  have h107 : IsPreconnected (seg 1 ∪ (seg 0 ∪ seg 7)) :=
    IsPreconnected.union' ⟨p_1_7, p_1_7_mem.1, Or.inr p_1_7_mem.2⟩ (seg_isPreconnected 1) h07
  have h2107 : IsPreconnected (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7))) :=
    IsPreconnected.union' ⟨p_2_7, p_2_7_mem.1, Or.inr (Or.inr p_2_7_mem.2)⟩
      (seg_isPreconnected 2) h107
  have h32107 : IsPreconnected (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7)))) :=
    IsPreconnected.union' ⟨p_3_7, p_3_7_mem.1, Or.inr (Or.inr (Or.inr p_3_7_mem.2))⟩
      (seg_isPreconnected 3) h2107
  have h432107 : IsPreconnected (seg 4 ∪ (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7))))) :=
    IsPreconnected.union' ⟨p_4_7, p_4_7_mem.1, Or.inr (Or.inr (Or.inr (Or.inr p_4_7_mem.2)))⟩
      (seg_isPreconnected 4) h32107
  have h5432107 : IsPreconnected
      (seg 5 ∪ (seg 4 ∪ (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7)))))) :=
    IsPreconnected.union'
      ⟨p_5_7, p_5_7_mem.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p_5_7_mem.2))))⟩
      (seg_isPreconnected 5) h432107
  have h65432107 : IsPreconnected
      (seg 6 ∪ (seg 5 ∪ (seg 4 ∪ (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7))))))) :=
    IsPreconnected.union'
      ⟨p_6_7, p_6_7_mem.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p_6_7_mem.2)))))⟩
      (seg_isPreconnected 6) h5432107
  have h8 : IsPreconnected
      (seg 8 ∪ (seg 6 ∪ (seg 5 ∪ (seg 4 ∪ (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7)))))))) :=
    IsPreconnected.union'
      ⟨p_0_8, p_0_8_mem.2,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p_0_8_mem.1))))))⟩
      (seg_isPreconnected 8) h65432107
  have h9 : IsPreconnected
      (seg 9 ∪ (seg 8 ∪ (seg 6 ∪ (seg 5 ∪ (seg 4 ∪ (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7))))))))) :=
    IsPreconnected.union'
      ⟨p_1_9, p_1_9_mem.2,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p_1_9_mem.1))))))⟩
      (seg_isPreconnected 9) h8
  have h10 : IsPreconnected
      (seg 10 ∪ (seg 9 ∪ (seg 8 ∪ (seg 6 ∪ (seg 5 ∪ (seg 4 ∪ (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7)))))))))) :=
    IsPreconnected.union'
      ⟨p_6_10, p_6_10_mem.2, Or.inr (Or.inr (Or.inl p_6_10_mem.1))⟩
      (seg_isPreconnected 10) h9
  have huniv : segUnion Finset.univ =
      seg 10 ∪ (seg 9 ∪ (seg 8 ∪ (seg 6 ∪ (seg 5 ∪ (seg 4 ∪ (seg 3 ∪ (seg 2 ∪ (seg 1 ∪ (seg 0 ∪ seg 7))))))))) := by
    ext x
    simp only [segUnion, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all
    · intro hx
      rcases hx with h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨10, h⟩
      · exact ⟨9, h⟩
      · exact ⟨8, h⟩
      · exact ⟨6, h⟩
      · exact ⟨5, h⟩
      · exact ⟨4, h⟩
      · exact ⟨3, h⟩
      · exact ⟨2, h⟩
      · exact ⟨1, h⟩
      · exact ⟨0, h⟩
      · exact ⟨7, h⟩
  rw [huniv]
  exact h10

lemma tree_no_circle :
    ¬ ∃ f : Circle → Point, Continuous f ∧ Function.Injective f ∧ Set.range f ⊆ union segs := by
  rintro ⟨f, hf_cont, hf_inj, hf_range⟩
  rw [union_eq_segUnion] at hf_range
  have hd : ∀ {i j : Fin 11}, Disjoint (seg i) (seg j) → ∀ p : Point, seg i ∩ seg j ⊆ {p} := by
    intro i j hij p x hx
    exact False.elim (Set.disjoint_iff.mp hij hx)
  have hS10 : Set.range f ⊆ segUnion {9, 8, 6, 5, 4, 3, 2, 1, 0, 7} := by
    refine peel_leaf (i := 10) (p := p_6_10) hf_cont hf_inj ?_ ?_
    · convert hf_range using 1
      rw [← segUnion_insert]
      congr 1
      decide
    · intro k hk
      fin_cases hk
      · exact hd d_9_10.symm _
      · exact hd d_8_10.symm _
      · exact inter_10_6
      · exact hd d_5_10.symm _
      · exact hd d_4_10.symm _
      · exact hd d_3_10.symm _
      · exact hd d_2_10.symm _
      · exact hd d_1_10.symm _
      · exact hd d_0_10.symm _
      · exact hd d_7_10.symm _
  have hS9 : Set.range f ⊆ segUnion {8, 6, 5, 4, 3, 2, 1, 0, 7} := by
    refine peel_leaf (i := 9) (p := p_1_9) hf_cont hf_inj ?_ ?_
    · convert hS10 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_8_9.symm _
      · exact hd d_6_9.symm _
      · exact hd d_5_9.symm _
      · exact hd d_4_9.symm _
      · exact hd d_3_9.symm _
      · exact hd d_2_9.symm _
      · exact inter_9_1
      · exact hd d_0_9.symm _
      · exact hd d_7_9.symm _
  have hS8 : Set.range f ⊆ segUnion {6, 5, 4, 3, 2, 1, 0, 7} := by
    refine peel_leaf (i := 8) (p := p_0_8) hf_cont hf_inj ?_ ?_
    · convert hS9 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_6_8.symm _
      · exact hd d_5_8.symm _
      · exact hd d_4_8.symm _
      · exact hd d_3_8.symm _
      · exact hd d_2_8.symm _
      · exact hd d_1_8.symm _
      · exact inter_8_0
      · exact hd d_7_8.symm _
  have hS6 : Set.range f ⊆ segUnion {5, 4, 3, 2, 1, 0, 7} := by
    refine peel_leaf (i := 6) (p := p_6_7) hf_cont hf_inj ?_ ?_
    · convert hS8 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_5_6.symm _
      · exact hd d_4_6.symm _
      · exact hd d_3_6.symm _
      · exact hd d_2_6.symm _
      · exact hd d_1_6.symm _
      · exact hd d_0_6.symm _
      · exact inter_6_7
  have hS5 : Set.range f ⊆ segUnion {4, 3, 2, 1, 0, 7} := by
    refine peel_leaf (i := 5) (p := p_5_7) hf_cont hf_inj ?_ ?_
    · convert hS6 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_4_5.symm _
      · exact hd d_3_5.symm _
      · exact hd d_2_5.symm _
      · exact hd d_1_5.symm _
      · exact hd d_0_5.symm _
      · exact inter_5_7
  have hS4 : Set.range f ⊆ segUnion {3, 2, 1, 0, 7} := by
    refine peel_leaf (i := 4) (p := p_4_7) hf_cont hf_inj ?_ ?_
    · convert hS5 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_3_4.symm _
      · exact hd d_2_4.symm _
      · exact hd d_1_4.symm _
      · exact hd d_0_4.symm _
      · exact inter_4_7
  have hS3 : Set.range f ⊆ segUnion {2, 1, 0, 7} := by
    refine peel_leaf (i := 3) (p := p_3_7) hf_cont hf_inj ?_ ?_
    · convert hS4 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_2_3.symm _
      · exact hd d_1_3.symm _
      · exact hd d_0_3.symm _
      · exact inter_3_7
  have hS2 : Set.range f ⊆ segUnion {1, 0, 7} := by
    refine peel_leaf (i := 2) (p := p_2_7) hf_cont hf_inj ?_ ?_
    · convert hS3 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_1_2.symm _
      · exact hd d_0_2.symm _
      · exact inter_2_7
  have hS1 : Set.range f ⊆ segUnion {0, 7} := by
    refine peel_leaf (i := 1) (p := p_1_7) hf_cont hf_inj ?_ ?_
    · convert hS2 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      · exact hd d_0_1.symm _
      · exact inter_1_7
  have hS0 : Set.range f ⊆ segUnion {7} := by
    refine peel_leaf (i := 0) (p := p_0_7) hf_cont hf_inj ?_ ?_
    · convert hS1 using 1; rw [← segUnion_insert]
    · intro k hk
      fin_cases hk
      exact inter_0_7
  rw [segUnion_singleton] at hS0
  exact no_circle_in_segment _ _ f hf_cont hf_inj hS0

lemma cover_in_seg {i : Fin 11} {p : Point} (hp : p ∈ seg i) : p ∈ union segs := by
  simp only [union, Set.mem_iUnion]
  exact ⟨i, hp⟩

lemma tree_covers_grid :
    ∀ x y z : Fin 3, (![((x : ℕ) : ℝ), ((y : ℕ) : ℝ), ((z : ℕ) : ℝ)] : Point) ∈ union segs := by
  intro x y z
  have hrp : 0 < r := hr_pos
  have hrl : (141 / 100 : ℝ) < r := hr_lo
  have h2r : 2 + r ≠ 0 := by linarith
  have h1r : 1 + r ≠ 0 := by linarith
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num
  · -- (0,0,0) on seg 0 at t=0
    refine cover_in_seg (i := 0) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (0,0,1) on seg 1 at t=0
    refine cover_in_seg (i := 1) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (0,0,2) on seg 2 at t=0
    refine cover_in_seg (i := 2) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (0,1,0) on seg 3 at t=0
    refine cover_in_seg (i := 3) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (0,1,1) on seg 0 at t=1/(2+r)
    refine cover_in_seg (i := 0) (mem_seg_of_param (t := 1 / (2 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (0,1,2) on seg 8 at t=0
    refine cover_in_seg (i := 8) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (0,2,0) on seg 4 at t=0
    refine cover_in_seg (i := 4) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (0,2,1) on seg 8 at t=1
    refine cover_in_seg (i := 8) (mem_seg_of_param (t := 1) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (0,2,2) on seg 0 at t=2/(2+r)
    refine cover_in_seg (i := 0) (mem_seg_of_param (t := 2 / (2 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (1,0,0) on seg 9 at t=0
    refine cover_in_seg (i := 9) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (1,0,1) on seg 1 at t=1/(1+r)
    refine cover_in_seg (i := 1) (mem_seg_of_param (t := 1 / (1 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (1,0,2) on seg 9 at t=1
    refine cover_in_seg (i := 9) (mem_seg_of_param (t := 1) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (1,1,0) on seg 4 at t=1/(2+r)
    refine cover_in_seg (i := 4) (mem_seg_of_param (t := 1 / (2 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (1,1,1) on seg 3 at t=1/2
    refine cover_in_seg (i := 3) (mem_seg_of_param (t := 1 / 2)
      (by norm_num) (by norm_num) ?_ ?_ ?_) <;> (dsimp [segs]; norm_num)
  · -- (1,1,2) on seg 2 at t=1/2
    refine cover_in_seg (i := 2) (mem_seg_of_param (t := 1 / 2)
      (by norm_num) (by norm_num) ?_ ?_ ?_) <;> (dsimp [segs]; norm_num)
  · -- (1,2,0) on seg 5 at t=0
    refine cover_in_seg (i := 5) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (1,2,1) on seg 5 at t=1/(1+r)
    refine cover_in_seg (i := 5) (mem_seg_of_param (t := 1 / (1 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (1,2,2) on seg 5 at t=2/(1+r)
    refine cover_in_seg (i := 5) (mem_seg_of_param (t := 2 / (1 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (2,0,0) on seg 4 at t=2/(2+r)
    refine cover_in_seg (i := 4) (mem_seg_of_param (t := 2 / (2 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (2,0,1) on seg 1 at t=2/(1+r)
    refine cover_in_seg (i := 1) (mem_seg_of_param (t := 2 / (1 + r))
      (by positivity) (by rw [div_le_one (by linarith)]; linarith) ?_ ?_ ?_) <;>
      (dsimp [segs]; field_simp; ring)
  · -- (2,0,2) on seg 6 at t=0
    refine cover_in_seg (i := 6) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (2,1,0) on seg 10 at t=0
    refine cover_in_seg (i := 10) (mem_seg_of_param (t := 0) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (2,1,1) on seg 6 at t=1/2
    refine cover_in_seg (i := 6) (mem_seg_of_param (t := 1 / 2)
      (by norm_num) (by norm_num) ?_ ?_ ?_) <;> (dsimp [segs]; norm_num)
  · -- (2,1,2) on seg 3 at t=1
    refine cover_in_seg (i := 3) (mem_seg_of_param (t := 1) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (2,2,0) on seg 6 at t=1
    refine cover_in_seg (i := 6) (mem_seg_of_param (t := 1) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (2,2,1) on seg 10 at t=1
    refine cover_in_seg (i := 10) (mem_seg_of_param (t := 1) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)
  · -- (2,2,2) on seg 2 at t=1
    refine cover_in_seg (i := 2) (mem_seg_of_param (t := 1) (by norm_num) (by norm_num) ?_ ?_ ?_) <;>
      (dsimp [segs]; norm_num)

end OMA.P_mse_4848183_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4848183_c2.main) := by
  intro h
  have hTree : IsCoveringTree OMA.P_mse_4848183_c2.segs :=
    ⟨OMA.P_mse_4848183_c2.tree_isConnected,
      OMA.P_mse_4848183_c2.tree_no_circle,
      OMA.P_mse_4848183_c2.tree_covers_grid⟩
  have h12 := h 11 OMA.P_mse_4848183_c2.segs hTree
  omega
