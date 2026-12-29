import OMAReductions.R_wp_danzer_set_R1

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #394284.
-- Compare Solomon and Weiss, Dense forests and Danzer sets,
-- arXiv:1406.3807, Theorem 1.4 and Section 5. We use finite families
-- of compact convex bodies in balls in place of rectangle nets.

namespace OMA.R_wp_danzer_set_R1_H1_R1
open Set Metric MeasureTheory

/-- Finite hitting problem in the plane. Slots may repeat. -/
def H1 : Prop :=
  let d : ℕ := 2
  ∃ C : ℕ, ∀ n : ℕ,
    ∀ F : Finset {K : Set (EuclideanSpace ℝ (Fin d)) //
      Convex ℝ K ∧ IsCompact K ∧ volume K = 1 ∧ K ⊆ closedBall 0 (4 * 2^n)},
    ∃ p : Fin (C * (2^n)^d) → ↥(closedBall (0 : EuclideanSpace ℝ (Fin d)) (4 * 2^n)),
      ∀ K ∈ F, ∃ i, (p i).val ∈ K.val

/-- The same finite problem in higher even dimensions. -/
def H2 : Prop :=
  ∀ d : ℕ, Even d → 4 ≤ d →
  ∃ C : ℕ, ∀ n : ℕ,
    ∀ F : Finset {K : Set (EuclideanSpace ℝ (Fin d)) //
      Convex ℝ K ∧ IsCompact K ∧ volume K = 1 ∧ K ⊆ closedBall 0 (4 * 2^n)},
    ∃ p : Fin (C * (2^n)^d) → ↥(closedBall (0 : EuclideanSpace ℝ (Fin d)) (4 * 2^n)),
      ∀ K ∈ F, ∃ i, (p i).val ∈ K.val

/-- Compactness turns a common bound for finite lists into one fixed
tuple meeting every member. Each single hitting condition is closed. -/
lemma slots {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (F : Set (Set X)) (closed : ∀ s ∈ F, IsClosed s) (N : ℕ)
    (finite : ∀ L : Finset ↥F, ∃ p : Fin N → ↥K, ∀ s ∈ L, ∃ i, (p i).val ∈ s.val) :
    ∃ p : Fin N → ↥K, ∀ s ∈ F, ∃ i, (p i).val ∈ s := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let T (s : ↥F) : Set (Fin N → ↥K) := ⋃ i, {p | (p i).val ∈ s.val}
  have cl (s : ↥F) : IsClosed (T s) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    exact (closed _ s.property).preimage (continuous_subtype_val.comp (continuous_apply i))
  have inter (L : Finset ↥F) : (univ ∩ ⋂ s ∈ L, T s).Nonempty := by
    obtain ⟨p, hp⟩ := finite L
    refine ⟨p, mem_univ _, mem_iInter₂.mpr fun s hs => ?_⟩
    obtain ⟨i, hi⟩ := hp s hs
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.inter_iInter_nonempty T cl inter
  refine ⟨p, fun s hs => ?_⟩
  exact mem_iUnion.mp (mem_iInter.mp hp ⟨s, hs⟩)

private lemma scale (t : ℝ) :
    ∃ n : ℕ, t ≤ 2^n ∧ (n = 0 ∨ (2 : ℝ)^n ≤ 2*t) := by
  have h := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  refine ⟨Nat.find h, (Nat.find_spec h).le, ?_⟩
  cases e : Nat.find h with
  | zero => exact Or.inl rfl
  | succ m =>
    have prev := le_of_not_gt (Nat.find_min h (show m < Nat.find h by omega))
    right
    rw [pow_succ]
    linarith

/-- Layers of radius 2^m cost at most twice the last layer's budget. -/
private lemma layers {X : Type} (T : ℕ → Set X) (C d : ℕ) (hd : 2 ≤ d)
    (size : ∀ m, (T m).Finite ∧ (T m).ncard ≤ C * (2^m)^d) (n : ℕ) :
    {x | ∃ m ≤ n, x ∈ T m}.Finite ∧
    {x | ∃ m ≤ n, x ∈ T m}.ncard ≤ 2 * C * (2^n)^d := by
  induction n with
  | zero =>
    have eq : {x | ∃ m ≤ 0, x ∈ T m} = T 0 := by ext; simp
    rw [eq]
    exact ⟨(size 0).1, (size 0).2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  | succ n ih =>
    have eq : {x | ∃ m ≤ n+1, x ∈ T m} = {x | ∃ m ≤ n, x ∈ T m} ∪ T (n+1) := by
      ext x
      constructor
      · rintro ⟨m, hm, hx⟩
        rcases lt_or_eq_of_le hm with h | rfl
        · exact Or.inl ⟨m, Nat.le_of_lt_succ h, hx⟩
        · exact Or.inr hx
      · rintro (⟨m, hm, hx⟩ | hx)
        · exact ⟨m, by omega, hx⟩
        · exact ⟨_, le_rfl, hx⟩
    rw [eq]
    refine ⟨ih.1.union (size _).1, (ncard_union_le _ _).trans ?_⟩
    have grow : 2 * C * (2^n)^d ≤ C * (2^(n+1))^d := by
      rw [pow_succ, mul_pow]
      have h : 2 ≤ (2:ℕ)^d := by
        simpa using (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (show 1 ≤ d by omega))
      calc
        _ = C * ((2^n)^d * 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    exact (Nat.add_le_add (ih.2.trans grow) (size _).2).trans (by ring_nf; omega)

private lemma assemble (d : ℕ) (hd : 2 ≤ d) (finite : ∃ C : ℕ, ∀ n : ℕ,
    ∀ F : Finset {K : Set (EuclideanSpace ℝ (Fin d)) //
      Convex ℝ K ∧ IsCompact K ∧ volume K = 1 ∧ K ⊆ closedBall 0 (4 * 2^n)},
    ∃ p : Fin (C * (2^n)^d) → ↥(closedBall (0 : EuclideanSpace ℝ (Fin d)) (4 * 2^n)),
      ∀ K ∈ F, ∃ i, (p i).val ∈ K.val) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
        (S ∩ K).Nonempty) ∧
      ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
        (S ∩ ball 0 r).Finite ∧ ((S ∩ ball 0 r).ncard : ℝ) ≤ C * r ^ d := by
  classical
  let X := EuclideanSpace ℝ (Fin d)
  obtain ⟨C, hC⟩ := finite
  let F (n : ℕ) := {K : Set X |
    Convex ℝ K ∧ IsCompact K ∧ volume K = 1 ∧ K ⊆ closedBall 0 (4 * 2^n)}
  have nets (n : ℕ) := slots (isCompact_closedBall (0 : X) (4 * 2^n)) (F n)
    (fun _ h => h.2.1.isClosed) (C * (2^n)^d) (hC n)
  choose p hit using nets
  let q := fun n i => (1/4 : ℝ) • (p n i).val
  let T (n : ℕ) : Set X := range (q n) ∩ {y | n = 0 ∨ (2 : ℝ)^n ≤ 4 * ‖y‖}
  have size (n) : (T n).Finite ∧ (T n).ncard ≤ C * (2^n)^d := by
    have sub : T n ⊆ range (q n) := inter_subset_left
    refine ⟨(finite_range _).subset sub, (ncard_le_ncard sub (finite_range _)).trans ?_⟩
    rw [← image_univ]
    refine (ncard_image_le (toFinite _)).trans ?_
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨⋃ n, T n, ?_, 2 * (C : ℝ) * 8^d, ?_⟩
  · intro K cv cp vol
    have ne : K.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at vol
      exact zero_ne_one vol
    obtain ⟨x, hx, far⟩ := cp.exists_isMaxOn ne continuous_norm.continuousOn
    obtain ⟨n, low, high⟩ := scale ‖x‖
    -- Translate without changing the volume. Dividing by four then
    -- sends every point of the translate back into K, near x.
    let z := (3 : ℝ) • x
    have nz : ‖z‖ = 3 * ‖x‖ := by norm_num [z, norm_smul]
    have member : (fun y => z + y) '' K ∈ F n := by
      refine ⟨cv.translate z, cp.image (continuous_const.add continuous_id), ?_, ?_⟩
      · rw [image_add_left, measure_preimage_add, vol]
      · rintro _ ⟨y, hy, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        have hxy : ‖y‖ ≤ ‖x‖ := far hy
        exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨i, y, hy, eq⟩ := hit n _ member
    refine ⟨q n i, mem_iUnion.mpr ⟨n, ⟨⟨i, rfl⟩, ?_⟩⟩, ?_⟩
    · rcases high with h | h
      · exact Or.inl h
      right
      have hxy : ‖y‖ ≤ ‖x‖ := far hy
      have tri : ‖z‖ ≤ ‖z + y‖ + ‖y‖ := by
        simpa using norm_sub_le (z+y) y
      dsimp only [q]
      rw [← eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)]
      linarith
    · dsimp only [q]
      rw [← eq, smul_add, show (1/4 : ℝ) • z = (3/4 : ℝ) • x by
        rw [show z = (3 : ℝ) • x from rfl, smul_smul]; norm_num]
      exact cv hx hy (by norm_num) (by norm_num) (by norm_num)
  · intro r hr
    obtain ⟨n, low, high⟩ := scale (4*r)
    have upper : (2 : ℝ)^n ≤ 8*r := by
      rcases high with rfl | h
      · norm_num; linarith
      · linarith
    have sub : (⋃ m, T m) ∩ ball 0 r ⊆ {x | ∃ m ≤ n, x ∈ T m} := by
      rintro x ⟨hx, hball⟩
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      refine ⟨m, ?_, hm⟩
      rcases hm.2 with rfl | h
      · exact Nat.zero_le _
      rw [mem_ball, dist_zero_right] at hball
      by_contra! hnm
      have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hnm
      linarith
    obtain ⟨fin, count⟩ := layers T C d hd size n
    refine ⟨fin.subset sub, ?_⟩
    calc
      _ ≤ 2 * (C : ℝ) * ((2 : ℝ)^n)^d := by
        exact_mod_cast (ncard_le_ncard sub fin).trans count
      _ ≤ 2 * (C : ℝ) * (8*r)^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) upper _) (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc (2 * (C : ℝ))]

theorem main : H1 → H2 → OMA.R_wp_danzer_set_R1.H1 := by
  intro plane higher d even hd
  apply assemble d hd
  by_cases e : d = 2
  · subst d
    exact plane
  · obtain ⟨m, eq⟩ := even
    exact higher d ⟨m, eq⟩ (by omega)

end OMA.R_wp_danzer_set_R1_H1_R1
