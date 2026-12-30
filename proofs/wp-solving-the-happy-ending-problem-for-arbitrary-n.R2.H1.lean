import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2

-- Credit: @bigdegenenergy
-- Proof of step H1: f(3) = 3 and f(4) = 5 (Esther Klein's quadrilateral theorem).
-- Method: with D the signed-area determinant, a point a in the convex hull of b c d has
-- barycentric coordinates u, vs, vt, so the product D(bcd) D(acd) D(abd) D(abc) is not positive.
-- That product is invariant under cyclic shifts, so four points with a positive product are in
-- convex position. Over five points the five such products multiply to a perfect square, so
-- one of the 4-subsets is convex.

namespace OMA.H1Proof_happy

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

abbrev E := EuclideanSpace ℝ (Fin 2)

def D (x y z : E) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

def P4 (a b c d : E) : ℝ := D b c d * D a c d * D a b d * D a b c

lemma cyc (a b c d : E) : P4 b c d a = P4 a b c d := by unfold P4 D; ring

lemma key (a b c d : E) (h : 0 < P4 a b c d) : a ∉ convexHull ℝ ({b, c, d} : Set E) := by
  intro hm
  rw [← convexJoin_singleton_segment, convexJoin_singleton_left, Set.mem_iUnion₂] at hm
  obtain ⟨_, ⟨s, t, hs, ht, hst, rfl⟩, u, v, hu, hv, huv, rfl⟩ := hm
  refine h.not_ge (Eq.trans_le ?_ (neg_nonpos.2 (show 0 ≤ u * s * t * v ^ 2 * D b c d ^ 4 by positivity)))
  obtain rfl : t = 1 - s := by linarith
  obtain rfl : v = 1 - u := by linarith
  simp [P4, D]; ring

lemma convex4 (a b c d : E) (h : 0 < P4 a b c d) : ConvexPosition {a, b, c, d} := by
  intro p hp hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  repeat' first
    | exact key _ _ _ _ h (convexHull_mono (by intro; simp; tauto) hmem)
    | rw [← cyc] at h

lemma gpD (S : Finset E) (hG : GeneralPosition S) (a b c : E) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : D a b c ≠ 0 := by
  intro h
  apply hG {a, b, c} (by simp [Finset.insert_subset_iff, *])
    (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  rw [Finset.coe_insert, Finset.coe_pair]
  refine (collinear_iff_of_mem (p₀ := a) (by simp)).2 ⟨b - a, ?_⟩
  have : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := fun h0 => hab (by
    ext i; fin_cases i <;> simp <;> nlinarith)
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩,
    ((c 0 - a 0) * (b 0 - a 0) + (c 1 - a 1) * (b 1 - a 1)) / ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
  unfold D at h
  ext i
  fin_cases i <;> simp <;> field_simp
  · linear_combination -(b 1 - a 1) * h
  · linear_combination (b 0 - a 0) * h

lemma klein (S : Finset E) (hS : S.card = 5) (hG : GeneralPosition S) :
    ∃ T ⊆ S, T.card = 4 ∧ ConvexPosition T := by
  by_contra! h
  let q : Fin 5 → E := fun i => (S.equivFinOfCardEq hS).symm i
  have hq : q.Injective := Subtype.val_injective.comp (Equiv.injective _)
  have hm : ∀ i, q i ∈ S := fun i => Finset.coe_mem _
  have n : ∀ i j k l, [i, j, k, l].Nodup → P4 (q i) (q j) (q k) (q l) < 0 := by
    intro i j k l hn
    simp at hn
    obtain ⟨⟨hij, hik, hil⟩, ⟨hjk, hjl⟩, hkl⟩ := hn
    have d := fun a b c x y z => gpD S hG _ _ _ (hm a) (hm b) (hm c) (hq.ne x) (hq.ne y) (hq.ne z)
    refine lt_of_le_of_ne (not_lt.1 fun hP => h {q i, q j, q k, q l} (by simp [Finset.insert_subset_iff, hm])
      (by simp [Finset.card_insert_of_notMem, hq.eq_iff, *]) (convex4 _ _ _ _ hP)) ?_
    unfold P4
    apply_rules [mul_ne_zero, d]
  refine (mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg (n 0 1 2 3 (by decide)) (n 0 1 2 4 (by decide)))
     (mul_pos_of_neg_of_neg (n 0 1 3 4 (by decide)) (n 0 2 3 4 (by decide)))) (n 1 2 3 4 (by decide))).not_ge ?_
  simp only [P4]; ring_nf; positivity

lemma mem3 (S : Finset E) (hS : S.card = 3) (hG : GeneralPosition S) :
    ∃ T ⊆ S, T.card = 3 ∧ ConvexPosition T := by
  refine ⟨S, subset_rfl, hS, fun p hp hmem => ?_⟩
  obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.1 (show (S.erase p).card = 2 by
    rw [Finset.card_erase_of_mem hp, hS])
  have hx : x ∈ S.erase p := by simp [h]
  have hy : y ∈ S.erase p := by simp [h]
  rw [h, Finset.coe_pair, convexHull_pair] at hmem
  obtain ⟨u, v, -, -, huv, rfl⟩ := hmem
  rw [Finset.mem_erase] at hx hy
  apply gpD _ hG x y _ hx.2 hy.2 hp hxy hx.1 hy.1
  obtain rfl : v = 1 - u := by linarith
  simp [D]; ring

noncomputable def S4 : Finset E := {!₂[0, 0], !₂[4, 0], !₂[0, 4], !₂[1, 1]}

lemma S4card : S4.card = 4 := by
  simp [S4, Finset.card_insert_of_notMem, funext_iff, Fin.forall_fin_two]

lemma S4gp : GeneralPosition S4 := by
  intro T hT hTc hcol
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hTc
  rw [Finset.coe_insert, Finset.coe_pair] at hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := x) (by simp)).1 hcol
  obtain ⟨r, hr⟩ := hv y (by simp)
  obtain ⟨s, hs⟩ := hv z (by simp)
  have hD : D x y z = 0 := by simp [D, hr, hs]; ring
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, S4, Finset.mem_insert, Finset.mem_singleton] at hT
  obtain ⟨hx, hy, hz⟩ := hT
  clear hr hs hv
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> simp [D] at hD hxy hxz hyz <;> norm_num at hD

lemma S4nc : ¬ ConvexPosition S4 := fun h => by
  refine h !₂[1, 1] (by simp [S4]) (mem_convexHull_of_exists_fintype ![1/2, 1/4, 1/4]
    ![!₂[0, 0], !₂[4, 0], !₂[0, 4]] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ]) (by intro i; fin_cases i <;> simp [S4, funext_iff, Fin.forall_fin_two]) ?_)
  ext i; fin_cases i <;> norm_num [Fin.sum_univ_succ]

lemma fN (N M : ℕ) (hM : M ∈ {M : ℕ | ∀ S : Finset E, S.card = M → GeneralPosition S →
    ∃ T ⊆ S, T.card = N ∧ ConvexPosition T}) (h5 : M ≤ 5)
    (h : ∀ T ⊆ S4, T.card = N → ConvexPosition T → M ≤ N) : f N = M :=
  le_antisymm (Nat.sInf_le hM) <| le_csInf ⟨M, hM⟩ fun m hm => by
    by_contra! hlt
    obtain ⟨t, ht, rfl⟩ := Finset.exists_subset_card_eq (s := S4) (n := m) (by rw [S4card]; omega)
    obtain ⟨T, hT, hTc, hC⟩ := hm t rfl fun U hU => S4gp U (hU.trans ht)
    have := h T (hT.trans ht) hTc hC
    have := Finset.card_le_card hT
    omega

end OMA.H1Proof_happy

theorem OMA.solution : OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2.H1 :=
  ⟨OMA.H1Proof_happy.fN 3 3 OMA.H1Proof_happy.mem3 (by omega) fun _ _ _ _ => le_rfl,
    OMA.H1Proof_happy.fN 4 5 OMA.H1Proof_happy.klein le_rfl fun T hT hTc hC => by
      rw [Finset.eq_of_subset_of_card_le hT (by rw [OMA.H1Proof_happy.S4card, hTc])] at hC
      exact (OMA.H1Proof_happy.S4nc hC).elim⟩
