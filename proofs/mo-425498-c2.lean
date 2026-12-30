import OMAStatements.S_mo_425498_c2
namespace OMA.P_mo_425498_c2
abbrev Pl : Type := EuclideanSpace ℝ (Fin 2)

def Tr (L : ℝ) (a b c d : Pl) : Prop :=
  ∃ p q : Pl, dist a p + dist b p + dist p q + dist c q + dist d q ≤ L
def Good (L : ℝ) (a b c d : Pl) : Prop := Tr L a b c d ∨ Tr L a c b d ∨ Tr L a d b c

lemma Tr.sw {L : ℝ} {a b c d : Pl} (h : Tr L a b c d) : Tr L b a c d := by
  obtain ⟨p, q, h⟩ := h; exact ⟨p, q, by linarith⟩
lemma Tr.sw' {L : ℝ} {a b c d : Pl} (h : Tr L a b c d) : Tr L a b d c := by
  obtain ⟨p, q, h⟩ := h; exact ⟨p, q, by linarith⟩
lemma Tr.fl {L : ℝ} {a b c d : Pl} (h : Tr L a b c d) : Tr L c d a b := by
  obtain ⟨p, q, h⟩ := h; exact ⟨q, p, by rw [dist_comm q p]; linarith⟩
lemma Good.s12 {L : ℝ} {a b c d : Pl} (h : Good L a b c d) : Good L b a c d := by
  rcases h with h | h | h
  · exact Or.inl h.sw
  · exact Or.inr (Or.inr h.fl)
  · exact Or.inr (Or.inl h.fl)
lemma Good.s23 {L : ℝ} {a b c d : Pl} (h : Good L a b c d) : Good L a c b d := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.sw')
lemma Good.s34 {L : ℝ} {a b c d : Pl} (h : Good L a b c d) : Good L a b d c := by
  rcases h with h | h | h
  · exact Or.inl h.sw'
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
lemma Tr.mv {L l : ℝ} {a b c d q : Pl} (h : Tr L q b c d) (hl : dist a q ≤ l) :
    Tr (L + l) a b c d := by
  obtain ⟨p, r, h⟩ := h; exact ⟨p, r, by linarith [dist_triangle a q p]⟩
lemma Good.mv {L l : ℝ} {a b c d q : Pl} (h : Good L q b c d) (hl : dist a q ≤ l) :
    Good (L + l) a b c d := by
  rcases h with h | h | h
  · exact Or.inl (h.mv hl)
  · exact Or.inr (Or.inl (h.mv hl))
  · exact Or.inr (Or.inr (h.mv hl))
lemma Good.mono {L M : ℝ} {a b c d : Pl} (h : Good L a b c d) (hl : L ≤ M) : Good M a b c d := by
  rcases h with ⟨p, q, h⟩ | ⟨p, q, h⟩ | ⟨p, q, h⟩
  · exact Or.inl ⟨p, q, h.trans hl⟩
  · exact Or.inr (Or.inl ⟨p, q, h.trans hl⟩)
  · exact Or.inr (Or.inr ⟨p, q, h.trans hl⟩)
/-- three points of the plane: a common junction -/
lemma Good.star {L : ℝ} {q c d : Pl} (h : Good L q q c d) :
    ∃ r, dist q r + dist c r + dist d r ≤ L := by
  rcases h with ⟨p, r, h⟩ | ⟨p, r, h⟩ | ⟨p, r, h⟩
  · exact ⟨r, by linarith [dist_triangle q p r, dist_nonneg (x := q) (y := p)]⟩
  · exact ⟨p, by linarith [dist_triangle d r p, dist_comm r p, dist_nonneg (x := q) (y := r)]⟩
  · exact ⟨p, by linarith [dist_triangle c r p, dist_comm r p, dist_nonneg (x := q) (y := r)]⟩

lemma par {x y a : Pl} (h : a ∈ segment ℝ x y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = AffineMap.lineMap x y t := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, rfl⟩
lemma dl (x y : Pl) (s t : ℝ) :
    dist (AffineMap.lineMap x y s : Pl) (AffineMap.lineMap x y t) = |s - t| * dist x y := by
  rw [dist_lineMap_lineMap, Real.dist_eq]
lemma seg2 {x y a b : Pl} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
    dist a b ≤ dist x y := by
  obtain ⟨s, h1, h2, rfl⟩ := par ha
  obtain ⟨t, h3, h4, rfl⟩ := par hb
  rw [dl]
  have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [dist_nonneg (x := x) (y := y)]
lemma r3 (a b c : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    ∃ m, |a - m| + |b - m| + |c - m| ≤ 1 := by
  by_cases h1 : (b ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ b)
  · exact ⟨a, by grind⟩
  by_cases h2 : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)
  · exact ⟨b, by grind⟩
  · exact ⟨c, by grind⟩
lemma seg3 {x y a b c : Pl} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y)
    (hc : c ∈ segment ℝ x y) : ∃ m, dist a m + dist b m + dist c m ≤ dist x y := by
  obtain ⟨s, h1, h2, rfl⟩ := par ha
  obtain ⟨t, h3, h4, rfl⟩ := par hb
  obtain ⟨u, h5, h6, rfl⟩ := par hc
  obtain ⟨m, hm⟩ := r3 s t u ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩
  refine ⟨AffineMap.lineMap x y m, ?_⟩
  rw [dl, dl, dl]
  nlinarith [dist_nonneg (x := x) (y := y)]
def R (a b c d : ℝ) : Prop := ∃ p q, |a - p| + |b - p| + |p - q| + |c - q| + |d - q| ≤ 1
lemma r4 (a b c d : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) : R a b c d ∨ R a c b d ∨ R a d b c := by
  by_cases h1 : max a b ≤ min c d
  · exact Or.inl ⟨max a b, min c d, by grind⟩
  by_cases h2 : max c d ≤ min a b
  · exact Or.inl ⟨min a b, max c d, by grind⟩
  by_cases h3 : max a c ≤ min b d
  · exact Or.inr (Or.inl ⟨max a c, min b d, by grind⟩)
  by_cases h4 : max b d ≤ min a c
  · exact Or.inr (Or.inl ⟨min a c, max b d, by grind⟩)
  by_cases h5 : max a d ≤ min b c
  · exact Or.inr (Or.inr ⟨max a d, min b c, by grind⟩)
  by_cases h6 : max b c ≤ min a d
  · exact Or.inr (Or.inr ⟨min a d, max b c, by grind⟩)
  exfalso; grind
lemma R.tr {a b c d : ℝ} (h : R a b c d) (x y : Pl) :
    Tr (dist x y) (AffineMap.lineMap x y a) (AffineMap.lineMap x y b) (AffineMap.lineMap x y c)
      (AffineMap.lineMap x y d) := by
  obtain ⟨p, q, h⟩ := h
  refine ⟨AffineMap.lineMap x y p, AffineMap.lineMap x y q, ?_⟩
  simp only [dl]
  nlinarith [dist_nonneg (x := x) (y := y)]
lemma seg4 {x y a b c d : Pl} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y)
    (hc : c ∈ segment ℝ x y) (hd : d ∈ segment ℝ x y) : Good (dist x y) a b c d := by
  obtain ⟨s, h1, h2, rfl⟩ := par ha
  obtain ⟨t, h3, h4, rfl⟩ := par hb
  obtain ⟨u, h5, h6, rfl⟩ := par hc
  obtain ⟨v, h7, h8, rfl⟩ := par hd
  rcases r4 s t u v ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ ⟨h7, h8⟩ with h | h | h
  · exact Or.inl (h.tr x y)
  · exact Or.inr (Or.inl (h.tr x y))
  · exact Or.inr (Or.inr (h.tr x y))

section step
variable {A : Set Pl} {L : ℝ} {x y q : Pl}
  (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, Good L a b c d)
  (hq : q ∈ A) (hs : q ∈ segment ℝ x y)
include hA hq hs
lemma k1 {a b c d : Pl} (ha : a ∈ segment ℝ x y) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    Good (L + dist x y) a b c d := (hA q hq b hb c hc d hd).mv (seg2 ha hs)
lemma k2 {a b c d : Pl} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) (hc : c ∈ A)
    (hd : d ∈ A) : Good (L + dist x y) a b c d := by
  obtain ⟨r, hr⟩ := (hA q hq q hq c hc d hd).star
  obtain ⟨m, hm⟩ := seg3 ha hb hs
  exact Or.inl ⟨m, r, by linarith [dist_triangle m q r, dist_comm m q]⟩
lemma k3 {a b c d : Pl} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y)
    (hc : c ∈ segment ℝ x y) (hd : d ∈ A) : Good (L + dist x y) a b c d := by
  obtain ⟨r, hr⟩ := (hA q hq q hq q hq d hd).star
  have h := seg4 ha hb hc hs
  have h2 : dist d q ≤ L := by
    linarith [dist_triangle d r q, dist_comm r q, dist_nonneg (x := q) (y := r)]
  have := (h.s34.s23.s12.mv h2).s12.s23.s34
  exact this.mono (by linarith)
lemma step {a b c d : Pl} (ha : a ∈ A ∪ segment ℝ x y) (hb : b ∈ A ∪ segment ℝ x y)
    (hc : c ∈ A ∪ segment ℝ x y) (hd : d ∈ A ∪ segment ℝ x y) :
    Good (L + dist x y) a b c d := by
  have hL : 0 ≤ L := by
    obtain ⟨r, hr⟩ := (hA q hq q hq q hq q hq).star
    linarith [dist_nonneg (x := q) (y := r)]
  have K1 := @k1 A L x y q hA hq hs
  have K2 := @k2 A L x y q hA hq hs
  have K3 := @k3 A L x y q hA hq hs
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rcases hd with hd | hd
  · exact (hA a ha b hb c hc d hd).mono (by linarith [dist_nonneg (x := x) (y := y)])
  · exact (K1 hd ha hb hc).s12.s23.s34
  · exact (K1 hc ha hb hd).s12.s23
  · exact (K2 hc hd ha hb).s23.s12.s34.s23
  · exact (K1 hb ha hc hd).s12
  · exact (K2 hb hd ha hc).s23.s12.s34
  · exact (K2 hb hc ha hd).s23.s12
  · exact (K3 hb hc hd ha).s34.s23.s12
  · exact K1 ha hb hc hd
  · exact (K2 ha hd hb hc).s23.s34
  · exact (K2 ha hc hb hd).s23
  · exact (K3 ha hc hd hb).s34.s23
  · exact K2 ha hb hc hd
  · exact (K3 ha hb hd hc).s34
  · exact K3 ha hb hc hd
  · exact (seg4 ha hb hc hd).mono (by linarith)
end step

def un (S : Finset (Pl × Pl)) : Set Pl := ⋃ s ∈ S, segment ℝ s.1 s.2
lemma un_closed (S : Finset (Pl × Pl)) : IsClosed (un S) := by
  refine S.finite_toSet.isClosed_biUnion fun s _ => ?_
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (AffineMap.lineMap_continuous)).isClosed
lemma conn_good (S : Finset (Pl × Pl)) (hS : IsConnected (un S)) :
    ∀ a ∈ un S, ∀ b ∈ un S, ∀ c ∈ un S, ∀ d ∈ un S, Good (∑ s ∈ S, dist s.1 s.2) a b c d := by
  classical
  let N : Finset (Pl × Pl) → Prop := fun R => R.Nonempty ∧
    ∀ a ∈ un R, ∀ b ∈ un R, ∀ c ∈ un R, ∀ d ∈ un R, Good (∑ s ∈ R, dist s.1 s.2) a b c d
  have hne : (S.powerset.filter N).Nonempty := by
    obtain ⟨z, hz⟩ := hS.nonempty
    simp only [un, Set.mem_iUnion] at hz
    obtain ⟨s, hs, hz⟩ := hz
    refine ⟨{s}, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    refine ⟨hs, by simp, ?_⟩
    simp only [un, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.sum_singleton]
    exact fun a ha b hb c hc d hd => seg4 ha hb hc hd
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_powerset] at hR hmax
  obtain ⟨hRS, hRn, hRg⟩ := hR
  by_cases hEq : R = S
  · subst hEq; exact hRg
  exfalso
  have hU : un S = un R ∪ un (S \ R) := by
    ext z
    simp only [un, Set.mem_iUnion, Set.mem_union, Finset.mem_sdiff, exists_prop]
    constructor
    · rintro ⟨s, hs, hz⟩
      by_cases h : s ∈ R
      · exact Or.inl ⟨s, h, hz⟩
      · exact Or.inr ⟨s, ⟨hs, h⟩, hz⟩
    · rintro (⟨s, hs, hz⟩ | ⟨s, hs, hz⟩)
      · exact ⟨s, hRS hs, hz⟩
      · exact ⟨s, hs.1, hz⟩
  have hmem : ∀ T : Finset (Pl × Pl), ∀ s ∈ T, s.1 ∈ un T := fun T s hs =>
    Set.mem_biUnion hs (left_mem_segment ℝ _ _)
  obtain ⟨r, hr⟩ := hRn
  obtain ⟨t, ht⟩ : (S \ R).Nonempty := by
    rw [Finset.sdiff_nonempty]; exact fun h => hEq (Finset.Subset.antisymm hRS h)
  have hc := (isPreconnected_closed_iff.1 hS.isPreconnected) (un R) (un (S \ R)) (un_closed _)
    (un_closed _) hU.le ⟨r.1, hU ▸ Or.inl (hmem _ _ hr), hmem _ _ hr⟩
    ⟨t.1, hU ▸ Or.inr (hmem _ _ ht), hmem _ _ ht⟩
  obtain ⟨q, -, hq1, hq2⟩ := hc
  simp only [un, Set.mem_iUnion] at hq2
  obtain ⟨s, hs, hq2⟩ := hq2
  rw [Finset.mem_sdiff] at hs
  have hun : un (insert s R) = un R ∪ segment ℝ s.1 s.2 := by
    simp only [un, Finset.set_biUnion_insert]; exact Set.union_comm _ _
  have := hmax (insert s R) ⟨Finset.insert_subset hs.1 hRS, Finset.insert_nonempty _ _, by
    rw [hun, Finset.sum_insert hs.2, add_comm]
    exact fun a ha b hb c hc d hd => step hRg hq1 hq2 ha hb hc hd⟩
  rw [Finset.card_insert_of_notMem hs.2] at this
  omega

lemma dge (a b : Pl) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    u * (a 0 - b 0) + v * (a 1 - b 1) ≤ dist a b := by
  rw [EuclideanSpace.dist_eq]
  apply Real.le_sqrt_of_sq_le
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  nlinarith [sq_nonneg (u * (a 1 - b 1) - v * (a 0 - b 0))]
lemma low {L : ℝ} (h : Good L !₂[0, 0] !₂[1, 0] !₂[0, 1] !₂[1, 1]) : 1 + √3 ≤ L := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : (1/2 : ℝ) ^ 2 + (√3/2) ^ 2 = 1 := by nlinarith
  have e2 : (-1/2 : ℝ) ^ 2 + (√3/2) ^ 2 = 1 := by nlinarith
  have e3 : (1/2 : ℝ) ^ 2 + (-√3/2) ^ 2 = 1 := by nlinarith
  have e4 : (-1/2 : ℝ) ^ 2 + (-√3/2) ^ 2 = 1 := by nlinarith
  have f1 : (√3/2) ^ 2 + (1/2 : ℝ) ^ 2 = 1 := by nlinarith
  have f2 : (√3/2) ^ 2 + (-1/2 : ℝ) ^ 2 = 1 := by nlinarith
  have f3 : (-√3/2) ^ 2 + (1/2 : ℝ) ^ 2 = 1 := by nlinarith
  have f4 : (-√3/2) ^ 2 + (-1/2 : ℝ) ^ 2 = 1 := by nlinarith
  rcases h with ⟨p, q, h⟩ | ⟨p, q, h⟩ | ⟨p, q, h⟩
  · have a1 := dge !₂[0, 0] p _ _ f4
    have a2 := dge !₂[1, 0] p _ _ f2
    have a3 := dge !₂[0, 1] q _ _ f3
    have a4 := dge !₂[1, 1] q _ _ f1
    have a5 := dge p q 0 (-1) (by norm_num)
    simp at a1 a2 a3 a4 a5
    linarith
  · have a1 := dge !₂[0, 0] p _ _ e4
    have a2 := dge !₂[0, 1] p _ _ e2
    have a3 := dge !₂[1, 0] q _ _ e3
    have a4 := dge !₂[1, 1] q _ _ e1
    have a5 := dge p q (-1) 0 (by norm_num)
    simp at a1 a2 a3 a4 a5
    linarith
  · have a1 := dge !₂[0, 0] p _ _ e4
    have a2 := dge !₂[1, 1] p _ _ e1
    have a3 := dge !₂[1, 0] q _ _ e3
    have a4 := dge !₂[0, 1] q _ _ e2
    have a5 := dist_nonneg (x := p) (y := q)
    simp at a1 a2 a3 a4
    linarith

open OMA.S_mo_425498_c2

lemma sqle {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hc
  push Not at hc
  nlinarith
def Sq : Set Pl := {x | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)}
lemma ext2 {x y : Pl} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
lemma inn (u x : Pl) : inner ℝ u x = u 0 * x 0 + u 1 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
lemma c0 : Continuous fun x : Pl => x 0 := by fun_prop
lemma c1 : Continuous fun x : Pl => x 1 := by fun_prop
lemma Sq_closed : IsClosed Sq :=
  ((isClosed_le continuous_const c0).inter (isClosed_le c0 continuous_const)).inter
    ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))
lemma Sq_convex : Convex ℝ Sq := by
  rintro x ⟨⟨h1, h2⟩, h3, h4⟩ y ⟨⟨h5, h6⟩, h7, h8⟩ a b ha hb hab
  simp only [Sq, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  refine ⟨⟨by positivity, by nlinarith⟩, by positivity, by nlinarith⟩
lemma Sq_hull : ∃ V : Finset Pl, Sq = convexHull ℝ (V : Set Pl) := by
  classical
  refine ⟨{!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]}, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    set H := convexHull ℝ ((({!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]} : Finset Pl)) : Set Pl)
    have hc : Convex ℝ H := convex_convexHull ℝ _
    have m1 : (!₂[0, 0] : Pl) ∈ H := subset_convexHull ℝ _ (by simp)
    have m2 : (!₂[1, 0] : Pl) ∈ H := subset_convexHull ℝ _ (by simp)
    have m3 : (!₂[0, 1] : Pl) ∈ H := subset_convexHull ℝ _ (by simp)
    have m4 : (!₂[1, 1] : Pl) ∈ H := subset_convexHull ℝ _ (by simp)
    have n1 := hc m1 m2 (sub_nonneg.2 h2) h1 (by ring)
    have n2 := hc m3 m4 (sub_nonneg.2 h2) h1 (by ring)
    have n3 := hc n1 n2 (sub_nonneg.2 h4) h3 (by ring)
    convert n3 using 1
    apply ext2 <;> simp <;> ring
  · refine convexHull_min ?_ Sq_convex
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Sq]
def So : Set Pl := {x | (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1)}
lemma So_open : IsOpen So :=
  ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const))
lemma So_sub : So ⊆ interior Sq :=
  interior_maximal (fun _ h => ⟨⟨h.1.1.le, h.1.2.le⟩, h.2.1.le, h.2.2.le⟩) So_open
lemma int_sub : interior Sq ⊆ So := by
  intro x hx
  rw [mem_interior_iff_mem_nhds] at hx
  have key : ∀ v : Pl, ∃ e > 0, x + (e : ℝ) • v ∈ Sq ∧ x - (e : ℝ) • v ∈ Sq := by
    intro v
    have t1 : Filter.Tendsto (fun e : ℝ => x + e • v) (nhds 0) (nhds x) := by
      have : Continuous fun e : ℝ => x + e • v := by fun_prop
      simpa using this.tendsto 0
    have t2 : Filter.Tendsto (fun e : ℝ => x - e • v) (nhds 0) (nhds x) := by
      have : Continuous fun e : ℝ => x - e • v := by fun_prop
      simpa using this.tendsto 0
    have := ((t1.eventually hx).and (t2.eventually hx))
    have h2 := (this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin
    obtain ⟨e, he, hp⟩ := h2.exists
    exact ⟨e, hp, he⟩
  obtain ⟨e, he, h1, h2⟩ := key !₂[1, 1]
  simp [Sq] at h1 h2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma fr {x : Pl} : x ∈ frontier Sq ↔ x ∈ Sq ∧ (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) := by
  rw [Sq_closed.frontier_eq]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨h, ?_⟩
    by_contra hc
    push Not at hc
    exact h2 (So_sub ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm hc.1), lt_of_le_of_ne h.1.2 hc.2.1⟩,
      lt_of_le_of_ne h.2.1 (Ne.symm hc.2.2.1), lt_of_le_of_ne h.2.2 hc.2.2.2⟩)
  · rintro ⟨h, h2⟩
    refine ⟨h, fun hi => ?_⟩
    have := int_sub hi
    obtain ⟨⟨a, b⟩, c, d⟩ := this
    rcases h2 with h | h | h | h <;> linarith
lemma d2 (x y : Pl) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
def Di : Set Pl := segment ℝ !₂[0, 0] !₂[1, 1] ∪ segment ℝ !₂[1, 0] !₂[0, 1]
lemma dpl {x y : Pl} {r : ℝ} (hr : 0 ≤ r) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2) :
    dist x y = r := by
  rw [← d2] at h
  exact (pow_left_inj₀ dist_nonneg hr two_ne_zero).1 h
/-- the four feet -/
lemma feet {x : Pl} (hx : x ∈ Sq) : Metric.infDist x (frontier Sq) ≤ x 0 ∧
    Metric.infDist x (frontier Sq) ≤ 1 - x 0 ∧ Metric.infDist x (frontier Sq) ≤ x 1 ∧
    Metric.infDist x (frontier Sq) ≤ 1 - x 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Metric.infDist_le_dist_of_mem (x := x) ((fr (x := !₂[0, x 1])).2
      ⟨⟨by simp, by simp [h3, h4]⟩, by simp⟩)
    rwa [dpl (r := x 0) h1 (by simp)] at this
  · have := Metric.infDist_le_dist_of_mem (x := x) ((fr (x := !₂[1, x 1])).2
      ⟨⟨by simp, by simp [h3, h4]⟩, by simp⟩)
    rwa [dpl (r := 1 - x 0) (by linarith) (by simp; ring)] at this
  · have := Metric.infDist_le_dist_of_mem (x := x) ((fr (x := !₂[x 0, 0])).2
      ⟨⟨by simp [h1, h2], by simp⟩, by simp⟩)
    rwa [dpl (r := x 1) h3 (by simp)] at this
  · have := Metric.infDist_le_dist_of_mem (x := x) ((fr (x := !₂[x 0, 1])).2
      ⟨⟨by simp [h1, h2], by simp⟩, by simp⟩)
    rwa [dpl (r := 1 - x 1) (by linarith) (by simp; ring)] at this
lemma near {x y : Pl} (hx : x ∈ Sq) (hy : y ∈ frontier Sq)
    (h : dist x y = Metric.infDist x (frontier Sq)) :
    (y 0 = 0 ∧ y 1 = x 1 ∧ dist x y = x 0) ∨ (y 0 = 1 ∧ y 1 = x 1 ∧ dist x y = 1 - x 0) ∨
    (y 1 = 0 ∧ y 0 = x 0 ∧ dist x y = x 1) ∨ (y 1 = 1 ∧ y 0 = x 0 ∧ dist x y = 1 - x 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := feet hx
  rw [← h] at f1 f2 f3 f4
  have hd := d2 x y
  have hn := dist_nonneg (x := x) (y := y)
  rcases (fr.1 hy).2 with e | e | e | e
  · left
    have : (x 1 - y 1) ^ 2 = 0 := by rw [e] at hd; nlinarith [sq_nonneg (x 1 - y 1)]
    have h5 : x 1 = y 1 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    exact ⟨e, h5.symm, dpl hx.1.1 (by rw [e, h5]; ring)⟩
  · right; left
    have : (x 1 - y 1) ^ 2 = 0 := by rw [e] at hd; nlinarith [sq_nonneg (x 1 - y 1)]
    have h5 : x 1 = y 1 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    exact ⟨e, h5.symm, dpl (by linarith [hx.1.2]) (by rw [e, h5]; ring)⟩
  · right; right; left
    have : (x 0 - y 0) ^ 2 = 0 := by rw [e] at hd; nlinarith [sq_nonneg (x 0 - y 0)]
    have h5 : x 0 = y 0 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    exact ⟨e, h5.symm, dpl hx.2.1 (by rw [e, h5]; ring)⟩
  · right; right; right
    have : (x 0 - y 0) ^ 2 = 0 := by rw [e] at hd; nlinarith [sq_nonneg (x 0 - y 0)]
    have h5 : x 0 = y 0 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    exact ⟨e, h5.symm, dpl (by linarith [hx.2.2]) (by rw [e, h5]; ring)⟩
lemma Di_closed : IsClosed Di := by
  have (a b : Pl) : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (AffineMap.lineMap_continuous)).isClosed
  exact (this _ _).union (this _ _)
lemma mem_Di {x : Pl} (hx : x ∈ Sq) (h : x 0 = x 1 ∨ x 0 = 1 - x 1) : x ∈ Di := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  rcases h with h | h
  · refine Or.inl ⟨1 - x 0, x 0, by linarith, h1, by ring, ?_⟩
    apply ext2 <;> simp [h]
  · refine Or.inr ⟨x 0, x 1, h1, h3, by linarith, ?_⟩
    apply ext2 <;> simp
def Mx (P : Set Pl) : Set Pl := {x | x ∈ P ∧ ∃ y ∈ frontier P, ∃ z ∈ frontier P, y ≠ z ∧
    dist x y = Metric.infDist x (frontier P) ∧ dist x z = Metric.infDist x (frontier P)}
lemma Mx_sub : Mx Sq ⊆ Di := by
  rintro x ⟨hx, y, hy, z, hz, hne, h1, h2⟩
  apply mem_Di hx
  obtain ⟨f1, f2, f3, f4⟩ := feet hx
  have ny := near hx hy h1
  have nz := near hx hz h2
  rw [h1] at ny
  rw [h2] at nz
  rcases ny with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
  rcases nz with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
  first
  | (exfalso; exact hne (ext2 (by linarith) (by linarith)))
  | (left; linarith)
  | (right; linarith)
lemma inf_eq {x : Pl} (hx : x ∈ Sq) {r : ℝ} (hr : 0 ≤ r) (h0 : r ≤ x 0) (h1 : r ≤ 1 - x 0)
    (h2 : r ≤ x 1) (h3 : r ≤ 1 - x 1) {y : Pl} (hy : y ∈ frontier Sq) (h : dist x y = r) :
    dist x y = Metric.infDist x (frontier Sq) := by
  apply le_antisymm _ (Metric.infDist_le_dist_of_mem hy)
  rw [Metric.le_infDist ⟨y, hy⟩]
  intro z hz
  rw [h]
  have hd := d2 x z
  refine sqle ?_ dist_nonneg
  rw [hd]
  rcases (fr.1 hz).2 with e | e | e | e <;> rw [e] <;>
    nlinarith [sq_nonneg (x 1 - z 1), sq_nonneg (x 0 - z 0)]
lemma sub_Mx {x : Pl} (hx : x ∈ So) (h : x 0 = x 1 ∨ x 0 = 1 - x 1) : x ∈ Mx Sq := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have hS : x ∈ Sq := ⟨⟨h1.le, h2.le⟩, h3.le, h4.le⟩
  have L : (!₂[0, x 1] : Pl) ∈ frontier Sq := fr.2 ⟨⟨by simp, by simp [h3.le, h4.le]⟩, by simp⟩
  have R : (!₂[1, x 1] : Pl) ∈ frontier Sq := fr.2 ⟨⟨by simp, by simp [h3.le, h4.le]⟩, by simp⟩
  have B : (!₂[x 0, 0] : Pl) ∈ frontier Sq := fr.2 ⟨⟨by simp [h1.le, h2.le], by simp⟩, by simp⟩
  have T : (!₂[x 0, 1] : Pl) ∈ frontier Sq := fr.2 ⟨⟨by simp [h1.le, h2.le], by simp⟩, by simp⟩
  have ne : ∀ {a b c d : ℝ}, a ≠ c → (!₂[a, b] : Pl) ≠ !₂[c, d] := by
    intro a b c d hac h
    exact hac (by simpa using congrArg (fun v : Pl => v 0) h)
  refine ⟨hS, ?_⟩
  rcases le_total (x 0) (1/2) with g | g <;> rcases h with h | h
  · refine ⟨_, L, _, B, ne h1.ne, ?_, ?_⟩ <;>
      refine inf_eq hS (r := x 0) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by assumption) (dpl (by linarith) ?_) <;> simp [h]
  · refine ⟨_, L, _, T, ne h1.ne, ?_, ?_⟩ <;>
      refine inf_eq hS (r := x 0) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by assumption) (dpl (by linarith) ?_) <;> simp [h] <;> ring
  · refine ⟨_, R, _, T, ne h2.ne', ?_, ?_⟩ <;>
      refine inf_eq hS (r := 1 - x 0) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by assumption) (dpl (by linarith) ?_) <;> simp [h] <;> ring
  · refine ⟨_, R, _, B, ne h2.ne', ?_, ?_⟩ <;>
      refine inf_eq hS (r := 1 - x 0) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by assumption) (dpl (by linarith) ?_) <;> simp [h] <;> ring
lemma ax : closure (Mx Sq) = Di := by
  apply Set.Subset.antisymm (closure_minimal Mx_sub Di_closed)
  have key : ∀ a b : Pl, (∀ t ∈ Set.Ioo (0:ℝ) 1, (AffineMap.lineMap a b t : Pl) ∈ Mx Sq) →
      segment ℝ a b ⊆ closure (Mx Sq) := by
    intro a b h
    rw [segment_eq_image_lineMap, ← closure_Ioo (zero_ne_one' ℝ)]
    refine (image_closure_subset_closure_image AffineMap.lineMap_continuous).trans
      (closure_mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  apply Set.union_subset <;> apply key <;> rintro t ⟨h1, h2⟩ <;> apply sub_Mx <;>
    simp [So, AffineMap.lineMap_apply, h1, h2] <;> right <;> ring
lemma Di_conn : IsConnected Di := by
  have (a b : Pl) : IsConnected (segment ℝ a b) :=
    (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩
  refine IsConnected.union ⟨!₂[1/2, 1/2], ?_, ?_⟩ (this _ _) (this _ _)
  · refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply ext2 <;> simp
  · refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply ext2 <;> simp

lemma corners {S : Finset (Pl × Pl)} (h : HasShadowsOf S Sq) :
    (!₂[0, 0] : Pl) ∈ un S ∧ (!₂[1, 0] : Pl) ∈ un S ∧ (!₂[0, 1] : Pl) ∈ un S ∧
      (!₂[1, 1] : Pl) ∈ un S := by
  obtain ⟨-, hsub, hsh⟩ := h
  have key : ∀ u c : Pl, c ∈ Sq → (∀ x ∈ Sq, inner ℝ u x = inner ℝ u c → x = c) →
      c ∈ un S := by
    intro u c hc hu
    have : inner ℝ u c ∈ shadow u Sq := ⟨c, hc, rfl⟩
    rw [← hsh u] at this
    obtain ⟨x, hx, hxc⟩ := this
    rw [← hu x (hsub hx) hxc]
    exact hx
  refine ⟨key !₂[1, 1] _ (by simp [Sq]) ?_, key !₂[1, -1] _ (by simp [Sq]) ?_,
    key !₂[1, -1] _ (by simp [Sq]) ?_, key !₂[1, 1] _ (by simp [Sq]) ?_⟩ <;>
  · rintro x ⟨⟨h1, h2⟩, h3, h4⟩ h
    simp only [inn] at h
    simp at h
    apply ext2 <;> simp <;> linarith

noncomputable def T : Finset (Pl × Pl) := by
  classical exact {(!₂[0, 0], !₂[1/4, 1/4]), (!₂[1, 0], !₂[1/4, 1/4]), (!₂[0, 1], !₂[1/4, 1/4]),
    (!₂[1, 1], !₂[1/2, 1/2])}
lemma T_len : OMA.S_mo_425498_c2.length T < 1 + √3 := by
  classical
  have b1 : dist (!₂[0, 0] : Pl) !₂[1/4, 1/4] ≤ 0.354 :=
    sqle (by rw [d2]; simp; norm_num) (by norm_num)
  have b2 : dist (!₂[1, 0] : Pl) !₂[1/4, 1/4] ≤ 0.791 :=
    sqle (by rw [d2]; simp; norm_num) (by norm_num)
  have b3 : dist (!₂[0, 1] : Pl) !₂[1/4, 1/4] ≤ 0.791 :=
    sqle (by rw [d2]; simp; norm_num) (by norm_num)
  have b4 : dist (!₂[1, 1] : Pl) !₂[1/2, 1/2] ≤ 0.708 :=
    sqle (by rw [d2]; simp; norm_num) (by norm_num)
  have h3 : (1.7 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hle : OMA.S_mo_425498_c2.length T ≤ dist (!₂[0, 0] : Pl) !₂[1/4, 1/4] +
      (dist (!₂[1, 0] : Pl) !₂[1/4, 1/4] + (dist (!₂[0, 1] : Pl) !₂[1/4, 1/4] +
        dist (!₂[1, 1] : Pl) !₂[1/2, 1/2])) := by
    have ins : ∀ (s : Pl × Pl) (A : Finset (Pl × Pl)), ∑ t ∈ insert s A, dist t.1 t.2 ≤
        dist s.1 s.2 + ∑ t ∈ A, dist t.1 t.2 := by
      intro s A
      by_cases h : s ∈ A
      · rw [Finset.insert_eq_of_mem h]; linarith [dist_nonneg (x := s.1) (y := s.2)]
      · rw [Finset.sum_insert h]
    unfold OMA.S_mo_425498_c2.length T
    refine (ins _ _).trans (add_le_add_right ((ins _ _).trans (add_le_add_right
      ((ins _ _).trans (add_le_add_right ?_ _)) _)) _)
    rw [Finset.sum_singleton]
  linarith
lemma T_un : un T = (segment ℝ !₂[0, 0] !₂[1/4, 1/4] ∪ (segment ℝ !₂[1, 0] !₂[1/4, 1/4] ∪
    (segment ℝ !₂[0, 1] !₂[1/4, 1/4] ∪ segment ℝ !₂[1, 1] !₂[1/2, 1/2])) : Set Pl) := by
  classical
  unfold un T
  simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
lemma T_sh : HasShadowsOf T Sq := by
  classical
  have hsub : un T ⊆ Sq := by
    rw [T_un]
    refine Set.union_subset ?_ (Set.union_subset ?_ (Set.union_subset ?_ ?_)) <;>
      apply Sq_convex.segment_subset <;> norm_num [Sq]
  refine ⟨?_, hsub, fun u => Set.Subset.antisymm (Set.image_mono hsub) ?_⟩
  · intro s hs
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> intro h <;>
      have h0 := congrArg (fun v : Pl => v 0) h <;>
      have h1 := congrArg (fun v : Pl => v 1) h <;> revert h0 h1 <;> norm_num
  · -- each segment covers the interval between the values at its endpoints
    have seg : ∀ (a b : Pl) (r : ℝ), segment ℝ a b ⊆ un T →
        (inner ℝ u a ≤ r ∧ r ≤ inner ℝ u b ∨ inner ℝ u b ≤ r ∧ r ≤ inner ℝ u a) →
        r ∈ shadow u (OMA.S_mo_425498_c2.union T) := by
      intro a b r hab h
      have hc : Continuous fun x : Pl => inner ℝ u x := by fun_prop
      have hp : IsPreconnected ((fun x : Pl => inner ℝ u x) '' segment ℝ a b) :=
        (convex_segment a b).isPreconnected.image _ hc.continuousOn
      have ma : inner ℝ u a ∈ (fun x : Pl => inner ℝ u x) '' segment ℝ a b :=
        ⟨a, left_mem_segment ℝ a b, rfl⟩
      have mb : inner ℝ u b ∈ (fun x : Pl => inner ℝ u x) '' segment ℝ a b :=
        ⟨b, right_mem_segment ℝ a b, rfl⟩
      have : r ∈ (fun x : Pl => inner ℝ u x) '' segment ℝ a b := by
        rcases h with h | h
        · exact hp.Icc_subset ma mb h
        · exact hp.Icc_subset mb ma h
      exact Set.image_mono hab this
    rintro r ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    have s1 := seg !₂[0, 0] !₂[1/4, 1/4] (inner ℝ u x) (by rw [T_un]; grind)
    have s2 := seg !₂[1, 0] !₂[1/4, 1/4] (inner ℝ u x) (by rw [T_un]; grind)
    have s3 := seg !₂[0, 1] !₂[1/4, 1/4] (inner ℝ u x) (by rw [T_un]; grind)
    have s4 := seg !₂[1, 1] !₂[1/2, 1/2] (inner ℝ u x) (by rw [T_un]; grind)
    simp only [inn] at s1 s2 s3 s4 ⊢
    simp at s1 s2 s3 s4
    set p := u 0
    set q := u 1
    set r := p * x 0 + q * x 1 with hr
    have lo : min 0 p + min 0 q ≤ r := by
      have : min 0 p ≤ p * x 0 := by
        rcases le_total 0 p with h | h
        · rw [min_eq_left h]; positivity
        · rw [min_eq_right h]; nlinarith
      have : min 0 q ≤ q * x 1 := by
        rcases le_total 0 q with h | h
        · rw [min_eq_left h]; positivity
        · rw [min_eq_right h]; nlinarith
      linarith
    have hi : r ≤ max 0 p + max 0 q := by
      have : p * x 0 ≤ max 0 p := by
        rcases le_total 0 p with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      have : q * x 1 ≤ max 0 q := by
        rcases le_total 0 q with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      linarith
    clear_value r p q
    by_contra hcon
    have t1 := fun h => hcon (s1 h)
    have t2 := fun h => hcon (s2 h)
    have t3 := fun h => hcon (s3 h)
    have t4 := fun h => hcon (s4 h)
    clear s1 s2 s3 s4 hcon seg hr
    rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hp, hq] at lo hi <;>
      rcases le_total r ((p + q) / 4) with g | g <;>
      rcases le_total r p with g1 | g1 <;> rcases le_total r q with g2 | g2 <;>
      rcases le_total r 0 with g3 | g3 <;>
    first
    | exact t1 (Or.inl ⟨by linarith, by linarith⟩)
    | exact t1 (Or.inr ⟨by linarith, by linarith⟩)
    | exact t2 (Or.inl ⟨by linarith, by linarith⟩)
    | exact t2 (Or.inr ⟨by linarith, by linarith⟩)
    | exact t3 (Or.inl ⟨by linarith, by linarith⟩)
    | exact t3 (Or.inr ⟨by linarith, by linarith⟩)
    | exact t4 (Or.inl ⟨by linarith, by linarith⟩)
    | exact t4 (Or.inr ⟨by linarith, by linarith⟩)
end OMA.P_mo_425498_c2

open OMA.P_mo_425498_c2 OMA.S_mo_425498_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_425498_c2.main := by
  refine ⟨Sq, ⟨Sq_hull, ⟨!₂[1/2, 1/2], So_sub (by norm_num [So])⟩⟩, T, T_sh, ?_⟩
  intro S hS hl
  have hc : ¬ IsConnected (OMA.S_mo_425498_c2.union S) := by
    intro hc
    obtain ⟨m1, m2, m3, m4⟩ := corners hS
    have h1 := low (conn_good S hc _ m1 _ m2 _ m3 _ m4)
    have h2 := T_len
    have h3 : OMA.S_mo_425498_c2.length S = ∑ s ∈ S, dist s.1 s.2 := rfl
    linarith
  refine ⟨hc, fun h => hc ?_⟩
  rw [h]
  have : medialAxis Sq = Di := ax
  rw [this]
  exact Di_conn
