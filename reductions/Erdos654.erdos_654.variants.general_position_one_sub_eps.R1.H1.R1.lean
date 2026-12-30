import OMAReductions.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1

/-!
# Removing triangles of chords

Join two points if they belong to a common three-point shell. Every such
shell contributes a triangle, while each deleted edge can destroy at most
two shells since their centers lie on its perpendicular bisector.

For each ordered base there are at most fourteen exceptional third points.
Consequently the geometric input only counts scalene triangles whose
circumcenter is absent. Their three supporting centers are necessarily
distinct and outside the triangle. The other input is graph triangle
removal, stated with ordered triples and a symmetric edge relation.
-/

namespace OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H1_R1

open EuclideanGeometry Filter Finset
open scoped Classical

/-- A chord supported by a circle through a third point of the configuration. -/
private def Chord (A : Finset ℝ²) (a b : ℝ²) : Prop :=
  a ≠ b ∧ ∃ x ∈ A, dist a x = dist b x ∧
    ∃ w ∈ A, w ≠ a ∧ w ≠ b ∧ dist w x = dist a x

/-- The triangle is scalene and has no circumcenter in the configuration. -/
private abbrev External (A : Finset ℝ²) (a b c : ℝ²) : Prop :=
  dist a c ≠ dist b c ∧ dist c a ≠ dist b a ∧ dist c b ≠ dist a b ∧
    ¬ ∃ x ∈ A, dist a x = dist b x ∧ dist c x = dist a x

/-- Ordered third vertices for a fixed base. -/
private noncomputable def thirds (A : Finset ℝ²) (R : ℝ² → ℝ² → Prop) (p : ℝ² × ℝ²) :=
  A.filter fun c => R p.1 p.2 ∧ R p.2 c ∧ R c p.1

/-- A triangle transversal, with each triangle read in every cyclic order. -/
private def Hits (A : Finset ℝ²) (R : ℝ² → ℝ² → Prop) (D : Finset (ℝ² × ℝ²)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, R a b → R b c → R c a →
    (a,b) ∈ D ∨ (b,c) ∈ D ∨ (c,a) ∈ D

private lemma bisectors (A : Finset ℝ²) (hg : InGeneralPosition A)
    {a b : ℝ²} (hab : a ≠ b) :
    #(A.filter fun x => dist a x = dist b x) ≤ 2 := by
  have hv : b -ᵥ a ≠ 0 := fun h => hab (vsub_eq_zero_iff_eq.mp h).symm
  have : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨by simp⟩
  have col : Collinear ℝ (AffineSubspace.perpBisector a b : Set ℝ²) := by
    rw [collinear_iff_finrank_le_one]
    change Module.finrank ℝ (AffineSubspace.perpBisector a b).direction ≤ 1
    rw [AffineSubspace.direction_perpBisector,
      Submodule.finrank_orthogonal_span_singleton (n := 1) hv]
  by_contra! h
  obtain ⟨u, hu, v, hv', w, hw, huv, huw, hvw⟩ := two_lt_card.mp h
  simp only [mem_filter] at hu hv' hw
  apply hg.1 hu.1 hv'.1 hw.1 huv hvw huw
  apply col.subset
  intro x hx
  rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm x, dist_comm x]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact hu.2
  · exact hv'.2
  · exact hw.2

private lemma circle (A : Finset ℝ²) (hg : InGeneralPosition A) (x : ℝ²) (r : ℝ) :
    #(A.filter fun y => dist y x = r) ≤ 3 := by
  by_contra! h
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq h
  exact hg.2 (S : Set ℝ²) (fun _ hy => (mem_filter.mp (hs hy)).1)
    (by rw [Set.ncard_coe_finset, hcard]) ⟨x, r, fun _ hy => (mem_filter.mp (hs hy)).2⟩

private lemma exceptions (A : Finset ℝ²) (hg : InGeneralPosition A)
    {a b : ℝ²} (hab : a ≠ b) (T : Finset ℝ²) (ht : T ⊆ A) :
    #T ≤ #(T.filter (External A a b)) + 14 := by
  let B := A.filter fun x => dist a x = dist b x
  let C := fun x : ℝ² => A.filter fun c => dist c x = dist a x
  let U := A.filter fun c => dist c a = dist b a
  let V := A.filter fun c => dist c b = dist a b
  have hb : #B ≤ 2 := bisectors A hg hab
  have hu : #U ≤ 3 := circle A hg _ _
  have hv : #V ≤ 3 := circle A hg _ _
  have hc : #(B.biUnion C) ≤ 6 := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_card_nsmul B (fun x => #(C x)) 3 (fun x _ => circle A hg x _)
    rw [smul_eq_mul] at h
    omega
  have sub : (T.filter fun c => ¬ External A a b c) ⊆ (B ∪ U) ∪ (V ∪ B.biUnion C) := by
    intro c h
    obtain ⟨hct, bad⟩ := mem_filter.mp h
    have hca := ht hct
    by_contra no
    simp only [mem_union, not_or] at no
    apply bad
    refine ⟨fun e => no.1.1 (mem_filter.mpr ⟨hca, e⟩),
      fun e => no.1.2 (mem_filter.mpr ⟨hca, e⟩),
      fun e => no.2.1 (mem_filter.mpr ⟨hca, e⟩), ?_⟩
    rintro ⟨x, hx, he, hf⟩
    exact no.2.2 (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩, mem_filter.mpr ⟨hca, hf⟩⟩)
  have he := (card_le_card sub).trans (card_union_le _ _)
  have hd := card_filter_add_card_filter_not (s := T) (External A a b)
  have h1 := card_union_le B U
  have h2 := card_union_le V (B.biUnion C)
  omega

private lemma triangle_bound (A : Finset ℝ²) (hg : InGeneralPosition A) :
    (∑ p ∈ A.offDiag, #(thirds A (Chord A) p)) ≤
      (∑ p ∈ A.offDiag, #((thirds A (Chord A) p).filter (External A p.1 p.2))) +
        14 * (#A)^2 := by
  have hh := sum_le_sum (s := A.offDiag) (fun p hp =>
    exceptions A hg (mem_offDiag.mp hp).2.2 (thirds A (Chord A) p) (filter_subset _ _))
  rw [sum_add_distrib, sum_const, smul_eq_mul, offDiag_card] at hh
  rw [sq]
  omega

private lemma chord_symm (A : Finset ℝ²) (a b : ℝ²) (h : Chord A a b) : Chord A b a := by
  obtain ⟨hne, x, hx, eq, w, hw, wa, wb, ew⟩ := h
  exact ⟨hne.symm, x, hx, eq.symm, w, hw, wb, wa, ew.trans eq⟩

private noncomputable def radii (A : Finset ℝ²) (x : ℝ²) :=
  ((A.erase x).image fun y => dist y x).filter
    fun r => #((A.erase x).filter fun y => dist y x = r) = 3

/-- At a fixed center, deleted chords map onto all the three-point radii. -/
private lemma cover (A : Finset ℝ²) (D : Finset (ℝ² × ℝ²)) (hit : Hits A (Chord A) D)
    (x : ℝ²) (hx : x ∈ A) :
    #(radii A x) ≤ #(D.filter fun p => dist p.1 x = dist p.2 x) := by
  apply card_le_card_of_surjOn (fun p : ℝ² × ℝ² => dist p.1 x)
  intro r hr
  have hc := (mem_filter.mp (show r ∈ radii A x from hr)).2
  obtain ⟨a, ha, b, hb, c, hc', ab, ac, bc⟩ := two_lt_card.mp (show 2 <
    #((A.erase x).filter fun y => dist y x = r) by rw [hc]; decide)
  simp only [mem_filter, mem_erase] at ha hb hc'
  have eab : Chord A a b :=
    ⟨ab, x, hx, ha.2.trans hb.2.symm, c, hc'.1.2, ac.symm, bc.symm, hc'.2.trans ha.2.symm⟩
  have ebc : Chord A b c :=
    ⟨bc, x, hx, hb.2.trans hc'.2.symm, a, ha.1.2, ab, ac, ha.2.trans hb.2.symm⟩
  have eca : Chord A c a :=
    ⟨ac.symm, x, hx, hc'.2.trans ha.2.symm, b, hb.1.2, bc, ab.symm, hb.2.trans hc'.2.symm⟩
  rcases hit a ha.1.2 b hb.1.2 c hc'.1.2 eab ebc eca with e | e | e
  · exact ⟨(a,b), mem_filter.mpr ⟨e, ha.2.trans hb.2.symm⟩, ha.2⟩
  · exact ⟨(b,c), mem_filter.mpr ⟨e, hb.2.trans hc'.2.symm⟩, hb.2⟩
  · exact ⟨(c,a), mem_filter.mpr ⟨e, hc'.2.trans ha.2.symm⟩, hc'.2⟩

/-- The bisector bound controls the sum of the costs over all centers. -/
private lemma charge (A : Finset ℝ²) (hg : InGeneralPosition A)
    (D : Finset (ℝ² × ℝ²)) (hd : D ⊆ A.offDiag) (hit : Hits A (Chord A) D) :
    ∑ x ∈ A, #(radii A x) ≤ 2 * #D := by
  calc
    _ ≤ ∑ x ∈ A, #(D.filter fun p => dist p.1 x = dist p.2 x) :=
      sum_le_sum (cover A D hit)
    _ = ∑ p ∈ D, #(A.filter fun x => dist p.1 x = dist p.2 x) := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _p ∈ D, 2 :=
      sum_le_sum fun _ hp => bisectors A hg (mem_offDiag.mp (hd hp)).2.2
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Finite triangle removal on a labelled vertex set. -/
def H1 : Prop :=
  let thirds (A : Finset ℝ²) (R : ℝ² → ℝ² → Prop) (p : ℝ² × ℝ²) :=
    A.filter fun c => R p.1 p.2 ∧ R p.2 c ∧ R c p.1
  let Hits (A : Finset ℝ²) (R : ℝ² → ℝ² → Prop) (D : Finset (ℝ² × ℝ²)) :=
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, R a b → R b c → R c a →
      (a,b) ∈ D ∨ (b,c) ∈ D ∨ (c,a) ∈ D
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n →
    ∀ R : ℝ² → ℝ² → Prop, (∀ a, ¬ R a a) → (∀ a b, R a b → R b a) →
      ((∑ p ∈ A.offDiag, #(thirds A R p) : ℕ) : ℝ) ≤ δ * (n : ℝ)^3 →
      ∃ D ⊆ A.offDiag, (#D : ℝ) ≤ η * (n : ℝ)^2 ∧ Hits A R D

/-- Sparsity of triangles assembled from three different supporting centers. -/
def H2 : Prop :=
  let Chord (A : Finset ℝ²) (a b : ℝ²) :=
    a ≠ b ∧ ∃ x ∈ A, dist a x = dist b x ∧
      ∃ w ∈ A, w ≠ a ∧ w ≠ b ∧ dist w x = dist a x
  let External (A : Finset ℝ²) (a b c : ℝ²) :=
    dist a c ≠ dist b c ∧ dist c a ≠ dist b a ∧ dist c b ≠ dist a b ∧
      ¬ ∃ x ∈ A, dist a x = dist b x ∧ dist c x = dist a x
  let thirds (A : Finset ℝ²) (R : ℝ² → ℝ² → Prop) (p : ℝ² × ℝ²) :=
    A.filter fun c => R p.1 p.2 ∧ R p.2 c ∧ R c p.1
  ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ((∑ p ∈ A.offDiag,
      #((thirds A (Chord A) p).filter (External A p.1 p.2)) : ℕ) : ℝ) ≤ δ * (n : ℝ)^3

theorem main : H1 → H2 →
    OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1.H1 := by
  intro remove sparse ε hε
  obtain ⟨δ, hδ, rem⟩ := remove (ε / 2) (by positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt (28 / δ)
  filter_upwards [rem, sparse (δ / 2) (by positivity), eventually_ge_atTop N]
    with n hr hs hn' A ha hg
  have large : 28 < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (hn.trans_le (by exact_mod_cast hn'))
  have err := mul_le_mul_of_nonneg_right large.le (sq_nonneg (n : ℝ))
  have hsA := hs A ha hg
  change ((∑ p ∈ A.offDiag,
    #((thirds A (Chord A) p).filter (External A p.1 p.2)) : ℕ) : ℝ) ≤
      δ / 2 * (n : ℝ)^3 at hsA
  have ht := triangle_bound A hg
  rw [ha] at ht
  have htr := Nat.cast_le (α := ℝ) |>.mpr ht
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at htr
  have few : ((∑ p ∈ A.offDiag, #(thirds A (Chord A) p) : ℕ) : ℝ) ≤ δ * (n : ℝ)^3 := by
    linarith only [htr, err, hsA]
  obtain ⟨D, hd, size, hit⟩ :=
    hr A ha (Chord A) (fun _ h => h.1 rfl) (chord_symm A) few
  have cost := Nat.cast_le (α := ℝ) |>.mpr (charge A hg D hd hit)
  rw [Nat.cast_mul, Nat.cast_ofNat] at cost
  change ((∑ x ∈ A, #(radii A x) : ℕ) : ℝ) ≤ ε * (n : ℝ)^2
  linarith only [cost, size]

end OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H1_R1
