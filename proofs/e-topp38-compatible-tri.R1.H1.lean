import OMAReductions.R_e_topp38_compatible_tri_R1

open OMA.S_e_topp38_compatible_tri

noncomputable section

/- ### Section 1: 2D orientation and segment/triangle geometry -/

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma orient_swap23 (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by
  unfold orient; ring

private lemma orient_cycle (a b c : ℝ × ℝ) : orient b c a = orient a b c := by
  unfold orient; ring

private lemma orient_cycle2 (a b c : ℝ × ℝ) : orient c a b = orient a b c := by
  unfold orient; ring

private lemma orient_self_right (a b : ℝ × ℝ) : orient a b b = 0 := by
  unfold orient; ring

private lemma orient_self_left (a b : ℝ × ℝ) : orient a b a = 0 := by
  unfold orient; ring

private lemma orient_comb (a b p q : ℝ × ℝ) (s t : ℝ) (hst : s + t = 1) :
    orient a b (s • p + t • q) = s * orient a b p + t * orient a b q := by
  unfold orient
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hs : s = 1 - t := by linarith
  rw [hs]; ring

private lemma orient_ne_zero_of_not_collinear {a b c : ℝ × ℝ} (hab : a ≠ b)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) : orient a b c ≠ 0 := by
  intro hor
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  rcases hx with rfl | rfl | rfl
  · refine ⟨0, ?_⟩; simp
  · refine ⟨1, ?_⟩; simp
  · rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    rcases x with ⟨c1, c2⟩
    have hneq : b1 - a1 ≠ 0 ∨ b2 - a2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hab
      ext <;> dsimp only <;> linarith
    unfold orient at hor
    dsimp only at hor
    rcases hneq with hx1 | hy1
    · refine ⟨(c1 - a1) / (b1 - a1), ?_⟩
      rw [vadd_eq_add]
      apply Prod.ext
      · change c1 = (c1 - a1) / (b1 - a1) * (b1 - a1) + a1
        rw [div_mul_cancel₀ _ hx1]; ring
      · change c2 = (c1 - a1) / (b1 - a1) * (b2 - a2) + a2
        have hm : (c1 - a1) * (b2 - a2) = (c2 - a2) * (b1 - a1) := by
          rw [mul_comm (c1 - a1), mul_comm (c2 - a2)]; linarith
        rw [div_mul_eq_mul_div, hm, mul_div_cancel_right₀ _ hx1]; ring
    · refine ⟨(c2 - a2) / (b2 - a2), ?_⟩
      rw [vadd_eq_add]
      apply Prod.ext
      · change c1 = (c2 - a2) / (b2 - a2) * (b1 - a1) + a1
        have hm : (c2 - a2) * (b1 - a1) = (c1 - a1) * (b2 - a2) := by
          rw [mul_comm (c2 - a2), mul_comm (c1 - a1)]; linarith
        rw [div_mul_eq_mul_div, hm, mul_div_cancel_right₀ _ hy1]; ring
      · change c2 = (c2 - a2) / (b2 - a2) * (b2 - a2) + a2
        rw [div_mul_cancel₀ _ hy1]; ring

private lemma orient_ne_zero_of_gp {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : GeneralPosition P)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orient (P i) (P j) (P k) ≠ 0 :=
  orient_ne_zero_of_not_collinear (hP.1.ne hij) (hP.2 i j k hij hjk hik)

private lemma not_mem_segment_of_orient_ne_zero {a b c : ℝ × ℝ} (h : orient a b c ≠ 0) :
    c ∉ segment ℝ a b := by
  rintro ⟨s, t, _, _, hst, rfl⟩
  apply h
  rw [orient_comb a b a b s t hst, orient_self_left, orient_self_right]
  ring

private lemma segment_inter_shared {u v y : ℝ × ℝ} (h : orient u v y ≠ 0) :
    segment ℝ u v ∩ segment ℝ u y ⊆ {u} := by
  rintro q ⟨⟨s₁, t₁, _, _, hst₁, hq₁⟩, ⟨s₂, t₂, _, _, hst₂, hq₂⟩⟩
  have hor : orient u v q = 0 := by
    rw [← hq₁, orient_comb u v u v s₁ t₁ hst₁, orient_self_left, orient_self_right]; ring
  have hor2 : orient u v q = t₂ * orient u v y := by
    rw [← hq₂, orient_comb u v u y s₂ t₂ hst₂, orient_self_left]; ring
  have ht2 : t₂ = 0 := by
    have : t₂ * orient u v y = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h
  have hs2 : s₂ = 1 := by linarith
  simp only [Set.mem_singleton_iff, ← hq₂, ht2, hs2, one_smul, zero_smul, add_zero]

private lemma segment_disjoint_of_same_side_pos {u v x y : ℝ × ℝ}
    (hx : 0 < orient u v x) (hy : 0 < orient u v y) :
    segment ℝ u v ∩ segment ℝ x y = ∅ := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨s₁, t₁, _, _, hst₁, hq₁⟩ ⟨s₂, t₂, hs₂, ht₂, hst₂, hq₂⟩
  have h0 : orient u v q = 0 := by
    rw [← hq₁, orient_comb u v u v s₁ t₁ hst₁, orient_self_left, orient_self_right]; ring
  have hp : 0 < orient u v q := by
    rw [← hq₂, orient_comb u v x y s₂ t₂ hst₂]
    rcases eq_or_lt_of_le hs₂ with rfl | hs2'
    · have : t₂ = 1 := by linarith
      rw [this]; linarith
    · nlinarith
  linarith

private lemma segment_disjoint_of_same_side_neg {u v x y : ℝ × ℝ}
    (hx : orient u v x < 0) (hy : orient u v y < 0) :
    segment ℝ u v ∩ segment ℝ x y = ∅ := by
  have hx' : 0 < orient v u x := by
    have : orient v u x = -orient u v x := by unfold orient; ring
    linarith
  have hy' : 0 < orient v u y := by
    have : orient v u y = -orient u v y := by unfold orient; ring
    linarith
  rw [segment_symm]
  exact segment_disjoint_of_same_side_pos hx' hy'

private lemma segments_cross_of_opposite_sides {u v x y : ℝ × ℝ}
    (h1 : orient x y u * orient x y v < 0) (h2 : orient u v x * orient u v y < 0) :
    ∃ q : ℝ × ℝ, q ∈ segment ℝ u v ∧ q ∈ segment ℝ x y ∧ q ≠ u ∧ q ≠ v := by
  set α : ℝ := orient x y u
  set β : ℝ := -orient x y v
  set γ : ℝ := -orient u v x
  set δ : ℝ := orient u v y
  have hαβ : 0 < α * β := by simp only [α, β]; linarith
  have hγδ : 0 < γ * δ := by simp only [γ, δ]; linarith
  have hsum : α + β = γ + δ := by
    simp only [α, β, γ, δ, orient]; ring
  have hα_ne : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; linarith
  have hβ_ne : β ≠ 0 := fun h => by rw [h, mul_zero] at hαβ; linarith
  have hγ_ne : γ ≠ 0 := fun h => by rw [h, zero_mul] at hγδ; linarith
  have hδ_ne : δ ≠ 0 := fun h => by rw [h, mul_zero] at hγδ; linarith
  have hD_ne : α + β ≠ 0 := by
    intro h
    have : α * β = -(α * α) := by linear_combination α * h
    nlinarith [sq_nonneg α]
  have hpos_uv : 0 < β / (α + β) ∧ 0 < α / (α + β) := by
    rcases lt_or_gt_of_ne hα_ne with hα | hα
    · have hβ : β < 0 := by nlinarith
      exact ⟨div_pos_of_neg_of_neg hβ (by linarith), div_pos_of_neg_of_neg hα (by linarith)⟩
    · have hβ : 0 < β := by nlinarith
      exact ⟨div_pos hβ (by linarith), div_pos hα (by linarith)⟩
  have hpos_xy : 0 < δ / (γ + δ) ∧ 0 < γ / (γ + δ) := by
    rcases lt_or_gt_of_ne hγ_ne with hγ | hγ
    · have hδ : δ < 0 := by nlinarith
      exact ⟨div_pos_of_neg_of_neg hδ (by linarith), div_pos_of_neg_of_neg hγ (by linarith)⟩
    · have hδ : 0 < δ := by nlinarith
      exact ⟨div_pos hδ (by linarith), div_pos hγ (by linarith)⟩
  let q : ℝ × ℝ := (β / (α + β)) • u + (α / (α + β)) • v
  have hq_eq : q = (δ / (γ + δ)) • x + (γ / (γ + δ)) • y := by
    have hD2 : γ + δ ≠ 0 := hsum ▸ hD_ne
    ext
    · simp only [q, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [← hsum]
      field_simp [hD_ne]
      simp only [α, β, γ, δ, orient]; ring
    · simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [← hsum]
      field_simp [hD_ne]
      simp only [α, β, γ, δ, orient]; ring
  have hq_uv : q ∈ segment ℝ u v :=
    ⟨β / (α + β), α / (α + β), hpos_uv.1.le, hpos_uv.2.le, by field_simp [hD_ne]; ring, rfl⟩
  have hq_xy : q ∈ segment ℝ x y := by
    have hD2 : γ + δ ≠ 0 := hsum ▸ hD_ne
    exact ⟨δ / (γ + δ), γ / (γ + δ), hpos_xy.1.le, hpos_xy.2.le,
      by field_simp [hD2]; ring, hq_eq.symm⟩
  have huv_ne : u ≠ v := by
    intro huv
    apply hα_ne
    have : α + β = 0 := by simp only [α, β, huv]; ring
    exact absurd this hD_ne
  have hqu : q ≠ u := by
    intro h
    have h1' : (α / (α + β)) • (v - u) = 0 := by
      have hsum1 : β / (α + β) + α / (α + β) = 1 := by field_simp [hD_ne]; ring
      ext
      · have hf := congrArg Prod.fst h
        simp only [q, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf
        simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero]
        have : (β / (α + β)) * u.1 = (1 - α / (α + β)) * u.1 := by rw [← hsum1]; ring
        linarith
      · have hs := congrArg Prod.snd h
        simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hs
        simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero]
        have : (β / (α + β)) * u.2 = (1 - α / (α + β)) * u.2 := by rw [← hsum1]; ring
        linarith
    rcases smul_eq_zero.mp h1' with h0 | hvu
    · linarith [hpos_uv.2]
    · exact huv_ne (sub_eq_zero.mp hvu).symm
  have hqv : q ≠ v := by
    intro h
    have h1' : (β / (α + β)) • (u - v) = 0 := by
      have hsum1 : β / (α + β) + α / (α + β) = 1 := by field_simp [hD_ne]; ring
      ext
      · have hf := congrArg Prod.fst h
        simp only [q, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf
        simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero]
        have : (α / (α + β)) * v.1 = (1 - β / (α + β)) * v.1 := by rw [← hsum1]; ring
        linarith
      · have hs := congrArg Prod.snd h
        simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hs
        simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero]
        have : (α / (α + β)) * v.2 = (1 - β / (α + β)) * v.2 := by rw [← hsum1]; ring
        linarith
    rcases smul_eq_zero.mp h1' with h0 | huv'
    · linarith [hpos_uv.1]
    · exact huv_ne (sub_eq_zero.mp huv')
  exact ⟨q, hq_uv, hq_xy, hqu, hqv⟩

private lemma orient_nonneg_on_convexHull {a b : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, 0 ≤ orient a b p) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    0 ≤ orient a b x := by
  let H : Set (ℝ × ℝ) := {p | 0 ≤ orient a b p}
  have hH : Convex ℝ H := by
    intro p hp q hq s t hs ht hst
    change 0 ≤ orient a b (s • p + t • q)
    rw [orient_comb a b p q s t hst]
    exact add_nonneg (mul_nonneg hs hp) (mul_nonneg ht hq)
  exact convexHull_min hS hH hx

private lemma orient_nonpos_on_convexHull {a b : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, orient a b p ≤ 0) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    orient a b x ≤ 0 := by
  let H : Set (ℝ × ℝ) := {p | orient a b p ≤ 0}
  have hH : Convex ℝ H := by
    intro p hp q hq s t hs ht hst
    change orient a b (s • p + t • q) ≤ 0
    rw [orient_comb a b p q s t hst]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hp) (mul_nonpos_of_nonneg_of_nonpos ht hq)
  exact convexHull_min hS hH hx

private lemma mem_convexHull_triangle_of_orient_pos {a b c p : ℝ × ℝ}
    (habc : 0 < orient a b c)
    (h1 : 0 ≤ orient b c p) (h2 : 0 ≤ orient c a p) (h3 : 0 ≤ orient a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  set D := orient a b c
  have hD : D ≠ 0 := habc.ne'
  set w₁ := orient b c p / D
  set w₂ := orient c a p / D
  set w₃ := orient a b p / D
  have hw1 : 0 ≤ w₁ := div_nonneg h1 habc.le
  have hw2 : 0 ≤ w₂ := div_nonneg h2 habc.le
  have hw3 : 0 ≤ w₃ := div_nonneg h3 habc.le
  have hsum : w₁ + w₂ + w₃ = 1 := by
    simp only [w₁, w₂, w₃]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
    dsimp only [D]; unfold orient; ring
  have hp : p = w₁ • a + w₂ • b + w₃ • c := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        eq_div_iff hD]
      dsimp only [D]; unfold orient; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        eq_div_iff hD]
      dsimp only [D]; unfold orient; ring
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
  by_cases hw23 : w₂ + w₃ = 0
  · have hw20 : w₂ = 0 := by linarith
    have hw30 : w₃ = 0 := by linarith
    have hw11 : w₁ = 1 := by linarith
    rw [hp, hw11, hw20, hw30]; simpa using ha
  · have hw23_pos : 0 < w₂ + w₃ := lt_of_le_of_ne (by linarith) (Ne.symm hw23)
    let r : ℝ × ℝ := (w₂ / (w₂ + w₃)) • b + (w₃ / (w₂ + w₃)) • c
    have hr : r ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
      hconv hb hc (div_nonneg hw2 hw23_pos.le) (div_nonneg hw3 hw23_pos.le)
        (by field_simp [hw23])
    have hp' : p = w₁ • a + (w₂ + w₃) • r := by
      rw [hp]
      ext
      · simp only [r, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hw23]; ring
      · simp only [r, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hw23]; ring
    rw [hp']
    exact hconv ha hr hw1 hw23_pos.le (by linarith)

private lemma not_extreme_of_strict_triangle {a b c p : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (ha : a ∈ convexHull ℝ S) (hb : b ∈ convexHull ℝ S) (hc : c ∈ convexHull ℝ S)
    (hap : a ≠ p) (habc : 0 < orient a b c)
    (h1 : 0 < orient b c p) (h2 : 0 < orient c a p) (h3 : 0 < orient a b p) :
    p ∉ (convexHull ℝ S).extremePoints ℝ := by
  intro hex
  set D := orient a b c
  have hD : D ≠ 0 := habc.ne'
  set w₁ := orient b c p / D
  set w₂ := orient c a p / D
  set w₃ := orient a b p / D
  have hw1 : 0 < w₁ := div_pos h1 habc
  have hw2 : 0 < w₂ := div_pos h2 habc
  have hw3 : 0 < w₃ := div_pos h3 habc
  have hsum : w₁ + w₂ + w₃ = 1 := by
    simp only [w₁, w₂, w₃]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
    dsimp only [D]; unfold orient; ring
  have hw23 : 0 < w₂ + w₃ := by linarith
  let r : ℝ × ℝ := (w₂ / (w₂ + w₃)) • b + (w₃ / (w₂ + w₃)) • c
  have hr : r ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) hb hc (div_nonneg hw2.le hw23.le) (div_nonneg hw3.le hw23.le)
      (by field_simp [hw23.ne'])
  have hp_eq : w₁ • a + w₂ • b + w₃ • c = p := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        div_eq_iff hD]
      dsimp only [D]; unfold orient; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        div_eq_iff hD]
      dsimp only [D]; unfold orient; ring
  have hseg : p ∈ openSegment ℝ a r := by
    refine ⟨w₁, w₂ + w₃, hw1, hw23, by linarith, ?_⟩
    rw [← hp_eq]
    ext
    · simp only [r, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hw23.ne']; ring
    · simp only [r, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [hw23.ne']; ring
  exact hap (hex.2 ha hr hseg)

private lemma not_mem_triangle_of_onHull {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : GeneralPosition P)
    {a b c i : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hi : OnHull P i) :
    P i ∉ convexHull ℝ ({P a, P b, P c} : Set (ℝ × ℝ)) := by
  intro hmem
  have hmain : ∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w →
      i ≠ u → i ≠ v → i ≠ w →
      0 < orient (P u) (P v) (P w) →
      P i ∈ convexHull ℝ ({P u, P v, P w} : Set (ℝ × ℝ)) → False := by
    intro u v w huv hvw huw hiu hiv hiw hor hm
    have h1 : 0 ≤ orient (P v) (P w) (P i) := orient_nonneg_on_convexHull (by
      rintro x (rfl | rfl | rfl)
      · rw [orient_cycle]; exact hor.le
      · rw [orient_self_left]
      · rw [orient_self_right]) hm
    have h2 : 0 ≤ orient (P w) (P u) (P i) := orient_nonneg_on_convexHull (by
      rintro x (rfl | rfl | rfl)
      · rw [orient_self_right]
      · rw [orient_cycle2]; exact hor.le
      · rw [orient_self_left]) hm
    have h3 : 0 ≤ orient (P u) (P v) (P i) := orient_nonneg_on_convexHull (by
      rintro x (rfl | rfl | rfl)
      · rw [orient_self_left]
      · rw [orient_self_right]
      · exact hor.le) hm
    have h1' : 0 < orient (P v) (P w) (P i) :=
      lt_of_le_of_ne h1 (orient_ne_zero_of_gp hP hvw hiw.symm hiv.symm).symm
    have h2' : 0 < orient (P w) (P u) (P i) :=
      lt_of_le_of_ne h2 (orient_ne_zero_of_gp hP huw.symm hiu.symm hiw.symm).symm
    have h3' : 0 < orient (P u) (P v) (P i) :=
      lt_of_le_of_ne h3 (orient_ne_zero_of_gp hP huv hiv.symm hiu.symm).symm
    exact not_extreme_of_strict_triangle
      (subset_convexHull ℝ (Set.range P) ⟨u, rfl⟩) (subset_convexHull ℝ (Set.range P) ⟨v, rfl⟩)
      (subset_convexHull ℝ (Set.range P) ⟨w, rfl⟩) (hP.1.ne hiu.symm) hor h1' h2' h3' hi
  rcases lt_or_gt_of_ne (orient_ne_zero_of_gp hP hab hbc hac) with hlt | hgt
  · have hpos : 0 < orient (P a) (P c) (P b) := by rw [orient_swap23]; linarith
    have hset : ({P a, P b, P c} : Set (ℝ × ℝ)) = {P a, P c, P b} := by ext x; simp; tauto
    rw [hset] at hmem
    exact hmain a c b hac hbc.symm hab hia hic hib hpos hmem
  · exact hmain a b c hab hbc hac hia hib hic hgt hmem

/- ### Section 2: Krein-Milman and CCW convex-hull ordering -/

private lemma convexHull_eq_convexHull_extremePoints {n : ℕ} (P : Fin n → ℝ × ℝ) :
    convexHull ℝ (Set.range P) = convexHull ℝ ((convexHull ℝ (Set.range P)).extremePoints ℝ) := by
  have hfin : (Set.range P).Finite := Set.finite_range P
  have hcomp : IsCompact (convexHull ℝ (Set.range P)) := hfin.isCompact_convexHull (𝕜 := ℝ)
  have hconv : Convex ℝ (convexHull ℝ (Set.range P)) := convex_convexHull ℝ _
  have hEfin : ((convexHull ℝ (Set.range P)).extremePoints ℝ).Finite :=
    hfin.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have hEclosed : IsClosed (convexHull ℝ ((convexHull ℝ (Set.range P)).extremePoints ℝ)) :=
    (hEfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hkm := closure_convexHull_extremePoints hcomp hconv
  rw [hEclosed.closure_eq] at hkm
  exact hkm.symm

private lemma exists_order_equiv {α : Type*} [Fintype α] (lt : α → α → Prop)
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htot : ∀ x y, x ≠ y → lt x y ∨ lt y x) :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ x y, (e x).1 < (e y).1 ↔ lt x y := by
  classical
  let f : α → Fin (Fintype.card α) := fun x =>
    ⟨(Finset.univ.filter fun z => lt z x).card, by
      have hsub : Finset.univ.filter (fun z => lt z x) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hx : x ∈ Finset.univ.filter (fun z => lt z x) := by
          rw [heq]; exact Finset.mem_univ x
        exact hirr x (Finset.mem_filter.mp hx).2
      simpa using Finset.card_lt_card hsub⟩
  have hmono : ∀ x y, lt x y → (f x).1 < (f y).1 := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact htrans z x y hz hxy
    · have hx : x ∈ Finset.univ.filter (fun z => lt z y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
      rw [← heq] at hx
      exact hirr x (Finset.mem_filter.mp hx).2
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    rcases htot x y hne with h | h
    · exact absurd (congrArg Fin.val hxy) (Nat.ne_of_lt (hmono x y h))
    · exact absurd (congrArg Fin.val hxy) (Nat.ne_of_gt (hmono y x h))
  have hbij : Function.Bijective f := by
    have hcard : Fintype.card α = Fintype.card (Fin (Fintype.card α)) := by simp
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun x y => ?_⟩
  change (f x).1 < (f y).1 ↔ lt x y
  constructor
  · intro hlt
    have hne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    rcases htot x y hne with h | h
    · exact h
    · exact absurd (hmono y x h) (Nat.not_lt_of_gt hlt)
  · exact hmono x y

private lemma exists_ccw_hull_order {m : ℕ} (hm : 3 ≤ m) {P : Fin m → ℝ × ℝ}
    (hP : GeneralPosition P) (hall : ∀ i, OnHull P i) :
    ∃ ψ : Equiv.Perm (Fin m),
      ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
        0 < orient (P (ψ.symm a)) (P (ψ.symm b)) (P (ψ.symm c)) := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let lexLe : Fin m → Fin m → Prop := fun i j =>
    (P i).1 < (P j).1 ∨ ((P i).1 = (P j).1 ∧ (P i).2 ≤ (P j).2)
  have hmin : ∃ v₀ : Fin m, ∀ i : Fin m, lexLe v₀ i := by
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ (fun i => (P i).1) hne
    let S : Finset (Fin m) := Finset.univ.filter fun i => (P i).1 = (P v₀).1
    have hSne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, rfl⟩⟩
    obtain ⟨w₀, hw₀S, hw₀⟩ := Finset.exists_min_image S (fun i => (P i).2) hSne
    have hw₀x : (P w₀).1 = (P v₀).1 := (Finset.mem_filter.mp hw₀S).2
    refine ⟨w₀, fun i => ?_⟩
    have hle : (P w₀).1 ≤ (P i).1 := by rw [hw₀x]; exact hv₀ i (Finset.mem_univ i)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hw₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm.trans hw₀x⟩)⟩
  obtain ⟨v₀, hv₀⟩ := hmin
  let lt0 : Fin m → Fin m → Prop := fun i j =>
    (i = v₀ ∧ j ≠ v₀) ∨ (i ≠ v₀ ∧ j ≠ v₀ ∧ 0 < orient (P v₀) (P i) (P j))
  have hirr : ∀ i, ¬ lt0 i i := by
    rintro i (⟨hi, hne⟩ | ⟨_, _, hor⟩)
    · exact hne hi
    · rw [orient_self_right] at hor; linarith
  have htot : ∀ i j, i ≠ j → lt0 i j ∨ lt0 j i := by
    intro i j hij
    by_cases hi : i = v₀
    · exact Or.inl (Or.inl ⟨hi, fun hj => hij (hi.trans hj.symm)⟩)
    · by_cases hj : j = v₀
      · exact Or.inr (Or.inl ⟨hj, hi⟩)
      · rcases lt_or_gt_of_ne (orient_ne_zero_of_gp hP (Ne.symm hi) hij (Ne.symm hj)) with h | h
        · exact Or.inr (Or.inr ⟨hj, hi, by rw [orient_swap23]; linarith⟩)
        · exact Or.inl (Or.inr ⟨hi, hj, h⟩)
  have htrans : ∀ i j k, lt0 i j → lt0 j k → lt0 i k := by
    intro i j k hij hjk
    rcases hij with ⟨rfl, hj⟩ | ⟨hi, hj, h1⟩
    · rcases hjk with ⟨hj0, _⟩ | ⟨_, hk, _⟩
      · exact absurd hj0 hj
      · exact Or.inl ⟨rfl, hk⟩
    · rcases hjk with ⟨rfl, _⟩ | ⟨_, hk, h2⟩
      · exact absurd rfl hj
      · refine Or.inr ⟨hi, hk, ?_⟩
        have hv_i := hv₀ i
        have hv_j := hv₀ j
        have hv_k := hv₀ k
        have hxi_ge : 0 ≤ (P i).1 - (P v₀).1 := by rcases hv_i with h | ⟨h, _⟩ <;> linarith
        have hxj_ge : 0 ≤ (P j).1 - (P v₀).1 := by rcases hv_j with h | ⟨h, _⟩ <;> linarith
        have hxk_ge : 0 ≤ (P k).1 - (P v₀).1 := by rcases hv_k with h | ⟨h, _⟩ <;> linarith
        have hxi_pos : 0 < (P i).1 - (P v₀).1 := by
          rcases hv_i with h | ⟨hx, hy⟩
          · linarith
          · have hy' : 0 < (P i).2 - (P v₀).2 := by
              rcases lt_or_eq_of_le hy with h | h
              · linarith
              · exfalso; exact hi (hP.1 (Prod.ext hx.symm h.symm))
            unfold orient at h1
            rw [show (P i).1 - (P v₀).1 = 0 by linarith] at h1
            nlinarith
        have hxj_pos : 0 < (P j).1 - (P v₀).1 := by
          rcases hv_j with h | ⟨hx, hy⟩
          · linarith
          · have hy' : 0 < (P j).2 - (P v₀).2 := by
              rcases lt_or_eq_of_le hy with h | h
              · linarith
              · exfalso; exact hj (hP.1 (Prod.ext hx.symm h.symm))
            unfold orient at h2
            rw [show (P j).1 - (P v₀).1 = 0 by linarith] at h2
            nlinarith
        have hid : ((P j).1 - (P v₀).1) * orient (P v₀) (P i) (P k) =
            ((P k).1 - (P v₀).1) * orient (P v₀) (P i) (P j) +
            ((P i).1 - (P v₀).1) * orient (P v₀) (P j) (P k) := by
          unfold orient; ring
        nlinarith
  obtain ⟨e, he⟩ := exists_order_equiv lt0 hirr htrans htot
  let ψ : Equiv.Perm (Fin m) := e.trans (finCongr (Fintype.card_fin m))
  have hψ : ∀ i j : Fin m, (ψ i).1 < (ψ j).1 ↔ lt0 i j := fun i j => he i j
  have hv0_eq : ψ.symm ⟨0, by omega⟩ = v₀ := by
    by_contra hne0
    have hlt : lt0 v₀ (ψ.symm ⟨0, by omega⟩) := Or.inl ⟨rfl, hne0⟩
    have := (hψ v₀ (ψ.symm ⟨0, by omega⟩)).mpr hlt
    simp at this
  refine ⟨ψ, fun a b c hab hbc => ?_⟩
  set i := ψ.symm a
  set j := ψ.symm b
  set k := ψ.symm c
  have hlt_ab : lt0 i j := (hψ i j).mp (by simpa [i, j] using hab)
  have hlt_bc : lt0 j k := (hψ j k).mp (by simpa [j, k] using hbc)
  have hlt_ac : lt0 i k := htrans i j k hlt_ab hlt_bc
  by_cases ha0 : a.1 = 0
  · have hi0 : i = v₀ := by
      have hae : a = ⟨0, by omega⟩ := Fin.ext ha0
      simpa [i, hae] using hv0_eq
    rcases hlt_bc with ⟨hj0, _⟩ | ⟨_, _, hor⟩
    · rw [hi0] at hlt_ab
      rcases hlt_ab with ⟨_, hnj⟩ | ⟨hni, _, _⟩
      · exact absurd hj0 hnj
      · exact absurd rfl hni
    · rwa [hi0]
  · have hi_ne : i ≠ v₀ := fun h => by
      apply ha0
      have : a = ψ v₀ := by rw [← h]; simp [i]
      have h0 : ψ v₀ = ⟨0, by omega⟩ := by rw [← hv0_eq]; simp
      rw [this, h0]
    have hj_ne : j ≠ v₀ := by
      rcases hlt_ab with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact absurd h hi_ne
      · exact h
    have hk_ne : k ≠ v₀ := by
      rcases hlt_bc with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
    have hor0ab : 0 < orient (P v₀) (P i) (P j) := by
      rcases hlt_ab with ⟨h, _⟩ | ⟨_, _, h⟩
      · exact absurd h hi_ne
      · exact h
    have hor0bc : 0 < orient (P v₀) (P j) (P k) := by
      rcases hlt_bc with ⟨h, _⟩ | ⟨_, _, h⟩
      · exact absurd h hj_ne
      · exact h
    have hor0ac : 0 < orient (P v₀) (P i) (P k) := by
      rcases hlt_ac with ⟨h, _⟩ | ⟨_, _, h⟩
      · exact absurd h hi_ne
      · exact h
    have hij : i ≠ j := fun h => by
      have := congrArg (fun x => (ψ x).1) h; simp [i, j] at this; omega
    have hjk : j ≠ k := fun h => by
      have := congrArg (fun x => (ψ x).1) h; simp [j, k] at this; omega
    have hik : i ≠ k := fun h => by
      have := congrArg (fun x => (ψ x).1) h; simp [i, k] at this; omega
    rcases lt_or_gt_of_ne (orient_ne_zero_of_gp hP hij hjk hik) with hlt | hgt
    · exfalso
      have hmem : P j ∈ convexHull ℝ ({P v₀, P i, P k} : Set (ℝ × ℝ)) :=
        mem_convexHull_triangle_of_orient_pos hor0ac
          (by rw [orient_swap23]; linarith)
          (by rw [orient_cycle2]; linarith)
          hor0ab.le
      exact not_mem_triangle_of_onHull hP hi_ne.symm hik hk_ne.symm
        hj_ne hij.symm hjk (hall j) hmem
    · exact hgt

/- ### Section 3: Permutation pullbacks for IsPlaneDrawing, IsTriangulation, Face -/

private lemma isPlaneDrawing_comap {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (ψ : Equiv.Perm (Fin n)) :
    IsPlaneDrawing (G.comap ψ) P ↔ IsPlaneDrawing G (P ∘ ψ.symm) := by
  unfold IsPlaneDrawing
  constructor
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨hinj.comp ψ.symm.injective, ?_, ?_⟩
    · intro u v w huv hwu hwv
      exact hseg (ψ.symm u) (ψ.symm v) (ψ.symm w) (by simpa using huv)
        (ψ.symm.injective.ne hwu) (ψ.symm.injective.ne hwv)
    · intro u v x y huv hxy hne
      have hne' : s(ψ.symm u, ψ.symm v) ≠ s(ψ.symm x, ψ.symm y) := fun h => hne (by
        have := congrArg (Sym2.map ψ) h; simpa using this)
      exact hcross (ψ.symm u) (ψ.symm v) (ψ.symm x) (ψ.symm y)
        (by simpa using huv) (by simpa using hxy) hne'
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨fun a b hab => ψ.injective (hinj (by simpa using hab)), ?_, ?_⟩
    · intro u v w huv hwu hwv
      simpa using hseg (ψ u) (ψ v) (ψ w) huv (ψ.injective.ne hwu) (ψ.injective.ne hwv)
    · intro u v x y huv hxy hne
      have hne' : s(ψ u, ψ v) ≠ s(ψ x, ψ y) := fun h => hne (by
        have := congrArg (Sym2.map ψ.symm) h; simpa using this)
      simpa using hcross (ψ u) (ψ v) (ψ x) (ψ y) huv hxy hne'

private lemma isTriangulation_comap {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (ψ : Equiv.Perm (Fin n)) :
    IsTriangulation P (G.comap ψ) ↔ IsTriangulation (P ∘ ψ.symm) G := by
  unfold IsTriangulation
  rw [isPlaneDrawing_comap ψ]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hmax u v huv hnadj hadd
    have hsup : (G ⊔ SimpleGraph.edge u v).comap ψ =
        (G.comap ψ) ⊔ SimpleGraph.edge (ψ.symm u) (ψ.symm v) := by
      ext a b
      simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩,
            fun h => hne (congrArg ψ h)⟩
        · exact Or.inr ⟨Or.inr ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩,
            fun h => hne (congrArg ψ h)⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨by simp, by simp⟩, by simpa using ψ.symm.injective.ne huv⟩
        · exact Or.inr ⟨Or.inr ⟨by simp, by simp⟩, by simpa using ψ.symm.injective.ne huv.symm⟩
    have hadd' : IsPlaneDrawing ((G.comap ψ) ⊔ SimpleGraph.edge (ψ.symm u) (ψ.symm v)) P := by
      rw [← hsup, isPlaneDrawing_comap ψ]; exact hadd
    exact hmax (ψ.symm u) (ψ.symm v) (ψ.symm.injective.ne huv) (by simpa using hnadj) hadd'
  · intro hmax u v huv hnadj hadd
    have hsup : (G ⊔ SimpleGraph.edge (ψ u) (ψ v)).comap ψ =
        (G.comap ψ) ⊔ SimpleGraph.edge u v := by
      ext a b
      simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨ψ.injective h1, ψ.injective h2⟩, fun h => hne (congrArg ψ h)⟩
        · exact Or.inr ⟨Or.inr ⟨ψ.injective h1, ψ.injective h2⟩, fun h => hne (congrArg ψ h)⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ψ.injective.ne hne⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, ψ.injective.ne hne⟩
    rw [← hsup, isPlaneDrawing_comap ψ] at hadd
    exact hmax (ψ u) (ψ v) (ψ.injective.ne huv) hnadj hadd

private lemma face_comap {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (ψ : Equiv.Perm (Fin n)) (a b c : Fin n) :
    Face P (G.comap ψ) a b c ↔ Face (P ∘ ψ.symm) G (ψ a) (ψ b) (ψ c) := by
  unfold Face
  simp only [SimpleGraph.comap_adj, Function.comp_apply, Equiv.symm_apply_apply]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i hia hib hic
    have hi := h (ψ.symm i) (fun h' => hia (by rw [← h']; simp))
      (fun h' => hib (by rw [← h']; simp)) (fun h' => hic (by rw [← h']; simp))
    simpa using hi
  · intro h i hia hib hic
    simpa using h (ψ i) (ψ.injective.ne hia) (ψ.injective.ne hib) (ψ.injective.ne hic)

private lemma planeDrawing_add_crossing {n : ℕ} {Q : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    {u v x y : Fin n} (hxy : G.Adj x y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (h1 : orient (Q x) (Q y) (Q u) * orient (Q x) (Q y) (Q v) < 0)
    (h2 : orient (Q u) (Q v) (Q x) * orient (Q u) (Q v) (Q y) < 0)
    (hdraw : IsPlaneDrawing (G ⊔ SimpleGraph.edge u v) Q) : False := by
  have huv : u ≠ v := by
    intro h; subst h; linarith [sq_nonneg (orient (Q x) (Q y) (Q u))]
  obtain ⟨q, hquv, hqxy, hqu, hqv⟩ := segments_cross_of_opposite_sides h1 h2
  have hne : s(u, v) ≠ s(x, y) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hux rfl
    · exact huy rfl
  have hadj_uv : (G ⊔ SimpleGraph.edge u v).Adj u v := by
    simp [SimpleGraph.edge_adj, huv]
  have hadj_xy : (G ⊔ SimpleGraph.edge u v).Adj x y := Or.inl hxy
  have hsub := hdraw.2.2 u v x y hadj_uv hadj_xy hne ⟨hquv, hqxy⟩
  rcases hsub.1 with h | h
  · exact hqu h
  · exact hqv h

/- ### Section 4: Part 1 — Canonical fan triangulation for convex position -/

private def fanGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.1 = 0 ∧ 0 < v.1) ∨ (v.1 = 0 ∧ 0 < u.1) ∨
    (1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨ (1 ≤ v.1 ∧ v.1 + 1 = u.1)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩

private lemma fan_part :
    ∀ (n : ℕ) (P : Fin n → ℝ × ℝ), 4 ≤ n → GeneralPosition P → (∀ i, OnHull P i) →
      ∃ (G : SimpleGraph (Fin n)) (ψ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
        ∀ a b c : Fin n, Face P G a b c ↔
          ∃ j : ℕ, 1 ≤ j ∧ j + 1 < n ∧
            ({(ψ a).1, (ψ b).1, (ψ c).1} : Finset ℕ) = {0, j, j + 1} := by
  intro n P hn hP hall
  obtain ⟨ψ, hccw⟩ := exists_ccw_hull_order (by omega) hP hall
  let Q : Fin n → ℝ × ℝ := P ∘ ψ.symm
  have hQgp : GeneralPosition Q :=
    ⟨hP.1.comp ψ.symm.injective, fun i j k hij hjk hik =>
      hP.2 _ _ _ (ψ.symm.injective.ne hij) (ψ.symm.injective.ne hjk) (ψ.symm.injective.ne hik)⟩
  have hQhall : ∀ i, OnHull Q i := fun i => by
    have hrange : Set.range Q = Set.range P := by
      rw [Set.range_comp, ψ.symm.range_eq_univ, Set.image_univ]
    simpa [OnHull, Q, hrange] using hall (ψ.symm i)
  have hQccw : ∀ a b c : Fin n, a.1 < b.1 → b.1 < c.1 → 0 < orient (Q a) (Q b) (Q c) := hccw
  let G0 : SimpleGraph (Fin n) := fanGraph n
  refine ⟨G0.comap ψ, ψ, ?_, ?_⟩
  · rw [isTriangulation_comap ψ]
    refine ⟨⟨hQgp.1, ?_, ?_⟩, ?_⟩
    · intro u v w huv hwu hwv
      exact not_mem_segment_of_orient_ne_zero
        (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv) hwv.symm hwu.symm)
    · intro u v x y huv hxy hne
      by_cases hux : u = x
      · subst hux
        have hvy : v ≠ y := fun h => hne (by rw [h])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv) hvy
          (G0.ne_of_adj hxy))
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inl rfl, Or.inl rfl⟩)
      by_cases huy : u = y
      · subst huy
        have hvx : v ≠ x := fun h => hne (by rw [h, Sym2.eq_swap])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv) hvx
          (G0.ne_of_adj hxy.symm))
        rw [segment_symm (𝕜 := ℝ) (x := Q x) (y := Q u)]
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inl rfl, Or.inr rfl⟩)
      by_cases hvx : v = x
      · subst hvx
        have huy' : u ≠ y := fun h => hne (by rw [h, Sym2.eq_swap])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv.symm) huy'
          (G0.ne_of_adj hxy))
        rw [segment_symm (𝕜 := ℝ) (x := Q u) (y := Q v)]
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inr rfl, Or.inl rfl⟩)
      by_cases hvy : v = y
      · subst hvy
        have hux' : u ≠ x := fun h => hne (by rw [h])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv.symm) hux'
          (G0.ne_of_adj hxy.symm))
        rw [segment_symm (𝕜 := ℝ) (x := Q u) (y := Q v), segment_symm (𝕜 := ℝ) (x := Q x) (y := Q v)]
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inr rfl, Or.inr rfl⟩)
      -- Disjoint edges in fanGraph
      have hdisj : ∀ a b c d : Fin n, a.1 < b.1 → c.1 < d.1 →
          G0.Adj a b → G0.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
          segment ℝ (Q a) (Q b) ∩ segment ℝ (Q c) (Q d) = ∅ := by
        intro a b c d hab hcd hGab hGcd hac had hbc hbd
        have hcase : ∀ p q r s : Fin n, p.1 < q.1 → r.1 < s.1 →
            G0.Adj p q → G0.Adj r s → p ≠ r → p ≠ s → q ≠ r → q ≠ s → p.1 ≤ r.1 →
            segment ℝ (Q p) (Q q) ∩ segment ℝ (Q r) (Q s) = ∅ := by
          intro p q r s hpq hrs hGpq hGrs hpr hps hqr hqs hle
          have hpr' : p.1 < r.1 := lt_of_le_of_ne hle (fun h => hpr (Fin.ext h))
          by_cases hp0 : p.1 = 0
          · -- r > 0, so (r, s) is consecutive: r + 1 = s
            have hsr : r.1 + 1 = s.1 := by
              rcases hGrs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
            by_cases hqr_lt : q.1 < r.1
            · exact segment_disjoint_of_same_side_pos (hQccw p q r hpq hqr_lt)
                (hQccw p q s hpq (by omega))
            · have hsq : s.1 < q.1 := by
                have hqne1 : q.1 ≠ r.1 := fun h => hqr (Fin.ext h)
                have hqne2 : q.1 ≠ s.1 := fun h => hqs (Fin.ext h)
                omega
              exact segment_disjoint_of_same_side_neg
                (by rw [orient_swap23]; linarith [hQccw p r q hpr' (by omega)])
                (by rw [orient_swap23]; linarith [hQccw p s q (by omega) hsq])
          · -- p >= 1, so p + 1 = q and r >= 1, r + 1 = s, hence q < r
            have hpq1 : p.1 + 1 = q.1 := by
              rcases hGpq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
            have hqr_lt : q.1 < r.1 := by
              have hqne : q.1 ≠ r.1 := fun h => hqr (Fin.ext h)
              omega
            exact segment_disjoint_of_same_side_pos (hQccw p q r hpq hqr_lt)
              (hQccw p q s hpq (by omega))
        rcases le_or_gt a.1 c.1 with hle | hgt
        · exact hcase a b c d hab hcd hGab hGcd hac had hbc hbd hle
        · rw [Set.inter_comm]
          exact hcase c d a b hcd hab hGcd hGab hac.symm hbc.symm had.symm hbd.symm hgt.le
      have huv_ne : u.1 ≠ v.1 := fun h => G0.ne_of_adj huv (Fin.ext h)
      have hxy_ne : x.1 ≠ y.1 := fun h => G0.ne_of_adj hxy (Fin.ext h)
      have hemp : segment ℝ (Q u) (Q v) ∩ segment ℝ (Q x) (Q y) = ∅ := by
        rcases lt_or_gt_of_ne huv_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hxy_ne with h2 | h2
        · exact hdisj u v x y h1 h2 huv hxy hux huy hvx hvy
        · rw [segment_symm (𝕜 := ℝ) (x := Q x) (y := Q y)]
          exact hdisj u v y x h1 h2 huv hxy.symm huy hux hvy hvx
        · rw [segment_symm (𝕜 := ℝ) (x := Q u) (y := Q v)]
          exact hdisj v u x y h1 h2 huv.symm hxy hvx hvy hux huy
        · rw [segment_symm (𝕜 := ℝ) (x := Q u) (y := Q v), segment_symm (𝕜 := ℝ) (x := Q x) (y := Q y)]
          exact hdisj v u y x h1 h2 huv.symm hxy.symm hvy hvx huy hux
      rw [hemp]; exact Set.empty_subset _
    · -- Maximality of fanGraph
      intro u v huv hnadj hdraw
      have hmax_ord : ∀ a b : Fin n, a.1 < b.1 → ¬ G0.Adj a b →
          IsPlaneDrawing (G0 ⊔ SimpleGraph.edge a b) Q → False := by
        intro a b hab hna hdr
        have ha1 : 1 ≤ a.1 := by
          by_contra h
          exact hna (Or.inl ⟨by omega, by omega⟩)
        have hgap : a.1 + 1 < b.1 := by
          by_contra h
          exact hna (Or.inr (Or.inr (Or.inl ⟨ha1, by omega⟩)))
        let z0 : Fin n := ⟨0, by omega⟩
        let k : Fin n := ⟨a.1 + 1, by omega⟩
        have hzk : G0.Adj z0 k := Or.inl ⟨rfl, by simp [k]⟩
        have h1 : orient (Q z0) (Q k) (Q a) * orient (Q z0) (Q k) (Q b) < 0 := by
          have ha_neg : orient (Q z0) (Q k) (Q a) < 0 := by
            rw [orient_swap23]; linarith [hQccw z0 a k (by simp [z0]; omega) (by simp [k])]
          have hb_pos : 0 < orient (Q z0) (Q k) (Q b) :=
            hQccw z0 k b (by simp [z0, k]) (by simp [k]; omega)
          nlinarith
        have h2 : orient (Q a) (Q b) (Q z0) * orient (Q a) (Q b) (Q k) < 0 := by
          have hz_pos : 0 < orient (Q a) (Q b) (Q z0) := by
            rw [orient_cycle]; exact hQccw z0 a b (by simp [z0]; omega) hab
          have hk_neg : orient (Q a) (Q b) (Q k) < 0 := by
            rw [orient_swap23]; linarith [hQccw a k b (by simp [k]) (by simp [k]; omega)]
          nlinarith
        exact planeDrawing_add_crossing hzk
          (by intro h; have := congrArg Fin.val h; simp [z0] at this; omega)
          (by intro h; have := congrArg Fin.val h; simp [k] at this)
          (by intro h; have := congrArg Fin.val h; simp [z0] at this; omega)
          (by intro h; have := congrArg Fin.val h; simp [k] at this; omega)
          h1 h2 hdr
      rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
      · exact hmax_ord u v hlt hnadj hdraw
      · have heq : SimpleGraph.edge u v = SimpleGraph.edge v u := by
          ext p q; simp [SimpleGraph.edge_adj]; tauto
        rw [heq] at hdraw
        exact hmax_ord v u hgt (fun h => hnadj h.symm) hdraw
  · -- Face characterization of fanGraph
    intro a b c
    rw [face_comap ψ]
    set x := ψ a
    set y := ψ b
    set z := ψ c
    constructor
    · rintro ⟨hxy, hyz, hxz, _⟩
      have htri : ∀ p q r : Fin n, p.1 < q.1 → q.1 < r.1 →
          G0.Adj p q → G0.Adj q r → G0.Adj p r →
          p.1 = 0 ∧ q.1 + 1 = r.1 := by
        intro p q r hpq hqr hGpq hGqr hGpr
        have hp0 : p.1 = 0 := by
          by_contra hp
          have h1 : p.1 + 1 = q.1 := by
            rcases hGpq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have h2 : q.1 + 1 = r.1 := by
            rcases hGqr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          rcases hGpr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        have hqr1 : q.1 + 1 = r.1 := by
          rcases hGqr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        exact ⟨hp0, hqr1⟩
      have hne_xy : x.1 ≠ y.1 := fun h => G0.ne_of_adj hxy (Fin.ext h)
      have hne_yz : y.1 ≠ z.1 := fun h => G0.ne_of_adj hyz (Fin.ext h)
      have hne_xz : x.1 ≠ z.1 := fun h => G0.ne_of_adj hxz (Fin.ext h)
      rcases lt_or_gt_of_ne hne_xy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hne_yz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hne_xz with h3 | h3
      · obtain ⟨hp0, hqr1⟩ := htri x y z h1 h2 hxy hyz hxz
        exact ⟨y.1, by omega, by omega, by rw [hp0, ← hqr1]⟩
      · omega
      · obtain ⟨hp0, hqr1⟩ := htri x z y h3 h2 hxz hyz.symm hxy
        exact ⟨z.1, by omega, by omega, by rw [hp0, ← hqr1]; ext w; simp; tauto⟩
      · obtain ⟨hp0, hqr1⟩ := htri z x y h3 h1 hxz.symm hxy hyz.symm
        exact ⟨x.1, by omega, by omega, by rw [hp0, ← hqr1]; ext w; simp; tauto⟩
      · obtain ⟨hp0, hqr1⟩ := htri y x z h1 h3 hxy.symm hxz hyz
        exact ⟨x.1, by omega, by omega, by rw [hp0, ← hqr1]; ext w; simp; tauto⟩
      · obtain ⟨hp0, hqr1⟩ := htri y z x h2 h3 hyz hxz.symm hxy.symm
        exact ⟨z.1, by omega, by omega, by rw [hp0, ← hqr1]; ext w; simp; tauto⟩
      · omega
      · obtain ⟨hp0, hqr1⟩ := htri z y x h2 h1 hyz.symm hxy.symm hxz.symm
        exact ⟨y.1, by omega, by omega, by rw [hp0, ← hqr1]; ext w; simp; tauto⟩
    · rintro ⟨j, hj1, hjn, hset⟩
      have hx_in : x.1 ∈ ({0, j, j + 1} : Finset ℕ) := by rw [← hset]; simp
      have hy_in : y.1 ∈ ({0, j, j + 1} : Finset ℕ) := by rw [← hset]; simp
      have hz_in : z.1 ∈ ({0, j, j + 1} : Finset ℕ) := by rw [← hset]; simp
      have hcard3 : ({x.1, y.1, z.1} : Finset ℕ).card = 3 := by
        rw [hset]
        have h0j : (0 : ℕ) ∉ ({j, j + 1} : Finset ℕ) := by simp; omega
        have hj2 : j ∉ ({j + 1} : Finset ℕ) := by simp
        rw [Finset.card_insert_of_notMem h0j, Finset.card_insert_of_notMem hj2, Finset.card_singleton]
      have hxy_ne : x ≠ y := by
        intro h
        have hle : ({x.1, y.1, z.1} : Finset ℕ).card ≤ 2 := by
          rw [h, show ({y.1, y.1, z.1} : Finset ℕ) = {y.1, z.1} by ext w; simp]
          exact Finset.card_le_two
        omega
      have hyz_ne : y ≠ z := by
        intro h
        have hle : ({x.1, y.1, z.1} : Finset ℕ).card ≤ 2 := by
          rw [h, show ({x.1, z.1, z.1} : Finset ℕ) = {x.1, z.1} by ext w; simp]
          exact Finset.card_le_two
        omega
      have hxz_ne : x ≠ z := by
        intro h
        have hle : ({x.1, y.1, z.1} : Finset ℕ).card ≤ 2 := by
          rw [h, show ({z.1, y.1, z.1} : Finset ℕ) = {z.1, y.1} by ext w; simp; tauto]
          exact Finset.card_le_two
        omega
      have hadj_of_mem : ∀ u v : Fin n, u ≠ v →
          u.1 ∈ ({0, j, j + 1} : Finset ℕ) → v.1 ∈ ({0, j, j + 1} : Finset ℕ) → G0.Adj u v := by
        intro u v huv hu hv
        have huv' : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
        · exact absurd (hu.trans hv.symm) huv'
        · exact Or.inl ⟨hu, by omega⟩
        · exact Or.inl ⟨hu, by omega⟩
        · exact Or.inr (Or.inl ⟨hv, by omega⟩)
        · exact absurd (hu.trans hv.symm) huv'
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inl ⟨hv, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · exact absurd (hu.trans hv.symm) huv'
      exact ⟨hadj_of_mem x y hxy_ne hx_in hy_in, hadj_of_mem y z hyz_ne hy_in hz_in,
        hadj_of_mem x z hxz_ne hx_in hz_in,
        fun i hix hiy hiz => not_mem_triangle_of_onHull hQgp hxy_ne hyz_ne hxz_ne hix hiy hiz
          (hQhall i)⟩

/- ### Section 5: Part 2 — Canonical wheel triangulation for 1 interior point -/

private def wheelGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
    ((u.1 = n - 1 ∧ v.1 < n - 1) ∨ (v.1 = n - 1 ∧ u.1 < n - 1) ∨
    (u.1 < n - 1 ∧ v.1 < n - 1 ∧ ((u.1 + 1) % (n - 1) = v.1 ∨ (v.1 + 1) % (n - 1) = u.1)))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | h | ⟨h1, h2, h3 | h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inl h3⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma wheel_face_iff {n : ℕ} (hn : 4 ≤ n) {Q : Fin n → ℝ × ℝ}
    (hQgp : GeneralPosition Q) (hQOH : ∀ i : Fin n, OnHull Q i ↔ i.1 < n - 1)
    (hQrange_hull : convexHull ℝ (Set.range Q) = convexHull ℝ (Q '' {i : Fin n | i.1 < n - 1}))
    (x y z : Fin n) :
    Face Q (wheelGraph n) x y z ↔
      ∃ j : ℕ, j < n - 1 ∧
        ({x.1, y.1, z.1} : Finset ℕ) = {n - 1, j, (j + 1) % (n - 1)} := by
  set h : ℕ := n - 1
  let G0 : SimpleGraph (Fin n) := wheelGraph n
  let ctr : Fin n := ⟨h, by omega⟩
  constructor
  · rintro ⟨hxy, hyz, hxz, hemp⟩
    have hhas_ctr : x = ctr ∨ y = ctr ∨ z = ctr := by
      by_contra hno
      push Not at hno
      have hxh : x.1 < h := by
        have : x.1 ≠ h := fun e => hno.1 (Fin.ext e)
        omega
      have hyh : y.1 < h := by
        have : y.1 ≠ h := fun e => hno.2.1 (Fin.ext e)
        omega
      have hzh : z.1 < h := by
        have : z.1 ≠ h := fun e => hno.2.2 (Fin.ext e)
        omega
      have hxy' : (x.1 + 1) % h = y.1 ∨ (y.1 + 1) % h = x.1 := by
        rcases hxy.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, e⟩ <;> omega
      have hyz' : (y.1 + 1) % h = z.1 ∨ (z.1 + 1) % h = y.1 := by
        rcases hyz.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, e⟩ <;> omega
      have hxz' : (x.1 + 1) % h = z.1 ∨ (z.1 + 1) % h = x.1 := by
        rcases hxz.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, e⟩ <;> omega
      have hh_eq3 : h = 3 := by
        have hxy_ne : x.1 ≠ y.1 := fun e => G0.ne_of_adj hxy (Fin.ext e)
        have hyz_ne : y.1 ≠ z.1 := fun e => G0.ne_of_adj hyz (Fin.ext e)
        have hxz_ne : x.1 ≠ z.1 := fun e => G0.ne_of_adj hxz (Fin.ext e)
        have hadj_ord : ∀ p q : ℕ, p < q → q < h →
            ((p + 1) % h = q ∨ (q + 1) % h = p) → q = p + 1 ∨ (p = 0 ∧ q = h - 1) := by
          intro p q hpq hqh hadj
          rcases hadj with e | e
          · rw [Nat.mod_eq_of_lt (by omega)] at e; exact Or.inl e.symm
          · by_cases hlt : q + 1 < h
            · rw [Nat.mod_eq_of_lt hlt] at e; omega
            · rw [show q + 1 = h by omega, Nat.mod_self] at e; exact Or.inr ⟨e.symm, by omega⟩
        have htri3 : ∀ p q r : ℕ, p < q → q < r → r < h →
            ((p + 1) % h = q ∨ (q + 1) % h = p) →
            ((q + 1) % h = r ∨ (r + 1) % h = q) →
            ((p + 1) % h = r ∨ (r + 1) % h = p) → h = 3 := by
          intro p q r hpq hqr hrh h1 h2 h3
          have hpq1 : q = p + 1 := (hadj_ord p q hpq (by omega) h1).resolve_right (by omega)
          have hqr1 : r = q + 1 := (hadj_ord q r hqr hrh h2).resolve_right (by omega)
          have hpr : p = 0 ∧ r = h - 1 := (hadj_ord p r (by omega) hrh h3).resolve_left (by omega)
          omega
        rcases lt_or_gt_of_ne hxy_ne with h1 | h1 <;>
        rcases lt_or_gt_of_ne hyz_ne with h2 | h2 <;>
        rcases lt_or_gt_of_ne hxz_ne with h3 | h3
        · exact htri3 x.1 y.1 z.1 h1 h2 hzh hxy' hyz' hxz'
        · omega
        · exact htri3 x.1 z.1 y.1 h3 h2 hyh hxz' hyz'.symm hxy'
        · exact htri3 z.1 x.1 y.1 h3 h1 hyh hxz'.symm hxy' hyz'.symm
        · exact htri3 y.1 x.1 z.1 h1 h3 hzh hxy'.symm hxz' hyz'
        · exact htri3 y.1 z.1 x.1 h2 h3 hxh hyz' hxz'.symm hxy'.symm
        · omega
        · exact htri3 z.1 y.1 x.1 h2 h1 hxh hyz'.symm hxy'.symm hxz'.symm
      have hset_eq : ({Q x, Q y, Q z} : Set (ℝ × ℝ)) = Q '' {i : Fin n | i.1 < h} := by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨x, hxh, rfl⟩
          · exact ⟨y, hyh, rfl⟩
          · exact ⟨z, hzh, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          have hxy_ne : x.1 ≠ y.1 := fun e => G0.ne_of_adj hxy (Fin.ext e)
          have hyz_ne : y.1 ≠ z.1 := fun e => G0.ne_of_adj hyz (Fin.ext e)
          have hxz_ne : x.1 ≠ z.1 := fun e => G0.ne_of_adj hxz (Fin.ext e)
          have hor : i.1 = x.1 ∨ i.1 = y.1 ∨ i.1 = z.1 := by omega
          rcases hor with e | e | e
          · exact Or.inl (congrArg Q (Fin.ext e))
          · exact Or.inr (Or.inl (congrArg Q (Fin.ext e)))
          · exact Or.inr (Or.inr (congrArg Q (Fin.ext e)))
      have hctr_in : Q ctr ∈ convexHull ℝ ({Q x, Q y, Q z} : Set (ℝ × ℝ)) := by
        rw [hset_eq, ← hQrange_hull]
        exact subset_convexHull ℝ _ ⟨ctr, rfl⟩
      exact hemp ctr hno.1.symm hno.2.1.symm hno.2.2.symm hctr_in
    rcases hhas_ctr with hxc | hyc | hzc
    · have hx1 : x.1 = h := congrArg Fin.val hxc
      rcases hyz.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨hyh, hzh, e | e⟩
      · exact absurd (Fin.ext (hx1.trans e.symm) : x = y) (G0.ne_of_adj hxy)
      · exact absurd (Fin.ext (hx1.trans e.symm) : x = z) (G0.ne_of_adj hxz)
      · exact ⟨y.1, hyh, by rw [hx1, ← e]⟩
      · exact ⟨z.1, hzh, by
          rw [hx1, ← e]
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · have hy1 : y.1 = h := congrArg Fin.val hyc
      rcases hxz.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨hxh, hzh, e | e⟩
      · exact absurd (Fin.ext (e.trans hy1.symm) : x = y) (G0.ne_of_adj hxy)
      · exact absurd (Fin.ext (hy1.trans e.symm) : y = z) (G0.ne_of_adj hyz)
      · exact ⟨x.1, hxh, by
          rw [hy1, ← e]
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact ⟨z.1, hzh, by
          rw [hy1, ← e]
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · have hz1 : z.1 = h := congrArg Fin.val hzc
      rcases hxy.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨hxh, hyh, e | e⟩
      · exact absurd (Fin.ext (e.trans hz1.symm) : x = z) (G0.ne_of_adj hxz)
      · exact absurd (Fin.ext (e.trans hz1.symm) : y = z) (G0.ne_of_adj hyz)
      · exact ⟨x.1, hxh, by
          rw [hz1, ← e]
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact ⟨y.1, hyh, by
          rw [hz1, ← e]
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · rintro ⟨j, hjh, hset⟩
    set j' : ℕ := (j + 1) % h
    have hj'h : j' < h := Nat.mod_lt _ (by omega)
    have hj_ne_j' : j ≠ j' := by
      dsimp [j']
      by_cases hlt : j + 1 < h
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show j + 1 = h by omega, Nat.mod_self]; omega
    have hcard3 : ({x.1, y.1, z.1} : Finset ℕ).card = 3 := by
      rw [hset]
      have h1 : h ∉ ({j, j'} : Finset ℕ) := by simp; omega
      have h2 : j ∉ ({j'} : Finset ℕ) := by simp [hj_ne_j']
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hxy_ne : x ≠ y := by
      intro e
      have hle : ({x.1, y.1, z.1} : Finset ℕ).card ≤ 2 := by
        rw [e, show ({y.1, y.1, z.1} : Finset ℕ) = {y.1, z.1} by ext w; simp]
        exact Finset.card_le_two
      omega
    have hyz_ne : y ≠ z := by
      intro e
      have hle : ({x.1, y.1, z.1} : Finset ℕ).card ≤ 2 := by
        rw [e, show ({x.1, z.1, z.1} : Finset ℕ) = {x.1, z.1} by ext w; simp]
        exact Finset.card_le_two
      omega
    have hxz_ne : x ≠ z := by
      intro e
      have hle : ({x.1, y.1, z.1} : Finset ℕ).card ≤ 2 := by
        rw [e, show ({z.1, y.1, z.1} : Finset ℕ) = {z.1, y.1} by ext w; simp; tauto]
        exact Finset.card_le_two
      omega
    have hx_in : x.1 ∈ ({h, j, j'} : Finset ℕ) := by rw [← hset]; simp
    have hy_in : y.1 ∈ ({h, j, j'} : Finset ℕ) := by rw [← hset]; simp
    have hz_in : z.1 ∈ ({h, j, j'} : Finset ℕ) := by rw [← hset]; simp
    have hadj_of_mem : ∀ u v : Fin n, u ≠ v →
        u.1 ∈ ({h, j, j'} : Finset ℕ) → v.1 ∈ ({h, j, j'} : Finset ℕ) → G0.Adj u v := by
      intro u v huv hu hv
      have huv' : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      refine ⟨huv, ?_⟩
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
      · exact absurd (hu.trans hv.symm) huv'
      · exact Or.inl ⟨hu, by omega⟩
      · exact Or.inl ⟨hu, by omega⟩
      · exact Or.inr (Or.inl ⟨hv, by omega⟩)
      · exact absurd (hu.trans hv.symm) huv'
      · exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by rw [hu, hv])⟩)
      · exact Or.inr (Or.inl ⟨hv, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by rw [hu, hv])⟩)
      · exact absurd (hu.trans hv.symm) huv'
    have hctr_mem : ctr = x ∨ ctr = y ∨ ctr = z := by
      have hh_in : h ∈ ({x.1, y.1, z.1} : Finset ℕ) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
      rcases hh_in with e | e | e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Or.inl (Fin.ext e))
      · exact Or.inr (Or.inr (Fin.ext e))
    refine ⟨hadj_of_mem x y hxy_ne hx_in hy_in, hadj_of_mem y z hyz_ne hy_in hz_in,
      hadj_of_mem x z hxz_ne hx_in hz_in, fun i hix hiy hiz => ?_⟩
    have hi_hull : OnHull Q i := by
      rw [hQOH i]
      have hi_ne_ctr : i ≠ ctr := by
        rcases hctr_mem with h0 | h0 | h0
        · rwa [h0]
        · rwa [h0]
        · rwa [h0]
      have : i.1 ≠ h := fun e => hi_ne_ctr (Fin.ext e)
      omega
    exact not_mem_triangle_of_onHull hQgp hxy_ne hyz_ne hxz_ne hix hiy hiz hi_hull

private lemma wheel_part :
    ∀ (n : ℕ) (P : Fin n → ℝ × ℝ), 4 ≤ n → GeneralPosition P →
      (∀ i : Fin n, OnHull P i ↔ i.1 < n - 1) →
      ∃ (G : SimpleGraph (Fin n)) (ψ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
        (∀ i : Fin n, OnHull P i ↔ (ψ i).1 < n - 1) ∧
        ∀ a b c : Fin n, Face P G a b c ↔
          ∃ j : ℕ, j < n - 1 ∧
            ({(ψ a).1, (ψ b).1, (ψ c).1} : Finset ℕ) = {n - 1, j, (j + 1) % (n - 1)} := by
  intro n P hn hP hOH
  set h : ℕ := n - 1
  have hh3 : 3 ≤ h := by omega
  let emb : Fin h → Fin n := fun i => ⟨i.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun _ _ hij => Fin.ext (Fin.mk.inj hij)
  let P' : Fin h → ℝ × ℝ := fun i => P (emb i)
  have hP'gp : GeneralPosition P' :=
    ⟨hP.1.comp hemb_inj, fun i j k hij hjk hik =>
      hP.2 _ _ _ (hemb_inj.ne hij) (hemb_inj.ne hjk) (hemb_inj.ne hik)⟩
  have hrange_hull : convexHull ℝ (Set.range P) = convexHull ℝ (Set.range P') := by
    apply le_antisymm
    · rw [convexHull_eq_convexHull_extremePoints P]
      apply convexHull_mono
      intro x hx
      obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
      have hi : i.1 < h := (hOH i).mp hx
      exact ⟨⟨i.1, hi⟩, rfl⟩
    · apply convexHull_mono
      rintro x ⟨i, rfl⟩
      exact ⟨emb i, rfl⟩
  have hP'hall : ∀ i : Fin h, OnHull P' i := fun i => by
    unfold OnHull
    rw [← hrange_hull]
    exact (hOH (emb i)).mpr i.isLt
  obtain ⟨σ, hσccw⟩ := exists_ccw_hull_order hh3 hP'gp hP'hall
  let ψ : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi : i.1 < h then ⟨(σ ⟨i.1, hi⟩).1, by have := (σ ⟨i.1, hi⟩).isLt; omega⟩
        else ⟨h, by omega⟩
      invFun := fun i =>
        if hi : i.1 < h then ⟨(σ.symm ⟨i.1, hi⟩).1, by have := (σ.symm ⟨i.1, hi⟩).isLt; omega⟩
        else ⟨h, by omega⟩
      left_inv := fun i => by
        by_cases hi : i.1 < h
        · have hlt : (σ ⟨i.1, hi⟩).1 < h := (σ ⟨i.1, hi⟩).isLt
          simp only [hi, ↓reduceDIte, hlt]
          apply Fin.ext
          change (σ.symm (σ ⟨i.1, hi⟩)).1 = i.1
          simp
        · simp only [hi, ↓reduceDIte, lt_irrefl]
          apply Fin.ext; dsimp only; omega
      right_inv := fun i => by
        by_cases hi : i.1 < h
        · have hlt : (σ.symm ⟨i.1, hi⟩).1 < h := (σ.symm ⟨i.1, hi⟩).isLt
          simp only [hi, ↓reduceDIte, hlt]
          apply Fin.ext
          change (σ (σ.symm ⟨i.1, hi⟩)).1 = i.1
          simp
        · simp only [hi, ↓reduceDIte, lt_irrefl]
          apply Fin.ext; dsimp only; omega }
  have hψ_hull : ∀ i : Fin n, OnHull P i ↔ (ψ i).1 < h := by
    intro i
    rw [hOH i]
    by_cases hi : i.1 < h
    · have hlt : (σ ⟨i.1, hi⟩).1 < h := (σ ⟨i.1, hi⟩).isLt
      refine iff_of_true hi ?_
      show (ψ i).1 < h
      simp only [ψ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      exact hlt
    · refine iff_of_false hi ?_
      show ¬ (ψ i).1 < h
      simp only [ψ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      omega
  let Q : Fin n → ℝ × ℝ := P ∘ ψ.symm
  have hQgp : GeneralPosition Q :=
    ⟨hP.1.comp ψ.symm.injective, fun i j k hij hjk hik =>
      hP.2 _ _ _ (ψ.symm.injective.ne hij) (ψ.symm.injective.ne hjk) (ψ.symm.injective.ne hik)⟩
  have hQOH : ∀ i : Fin n, OnHull Q i ↔ i.1 < h := by
    intro i
    have hrange : Set.range Q = Set.range P := by
      rw [Set.range_comp, ψ.symm.range_eq_univ, Set.image_univ]
    have h1 : OnHull Q i ↔ OnHull P (ψ.symm i) := by simp [OnHull, Q, hrange]
    rw [h1, hψ_hull, Equiv.apply_symm_apply]
  have hQccw : ∀ a b c : Fin n, a.1 < b.1 → b.1 < c.1 → c.1 < h →
      0 < orient (Q a) (Q b) (Q c) := by
    intro a b c hab hbc hch
    have hah : a.1 < h := by omega
    have hbh : b.1 < h := by omega
    have hQa : Q a = P' (σ.symm ⟨a.1, hah⟩) := by
      change P (if hi : a.1 < h then _ else _) = P (emb (σ.symm ⟨a.1, hah⟩))
      simp only [hah, ↓reduceDIte, emb]
    have hQb : Q b = P' (σ.symm ⟨b.1, hbh⟩) := by
      change P (if hi : b.1 < h then _ else _) = P (emb (σ.symm ⟨b.1, hbh⟩))
      simp only [hbh, ↓reduceDIte, emb]
    have hQc : Q c = P' (σ.symm ⟨c.1, hch⟩) := by
      change P (if hi : c.1 < h then _ else _) = P (emb (σ.symm ⟨c.1, hch⟩))
      simp only [hch, ↓reduceDIte, emb]
    rw [hQa, hQb, hQc]
    exact hσccw ⟨a.1, hah⟩ ⟨b.1, hbh⟩ ⟨c.1, hch⟩ hab hbc
  let ctr : Fin n := ⟨h, by omega⟩
  have hQrange_hull : convexHull ℝ (Set.range Q) =
      convexHull ℝ (Q '' {i : Fin n | i.1 < h}) := by
    have h1 : Set.range Q = Set.range P := by
      rw [Set.range_comp, ψ.symm.range_eq_univ, Set.image_univ]
    have h2 : Q '' {i : Fin n | i.1 < h} = Set.range P' := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨σ.symm ⟨i.1, hi⟩, ?_⟩
        change P (emb (σ.symm ⟨i.1, hi⟩)) = P (if h' : i.1 < h then _ else _)
        simp only [hi, ↓reduceDIte, emb]
      · rintro ⟨j, rfl⟩
        refine ⟨⟨(σ j).1, by have := (σ j).isLt; omega⟩, (σ j).isLt, ?_⟩
        change P (if h' : (σ j).1 < h then _ else _) = P (emb j)
        simp only [(σ j).isLt, ↓reduceDIte, emb, Fin.eta, Equiv.symm_apply_apply]
    rw [h1, h2, hrange_hull]
  -- Boundary edge orientation: every hull point and the center lie on the + side of (j, (j+1)%h)
  have hbdry_hull : ∀ j k : Fin n, j.1 < h → k.1 < h →
      let j' : Fin n := ⟨(j.1 + 1) % h, by have := Nat.mod_lt (j.1 + 1) (by omega : 0 < h); omega⟩
      k ≠ j → k ≠ j' → 0 < orient (Q j) (Q j') (Q k) := by
    intro j k hj hk j' hkj hkj'
    by_cases hjlt : j.1 + 1 < h
    · have hj'val : j'.1 = j.1 + 1 := Nat.mod_eq_of_lt hjlt
      have hkne1 : k.1 ≠ j.1 := fun h0 => hkj (Fin.ext h0)
      have hkne2 : k.1 ≠ j.1 + 1 := fun h0 => hkj' (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hkne1 with hlt | hgt
      · rw [orient_cycle]
        exact hQccw k j j' hlt (by omega) (by omega)
      · exact hQccw j j' k (by omega) (by omega) hk
    · have hjlast : j.1 = h - 1 := by omega
      have hj'0 : j'.1 = 0 := by simp [j', hjlast, show h - 1 + 1 = h by omega]
      have hk0 : 0 < k.1 := by
        have : k.1 ≠ 0 := fun h0 => hkj' (Fin.ext (by omega))
        omega
      have hklt : k.1 < j.1 := by
        have : k.1 ≠ j.1 := fun h0 => hkj (Fin.ext h0)
        omega
      rw [orient_cycle2]
      exact hQccw j' k j (by omega) hklt hj
  have hbdry_ctr : ∀ j : Fin n, j.1 < h →
      let j' : Fin n := ⟨(j.1 + 1) % h, by have := Nat.mod_lt (j.1 + 1) (by omega : 0 < h); omega⟩
      0 < orient (Q j) (Q j') (Q ctr) := by
    intro j hj j'
    have hge : 0 ≤ orient (Q j) (Q j') (Q ctr) := by
      have hmem : Q ctr ∈ convexHull ℝ (Q '' {i : Fin n | i.1 < h}) := by
        rw [← hQrange_hull]; exact subset_convexHull ℝ _ ⟨ctr, rfl⟩
      refine orient_nonneg_on_convexHull ?_ hmem
      rintro _ ⟨k, hk, rfl⟩
      by_cases hkj : k = j
      · rw [hkj, orient_self_left]
      by_cases hkj' : k = j'
      · rw [hkj', orient_self_right]
      exact (hbdry_hull j k hj hk hkj hkj').le
    have hjj' : j ≠ j' := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [j'] at hv
      by_cases hjlt : j.1 + 1 < h
      · rw [Nat.mod_eq_of_lt hjlt] at hv; omega
      · rw [show j.1 + 1 = h by omega, Nat.mod_self] at hv; omega
    have hne1 : j ≠ ctr := fun h0 => by have := congrArg Fin.val h0; simp [ctr] at this; omega
    have hne2 : j' ≠ ctr := fun h0 => by
      have := congrArg Fin.val h0; simp [j', ctr] at this
      have := Nat.mod_lt (j.1 + 1) (by omega : 0 < h); omega
    exact lt_of_le_of_ne hge (orient_ne_zero_of_gp hQgp hjj' hne2 hne1).symm
  -- Helper: cyclic order on hull vertices via Fin h
  let mkH : ℕ → Fin n := fun t => ⟨t % h, by have := Nat.mod_lt t (by omega : 0 < h); omega⟩
  -- Key spoke-crossing lemma along an arc of hull vertices
  have hchord_cross : ∀ (a b : Fin n), a.1 < h → b.1 < h → a ≠ b →
      (a.1 + 1) % h ≠ b.1 → (b.1 + 1) % h ≠ a.1 →
      ∃ k : Fin n, k.1 < h ∧ k ≠ a ∧ k ≠ b ∧
        orient (Q a) (Q b) (Q ctr) * orient (Q a) (Q b) (Q k) < 0 ∧
        orient (Q ctr) (Q k) (Q a) * orient (Q ctr) (Q k) (Q b) < 0 := by
    -- Prove a general directional lemma: if orient a b ctr < 0, pick k = (b + 1) % h
    have hdir : ∀ (a b : Fin n), a.1 < h → b.1 < h → a ≠ b →
        (a.1 + 1) % h ≠ b.1 → (b.1 + 1) % h ≠ a.1 →
        orient (Q a) (Q b) (Q ctr) < 0 →
        let k : Fin n := mkH (b.1 + 1)
        k.1 < h ∧ k ≠ a ∧ k ≠ b ∧
          orient (Q a) (Q b) (Q ctr) * orient (Q a) (Q b) (Q k) < 0 ∧
          orient (Q ctr) (Q k) (Q a) * orient (Q ctr) (Q k) (Q b) < 0 := by
      intro a b ha hb hab hstep1 hstep2 hctr_neg k
      have hkh : k.1 < h := Nat.mod_lt (b.1 + 1) (by omega)
      have hka : k ≠ a := fun h0 => hstep2 (congrArg Fin.val h0)
      have hkb : k ≠ b := by
        intro h0
        have hv := congrArg Fin.val h0
        dsimp [k, mkH] at hv
        by_cases hlt : b.1 + 1 < h
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show b.1 + 1 = h by omega, Nat.mod_self] at hv; omega
      -- Arc from b to a in CCW order: m = (a + h - b) % h satisfies 2 <= m <= h - 2
      set m : ℕ := (a.1 + h - b.1) % h
      have hm_ge2 : 2 ≤ m := by
        have h1 : m ≠ 0 := by
          intro hm0
          have hdiv : h ∣ (a.1 + h - b.1) := Nat.dvd_of_mod_eq_zero hm0
          rcases hdiv with ⟨q, hq⟩
          have : a.1 = b.1 := by
            rcases q with _ | _ | q
            · omega
            · omega
            · have : h * (q + 1 + 1) = h * q + 2 * h := by ring
              omega
          exact hab (Fin.ext this)
        have h2 : m ≠ 1 := by
          intro hm1
          dsimp only [m] at hm1
          have hba : (b.1 + 1) % h = a.1 := by
            by_cases hle : b.1 ≤ a.1
            · have hsub : a.1 + h - b.1 = (a.1 - b.1) + h := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm1
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have hlt : a.1 + h - b.1 < h := by omega
              rw [Nat.mod_eq_of_lt hlt] at hm1
              have : b.1 + 1 = h + a.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
          exact hstep2 hba
        omega
      have hm_lt : m < h := Nat.mod_lt _ (by omega)
      have hmk_m : mkH (b.1 + m) = a := by
        apply Fin.ext
        dsimp [mkH, m]
        by_cases hle : b.1 ≤ a.1
        · have h1 : (a.1 + h - b.1) % h = a.1 - b.1 := by
            rw [show a.1 + h - b.1 = (a.1 - b.1) + h by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show b.1 + (a.1 - b.1) = a.1 by omega, Nat.mod_eq_of_lt ha]
        · have h1 : (a.1 + h - b.1) % h = a.1 + h - b.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show b.1 + (a.1 + h - b.1) = a.1 + h by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt ha]
      -- For every r in 1..m-1, mkH (b + r) is strictly on the + side of (a, b)
      have harc_pos : ∀ r : ℕ, 1 ≤ r → r < m → 0 < orient (Q a) (Q b) (Q (mkH (b.1 + r))) := by
        intro r hr1 hrm
        set x := mkH (b.1 + r)
        have hxh : x.1 < h := Nat.mod_lt _ (by omega)
        by_cases hlt : a.1 < b.1
        · -- m = a + h - b, so b + r != a, b; either b < b + r < h (so a < b < x) or b + r >= h (so x < a < b)
          have hm_eq : m = a.1 + h - b.1 := by
            simp only [m]; exact Nat.mod_eq_of_lt (by omega)
          by_cases hwrap : b.1 + r < h
          · have hx_eq : x.1 = b.1 + r := Nat.mod_eq_of_lt hwrap
            exact hQccw a b x hlt (by omega) hxh
          · have hx_eq : x.1 = b.1 + r - h := by
              have htmp : b.1 + r - h < h := by omega
              calc x.1 = (b.1 + r) % h := rfl
                _ = ((b.1 + r - h) + h) % h := by congr 1; omega
                _ = b.1 + r - h := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt htmp]
            rw [orient_cycle]
            exact hQccw x a b (by omega) hlt hb
        · -- b < a, so m = a - b, b < b + r < a < h, so b < x < a -> orient a b x = orient b x a > 0!
          have hba : b.1 < a.1 := lt_of_le_of_ne (by omega) (fun h0 => hab (Fin.ext h0.symm))
          have hm_eq : m = a.1 - b.1 := by
            simp only [m]
            rw [show a.1 + h - b.1 = (a.1 - b.1) + h by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have hx_eq : x.1 = b.1 + r := Nat.mod_eq_of_lt (by omega)
          rw [orient_cycle2]
          exact hQccw b x a (by omega) (by omega) ha
      -- Backward induction from r = m - 1 down to r = 1: orient ctr (mkH (b + r)) a > 0!
      have hsa_pos : ∀ r : ℕ, 1 ≤ r → r < m → 0 < orient (Q ctr) (Q (mkH (b.1 + r))) (Q a) := by
        intro r hr1 hrm
        have hstep_back : ∀ d : ℕ, d ≤ m - 2 →
            0 < orient (Q ctr) (Q (mkH (b.1 + (m - 1 - d)))) (Q a) := by
          intro d hd
          induction d with
          | zero =>
            have hnext : (⟨((mkH (b.1 + (m - 1))).1 + 1) % h,
                by have := Nat.mod_lt ((mkH (b.1 + (m - 1))).1 + 1) (by omega : 0 < h); omega⟩ :
                Fin n) = a := by
              apply Fin.ext
              change ((mkH (b.1 + (m - 1))).1 + 1) % h = a.1
              rw [← congrArg Fin.val hmk_m]
              dsimp [mkH]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            have hb1 := hbdry_ctr (mkH (b.1 + (m - 1))) (Nat.mod_lt _ (by omega))
            dsimp only at hb1
            rw [hnext] at hb1
            rw [orient_cycle2]
            exact hb1
          | succ d ih =>
            have hprev := ih (by omega)
            set u := mkH (b.1 + (m - 1 - (d + 1)))
            set v := mkH (b.1 + (m - 1 - d))
            have huh : u.1 < h := Nat.mod_lt _ (by omega)
            have hvh : v.1 < h := Nat.mod_lt _ (by omega)
            have hv_next : (⟨(u.1 + 1) % h,
                by have := Nat.mod_lt (u.1 + 1) (by omega : 0 < h); omega⟩ : Fin n) = v := by
              apply Fin.ext
              dsimp [u, v, mkH]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            have hctr_uv : 0 < orient (Q u) (Q v) (Q ctr) := by
              have h0 := hbdry_ctr u huh
              dsimp only at h0
              rwa [hv_next] at h0
            have hu_ne_ctr : u ≠ ctr := fun h0 => by
              have := congrArg Fin.val h0; simp [ctr] at this; omega
            have ha_ne_ctr : a ≠ ctr := fun h0 => by
              have := congrArg Fin.val h0; simp [ctr] at this; omega
            have hu_ne_a : u ≠ a := by
              intro h0
              have := harc_pos (m - 1 - (d + 1)) (by omega) (by omega)
              rw [show mkH (b.1 + (m - 1 - (d + 1))) = u from rfl, h0, orient_self_left] at this
              linarith
            have hv_ne_a : v ≠ a := by
              intro h0
              have := harc_pos (m - 1 - d) (by omega) (by omega)
              rw [show mkH (b.1 + (m - 1 - d)) = v from rfl, h0, orient_self_left] at this
              linarith
            have hu_ne_v : u ≠ v := by
              intro h0
              have hv0 := congrArg Fin.val h0
              have := congrArg Fin.val hv_next
              dsimp at this
              rw [← hv0] at this
              by_cases hlt : u.1 + 1 < h
              · rw [Nat.mod_eq_of_lt hlt] at this; omega
              · rw [show u.1 + 1 = h by omega, Nat.mod_self] at this; omega
            have hauv : 0 < orient (Q a) (Q u) (Q v) := by
              rw [← orient_cycle]
              have h0 := hbdry_hull u a huh ha hu_ne_a.symm (by rw [hv_next]; exact hv_ne_a.symm)
              rwa [hv_next] at h0
            rcases lt_or_gt_of_ne (orient_ne_zero_of_gp hQgp hu_ne_ctr.symm hu_ne_a ha_ne_ctr.symm)
              with hneg | hpos
            · exfalso
              have hmem : Q ctr ∈ convexHull ℝ ({Q a, Q u, Q v} : Set (ℝ × ℝ)) :=
                mem_convexHull_triangle_of_orient_pos hauv
                  hctr_uv.le
                  (by rw [orient_cycle]; exact hprev.le)
                  (by
                    have heq : orient (Q a) (Q u) (Q ctr) = -orient (Q ctr) (Q u) (Q a) := by
                      unfold orient; ring
                    linarith)
              have hge : 0 ≤ orient (Q a) (Q b) (Q ctr) := by
                refine orient_nonneg_on_convexHull ?_ hmem
                rintro _ (rfl | rfl | rfl)
                · rw [orient_self_left]
                · exact (harc_pos (m - 1 - (d + 1)) (by omega) (by omega)).le
                · exact (harc_pos (m - 1 - d) (by omega) (by omega)).le
              linarith
            · exact hpos
        have hr_eq : m - 1 - (m - 1 - r) = r := by omega
        have h0 := hstep_back (m - 1 - r) (by omega)
        rwa [hr_eq] at h0
      have hk_ab_pos : 0 < orient (Q a) (Q b) (Q k) := harc_pos 1 le_rfl (by omega)
      have hk_a_pos : 0 < orient (Q ctr) (Q k) (Q a) := hsa_pos 1 le_rfl (by omega)
      have hk_b_neg : orient (Q ctr) (Q k) (Q b) < 0 := by
        have h0 := hbdry_ctr b hb
        dsimp only at h0
        have hk_eq : (⟨(b.1 + 1) % h, by have := Nat.mod_lt (b.1 + 1) (by omega : 0 < h); omega⟩ :
            Fin n) = k := rfl
        rw [hk_eq] at h0
        have heq : orient (Q ctr) (Q k) (Q b) = -orient (Q b) (Q k) (Q ctr) := by
          unfold orient; ring
        linarith
      exact ⟨hkh, hka, hkb, by nlinarith, by nlinarith⟩
    intro a b ha hb hab hstep1 hstep2
    have ha_ne_ctr : a ≠ ctr := fun h0 => by have := congrArg Fin.val h0; simp [ctr] at this; omega
    have hb_ne_ctr : b ≠ ctr := fun h0 => by have := congrArg Fin.val h0; simp [ctr] at this; omega
    rcases lt_or_gt_of_ne (orient_ne_zero_of_gp hQgp hab hb_ne_ctr ha_ne_ctr) with hneg | hpos
    · exact ⟨mkH (b.1 + 1), hdir a b ha hb hab hstep1 hstep2 hneg⟩
    · have hneg' : orient (Q b) (Q a) (Q ctr) < 0 := by
        rw [orient_cycle, orient_swap23, orient_cycle2]; linarith
      obtain ⟨hkh, hkb, hka, h1, h2⟩ := hdir b a hb ha hab.symm hstep2 hstep1 hneg'
      refine ⟨mkH (a.1 + 1), hkh, hka, hkb, ?_, ?_⟩
      · have e1 : orient (Q a) (Q b) (Q ctr) = -orient (Q b) (Q a) (Q ctr) := by
          unfold orient; ring
        have e2 : orient (Q a) (Q b) (Q (mkH (a.1 + 1))) =
            -orient (Q b) (Q a) (Q (mkH (a.1 + 1))) := by
          unfold orient; ring
        rw [e1, e2]; linarith
      · linarith
  let G0 : SimpleGraph (Fin n) := wheelGraph n
  refine ⟨G0.comap ψ, ψ, ?_, hψ_hull, ?_⟩
  · rw [isTriangulation_comap ψ]
    refine ⟨⟨hQgp.1, ?_, ?_⟩, ?_⟩
    · intro u v w huv hwu hwv
      exact not_mem_segment_of_orient_ne_zero
        (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv) hwv.symm hwu.symm)
    · intro u v x y huv hxy hne
      by_cases hux : u = x
      · subst hux
        have hvy : v ≠ y := fun h => hne (by rw [h])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv) hvy
          (G0.ne_of_adj hxy))
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inl rfl, Or.inl rfl⟩)
      by_cases huy : u = y
      · subst huy
        have hvx : v ≠ x := fun h => hne (by rw [h, Sym2.eq_swap])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv) hvx
          (G0.ne_of_adj hxy.symm))
        rw [segment_symm (𝕜 := ℝ) (x := Q x) (y := Q u)]
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inl rfl, Or.inr rfl⟩)
      by_cases hvx : v = x
      · subst hvx
        have huy' : u ≠ y := fun h => hne (by rw [h, Sym2.eq_swap])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv.symm) huy'
          (G0.ne_of_adj hxy))
        rw [segment_symm (𝕜 := ℝ) (x := Q u) (y := Q v)]
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inr rfl, Or.inl rfl⟩)
      by_cases hvy : v = y
      · subst hvy
        have hux' : u ≠ x := fun h => hne (by rw [h])
        have hsub := segment_inter_shared (orient_ne_zero_of_gp hQgp (G0.ne_of_adj huv.symm) hux'
          (G0.ne_of_adj hxy.symm))
        rw [segment_symm (𝕜 := ℝ) (x := Q u) (y := Q v), segment_symm (𝕜 := ℝ) (x := Q x) (y := Q v)]
        exact hsub.trans (Set.singleton_subset_iff.mpr ⟨Or.inr rfl, Or.inr rfl⟩)
      -- Disjoint edges: at least one is a boundary edge (j, (j+1)%h), so both endpoints of the other edge lie on the + side!
      have hdisj_bdry : ∀ j j' p q : Fin n, j.1 < h →
          j' = ⟨(j.1 + 1) % h, by have := Nat.mod_lt (j.1 + 1) (by omega : 0 < h); omega⟩ →
          p ≠ j → p ≠ j' → q ≠ j → q ≠ j' →
          segment ℝ (Q j) (Q j') ∩ segment ℝ (Q p) (Q q) = ∅ := by
        intro j j' p q hj hj' hpj hpj' hqj hqj'
        subst hj'
        have hpos : ∀ w : Fin n, w ≠ j →
            w ≠ ⟨(j.1 + 1) % h, by have := Nat.mod_lt (j.1 + 1) (by omega : 0 < h); omega⟩ →
            0 < orient (Q j) (Q ⟨(j.1 + 1) % h,
              by have := Nat.mod_lt (j.1 + 1) (by omega : 0 < h); omega⟩) (Q w) := by
          intro w hw1 hw2
          by_cases hwh : w.1 < h
          · exact hbdry_hull j w hj hwh hw1 hw2
          · have hwc : w = ctr := Fin.ext (by dsimp [ctr]; omega)
            rw [hwc]; exact hbdry_ctr j hj
        exact segment_disjoint_of_same_side_pos (hpos p hpj hpj') (hpos q hqj hqj')
      have hemp : segment ℝ (Q u) (Q v) ∩ segment ℝ (Q x) (Q y) = ∅ := by
        rcases huv.2 with ⟨hu, _⟩ | ⟨hv, _⟩ | ⟨hu, hv, huv1 | hvu1⟩
        · rcases hxy.2 with ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hx, hy, hxy1 | hyx1⟩
          · exact absurd (Fin.ext (hu.trans hx.symm)) hux
          · exact absurd (Fin.ext (hu.trans hy.symm)) huy
          · rw [Set.inter_comm]
            exact hdisj_bdry x y u v hx (Fin.ext hxy1.symm) hux huy hvx hvy
          · rw [Set.inter_comm, segment_symm (𝕜 := ℝ) (x := Q x) (y := Q y)]
            exact hdisj_bdry y x u v hy (Fin.ext hyx1.symm) huy hux hvy hvx
        · rcases hxy.2 with ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hx, hy, hxy1 | hyx1⟩
          · exact absurd (Fin.ext (hv.trans hx.symm)) hvx
          · exact absurd (Fin.ext (hv.trans hy.symm)) hvy
          · rw [Set.inter_comm]
            exact hdisj_bdry x y u v hx (Fin.ext hxy1.symm) hux huy hvx hvy
          · rw [Set.inter_comm, segment_symm (𝕜 := ℝ) (x := Q x) (y := Q y)]
            exact hdisj_bdry y x u v hy (Fin.ext hyx1.symm) huy hux hvy hvx
        · exact hdisj_bdry u v x y hu (Fin.ext huv1.symm) (Ne.symm hux) (Ne.symm hvx) (Ne.symm huy) (Ne.symm hvy)
        · rw [segment_symm (𝕜 := ℝ) (x := Q u) (y := Q v)]
          exact hdisj_bdry v u x y hv (Fin.ext hvu1.symm) (Ne.symm hvx) (Ne.symm hux) (Ne.symm hvy) (Ne.symm huy)
      rw [hemp]; exact Set.empty_subset _
    · -- Maximality of wheelGraph
      intro u v huv hnadj hdraw
      have hu : u.1 < h := by
        by_contra h0
        have hu' : u.1 = h := by omega
        have hv' : v.1 < h := by
          have : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
          omega
        exact hnadj ⟨huv, Or.inl ⟨hu', hv'⟩⟩
      have hv : v.1 < h := by
        by_contra h0
        have hv' : v.1 = h := by omega
        exact hnadj ⟨huv, Or.inr (Or.inl ⟨hv', hu⟩)⟩
      have hs1 : (u.1 + 1) % h ≠ v.1 := fun e => hnadj ⟨huv, Or.inr (Or.inr ⟨hu, hv, Or.inl e⟩)⟩
      have hs2 : (v.1 + 1) % h ≠ u.1 := fun e => hnadj ⟨huv, Or.inr (Or.inr ⟨hu, hv, Or.inr e⟩)⟩
      obtain ⟨k, hkh, hku, hkv, h1, h2⟩ := hchord_cross u v hu hv huv hs1 hs2
      have hck : G0.Adj ctr k :=
        ⟨fun e => by have := congrArg Fin.val e; simp [ctr] at this; omega, Or.inl ⟨rfl, hkh⟩⟩
      have huc : u ≠ ctr := fun h0 => by have := congrArg Fin.val h0; simp [ctr] at this; omega
      have hvc : v ≠ ctr := fun h0 => by have := congrArg Fin.val h0; simp [ctr] at this; omega
      have h1' : orient (Q ctr) (Q k) (Q u) * orient (Q ctr) (Q k) (Q v) < 0 := h2
      have h2' : orient (Q u) (Q v) (Q ctr) * orient (Q u) (Q v) (Q k) < 0 := h1
      exact planeDrawing_add_crossing hck huc hku.symm hvc hkv.symm h1' h2' hdraw
  · -- Face characterization of wheelGraph
    intro a b c
    rw [face_comap ψ]
    exact wheel_face_iff hn hQgp hQOH hQrange_hull (ψ a) (ψ b) (ψ c)

theorem OMA.solution : OMA.R_e_topp38_compatible_tri_R1.H1 :=
  ⟨fan_part, wheel_part⟩

end
