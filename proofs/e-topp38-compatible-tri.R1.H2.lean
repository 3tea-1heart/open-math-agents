import OMAReductions.R_e_topp38_compatible_tri_R1

/-!
# Proof of e-topp38-compatible-tri.R1.H2 (AAHK 2003: k in {2, 3} interior points)

We prove that any two normalized general-position planar n-point sets P, Q with
hull indices {0, ..., h - 1}, 3 <= h, and k = n - h in {2, 3} admit compatible
triangulations.

Proof architecture:
1. 2D orientation algebra, reflection/permutation invariance, and CCW convex hull
   ordering without trigonometry (lex-minimal hull vertex + slope order).
2. Unified planar simplicial-complex verification engine via exact horizontal
   ray-winding numbers (cross): any list T of positively oriented triangles whose
   directed edges cancel to the CCW convex hull boundary automatically induces
   IsTriangulation P G with exact Face characterization.
3. Case k = 2: one universal triangulation K2(h) (wheel from p with one wheel
   triangle subdivided around q).
4. Case k = 3: three explicit templates {A_h, B_h, C_h} on h hull + 3 interior
   vertices; we prove constructively via the 6-block cyclic sign decomposition
   around the inner triangle that every (h, 3) point set realizes at least two
   of {A_h, B_h, C_h}, so any two sets P, Q share a common template by pigeonhole.
-/

namespace OMA.P_e_topp38_compatible_tri_R1_H2

open OMA.S_e_topp38_compatible_tri

/-! ### Part 1: 2D Orientation Algebra, Reflection, and Permutation Invariance -/

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma orient_cycle (a b c : ℝ × ℝ) : orient a b c = orient b c a := by
  unfold orient; ring

private lemma orient_swap (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by
  unfold orient; ring

private lemma orient_swap12 (a b c : ℝ × ℝ) : orient b a c = -orient a b c := by
  unfold orient; ring

private lemma orient_self_left (a b : ℝ × ℝ) : orient a a b = 0 := by
  unfold orient; ring

private lemma orient_self_right (a b : ℝ × ℝ) : orient a b b = 0 := by
  unfold orient; ring

private lemma orient_self_outer (a b : ℝ × ℝ) : orient a b a = 0 := by
  unfold orient; ring

private lemma orient_add_smul (a b x y : ℝ × ℝ) (s t : ℝ) (hst : s + t = 1) :
    orient a b (s • x + t • y) = s * orient a b x + t * orient a b y := by
  unfold orient
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hs : s = 1 - t := by linarith
  rw [hs]; ring

private lemma orient_sum_eq (a b c x : ℝ × ℝ) :
    orient a b x + orient b c x + orient c a x = orient a b c := by
  unfold orient; ring

private lemma orient_bary_fst (a b c x : ℝ × ℝ) :
    orient a b c * x.1 = orient b c x * a.1 + orient c a x * b.1 + orient a b x * c.1 := by
  unfold orient; ring

private lemma orient_bary_snd (a b c x : ℝ × ℝ) :
    orient a b c * x.2 = orient b c x * a.2 + orient c a x * b.2 + orient a b x * c.2 := by
  unfold orient; ring

private lemma orient_snd_rel (a b c x : ℝ × ℝ) :
    (a.2 - x.2) * orient b c x + (b.2 - x.2) * orient c a x + (c.2 - x.2) * orient a b x = 0 := by
  unfold orient; ring

private lemma orient_plucker (p q r u w : ℝ × ℝ) :
    orient p q r * orient q w u =
      orient q p u * orient q r w - orient q p w * orient q r u := by
  unfold orient; ring

private lemma orient_ne_zero_of_not_collinear {a b c : ℝ × ℝ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) : orient a b c ≠ 0 := by
  intro h0
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hab : b = a
  · refine ⟨a, c - a, fun x hx => ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hab]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨a, b - a, fun x hx => ?_⟩
    rcases hx with hxa | hxb | hxc
    · rw [hxa]; exact ⟨0, by simp⟩
    · rw [hxb]; exact ⟨1, by simp⟩
    · rw [hxc]
      unfold orient at h0
      by_cases hx1 : b.1 - a.1 ≠ 0
      · refine ⟨(c.1 - a.1) / (b.1 - a.1), ?_⟩
        rw [vadd_eq_add]
        ext
        · change c.1 = ((c.1 - a.1) / (b.1 - a.1)) * (b.1 - a.1) + a.1
          rw [div_mul_cancel₀ _ hx1]; ring
        · change c.2 = ((c.1 - a.1) / (b.1 - a.1)) * (b.2 - a.2) + a.2
          have hdiv : c.2 - a.2 = ((c.1 - a.1) / (b.1 - a.1)) * (b.2 - a.2) := by
            rw [div_mul_eq_mul_div, eq_div_iff hx1]; linarith
          linarith
      · push Not at hx1
        have hy1 : b.2 - a.2 ≠ 0 := by
          intro hy
          apply hab
          ext <;> linarith
        refine ⟨(c.2 - a.2) / (b.2 - a.2), ?_⟩
        rw [vadd_eq_add]
        ext
        · change c.1 = ((c.2 - a.2) / (b.2 - a.2)) * (b.1 - a.1) + a.1
          have hc1 : c.1 - a.1 = 0 := by
            have hprod : (b.2 - a.2) * (c.1 - a.1) = 0 := by rw [hx1] at h0; linarith
            exact (mul_eq_zero.mp hprod).resolve_left hy1
          rw [hx1]; linarith
        · change c.2 = ((c.2 - a.2) / (b.2 - a.2)) * (b.2 - a.2) + a.2
          rw [div_mul_cancel₀ _ hy1]; ring

private lemma orient_ne_zero_gp {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : GeneralPosition P)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orient (P i) (P j) (P k) ≠ 0 :=
  orient_ne_zero_of_not_collinear (hP.2 i j k hij hjk hik)

private lemma orient_convexHull_nonneg {a b : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, 0 ≤ orient a b p) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    0 ≤ orient a b x := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ orient a b p} := by
    intro u hu v hv s t hs ht hst
    change 0 ≤ orient a b u at hu
    change 0 ≤ orient a b v at hv
    show 0 ≤ orient a b (s • u + t • v)
    rw [orient_add_smul a b u v s t hst]
    linarith [mul_nonneg hs hu, mul_nonneg ht hv]
  exact convexHull_min hS hconv hx

private lemma orient_convexHull_nonpos {a b : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, orient a b p ≤ 0) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    orient a b x ≤ 0 := by
  have hconv : Convex ℝ {p : ℝ × ℝ | orient a b p ≤ 0} := by
    intro u hu v hv s t hs ht hst
    change orient a b u ≤ 0 at hu
    change orient a b v ≤ 0 at hv
    show orient a b (s • u + t • v) ≤ 0
    rw [orient_add_smul a b u v s t hst]
    linarith [mul_nonpos_of_nonneg_of_nonpos hs hu, mul_nonpos_of_nonneg_of_nonpos ht hv]
  exact convexHull_min hS hconv hx

private lemma orient_convexHull_pos {a b : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, 0 < orient a b p) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    0 < orient a b x := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 < orient a b p} := by
    intro u hu v hv s t hs ht hst
    change 0 < orient a b u at hu
    change 0 < orient a b v at hv
    show 0 < orient a b (s • u + t • v)
    rw [orient_add_smul a b u v s t hst]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have ht' : t = 1 := by linarith
      rw [ht']; linarith
    · linarith [mul_pos hs' hu, mul_nonneg ht hv.le]
  exact convexHull_min hS hconv hx

private lemma orient_convexHull_neg {a b : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, orient a b p < 0) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    orient a b x < 0 := by
  have hconv : Convex ℝ {p : ℝ × ℝ | orient a b p < 0} := by
    intro u hu v hv s t hs ht hst
    change orient a b u < 0 at hu
    change orient a b v < 0 at hv
    show orient a b (s • u + t • v) < 0
    rw [orient_add_smul a b u v s t hst]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have ht' : t = 1 := by linarith
      rw [ht']; linarith
    · linarith [mul_neg_of_pos_of_neg hs' hu, mul_nonpos_of_nonneg_of_nonpos ht hv.le]
  exact convexHull_min hS hconv hx

private lemma mem_convexHull_tri_iff {a b c x : ℝ × ℝ} (hpos : 0 < orient a b c) :
    x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ↔
      0 ≤ orient a b x ∧ 0 ≤ orient b c x ∧ 0 ≤ orient c a x := by
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · refine orient_convexHull_nonneg ?_ hx
      rintro p (rfl | rfl | rfl)
      · rw [orient_self_outer]
      · rw [orient_self_right]
      · exact hpos.le
    · refine orient_convexHull_nonneg ?_ hx
      rintro p (rfl | rfl | rfl)
      · rw [← orient_cycle]; exact hpos.le
      · rw [orient_self_outer]
      · rw [orient_self_right]
    · refine orient_convexHull_nonneg ?_ hx
      rintro p (rfl | rfl | rfl)
      · rw [orient_self_right]
      · rw [orient_cycle]; exact hpos.le
      · rw [orient_self_outer]
  · rintro ⟨hab, hbc, hca⟩
    let D := orient a b c
    let w₁ := orient b c x / D
    let w₂ := orient c a x / D
    let w₃ := orient a b x / D
    have hw₁ : 0 ≤ w₁ := div_nonneg hbc hpos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg hca hpos.le
    have hw₃ : 0 ≤ w₃ := div_nonneg hab hpos.le
    have hsum : w₁ + w₂ + w₃ = 1 := by
      dsimp only [w₁, w₂, w₃, D]
      have h := orient_sum_eq a b c x
      field_simp [hpos.ne']
      linarith
    have hx_eq : x = w₁ • a + w₂ • b + w₃ • c := by
      ext
      · dsimp only [w₁, w₂, w₃, D]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have h := orient_bary_fst a b c x
        field_simp [hpos.ne']
        linarith
      · dsimp only [w₁, w₂, w₃, D]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have h := orient_bary_snd a b c x
        field_simp [hpos.ne']
        linarith
    have hconv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : w₁ + w₂ = 0
    · have hw10 : w₁ = 0 := by linarith
      have hw20 : w₂ = 0 := by linarith
      have hw31 : w₃ = 1 := by linarith
      rw [hx_eq, hw10, hw20, hw31]; simpa using hc
    · have h12pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hab_mem : (w₁ / (w₁ + w₂)) • a + (w₂ / (w₁ + w₂)) • b ∈
          convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
        refine hconv ha hb (div_nonneg hw₁ h12pos.le) (div_nonneg hw₂ h12pos.le) ?_
        field_simp [h12pos.ne']
      have hfinal := hconv hab_mem hc h12pos.le hw₃ hsum
      have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • a + (w₂ / (w₁ + w₂)) • b) + w₃ • c =
          w₁ • a + w₂ • b + w₃ • c := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [h12pos.ne']
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [h12pos.ne']
      rw [hx_eq, ← heq]
      exact hfinal

private lemma not_onHull_of_strict_tri {n : ℕ} {P : Fin n → ℝ × ℝ} {a b c x : Fin n}
    (hpos : 0 < orient (P a) (P b) (P c))
    (hab : 0 < orient (P a) (P b) (P x))
    (hbc : 0 < orient (P b) (P c) (P x))
    (hca : 0 < orient (P c) (P a) (P x)) :
    ¬ OnHull P x := by
  intro hx_hull
  let D := orient (P a) (P b) (P c)
  let w₁ := orient (P b) (P c) (P x) / D
  let w₂ := orient (P c) (P a) (P x) / D
  let w₃ := orient (P a) (P b) (P x) / D
  have hw₁ : 0 < w₁ := div_pos hbc hpos
  have hw₂ : 0 < w₂ := div_pos hca hpos
  have hw₃ : 0 < w₃ := div_pos hab hpos
  have hsum : w₁ + w₂ + w₃ = 1 := by
    dsimp only [w₁, w₂, w₃, D]
    have h := orient_sum_eq (P a) (P b) (P c) (P x)
    field_simp [hpos.ne']; linarith
  let m : ℝ × ℝ := (w₂ / (w₂ + w₃)) • P b + (w₃ / (w₂ + w₃)) • P c
  have h23pos : 0 < w₂ + w₃ := by linarith
  have hm_mem : m ∈ convexHull ℝ (Set.range P) := by
    refine convex_convexHull ℝ (Set.range P) (subset_convexHull ℝ _ ⟨b, rfl⟩)
      (subset_convexHull ℝ _ ⟨c, rfl⟩) (div_nonneg hw₂.le h23pos.le) (div_nonneg hw₃.le h23pos.le) ?_
    field_simp [h23pos.ne']
  have ha_mem : P a ∈ convexHull ℝ (Set.range P) := subset_convexHull ℝ _ ⟨a, rfl⟩
  have hx_open : P x ∈ openSegment ℝ (P a) m := by
    refine ⟨w₁, w₂ + w₃, hw₁, h23pos, by linarith, ?_⟩
    ext
    · dsimp only [m, w₁, w₂, w₃, D]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have h := orient_bary_fst (P a) (P b) (P c) (P x)
      field_simp [hpos.ne', h23pos.ne']
      linarith
    · dsimp only [m, w₁, w₂, w₃, D]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h := orient_bary_snd (P a) (P b) (P c) (P x)
      field_simp [hpos.ne', h23pos.ne']
      linarith
  have hm_bc : orient (P b) (P c) m = 0 := by
    dsimp only [m]
    rw [orient_add_smul _ _ (P b) (P c) (w₂ / (w₂ + w₃)) (w₃ / (w₂ + w₃))
      (by rw [← add_div, div_self h23pos.ne']), orient_self_outer, orient_self_right]
    ring
  have hxeq := hx_hull.2 ha_mem hm_mem hx_open
  rw [hxeq] at hab; rw [orient_self_outer] at hab; exact lt_irrefl 0 hab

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

/-! #### Reflection across the x-axis and permutation invariance -/

private def reflectLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    ext
    · rfl
    · change -(p.2 + q.2) = -p.2 + -q.2; ring
  map_smul' r p := by ext <;> simp

private lemma orient_reflect (a b c : ℝ × ℝ) :
    orient (reflectLin a) (reflectLin b) (reflectLin c) = -orient a b c := by
  unfold orient reflectLin
  dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma reflect_segment (a b : ℝ × ℝ) :
    segment ℝ (reflectLin a) (reflectLin b) = reflectLin '' segment ℝ a b := by
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
    simp [map_add, map_smul]
  · rintro ⟨y, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    simp [map_add, map_smul]

private lemma reflect_convexHull (S : Set (ℝ × ℝ)) :
    convexHull ℝ (reflectLin '' S) = reflectLin '' convexHull ℝ S :=
  (reflectLin.toAffineEquiv.toAffineMap.image_convexHull S).symm

private lemma generalPosition_reflect {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : GeneralPosition P) :
    GeneralPosition (reflectLin ∘ P) := by
  refine ⟨reflectLin.injective.comp hP.1, fun i j k hij hjk hik hcol => ?_⟩
  apply hP.2 i j k hij hjk hik
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p₀, v, hv⟩ := hcol
  refine ⟨reflectLin.symm p₀, reflectLin.symm v, fun x hx => ?_⟩
  have hx' : reflectLin x ∈ ({reflectLin (P i), reflectLin (P j), reflectLin (P k)} : Set (ℝ × ℝ)) := by
    rcases hx with rfl | rfl | rfl <;> simp
  obtain ⟨r, hr⟩ := hv (reflectLin x) hx'
  refine ⟨r, ?_⟩
  have := congrArg reflectLin.symm hr
  simpa [vadd_eq_add, map_add, map_smul] using this

private lemma onHull_reflect {n : ℕ} (P : Fin n → ℝ × ℝ) (i : Fin n) :
    OnHull (reflectLin ∘ P) i ↔ OnHull P i := by
  have hrange : Set.range (reflectLin ∘ P) = reflectLin '' Set.range P := Set.range_comp _ _
  have hch : convexHull ℝ (Set.range (reflectLin ∘ P)) =
      reflectLin '' convexHull ℝ (Set.range P) := by
    rw [hrange, reflect_convexHull]
  have hopen : ∀ a b : ℝ × ℝ,
      openSegment ℝ (reflectLin a) (reflectLin b) = reflectLin '' openSegment ℝ a b := by
    intro a b; ext x; constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, by simp [map_add, map_smul]⟩
    · rintro ⟨y, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
      exact ⟨s, t, hs, ht, hst, by simp [map_add, map_smul]⟩
  unfold OnHull
  rw [hch, Function.comp_apply]
  constructor
  · rintro ⟨hmem, hex⟩
    refine ⟨?_, fun x hx y hy hxy => ?_⟩
    · rcases hmem with ⟨z, hz, hzeq⟩
      rwa [reflectLin.injective hzeq] at hz
    · have h1 : reflectLin x ∈ reflectLin '' convexHull ℝ (Set.range P) := ⟨x, hx, rfl⟩
      have h2 : reflectLin y ∈ reflectLin '' convexHull ℝ (Set.range P) := ⟨y, hy, rfl⟩
      have h3 : reflectLin (P i) ∈ openSegment ℝ (reflectLin x) (reflectLin y) := by
        rw [hopen]; exact ⟨P i, hxy, rfl⟩
      have heq := hex h1 h2 h3
      exact reflectLin.injective heq
  · rintro ⟨hmem, hex⟩
    refine ⟨⟨P i, hmem, rfl⟩, fun x hx y hy hxy => ?_⟩
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    rw [hopen] at hxy
    rcases hxy with ⟨z, hz, hzeq⟩
    have hz' : z = P i := reflectLin.injective hzeq
    subst hz'
    have heq := hex hx' hy' hz
    exact congrArg reflectLin heq

private lemma isPlaneDrawing_reflect {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)} :
    IsPlaneDrawing G (reflectLin ∘ P) ↔ IsPlaneDrawing G P := by
  unfold IsPlaneDrawing
  simp only [Function.comp_apply, reflect_segment]
  constructor
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨fun i j h => hinj (congrArg reflectLin h), ?_, ?_⟩
    · intro u v w huv hwu hwv hm
      exact hseg u v w huv hwu hwv ⟨P w, hm, rfl⟩
    · intro u v x y huv hxy hne z ⟨hz1, hz2⟩
      have h := hcross u v x y huv hxy hne ⟨⟨z, hz1, rfl⟩, ⟨z, hz2, rfl⟩⟩
      rcases h with ⟨h1 | h1, h2 | h2⟩
      · exact ⟨Or.inl (reflectLin.injective h1), Or.inl (reflectLin.injective h2)⟩
      · exact ⟨Or.inl (reflectLin.injective h1), Or.inr (reflectLin.injective h2)⟩
      · exact ⟨Or.inr (reflectLin.injective h1), Or.inl (reflectLin.injective h2)⟩
      · exact ⟨Or.inr (reflectLin.injective h1), Or.inr (reflectLin.injective h2)⟩
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨reflectLin.injective.comp hinj, ?_, ?_⟩
    · intro u v w huv hwu hwv ⟨z, hz, hzeq⟩
      exact hseg u v w huv hwu hwv (reflectLin.injective hzeq ▸ hz)
    · intro u v x y huv hxy hne z ⟨⟨z1, hz1, h1⟩, ⟨z2, hz2, h2⟩⟩
      have h12 : z1 = z2 := reflectLin.injective (h1.trans h2.symm)
      subst h12
      have h := hcross u v x y huv hxy hne ⟨hz1, hz2⟩
      rw [← h1]
      rcases h with ⟨ha | ha, hb | hb⟩
      · exact ⟨Or.inl (congrArg reflectLin ha), Or.inl (congrArg reflectLin hb)⟩
      · exact ⟨Or.inl (congrArg reflectLin ha), Or.inr (congrArg reflectLin hb)⟩
      · exact ⟨Or.inr (congrArg reflectLin ha), Or.inl (congrArg reflectLin hb)⟩
      · exact ⟨Or.inr (congrArg reflectLin ha), Or.inr (congrArg reflectLin hb)⟩

private lemma isTriangulation_reflect {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)} :
    IsTriangulation (reflectLin ∘ P) G ↔ IsTriangulation P G := by
  unfold IsTriangulation
  simp only [isPlaneDrawing_reflect]

private lemma face_reflect {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)} (a b c : Fin n) :
    Face (reflectLin ∘ P) G a b c ↔ Face P G a b c := by
  unfold Face
  have himg : ({reflectLin (P a), reflectLin (P b), reflectLin (P c)} : Set (ℝ × ℝ)) =
      reflectLin '' ({P a, P b, P c} : Set (ℝ × ℝ)) := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  simp only [Function.comp_apply, himg, reflect_convexHull]
  constructor
  · rintro ⟨h1, h2, h3, hemp⟩
    exact ⟨h1, h2, h3, fun i ha hb hc hm => hemp i ha hb hc ⟨P i, hm, rfl⟩⟩
  · rintro ⟨h1, h2, h3, hemp⟩
    exact ⟨h1, h2, h3, fun i ha hb hc ⟨z, hz, hzeq⟩ => hemp i ha hb hc (reflectLin.injective hzeq ▸ hz)⟩

private lemma isPlaneDrawing_comap_perm {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) :
    IsPlaneDrawing (G.comap σ) (P ∘ σ) ↔ IsPlaneDrawing G P := by
  unfold IsPlaneDrawing
  constructor
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact σ.symm.injective (hinj (show (P ∘ σ) (σ.symm i) = (P ∘ σ) (σ.symm j) by simpa using hij))
    · intro u v w huv hwu hwv
      simpa using hseg (σ.symm u) (σ.symm v) (σ.symm w) (by simpa using huv)
        (σ.symm.injective.ne hwu) (σ.symm.injective.ne hwv)
    · intro u v x y huv hxy hne
      have hne' : s(σ.symm u, σ.symm v) ≠ s(σ.symm x, σ.symm y) := fun heq =>
        hne (by simpa using congrArg (Sym2.map σ) heq)
      simpa using hcross (σ.symm u) (σ.symm v) (σ.symm x) (σ.symm y)
        (by simpa using huv) (by simpa using hxy) hne'
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨hinj.comp σ.injective, ?_, ?_⟩
    · intro u v w huv hwu hwv
      exact hseg (σ u) (σ v) (σ w) huv (σ.injective.ne hwu) (σ.injective.ne hwv)
    · intro u v x y huv hxy hne
      have hne' : s(σ u, σ v) ≠ s(σ x, σ y) := fun heq =>
        hne (by simpa using congrArg (Sym2.map σ.symm) heq)
      exact hcross (σ u) (σ v) (σ x) (σ y) huv hxy hne'

private lemma isTriangulation_comap_perm {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) :
    IsTriangulation (P ∘ σ) (G.comap σ) ↔ IsTriangulation P G := by
  unfold IsTriangulation
  rw [isPlaneDrawing_comap_perm σ]
  constructor
  · rintro ⟨hdraw, hmax⟩
    refine ⟨hdraw, fun u v huv hnadj hadd => ?_⟩
    have hcomap_eq : (G ⊔ SimpleGraph.edge u v).comap σ =
        G.comap σ ⊔ SimpleGraph.edge (σ.symm u) (σ.symm v) := by
      ext a b
      simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨by rw [← h1, Equiv.symm_apply_apply],
            by rw [← h2, Equiv.symm_apply_apply]⟩, fun h => hne (congrArg σ h)⟩
        · exact Or.inr ⟨Or.inr ⟨by rw [← h1, Equiv.symm_apply_apply],
            by rw [← h2, Equiv.symm_apply_apply]⟩, fun h => hne (congrArg σ h)⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨by simp, by simp⟩, σ.injective.ne hne⟩
        · exact Or.inr ⟨Or.inr ⟨by simp, by simp⟩, σ.injective.ne hne⟩
    have hadd' : IsPlaneDrawing (G.comap σ ⊔ SimpleGraph.edge (σ.symm u) (σ.symm v)) (P ∘ σ) := by
      rw [← hcomap_eq]; exact (isPlaneDrawing_comap_perm σ).mpr hadd
    exact hmax (σ.symm u) (σ.symm v) (σ.symm.injective.ne huv) (by simpa using hnadj) hadd'
  · rintro ⟨hdraw, hmax⟩
    refine ⟨hdraw, fun u v huv hnadj hadd => ?_⟩
    have hcomap_eq : (G ⊔ SimpleGraph.edge (σ u) (σ v)).comap σ =
        G.comap σ ⊔ SimpleGraph.edge u v := by
      ext a b
      simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨σ.injective h1, σ.injective h2⟩, fun h => hne (congrArg σ h)⟩
        · exact Or.inr ⟨Or.inr ⟨σ.injective h1, σ.injective h2⟩, fun h => hne (congrArg σ h)⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, σ.injective.ne hne⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, σ.injective.ne hne⟩
    rw [← hcomap_eq, isPlaneDrawing_comap_perm σ] at hadd
    exact hmax (σ u) (σ v) (σ.injective.ne huv) hnadj hadd

private lemma face_comap_perm {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) (a b c : Fin n) :
    Face (P ∘ σ) (G.comap σ) a b c ↔ Face P G (σ a) (σ b) (σ c) := by
  unfold Face
  simp only [SimpleGraph.comap_adj, Function.comp_apply]
  constructor
  · rintro ⟨hab, hbc, hac, hemp⟩
    refine ⟨hab, hbc, hac, fun i hia hib hic => ?_⟩
    simpa using hemp (σ.symm i) (fun h => hia (by simpa using congrArg σ h))
      (fun h => hib (by simpa using congrArg σ h))
      (fun h => hic (by simpa using congrArg σ h))
  · rintro ⟨hab, hbc, hac, hemp⟩
    exact ⟨hab, hbc, hac, fun i hia hib hic =>
      hemp (σ i) (σ.injective.ne hia) (σ.injective.ne hib) (σ.injective.ne hic)⟩

private lemma generalPosition_comp_perm {n : ℕ} {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n))
    (hP : GeneralPosition P) : GeneralPosition (P ∘ σ) :=
  ⟨hP.1.comp σ.injective, fun i j k hij hjk hik =>
    hP.2 (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)⟩

private lemma onHull_comp_perm {n : ℕ} (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    OnHull (P ∘ σ) i ↔ OnHull P (σ i) := by
  have hrange : Set.range (P ∘ σ) = Set.range P := by
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
  simp only [OnHull, Function.comp_apply, hrange]

/-! ### Part 2: CCW Convex Hull Ordering Without Trigonometry -/

private structure CCWNormalized {n h : ℕ} (P : Fin n → ℝ × ℝ) : Prop where
  hhn : h ≤ n
  gp : GeneralPosition P
  hull_iff : ∀ i : Fin n, OnHull P i ↔ i.1 < h
  hull_ccw : ∀ (i j k : Fin h), i < j → j < k →
    0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)
      (P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩)
  inner_pos : ∀ (i : Fin h) (x : Fin n), h ≤ x.1 →
    0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) hhn⟩) (P x)

private lemma exists_ccw_hull_perm {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    (P : Fin n → ℝ × ℝ) (hP : GeneralPosition P) (hhull : ∀ i : Fin n, OnHull P i ↔ i.1 < h) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, (σ i).1 < h ↔ i.1 < h) ∧
      CCWNormalized (h := h) (P ∘ σ) := by
  classical
  let H : Finset (Fin h) := Finset.univ
  have hHne : H.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let toN : Fin h → Fin n := fun i => ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩
  obtain ⟨i_xmin, _, hi_xmin⟩ := Finset.exists_min_image H (fun i => (P (toN i)).1) hHne
  let Hx : Finset (Fin h) := H.filter (fun i => (P (toN i)).1 = (P (toN i_xmin)).1)
  have hHxne : Hx.Nonempty := ⟨i_xmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨v0, hv0Hx, hv0_ymin⟩ := Finset.exists_min_image Hx (fun i => (P (toN i)).2) hHxne
  have hv0_x : (P (toN v0)).1 = (P (toN i_xmin)).1 := (Finset.mem_filter.mp hv0Hx).2
  have hv0_lex : ∀ i : Fin h, i ≠ v0 →
      (P (toN v0)).1 < (P (toN i)).1 ∨
      ((P (toN v0)).1 = (P (toN i)).1 ∧ (P (toN v0)).2 < (P (toN i)).2) := by
    intro i hi
    have hle := hi_xmin i (Finset.mem_univ i)
    rw [← hv0_x] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hiHx : i ∈ Hx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm.trans hv0_x⟩
      have hyle := hv0_ymin i hiHx
      rcases lt_or_eq_of_le hyle with hylt | hyeq
      · exact hylt
      · exfalso
        have hPeq : P (toN v0) = P (toN i) := Prod.ext heq hyeq
        exact hi (Fin.ext (congrArg Fin.val (hP.1 hPeq)).symm)
  -- Strict angular order on R = {i : Fin h // i ≠ v0}
  let R := {i : Fin h // i ≠ v0}
  have hR_trans : ∀ a b c : R,
      0 < orient (P (toN v0)) (P (toN a.1)) (P (toN b.1)) →
      0 < orient (P (toN v0)) (P (toN b.1)) (P (toN c.1)) →
      0 < orient (P (toN v0)) (P (toN a.1)) (P (toN c.1)) := by
    intro a b c hab hbc
    let ax := (P (toN a.1)).1 - (P (toN v0)).1
    let ay := (P (toN a.1)).2 - (P (toN v0)).2
    let bx := (P (toN b.1)).1 - (P (toN v0)).1
    let by_ := (P (toN b.1)).2 - (P (toN v0)).2
    let cx := (P (toN c.1)).1 - (P (toN v0)).1
    let cy := (P (toN c.1)).2 - (P (toN v0)).2
    have hax : 0 ≤ ax := by rcases hv0_lex a.1 a.2 with h | ⟨h, _⟩ <;> dsimp [ax] <;> linarith
    have hbx : 0 ≤ bx := by rcases hv0_lex b.1 b.2 with h | ⟨h, _⟩ <;> dsimp [bx] <;> linarith
    have hcx : 0 ≤ cx := by rcases hv0_lex c.1 c.2 with h | ⟨h, _⟩ <;> dsimp [cx] <;> linarith
    have h1 : 0 < ax * by_ - ay * bx := hab
    have h2 : 0 < bx * cy - by_ * cx := hbc
    have hax_pos : 0 < ax := by
      rcases eq_or_lt_of_le hax with h0 | hp
      · exfalso
        have hay_pos : 0 < ay := by
          rcases hv0_lex a.1 a.2 with h | ⟨_, h⟩ <;> dsimp [ax, ay] at h0 ⊢ <;> linarith
        rw [← h0] at h1
        linarith [mul_nonneg hay_pos.le hbx]
      · exact hp
    have hbx_pos : 0 < bx := by
      rcases eq_or_lt_of_le hbx with h0 | hp
      · exfalso
        have hby_pos : 0 < by_ := by
          rcases hv0_lex b.1 b.2 with h | ⟨_, h⟩ <;> dsimp [bx, by_] at h0 ⊢ <;> linarith
        rw [← h0] at h2
        linarith [mul_nonneg hby_pos.le hcx]
      · exact hp
    have hid : bx * (ax * cy - ay * cx) = cx * (ax * by_ - ay * bx) + ax * (bx * cy - by_ * cx) := by ring
    have hmul : 0 < bx * (ax * cy - ay * cx) := by
      rw [hid]
      have hterm1 : 0 ≤ cx * (ax * by_ - ay * bx) := mul_nonneg hcx h1.le
      have hterm2 : 0 < ax * (bx * cy - by_ * cx) := mul_pos hax_pos h2
      linarith
    have hres : 0 < ax * cy - ay * cx := by nlinarith
    exact hres
  have hR_ne : ∀ a b : R, a ≠ b → orient (P (toN v0)) (P (toN a.1)) (P (toN b.1)) ≠ 0 := by
    intro a b hab
    exact orient_ne_zero_gp hP
      (fun h => a.2 (Fin.ext (show v0.1 = a.1.1 from congrArg (Fin.val (n := n)) h).symm))
      (fun h => hab (Subtype.ext (Fin.ext (show a.1.1 = b.1.1 from congrArg (Fin.val (n := n)) h))))
      (fun h => b.2 (Fin.ext (show v0.1 = b.1.1 from congrArg (Fin.val (n := n)) h).symm))
  have hRcard : Fintype.card R = h - 1 := by
    have hc := Fintype.card_subtype_compl (fun i : Fin h => i = v0)
    have h1 : Fintype.card {i : Fin h // i = v0} = 1 := Fintype.card_unique
    have h2 : Fintype.card R = Fintype.card {i : Fin h // ¬ i = v0} :=
      Fintype.card_congr (Equiv.refl _)
    rw [Fintype.card_fin] at hc
    omega
  -- Rank-based strictly increasing bijection emb : Fin (h - 1) ≃ R
  let below : R → Finset R := fun x =>
    Finset.univ.filter (fun y : R => 0 < orient (P (toN v0)) (P (toN y.1)) (P (toN x.1)))
  have hbelow_lt : ∀ x : R, (below x).card < h - 1 := by
    intro x
    have hss : below x ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hx_in : x ∈ below x := heq.symm ▸ Finset.mem_univ x
      have hx_pos := (Finset.mem_filter.mp hx_in).2
      rw [orient_self_right] at hx_pos
      exact lt_irrefl 0 hx_pos
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_univ, hRcard] at hlt
    exact hlt
  have hbelow_mono : ∀ a b : R, 0 < orient (P (toN v0)) (P (toN a.1)) (P (toN b.1)) →
      (below a).card < (below b).card := by
    intro a b hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_trans y a b (Finset.mem_filter.mp hy).2 hab⟩
    · intro heq
      have ha_in : a ∈ below a := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have ha_pos := (Finset.mem_filter.mp ha_in).2
      rw [orient_self_right] at ha_pos
      exact lt_irrefl 0 ha_pos
  let rankFin : R → Fin (h - 1) := fun x => ⟨(below x).card, hbelow_lt x⟩
  have hrank_inj : Function.Injective rankFin := by
    intro a b hab
    by_contra hne
    have hval : (below a).card = (below b).card := congrArg Fin.val hab
    rcases lt_or_gt_of_ne (hR_ne a b hne) with hlt | hgt
    · have hba : 0 < orient (P (toN v0)) (P (toN b.1)) (P (toN a.1)) := by
        rw [orient_swap]; linarith
      have := hbelow_mono b a hba
      omega
    · have := hbelow_mono a b hgt
      omega
  have hrank_bij : Function.Bijective rankFin :=
    (Fintype.bijective_iff_injective_and_card rankFin).mpr ⟨hrank_inj, by rw [hRcard, Fintype.card_fin]⟩
  let emb : Fin (h - 1) ≃ R := (Equiv.ofBijective rankFin hrank_bij).symm
  have hemb_mono : ∀ i j : Fin (h - 1), i < j →
      0 < orient (P (toN v0)) (P (toN (emb i).1)) (P (toN (emb j).1)) := by
    intro i j hij
    have hne : emb i ≠ emb j := emb.injective.ne hij.ne
    rcases lt_or_gt_of_ne (hR_ne (emb i) (emb j) hne) with hlt | hgt
    · exfalso
      have hba : 0 < orient (P (toN v0)) (P (toN (emb j).1)) (P (toN (emb i).1)) := by
        rw [orient_swap]; linarith
      have hclt := hbelow_mono (emb j) (emb i) hba
      have hri : (below (emb i)).card = i.1 := by
        have h1 : rankFin (emb i) = i := Equiv.apply_symm_apply (Equiv.ofBijective rankFin hrank_bij) i
        exact congrArg Fin.val h1
      have hrj : (below (emb j)).card = j.1 := by
        have h1 : rankFin (emb j) = j := Equiv.apply_symm_apply (Equiv.ofBijective rankFin hrank_bij) j
        exact congrArg Fin.val h1
      have hij' : i.1 < j.1 := hij
      omega
    · exact hgt
  -- Build permutation σ_H : Fin h ≃ Fin h sending 0 ↦ v0 and (j+1) ↦ (emb j).1
  let fH : Fin h → Fin h := fun i =>
    if hi : i.1 = 0 then v0 else (emb ⟨i.1 - 1, by have := i.isLt; omega⟩).1
  have hfH_inj : Function.Injective fH := by
    intro i j hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [fH, hi, hj, ↓reduceDIte] at hij
      exact False.elim ((emb ⟨j.1 - 1, by have := j.isLt; omega⟩).2 hij.symm)
    · simp only [fH, hi, hj, ↓reduceDIte] at hij
      exact False.elim ((emb ⟨i.1 - 1, by have := i.isLt; omega⟩).2 hij)
    · simp only [fH, hi, hj, ↓reduceDIte] at hij
      have hsub := emb.injective (Subtype.ext hij)
      have hval := congrArg Fin.val hsub
      dsimp only at hval
      exact Fin.ext (by omega)
  let σH : Equiv.Perm (Fin h) := Equiv.ofBijective fH (Finite.injective_iff_bijective.mp hfH_inj)
  -- Extend σH to Fin n by identity on indices >= h
  let fN : Fin n → Fin n := fun i =>
    if hi : i.1 < h then toN (σH ⟨i.1, hi⟩) else i
  have hfN_inj : Function.Injective fN := by
    intro i j hij
    by_cases hi : i.1 < h <;> by_cases hj : j.1 < h
    · simp only [fN, hi, hj, ↓reduceDIte] at hij
      have hval : (σH ⟨i.1, hi⟩).1 = (σH ⟨j.1, hj⟩).1 := congrArg (Fin.val (n := n)) hij
      have heq := σH.injective (Fin.ext hval)
      exact Fin.ext (congrArg (Fin.val (n := h)) heq)
    · simp only [fN, hi, hj, ↓reduceDIte] at hij
      have := (σH ⟨i.1, hi⟩).isLt
      have hval : (σH ⟨i.1, hi⟩).1 = j.1 := congrArg (Fin.val (n := n)) hij
      omega
    · simp only [fN, hi, hj, ↓reduceDIte] at hij
      have := (σH ⟨j.1, hj⟩).isLt
      have hval : i.1 = (σH ⟨j.1, hj⟩).1 := congrArg (Fin.val (n := n)) hij
      omega
    · simp only [fN, hi, hj, ↓reduceDIte] at hij
      exact hij
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective fN (Finite.injective_iff_bijective.mp hfN_inj)
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := by
    intro i
    change (fN i).1 < h ↔ i.1 < h
    by_cases hi : i.1 < h
    · simp [fN, hi, toN, (σH ⟨i.1, hi⟩).isLt]
    · simp [fN, hi]
  have hσ_hull : ∀ i : Fin n, OnHull (P ∘ σ) i ↔ i.1 < h := fun i => by
    rw [onHull_comp_perm, hhull, hσ_lt]
  have hσ_gp : GeneralPosition (P ∘ σ) := generalPosition_comp_perm σ hP
  have h0_ccw : ∀ (j k : Fin h), (0 : ℕ) < j.1 → j < k →
      0 < orient ((P ∘ σ) ⟨0, by omega⟩) ((P ∘ σ) ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)
        ((P ∘ σ) ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) := by
    intro j k hj0 hjk
    have hj_ne0 : j.1 ≠ 0 := by omega
    have hk_ne0 : k.1 ≠ 0 := by have : j.1 < k.1 := hjk; omega
    have h0eq : σ ⟨0, by omega⟩ = toN v0 := by
      change fN ⟨0, by omega⟩ = toN v0
      have h0h : (0 : ℕ) < h := by omega
      simp only [fN, h0h, ↓reduceDIte]
      change toN (fH ⟨0, h0h⟩) = toN v0
      simp [fH]
    have hjeq : σ ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩ = toN (emb ⟨j.1 - 1, by omega⟩).1 := by
      change fN ⟨j.1, _⟩ = _
      simp only [fN, j.isLt, ↓reduceDIte]
      change toN (fH j) = _
      simp only [fH, hj_ne0, ↓reduceDIte]
    have hkeq : σ ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩ = toN (emb ⟨k.1 - 1, by omega⟩).1 := by
      change fN ⟨k.1, _⟩ = _
      simp only [fN, k.isLt, ↓reduceDIte]
      change toN (fH k) = _
      simp only [fH, hk_ne0, ↓reduceDIte]
    simp only [Function.comp_apply, h0eq, hjeq, hkeq]
    have hlt_fin : (⟨j.1 - 1, by omega⟩ : Fin (h - 1)) < ⟨k.1 - 1, by have := k.isLt; omega⟩ := by
      show j.1 - 1 < k.1 - 1
      have : j.1 < k.1 := hjk
      omega
    exact hemb_mono _ _ hlt_fin
  have hhull_ccw : ∀ (i j k : Fin h), i < j → j < k →
      0 < orient ((P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        ((P ∘ σ) ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)
        ((P ∘ σ) ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) := by
    intro i j k hij hjk
    by_cases hi0 : i.1 = 0
    · have hi_eq : (⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact h0_ccw j k (by have : i.1 < j.1 := hij; omega) hjk
    · have h0ij := h0_ccw i j (by omega) hij
      have h0jk := h0_ccw j k (by have : i.1 < j.1 := hij; omega) hjk
      have h0ik := h0_ccw i k (by omega) (lt_trans hij hjk)
      have hne : orient ((P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
          ((P ∘ σ) ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)
          ((P ∘ σ) ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) ≠ 0 := by
        refine orient_ne_zero_gp hσ_gp ?_ ?_ ?_ <;> intro h <;>
          have hv := congrArg Fin.val h <;> dsimp only at hv <;>
          have : i.1 < j.1 := hij <;> have : j.1 < k.1 := hjk <;> omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exfalso
        have hnot := not_onHull_of_strict_tri (P := P ∘ σ)
          (a := ⟨0, by omega⟩) (b := ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
          (c := ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) (x := ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)
          h0ik h0ij (by rw [orient_swap]; linarith) (by rw [orient_cycle]; exact h0jk)
        exact hnot ((hσ_hull ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩).mpr j.isLt)
      · exact hgt
  have hinner_pos : ∀ (i : Fin h) (x : Fin n), h ≤ x.1 →
      0 < orient ((P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        ((P ∘ σ) ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) ((P ∘ σ) x) := by
    intro i x hx
    let a := (P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩
    let b := (P ∘ σ) ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
    have hE_nonneg : ∀ p ∈ (convexHull ℝ (Set.range (P ∘ σ))).extremePoints ℝ, 0 ≤ orient a b p := by
      intro p hp
      obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hp
      have hjh : j.1 < h := (hσ_hull j).mp hp
      let j' : Fin h := ⟨j.1, hjh⟩
      have hjeq : j = ⟨j'.1, lt_of_lt_of_le j'.isLt hhn⟩ := Fin.ext rfl
      rw [hjeq]
      by_cases hlast : i.1 + 1 = h
      · have hmod : (i.1 + 1) % h = 0 := by rw [hlast, Nat.mod_self]
        by_cases hj0 : j'.1 = 0
        · have : (⟨j'.1, lt_of_lt_of_le j'.isLt hhn⟩ : Fin n) =
              ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ :=
            Fin.ext (by dsimp only; rw [hmod, hj0])
          rw [this]; show 0 ≤ orient a b b; rw [orient_self_right]
        · by_cases hji : j' = i
          · subst hji; show 0 ≤ orient a b a; rw [orient_self_outer]
          · have hlt1 : (⟨0, by omega⟩ : Fin h) < j' := by show 0 < j'.1; omega
            have hlt2 : j' < i := by show j'.1 < i.1; have := j'.isLt; omega
            have h := hhull_ccw ⟨0, by omega⟩ j' i hlt1 hlt2
            have hbeq : b = (P ∘ σ) ⟨0, by omega⟩ := by
              dsimp only [b]; congr 1; exact Fin.ext hmod
            rw [hbeq, orient_cycle]
            exact h.le
      · have hmod : (i.1 + 1) % h = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.isLt; omega)
        let i1 : Fin h := ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩
        by_cases hji : j' = i
        · subst hji; show 0 ≤ orient a b a; rw [orient_self_outer]
        · by_cases hji1 : j' = i1
          · rw [hji1]; show 0 ≤ orient a b b; rw [orient_self_right]
          · rcases lt_or_gt_of_ne hji with hlt | hgt
            · have h := hhull_ccw j' i i1 hlt (by show i.1 < (i.1 + 1) % h; omega)
              rw [← orient_cycle]; exact h.le
            · have hlt2 : i1 < j' := by
                show (i.1 + 1) % h < j'.1
                have hgt' : i.1 < j'.1 := hgt
                have hne' : j'.1 ≠ (i.1 + 1) % h := fun h => hji1 (Fin.ext h)
                omega
              exact (hhull_ccw i i1 j' (by show i.1 < (i.1 + 1) % h; omega) hlt2).le
    have hx_mem : (P ∘ σ) x ∈ convexHull ℝ ((convexHull ℝ (Set.range (P ∘ σ))).extremePoints ℝ) := by
      rw [← convexHull_eq_convexHull_extremePoints]
      exact subset_convexHull ℝ _ ⟨x, rfl⟩
    have hge : 0 ≤ orient a b ((P ∘ σ) x) := orient_convexHull_nonneg hE_nonneg hx_mem
    have hne : orient a b ((P ∘ σ) x) ≠ 0 := by
      refine orient_ne_zero_gp hσ_gp ?_ ?_ ?_ <;> intro heq <;>
        have hv := congrArg Fin.val heq <;> dsimp only at hv
      · have h1 := i.isLt
        by_cases hlast : i.1 + 1 = h
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have := Nat.mod_lt (i.1 + 1) (show 0 < h by omega); omega
      · have := i.isLt; omega
    exact lt_of_le_of_ne hge (Ne.symm hne)
  exact ⟨σ, hσ_lt, ⟨hhn, hσ_gp, hσ_hull, hhull_ccw, hinner_pos⟩⟩

/-! ### Part 3: Ray-Winding Engine and Master Triangulation Verification Theorem -/

private noncomputable def cross (x a b : ℝ × ℝ) : ℤ :=
  if a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x then 1
  else if b.2 < x.2 ∧ x.2 < a.2 ∧ orient a b x < 0 then -1
  else 0

private lemma cross_swap (x a b : ℝ × ℝ) : cross x b a = -cross x a b := by
  unfold cross
  rw [orient_swap12]
  by_cases h1 : a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x
  · have hb1 : ¬ (b.2 < x.2 ∧ x.2 < a.2 ∧ 0 < -orient a b x) := fun ⟨hA, _, _⟩ => by linarith [h1.1, h1.2.1]
    have hb2 : a.2 < x.2 ∧ x.2 < b.2 ∧ -orient a b x < 0 := ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩
    rw [if_neg hb1, if_pos hb2, if_pos h1]
  · by_cases h2 : b.2 < x.2 ∧ x.2 < a.2 ∧ orient a b x < 0
    · have hb1 : b.2 < x.2 ∧ x.2 < a.2 ∧ 0 < -orient a b x := ⟨h2.1, h2.2.1, by linarith [h2.2.2]⟩
      rw [if_pos hb1, if_neg h1, if_pos h2]; ring
    · have hb1 : ¬ (b.2 < x.2 ∧ x.2 < a.2 ∧ 0 < -orient a b x) := fun ⟨hA, hB, hC⟩ =>
        h2 ⟨hA, hB, by linarith⟩
      have hb2 : ¬ (a.2 < x.2 ∧ x.2 < b.2 ∧ -orient a b x < 0) := fun ⟨hA, hB, hC⟩ =>
        h1 ⟨hA, hB, by linarith⟩
      rw [if_neg hb1, if_neg hb2, if_neg h1, if_neg h2]; ring

private def triInt (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | 0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x}

private def IsGeneric {n : ℕ} (P : Fin n → ℝ × ℝ) (x : ℝ × ℝ) : Prop :=
  (∀ i : Fin n, x.2 ≠ (P i).2) ∧ (∀ i j : Fin n, i ≠ j → orient (P i) (P j) x ≠ 0)

private lemma winding_one_below {a b c x : ℝ × ℝ}
    (hpos : 0 < orient a b c)
    (ha : a.2 < x.2) (hb : x.2 < b.2) (hc : x.2 < c.2)
    (hab0 : orient a b x ≠ 0) (hca0 : orient c a x ≠ 0) :
    cross x a b + cross x b c + cross x c a =
      if (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) then 1 else 0 := by
  have hrel := orient_snd_rel a b c x
  have hsum := orient_sum_eq a b c x
  have hbc_zero : cross x b c = 0 := by
    unfold cross
    have h1 : ¬ (b.2 < x.2 ∧ x.2 < c.2 ∧ 0 < orient b c x) := fun ⟨h, _, _⟩ => by linarith
    have h2 : ¬ (c.2 < x.2 ∧ x.2 < b.2 ∧ orient b c x < 0) := fun ⟨h, _, _⟩ => by linarith
    simp [h1, h2]
  rw [hbc_zero, add_zero]
  rcases lt_or_gt_of_ne hab0 with hab_neg | hab_pos <;>
    rcases lt_or_gt_of_ne hca0 with hca_neg | hca_pos
  · exfalso
    have hbc_neg : orient b c x < 0 := by nlinarith
    linarith
  · have h1 : cross x a b = 0 := by
      unfold cross
      have ha1 : ¬ (a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x) := fun ⟨_, _, h⟩ => by linarith
      have ha2 : ¬ (b.2 < x.2 ∧ x.2 < a.2 ∧ orient a b x < 0) := fun ⟨h, _, _⟩ => by linarith
      simp [ha1, ha2]
    have h2 : cross x c a = 0 := by
      unfold cross
      have hc1 : ¬ (c.2 < x.2 ∧ x.2 < a.2 ∧ 0 < orient c a x) := fun ⟨h, _, _⟩ => by linarith
      have hc2 : ¬ (a.2 < x.2 ∧ x.2 < c.2 ∧ orient c a x < 0) := fun ⟨_, _, h⟩ => by linarith
      simp [hc1, hc2]
    have hnot : ¬ (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) := fun ⟨h, _, _⟩ => by linarith
    rw [h1, h2, if_neg hnot]; norm_num
  · have h1 : cross x a b = 1 := by
      unfold cross
      have ha1 : a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x := ⟨ha, hb, hab_pos⟩
      simp [ha1]
    have h2 : cross x c a = -1 := by
      unfold cross
      have hc1 : ¬ (c.2 < x.2 ∧ x.2 < a.2 ∧ 0 < orient c a x) := fun ⟨h, _, _⟩ => by linarith
      have hc2 : a.2 < x.2 ∧ x.2 < c.2 ∧ orient c a x < 0 := ⟨ha, hc, hca_neg⟩
      simp [hc1, hc2]
    have hnot : ¬ (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) := fun ⟨_, _, h⟩ => by linarith
    rw [h1, h2, if_neg hnot]; norm_num
  · have hbc_pos : 0 < orient b c x := by nlinarith
    have h1 : cross x a b = 1 := by
      unfold cross
      have ha1 : a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x := ⟨ha, hb, hab_pos⟩
      simp [ha1]
    have h2 : cross x c a = 0 := by
      unfold cross
      have hc1 : ¬ (c.2 < x.2 ∧ x.2 < a.2 ∧ 0 < orient c a x) := fun ⟨h, _, _⟩ => by linarith
      have hc2 : ¬ (a.2 < x.2 ∧ x.2 < c.2 ∧ orient c a x < 0) := fun ⟨_, _, h⟩ => by linarith
      simp [hc1, hc2]
    have hyes : 0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x := ⟨hab_pos, hbc_pos, hca_pos⟩
    rw [h1, h2, if_pos hyes]; norm_num

private lemma winding_one_above {a b c x : ℝ × ℝ}
    (hpos : 0 < orient a b c)
    (ha : x.2 < a.2) (hb : b.2 < x.2) (hc : c.2 < x.2)
    (hab0 : orient a b x ≠ 0) (hca0 : orient c a x ≠ 0) :
    cross x a b + cross x b c + cross x c a =
      if (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) then 1 else 0 := by
  have hrel := orient_snd_rel a b c x
  have hsum := orient_sum_eq a b c x
  have hbc_zero : cross x b c = 0 := by
    unfold cross
    have h1 : ¬ (b.2 < x.2 ∧ x.2 < c.2 ∧ 0 < orient b c x) := fun ⟨_, h, _⟩ => by linarith
    have h2 : ¬ (c.2 < x.2 ∧ x.2 < b.2 ∧ orient b c x < 0) := fun ⟨_, h, _⟩ => by linarith
    simp [h1, h2]
  rw [hbc_zero, add_zero]
  rcases lt_or_gt_of_ne hab0 with hab_neg | hab_pos <;>
    rcases lt_or_gt_of_ne hca0 with hca_neg | hca_pos
  · exfalso
    have hbc_neg : orient b c x < 0 := by nlinarith
    linarith
  · have h1 : cross x a b = -1 := by
      unfold cross
      have ha1 : ¬ (a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x) := fun ⟨h, _, _⟩ => by linarith
      have ha2 : b.2 < x.2 ∧ x.2 < a.2 ∧ orient a b x < 0 := ⟨hb, ha, hab_neg⟩
      simp [ha1, ha2]
    have h2 : cross x c a = 1 := by
      unfold cross
      have hc1 : c.2 < x.2 ∧ x.2 < a.2 ∧ 0 < orient c a x := ⟨hc, ha, hca_pos⟩
      simp [hc1]
    have hnot : ¬ (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) := fun ⟨h, _, _⟩ => by linarith
    rw [h1, h2, if_neg hnot]; norm_num
  · have h1 : cross x a b = 0 := by
      unfold cross
      have ha1 : ¬ (a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x) := fun ⟨h, _, _⟩ => by linarith
      have ha2 : ¬ (b.2 < x.2 ∧ x.2 < a.2 ∧ orient a b x < 0) := fun ⟨_, _, h⟩ => by linarith
      simp [ha1, ha2]
    have h2 : cross x c a = 0 := by
      unfold cross
      have hc1 : ¬ (c.2 < x.2 ∧ x.2 < a.2 ∧ 0 < orient c a x) := fun ⟨_, _, h⟩ => by linarith
      have hc2 : ¬ (a.2 < x.2 ∧ x.2 < c.2 ∧ orient c a x < 0) := fun ⟨h, _, _⟩ => by linarith
      simp [hc1, hc2]
    have hnot : ¬ (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) := fun ⟨_, _, h⟩ => by linarith
    rw [h1, h2, if_neg hnot]; norm_num
  · have hbc_pos : 0 < orient b c x := by nlinarith
    have h1 : cross x a b = 0 := by
      unfold cross
      have ha1 : ¬ (a.2 < x.2 ∧ x.2 < b.2 ∧ 0 < orient a b x) := fun ⟨h, _, _⟩ => by linarith
      have ha2 : ¬ (b.2 < x.2 ∧ x.2 < a.2 ∧ orient a b x < 0) := fun ⟨_, _, h⟩ => by linarith
      simp [ha1, ha2]
    have h2 : cross x c a = 1 := by
      unfold cross
      have hc1 : c.2 < x.2 ∧ x.2 < a.2 ∧ 0 < orient c a x := ⟨hc, ha, hca_pos⟩
      simp [hc1]
    have hyes : 0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x := ⟨hab_pos, hbc_pos, hca_pos⟩
    rw [h1, h2, if_pos hyes]; norm_num

open Classical in
private lemma single_tri_winding {a b c x : ℝ × ℝ}
    (hpos : 0 < orient a b c)
    (hay : x.2 ≠ a.2) (hby : x.2 ≠ b.2) (hcy : x.2 ≠ c.2)
    (hab0 : orient a b x ≠ 0) (hbc0 : orient b c x ≠ 0) (hca0 : orient c a x ≠ 0) :
    cross x a b + cross x b c + cross x c a = if x ∈ triInt a b c then 1 else 0 := by
  have hrel := orient_snd_rel a b c x
  have hpos_bc : 0 < orient b c a := by rw [← orient_cycle]; exact hpos
  have hpos_ca : 0 < orient c a b := by rw [← orient_cycle, ← orient_cycle]; exact hpos
  rcases lt_or_gt_of_ne hay.symm with ha | ha <;>
    rcases lt_or_gt_of_ne hby.symm with hb | hb <;>
    rcases lt_or_gt_of_ne hcy.symm with hc | hc
  · have hz : ∀ u v : ℝ × ℝ, u.2 < x.2 → v.2 < x.2 → cross x u v = 0 := by
      intro u v hu hv; unfold cross
      have h1 : ¬ (u.2 < x.2 ∧ x.2 < v.2 ∧ 0 < orient u v x) := fun ⟨_, h, _⟩ => by linarith
      have h2 : ¬ (v.2 < x.2 ∧ x.2 < u.2 ∧ orient u v x < 0) := fun ⟨_, h, _⟩ => by linarith
      simp [h1, h2]
    have hnot : x ∉ triInt a b c := by rintro ⟨h1, h2, h3⟩; nlinarith
    rw [hz a b ha hb, hz b c hb hc, hz c a hc ha, if_neg hnot]; norm_num
  · have h := winding_one_above hpos_ca hc ha hb hca0 hbc0
    have hiff : x ∈ triInt a b c ↔ (0 < orient c a x ∧ 0 < orient a b x ∧ 0 < orient b c x) := by
      change (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) ↔ _; tauto
    by_cases hm : x ∈ triInt a b c
    · rw [if_pos hm]; rw [if_pos (hiff.mp hm)] at h; linarith
    · rw [if_neg hm]; rw [if_neg (mt hiff.mpr hm)] at h; linarith
  · have h := winding_one_above hpos_bc hb hc ha hbc0 hab0
    have hiff : x ∈ triInt a b c ↔ (0 < orient b c x ∧ 0 < orient c a x ∧ 0 < orient a b x) := by
      change (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) ↔ _; tauto
    by_cases hm : x ∈ triInt a b c
    · rw [if_pos hm]; rw [if_pos (hiff.mp hm)] at h; linarith
    · rw [if_neg hm]; rw [if_neg (mt hiff.mpr hm)] at h; linarith
  · have h := winding_one_below hpos ha hb hc hab0 hca0
    by_cases hm : x ∈ triInt a b c
    · have hm' : 0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x := hm
      rw [if_pos hm]; rw [if_pos hm'] at h; exact h
    · have hm' : ¬ (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) := hm
      rw [if_neg hm]; rw [if_neg hm'] at h; exact h
  · have h := winding_one_above hpos ha hb hc hab0 hca0
    by_cases hm : x ∈ triInt a b c
    · have hm' : 0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x := hm
      rw [if_pos hm]; rw [if_pos hm'] at h; exact h
    · have hm' : ¬ (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) := hm
      rw [if_neg hm]; rw [if_neg hm'] at h; exact h
  · have h := winding_one_below hpos_bc hb hc ha hbc0 hab0
    have hiff : x ∈ triInt a b c ↔ (0 < orient b c x ∧ 0 < orient c a x ∧ 0 < orient a b x) := by
      change (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) ↔ _; tauto
    by_cases hm : x ∈ triInt a b c
    · rw [if_pos hm]; rw [if_pos (hiff.mp hm)] at h; linarith
    · rw [if_neg hm]; rw [if_neg (mt hiff.mpr hm)] at h; linarith
  · have h := winding_one_below hpos_ca hc ha hb hca0 hbc0
    have hiff : x ∈ triInt a b c ↔ (0 < orient c a x ∧ 0 < orient a b x ∧ 0 < orient b c x) := by
      change (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) ↔ _; tauto
    by_cases hm : x ∈ triInt a b c
    · rw [if_pos hm]; rw [if_pos (hiff.mp hm)] at h; linarith
    · rw [if_neg hm]; rw [if_neg (mt hiff.mpr hm)] at h; linarith
  · have hz : ∀ u v : ℝ × ℝ, x.2 < u.2 → x.2 < v.2 → cross x u v = 0 := by
      intro u v hu hv; unfold cross
      have h1 : ¬ (u.2 < x.2 ∧ x.2 < v.2 ∧ 0 < orient u v x) := fun ⟨h, _, _⟩ => by linarith
      have h2 : ¬ (v.2 < x.2 ∧ x.2 < u.2 ∧ orient u v x < 0) := fun ⟨h, _, _⟩ => by linarith
      simp [h1, h2]
    have hnot : x ∉ triInt a b c := by rintro ⟨h1, h2, h3⟩; nlinarith
    rw [hz a b ha hb, hz b c hb hc, hz c a hc ha, if_neg hnot]; norm_num

private lemma fan_cross_telescope {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    (P : Fin n → ℝ × ℝ) (x : ℝ × ℝ) (o : Fin n) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ h) :
    (∑ j ∈ Finset.Ico a b,
      (cross x (P o) (P ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) +
       cross x (P ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)
         (P ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) +
       cross x (P ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) (P o))) =
      cross x (P o) (P ⟨a % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) +
      cross x (P ⟨b % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) (P o) +
      ∑ j ∈ Finset.Ico a b,
        cross x (P ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)
          (P ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [cross_swap]; ring
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [Finset.sum_Ico_succ_top hak, Finset.sum_Ico_succ_top hak, ih hak (by omega)]
      have hsw := cross_swap x (P o) (P ⟨k % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)
      linarith
    · have ha_eq : a = k + 1 := by omega
      subst ha_eq
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [cross_swap]; ring

open Classical in
private lemma hull_fan_winding {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P) {x : ℝ × ℝ} (hx : IsGeneric P x) :
    (∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) =
    if (∀ i : Fin h, 0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) x) then 1 else 0 := by
  let v : ℕ → Fin n := fun j => ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
  have hv_eq : ∀ k : ℕ, (hk : k < h) → v k = ⟨k, lt_of_lt_of_le hk hhn⟩ :=
    fun k hk => Fin.ext (Nat.mod_eq_of_lt hk)
  have htel := fan_cross_telescope hh3 hhn P x (v 0) 1 (h - 1) (by omega) (by omega)
  have h01 : cross x (P (v 0)) (P (v 1)) = cross x (P ⟨0, by omega⟩) (P ⟨1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) := rfl
  have hlast : cross x (P (v (h - 1))) (P (v 0)) =
      cross x (P ⟨(h - 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)
        (P ⟨((h - 1) + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) := by
    congr 2; apply Fin.ext; simp [v, show h - 1 + 1 = h by omega]
  have hsum_hull : (∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) =
      cross x (P (v 0)) (P (v 1)) + cross x (P (v (h - 1))) (P (v 0)) +
      ∑ j ∈ Finset.Ico 1 (h - 1), cross x (P (v j)) (P (v (j + 1))) := by
    have hrange : (∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) =
        ∑ j ∈ Finset.range h, cross x (P (v j)) (P (v (j + 1))) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
    rw [hrange]
    have hsplit1 : ∑ j ∈ Finset.range h, cross x (P (v j)) (P (v (j + 1))) =
        (∑ j ∈ Finset.range (h - 1), cross x (P (v j)) (P (v (j + 1)))) +
        cross x (P (v (h - 1))) (P (v h)) := by
      have hh : h = (h - 1) + 1 := by omega
      conv_lhs => rw [hh, Finset.sum_range_succ]
      congr 2; rw [← hh]
    have hvh : v h = v 0 := Fin.ext (by simp [v])
    rw [hsplit1, hvh]
    have hsplit2 : ∑ j ∈ Finset.range (h - 1), cross x (P (v j)) (P (v (j + 1))) =
        cross x (P (v 0)) (P (v 1)) + ∑ j ∈ Finset.Ico 1 (h - 1), cross x (P (v j)) (P (v (j + 1))) := by
      have hIco : Finset.Ico 0 (h - 1) = Finset.range (h - 1) := by ext k; simp
      rw [← hIco, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [hsplit2]; ring
  have hfan_eq : (∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) =
      ∑ j ∈ Finset.Ico 1 (h - 1), if x ∈ triInt (P (v 0)) (P (v j)) (P (v (j + 1))) then (1 : ℤ) else 0 := by
    rw [hsum_hull, ← htel]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjh⟩
    have hj_mod : j % h = j := Nat.mod_eq_of_lt (by omega)
    have hj1_mod : (j + 1) % h = j + 1 := Nat.mod_eq_of_lt (by omega)
    have hpos : 0 < orient (P (v 0)) (P (v j)) (P (v (j + 1))) := by
      rw [hv_eq 0 (by omega), hv_eq j (by omega), hv_eq (j + 1) (by omega)]
      exact hP.hull_ccw ⟨0, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩
        (by show 0 < j; omega) (by show j < j + 1; omega)
    have hne0j : v 0 ≠ v j := fun heq => by have := congrArg Fin.val heq; dsimp [v] at this; omega
    have hnejj1 : v j ≠ v (j + 1) := fun heq => by have := congrArg Fin.val heq; dsimp [v] at this; omega
    have hnej10 : v (j + 1) ≠ v 0 := fun heq => by have := congrArg Fin.val heq; dsimp [v] at this; omega
    exact single_tri_winding hpos (hx.1 _) (hx.1 _) (hx.1 _)
      (hx.2 _ _ hne0j) (hx.2 _ _ hnejj1) (hx.2 _ _ hnej10)
  rw [hfan_eq]
  -- Pairwise disjointness of fan triangles
  have hfan_disj : ∀ j₁ ∈ Finset.Ico 1 (h - 1), ∀ j₂ ∈ Finset.Ico 1 (h - 1), j₁ < j₂ →
      x ∈ triInt (P (v 0)) (P (v j₁)) (P (v (j₁ + 1))) →
      x ∉ triInt (P (v 0)) (P (v j₂)) (P (v (j₂ + 1))) := by
    intro j₁ hj₁ j₂ hj₂ hlt hx1 hx2
    rcases Finset.mem_Ico.mp hj₁ with ⟨hj1_lo, hj1_hi⟩
    rcases Finset.mem_Ico.mp hj₂ with ⟨hj2_lo, hj2_hi⟩
    have hpos1 : 0 < orient (P (v 0)) (P (v j₁)) (P (v (j₁ + 1))) := by
      rw [hv_eq 0 (by omega), hv_eq j₁ (by omega), hv_eq (j₁ + 1) (by omega)]
      exact hP.hull_ccw ⟨0, by omega⟩ ⟨j₁, by omega⟩ ⟨j₁ + 1, by omega⟩
        (by show 0 < j₁; omega) (by show j₁ < j₁ + 1; omega)
    have hx_ch : x ∈ convexHull ℝ ({P (v 0), P (v j₁), P (v (j₁ + 1))} : Set (ℝ × ℝ)) :=
      (mem_convexHull_tri_iff hpos1).mpr ⟨hx1.1.le, hx1.2.1.le, hx1.2.2.le⟩
    have hle0 : orient (P (v 0)) (P (v j₂)) x ≤ 0 := by
      refine orient_convexHull_nonpos ?_ hx_ch
      rintro p (rfl | rfl | rfl)
      · rw [orient_self_outer]
      · rw [orient_swap]
        have h' : 0 < orient (P (v 0)) (P (v j₁)) (P (v j₂)) := by
          rw [hv_eq 0 (by omega), hv_eq j₁ (by omega), hv_eq j₂ (by omega)]
          exact hP.hull_ccw ⟨0, by omega⟩ ⟨j₁, by omega⟩ ⟨j₂, by omega⟩
            (by show 0 < j₁; omega) (by show j₁ < j₂; omega)
        linarith
      · by_cases heq : j₁ + 1 = j₂
        · rw [heq, orient_self_right]
        · rw [orient_swap]
          have h' : 0 < orient (P (v 0)) (P (v (j₁ + 1))) (P (v j₂)) := by
            rw [hv_eq 0 (by omega), hv_eq (j₁ + 1) (by omega), hv_eq j₂ (by omega)]
            exact hP.hull_ccw ⟨0, by omega⟩ ⟨j₁ + 1, by omega⟩ ⟨j₂, by omega⟩
              (by show 0 < j₁ + 1; omega) (by show j₁ + 1 < j₂; omega)
          linarith
    linarith [hx2.1]
  by_cases hall : ∀ i : Fin h, 0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) x
  · rw [if_pos hall]
    -- Find the first j in [1, h-2] with orient (P (v 0)) (P (v (j+1))) x < 0
    have hex : ∃ j ∈ Finset.Ico 1 (h - 1), x ∈ triInt (P (v 0)) (P (v j)) (P (v (j + 1))) := by
      have hfirst : ∃ k ∈ Finset.Ico 2 h, orient (P (v 0)) (P (v k)) x < 0 := by
        refine ⟨h - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        have hlast_pos := hall ⟨h - 1, by omega⟩
        have h1 : (⟨(h - 1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) = v 0 := by
          apply Fin.ext; simp [v, show h - 1 + 1 = h by omega]
        have h2 : (⟨h - 1, lt_of_lt_of_le (by omega) hhn⟩ : Fin n) = v (h - 1) := by
          apply Fin.ext; dsimp [v]; rw [Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hlast_pos
        rw [orient_swap12]; linarith
      let S := (Finset.Ico 2 h).filter (fun k => orient (P (v 0)) (P (v k)) x < 0)
      have hSne : S.Nonempty := by
        obtain ⟨k, hk1, hk2⟩ := hfirst
        exact ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
      let k₀ := S.min' hSne
      have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hSne
      have hk₀_Ico : k₀ ∈ Finset.Ico 2 h := (Finset.mem_filter.mp hk₀_mem).1
      have hk₀_neg : orient (P (v 0)) (P (v k₀)) x < 0 := (Finset.mem_filter.mp hk₀_mem).2
      rcases Finset.mem_Ico.mp hk₀_Ico with ⟨hk2, hkh⟩
      refine ⟨k₀ - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
      · by_cases hk_eq2 : k₀ = 2
        · rw [hk_eq2, hv_eq 0 (by omega), hv_eq (2 - 1) (by omega)]
          have h0 := hall ⟨0, by omega⟩
          have h1mod : (⟨(0 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
              ⟨2 - 1, lt_of_lt_of_le (by omega) hhn⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [h1mod] at h0; exact h0
        · have hnotS : k₀ - 1 ∉ S := fun hm => by
            have hle := Finset.min'_le S (k₀ - 1) hm
            omega
          have hnot_neg : ¬ orient (P (v 0)) (P (v (k₀ - 1))) x < 0 := fun hlt =>
            hnotS (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt⟩)
          have hne0 : v 0 ≠ v (k₀ - 1) := fun heq => by
            have := congrArg Fin.val heq; simp [v, Nat.mod_eq_of_lt (by omega : k₀ - 1 < h)] at this; omega
          have hnz := hx.2 (v 0) (v (k₀ - 1)) hne0
          rcases lt_or_gt_of_ne hnz with hlt | hgt
          · exact False.elim (hnot_neg hlt)
          · exact hgt
      · have hi := hall ⟨k₀ - 1, by omega⟩
        have hstep : k₀ - 1 + 1 = k₀ := by omega
        rw [hstep, hv_eq (k₀ - 1) (by omega), hv_eq k₀ hkh]
        have hmod : (⟨(k₀ - 1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
            ⟨k₀, lt_of_lt_of_le hkh hhn⟩ := Fin.ext (by dsimp only; rw [hstep, Nat.mod_eq_of_lt hkh])
        rw [hmod] at hi; exact hi
      · have hstep : k₀ - 1 + 1 = k₀ := by omega
        rw [hstep, orient_swap12]; linarith
    obtain ⟨j₀, hj₀, hxj₀⟩ := hex
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos hxj₀]
    · intro j hj hne
      have hnot : x ∉ triInt (P (v 0)) (P (v j)) (P (v (j + 1))) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · intro hxj; exact hfan_disj j hj j₀ hj₀ hlt hxj hxj₀
        · exact hfan_disj j₀ hj₀ j hj hgt hxj₀
      rw [if_neg hnot]
    · intro hnot; exact False.elim (hnot hj₀)
  · rw [if_neg hall]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    intro hxj
    apply hall
    intro i
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjh⟩
    have hpos : 0 < orient (P (v 0)) (P (v j)) (P (v (j + 1))) := by
      rw [hv_eq 0 (by omega), hv_eq j (by omega), hv_eq (j + 1) (by omega)]
      exact hP.hull_ccw ⟨0, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩
        (by show 0 < j; omega) (by show j < j + 1; omega)
    have hx_ch : x ∈ convexHull ℝ ({P (v 0), P (v j), P (v (j + 1))} : Set (ℝ × ℝ)) :=
      (mem_convexHull_tri_iff hpos).mpr ⟨hxj.1.le, hxj.2.1.le, hxj.2.2.le⟩
    let a := P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩
    let b := P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
    have hv_nonneg : ∀ k : Fin h, 0 ≤ orient a b (P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) := by
      intro k
      by_cases hlast : i.1 + 1 = h
      · have hmod : (i.1 + 1) % h = 0 := by rw [hlast, Nat.mod_self]
        by_cases hk0 : k.1 = 0
        · have hb_eq : b = P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩ := by
            dsimp [b]; congr 1; exact Fin.ext (by dsimp only; rw [hmod, hk0])
          rw [← hb_eq, orient_self_right]
        · by_cases hki : k = i
          · subst hki; show 0 ≤ orient a b a; rw [orient_self_outer]
          · have h := hP.hull_ccw ⟨0, by omega⟩ k i (by show 0 < k.1; omega)
              (by show k.1 < i.1; have := k.isLt; omega)
            have hb_eq : b = P ⟨0, by omega⟩ := by dsimp [b]; congr 1; exact Fin.ext hmod
            rw [hb_eq, orient_cycle]; exact h.le
      · have hmod : (i.1 + 1) % h = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.isLt; omega)
        by_cases hki : k = i
        · subst hki; show 0 ≤ orient a b a; rw [orient_self_outer]
        · by_cases hki1 : k.1 = i.1 + 1
          · have hb_eq : b = P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩ := by
              dsimp [b]; congr 1; exact Fin.ext (by dsimp only; rw [hmod, hki1])
            rw [← hb_eq, orient_self_right]
          · rcases lt_or_gt_of_ne hki with hlt | hgt
            · have h := hP.hull_ccw k i ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ hlt
                (by show i.1 < (i.1 + 1) % h; omega)
              rw [← orient_cycle]; exact h.le
            · have hgt' : i.1 < k.1 := hgt
              have h := hP.hull_ccw i ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ k
                (by show i.1 < (i.1 + 1) % h; omega) (by show (i.1 + 1) % h < k.1; omega)
              exact h.le
    have hge : 0 ≤ orient a b x := by
      refine orient_convexHull_nonneg ?_ hx_ch
      rintro p (rfl | rfl | rfl)
      · rw [hv_eq 0 (by omega)]; exact hv_nonneg ⟨0, by omega⟩
      · rw [hv_eq j (by omega)]; exact hv_nonneg ⟨j, by omega⟩
      · rw [hv_eq (j + 1) (by omega)]; exact hv_nonneg ⟨j + 1, by omega⟩
    have hne : (⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ : Fin n) ≠
        ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
      have := i.isLt
      by_cases hlast : i.1 + 1 = h
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    exact lt_of_le_of_ne hge (Ne.symm (hx.2 _ _ hne))

private lemma exists_generic_in_box {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : GeneralPosition P)
    (x₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x : ℝ × ℝ, |x.1 - x₀.1| < r ∧ |x.2 - x₀.2| < r ∧ IsGeneric P x := by
  classical
  let badY : Finset ℝ := Finset.univ.image (fun i : Fin n => (P i).2)
  have hIooY : (Set.Ioo (x₀.2 - r) (x₀.2 + r)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨y, hy_mem, hy_not⟩ := hIooY.exists_notMem_finset badY
  have hy_ne : ∀ i : Fin n, y ≠ (P i).2 := fun i h =>
    hy_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  let rootX : Fin n × Fin n → ℝ := fun p =>
    (P p.1).1 + ((P p.2).1 - (P p.1).1) * (y - (P p.1).2) / ((P p.2).2 - (P p.1).2)
  let badX : Finset ℝ := Finset.univ.image rootX
  have hIooX : (Set.Ioo (x₀.1 - r) (x₀.1 + r)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨t, ht_mem, ht_not⟩ := hIooX.exists_notMem_finset badX
  refine ⟨(t, y), abs_sub_lt_iff.mpr ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩,
    abs_sub_lt_iff.mpr ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩, hy_ne, ?_⟩
  intro i j hij h0
  unfold orient at h0
  dsimp only at h0
  by_cases hyij : (P j).2 - (P i).2 = 0
  · have hxij : (P j).1 - (P i).1 ≠ 0 := by
      intro hx0
      apply hij
      exact hP.1 (Prod.ext (by linarith) (by linarith))
    have hprod : ((P j).1 - (P i).1) * (y - (P i).2) = 0 := by rw [hyij] at h0; linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact hxij h1
    · exact hy_ne i (by linarith)
  · have ht_eq : t = rootX (i, j) := by
      dsimp only [rootX]
      field_simp [hyij]
      linarith
    exact ht_not (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ht_eq.symm⟩)

private lemma orient_pos_on_box {a b x₀ : ℝ × ℝ} (hpos : 0 < orient a b x₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ × ℝ, |x.1 - x₀.1| < r → |x.2 - x₀.2| < r → 0 < orient a b x := by
  let M := |b.1 - a.1| + |b.2 - a.2| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨orient a b x₀ / M, div_pos hpos hM, fun x hx1 hx2 => ?_⟩
  have hdiff : orient a b x - orient a b x₀ =
      (b.1 - a.1) * (x.2 - x₀.2) - (b.2 - a.2) * (x.1 - x₀.1) := by unfold orient; ring
  have h1 : |((b.1 - a.1) * (x.2 - x₀.2))| ≤ |b.1 - a.1| * (orient a b x₀ / M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx2.le (abs_nonneg _)
  have h2 : |((b.2 - a.2) * (x.1 - x₀.1))| ≤ |b.2 - a.2| * (orient a b x₀ / M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx1.le (abs_nonneg _)
  have hbd : |orient a b x - orient a b x₀| ≤ (|b.1 - a.1| + |b.2 - a.2|) * (orient a b x₀ / M) := by
    rw [hdiff]
    calc |(b.1 - a.1) * (x.2 - x₀.2) - (b.2 - a.2) * (x.1 - x₀.1)|
        ≤ |(b.1 - a.1) * (x.2 - x₀.2)| + |(b.2 - a.2) * (x.1 - x₀.1)| := abs_sub _ _
      _ ≤ |b.1 - a.1| * (orient a b x₀ / M) + |b.2 - a.2| * (orient a b x₀ / M) := add_le_add h1 h2
      _ = (|b.1 - a.1| + |b.2 - a.2|) * (orient a b x₀ / M) := by ring
  have hlt : (|b.1 - a.1| + |b.2 - a.2|) * (orient a b x₀ / M) < orient a b x₀ := by
    have hltM : |b.1 - a.1| + |b.2 - a.2| < M := by dsimp [M]; linarith
    have : (|b.1 - a.1| + |b.2 - a.2|) * orient a b x₀ < M * orient a b x₀ :=
      mul_lt_mul_of_pos_right hltM hpos
    rw [mul_div_assoc', div_lt_iff₀ hM]; linarith
  have habs := (abs_lt.mp (lt_of_le_of_lt hbd hlt)).1
  linarith

private lemma orient_neg_on_box {a b x₀ : ℝ × ℝ} (hneg : orient a b x₀ < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ × ℝ, |x.1 - x₀.1| < r → |x.2 - x₀.2| < r → orient a b x < 0 := by
  obtain ⟨r, hr, hbox⟩ := orient_pos_on_box (a := b) (b := a) (x₀ := x₀) (by rw [orient_swap12]; linarith)
  refine ⟨r, hr, fun x h1 h2 => ?_⟩
  have := hbox x h1 h2
  rw [orient_swap12] at this; linarith

private def graphOf {n : ℕ} (T : Finset (Fin n × Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ t ∈ T,
    (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private lemma not_mem_segment_of_gp {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : GeneralPosition P)
    {u v w : Fin n} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    P w ∉ segment ℝ (P u) (P v) := by
  rintro ⟨s, t, _, _, hst, hEq⟩
  apply hP.2 u v w huv hwv.symm hwu.symm
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨P u, P v - P u, fun x hx => ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨t, ?_⟩
    rw [← hEq, vadd_eq_add]
    have hs : s = 1 - t := by linarith
    rw [hs]; ext <;> simp <;> ring

private lemma segment_inter_shared_of_gp {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : GeneralPosition P)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    segment ℝ (P a) (P b) ∩ segment ℝ (P a) (P c) ⊆ ({P a} : Set (ℝ × ℝ)) := by
  intro x ⟨⟨s1, s2, hs1, hs2, hss, hxe1⟩, ⟨t1, t2, ht1, ht2, htt, hxe2⟩⟩
  by_contra hxa
  have hs2_pos : 0 < s2 := by
    rcases eq_or_lt_of_le hs2 with rfl | hp
    · exfalso; apply hxa; rw [← hxe1, show s1 = 1 by linarith]; simp
    · exact hp
  have ht2_pos : 0 < t2 := by
    rcases eq_or_lt_of_le ht2 with rfl | hp
    · exfalso; apply hxa; rw [← hxe2, show t1 = 1 by linarith]; simp
    · exact hp
  have h0 : orient (P a) (P b) (P c) = 0 := by
    have heq : s1 • P a + s2 • P b = t1 • P a + t2 • P c := hxe1.trans hxe2.symm
    have hfx := congrArg Prod.fst heq
    have hfy := congrArg Prod.snd heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfx hfy
    have h1 : s1 = 1 - s2 := by linarith
    have h2 : t1 = 1 - t2 := by linarith
    rw [h1, h2] at hfx hfy
    have hcx : t2 * ((P c).1 - (P a).1) = s2 * ((P b).1 - (P a).1) := by linarith
    have hcy : t2 * ((P c).2 - (P a).2) = s2 * ((P b).2 - (P a).2) := by linarith
    have hmul : t2 * orient (P a) (P b) (P c) = 0 := by
      unfold orient
      calc t2 * (((P b).1 - (P a).1) * ((P c).2 - (P a).2) -
              ((P b).2 - (P a).2) * ((P c).1 - (P a).1))
          = ((P b).1 - (P a).1) * (t2 * ((P c).2 - (P a).2)) -
              ((P b).2 - (P a).2) * (t2 * ((P c).1 - (P a).1)) := by ring
        _ = ((P b).1 - (P a).1) * (s2 * ((P b).2 - (P a).2)) -
              ((P b).2 - (P a).2) * (s2 * ((P b).1 - (P a).1)) := by rw [hcx, hcy]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left ht2_pos.ne'
  exact orient_ne_zero_gp hP hab hbc hac h0

private lemma seg_strict_cross_exists {a b c d : ℝ × ℝ}
    (h1 : 0 < orient a b c) (h2 : orient a b d < 0)
    (h3 : orient c d a < 0) (h4 : 0 < orient c d b) :
    ∃ z : ℝ × ℝ, z ∈ openSegment ℝ a b ∧ z ∈ openSegment ℝ c d := by
  let D := orient c d b - orient c d a
  have hD : 0 < D := by dsimp [D]; linarith
  let t := (-orient c d a) / D
  let s := orient c d b / D
  have ht : 0 < t := div_pos (by linarith) hD
  have hs : 0 < s := div_pos h4 hD
  have hst : s + t = 1 := by
    dsimp [s, t]; rw [← add_div]
    exact (div_eq_one_iff_eq hD.ne').mpr (by dsimp [D]; ring)
  let z := s • a + t • b
  have hz_ab : z ∈ openSegment ℝ a b := ⟨s, t, hs, ht, hst, rfl⟩
  let E := orient a b c - orient a b d
  have hE : 0 < E := by dsimp [E]; linarith
  let u := (-orient a b d) / E
  let v := orient a b c / E
  have hu : 0 < u := div_pos (by linarith) hE
  have hv : 0 < v := div_pos h1 hE
  have huv : u + v = 1 := by
    dsimp [u, v]; rw [← add_div]
    exact (div_eq_one_iff_eq hE.ne').mpr (by dsimp [E]; ring)
  have hz_eq : z = u • c + v • d := by
    have hED : E = D := by dsimp [E, D]; unfold orient; ring
    ext
    · change (orient c d b / D) * a.1 + ((-orient c d a) / D) * b.1 =
          ((-orient a b d) / E) * c.1 + (orient a b c / E) * d.1
      rw [hED, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← add_div, ← add_div]
      congr 1; unfold orient; ring
    · change (orient c d b / D) * a.2 + ((-orient c d a) / D) * b.2 =
          ((-orient a b d) / E) * c.2 + (orient a b c / E) * d.2
      rw [hED, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← add_div, ← add_div]
      congr 1; unfold orient; ring
  exact ⟨z, hz_ab, ⟨u, v, hu, hv, huv, hz_eq.symm⟩⟩

private lemma exit_tri_side {a b c x y : ℝ × ℝ}
    (hpos : 0 < orient a b c)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (hy : y ∉ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      let z := (1 - r) • x + r • y
      z ∈ segment ℝ a b ∨ z ∈ segment ℝ b c ∨ z ∈ segment ℝ c a := by
  have hx_in := (mem_convexHull_tri_iff hpos).mp hx
  have hy_out : orient a b y < 0 ∨ orient b c y < 0 ∨ orient c a y < 0 := by
    by_contra hnot
    push Not at hnot
    exact hy ((mem_convexHull_tri_iff hpos).mpr hnot)
  let f : Fin 3 → ℝ × ℝ → ℝ
    | 0 => orient a b
    | 1 => orient b c
    | 2 => orient c a
  let R : Finset (Fin 3) := Finset.univ.filter (fun k => f k y < 0)
  have hRne : R.Nonempty := by
    rcases hy_out with h | h | h
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let ratio : Fin 3 → ℝ := fun k => f k x / (f k x - f k y)
  obtain ⟨k₀, hk₀, hk₀_min⟩ := Finset.exists_min_image R ratio hRne
  have hfx_nonneg : ∀ k : Fin 3, 0 ≤ f k x := by
    intro k; fin_cases k
    · exact hx_in.1
    · exact hx_in.2.1
    · exact hx_in.2.2
  have hfy_neg : f k₀ y < 0 := (Finset.mem_filter.mp hk₀).2
  have hden_pos : 0 < f k₀ x - f k₀ y := by linarith [hfx_nonneg k₀]
  let r := ratio k₀
  have hr0 : 0 ≤ r := div_nonneg (hfx_nonneg k₀) hden_pos.le
  have hr1 : r < 1 := (div_lt_one hden_pos).mpr (by linarith)
  let z := (1 - r) • x + r • y
  have hfz : ∀ k : Fin 3, f k z = (1 - r) * f k x + r * f k y := by
    intro k; fin_cases k <;> exact orient_add_smul _ _ x y (1 - r) r (by ring)
  have hfz_zero : f k₀ z = 0 := by
    rw [hfz k₀]; dsimp [r, ratio]; field_simp [hden_pos.ne']; ring
  have hfz_nonneg : ∀ k : Fin 3, 0 ≤ f k z := by
    intro k
    rw [hfz k]
    by_cases hky : f k y < 0
    · have hkR : k ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky⟩
      have hle : r ≤ ratio k := hk₀_min k hkR
      have hdk : 0 < f k x - f k y := by linarith [hfx_nonneg k]
      have hmul : r * (f k x - f k y) ≤ f k x := (le_div_iff₀ hdk).mp hle
      linarith
    · push Not at hky
      have h1 : 0 ≤ (1 - r) * f k x := mul_nonneg (by linarith) (hfx_nonneg k)
      have h2 : 0 ≤ r * f k y := mul_nonneg hr0 hky
      linarith
  have seg_of_zero : ∀ u v w : ℝ × ℝ, 0 < orient u v w →
      orient u v z = 0 → 0 ≤ orient v w z → 0 ≤ orient w u z → z ∈ segment ℝ u v := by
    intro u v w hpu huv hvw hwu
    have hsum := orient_sum_eq u v w z
    have hbx := orient_bary_fst u v w z
    have hby := orient_bary_snd u v w z
    refine ⟨orient v w z / orient u v w, orient w u z / orient u v w,
      div_nonneg hvw hpu.le, div_nonneg hwu hpu.le, ?_, ?_⟩
    · field_simp [hpu.ne']; linarith
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hpu.ne']; rw [huv] at hbx; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hpu.ne']; rw [huv] at hby; linarith
  refine ⟨r, hr0, hr1, ?_⟩
  fin_cases k₀
  · exact Or.inl (seg_of_zero a b c hpos hfz_zero (hfz_nonneg 1) (hfz_nonneg 2))
  · exact Or.inr (Or.inl (seg_of_zero b c a (by rw [← orient_cycle]; exact hpos)
      hfz_zero (hfz_nonneg 2) (hfz_nonneg 0)))
  · exact Or.inr (Or.inr (seg_of_zero c a b (by rw [← orient_cycle, ← orient_cycle]; exact hpos)
      hfz_zero (hfz_nonneg 0) (hfz_nonneg 1)))

open Classical in
private lemma triComplex_wind {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) :
    ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, if x ∈ triInt (P t.1) (P t.2.1) (P t.2.2) then (1 : ℤ) else 0) =
      if (∀ i : Fin h, 0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) x) then 1 else 0 := by
  intro x hx
  rw [← hull_fan_winding hh3 hhn hP hx, ← hcancel x hx]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := hpos t ht
  have h12 : t.1 ≠ t.2.1 := fun h => by rw [h, orient_self_left] at hpt; exact lt_irrefl 0 hpt
  have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hpt; exact lt_irrefl 0 hpt
  have h31 : t.2.2 ≠ t.1 := fun h => by rw [h, orient_self_outer] at hpt; exact lt_irrefl 0 hpt
  exact (single_tri_winding hpt (hx.1 _) (hx.1 _) (hx.1 _)
    (hx.2 _ _ h12) (hx.2 _ _ h23) (hx.2 _ _ h31)).symm

private lemma triComplex_disj {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) :
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint (triInt (P t₁.1) (P t₁.2.1) (P t₁.2.2)) (triInt (P t₂.1) (P t₂.2.1) (P t₂.2.2)) := by
  classical
  have hwind := triComplex_wind hh3 hhn hP T hpos hcancel
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Set.disjoint_left]
  intro x₀ hx₁ hx₂
  obtain ⟨r1, hr1, hb1⟩ := orient_pos_on_box hx₁.1
  obtain ⟨r2, hr2, hb2⟩ := orient_pos_on_box hx₁.2.1
  obtain ⟨r3, hr3, hb3⟩ := orient_pos_on_box hx₁.2.2
  obtain ⟨r4, hr4, hb4⟩ := orient_pos_on_box hx₂.1
  obtain ⟨r5, hr5, hb5⟩ := orient_pos_on_box hx₂.2.1
  obtain ⟨r6, hr6, hb6⟩ := orient_pos_on_box hx₂.2.2
  let r := min (min (min r1 r2) r3) (min (min r4 r5) r6)
  have hr : 0 < r := lt_min (lt_min (lt_min hr1 hr2) hr3) (lt_min (lt_min hr4 hr5) hr6)
  obtain ⟨x, hx1, hx2, hgen⟩ := exists_generic_in_box hP.gp x₀ hr
  have hxt1 : x ∈ triInt (P t₁.1) (P t₁.2.1) (P t₁.2.2) :=
    ⟨hb1 x (lt_of_lt_of_le hx1 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
           (lt_of_lt_of_le hx2 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))),
     hb2 x (lt_of_lt_of_le hx1 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
           (lt_of_lt_of_le hx2 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))),
     hb3 x (lt_of_lt_of_le hx1 (le_trans (min_le_left _ _) (min_le_right _ _)))
           (lt_of_lt_of_le hx2 (le_trans (min_le_left _ _) (min_le_right _ _)))⟩
  have hxt2 : x ∈ triInt (P t₂.1) (P t₂.2.1) (P t₂.2.2) :=
    ⟨hb4 x (lt_of_lt_of_le hx1 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
           (lt_of_lt_of_le hx2 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))),
     hb5 x (lt_of_lt_of_le hx1 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
           (lt_of_lt_of_le hx2 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))),
     hb6 x (lt_of_lt_of_le hx1 (le_trans (min_le_right _ _) (min_le_right _ _)))
           (lt_of_lt_of_le hx2 (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
  have hge2 : (2 : ℤ) ≤ ∑ t ∈ T, if x ∈ triInt (P t.1) (P t.2.1) (P t.2.2) then (1 : ℤ) else 0 := by
    have hpair_sub : ({t₁, t₂} : Finset _) ⊆ T := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun t => if x ∈ triInt (P t.1) (P t.2.1) (P t.2.2) then (1 : ℤ) else 0)
      hpair_sub (fun t _ _ => by split_ifs <;> norm_num)
    rw [Finset.sum_pair hne, if_pos hxt1, if_pos hxt2] at hsum_le
    linarith
  have hle1 : (∑ t ∈ T, if x ∈ triInt (P t.1) (P t.2.1) (P t.2.2) then (1 : ℤ) else 0) ≤ 1 := by
    rw [hwind x hgen]; split_ifs <;> norm_num
  linarith

private lemma triComplex_cover {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) :
    ∀ x₀ ∈ convexHull ℝ (Set.range P),
      ∃ t ∈ T, x₀ ∈ convexHull ℝ ({P t.1, P t.2.1, P t.2.2} : Set (ℝ × ℝ)) := by
  classical
  have hwind := triComplex_wind hh3 hhn hP T hpos hcancel
  intro x₀ hx₀
  by_contra hnone
  push Not at hnone
  -- For each t in T, pick an open box around x₀ avoiding triSet t
  have hbox_t : ∀ t ∈ T, ∃ r > 0, ∀ x : ℝ × ℝ, |x.1 - x₀.1| < r → |x.2 - x₀.2| < r →
      x ∉ triInt (P t.1) (P t.2.1) (P t.2.2) := by
    intro t ht
    have hnot := hnone t ht
    rw [mem_convexHull_tri_iff (hpos t ht)] at hnot
    push Not at hnot
    by_cases h1 : orient (P t.1) (P t.2.1) x₀ < 0
    · obtain ⟨r, hr, hb⟩ := orient_neg_on_box h1
      exact ⟨r, hr, fun x h1' h2' hxt => by linarith [hb x h1' h2', hxt.1]⟩
    · push Not at h1
      by_cases h2 : orient (P t.2.1) (P t.2.2) x₀ < 0
      · obtain ⟨r, hr, hb⟩ := orient_neg_on_box h2
        exact ⟨r, hr, fun x h1' h2' hxt => by linarith [hb x h1' h2', hxt.2.1]⟩
      · push Not at h2
        have h3 : orient (P t.2.2) (P t.1) x₀ < 0 := hnot h1 h2
        obtain ⟨r, hr, hb⟩ := orient_neg_on_box h3
        exact ⟨r, hr, fun x h1' h2' hxt => by linarith [hb x h1' h2', hxt.2.2]⟩
  choose rf hrf_pos hrf_out using hbox_t
  -- Uniform positive radius avoiding all T
  have hR : ∃ R > 0, ∀ t ∈ T, ∀ x : ℝ × ℝ, |x.1 - x₀.1| < R → |x.2 - x₀.2| < R →
      x ∉ triInt (P t.1) (P t.2.1) (P t.2.2) := by
    by_cases hTe : T = ∅
    · exact ⟨1, by norm_num, fun t ht => by rw [hTe] at ht; exact (Finset.notMem_empty t ht).elim⟩
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
      let rs : Finset ℝ := T.attach.image (fun t => rf t.1 t.2)
      have hrs_ne : rs.Nonempty := hTne.attach.image _
      let R := rs.min' hrs_ne
      have hRpos : 0 < R := by
        have hm := Finset.min'_mem rs hrs_ne
        rcases Finset.mem_image.mp hm with ⟨⟨t, ht⟩, _, hEq⟩
        dsimp only [R]; rw [← hEq]; exact hrf_pos t ht
      refine ⟨R, hRpos, fun t ht x hx1 hx2 => ?_⟩
      have hle : R ≤ rf t ht := Finset.min'_le rs _ (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)
      exact hrf_out t ht x (lt_of_lt_of_le hx1 hle) (lt_of_lt_of_le hx2 hle)
  obtain ⟨R, hRpos, hRout⟩ := hR
  -- Interior point m of conv(H) = centroid of (P 0, P 1, P 2)
  let m : ℝ × ℝ := (((P ⟨0, by omega⟩).1 + (P ⟨1, by omega⟩).1 + (P ⟨2, by omega⟩).1) / 3,
    ((P ⟨0, by omega⟩).2 + (P ⟨1, by omega⟩).2 + (P ⟨2, by omega⟩).2) / 3)
  have hm_hull : ∀ i : Fin h, 0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) m := by
    intro i
    let a := P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩
    let b := P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
    have havg : orient a b m = (orient a b (P ⟨0, by omega⟩) + orient a b (P ⟨1, by omega⟩) +
        orient a b (P ⟨2, by omega⟩)) / 3 := by unfold orient; dsimp [m]; ring
    rw [havg]
    have hv_nonneg : ∀ k : Fin h, 0 ≤ orient a b (P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) := by
      intro k
      by_cases hlast : i.1 + 1 = h
      · have hmod : (i.1 + 1) % h = 0 := by rw [hlast, Nat.mod_self]
        by_cases hk0 : k.1 = 0
        · have hb_eq : b = P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩ := by
            dsimp [b]; congr 1; exact Fin.ext (by dsimp only; rw [hmod, hk0])
          rw [← hb_eq, orient_self_right]
        · by_cases hki : k = i
          · subst hki; show 0 ≤ orient a b a; rw [orient_self_outer]
          · have h := hP.hull_ccw ⟨0, by omega⟩ k i (by show 0 < k.1; omega)
              (by show k.1 < i.1; have := k.isLt; omega)
            have hb_eq : b = P ⟨0, by omega⟩ := by dsimp [b]; congr 1; exact Fin.ext hmod
            rw [hb_eq, orient_cycle]; exact h.le
      · have hmod : (i.1 + 1) % h = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.isLt; omega)
        by_cases hki : k = i
        · subst hki; show 0 ≤ orient a b a; rw [orient_self_outer]
        · by_cases hki1 : k.1 = i.1 + 1
          · have hb_eq : b = P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩ := by
              dsimp [b]; congr 1; exact Fin.ext (by dsimp only; rw [hmod, hki1])
            rw [← hb_eq, orient_self_right]
          · rcases lt_or_gt_of_ne hki with hlt | hgt
            · have h := hP.hull_ccw k i ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ hlt
                (by show i.1 < (i.1 + 1) % h; omega)
              rw [← orient_cycle]; exact h.le
            · have hgt' : i.1 < k.1 := hgt
              have h := hP.hull_ccw i ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ k
                (by show i.1 < (i.1 + 1) % h; omega) (by show (i.1 + 1) % h < k.1; omega)
              exact h.le
    have h0 := hv_nonneg ⟨0, by omega⟩
    have h1 := hv_nonneg ⟨1, by omega⟩
    have h2 := hv_nonneg ⟨2, by omega⟩
    -- At least one of 0, 1, 2 is not in {i, (i+1)%h}, so strictly positive!
    have hex_pos : 0 < orient a b (P ⟨0, by omega⟩) ∨ 0 < orient a b (P ⟨1, by omega⟩) ∨
        0 < orient a b (P ⟨2, by omega⟩) := by
      have hne_ab : (⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ : Fin n) ≠
          ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
        have := i.isLt
        by_cases hlast : i.1 + 1 = h
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      by_cases h0ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ ∧
          (⟨0, by omega⟩ : Fin n) ≠ ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
      · exact Or.inl (lt_of_le_of_ne h0 (Ne.symm (orient_ne_zero_gp hP.gp hne_ab h0ne.2.symm h0ne.1.symm)))
      · by_cases h1ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ ∧
            (⟨1, by omega⟩ : Fin n) ≠ ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
        · exact Or.inr (Or.inl (lt_of_le_of_ne h1 (Ne.symm (orient_ne_zero_gp hP.gp hne_ab h1ne.2.symm h1ne.1.symm))))
        · have h2ne : (⟨2, by omega⟩ : Fin n) ≠ ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ ∧
              (⟨2, by omega⟩ : Fin n) ≠ ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ := by
            push Not at h0ne h1ne
            constructor <;> intro heq <;>
              have h2v := congrArg Fin.val heq <;> dsimp only at h2v
            · by_cases h0a : (⟨0, by omega⟩ : Fin n) = ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩
              · have := congrArg Fin.val h0a; dsimp only at this; omega
              · have h0b := congrArg Fin.val (h0ne h0a); dsimp only at h0b
                have h1b := congrArg Fin.val (h1ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
                dsimp only at h1b; omega
            · by_cases h0a : (⟨0, by omega⟩ : Fin n) = ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩
              · have h0v := congrArg Fin.val h0a; dsimp only at h0v
                have h1b := congrArg Fin.val (h1ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
                dsimp only at h1b; omega
              · have h0b := congrArg Fin.val (h0ne h0a); dsimp only at h0b; omega
          exact Or.inr (Or.inr (lt_of_le_of_ne h2 (Ne.symm (orient_ne_zero_gp hP.gp hne_ab h2ne.2.symm h2ne.1.symm))))
    rcases hex_pos with hp | hp | hp <;> linarith
  -- Also orient (v_i, v_{i+1}, x₀) ≥ 0 since x₀ ∈ conv(range P)
  have hx₀_hull : ∀ i : Fin h, 0 ≤ orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) x₀ := by
    intro i
    refine orient_convexHull_nonneg ?_ hx₀
    rintro p ⟨j, rfl⟩
    by_cases hjh : j.1 < h
    · by_cases hlast : i.1 + 1 = h
      · have hmod : (i.1 + 1) % h = 0 := by rw [hlast, Nat.mod_self]
        by_cases hj0 : j.1 = 0
        · have : j = ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ :=
            Fin.ext (by dsimp only; rw [hmod, hj0])
          rw [this, orient_self_right]
        · by_cases hji : j.1 = i.1
          · have : j = ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ := Fin.ext hji
            rw [this, orient_self_outer]
          · have hccw := hP.hull_ccw ⟨0, by omega⟩ ⟨j.1, hjh⟩ i (by show 0 < j.1; omega) (by show j.1 < i.1; omega)
            have h1 : (⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hmod
            rw [h1, orient_cycle]; exact hccw.le
      · have hmod : (i.1 + 1) % h = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.isLt; omega)
        by_cases hji : j.1 = i.1
        · have : j = ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩ := Fin.ext hji
          rw [this, orient_self_outer]
        · by_cases hji1 : j.1 = i.1 + 1
          · have : j = ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ :=
              Fin.ext (by dsimp only; rw [hmod, hji1])
            rw [this, orient_self_right]
          · rcases lt_or_gt_of_ne hji with hlt | hgt
            · have h := hP.hull_ccw ⟨j.1, hjh⟩ i ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩
                hlt (by show i.1 < (i.1 + 1) % h; omega)
              rw [← orient_cycle]; exact h.le
            · have h := hP.hull_ccw i ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ ⟨j.1, hjh⟩
                (by show i.1 < (i.1 + 1) % h; omega) (by show (i.1 + 1) % h < j.1; omega)
              exact h.le
    · exact (hP.inner_pos i j (by omega)).le
  -- Move slightly from x₀ toward m so we stay within R/2 of x₀ and strictly inside conv(H)
  let D := |m.1 - x₀.1| + |m.2 - x₀.2| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let s := min (1 / 2 : ℝ) (R / (2 * D))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hRpos (by linarith))
  have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let x₁ : ℝ × ℝ := (1 - s) • x₀ + s • m
  have hx₁_dist1 : |x₁.1 - x₀.1| < R / 2 := by
    have heq : x₁.1 - x₀.1 = s * (m.1 - x₀.1) := by dsimp [x₁]; ring
    rw [heq, abs_mul, abs_of_pos hs_pos]
    have hsle : s ≤ R / (2 * D) := min_le_right _ _
    have hmle : |m.1 - x₀.1| < D := by dsimp [D]; linarith [abs_nonneg (m.2 - x₀.2)]
    calc s * |m.1 - x₀.1| < s * D := mul_lt_mul_of_pos_left hmle hs_pos
      _ ≤ (R / (2 * D)) * D := mul_le_mul_of_nonneg_right hsle hD.le
      _ = R / 2 := by field_simp [hD.ne']
  have hx₁_dist2 : |x₁.2 - x₀.2| < R / 2 := by
    have heq : x₁.2 - x₀.2 = s * (m.2 - x₀.2) := by dsimp [x₁]; ring
    rw [heq, abs_mul, abs_of_pos hs_pos]
    have hsle : s ≤ R / (2 * D) := min_le_right _ _
    have hmle : |m.2 - x₀.2| < D := by dsimp [D]; linarith [abs_nonneg (m.1 - x₀.1)]
    calc s * |m.2 - x₀.2| < s * D := mul_lt_mul_of_pos_left hmle hs_pos
      _ ≤ (R / (2 * D)) * D := mul_le_mul_of_nonneg_right hsle hD.le
      _ = R / 2 := by field_simp [hD.ne']
  have hx₁_hull : ∀ i : Fin h, 0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) x₁ := by
    intro i
    dsimp [x₁]
    rw [orient_add_smul _ _ x₀ m (1 - s) s (by ring)]
    nlinarith [hx₀_hull i, hm_hull i]
  -- Uniform box around x₁ staying inside conv(H) and inside R-box of x₀
  have hbox_h : ∀ i : Fin h, ∃ r > 0, ∀ x : ℝ × ℝ, |x.1 - x₁.1| < r → |x.2 - x₁.2| < r →
      0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) x :=
    fun i => orient_pos_on_box (hx₁_hull i)
  choose rh hrh_pos hrh_in using hbox_h
  let rhs : Finset ℝ := Finset.univ.image rh
  have hrhs_ne : rhs.Nonempty := ⟨rh ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let r₁ := min (R / 2) (rhs.min' hrhs_ne)
  have hr₁_pos : 0 < r₁ := by
    refine lt_min (by linarith) ?_
    have hm := Finset.min'_mem rhs hrhs_ne
    rcases Finset.mem_image.mp hm with ⟨i, _, hEq⟩
    rw [← hEq]; exact hrh_pos i
  obtain ⟨x, hx1, hx2, hgen⟩ := exists_generic_in_box hP.gp x₁ hr₁_pos
  have hx_hull : ∀ i : Fin h, 0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) x := by
    intro i
    have hle : r₁ ≤ rh i := le_trans (min_le_right _ _)
      (Finset.min'_le rhs _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    exact hrh_in i x (lt_of_lt_of_le hx1 hle) (lt_of_lt_of_le hx2 hle)
  have hx_R1 : |x.1 - x₀.1| < R := by
    calc |x.1 - x₀.1| = |(x.1 - x₁.1) + (x₁.1 - x₀.1)| := by ring_nf
      _ ≤ |x.1 - x₁.1| + |x₁.1 - x₀.1| := abs_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add (lt_of_lt_of_le hx1 (min_le_left _ _)) hx₁_dist1
      _ = R := by ring
  have hx_R2 : |x.2 - x₀.2| < R := by
    calc |x.2 - x₀.2| = |(x.2 - x₁.2) + (x₁.2 - x₀.2)| := by ring_nf
      _ ≤ |x.2 - x₁.2| + |x₁.2 - x₀.2| := abs_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add (lt_of_lt_of_le hx2 (min_le_left _ _)) hx₁_dist2
      _ = R := by ring
  have hsum0 : (∑ t ∈ T, if x ∈ triInt (P t.1) (P t.2.1) (P t.2.2) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (hRout t ht x hx_R1 hx_R2)
  have hsum1 := hwind x hgen
  rw [hsum0, if_pos hx_hull] at hsum1
  omega

private lemma triComplex_empty {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩))
    (hvert : ∀ w : Fin n, ∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) :
    ∀ t ∈ T, ∀ w : Fin n, w ≠ t.1 → w ≠ t.2.1 → w ≠ t.2.2 →
      P w ∉ convexHull ℝ ({P t.1, P t.2.1, P t.2.2} : Set (ℝ × ℝ)) := by
  classical
  have hdisj := triComplex_disj hh3 hhn hP T hpos hcancel
  intro t ht w hw1 hw2 hw3 hmem
  have hpt := hpos t ht
  have h12 : t.1 ≠ t.2.1 := fun h => by rw [h, orient_self_left] at hpt; exact lt_irrefl 0 hpt
  have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hpt; exact lt_irrefl 0 hpt
  have h31 : t.2.2 ≠ t.1 := fun h => by rw [h, orient_self_outer] at hpt; exact lt_irrefl 0 hpt
  have hge := (mem_convexHull_tri_iff hpt).mp hmem
  have hstrict : P w ∈ triInt (P t.1) (P t.2.1) (P t.2.2) :=
    ⟨lt_of_le_of_ne hge.1 (Ne.symm (orient_ne_zero_gp hP.gp h12 hw2.symm hw1.symm)),
     lt_of_le_of_ne hge.2.1 (Ne.symm (orient_ne_zero_gp hP.gp h23 hw3.symm hw2.symm)),
     lt_of_le_of_ne hge.2.2 (Ne.symm (orient_ne_zero_gp hP.gp h31 hw1.symm hw3.symm))⟩
  obtain ⟨t', ht', hw_in⟩ := hvert w
  have hne_tt' : t ≠ t' := fun h => by subst h; rcases hw_in with rfl | rfl | rfl <;> contradiction
  -- Move slightly from P w into triInt t' while staying in triInt t
  obtain ⟨r1, hr1, hb1⟩ := orient_pos_on_box hstrict.1
  obtain ⟨r2, hr2, hb2⟩ := orient_pos_on_box hstrict.2.1
  obtain ⟨r3, hr3, hb3⟩ := orient_pos_on_box hstrict.2.2
  let R := min (min r1 r2) r3
  have hR : 0 < R := lt_min (lt_min hr1 hr2) hr3
  let mt' : ℝ × ℝ := (((P t'.1).1 + (P t'.2.1).1 + (P t'.2.2).1) / 3,
    ((P t'.1).2 + (P t'.2.1).2 + (P t'.2.2).2) / 3)
  have hmt' : mt' ∈ triInt (P t'.1) (P t'.2.1) (P t'.2.2) := by
    have hp' := hpos t' ht'
    refine ⟨?_, ?_, ?_⟩
    · have : orient (P t'.1) (P t'.2.1) mt' = orient (P t'.1) (P t'.2.1) (P t'.2.2) / 3 := by
        unfold orient; dsimp [mt']; ring
      linarith
    · have : orient (P t'.2.1) (P t'.2.2) mt' = orient (P t'.1) (P t'.2.1) (P t'.2.2) / 3 := by
        unfold orient; dsimp [mt']; ring
      linarith
    · have : orient (P t'.2.2) (P t'.1) mt' = orient (P t'.1) (P t'.2.1) (P t'.2.2) / 3 := by
        unfold orient; dsimp [mt']; ring
      linarith
  have hw_ge : 0 ≤ orient (P t'.1) (P t'.2.1) (P w) ∧ 0 ≤ orient (P t'.2.1) (P t'.2.2) (P w) ∧
      0 ≤ orient (P t'.2.2) (P t'.1) (P w) := by
    have hp' := hpos t' ht'
    rcases hw_in with rfl | rfl | rfl
    · exact ⟨by rw [orient_self_outer], by rw [← orient_cycle]; exact hp'.le, by rw [orient_self_right]⟩
    · exact ⟨by rw [orient_self_right], by rw [orient_self_outer], by rw [orient_cycle]; exact hp'.le⟩
    · exact ⟨hp'.le, by rw [orient_self_right], by rw [orient_self_outer]⟩
  let D := |mt'.1 - (P w).1| + |mt'.2 - (P w).2| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let s := min (1 / 2 : ℝ) (R / (2 * D))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hR (by linarith))
  have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let x := (1 - s) • P w + s • mt'
  have hx_d1 : |x.1 - (P w).1| < R := by
    have heq : x.1 - (P w).1 = s * (mt'.1 - (P w).1) := by dsimp [x]; ring
    rw [heq, abs_mul, abs_of_pos hs_pos]
    have hsle : s ≤ R / (2 * D) := min_le_right _ _
    have hmle : |mt'.1 - (P w).1| < D := by dsimp [D]; linarith [abs_nonneg (mt'.2 - (P w).2)]
    calc s * |mt'.1 - (P w).1| < s * D := mul_lt_mul_of_pos_left hmle hs_pos
      _ ≤ (R / (2 * D)) * D := mul_le_mul_of_nonneg_right hsle hD.le
      _ = R / 2 := by field_simp [hD.ne']
      _ < R := by linarith
  have hx_d2 : |x.2 - (P w).2| < R := by
    have heq : x.2 - (P w).2 = s * (mt'.2 - (P w).2) := by dsimp [x]; ring
    rw [heq, abs_mul, abs_of_pos hs_pos]
    have hsle : s ≤ R / (2 * D) := min_le_right _ _
    have hmle : |mt'.2 - (P w).2| < D := by dsimp [D]; linarith [abs_nonneg (mt'.1 - (P w).1)]
    calc s * |mt'.2 - (P w).2| < s * D := mul_lt_mul_of_pos_left hmle hs_pos
      _ ≤ (R / (2 * D)) * D := mul_le_mul_of_nonneg_right hsle hD.le
      _ = R / 2 := by field_simp [hD.ne']
      _ < R := by linarith
  have hxt : x ∈ triInt (P t.1) (P t.2.1) (P t.2.2) :=
    ⟨hb1 x (lt_of_lt_of_le hx_d1 (le_trans (min_le_left _ _) (min_le_left _ _)))
           (lt_of_lt_of_le hx_d2 (le_trans (min_le_left _ _) (min_le_left _ _))),
     hb2 x (lt_of_lt_of_le hx_d1 (le_trans (min_le_left _ _) (min_le_right _ _)))
           (lt_of_lt_of_le hx_d2 (le_trans (min_le_left _ _) (min_le_right _ _))),
     hb3 x (lt_of_lt_of_le hx_d1 (min_le_right _ _)) (lt_of_lt_of_le hx_d2 (min_le_right _ _))⟩
  have hxt' : x ∈ triInt (P t'.1) (P t'.2.1) (P t'.2.2) := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [x] <;> rw [orient_add_smul _ _ (P w) mt' (1 - s) s (by ring)]
    · nlinarith [hw_ge.1, hmt'.1]
    · nlinarith [hw_ge.2.1, hmt'.2.1]
    · nlinarith [hw_ge.2.2, hmt'.2.2]
  exact Set.disjoint_left.mp (hdisj t ht t' ht' hne_tt') hxt hxt'

private lemma triComplex_isPlaneDrawing {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)) :
    IsPlaneDrawing (graphOf T) P := by
  classical
  have hdisj := triComplex_disj hh3 hhn hP T hpos hcancel
  have hedge_tri : ∀ {u v : Fin n}, (graphOf T).Adj u v →
      ∃ t ∈ T, ∃ a b c : Fin n, ({a, b} : Set (Fin n)) = {u, v} ∧
        (u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∧ v ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) ∧
        orient (P a) (P b) (P c) > 0 ∧
        triInt (P a) (P b) (P c) = triInt (P t.1) (P t.2.1) (P t.2.2) := by
    rintro u v ⟨huv, t, ht, hu, hv⟩
    have hpt := hpos t ht
    have huv_mem : u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∧ v ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) :=
      ⟨by simpa using hu, by simpa using hv⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact ⟨t, ht, t.1, t.2.1, t.2.2, rfl, huv_mem, hpt, rfl⟩
    · exact ⟨t, ht, t.2.2, t.1, t.2.1, by ext z; simp [or_comm], huv_mem,
        by rw [orient_cycle]; exact hpt, by ext z; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _); tauto⟩
    · exact ⟨t, ht, t.1, t.2.1, t.2.2, by ext z; simp [or_comm], huv_mem, hpt, rfl⟩
    · exact (huv rfl).elim
    · exact ⟨t, ht, t.2.1, t.2.2, t.1, rfl, huv_mem, by rw [← orient_cycle]; exact hpt,
        by ext z; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _); tauto⟩
    · exact ⟨t, ht, t.2.2, t.1, t.2.1, rfl, huv_mem,
        by rw [orient_cycle]; exact hpt, by ext z; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _); tauto⟩
    · exact ⟨t, ht, t.2.1, t.2.2, t.1, by ext z; simp [or_comm], huv_mem,
        by rw [← orient_cycle]; exact hpt, by ext z; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _); tauto⟩
    · exact (huv rfl).elim
  refine ⟨hP.gp.1, fun u v w huv hwu hwv => not_mem_segment_of_gp hP.gp huv.1 hwu hwv, ?_⟩
  intro u v x y huv hxy hne z ⟨hz1, hz2⟩
  by_cases hshare : u = x ∨ u = y ∨ v = x ∨ v = y
  · rcases hshare with rfl | rfl | rfl | rfl
    · have hvy : v ≠ y := fun h => hne (by subst h; rfl)
      have hsub := segment_inter_shared_of_gp hP.gp huv.1 hvy hxy.1
      have hz_eq : z = P u := hsub ⟨hz1, hz2⟩
      simp [hz_eq]
    · have hvx : v ≠ x := fun h => hne (by subst h; exact Sym2.eq_swap)
      rw [segment_symm ℝ (P x) (P u)] at hz2
      have hz_eq : z = P u := segment_inter_shared_of_gp hP.gp huv.1 hvx hxy.1.symm ⟨hz1, hz2⟩
      simp [hz_eq]
    · have huy : u ≠ y := fun h => hne (by subst h; exact Sym2.eq_swap)
      rw [segment_symm ℝ (P u) (P v)] at hz1
      have hz_eq : z = P v := segment_inter_shared_of_gp hP.gp huv.1.symm huy hxy.1 ⟨hz1, hz2⟩
      simp [hz_eq]
    · have hux : u ≠ x := fun h => hne (by subst h; rfl)
      rw [segment_symm ℝ (P u) (P v)] at hz1
      rw [segment_symm ℝ (P x) (P v)] at hz2
      have hz_eq : z = P v := segment_inter_shared_of_gp hP.gp huv.1.symm hux hxy.1.symm ⟨hz1, hz2⟩
      simp [hz_eq]
  · exfalso
    push Not at hshare
    rcases hshare with ⟨hux, huy, hvx, hvy⟩
    -- Obtain triangles t₁, t₂ containing edges uv and xy respectively
    obtain ⟨t₁, ht₁, a, b, c, hab_eq, huv_t1, hpos1, hint1⟩ := hedge_tri huv
    obtain ⟨t₂, ht₂, d, e, f, hde_eq, hxy_t2, hpos2, hint2⟩ := hedge_tri hxy
    have hne_t : t₁ ≠ t₂ := by
      intro heq; subst heq
      have hsub4 : ({u, v, x, y} : Finset (Fin n)) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact huv_t1.1
        · exact huv_t1.2
        · exact hxy_t2.1
        · exact hxy_t2.2
      have hc4 : ({u, v, x, y} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.1]
        · simp [hvx, hvy]
        · simp [huv.1, hux, huy]
      have hc3 : ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)).card ≤ 3 := by
        calc ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)).card
            ≤ ({t₁.2.1, t₁.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      have hle := Finset.card_le_card hsub4
      omega
    have hne_ab_de : ∀ s1 s2 : Fin n, s1 ∈ ({a, b} : Set (Fin n)) → s2 ∈ ({d, e} : Set (Fin n)) → s1 ≠ s2 := by
      intro s1 s2 hs1 hs2
      rw [hab_eq] at hs1; rw [hde_eq] at hs2
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> assumption
    have hz_ab : z ∈ segment ℝ (P a) (P b) := by
      have h1 : a ∈ ({u, v} : Set (Fin n)) := hab_eq ▸ Set.mem_insert a {b}
      have h2 : b ∈ ({u, v} : Set (Fin n)) := hab_eq ▸ Set.mem_insert_of_mem a rfl
      have hab_ne : a ≠ b := fun h => by rw [h, orient_self_left] at hpos1; exact lt_irrefl 0 hpos1
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hab_ne rfl).elim
      · exact hz1
      · rwa [segment_symm]
      · exact (hab_ne rfl).elim
    have hz_de : z ∈ segment ℝ (P d) (P e) := by
      have h1 : d ∈ ({x, y} : Set (Fin n)) := hde_eq ▸ Set.mem_insert d {e}
      have h2 : e ∈ ({x, y} : Set (Fin n)) := hde_eq ▸ Set.mem_insert_of_mem d rfl
      have hde_ne : d ≠ e := fun h => by rw [h, orient_self_left] at hpos2; exact lt_irrefl 0 hpos2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hde_ne rfl).elim
      · exact hz2
      · rwa [segment_symm]
      · exact (hde_ne rfl).elim
    have hab_ne : a ≠ b := fun h => by rw [h, orient_self_left] at hpos1; exact lt_irrefl 0 hpos1
    have hde_ne : d ≠ e := fun h => by rw [h, orient_self_left] at hpos2; exact lt_irrefl 0 hpos2
    have had : a ≠ d := hne_ab_de a d (Or.inl rfl) (Or.inl rfl)
    have hae : a ≠ e := hne_ab_de a e (Or.inl rfl) (Or.inr rfl)
    have hbd : b ≠ d := hne_ab_de b d (Or.inr rfl) (Or.inl rfl)
    have hbe : b ≠ e := hne_ab_de b e (Or.inr rfl) (Or.inr rfl)
    -- z cannot be an endpoint of either segment by GeneralPosition
    have hz_open_ab : z ∈ openSegment ℝ (P a) (P b) := by
      rcases hz_ab with ⟨s1, s2, hs1, hs2, hss, hzeq⟩
      refine ⟨s1, s2, ?_, ?_, hss, hzeq⟩
      · rcases eq_or_lt_of_le hs1 with rfl | hp
        · exfalso
          have hzb : z = P b := by rw [← hzeq, show s2 = 1 by linarith]; simp
          exact not_mem_segment_of_gp hP.gp hde_ne hbd hbe (hzb ▸ hz_de)
        · exact hp
      · rcases eq_or_lt_of_le hs2 with rfl | hp
        · exfalso
          have hza : z = P a := by rw [← hzeq, show s1 = 1 by linarith]; simp
          exact not_mem_segment_of_gp hP.gp hde_ne had hae (hza ▸ hz_de)
        · exact hp
    have hz_open_de : z ∈ openSegment ℝ (P d) (P e) := by
      rcases hz_de with ⟨s1, s2, hs1, hs2, hss, hzeq⟩
      refine ⟨s1, s2, ?_, ?_, hss, hzeq⟩
      · rcases eq_or_lt_of_le hs1 with rfl | hp
        · exfalso
          have hze : z = P e := by rw [← hzeq, show s2 = 1 by linarith]; simp
          exact not_mem_segment_of_gp hP.gp hab_ne hae.symm hbe.symm (hze ▸ hz_ab)
        · exact hp
      · rcases eq_or_lt_of_le hs2 with rfl | hp
        · exfalso
          have hzd : z = P d := by rw [← hzeq, show s1 = 1 by linarith]; simp
          exact not_mem_segment_of_gp hP.gp hab_ne had.symm hbd.symm (hzd ▸ hz_ab)
        · exact hp
    -- At z: orient b c z > 0, orient c a z > 0, orient e f z > 0, orient f d z > 0,
    -- orient a b z = 0, orient d e z = 0!
    rcases hz_open_ab with ⟨s1, s2, hs1, hs2, hss, hzeq1⟩
    rcases hz_open_de with ⟨t1, t2, ht1, ht2, htt, hzeq2⟩
    have hab_z0 : orient (P a) (P b) z = 0 := by
      rw [← hzeq1, orient_add_smul _ _ (P a) (P b) s1 s2 hss, orient_self_outer, orient_self_right]; ring
    have hbc_z : 0 < orient (P b) (P c) z := by
      rw [← hzeq1, orient_add_smul _ _ (P a) (P b) s1 s2 hss, orient_self_outer, ← orient_cycle]; nlinarith
    have hca_z : 0 < orient (P c) (P a) z := by
      rw [← hzeq1, orient_add_smul _ _ (P a) (P b) s1 s2 hss, orient_self_right, orient_cycle]; nlinarith
    have hde_z0 : orient (P d) (P e) z = 0 := by
      rw [← hzeq2, orient_add_smul _ _ (P d) (P e) t1 t2 htt, orient_self_outer, orient_self_right]; ring
    have hef_z : 0 < orient (P e) (P f) z := by
      rw [← hzeq2, orient_add_smul _ _ (P d) (P e) t1 t2 htt, orient_self_outer, ← orient_cycle]; nlinarith
    have hfd_z : 0 < orient (P f) (P d) z := by
      rw [← hzeq2, orient_add_smul _ _ (P d) (P e) t1 t2 htt, orient_self_right, orient_cycle]; nlinarith
    -- Construct direction vector v_dir with strictly positive orient on both (a,b) and (d,e)!
    have hdet_ne : ((P b).1 - (P a).1) * ((P e).2 - (P d).2) -
        ((P b).2 - (P a).2) * ((P e).1 - (P d).1) ≠ 0 := by
      intro hpar
      -- Parallel lines sharing z means d lies on line ab, hence orient a b d = 0!
      have h0 : orient (P a) (P b) (P d) = 0 := by
        have h1 : orient (P a) (P b) (P e) - orient (P a) (P b) (P d) =
            ((P b).1 - (P a).1) * ((P e).2 - (P d).2) - ((P b).2 - (P a).2) * ((P e).1 - (P d).1) := by
          unfold orient; ring
        have hde_eq : orient (P a) (P b) (P e) = orient (P a) (P b) (P d) := by linarith
        have h2 : t1 * orient (P a) (P b) (P d) + t2 * orient (P a) (P b) (P e) = 0 := by
          rw [← orient_add_smul _ _ (P d) (P e) t1 t2 htt, hzeq2, hab_z0]
        rw [hde_eq] at h2
        nlinarith
      exact orient_ne_zero_gp hP.gp hab_ne hbd had h0
    let u₁ : ℝ × ℝ := if 0 < orient (P d) (P e) (z + (P b - P a)) then (P b - P a) else -(P b - P a)
    let u₂ : ℝ × ℝ := if 0 < orient (P a) (P b) (z + (P e - P d)) then (P e - P d) else -(P e - P d)
    let vdir : ℝ × ℝ := u₁ + u₂
    have hv_ab : 0 < orient (P a) (P b) (z + vdir) := by
      have hlin : ∀ w : ℝ × ℝ, orient (P a) (P b) (z + w) =
          ((P b).1 - (P a).1) * w.2 - ((P b).2 - (P a).2) * w.1 := by
        intro w; unfold orient at hab_z0 ⊢; simp only [Prod.fst_add, Prod.snd_add]; linarith
      have hu1_0 : ((P b).1 - (P a).1) * u₁.2 - ((P b).2 - (P a).2) * u₁.1 = 0 := by
        dsimp [u₁]; split_ifs <;> simp <;> ring
      have hu2_pos : 0 < ((P b).1 - (P a).1) * u₂.2 - ((P b).2 - (P a).2) * u₂.1 := by
        dsimp [u₂]
        by_cases hc : 0 < orient (P a) (P b) (z + (P e - P d))
        · rw [if_pos hc]; rw [hlin] at hc; exact hc
        · rw [if_neg hc]; rw [hlin] at hc
          have hne : ((P b).1 - (P a).1) * (P e - P d).2 - ((P b).2 - (P a).2) * (P e - P d).1 ≠ 0 := hdet_ne
          simp only [Prod.snd_neg, Prod.fst_neg]; linarith [lt_or_gt_of_ne hne |>.resolve_right hc]
      rw [hlin]
      simp only [vdir, Prod.fst_add, Prod.snd_add]; linarith
    have hv_de : 0 < orient (P d) (P e) (z + vdir) := by
      have hlin : ∀ w : ℝ × ℝ, orient (P d) (P e) (z + w) =
          ((P e).1 - (P d).1) * w.2 - ((P e).2 - (P d).2) * w.1 := by
        intro w; unfold orient at hde_z0 ⊢; simp only [Prod.fst_add, Prod.snd_add]; linarith
      have hu2_0 : ((P e).1 - (P d).1) * u₂.2 - ((P e).2 - (P d).2) * u₂.1 = 0 := by
        dsimp [u₂]; split_ifs <;> simp <;> ring
      have hu1_pos : 0 < ((P e).1 - (P d).1) * u₁.2 - ((P e).2 - (P d).2) * u₁.1 := by
        dsimp [u₁]
        by_cases hc : 0 < orient (P d) (P e) (z + (P b - P a))
        · rw [if_pos hc]; rw [hlin] at hc; exact hc
        · rw [if_neg hc]; rw [hlin] at hc
          have hne : ((P e).1 - (P d).1) * (P b - P a).2 - ((P e).2 - (P d).2) * (P b - P a).1 ≠ 0 := by
            intro h; apply hdet_ne; simp only [Prod.fst_sub, Prod.snd_sub] at h; linarith
          simp only [Prod.snd_neg, Prod.fst_neg]; linarith [lt_or_gt_of_ne hne |>.resolve_right hc]
      rw [hlin]
      simp only [vdir, Prod.fst_add, Prod.snd_add]; linarith
    -- Move ε > 0 along vdir into BOTH triInt a b c and triInt d e f!
    obtain ⟨r1, hr1, hb1⟩ := orient_pos_on_box hbc_z
    obtain ⟨r2, hr2, hb2⟩ := orient_pos_on_box hca_z
    obtain ⟨r3, hr3, hb3⟩ := orient_pos_on_box hef_z
    obtain ⟨r4, hr4, hb4⟩ := orient_pos_on_box hfd_z
    let R := min (min r1 r2) (min r3 r4)
    have hR : 0 < R := lt_min (lt_min hr1 hr2) (lt_min hr3 hr4)
    let M := |vdir.1| + |vdir.2| + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let eps := R / (2 * M)
    have heps : 0 < eps := div_pos hR (by linarith)
    let y' := z + eps • vdir
    have hy'1 : |y'.1 - z.1| < R := by
      have : y'.1 - z.1 = eps * vdir.1 := by dsimp [y']; ring
      rw [this, abs_mul, abs_of_pos heps]
      have : |vdir.1| < M := by dsimp [M]; linarith [abs_nonneg vdir.2]
      calc eps * |vdir.1| < eps * M := mul_lt_mul_of_pos_left this heps
        _ = R / 2 := by dsimp [eps]; field_simp [hM.ne']
        _ < R := by linarith
    have hy'2 : |y'.2 - z.2| < R := by
      have : y'.2 - z.2 = eps * vdir.2 := by dsimp [y']; ring
      rw [this, abs_mul, abs_of_pos heps]
      have : |vdir.2| < M := by dsimp [M]; linarith [abs_nonneg vdir.1]
      calc eps * |vdir.2| < eps * M := mul_lt_mul_of_pos_left this heps
        _ = R / 2 := by dsimp [eps]; field_simp [hM.ne']
        _ < R := by linarith
    have hy'_ab : 0 < orient (P a) (P b) y' := by
      have hlin : orient (P a) (P b) y' - eps * orient (P a) (P b) (z + vdir) =
          (1 - eps) * orient (P a) (P b) z := by
        unfold orient; dsimp [y']; ring
      have : orient (P a) (P b) y' = eps * orient (P a) (P b) (z + vdir) := by
        rw [hab_z0] at hlin; linarith
      rw [this]; exact mul_pos heps hv_ab
    have hy'_de : 0 < orient (P d) (P e) y' := by
      have hlin : orient (P d) (P e) y' - eps * orient (P d) (P e) (z + vdir) =
          (1 - eps) * orient (P d) (P e) z := by
        unfold orient; dsimp [y']; ring
      have : orient (P d) (P e) y' = eps * orient (P d) (P e) (z + vdir) := by
        rw [hde_z0] at hlin; linarith
      rw [this]; exact mul_pos heps hv_de
    have hy'_t1 : y' ∈ triInt (P t₁.1) (P t₁.2.1) (P t₁.2.2) := by
      rw [← hint1]
      exact ⟨hy'_ab,
        hb1 y' (lt_of_lt_of_le hy'1 (le_trans (min_le_left _ _) (min_le_left _ _)))
               (lt_of_lt_of_le hy'2 (le_trans (min_le_left _ _) (min_le_left _ _))),
        hb2 y' (lt_of_lt_of_le hy'1 (le_trans (min_le_left _ _) (min_le_right _ _)))
               (lt_of_lt_of_le hy'2 (le_trans (min_le_left _ _) (min_le_right _ _)))⟩
    have hy'_t2 : y' ∈ triInt (P t₂.1) (P t₂.2.1) (P t₂.2.2) := by
      rw [← hint2]
      exact ⟨hy'_de,
        hb3 y' (lt_of_lt_of_le hy'1 (le_trans (min_le_right _ _) (min_le_left _ _)))
               (lt_of_lt_of_le hy'2 (le_trans (min_le_right _ _) (min_le_left _ _))),
        hb4 y' (lt_of_lt_of_le hy'1 (le_trans (min_le_right _ _) (min_le_right _ _)))
               (lt_of_lt_of_le hy'2 (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
    exact Set.disjoint_left.mp (hdisj t₁ ht₁ t₂ ht₂ hne_t) hy'_t1 hy'_t2

private lemma triComplex_max {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩))
    (hvert : ∀ w : Fin n, ∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) :
    ∀ u v : Fin n, u ≠ v → ¬ (graphOf T).Adj u v →
      ¬ IsPlaneDrawing (graphOf T ⊔ SimpleGraph.edge u v) P := by
  classical
  have hcover := triComplex_cover hh3 hhn hP T hpos hcancel
  have hempty := triComplex_empty hh3 hhn hP T hpos hcancel hvert
  intro u v huv hnadj hadd
  -- Find a triangle t in T containing u and a point x_s on openSegment (P u) (P v)
  let Tnot : Finset (Fin n × Fin n × Fin n) :=
    T.filter (fun t => u ≠ t.1 ∧ u ≠ t.2.1 ∧ u ≠ t.2.2)
  have hs_avoid : ∀ t ∈ Tnot, ∃ st > 0, ∀ s : ℝ, 0 < s → s < st →
      (1 - s) • P u + s • P v ∉ convexHull ℝ ({P t.1, P t.2.1, P t.2.2} : Set (ℝ × ℝ)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htT, hu1, hu2, hu3⟩
    have hnot := hempty t htT u hu1 hu2 hu3
    rw [mem_convexHull_tri_iff (hpos t htT)] at hnot
    push Not at hnot
    have hside : ∀ p q : ℝ × ℝ, orient p q (P u) < 0 →
        ∃ st > 0, ∀ s : ℝ, 0 < s → s < st → orient p q ((1 - s) • P u + s • P v) < 0 := by
      intro p q hneg
      by_cases hle : orient p q (P v) ≤ orient p q (P u)
      · refine ⟨1, by norm_num, fun s hs0 hs1 => ?_⟩
        rw [orient_add_smul p q (P u) (P v) (1 - s) s (by ring)]; nlinarith
      · push Not at hle
        refine ⟨(-orient p q (P u)) / (orient p q (P v) - orient p q (P u)),
          div_pos (by linarith) (by linarith), fun s hs0 hs1 => ?_⟩
        rw [orient_add_smul p q (P u) (P v) (1 - s) s (by ring)]
        have hmul := (lt_div_iff₀ (show 0 < orient p q (P v) - orient p q (P u) by linarith)).mp hs1
        linarith
    by_cases h1 : orient (P t.1) (P t.2.1) (P u) < 0
    · obtain ⟨st, hst, hs⟩ := hside (P t.1) (P t.2.1) h1
      exact ⟨st, hst, fun s h0 hlt hm => by linarith [hs s h0 hlt, ((mem_convexHull_tri_iff (hpos t htT)).mp hm).1]⟩
    · push Not at h1
      by_cases h2 : orient (P t.2.1) (P t.2.2) (P u) < 0
      · obtain ⟨st, hst, hs⟩ := hside (P t.2.1) (P t.2.2) h2
        exact ⟨st, hst, fun s h0 hlt hm => by linarith [hs s h0 hlt, ((mem_convexHull_tri_iff (hpos t htT)).mp hm).2.1]⟩
      · push Not at h2
        obtain ⟨st, hst, hs⟩ := hside (P t.2.2) (P t.1) (hnot h1 h2)
        exact ⟨st, hst, fun s h0 hlt hm => by linarith [hs s h0 hlt, ((mem_convexHull_tri_iff (hpos t htT)).mp hm).2.2]⟩
  choose sf hsf_pos hsf_out using hs_avoid
  have hs_ex : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ t ∈ Tnot, (1 - s) • P u + s • P v ∉ convexHull ℝ ({P t.1, P t.2.1, P t.2.2} : Set (ℝ × ℝ)) := by
    by_cases hne : Tnot = ∅
    · exact ⟨1 / 2, by norm_num, by norm_num, fun t ht => by rw [hne] at ht; exact (Finset.notMem_empty t ht).elim⟩
    · have hTne : Tnot.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      let ss : Finset ℝ := Tnot.attach.image (fun t => sf t.1 t.2)
      have hss_ne : ss.Nonempty := hTne.attach.image _
      let s0 := min (1 / 2 : ℝ) ((ss.min' hss_ne) / 2)
      have hm_pos : 0 < ss.min' hss_ne := by
        rcases Finset.mem_image.mp (Finset.min'_mem ss hss_ne) with ⟨⟨t, ht⟩, _, hEq⟩
        rw [← hEq]; exact hsf_pos t ht
      refine ⟨s0, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num),
        fun t ht => hsf_out t ht s0 (lt_min (by norm_num) (by linarith)) ?_⟩
      have hle : ss.min' hss_ne ≤ sf t ht :=
        Finset.min'_le ss _ (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)
      have hlt : s0 ≤ (ss.min' hss_ne) / 2 := min_le_right _ _
      linarith
  obtain ⟨s, hs0, hs1, hnot_Tnot⟩ := hs_ex
  let xs := (1 - s) • P u + s • P v
  have hxs_ch : xs ∈ convexHull ℝ (Set.range P) :=
    convex_convexHull ℝ (Set.range P) (subset_convexHull ℝ _ ⟨u, rfl⟩)
      (subset_convexHull ℝ _ ⟨v, rfl⟩) (by linarith) hs0.le (by ring)
  obtain ⟨t, htT, hxs_t⟩ := hcover xs hxs_ch
  have hu_t : u = t.1 ∨ u = t.2.1 ∨ u = t.2.2 := by
    by_contra hnu
    push Not at hnu
    exact hnot_Tnot t (Finset.mem_filter.mpr ⟨htT, hnu⟩) hxs_t
  -- Rotate triangle t so that a = u and (a, b, c) is CCW
  have hex_rot : ∃ b c : Fin n, 0 < orient (P u) (P b) (P c) ∧
      (graphOf T).Adj b c ∧ v ≠ b ∧ v ≠ c ∧
      xs ∈ convexHull ℝ ({P u, P b, P c} : Set (ℝ × ℝ)) ∧
      P v ∉ convexHull ℝ ({P u, P b, P c} : Set (ℝ × ℝ)) := by
    have hpt := hpos t htT
    have h12 : t.1 ≠ t.2.1 := fun h => by rw [h, orient_self_left] at hpt; exact lt_irrefl 0 hpt
    have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hpt; exact lt_irrefl 0 hpt
    have h31 : t.2.2 ≠ t.1 := fun h => by rw [h, orient_self_outer] at hpt; exact lt_irrefl 0 hpt
    have hv_not : v ≠ t.1 ∧ v ≠ t.2.1 ∧ v ≠ t.2.2 :=
      ⟨fun hv_eq => hnadj ⟨huv, t, htT, hu_t, Or.inl hv_eq⟩,
       fun hv_eq => hnadj ⟨huv, t, htT, hu_t, Or.inr (Or.inl hv_eq)⟩,
       fun hv_eq => hnadj ⟨huv, t, htT, hu_t, Or.inr (Or.inr hv_eq)⟩⟩
    have hv_out_t := hempty t htT v hv_not.1 hv_not.2.1 hv_not.2.2
    rcases hu_t with rfl | rfl | rfl
    · exact ⟨t.2.1, t.2.2, hpt, ⟨h23, t, htT, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩,
        hv_not.2.1, hv_not.2.2, hxs_t, hv_out_t⟩
    · refine ⟨t.2.2, t.1, by rw [← orient_cycle]; exact hpt,
        ⟨h31, t, htT, Or.inr (Or.inr rfl), Or.inl rfl⟩, hv_not.2.2, hv_not.1, ?_, ?_⟩
      · convert hxs_t using 2; ext z; simp [or_comm, or_left_comm]
      · convert hv_out_t using 3; ext z; simp [or_comm, or_left_comm]
    · refine ⟨t.1, t.2.1, by rw [orient_cycle]; exact hpt,
        ⟨h12, t, htT, Or.inl rfl, Or.inr (Or.inl rfl)⟩, hv_not.1, hv_not.2.1, ?_, ?_⟩
      · convert hxs_t using 2; ext z; simp [or_comm, or_left_comm]
      · convert hv_out_t using 3; ext z; simp [or_comm, or_left_comm]
  obtain ⟨b, c, hpos_ubc, hbc_adj, hvb, hvc, hxs_ubc, hv_out_ubc⟩ := hex_rot
  have hub : u ≠ b := fun h => by rw [h, orient_self_left] at hpos_ubc; exact lt_irrefl 0 hpos_ubc
  have huc : u ≠ c := fun h => by rw [h, orient_self_outer] at hpos_ubc; exact lt_irrefl 0 hpos_ubc
  have hxs_in := (mem_convexHull_tri_iff hpos_ubc).mp hxs_ubc
  have hv_ub_ge : 0 ≤ orient (P u) (P b) (P v) := by
    have h1 := hxs_in.1
    dsimp [xs] at h1
    rw [orient_add_smul _ _ (P u) (P v) (1 - s) s (by ring), orient_self_outer] at h1
    nlinarith
  have hv_cu_ge : 0 ≤ orient (P c) (P u) (P v) := by
    have h3 := hxs_in.2.2
    dsimp [xs] at h3
    rw [orient_add_smul _ _ (P u) (P v) (1 - s) s (by ring), orient_self_right] at h3
    nlinarith
  have hv_ub : 0 < orient (P u) (P b) (P v) :=
    lt_of_le_of_ne hv_ub_ge (Ne.symm (orient_ne_zero_gp hP.gp hub hvb.symm huv))
  have hv_cu : 0 < orient (P c) (P u) (P v) :=
    lt_of_le_of_ne hv_cu_ge (Ne.symm (orient_ne_zero_gp hP.gp huc.symm huv hvc.symm))
  have hv_bc : orient (P b) (P c) (P v) < 0 := by
    have hne_v : orient (P b) (P c) (P v) ≠ 0 := orient_ne_zero_gp hP.gp hbc_adj.1 hvc.symm hvb.symm
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · exact hlt
    · exfalso
      exact hv_out_ubc ((mem_convexHull_tri_iff hpos_ubc).mpr ⟨hv_ub.le, hgt.le, hv_cu.le⟩)
  -- Strict crossing of segment (P u) (P v) and segment (P b) (P c)
  obtain ⟨z, hz_bc, hz_uv⟩ := seg_strict_cross_exists
    (a := P b) (b := P c) (c := P u) (d := P v)
    (by rw [← orient_cycle]; exact hpos_ubc) hv_bc
    (by rw [orient_swap]; exact neg_lt_zero.mpr hv_ub)
    (by rw [← orient_cycle]; exact hv_cu)
  have huv_sup : (graphOf T ⊔ SimpleGraph.edge u v).Adj u v :=
    Or.inr ⟨Set.mem_singleton _, huv⟩
  have hbc_sup : (graphOf T ⊔ SimpleGraph.edge u v).Adj b c := Or.inl hbc_adj
  have hne_e : s(u, v) ≠ s(b, c) := by
    intro heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hub rfl
    · exact huc rfl
  have hz_mem := hadd.2.2 u v b c huv_sup hbc_sup hne_e
    ⟨openSegment_subset_segment ℝ _ _ hz_uv, openSegment_subset_segment ℝ _ _ hz_bc⟩
  rcases hz_mem with ⟨h1 | h1, h2 | h2⟩
  · exact hub (hP.gp.1 (h1.symm.trans h2))
  · exact huc (hP.gp.1 (h1.symm.trans h2))
  · exact hvb (hP.gp.1 (h1.symm.trans h2))
  · exact hvc (hP.gp.1 (h1.symm.trans h2))

private lemma triComplex_face {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩))
    (hvert : ∀ w : Fin n, ∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) :
    ∀ a b c : Fin n, Face P (graphOf T) a b c ↔
      ∃ t ∈ T, ({a, b, c} : Finset (Fin n)) = {t.1, t.2.1, t.2.2} := by
  classical
  have hcover := triComplex_cover hh3 hhn hP T hpos hcancel
  have hempty := triComplex_empty hh3 hhn hP T hpos hcancel hvert
  have hdraw := triComplex_isPlaneDrawing hh3 hhn hP T hpos hcancel
  intro a b c
  constructor
  · intro hface
    rcases hface with ⟨hab, hbc, hac, hf_emp⟩
    -- Orient (a, b, c) positively
    have hne_o : orient (P a) (P b) (P c) ≠ 0 := orient_ne_zero_gp hP.gp hab.1 hbc.1 hac.1
    -- Centroid m of (a, b, c) lies in conv(range P), hence in some t in T
    let m : ℝ × ℝ := (((P a).1 + (P b).1 + (P c).1) / 3, ((P a).2 + (P b).2 + (P c).2) / 3)
    have hm_abc : m ∈ convexHull ℝ ({P a, P b, P c} : Set (ℝ × ℝ)) := by
      rcases lt_or_gt_of_ne hne_o with hneg | hpos_abc
      · have hpos_acb : 0 < orient (P a) (P c) (P b) := by rw [orient_swap]; linarith
        have hset : ({P a, P b, P c} : Set (ℝ × ℝ)) = {P a, P c, P b} := by ext z; simp [or_comm]
        rw [hset, mem_convexHull_tri_iff hpos_acb]
        refine ⟨?_, ?_, ?_⟩
        · have : orient (P a) (P c) m = orient (P a) (P c) (P b) / 3 := by unfold orient; dsimp [m]; ring
          linarith
        · have : orient (P c) (P b) m = orient (P a) (P c) (P b) / 3 := by unfold orient; dsimp [m]; ring
          linarith
        · have : orient (P b) (P a) m = orient (P a) (P c) (P b) / 3 := by unfold orient; dsimp [m]; ring
          linarith
      · rw [mem_convexHull_tri_iff hpos_abc]
        refine ⟨?_, ?_, ?_⟩
        · have : orient (P a) (P b) m = orient (P a) (P b) (P c) / 3 := by unfold orient; dsimp [m]; ring
          linarith
        · have : orient (P b) (P c) m = orient (P a) (P b) (P c) / 3 := by unfold orient; dsimp [m]; ring
          linarith
        · have : orient (P c) (P a) m = orient (P a) (P b) (P c) / 3 := by unfold orient; dsimp [m]; ring
          linarith
    have hm_ch : m ∈ convexHull ℝ (Set.range P) :=
      convexHull_mono (by rintro z (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩) hm_abc
    obtain ⟨t, htT, hm_t⟩ := hcover m hm_ch
    refine ⟨t, htT, ?_⟩
    -- Prove every vertex x in {a, b, c} belongs to {t.1, t.2.1, t.2.2}
    have hsub : ∀ x : Fin n, (x = a ∨ x = b ∨ x = c) → (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) := by
      intro x hx_abc
      by_contra hx_not_t
      push Not at hx_not_t
      have hx_out : P x ∉ convexHull ℝ ({P t.1, P t.2.1, P t.2.2} : Set (ℝ × ℝ)) :=
        hempty t htT x hx_not_t.1 hx_not_t.2.1 hx_not_t.2.2
      obtain ⟨r, hr0, hr1, hz_side⟩ := exit_tri_side (hpos t htT) hm_t hx_out
      let z := (1 - r) • m + r • P x
      -- z lies strictly inside triInt of (a, b, c) (oriented positively)
      have hpos_ord : ∃ p₁ p₂ p₃ : Fin n, ({p₁, p₂, p₃} : Set (Fin n)) = {a, b, c} ∧
          0 < orient (P p₁) (P p₂) (P p₃) ∧
          (graphOf T).Adj p₁ p₂ ∧ (graphOf T).Adj p₂ p₃ ∧ (graphOf T).Adj p₃ p₁ ∧
          m = (((P p₁).1 + (P p₂).1 + (P p₃).1) / 3, ((P p₁).2 + (P p₂).2 + (P p₃).2) / 3) := by
        rcases lt_or_gt_of_ne hne_o with hneg | hpos_abc
        · exact ⟨a, c, b, by ext q; simp [or_comm],
            by rw [orient_swap]; linarith, hac, hbc.symm, hab.symm, by ext <;> dsimp [m] <;> ring⟩
        · exact ⟨a, b, c, rfl, hpos_abc, hab, hbc, hac.symm, rfl⟩
      obtain ⟨p₁, p₂, p₃, hset_p, hpos_p, hp12, hp23, hp31, hm_eq⟩ := hpos_ord
      have hx_p : x = p₁ ∨ x = p₂ ∨ x = p₃ := by
        have : x ∈ ({p₁, p₂, p₃} : Set (Fin n)) := hset_p.symm ▸ (by simpa using hx_abc)
        simpa using this
      have hm_strict : m ∈ triInt (P p₁) (P p₂) (P p₃) := by
        rw [hm_eq]
        refine ⟨?_, ?_, ?_⟩
        · have : orient (P p₁) (P p₂) (((P p₁).1 + (P p₂).1 + (P p₃).1) / 3,
              ((P p₁).2 + (P p₂).2 + (P p₃).2) / 3) = orient (P p₁) (P p₂) (P p₃) / 3 := by unfold orient; ring
          linarith
        · have : orient (P p₂) (P p₃) (((P p₁).1 + (P p₂).1 + (P p₃).1) / 3,
              ((P p₁).2 + (P p₂).2 + (P p₃).2) / 3) = orient (P p₁) (P p₂) (P p₃) / 3 := by unfold orient; ring
          linarith
        · have : orient (P p₃) (P p₁) (((P p₁).1 + (P p₂).1 + (P p₃).1) / 3,
              ((P p₁).2 + (P p₂).2 + (P p₃).2) / 3) = orient (P p₁) (P p₂) (P p₃) / 3 := by unfold orient; ring
          linarith
      have hz_strict : z ∈ triInt (P p₁) (P p₂) (P p₃) := by
        have hx_ge : 0 ≤ orient (P p₁) (P p₂) (P x) ∧ 0 ≤ orient (P p₂) (P p₃) (P x) ∧
            0 ≤ orient (P p₃) (P p₁) (P x) := by
          rcases hx_p with rfl | rfl | rfl
          · exact ⟨by rw [orient_self_outer], by rw [← orient_cycle]; exact hpos_p.le, by rw [orient_self_right]⟩
          · exact ⟨by rw [orient_self_right], by rw [orient_self_outer], by rw [orient_cycle]; exact hpos_p.le⟩
          · exact ⟨hpos_p.le, by rw [orient_self_right], by rw [orient_self_outer]⟩
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [z] <;> rw [orient_add_smul _ _ m (P x) (1 - r) r (by ring)]
        · nlinarith [hm_strict.1, hx_ge.1]
        · nlinarith [hm_strict.2.1, hx_ge.2.1]
        · nlinarith [hm_strict.2.2, hx_ge.2.2]
      -- z lies on some side (u, v) of t; that edge is in graphOf T
      have hside_edge : ∃ u v : Fin n, (graphOf T).Adj u v ∧ z ∈ segment ℝ (P u) (P v) := by
        have hpt := hpos t htT
        have h12 : t.1 ≠ t.2.1 := fun h => by rw [h, orient_self_left] at hpt; exact lt_irrefl 0 hpt
        have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hpt; exact lt_irrefl 0 hpt
        have h31 : t.2.2 ≠ t.1 := fun h => by rw [h, orient_self_outer] at hpt; exact lt_irrefl 0 hpt
        rcases hz_side with h1 | h2 | h3
        · exact ⟨t.1, t.2.1, ⟨h12, t, htT, Or.inl rfl, Or.inr (Or.inl rfl)⟩, h1⟩
        · exact ⟨t.2.1, t.2.2, ⟨h23, t, htT, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, h2⟩
        · exact ⟨t.2.2, t.1, ⟨h31, t, htT, Or.inr (Or.inr rfl), Or.inl rfl⟩, h3⟩
      obtain ⟨u, v, huv_adj, hz_uv⟩ := hside_edge
      -- At least one of u, v is outside {p₁, p₂, p₃}, else segment (P u) (P v) is a boundary of p₁p₂p₃
      have hex_out : (u ≠ p₁ ∧ u ≠ p₂ ∧ u ≠ p₃) ∨ (v ≠ p₁ ∧ v ≠ p₂ ∧ v ≠ p₃) := by
        by_contra hboth
        push Not at hboth
        have hu_p : u = p₁ ∨ u = p₂ ∨ u = p₃ := by
          by_cases h1 : u = p₁
          · exact Or.inl h1
          · by_cases h2 : u = p₂
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (hboth.1 h1 h2))
        have hv_p : v = p₁ ∨ v = p₂ ∨ v = p₃ := by
          by_cases h1 : v = p₁
          · exact Or.inl h1
          · by_cases h2 : v = p₂
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (hboth.2 h1 h2))
        rcases hz_uv with ⟨s1, s2, hs1, hs2, hss, hzeq⟩
        rcases hu_p with hu1 | hu2 | hu3 <;> rcases hv_p with hv1 | hv2 | hv3
        · rw [hu1, hv1] at huv_adj; exact huv_adj.1 rfl
        · rw [hu1, hv2] at hzeq
          have h0 : orient (P p₁) (P p₂) z = 0 := by
            rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_outer, orient_self_right]; ring
          exact hz_strict.1.ne' h0
        · rw [hu1, hv3] at hzeq
          have h0 : orient (P p₃) (P p₁) z = 0 := by
            rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_right, orient_self_outer]; ring
          exact hz_strict.2.2.ne' h0
        · rw [hu2, hv1] at hzeq
          have h0 : orient (P p₁) (P p₂) z = 0 := by
            rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_right, orient_self_outer]; ring
          exact hz_strict.1.ne' h0
        · rw [hu2, hv2] at huv_adj; exact huv_adj.1 rfl
        · rw [hu2, hv3] at hzeq
          have h0 : orient (P p₂) (P p₃) z = 0 := by
            rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_outer, orient_self_right]; ring
          exact hz_strict.2.1.ne' h0
        · rw [hu3, hv1] at hzeq
          have h0 : orient (P p₃) (P p₁) z = 0 := by
            rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_outer, orient_self_right]; ring
          exact hz_strict.2.2.ne' h0
        · rw [hu3, hv2] at hzeq
          have h0 : orient (P p₂) (P p₃) z = 0 := by
            rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_right, orient_self_outer]; ring
          exact hz_strict.2.1.ne' h0
        · rw [hu3, hv3] at huv_adj; exact huv_adj.1 rfl
      -- Pick endpoint d ∈ {u, v} outside {p₁, p₂, p₃}; exit (p₁, p₂, p₃) from z toward P d
      have hcontra_of_out : ∀ d e : Fin n, (graphOf T).Adj d e → z ∈ segment ℝ (P d) (P e) →
          d ≠ p₁ → d ≠ p₂ → d ≠ p₃ → False := by
        intro d e hde hz_de hd1 hd2 hd3
        have hd_not_abc : d ≠ a ∧ d ≠ b ∧ d ≠ c := by
          have : d ∉ ({a, b, c} : Set (Fin n)) := by rw [← hset_p]; simp [hd1, hd2, hd3]
          simpa [not_or] using this
        have hd_out : P d ∉ convexHull ℝ ({P p₁, P p₂, P p₃} : Set (ℝ × ℝ)) := by
          have hsetP : ({P p₁, P p₂, P p₃} : Set (ℝ × ℝ)) = {P a, P b, P c} := by
            ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            have h1 := Set.ext_iff.mp hset_p p₁
            have h2 := Set.ext_iff.mp hset_p p₂
            have h3 := Set.ext_iff.mp hset_p p₃
            have ha' := Set.ext_iff.mp hset_p a
            have hb' := Set.ext_iff.mp hset_p b
            have hc' := Set.ext_iff.mp hset_p c
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, true_iff, iff_true] at h1 h2 h3 ha' hb' hc'
            constructor
            · rintro (rfl | rfl | rfl)
              · rcases h1 with rfl | rfl | rfl <;> simp
              · rcases h2 with rfl | rfl | rfl <;> simp
              · rcases h3 with rfl | rfl | rfl <;> simp
            · rintro (rfl | rfl | rfl)
              · rcases ha' with rfl | rfl | rfl <;> simp
              · rcases hb' with rfl | rfl | rfl <;> simp
              · rcases hc' with rfl | rfl | rfl <;> simp
          rw [hsetP]
          exact hf_emp d hd_not_abc.1 hd_not_abc.2.1 hd_not_abc.2.2
        have hz_ch : z ∈ convexHull ℝ ({P p₁, P p₂, P p₃} : Set (ℝ × ℝ)) :=
          (mem_convexHull_tri_iff hpos_p).mpr ⟨hz_strict.1.le, hz_strict.2.1.le, hz_strict.2.2.le⟩
        obtain ⟨r', hr'0, hr'1, hw_side⟩ := exit_tri_side hpos_p hz_ch hd_out
        let w := (1 - r') • z + r' • P d
        have hr'pos : 0 < r' := by
          rcases eq_or_lt_of_le hr'0 with rfl | hp
          · exfalso
            simp only [sub_zero, one_smul, zero_smul, add_zero] at hw_side
            rcases hw_side with ⟨s1, s2, _, _, hss, hzeq⟩ | ⟨s1, s2, _, _, hss, hzeq⟩ | ⟨s1, s2, _, _, hss, hzeq⟩
            · have h0 : orient (P p₁) (P p₂) z = 0 := by
                rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_outer, orient_self_right]; ring
              exact hz_strict.1.ne' h0
            · have h0 : orient (P p₂) (P p₃) z = 0 := by
                rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_outer, orient_self_right]; ring
              exact hz_strict.2.1.ne' h0
            · have h0 : orient (P p₃) (P p₁) z = 0 := by
                rw [← hzeq, orient_add_smul _ _ _ _ s1 s2 hss, orient_self_outer, orient_self_right]; ring
              exact hz_strict.2.2.ne' h0
          · exact hp
        have hw_open_de : w ∈ openSegment ℝ (P d) (P e) := by
          rcases hz_de with ⟨s1, s2, hs1, hs2, hss, hzeq⟩
          have hs2_pos : 0 < s2 := by
            rcases eq_or_lt_of_le hs2 with rfl | hp
            · exfalso
              have hzd : z = P d := by rw [← hzeq, show s1 = 1 by linarith]; simp
              exact hd_out (hzd ▸ hz_ch)
            · exact hp
          refine ⟨(1 - r') * s1 + r', (1 - r') * s2, by nlinarith, by nlinarith, by nlinarith, ?_⟩
          dsimp [w]; rw [← hzeq]; ext <;> simp <;> ring
        have hw_seg_de : w ∈ segment ℝ (P d) (P e) := openSegment_subset_segment ℝ _ _ hw_open_de
        have hcross_side : ∀ q₁ q₂ : Fin n, (graphOf T).Adj q₁ q₂ → d ≠ q₁ → d ≠ q₂ →
            w ∈ segment ℝ (P q₁) (P q₂) → False := by
          intro q₁ q₂ hq12 hdq1 hdq2 hw_q
          have hne_s : s(d, e) ≠ s(q₁, q₂) := by
            intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hdq1 rfl
            · exact hdq2 rfl
          have hmem := hdraw.2.2 d e q₁ q₂ hde hq12 hne_s ⟨hw_seg_de, hw_q⟩
          rcases hmem with ⟨hw1 | hw1, _⟩
          · rcases hw_open_de with ⟨a1, a2, _, ha2, haa, hweq⟩
            rw [hw1] at hweq
            have hde_eq : P e = P d := by
              have hfx := congrArg Prod.fst hweq
              have hfy := congrArg Prod.snd hweq
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfx hfy
              have ha1' : a1 = 1 - a2 := by linarith
              rw [ha1'] at hfx hfy
              ext
              · have : a2 * ((P e).1 - (P d).1) = 0 := by linarith
                linarith [(mul_eq_zero.mp this).resolve_left ha2.ne']
              · have : a2 * ((P e).2 - (P d).2) = 0 := by linarith
                linarith [(mul_eq_zero.mp this).resolve_left ha2.ne']
            exact hde.1 (hP.gp.1 hde_eq.symm)
          · rcases hw_open_de with ⟨a1, a2, ha1, _, haa, hweq⟩
            rw [hw1] at hweq
            have hde_eq : P d = P e := by
              have hfx := congrArg Prod.fst hweq
              have hfy := congrArg Prod.snd hweq
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfx hfy
              have ha2' : a2 = 1 - a1 := by linarith
              rw [ha2'] at hfx hfy
              ext
              · have : a1 * ((P d).1 - (P e).1) = 0 := by linarith
                linarith [(mul_eq_zero.mp this).resolve_left ha1.ne']
              · have : a1 * ((P d).2 - (P e).2) = 0 := by linarith
                linarith [(mul_eq_zero.mp this).resolve_left ha1.ne']
            exact hde.1 (hP.gp.1 hde_eq)
        rcases hw_side with h1 | h2 | h3
        · exact hcross_side p₁ p₂ hp12 hd1 hd2 h1
        · exact hcross_side p₂ p₃ hp23 hd2 hd3 h2
        · exact hcross_side p₃ p₁ hp31 hd3 hd1 h3
      rcases hex_out with ⟨hu1, hu2, hu3⟩ | ⟨hv1, hv2, hv3⟩
      · exact hcontra_of_out u v huv_adj hz_uv hu1 hu2 hu3
      · exact hcontra_of_out v u huv_adj.symm (segment_symm ℝ (P u) (P v) ▸ hz_uv) hv1 hv2 hv3
    have hcard_abc : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.1]
      simp [hab.1, hac.1]
    have hpt := hpos t htT
    have h12 : t.1 ≠ t.2.1 := fun h => by rw [h, orient_self_left] at hpt; exact lt_irrefl 0 hpt
    have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hpt; exact lt_irrefl 0 hpt
    have h31 : t.2.2 ≠ t.1 := fun h => by rw [h, orient_self_outer] at hpt; exact lt_irrefl 0 hpt
    have hcard_t : ({t.1, t.2.1, t.2.2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h31.symm]
    have hsub_fin : ({a, b, c} : Finset (Fin n)) ⊆ {t.1, t.2.1, t.2.2} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      exact hsub x hx
    exact Finset.eq_of_subset_of_card_le hsub_fin (by omega)
  · rintro ⟨t, htT, heq⟩
    have hpt := hpos t htT
    have h12 : t.1 ≠ t.2.1 := fun h => by rw [h, orient_self_left] at hpt; exact lt_irrefl 0 hpt
    have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hpt; exact lt_irrefl 0 hpt
    have h31 : t.2.2 ≠ t.1 := fun h => by rw [h, orient_self_outer] at hpt; exact lt_irrefl 0 hpt
    have hcard_t : ({t.1, t.2.1, t.2.2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h31.symm]
    have hcard_abc : ({a, b, c} : Finset (Fin n)).card = 3 := heq ▸ hcard_t
    have hab_ne : a ≠ b := by
      intro h; subst h
      have : ({a, a, c} : Finset (Fin n)).card ≤ 2 := by
        calc ({a, a, c} : Finset (Fin n)).card = ({a, c} : Finset (Fin n)).card := by congr 1; ext; simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hbc_ne : b ≠ c := by
      intro h; subst h
      have : ({a, b, b} : Finset (Fin n)).card ≤ 2 := by
        calc ({a, b, b} : Finset (Fin n)).card = ({a, b} : Finset (Fin n)).card := by congr 1; ext; simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hac_ne : a ≠ c := by
      intro h; subst h
      have : ({a, b, a} : Finset (Fin n)).card ≤ 2 := by
        calc ({a, b, a} : Finset (Fin n)).card = ({a, b} : Finset (Fin n)).card := by congr 1; ext; simp [or_comm]
          _ ≤ 2 := Finset.card_le_two
      omega
    have hmem_t : ∀ x, (x = a ∨ x = b ∨ x = c) → (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) := by
      intro x hx
      have : x ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) := heq ▸ (by simpa using hx)
      simpa using this
    have hsetP : ({P a, P b, P c} : Set (ℝ × ℝ)) = {P t.1, P t.2.1, P t.2.2} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases hmem_t a (Or.inl rfl) with h | h | h <;> simp [h]
        · rcases hmem_t b (Or.inr (Or.inl rfl)) with h | h | h <;> simp [h]
        · rcases hmem_t c (Or.inr (Or.inr rfl)) with h | h | h <;> simp [h]
      · rintro (rfl | rfl | rfl)
        · have : t.1 ∈ ({a, b, c} : Finset (Fin n)) := heq.symm ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> simp [h]
        · have : t.2.1 ∈ ({a, b, c} : Finset (Fin n)) := heq.symm ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> simp [h]
        · have : t.2.2 ∈ ({a, b, c} : Finset (Fin n)) := heq.symm ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> simp [h]
    refine ⟨⟨hab_ne, t, htT, hmem_t a (Or.inl rfl), hmem_t b (Or.inr (Or.inl rfl))⟩,
      ⟨hbc_ne, t, htT, hmem_t b (Or.inr (Or.inl rfl)), hmem_t c (Or.inr (Or.inr rfl))⟩,
      ⟨hac_ne, t, htT, hmem_t a (Or.inl rfl), hmem_t c (Or.inr (Or.inr rfl))⟩, ?_⟩
    intro i hia hib hic
    rw [hsetP]
    have hi_not : i ≠ t.1 ∧ i ≠ t.2.1 ∧ i ≠ t.2.2 := by
      have : i ∉ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) := heq ▸ (by simp [hia, hib, hic])
      simpa [not_or] using this
    exact hempty t htT i hi_not.1 hi_not.2.1 hi_not.2.2

private lemma triComplex_isTriangulation_and_face {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (T : Finset (Fin n × Fin n × Fin n))
    (hpos : ∀ t ∈ T, 0 < orient (P t.1) (P t.2.1) (P t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric P x →
      (∑ t ∈ T, (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      ∑ i : Fin h, cross x (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩))
    (hvert : ∀ w : Fin n, ∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) :
    IsTriangulation P (graphOf T) ∧
      ∀ a b c : Fin n, Face P (graphOf T) a b c ↔
        ∃ t ∈ T, ({a, b, c} : Finset (Fin n)) = {t.1, t.2.1, t.2.2} :=
  ⟨⟨triComplex_isPlaneDrawing hh3 hhn hP T hpos hcancel,
    triComplex_max hh3 hhn hP T hpos hcancel hvert⟩,
   triComplex_face hh3 hhn hP T hpos hcancel hvert⟩

/-! ### Part 4: Rotation/Reflection Helpers and the Four Canonical Templates -/

private def Realizes {n h : ℕ} (T : Finset (Fin n × Fin n × Fin n)) (P : Fin n → ℝ × ℝ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (ψ : Equiv.Perm (Fin n)),
    IsTriangulation P G ∧
    (∀ i : Fin n, (ψ i).1 < h ↔ i.1 < h) ∧
    (∀ a b c : Fin n, Face P G a b c ↔
      ∃ t ∈ T, ({ψ a, ψ b, ψ c} : Finset (Fin n)) = {t.1, t.2.1, t.2.2})

private lemma compat_of_realizes {n h : ℕ} {P Q : Fin n → ℝ × ℝ}
    {T : Finset (Fin n × Fin n × Fin n)}
    (hhullP : ∀ i : Fin n, OnHull P i ↔ i.1 < h)
    (hhullQ : ∀ i : Fin n, OnHull Q i ↔ i.1 < h)
    (hRP : Realizes (h := h) T P) (hRQ : Realizes (h := h) T Q) :
    ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
      ∀ i, OnHull P i ↔ OnHull Q (φ i) := by
  obtain ⟨G, ψP, hGP, hHP, hFP⟩ := hRP
  obtain ⟨H, ψQ, hHQ, hHQ', hFQ⟩ := hRQ
  let φ : Equiv.Perm (Fin n) := ψP.trans ψQ.symm
  refine ⟨G, H, φ, hGP, hHQ, fun a b c => ?_, fun i => ?_⟩
  · rw [hFP a b c, hFQ (φ a) (φ b) (φ c)]
    simp [φ]
  · rw [hhullP i, hhullQ (φ i), ← hHQ' (φ i), ← hHP i]
    simp [φ]

private lemma realizes_of_ccw_perm {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n)) (hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h)
    (hP' : CCWNormalized (h := h) (P ∘ σ))
    {T : Finset (Fin n × Fin n × Fin n)}
    (hpos : ∀ t ∈ T, 0 < orient ((P ∘ σ) t.1) ((P ∘ σ) t.2.1) ((P ∘ σ) t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric (P ∘ σ) x →
      (∑ t ∈ T, (cross x ((P ∘ σ) t.1) ((P ∘ σ) t.2.1) +
        cross x ((P ∘ σ) t.2.1) ((P ∘ σ) t.2.2) + cross x ((P ∘ σ) t.2.2) ((P ∘ σ) t.1))) =
      ∑ i : Fin h, cross x ((P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        ((P ∘ σ) ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩))
    (hvert : ∀ w : Fin n, ∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) :
    Realizes (h := h) T P := by
  obtain ⟨hT, hF⟩ := triComplex_isTriangulation_and_face hh3 hhn hP' T hpos hcancel hvert
  let G : SimpleGraph (Fin n) := (graphOf T).comap σ.symm
  have hG_eq : G.comap σ = graphOf T := by
    ext u v; simp [G]
  have hGT : IsTriangulation P G := by
    rw [← isTriangulation_comap_perm σ, hG_eq]; exact hT
  refine ⟨G, σ.symm, hGT, fun i => ?_, fun a b c => ?_⟩
  · have := hσ_lt (σ.symm i); simpa using this.symm
  · have hfa := face_comap_perm (P := P) (G := G) σ (σ.symm a) (σ.symm b) (σ.symm c)
    rw [hG_eq] at hfa
    simpa using hfa.symm.trans (hF (σ.symm a) (σ.symm b) (σ.symm c))

private lemma realizes_of_ccw_refl_perm {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n)) (hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h)
    (hP' : CCWNormalized (h := h) (reflectLin ∘ P ∘ σ))
    {T : Finset (Fin n × Fin n × Fin n)}
    (hpos : ∀ t ∈ T, 0 < orient ((reflectLin ∘ P ∘ σ) t.1) ((reflectLin ∘ P ∘ σ) t.2.1) ((reflectLin ∘ P ∘ σ) t.2.2))
    (hcancel : ∀ x : ℝ × ℝ, IsGeneric (reflectLin ∘ P ∘ σ) x →
      (∑ t ∈ T, (cross x ((reflectLin ∘ P ∘ σ) t.1) ((reflectLin ∘ P ∘ σ) t.2.1) +
        cross x ((reflectLin ∘ P ∘ σ) t.2.1) ((reflectLin ∘ P ∘ σ) t.2.2) +
        cross x ((reflectLin ∘ P ∘ σ) t.2.2) ((reflectLin ∘ P ∘ σ) t.1))) =
      ∑ i : Fin h, cross x ((reflectLin ∘ P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
        ((reflectLin ∘ P ∘ σ) ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩))
    (hvert : ∀ w : Fin n, ∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) :
    Realizes (h := h) T P := by
  obtain ⟨hT, hF⟩ := triComplex_isTriangulation_and_face hh3 hhn hP' T hpos hcancel hvert
  let G : SimpleGraph (Fin n) := (graphOf T).comap σ.symm
  have hG_eq : G.comap σ = graphOf T := by ext u v; simp [G]
  have hGT : IsTriangulation P G := by
    rw [← isTriangulation_comap_perm σ, ← isTriangulation_reflect, hG_eq]; exact hT
  refine ⟨G, σ.symm, hGT, fun i => ?_, fun a b c => ?_⟩
  · have := hσ_lt (σ.symm i); simpa using this.symm
  · have hfa := face_comap_perm (P := P) (G := G) σ (σ.symm a) (σ.symm b) (σ.symm c)
    have hfr := face_reflect (P := P ∘ σ) (G := G.comap σ) (σ.symm a) (σ.symm b) (σ.symm c)
    rw [hG_eq] at hfa hfr
    simpa [Function.comp_assoc] using (hfa.symm.trans hfr.symm).trans (hF (σ.symm a) (σ.symm b) (σ.symm c))

/-! #### Hull rotation and reflection-rotation permutations -/

private lemma ccw_cyclic_triple {n h : ℕ} (_hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    {a b c : Fin h} (_hab : a ≠ b) (_hbc : b ≠ c) (_hac : a ≠ c)
    (hcyc : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :
    0 < orient (P ⟨a.1, lt_of_lt_of_le a.isLt hhn⟩)
      (P ⟨b.1, lt_of_lt_of_le b.isLt hhn⟩) (P ⟨c.1, lt_of_lt_of_le c.isLt hhn⟩) := by
  rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hP.hull_ccw a b c h1 h2
  · rw [orient_cycle]; exact hP.hull_ccw b c a h1 h2
  · rw [orient_cycle, orient_cycle]; exact hP.hull_ccw c a b h1 h2

private def buildPerm {n h : ℕ} (hhn : h ≤ n) (σH : Equiv.Perm (Fin h))
    (σI : Equiv.Perm (Fin (n - h))) : Equiv.Perm (Fin n) where
  toFun i :=
    if hi : i.1 < h then ⟨(σH ⟨i.1, hi⟩).1, lt_of_lt_of_le (σH ⟨i.1, hi⟩).isLt hhn⟩
    else ⟨h + (σI ⟨i.1 - h, by have := i.isLt; omega⟩).1, by
      have := (σI ⟨i.1 - h, by have := i.isLt; omega⟩).isLt; omega⟩
  invFun i :=
    if hi : i.1 < h then ⟨(σH.symm ⟨i.1, hi⟩).1, lt_of_lt_of_le (σH.symm ⟨i.1, hi⟩).isLt hhn⟩
    else ⟨h + (σI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).1, by
      have := (σI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).isLt; omega⟩
  left_inv i := by
    by_cases hi : i.1 < h
    · have hlt := (σH ⟨i.1, hi⟩).isLt
      simp only [hi, ↓reduceDIte, hlt]
      apply Fin.ext; dsimp only
      have : (⟨(σH ⟨i.1, hi⟩).1, hlt⟩ : Fin h) = σH ⟨i.1, hi⟩ := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    · have hge : ¬ (h + (σI ⟨i.1 - h, by have := i.isLt; omega⟩).1 < h) := by omega
      simp only [hi, ↓reduceDIte, hge]
      apply Fin.ext; dsimp only
      have : (⟨h + (σI ⟨i.1 - h, by have := i.isLt; omega⟩).1 - h, by
          have := (σI ⟨i.1 - h, by have := i.isLt; omega⟩).isLt; omega⟩ : Fin (n - h)) =
          σI ⟨i.1 - h, by have := i.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [this, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv i := by
    by_cases hi : i.1 < h
    · have hlt := (σH.symm ⟨i.1, hi⟩).isLt
      simp only [hi, ↓reduceDIte, hlt]
      apply Fin.ext; dsimp only
      have : (⟨(σH.symm ⟨i.1, hi⟩).1, hlt⟩ : Fin h) = σH.symm ⟨i.1, hi⟩ := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    · have hge : ¬ (h + (σI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).1 < h) := by omega
      simp only [hi, ↓reduceDIte, hge]
      apply Fin.ext; dsimp only
      have : (⟨h + (σI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).1 - h, by
          have := (σI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).isLt; omega⟩ : Fin (n - h)) =
          σI.symm ⟨i.1 - h, by have := i.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [this, Equiv.apply_symm_apply]; dsimp only; omega

private lemma buildPerm_lt {n h : ℕ} (hhn : h ≤ n) (σH : Equiv.Perm (Fin h))
    (σI : Equiv.Perm (Fin (n - h))) (i : Fin n) :
    (buildPerm hhn σH σI i).1 < h ↔ i.1 < h := by
  by_cases hi : i.1 < h
  · simp [buildPerm, hi, (σH ⟨i.1, hi⟩).isLt]
  · simp [buildPerm, hi]

private def rotHull {h : ℕ} (hh : 0 < h) (rot : ℕ) : Equiv.Perm (Fin h) where
  toFun i := ⟨(rot + i.1) % h, Nat.mod_lt _ hh⟩
  invFun i := ⟨(i.1 + h - rot % h) % h, Nat.mod_lt _ hh⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hi := i.isLt
    have hr := Nat.mod_lt rot hh
    have hmod : (rot + i.1) % h = (rot % h + i.1) % h := by simp [Nat.add_mod]
    rw [hmod]
    by_cases hsum : rot % h + i.1 < h
    · rw [Nat.mod_eq_of_lt hsum, show rot % h + i.1 + h - rot % h = i.1 + h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : (rot % h + i.1) % h = rot % h + i.1 - h := by
        have := Nat.mod_eq_sub_mod (show h ≤ rot % h + i.1 by omega)
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show rot % h + i.1 - h + h - rot % h = i.1 by omega, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext; dsimp only
    have hi := i.isLt
    have hr := Nat.mod_lt rot hh
    have hmod : (rot + (i.1 + h - rot % h) % h) % h = (rot % h + (i.1 + h - rot % h)) % h := by
      simp [Nat.add_mod]
    rw [hmod, show rot % h + (i.1 + h - rot % h) = i.1 + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private def reflHull {h : ℕ} (hh : 0 < h) (rot : ℕ) : Equiv.Perm (Fin h) where
  toFun i := ⟨(rot % h + h - i.1) % h, Nat.mod_lt _ hh⟩
  invFun i := ⟨(rot % h + h - i.1) % h, Nat.mod_lt _ hh⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hi := i.isLt; have hr := Nat.mod_lt rot hh
    by_cases hle : i.1 ≤ rot % h
    · have h1 : (rot % h + h - i.1) % h = rot % h - i.1 := by
        rw [show rot % h + h - i.1 = (rot % h - i.1) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show rot % h + h - (rot % h - i.1) = i.1 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : (rot % h + h - i.1) % h = rot % h + h - i.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show rot % h + h - (rot % h + h - i.1) = i.1 by omega, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext; dsimp only
    have hi := i.isLt; have hr := Nat.mod_lt rot hh
    by_cases hle : i.1 ≤ rot % h
    · have h1 : (rot % h + h - i.1) % h = rot % h - i.1 := by
        rw [show rot % h + h - i.1 = (rot % h - i.1) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show rot % h + h - (rot % h - i.1) = i.1 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : (rot % h + h - i.1) % h = rot % h + h - i.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show rot % h + h - (rot % h + h - i.1) = i.1 by omega, Nat.mod_eq_of_lt hi]

private lemma ccwNormalized_rot {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (rot : ℕ) (σI : Equiv.Perm (Fin (n - h))) :
    CCWNormalized (h := h) (P ∘ buildPerm hhn (rotHull (by omega) rot) σI) := by
  let σ := buildPerm hhn (rotHull (by omega) rot) σI
  change CCWNormalized (h := h) (P ∘ σ)
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := buildPerm_lt hhn (rotHull (by omega) rot) σI
  refine ⟨hhn, generalPosition_comp_perm σ hP.gp, fun i => by rw [onHull_comp_perm, hP.hull_iff, hσ_lt], ?_, ?_⟩
  · intro i j k hij hjk
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have hr := Nat.mod_lt rot (show 0 < h by omega)
    let a : Fin h := rotHull (by omega) rot i
    let b : Fin h := rotHull (by omega) rot j
    let c : Fin h := rotHull (by omega) rot k
    have ha_eq : σ ⟨i.1, lt_of_lt_of_le hi hhn⟩ = ⟨a.1, lt_of_lt_of_le a.isLt hhn⟩ := by
      simp [σ, buildPerm, hi, a]
    have hb_eq : σ ⟨j.1, lt_of_lt_of_le hj hhn⟩ = ⟨b.1, lt_of_lt_of_le b.isLt hhn⟩ := by
      simp [σ, buildPerm, hj, b]
    have hc_eq : σ ⟨k.1, lt_of_lt_of_le hk hhn⟩ = ⟨c.1, lt_of_lt_of_le c.isLt hhn⟩ := by
      simp [σ, buildPerm, hk, c]
    simp only [Function.comp_apply, ha_eq, hb_eq, hc_eq]
    have hab : a ≠ b := (rotHull (by omega) rot).injective.ne hij.ne
    have hbc : b ≠ c := (rotHull (by omega) rot).injective.ne hjk.ne
    have hac : a ≠ c := (rotHull (by omega) rot).injective.ne (lt_trans hij hjk).ne
    have hval : ∀ t : Fin h, (rotHull (by omega) rot t).1 =
        if rot % h + t.1 < h then rot % h + t.1 else rot % h + t.1 - h := by
      intro t; dsimp [rotHull]
      have hmod : (rot + t.1) % h = (rot % h + t.1) % h := by simp [Nat.add_mod]
      rw [hmod]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := t.isLt; omega)]
    have ha := hval i; have hb := hval j; have hc := hval k
    have hij' : i.1 < j.1 := hij; have hjk' : j.1 < k.1 := hjk
    refine ccw_cyclic_triple hh3 hhn hP hab hbc hac ?_
    change (a.1 < b.1 ∧ b.1 < c.1) ∨ (b.1 < c.1 ∧ c.1 < a.1) ∨ (c.1 < a.1 ∧ a.1 < b.1)
    by_cases h1 : rot % h + i.1 < h <;> by_cases h2 : rot % h + j.1 < h <;> by_cases h3 : rot % h + k.1 < h
    · left; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
    · right; right; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
    · omega
    · right; left; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
    · omega
    · omega
    · omega
    · left; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
  · intro i x hx
    have hi := i.isLt
    let a : Fin h := rotHull (by omega) rot i
    have h1 : σ ⟨i.1, lt_of_lt_of_le hi hhn⟩ = ⟨a.1, lt_of_lt_of_le a.isLt hhn⟩ := by
      simp [σ, buildPerm, hi, a]
    have h2 : σ ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ =
        ⟨(a.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ := by
      simp only [σ, buildPerm, Equiv.coe_fn_mk, Nat.mod_lt _ (show 0 < h by omega), ↓reduceDIte]
      apply Fin.ext
      dsimp only [rotHull, a, Equiv.coe_fn_mk]
      rw [show (rot + (i.1 + 1) % h) % h = (rot + (i.1 + 1)) % h by simp [Nat.add_mod],
        show ((rot + i.1) % h + 1) % h = (rot + i.1 + 1) % h by simp [Nat.add_mod],
        Nat.add_assoc]
    have hx' : h ≤ (σ x).1 := by
      have := (hσ_lt x).not.mpr (by omega)
      omega
    simp only [Function.comp_apply, h1, h2]
    exact hP.inner_pos a (σ x) hx'

private lemma ccwNormalized_refl_rot {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (rot : ℕ) (σI : Equiv.Perm (Fin (n - h))) :
    CCWNormalized (h := h) (reflectLin ∘ P ∘ buildPerm hhn (reflHull (by omega) rot) σI) := by
  let σ := buildPerm hhn (reflHull (by omega) rot) σI
  change CCWNormalized (h := h) (reflectLin ∘ P ∘ σ)
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := buildPerm_lt hhn (reflHull (by omega) rot) σI
  refine ⟨hhn, generalPosition_reflect (generalPosition_comp_perm σ hP.gp),
    fun i => by rw [onHull_reflect, onHull_comp_perm, hP.hull_iff, hσ_lt], ?_, ?_⟩
  · intro i j k hij hjk
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have hr := Nat.mod_lt rot (show 0 < h by omega)
    let a : Fin h := reflHull (by omega) rot i
    let b : Fin h := reflHull (by omega) rot j
    let c : Fin h := reflHull (by omega) rot k
    have ha_eq : σ ⟨i.1, lt_of_lt_of_le hi hhn⟩ = ⟨a.1, lt_of_lt_of_le a.isLt hhn⟩ := by
      simp [σ, buildPerm, hi, a]
    have hb_eq : σ ⟨j.1, lt_of_lt_of_le hj hhn⟩ = ⟨b.1, lt_of_lt_of_le b.isLt hhn⟩ := by
      simp [σ, buildPerm, hj, b]
    have hc_eq : σ ⟨k.1, lt_of_lt_of_le hk hhn⟩ = ⟨c.1, lt_of_lt_of_le c.isLt hhn⟩ := by
      simp [σ, buildPerm, hk, c]
    simp only [Function.comp_apply, ha_eq, hb_eq, hc_eq, orient_reflect]
    rw [← orient_swap]
    have hab : a ≠ b := (reflHull (by omega) rot).injective.ne hij.ne
    have hbc : b ≠ c := (reflHull (by omega) rot).injective.ne hjk.ne
    have hac : a ≠ c := (reflHull (by omega) rot).injective.ne (lt_trans hij hjk).ne
    have hval : ∀ t : Fin h, (reflHull (by omega) rot t).1 =
        if t.1 ≤ rot % h then rot % h - t.1 else rot % h + h - t.1 := by
      intro t; dsimp [reflHull]
      split_ifs with hle
      · rw [show rot % h + h - t.1 = (rot % h - t.1) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
    have ha := hval i; have hb := hval j; have hc := hval k
    have hij' : i.1 < j.1 := hij; have hjk' : j.1 < k.1 := hjk
    refine ccw_cyclic_triple hh3 hhn hP hac hbc.symm hab ?_
    change (a.1 < c.1 ∧ c.1 < b.1) ∨ (c.1 < b.1 ∧ b.1 < a.1) ∨ (b.1 < a.1 ∧ a.1 < c.1)
    by_cases h1 : i.1 ≤ rot % h <;> by_cases h2 : j.1 ≤ rot % h <;> by_cases h3 : k.1 ≤ rot % h
    · right; left; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
    · right; right; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
    · omega
    · left; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
    · omega
    · omega
    · omega
    · right; left; simp only [h1, h2, h3, ↓reduceIte] at ha hb hc; omega
  · intro i x hx
    have hi := i.isLt
    let b : Fin h := reflHull (by omega) rot ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩
    have hb_eq : σ ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ =
        ⟨b.1, lt_of_lt_of_le b.isLt hhn⟩ := by
      simp [σ, buildPerm, Nat.mod_lt _ (show 0 < h by omega), b]
    have ha_eq : σ ⟨i.1, lt_of_lt_of_le hi hhn⟩ =
        ⟨(b.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ := by
      simp only [σ, buildPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      apply Fin.ext
      dsimp only [reflHull, b, Equiv.coe_fn_mk]
      have hr := Nat.mod_lt rot (show 0 < h by omega)
      by_cases hlast : i.1 + 1 = h
      · rw [hlast, Nat.mod_self]
        rw [show rot % h + h - 0 = rot % h + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        rw [show rot % h + h - i.1 = rot % h + 1 by omega]
      · have hi1 : (i.1 + 1) % h = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hi1]
        by_cases hle : i.1 + 1 ≤ rot % h
        · have hsub1 : (rot % h + h - (i.1 + 1)) % h = rot % h - (i.1 + 1) := by
            rw [show rot % h + h - (i.1 + 1) = (rot % h - (i.1 + 1)) + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub1, show rot % h - (i.1 + 1) + 1 = rot % h - i.1 by omega,
            show rot % h + h - i.1 = (rot % h - i.1) + h by omega, Nat.add_mod_right]
        · have hsub2 : (rot % h + h - (i.1 + 1)) % h = rot % h + h - (i.1 + 1) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hsub2, show rot % h + h - (i.1 + 1) + 1 = rot % h + h - i.1 by omega]
    have hx' : h ≤ (σ x).1 := by
      have := (hσ_lt x).not.mpr (by omega)
      omega
    simp only [Function.comp_apply, ha_eq, hb_eq, orient_reflect]
    rw [← orient_swap12]
    exact hP.inner_pos b (σ x) hx'

/-! #### Fan helper and the 4 templates K2, A_h, B_h, C_h -/

private def mkFan {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n) (o : Fin n) (a b : ℕ) :
    Finset (Fin n × Fin n × Fin n) :=
  (Finset.Ico a b).image fun j =>
    (o, ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩,
      ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)

private lemma sum_mkFan_cross {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    (P : Fin n → ℝ × ℝ) (x : ℝ × ℝ) (o : Fin n) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ h) :
    (∑ t ∈ mkFan hh3 hhn o a b,
      (cross x (P t.1) (P t.2.1) + cross x (P t.2.1) (P t.2.2) + cross x (P t.2.2) (P t.1))) =
      cross x (P o) (P ⟨a % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) +
      cross x (P ⟨b % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) (P o) +
      ∑ j ∈ Finset.Ico a b,
        cross x (P ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩)
          (P ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) := by
  unfold mkFan
  rw [Finset.sum_image]
  · exact fan_cross_telescope hh3 hhn P x o a b hab hb
  · intro j₁ hj₁ j₂ hj₂ heq
    rcases Finset.mem_Ico.mp hj₁ with ⟨_, h1⟩
    rcases Finset.mem_Ico.mp hj₂ with ⟨_, h2⟩
    have hv := congrArg (fun t : Fin n × Fin n × Fin n => t.2.1.1) heq
    dsimp only at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv

private lemma sum_hull_split2 {h : ℕ}
    (f : ℕ → ℤ) (m : ℕ) (hm : m ≤ h) :
    (∑ j ∈ Finset.Ico 0 m, f j) + (∑ j ∈ Finset.Ico m h, f j) =
      ∑ i : Fin h, f i.1 := by
  have hIco : Finset.Ico 0 h = Finset.range h := by ext k; simp
  rw [Finset.sum_Ico_consecutive f (Nat.zero_le m) hm, hIco, Fin.sum_univ_eq_sum_range]

private lemma sum_hull_split3 {h : ℕ} (hh3 : 3 ≤ h)
    (f : ℕ → ℤ) (c : ℕ) (hc1 : 1 ≤ c) (hch : c ≤ h) :
    f 0 + (∑ j ∈ Finset.Ico 1 c, f j) + (∑ j ∈ Finset.Ico c h, f j) =
      ∑ i : Fin h, f i.1 := by
  have hIco : Finset.Ico 0 h = Finset.range h := by ext k; simp
  rw [add_assoc, Finset.sum_Ico_consecutive f hc1 hch,
    ← Finset.sum_eq_sum_Ico_succ_bot (show 0 < h by omega), hIco,
    Fin.sum_univ_eq_sum_range]

private def templateK2 {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 2 = n) :
    Finset (Fin n × Fin n × Fin n) :=
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  {(q, p, v0), (q, v0, v1), (q, v1, p)} ∪ mkFan hh3 (by omega) p 1 h

private lemma realizes_templateK2 {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 2 = n)
    {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n)) (hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h)
    (hP' : CCWNormalized (h := h) (P ∘ σ))
    (h1 : 0 < orient ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨h, by omega⟩) ((P ∘ σ) ⟨0, by omega⟩))
    (h2 : 0 < orient ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨0, by omega⟩) ((P ∘ σ) ⟨1, by omega⟩))
    (h3 : 0 < orient ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨1, by omega⟩) ((P ∘ σ) ⟨h, by omega⟩)) :
    Realizes (h := h) (templateK2 hh3 hn) P := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let core : Finset (Fin n × Fin n × Fin n) := {(q, p, v0), (q, v0, v1), (q, v1, p)}
  let fan := mkFan hh3 (by omega : h ≤ n) p 1 h
  refine realizes_of_ccw_perm hh3 (by omega) σ hσ_lt hP' ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_union.mp ht with hc | hf
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    · rcases Finset.mem_image.mp hf with ⟨j, hj, rfl⟩
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hjh⟩
      have hpos := hP'.inner_pos ⟨j, hjh⟩ p (by dsimp [p]; omega)
      rw [orient_cycle, orient_cycle] at hpos
      have hjeq : (⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) =
          ⟨j, lt_of_lt_of_le hjh (by omega)⟩ := Fin.ext (Nat.mod_eq_of_lt hjh)
      simpa [p, hjeq] using hpos
  · intro x _
    have hdisj : Disjoint core fan := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨j, _, rfl⟩
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with heq | heq | heq <;>
        have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq <;>
        dsimp [p, q] at hv <;> omega
    change (∑ t ∈ core ∪ fan, _) = _
    rw [Finset.sum_union hdisj]
    have hcore_sum : (∑ t ∈ core, (cross x ((P ∘ σ) t.1) ((P ∘ σ) t.2.1) +
        cross x ((P ∘ σ) t.2.1) ((P ∘ σ) t.2.2) + cross x ((P ∘ σ) t.2.2) ((P ∘ σ) t.1))) =
        cross x ((P ∘ σ) p) ((P ∘ σ) v0) + cross x ((P ∘ σ) v0) ((P ∘ σ) v1) +
        cross x ((P ∘ σ) v1) ((P ∘ σ) p) := by
      have hne1 : (q, p, v0) ≠ (q, v0, v1) := fun h => by
        have := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) h; dsimp [p, v0] at this; omega
      have hne2 : (q, p, v0) ≠ (q, v1, p) := fun h => by
        have := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) h; dsimp [p, v1] at this; omega
      have hne3 : (q, v0, v1) ≠ (q, v1, p) := fun h => by
        have := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) h; dsimp [v0, v1] at this; omega
      dsimp only [core]
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
      have s1 := cross_swap x ((P ∘ σ) q) ((P ∘ σ) p)
      have s2 := cross_swap x ((P ∘ σ) q) ((P ∘ σ) v0)
      have s3 := cross_swap x ((P ∘ σ) q) ((P ∘ σ) v1)
      linarith
    rw [hcore_sum, sum_mkFan_cross hh3 (by omega) (P ∘ σ) x p 1 h (by omega) le_rfl]
    have h1_eq : (⟨1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hh_eq : (⟨h % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v0 :=
      Fin.ext (Nat.mod_self h)
    rw [h1_eq, hh_eq]
    have s1 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) v0)
    have s2 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) v1)
    let f : ℕ → ℤ := fun j =>
      cross x ((P ∘ σ) ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
        ((P ∘ σ) ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
    have hf0 : f 0 = cross x ((P ∘ σ) v0) ((P ∘ σ) v1) := by
      have h1' : (⟨1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp [f]; rw [h1']
    have htot := sum_hull_split3 (h := h) hh3 f 1 le_rfl (by omega)
    have hrhs : (∑ i : Fin h, f i.1) =
        ∑ i : Fin h, cross x ((P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩)
          ((P ∘ σ) ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_eq : (⟨i.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) =
          ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩ := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      dsimp [f]; rw [hi_eq]
    rw [← hrhs, ← htot, hf0, Finset.Ico_self, Finset.sum_empty]
    linarith
  · intro w
    by_cases hw0 : w.1 = 0
    · exact ⟨(q, p, v0), Finset.mem_union_left _ (by simp [q, p, v0]), Or.inr (Or.inr (Fin.ext hw0))⟩
    · by_cases hwh : w.1 < h
      · refine ⟨(p, ⟨w.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩,
          ⟨(w.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.1, Finset.mem_Ico.mpr ⟨by omega, hwh⟩, rfl⟩),
          Or.inr (Or.inl (Fin.ext (Nat.mod_eq_of_lt hwh).symm))⟩
      · by_cases hwp : w.1 = h
        · exact ⟨(q, p, v0), Finset.mem_union_left _ (by simp [q, p, v0]), Or.inr (Or.inl (Fin.ext hwp))⟩
        · have hwq : w = q := Fin.ext (by dsimp [q]; have := w.isLt; omega)
          exact ⟨(q, p, v0), Finset.mem_union_left _ (by simp [q, p, v0]), Or.inl hwq⟩

/-! #### The 3 templates A_h, B_h, C_h for k = 3 -/

private def templateA {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n) :
    Finset (Fin n × Fin n × Fin n) :=
  let c : ℕ := 1 + (h - 1) / 2
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vc : Fin n := ⟨c, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let r : Fin n := ⟨h + 2, by omega⟩
  {(p, q, r), (v0, q, p), (v1, r, q), (vc, p, r), (q, v0, v1)} ∪
    mkFan hh3 (by omega) r 1 c ∪ mkFan hh3 (by omega) p c h

private def templateB {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n) :
    Finset (Fin n × Fin n × Fin n) :=
  let m : ℕ := h / 2
  let v0 : Fin n := ⟨0, by omega⟩
  let vm : Fin n := ⟨m, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let r : Fin n := ⟨h + 2, by omega⟩
  {(v0, r, q), (v0, q, p), (r, p, q), (p, r, vm)} ∪
    mkFan hh3 (by omega) r 0 m ∪ mkFan hh3 (by omega) p m h

private def templateC {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n) :
    Finset (Fin n × Fin n × Fin n) :=
  let c : ℕ := 1 + (h - 1) / 2
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vc : Fin n := ⟨c, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let r : Fin n := ⟨h + 2, by omega⟩
  {(p, q, vc), (q, r, vc), (v0, q, p), (v1, r, q), (q, v0, v1)} ∪
    mkFan hh3 (by omega) r 1 c ∪ mkFan hh3 (by omega) p c h

private lemma fan_orient_pos {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P) {o : Fin n} (ho : h ≤ o.1)
    {a b : ℕ} (hb : b ≤ h) :
    ∀ t ∈ mkFan hh3 hhn o a b, 0 < orient (P t.1) (P t.2.1) (P t.2.2) := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
  rcases Finset.mem_Ico.mp hj with ⟨_, hjh⟩
  have hpos := hP.inner_pos ⟨j, by omega⟩ o ho
  rw [orient_cycle, orient_cycle] at hpos
  have hjeq : (⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
      ⟨j, lt_of_lt_of_le (by omega) hhn⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  simpa [hjeq] using hpos

private lemma realizes_templateA {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n)) (hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h)
    (hP' : CCWNormalized (h := h) (P ∘ σ))
    (h_pqr : 0 < orient ((P ∘ σ) ⟨h, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩))
    (h_0qp : 0 < orient ((P ∘ σ) ⟨0, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨h, by omega⟩))
    (h_1rq : 0 < orient ((P ∘ σ) ⟨1, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩))
    (h_cpr : 0 < orient ((P ∘ σ) ⟨1 + (h - 1) / 2, by omega⟩) ((P ∘ σ) ⟨h, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩)) :
    Realizes (h := h) (templateA hh3 hn) P := by
  let c : ℕ := 1 + (h - 1) / 2
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hch : c < h := by dsimp [c]; omega
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vc : Fin n := ⟨c, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let r : Fin n := ⟨h + 2, by omega⟩
  let core : Finset (Fin n × Fin n × Fin n) := {(p, q, r), (v0, q, p), (v1, r, q), (vc, p, r), (q, v0, v1)}
  let fanR := mkFan hh3 (by omega : h ≤ n) r 1 c
  let fanP := mkFan hh3 (by omega : h ≤ n) p c h
  refine realizes_of_ccw_perm hh3 (by omega) σ hσ_lt hP' ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_union.mp ht with h1 | hfP
    · rcases Finset.mem_union.mp h1 with hco | hfR
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hco
        rcases hco with rfl | rfl | rfl | rfl | rfl
        · exact h_pqr
        · exact h_0qp
        · exact h_1rq
        · exact h_cpr
        · have h0 := hP'.inner_pos ⟨0, by omega⟩ q (by dsimp [q]; omega)
          rw [orient_cycle, orient_cycle] at h0
          have h1eq : (⟨(0 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          simpa [q, v0, h1eq] using h0
      · exact fan_orient_pos hh3 (by omega) hP' (by dsimp [r]; omega) hch.le t hfR
    · exact fan_orient_pos hh3 (by omega) hP' (by dsimp [p]; omega) le_rfl t hfP
  · intro x _
    have hd_cR : Disjoint core fanR := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨j, _, rfl⟩
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with h | h | h | h | h <;>
        have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) h <;>
        dsimp [v0, v1, vc, p, q, r] at hv <;> omega
    have hd_cP : Disjoint core fanP := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨j, _, rfl⟩
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with heq | heq | heq | heq | heq
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) heq
        dsimp [q] at hv; have := Nat.mod_lt j (show 0 < h by omega); omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v0, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v1, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [vc, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [q, p] at hv; omega
    have hd_RP : Disjoint fanR fanP := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨_, _, heq⟩
      have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq
      dsimp [p, r] at hv; omega
    change (∑ t ∈ core ∪ fanR ∪ fanP, _) = _
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_cP, hd_RP⟩), Finset.sum_union hd_cR]
    have hcore_sum : (∑ t ∈ core, (cross x ((P ∘ σ) t.1) ((P ∘ σ) t.2.1) +
        cross x ((P ∘ σ) t.2.1) ((P ∘ σ) t.2.2) + cross x ((P ∘ σ) t.2.2) ((P ∘ σ) t.1))) =
        cross x ((P ∘ σ) v0) ((P ∘ σ) v1) + cross x ((P ∘ σ) p) ((P ∘ σ) v0) +
        cross x ((P ∘ σ) v1) ((P ∘ σ) r) + cross x ((P ∘ σ) r) ((P ∘ σ) vc) +
        cross x ((P ∘ σ) vc) ((P ∘ σ) p) := by
      have hfst : ∀ a b : Fin n × Fin n × Fin n, a.1.1 ≠ b.1.1 → a ≠ b :=
        fun _ _ hne h => hne (congrArg (fun z => z.1.1) h)
      have hn12 : (p, q, r) ≠ (v0, q, p) := hfst _ _ (by dsimp [p, v0]; omega)
      have hn13 : (p, q, r) ≠ (v1, r, q) := hfst _ _ (by dsimp [p, v1]; omega)
      have hn14 : (p, q, r) ≠ (vc, p, r) := hfst _ _ (by dsimp [p, vc]; omega)
      have hn15 : (p, q, r) ≠ (q, v0, v1) := hfst _ _ (by dsimp [p, q]; omega)
      have hn23 : (v0, q, p) ≠ (v1, r, q) := hfst _ _ (by dsimp [v0, v1]; omega)
      have hn24 : (v0, q, p) ≠ (vc, p, r) := hfst _ _ (by dsimp [v0, vc]; omega)
      have hn25 : (v0, q, p) ≠ (q, v0, v1) := hfst _ _ (by dsimp [v0, q]; omega)
      have hn34 : (v1, r, q) ≠ (vc, p, r) := by
        intro h; have := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) h; dsimp [r, p] at this; omega
      have hn35 : (v1, r, q) ≠ (q, v0, v1) := hfst _ _ (by dsimp [v1, q]; omega)
      have hn45 : (vc, p, r) ≠ (q, v0, v1) := hfst _ _ (by dsimp [vc, q]; omega)
      dsimp only [core]
      rw [Finset.sum_insert (by simp [hn12, hn13, hn14, hn15]),
        Finset.sum_insert (by simp [hn23, hn24, hn25]),
        Finset.sum_insert (by simp [hn34, hn35]), Finset.sum_pair hn45]
      have s1 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) q)
      have s2 := cross_swap x ((P ∘ σ) q) ((P ∘ σ) r)
      have s3 := cross_swap x ((P ∘ σ) r) ((P ∘ σ) p)
      have s4 := cross_swap x ((P ∘ σ) v0) ((P ∘ σ) q)
      have s5 := cross_swap x ((P ∘ σ) v1) ((P ∘ σ) q)
      linarith
    rw [hcore_sum, sum_mkFan_cross hh3 (by omega) (P ∘ σ) x r 1 c hc1 hch.le,
      sum_mkFan_cross hh3 (by omega) (P ∘ σ) x p c h hch.le le_rfl]
    have h1_eq : (⟨1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hc_eq : (⟨c % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = vc :=
      Fin.ext (Nat.mod_eq_of_lt hch)
    have hh_eq : (⟨h % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v0 :=
      Fin.ext (Nat.mod_self h)
    rw [h1_eq, hc_eq, hh_eq]
    have sw1 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) v0)
    have sw2 := cross_swap x ((P ∘ σ) r) ((P ∘ σ) v1)
    have sw3 := cross_swap x ((P ∘ σ) r) ((P ∘ σ) vc)
    have sw4 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) vc)
    let f : ℕ → ℤ := fun j =>
      cross x ((P ∘ σ) ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
        ((P ∘ σ) ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
    have hf0 : f 0 = cross x ((P ∘ σ) v0) ((P ∘ σ) v1) := by
      have h1' : (⟨1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp [f]; rw [h1']
    have htot := sum_hull_split3 (h := h) hh3 f c hc1 hch.le
    have hrhs : (∑ i : Fin h, f i.1) =
        ∑ i : Fin h, cross x ((P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩)
          ((P ∘ σ) ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_eq : (⟨i.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) =
          ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩ := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      dsimp [f]; rw [hi_eq]
    rw [← hrhs, ← htot, hf0]
    linarith
  · intro w
    by_cases hw0 : w.1 = 0
    · exact ⟨(v0, q, p), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [v0, q, p])), Or.inl (Fin.ext hw0)⟩
    · by_cases hwc : w.1 < c
      · refine ⟨(r, ⟨w.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩,
          ⟨(w.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩),
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w.1, Finset.mem_Ico.mpr ⟨by omega, hwc⟩, rfl⟩)),
          Or.inr (Or.inl (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))⟩
      · by_cases hwh : w.1 < h
        · refine ⟨(p, ⟨w.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩,
            ⟨(w.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩),
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.1, Finset.mem_Ico.mpr ⟨by omega, hwh⟩, rfl⟩),
            Or.inr (Or.inl (Fin.ext (Nat.mod_eq_of_lt hwh).symm))⟩
        · by_cases hwp : w.1 = h
          · exact ⟨(p, q, r), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [p, q, r])), Or.inl (Fin.ext hwp)⟩
          · by_cases hwq : w.1 = h + 1
            · exact ⟨(p, q, r), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [p, q, r])), Or.inr (Or.inl (Fin.ext hwq))⟩
            · exact ⟨(p, q, r), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [p, q, r])),
                Or.inr (Or.inr (Fin.ext (by dsimp [r]; have := w.isLt; omega)))⟩

private lemma realizes_templateC {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n)) (hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h)
    (hP' : CCWNormalized (h := h) (P ∘ σ))
    (h_pqc : 0 < orient ((P ∘ σ) ⟨h, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨1 + (h - 1) / 2, by omega⟩))
    (h_qrc : 0 < orient ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩) ((P ∘ σ) ⟨1 + (h - 1) / 2, by omega⟩))
    (h_0qp : 0 < orient ((P ∘ σ) ⟨0, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨h, by omega⟩))
    (h_1rq : 0 < orient ((P ∘ σ) ⟨1, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩)) :
    Realizes (h := h) (templateC hh3 hn) P := by
  let c : ℕ := 1 + (h - 1) / 2
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hch : c < h := by dsimp [c]; omega
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vc : Fin n := ⟨c, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let r : Fin n := ⟨h + 2, by omega⟩
  let core : Finset (Fin n × Fin n × Fin n) := {(p, q, vc), (q, r, vc), (v0, q, p), (v1, r, q), (q, v0, v1)}
  let fanR := mkFan hh3 (by omega : h ≤ n) r 1 c
  let fanP := mkFan hh3 (by omega : h ≤ n) p c h
  refine realizes_of_ccw_perm hh3 (by omega) σ hσ_lt hP' ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_union.mp ht with h1 | hfP
    · rcases Finset.mem_union.mp h1 with hco | hfR
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hco
        rcases hco with rfl | rfl | rfl | rfl | rfl
        · exact h_pqc
        · exact h_qrc
        · exact h_0qp
        · exact h_1rq
        · have h0 := hP'.inner_pos ⟨0, by omega⟩ q (by dsimp [q]; omega)
          rw [orient_cycle, orient_cycle] at h0
          have h1eq : (⟨(0 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          simpa [q, v0, h1eq] using h0
      · exact fan_orient_pos hh3 (by omega) hP' (by dsimp [r]; omega) hch.le t hfR
    · exact fan_orient_pos hh3 (by omega) hP' (by dsimp [p]; omega) le_rfl t hfP
  · intro x _
    have hd_cR : Disjoint core fanR := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨j, _, rfl⟩
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with h | h | h | h | h <;>
        have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) h <;>
        dsimp [v0, v1, vc, p, q, r] at hv <;> omega
    have hd_cP : Disjoint core fanP := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨j, _, rfl⟩
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with heq | heq | heq | heq | heq
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) heq
        dsimp [q] at hv; have := Nat.mod_lt j (show 0 < h by omega); omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [q, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v0, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v1, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [q, p] at hv; omega
    have hd_RP : Disjoint fanR fanP := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨_, _, heq⟩
      have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq
      dsimp [p, r] at hv; omega
    change (∑ t ∈ core ∪ fanR ∪ fanP, _) = _
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_cP, hd_RP⟩), Finset.sum_union hd_cR]
    have hcore_sum : (∑ t ∈ core, (cross x ((P ∘ σ) t.1) ((P ∘ σ) t.2.1) +
        cross x ((P ∘ σ) t.2.1) ((P ∘ σ) t.2.2) + cross x ((P ∘ σ) t.2.2) ((P ∘ σ) t.1))) =
        cross x ((P ∘ σ) v0) ((P ∘ σ) v1) + cross x ((P ∘ σ) p) ((P ∘ σ) v0) +
        cross x ((P ∘ σ) v1) ((P ∘ σ) r) + cross x ((P ∘ σ) r) ((P ∘ σ) vc) +
        cross x ((P ∘ σ) vc) ((P ∘ σ) p) := by
      have hfst : ∀ a b : Fin n × Fin n × Fin n, a.1.1 ≠ b.1.1 → a ≠ b :=
        fun _ _ hne h => hne (congrArg (fun z => z.1.1) h)
      have hsnd : ∀ a b : Fin n × Fin n × Fin n, a.2.1.1 ≠ b.2.1.1 → a ≠ b :=
        fun _ _ hne h => hne (congrArg (fun z => z.2.1.1) h)
      have hn12 : (p, q, vc) ≠ (q, r, vc) := hfst _ _ (by dsimp [p, q]; omega)
      have hn13 : (p, q, vc) ≠ (v0, q, p) := hfst _ _ (by dsimp [p, v0]; omega)
      have hn14 : (p, q, vc) ≠ (v1, r, q) := hfst _ _ (by dsimp [p, v1]; omega)
      have hn15 : (p, q, vc) ≠ (q, v0, v1) := hfst _ _ (by dsimp [p, q]; omega)
      have hn23 : (q, r, vc) ≠ (v0, q, p) := hfst _ _ (by dsimp [q, v0]; omega)
      have hn24 : (q, r, vc) ≠ (v1, r, q) := hfst _ _ (by dsimp [q, v1]; omega)
      have hn25 : (q, r, vc) ≠ (q, v0, v1) := hsnd _ _ (by dsimp [r, v0]; omega)
      have hn34 : (v0, q, p) ≠ (v1, r, q) := hfst _ _ (by dsimp [v0, v1]; omega)
      have hn35 : (v0, q, p) ≠ (q, v0, v1) := hfst _ _ (by dsimp [v0, q]; omega)
      have hn45 : (v1, r, q) ≠ (q, v0, v1) := hfst _ _ (by dsimp [v1, q]; omega)
      dsimp only [core]
      rw [Finset.sum_insert (by simp [hn12, hn13, hn14, hn15]),
        Finset.sum_insert (by simp [hn23, hn24, hn25]),
        Finset.sum_insert (by simp [hn34, hn35]), Finset.sum_pair hn45]
      have s1 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) q)
      have s2 := cross_swap x ((P ∘ σ) q) ((P ∘ σ) r)
      have s3 := cross_swap x ((P ∘ σ) q) ((P ∘ σ) vc)
      have s4 := cross_swap x ((P ∘ σ) v0) ((P ∘ σ) q)
      have s5 := cross_swap x ((P ∘ σ) v1) ((P ∘ σ) q)
      linarith
    rw [hcore_sum, sum_mkFan_cross hh3 (by omega) (P ∘ σ) x r 1 c hc1 hch.le,
      sum_mkFan_cross hh3 (by omega) (P ∘ σ) x p c h hch.le le_rfl]
    have h1_eq : (⟨1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hc_eq : (⟨c % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = vc :=
      Fin.ext (Nat.mod_eq_of_lt hch)
    have hh_eq : (⟨h % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v0 :=
      Fin.ext (Nat.mod_self h)
    rw [h1_eq, hc_eq, hh_eq]
    have sw1 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) v0)
    have sw2 := cross_swap x ((P ∘ σ) r) ((P ∘ σ) v1)
    have sw3 := cross_swap x ((P ∘ σ) r) ((P ∘ σ) vc)
    have sw4 := cross_swap x ((P ∘ σ) p) ((P ∘ σ) vc)
    let f : ℕ → ℤ := fun j =>
      cross x ((P ∘ σ) ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
        ((P ∘ σ) ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
    have hf0 : f 0 = cross x ((P ∘ σ) v0) ((P ∘ σ) v1) := by
      have h1' : (⟨1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp [f]; rw [h1']
    have htot := sum_hull_split3 (h := h) hh3 f c hc1 hch.le
    have hrhs : (∑ i : Fin h, f i.1) =
        ∑ i : Fin h, cross x ((P ∘ σ) ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩)
          ((P ∘ σ) ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_eq : (⟨i.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) =
          ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩ := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      dsimp [f]; rw [hi_eq]
    rw [← hrhs, ← htot, hf0]
    linarith
  · intro w
    by_cases hw0 : w.1 = 0
    · exact ⟨(v0, q, p), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [v0, q, p])), Or.inl (Fin.ext hw0)⟩
    · by_cases hwc : w.1 < c
      · refine ⟨(r, ⟨w.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩,
          ⟨(w.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩),
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w.1, Finset.mem_Ico.mpr ⟨by omega, hwc⟩, rfl⟩)),
          Or.inr (Or.inl (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))⟩
      · by_cases hwh : w.1 < h
        · refine ⟨(p, ⟨w.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩,
            ⟨(w.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩),
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.1, Finset.mem_Ico.mpr ⟨by omega, hwh⟩, rfl⟩),
            Or.inr (Or.inl (Fin.ext (Nat.mod_eq_of_lt hwh).symm))⟩
        · by_cases hwp : w.1 = h
          · exact ⟨(p, q, vc), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [p, q, vc, c])), Or.inl (Fin.ext hwp)⟩
          · by_cases hwq : w.1 = h + 1
            · exact ⟨(p, q, vc), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [p, q, vc, c])), Or.inr (Or.inl (Fin.ext hwq))⟩
            · exact ⟨(q, r, vc), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [q, r, vc, c])),
                Or.inr (Or.inl (Fin.ext (by dsimp [r]; have := w.isLt; omega)))⟩

private lemma templateB_core_props {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (h_0rq : 0 < orient (Q ⟨0, by omega⟩) (Q ⟨h + 2, by omega⟩) (Q ⟨h + 1, by omega⟩))
    (h_0qp : 0 < orient (Q ⟨0, by omega⟩) (Q ⟨h + 1, by omega⟩) (Q ⟨h, by omega⟩))
    (h_rpq : 0 < orient (Q ⟨h + 2, by omega⟩) (Q ⟨h, by omega⟩) (Q ⟨h + 1, by omega⟩))
    (h_prm : 0 < orient (Q ⟨h, by omega⟩) (Q ⟨h + 2, by omega⟩) (Q ⟨h / 2, by omega⟩)) :
    (∀ t ∈ templateB hh3 hn, 0 < orient (Q t.1) (Q t.2.1) (Q t.2.2)) ∧
    (∀ x : ℝ × ℝ, IsGeneric Q x →
      (∑ t ∈ templateB hh3 hn, (cross x (Q t.1) (Q t.2.1) + cross x (Q t.2.1) (Q t.2.2) + cross x (Q t.2.2) (Q t.1))) =
      ∑ i : Fin h, cross x (Q ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩)
        (Q ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)) ∧
    (∀ w : Fin n, ∃ t ∈ templateB hh3 hn, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) := by
  let m : ℕ := h / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmh : m < h := by dsimp [m]; omega
  let v0 : Fin n := ⟨0, by omega⟩
  let vm : Fin n := ⟨m, by omega⟩
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let r : Fin n := ⟨h + 2, by omega⟩
  let core : Finset (Fin n × Fin n × Fin n) := {(v0, r, q), (v0, q, p), (r, p, q), (p, r, vm)}
  let fanR := mkFan hh3 (by omega : h ≤ n) r 0 m
  let fanP := mkFan hh3 (by omega : h ≤ n) p m h
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h1 | hfP
    · rcases Finset.mem_union.mp h1 with hco | hfR
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hco
        rcases hco with rfl | rfl | rfl | rfl
        · exact h_0rq
        · exact h_0qp
        · exact h_rpq
        · exact h_prm
      · exact fan_orient_pos hh3 (by omega) hQ (by dsimp [r]; omega) hmh.le t hfR
    · exact fan_orient_pos hh3 (by omega) hQ (by dsimp [p]; omega) le_rfl t hfP
  · intro x _
    have hd_cR : Disjoint core fanR := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨j, _, rfl⟩
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with heq | heq | heq | heq
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v0, r] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v0, r] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) heq
        dsimp [p] at hv; have := Nat.mod_lt j (show 0 < h by omega); omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [p, r] at hv; omega
    have hd_cP : Disjoint core fanP := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨j, _, rfl⟩
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with heq | heq | heq | heq
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v0, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [v0, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq; dsimp [r, p] at hv; omega
      · have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.2.1.1) heq
        dsimp [r] at hv; have := Nat.mod_lt j (show 0 < h by omega); omega
    have hd_RP : Disjoint fanR fanP := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨_, _, heq⟩
      have hv := congrArg (fun z : Fin n × Fin n × Fin n => z.1.1) heq
      dsimp [p, r] at hv; omega
    change (∑ t ∈ core ∪ fanR ∪ fanP, _) = _
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_cP, hd_RP⟩), Finset.sum_union hd_cR]
    have hcore_sum : (∑ t ∈ core, (cross x (Q t.1) (Q t.2.1) +
        cross x (Q t.2.1) (Q t.2.2) + cross x (Q t.2.2) (Q t.1))) =
        cross x (Q v0) (Q r) + cross x (Q r) (Q vm) +
        cross x (Q vm) (Q p) + cross x (Q p) (Q v0) := by
      have hfst : ∀ a b : Fin n × Fin n × Fin n, a.1.1 ≠ b.1.1 → a ≠ b :=
        fun _ _ hne h => hne (congrArg (fun z => z.1.1) h)
      have hsnd : ∀ a b : Fin n × Fin n × Fin n, a.2.1.1 ≠ b.2.1.1 → a ≠ b :=
        fun _ _ hne h => hne (congrArg (fun z => z.2.1.1) h)
      have hn12 : (v0, r, q) ≠ (v0, q, p) := hsnd _ _ (by dsimp [r, q]; omega)
      have hn13 : (v0, r, q) ≠ (r, p, q) := hfst _ _ (by dsimp [v0, r]; omega)
      have hn14 : (v0, r, q) ≠ (p, r, vm) := hfst _ _ (by dsimp [v0, p]; omega)
      have hn23 : (v0, q, p) ≠ (r, p, q) := hfst _ _ (by dsimp [v0, r]; omega)
      have hn24 : (v0, q, p) ≠ (p, r, vm) := hfst _ _ (by dsimp [v0, p]; omega)
      have hn34 : (r, p, q) ≠ (p, r, vm) := hfst _ _ (by dsimp [r, p]; omega)
      dsimp only [core]
      rw [Finset.sum_insert (by simp [hn12, hn13, hn14]),
        Finset.sum_insert (by simp [hn23, hn24]), Finset.sum_pair hn34]
      have s1 := cross_swap x (Q r) (Q q)
      have s2 := cross_swap x (Q v0) (Q q)
      have s3 := cross_swap x (Q p) (Q q)
      have s4 := cross_swap x (Q r) (Q p)
      linarith
    rw [hcore_sum, sum_mkFan_cross hh3 (by omega) Q x r 0 m (Nat.zero_le m) hmh.le,
      sum_mkFan_cross hh3 (by omega) Q x p m h hmh.le le_rfl]
    have h0_eq : (⟨0 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v0 :=
      Fin.ext (Nat.zero_mod h)
    have hm_eq : (⟨m % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = vm :=
      Fin.ext (Nat.mod_eq_of_lt hmh)
    have hh_eq : (⟨h % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v0 :=
      Fin.ext (Nat.mod_self h)
    rw [h0_eq, hm_eq, hh_eq]
    have sw1 := cross_swap x (Q v0) (Q r)
    have sw2 := cross_swap x (Q r) (Q vm)
    have sw3 := cross_swap x (Q p) (Q vm)
    have sw4 := cross_swap x (Q p) (Q v0)
    let f : ℕ → ℤ := fun j =>
      cross x (Q ⟨j % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
        (Q ⟨(j + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩)
    have htot := sum_hull_split2 (h := h) f m hmh.le
    have hrhs : (∑ i : Fin h, f i.1) =
        ∑ i : Fin h, cross x (Q ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩)
          (Q ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_eq : (⟨i.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) =
          ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩ := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      dsimp [f]; rw [hi_eq]
    rw [← hrhs, ← htot]
    linarith
  · intro w
    by_cases hwm : w.1 < m
    · refine ⟨(r, ⟨w.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩,
        ⟨(w.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩),
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨w.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hwm⟩, rfl⟩)),
        Or.inr (Or.inl (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))⟩
    · by_cases hwh : w.1 < h
      · refine ⟨(p, ⟨w.1 % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩,
          ⟨(w.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.1, Finset.mem_Ico.mpr ⟨by omega, hwh⟩, rfl⟩),
          Or.inr (Or.inl (Fin.ext (Nat.mod_eq_of_lt hwh).symm))⟩
      · by_cases hwp : w.1 = h
        · exact ⟨(r, p, q), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [r, p, q])), Or.inr (Or.inl (Fin.ext hwp))⟩
        · by_cases hwq : w.1 = h + 1
          · exact ⟨(r, p, q), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [r, p, q])), Or.inr (Or.inr (Fin.ext hwq))⟩
          · exact ⟨(r, p, q), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [r, p, q])),
              Or.inl (Fin.ext (by dsimp [r]; have := w.isLt; omega))⟩

private lemma realizes_templateB {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n)) (hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h)
    (hP' : CCWNormalized (h := h) (P ∘ σ))
    (h_0rq : 0 < orient ((P ∘ σ) ⟨0, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩))
    (h_0qp : 0 < orient ((P ∘ σ) ⟨0, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨h, by omega⟩))
    (h_rpq : 0 < orient ((P ∘ σ) ⟨h + 2, by omega⟩) ((P ∘ σ) ⟨h, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩))
    (h_prm : 0 < orient ((P ∘ σ) ⟨h, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩) ((P ∘ σ) ⟨h / 2, by omega⟩)) :
    Realizes (h := h) (templateB hh3 hn) P := by
  obtain ⟨hp, hc, hv⟩ := templateB_core_props hh3 hn hP' h_0rq h_0qp h_rpq h_prm
  exact realizes_of_ccw_perm hh3 (by omega) σ hσ_lt hP' hp hc hv

private lemma realizes_templateB_refl {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n)) (hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h)
    (hP' : CCWNormalized (h := h) (reflectLin ∘ P ∘ σ))
    (h_0rq : 0 < orient ((reflectLin ∘ P ∘ σ) ⟨0, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h + 2, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h + 1, by omega⟩))
    (h_0qp : 0 < orient ((reflectLin ∘ P ∘ σ) ⟨0, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h + 1, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h, by omega⟩))
    (h_rpq : 0 < orient ((reflectLin ∘ P ∘ σ) ⟨h + 2, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h + 1, by omega⟩))
    (h_prm : 0 < orient ((reflectLin ∘ P ∘ σ) ⟨h, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h + 2, by omega⟩) ((reflectLin ∘ P ∘ σ) ⟨h / 2, by omega⟩)) :
    Realizes (h := h) (templateB hh3 hn) P := by
  obtain ⟨hp, hc, hv⟩ := templateB_core_props hh3 hn hP' h_0rq h_0qp h_rpq h_prm
  exact realizes_of_ccw_refl_perm hh3 (by omega) σ hσ_lt hP' hp hc hv

/-! ### Part 5: Case k = 2 (Universal Triangulation K2) -/

private lemma exists_wheel_sector {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    {p q : Fin n} (hp : h ≤ p.1) (hq : h ≤ q.1) (hpq : p ≠ q) :
    ∃ j : Fin h,
      0 < orient (P p) (P ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) (P q) ∧
      0 < orient (P ⟨(j.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) (P p) (P q) := by
  let v : ℕ → Fin n := fun k => ⟨k % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
  -- Since P p ∈ conv(hull vertices), orient (P p) (P q) (P (v k)) takes both + and - values!
  have hE_sign : (∃ k : Fin h, 0 < orient (P p) (P (v k.1)) (P q)) ∧
      (∃ k : Fin h, orient (P p) (P (v k.1)) (P q) < 0) := by
    have hp_ch : P p ∈ convexHull ℝ ((convexHull ℝ (Set.range P)).extremePoints ℝ) := by
      rw [← convexHull_eq_convexHull_extremePoints]; exact subset_convexHull ℝ _ ⟨p, rfl⟩
    constructor
    · by_contra hall
      push Not at hall
      have hneg : ∀ z ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ, orient (P p) z (P q) < 0 := by
        intro z hz
        obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hz
        have hih : i.1 < h := (hP.hull_iff i).mp hz
        have hi_eq : i = v i.1 := Fin.ext (Nat.mod_eq_of_lt hih).symm
        rw [hi_eq]
        have hle := hall ⟨i.1, hih⟩
        have hne : orient (P p) (P (v i.1)) (P q) ≠ 0 := by
          refine orient_ne_zero_gp hP.gp ?_ ?_ hpq <;> intro heq <;>
            have := congrArg Fin.val heq <;> dsimp [v] at this <;>
            have := Nat.mod_lt i.1 (show 0 < h by omega) <;> omega
        exact lt_of_le_of_ne hle hne
      have hneg' : ∀ z ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ, orient (P p) (P q) z > 0 := by
        intro z hz; rw [orient_swap]; linarith [hneg z hz]
      have hp0 := orient_convexHull_pos hneg' hp_ch
      rw [orient_self_outer] at hp0; exact lt_irrefl 0 hp0
    · by_contra hall
      push Not at hall
      have hpos : ∀ z ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ, 0 < orient (P p) z (P q) := by
        intro z hz
        obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hz
        have hih : i.1 < h := (hP.hull_iff i).mp hz
        have hi_eq : i = v i.1 := Fin.ext (Nat.mod_eq_of_lt hih).symm
        rw [hi_eq]
        have hge := hall ⟨i.1, hih⟩
        have hne : orient (P p) (P (v i.1)) (P q) ≠ 0 := by
          refine orient_ne_zero_gp hP.gp ?_ ?_ hpq <;> intro heq <;>
            have := congrArg Fin.val heq <;> dsimp [v] at this <;>
            have := Nat.mod_lt i.1 (show 0 < h by omega) <;> omega
        exact lt_of_le_of_ne hge (Ne.symm hne)
      have hpos' : ∀ z ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ, orient (P p) (P q) z < 0 := by
        intro z hz; rw [orient_swap]; linarith [hpos z hz]
      have hp0 := orient_convexHull_neg hpos' hp_ch
      rw [orient_self_outer] at hp0; exact lt_irrefl 0 hp0
  obtain ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩ := hE_sign
  -- Walk forward from k₀ to find first drop from > 0 to < 0
  let dist : ℕ := (k₁.1 + h - k₀.1) % h
  have hdist_pos : 0 < dist := by
    have hne : k₀ ≠ k₁ := fun h => by subst h; linarith
    dsimp [dist]
    have h0 := k₀.isLt; have h1 := k₁.isLt
    by_cases hle : k₀.1 ≤ k₁.1
    · rw [show k₁.1 + h - k₀.1 = (k₁.1 - k₀.1) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      have : k₀.1 ≠ k₁.1 := fun h => hne (Fin.ext h)
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  let S : Finset ℕ := (Finset.Icc 1 dist).filter (fun d => orient (P p) (P (v (k₀.1 + d))) (P q) < 0)
  have hSne : S.Nonempty := by
    refine ⟨dist, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
    have hmod : v (k₀.1 + dist) = v k₁.1 := by
      apply Fin.ext; dsimp [v, dist]
      have h0 := k₀.isLt; have h1 := k₁.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k₀.1 + (k₁.1 + h - k₀.1) = k₁.1 + h by omega,
        Nat.add_mod_right]
    rw [hmod]; exact hk₁
  let d₀ := S.min' hSne
  have hd₀_mem := Finset.min'_mem S hSne
  rcases Finset.mem_filter.mp hd₀_mem with ⟨hd₀_icc, hd₀_neg⟩
  rcases Finset.mem_Icc.mp hd₀_icc with ⟨hd1, hdd⟩
  let j : Fin h := ⟨(k₀.1 + (d₀ - 1)) % h, Nat.mod_lt _ (by omega)⟩
  have hvj : (⟨j.1, lt_of_lt_of_le j.isLt hhn⟩ : Fin n) = v (k₀.1 + (d₀ - 1)) := rfl
  have hvj1 : (⟨(j.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) = v (k₀.1 + d₀) := by
    apply Fin.ext; dsimp [v, j]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  refine ⟨j, ?_, ?_⟩
  · rw [hvj]
    by_cases hd_eq1 : d₀ = 1
    · rw [hd_eq1]; simpa using hk₀
    · have hnot : d₀ - 1 ∉ S := fun hm => by have := Finset.min'_le S (d₀ - 1) hm; omega
      have hnot_neg : ¬ orient (P p) (P (v (k₀.1 + (d₀ - 1)))) (P q) < 0 := fun hlt =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩)
      have hne : orient (P p) (P (v (k₀.1 + (d₀ - 1)))) (P q) ≠ 0 := by
        refine orient_ne_zero_gp hP.gp ?_ ?_ hpq <;> intro heq <;>
          have := congrArg Fin.val heq <;> dsimp [v] at this <;>
          have := Nat.mod_lt (k₀.1 + (d₀ - 1)) (show 0 < h by omega) <;> omega
      exact lt_of_le_of_ne (not_lt.mp hnot_neg) (Ne.symm hne)
  · rw [hvj1, orient_swap12]; linarith

private lemma realizes_K2_of_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 2 = n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P) :
    Realizes (h := h) (templateK2 hh3 hn) P := by
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  obtain ⟨j, hj1, hj2⟩ := exists_wheel_sector hh3 (by omega) hP (p := p) (q := q)
    (by dsimp [p]; omega) (by dsimp [q]; omega) (by intro heq; have := congrArg Fin.val heq; dsimp [p, q] at this; omega)
  let σ := buildPerm (by omega : h ≤ n) (rotHull (by omega) j.1) (Equiv.refl (Fin (n - h)))
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := buildPerm_lt (by omega : h ≤ n) (rotHull (by omega) j.1) (Equiv.refl (Fin (n - h)))
  have hP' := ccwNormalized_rot hh3 (by omega) hP j.1 (Equiv.refl (Fin (n - h)))
  have hσ0 : σ ⟨0, by omega⟩ = ⟨j.1, lt_of_lt_of_le j.isLt (by omega)⟩ := by
    simp [σ, buildPerm, rotHull, show 0 < h by omega, Nat.mod_eq_of_lt j.isLt]
  have hσ1 : σ ⟨1, by omega⟩ = ⟨(j.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
    simp [σ, buildPerm, rotHull, show 1 < h by omega]
  have hσp : σ ⟨h, by omega⟩ = p := by
    apply Fin.ext; simp [σ, buildPerm, p]
  have hσq : σ ⟨h + 1, by omega⟩ = q := by
    apply Fin.ext; simp [σ, buildPerm, q]
  refine realizes_templateK2 hh3 hn σ hσ_lt hP' ?_ ?_ ?_
  · simp only [Function.comp_apply, hσq, hσp, hσ0]
    rw [orient_cycle]; exact hj1
  · simp only [Function.comp_apply, hσq, hσ0, hσ1]
    rw [orient_cycle]; exact hP.inner_pos j q (by dsimp [q]; omega)
  · simp only [Function.comp_apply, hσq, hσ1, hσp]
    rw [orient_cycle]; exact hj2

/-! ### Part 6: Case k = 3 (The 3-Triangulation Pigeonhole Family {A_h, B_h, C_h}) -/

private noncomputable def mkPerm3 {n h : ℕ} (hn : h + 3 = n) (i0 i1 i2 : Fin 3)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) : Equiv.Perm (Fin (n - h)) := by
  have heq3 : n - h = 3 := by omega
  let f : Fin 3 → Fin 3 := fun
    | ⟨0, _⟩ => i0
    | ⟨1, _⟩ => i1
    | ⟨2, _⟩ => i2
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals (first | exact (h01 hab).elim | exact (h01.symm hab).elim | exact (h02 hab).elim | exact (h02.symm hab).elim | exact (h12 hab).elim | exact (h12.symm hab).elim)
  let p3 : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  exact (finCongr heq3).trans (p3.trans (finCongr heq3).symm)

private lemma buildPerm_rot_hull {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    (rot : ℕ) (σI : Equiv.Perm (Fin (n - h))) (k : ℕ) (hk : k < h) :
    buildPerm hhn (rotHull (by omega) rot) σI ⟨k, lt_of_lt_of_le hk hhn⟩ =
      ⟨(rot + k) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ := by
  simp [buildPerm, rotHull, hk]

private lemma buildPerm_refl_hull {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    (rot : ℕ) (σI : Equiv.Perm (Fin (n - h))) (k : ℕ) (hk : k < h) :
    buildPerm hhn (reflHull (by omega) rot) σI ⟨k, lt_of_lt_of_le hk hhn⟩ =
      ⟨(rot % h + h - k) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ := by
  simp [buildPerm, reflHull, hk]

private lemma buildPerm_inner_mkPerm3 {n h : ℕ} (hn : h + 3 = n)
    (σH : Equiv.Perm (Fin h)) (i0 i1 i2 : Fin 3)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    buildPerm (by omega : h ≤ n) σH (mkPerm3 hn i0 i1 i2 h01 h02 h12) ⟨h, by omega⟩ =
      ⟨h + i0.1, by have := i0.isLt; omega⟩ ∧
    buildPerm (by omega : h ≤ n) σH (mkPerm3 hn i0 i1 i2 h01 h02 h12) ⟨h + 1, by omega⟩ =
      ⟨h + i1.1, by have := i1.isLt; omega⟩ ∧
    buildPerm (by omega : h ≤ n) σH (mkPerm3 hn i0 i1 i2 h01 h02 h12) ⟨h + 2, by omega⟩ =
      ⟨h + i2.1, by have := i2.isLt; omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [buildPerm, Equiv.coe_fn_mk, lt_irrefl, ↓reduceDIte, mkPerm3, Equiv.trans_apply,
      finCongr_apply, Fin.cast_mk, Equiv.ofBijective_apply]
    have h0 : (⟨h - h, by omega⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext (by simp)
    rw [h0]; rfl
  · apply Fin.ext
    have hnot : ¬ (h + 1 < h) := by omega
    simp only [buildPerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte, mkPerm3, Equiv.trans_apply,
      finCongr_apply, Fin.cast_mk, Equiv.ofBijective_apply]
    have h1 : (⟨h + 1 - h, by omega⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
    rw [h1]; rfl
  · apply Fin.ext
    have hnot : ¬ (h + 2 < h) := by omega
    simp only [buildPerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte, mkPerm3, Equiv.trans_apply,
      finCongr_apply, Fin.cast_mk, Equiv.ofBijective_apply]
    have h2 : (⟨h + 2 - h, by omega⟩ : Fin 3) = ⟨2, by decide⟩ := Fin.ext (by dsimp only; omega)
    rw [h2]; rfl

private lemma exists_fan_tri_of_inner {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P) {x : Fin n} (hx : h ≤ x.1) :
    ∃ (j : ℕ) (_ : 1 ≤ j) (_ : j + 1 < h),
      P x ∈ convexHull ℝ ({P ⟨0, by omega⟩, P ⟨j, by omega⟩, P ⟨j + 1, by omega⟩} : Set (ℝ × ℝ)) := by
  let v : ℕ → Fin n := fun k => ⟨k % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
  have hall : ∀ i : Fin h, 0 < orient (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
      (P ⟨(i.1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩) (P x) :=
    fun i => hP.inner_pos i x hx
  have hfirst : ∃ k ∈ Finset.Ico 2 h, orient (P (v 0)) (P (v k)) (P x) < 0 := by
    refine ⟨h - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hlast_pos := hall ⟨h - 1, by omega⟩
    have h1 : (⟨(h - 1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) = v 0 := by
      apply Fin.ext; simp [v, show h - 1 + 1 = h by omega]
    have h2 : (⟨h - 1, lt_of_lt_of_le (by omega) hhn⟩ : Fin n) = v (h - 1) := by
      apply Fin.ext; dsimp [v]; rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hlast_pos
    rw [orient_swap12]; linarith
  let S := (Finset.Ico 2 h).filter (fun k => orient (P (v 0)) (P (v k)) (P x) < 0)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hfirst; exact ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
  let k₀ := S.min' hSne
  have hk₀_mem := Finset.min'_mem S hSne
  rcases Finset.mem_filter.mp hk₀_mem with ⟨hk₀_ico, hk₀_neg⟩
  rcases Finset.mem_Ico.mp hk₀_ico with ⟨hk2, hkh⟩
  refine ⟨k₀ - 1, by omega, by omega, ?_⟩
  have hpos : 0 < orient (P ⟨0, by omega⟩) (P ⟨k₀ - 1, by omega⟩) (P ⟨k₀ - 1 + 1, by omega⟩) := by
    have h := hP.hull_ccw ⟨0, by omega⟩ ⟨k₀ - 1, by omega⟩ ⟨k₀ - 1 + 1, by omega⟩
      (by show 0 < k₀ - 1; omega) (by show k₀ - 1 < k₀ - 1 + 1; omega)
    exact h
  rw [mem_convexHull_tri_iff hpos]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk_eq2 : k₀ = 2
    · have hk1 : (⟨k₀ - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hk1]
      have h0 := hall ⟨0, by omega⟩
      have h1 : (⟨(0 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h1] at h0; exact h0.le
    · have hnot : k₀ - 1 ∉ S := fun hm => by have := Finset.min'_le S (k₀ - 1) hm; omega
      have hnot_neg : ¬ orient (P (v 0)) (P (v (k₀ - 1))) (P x) < 0 := fun hlt =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt⟩)
      have hv0 : v 0 = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod h)
      have hvk : v (k₀ - 1) = ⟨k₀ - 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hv0, hvk] at hnot_neg
      exact not_lt.mp hnot_neg
  · have hi := hall ⟨k₀ - 1, by omega⟩
    have hmod : (⟨(k₀ - 1 + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
        ⟨k₀ - 1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hmod] at hi; exact hi.le
  · have hv0 : v 0 = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod h)
    have hvk : v k₀ = ⟨k₀ - 1 + 1, by omega⟩ := Fin.ext (by dsimp [v]; rw [Nat.mod_eq_of_lt hkh]; omega)
    rw [hv0, hvk] at hk₀_neg
    rw [orient_swap12]; linarith

private lemma chord_orient_pos_of_same_side {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    {a b : Fin n} (ha : h ≤ a.1) (hb : h ≤ b.1) (_hab : a ≠ b)
    {u w : Fin h} (huw : u < w)
    (hsame : (∀ k : Fin h, u ≤ k → k ≤ w → orient (P a) (P b) (P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) < 0) ∨
             (∀ k : Fin h, u ≤ k → k ≤ w → 0 < orient (P a) (P b) (P ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩))) :
    0 < orient (P ⟨u.1, lt_of_lt_of_le u.isLt hhn⟩) (P ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩) (P a) := by
  -- Rotate P by u.1 so u becomes 0 and w becomes d = w.1 - u.1!
  let σ := buildPerm hhn (rotHull (by omega) u.1) (Equiv.refl (Fin (n - h)))
  have hP' : CCWNormalized (h := h) (P ∘ σ) := ccwNormalized_rot hh3 hhn hP u.1 (Equiv.refl (Fin (n - h)))
  have hσa : σ a = a := by apply Fin.ext; simp [σ, buildPerm, show ¬ a.1 < h by omega]; omega
  have hσb : σ b = b := by apply Fin.ext; simp [σ, buildPerm, show ¬ b.1 < h by omega]; omega
  have hσu : σ ⟨0, by omega⟩ = ⟨u.1, lt_of_lt_of_le u.isLt hhn⟩ := by
    rw [buildPerm_rot_hull hh3 hhn u.1 _ 0 (by omega)]; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
  let d : ℕ := w.1 - u.1
  have hd_pos : 0 < d := by have : u.1 < w.1 := huw; omega
  have hd_lt : d < h := by have := w.isLt; omega
  have hσw : σ ⟨d, lt_of_lt_of_le hd_lt hhn⟩ = ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩ := by
    rw [buildPerm_rot_hull hh3 hhn u.1 _ d hd_lt]
    apply Fin.ext; dsimp [d]
    have : u.1 < w.1 := huw
    rw [show u.1 + (w.1 - u.1) = w.1 by omega, Nat.mod_eq_of_lt w.isLt]
  obtain ⟨j, hj1, hjh, ha_tri⟩ := exists_fan_tri_of_inner hh3 hhn hP' ha
  have hne_uw : (⟨u.1, lt_of_lt_of_le u.isLt hhn⟩ : Fin n) ≠ ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩ := by
    intro heq; exact huw.ne (Fin.ext (congrArg (Fin.val (n := n)) heq))
  have hne_o : orient (P ⟨u.1, lt_of_lt_of_le u.isLt hhn⟩) (P ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩) (P a) ≠ 0 := by
    refine orient_ne_zero_gp hP.gp hne_uw ?_ ?_ <;> intro heq <;>
      have hv := congrArg Fin.val heq <;> dsimp only at hv <;> have := u.isLt <;> have := w.isLt <;> omega
  by_cases hjd : d ≤ j
  · have hge : 0 ≤ orient ((P ∘ σ) ⟨0, by omega⟩) ((P ∘ σ) ⟨d, lt_of_lt_of_le hd_lt hhn⟩) ((P ∘ σ) a) := by
      refine orient_convexHull_nonneg ?_ ha_tri
      rintro z (rfl | rfl | rfl)
      · rw [orient_self_outer]
      · by_cases heq : d = j
        · subst heq; rw [orient_self_right]
        · exact (hP'.hull_ccw ⟨0, by omega⟩ ⟨d, hd_lt⟩ ⟨j, by omega⟩
            (by show 0 < d; omega) (by show d < j; omega)).le
      · exact (hP'.hull_ccw ⟨0, by omega⟩ ⟨d, hd_lt⟩ ⟨j + 1, by omega⟩
          (by show 0 < d; omega) (by show d < j + 1; omega)).le
    simp only [Function.comp_apply, hσu, hσw, hσa] at hge
    exact lt_of_le_of_ne hge (Ne.symm hne_o)
  · exfalso
    -- j + 1 ≤ d, so 0, j, j + 1 all map into [u, w]!
    have hmap : ∀ (t : ℕ) (_ : t ≤ d), ∃ k : Fin h, u ≤ k ∧ k ≤ w ∧
        σ ⟨t, lt_of_lt_of_le (by omega) hhn⟩ = ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩ := by
      intro t ht
      have htu : u.1 + t < h := by have := w.isLt; have : u.1 < w.1 := huw; omega
      refine ⟨⟨u.1 + t, htu⟩, by show u.1 ≤ u.1 + t; omega,
        by show u.1 + t ≤ w.1; have : u.1 < w.1 := huw; omega, ?_⟩
      rw [buildPerm_rot_hull hh3 hhn u.1 _ t (by omega)]
      apply Fin.ext; exact Nat.mod_eq_of_lt htu
    rcases hsame with hall_neg | hall_pos
    · have hlt : orient (P a) (P b) ((P ∘ σ) a) < 0 := by
        refine orient_convexHull_neg ?_ ha_tri
        rintro z (rfl | rfl | rfl)
        · obtain ⟨k, hk1, hk2, hkeq⟩ := hmap 0 (Nat.zero_le d)
          simp only [Function.comp_apply, hkeq]; exact hall_neg k hk1 hk2
        · obtain ⟨k, hk1, hk2, hkeq⟩ := hmap j (by omega)
          simp only [Function.comp_apply, hkeq]; exact hall_neg k hk1 hk2
        · obtain ⟨k, hk1, hk2, hkeq⟩ := hmap (j + 1) (by omega)
          simp only [Function.comp_apply, hkeq]; exact hall_neg k hk1 hk2
      simp only [Function.comp_apply, hσa, orient_self_outer] at hlt
      exact lt_irrefl 0 hlt
    · have hgt : 0 < orient (P a) (P b) ((P ∘ σ) a) := by
        refine orient_convexHull_pos ?_ ha_tri
        rintro z (rfl | rfl | rfl)
        · obtain ⟨k, hk1, hk2, hkeq⟩ := hmap 0 (Nat.zero_le d)
          simp only [Function.comp_apply, hkeq]; exact hall_pos k hk1 hk2
        · obtain ⟨k, hk1, hk2, hkeq⟩ := hmap j (by omega)
          simp only [Function.comp_apply, hkeq]; exact hall_pos k hk1 hk2
        · obtain ⟨k, hk1, hk2, hkeq⟩ := hmap (j + 1) (by omega)
          simp only [Function.comp_apply, hkeq]; exact hall_pos k hk1 hk2
      simp only [Function.comp_apply, hσa, orient_self_outer] at hgt
      exact lt_irrefl 0 hgt

private lemma mkA_of_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (rot : ℕ) (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hp1 : 0 < orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
        (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩))
    (hp2 : orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨rot % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0)
    (hp3 : orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨(rot + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0)
    (hp4 : orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩) (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
        (Q ⟨(rot + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0) :
    Realizes (h := h) (templateA hh3 hn) Q := by
  have hhn : h ≤ n := by omega
  let σI := mkPerm3 hn i0 i1 i2 h01 h02 h12
  let σ := buildPerm hhn (rotHull (by omega) rot) σI
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := buildPerm_lt hhn (rotHull (by omega) rot) σI
  have hQ' : CCWNormalized (h := h) (Q ∘ σ) := ccwNormalized_rot hh3 hhn hQ rot σI
  obtain ⟨hsp, hsq, hsr⟩ := buildPerm_inner_mkPerm3 hn (rotHull (by omega) rot) i0 i1 i2 h01 h02 h12
  change σ ⟨h, by omega⟩ = ⟨h + i0.1, _⟩ at hsp
  change σ ⟨h + 1, by omega⟩ = ⟨h + i1.1, _⟩ at hsq
  change σ ⟨h + 2, by omega⟩ = ⟨h + i2.1, _⟩ at hsr
  refine realizes_templateA hh3 hn σ hσ_lt hQ' ?_ ?_ ?_ ?_
  · simp only [Function.comp_apply, hsp, hsq, hsr]; exact hp1
  · simp only [Function.comp_apply, hsp, hsq,
      show σ ⟨0, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI 0 (by omega), Nat.add_zero]
    rw [orient_cycle, orient_swap12]; linarith
  · simp only [Function.comp_apply, hsq, hsr,
      show σ ⟨1, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI 1 (by omega)]
    rw [orient_cycle, orient_swap12]; linarith
  · simp only [Function.comp_apply, hsp, hsr,
      show σ ⟨1 + (h - 1) / 2, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI (1 + (h - 1) / 2) (by omega)]
    rw [orient_cycle, orient_swap12]; linarith

private lemma mkC_of_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (rot : ℕ) (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hp1 : 0 < orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨(rot + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩))
    (hp2 : 0 < orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨(rot + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩))
    (hp3 : orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨rot % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0)
    (hp4 : orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨(rot + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0) :
    Realizes (h := h) (templateC hh3 hn) Q := by
  have hhn : h ≤ n := by omega
  let σI := mkPerm3 hn i0 i1 i2 h01 h02 h12
  let σ := buildPerm hhn (rotHull (by omega) rot) σI
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := buildPerm_lt hhn (rotHull (by omega) rot) σI
  have hQ' : CCWNormalized (h := h) (Q ∘ σ) := ccwNormalized_rot hh3 hhn hQ rot σI
  obtain ⟨hsp, hsq, hsr⟩ := buildPerm_inner_mkPerm3 hn (rotHull (by omega) rot) i0 i1 i2 h01 h02 h12
  change σ ⟨h, by omega⟩ = ⟨h + i0.1, _⟩ at hsp
  change σ ⟨h + 1, by omega⟩ = ⟨h + i1.1, _⟩ at hsq
  change σ ⟨h + 2, by omega⟩ = ⟨h + i2.1, _⟩ at hsr
  refine realizes_templateC hh3 hn σ hσ_lt hQ' ?_ ?_ ?_ ?_
  · simp only [Function.comp_apply, hsp, hsq,
      show σ ⟨1 + (h - 1) / 2, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI (1 + (h - 1) / 2) (by omega)]
    exact hp1
  · simp only [Function.comp_apply, hsq, hsr,
      show σ ⟨1 + (h - 1) / 2, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI (1 + (h - 1) / 2) (by omega)]
    exact hp2
  · simp only [Function.comp_apply, hsp, hsq,
      show σ ⟨0, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI 0 (by omega), Nat.add_zero]
    rw [orient_cycle, orient_swap12]; linarith
  · simp only [Function.comp_apply, hsq, hsr,
      show σ ⟨1, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI 1 (by omega)]
    rw [orient_cycle, orient_swap12]; linarith

private lemma mkB_of_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (rot : ℕ) (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hp1 : orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨rot % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0)
    (hp2 : orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨rot % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0)
    (hp3 : 0 < orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩))
    (hp4 : orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩) (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
        (Q ⟨(rot + h / 2) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0) :
    Realizes (h := h) (templateB hh3 hn) Q := by
  have hhn : h ≤ n := by omega
  let σI := mkPerm3 hn i0 i1 i2 h01 h02 h12
  let σ := buildPerm hhn (rotHull (by omega) rot) σI
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := buildPerm_lt hhn (rotHull (by omega) rot) σI
  have hQ' : CCWNormalized (h := h) (Q ∘ σ) := ccwNormalized_rot hh3 hhn hQ rot σI
  obtain ⟨hsp, hsq, hsr⟩ := buildPerm_inner_mkPerm3 hn (rotHull (by omega) rot) i0 i1 i2 h01 h02 h12
  change σ ⟨h, by omega⟩ = ⟨h + i0.1, _⟩ at hsp
  change σ ⟨h + 1, by omega⟩ = ⟨h + i1.1, _⟩ at hsq
  change σ ⟨h + 2, by omega⟩ = ⟨h + i2.1, _⟩ at hsr
  refine realizes_templateB hh3 hn σ hσ_lt hQ' ?_ ?_ ?_ ?_
  · simp only [Function.comp_apply, hsq, hsr,
      show σ ⟨0, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI 0 (by omega), Nat.add_zero]
    rw [orient_cycle, orient_swap12]; linarith
  · simp only [Function.comp_apply, hsp, hsq,
      show σ ⟨0, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI 0 (by omega), Nat.add_zero]
    rw [orient_cycle, orient_swap12]; linarith
  · simp only [Function.comp_apply, hsp, hsq, hsr]; exact hp3
  · simp only [Function.comp_apply, hsp, hsr,
      show σ ⟨h / 2, by omega⟩ = _ from buildPerm_rot_hull hh3 hhn rot σI (h / 2) (by omega)]
    rw [orient_swap12]; linarith

private lemma mkB_refl_of_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (rot : ℕ) (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hp1 : orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨rot % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0)
    (hp2 : orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
        (Q ⟨rot % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0)
    (hp3 : 0 < orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩))
    (hp4 : orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨(rot % h + h - h / 2) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) < 0) :
    Realizes (h := h) (templateB hh3 hn) Q := by
  have hhn : h ≤ n := by omega
  let σI := mkPerm3 hn i0 i1 i2 h01 h02 h12
  let σ := buildPerm hhn (reflHull (by omega) rot) σI
  have hσ_lt : ∀ i : Fin n, (σ i).1 < h ↔ i.1 < h := buildPerm_lt hhn (reflHull (by omega) rot) σI
  have hQ' : CCWNormalized (h := h) (reflectLin ∘ Q ∘ σ) := ccwNormalized_refl_rot hh3 hhn hQ rot σI
  obtain ⟨hsp, hsq, hsr⟩ := buildPerm_inner_mkPerm3 hn (reflHull (by omega) rot) i0 i1 i2 h01 h02 h12
  change σ ⟨h, by omega⟩ = ⟨h + i0.1, _⟩ at hsp
  change σ ⟨h + 1, by omega⟩ = ⟨h + i1.1, _⟩ at hsq
  change σ ⟨h + 2, by omega⟩ = ⟨h + i2.1, _⟩ at hsr
  have hr0 : (rot % h + h - 0) % h = rot % h := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
  refine realizes_templateB_refl hh3 hn σ hσ_lt hQ' ?_ ?_ ?_ ?_
  · simp only [Function.comp_apply, hsq, hsr,
      show σ ⟨0, by omega⟩ = _ from buildPerm_refl_hull hh3 hhn rot σI 0 (by omega), hr0, orient_reflect]
    rw [neg_pos, orient_cycle]; exact hp1
  · simp only [Function.comp_apply, hsp, hsq,
      show σ ⟨0, by omega⟩ = _ from buildPerm_refl_hull hh3 hhn rot σI 0 (by omega), hr0, orient_reflect]
    rw [neg_pos, orient_cycle]; exact hp2
  · simp only [Function.comp_apply, hsp, hsq, hsr, orient_reflect]
    rw [orient_cycle, orient_swap12, neg_neg]; exact hp3
  · simp only [Function.comp_apply, hsp, hsr,
      show σ ⟨h / 2, by omega⟩ = _ from buildPerm_refl_hull hh3 hhn rot σI (h / 2) (by omega), orient_reflect]
    rw [neg_pos]; exact hp4

private lemma realizes_degen_of_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (v0 : Fin h) (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hpqr' : 0 < orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
        (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩))
    (hv0_1 : orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨v0.1, lt_of_lt_of_le v0.isLt (by omega)⟩) < 0)
    (hv0_2 : orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨v0.1, lt_of_lt_of_le v0.isLt (by omega)⟩) < 0)
    (hrest : ∀ j : Fin h, j ≠ v0 →
      0 < orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
          (Q ⟨j.1, lt_of_lt_of_le j.isLt (by omega)⟩) ∧
      0 < orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
          (Q ⟨j.1, lt_of_lt_of_le j.isLt (by omega)⟩) ∧
      orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩) (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
          (Q ⟨j.1, lt_of_lt_of_le j.isLt (by omega)⟩) < 0) :
    Realizes (h := h) (templateB hh3 hn) Q ∧ Realizes (h := h) (templateC hh3 hn) Q := by
  have hhn : h ≤ n := by omega
  let c := 1 + (h - 1) / 2
  have hrotB : (⟨(v0.1 + h / 2) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) ≠ v0 := by
    intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
    have := v0.isLt
    by_cases hlt : v0.1 + h / 2 < h
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hB : Realizes (h := h) (templateB hh3 hn) Q := by
    refine mkB_of_ccw hh3 hn hQ v0.1 i0 i1 i2 h01 h02 h12 ?_ ?_ ?_ ?_
    · simpa [Nat.mod_eq_of_lt v0.isLt] using hv0_2
    · simpa [Nat.mod_eq_of_lt v0.isLt] using hv0_1
    · rw [← orient_cycle, ← orient_cycle]; exact hpqr'
    · exact (hrest _ hrotB).2.2
  let rotC := (v0.1 + h - c) % h
  have hrotC_c : (rotC + c) % h = v0.1 := by
    dsimp [rotC, c]; have := v0.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show v0.1 + h - (1 + (h - 1) / 2) + (1 + (h - 1) / 2) = v0.1 + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt v0.isLt]
  have hrotC_0 : (⟨rotC % h, Nat.mod_lt _ (by omega)⟩ : Fin h) ≠ v0 := by
    intro heq; have hv := congrArg Fin.val heq; dsimp [rotC, c] at hv
    rw [Nat.mod_mod] at hv; have := v0.isLt
    by_cases hle : 1 + (h - 1) / 2 ≤ v0.1
    · rw [show v0.1 + h - (1 + (h - 1) / 2) = (v0.1 - (1 + (h - 1) / 2)) + h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hrotC_1 : (⟨(rotC + 1) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) ≠ v0 := by
    intro heq; have hv := congrArg Fin.val heq; dsimp [rotC, c] at hv
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv; have := v0.isLt
    by_cases hle : 1 + (h - 1) / 2 ≤ v0.1 + 1
    · rw [show v0.1 + h - (1 + (h - 1) / 2) + 1 = (v0.1 + 1 - (1 + (h - 1) / 2)) + h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hC : Realizes (h := h) (templateC hh3 hn) Q := by
    refine mkC_of_ccw hh3 hn hQ rotC i2 i1 i0 h12.symm h02.symm h01.symm ?_ ?_ ?_ ?_
    · rw [show (⟨(rotC + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
          ⟨v0.1, lt_of_lt_of_le v0.isLt hhn⟩ from Fin.ext hrotC_c]
      rw [orient_swap12]; exact neg_pos.mpr hv0_2
    · rw [show (⟨(rotC + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
          ⟨v0.1, lt_of_lt_of_le v0.isLt hhn⟩ from Fin.ext hrotC_c]
      rw [orient_swap12]; exact neg_pos.mpr hv0_1
    · rw [orient_swap12]; exact neg_lt_zero.mpr (hrest _ hrotC_0).2.1
    · rw [orient_swap12]; exact neg_lt_zero.mpr (hrest _ hrotC_1).1
  exact ⟨hB, hC⟩

private lemma realizes_nondegen_of_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (H0 H1 H2 : Fin h → Prop)
    (hH0 : ∀ k : Fin h, H0 k ↔ orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
        (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt (by omega)⟩) < 0)
    (hH1 : ∀ k : Fin h, H1 k ↔ orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
        (Q ⟨h + i2.1, by have := i2.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt (by omega)⟩) < 0)
    (hH2 : ∀ k : Fin h, H2 k ↔ orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
        (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt (by omega)⟩) < 0)
    (hpqr' : 0 < orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
        (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩))
    (hna' : ∀ k : Fin h, ¬ (H0 k ∧ H1 k ∧ H2 k))
    (a : ℕ) (ha : a < h)
    (hHa : H0 ⟨a, ha⟩)
    (hHb : H1 ⟨(a + 1) % h, Nat.mod_lt _ (by omega)⟩)
    (hHvc : H2 ⟨(a + 1 + (h - 1) / 2) % h, Nat.mod_lt _ (by omega)⟩)
    (harc1 : ∀ d : ℕ, 1 ≤ d → d ≤ 1 + (h - 1) / 2 →
      H1 ⟨(a + d) % h, Nat.mod_lt _ (by omega)⟩ ∨ H2 ⟨(a + d) % h, Nat.mod_lt _ (by omega)⟩)
    (hconv0 : ∀ d₁ d₂ : ℕ, 1 + (h - 1) / 2 ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ h →
      H0 ⟨(a + d₁) % h, Nat.mod_lt _ (by omega)⟩ →
      H0 ⟨(a + d₂) % h, Nat.mod_lt _ (by omega)⟩ →
      ∀ d : ℕ, d₁ ≤ d → d ≤ d₂ → H0 ⟨(a + d) % h, Nat.mod_lt _ (by omega)⟩)
    (hnoH1_arc2 : ∀ d : ℕ, 1 + (h - 1) / 2 ≤ d → d ≤ h →
      ¬ H1 ⟨(a + (1 + (h - 1) / 2)) % h, Nat.mod_lt _ (by omega)⟩ →
      ¬ H1 ⟨a, ha⟩ →
      ¬ H1 ⟨(a + d) % h, Nat.mod_lt _ (by omega)⟩) :
    (Realizes (h := h) (templateA hh3 hn) Q ∧ Realizes (h := h) (templateB hh3 hn) Q) ∨
    (Realizes (h := h) (templateA hh3 hn) Q ∧ Realizes (h := h) (templateC hh3 hn) Q) := by
  classical
  have hhn : h ≤ n := by omega
  let m1 := (h - 1) / 2
  let vc : Fin h := ⟨(a + 1 + m1) % h, Nat.mod_lt _ (by omega)⟩
  have hA : Realizes (h := h) (templateA hh3 hn) Q := by
    refine mkA_of_ccw hh3 hn hQ a i0 i1 i2 h01 h02 h12 hpqr' ?_ ?_ ?_
    · have := (hH0 ⟨a, ha⟩).mp hHa; simpa [Nat.mod_eq_of_lt ha] using this
    · exact (hH1 ⟨(a + 1) % h, Nat.mod_lt _ (by omega)⟩).mp hHb
    · have hadd : a + (1 + m1) = a + 1 + m1 := by omega
      rw [hadd]; exact (hH2 vc).mp hHvc
  have hne_0 : ∀ k : Fin h, orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
      (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) ≠ 0 := by
    intro k; refine orient_ne_zero_gp hQ.gp ?_ ?_ ?_ <;> intro heq <;>
      have hv := congrArg Fin.val heq <;> dsimp only at hv <;> have := k.isLt <;> have := i0.isLt <;> have := i1.isLt
    · exact h01 (Fin.ext (by omega))
    · omega
    · omega
  have hne_1 : ∀ k : Fin h, orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
      (Q ⟨h + i2.1, by have := i2.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) ≠ 0 := by
    intro k; refine orient_ne_zero_gp hQ.gp ?_ ?_ ?_ <;> intro heq <;>
      have hv := congrArg Fin.val heq <;> dsimp only at hv <;> have := k.isLt <;> have := i1.isLt <;> have := i2.isLt
    · exact h12 (Fin.ext (by omega))
    · omega
    · omega
  have hne_2 : ∀ k : Fin h, orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
      (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) ≠ 0 := by
    intro k; refine orient_ne_zero_gp hQ.gp ?_ ?_ ?_ <;> intro heq <;>
      have hv := congrArg Fin.val heq <;> dsimp only at hv <;> have := k.isLt <;> have := i2.isLt <;> have := i0.isLt
    · exact h02.symm (Fin.ext (by omega))
    · omega
    · omega
  by_cases hvc0 : H0 vc
  · have hvc_not1 : ¬ H1 vc := fun h1' => hna' vc ⟨hvc0, h1', hHvc⟩
    by_cases hodd : h % 2 = 1
    · left; refine ⟨hA, ?_⟩
      have hback : (vc.1 % h + h - h / 2) % h = (a + 1) % h := by
        dsimp [vc, m1]
        rw [Nat.mod_mod]
        have h1 : (a + 1 + (h - 1) / 2) % h + h - h / 2 =
            (a + 1 + (h - 1) / 2) % h + (h - h / 2) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a + 1 + (h - 1) / 2 + (h - h / 2) = (a + 1) + h by omega, Nat.add_mod_right]
      refine mkB_refl_of_ccw hh3 hn hQ vc.1 i1 i0 i2 h01.symm h12 h02 ?_ ?_ ?_ ?_
      · simpa [Nat.mod_eq_of_lt vc.isLt] using (hH2 vc).mp hHvc
      · simpa [Nat.mod_eq_of_lt vc.isLt] using (hH0 vc).mp hvc0
      · exact hpqr'
      · rw [show (⟨(vc.1 % h + h - h / 2) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
            ⟨(a + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ from Fin.ext hback]
        exact (hH1 ⟨(a + 1) % h, Nat.mod_lt _ (by omega)⟩).mp hHb
    · have heven : h % 2 = 0 := by omega
      let k := h / 2
      have hvc_k : vc.1 = (a + k) % h := by dsimp [vc, m1, k]; congr 1; omega
      have hvc_plus_k : (vc.1 + k) % h = a := by
        rw [hvc_k, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a + k + k = a + h by dsimp [k]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      by_cases ha1 : H1 ⟨a, ha⟩
      · left; refine ⟨hA, ?_⟩
        refine mkB_of_ccw hh3 hn hQ vc.1 i2 i0 i1 h02.symm h12.symm h01 ?_ ?_ ?_ ?_
        · simpa [Nat.mod_eq_of_lt vc.isLt] using (hH0 vc).mp hvc0
        · simpa [Nat.mod_eq_of_lt vc.isLt] using (hH2 vc).mp hHvc
        · rw [← orient_cycle]; exact hpqr'
        · rw [show (⟨(vc.1 + h / 2) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
              ⟨a, lt_of_lt_of_le ha hhn⟩ from Fin.ext hvc_plus_k]
          exact (hH1 ⟨a, ha⟩).mp ha1
      · let S1 := (Finset.Icc 1 (k - 1)).filter (fun d => H1 ⟨(a + d) % h, Nat.mod_lt _ (by omega)⟩)
        have hS1ne : S1.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [k]; omega⟩, hHb⟩⟩
        let j := S1.max' hS1ne
        rcases Finset.mem_filter.mp (Finset.max'_mem S1 hS1ne) with ⟨hj_icc, hj_H1⟩
        rcases Finset.mem_Icc.mp hj_icc with ⟨hj1, hjk⟩
        have hj1_H2 : H2 ⟨(a + (j + 1)) % h, Nat.mod_lt _ (by omega)⟩ := by
          by_cases hjk_eq : j + 1 = k
          · have : (⟨(a + (j + 1)) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = vc :=
              Fin.ext (by dsimp [vc, m1]; rw [hjk_eq]; congr 1; dsimp [k]; omega)
            rw [this]; exact hHvc
          · have hnotS : j + 1 ∉ S1 := fun hm => by have := Finset.le_max' S1 (j + 1) hm; omega
            have hnotH1 : ¬ H1 ⟨(a + (j + 1)) % h, Nat.mod_lt _ (by omega)⟩ := fun hh =>
              hnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hh⟩)
            exact (harc1 (j + 1) (by omega) (by dsimp [k] at hjk; omega)).resolve_left hnotH1
        let wj := (a + j) % h
        let opp : Fin h := ⟨(a + (j + k)) % h, Nat.mod_lt _ (by omega)⟩
        have hopp_H0 : H0 opp := by
          have hd2 : j + k ≤ h := by dsimp [k]; omega
          have hvc_eq : (⟨(a + (1 + m1)) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = vc :=
            Fin.ext (by dsimp [vc]; congr 1; omega)
          have ha_eq : (⟨(a + h) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = ⟨a, ha⟩ :=
            Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha])
          exact hconv0 (1 + m1) h le_rfl (by dsimp [m1]; omega) le_rfl (hvc_eq.symm ▸ hvc0) (ha_eq.symm ▸ hHa)
            (j + k) (by dsimp [m1, k]; omega) hd2
        have hopp_notH1 : ¬ H1 opp := by
          have hvc_eq : (⟨(a + (1 + m1)) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = vc :=
            Fin.ext (by dsimp [vc]; congr 1; omega)
          exact hnoH1_arc2 (j + k) (by dsimp [m1, k]; omega) (by dsimp [k]; omega)
            (hvc_eq.symm ▸ hvc_not1) ha1
        by_cases hopp_H2 : H2 opp
        · left; refine ⟨hA, ?_⟩
          have hopp_plus_k : (opp.1 + k) % h = wj := by
            dsimp [opp, wj]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show a + (j + k) + k = (a + j) + h by dsimp [k]; omega, Nat.add_mod_right]
          refine mkB_of_ccw hh3 hn hQ opp.1 i2 i0 i1 h02.symm h12.symm h01 ?_ ?_ ?_ ?_
          · simpa [Nat.mod_eq_of_lt opp.isLt] using (hH0 opp).mp hopp_H0
          · simpa [Nat.mod_eq_of_lt opp.isLt] using (hH2 opp).mp hopp_H2
          · rw [← orient_cycle]; exact hpqr'
          · rw [show (⟨(opp.1 + h / 2) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
                ⟨wj, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ from Fin.ext hopp_plus_k]
            exact (hH1 ⟨wj, Nat.mod_lt _ (by omega)⟩).mp hj_H1
        · right; refine ⟨hA, ?_⟩
          have hwj_c : (wj + (1 + (h - 1) / 2)) % h = opp.1 := by
            dsimp [wj, opp]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; dsimp [k]; omega
          have hwj_1 : (wj + 1) % h = (a + (j + 1)) % h := by
            dsimp [wj]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          refine mkC_of_ccw hh3 hn hQ wj i1 i2 i0 h12 h01.symm h02.symm ?_ ?_ ?_ ?_
          · rw [show (⟨(wj + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
                ⟨opp.1, lt_of_lt_of_le opp.isLt hhn⟩ from Fin.ext hwj_c]
            exact lt_of_le_of_ne (not_lt.mp (fun hlt => hopp_notH1 ((hH1 opp).mpr hlt))) (Ne.symm (hne_1 opp))
          · rw [show (⟨(wj + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
                ⟨opp.1, lt_of_lt_of_le opp.isLt hhn⟩ from Fin.ext hwj_c]
            exact lt_of_le_of_ne (not_lt.mp (fun hlt => hopp_H2 ((hH2 opp).mpr hlt))) (Ne.symm (hne_2 opp))
          · rw [show (⟨wj % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
                ⟨wj, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ from Fin.ext (Nat.mod_mod _ _)]
            exact (hH1 ⟨wj, Nat.mod_lt _ (by omega)⟩).mp hj_H1
          · rw [show (⟨(wj + 1) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
                ⟨(a + (j + 1)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ from Fin.ext hwj_1]
            exact (hH2 ⟨(a + (j + 1)) % h, Nat.mod_lt _ (by omega)⟩).mp hj1_H2
  · by_cases hvc1 : H1 vc
    · left; refine ⟨hA, ?_⟩
      have hvc_plus : (vc.1 + h / 2) % h = a := by
        dsimp [vc, m1]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a + 1 + (h - 1) / 2 + h / 2 = a + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      refine mkB_of_ccw hh3 hn hQ vc.1 i1 i2 i0 h12 h01.symm h02.symm ?_ ?_ ?_ ?_
      · simpa [Nat.mod_eq_of_lt vc.isLt] using (hH2 vc).mp hHvc
      · simpa [Nat.mod_eq_of_lt vc.isLt] using (hH1 vc).mp hvc1
      · exact hpqr'
      · rw [show (⟨(vc.1 + h / 2) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
            ⟨a, lt_of_lt_of_le ha hhn⟩ from Fin.ext hvc_plus]
        exact (hH0 ⟨a, ha⟩).mp hHa
    · right; refine ⟨hA, ?_⟩
      have hadd : a + (1 + (h - 1) / 2) = a + 1 + m1 := by dsimp [m1]; omega
      refine mkC_of_ccw hh3 hn hQ a i0 i1 i2 h01 h02 h12 ?_ ?_ ?_ ?_
      · rw [show (⟨(a + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
            ⟨vc.1, lt_of_lt_of_le vc.isLt hhn⟩ from Fin.ext (by dsimp [vc]; rw [hadd])]
        exact lt_of_le_of_ne (not_lt.mp (fun hlt => hvc0 ((hH0 vc).mpr hlt))) (Ne.symm (hne_0 vc))
      · rw [show (⟨(a + (1 + (h - 1) / 2)) % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩ : Fin n) =
            ⟨vc.1, lt_of_lt_of_le vc.isLt hhn⟩ from Fin.ext (by dsimp [vc]; rw [hadd])]
        exact lt_of_le_of_ne (not_lt.mp (fun hlt => hvc1 ((hH1 vc).mpr hlt))) (Ne.symm (hne_1 vc))
      · simpa [Nat.mod_eq_of_lt ha] using (hH0 ⟨a, ha⟩).mp hHa
      · exact (hH1 ⟨(a + 1) % h, Nat.mod_lt _ (by omega)⟩).mp hHb

private lemma nondegen_arc_split_aux {h b0 a0 b1 a1 b2 a2 : ℕ}
    (hh3 : 3 ≤ h) (hsum : b0 + a0 + b1 + a1 + b2 + a2 = h)
    (hH0 : 1 ≤ b0 + a0 + b1) (hH1 : 1 ≤ b1 + a1 + b2) (hH2 : 1 ≤ b2 + a2 + b0)
    (hd1 : ¬ (b0 = 0 ∧ a0 = 0 ∧ b1 = 1 ∧ a1 = 0 ∧ b2 = 0))
    (hd2 : ¬ (b1 = 0 ∧ a1 = 0 ∧ b2 = 1 ∧ a2 = 0 ∧ b0 = 0))
    (hd3 : ¬ (b2 = 0 ∧ a2 = 0 ∧ b0 = 1 ∧ a0 = 0 ∧ b1 = 0)) :
    ∃ x0 x1 x2 : ℕ, x0 ≤ b0 ∧ x1 ≤ b1 ∧ x2 ≤ b2 ∧
      1 ≤ (b0 - x0) + a0 + x1 ∧ 1 ≤ (b1 - x1) + a1 + x2 ∧ 1 ≤ (b2 - x2) + a2 + x0 := by
  let x1_0 : ℕ := if b0 + a0 = 0 then 1 else 0
  let x2_0 : ℕ := if b1 + a1 = 0 then 1 else 0
  let x0_0 : ℕ := if b2 + a2 = 0 then 1 else 0
  let x1 : ℕ := if (b0 - x0_0) + a0 + x1_0 = 0 then 1 else x1_0
  let x2 : ℕ := if (b1 - x1) + a1 + x2_0 = 0 then 1 else x2_0
  let x0 : ℕ := if (b2 - x2) + a2 + x0_0 = 0 then 1 else x0_0
  refine ⟨x0, x1, x2, ?_⟩
  have h1 : (b0 + a0 = 0 ∧ x1_0 = 1) ∨ (b0 + a0 ≠ 0 ∧ x1_0 = 0) := by dsimp [x1_0]; split_ifs <;> omega
  have h2 : (b1 + a1 = 0 ∧ x2_0 = 1) ∨ (b1 + a1 ≠ 0 ∧ x2_0 = 0) := by dsimp [x2_0]; split_ifs <;> omega
  have h3 : (b2 + a2 = 0 ∧ x0_0 = 1) ∨ (b2 + a2 ≠ 0 ∧ x0_0 = 0) := by dsimp [x0_0]; split_ifs <;> omega
  have h4 : ((b0 - x0_0) + a0 + x1_0 = 0 ∧ x1 = 1) ∨ ((b0 - x0_0) + a0 + x1_0 ≠ 0 ∧ x1 = x1_0) := by
    dsimp [x1]; split_ifs <;> omega
  have h5 : ((b1 - x1) + a1 + x2_0 = 0 ∧ x2 = 1) ∨ ((b1 - x1) + a1 + x2_0 ≠ 0 ∧ x2 = x2_0) := by
    dsimp [x2]; split_ifs <;> omega
  have h6 : ((b2 - x2) + a2 + x0_0 = 0 ∧ x0 = 1) ∨ ((b2 - x2) + a2 + x0_0 ≠ 0 ∧ x0 = x0_0) := by
    dsimp [x0]; split_ifs <;> omega
  omega

private lemma realizes_nondegen_shifted {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {Q : Fin n → ℝ × ℝ} (hQ : CCWNormalized (h := h) Q)
    (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (H0 H1 H2 : Fin h → Prop)
    (hH0 : ∀ k : Fin h, H0 k ↔ orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
      (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt (by omega)⟩) < 0)
    (hH1 : ∀ k : Fin h, H1 k ↔ orient (Q ⟨h + i1.1, by have := i1.isLt; omega⟩)
      (Q ⟨h + i2.1, by have := i2.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt (by omega)⟩) < 0)
    (hH2 : ∀ k : Fin h, H2 k ↔ orient (Q ⟨h + i2.1, by have := i2.isLt; omega⟩)
      (Q ⟨h + i0.1, by have := i0.isLt; omega⟩) (Q ⟨k.1, lt_of_lt_of_le k.isLt (by omega)⟩) < 0)
    (hpqr' : 0 < orient (Q ⟨h + i0.1, by have := i0.isLt; omega⟩)
      (Q ⟨h + i1.1, by have := i1.isLt; omega⟩) (Q ⟨h + i2.1, by have := i2.isLt; omega⟩))
    (hna' : ∀ k : Fin h, ¬ (H0 k ∧ H1 k ∧ H2 k))
    (start B0 A0 B1 A1 B2 A2 X0 X1 X2 : ℕ) (hstart : start < h)
    (hsum : B0 + A0 + B1 + A1 + B2 + A2 = h)
    (hX : X0 ≤ B0 ∧ X1 ≤ B1 ∧ X2 ≤ B2)
    (hS0 : 1 ≤ B0 - X0 + A0 + X1) (hS1 : 1 ≤ B1 - X1 + A1 + X2) (_hS2 : 1 ≤ B2 - X2 + A2 + X0)
    (hmax : B0 - X0 + A0 + X1 ≤ B2 - X2 + A2 + X0 ∧ B1 - X1 + A1 + X2 ≤ B2 - X2 + A2 + X0)
    (hH0p : ∀ k : Fin h, H0 k ↔ (k.1 + h - start) % h < B0 + A0 + B1)
    (hH1p : ∀ k : Fin h, H1 k ↔ B0 + A0 ≤ (k.1 + h - start) % h ∧ (k.1 + h - start) % h < B0 + A0 + B1 + A1 + B2)
    (hH2p : ∀ k : Fin h, H2 k ↔ (k.1 + h - start) % h < B0 ∨ B0 + A0 + B1 + A1 ≤ (k.1 + h - start) % h) :
    (Realizes (h := h) (templateA hh3 hn) Q ∧ Realizes (h := h) (templateB hh3 hn) Q) ∨
    (Realizes (h := h) (templateA hh3 hn) Q ∧ Realizes (h := h) (templateC hh3 hn) Q) := by
  let r := B0 + A0 + X1 - 1
  have hr_lt : r < h := by dsimp [r]; omega
  have hr1 : r + 1 = B0 + A0 + X1 := by dsimp [r]; omega
  let a := (start + r) % h
  have ha : a < h := Nat.mod_lt _ (by omega)
  have hpos : ∀ d : ℕ, ((a + d) % h + h - start) % h = (r + d) % h := by
    intro d
    have h1 : (a + d) % h = (start + r + d) % h := by
      dsimp [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (start + r + d) % h + h - start = (start + r + d) % h + (h - start) := by omega
    rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show start + r + d + (h - start) = (r + d) + h by omega, Nat.add_mod_right]
  have hpos0 : (a + h - start) % h = r := by
    have := hpos 0
    simp only [Nat.add_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hr_lt] at this
    exact this
  have hmod : ∀ d : ℕ, d ≤ h →
      (r + d < h ∧ (r + d) % h = r + d) ∨ (h ≤ r + d ∧ (r + d) % h = r + d - h) := by
    intro d hd
    by_cases hlt : r + d < h
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩
  refine realizes_nondegen_of_ccw hh3 hn hQ i0 i1 i2 h01 h02 h12 H0 H1 H2 hH0 hH1 hH2 hpqr' hna'
    a ha ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hH0p]; dsimp only; rw [hpos0]; omega
  · rw [hH1p]; dsimp only; rw [hpos 1, hr1, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hH2p]; dsimp only; rw [Nat.add_assoc, hpos (1 + (h - 1) / 2)]
    rcases hmod (1 + (h - 1) / 2) (by omega) with ⟨hlt, heq⟩ | ⟨hle, heq⟩
    · rw [heq]; right; omega
    · rw [heq]; left; omega
  · intro d hd1 hdd
    rw [hH1p, hH2p]; dsimp only; rw [hpos d]
    rcases hmod d (by omega) with ⟨hlt, heq⟩ | ⟨hle, heq⟩
    · rw [heq]; omega
    · rw [heq]; right; left; omega
  · intro d₁ d₂ hd1 h12' hd2 h0d1 _ d hd1' hd2'
    rw [hH0p] at h0d1 ⊢; dsimp only at h0d1 ⊢
    rw [hpos d₁] at h0d1; rw [hpos d]
    rcases hmod d₁ (by omega) with ⟨hlt1, heq1⟩ | ⟨hle1, heq1⟩ <;>
      rcases hmod d (by omega) with ⟨hlt, heq⟩ | ⟨hle, heq⟩ <;>
      rw [heq1] at h0d1 <;> rw [heq] <;> omega
  · intro d hd1 hdd hvc_n1 ha_n1
    rw [hH1p] at hvc_n1 ha_n1 ⊢; dsimp only at hvc_n1 ha_n1 ⊢
    rw [hpos (1 + (h - 1) / 2)] at hvc_n1; rw [hpos0] at ha_n1; rw [hpos d]
    rcases hmod (1 + (h - 1) / 2) (by omega) with ⟨hlt1, heq1⟩ | ⟨hle1, heq1⟩ <;>
      rcases hmod d (by omega) with ⟨hlt, heq⟩ | ⟨hle, heq⟩ <;>
      rw [heq1] at hvc_n1 <;> rw [heq] <;> omega

private lemma realizes_two_of_three_ccw {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    {P : Fin n → ℝ × ℝ} (hP : CCWNormalized (h := h) P)
    (hpqr : 0 < orient (P ⟨h, by omega⟩) (P ⟨h + 1, by omega⟩) (P ⟨h + 2, by omega⟩)) :
    (Realizes (h := h) (templateA hh3 hn) P ∧ Realizes (h := h) (templateB hh3 hn) P) ∨
    (Realizes (h := h) (templateA hh3 hn) P ∧ Realizes (h := h) (templateC hh3 hn) P) ∨
    (Realizes (h := h) (templateB hh3 hn) P ∧ Realizes (h := h) (templateC hh3 hn) P) := by
  classical
  have hhn : h ≤ n := by omega
  let p : Fin n := ⟨h, by omega⟩
  let q : Fin n := ⟨h + 1, by omega⟩
  let r : Fin n := ⟨h + 2, by omega⟩
  let v : ℕ → Fin n := fun k => ⟨k % h, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhn⟩
  let inH : Fin 3 → Fin h → Prop
    | ⟨0, _⟩, i => orient (P p) (P q) (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0
    | ⟨1, _⟩, i => orient (P q) (P r) (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0
    | ⟨2, _⟩, i => orient (P r) (P p) (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0
  have hinH_ne : ∀ (t : Fin 3) (i : Fin h),
      (if t.1 = 0 then orient (P p) (P q) (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
       else if t.1 = 1 then orient (P q) (P r) (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
       else orient (P r) (P p) (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)) ≠ 0 := by
    intro t i
    have hi := i.isLt
    fin_cases t <;> dsimp only <;>
      refine orient_ne_zero_gp hP.gp ?_ ?_ ?_ <;> intro heq <;>
      have := congrArg Fin.val heq <;> dsimp [p, q, r] at this <;> omega
  -- Helper: each half-plane inH t is nonempty and not all of Fin h
  have hinH_both : ∀ t : Fin 3, (∃ i : Fin h, inH t i) ∧ (∃ j : Fin h, ¬ inH t j) := by
    intro t
    have hside : ∀ a b : Fin n, h ≤ a.1 → h ≤ b.1 → a ≠ b →
        (∃ i : Fin h, orient (P a) (P b) (P ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0) ∧
        (∃ j : Fin h, ¬ orient (P a) (P b) (P ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) < 0) := by
      intro a b ha hb hab
      have ha_ch : P a ∈ convexHull ℝ ((convexHull ℝ (Set.range P)).extremePoints ℝ) := by
        rw [← convexHull_eq_convexHull_extremePoints]; exact subset_convexHull ℝ _ ⟨a, rfl⟩
      constructor
      · by_contra hall
        push Not at hall
        have hpos : ∀ z ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ, 0 < orient (P a) (P b) z := by
          intro z hz
          obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hz
          have hih : i.1 < h := (hP.hull_iff i).mp hz
          have hge := hall ⟨i.1, hih⟩
          have hne : orient (P a) (P b) (P i) ≠ 0 := by
            refine orient_ne_zero_gp hP.gp hab ?_ ?_ <;> intro heq <;>
              have := congrArg Fin.val heq <;> omega
          exact lt_of_le_of_ne hge (Ne.symm hne)
        have h0 := orient_convexHull_pos hpos ha_ch
        rw [orient_self_outer] at h0; exact lt_irrefl 0 h0
      · by_contra hall
        push Not at hall
        have hneg : ∀ z ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ, orient (P a) (P b) z < 0 := by
          intro z hz
          obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hz
          have hih : i.1 < h := (hP.hull_iff i).mp hz
          exact hall ⟨i.1, hih⟩
        have h0 := orient_convexHull_neg hneg ha_ch
        rw [orient_self_outer] at h0; exact lt_irrefl 0 h0
    fin_cases t
    · exact hside p q (by dsimp [p]; omega) (by dsimp [q]; omega) (by intro h; have := congrArg Fin.val h; dsimp [p, q] at this; omega)
    · exact hside q r (by dsimp [q]; omega) (by dsimp [r]; omega) (by intro h; have := congrArg Fin.val h; dsimp [q, r] at this; omega)
    · exact hside r p (by dsimp [r]; omega) (by dsimp [p]; omega) (by intro h; have := congrArg Fin.val h; dsimp [r, p] at this; omega)
  -- Helper: find start index of inH 0 (inH 0 s and ¬ inH 0 ((s + h - 1) % h))
  have hex_start0 : ∃ s : Fin h, inH 0 s ∧ ¬ inH 0 ⟨(s.1 + h - 1) % h, Nat.mod_lt _ (by omega)⟩ := by
    obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hinH_both 0
    let dist : ℕ := (i0.1 + h - j0.1) % h
    have hdist_pos : 0 < dist := by
      have hne : i0 ≠ j0 := fun h => hj0 (h ▸ hi0)
      dsimp [dist]; have := i0.isLt; have := j0.isLt
      by_cases hle : j0.1 ≤ i0.1
      · rw [show i0.1 + h - j0.1 = (i0.1 - j0.1) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        have : i0.1 ≠ j0.1 := fun h => hne (Fin.ext h); omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    let S : Finset ℕ := (Finset.Icc 1 dist).filter (fun d => inH 0 ⟨(j0.1 + d) % h, Nat.mod_lt _ (by omega)⟩)
    have hSne : S.Nonempty := by
      refine ⟨dist, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
      have heq : (⟨(j0.1 + dist) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = i0 := by
        apply Fin.ext; dsimp [dist]; have := i0.isLt; have := j0.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j0.1 + (i0.1 + h - j0.1) = i0.1 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
      rw [heq]; exact hi0
    let d0 := S.min' hSne
    rcases Finset.mem_filter.mp (Finset.min'_mem S hSne) with ⟨hd_icc, hd_in⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdd⟩
    refine ⟨⟨(j0.1 + d0) % h, Nat.mod_lt _ (by omega)⟩, hd_in, ?_⟩
    have hprev : (⟨((j0.1 + d0) % h + h - 1) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) =
        ⟨(j0.1 + (d0 - 1)) % h, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only
      have hlt := Nat.mod_lt (j0.1 + d0) (show 0 < h by omega)
      have h1 : ((j0.1 + d0) % h + h - 1) % h = ((j0.1 + d0) % h + (h - 1)) % h := by congr 1; omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j0.1 + d0 + (h - 1) = (j0.1 + (d0 - 1)) + h by omega, Nat.add_mod_right]
    rw [hprev]
    by_cases hd_eq1 : d0 = 1
    · rw [hd_eq1]; simpa [Nat.mod_eq_of_lt j0.isLt] using hj0
    · intro hmem
      have : d0 - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmem⟩
      have := Finset.min'_le S (d0 - 1) this; omega
  obtain ⟨s0, hs0_in, hs0_prev⟩ := hex_start0
  -- Rotate hull by s0 so that for Q := P ∘ σ0, inH_Q 0 0 holds and ¬ inH_Q 0 (h - 1) holds!
  let σ0 := buildPerm hhn (rotHull (by omega) s0.1) (Equiv.refl (Fin (n - h)))
  have hσ0_lt : ∀ i : Fin n, (σ0 i).1 < h ↔ i.1 < h := buildPerm_lt hhn (rotHull (by omega) s0.1) (Equiv.refl (Fin (n - h)))
  let Q := P ∘ σ0
  have hQ : CCWNormalized (h := h) Q := ccwNormalized_rot hh3 hhn hP s0.1 (Equiv.refl (Fin (n - h)))
  -- Transfer Realizes T Q -> Realizes T P cleanly
  have htransfer : ∀ {T : Finset (Fin n × Fin n × Fin n)},
      Realizes (h := h) T Q → Realizes (h := h) T P := by
    intro T ⟨G, ψ, hGT, hψlt, hF⟩
    refine ⟨G.comap σ0.symm, σ0.symm.trans ψ, ?_, fun i => ?_, fun a b c => ?_⟩
    · have heq : (G.comap σ0.symm).comap σ0 = G := by ext u v; simp
      rw [← isTriangulation_comap_perm σ0, heq]; exact hGT
    · rw [Equiv.trans_apply, hψlt]
      have := hσ0_lt (σ0.symm i); simpa using this.symm
    · have hfa := face_comap_perm (P := P) (G := G.comap σ0.symm) σ0 (σ0.symm a) (σ0.symm b) (σ0.symm c)
      have heq : (G.comap σ0.symm).comap σ0 = G := by ext u v; simp
      rw [heq] at hfa
      simpa [Equiv.trans_apply] using hfa.symm.trans (hF (σ0.symm a) (σ0.symm b) (σ0.symm c))
  -- Now work purely on Q!
  have hσ0_p : σ0 p = p := by apply Fin.ext; simp [σ0, buildPerm, p]
  have hσ0_q : σ0 q = q := by apply Fin.ext; simp [σ0, buildPerm, q]
  have hσ0_r : σ0 r = r := by apply Fin.ext; simp [σ0, buildPerm, r]
  have hQpqr : 0 < orient (Q p) (Q q) (Q r) := by
    simp only [Q, Function.comp_apply, hσ0_p, hσ0_q, hσ0_r]; exact hpqr
  let h0 : Fin h → Prop := fun i => orient (Q p) (Q q) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0
  let h1 : Fin h → Prop := fun i => orient (Q q) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0
  let h2 : Fin h → Prop := fun i => orient (Q r) (Q p) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0
  have hh0_0 : h0 ⟨0, by omega⟩ := by
    dsimp [h0, Q]; rw [hσ0_p, hσ0_q, buildPerm_rot_hull hh3 hhn s0.1 _ 0 (by omega)]
    simpa [Nat.mod_eq_of_lt s0.isLt] using hs0_in
  have hh0_last : ¬ h0 ⟨h - 1, by omega⟩ := by
    dsimp [h0, Q]; rw [hσ0_p, hσ0_q, buildPerm_rot_hull hh3 hhn s0.1 _ (h - 1) (by omega)]
    have heq : (s0.1 + (h - 1)) % h = (s0.1 + h - 1) % h := by congr 1; omega
    dsimp [inH] at hs0_prev
    simpa only [heq] using hs0_prev
  -- Non-zero orient for all 3 edges against hull vertices
  have hne0 : ∀ i : Fin h, orient (Q p) (Q q) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) ≠ 0 := by
    intro i; refine orient_ne_zero_gp hQ.gp ?_ ?_ ?_ <;> intro h <;>
      have := congrArg Fin.val h <;> dsimp [p, q] at this <;> have := i.isLt <;> omega
  have hne1 : ∀ i : Fin h, orient (Q q) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) ≠ 0 := by
    intro i; refine orient_ne_zero_gp hQ.gp ?_ ?_ ?_ <;> intro h <;>
      have := congrArg Fin.val h <;> dsimp [q, r] at this <;> have := i.isLt <;> omega
  have hne2 : ∀ i : Fin h, orient (Q r) (Q p) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) ≠ 0 := by
    intro i; refine orient_ne_zero_gp hQ.gp ?_ ?_ ?_ <;> intro h <;>
      have := congrArg Fin.val h <;> dsimp [r, p] at this <;> have := i.isLt <;> omega
  -- Every hull vertex is in 1 or 2 of {h0, h1, h2}
  have hnot_all3 : ∀ i : Fin h, ¬ (h0 i ∧ h1 i ∧ h2 i) := by
    intro i ⟨a0, a1, a2⟩
    have hs := orient_sum_eq (Q p) (Q q) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
    linarith
  have hsome3 : ∀ i : Fin h, h0 i ∨ h1 i ∨ h2 i := by
    intro i
    by_contra hnone
    push Not at hnone
    have g0 : 0 < orient (Q p) (Q q) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) :=
      lt_of_le_of_ne (not_lt.mp hnone.1) (Ne.symm (hne0 i))
    have g1 : 0 < orient (Q q) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) :=
      lt_of_le_of_ne (not_lt.mp hnone.2.1) (Ne.symm (hne1 i))
    have g2 : 0 < orient (Q r) (Q p) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) :=
      lt_of_le_of_ne (not_lt.mp hnone.2.2) (Ne.symm (hne2 i))
    exact not_onHull_of_strict_tri hQpqr g0 g1 g2 ((hQ.hull_iff _).mpr i.isLt)
  -- Nonempty half-planes for Q
  have hboth_Q : ∀ (a b : Fin n), h ≤ a.1 → h ≤ b.1 → a ≠ b →
      (∃ i : Fin h, orient (Q a) (Q b) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0) ∧
      (∃ j : Fin h, 0 < orient (Q a) (Q b) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)) := by
    intro a b ha hb hab
    have ha_ch : Q a ∈ convexHull ℝ ((convexHull ℝ (Set.range Q)).extremePoints ℝ) := by
      rw [← convexHull_eq_convexHull_extremePoints]; exact subset_convexHull ℝ _ ⟨a, rfl⟩
    constructor
    · by_contra hall; push Not at hall
      have hp : ∀ z ∈ (convexHull ℝ (Set.range Q)).extremePoints ℝ, 0 < orient (Q a) (Q b) z := by
        intro z hz; obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hz
        have hih : i.1 < h := (hQ.hull_iff i).mp hz
        have hne : orient (Q a) (Q b) (Q i) ≠ 0 := by
          refine orient_ne_zero_gp hQ.gp hab ?_ ?_ <;> intro heq <;> have := congrArg Fin.val heq <;> omega
        exact lt_of_le_of_ne (hall ⟨i.1, hih⟩) (Ne.symm hne)
      have h0 := orient_convexHull_pos hp ha_ch; rw [orient_self_outer] at h0; exact lt_irrefl 0 h0
    · by_contra hall; push Not at hall
      have hn' : ∀ z ∈ (convexHull ℝ (Set.range Q)).extremePoints ℝ, orient (Q a) (Q b) z < 0 := by
        intro z hz; obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hz
        have hih : i.1 < h := (hQ.hull_iff i).mp hz
        have hne : orient (Q a) (Q b) (Q i) ≠ 0 := by
          refine orient_ne_zero_gp hQ.gp hab ?_ ?_ <;> intro heq <;> have := congrArg Fin.val heq <;> omega
        exact lt_of_le_of_ne (hall ⟨i.1, hih⟩) hne
      have h0 := orient_convexHull_neg hn' ha_ch; rw [orient_self_outer] at h0; exact lt_irrefl 0 h0
  have h1_nonempty : ∃ i : Fin h, h1 i :=
    (hboth_Q q r (by dsimp [q]; omega) (by dsimp [r]; omega) (by intro h; have := congrArg Fin.val h; dsimp [q, r] at this; omega)).1
  have h2_nonempty : ∃ i : Fin h, h2 i :=
    (hboth_Q r p (by dsimp [r]; omega) (by dsimp [p]; omega) (by intro h; have := congrArg Fin.val h; dsimp [r, p] at this; omega)).1
  -- No 4-point sign alternation on Q's CCW convex hull
  have hno_alt : ∀ (a b : Fin n) (i₁ i₂ i₃ i₄ : Fin h), i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
      orient (Q a) (Q b) (Q ⟨i₁.1, lt_of_lt_of_le i₁.isLt hhn⟩) < 0 →
      0 < orient (Q a) (Q b) (Q ⟨i₂.1, lt_of_lt_of_le i₂.isLt hhn⟩) →
      orient (Q a) (Q b) (Q ⟨i₃.1, lt_of_lt_of_le i₃.isLt hhn⟩) < 0 →
      0 < orient (Q a) (Q b) (Q ⟨i₄.1, lt_of_lt_of_le i₄.isLt hhn⟩) → False := by
    intro a b i₁ i₂ i₃ i₄ h12 h23 h34 s1 s2 s3 s4
    have hc1 : 0 < orient (Q ⟨i₁.1, lt_of_lt_of_le i₁.isLt hhn⟩)
        (Q ⟨i₃.1, lt_of_lt_of_le i₃.isLt hhn⟩) (Q ⟨i₄.1, lt_of_lt_of_le i₄.isLt hhn⟩) :=
      hQ.hull_ccw i₁ i₃ i₄ (lt_trans h12 h23) h34
    have hc2 : orient (Q ⟨i₁.1, lt_of_lt_of_le i₁.isLt hhn⟩)
        (Q ⟨i₃.1, lt_of_lt_of_le i₃.isLt hhn⟩) (Q ⟨i₂.1, lt_of_lt_of_le i₂.isLt hhn⟩) < 0 := by
      rw [orient_swap]; exact neg_lt_zero.mpr (hQ.hull_ccw i₁ i₂ i₃ h12 h23)
    have hc3 : orient (Q ⟨i₄.1, lt_of_lt_of_le i₄.isLt hhn⟩)
        (Q ⟨i₂.1, lt_of_lt_of_le i₂.isLt hhn⟩) (Q ⟨i₁.1, lt_of_lt_of_le i₁.isLt hhn⟩) < 0 := by
      rw [orient_swap12, ← orient_cycle]; exact neg_lt_zero.mpr (hQ.hull_ccw i₁ i₂ i₄ h12 (lt_trans h23 h34))
    have hc4 : 0 < orient (Q ⟨i₄.1, lt_of_lt_of_le i₄.isLt hhn⟩)
        (Q ⟨i₂.1, lt_of_lt_of_le i₂.isLt hhn⟩) (Q ⟨i₃.1, lt_of_lt_of_le i₃.isLt hhn⟩) := by
      rw [orient_swap12, orient_swap, neg_neg]; exact hQ.hull_ccw i₂ i₃ i₄ h23 h34
    obtain ⟨z, ⟨t1, t2, ht1, ht2, htt, hze1⟩, ⟨u1, u2, hu1, hu2, huu, hze2⟩⟩ :=
      seg_strict_cross_exists hc1 hc2 hc3 hc4
    have hz_neg : orient (Q a) (Q b) z < 0 := by
      rw [← hze1, orient_add_smul _ _ _ _ t1 t2 htt]; nlinarith
    have hz_pos : 0 < orient (Q a) (Q b) z := by
      rw [← hze2, orient_add_smul _ _ _ _ u1 u2 huu]; nlinarith
    linarith
  -- Therefore h0 is an initial segment {0, ..., L - 1}!
  have hh0_init : ∀ i j : Fin h, i < j → ¬ h0 i → ¬ h0 j := by
    intro i j hij hni hj
    by_cases hj_last : j.1 = h - 1
    · have hjeq : j = ⟨h - 1, by omega⟩ := Fin.ext hj_last
      exact hh0_last (hjeq ▸ hj)
    · have h0_lt : (⟨0, by omega⟩ : Fin h) < i := by
        show 0 < i.1
        by_contra h0i
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hni (hi0 ▸ hh0_0)
      have hj_lt : j < ⟨h - 1, by omega⟩ := by show j.1 < h - 1; have := j.isLt; omega
      have g_i : 0 < orient (Q p) (Q q) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) :=
        lt_of_le_of_ne (not_lt.mp hni) (Ne.symm (hne0 i))
      have g_last : 0 < orient (Q p) (Q q) (Q ⟨h - 1, by omega⟩) :=
        lt_of_le_of_ne (not_lt.mp hh0_last) (Ne.symm (hne0 ⟨h - 1, by omega⟩))
      exact hno_alt p q ⟨0, by omega⟩ i j ⟨h - 1, by omega⟩ h0_lt hij hj_lt hh0_0 g_i hj g_last
  -- Block classification 0..5 (V0, W0, V1, W1, V2, W2)
  let blk : Fin h → ℕ := fun i =>
    if h0 i then (if h2 i then 0 else if h1 i then 2 else 1)
    else (if h1 i then (if h2 i then 4 else 3) else 5)
  have hblk_lt6 : ∀ i : Fin h, blk i < 6 := by
    intro i; dsimp [blk]; split_ifs <;> omega
  -- Prove blk is monotone on Fin h using our 4 Plücker calls!
  have hblk_mono : ∀ i j : Fin h, i < j → blk i ≤ blk j := by
    intro i j hij
    have hch_neg : ∀ u w : Fin h, u < w → h0 u → h0 w →
        0 < orient (Q ⟨u.1, lt_of_lt_of_le u.isLt hhn⟩) (Q ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩) (Q p) ∧
        0 < orient (Q ⟨u.1, lt_of_lt_of_le u.isLt hhn⟩) (Q ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩) (Q q) := by
      intro u w huw hu hw
      have hall : ∀ k : Fin h, u ≤ k → k ≤ w → h0 k := fun k _ hkw => by
        by_contra hnk
        rcases eq_or_lt_of_le hkw with rfl | hlt
        · exact hnk hw
        · exact hh0_init k w hlt hnk hw
      refine ⟨chord_orient_pos_of_same_side hh3 hhn hQ (a := p) (b := q) (by dsimp [p]; omega) (by dsimp [q]; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp [p, q] at this; omega) huw (Or.inl hall),
        chord_orient_pos_of_same_side hh3 hhn hQ (a := q) (b := p) (by dsimp [q]; omega) (by dsimp [p]; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp [q, p] at this; omega) huw
          (Or.inr fun k hk1 hk2 => by rw [orient_swap12]; exact neg_pos.mpr (hall k hk1 hk2))⟩
    have hch_pos : ∀ u w : Fin h, u < w → ¬ h0 u → ¬ h0 w →
        0 < orient (Q ⟨u.1, lt_of_lt_of_le u.isLt hhn⟩) (Q ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩) (Q p) ∧
        0 < orient (Q ⟨u.1, lt_of_lt_of_le u.isLt hhn⟩) (Q ⟨w.1, lt_of_lt_of_le w.isLt hhn⟩) (Q q) := by
      intro u w huw hu hw
      have hall : ∀ k : Fin h, u ≤ k → k ≤ w → 0 < orient (Q p) (Q q) (Q ⟨k.1, lt_of_lt_of_le k.isLt hhn⟩) := by
        intro k huk _
        have hnk : ¬ h0 k := by
          rcases eq_or_lt_of_le huk with rfl | hlt
          · exact hu
          · exact hh0_init u k hlt hu
        exact lt_of_le_of_ne (not_lt.mp hnk) (Ne.symm (hne0 k))
      refine ⟨chord_orient_pos_of_same_side hh3 hhn hQ (a := p) (b := q) (by dsimp [p]; omega) (by dsimp [q]; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp [p, q] at this; omega) huw (Or.inr hall),
        chord_orient_pos_of_same_side hh3 hhn hQ (a := q) (b := p) (by dsimp [q]; omega) (by dsimp [p]; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp [q, p] at this; omega) huw
          (Or.inl fun k hk1 hk2 => by rw [orient_swap12]; exact neg_lt_zero.mpr (hall k hk1 hk2))⟩
    by_cases hi0 : h0 i
    · by_cases hj0 : h0 j
      · have ⟨hup, huq⟩ := hch_neg i j hij hi0 hj0
        dsimp only [blk]; rw [if_pos hi0, if_pos hj0]
        by_cases hi2 : h2 i
        · rw [if_pos hi2]; split_ifs <;> omega
        · rw [if_neg hi2]
          by_cases hj2 : h2 j
          · exfalso
            -- i in H0 \ H2 (orient r p i > 0), j in H0 & H2 (orient r p j < 0) -> Plücker at p!
            have hi2_pos : 0 < orient (Q r) (Q p) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) :=
              lt_of_le_of_ne (not_lt.mp hi2) (Ne.symm (hne2 i))
            have hpl := orient_plucker (Q r) (Q p) (Q q)
              (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
            have hrpq : 0 < orient (Q r) (Q p) (Q q) := by rw [← orient_cycle, ← orient_cycle]; exact hQpqr
            have hpji : orient (Q p) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) > 0 := by
              rw [orient_cycle]; exact hup
            have hpr_j : 0 < orient (Q p) (Q r) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) := by
              rw [orient_swap12]; exact neg_pos.mpr hj2
            have hpr_i : orient (Q p) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0 := by
              rw [orient_swap12]; exact neg_lt_zero.mpr hi2_pos
            have h1 : orient (Q p) (Q q) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0 := hi0
            have h2' : orient (Q p) (Q q) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) < 0 := hj0
            nlinarith
          · rw [if_neg hj2]
            by_cases hi1 : h1 i
            · rw [if_pos hi1]
              by_cases hj1 : h1 j
              · rw [if_pos hj1]
              · exfalso
                -- i in H0 & H1, j in H0 \ H1 -> Plücker at q!
                have hj1_pos : 0 < orient (Q q) (Q r) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) :=
                  lt_of_le_of_ne (not_lt.mp hj1) (Ne.symm (hne1 j))
                have hpl := orient_plucker (Q p) (Q q) (Q r)
                  (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)
                have hqji : orient (Q q) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0 := by
                  rw [orient_swap, orient_cycle]; exact neg_lt_zero.mpr huq
                have hqp_i : 0 < orient (Q q) (Q p) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) := by
                  rw [orient_swap12]; exact neg_pos.mpr hi0
                have hqp_j : 0 < orient (Q q) (Q p) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) := by
                  rw [orient_swap12]; exact neg_pos.mpr hj0
                have hqr_i : orient (Q q) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0 := hi1
                nlinarith
            · rw [if_neg hi1]; split_ifs <;> omega
      · dsimp only [blk]; rw [if_pos hi0, if_neg hj0]; split_ifs <;> omega
    · have hj0 : ¬ h0 j := hh0_init i j hij hi0
      have ⟨hup, huq⟩ := hch_pos i j hij hi0 hj0
      have hi0_pos : 0 < orient (Q p) (Q q) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) :=
        lt_of_le_of_ne (not_lt.mp hi0) (Ne.symm (hne0 i))
      have hj0_pos : 0 < orient (Q p) (Q q) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) :=
        lt_of_le_of_ne (not_lt.mp hj0) (Ne.symm (hne0 j))
      dsimp only [blk]; rw [if_neg hi0, if_neg hj0]
      by_cases hi1 : h1 i
      · rw [if_pos hi1]
        by_cases hi2 : h2 i
        · rw [if_pos hi2]
          by_cases hj1 : h1 j
          · rw [if_pos hj1]
            by_cases hj2 : h2 j
            · rw [if_pos hj2]
            · exfalso
              -- i in H0^c & H2, j in H0^c \ H2 -> Plücker at p!
              have hj2_pos : 0 < orient (Q r) (Q p) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) :=
                lt_of_le_of_ne (not_lt.mp hj2) (Ne.symm (hne2 j))
              have hpl := orient_plucker (Q r) (Q p) (Q q)
                (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩)
              have hrpq : 0 < orient (Q r) (Q p) (Q q) := by rw [← orient_cycle, ← orient_cycle]; exact hQpqr
              have hpji : orient (Q p) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0 := by
                rw [orient_swap, orient_cycle]; exact neg_lt_zero.mpr hup
              have hpr_i : 0 < orient (Q p) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) := by
                rw [orient_swap12]; exact neg_pos.mpr hi2
              have hpr_j : orient (Q p) (Q r) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) < 0 := by
                rw [orient_swap12]; exact neg_lt_zero.mpr hj2_pos
              nlinarith
          · rw [if_neg hj1]; omega
        · rw [if_neg hi2]; split_ifs <;> omega
      · rw [if_neg hi1]
        by_cases hj1 : h1 j
        · exfalso
          -- i in H0^c \ H1, j in H0^c & H1 -> Plücker at q!
          have hi1_pos : 0 < orient (Q q) (Q r) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) :=
            lt_of_le_of_ne (not_lt.mp hi1) (Ne.symm (hne1 i))
          have hpl := orient_plucker (Q p) (Q q) (Q r)
            (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩)
          have hqij : 0 < orient (Q q) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) := by
            rw [orient_cycle]; exact huq
          have hqp_i : orient (Q q) (Q p) (Q ⟨i.1, lt_of_lt_of_le i.isLt hhn⟩) < 0 := by
            rw [orient_swap12]; exact neg_lt_zero.mpr hi0_pos
          have hqp_j : orient (Q q) (Q p) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) < 0 := by
            rw [orient_swap12]; exact neg_lt_zero.mpr hj0_pos
          have hqr_j : orient (Q q) (Q r) (Q ⟨j.1, lt_of_lt_of_le j.isLt hhn⟩) < 0 := hj1
          nlinarith
        · rw [if_neg hj1]
  -- Helper: relate blk to h0, h1, h2
  have hblk_iff : ∀ i : Fin h,
      (h0 i ↔ blk i ≤ 2) ∧
      (h1 i ↔ (2 ≤ blk i ∧ blk i ≤ 4)) ∧
      (h2 i ↔ (blk i = 0 ∨ 4 ≤ blk i)) := by
    intro i
    have hna := hnot_all3 i
    have hso := hsome3 i
    dsimp only [blk]
    by_cases c0 : h0 i <;> by_cases c1 : h1 i <;> by_cases c2 : h2 i
    · exact (hna ⟨c0, c1, c2⟩).elim
    · simp [c0, c1, c2]
    · simp [c0, c1, c2]
    · simp [c0, c1, c2]
    · simp [c0, c1, c2]
    · simp [c0, c1, c2]
    · simp [c0, c1, c2]
    · exfalso; rcases hso with h | h | h <;> contradiction
  -- Block sizes b0, a0, b1, a1, b2, a2
  let cnt : ℕ → ℕ := fun k => (Finset.univ.filter (fun i : Fin h => blk i = k)).card
  let b0 := cnt 0; let a0 := cnt 1; let b1 := cnt 2
  let a1 := cnt 3; let b2 := cnt 4; let a2 := cnt 5
  have hsum_cnt : b0 + a0 + b1 + a1 + b2 + a2 = h := by
    have hpart : (∑ k ∈ Finset.range 6, cnt k) = (Finset.univ : Finset (Fin h)).card :=
      (Finset.card_eq_sum_card_fiberwise (f := blk) (t := Finset.range 6)
        (s := Finset.univ) (fun i _ => Finset.mem_range.mpr (hblk_lt6 i))).symm
    rw [Finset.card_fin] at hpart
    have hexp : ∑ k ∈ Finset.range 6, cnt k = cnt 0 + cnt 1 + cnt 2 + cnt 3 + cnt 4 + cnt 5 := by
      simp [Finset.sum_range_succ]
    omega
  -- Monotonicity gives exact position characterization of blk i!
  have hlt_count : ∀ m : ℕ, (Finset.univ.filter (fun i : Fin h => blk i < m)).card =
      ∑ k ∈ Finset.range m, cnt k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin h => blk i < m))
          (Finset.univ.filter (fun i : Fin h => blk i = m)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2; omega
      have hunion : Finset.univ.filter (fun i : Fin h => blk i < m + 1) =
          Finset.univ.filter (fun i : Fin h => blk i < m) ∪ Finset.univ.filter (fun i : Fin h => blk i = m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hblk_pos_iff : ∀ (i : Fin h) (m : ℕ), blk i < m ↔ i.1 < ∑ k ∈ Finset.range m, cnt k := by
    intro i m
    let S := Finset.univ.filter (fun j : Fin h => blk j < m)
    have hScard : S.card = ∑ k ∈ Finset.range m, cnt k := hlt_count m
    have hSinit : ∀ j₁ j₂ : Fin h, j₁ < j₂ → j₂ ∈ S → j₁ ∈ S := by
      intro j₁ j₂ hj hj2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hblk_mono j₁ j₂ hj) (Finset.mem_filter.mp hj2).2⟩
    have hS_eq : S = Finset.univ.filter (fun j : Fin h => j.1 < S.card) := by
      -- Any initial segment of Fin h equals {j | j.1 < S.card}
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsub : Finset.univ.filter (fun k : Fin h => k.1 ≤ j.1) ⊆ S := by
          intro k hk
          have hle : k.1 ≤ j.1 := (Finset.mem_filter.mp hk).2
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Fin.ext heq ▸ hj
          · exact hSinit k j hlt hj
        have hc := Finset.card_le_card hsub
        have hcard_le : (Finset.univ.filter (fun k : Fin h => k.1 ≤ j.1)).card = j.1 + 1 := by
          have heq_img : Finset.univ.filter (fun k : Fin h => k.1 ≤ j.1) =
              (Finset.range (j.1 + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; have := j.isLt; omega⟩) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · intro hle; exact ⟨k.1, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; have := Finset.mem_range.mp hx; dsimp only; omega
          rw [heq_img, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
          intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
        omega
      · have hle_h : S.card ≤ h := by simpa using Finset.card_le_univ S
        have hcard_lt : (Finset.univ.filter (fun j : Fin h => j.1 < S.card)).card = S.card := by
          have heq_img : Finset.univ.filter (fun j : Fin h => j.1 < S.card) =
              (Finset.range S.card).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · intro hlt; exact ⟨k.1, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact Finset.mem_range.mp hx
          rw [heq_img, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
          intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
        rw [hcard_lt]
    rw [← hScard]
    have hmem : blk i < m ↔ i ∈ S := by simp [S]
    conv_lhs => rw [hmem, hS_eq]
    simp
  -- Concrete boundary inequalities for h0, h1, h2 on Q!
  have hh0_iff : ∀ i : Fin h, h0 i ↔ i.1 < b0 + a0 + b1 := by
    intro i; rw [(hblk_iff i).1, show blk i ≤ 2 ↔ blk i < 3 by omega, hblk_pos_iff]
    simp [Finset.sum_range_succ, b0, a0, b1]
  have hh1_iff : ∀ i : Fin h, h1 i ↔ (b0 + a0 ≤ i.1 ∧ i.1 < b0 + a0 + b1 + a1 + b2) := by
    intro i; rw [(hblk_iff i).2.1]
    have hlt2 := hblk_pos_iff i 2
    have hlt5 := hblk_pos_iff i 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hlt2 hlt5
    change (2 ≤ blk i ∧ blk i ≤ 4) ↔ (cnt 0 + cnt 1 ≤ i.1 ∧ i.1 < cnt 0 + cnt 1 + cnt 2 + cnt 3 + cnt 4)
    omega
  have hh2_iff : ∀ i : Fin h, h2 i ↔ (i.1 < b0 ∨ b0 + a0 + b1 + a1 ≤ i.1) := by
    intro i; rw [(hblk_iff i).2.2]
    have hlt1 := hblk_pos_iff i 1
    have hlt4 := hblk_pos_iff i 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hlt1 hlt4
    change (blk i = 0 ∨ 4 ≤ blk i) ↔ (i.1 < cnt 0 ∨ cnt 0 + cnt 1 + cnt 2 + cnt 3 ≤ i.1)
    omega
  have hH0_pos : 1 ≤ b0 + a0 + b1 := by
    have := (hh0_iff ⟨0, by omega⟩).mp hh0_0; omega
  have hH1_pos : 1 ≤ b1 + a1 + b2 := by
    obtain ⟨i, hi⟩ := h1_nonempty; have := (hh1_iff i).mp hi; omega
  have hH2_pos : 1 ≤ b2 + a2 + b0 := by
    obtain ⟨i, hi⟩ := h2_nonempty; have := (hh2_iff i).mp hi; omega
  -- Helper to lift 2-of-3 realization from Q to P via htransfer
  have hliftAB : ∀ (hres : (Realizes (h := h) (templateA hh3 hn) Q ∧ Realizes (h := h) (templateB hh3 hn) Q) ∨
      (Realizes (h := h) (templateA hh3 hn) Q ∧ Realizes (h := h) (templateC hh3 hn) Q)),
      (Realizes (h := h) (templateA hh3 hn) P ∧ Realizes (h := h) (templateB hh3 hn) P) ∨
      (Realizes (h := h) (templateA hh3 hn) P ∧ Realizes (h := h) (templateC hh3 hn) P) ∨
      (Realizes (h := h) (templateB hh3 hn) P ∧ Realizes (h := h) (templateC hh3 hn) P) := by
    rintro (⟨hA, hB⟩ | ⟨hA, hC⟩)
    · exact Or.inl ⟨htransfer hA, htransfer hB⟩
    · exact Or.inr (Or.inl ⟨htransfer hA, htransfer hC⟩)
  by_cases hd1 : b0 = 0 ∧ a0 = 0 ∧ b1 = 1 ∧ a1 = 0 ∧ b2 = 0
  · right; right
    have ⟨hB, hC⟩ := realizes_degen_of_ccw hh3 hn hQ ⟨0, by omega⟩ 0 1 2 (by decide) (by decide) (by decide) hQpqr
      ((hh0_iff ⟨0, by omega⟩).mpr (by dsimp only; omega))
      ((hh1_iff ⟨0, by omega⟩).mpr (by dsimp only; omega))
      (fun j hj => by
        have hjpos : 1 ≤ j.1 := by
          by_contra hlt; exact hj (Fin.ext (by dsimp only; omega))
        exact ⟨lt_of_le_of_ne (not_lt.mp (fun h => by have := (hh0_iff j).mp h; omega)) (Ne.symm (hne0 j)),
          lt_of_le_of_ne (not_lt.mp (fun h => by have := (hh1_iff j).mp h; omega)) (Ne.symm (hne1 j)),
          (hh2_iff j).mpr (Or.inr (by omega))⟩)
    exact ⟨htransfer hB, htransfer hC⟩
  · by_cases hd2 : b1 = 0 ∧ a1 = 0 ∧ b2 = 1 ∧ a2 = 0 ∧ b0 = 0
    · right; right
      have hv_lt : a0 < h := by omega
      have ⟨hB, hC⟩ := realizes_degen_of_ccw hh3 hn hQ ⟨a0, hv_lt⟩ 1 2 0 (by decide) (by decide) (by decide)
        (by rw [← orient_cycle]; exact hQpqr)
        ((hh1_iff ⟨a0, hv_lt⟩).mpr (by dsimp only; omega))
        ((hh2_iff ⟨a0, hv_lt⟩).mpr (Or.inr (by dsimp only; omega)))
        (fun j hj => by
          have hjlt : j.1 < a0 := by
            have := j.isLt; have hne : j.1 ≠ a0 := fun h => hj (Fin.ext h); omega
          exact ⟨lt_of_le_of_ne (not_lt.mp (fun h => by have := (hh1_iff j).mp h; omega)) (Ne.symm (hne1 j)),
            lt_of_le_of_ne (not_lt.mp (fun h => by have := (hh2_iff j).mp h; omega)) (Ne.symm (hne2 j)),
            (hh0_iff j).mpr (by omega)⟩)
      exact ⟨htransfer hB, htransfer hC⟩
    · by_cases hd3 : b2 = 0 ∧ a2 = 0 ∧ b0 = 1 ∧ a0 = 0 ∧ b1 = 0
      · right; right
        have ⟨hB, hC⟩ := realizes_degen_of_ccw hh3 hn hQ ⟨0, by omega⟩ 2 0 1 (by decide) (by decide) (by decide)
          (by rw [← orient_cycle, ← orient_cycle]; exact hQpqr)
          ((hh2_iff ⟨0, by omega⟩).mpr (Or.inl (by dsimp only; omega)))
          ((hh0_iff ⟨0, by omega⟩).mpr (by dsimp only; omega))
          (fun j hj => by
            have hjpos : 1 ≤ j.1 := by
              by_contra hlt; exact hj (Fin.ext (by dsimp only; omega))
            exact ⟨lt_of_le_of_ne (not_lt.mp (fun h => by have := (hh2_iff j).mp h; omega)) (Ne.symm (hne2 j)),
              lt_of_le_of_ne (not_lt.mp (fun h => by have := (hh0_iff j).mp h; omega)) (Ne.symm (hne0 j)),
              (hh1_iff j).mpr (by omega)⟩)
        exact ⟨htransfer hB, htransfer hC⟩
      · -- NON-DEGENERATE CASE: obtain x0, x1, x2 giving 3 nonempty arcs A0, A1, A2!
        obtain ⟨x0, x1, x2, hx_ok⟩ := nondegen_arc_split_aux hh3 hsum_cnt hH0_pos hH1_pos hH2_pos hd1 hd2 hd3
        let s0' := (b0 - x0) + a0 + x1
        let s1' := (b1 - x1) + a1 + x2
        let s2' := (b2 - x2) + a2 + x0
        have hs_sum : s0' + s1' + s2' = h := by dsimp [s0', s1', s2']; omega
        have hs_pos : 1 ≤ s0' ∧ 1 ≤ s1' ∧ 1 ≤ s2' := ⟨hx_ok.2.2.2.1, hx_ok.2.2.2.2.1, hx_ok.2.2.2.2.2⟩
        by_cases hmax2 : s0' ≤ s2' ∧ s1' ≤ s2'
        · have h0mod : ∀ k : Fin h, (k.1 + h - 0) % h = k.1 := fun k => by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          exact hliftAB (realizes_nondegen_shifted hh3 hn hQ 0 1 2 (by decide) (by decide) (by decide)
            h0 h1 h2 (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
            hQpqr hnot_all3 0 b0 a0 b1 a1 b2 a2 x0 x1 x2 (by omega) hsum_cnt
            ⟨hx_ok.1, hx_ok.2.1, hx_ok.2.2.1⟩ hs_pos.1 hs_pos.2.1 hs_pos.2.2 hmax2
            (fun k => by rw [h0mod]; exact hh0_iff k)
            (fun k => by rw [h0mod]; exact hh1_iff k)
            (fun k => by rw [h0mod]; exact hh2_iff k))
        · by_cases hmax0 : s1' ≤ s0' ∧ s2' ≤ s0'
          · have hst_lt : b0 + a0 < h := by omega
            have hst_cases : ∀ k : Fin h,
                (b0 + a0 ≤ k.1 ∧ (k.1 + h - (b0 + a0)) % h = k.1 - (b0 + a0)) ∨
                (k.1 < b0 + a0 ∧ (k.1 + h - (b0 + a0)) % h = k.1 + h - (b0 + a0)) := by
              intro k; have := k.isLt
              by_cases hle : b0 + a0 ≤ k.1
              · left; refine ⟨hle, ?_⟩
                rw [show k.1 + h - (b0 + a0) = (k.1 - (b0 + a0)) + h by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · right; exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
            exact hliftAB (realizes_nondegen_shifted hh3 hn hQ 1 2 0 (by decide) (by decide) (by decide)
              h1 h2 h0 (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
              (by rw [← orient_cycle]; exact hQpqr)
              (fun k ⟨c1, c2, c0⟩ => hnot_all3 k ⟨c0, c1, c2⟩)
              (b0 + a0) b1 a1 b2 a2 b0 a0 x1 x2 x0 hst_lt (by omega)
              ⟨hx_ok.2.1, hx_ok.2.2.1, hx_ok.1⟩ hs_pos.2.1 hs_pos.2.2 hs_pos.1 hmax0
              (fun k => by rw [hh1_iff]; rcases hst_cases k with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> omega)
              (fun k => by rw [hh2_iff]; rcases hst_cases k with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> omega)
              (fun k => by rw [hh0_iff]; rcases hst_cases k with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> omega))
          · have hmax1 : s2' ≤ s1' ∧ s0' ≤ s1' := by dsimp [s0', s1', s2'] at *; omega
            let st := (b0 + a0 + b1 + a1) % h
            have hst_lt : st < h := Nat.mod_lt _ (by omega)
            have hst_cases : ∀ k : Fin h,
                (b0 + a0 + b1 + a1 = h ∧ (k.1 + h - st) % h = k.1) ∨
                (b0 + a0 + b1 + a1 < h ∧ b0 + a0 + b1 + a1 ≤ k.1 ∧
                  (k.1 + h - st) % h = k.1 - (b0 + a0 + b1 + a1)) ∨
                (b0 + a0 + b1 + a1 < h ∧ k.1 < b0 + a0 + b1 + a1 ∧
                  (k.1 + h - st) % h = k.1 + h - (b0 + a0 + b1 + a1)) := by
              intro k; have := k.isLt
              by_cases hfull : b0 + a0 + b1 + a1 = h
              · left; refine ⟨hfull, ?_⟩
                have hst0 : st = 0 := by dsimp [st]; rw [hfull, Nat.mod_self]
                rw [hst0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
              · have hst_eq : st = b0 + a0 + b1 + a1 := by dsimp [st]; exact Nat.mod_eq_of_lt (by omega)
                rw [hst_eq]
                by_cases hle : b0 + a0 + b1 + a1 ≤ k.1
                · right; left; refine ⟨by omega, hle, ?_⟩
                  rw [show k.1 + h - (b0 + a0 + b1 + a1) = (k.1 - (b0 + a0 + b1 + a1)) + h by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · right; right; exact ⟨by omega, by omega, Nat.mod_eq_of_lt (by omega)⟩
            exact hliftAB (realizes_nondegen_shifted hh3 hn hQ 2 0 1 (by decide) (by decide) (by decide)
              h2 h0 h1 (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
              (by rw [← orient_cycle, ← orient_cycle]; exact hQpqr)
              (fun k ⟨c2, c0, c1⟩ => hnot_all3 k ⟨c0, c1, c2⟩)
              st b2 a2 b0 a0 b1 a1 x2 x0 x1 hst_lt (by omega)
              ⟨hx_ok.2.2.1, hx_ok.1, hx_ok.2.1⟩ hs_pos.2.2 hs_pos.1 hs_pos.2.1 hmax1
              (fun k => by rw [hh2_iff]; rcases hst_cases k with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he] <;> omega)
              (fun k => by rw [hh0_iff]; rcases hst_cases k with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he] <;> omega)
              (fun k => by rw [hh1_iff]; rcases hst_cases k with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he] <;> omega))

private lemma realizes_two_of_three {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 3 = n)
    (P : Fin n → ℝ × ℝ) (hP : GeneralPosition P) (hhull : ∀ i : Fin n, OnHull P i ↔ i.1 < h) :
    (Realizes (h := h) (templateA hh3 hn) P ∧ Realizes (h := h) (templateB hh3 hn) P) ∨
    (Realizes (h := h) (templateA hh3 hn) P ∧ Realizes (h := h) (templateC hh3 hn) P) ∨
    (Realizes (h := h) (templateB hh3 hn) P ∧ Realizes (h := h) (templateC hh3 hn) P) := by
  obtain ⟨σ, hσ_lt, hP'⟩ := exists_ccw_hull_perm hh3 (by omega) P hP hhull
  have htransfer : ∀ {T : Finset (Fin n × Fin n × Fin n)},
      Realizes (h := h) T (P ∘ σ) → Realizes (h := h) T P := by
    intro T ⟨G, ψ, hGT, hψlt, hF⟩
    refine ⟨G.comap σ.symm, σ.symm.trans ψ, ?_, fun i => ?_, fun a b c => ?_⟩
    · have heq : (G.comap σ.symm).comap σ = G := by ext u v; simp
      rw [← isTriangulation_comap_perm σ, heq]; exact hGT
    · rw [Equiv.trans_apply, hψlt]
      have := hσ_lt (σ.symm i); simpa using this.symm
    · have hfa := face_comap_perm (P := P) (G := G.comap σ.symm) σ (σ.symm a) (σ.symm b) (σ.symm c)
      have heq : (G.comap σ.symm).comap σ = G := by ext u v; simp
      rw [heq] at hfa
      simpa [Equiv.trans_apply] using hfa.symm.trans (hF (σ.symm a) (σ.symm b) (σ.symm c))
  have hne : orient ((P ∘ σ) ⟨h, by omega⟩) ((P ∘ σ) ⟨h + 1, by omega⟩) ((P ∘ σ) ⟨h + 2, by omega⟩) ≠ 0 := by
    refine orient_ne_zero_gp hP'.gp ?_ ?_ ?_ <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp only at this <;> omega
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- Swap h+1 and h+2 so inner triangle is CCW!
    let σI := mkPerm3 hn 0 2 1 (by decide) (by decide) (by decide)
    let τ := buildPerm (by omega : h ≤ n) (rotHull (by omega) 0) σI
    have hτ_lt : ∀ i : Fin n, (τ i).1 < h ↔ i.1 < h :=
      buildPerm_lt (by omega : h ≤ n) (rotHull (by omega) 0) σI
    have hP'' : CCWNormalized (h := h) ((P ∘ σ) ∘ τ) :=
      ccwNormalized_rot hh3 (by omega) hP' 0 σI
    obtain ⟨h0, h1, h2⟩ := buildPerm_inner_mkPerm3 hn (rotHull (by omega) 0) 0 2 1 (by decide) (by decide) (by decide)
    change τ ⟨h, by omega⟩ = ⟨h + 0, _⟩ at h0
    change τ ⟨h + 1, by omega⟩ = ⟨h + 2, _⟩ at h1
    change τ ⟨h + 2, by omega⟩ = ⟨h + 1, _⟩ at h2
    have hpos' : 0 < orient (((P ∘ σ) ∘ τ) ⟨h, by omega⟩) (((P ∘ σ) ∘ τ) ⟨h + 1, by omega⟩) (((P ∘ σ) ∘ τ) ⟨h + 2, by omega⟩) := by
      simp only [Function.comp_apply, h0, h1, h2, Nat.add_zero]
      rw [orient_swap]; exact neg_pos.mpr hneg
    have hres := realizes_two_of_three_ccw hh3 hn hP'' hpos'
    have htr2 : ∀ {T : Finset (Fin n × Fin n × Fin n)},
        Realizes (h := h) T ((P ∘ σ) ∘ τ) → Realizes (h := h) T P := by
      intro T ⟨G, ψ, hGT, hψlt, hF⟩
      apply htransfer
      refine ⟨G.comap τ.symm, τ.symm.trans ψ, ?_, fun i => ?_, fun a b c => ?_⟩
      · have heq : (G.comap τ.symm).comap τ = G := by ext u v; simp
        rw [← isTriangulation_comap_perm τ, heq]; exact hGT
      · rw [Equiv.trans_apply, hψlt]
        have := hτ_lt (τ.symm i); simpa using this.symm
      · have hfa := face_comap_perm (P := P ∘ σ) (G := G.comap τ.symm) τ (τ.symm a) (τ.symm b) (τ.symm c)
        have heq : (G.comap τ.symm).comap τ = G := by ext u v; simp
        rw [heq] at hfa
        simpa [Equiv.trans_apply] using hfa.symm.trans (hF (τ.symm a) (τ.symm b) (τ.symm c))
    rcases hres with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
    · exact Or.inl ⟨htr2 hA, htr2 hB⟩
    · exact Or.inr (Or.inl ⟨htr2 hA, htr2 hC⟩)
    · exact Or.inr (Or.inr ⟨htr2 hB, htr2 hC⟩)
  · rcases realizes_two_of_three_ccw hh3 hn hP' hpos with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
    · exact Or.inl ⟨htransfer hA, htransfer hB⟩
    · exact Or.inr (Or.inl ⟨htransfer hA, htransfer hC⟩)
    · exact Or.inr (Or.inr ⟨htransfer hB, htransfer hC⟩)

private lemma realizes_K2 {n h : ℕ} (hh3 : 3 ≤ h) (hn : h + 2 = n)
    (P : Fin n → ℝ × ℝ) (hP : GeneralPosition P) (hhull : ∀ i : Fin n, OnHull P i ↔ i.1 < h) :
    Realizes (h := h) (templateK2 hh3 hn) P := by
  obtain ⟨σ, hσ_lt, hP'⟩ := exists_ccw_hull_perm hh3 (by omega) P hP hhull
  obtain ⟨G, ψ, hGT, hψlt, hF⟩ := realizes_K2_of_ccw hh3 hn hP'
  refine ⟨G.comap σ.symm, σ.symm.trans ψ, ?_, fun i => ?_, fun a b c => ?_⟩
  · have heq : (G.comap σ.symm).comap σ = G := by ext u v; simp
    rw [← isTriangulation_comap_perm σ, heq]; exact hGT
  · rw [Equiv.trans_apply, hψlt]
    have := hσ_lt (σ.symm i); simpa using this.symm
  · have hfa := face_comap_perm (P := P) (G := G.comap σ.symm) σ (σ.symm a) (σ.symm b) (σ.symm c)
    have heq : (G.comap σ.symm).comap σ = G := by ext u v; simp
    rw [heq] at hfa
    simpa [Equiv.trans_apply] using hfa.symm.trans (hF (σ.symm a) (σ.symm b) (σ.symm c))

end OMA.P_e_topp38_compatible_tri_R1_H2

/-! ### Part 7: Final Solution Theorem -/

theorem OMA.solution : OMA.R_e_topp38_compatible_tri_R1.H2 := by
  intro n h P Q hh3 hk hP hQ hhullP hhullQ
  rcases hk with hk2 | hk3
  · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ
      (OMA.P_e_topp38_compatible_tri_R1_H2.realizes_K2 hh3 hk2 P hP hhullP)
      (OMA.P_e_topp38_compatible_tri_R1_H2.realizes_K2 hh3 hk2 Q hQ hhullQ)
  · have hRP := OMA.P_e_topp38_compatible_tri_R1_H2.realizes_two_of_three hh3 hk3 P hP hhullP
    have hRQ := OMA.P_e_topp38_compatible_tri_R1_H2.realizes_two_of_three hh3 hk3 Q hQ hhullQ
    rcases hRP with ⟨hPA, hPB⟩ | ⟨hPA, hPC⟩ | ⟨hPB, hPC⟩ <;>
      rcases hRQ with ⟨hQA, hQB⟩ | ⟨hQA, hQC⟩ | ⟨hQB, hQC⟩
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPA hQA
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPA hQA
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPB hQB
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPA hQA
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPA hQA
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPC hQC
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPB hQB
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPC hQC
    · exact OMA.P_e_topp38_compatible_tri_R1_H2.compat_of_realizes hhullP hhullQ hPB hQB
