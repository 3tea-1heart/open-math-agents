import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

open Set Topology
open scoped BigOperators

-- Credit: @bigdegenenergy

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

private abbrev simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    Set (GeomReal m T) := {x | ∀ v, x.1 v ≠ 0 → v ∈ t}

private noncomputable def eval {m : ℕ} (p : Fin m → E2) : (Fin m → ℝ) →ₗ[ℝ] E2 :=
  ∑ v, (LinearMap.proj v).smulRight (p v)

@[simp] private theorem eval_apply {m : ℕ} (p : Fin m → E2) (x : Fin m → ℝ) :
    eval p x = ∑ v, x v • p v := by
  simp [eval, LinearMap.sum_apply]

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 := ∑ v, x.1 v • p v

private def weights {m : ℕ} (t : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin m) ∧ ∀ v, x v ≠ 0 → v ∈ t}

private def positiveWeights {m : ℕ} (t : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {x | x ∈ weights t ∧ ∀ v ∈ t, 0 < x v}

private def cell {m : ℕ} (p : Fin m → E2) (t : Finset (Fin m)) : Set E2 :=
  convexHull ℝ (p '' (t : Set (Fin m)))

private theorem single_weights {m : ℕ} {t : Finset (Fin m)} {v : Fin m} (hv : v ∈ t) :
    Pi.single v (1 : ℝ) ∈ weights t := by
  refine ⟨single_mem_stdSimplex ℝ v, ?_⟩
  intro u hu
  by_contra h
  have hne : u ≠ v := by rintro rfl; exact h hv
  exact hu (Pi.single_eq_of_ne hne _)

private theorem weights_eq {m : ℕ} (t : Finset (Fin m)) :
    weights t = convexHull ℝ (range fun v : t => Pi.single v.1 (1 : ℝ)) := by
  classical
  have hw : weights t = stdSimplex ℝ (Fin m) ∩ ⋂ v : Fin m, ⋂ (_ : v ∉ t), {x | x v = 0} := by
    ext x
    simp only [weights, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right fun _ => forall_congr' fun v =>
      ⟨fun h hv => not_not.mp (mt h hv), fun h hn => by_contra fun hv => hn (h hv)⟩
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · intro x hx
    change x ∈ stdSimplex ℝ (Fin m) ∧ _ at hx
    have hz (v : Fin m) (hv : v ∉ t) : x v = 0 := not_not.mp (mt (hx.2 v) hv)
    have hsum : ∑ v ∈ t, x v = 1 := by
      exact (Finset.sum_subset (Finset.subset_univ t) (fun v _ hv => hz v hv)).trans hx.1.2
    have htotal : ∑ v ∈ t, x v • Pi.single v (1 : ℝ) = x := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hv : v ∈ t
      · simp [hv]
      · simp [hv, hz v hv]
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (w := x)
      (s := range fun v : t => Pi.single v.1 (1 : ℝ))
      (z := fun v => Pi.single v (1 : ℝ)) t (fun v _ => hx.1.1 v)
      (by rw [hsum]; exact zero_lt_one)
      (fun v hv => ⟨⟨v, hv⟩, rfl⟩)
    simpa only [Finset.centerMass, hsum, inv_one, one_smul, htotal] using hcm
  · rintro _ ⟨v, rfl⟩
    exact single_weights v.2
  · rw [hw]
    refine (convex_stdSimplex ℝ (Fin m)).inter (convex_iInter fun v => convex_iInter fun _ => ?_)
    exact (convex_singleton (0 : ℝ)).linear_preimage (LinearMap.proj v : (Fin m → ℝ) →ₗ[ℝ] ℝ)

private theorem cell_eq_image {m : ℕ} (p : Fin m → E2) (t : Finset (Fin m)) :
    cell p t = eval p '' weights t := by
  classical
  unfold cell
  rw [weights_eq, LinearMap.image_convexHull, ← Set.range_comp]
  have h (v : Fin m) : eval p (Pi.single v 1) = p v := by
    simp [Pi.single_apply, eq_comm, ite_smul]
  congr 1
  ext y
  simp [Function.comp_def, h]

private theorem closed_cell {m : ℕ} (p : Fin m → E2) (t : Finset (Fin m)) : IsClosed (cell p t) :=
  (t.finite_toSet.image p).isClosed_convexHull (𝕜 := ℝ)

private theorem affine_image {m : ℕ} {T : Finset (Finset (Fin m))} {t : Finset (Fin m)}
    (ht : t ∈ T) (p : Fin m → E2) :
    affineMap (T := T) p '' simplexSet t = cell p t := by
  rw [cell_eq_image]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, ⟨⟨x.2.1, x.2.2.1⟩, hx⟩, eval_apply p x.val⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1.1, hx.1.2, t, ht, hx.2⟩, hx.2, (eval_apply p x).symm⟩

private theorem affine_range {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2) :
    range (affineMap (T := T) p) = ⋃ t ∈ T, cell p t := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht, hs⟩ := x.2.2.2
    exact ⟨t, ht, affine_image ht p ▸ mem_image_of_mem _ hs⟩
  · rintro ⟨t, ht, hz⟩
    rw [← affine_image ht p] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact mem_range_self _

private theorem cell_image {m n : ℕ} (e : Fin m → Fin n) (p : Fin m → E2) (q : Fin n → E2)
    (he : ∀ v, q (e v) = p v) (t : Finset (Fin m)) :
    cell q (t.image e) = cell p t := by
  unfold cell
  congr 1
  ext y
  simp [Set.image_image, he]

private theorem vertex_mem_cell_iff {m : ℕ} {T : Finset (Finset (Fin m))}
    {p : Fin m → E2} (hp : Function.Injective (affineMap (T := T) p))
    {t s : Finset (Fin m)} (ht : t ∈ T) (hs : s ∈ T) {v : Fin m} (hv : v ∈ s) :
    p v ∈ cell p t ↔ v ∈ t := by
  classical
  have he : eval p (Pi.single v 1) = p v := by simp [Pi.single_apply, eq_comm, ite_smul]
  rw [cell_eq_image]
  constructor
  · rintro ⟨x, hx, heq⟩
    have hvw := single_weights hv
    let x₁ : GeomReal m T := ⟨x, hx.1.1, hx.1.2, t, ht, hx.2⟩
    let x₂ : GeomReal m T := ⟨_, hvw.1.1, hvw.1.2, s, hs, hvw.2⟩
    have heq' : affineMap p x₁ = affineMap p x₂ := by
      simpa only [x₁, x₂, ← eval_apply, he] using heq
    have hw : x = Pi.single v (1 : ℝ) := congrArg Subtype.val (hp heq')
    exact hx.2 v (by simp [hw])
  · intro h
    exact ⟨_, single_weights h, he⟩


private def rect (l r b u : ℝ) : Set E2 :=
  {z | (l ≤ z 0 ∧ z 0 ≤ r) ∧ (b ≤ z 1 ∧ z 1 ≤ u)}

private theorem closed_rect (l r b u : ℝ) : IsClosed (rect l r b u) := by
  have h0 := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact ((isClosed_Icc (α := ℝ)).preimage h0).inter (isClosed_Icc.preimage h1)

private theorem weights_mono {m : ℕ} {s t : Finset (Fin m)} (h : s ⊆ t) :
    weights s ⊆ weights t := fun _ hx => ⟨hx.1, fun v hv => h (hx.2 v hv)⟩

private theorem unique_weights {m : ℕ} {p : Fin m → E2} {t : Finset (Fin m)} {x y : Fin m → ℝ}
    (ht : AffineIndependent ℝ (fun v : t => p v.val)) (hx : x ∈ weights t)
    (hy : y ∈ weights t) (h : eval p x = eval p y) : x = y := by
  have hzero {z : Fin m → ℝ} (hz : z ∈ weights t) (v : Fin m) (hv : v ∉ t) : z v = 0 :=
    not_not.mp (mt (hz.2 v) hv)
  have hsum {z : Fin m → ℝ} (hz : z ∈ weights t) : ∑ v : t, z v.val = 1 := by
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_subset (Finset.subset_univ t) (fun v _ hv => hzero hz v hv)).trans hz.1.2
  have heval {z : Fin m → ℝ} (hz : z ∈ weights t) : ∑ v : t, z v.val • p v.val = eval p z := by
    rw [Finset.sum_coe_sort t (fun v => z v • p v), eval_apply]
    apply Finset.sum_subset (Finset.subset_univ t)
    intro v _ hv
    simp [hzero hz v hv]
  have heq := ht.eq_of_sum_eq_sum
    (s := Finset.univ) ((hsum hx).trans (hsum hy).symm)
    ((heval hx).trans (h.trans (heval hy).symm))
  funext v
  by_cases hv : v ∈ t
  · exact heq ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [hzero hx v hv, hzero hy v hv]

private theorem affine_inj_of_faces {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hi : ∀ t ∈ T, AffineIndependent ℝ (fun v : t => p v.val))
    (hface : ∀ t ∈ T, ∀ s ∈ T, cell p t ∩ cell p s ⊆ cell p (t ∩ s)) :
    Function.Injective (affineMap (T := T) p) := by
  intro x y hxy
  obtain ⟨t, ht, hx⟩ := x.2.2.2
  obtain ⟨s, hs, hy⟩ := y.2.2.2
  have hxe : x.val ∈ weights t := ⟨⟨x.2.1, x.2.2.1⟩, hx⟩
  have hye : y.val ∈ weights s := ⟨⟨y.2.1, y.2.2.1⟩, hy⟩
  have he : eval p x.val = eval p y.val := by simpa only [eval_apply] using hxy
  have hz : eval p x.val ∈ cell p (t ∩ s) := hface t ht s hs (by
    rw [mem_inter_iff, cell_eq_image, cell_eq_image]
    refine ⟨mem_image_of_mem _ hxe, ?_⟩
    rw [he]
    exact mem_image_of_mem _ hye)
  rw [cell_eq_image] at hz
  obtain ⟨z, hz, hez⟩ := hz
  apply Subtype.ext
  exact (unique_weights (hi t ht) hxe (weights_mono Finset.inter_subset_left hz) hez.symm).trans
    (unique_weights (hi s hs) (weights_mono Finset.inter_subset_right hz) hye (hez.trans he))

private def rectFaces : Finset (Finset (Fin 4)) := {{0, 1, 3}, {0, 2, 3}}

private noncomputable def corners (l r b u : ℝ) : Fin 4 → E2 :=
  ![WithLp.toLp 2 ![l, b], WithLp.toLp 2 ![r, b],
    WithLp.toLp 2 ![l, u], WithLp.toLp 2 ![r, u]]

private theorem eval_corners (l r b u : ℝ) (w : Fin 4 → ℝ) (hw : ∑ i, w i = 1) :
    eval (corners l r b u) w 0 = l + (w 1 + w 3) * (r - l) ∧
      eval (corners l r b u) w 1 = b + (w 2 + w 3) * (u - b) := by
  rw [Fin.sum_univ_four] at hw
  constructor
  · simp [eval_apply, Fin.sum_univ_four, corners, PiLp.add_apply, PiLp.smul_apply]
    linear_combination l * hw
  · simp [eval_apply, Fin.sum_univ_four, corners, PiLp.add_apply, PiLp.smul_apply]
    linear_combination b * hw

private theorem rect_weights_side (w : GeomReal 4 rectFaces) : w.val 1 = 0 ∨ w.val 2 = 0 := by
  obtain ⟨t, ht, hsupport⟩ := w.2.2.2
  simp [rectFaces] at ht
  rcases ht with rfl | rfl
  · right
    by_contra hn
    have := hsupport 2 hn
    simp at this
  · left
    by_contra hn
    have := hsupport 1 hn
    simp at this

private theorem rect_min (w : GeomReal 4 rectFaces) : min (w.val 1 + w.val 3) (w.val 2 + w.val 3) = w.val 3 := by
  rcases rect_weights_side w with h | h
  · rw [h, zero_add, min_eq_left (by linarith [w.2.1 2])]
  · rw [h, zero_add, min_eq_right (by linarith [w.2.1 1])]

private theorem rect_mesh (l r b u : ℝ) (hlr : l < r) (hbu : b < u) :
    (∀ t ∈ rectFaces, t.card = 3) ∧ (∀ v : Fin 4, ∃ t ∈ rectFaces, v ∈ t) ∧
    Function.Injective (affineMap (T := rectFaces) (corners l r b u)) ∧
    range (affineMap (T := rectFaces) (corners l r b u)) = rect l r b u := by
  classical
  have hr : 0 < r - l := sub_pos.mpr hlr
  have hu : 0 < u - b := sub_pos.mpr hbu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simp [rectFaces] at ht
    rcases ht with rfl | rfl <;> decide +kernel
  · intro i
    fin_cases i
    · exact ⟨{0, 1, 3}, by simp [rectFaces], by simp⟩
    · exact ⟨{0, 1, 3}, by simp [rectFaces], by simp⟩
    · exact ⟨{0, 2, 3}, by simp [rectFaces], by simp⟩
    · exact ⟨{0, 1, 3}, by simp [rectFaces], by simp⟩
  · intro x y hxy
    have he : eval (corners l r b u) x.val = eval (corners l r b u) y.val := by
      simpa [eval_apply] using hxy
    obtain ⟨hx0, hx1⟩ := eval_corners l r b u x.val x.2.2.1
    obtain ⟨hy0, hy1⟩ := eval_corners l r b u y.val y.2.2.1
    rw [he, hy0] at hx0
    rw [he, hy1] at hx1
    have h0 : x.val 1 + x.val 3 = y.val 1 + y.val 3 := by
      apply mul_right_cancel₀ hr.ne'
      linarith only [hx0]
    have h1 : x.val 2 + x.val 3 = y.val 2 + y.val 3 := by
      apply mul_right_cancel₀ hu.ne'
      linarith only [hx1]
    have h3 : x.val 3 = y.val 3 := by rw [← rect_min x, h0, h1, rect_min y]
    have hxsum := x.2.2.1
    have hysum := y.2.2.1
    rw [Fin.sum_univ_four] at hxsum hysum
    apply Subtype.ext
    funext i
    fin_cases i
    · change x.val 0 = y.val 0
      linarith only [hxsum, hysum, h0, h1, h3]
    · change x.val 1 = y.val 1
      linarith only [h0, h3]
    · change x.val 2 = y.val 2
      linarith only [h1, h3]
    · exact h3
  · apply Subset.antisymm
    · rintro z ⟨w, rfl⟩
      obtain ⟨h0, h1⟩ := eval_corners l r b u w.val w.2.2.1
      simp only [eval_apply] at h0 h1
      have hs := w.2.2.1
      rw [Fin.sum_univ_four] at hs
      have hlow0 : 0 ≤ w.val 1 + w.val 3 := by linarith [w.2.1 1, w.2.1 3]
      have hlow1 : 0 ≤ w.val 2 + w.val 3 := by linarith [w.2.1 2, w.2.1 3]
      have hhigh0 : w.val 1 + w.val 3 ≤ 1 := by linarith [w.2.1 0, w.2.1 2]
      have hhigh1 : w.val 2 + w.val 3 ≤ 1 := by linarith [w.2.1 0, w.2.1 1]
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
      constructor
      · rw [h0]
        constructor
        · linarith only [mul_nonneg hlow0 hr.le]
        · linarith only [mul_le_mul_of_nonneg_right hhigh0 hr.le]
      · rw [h1]
        constructor
        · linarith only [mul_nonneg hlow1 hu.le]
        · linarith only [mul_le_mul_of_nonneg_right hhigh1 hu.le]
    · intro z hz
      change (l ≤ z 0 ∧ z 0 ≤ r) ∧ (b ≤ z 1 ∧ z 1 ≤ u) at hz
      let x := (z 0 - l) / (r - l)
      let y := (z 1 - b) / (u - b)
      have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hz.1.1) hr.le
      have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hz.2.1) hu.le
      have hx1 : x ≤ 1 := (div_le_one hr).mpr (by linarith [hz.1.2])
      have hy1 : y ≤ 1 := (div_le_one hu).mpr (by linarith [hz.2.2])
      let w : Fin 4 → ℝ := ![1 - max x y, x - min x y, y - min x y, min x y]
      have hwpos (i : Fin 4) : 0 ≤ w i := by
        fin_cases i
        · exact sub_nonneg.mpr (max_le_iff.mpr ⟨hx1, hy1⟩)
        · exact sub_nonneg.mpr (min_le_left _ _)
        · exact sub_nonneg.mpr (min_le_right _ _)
        · exact le_min hx0 hy0
      have hwsum : ∑ i, w i = 1 := by
        simp only [Fin.sum_univ_four]
        change 1 - max x y + (x - min x y) + (y - min x y) + min x y = 1
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_left h]
          ring
        · rw [max_eq_left h, min_eq_right h]
          ring
      have hwsupp : ∃ t ∈ rectFaces, ∀ i, w i ≠ 0 → i ∈ t := by
        rcases le_total x y with h | h
        · refine ⟨{0, 2, 3}, by simp [rectFaces], fun i hi => ?_⟩
          fin_cases i <;> simp_all [w]
        · refine ⟨{0, 1, 3}, by simp [rectFaces], fun i hi => ?_⟩
          fin_cases i <;> simp_all [w]
      refine ⟨⟨w, hwpos, hwsum, hwsupp⟩, ?_⟩
      change eval (corners l r b u) w = z
      obtain ⟨hc0, hc1⟩ := eval_corners l r b u w hwsum
      have hx : x * (r - l) = z 0 - l := div_mul_cancel₀ _ hr.ne'
      have hy : y * (u - b) = z 1 - b := div_mul_cancel₀ _ hu.ne'
      apply PiLp.ext
      intro i
      fin_cases i
      · change eval (corners l r b u) w 0 = z 0
        rw [hc0]
        change l + (x - min x y + min x y) * (r - l) = z 0
        rw [sub_add_cancel, hx]
        ring
      · change eval (corners l r b u) w 1 = z 1
        rw [hc1]
        change b + (y - min x y + min x y) * (u - b) = z 1
        rw [sub_add_cancel, hy]
        ring

private theorem sum_pull {m n : ℕ} {G : Type} [AddCommMonoid G]
    {e : Fin m → Fin n} (he : Function.Injective e) (f : Fin n → G)
    (hf : ∀ v, v ∉ range e → f v = 0) :
    ∑ v, f (e v) = ∑ v, f v := by
  have hsum : (∑ v ∈ Finset.univ.image e, f v) = ∑ v, f (e v) :=
    Finset.sum_image (fun _ _ _ _ h => he h)
  rw [← hsum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  apply hf
  rintro ⟨w, rfl⟩
  exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private theorem pull_face {m n : ℕ} {T : Finset (Finset (Fin m))} {S : Finset (Finset (Fin n))}
    (e : Fin m → Fin n) (he : Function.Injective e) (p : Fin m → E2) (q : Fin n → E2)
    (hq : ∀ v, q (e v) = p v) (t : Finset (Fin m)) (ht : t ∈ T)
    (x : GeomReal n S) (hx : ∀ v, x.val v ≠ 0 → v ∈ t.image e) :
    ∃ y : GeomReal m T, (∀ v, y.val v = x.val (e v)) ∧ affineMap p y = affineMap q x := by
  have hz (v : Fin n) (hv : v ∉ range e) : x.val v = 0 := by
    by_contra hn
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (hx v hn)
    exact hv ⟨w, hw⟩
  have hsupport (v : Fin m) (hv : x.val (e v) ≠ 0) : v ∈ t := by
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (hx (e v) hv)
    exact he heq ▸ hw
  let y : GeomReal m T := ⟨fun v => x.val (e v), fun v => x.2.1 (e v),
    (sum_pull he x.val hz).trans x.2.2.1, t, ht, hsupport⟩
  refine ⟨y, fun _ => rfl, ?_⟩
  change (∑ v, x.val (e v) • p v) = ∑ v, x.val v • q v
  simp only [← hq]
  exact sum_pull he (fun v => x.val v • q v) fun v hv => by simp [hz v hv]

private theorem equal_if_same_side {m n : ℕ} {T : Finset (Finset (Fin m))} {S : Finset (Finset (Fin n))}
    (e : Fin m → Fin n) (he : Function.Injective e) (p : Fin m → E2) (q : Fin n → E2)
    (hq : ∀ v, q (e v) = p v) (hp : Function.Injective (affineMap (T := T) p))
    {t u : Finset (Fin m)} (ht : t ∈ T) (hu : u ∈ T)
    {x y : GeomReal n S} (hx : ∀ v, x.val v ≠ 0 → v ∈ t.image e)
    (hy : ∀ v, y.val v ≠ 0 → v ∈ u.image e) (hxy : affineMap q x = affineMap q y) :
    x = y := by
  obtain ⟨x', hx', heq⟩ := pull_face e he p q hq t ht x hx
  obtain ⟨y', hy', heq'⟩ := pull_face e he p q hq u hu y hy
  have h : x' = y' := hp (heq.trans (hxy.trans heq'.symm))
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ range e
  · obtain ⟨w, rfl⟩ := hv
    rw [← hx', ← hy', h]
  · have fo (w : Finset (Fin m)) (a : GeomReal n S)
        (ha : ∀ z, a.val z ≠ 0 → z ∈ w.image e) : a.val v = 0 := by
      by_contra hn
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (ha v hn)
      exact hv ⟨z, hz⟩
    rw [fo t x hx, fo u y hy]

private theorem glue_separate {m n : ℕ} {T : Finset (Finset (Fin m))}
    {U : Finset (Finset (Fin n))} (p : Fin m → E2) (r : Fin n → E2)
    (hT : ∀ t ∈ T, t.card = 3) (hU : ∀ u ∈ U, u.card = 3)
    (htused : ∀ v, ∃ t ∈ T, v ∈ t) (huused : ∀ v, ∃ u ∈ U, v ∈ u)
    (hp : Function.Injective (affineMap (T := T) p))
    (hr : Function.Injective (affineMap (T := U) r))
    (hd : Disjoint (range (affineMap (T := T) p)) (range (affineMap (T := U) r))) :
    ∃ (S : Finset (Finset (Fin (m + n)))) (q : Fin (m + n) → E2),
      (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
      (∀ v, q (Fin.castAdd n v) = p v) ∧
      (∀ v, q (Fin.natAdd m v) = r v) ∧
      Function.Injective (affineMap (T := S) q) ∧
      range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ range (affineMap (T := U) r) ∧
      ∀ t ∈ T, t.image (Fin.castAdd n) ∈ S := by
  classical
  let S := T.image (fun t => t.image (Fin.castAdd n)) ∪ U.image (fun u => u.image (Fin.natAdd m))
  let q : Fin (m + n) → E2 := Fin.addCases p r
  have hL (v : Fin m) : q (Fin.castAdd n v) = p v := by simp [q]
  have hR (v : Fin n) : q (Fin.natAdd m v) = r v := by simp [q]
  have hiL : Function.Injective (Fin.castAdd n : Fin m → Fin (m + n)) :=
    Fin.castLE_injective _
  have hiR : Function.Injective (Fin.natAdd m : Fin n → Fin (m + n)) := Fin.natAdd_injective n m
  have hs (t : Finset (Fin (m + n))) : t ∈ S ↔
      (∃ a ∈ T, a.image (Fin.castAdd n) = t) ∨ (∃ b ∈ U, b.image (Fin.natAdd m) = t) := by
    simp [S]
  refine ⟨S, q, ?_, ?_, hL, hR, ?_, ?_, fun t ht => (hs _).mpr (Or.inl ⟨t, ht, rfl⟩)⟩
  · intro t ht
    rcases (hs _).mp ht with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [Finset.card_image_of_injective _ hiL, hT a ha]
    · rw [Finset.card_image_of_injective _ hiR, hU b hb]
  · intro v
    refine Fin.addCases (m := m) (n := n) (motive := fun v => ∃ t ∈ S, v ∈ t) ?_ ?_ v
    · intro i
      obtain ⟨a, ha, hi⟩ := htused i
      exact ⟨_, (hs _).mpr (Or.inl ⟨a, ha, rfl⟩), Finset.mem_image_of_mem _ hi⟩
    · intro i
      obtain ⟨b, hb, hi⟩ := huused i
      exact ⟨_, (hs _).mpr (Or.inr ⟨b, hb, rfl⟩), Finset.mem_image_of_mem _ hi⟩
  · intro x y hxy
    obtain ⟨t, ht, hxt⟩ := x.2.2.2
    obtain ⟨u, hu, hyu⟩ := y.2.2.2
    rcases (hs _).mp ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases (hs _).mp hu with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact equal_if_same_side _ hiL p q hL hp ha hb hxt hyu hxy
      · obtain ⟨x', _, hx'⟩ := pull_face _ hiL p q hL a ha x hxt
        obtain ⟨y', _, hy'⟩ := pull_face _ hiR r q hR b hb y hyu
        have h : affineMap p x' = affineMap r y' := hx'.trans (hxy.trans hy'.symm)
        exact (Set.disjoint_left.mp hd (mem_range_self x') ⟨y', h.symm⟩).elim
    · rcases (hs _).mp hu with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨x', _, hx'⟩ := pull_face _ hiR r q hR a ha x hxt
        obtain ⟨y', _, hy'⟩ := pull_face _ hiL p q hL b hb y hyu
        have h : affineMap r x' = affineMap p y' := hx'.trans (hxy.trans hy'.symm)
        exact (Set.disjoint_left.mp hd (mem_range_self y') ⟨x', h⟩).elim
      · exact equal_if_same_side _ hiR r q hR hr ha hb hxt hyu hxy
  · simp only [affine_range]
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨t, ht, hz⟩
      rcases (hs _).mp ht with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a, ha, cell_image _ p q hL a ▸ hz⟩
      · exact Or.inr ⟨b, hb, cell_image _ r q hR b ▸ hz⟩
    · rintro (⟨a, ha, hz⟩ | ⟨b, hb, hz⟩)
      · exact ⟨_, (hs _).mpr (Or.inl ⟨a, ha, rfl⟩), (cell_image _ p q hL a).symm ▸ hz⟩
      · exact ⟨_, (hs _).mpr (Or.inr ⟨b, hb, rfl⟩), (cell_image _ r q hR b).symm ▸ hz⟩

/-- A mesh for one rectangle added to an old mesh. Each old face contains a new face. -/
private def BoxExtension {m : ℕ} (T : Finset (Finset (Fin m))) (p : Fin m → E2) (B : Set E2) : Prop :=
  ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
    (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
    (∀ v, q (Fin.castLE h v) = p v) ∧ Function.Injective (affineMap (T := S) q) ∧
    range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ B ∧
    (∀ v : Fin n, m ≤ v.val → q v ∈ B) ∧
    ∀ t ∈ T, ∃ u ∈ S, cell q u ⊆ cell p t

/-- Add a single rectangle which meets the old carrier and has points outside it. -/
def H1 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2) (l r b u : ℝ),
    (∀ t ∈ T, t.card = 3) → (∀ v, ∃ t ∈ T, v ∈ t) →
    Function.Injective (affineMap (T := T) p) → l < r → b < u →
    (range (affineMap (T := T) p) ∩ rect l r b u).Nonempty →
    ¬ rect l r b u ⊆ range (affineMap (T := T) p) →
    ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
      (∀ s ∈ S, s.card = 3) ∧ (∀ v, ∃ s ∈ S, v ∈ s) ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧
      (∀ s ∈ S, AffineIndependent ℝ (fun v : s => q v.val)) ∧
      (∀ s ∈ S, ∀ t ∈ S, cell q s ∩ cell q t ⊆ cell q (s ∩ t)) ∧
      (⋃ s ∈ S, cell q s) = (⋃ t ∈ T, cell p t) ∪ rect l r b u ∧
      (∀ v : Fin n, m ≤ v.val → q v ∈ rect l r b u) ∧
      ∀ t ∈ T, ∃ s ∈ S, cell q s ⊆ cell p t

/-- Each vertex weight lies in the closure of the strictly positive weights on its face. -/
def H2 : Prop :=
  ∀ (m : ℕ) (t : Finset (Fin m)) (v : Fin m), v ∈ t →
    Pi.single v (1 : ℝ) ∈ closure
      {x | (x ∈ stdSimplex ℝ (Fin m) ∧ ∀ w, x w ≠ 0 → w ∈ t) ∧ ∀ w ∈ t, 0 < x w}

section

private theorem extend_box (hbox : H1) (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2)
    (l r b u : ℝ) (hT : ∀ t ∈ T, t.card = 3) (hused : ∀ v, ∃ t ∈ T, v ∈ t)
    (hp : Function.Injective (affineMap (T := T) p)) (hlr : l < r) (hbu : b < u) :
    BoxExtension T p (rect l r b u) := by
  classical
  by_cases hsub : rect l r b u ⊆ range (affineMap (T := T) p)
  · refine ⟨m, le_rfl, T, p, hT, hused, fun _ => rfl, hp, (union_eq_left.mpr hsub).symm,
      fun v hv => (Nat.not_le_of_gt v.isLt hv).elim, fun t ht => ⟨t, ht, Subset.rfl⟩⟩
  by_cases hd : Disjoint (range (affineMap (T := T) p)) (rect l r b u)
  · obtain ⟨hR, hRu, hRi, hRr⟩ := rect_mesh l r b u hlr hbu
    obtain ⟨S, q, hS, hSu, hL, hRq, hqi, hqr, hkeep⟩ :=
      glue_separate p (corners l r b u) hT hR hused hRu hp hRi (hRr.symm ▸ hd)
    refine ⟨m + 4, Nat.le_add_right _ _, S, q, hS, hSu, hL, hqi, hRr ▸ hqr, ?_, ?_⟩
    · intro v
      refine Fin.addCases (m := m) (n := 4)
        (motive := fun v => m ≤ v.val → q v ∈ rect l r b u) ?_ ?_ v
      · intro i hi
        exact (Nat.not_le_of_gt i.isLt hi).elim
      · intro i _
        rw [hRq, ← hRr, affine_range]
        obtain ⟨t, ht, hi⟩ := hRu i
        exact mem_iUnion₂.mpr ⟨t, ht, (vertex_mem_cell_iff hRi ht ht hi).mpr hi⟩
    · intro t ht
      exact ⟨_, hkeep t ht, (cell_image _ p q hL t).le⟩
  · obtain ⟨n, h, S, q, hc, hu, hq, hi, hf, hr, hn, ht⟩ :=
      hbox m T p l r b u hT hused hp hlr hbu (not_disjoint_iff_nonempty_inter.mp hd) hsub
    refine ⟨n, h, S, q, hc, hu, hq, affine_inj_of_faces hi hf, ?_, hn, ht⟩
    simpa only [affine_range] using hr

/-- A closed added set disjoint from a fixed star cannot introduce a new face at its vertex. -/
private theorem fixed_star (hdense : H2) {m n : ℕ} {T : Finset (Finset (Fin m))}
    {S : Finset (Finset (Fin n))} {p : Fin m → E2} {q : Fin n → E2}
    {F : Finset (Finset (Fin m))} {B : Set E2} (h : m ≤ n)
    (hT : ∀ t ∈ T, t.card = 3) (hS : ∀ s ∈ S, s.card = 3)
    (hused : ∀ v, ∃ t ∈ T, v ∈ t) (hp : Function.Injective (affineMap (T := T) p))
    (hq : ∀ v, q (Fin.castLE h v) = p v) (hi : Function.Injective (affineMap (T := S) q))
    (hr : range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ B)
    (hc : IsClosed B) (hdisj : ∀ t ∈ F, Disjoint (cell p t) B)
    (hkeep : ∀ t ∈ F, t.image (Fin.castLE h) ∈ S) :
    ∀ v : Fin m, (∀ t ∈ T, v ∈ t → t ∈ F) →
      ∀ s ∈ S, Fin.castLE h v ∈ s → ∃ t ∈ F, s = t.image (Fin.castLE h) := by
  classical
  intro v hstar s hs hvs
  by_contra hnone
  let bad : Set E2 := (⋃ t ∈ T \ F, cell p t) ∪ B
  have hclosed : IsClosed bad := (isClosed_biUnion_finset fun t _ => closed_cell p t).union hc
  have havoid : p v ∉ bad := by
    obtain ⟨t, ht, hv⟩ := hused v
    intro hz
    rcases hz with hz | hz
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      obtain ⟨huT, huF⟩ := Finset.mem_sdiff.mp hu
      exact huF (hstar u huT ((vertex_mem_cell_iff hp huT ht hv).mp hzu))
    · exact Set.disjoint_left.mp (hdisj t (hstar t ht hv))
        ((vertex_mem_cell_iff hp ht ht hv).mpr hv) hz
  have hre : eval q '' positiveWeights s ⊆ bad := by
    rintro _ ⟨x, hx, rfl⟩
    have hxS : eval q x ∈ range (affineMap (T := S) q) := by
      rw [affine_range]
      refine mem_iUnion₂.mpr ⟨s, hs, ?_⟩
      rw [cell_eq_image]
      exact mem_image_of_mem _ hx.1
    rw [hr, affine_range] at hxS
    rcases hxS with hxT | hxB
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxT
      by_cases htF : t ∈ F
      · let t' := t.image (Fin.castLE h)
        have ht' : t' ∈ S := hkeep t htF
        have hxt' : eval q x ∈ cell q t' := (cell_image (Fin.castLE h) p q hq t).symm ▸ hxt
        rw [cell_eq_image] at hxt'
        obtain ⟨y, hy, heq⟩ := hxt'
        let a : GeomReal n S := ⟨x, hx.1.1.1, hx.1.1.2, s, hs, hx.1.2⟩
        let b : GeomReal n S := ⟨y, hy.1.1, hy.1.2, t', ht', hy.2⟩
        have hab : affineMap q b = affineMap q a := by
          simpa only [a, b, eval_apply] using heq
        have hyx : y = x := congrArg Subtype.val (hi hab)
        have hsub : s ⊆ t' := fun w hw => hy.2 w (by rw [hyx]; exact (hx.2 w hw).ne')
        have heqt : s = t' := Finset.eq_of_subset_of_card_le hsub (by
          rw [hS s hs]
          simpa [t', Finset.card_image_of_injective _ (Fin.castLE_injective h)] using (hT t ht).le)
        exact (hnone ⟨t, htF, heqt⟩).elim
      · exact Or.inl (mem_iUnion₂.mpr ⟨t, Finset.mem_sdiff.mpr ⟨ht, htF⟩, hxt⟩)
    · exact Or.inr hxB
  have hcl : eval q (Pi.single (Fin.castLE h v) 1) ∈ closure (eval q '' positiveWeights s) :=
    image_closure_subset_closure_image (eval q).continuous_of_finiteDimensional
      (mem_image_of_mem _ (hdense n s _ hvs))
  have hev : eval q (Pi.single (Fin.castLE h v) 1) = p v := by
    simpa [Pi.single_apply, eq_comm, ite_smul] using hq v
  rw [hev] at hcl
  exact havoid (closure_minimal hre hclosed hcl)

private abbrev Side (k : ℕ) := Fin k × Bool

private def boxAt {k : ℕ} (a b : Side k → ℝ) (i : Fin k) : Set E2 :=
  rect (a (i, false)) (a (i, true)) (b (i, false)) (b (i, true))

private def covered {k : ℕ} (a b : Side k → ℝ) (s : Finset (Fin k)) : Set E2 :=
  ⋃ i ∈ s, boxAt a b i

private theorem covered_insert {k : ℕ} (a b : Side k → ℝ) (i : Fin k) (s : Finset (Fin k))
    [DecidableEq (Fin k)] :
    covered a b (insert i s) = covered a b s ∪ boxAt a b i := by
  ext z
  simp only [covered, mem_iUnion, mem_union, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl | hj, hz⟩
    · exact Or.inr hz
    · exact Or.inl ⟨j, hj, hz⟩
  · rintro (⟨j, hj, hz⟩ | hz)
    · exact ⟨j, Or.inr hj, hz⟩
    · exact ⟨i, Or.inl rfl, hz⟩

/-- Add a finite family of rectangles while retaining each disjoint fixed face. -/
private theorem add_boxes (hbox : H1) {m k : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    {F : Finset (Finset (Fin m))} (a b : Side k → ℝ)
    (hT : ∀ t ∈ T, t.card = 3) (hused : ∀ v, ∃ t ∈ T, v ∈ t)
    (hp : Function.Injective (affineMap (T := T) p)) (hF : F ⊆ T)
    (hord : ∀ i, a (i, false) < a (i, true) ∧ b (i, false) < b (i, true))
    (hdisj : ∀ t ∈ F, Disjoint (cell p t) (covered a b Finset.univ)) :
    ∀ s : Finset (Fin k),
    ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
      (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧ Function.Injective (affineMap (T := S) q) ∧
      range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ covered a b s ∧
      (∀ v : Fin n, m ≤ v.val → q v ∈ covered a b s) ∧
      ∀ t ∈ F, t.image (Fin.castLE h) ∈ S := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨m, le_rfl, T, p, hT, hused, fun v => rfl, hp, ?_, ?_, ?_⟩
    · simp [covered]
    · intro v hv
      exact (Nat.not_le_of_gt v.isLt hv).elim
    · intro t ht
      simpa using hF ht
  | insert i s hi ih =>
    obtain ⟨n, h, S, q, hS, hSu, hq, hqi, hqr, hqn, hqkeep⟩ := ih
    obtain ⟨n', h', S', q', hS', hSu', hq', hqi', hqr', hqn', hqkeep'⟩ :=
      extend_box hbox n S q _ _ _ _ hS hSu hqi (hord i).1 (hord i).2
    let hh := h.trans h'
    have hcast (v : Fin m) : Fin.castLE h' (Fin.castLE h v) = Fin.castLE hh v := rfl
    refine ⟨n', hh, S', q', hS', hSu', fun v => ?_, hqi', ?_, ?_, ?_⟩
    · rw [← hcast v, hq', hq]
    · rw [hqr', hqr, covered_insert, union_assoc]
      rfl
    · intro v hv
      rw [covered_insert]
      by_cases hn : n ≤ v.val
      · exact Or.inr (hqn' v hn)
      · let w : Fin n := ⟨v.val, Nat.lt_of_not_ge hn⟩
        have hw : Fin.castLE h' w = v := Fin.ext rfl
        rw [← hw, hq']
        exact Or.inl (hqn w hv)
    · intro t ht
      have hsub : boxAt a b i ⊆ covered a b Finset.univ :=
        fun z hz => mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hz⟩
      have hd : Disjoint (cell q (t.image (Fin.castLE h))) (boxAt a b i) := by
        rw [cell_image (Fin.castLE h) p q hq]
        exact (hdisj t ht).mono_right hsub
      obtain ⟨u, hu, husub⟩ := hqkeep' _ (hqkeep t ht)
      have hsub' : u ⊆ (t.image (Fin.castLE h)).image (Fin.castLE h') := by
        intro z hz
        have hzu : q' z ∈ cell q' u :=
          subset_convexHull ℝ _ ⟨z, hz, rfl⟩
        have hzq := husub hzu
        have hzlt : z.val < n := by
          by_contra! hzn
          exact Set.disjoint_left.mp hd hzq (hqn' z hzn)
        let w : Fin n := ⟨z.val, hzlt⟩
        have hwz : Fin.castLE h' w = z := Fin.ext rfl
        have hwq : q w ∈ cell q (t.image (Fin.castLE h)) := by
          rw [← hq' w, hwz]
          exact hzq
        obtain ⟨f, hf, hwf⟩ := hSu w
        have hw := (vertex_mem_cell_iff hqi (hqkeep t ht) hf hwf).mp hwq
        rw [← hwz]
        exact Finset.mem_image_of_mem _ hw
      rw [Finset.image_image] at hsub'
      have hsub'' : u ⊆ t.image (Fin.castLE hh) := hsub'
      have heq : u = t.image (Fin.castLE hh) := Finset.eq_of_subset_of_card_le hsub'' (by
        rw [hS' u hu, Finset.card_image_of_injective _ (Fin.castLE_injective hh), hT t (hF ht)])
      exact heq ▸ hu

private theorem boxes_preserving_fixed_faces (hbox : H1) (hdense : H2)
    (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2)
    (F : Finset (Finset (Fin m))) (k : ℕ) (a b : Side k → ℝ)
    (hT : ∀ t ∈ T, t.card = 3) (hused : ∀ v, ∃ t ∈ T, v ∈ t)
    (hp : Function.Injective (affineMap (T := T) p)) (hF : F ⊆ T)
    (hord : ∀ i, a (i, false) < a (i, true) ∧ b (i, false) < b (i, true))
    (hdisj : ∀ t ∈ F, Disjoint (affineMap (T := T) p '' simplexSet t) (⋃ i, boxAt a b i)) :
    ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
      (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧ Function.Injective (affineMap (T := S) q) ∧
      range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ (⋃ i, boxAt a b i) ∧
      (∀ v : Fin n, m ≤ v.val → q v ∈ ⋃ i, boxAt a b i) ∧
      (∀ t ∈ F, t.image (Fin.castLE h) ∈ S) ∧
      (∀ v : Fin m, (∀ t ∈ T, v ∈ t → t ∈ F) →
        ∀ s ∈ S, Fin.castLE h v ∈ s → ∃ t ∈ F, s = t.image (Fin.castLE h)) := by
  classical
  have hcov : covered a b Finset.univ = ⋃ i, boxAt a b i := by simp [covered]
  have hd (t : Finset (Fin m)) (ht : t ∈ F) : Disjoint (cell p t) (⋃ i, boxAt a b i) := by
    rw [← affine_image (hF ht) p]
    exact hdisj t ht
  obtain ⟨n, h, S, q, hc, hu, hq, hi, hr, hn, hk⟩ :=
    add_boxes hbox a b hT hused hp hF hord (fun t ht => hcov.symm ▸ hd t ht) Finset.univ
  rw [hcov] at hr hn
  have hb : IsClosed (⋃ i, boxAt a b i) :=
    isClosed_iUnion_of_finite fun _ => closed_rect _ _ _ _
  exact ⟨n, h, S, q, hc, hu, hq, hi, hr, hn, hk,
    fixed_star hdense h hT hc hused hp hq hi hr hb hd hk⟩

end

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  exact boxes_preserving_fixed_faces h1 h2

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

namespace Child0

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1

private abbrev E := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E) (x : GeomReal m T) : E := ∑ v, x.val v • p v

private abbrev hull (P : Finset E) : Set E := convexHull ℝ (P : Set E)

private def rect (l r b u : ℝ) : Set E :=
  {z | (l ≤ z 0 ∧ z 0 ≤ r) ∧ (b ≤ z 1 ∧ z 1 ≤ u)}

private def carrier (P : Finset (Finset E)) : Set E := ⋃ s ∈ P, hull s

private def Full (P : Finset (Finset E)) : Prop :=
  (∀ s ∈ P, (interior (hull s)).Nonempty) ∧
    ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint (interior (hull s)) (interior (hull t))

private def Triangle (s : Finset E) : Prop :=
  s.card = 3 ∧ AffineIndependent ℝ (fun v : s => (v.val : E))

/-- Partition the enlarged carrier into full dimensional convex polygons.
The original triangles can remain whole at this stage. -/
private def H1 : Prop :=
  ∀ (P : Finset (Finset E)) (l r b u : ℝ),
    Full P → (∀ s ∈ P, Triangle s) → l < r → b < u →
    ∃ Q : Finset (Finset E), P ⊆ Q ∧ Full Q ∧
      carrier Q = carrier P ∪ rect l r b u ∧
      ∀ s ∈ Q, ∀ x ∈ s, (∃ t ∈ P, x ∈ t) ∨ x ∈ rect l r b u

/-- Triangulate a full dimensional convex hull using exactly its listed points. -/
private def H2 : Prop :=
  ∀ A : Finset E, (interior (hull A)).Nonempty →
    ∃ S : Finset (Finset E),
      (∀ s ∈ S, Triangle s) ∧ S.biUnion id = A ∧ carrier S = hull A ∧
      ∀ s ∈ S, ∀ t ∈ S, hull s ∩ hull t ⊆ hull (s ∩ t)

/-- Two triangles with separate interiors glue along a common face if
neither contains any additional vertex of the other. -/
private def H3 : Prop :=
  ∀ s t : Finset E, Triangle s → Triangle t →
    Disjoint (interior (hull s)) (interior (hull t)) →
    (∀ x ∈ s, x ∈ hull t → x ∈ t) →
    (∀ x ∈ t, x ∈ hull s → x ∈ s) →
    hull s ∩ hull t ⊆ hull (s ∩ t)

private theorem vertex_in_hull {s : Finset E} {x : E} (hx : x ∈ s) :
    x ∈ hull s := subset_convexHull ℝ _ hx

private theorem face_inter {s t : Finset E} (hs : Triangle s) {x : E}
    (hx : x ∈ s) (h : hull s ∩ hull t ⊆ hull (s ∩ t)) (hxt : x ∈ hull t) :
    x ∈ t := by
  classical
  have hmem := h ⟨vertex_in_hull hx, hxt⟩
  have he := hs.2.convexHull_inter (t₁ := {x}) (t₂ := s ∩ t)
    (Finset.singleton_subset_iff.mpr hx) Finset.inter_subset_left
  have hxx : x ∈ hull ({x} ∩ (s ∩ t)) := by
    rw [hull, Finset.coe_inter, he]
    exact ⟨vertex_in_hull (Finset.mem_singleton_self _), hmem⟩
  by_contra hnot
  have hempty : ({x} : Finset E) ∩ (s ∩ t) = ∅ := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, _, h⟩
    exact hnot h
  simpa [hempty, hull] using hxx

private theorem hull_subset {s t : Finset E} (h : s ⊆ t) : hull s ⊆ hull t :=
  convexHull_mono h

private theorem triangle_interior {s : Finset E} (hs : Triangle s) :
    (interior (hull s)).Nonempty := by
  have hcard : Fintype.card s = Module.finrank ℝ E + 1 := by
    rw [Fintype.card_coe, hs.1, finrank_euclideanSpace_fin]
  have h := hs.2.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard
  rw [Subtype.range_coe_subtype] at h
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr h

private theorem assemble (ht : H2) (hg : H3) (Q : Finset (Finset E)) (hQ : Full Q) :
    ∃ S : Finset (Finset E),
      (∀ s ∈ S, Triangle s) ∧ S.biUnion id = Q.biUnion id ∧ carrier S = carrier Q ∧
      (∀ s ∈ S, ∀ t ∈ S, hull s ∩ hull t ⊆ hull (s ∩ t)) ∧
      ∀ v ∈ Q, ∃ s ∈ S, hull s ⊆ hull v := by
  classical
  let A := Q.biUnion id
  let V (v : Q) := A.filter (fun x => x ∈ hull v.val)
  have hsub (v : Q) : v.val ⊆ V v := by
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨v.val, v.property, hx⟩, vertex_in_hull hx⟩
  have hV (v : Q) : hull (V v) = hull v.val :=
    (convexHull_min (fun _ hx => (Finset.mem_filter.mp hx).2) (convex_convexHull ℝ _)).antisymm
      (hull_subset (hsub v))
  have h (v : Q) := ht (V v) (by rw [hV]; exact hQ.1 _ v.property)
  choose B htri hvert hcov hglue using h
  let S := Q.attach.biUnion B
  have hmem (s : Finset E) : s ∈ S ↔ ∃ v : Q, s ∈ B v := by simp [S]
  have hc (v : Q) : carrier (B v) = hull v.val := (hcov v).trans (hV v)
  have hsc (v : Q) {s : Finset E} (hs : s ∈ B v) : hull s ⊆ hull v.val := by
    intro x hx
    have hx' : x ∈ carrier (B v) := mem_iUnion₂.mpr ⟨s, hs, hx⟩
    simpa only [hc] using hx'
  have hvs (v : Q) {s : Finset E} (hs : s ∈ B v) : s ⊆ V v := by
    intro x hx
    rw [← hvert]
    exact Finset.mem_biUnion.mpr ⟨s, hs, hx⟩
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨v, hv⟩ := (hmem s).mp hs
    exact htri v s hv
  · ext x
    simp only [Finset.mem_biUnion, id_eq, hmem]
    constructor
    · rintro ⟨s, ⟨v, hv⟩, hx⟩
      exact Finset.mem_biUnion.mp (Finset.mem_filter.mp (hvs v hv hx)).1
    · rintro ⟨v, hv, hx⟩
      have hx' := hsub ⟨v, hv⟩ hx
      rw [← hvert] at hx'
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx'
      exact ⟨s, ⟨⟨v, hv⟩, hs⟩, hxs⟩
  · ext x
    simp only [carrier, mem_iUnion, hmem]
    constructor
    · rintro ⟨s, ⟨v, hv⟩, hx⟩
      exact ⟨v.val, v.property, hsc v hv hx⟩
    · rintro ⟨v, hv, hx⟩
      have hvx : x ∈ carrier (B ⟨v, hv⟩) := (hc ⟨v, hv⟩).symm ▸ hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hvx
      exact ⟨s, ⟨⟨v, hv⟩, hs⟩, hxs⟩
  · intro s hs t ht'
    obtain ⟨v, hv⟩ := (hmem s).mp hs
    obtain ⟨w, hw⟩ := (hmem t).mp ht'
    by_cases h : v = w
    · subst w
      exact hglue v s hv t hw
    · have transfer {x : E} (hx : x ∈ A) (v : Q) {s : Finset E} (hs : s ∈ B v)
          (hxs : x ∈ hull s) : x ∈ s := by
        have hVx : x ∈ V v := Finset.mem_filter.mpr ⟨hx, hsc v hs hxs⟩
        rw [← hvert] at hVx
        obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hVx
        exact face_inter (htri v t ht) hxt (hglue v t ht s hs) hxs
      exact hg s t (htri v s hv) (htri w t hw)
        ((hQ.2 _ v.property _ w.property (fun e => h (Subtype.ext e))).mono
          (interior_mono (hsc v hv)) (interior_mono (hsc w hw)))
        (fun x hxs => transfer (Finset.mem_filter.mp (hvs v hv hxs)).1 w hw)
        (fun x hxt => transfer (Finset.mem_filter.mp (hvs w hw hxt)).1 v hv)
  · intro v hv
    have hv' : (hull v).Nonempty :=
      (hQ.1 v hv).mono interior_subset
    obtain ⟨x, hx⟩ := hv'
    have hx' : x ∈ carrier (B ⟨v, hv⟩) := (hc ⟨v, hv⟩).symm ▸ hx
    obtain ⟨s, hs, _⟩ := mem_iUnion₂.mp hx'
    exact ⟨s, (hmem s).mpr ⟨⟨v, hv⟩, hs⟩, hsc ⟨v, hv⟩ hs⟩
private theorem old_injective {m : ℕ} {T : Finset (Finset (Fin m))}
    {p : Fin m → E} (hused : ∀ v, ∃ t ∈ T, v ∈ t)
    (hinj : Function.Injective (affineMap (T := T) p)) : Function.Injective p := by
  classical
  let e (v : Fin m) : GeomReal m T := ⟨Pi.single v 1, by
    obtain ⟨t, ht, hvt⟩ := hused v
    refine ⟨(single_mem_stdSimplex ℝ v).1, (single_mem_stdSimplex ℝ v).2, t, ht, ?_⟩
    intro w hw
    by_cases h : w = v
    · exact h.symm ▸ hvt
    · exact (hw (Pi.single_eq_of_ne h _)).elim⟩
  have he (v : Fin m) : affineMap p (e v) = p v := by
    simp [e, affineMap, Pi.single_apply, eq_comm, ite_smul]
  intro v w h
  have hevw : e v = e w := hinj ((he v).trans (h.trans (he w).symm))
  by_contra hn
  have hv := congrArg (fun a : GeomReal m T => a.val v) hevw
  simpa [e, Pi.single_eq_of_ne hn] using hv

private theorem enumerate {m : ℕ} (p : Fin m → E) (hp : Function.Injective p)
    (A : Finset E) (hold : ∀ v, p v ∈ A) :
    ∃ (n : ℕ) (h : m ≤ n) (q : Fin n → E), Function.Injective q ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧
      (∀ v, q v ∈ A) ∧ (∀ x ∈ A, ∃ v, q v = x) ∧
      ∀ v, m ≤ v.val → q v ∉ Finset.univ.image p := by
  classical
  let D := A \ Finset.univ.image p
  let k := D.card
  let e := D.equivFin.symm
  let n := m + k
  let h : m ≤ n := Nat.le_add_right m k
  let q : Fin n → E := Fin.addCases p (fun j : Fin k => (e j).val)
  have hL (v : Fin m) : q (Fin.castAdd k v) = p v := by
    change Fin.addCases p (fun j : Fin k => (e j).val) (Fin.castAdd k v) = p v
    rw [Fin.addCases_left]
  have hR (j : Fin k) : q (Fin.natAdd m j) = (e j).val := by
    change Fin.addCases p (fun j : Fin k => (e j).val) (Fin.natAdd m j) = (e j).val
    rw [Fin.addCases_right]
  have hD (j : Fin k) : (e j).val ∈ D := (e j).property
  refine ⟨n, h, q, ?_, hL, ?_, ?_, ?_⟩
  · intro v w
    refine Fin.addCases (motive := fun v => q v = q w → v = w) ?_ ?_ v
    · intro i
      refine Fin.addCases (motive := fun w => q (Fin.castAdd k i) = q w → _ = w) ?_ ?_ w
      · intro j eq
        rw [hL, hL] at eq
        rw [hp eq]
      · intro j eq
        rw [hL, hR] at eq
        exact (Finset.mem_sdiff.mp (hD j)).2 (eq ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)) |>.elim
    · intro i
      refine Fin.addCases (motive := fun w => q (Fin.natAdd m i) = q w → _ = w) ?_ ?_ w
      · intro j eq
        rw [hR, hL] at eq
        exact (Finset.mem_sdiff.mp (hD i)).2 (eq.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ j)) |>.elim
      · intro j eq
        rw [hR, hR] at eq
        rw [e.injective (Subtype.ext eq)]
  · intro v
    refine Fin.addCases (motive := fun v => q v ∈ A) ?_ ?_ v
    · intro j
      simpa only [hL] using hold j
    · intro j
      rw [hR]
      exact (Finset.mem_sdiff.mp (hD j)).1
  · intro x hx
    by_cases hl : x ∈ Finset.univ.image p
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨_, hL j⟩
    · let y : D := ⟨x, Finset.mem_sdiff.mpr ⟨hx, hl⟩⟩
      exact ⟨Fin.natAdd m (e.symm y), by rw [hR, e.apply_symm_apply]⟩
  · intro v
    refine Fin.addCases (motive := fun v => m ≤ v.val → q v ∉ Finset.univ.image p) ?_ ?_ v
    · intro j hj
      exact (Nat.not_le_of_gt j.isLt hj).elim
    · intro j _
      rw [hR]
      exact (Finset.mem_sdiff.mp (hD j)).2

private def cell {m : ℕ} (p : Fin m → E) (t : Finset (Fin m)) : Set E :=
  convexHull ℝ (p '' (t : Set (Fin m)))

private theorem cell_eq_hull {m : ℕ} (p : Fin m → E) (t : Finset (Fin m)) :
    cell p t = hull (t.image p) := by simp [cell, hull, Finset.coe_image]

private theorem reindex {m : ℕ} (p : Fin m → E) (hp : Function.Injective p)
    (A : Finset E) (hold : ∀ v, p v ∈ A) (S : Finset (Finset E))
    (htri : ∀ s ∈ S, Triangle s) (hverts : S.biUnion id = A)
    (hface : ∀ s ∈ S, ∀ t ∈ S, hull s ∩ hull t ⊆ hull (s ∩ t)) :
    ∃ (n : ℕ) (h : m ≤ n) (U : Finset (Finset (Fin n))) (q : Fin n → E),
      (∀ s ∈ U, s.card = 3) ∧ (∀ v, ∃ s ∈ U, v ∈ s) ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧
      (∀ s ∈ U, AffineIndependent ℝ (fun v : s => q v.val)) ∧
      (∀ s ∈ U, ∀ t ∈ U, cell q s ∩ cell q t ⊆ cell q (s ∩ t)) ∧
      (⋃ s ∈ U, cell q s) = carrier S ∧
      (∀ v, m ≤ v.val → q v ∈ A ∧ q v ∉ Finset.univ.image p) ∧
      ∀ s ∈ S, ∃ t ∈ U, cell q t = hull s := by
  classical
  obtain ⟨n, h, q, hqi, hq, hqa, hqs, hqn⟩ := enumerate p hp A hold
  let f (s : Finset E) := s.preimage q hqi.injOn
  let U := S.image f
  have hfr {s : Finset E} (hs : s ∈ S) : (f s).image q = s := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_preimage.mp hi
    · intro hx
      have hxA : x ∈ A := hverts ▸ Finset.mem_biUnion.mpr ⟨s, hs, hx⟩
      obtain ⟨i, rfl⟩ := hqs x hxA
      exact Finset.mem_image_of_mem q (Finset.mem_preimage.mpr hx)
  have heq {s : Finset E} (hs : s ∈ S) : cell q (f s) = hull s := by
    rw [cell_eq_hull, hfr hs]
  have hi {s t : Finset E} : f s ∩ f t = f (s ∩ t) := by
    ext v
    simp only [f, Finset.mem_inter, Finset.mem_preimage]
  have hui {t : Finset (Fin n)} : t ∈ U ↔ ∃ s ∈ S, f s = t :=
    Finset.mem_image
  refine ⟨n, h, U, q, ?_, ?_, hq, ?_, ?_, ?_, fun v hv => ⟨hqa v, hqn v hv⟩, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := hui.mp ht
    rw [← Finset.card_image_of_injective _ hqi, hfr hs]
    exact (htri s hs).1
  · intro v
    have hv := hqa v
    rw [← hverts] at hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hv
    exact ⟨f s, hui.mpr ⟨s, hs, rfl⟩, Finset.mem_preimage.mpr hvs⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := hui.mp ht
    let e : f s ↪ s :=
      ⟨fun v => ⟨q v.val, Finset.mem_preimage.mp v.property⟩,
        fun _ _ eq => Subtype.ext (hqi (congrArg Subtype.val eq))⟩
    change AffineIndependent ℝ ((fun v : s => (v.val : E)) ∘ e)
    exact (htri s hs).2.comp_embedding e
  · intro t ht u hu
    obtain ⟨s, hs, rfl⟩ := hui.mp ht
    obtain ⟨v, hv, rfl⟩ := hui.mp hu
    rw [heq hs, heq hv, hi, cell_eq_hull]
    refine (hface s hs v hv).trans (hull_subset ?_)
    intro x hx
    have hxA : x ∈ A := hverts ▸ Finset.mem_biUnion.mpr ⟨s, hs, (Finset.mem_inter.mp hx).1⟩
    obtain ⟨j, rfl⟩ := hqs x hxA
    exact Finset.mem_image_of_mem q (Finset.mem_preimage.mpr hx)
  · ext x
    simp only [carrier, mem_iUnion, hui]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
      exact ⟨s, hs, heq hs ▸ hx⟩
    · rintro ⟨s, hs, hx⟩
      exact ⟨f s, ⟨s, hs, rfl⟩, (heq hs).symm ▸ hx⟩
  · exact fun s hs => ⟨f s, hui.mpr ⟨s, hs, rfl⟩, heq hs⟩
private noncomputable def liftWeights {m : ℕ} {t : Finset (Fin m)} (w : t → ℝ)
    (v : Fin m) : ℝ := if h : v ∈ t then w ⟨v, h⟩ else 0

private theorem sum_lift {m : ℕ} {t : Finset (Fin m)} (w : t → ℝ) :
    ∑ v, liftWeights w v = ∑ v : t, w v := by
  calc
    ∑ v, liftWeights w v = ∑ v ∈ t, liftWeights w v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ t)
      intro v _ hv
      simp [liftWeights, hv]
    _ = ∑ v : t, w v := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro v _
      simp [liftWeights, v.property]

private theorem sum_lift_eval {m : ℕ} {t : Finset (Fin m)} (p : Fin m → E) (w : t → ℝ) :
    ∑ v, liftWeights w v • p v = ∑ v : t, w v • p v.val := by
  calc
    ∑ v, liftWeights w v • p v = ∑ v ∈ t, liftWeights w v • p v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ t)
      intro v _ hv
      simp [liftWeights, hv]
    _ = ∑ v : t, w v • p v.val := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro v _
      simp [liftWeights, v.property]

private noncomputable def realizable {m : ℕ} {T : Finset (Finset (Fin m))} {t : Finset (Fin m)}
    (ht : t ∈ T) (w : t → ℝ) (hw : ∀ v, 0 ≤ w v) (hs : ∑ v, w v = 1) :
    GeomReal m T := ⟨liftWeights w, by
  refine ⟨fun v => ?_, (sum_lift w).trans hs, t, ht, fun v hv => ?_⟩
  · by_cases h : v ∈ t
    · simpa [liftWeights, h] using hw ⟨v, h⟩
    · simp [liftWeights, h]
  · by_contra h
    exact hv (by simp [liftWeights, h])⟩

private theorem affineIndependent_old {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E}
    (hinj : Function.Injective (affineMap (T := T) p)) {t : Finset (Fin m)} (ht : t ∈ T) :
    AffineIndependent ℝ (fun v : t => p v.val) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw he
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at he
  let a (v : t) := max (w v) 0
  let b (v : t) := max (-w v) 0
  have ha (v : t) : 0 ≤ a v := le_max_right _ _
  have hb (v : t) : 0 ≤ b v := le_max_right _ _
  have hab (v : t) : a v - b v = w v := by
    dsimp [a, b]
    by_cases h : 0 ≤ w v
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hs : ∑ v, a v = ∑ v, b v := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hw]
    exact Finset.sum_congr rfl (fun v _ => hab v)
  have he' : ∑ v, a v • p v.val = ∑ v, b v • p v.val := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← he]
    exact Finset.sum_congr rfl (fun v _ => by rw [← sub_smul, hab])
  let c : ℝ := ∑ v, a v
  have hc : 0 ≤ c := Finset.sum_nonneg (fun v _ => ha v)
  rcases hc.eq_or_lt with hz | hz
  · have hza : ∑ v, a v = 0 := hz.symm
    have hzb : ∑ v, b v = 0 := hs.symm.trans hza
    intro v
    rw [← hab v,
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp hza v (Finset.mem_univ _),
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hb i)).mp hzb v (Finset.mem_univ _), sub_zero]
  · let a' (v : t) := c⁻¹ * a v
    let b' (v : t) := c⁻¹ * b v
    have hsa : ∑ v, a' v = 1 := by
      rw [show (∑ v, a' v) = c⁻¹ * c by exact (Finset.mul_sum ..).symm, inv_mul_cancel₀ hz.ne']
    have hsb : ∑ v, b' v = 1 := by
      change (∑ v : t, c⁻¹ * b v) = 1
      rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hz.ne']
    let x := realizable ht a' (fun v => mul_nonneg (inv_nonneg.mpr hc) (ha v)) hsa
    let y := realizable ht b' (fun v => mul_nonneg (inv_nonneg.mpr hc) (hb v)) hsb
    have hxy : affineMap p x = affineMap p y := by
      change (∑ v, liftWeights a' v • p v) = ∑ v, liftWeights b' v • p v
      rw [sum_lift_eval, sum_lift_eval]
      simp only [a', b', mul_smul, ← Finset.smul_sum, he']
    intro v
    have h := congrArg (fun z : GeomReal m T => z.val v.val) (hinj hxy)
    change liftWeights a' v.val = liftWeights b' v.val at h
    simp only [liftWeights, v.property, dite_true, a', b'] at h
    rw [← hab v, mul_left_cancel₀ (inv_ne_zero hz.ne') h, sub_self]

private theorem range_image_subtype {m : ℕ} (p : Fin m → E) (t : Finset (Fin m)) :
    range (fun v : t => p v.val) = (t.image p : Set E) := by
  rw [Finset.coe_image]
  change range (p ∘ Subtype.val : t → E) = _
  rw [Set.range_comp, Subtype.range_coe_subtype]
  rfl

private theorem basis_old {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E}
    (hinj : Function.Injective (affineMap (T := T) p)) {t : Finset (Fin m)}
    (ht : t ∈ T) (hc : t.card = 3) :
    ∃ b : AffineBasis t ℝ E, ∀ i, b i = p i.val := by
  have h := affineIndependent_old hinj ht
  refine ⟨⟨_, h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr ?_⟩, fun _ => rfl⟩
  rw [Fintype.card_coe, hc, finrank_euclideanSpace_fin]

private theorem geom_of_interior {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E}
    (hinj : Function.Injective (affineMap (T := T) p)) {t : Finset (Fin m)}
    (ht : t ∈ T) (hc : t.card = 3) {x : E} (hx : x ∈ interior (cell p t)) :
    ∃ y : GeomReal m T, affineMap p y = x ∧ ∀ v, y.val v ≠ 0 ↔ v ∈ t := by
  classical
  obtain ⟨b, hb⟩ := basis_old hinj ht hc
  have hbr : range b = (t.image p : Set E) := by
    simp only [← range_image_subtype, ← hb]
  have hpos : ∀ i, 0 < b.coord i x := by
    rw [cell_eq_hull, hull, ← hbr, b.interior_convexHull] at hx
    exact hx
  let y := realizable ht (fun i => b.coord i x) (fun i => (hpos i).le) (b.sum_coord_apply_eq_one x)
  refine ⟨y, ?_, fun v => ?_⟩
  · change ∑ v, liftWeights (fun i => b.coord i x) v • p v = x
    rw [sum_lift_eval]
    simp_rw [← hb]
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
    exact b.affineCombination_coord_eq_self x
  · by_cases hv : v ∈ t
    · simpa [y, realizable, liftWeights, hv] using (ne_of_gt (hpos ⟨v, hv⟩))
    · simp [y, realizable, liftWeights, hv]

private theorem old_full {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E}
    (hc : ∀ t ∈ T, t.card = 3) (hp : Function.Injective p)
    (hinj : Function.Injective (affineMap (T := T) p)) :
    Full (T.image (fun t => t.image p)) ∧
      ∀ s ∈ T.image (fun t => t.image p), Triangle s := by
  classical
  have htri : ∀ s ∈ T.image (fun t => t.image p), Triangle s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨by rw [Finset.card_image_of_injective _ hp, hc t ht], ?_⟩
    have hi := (affineIndependent_old hinj ht).range
    rwa [range_image_subtype] at hi
  refine ⟨⟨fun _ hs => triangle_interior (htri _ hs), ?_⟩, htri⟩
  intro s hs t ht hst
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
  simp only [← cell_eq_hull]
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨a, ha, hsa⟩ := geom_of_interior hinj hi (hc i hi) hxi
  obtain ⟨b, hb, hsb⟩ := geom_of_interior hinj hj (hc j hj) hxj
  have hab : a = b := hinj (ha.trans hb.symm)
  apply hst
  congr 1
  ext v
  rw [← hsa, ← hsb, hab]
private theorem point_on_level_hull {f : E →ₗ[ℝ] ℝ} {u : ℝ} {s : Finset E}
    (h : ∀ x ∈ s, f x = u) {x : E} (hx : x ∈ hull s) : f x = u := by
  exact (convexHull_min h ((convex_singleton u).linear_preimage f) hx : f x ∈ ({u} : Set ℝ))

private theorem supporting_face (f : E →ₗ[ℝ] ℝ) (u : ℝ) (s : Finset E)
    (hf : ∀ x ∈ s, f x ≤ u) {z : E} (hz : z ∈ hull s) (hzu : f z = u) :
    z ∈ hull (s.filter (fun x => f x = u)) := by
  classical
  obtain ⟨w, hw, hsum, heval⟩ := Finset.mem_convexHull'.mp hz
  have hzsum : ∑ x ∈ s, w x * (u - f x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    have h := congrArg f heval
    simp only [map_sum, map_smul, smul_eq_mul, hzu] at h
    rw [h, sub_self]
  have hz0 (x : E) (hx : x ∈ s) (hxu : f x ≠ u) : w x = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y hy => mul_nonneg (hw y hy) (sub_nonneg.mpr (hf y hy)))).mp hzsum x hx
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hxu.symm)
  refine Finset.mem_convexHull'.mpr ⟨w, fun x hx => hw x (Finset.mem_filter.mp hx).1, ?_, ?_⟩
  · rw [← hsum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x hx hf' =>
      hz0 x hx (fun eq => hf' (Finset.mem_filter.mpr ⟨hx, eq⟩))
  · rw [← heval]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x hx hf' => by
      rw [hz0 x hx (fun eq => hf' (Finset.mem_filter.mpr ⟨hx, eq⟩)), zero_smul]

private theorem planar_level_projection (f : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) (u : ℝ) :
    ∃ g : E →ₗ[ℝ] ℝ, Set.InjOn g {x | f x = u} := by
  let B := PiLp.basisFun 2 ℝ (Fin 2)
  have hform (x : E) : f x = x 0 * f (B 0) + x 1 * f (B 1) := by
    have h := congrArg f (B.sum_repr x)
    simpa only [map_sum, Fin.sum_univ_two, map_add, map_smul, smul_eq_mul, B, PiLp.basisFun_repr]
      using h.symm
  by_cases h0 : f (B 0) = 0
  · have h1 : f (B 1) ≠ 0 := by
      intro h1
      apply hf
      ext x
      simp only [LinearMap.zero_apply, hform x, h0, h1, mul_zero, add_zero]
    refine ⟨PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0, fun x hx y hy hxy => ?_⟩
    change x 0 = y 0 at hxy
    have he : f x = f y := hx.trans hy.symm
    simp only [hform x, hform y, h0, mul_zero, zero_add] at he
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hxy
    · exact mul_right_cancel₀ h1 he
  · refine ⟨PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1, fun x hx y hy hxy => ?_⟩
    change x 1 = y 1 at hxy
    have he : f x = f y := hx.trans hy.symm
    simp only [hform x, hform y, hxy, add_left_inj] at he
    apply PiLp.ext
    intro i
    fin_cases i
    · exact mul_right_cancel₀ h0 he
    · exact hxy

private theorem interval_image (g : E →ₗ[ℝ] ℝ) {s : Finset E} {a b : E}
    (ha : a ∈ s) (hb : b ∈ s) (hmin : ∀ x ∈ s, g a ≤ g x) (hmax : ∀ x ∈ s, g x ≤ g b) :
    g '' hull s = Icc (g a) (g b) := by
  rw [hull, g.image_convexHull]
  refine (convexHull_min ?_ (convex_Icc _ _)).antisymm ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmin x hx, hmax x hx⟩
  · rw [← segment_eq_Icc (hmin _ hb), ← convexHull_pair]
    exact convexHull_mono (pair_subset (mem_image_of_mem g ha) (mem_image_of_mem g hb))

private theorem overlap_level {s t : Finset E} (f g : E →ₗ[ℝ] ℝ) (u : ℝ)
    (hg : Set.InjOn g {x | f x = u})
    (hs : ∀ x ∈ s, f x = u) (ht : ∀ x ∈ t, f x = u)
    (hst : ∀ x ∈ s, x ∈ hull t → x ∈ t)
    (hts : ∀ x ∈ t, x ∈ hull s → x ∈ s) :
    hull s ∩ hull t ⊆ hull (s ∩ t) := by
  classical
  intro z hz
  have hzs := hz.1
  have hzt := hz.2
  have hsne : s.Nonempty := by
    by_contra! h

    simpa [h, hull] using hzs
  have htne : t.Nonempty := by
    by_contra! h

    simpa [h, hull] using hzt
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s g hsne
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s g hsne
  obtain ⟨c, hc, hmin'⟩ := Finset.exists_min_image t g htne
  obtain ⟨d, hd, hmax'⟩ := Finset.exists_max_image t g htne
  have eis := interval_image g ha hb hmin hmax
  have eit := interval_image g hc hd hmin' hmax'
  have his : g z ∈ Icc (g a) (g b) := eis ▸ mem_image_of_mem g hzs
  have hit : g z ∈ Icc (g c) (g d) := eit ▸ mem_image_of_mem g hzt
  have lift_s {x : E} (hf : f x = u) (hi : g x ∈ Icc (g a) (g b)) : x ∈ hull s := by
    rw [← eis] at hi
    obtain ⟨y, hy, hey⟩ := hi
    exact hg (point_on_level_hull hs hy) hf hey ▸ hy
  have lift_t {x : E} (hf : f x = u) (hi : g x ∈ Icc (g c) (g d)) : x ∈ hull t := by
    rw [← eit] at hi
    obtain ⟨y, hy, hey⟩ := hi
    exact hg (point_on_level_hull ht hy) hf hey ▸ hy
  have lower : ∃ x ∈ s ∩ t, g x = max (g a) (g c) := by
    rcases le_total (g a) (g c) with hh | hh
    · exact ⟨c, Finset.mem_inter.mpr ⟨hts c hc (lift_s (ht c hc)
        ⟨hh, hit.1.trans his.2⟩), hc⟩, (max_eq_right hh).symm⟩
    · exact ⟨a, Finset.mem_inter.mpr ⟨ha, hst a ha (lift_t (hs a ha)
        ⟨hh, his.1.trans hit.2⟩)⟩, (max_eq_left hh).symm⟩
  have upper : ∃ x ∈ s ∩ t, g x = min (g b) (g d) := by
    rcases le_total (g b) (g d) with hh | hh
    · exact ⟨b, Finset.mem_inter.mpr ⟨hb, hst b hb (lift_t (hs b hb)
        ⟨hit.1.trans his.2, hh⟩)⟩, (min_eq_left hh).symm⟩
    · exact ⟨d, Finset.mem_inter.mpr ⟨hts d hd (lift_s (ht d hd)
        ⟨his.1.trans hit.2, hh⟩), hd⟩, (min_eq_right hh).symm⟩
  obtain ⟨x, hx, hxl⟩ := lower
  obtain ⟨y, hy, hyu⟩ := upper
  have hgz : g z ∈ Icc (g x) (g y) := by
    rw [hxl, hyu]
    exact ⟨max_le his.1 hit.1, le_min his.2 hit.2⟩
  have himage : g z ∈ g '' hull (s ∩ t) := by
    rw [hull, g.image_convexHull]
    refine convexHull_mono (pair_subset
      (mem_image_of_mem g (show x ∈ (↑(s ∩ t) : Set E) from hx))
      (mem_image_of_mem g (show y ∈ (↑(s ∩ t) : Set E) from hy))) ?_
    rwa [convexHull_pair, segment_eq_Icc (hgz.1.trans hgz.2)]
  obtain ⟨w, hw, hwz⟩ := himage
  exact hg (point_on_level_hull hs (hull_subset Finset.inter_subset_left hw))
    (point_on_level_hull hs hzs) hwz ▸ hw

private theorem glue_planar : H3 := by
  classical
  intro s t hs ht hd hst hts z hz
  have hsint := triangle_interior hs
  have htint := triangle_interior ht
  have hclosed : IsClosed (hull t) := t.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
  have hdisj : Disjoint (interior (hull s)) (hull t) := by
    rw [← hclosed.closure_eq,
      ← (convex_convexHull ℝ (t : Set E)).closure_interior_eq_closure_of_nonempty_interior htint]
    exact hd.closure_right isOpen_interior
  obtain ⟨f, u, hf0, hfs, hft⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_convexHull ℝ _) (convex_convexHull ℝ _) hdisj hsint ⟨z, hz.2⟩
  have hfu : f z = u := (hfs z hz.1).antisymm (hft z hz.2)
  let F := f.toLinearMap
  have hF0 : F ≠ 0 := by
    intro h
    apply hf0
    ext x
    exact congrArg (fun k : E →ₗ[ℝ] ℝ => k x) h
  obtain ⟨g, hg⟩ := planar_level_projection F hF0 u
  let a := s.filter (fun x => F x = u)
  let b := t.filter (fun x => F x = u)
  have hza : z ∈ hull a := supporting_face F u s (fun x hx => hfs x (vertex_in_hull hx)) hz.1 hfu
  have hzb : z ∈ hull b := by
    have h := supporting_face (-F) (-u) t
      (fun x hx => by simpa [F] using neg_le_neg (hft x (vertex_in_hull hx))) hz.2
      (by simpa [F] using congrArg Neg.neg hfu)
    simpa only [b, LinearMap.neg_apply, neg_inj] using h
  have ha : ∀ x ∈ a, F x = u := fun _ hx => (Finset.mem_filter.mp hx).2
  have hb : ∀ x ∈ b, F x = u := fun _ hx => (Finset.mem_filter.mp hx).2
  have hab (x : E) (hx : x ∈ a) (hy : x ∈ hull b) : x ∈ b :=
    Finset.mem_filter.mpr ⟨hst x (Finset.mem_filter.mp hx).1
      (hull_subset (Finset.filter_subset _ _) hy), ha x hx⟩
  have hba (x : E) (hx : x ∈ b) (hy : x ∈ hull a) : x ∈ a :=
    Finset.mem_filter.mpr ⟨hts x (Finset.mem_filter.mp hx).1
      (hull_subset (Finset.filter_subset _ _) hy), hb x hx⟩
  refine hull_subset ?_ (overlap_level F g u hg ha hb hab hba ⟨hza, hzb⟩)
  intro x hx
  obtain ⟨hx', hy'⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx').1, (Finset.mem_filter.mp hy').1⟩
private def feasible {I : Type} (f : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
  ⋂ i, f i ⁻¹' Iic (b i)

private theorem feasible_closed {I : Type} (f : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
    IsClosed (feasible f b) :=
  isClosed_iInter fun i => isClosed_Iic.preimage (f i).continuous_of_finiteDimensional

private theorem ker_vector (f : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ w : E, w ≠ 0 ∧ LinearMap.ker f = ℝ ∙ w := by
  have rk := f.finrank_range_add_finrank_ker
  rw [Module.Dual.range_eq_top_of_ne_zero hf, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at rk
  have hk : Module.finrank ℝ (LinearMap.ker f) = 1 := by omega
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (by rw [hk]))
  exact ⟨w, hne, eq_span_singleton_of_mem_of_finrank_eq_one hk hw hne⟩

private theorem extreme_no_tangent {I : Type} [Finite I] (f : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x : E} (hx : x ∈ (feasible f b).extremePoints ℝ) (w : E) (hw : w ≠ 0) :
    ∃ i, f i x = b i ∧ f i w ≠ 0 := by
  classical
  have hxF : ∀ i, f i x ≤ b i := mem_iInter.mp (extremePoints_subset hx)
  by_contra! h
  let C (i : I) : Set ℝ := {t | f i (x + t • w) ≤ b i}
  have hC (i : I) : C i ∈ 𝓝 0 := by
    by_cases hxi : f i x = b i
    · have hz : f i w = 0 := h i hxi
      have hu : C i = univ := by
        ext t
        simp [C, hxi, hz]
      rw [hu]
      exact Filter.univ_mem
    · have hcont : Continuous fun t : ℝ => f i (x + t • w) :=
        (f i).continuous_of_finiteDimensional.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hxlt : (0 : ℝ) ∈ (fun t : ℝ => f i (x + t • w)) ⁻¹' Iio (b i) := by
        simpa using (hxF i).lt_of_ne hxi
      apply Filter.mem_of_superset ((isOpen_Iio.preimage hcont).mem_nhds hxlt)
      exact fun t ht => (show f i (x + t • w) < b i from ht).le
  have hN : (⋂ i, C i) ∈ 𝓝 (0 : ℝ) := Filter.iInter_mem.mpr hC
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hN
  let t := e / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : t < e := by dsimp [t]; linarith
  have htp : t ∈ ⋂ i, C i := hball (by simpa [Real.dist_eq, abs_of_pos ht] using ht')
  have htm : -t ∈ ⋂ i, C i := hball (by simpa [Real.dist_eq, abs_neg, abs_of_pos ht] using ht')
  have hplus : x + t • w ∈ feasible f b := mem_iInter.mpr (fun i => (mem_iInter.mp htp i : t ∈ C i))
  have hminus : x + (-t) • w ∈ feasible f b := mem_iInter.mpr (fun i => (mem_iInter.mp htm i : -t ∈ C i))
  have hseg : x ∈ segment ℝ (x + t • w) (x + (-t) • w) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [smul_add, smul_smul, ← sub_eq_add_neg, neg_smul]
    module
  obtain hp | hm := (mem_extremePoints_iff_forall_segment.mp hx).2 _ hplus _ hminus hseg
  · have hzero : t • w = 0 := add_left_cancel (hp.trans (add_zero x).symm)
    exact (smul_ne_zero ht.ne' hw) hzero
  · have hzero : (-t) • w = 0 := add_left_cancel (hm.trans (add_zero x).symm)
    exact (smul_ne_zero (neg_ne_zero.mpr ht.ne') hw) hzero

private theorem feasible_polygon {I : Type} [Finite I] (f : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hf : ∀ i, f i ≠ 0) (hc : IsCompact (feasible f b)) :
    ∃ s : Finset E, hull s = feasible f b := by
  classical
  let L (ij : I × I) : Set E := {x | f ij.1 x = b ij.1 ∧ f ij.2 x = b ij.2}
  let K (ij : I × I) := if (L ij).Subsingleton then L ij else ∅
  have hfin (ij : I × I) : (K ij).Finite := by
    by_cases h : (L ij).Subsingleton
    · simpa [K, h] using h.finite
    · simp [K, h]
  have hfinite : ((feasible f b).extremePoints ℝ).Finite := by
    apply (Set.finite_iUnion hfin).subset
    intro x hx
    obtain ⟨i, hi, _⟩ := extreme_no_tangent f b hx (EuclideanSpace.single 0 1)
      (by simp)
    obtain ⟨w, hw, hker⟩ := ker_vector (f i) (hf i)
    obtain ⟨j, hj, hjw⟩ := extreme_no_tangent f b hx w hw
    have hsub : (L (i, j)).Subsingleton := by
      intro y hy z hz
      have hk : y - z ∈ LinearMap.ker (f i) := by
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr (hy.1.trans hz.1.symm)
      rw [hker, Submodule.mem_span_singleton] at hk
      obtain ⟨a, ha⟩ := hk
      have hao : a * f j w = 0 := by
        have he := congrArg (f j) ha
        simpa [map_sub, hy.2, hz.2] using he
      have haz : a = 0 := (mul_eq_zero.mp hao).resolve_right hjw
      rw [haz, zero_smul] at ha
      exact sub_eq_zero.mp ha.symm
    exact mem_iUnion.mpr ⟨(i, j), by simpa only [K, if_pos hsub, L, mem_ofPred_eq] using And.intro hi hj⟩
  let s := hfinite.toFinset
  have hsv : (s : Set E) = (feasible f b).extremePoints ℝ := hfinite.coe_toFinset
  have hcv : Convex ℝ (feasible f b) := convex_iInter fun i => convex_Iic _ |>.linear_preimage (f i)
  refine ⟨s, ?_⟩
  have he := closure_convexHull_extremePoints hc hcv
  rw [← hsv, (s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at he
  exact he
private theorem open_linear (f : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) : IsOpenMap f := by
  let F : E →L[ℝ] ℝ := ⟨f, f.continuous_of_finiteDimensional⟩
  apply F.isOpenMap_of_ne_zero
  intro h
  exact hf (congrArg ContinuousLinearMap.toLinearMap h)

private theorem level_dense (f : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) (b : ℝ) :
    Dense (f ⁻¹' ({b}ᶜ : Set ℝ)) :=
  (dense_compl_singleton b).preimage (open_linear f hf)

private theorem strict_interior {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {b : ℝ} {x : E}
    (hx : x ∈ interior (f ⁻¹' Iic b)) : f x < b := by
  rw [← (open_linear f hf).preimage_interior_eq_interior_preimage f.continuous_of_finiteDimensional,
    interior_Iic] at hx
  exact hx

private theorem arrangement {J I : Type} [Finite J] [Finite I]
    (d : J → E →ₗ[ℝ] ℝ) (c : J → ℝ) (hd : ∀ j, d j ≠ 0)
    (hcompact : IsCompact (feasible d c)) (hint : (interior (feasible d c)).Nonempty)
    (f : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (hf : ∀ i, f i ≠ 0) :
    ∃ Q : Finset (Finset E), Full Q ∧ carrier Q = feasible d c ∧
      ∀ s ∈ Q, ∀ i, (hull s ⊆ f i ⁻¹' Iic (b i)) ∨ (hull s ⊆ f i ⁻¹' Ici (b i)) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let g (e : I → Bool) : J ⊕ I → E →ₗ[ℝ] ℝ :=
    Sum.elim d (fun i => if e i then f i else -f i)
  let h (e : I → Bool) : J ⊕ I → ℝ := Sum.elim c (fun i => if e i then b i else -b i)
  let X (e : I → Bool) := feasible (g e) (h e)
  have hX (e : I → Bool) {x : E} :
      x ∈ X e ↔ x ∈ feasible d c ∧ ∀ i, if e i then f i x ≤ b i else b i ≤ f i x := by
    simp only [X, feasible, mem_iInter, mem_preimage, mem_Iic, Sum.forall, g, h, Sum.elim_inl, Sum.elim_inr]
    apply and_congr_right'
    apply forall_congr'
    intro i
    cases he : e i <;> simp [g, h, he]
  have hXC (e : I → Bool) : IsCompact (X e) :=
    hcompact.of_isClosed_subset (feasible_closed (g e) (h e)) fun _ hx => ((hX e).mp hx).1
  have hG (e : I → Bool) (j : J ⊕ I) : g e j ≠ 0 := by
    cases j with
    | inl j => exact hd j
    | inr i => cases he : e i <;> simpa [g, he] using hf i
  choose V hV using fun e => feasible_polygon (g e) (h e) (hG e) (hXC e)
  let D := (Finset.univ : Finset (I → Bool)).filter (fun e => (interior (X e)).Nonempty)
  let Q := D.image V
  have hm (s : Finset E) : s ∈ Q ↔ ∃ e, (interior (X e)).Nonempty ∧ V e = s := by
    simp [Q, D]
  have sides (e : I → Bool) (i : I) : if e i then X e ⊆ f i ⁻¹' Iic (b i)
      else X e ⊆ (-f i) ⁻¹' Iic (-b i) := by
    cases he : e i <;> simp only [he, Bool.false_eq_true, if_false, if_true]
    · intro x hx
      have hh := ((hX e).mp hx).2 i
      simpa [he] using hh
    · intro x hx
      have hh := ((hX e).mp hx).2 i
      simpa [he] using hh
  refine ⟨Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨e, he, rfl⟩ := (hm s).mp hs
    simpa only [hV] using he
  · intro s hs t ht hst
    obtain ⟨e, _, rfl⟩ := (hm s).mp hs
    obtain ⟨a, _, rfl⟩ := (hm t).mp ht
    have hne : e ≠ a := fun ha => hst (congrArg V ha)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [hV, hV, Set.disjoint_left]
    intro x hx hy
    cases e_i : e i <;> cases a_i : a i
    · exact hi (e_i.trans a_i.symm)
    · have h1 := sides e i
      have h2 := sides a i
      simp only [e_i, Bool.false_eq_true, if_false] at h1
      simp only [a_i, if_pos rfl] at h2
      have h3 := strict_interior (neg_ne_zero.mpr (hf i)) (interior_mono h1 hx)
      have h4 := strict_interior (hf i) (interior_mono h2 hy)
      simp only [LinearMap.neg_apply] at h3
      linarith
    · have h1 := sides e i
      have h2 := sides a i
      simp only [e_i, if_pos rfl] at h1
      simp only [a_i, Bool.false_eq_true, if_false] at h2
      have h3 := strict_interior (hf i) (interior_mono h1 hx)
      have h4 := strict_interior (neg_ne_zero.mpr (hf i)) (interior_mono h2 hy)
      simp only [LinearMap.neg_apply] at h4
      linarith
    · exact hi (e_i.trans a_i.symm)
  · have hclosed : IsClosed (carrier Q) := isClosed_biUnion_finset
      fun s _ => s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
    let U := ⋂ i, f i ⁻¹' ({b i}ᶜ : Set ℝ)
    have hU : Dense U := dense_iInter_of_isOpen
      (fun i => isClosed_singleton.isOpen_compl.preimage (f i).continuous_of_finiteDimensional)
      (fun i => level_dense (f i) (hf i) (b i))
    have hSub : U ∩ interior (feasible d c) ⊆ carrier Q := by
      intro x hx
      let e (i : I) : Bool := decide (f i x ≤ b i)
      have hl (i : I) : g e (.inr i) x < h e (.inr i) := by
        have hne : f i x ≠ b i := mem_iInter.mp hx.1 i
        by_cases hi : f i x ≤ b i
        · simpa [e, g, h, hi] using hi.lt_of_ne hne
        · simpa [e, g, h, hi] using lt_of_not_ge hi
      let W := interior (feasible d c) ∩ ⋂ i : I, (g e (.inr i)) ⁻¹' Iio (h e (.inr i))
      have hW : IsOpen W := isOpen_interior.inter (isOpen_iInter_of_finite fun i =>
        isOpen_Iio.preimage (g e (.inr i)).continuous_of_finiteDimensional)
      have hWx : x ∈ W := ⟨hx.2, mem_iInter.mpr hl⟩
      have hWX : W ⊆ X e := by
        rintro y ⟨hy, hs⟩
        apply mem_iInter.mpr
        intro j
        cases j with
        | inl j => exact mem_iInter.mp (interior_subset hy) j
        | inr i => exact (show g e (.inr i) y < h e (.inr i) from mem_iInter.mp hs i).le
      have hx' : x ∈ interior (X e) := interior_maximal hWX hW hWx
      exact mem_iUnion₂.mpr
        ⟨V e, (hm _).mpr ⟨e, ⟨x, hx'⟩, rfl⟩, (hV e).symm ▸ interior_subset hx'⟩
    have hcv : Convex ℝ (feasible d c) := convex_iInter fun j => (convex_Iic _).linear_preimage (d j)
    have hclosure : closure (interior (feasible d c)) = feasible d c :=
      (hcv.closure_interior_eq_closure_of_nonempty_interior hint).trans hcompact.isClosed.closure_eq
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨e, _, rfl⟩ := (hm s).mp hs
      exact ((hX e).mp (show x ∈ X e by simpa only [hV] using hxs)).1
    · rw [← hclosure]
      apply closure_minimal _ hclosed
      exact (hU.open_subset_closure_inter isOpen_interior).trans (closure_minimal (fun _ hx => hSub ⟨hx.2, hx.1⟩) hclosed)
  · intro s hs i
    obtain ⟨e, _, rfl⟩ := (hm s).mp hs
    rw [hV]
    have h' := sides e i
    cases he : e i
    · right
      simp only [he, Bool.false_eq_true, if_false] at h'
      intro x hx
      have hh : -f i x ≤ -b i := h' hx
      exact neg_le_neg_iff.mp hh
    · left
      simpa [he] using h'
private noncomputable def axis (i : Fin 2) : E →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ => ℝ) i

private theorem axis_ne (i : Fin 2) : axis i ≠ 0 := by
  intro h
  have hc := congrArg (fun q : E →ₗ[ℝ] ℝ => q (EuclideanSpace.single i 1)) h
  simp [axis, PiLp.projₗ] at hc

private noncomputable def boxNormals : Fin 4 → E →ₗ[ℝ] ℝ :=
  ![-axis 0, axis 0, -axis 1, axis 1]

private def boxBounds (l r b u : ℝ) : Fin 4 → ℝ := ![-l, r, -b, u]

private theorem normals_ne (i : Fin 4) : boxNormals i ≠ 0 := by
  fin_cases i <;> simp [boxNormals, axis_ne]

private theorem box_feasible (l r b u : ℝ) :
    feasible boxNormals (boxBounds l r b u) = rect l r b u := by
  ext x
  simp [feasible, Fin.forall_fin_succ, boxNormals, boxBounds, axis, PiLp.projₗ, rect, and_assoc]

private theorem rect_compact (l r b u : ℝ) : IsCompact (rect l r b u) := by
  let K : Fin 2 → Set ℝ := ![Icc l r, Icc b u]
  have hc : IsCompact (univ.pi K) := isCompact_univ_pi fun i => by
    fin_cases i <;> simp [K, isCompact_Icc]
  have hi := hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  convert hi using 1
  ext z
  simp only [mem_image, mem_univ_pi, rect, mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun i => z i, ?_, rfl⟩
    intro i
    fin_cases i
    · exact ha
    · exact hb
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw 0, hw 1⟩

private theorem rect_interior {l r b u : ℝ} (hlr : l < r) (hbu : b < u) :
    (interior (rect l r b u)).Nonempty := by
  let z : E := WithLp.toLp 2 ![(l + r) / 2, (b + u) / 2]
  let W := (axis 0 ⁻¹' Ioo l r) ∩ (axis 1 ⁻¹' Ioo b u)
  have hW : IsOpen W :=
    (isOpen_Ioo.preimage (axis 0).continuous_of_finiteDimensional).inter
      (isOpen_Ioo.preimage (axis 1).continuous_of_finiteDimensional)
  have hsub : W ⊆ rect l r b u := by
    rintro y ⟨hy, hz⟩
    exact ⟨⟨hy.1.le, hy.2.le⟩, ⟨hz.1.le, hz.2.le⟩⟩
  refine ⟨z, interior_maximal hsub hW ?_⟩
  change ((l < (l + r) / 2 ∧ (l + r) / 2 < r) ∧
    (b < (b + u) / 2 ∧ (b + u) / 2 < u))
  constructor <;> constructor <;> linarith

private theorem affine_coord_eq {s : Finset E} (B : AffineBasis s ℝ E) (i : s) (x : E) :
    B.coord i x = (B.coord i).linear x + B.coord i 0 := by
  simpa using (B.coord i).map_vadd 0 x

private theorem nonzero_coord {s : Finset E} (B : AffineBasis s ℝ E) [Nontrivial s] (i : s) :
    (B.coord i).linear ≠ 0 := by
  classical
  intro h
  obtain ⟨j, hij⟩ := exists_ne i
  have hi := affine_coord_eq B i (B i)
  have hj := affine_coord_eq B i (B j)
  rw [h, LinearMap.zero_apply, zero_add] at hi hj
  simp [hij.symm] at hi hj
  linarith

private theorem partition_box : H1 := by
  classical
  intro P l r b u hfull hP hlr hbu
  let basis (t : P) : AffineBasis t.val ℝ E := ⟨fun i => i.val, (hP t.val t.property).2,
    (hP t.val t.property).2.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      rw [Fintype.card_coe, (hP t.val t.property).1, finrank_euclideanSpace_fin])⟩
  let I := Σ t : P, (t.val : Type)
  let f (i : I) : E →ₗ[ℝ] ℝ := -((basis i.1).coord i.2).linear
  let c (i : I) : ℝ := (basis i.1).coord i.2 0
  have hf (i : I) : f i ≠ 0 := by
    letI : Nontrivial (i.1.val : Type) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_coe, (hP i.1.val i.1.property).1]; decide)
    exact neg_ne_zero.mpr (nonzero_coord (basis i.1) i.2)
  have htri (t : P) (x : E) : x ∈ hull t.val ↔ ∀ j : t.val, f ⟨t, j⟩ x ≤ c ⟨t, j⟩ := by
    let B := basis t
    have hbr : range B = (t.val : Set E) := Subtype.range_coe_subtype
    rw [hull, ← hbr, B.convexHull_eq_nonneg_coord]
    change (∀ j, 0 ≤ B.coord j x) ↔ _
    refine forall_congr' fun j => ?_
    rw [affine_coord_eq B j]
    change 0 ≤ (B.coord j).linear x + B.coord j 0 ↔
      - (B.coord j).linear x ≤ B.coord j 0
    constructor <;> intro hh <;> linarith
  obtain ⟨R, hR, hcov, hsides⟩ := arrangement boxNormals (boxBounds l r b u) normals_ne
    (by rw [box_feasible]; exact rect_compact _ _ _ _)
    (by rw [box_feasible]; exact rect_interior hlr hbu) f c hf
  rw [box_feasible] at hcov
  let D := R.filter (fun s => ∀ t ∈ P, ¬ hull s ⊆ hull t)
  let Q := P ∪ D
  have hDS {s : Finset E} (hs : s ∈ D) : s ∈ R ∧ ∀ t ∈ P, ¬ hull s ⊆ hull t :=
    Finset.mem_filter.mp hs
  have hcross (s : Finset E) (hs : s ∈ D) (t : Finset E) (ht : t ∈ P) :
      Disjoint (interior (hull s)) (interior (hull t)) := by
    let p : P := ⟨t, ht⟩
    obtain ⟨x, hxs, hxt⟩ := Set.not_subset.mp ((hDS hs).2 t ht)
    have hh : ¬ ∀ j : t, f ⟨p, j⟩ x ≤ c ⟨p, j⟩ := fun h => hxt ((htri p x).2 h)
    obtain ⟨j, hj⟩ := not_forall.mp hh
    rcases hsides s (hDS hs).1 ⟨p, j⟩ with h | h
    · exact (hj (h hxs)).elim
    · rw [Set.disjoint_left]
      intro y hys hyt
      have hyt' : y ∈ interior (f ⟨p, j⟩ ⁻¹' Iic (c ⟨p, j⟩)) :=
        interior_mono (fun z hz => (htri p z).mp hz j) hyt
      exact (not_lt_of_ge (h (interior_subset hys))) (strict_interior (hf _) hyt')
  have hmem (s : Finset E) : s ∈ Q ↔ s ∈ P ∨ s ∈ D := Finset.mem_union
  refine ⟨Q, Finset.subset_union_left, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    rcases (hmem s).mp hs with hp | hd
    · exact hfull.1 s hp
    · exact hR.1 s (hDS hd).1
  · intro s hs t ht he
    rcases (hmem s).mp hs with hsp | hsd <;> rcases (hmem t).mp ht with htp | htd
    · exact hfull.2 s hsp t htp he
    · exact (hcross t htd s hsp).symm
    · exact hcross s hsd t htp
    · exact hR.2 s (hDS hsd).1 t (hDS htd).1 he
  · ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      rcases (hmem s).mp hs with hp | hd
      · exact Or.inl (mem_iUnion₂.mpr ⟨s, hp, hxs⟩)
      · exact Or.inr (hcov ▸ mem_iUnion₂.mpr ⟨s, (hDS hd).1, hxs⟩)
    · intro hx
      rcases hx with hp | hb'
      · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hp
        exact mem_iUnion₂.mpr ⟨s, (hmem s).mpr (Or.inl hs), hxs⟩
      · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hcov.symm ▸ hb')
        by_cases hd : s ∈ D
        · exact mem_iUnion₂.mpr ⟨s, (hmem s).mpr (Or.inr hd), hxs⟩
        · have he : ¬ ∀ t ∈ P, ¬ hull s ⊆ hull t := fun h => hd (Finset.mem_filter.mpr ⟨hs, h⟩)
          push Not at he
          obtain ⟨t, ht, hst⟩ := he
          exact mem_iUnion₂.mpr ⟨t, (hmem t).mpr (Or.inl ht), hst hxs⟩
  · intro s hs x hx
    rcases (hmem s).mp hs with hp | hd
    · exact Or.inl ⟨s, hp, hx⟩
    · exact Or.inr (hcov ▸ mem_iUnion₂.mpr ⟨s, (hDS hd).1, vertex_in_hull hx⟩)
private noncomputable def weighted {ι : Type} [Fintype ι] (p : ι → E) :
    (ι → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj i).smulRight (p i)

private theorem weighted_apply {ι : Type} [Fintype ι] (p : ι → E) (w : ι → ℝ) :
    weighted p w = ∑ i, w i • p i := by simp [weighted, LinearMap.sum_apply]

private noncomputable def price {ι : Type} [Fintype ι] (h : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, h i • LinearMap.proj i

private theorem price_apply {ι : Type} [Fintype ι] (h w : ι → ℝ) :
    price h w = ∑ i, w i * h i := by
  simp [price, LinearMap.sum_apply, mul_comm]

private theorem price_swap {ι : Type} [Fintype ι] (h w : ι → ℝ) :
    price h w = price w h := by
  simp only [price_apply, mul_comm]

private def relationOn {ι : Type} [Fintype ι] (p : ι → E) (s : Finset ι) (w : ι → ℝ) : Prop :=
  (∀ i, w i ≠ 0 → i ∈ s) ∧ (∑ i, w i = 0) ∧ weighted p w = 0 ∧ w ≠ 0

private theorem dependence_relation {ι : Type} [Fintype ι] {p : ι → E} (s : Finset ι)
    (h : ¬ AffineIndependent ℝ (fun i : s => p i.val)) :
    ∃ w, relationOn p s w := by
  classical
  rw [affineIndependent_iff_of_fintype] at h
  push Not at h
  obtain ⟨v, hsv, hev, i, hi⟩ := h
  rw [Finset.weightedVSub_eq_linear_combination _ hsv] at hev
  let w (j : ι) := if h : j ∈ s then v ⟨j, h⟩ else 0
  have hw0 (j : ι) (hj : j ∉ s) : w j = 0 := by simp [w, hj]
  have h1 : ∑ j, w j = ∑ j : s, v j := by
    calc
      ∑ j, w j = ∑ j ∈ s, w j := (Finset.sum_subset (Finset.subset_univ s) (fun j _ => hw0 j)).symm
      _ = ∑ j : s, v j := by
        rw [← Finset.sum_attach]
        exact Finset.sum_congr rfl (fun j _ => by simp [w, j.property])
  have h2 : ∑ j, w j • p j = ∑ j : s, v j • p j.val := by
    calc
      ∑ j, w j • p j = ∑ j ∈ s, w j • p j := by
        symm
        exact Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by rw [hw0 j hj, zero_smul])
      _ = ∑ j : s, v j • p j.val := by
        rw [← Finset.sum_attach]
        exact Finset.sum_congr rfl (fun j _ => by simp [w, j.property])
  refine ⟨w, fun j hj => by_contra fun h => hj (hw0 j h), h1.trans hsv, ?_, ?_⟩
  · rw [weighted_apply, h2, hev]
  · intro hh
    apply hi
    have hh' := congrFun hh i.val
    simpa [w, i.property] using hh'

private theorem price_ne_zero {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : w ≠ 0) :
    price w ≠ 0 := by
  classical
  intro h
  apply hw
  ext i
  have hi := congrArg (fun f : (ι → ℝ) →ₗ[ℝ] ℝ => f (Pi.single i 1)) h
  simpa [price_apply, Pi.single_apply, ite_mul, eq_comm] using hi

private theorem generic_heights {ι : Type} [Fintype ι] (p : ι → E)
    (hp : Function.Injective p) :
    ∃ h : ι → ℝ,
      (∀ i j, i ≠ j → h j > h i + 2 * inner ℝ (p i) (p j - p i)) ∧
      ∀ s : Finset ι, ¬ AffineIndependent ℝ (fun i : s => p i.val) →
        ∃ w, relationOn p s w ∧ price h w ≠ 0 := by
  classical
  let J := {s : Finset ι // ¬ AffineIndependent ℝ (fun i : s => p i.val)}
  choose w hw using fun s : J => dependence_relation s.val s.property
  let C (s : J) := price (w s) ⁻¹' ({0}ᶜ : Set ℝ)
  have hC (s : J) : IsOpen (C s) := isOpen_compl_singleton.preimage
    (price (w s)).continuous_of_finiteDimensional
  have hD (s : J) : Dense (C s) := by
    let F : (ι → ℝ) →L[ℝ] ℝ :=
      ⟨price (w s), (price (w s)).continuous_of_finiteDimensional⟩
    have hF : F ≠ 0 := fun h =>
      price_ne_zero (hw s).2.2.2 (congrArg ContinuousLinearMap.toLinearMap h)
    exact (dense_compl_singleton (0 : ℝ)).preimage (F.isOpenMap_of_ne_zero hF)
  let W := ⋂ i, ⋂ j : {j : ι // i ≠ j}, {h : ι → ℝ |
    h j.val > h i + 2 * inner ℝ (p i) (p j.val - p i)}
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply i).add continuous_const) (continuous_apply j.val)
  have hWn : W.Nonempty := by
    refine ⟨fun i => ‖p i‖ ^ 2, mem_iInter.mpr fun i => mem_iInter.mpr fun j => ?_⟩
    have hne : p j.val - p i ≠ 0 := sub_ne_zero.mpr (fun h => j.property (hp h.symm))
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hd := norm_sub_sq_real (p j.val) (p i)
    rw [real_inner_comm (p i) (p j.val)] at hd
    change ‖p i‖ ^ 2 + 2 * (inner ℝ (p i) (p j.val - p i)) < ‖p j.val‖ ^ 2
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨h, hhW, hhC⟩ := (dense_iInter_of_isOpen hC hD).inter_open_nonempty W hW hWn
  refine ⟨h, fun i j hij => mem_iInter.mp (mem_iInter.mp hhW i) ⟨j, hij⟩, ?_⟩
  intro s hs
  let j : J := ⟨s, hs⟩
  refine ⟨w j, hw j, ?_⟩
  rw [price_swap]
  exact mem_iInter.mp hhC j
private def Opt {ι : Type} [Fintype ι] (p : ι → E) (h w : ι → ℝ) : Prop :=
  w ∈ stdSimplex ℝ ι ∧
  ∀ v ∈ stdSimplex ℝ ι, weighted p v = weighted p w → price h w ≤ price h v

private theorem exists_opt {ι : Type} [Fintype ι] (p : ι → E) (h w : ι → ℝ)
    (hw : w ∈ stdSimplex ℝ ι) :
    ∃ v, Opt p h v ∧ weighted p v = weighted p w := by
  let F := stdSimplex ℝ ι ∩ weighted p ⁻¹' {weighted p w}
  have hF : IsCompact F := (isCompact_stdSimplex ℝ ι).inter_right
    (isClosed_singleton.preimage (weighted p).continuous_of_finiteDimensional)
  obtain ⟨v, hv, hmin⟩ := hF.exists_isMinOn ⟨w, hw, rfl⟩
    (price h).continuous_of_finiteDimensional.continuousOn
  refine ⟨v, ⟨hv.1, fun z hz he => hmin (show z ∈ F from ⟨hz, he.trans hv.2⟩)⟩, hv.2⟩

private theorem small_perturb {ι : Type} [Finite ι] (w d : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, w i = 0 → 0 ≤ d i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 ≤ w i + e * d i := by
  let U (i : ι) := {e : ℝ | 0 ≤ w i + e * d i}
  have hU (i : ι) : U i ∈ 𝓝[>] (0 : ℝ) := by
    by_cases h : w i = 0
    · apply Filter.mem_of_superset self_mem_nhdsWithin
      intro e he
      change 0 ≤ w i + e * d i
      rw [h, zero_add]
      exact mul_nonneg (show 0 < e from he).le (hd i h)
    · have hcont : Continuous (fun e : ℝ => w i + e * d i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have ho : IsOpen ((fun e : ℝ => w i + e * d i) ⁻¹' Ioi 0) :=
        isOpen_Ioi.preimage hcont
      have hz : (0 : ℝ) ∈ (fun e : ℝ => w i + e * d i) ⁻¹' Ioi 0 := by
        simpa using lt_of_le_of_ne (hw i) (fun he => h he.symm)
      exact nhdsWithin_le_nhds (Filter.mem_of_superset (ho.mem_nhds hz) fun e he =>
        (show 0 < w i + e * d i from he).le)
  obtain ⟨e, he, he'⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Filter.iInter_mem.mpr hU) self_mem_nhdsWithin)
  exact ⟨e, he', mem_iInter.mp he⟩

private theorem opt_direction {ι : Type} [Fintype ι] {p : ι → E} {h w : ι → ℝ}
    (ho : Opt p h w) (d : ι → ℝ) (hs : ∑ i, d i = 0) (he : weighted p d = 0)
    (hd : ∀ i, w i = 0 → 0 ≤ d i) : 0 ≤ price h d := by
  obtain ⟨e, hepos, hwe⟩ := small_perturb w d ho.1.1 hd
  let v := w + e • d
  have hv : v ∈ stdSimplex ℝ ι := by
    refine ⟨hwe, ?_⟩
    change (∑ i, (w i + e * d i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, add_zero]
    exact ho.1.2
  have hve : weighted p v = weighted p w := by simp [v, he]
  have hp := ho.2 v hv hve
  change price h w ≤ price h (w + e • d) at hp
  rw [map_add, map_smul, smul_eq_mul, le_add_iff_nonneg_right] at hp
  exact nonneg_of_mul_nonneg_right hp hepos

private noncomputable def support {ι : Type} [Fintype ι] (w : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter (fun i => w i ≠ 0)

private theorem mem_support {ι : Type} [Fintype ι] {w : ι → ℝ} {i : ι} :
    i ∈ support w ↔ w i ≠ 0 := by classical simp [support]

private theorem opt_independent {ι : Type} [Fintype ι] {p : ι → E} {h w : ι → ℝ}
    (hg : ∀ s : Finset ι, ¬ AffineIndependent ℝ (fun i : s => p i.val) →
        ∃ d, relationOn p s d ∧ price h d ≠ 0) (ho : Opt p h w) :
    AffineIndependent ℝ (fun i : support w => p i.val) := by
  by_contra hdep
  obtain ⟨d, hd, hne⟩ := hg (support w) hdep
  have hz (i : ι) (hi : w i = 0) : d i = 0 := by
    by_contra hn
    exact (mem_support.mp (hd.1 i hn)) hi
  have hp := opt_direction ho d hd.2.1 hd.2.2.1 (fun i hi => (hz i hi).ge)
  have hq := opt_direction ho (-d) (by simpa [Finset.sum_neg_distrib] using congrArg Neg.neg hd.2.1)
    (by simp [hd.2.2.1]) (fun i hi => by simp [Pi.neg_apply, hz i hi])
  rw [map_neg] at hq
  exact hne (by linarith)

private theorem opt_of_support {ι : Type} [Fintype ι] {p : ι → E} {h w v : ι → ℝ}
    (ho : Opt p h w) (hv : v ∈ stdSimplex ℝ ι)
    (hs : support v ⊆ support w) : Opt p h v := by
  refine ⟨hv, ?_⟩
  intro x hx hxe
  let d := x - v
  have hd : ∑ i, d i = 0 := by
    change ∑ i, (x i - v i) = 0
    rw [Finset.sum_sub_distrib, hx.2, hv.2, sub_self]
  have he : weighted p d = 0 := by simp [d, hxe]
  have hz (i : ι) (hi : w i = 0) : 0 ≤ d i := by
    have hvz : v i = 0 := by
      by_contra hn
      exact (mem_support.mp (hs (mem_support.mpr hn))) hi
    change 0 ≤ x i - v i
    simpa [hvz] using hx.1 i
  have hh := opt_direction ho d hd he hz
  simpa only [d, map_sub, sub_nonneg] using hh

private theorem opt_unique {ι : Type} [Fintype ι] {p : ι → E} {h w v : ι → ℝ}
    (hg : ∀ s : Finset ι, ¬ AffineIndependent ℝ (fun i : s => p i.val) →
        ∃ d, relationOn p s d ∧ price h d ≠ 0)
    (hw : Opt p h w) (hv : Opt p h v) (he : weighted p w = weighted p v) : w = v := by
  classical
  let a := (1 / 2 : ℝ) • (w + v)
  have ha : a ∈ stdSimplex ℝ ι := by
    exact ⟨fun i => mul_nonneg (by norm_num) (add_nonneg (hw.1.1 i) (hv.1.1 i)), by
      change (∑ i, (1 / 2 : ℝ) * (w i + v i)) = 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hw.1.2, hv.1.2]
      norm_num⟩
  have hae : weighted p a = weighted p w := by
    simp only [a, map_smul, map_add, ← he, ← two_smul ℝ, smul_smul]
    norm_num
  have hp : price h w = price h v := (hw.2 v hv.1 he.symm).antisymm (hv.2 w hw.1 he)
  have hap : price h a = price h w := by simp [a, ← hp]; ring
  have hao : Opt p h a := ⟨ha, fun x hx hxe => hap.symm ▸ hw.2 x hx (hxe.trans hae)⟩
  have hind := opt_independent hg hao
  let s := support a
  have hz (i : ι) (hi : i ∉ s) : w i = 0 ∧ v i = 0 := by
    have heq : a i = 0 := by_contra (fun hn => hi (mem_support.mpr hn))
    change (1 / 2 : ℝ) * (w i + v i) = 0 at heq
    have heq' : w i + v i = 0 := (mul_eq_zero.mp heq).resolve_left (by norm_num)
    exact ⟨by linarith [hw.1.1 i, hv.1.1 i], by linarith [hw.1.1 i, hv.1.1 i]⟩
  have hs1 : ∑ i : s, w i.val = ∑ i : s, v i.val := by
    rw [Finset.sum_coe_sort, Finset.sum_coe_sort,
      Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => (hz i hi).1),
      Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => (hz i hi).2), hw.1.2, hv.1.2]
  have hs2 : ∑ i : s, w i.val • p i.val = ∑ i : s, v i.val • p i.val := by
    rw [Finset.sum_coe_sort s (fun i => w i • p i), Finset.sum_coe_sort s (fun i => v i • p i),
      Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by rw [(hz i hi).1, zero_smul]),
      Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by rw [(hz i hi).2, zero_smul]),
      ← weighted_apply, ← weighted_apply]
    exact he
  have heq := hind.eq_of_sum_eq_sum hs1 hs2
  funext i
  by_cases hi : i ∈ s
  · exact heq ⟨i, hi⟩ (Finset.mem_univ _)
  · exact (hz i hi).1.trans (hz i hi).2.symm
private theorem weights_hull {ι : Type} [Fintype ι] (p : ι → E) (hp : Function.Injective p)
    (s : Finset ι) (x : E) :
    x ∈ hull (s.image p) ↔
      ∃ w ∈ stdSimplex ℝ ι, support w ⊆ s ∧ weighted p w = x := by
  classical
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨v, hv, hsum, he⟩
    let w i := if i ∈ s then v (p i) else 0
    have hw (i : ι) (hi : i ∉ s) : w i = 0 := if_neg hi
    refine ⟨w, ⟨fun i => ?_, ?_⟩, fun i hi => by_contra fun h => (mem_support.mp hi) (hw i h), ?_⟩
    · by_cases hi : i ∈ s
      · simpa [w, hi] using hv (p i) (Finset.mem_image_of_mem _ hi)
      · simp [w, hi]
    · rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ => hw i)]
      rw [Finset.sum_image hp.injOn] at hsum
      exact (Finset.sum_congr rfl (fun i hi => if_pos hi)).trans hsum
    · rw [weighted_apply, ← Finset.sum_subset (Finset.subset_univ s)
        (fun i _ hi => show w i • p i = 0 by rw [hw i hi, zero_smul])]
      rw [Finset.sum_image hp.injOn] at he
      exact (Finset.sum_congr rfl (fun i hi => by rw [show w i = v (p i) from if_pos hi])).trans he
  · rintro ⟨w, hw, hs, he⟩
    let v (y : E) := if h : ∃ i, p i = y then w h.choose else 0
    have hg (j : ι) : v (p j) = w j := by
      have he : ∃ i, p i = p j := ⟨j, rfl⟩
      change (if h : ∃ i, p i = p j then w h.choose else 0) = w j
      rw [dif_pos he, hp he.choose_spec]
    have hz (i : ι) (hi : i ∉ s) : w i = 0 := by
      by_contra h
      exact hi (hs (mem_support.mpr h))
    refine ⟨v, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hg]
      exact hw.1 i
    · rw [Finset.sum_image hp.injOn]
      simp only [hg]
      exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ => hz i)).trans hw.2
    · rw [Finset.sum_image hp.injOn]
      simp only [hg]
      exact (Finset.sum_subset (Finset.subset_univ s)
        (fun i _ hi => show w i • p i = 0 by rw [hz i hi, zero_smul])).trans
        ((weighted_apply p w).symm.trans he)

private theorem singleton_opt {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E) (h : ι → ℝ)
    (hl : ∀ i j, i ≠ j → h i + 2 * inner ℝ (p i) (p j - p i) < h j) (i : ι) :
    Opt p h (Pi.single i 1) ∧ weighted p (Pi.single i 1) = p i := by
  classical
  have hsum : weighted p (Pi.single i 1) = p i := by
    simp [weighted_apply, Pi.single_apply, eq_comm, ite_smul]
  refine ⟨⟨single_mem_stdSimplex ℝ i, ?_⟩, hsum⟩
  intro w hw he
  rw [hsum] at he
  have hle (j : ι) : h i + 2 * inner ℝ (p i) (p j - p i) ≤ h j := by
    by_cases hej : i = j
    · subst j
      simp
    · exact (hl i j hej).le
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hle j) (hw.1 j))
  have hi : ∑ j, w j * (h i + 2 * inner ℝ (p i) (p j - p i)) = h i := by
    simp_rw [inner_sub_right]
    have hh' := congrArg (inner ℝ (p i)) he
    rw [weighted_apply, inner_sum] at hh'
    simp only [real_inner_smul_right] at hh'
    calc
      _ = (∑ j, w j) * h i + 2 * ((∑ j, w j * inner ℝ (p i) (p j)) -
          (∑ j, w j) * inner ℝ (p i) (p i)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, mul_left_comm]
      _ = h i := by rw [hw.2, hh']; ring
  rw [hi] at hh
  simpa [price_apply, Pi.single_apply, eq_comm, ite_mul] using hh

private theorem small_hull_interior {ι : Type} [Fintype ι] (p : ι → E) (s : Finset ι)
    (hi : AffineIndependent ℝ (fun i : s => p i.val)) (hs : s.card ≠ 3) :
    interior (hull (s.image p)) = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hr : range (fun i : s => p i.val) = (s.image p : Set E) := by
    rw [Finset.coe_image]
    change range (p ∘ (Subtype.val : s → ι)) = _
    rw [Set.range_comp, Subtype.range_coe_subtype]
    rfl
  have htop := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp ⟨x, hx⟩
  change affineSpan ℝ (s.image p : Set E) = ⊤ at htop
  rw [← hr] at htop
  have hc := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htop
  rw [Fintype.card_coe, finrank_euclideanSpace_fin] at hc
  exact hs hc

private theorem regular_mesh : H2 := by
  classical
  intro A hA
  let p : A → E := Subtype.val
  have hp : Function.Injective p := Subtype.val_injective
  obtain ⟨h, hlow, hgen⟩ := generic_heights p hp
  let B := (Finset.univ : Finset (Finset A)).filter (fun s =>
    ∃ w, Opt p h w ∧ support w = s ∧ s.card = 3)
  let S := B.image (fun s => s.image p)
  have hB (s : Finset A) : s ∈ B ↔ ∃ w, Opt p h w ∧ support w = s ∧ s.card = 3 := by
    simp [B]
  have hS (s : Finset E) : s ∈ S ↔ ∃ t ∈ B, t.image p = s := Finset.mem_image
  have hAimage : (Finset.univ.image p : Finset E) = A := by
    ext x
    simp [p]
  have htri : ∀ s ∈ S, Triangle s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := (hS s).mp hs
    obtain ⟨w, hw, rfl, hc⟩ := (hB t).mp ht
    have hi := (opt_independent hgen hw).range
    have hr : range (fun i : support w => p i.val) = (Finset.image p (support w) : Set E) := by
      rw [Finset.coe_image]
      change range (p ∘ (Subtype.val : support w → A)) = _
      rw [Set.range_comp, Subtype.range_coe_subtype]
      rfl
    rw [hr] at hi
    exact ⟨(Finset.card_image_of_injective _ hp).trans hc, hi⟩
  have hopt (s : Finset A) (hs : s ∈ B) {w : A → ℝ} (hw : w ∈ stdSimplex ℝ A)
      (hws : support w ⊆ s) : Opt p h w := by
    obtain ⟨v, hv, hvs, _⟩ := (hB s).mp hs
    exact opt_of_support hv hw (hvs.symm ▸ hws)
  have hcov : carrier S = hull A := by
    let J := {s : Finset A // AffineIndependent ℝ (fun i : s => p i.val) ∧ s.card ≠ 3}
    let V (s : J) := (hull (s.val.image p))ᶜ
    let W := ⋂ s : J, V s
    have hd : Dense W := dense_iInter_of_isOpen
      (fun s => ((s.val.image p).finite_toSet.isClosed_convexHull (𝕜 := ℝ)).isOpen_compl)
      (fun s => interior_eq_empty_iff_dense_compl.mp
        (small_hull_interior p s.val s.property.1 s.property.2))
    have hsub : interior (hull A) ∩ W ⊆ carrier S := by
      intro x hx
      have hx' : x ∈ hull (Finset.univ.image p) := hAimage.symm ▸ interior_subset hx.1
      obtain ⟨w, hw, _, he⟩ := (weights_hull p hp Finset.univ x).mp hx'
      obtain ⟨v, hv, hev⟩ := exists_opt p h w hw
      have hve := hev.trans he
      have hind := opt_independent hgen hv
      have hc : (support v).card = 3 := by
        by_contra hne
        exact (mem_iInter.mp hx.2 (⟨support v, hind, hne⟩ : J))
          ((weights_hull p hp _ x).mpr ⟨v, hv.1, Finset.Subset.rfl, hve⟩)
      have hvB := (hB (support v)).mpr ⟨v, hv, rfl, hc⟩
      exact mem_iUnion₂.mpr ⟨_, (hS _).mpr ⟨_, hvB, rfl⟩,
        (weights_hull p hp _ x).mpr ⟨v, hv.1, Finset.Subset.rfl, hve⟩⟩
    have hclosed : IsClosed (carrier S) := isClosed_biUnion_finset fun s _ =>
      s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
    have hcl : closure (interior (hull A)) = hull A :=
      ((convex_convexHull ℝ (A : Set E)).closure_interior_eq_closure_of_nonempty_interior hA).trans
        (A.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).closure_eq
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨t, _, rfl⟩ := (hS s).mp hs
      exact hull_subset (fun y hy => by
        rw [← hAimage]
        exact Finset.image_subset_image (Finset.subset_univ t) hy) hxs
    · rw [← hcl]
      exact closure_minimal
        ((hd.open_subset_closure_inter isOpen_interior).trans (closure_minimal hsub hclosed)) hclosed
  refine ⟨S, htri, ?_, hcov, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨t, _, rfl⟩ := (hS s).mp hs
      rw [← hAimage]
      exact Finset.image_subset_image (Finset.subset_univ t) hxs
    · intro hx
      let i : A := ⟨x, hx⟩
      have hxc : x ∈ carrier S := hcov.symm ▸ vertex_in_hull hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hxc
      obtain ⟨t, ht, rfl⟩ := (hS s).mp hs
      obtain ⟨w, hw, hwt, he⟩ := (weights_hull p hp t x).mp hxs
      obtain ⟨hiopt, hie⟩ := singleton_opt p h hlow i
      have heq := opt_unique hgen (hopt t ht hw hwt) hiopt (he.trans hie.symm)
      have hit : i ∈ t := hwt (mem_support.mpr (by simp [heq]))
      exact Finset.mem_biUnion.mpr ⟨t.image p, (hS _).mpr ⟨t, ht, rfl⟩, Finset.mem_image_of_mem _ hit⟩
  · intro s hs t ht z hz
    obtain ⟨a, ha, rfl⟩ := (hS s).mp hs
    obtain ⟨b, hb, rfl⟩ := (hS t).mp ht
    obtain ⟨v, hv, hva, hve⟩ := (weights_hull p hp a z).mp hz.1
    obtain ⟨w, hw, hwb, hwe⟩ := (weights_hull p hp b z).mp hz.2
    have he := opt_unique hgen (hopt a ha hv hva) (hopt b hb hw hwb) (hve.trans hwe.symm)
    have hvs : support v ⊆ a ∩ b := fun i hi =>
      Finset.mem_inter.mpr ⟨hva hi, hwb (he ▸ hi)⟩
    have hhz := (weights_hull p hp (a ∩ b) z).mpr ⟨v, hv, hvs, hve⟩
    exact hull_subset (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem p (Finset.mem_inter.mp hi).1,
        Finset.mem_image_of_mem p (Finset.mem_inter.mp hi).2⟩) hhz
private theorem complete : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  let h1 := partition_box
  let h2 := regular_mesh
  let h3 := glue_planar
  intro m T p l r b u hT hused hinj hlr hbu _ _
  have hi := old_injective hused hinj
  let P := T.image (fun t => t.image p)
  have ⟨hfull, htri⟩ := old_full hT hi hinj
  obtain ⟨Q, hPQ, hQ, hcarrier, hallowed⟩ := h1 P l r b u hfull htri hlr hbu
  obtain ⟨S, htriS, hverts, hcarrierS, hface, hrefine⟩ := assemble h2 h3 Q hQ
  have hold (v : Fin m) : p v ∈ Q.biUnion id := by
    obtain ⟨t, ht, hv⟩ := hused v
    exact Finset.mem_biUnion.mpr
      ⟨t.image p, hPQ (Finset.mem_image_of_mem _ ht), Finset.mem_image_of_mem _ hv⟩
  obtain ⟨n, h, U, q, hc, hu, hq, hind, hf, hr, hn, hkeep⟩ :=
    reindex p hi (Q.biUnion id) hold S htriS hverts hface
  have hPcarrier : carrier P = ⋃ t ∈ T, cell p t := by
    ext x
    simp only [carrier, P, mem_iUnion, Finset.mem_image, cell_eq_hull]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
      exact ⟨t, ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t.image p, ⟨t, ht, rfl⟩, hx⟩
  refine ⟨n, h, U, q, hc, hu, hq, hind, hf, ?_, ?_, ?_⟩
  · exact hr.trans (hcarrierS.trans (hcarrier.trans (congrArg (fun z => z ∪ rect l r b u) hPcarrier)))
  · intro v hv
    obtain ⟨hvQ, hvn⟩ := hn v hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hvQ
    rcases hallowed s hs (q v) hvs with ⟨t, ht, hvt⟩ | hr
    · obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hvt
      exact (hvn (hw ▸ Finset.mem_image_of_mem p (Finset.mem_univ w))).elim
    · exact hr
  · intro t ht
    obtain ⟨s, hs, hsub⟩ := hrefine (t.image p) (hPQ (Finset.mem_image_of_mem _ ht))
    obtain ⟨a, ha, he⟩ := hkeep s hs
    exact ⟨a, ha, (Set.Subset.trans he.subset) (hsub.trans (cell_eq_hull p t).symm.subset)⟩

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1

theorem result : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1.complete

end Child0

namespace Child1

-- Step mo-424953.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction mo-424953.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1
-- Credit: @amp2600
-- H2 := ∀ (m : ℕ) (t : Finset (Fin m)) (v : Fin m), v ∈ t →     Pi.single v (1 : ℝ) ∈ closure       {x | (x ∈ stdSimplex ℝ (Fin m) ∧ ∀ w, x w ≠ 0 → w ∈ t) ∧ ∀ w ∈ t, 0 < x w}

theorem result : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro m t v hv
  have ht : 0 < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩
  let c : Fin m → ℝ := fun w => if w ∈ t then (t.card : ℝ)⁻¹ else 0
  have hc : c ∈ stdSimplex ℝ (Fin m) := by
    constructor
    · intro w
      simp only [c]
      split <;> positivity
    · change (∑ w, if w ∈ t then (t.card : ℝ)⁻¹ else 0) = 1
      rw [← Finset.sum_filter]
      simp [ht.ne']
  have hvertex := single_mem_stdSimplex ℝ v
  refine closure_mono (s := openSegment ℝ (Pi.single v 1) c) ?_
    (segment_subset_closure_openSegment (left_mem_segment ..))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨⟨convex_stdSimplex ℝ _ hvertex hc ha.le hb.le hab, ?_⟩, ?_⟩
  · intro w hw
    by_contra hwt
    have hwv : w ≠ v := fun e => hwt (e.symm ▸ hv)
    exact hw (by simp [c, hwt, Pi.single_eq_of_ne hwv])
  · intro w hw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hvertex.1 w))
      (mul_pos hb (by simpa [c, hw] using inv_pos.mpr ht))

end Child1

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.main Child0.result Child1.result
