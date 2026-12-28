import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Thin strip with a short transversal pair u, v. Split S by the position relative to u.
Points close to u are counted by two circles. A far point on one side of u is determined by its
distance to u: two such points p, q on one circle about u have distances to v that differ by less
than 1, so the distances agree, so p - q is orthogonal to v - u, which is impossible in the strip.
Distances are 1-separated, so the two sides hold at most diam A + O(δ n) points.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

open scoped EuclideanGeometry

/-- Separated reals in [1, L]: at most L of them. -/
theorem card_le_of_gaps : ∀ S : Finset ℝ, ∀ L : ℝ, 0 ≤ L →
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ L) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) → (S.card : ℝ) ≤ L := by
  intro S
  refine Finset.induction_on_max S ?_ ?_
  · intro L hL _ _
    simpa using hL
  · intro a s hlt ih L hL hS hsep
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    have ha1 := hS a (Finset.mem_insert_self a s)
    have h := ih (a - 1) (by linarith [ha1.1])
      (fun x hx => by
        have h1 := hsep a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
          (ne_of_gt (hlt x hx))
        rw [abs_of_pos (by linarith [hlt x hx])] at h1
        exact ⟨(hS x (Finset.mem_insert_of_mem hx)).1, by linarith⟩)
      (fun x hx y hy hxy =>
        hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    linarith [ha1.2]

/-- A point is determined by its distances to two centres and its side. -/
theorem two_circle {a b h1 h2 x1 x2 : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (hr : h1 ^ 2 + x1 ^ 2 = h2 ^ 2 + x2 ^ 2)
    (hs : (h1 - a) ^ 2 + (x1 - b) ^ 2 = (h2 - a) ^ 2 + (x2 - b) ^ 2)
    (hc : 0 ≤ a * x1 - b * h1 ↔ 0 ≤ a * x2 - b * h2) : h1 = h2 ∧ x1 = x2 := by
  have hdot : a * h1 + b * x1 = a * h2 + b * x2 := by linarith
  have hsq : (a * x1 - b * h1) ^ 2 = (a * x2 - b * h2) ^ 2 := by
    have e1 : (a * x1 - b * h1) ^ 2 = (a ^ 2 + b ^ 2) * (h1 ^ 2 + x1 ^ 2) - (a * h1 + b * x1) ^ 2 := by
      ring
    have e2 : (a * x2 - b * h2) ^ 2 = (a ^ 2 + b ^ 2) * (h2 ^ 2 + x2 ^ 2) - (a * h2 + b * x2) ^ 2 := by
      ring
    rw [e1, e2, hr, hdot]
  have hcr : a * x1 - b * h1 = a * x2 - b * h2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · by_cases h0 : 0 ≤ a * x1 - b * h1
      · have := hc.mp h0
        linarith
      · have h0' : ¬ 0 ≤ a * x2 - b * h2 := fun h' => h0 (hc.mpr h')
        push Not at h0 h0'
        linarith
  constructor
  · have : (a ^ 2 + b ^ 2) * (h1 - h2) = 0 := by linear_combination a * hdot - b * hcr
    rcases mul_eq_zero.mp this with h | h <;> linarith
  · have : (a ^ 2 + b ^ 2) * (x1 - x2) = 0 := by linear_combination b * hdot + a * hcr
    rcases mul_eq_zero.mp this with h | h <;> linarith

/-- Rigidity on one side of the strip: the distance to u determines the point. -/
theorem rigid {a b h1 h2 x1 x2 r s1 s2 K M η T : ℝ} (hT : 0 ≤ T) (hTK : 8 * M * T ≤ η * K)
    (hη : 0 < η) (hη1 : η ≤ 1) (hM : 1 ≤ M) (hMK : 2 * M ≤ K)
    (ha : η ≤ |a|) (hab : a ^ 2 + b ^ 2 ≤ M ^ 2)
    (h1T : |h1| ≤ T) (h2T : |h2| ≤ T) (h12 : |h1 - h2| ≤ T)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hr1 : h1 ^ 2 + x1 ^ 2 = r ^ 2) (hr2 : h2 ^ 2 + x2 ^ 2 = r ^ 2) (hr : K < r)
    (hs1 : s1 ^ 2 = (h1 - a) ^ 2 + (x1 - b) ^ 2) (hs2 : s2 ^ 2 = (h2 - a) ^ 2 + (x2 - b) ^ 2)
    (hs1r : r - M ≤ s1) (hs2r : r - M ≤ s2) (hsep : s1 ≠ s2 → 1 ≤ |s1 - s2|) :
    h1 = h2 ∧ x1 = x2 := by
  have hK : 0 < K := by linarith
  have hTK8 : 8 * T ≤ K := by nlinarith
  have half : ∀ h x : ℝ, |h| ≤ T → 0 ≤ x → h ^ 2 + x ^ 2 = r ^ 2 → K / 2 ≤ x := by
    intro h x hh hx hrx
    by_contra hlt
    push Not at hlt
    have := abs_le.mp hh
    nlinarith
  have hx1' := half h1 x1 h1T hx1 hr1
  have hx2' := half h2 x2 h2T hx2 hr2
  have hprod : |x1 - x2| * (x1 + x2) = |h1 - h2| * |h1 + h2| := by
    rw [← abs_mul, ← abs_of_nonneg (show 0 ≤ x1 + x2 by linarith), ← abs_mul,
      show (x1 - x2) * (x1 + x2) = -((h1 - h2) * (h1 + h2)) by linear_combination hr1 - hr2,
      abs_neg]
  have hsum : |h1 + h2| ≤ 2 * T := (abs_add_le h1 h2).trans (by linarith)
  have hdh := abs_nonneg (h1 - h2)
  have hdx := abs_nonneg (x1 - x2)
  have I1 : |x1 - x2| * K ≤ |h1 - h2| * (2 * T) := by
    have e1 : |x1 - x2| * K ≤ |x1 - x2| * (x1 + x2) :=
      mul_le_mul_of_nonneg_left (by linarith) hdx
    have e2 : |h1 - h2| * |h1 + h2| ≤ |h1 - h2| * (2 * T) := mul_le_mul_of_nonneg_left hsum hdh
    linarith
  have hdxdh : |x1 - x2| ≤ |h1 - h2| := by
    have : |x1 - x2| * K ≤ |h1 - h2| * K :=
      I1.trans (mul_le_mul_of_nonneg_left (by linarith) hdh)
    exact le_of_mul_le_mul_right this hK
  have haM : |a| ≤ M := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by linarith)
  have hbM : |b| ≤ M := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by linarith)
  have hdiff : (s1 - s2) * (s1 + s2) = -(2 * (a * (h1 - h2) + b * (x1 - x2))) := by
    linear_combination hs1 - hs2 + hr1 - hr2
  have hdot : |a * (h1 - h2) + b * (x1 - x2)| ≤ 2 * M * T := by
    calc |a * (h1 - h2) + b * (x1 - x2)| ≤ |a| * |h1 - h2| + |b| * |x1 - x2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M * T + M * T := add_le_add
          (mul_le_mul haM h12 hdh (by linarith))
          (mul_le_mul hbM (hdxdh.trans h12) hdx (by linarith))
      _ = 2 * M * T := by ring
  have hss : K ≤ s1 + s2 := by linarith
  have hseq : s1 = s2 := by
    by_contra hne
    have h1' := hsep hne
    have e1 : |s1 - s2| * (s1 + s2) = 2 * |a * (h1 - h2) + b * (x1 - x2)| := by
      rw [← abs_of_nonneg (show 0 ≤ s1 + s2 by linarith), ← abs_mul, hdiff, abs_neg, abs_mul, abs_two]
    have e2 : K ≤ |s1 - s2| * (s1 + s2) :=
      hss.trans (le_mul_of_one_le_left (by linarith) h1')
    have e3 : η * K ≤ 1 * K := mul_le_mul_of_nonneg_right hη1 hK.le
    linarith
  have hzero : a * (h1 - h2) = -(b * (x1 - x2)) := by
    rw [hseq] at hdiff
    linarith
  have I2 : η * |h1 - h2| ≤ M * |x1 - x2| := by
    calc η * |h1 - h2| ≤ |a| * |h1 - h2| := mul_le_mul_of_nonneg_right ha hdh
      _ = |b| * |x1 - x2| := by rw [← abs_mul, hzero, abs_neg, abs_mul]
      _ ≤ M * |x1 - x2| := mul_le_mul_of_nonneg_right hbM hdx
  have hdh0 : |h1 - h2| = 0 := by
    by_contra hne
    have hpos : 0 < |h1 - h2| := lt_of_le_of_ne hdh (Ne.symm hne)
    have j1 : (η * |h1 - h2|) * K ≤ (M * |x1 - x2|) * K := mul_le_mul_of_nonneg_right I2 hK.le
    have j2 : M * (|x1 - x2| * K) ≤ M * (|h1 - h2| * (2 * T)) :=
      mul_le_mul_of_nonneg_left I1 (by linarith)
    have j3 : |h1 - h2| * (8 * M * T) ≤ |h1 - h2| * (η * K) :=
      mul_le_mul_of_nonneg_left hTK hdh
    have j4 : 0 < |h1 - h2| * (η * K) := by positivity
    linarith
  have hdx0 : |x1 - x2| = 0 := le_antisymm (hdh0 ▸ hdxdh) hdx
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hdh0), sub_eq_zero.mp (abs_eq_zero.mp hdx0)⟩

theorem card_Icc_real (a b : ℤ) (h : a ≤ b + 1) :
    ((Finset.Icc a b).card : ℝ) = b + 1 - a := by
  rw [Int.card_Icc]
  have := Int.toNat_of_nonneg (show 0 ≤ b + 1 - a by omega)
  exact_mod_cast this

section Strip

variable {A S : Finset ℝ²} {f g : ℝ² → ℝ} {u v : ℝ²} {K M T η : ℝ}

theorem eq_of_coords (hd : ∀ a b, dist a b ^ 2 = (f a - f b) ^ 2 + (g a - g b) ^ 2)
    {p q : ℝ²} (h1 : f p = f q) (h2 : g p = g q) : p = q := by
  have h := hd p q
  rw [h1, h2, sub_self, sub_self] at h
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))

/-- Two-circle count of the points near u. -/
theorem near_card (hd : ∀ a b, dist a b ^ 2 = (f a - f b) ^ 2 + (g a - g b) ^ 2)
    (hsep : Erdos100.DistancesSeparated A) (hSA : S ⊆ A) (hu : u ∈ A) (hv : v ∈ A)
    (huv : u ≠ v) (hM : dist u v ≤ M) (hK : 0 ≤ K) :
    ((S.filter fun p => dist u p ≤ K).card : ℝ) ≤ (K + 1) * (2 * M + 5) * 2 := by
  classical
  have hM0 : 0 ≤ M := dist_nonneg.trans hM
  have hcard : (S.filter fun p => dist u p ≤ K).card ≤
      ((Finset.Icc (0 : ℤ) ⌊K⌋) ×ˢ ((Finset.Icc (-⌈M⌉ - 1) (⌈M⌉ + 1)) ×ˢ
        (Finset.univ : Finset Bool))).card := by
    refine Finset.card_le_card_of_injOn (fun p => (⌊dist u p⌋, ⌊dist v p⌋ - ⌊dist u p⌋,
      decide (0 ≤ (f v - f u) * (g p - g u) - (g v - g u) * (f p - f u)))) ?_ ?_
    · intro p hp
      have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have t1 : dist v p ≤ M + dist u p := (dist_triangle v u p).trans (by rw [dist_comm v u]; linarith)
      have t2 : dist u p ≤ M + dist v p := (dist_triangle u v p).trans (by linarith)
      have c := Int.le_ceil M
      have f1 := Int.floor_le (dist u p)
      have f2 := Int.lt_floor_add_one (dist u p)
      have f3 := Int.floor_le (dist v p)
      have f4 := Int.lt_floor_add_one (dist v p)
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨Int.floor_nonneg.mpr dist_nonneg, Int.floor_le_floor hp2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩⟩)
      · have : ((-⌈M⌉ - 1 : ℤ) : ℝ) < ((⌊dist v p⌋ - ⌊dist u p⌋ + 1 : ℤ) : ℝ) := by
          push_cast; linarith
        have := Int.cast_lt.mp this
        dsimp only
        omega
      · have : ((⌊dist v p⌋ - ⌊dist u p⌋ : ℤ) : ℝ) < ((⌈M⌉ + 1 + 1 : ℤ) : ℝ) := by
          push_cast; linarith
        have := Int.cast_lt.mp this
        dsimp only
        omega
    · intro p hp q hq hpq
      have hpA := hSA (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      have hqA := hSA (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      simp only [Prod.mk.injEq, decide_eq_decide] at hpq
      obtain ⟨e1, e2, e3⟩ := hpq
      have key : ∀ w ∈ A, ⌊dist w p⌋ = ⌊dist w q⌋ → dist w p = dist w q := by
        intro w hw he
        by_contra hne
        have h1 := hsep w p w q hw hpA hw hqA hne
        have h2 := Int.abs_sub_lt_one_of_floor_eq_floor he
        linarith
      have k1 := key u hu e1
      have k2 := key v hv (by omega)
      have d1 := hd u p
      have d2 := hd u q
      have d3 := hd v p
      have d4 := hd v q
      have d5 := hd u v
      have hpos : 0 < dist u v := dist_pos.mpr huv
      rw [k1] at d1
      rw [k2] at d3
      have := two_circle (a := f v - f u) (b := g v - g u) (h1 := f p - f u) (h2 := f q - f u)
        (x1 := g p - g u) (x2 := g q - g u) (by nlinarith) (by nlinarith) (by nlinarith) e3
      exact eq_of_coords hd (by linarith [this.1]) (by linarith [this.2])
  have hfl := Int.floor_le K
  have hcl := Int.ceil_lt_add_one M
  have hfl0 : (0 : ℤ) ≤ ⌊K⌋ := Int.floor_nonneg.mpr hK
  have hcl0 : (0 : ℤ) ≤ ⌈M⌉ := Int.ceil_nonneg hM0
  have hfl0' : (0 : ℝ) ≤ ⌊K⌋ := by exact_mod_cast hfl0
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
  have hcR : ((S.filter fun p => dist u p ≤ K).card : ℝ) ≤
      ((Finset.Icc (0 : ℤ) ⌊K⌋).card : ℝ) * (((Finset.Icc (-⌈M⌉ - 1) (⌈M⌉ + 1)).card : ℝ) * 2) := by
    exact_mod_cast hcard
  rw [card_Icc_real _ _ (by omega), card_Icc_real _ _ (by omega)] at hcR
  push_cast at hcR
  refine hcR.trans ?_
  rw [mul_assoc]
  exact mul_le_mul (by linarith) (by linarith) (by nlinarith [Int.le_ceil M]) (by linarith)

/-- On one side of u the number of far points is at most the largest distance to u. -/
theorem side_card (hsep : Erdos100.DistancesSeparated A) {R : Finset ℝ²} (hRA : R ⊆ A) (hu : u ∈ A)
    (hne : ∀ p ∈ R, p ≠ u) (hinj : ∀ p ∈ R, ∀ q ∈ R, dist u p = dist u q → p = q)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : ∀ p ∈ R, dist u p ≤ X) : (R.card : ℝ) ≤ X := by
  classical
  rw [← Finset.card_image_of_injOn (f := fun p => dist u p) (s := R)
    (fun p hp q hq h => hinj p hp q hq h)]
  refine card_le_of_gaps _ X hX0 ?_ ?_
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, hX p hp⟩
    have h := hsep u p u u hu (hRA hp) hu hu
      (by rw [dist_self]; exact dist_ne_zero.mpr (hne p hp).symm)
    rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hsep u p u q hu (hRA hp) hu (hRA hq) hxy

/-- The strip bound with explicit parameters. -/
theorem strip_card (hd : ∀ a b, dist a b ^ 2 = (f a - f b) ^ 2 + (g a - g b) ^ 2)
    (hsep : Erdos100.DistancesSeparated A) (hSA : S ⊆ A) (hu : u ∈ S) (hv : v ∈ S)
    (hM1 : 1 ≤ M) (hM : dist u v ≤ M) (hMK : 2 * M ≤ K) (hT : 0 ≤ T)
    (hTK : 8 * M * T ≤ η * K) (hη : 0 < η) (hη1 : η ≤ 1) (hfuv : η ≤ |f v - f u|)
    (hw : ∀ p ∈ S, ∀ q ∈ S, |f p - f q| ≤ T) :
    (S.card : ℝ) ≤ Metric.diam (A : Set ℝ²) + 2 * T + (K + 1) * (2 * M + 5) * 2 := by
  classical
  have hK : 0 < K := by linarith
  have huv : u ≠ v := by
    rintro rfl
    rw [sub_self, abs_zero] at hfuv
    linarith
  have huA := hSA hu
  have hvA := hSA hv
  have hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Metric.diam (A : Set ℝ²) := fun p hp q hq =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  set R := S.filter fun p => K < dist u p ∧ g u < g p with hR
  set L := S.filter fun p => K < dist u p ∧ g p ≤ g u with hL
  have hcov : S ⊆ (S.filter fun p => dist u p ≤ K) ∪ (R ∪ L) := by
    intro p hp
    simp only [hR, hL, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : dist u p ≤ K
    · exact Or.inl ⟨hp, h1⟩
    · by_cases h2 : g u < g p
      · exact Or.inr (Or.inl ⟨hp, not_le.mp h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hp, not_le.mp h1, not_lt.mp h2⟩)
  have hc1 : (S.card : ℝ) ≤ (S.filter fun p => dist u p ≤ K).card + (R.card + L.card) := by
    have := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    exact_mod_cast this
  have hnear := near_card (S := S) hd hsep hSA huA hvA huv hM hK.le
  have hab : (f v - f u) ^ 2 + (g v - g u) ^ 2 ≤ M ^ 2 := by
    have := hd v u
    rw [← this, dist_comm]
    exact pow_le_pow_left₀ dist_nonneg hM 2
  have tri : ∀ p, dist u p - M ≤ dist v p := fun p => by
    have := dist_triangle u v p
    linarith
  have dup : ∀ p, (f p - f u) ^ 2 + (g p - g u) ^ 2 = dist u p ^ 2 := fun p => by
    rw [dist_comm, hd p u]
  have dvp : ∀ p, dist v p ^ 2 = (f p - f u - (f v - f u)) ^ 2 + (g p - g u - (g v - g u)) ^ 2 :=
    fun p => by rw [dist_comm, hd p v]; ring
  have hRinj : ∀ p ∈ R, ∀ q ∈ R, dist u p = dist u q → p = q := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpK, hpg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqK, hqg⟩ := Finset.mem_filter.mp hq
    have := rigid (a := f v - f u) (b := g v - g u) (h1 := f p - f u) (h2 := f q - f u)
      (x1 := g p - g u) (x2 := g q - g u) (r := dist u p) (s1 := dist v p) (s2 := dist v q)
      hT hTK hη hη1 hM1 hMK hfuv hab (hw p hpS u hu) (hw q hqS u hu)
      (by rw [sub_sub_sub_cancel_right]; exact hw p hpS q hqS) (by linarith) (by linarith)
      (dup p) (by rw [hpq]; exact dup q) hpK (dvp p) (dvp q) (tri p) (by rw [hpq]; exact tri q)
      (hsep v p v q hvA (hSA hpS) hvA (hSA hqS))
    exact eq_of_coords hd (by linarith [this.1]) (by linarith [this.2])
  have hLinj : ∀ p ∈ L, ∀ q ∈ L, dist u p = dist u q → p = q := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpK, hpg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqK, hqg⟩ := Finset.mem_filter.mp hq
    have := rigid (a := f v - f u) (b := g u - g v) (h1 := f p - f u) (h2 := f q - f u)
      (x1 := g u - g p) (x2 := g u - g q) (r := dist u p) (s1 := dist v p) (s2 := dist v q)
      hT hTK hη hη1 hM1 hMK hfuv (by nlinarith) (hw p hpS u hu) (hw q hqS u hu)
      (by rw [sub_sub_sub_cancel_right]; exact hw p hpS q hqS) (by linarith) (by linarith)
      (by rw [← dup p]; ring) (by rw [hpq, ← dup q]; ring) hpK (by rw [dvp p]; ring)
      (by rw [dvp q]; ring) (tri p) (by rw [hpq]; exact tri q)
      (hsep v p v q hvA (hSA hpS) hvA (hSA hqS))
    exact eq_of_coords hd (by linarith [this.1]) (by linarith [this.2])
  have hRA : R ⊆ A := (Finset.filter_subset _ _).trans hSA
  have hLA : L ⊆ A := (Finset.filter_subset _ _).trans hSA
  have hRne : ∀ p ∈ R, p ≠ u := by
    rintro p hp rfl
    have := (Finset.mem_filter.mp hp).2.1
    rw [dist_self] at this
    linarith
  have hLne : ∀ p ∈ L, p ≠ u := by
    rintro p hp rfl
    have := (Finset.mem_filter.mp hp).2.1
    rw [dist_self] at this
    linarith
  have hRL : (R.card : ℝ) + L.card ≤ Metric.diam (A : Set ℝ²) + 2 * T := by
    rcases R.eq_empty_or_nonempty with hR0 | hR0
    · have := side_card hsep hLA huA hLne hLinj hD0 (fun p hp => hD u huA p (hLA hp))
      rw [hR0, Finset.card_empty]
      push_cast
      linarith
    rcases L.eq_empty_or_nonempty with hL0 | hL0
    · have := side_card hsep hRA huA hRne hRinj hD0 (fun p hp => hD u huA p (hRA hp))
      rw [hL0, Finset.card_empty]
      push_cast
      linarith
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image R (fun p => dist u p) hR0
    obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image L (fun p => dist u p) hL0
    have c1 := side_card hsep hRA huA hRne hRinj dist_nonneg hpmax
    have c2 := side_card hsep hLA huA hLne hLinj dist_nonneg hqmax
    obtain ⟨hpS, hpK, hpg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqK, hqg⟩ := Finset.mem_filter.mp hq
    have long : ∀ h x r : ℝ, |h| ≤ T → 0 ≤ x → h ^ 2 + x ^ 2 = r ^ 2 → r ≤ T + x := by
      intro h x r hh hx hr
      have := abs_le.mp hh
      exact le_of_sq_le_sq (by nlinarith) (by linarith)
    have l1 := long _ _ _ (hw p hpS u hu) (by linarith) (dup p)
    have l2 := long (f q - f u) (g u - g q) (dist u q) (hw q hqS u hu) (by linarith)
      (by rw [← dup q]; ring)
    have l3 : g p - g q ≤ dist p q :=
      le_of_sq_le_sq (by rw [hd p q]; nlinarith [sq_nonneg (f p - f q)]) dist_nonneg
    have l4 := hD p (hRA hp) q (hLA hq)
    linarith
  linarith

end Strip

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

open scoped EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro ε hε _ M hM η hη hη1
  have hM0 : (0 : ℝ) < M := by linarith
  have hκ : 0 < ε / (32 * (2 * M + 5)) := by positivity
  refine ⟨ε / (32 * (2 * M + 5)) * η / (8 * M), by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hκ).eventually_ge_atTop (2 * M)]
    with n hn A _ hsep e he S hSA hSc hw u hu v hv huv hη'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : ∀ a b : ℝ², dist a b ^ 2 =
      ((a 0 * e 0 + a 1 * e 1) - (b 0 * e 0 + b 1 * e 1)) ^ 2 +
        ((a 1 * e 0 - a 0 * e 1) - (b 1 * e 0 - b 0 * e 1)) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
    linear_combination (-((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2)) * he
  set K : ℝ := ε / (32 * (2 * M + 5)) * n with hK
  have hTe : ε / (32 * (2 * M + 5)) * η / (8 * M) * (n : ℝ) = η * K / (8 * M) := by
    rw [hK]; ring
  rw [hTe] at hw
  have hK0 : 0 < K := by linarith
  have hTK : 8 * M * (η * K / (8 * M)) = η * K := by field_simp
  have hmain := OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.strip_card
    (f := fun p : ℝ² => p 0 * e 0 + p 1 * e 1) (g := fun p : ℝ² => p 1 * e 0 - p 0 * e 1)
    (T := η * K / (8 * M)) (η := η) hd hsep hSA hu hv hM huv hn (by positivity) hTK.le hη hη1
    (by
      refine hη'.trans (le_of_eq (congrArg abs ?_))
      ring)
    (fun p hp q hq => by
      refine (le_of_eq (congrArg abs ?_)).trans (hw p hp q hq)
      ring)
  have hKe : K * (2 * M + 5) = ε * n / 32 := by
    rw [hK]; field_simp
  have hT8 : 8 * (η * K / (8 * M)) ≤ K := by
    have h0 : 0 ≤ η * K / (8 * M) := by positivity
    nlinarith
  have h5 : 5 * K ≤ K * (2 * M + 5) := by nlinarith
  have h6 : (2 * M + 5) ≤ K * (2 * M + 5) := by nlinarith
  have hexp : (K + 1) * (2 * M + 5) * 2 = 2 * (K * (2 * M + 5)) + 2 * (2 * M + 5) := by ring
  rw [hexp] at hmain
  have hεn : 0 ≤ ε * n := by positivity
  have hlow : (1 - ε / 2) * (n : ℝ) = n - ε * n / 2 := by ring
  have hgoal : (1 - ε) * (n : ℝ) = n - ε * n := by ring
  rw [hlow] at hSc
  rw [hgoal]
  linarith
