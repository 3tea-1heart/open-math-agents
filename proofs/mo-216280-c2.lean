import OMAStatements.S_mo_216280_c2

namespace OMA.P_mo_216280_c2

open Matrix OMA.S_mo_216280_c2

theorem hull_iff {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (v : ι → E) (x : E) :
    x ∈ convexHull ℝ (v '' (s : Set ι)) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ s → w i = 0) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  constructor
  · intro hx
    have hsub : convexHull ℝ (v '' (s : Set ι)) ⊆ {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
        (∀ i, i ∉ s → w i = 0) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x} := by
      apply convexHull_min
      · rintro _ ⟨i, hi, rfl⟩
        refine ⟨Pi.single i 1, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        · intro j hj
          have : j ≠ i := by rintro rfl; exact hj hi
          simp [this]
        · simp
        · simp [Pi.single_apply, ite_smul]
      · rintro x ⟨w, h1, h2, h3, h4⟩ y ⟨w', h1', h2', h3', h4'⟩ a b ha hb hab
        refine ⟨fun i => a * w i + b * w' i, ?_, ?_, ?_, ?_⟩
        · intro i
          have := h1 i; have := h1' i
          positivity
        · intro i hi
          simp [h2 i hi, h2' i hi]
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h3']
          linarith
        · simp only [add_smul, mul_smul]
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h4, h4']
    exact hsub hx
  · rintro ⟨w, h1, h2, h3, rfl⟩
    have e1 : ∑ i, w i = ∑ i ∈ s, w i :=
      (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => h2 i hi)).symm
    have e2 : ∑ i, w i • v i = ∑ i ∈ s, w i • v i :=
      (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by rw [h2 i hi, zero_smul])).symm
    rw [e2]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h1 i) (by rw [← e1, h3])
      (fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩)

theorem hull_le {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (v : ι → E) (l : E →ₗ[ℝ] ℝ) (M : ℝ) (h : ∀ i ∈ s, l (v i) ≤ M) :
    ∀ x ∈ convexHull ℝ (v '' (s : Set ι)), l x ≤ M := by
  intro x hx
  have : convexHull ℝ (v '' (s : Set ι)) ⊆ {x | l x ≤ M} := by
    apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩; exact h i hi
    · exact convex_halfSpace_le l.isLinear M
  exact this hx

theorem slice {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (s T : Finset ι) (v : ι → E) (l : E →ₗ[ℝ] ℝ) (M : ℝ) (h : ∀ i ∈ s, l (v i) ≤ M)
    (hT : ∀ i, i ∈ T ↔ i ∈ s ∧ l (v i) = M) :
    {x | x ∈ convexHull ℝ (v '' (s : Set ι)) ∧ l x = M} = convexHull ℝ (v '' (T : Set ι)) := by
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    rw [hull_iff] at hx ⊢
    obtain ⟨w, h1, h2, h3, h4⟩ := hx
    refine ⟨w, h1, ?_, h3, h4⟩
    have key : ∑ i, w i * (M - l (v i)) = 0 := by
      have : l x = ∑ i, w i * l (v i) := by rw [← h4]; simp
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h3, ← this, hl]; ring
    have nn : ∀ i ∈ Finset.univ, 0 ≤ w i * (M - l (v i)) := by
      intro i _
      by_cases hi : i ∈ s
      · exact mul_nonneg (h1 i) (sub_nonneg.2 (h i hi))
      · simp [h2 i hi]
    intro i hi
    by_cases his : i ∈ s
    · have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 key i (Finset.mem_univ i)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd ((hT i).2 ⟨his, by linarith⟩) hi
    · exact h2 i his
  · intro hx
    refine ⟨convexHull_mono (Set.image_mono fun i hi => ((hT i).1 hi).1) hx, ?_⟩
    have a := hull_le T v l M (fun i hi => ((hT i).1 hi).2.le) x hx
    have b := hull_le T v (-l) (-M) (fun i hi => by simp [((hT i).1 hi).2]) x hx
    simp at b
    linarith

theorem exposed {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (s T : Finset ι) (v : ι → Fin n → ℝ) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (M : ℝ)
    (h : ∀ i ∈ s, l (v i) ≤ M)
    (hT : ∀ i, i ∈ T ↔ i ∈ s ∧ l (v i) = M) (hne : T.Nonempty) :
    IsExposed ℝ (convexHull ℝ (v '' (s : Set ι))) (convexHull ℝ (v '' (T : Set ι))) := by
  intro _
  refine ⟨LinearMap.toContinuousLinearMap l, ?_⟩
  rw [← slice s T v l M h hT]
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hi, hM⟩ := (hT i).1 hi
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := hull_le s v l M h y hy
    simpa [hl] using this
  · rintro ⟨hx, hl⟩
    refine ⟨hx, le_antisymm (hull_le s v l M h x hx) ?_⟩
    have := hl (v i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    simpa [hM] using this

theorem dim_hull {n : ℕ} (s : Set (Fin n → ℝ)) :
    dim (convexHull ℝ s) = Module.finrank ℝ (vectorSpan ℝ s) := by
  unfold dim
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

theorem dim_le {ι : Type*} [DecidableEq ι] {n : ℕ} (T : Finset ι) (v : ι → Fin n → ℝ) (m : ℕ)
    (h1 : T.Nonempty) (h : T.card ≤ m + 1) :
    dim (convexHull ℝ (v '' (T : Set ι))) ≤ m := by
  classical
  rw [dim_hull]
  have h2 : T.card = (T.card - 1) + 1 := by have := h1.card_pos; omega
  have := finrank_vectorSpan_image_finset_le ℝ v T h2
  rw [Finset.coe_image] at this
  omega

theorem le_dim {ι : Type*} [DecidableEq ι] {n : ℕ} (T : Finset ι) (v : ι → Fin n → ℝ) (i j : ι)
    (hi : i ∈ T) (hj : j ∈ T) (hij : v i ≠ v j) :
    1 ≤ dim (convexHull ℝ (v '' (T : Set ι))) := by
  rw [dim_hull]
  have hm : v i -ᵥ v j ∈ vectorSpan ℝ (v '' (T : Set ι)) :=
    vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
  have : Nontrivial (vectorSpan ℝ (v '' (T : Set ι))) :=
    ⟨⟨⟨_, hm⟩, 0, fun h => hij (by simpa [sub_eq_zero] using congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- the closest point of a face, in terms of weights -/
theorem foot {n : ℕ} (F : Set (Fin n → ℝ)) (p : Fin n → ℝ) (hp : p ∈ F)
    (h : ∀ q ∈ affineSpan ℝ F, p ⬝ᵥ p ≤ q ⬝ᵥ q) : ∀ v ∈ F, p ⬝ᵥ v = p ⬝ᵥ p := by
  intro v hv
  have h1 : ∀ r : ℝ, 0 ≤ ((v - p) ⬝ᵥ (v - p)) * (r * r) + (2 * (p ⬝ᵥ (v - p))) * r + 0 := by
    intro r
    have hm : AffineMap.lineMap p v r ∈ affineSpan ℝ F :=
      AffineMap.lineMap_mem r (subset_affineSpan ℝ F hp) (subset_affineSpan ℝ F hv)
    have := h _ hm
    rw [AffineMap.lineMap_apply] at this
    simp only [vsub_eq_sub, vadd_eq_add, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at this
    rw [dotProduct_comm (v - p) p] at this
    linarith
  have h2 := discrim_le_zero h1
  unfold discrim at h2
  have h3 : p ⬝ᵥ (v - p) = 0 := by nlinarith [sq_nonneg (p ⬝ᵥ (v - p))]
  rw [dotProduct_sub] at h3
  linarith

/-- the six vertices -/
def vz : Fin 6 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, -1, -1, 3], ![0, 0, 0, 1], ![0, 0, 0, -1]]

def v (k : Fin 6) : Fin 4 → ℝ := toReal (vz k)

def P : Set (Fin 4 → ℝ) := convexHull ℝ (v '' ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)))

theorem toReal_dot {n : ℕ} (a b : Fin n → ℤ) : toReal a ⬝ᵥ toReal b = ((a ⬝ᵥ b : ℤ) : ℝ) := by
  simp [toReal, dotProduct]

def lin {n : ℕ} (m : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := m ⬝ᵥ x
  map_add' x y := dotProduct_add m x y
  map_smul' r x := dotProduct_smul r m x

@[simp] theorem lin_apply {n : ℕ} (m x : Fin n → ℝ) : lin m x = m ⬝ᵥ x := rfl

theorem zero_mem : (0 : Fin 4 → ℝ) ∈ interior P := by
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Set.Ioo (-1/32 : ℝ) (1/32)), ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo), ?_⟩
  · intro x hx
    have h : ∀ i, -1/32 < x i ∧ x i < 1/32 := fun i => hx i (Set.mem_univ i)
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    unfold P
    rw [hull_iff]
    refine ⟨![1/8 + x 0, 1/8 + x 1, 1/8 + x 2, 1/8, (1/8 + x 3 - (x 0 + x 1 + x 2)) / 2,
      (7/8 - x 3 - (x 0 + x 1 + x 2)) / 2], ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · intro i hi; exact absurd (Finset.mem_univ i) hi
    · simp [Fin.sum_univ_succ]; ring
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_succ, v, vz, toReal] <;> ring
  · intro i _
    constructor <;> norm_num

theorem dim_P : dim P = 4 := by
  have h : affineSpan ℝ (interior P) = ⊤ := isOpen_interior.affineSpan_eq_top ⟨0, zero_mem⟩
  have h2 : affineSpan ℝ P = ⊤ := by
    rw [eq_top_iff, ← h]
    exact affineSpan_mono ℝ interior_subset
  unfold dim
  rw [← direction_affineSpan, h2, AffineSubspace.direction_top, finrank_top]
  simp

def f (i : Fin 4) (s : Bool) (j : Fin 4) : Fin 6 :=
  if j = i then (if s then 4 else 5) else Fin.castLE (by norm_num) j

theorem classify : ∀ T : Finset (Fin 6), ¬ (4 ∈ T ∧ 5 ∈ T) →
    ¬ (0 ∈ T ∧ 1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) → 4 ≤ T.card →
    ∃ i s, T = Finset.univ.image (f i s) := by
  decide +kernel

def M (i : Fin 4) (s : Bool) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun j => vz (f i s j)

theorem det_M : ∀ i s, (M i s).det = 1 ∨ (M i s).det = -1 := by
  decide +kernel

theorem unit_M (i s) : IsUnit (M i s).det := by
  rcases det_M i s with h | h <;> rw [h] <;> simp

theorem basis_M (i s) : ∃ b : Module.Basis (Fin 4) ℤ (Fin 4 → ℤ), ∀ j, b j = vz (f i s j) := by
  have hu : IsUnit (M i s)ᵀ.det := by rw [det_transpose]; exact unit_M i s
  refine ⟨(Pi.basisFun ℤ (Fin 4)).map
    (Matrix.toLinearEquiv' (M i s)ᵀ ((M i s)ᵀ.invertibleOfIsUnitDet hu)), fun j => ?_⟩
  ext k
  simp [Matrix.toLinearEquiv', M]
  rfl

theorem extreme_M (i s) :
    (convexHull ℝ (v '' ((Finset.univ.image (f i s) : Finset (Fin 6)) : Set (Fin 6)))).extremePoints ℝ
      = Set.range (fun j => v (f i s j)) := by
  apply Set.Subset.antisymm
  · refine extremePoints_convexHull_subset.trans ?_
    rintro _ ⟨k, hk, rfl⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hk
    obtain ⟨j, rfl⟩ := hk
    exact ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    set g : Fin 4 → ℤ := fun k => (M i s)⁻¹ k j with hg
    have hval : ∀ k, lin (toReal g) (v (f i s k)) = if k = j then 1 else 0 := by
      intro k
      have h1 : M i s * (M i s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (unit_M i s)
      have h2 : g ⬝ᵥ vz (f i s k) = (M i s * (M i s)⁻¹) k j := by
        rw [Matrix.mul_apply, dotProduct_comm]; rfl
      rw [lin_apply, v, toReal_dot, h2, h1, Matrix.one_apply]
      split_ifs <;> simp
    have hE := (exposed (Finset.univ.image (f i s)) {f i s j} v (lin (toReal g)) 1 ?_ ?_
      (Finset.singleton_nonempty _)).isExtreme
    · rw [Finset.coe_singleton, Set.image_singleton, convexHull_singleton, isExtreme_singleton] at hE
      exact hE
    · intro k hk
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hk
      rw [hval]; split_ifs <;> norm_num
    · intro k
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hval, if_pos rfl]⟩
      · rintro ⟨hk, h1⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hk
        rw [hval] at h1
        by_cases h : a = j
        · rw [h]
        · simp [h] at h1

theorem smooth : IsSmoothFano P := by
  refine ⟨⟨Finset.univ.image vz, ?_⟩, zero_mem, ?_⟩
  · unfold P
    rw [Finset.coe_image, Set.image_image]
    rfl
  · intro F hF hne hd
    obtain ⟨l, hl⟩ := hF hne
    obtain ⟨x0, hx0⟩ := hne
    have hx0' := hx0
    rw [hl] at hx0'
    have hP : ∀ k, v k ∈ P := fun k => subset_convexHull ℝ _ ⟨k, by simp, rfl⟩
    have ha : ∀ k, l (v k) ≤ l x0 := fun k => hx0'.2 _ (hP k)
    have r1 : l (v 5) = - l (v 4) := by
      rw [← map_neg]; congr 1; ext i; fin_cases i <;> simp [v, vz, toReal]
    have r2 : l (v 0) + l (v 1) + l (v 2) + l (v 3) = 3 * l (v 4) := by
      rw [← map_add, ← map_add, ← map_add, ← smul_eq_mul, ← map_smul]
      congr 1; ext i; fin_cases i <;> simp [v, vz, toReal]
    have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3
    have a4 := ha 4; have a5 := ha 5
    classical
    set T : Finset (Fin 6) := Finset.univ.filter (fun k => l (v k) = l x0) with hT
    have hFT : F = convexHull ℝ (v '' (T : Set (Fin 6))) := by
      rw [← slice Finset.univ T v (l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (l x0) (fun k _ => ha k)
        (fun k => by simp [hT]), hl]
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, le_antisymm (hx0'.2 _ h1) (h2 _ hx0'.1)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun y hy => ?_⟩
        have h2' : l x = l x0 := h2
        rw [h2']; exact hx0'.2 _ hy
    have hM : 0 < l x0 := by
      by_contra hcon
      have hTu : T = Finset.univ := by
        ext k
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases k <;> simp <;> linarith
      have : F = P := by rw [hFT, hTu]; rfl
      rw [this, dim_P] at hd
      omega
    have hmem : ∀ k, k ∈ T ↔ l (v k) = l x0 := fun k => by simp [hT]
    have hTn : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [hFT, h] at hx0
      simp at hx0
    obtain ⟨i, s, his⟩ := classify T
      (by rw [hmem, hmem]; rintro ⟨h1, h2⟩; linarith)
      (by simp only [hmem]; rintro ⟨h1, h2, h3, h4⟩; linarith)
      (by
        by_contra hc
        have := dim_le T v 2 hTn (by omega)
        rw [← hFT] at this
        omega)
    obtain ⟨b, hb⟩ := basis_M i s
    refine ⟨b, ?_⟩
    rw [hFT, his, extreme_M]
    simp only [hb]
    rfl

theorem tri (a b c d e f : ℤ) (h1 : 1 ≤ d + e - 2*a) (h2 : 1 ≤ d + f - 2*b) (h3 : 1 ≤ e + f - 2*c)
  (k1 : 2*d ≤ a + b + 1) (k2 : 2*e ≤ a + c + 1) (k3 : 2*f ≤ b + c + 1) : False := by
  have x1 : d + e - 2*a = 1 := by linarith
  have x2 : d + f - 2*b = 1 := by linarith
  have x3 : e + f - 2*c = 1 := by linarith
  omega
/-- core arithmetic -/
theorem core (H : Fin 4 → Fin 4 → ℤ) (t : Fin 4 → ℤ) (hs : ∀ i j, H i j = H j i)
  (h0 : ∀ i j, 0 ≤ H i j) (hd : ∀ i, 1 ≤ H i i) (ht : ∀ i, 0 ≤ t i)
  (h1 : ∀ i, ∑ j, H i j * t j = 1) (h2 : ∀ i, 3 * H i i ≤ ∑ j, H i j)
  (h3 : ∀ i j, i ≠ j → 1 ≤ H i i + H j j - 2 * H i j) : False := by
  have key : ∀ i j, H i j * t j ≤ 1 := by
    intro i j
    rw [← h1 i]
    exact Finset.single_le_sum (f := fun j => H i j * t j) (fun k _ => mul_nonneg (h0 i k) (ht k)) (Finset.mem_univ j)
  have t1 : ∀ i, t i = 0 ∨ (t i = 1 ∧ H i i = 1) := by
    intro i
    have a := key i i; have b := hd i; have c := ht i
    rcases eq_or_lt_of_le c with h | h
    · left; exact h.symm
    · right; constructor <;> nlinarith
  simp only [Fin.sum_univ_four] at h1 h2
  have s01 := hs 0 1; have s02 := hs 0 2; have s03 := hs 0 3
  have s12 := hs 1 2; have s13 := hs 1 3; have s23 := hs 2 3
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  have c01 := h3 0 1 (by decide); have c02 := h3 0 2 (by decide); have c03 := h3 0 3 (by decide)
  have c12 := h3 1 2 (by decide); have c13 := h3 1 3 (by decide); have c23 := h3 2 3 (by decide)
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; have d3 := hd 3
  rcases t1 0 with e0 | ⟨e0, f0⟩ <;> rcases t1 1 with e1 | ⟨e1, f1⟩ <;>
    rcases t1 2 with e2 | ⟨e2, f2⟩ <;> rcases t1 3 with e3 | ⟨e3, f3⟩ <;>
    simp only [e0, e1, e2, e3, mul_zero, mul_one] at a0 a1 a2 a3 <;>
    first
    | omega
    | (exact tri (H 1 0) (H 2 0) (H 2 1) (H 0 0) (H 1 1) (H 2 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

def ui (φ : SpecialLinearGroup (Fin 4) ℤ) (k : Fin 6) : Fin 4 → ℤ :=
  (φ : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ vz k

def u (φ : SpecialLinearGroup (Fin 4) ℤ) (k : Fin 6) : Fin 4 → ℝ := toReal (ui φ k)

theorem inv_mul_coe (φ : SpecialLinearGroup (Fin 4) ℤ) :
    ((φ⁻¹ : SpecialLinearGroup (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) *
      (φ : Matrix (Fin 4) (Fin 4) ℤ) = 1 :=
  congrArg Subtype.val (inv_mul_cancel φ)

theorem map_toReal (φ : SpecialLinearGroup (Fin 4) ℤ) (x : Fin 4 → ℤ) :
    (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ toReal x =
      toReal ((φ : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ x) := by
  ext i
  simp [toReal, mulVec, dotProduct]

theorem image_P (φ : SpecialLinearGroup (Fin 4) ℤ) :
    (fun x => (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) '' P =
      convexHull ℝ (u φ '' ((Finset.univ : Finset (Fin 6)) : Set (Fin 6))) := by
  have h := LinearMap.image_convexHull
    ((φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ)).mulVecLin
    (v '' ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)))
  rw [Set.image_image] at h
  have e : ∀ k, ((φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ)).mulVecLin (v k) = u φ k :=
    fun k => map_toReal φ (vz k)
  simp only [e] at h
  exact h

/-- the functional `m` in the new coordinates -/
def pull (φ : SpecialLinearGroup (Fin 4) ℤ) (m : Fin 4 → ℤ) : Fin 4 → ℤ :=
  m ᵥ* ((φ⁻¹ : SpecialLinearGroup (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ)

theorem pull_ui (φ : SpecialLinearGroup (Fin 4) ℤ) (m : Fin 4 → ℤ) (k : Fin 6) :
    pull φ m ⬝ᵥ ui φ k = m ⬝ᵥ vz k := by
  unfold pull ui
  rw [dotProduct_mulVec, vecMul_vecMul, inv_mul_coe, vecMul_one]

theorem u_ne (φ : SpecialLinearGroup (Fin 4) ℤ) (i j : Fin 6) (h : vz i ≠ vz j) :
    u φ i ≠ u φ j := by
  intro h1
  have h2 : ui φ i = ui φ j := by
    ext k
    have := congrFun h1 k
    simpa [u, toReal] using this
  apply h
  have h3 := congrArg (fun x => ((φ⁻¹ : SpecialLinearGroup (Fin 4) ℤ) :
    Matrix (Fin 4) (Fin 4) ℤ) *ᵥ x) h2
  simp only [ui, mulVec_mulVec, inv_mul_coe, one_mulVec] at h3
  exact h3

theorem face (φ : SpecialLinearGroup (Fin 4) ℤ)
    (hS : IsSphereLike ((fun x => (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) '' P))
    (m : Fin 4 → ℤ) (c : ℤ) (T : Finset (Fin 6)) (h1 : ∀ k, m ⬝ᵥ vz k ≤ c)
    (h2 : ∀ k, k ∈ T ↔ m ⬝ᵥ vz k = c) (i j : Fin 6) (hi : i ∈ T) (hj : j ∈ T)
    (hij : vz i ≠ vz j) (hc : T.card ≤ 4) :
    ∃ w : Fin 6 → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ T → w k = 0) ∧ ∑ k, w k = 1 ∧
      ∀ k ∈ T, (∑ a, w a • u φ a) ⬝ᵥ u φ k =
        (∑ a, w a • u φ a) ⬝ᵥ (∑ a, w a • u φ a) := by
  rw [image_P] at hS
  have hv : ∀ k, lin (toReal (pull φ m)) (u φ k) = ((m ⬝ᵥ vz k : ℤ) : ℝ) := by
    intro k
    rw [lin_apply, u, toReal_dot, pull_ui]
  have hE := exposed Finset.univ T (u φ) (lin (toReal (pull φ m))) (c : ℝ)
    (fun k _ => by rw [hv]; exact_mod_cast h1 k)
    (fun k => by rw [hv, h2]; simp) ⟨i, hi⟩
  obtain ⟨p, hp, hq⟩ := hS _ hE (le_dim T (u φ) i j hi hj (u_ne φ i j hij))
    (by have := dim_le T (u φ) 3 ⟨i, hi⟩ (by omega); omega)
  have hf := foot _ p hp hq
  obtain ⟨w, w1, w2, w3, w4⟩ := (hull_iff T (u φ) p).1 hp
  refine ⟨w, w1, w2, w3, fun k hk => ?_⟩
  rw [w4]
  exact hf _ (subset_convexHull ℝ _ ⟨k, hk, rfl⟩)

/-- the functionals of the four facets that contain the fifth vertex -/
def l : Fin 4 → Fin 4 → ℤ := ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 1]]

/-- the index of the vertex `w_i` -/
def ix (i : Fin 4) : Fin 6 := Fin.castLE (by norm_num) i

theorem rel (φ : SpecialLinearGroup (Fin 4) ℤ) :
    ui φ 0 + ui φ 1 + ui φ 2 + ui φ 3 = 3 • ui φ 4 := by
  unfold ui
  rw [← mulVec_add, ← mulVec_add, ← mulVec_add, ← mulVec_smul]
  congr 1
  decide

theorem relu (φ : SpecialLinearGroup (Fin 4) ℤ) :
    u φ 0 + u φ 1 + u φ 2 + u φ 3 = (3 : ℝ) • u φ 4 := by
  ext i
  have := congrFun (rel φ) i
  simp only [Pi.add_apply, Pi.smul_apply, u, toReal, smul_eq_mul, nsmul_eq_mul] at this ⊢
  exact_mod_cast this

theorem span (φ : SpecialLinearGroup (Fin 4) ℤ) (r : Fin 4 → ℝ) (h0 : r ⬝ᵥ u φ 0 = 0)
    (h1 : r ⬝ᵥ u φ 1 = 0) (h2 : r ⬝ᵥ u φ 2 = 0) (h4 : r ⬝ᵥ u φ 4 = 0) : r = 0 := by
  set A := (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) with hA
  have e : ∀ k, r ⬝ᵥ u φ k = (r ᵥ* A) ⬝ᵥ v k := by
    intro k
    rw [← dotProduct_mulVec, v, map_toReal]; rfl
  rw [e] at h0 h1 h2 h4
  have hz : r ᵥ* A = 0 := by
    ext i
    fin_cases i
    · simpa [dotProduct, Fin.sum_univ_succ, v, vz, toReal] using h0
    · simpa [dotProduct, Fin.sum_univ_succ, v, vz, toReal] using h1
    · simpa [dotProduct, Fin.sum_univ_succ, v, vz, toReal] using h2
    · simpa [dotProduct, Fin.sum_univ_succ, v, vz, toReal] using h4
  have hdet : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have : A.det = ((φ : Matrix (Fin 4) (Fin 4) ℤ).det : ℝ) := by
      rw [hA]; exact (Int.cast_det _).symm
    rw [this, φ.2]; simp
  exact Matrix.vecMul_injective_of_isUnit hdet (by simpa using hz)

theorem span' (φ : SpecialLinearGroup (Fin 4) ℤ) (i : Fin 4) (r : Fin 4 → ℝ)
    (h : ∀ j, j ≠ i → r ⬝ᵥ u φ (ix j) = 0) (h4 : r ⬝ᵥ u φ 4 = 0) : r = 0 := by
  have hr : r ⬝ᵥ u φ 0 + r ⬝ᵥ u φ 1 + r ⬝ᵥ u φ 2 + r ⬝ᵥ u φ 3 = 0 := by
    rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, relu, dotProduct_smul, h4]; simp
  have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3
  change 0 ≠ i → r ⬝ᵥ u φ 0 = 0 at g0
  change 1 ≠ i → r ⬝ᵥ u φ 1 = 0 at g1
  change 2 ≠ i → r ⬝ᵥ u φ 2 = 0 at g2
  change 3 ≠ i → r ⬝ᵥ u φ 3 = 0 at g3
  fin_cases i <;> simp at g0 g1 g2 g3 <;> apply span φ r <;> linarith

theorem ix_ne : ∀ i, vz (ix i) ≠ vz 4 := by decide

theorem facetVals : ∀ i k, l i ⬝ᵥ vz k ≤ 1 := by decide

theorem facetCard : ∀ i, (Finset.univ.filter (fun k => l i ⬝ᵥ vz k = 1)).card ≤ 4 := by decide

theorem l_ix : ∀ i j, l i ⬝ᵥ vz (ix j) = if i = j then 0 else 1 := by decide

theorem l_four : ∀ i, l i ⬝ᵥ vz 4 = 1 := by decide

theorem l_five : ∀ i, l i ⬝ᵥ vz 5 = -1 := by decide

theorem sum6 {β : Type*} [AddCommMonoid β] (g : Fin 6 → β) :
    ∑ k, g k = ∑ j, g (ix j) + g 4 + g 5 := by
  simp only [Fin.sum_univ_succ, ix]
  simp [add_assoc]

def H (φ : SpecialLinearGroup (Fin 4) ℤ) (i j : Fin 4) : ℤ := pull φ (l i) ⬝ᵥ pull φ (l j)

theorem self_pos (a : Fin 4 → ℤ) (h : a ≠ 0) : 1 ≤ a ⬝ᵥ a := by
  have h1 : a ⬝ᵥ a ≠ 0 := fun h' => h (dotProduct_self_eq_zero.1 h')
  have h2 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  omega

theorem facet (φ : SpecialLinearGroup (Fin 4) ℤ)
    (hS : IsSphereLike ((fun x => (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) '' P))
    (i : Fin 4) (hd : 1 ≤ H φ i i) :
    (∀ j, 0 ≤ H φ i j) ∧ 3 * H φ i i ≤ ∑ j, H φ i j := by
  set T := Finset.univ.filter (fun k => l i ⬝ᵥ vz k = 1) with hT
  have hT' : ∀ k, k ∈ T ↔ l i ⬝ᵥ vz k = 1 := fun k => by simp [hT]
  have h4 : (4 : Fin 6) ∈ T := by rw [hT', l_four]
  obtain ⟨j0, hj0⟩ : ∃ j : Fin 4, j ≠ i := exists_ne i
  have hj : ∀ j, j ≠ i → ix j ∈ T := fun j h => by rw [hT', l_ix, if_neg h.symm]
  obtain ⟨w, w1, w2, w3, w4⟩ := face φ hS (l i) 1 T (facetVals i) hT' (ix j0) 4 (hj j0 hj0) h4
    (ix_ne j0) (facetCard i)
  set p := ∑ a, w a • u φ a with hp
  set q := p ⬝ᵥ p with hq
  have hdu : ∀ j k, toReal (pull φ (l j)) ⬝ᵥ u φ k = ((l j ⬝ᵥ vz k : ℤ) : ℝ) := by
    intro j k; rw [u, toReal_dot, pull_ui]
  have hpd : p = q • toReal (pull φ (l i)) := by
    rw [← sub_eq_zero]
    apply span' φ i
    · intro j hji
      rw [sub_dotProduct, smul_dotProduct, hdu, w4 _ (hj j hji), (hT' _).1 (hj j hji)]; simp
    · rw [sub_dotProduct, smul_dotProduct, hdu, w4 _ h4, (hT' _).1 h4]; simp
  have hw5 : w 5 = 0 := w2 5 (by rw [hT', l_five]; norm_num)
  have hwi : w (ix i) = 0 := w2 _ (by rw [hT', l_ix, if_pos rfl]; norm_num)
  rw [sum6, hw5, add_zero] at w3
  have hdp : ∀ j, q * (H φ i j : ℝ) = 1 - w (ix j) := by
    intro j
    have e1 : toReal (pull φ (l j)) ⬝ᵥ p = q * (H φ i j : ℝ) := by
      rw [hpd, dotProduct_smul, toReal_dot, dotProduct_comm (pull φ (l j))]; rfl
    have e2 : toReal (pull φ (l j)) ⬝ᵥ p = ∑ k, w k * ((l j ⬝ᵥ vz k : ℤ) : ℝ) := by
      rw [hp, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, hdu]; rfl
    rw [← e1, e2, sum6, hw5, l_four, ← w3]
    simp only [l_ix]
    have : ∀ a, w (ix a) * (((if j = a then 0 else 1 : ℤ)) : ℝ) =
        w (ix a) - if j = a then w (ix a) else 0 := by
      intro a; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_sub_distrib]
    simp
    ring
  have hii := hdp i
  rw [hwi, sub_zero] at hii
  have hdR : (1 : ℝ) ≤ H φ i i := by exact_mod_cast hd
  have hform : ∀ j, (H φ i j : ℝ) = H φ i i * (1 - w (ix j)) := by
    intro j
    rw [← hdp j]
    linear_combination (- (H φ i j : ℝ)) * hii
  have hle : ∀ j, w (ix j) ≤ 1 := by
    intro j
    have := Finset.single_le_sum (f := fun j => w (ix j)) (fun a _ => w1 _) (Finset.mem_univ j)
    have := w1 4
    linarith
  constructor
  · intro j
    have : (0 : ℝ) ≤ H φ i j := by
      rw [hform]
      exact mul_nonneg (by linarith) (by linarith [hle j])
    exact_mod_cast this
  · have : (3 * H φ i i : ℝ) ≤ ∑ j, (H φ i j : ℝ) := by
      rw [Finset.sum_congr rfl fun j _ => hform j, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have := w1 4
      have e : ∑ j, w (ix j) = 1 - w 4 := by linarith
      rw [e]
      simp
      nlinarith
    exact_mod_cast this

def t (φ : SpecialLinearGroup (Fin 4) ℤ) (i : Fin 4) : ℤ := ui φ 4 ⬝ᵥ ui φ 4 - ui φ (ix i) ⬝ᵥ ui φ 4

/-- the functional exposing the edge from `w_i` to `e` -/
def m (i : Fin 4) : Fin 4 → ℤ := ∑ j, l j - l i

theorem edgeVals : ∀ i k, m i ⬝ᵥ vz k ≤ 3 := by decide

theorem edgeIff : ∀ i k, k ∈ ({ix i, 4} : Finset (Fin 6)) ↔ m i ⬝ᵥ vz k = 3 := by decide

theorem edge (φ : SpecialLinearGroup (Fin 4) ℤ)
    (hS : IsSphereLike ((fun x => (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) '' P))
    (i : Fin 4) : 0 ≤ t φ i := by
  have hi4 : ix i ≠ 4 := by revert i; decide
  obtain ⟨w, w1, w2, w3, w4⟩ := face φ hS (m i) 3 {ix i, 4} (edgeVals i) (edgeIff i) (ix i) 4
    (by simp) (by simp) (ix_ne i) (by rw [Finset.card_pair hi4]; norm_num)
  have e : ∀ {β : Type} [AddCommMonoid β] (g : Fin 6 → β),
      (∀ k, k ∉ ({ix i, 4} : Finset (Fin 6)) → g k = 0) → ∑ k, g k = g (ix i) + g 4 := by
    intro β _ g hg
    rw [← Finset.sum_pair hi4]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hg k hk)).symm
  rw [e _ w2] at w3
  rw [e (fun a => w a • u φ a) (fun k hk => by simp [w2 k hk])] at w4
  have h1 := w4 (ix i) (by simp)
  have h2 := w4 4 (by simp)
  have h3 := h1.trans h2.symm
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h3
  have sq : 0 ≤ (u φ (ix i) - u φ 4) ⬝ᵥ (u φ (ix i) - u φ 4) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub] at sq
  rw [dotProduct_comm (u φ 4) (u φ (ix i))] at sq h3
  have hp := mul_nonneg (w1 (ix i)) sq
  have hw : w 4 = 1 - w (ix i) := by linarith
  rw [hw] at h3
  have : (0 : ℝ) ≤ t φ i := by
    unfold t
    push_cast
    rw [← toReal_dot, ← toReal_dot]
    change 0 ≤ u φ 4 ⬝ᵥ u φ 4 - u φ (ix i) ⬝ᵥ u φ 4
    linarith
  exact_mod_cast this

theorem sum_t (φ : SpecialLinearGroup (Fin 4) ℤ) : ∑ i, t φ i = ui φ 4 ⬝ᵥ ui φ 4 := by
  have h : (ui φ 0 + ui φ 1 + ui φ 2 + ui φ 3) ⬝ᵥ ui φ 4 = 3 * (ui φ 4 ⬝ᵥ ui φ 4) := by
    rw [rel, smul_dotProduct]; simp
  simp only [add_dotProduct] at h
  rw [Fin.sum_univ_four]
  unfold t
  change _ - ui φ 0 ⬝ᵥ ui φ 4 + (_ - ui φ 1 ⬝ᵥ ui φ 4) + (_ - ui φ 2 ⬝ᵥ ui φ 4)
    + (_ - ui φ 3 ⬝ᵥ ui φ 4) = _
  linarith

theorem e_eq (φ : SpecialLinearGroup (Fin 4) ℤ) :
    u φ 4 = ∑ j, (t φ j : ℝ) • toReal (pull φ (l j)) := by
  have hdu : ∀ j k, toReal (pull φ (l j)) ⬝ᵥ u φ k = ((l j ⬝ᵥ vz k : ℤ) : ℝ) := by
    intro j k; rw [u, toReal_dot, pull_ui]
  have hs : ∑ i, (t φ i : ℝ) = u φ 4 ⬝ᵥ u φ 4 := by
    unfold u; rw [toReal_dot, ← sum_t]; push_cast; rfl
  have key : ∀ k, (∑ j, (t φ j : ℝ) • toReal (pull φ (l j))) ⬝ᵥ u φ k =
      ∑ j, (t φ j : ℝ) * ((l j ⬝ᵥ vz k : ℤ) : ℝ) := by
    intro k
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_dotProduct, hdu]; rfl
  have h4 : (u φ 4 - ∑ j, (t φ j : ℝ) • toReal (pull φ (l j))) ⬝ᵥ u φ 4 = 0 := by
    rw [sub_dotProduct, key]
    simp only [l_four]
    simp [hs]
  have hi : ∀ i, (u φ 4 - ∑ j, (t φ j : ℝ) • toReal (pull φ (l j))) ⬝ᵥ u φ (ix i) = 0 := by
    intro i
    rw [sub_dotProduct, key]
    simp only [l_ix]
    have : ∀ a, (t φ a : ℝ) * (((if a = i then 0 else 1 : ℤ)) : ℝ) =
        (t φ a : ℝ) - if a = i then (t φ a : ℝ) else 0 := by
      intro a; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_sub_distrib, hs]
    have ht : (t φ i : ℝ) = u φ 4 ⬝ᵥ u φ 4 - u φ (ix i) ⬝ᵥ u φ 4 := by
      unfold t u; rw [toReal_dot, toReal_dot]; push_cast; rfl
    simp [ht, dotProduct_comm]
  exact sub_eq_zero.1 (span' φ 0 _ (fun j _ => hi j) h4)

theorem h_one (φ : SpecialLinearGroup (Fin 4) ℤ) (i : Fin 4) : ∑ j, H φ i j * t φ j = 1 := by
  have h1 : toReal (pull φ (l i)) ⬝ᵥ u φ 4 = 1 := by
    rw [u, toReal_dot, pull_ui, l_four]; simp
  rw [e_eq, dotProduct_sum] at h1
  have h2 : ∑ j, ((H φ i j : ℝ) * t φ j) = 1 := by
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by
      rw [dotProduct_smul, toReal_dot, smul_eq_mul, mul_comm]; rfl
  exact_mod_cast h2

theorem not_sphereLike (φ : SpecialLinearGroup (Fin 4) ℤ) :
    ¬ IsSphereLike
      ((fun x => (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) '' P) := by
  intro hS
  have hd : ∀ i, 1 ≤ H φ i i := by
    intro i
    apply self_pos
    intro h
    have := pull_ui φ (l i) 4
    rw [h, l_four] at this
    simp at this
  refine core (H φ) (t φ) (fun i j => dotProduct_comm _ _) (fun i j => (facet φ hS i (hd i)).1 j) hd
    (edge φ hS) (h_one φ) (fun i => (facet φ hS i (hd i)).2) ?_
  intro i j hij
  have h1 : pull φ (l i) - pull φ (l j) ≠ 0 := by
    intro h
    have a := pull_ui φ (l i) (ix i)
    rw [sub_eq_zero.1 h, pull_ui, l_ix, l_ix, if_neg hij.symm, if_pos rfl] at a
    simp at a
  have h2 := self_pos _ h1
  simp only [sub_dotProduct, dotProduct_sub] at h2
  rw [dotProduct_comm (pull φ (l j)) (pull φ (l i))] at h2
  unfold H
  linarith

end OMA.P_mo_216280_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216280_c2.main) := by
  intro h
  obtain ⟨φ, hφ⟩ := h 4 OMA.P_mo_216280_c2.P OMA.P_mo_216280_c2.smooth
  exact OMA.P_mo_216280_c2.not_sphereLike φ hφ
