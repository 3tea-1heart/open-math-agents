import OMAStatements.S_mo_33787

open OMA.S_mo_33787
open scoped Matrix UpperHalfPlane

private lemma one_period (z : ℂ) : (1 : ℂ) ∈ periodSpace z :=
  Submodule.subset_span (by simp)

private lemma self_period (z : ℂ) : z ∈ periodSpace z :=
  Submodule.subset_span (by simp)

private lemma period_le {x y : ℂ} (h : x ∈ periodSpace y) :
    periodSpace x ≤ periodSpace y := by
  apply Submodule.span_le.mpr
  exact Set.insert_subset_iff.mpr ⟨one_period y, Set.singleton_subset_iff.mpr h⟩

-- A nonreal element together with 1 is another basis of the same plane.
private lemma period_eq {x y : ℂ} (hx : x.im ≠ 0) (h : x ∈ periodSpace y) :
    periodSpace x = periodSpace y := by
  refine le_antisymm (period_le h) (period_le ?_)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
  have hb : b ≠ 0 := by
    intro hzero
    apply hx
    rw [← hab, hzero]
    simp
  apply ((periodSpace x).smul_mem_iff hb).mp
  have he : b • y = x - a • (1 : ℂ) := by rw [← hab, add_sub_cancel_left]
  rw [he]
  exact (periodSpace x).sub_mem (self_period x) ((periodSpace x).smul_mem a (one_period x))

private lemma quadratic_mul {w x y : ℂ} {d : ℕ} (hw : w ^ 2 = -(d : ℂ))
    (hx : x ∈ periodSpace w) (hy : y ∈ periodSpace w) : x * y ∈ periodSpace w := by
  have hd : -(d : ℂ) ∈ periodSpace w := by
    apply (periodSpace w).neg_mem
    simpa using (periodSpace w).smul_mem (d : ℚ) (one_period w)
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  refine (periodSpace w).add_mem ((periodSpace w).smul_mem a hy)
    ((periodSpace w).smul_mem b ?_)
  obtain ⟨c, e, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← sq, hw]
  exact (periodSpace w).add_mem ((periodSpace w).smul_mem c (self_period w))
    ((periodSpace w).smul_mem e hd)

-- Multipliers form a ring even when the period space itself is not a field.
private noncomputable def multipliers (V : Submodule ℚ ℂ) : Subring ℂ where
  carrier := {a | ∀ x ∈ V, a * x ∈ V}
  zero_mem' := by intro x _; simp
  one_mem' := by intro x hx; simpa using hx
  neg_mem' := by
    intro a ha x hx
    rw [neg_mul]
    exact V.neg_mem (ha x hx)
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact V.add_mem (ha x hx) (hb x hx)
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha _ (hb x hx)

private lemma entries {τ : ℍ} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : IsQuasiEnd τ M) (i j : Fin 3) : M i j ∈ multipliers (periodSpace τ) := by
  intro x hx
  have hv : ∀ k, (Pi.single j x : Fin 3 → ℂ) k ∈ periodSpace τ := by
    intro k
    by_cases he : k = j
    · simpa [he] using hx
    · simp [Pi.single_eq_of_ne he]
  have h := hM (Pi.single j x) hv i
  rw [Matrix.mulVec_single] at h
  exact h

private lemma multiplier_period {z a : ℂ} (ha : a ∈ multipliers (periodSpace z)) :
    a ∈ periodSpace z := by
  simpa using ha 1 (one_period z)

private lemma det_period {τ : ℍ} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : IsQuasiEnd τ M) : M.det ∈ periodSpace τ := by
  apply multiplier_period
  let R := multipliers (periodSpace τ)
  rw [Matrix.det_apply']
  exact R.sum_mem fun σ _ => R.mul_mem (intCast_mem R _)
    (R.prod_mem fun i _ => entries hM (σ i) i)

-- In dimension three the determinant recovers a generator of the quadratic field.
private lemma root_period {τ : ℍ} {d : ℕ} {w : ℂ} (hd : 0 < d)
    (hw : w ^ 2 = -(d : ℂ)) {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : IsQuasiEnd τ M) (h2 : M ^ 2 = (-(d : ℂ)) • 1) :
    w ∈ periodSpace τ := by
  have he : M.det ^ 2 = ((d : ℂ) * w) ^ 2 := by
    rw [← Matrix.det_pow, h2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_pow, hw]
    ring
  apply ((periodSpace τ).smul_mem_iff (show (d : ℚ) ≠ 0 by positivity)).mp
  rw [Rat.smul_def, Rat.cast_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · rw [← h]
    exact det_period hM
  · apply (periodSpace τ).neg_mem_iff.mp
    rw [← h]
    exact det_period hM

theorem OMA.solution : type_of% @OMA.S_mo_33787.main := by
  intro τ d hd
  dsimp only
  let w : ℂ := (Real.sqrt d : ℂ) * Complex.I
  have hw : w ^ 2 = -(d : ℂ) := by
    unfold w
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.I_sq]
    simp
  have him : w.im ≠ 0 := by
    unfold w
    rw [Complex.mul_I_im, Complex.ofReal_re]
    positivity
  have classify (ht : (τ : ℂ) ∈ periodSpace w) (M : Matrix (Fin 3) (Fin 3) ℂ) :
      IsQuasiEnd τ M ↔ ∀ i j, M i j ∈ periodSpace w := by
    have he := period_eq τ.coe_im_pos.ne' ht
    constructor
    · intro h i j
      rw [← he]
      exact multiplier_period (entries h i j)
    · intro h v hv i
      rw [he] at hv ⊢
      change (∑ j, M i j * v j) ∈ periodSpace w
      exact (periodSpace w).sum_mem fun j _ => quadratic_mul hw (h i j) (hv j)
  refine ⟨⟨?_, ?_⟩, classify⟩
  · rintro ⟨M, hM, h2⟩
    rw [period_eq him (root_period hd hw hM h2)]
    exact self_period τ
  · intro ht
    refine ⟨w • 1, (classify ht _).mpr ?_, ?_⟩
    · intro i j
      by_cases hij : i = j
      · simpa [hij] using self_period w
      · simp [hij]
    · rw [smul_pow, one_pow, hw]
