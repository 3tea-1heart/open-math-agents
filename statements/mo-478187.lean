import Mathlib

/-!
# Non-vanishing of a "push-forward" Fourier–Harish-Chandra transform on a compact set

Source: https://mathoverflow.net/questions/478187
Credit: @davidsd

Formalization of MathOverflow 478187 for the main case of interest `G = O(n, m)`,
`K = O(n) × O(m)`, `H = O(n)` with integers `n > m ≥ 1`:
- `Onm n m` is the indefinite orthogonal group `O(n, m) ⊂ GL_{n+m}(ℝ)` preserving
  `J n m = diag(I_n, -I_m)`.
- `KSubgroup n m` is the maximal compact subgroup `K = O(n) × O(m) = {g ∈ O(n, m) | gᵀ g = I}`.
- `v₀ n m ∈ M_{(n+m) × m}(ℝ) ≃ ℝ^{(n+m)m}` is the frame `(0_{n × m}; I_m)` whose stabilizer
  in `O(n, m)` is `H = O(n) × {I_m} ⊂ K` and whose orbit `X = G · v₀ = {V | Vᵀ J V = -I_m}`
  is a closed subvariety.
- `iwasawaH` is the Iwasawa `a`-projection `H : O(n, m) → ℝ^m` computed via Gram determinants
  on the maximal isotropic flag `u_1, …, u_m` (`u_j = (e_j + e_{n+j}) / √2`).
- `sphericalFn` is the Harish-Chandra spherical function
  `φ_λ(g) = ∫_{k ∈ K} exp(∑_j (i λ_j - ρ_j) H_j(g k)) dk`, where `ρ_j = (n + m)/2 - j` is the
  half-sum of positive restricted roots of `O(n, m)` and `dk` is the normalized Haar measure on `K`.
- Given any Haar measure `μG` on `O(n, m)` and any compact set `C ⊂ ℂ^m ≃ a*_ℂ`, we ask whether
  there exists a compactly supported smooth function `s ∈ C_c^∞(M_{(n+m) × m}(ℝ), ℂ)` (restricting
  to `C_c^∞(X)`) whose push-forward Fourier–Harish-Chandra transform
  `s̃(λ) = ∫_G s(g⁻¹ · v₀) φ_{-λ}(g) dμG(g)` has no zero on `C`.
-/

namespace OMA.S_mo_478187

open MeasureTheory Matrix
open scoped BigOperators

/-- The indefinite signature matrix `diag(I_n, -I_m)` on `ℝ^{n+m}`. -/
def J (n m : ℕ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.diagonal fun i => if i.val < n then (1 : ℝ) else -1

/-- The indefinite orthogonal group `O(n, m) = {g ∈ M_{n+m}(ℝ) | gᵀ J g = J}`. -/
def Onm (n m : ℕ) : Submonoid (Matrix (Fin (n + m)) (Fin (n + m)) ℝ) where
  carrier := {g | gᵀ * J n m * g = J n m}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change (a * b)ᵀ * J n m * (a * b) = J n m
    calc (a * b)ᵀ * J n m * (a * b)
        = bᵀ * (aᵀ * J n m * a) * b := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = bᵀ * J n m * b := by rw [ha]
      _ = J n m := hb

instance instGroupOnm (n m : ℕ) : Group (Onm n m) where
  inv g := ⟨J n m * g.1ᵀ * J n m, by
    have hJsq : J n m * J n m = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [J, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs <;> norm_num
      · simp [J, hij]
    have hJtr : (J n m)ᵀ = J n m := by
      simp [J]
    have hleft : (J n m * g.1ᵀ * J n m) * g.1 = 1 := by
      calc (J n m * g.1ᵀ * J n m) * g.1
          = J n m * (g.1ᵀ * J n m * g.1) := by simp only [Matrix.mul_assoc]
        _ = J n m * J n m := by rw [g.2]
        _ = 1 := hJsq
    have hright : g.1 * (J n m * g.1ᵀ * J n m) = 1 := mul_eq_one_comm.mp hleft
    have hgJgT : g.1 * J n m * g.1ᵀ = J n m := by
      calc g.1 * J n m * g.1ᵀ
          = g.1 * J n m * g.1ᵀ * (J n m * J n m) := by rw [hJsq, Matrix.mul_one]
        _ = (g.1 * (J n m * g.1ᵀ * J n m)) * J n m := by simp only [Matrix.mul_assoc]
        _ = 1 * J n m := by rw [hright]
        _ = J n m := Matrix.one_mul _
    change (J n m * g.1ᵀ * J n m)ᵀ * J n m * (J n m * g.1ᵀ * J n m) = J n m
    calc (J n m * g.1ᵀ * J n m)ᵀ * J n m * (J n m * g.1ᵀ * J n m)
        = (J n m)ᵀ * g.1 * (J n m)ᵀ * J n m * (J n m * g.1ᵀ * J n m) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = J n m * g.1 * (J n m * J n m) * (J n m * g.1ᵀ * J n m) := by
            rw [hJtr]; simp only [Matrix.mul_assoc]
      _ = J n m * (g.1 * J n m * g.1ᵀ) * J n m := by
            rw [hJsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = J n m * J n m * J n m := by rw [hgJgT]
      _ = J n m := by rw [hJsq, Matrix.one_mul]⟩
  inv_mul_cancel g := by
    apply Subtype.ext
    change (J n m * g.1ᵀ * J n m) * g.1 = 1
    have hJsq : J n m * J n m = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [J, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs <;> norm_num
      · simp [J, hij]
    calc (J n m * g.1ᵀ * J n m) * g.1
        = J n m * (g.1ᵀ * J n m * g.1) := by simp only [Matrix.mul_assoc]
      _ = J n m * J n m := by rw [g.2]
      _ = 1 := hJsq

instance instIsTopologicalGroupOnm (n m : ℕ) : IsTopologicalGroup (Onm n m) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have htr : Continuous (fun A : Matrix (Fin (n + m)) (Fin (n + m)) ℝ => Aᵀ) :=
      continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
    exact (continuous_const.mul (htr.comp continuous_subtype_val)).mul continuous_const

instance instLocallyCompactSpaceOnm (n m : ℕ) : LocallyCompactSpace (Onm n m) := by
  let : LocallyCompactSpace (Matrix (Fin (n + m)) (Fin (n + m)) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin (n + m) → Fin (n + m) → ℝ))
  have htr : Continuous (fun A : Matrix (Fin (n + m)) (Fin (n + m)) ℝ => Aᵀ) :=
    continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
  have hclosed : IsClosed (Onm n m : Set (Matrix (Fin (n + m)) (Fin (n + m)) ℝ)) :=
    isClosed_eq ((htr.mul continuous_const).mul continuous_id) continuous_const
  exact hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace

instance instMeasurableSpaceOnm (n m : ℕ) : MeasurableSpace (Onm n m) := borel (Onm n m)

instance instBorelSpaceOnm (n m : ℕ) : BorelSpace (Onm n m) := ⟨rfl⟩

/-- The maximal compact subgroup `K = O(n) × O(m) = {g ∈ O(n, m) | gᵀ g = I}`. -/
def KSubgroup (n m : ℕ) : Subgroup (Onm n m) where
  carrier := {g | g.1ᵀ * g.1 = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change (a.1 * b.1)ᵀ * (a.1 * b.1) = 1
    calc (a.1 * b.1)ᵀ * (a.1 * b.1)
        = b.1ᵀ * (a.1ᵀ * a.1) * b.1 := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = b.1ᵀ * 1 * b.1 := by rw [ha]
      _ = 1 := by rw [Matrix.mul_one, hb]
  inv_mem' := fun {g} hg => by
    change (g⁻¹ : Onm n m).1ᵀ * (g⁻¹ : Onm n m).1 = 1
    have hleft : g.1ᵀ * g.1 = 1 := hg
    have hright : g.1 * g.1ᵀ = 1 := mul_eq_one_comm.mp hleft
    have hinv : (g⁻¹ : Onm n m).1 = g.1ᵀ := by
      have h1 : (g⁻¹ : Onm n m).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
      calc (g⁻¹ : Onm n m).1 = (g⁻¹ : Onm n m).1 * (g.1 * g.1ᵀ) := by rw [hright, Matrix.mul_one]
        _ = ((g⁻¹ : Onm n m).1 * g.1) * g.1ᵀ := by rw [Matrix.mul_assoc]
        _ = g.1ᵀ := by rw [h1, Matrix.one_mul]
    rw [hinv, Matrix.transpose_transpose, hright]

instance instCompactSpaceKSubgroup (n m : ℕ) : CompactSpace (KSubgroup n m) := by
  have htr : Continuous (fun A : Matrix (Fin (n + m)) (Fin (n + m)) ℝ => Aᵀ) :=
    continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
  let S : Set (Matrix (Fin (n + m)) (Fin (n + m)) ℝ) :=
    {A | Aᵀ * J n m * A = J n m ∧ Aᵀ * A = 1}
  have hS_closed : IsClosed S :=
    (isClosed_eq ((htr.mul continuous_const).mul continuous_id) continuous_const).inter
      (isClosed_eq (htr.mul continuous_id) continuous_const)
  let box : Set (Matrix (Fin (n + m)) (Fin (n + m)) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hS_sub : S ⊆ box := by
    intro A hA i _ j _
    have hdiag : (Aᵀ * A) j j = 1 := by rw [hA.2, Matrix.one_apply_eq]
    have hsum : ∑ k : Fin (n + m), (A k j) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using hdiag
    have hsq : (A i j) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => (A k j) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le.mp (by nlinarith [sq_abs (A i j), abs_nonneg (A i j)])
  have hS_compact : IsCompact S := hbox.of_isClosed_subset hS_closed hS_sub
  have heq : (KSubgroup n m : Set (Onm n m)) = Subtype.val ⁻¹' S := by
    ext ⟨A, hA⟩
    simp only [SetLike.mem_coe, Set.mem_preimage, S, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩
  have hK_compact : IsCompact (KSubgroup n m : Set (Onm n m)) := by
    rw [heq]
    have hclosed_Onm : IsClosed (Onm n m : Set (Matrix (Fin (n + m)) (Fin (n + m)) ℝ)) :=
      isClosed_eq ((htr.mul continuous_const).mul continuous_id) continuous_const
    exact hclosed_Onm.isClosedEmbedding_subtypeVal.isCompact_preimage hS_compact
  exact isCompact_iff_compactSpace.mp hK_compact

/-- The normalized Haar probability measure on the compact group `K = O(n) × O(m)`. -/
noncomputable def haarK (n m : ℕ) : Measure (KSubgroup n m) :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (KSubgroup n m))

/-- The `j`-th orthonormal isotropic basis vector `u_j = (e_j + e_{n+j}) / √2` in `ℝ^{n+m}`. -/
noncomputable def uVec (n m : ℕ) (j : Fin m) : Fin (n + m) → ℝ :=
  fun i =>
    if i.val = j.val ∨ i.val = n + j.val then (Real.sqrt 2)⁻¹ else 0

/-- The `k × k` Euclidean Gram matrix of `(g u_0, …, g u_{k-1})` for `k ≤ m`. -/
noncomputable def gramMatrix (n m : ℕ) (g : Onm n m) (k : ℕ) (hk : k ≤ m) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b =>
    ∑ i : Fin (n + m),
      g.1.mulVec (uVec n m ⟨a.val, lt_of_lt_of_le a.isLt hk⟩) i *
      g.1.mulVec (uVec n m ⟨b.val, lt_of_lt_of_le b.isLt hk⟩) i

/-- The cumulative Iwasawa `a`-coordinate `H_1(g) + … + H_k(g) = (1/2) log det(Gram_k(g))`. -/
noncomputable def cumH (n m : ℕ) (g : Onm n m) (k : ℕ) (hk : k ≤ m) : ℝ :=
  (1 / 2 : ℝ) * Real.log (gramMatrix n m g k hk).det

/-- The `j`-th coordinate of the Iwasawa projection `H : O(n, m) → ℝ^m`. -/
noncomputable def iwasawaH (n m : ℕ) (g : Onm n m) (j : Fin m) : ℝ :=
  cumH n m g (j.val + 1) j.isLt - cumH n m g j.val (le_of_lt j.isLt)

/-- The half-sum of positive restricted roots `ρ_j = (n + m) / 2 - j` (1-indexed) of `O(n, m)`. -/
noncomputable def rho (n m : ℕ) (j : Fin m) : ℝ :=
  ((n + m : ℕ) : ℝ) / 2 - ((j.val + 1 : ℕ) : ℝ)

/-- The Harish-Chandra spherical function `φ_λ(g)` on `G = O(n, m)` with spectral parameter
`λ ∈ ℂ^m ≃ a*_ℂ`. -/
noncomputable def sphericalFn (n m : ℕ) (lam : Fin m → ℂ) (g : Onm n m) : ℂ :=
  ∫ k : KSubgroup n m,
    Complex.exp
      (∑ j : Fin m, (Complex.I * lam j - (rho n m j : ℂ)) * (iwasawaH n m (g * k.1) j : ℂ))
    ∂(haarK n m)

/-- The base point `v₀ = (0_{n × m}; I_m) ∈ M_{(n+m) × m}(ℝ)`, whose stabilizer in `O(n, m)`
is `H = O(n) × {I_m} ⊂ K = O(n) × O(m)` and whose orbit `X = G · v₀` is closed. -/
def v₀ (n m : ℕ) : Matrix (Fin (n + m)) (Fin m) ℝ :=
  Matrix.of fun i j => if i.val = n + j.val then (1 : ℝ) else 0

/-- Main theorem (MathOverflow 478187, `G = O(n, m)`, `H = O(n)`, `n > m ≥ 1`):
For every compact subset `C ⊂ ℂ^m ≃ a*_ℂ`, there exists a compactly supported smooth function
`s ∈ C_c^∞(M_{(n+m) × m}(ℝ), ℂ)` (restricting to `C_c^∞(X)`) whose push-forward
Fourier–Harish-Chandra transform `λ ↦ ∫_G s(g⁻¹ · v₀) φ_{-λ}(g) dμG(g)` has no zero on `C`. -/
theorem main :
    ∀ (n m : ℕ) (_hnm : m < n) (_hm : 1 ≤ m)
      (μG : Measure (Onm n m)) [μG.IsHaarMeasure]
      (C : Set (Fin m → ℂ)),
      IsCompact C →
      ∃ s : (Fin (n + m) → Fin m → ℝ) → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) s ∧
        HasCompactSupport s ∧
        ∀ lam ∈ C,
          (∫ g : Onm n m, s (fun i j => (g⁻¹.1 * v₀ n m) i j) * sphericalFn n m (-lam) g ∂μG) ≠ 0 := by
  sorry

end OMA.S_mo_478187
