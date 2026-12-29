import OMAStatements.S_mo_451450_c2

namespace OMA.P_mo_451450_c2

open OMA.S_mo_451450_c2 ComplexConjugate

lemma exp_conj (d : ℕ) : (Complex.exp (2 * Real.pi * Complex.I / d))⁻¹
    = conj (Complex.exp (2 * Real.pi * Complex.I / d)) := by
  rw [← Complex.exp_neg, ← Complex.exp_conj]
  congr 1
  simp [neg_div, Complex.conj_ofNat]

lemma K_le_L (d : ℕ) : K d ≤ L d := by
  unfold K
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have h : Complex.exp (2 * Real.pi * Complex.I / d) ∈ L d :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  have e : ((Real.cos (2 * Real.pi / d) : ℝ) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I / d) + (Complex.exp (2 * Real.pi * Complex.I / d))⁻¹)
        / 2 := by
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    push_cast
    congr 3 <;> ring_nf
  rw [SetLike.mem_coe, e]
  exact div_mem (add_mem h (inv_mem h)) (ofNat_mem _ 2)

lemma L_fin (d : ℕ) (hd : 1 ≤ d) : FiniteDimensional ℚ (L d) := by
  have h := Complex.isPrimitiveRoot_exp d (by omega)
  exact IntermediateField.adjoin.finiteDimensional ((h.isIntegral hd).tower_top)

lemma conj_comm (d : ℕ) (hd : 1 ≤ d) (φ : L d →+* ℂ) (x : ℂ) (hx : x ∈ L d) :
    ∃ y : L d, (y : ℂ) = conj x ∧ φ y = conj (φ ⟨x, hx⟩) := by
  have hp := (Complex.isPrimitiveRoot_exp d (by omega)).pow_eq_one
  refine IntermediateField.adjoin_induction (F := ℚ)
    (p := fun x hx => ∃ y : L d, (y : ℂ) = conj x ∧ φ y = conj (φ ⟨x, hx⟩))
    ?_ ?_ ?_ ?_ ?_ hx
  · intro x hx'
    obtain rfl := Set.mem_singleton_iff.1 hx'
    have hm : Complex.exp (2 * Real.pi * Complex.I / d) ∈ L d :=
      IntermediateField.mem_adjoin_simple_self ℚ _
    refine ⟨(⟨_, hm⟩ : L d)⁻¹, ?_, ?_⟩
    · rw [← exp_conj]; rfl
    · rw [map_inv₀]
      apply Complex.inv_eq_conj
      apply Complex.norm_eq_one_of_pow_eq_one (n := d) _ (by omega)
      rw [← map_pow]
      have : (⟨_, hm⟩ : L d) ^ d = 1 := Subtype.ext hp
      rw [this, map_one]
  · intro q
    refine ⟨algebraMap ℚ (L d) q, ?_, ?_⟩
    · simp
    · have : (⟨algebraMap ℚ ℂ q, (L d).algebraMap_mem q⟩ : L d) = algebraMap ℚ (L d) q := rfl
      erw [this]
      simp
  · rintro x y hx hy ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a + b, by simp [ha, hb], ?_⟩
    rw [map_add, ha', hb', ← map_add, ← map_add]; rfl
  · rintro x hx ⟨a, ha, ha'⟩
    refine ⟨a⁻¹, by simp [ha], ?_⟩
    rw [map_inv₀, ha', ← map_inv₀, ← map_inv₀]; rfl
  · rintro x y hx hy ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a * b, by simp [ha, hb], ?_⟩
    rw [map_mul, ha', hb', ← map_mul, ← map_mul]; rfl

lemma entry_bound (d : ℕ) (hd : 1 ≤ d) (n : ℕ) (A : Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hA : ∀ i j, A.1 i j ∈ L d) (φ : L d →+* ℂ) (i j : Fin n) : ‖φ ⟨A.1 i j, hA i j⟩‖ ≤ 1 := by
  have hu : A.1 * star A.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1
  have h1 : ∑ k, A.1 i k * conj (A.1 i k) = 1 := by
    have := congrFun (congrFun hu i) i
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  choose y hy hy' using fun k => conj_comm d hd φ (A.1 i k) (hA i k)
  have h2 : ∑ k, (⟨A.1 i k, hA i k⟩ : L d) * y k = 1 := by
    apply Subtype.ext
    push_cast
    simp only [hy]
    exact h1
  have h3 := congrArg φ h2
  simp only [map_sum, map_mul, map_one, hy', Complex.mul_conj] at h3
  have h4 : ∑ k, Complex.normSq (φ ⟨A.1 i k, hA i k⟩) = 1 := by exact_mod_cast h3
  have h5 := Finset.single_le_sum (f := fun k => Complex.normSq (φ ⟨A.1 i k, hA i k⟩))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [h4] at h5
  simp only [Complex.normSq_eq_norm_sq] at h5
  nlinarith [norm_nonneg (φ ⟨A.1 i j, hA i j⟩)]

lemma fin_L (d : ℕ) (hd : 1 ≤ d) (n : ℕ) : (SUO n (L d)).Finite := by
  have := L_fin d hd
  have : NumberField (L d) := ⟨⟩
  have hS := (NumberField.Embeddings.finite_of_norm_le (L d) ℂ 1).image (fun x : L d => (x : ℂ))
  have hT := Set.Finite.pi' (fun _ : Fin n => Set.Finite.pi' (fun _ : Fin n => hS))
  refine (hT.preimage (f := fun A : Matrix.specialUnitaryGroup (Fin n) ℂ => A.1)
    Subtype.val_injective.injOn).subset ?_
  intro A hA i j
  refine ⟨⟨A.1 i j, (hA i j).1⟩, ⟨?_, fun φ => entry_bound d hd n A (fun i j => (hA i j).1) φ i j⟩,
    rfl⟩
  exact (isIntegral_algebraMap_iff (A := L d) (B := ℂ) Subtype.val_injective).1 (hA i j).2

lemma infinite_SU (n : ℕ) (hn : 2 ≤ n) : Infinite (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let v : Circle → Fin (m + 2) → ℂ := fun z => Fin.cons (z : ℂ) (Fin.cons (conj (z : ℂ)) 1)
  have hz : ∀ z : Circle, (z : ℂ) * conj (z : ℂ) = 1 := fun z => by
    rw [Complex.mul_conj]; simp
  have hv : ∀ z, Matrix.diagonal (v z) ∈ Matrix.specialUnitaryGroup (Fin (m + 2)) ℂ := by
    intro z
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simpa [v] using hz z
      · simpa [v, mul_comm] using hz z
      · simp [v]
    · rw [Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simpa [v] using hz z
  have : Infinite Circle := by
    have : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
      (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
    exact Infinite.of_injective _ Circle.argEquiv.symm.injective
  refine Infinite.of_injective (fun z : Circle => (⟨_, hv z⟩ :
    Matrix.specialUnitaryGroup (Fin (m + 2)) ℂ)) ?_
  intro z w h
  have := congrFun (Matrix.diagonal_injective (congrArg Subtype.val h)) 0
  exact Subtype.ext (by simpa [v] using this)

end OMA.P_mo_451450_c2

open OMA.S_mo_451450_c2 OMA.P_mo_451450_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_451450_c2.main := by
  intro d hd F hF n
  have hle : F ≤ L d := by
    rcases hF with rfl | rfl
    · exact K_le_L d
    · exact le_rfl
  have hfin : (SUO n F).Finite :=
    (fin_L d hd n).subset fun A hA i j => ⟨hle (hA i j).1, (hA i j).2⟩
  refine ⟨hfin, fun hD => ?_, fun hn => ?_⟩
  · by_contra hn
    have := infinite_SU n (by omega)
    have h := hD.closure_eq
    rw [hfin.isClosed.closure_eq] at h
    exact Set.infinite_univ (h ▸ hfin)
  · have h1 : (1 : Matrix.specialUnitaryGroup (Fin n) ℂ) ∈ SUO n F := by
      intro i j
      have e : (1 : Matrix.specialUnitaryGroup (Fin n) ℂ).1 i j = if i = j then 1 else 0 :=
        Matrix.one_apply
      rw [e]
      split_ifs
      · exact ⟨F.one_mem, isIntegral_one⟩
      · exact ⟨F.zero_mem, isIntegral_zero⟩
    have h2 : SUO n F = Set.univ := by
      refine Set.eq_univ_of_forall fun A => ?_
      have : A = 1 := by
        apply Subtype.ext
        have hdet := (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
        interval_cases n
        · exact Subsingleton.elim _ _
        · rw [Matrix.det_fin_one] at hdet
          ext i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          simpa using hdet
      rw [this]; exact h1
    rw [h2]; exact dense_univ
