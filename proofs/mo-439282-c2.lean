import OMAStatements.S_mo_439282_c2

namespace OMA.P_mo_439282_c2

open OMA.S_mo_439282_c2 Matrix

universe u

section expo
variable {A : Type u} [CStarAlgebra A]

theorem leib (δ : A →L[ℂ] A) (h : IsDerivation δ) (n : ℕ) (a b : A) :
    (δ ^ n) (a * b) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 • ((δ ^ ij.1) a * (δ ^ ij.2) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (δ ^ i) a * (δ ^ j) b) n]
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h1 : n.choose ij.2 = n.choose ij.1 := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hij]
      exact (Nat.choose_symm_add).symm
    rw [map_nsmul, h, h1, pow_succ', pow_succ', mul_apply_eq_comp,
      mul_apply_eq_comp, ← nsmul_add, add_comm]

/-- `e^δ` as a continuous linear map -/
noncomputable def E (δ : A →L[ℂ] A) : A →L[ℂ] A := NormedSpace.exp δ

theorem E_sum (δ : A →L[ℂ] A) (a : A) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (δ ^ n) a) (E δ a) := by
  have h : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • δ ^ n) (E δ) := by
    have h0 := (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) δ).of_norm.hasSum
    rwa [← congrFun (NormedSpace.exp_eq_tsum ℂ) δ] at h0
  exact h.mapL (ContinuousLinearMap.apply ℂ A a)

theorem E_norm (δ : A →L[ℂ] A) (a : A) :
    Summable (fun n : ℕ => ‖((n.factorial : ℂ)⁻¹) • (δ ^ n) a‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) δ).mul_right ‖a‖)
  exact (((n.factorial : ℂ)⁻¹) • δ ^ n).le_opNorm a

theorem E_mul (δ : A →L[ℂ] A) (h : IsDerivation δ) (a b : A) : E δ (a * b) = E δ a * E δ b := by
  rw [← (E_sum δ a).tsum_eq, ← (E_sum δ b).tsum_eq, ← (E_sum δ (a * b)).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (E_norm δ a) (E_norm δ b)]
  refine tsum_congr fun n => ?_
  rw [leib δ h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  have h2 := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
  rw [← Nat.choose_symm_add, h1] at h2
  have h3 : ((n.choose ij.1 : ℕ) : ℂ) * (ij.1.factorial : ℂ) * (ij.2.factorial : ℂ)
      = (n.factorial : ℂ) := by exact_mod_cast h2
  have a1 : (ij.1.factorial : ℂ) ≠ 0 := by exact_mod_cast ij.1.factorial_ne_zero
  have a2 : (ij.2.factorial : ℂ) ≠ 0 := by exact_mod_cast ij.2.factorial_ne_zero
  have a3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp
  linear_combination h3

theorem der_one (δ : A →L[ℂ] A) (h : IsDerivation δ) : δ 1 = 0 := by
  have := h 1 1
  simpa using this

theorem E_one (δ : A →L[ℂ] A) (h : IsDerivation δ) : E δ 1 = 1 := by
  refine (E_sum δ 1).unique ?_
  have h1 := hasSum_single (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (δ ^ n) (1 : A)) 0 ?_
  · simpa using h1
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pow_succ, der_one δ h]

theorem E_neg (δ : A →L[ℂ] A) : E δ * E (-δ) = 1 := by
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold E
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl δ)), add_neg_cancel,
    NormedSpace.exp_zero]

noncomputable def EH (δ : A →L[ℂ] A) (h : IsDerivation δ) : A →ₐ[ℂ] A :=
  AlgHom.ofLinearMap (E δ : A →ₗ[ℂ] A) (E_one δ h) (E_mul δ h)

theorem neg_der (δ : A →L[ℂ] A) (h : IsDerivation δ) : IsDerivation (-δ) := by
  intro a b
  simp only [_root_.neg_apply, h a b]
  simp [add_comm]

noncomputable def EE (δ : A →L[ℂ] A) (h : IsDerivation δ) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (EH δ h) (EH (-δ) (neg_der δ h))
    (by ext a; exact DFunLike.congr_fun (E_neg δ) a)
    (by
      ext a
      have := E_neg (-δ)
      rw [neg_neg] at this
      exact DFunLike.congr_fun this a)

theorem smul_der (δ : A →L[ℂ] A) (h : IsDerivation δ) (t : ℝ) : IsDerivation (t • δ) := by
  intro a b
  simp only [_root_.smul_apply, h a b, smul_add, smul_mul_assoc, mul_smul_comm]

theorem path_cont (δ : A →L[ℂ] A) (a : A) : Continuous (fun t : ℝ => E (t • δ) a) := by
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : Continuous (fun t : ℝ => E (t • δ)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact h.clm_apply continuous_const

end expo

theorem sim {B : Type u} [NormedRing B] [CompleteSpace B] (p : B) (hp : p * p = p) :
    ∀ᶠ q in nhds p, q * q = q → ∃ x y : B, x * y = q ∧ y * x = p := by
  have hc : Continuous (fun q : B => q * p + (1 - q) * (1 - p)) := by fun_prop
  have h1 : p * p + (1 - p) * (1 - p) = 1 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hp]; abel
  have := (hc.isOpen_preimage _ Units.isOpen).mem_nhds (x := p) (by
    show IsUnit (p * p + (1 - p) * (1 - p)); rw [h1]; exact isUnit_one)
  filter_upwards [this] with q hq hqq
  obtain ⟨u, hu⟩ := hq
  have h2 : (u : B) * p = q * u := by
    rw [hu]; simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hp]
    simp only [← mul_assoc q q, hqq]; abel
  refine ⟨u * p, p * ↑u⁻¹, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc p p, hp, ← mul_assoc, h2, mul_assoc]; simp
  · rw [mul_assoc, ← mul_assoc (↑u⁻¹ : B)]; simp [hp]

theorem simM {A : Type u} [CStarAlgebra A] {n : ℕ} (p : Matrix (Fin n) (Fin n) A)
    (hp : p * p = p) :
    ∀ᶠ q in nhds p, q * q = q → ∃ x y : Matrix (Fin n) (Fin n) A, x * y = q ∧ y * x = p := by
  let I : NormedRing (Matrix (Fin n) (Fin n) A) := Matrix.linftyOpNormedRing
  have hC : @CompleteSpace (Matrix (Fin n) (Fin n) A) I.toMetricSpace.toUniformSpace :=
    (inferInstance : CompleteSpace (Fin n → Fin n → A))
  exact @sim _ I hC p hp

/-- the class of an idempotent -/
def cl {A : Type u} [Ring A] (e : Idem A) : K0 A := QuotientAddGroup.mk (.of e)

theorem cl_eq {A : Type u} [Ring A] (e f : Idem A) (x : Matrix (Fin e.1) (Fin f.1) A)
    (y : Matrix (Fin f.1) (Fin e.1) A) (h1 : x * y = e.2.1) (h2 : y * x = f.2.1) :
    cl e = cl f := by
  unfold cl
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨e, f, rfl, x, y, h1, h2⟩)

theorem K0_ext {A : Type u} [Ring A] {G : Type*} [AddCommGroup G] (F F' : K0 A →+ G)
    (h : ∀ e, F (cl e) = F' (cl e)) : F = F' := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  exact h

theorem part1 {A : Type u} [CStarAlgebra A] (δ : A →L[ℂ] A) (h : IsDerivation δ) :
    K0.map (EE δ h : A →+* A) = AddMonoidHom.id (K0 A) := by
  apply K0_ext
  intro e
  change cl (e.map (EE δ h : A →+* A)) = cl e
  let ψ : ℝ → (A →+* A) := fun t => (EE (t • δ) (smul_der δ h t) : A →+* A)
  have hψ : ∀ t a, ψ t a = E (t • δ) a := fun _ _ => rfl
  have hc : Continuous (fun t => e.2.1.map (ψ t)) :=
    continuous_matrix fun i j => path_cont δ (e.2.1 i j)
  have hl : IsLocallyConstant (fun t => cl (e.map (ψ t))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [hc.continuousAt.eventually (simM _ (e.map (ψ t)).2.2)] with s hs
    obtain ⟨x, y, h1, h2⟩ := hs (e.map (ψ s)).2.2
    exact cl_eq (e.map (ψ s)) (e.map (ψ t)) x y h1 h2
  have h01 := hl.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ 0)
  have e1 : ψ 1 = (EE δ h : A →+* A) := by
    ext a
    change E ((1 : ℝ) • δ) a = E δ a
    rw [one_smul]
  have e0 : ψ 0 = RingHom.id A := by
    ext a
    change E ((0 : ℝ) • δ) a = a
    have h0 : (0 : ℝ) • δ = 0 := by ext; simp
    rw [h0, E, NormedSpace.exp_zero]
    rfl
  simp only [e1, e0] at h01
  rw [h01]
  rfl

abbrev HH := EuclideanSpace ℂ (Fin 2)

noncomputable def tr : (HH →L[ℂ] HH) →+ ℂ where
  toFun a := LinearMap.trace ℂ HH (a : HH →ₗ[ℂ] HH)
  map_zero' := by simp
  map_add' a b := by simp

theorem tr_comm (a b : HH →L[ℂ] HH) : tr (a * b) = tr (b * a) :=
  LinearMap.trace_mul_comm ℂ (a : HH →ₗ[ℂ] HH) (b : HH →ₗ[ℂ] HH)

theorem tr_one : tr 1 = 2 := by
  have : tr 1 = LinearMap.trace ℂ HH 1 := rfl
  rw [this, LinearMap.trace_one]; simp

noncomputable def tau0 : FreeAbelianGroup (Idem (HH →L[ℂ] HH)) →+ ℂ :=
  FreeAbelianGroup.lift fun e => ∑ i, tr (e.2.1 i i)

noncomputable def tau : K0 (HH →L[ℂ] HH) →+ ℂ :=
  QuotientAddGroup.lift _ tau0 (by
    rw [AddSubgroup.closure_le]
    rintro z (⟨e, f, rfl⟩ | ⟨e, f, rfl, x, y, hx, hy⟩)
    · change tau0 _ = 0
      simp only [tau0, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      rw [sub_eq_zero]
      change ∑ i : Fin (e.1 + f.1), _ = _
      rw [Fin.sum_univ_add]
      simp [Idem.sum]
    · change tau0 _ = 0
      simp only [tau0, map_sub, FreeAbelianGroup.lift_apply_of]
      rw [sub_eq_zero, ← hx, ← hy]
      simp only [Matrix.mul_apply, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => tr_comm _ _)

noncomputable def oneI : Idem (HH →L[ℂ] HH) := ⟨1, 1, by simp⟩

theorem tau_one : tau (cl oneI) = 2 := by
  change tau0 (.of oneI) = 2
  simp only [tau0, FreeAbelianGroup.lift_apply_of]
  change ∑ i : Fin 1, tr ((1 : Matrix (Fin 1) (Fin 1) (HH →L[ℂ] HH)) i i) = 2
  simp [tr_one]

theorem id_ne : AddMonoidHom.id (K0 (HH →L[ℂ] HH)) ≠ 0 := by
  intro h
  have h1 : cl oneI = 0 := DFunLike.congr_fun h (cl oneI)
  have h2 := tau_one
  rw [h1, map_zero] at h2
  norm_num at h2

/-- the inner derivation `[p, ·]` -/
noncomputable def inn (p : HH →L[ℂ] HH) : (HH →L[ℂ] HH) →L[ℂ] (HH →L[ℂ] HH) :=
  ContinuousLinearMap.mul ℂ (HH →L[ℂ] HH) p - (ContinuousLinearMap.mul ℂ (HH →L[ℂ] HH)).flip p

theorem inn_apply (p a : HH →L[ℂ] HH) : inn p a = p * a - a * p := rfl

theorem inn_der (p : HH →L[ℂ] HH) : IsDerivation (inn p) := by
  intro a b
  simp only [inn_apply]
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

noncomputable def mm (M : Matrix (Fin 2) (Fin 2) ℂ) : HH →L[ℂ] HH :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M

theorem inn_mm (M N : Matrix (Fin 2) (Fin 2) ℂ) : inn (mm M) (mm N) = mm (M * N - N * M) := by
  simp only [inn_apply, mm, map_sub, map_mul]

theorem inn_ne : inn (mm !![1, 0; 0, 0]) ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (mm !![0, 1; 0, 0])
  rw [inn_mm] at h1
  have h2 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    (h1.trans (map_zero (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))).symm)
  have h3 := congrFun (congrFun h2 0) 1
  simp at h3

end OMA.P_mo_439282_c2

open OMA.P_mo_439282_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_439282_c2.main := by
  refine ⟨fun A _ δ h => ⟨EE δ h, E_sum δ, part1 δ h⟩, ?_⟩
  refine ⟨HH →L[ℂ] HH, inferInstance, inn (mm !![1, 0; 0, 0]), EE _ (inn_der _), inn_ne,
    inn_der _, E_sum _, ?_⟩
  rw [part1]
  exact id_ne
