import OMAStatements.S_mo_263780

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open OMA.S_mo_263780

private theorem tate_iff (z w : ℂ) : SameTateExtension z w ↔ z.re = w.re := by
  constructor
  · rintro ⟨e, hsub, _, hreal, hF⟩
    have h : e (1, 0) = (1, w - z) := by
      rw [show ((1, 0) : ℂ × ℂ) = (1, z) - (0, z) by simp, map_sub, hF, hsub]
      simp
    have ht := ((hreal (1, 0)).mpr (by simp)).2
    rw [h] at ht
    exact (sub_eq_zero.mp (show w.re - z.re = 0 from ht)).symm
  · intro h
    -- 对第二个坐标作剪切。剪切系数为纯虚数，因而保持实形式。
    let e := (LinearEquiv.refl ℂ ℂ).skewProd (LinearEquiv.refl ℂ ℂ)
      ((w - z) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    refine ⟨e, ?_, fun _ => rfl, ?_, ?_⟩
    · intro b
      simp [e]
    · intro p
      change (p.1.im = 0 ∧ (p.2 + (w - z) * p.1).re = 0) ↔ _
      by_cases hp : p.1.im = 0 <;> simp [hp, Complex.mul_re, h]
    · change ((1 : ℂ), z + (w - z) * 1) = (1, w)
      simp

private noncomputable def weightedSum (K : Type) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v : InfinitePlace K, (v.mult : ℝ) * x v
  map_add' := by
    intro x y
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem regulator_ker (K : Type) [Field K] [NumberField K] :
    unitRegulator K = LinearMap.ker (weightedSum K) := by
  classical
  have hle : unitRegulator K ≤ LinearMap.ker (weightedSum K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact NumberField.Units.sum_mult_mul_log u
  -- Mathlib 的对数格去掉了 w₀，并把剩余各处的重数乘入坐标。
  let project : (InfinitePlace K → ℝ) →ₗ[ℝ] logSpace K :=
    { toFun := fun x v => (v.val.mult : ℝ) * x v.val
      map_add' := by
        intro x y
        funext v
        simp [mul_add]
      map_smul' := by
        intro c x
        funext v
        exact mul_left_comm _ _ _ }
  have hfull : (unitRegulator K).map project = ⊤ := by
    apply top_unique
    rw [← unitLattice_span_eq_top K]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, _, rfl⟩
    exact ⟨fun v => Real.log (v (u.toMul : K)), Submodule.subset_span ⟨u.toMul, rfl⟩, rfl⟩
  refine le_antisymm hle ?_
  intro x hx
  obtain ⟨r, hr, heq⟩ := (show project x ∈ (unitRegulator K).map project by
    rw [hfull]
    exact Submodule.mem_top)
  -- 乘积公式确定最后一个坐标。
  have hd : weightedSum K (x - r) = 0 := by
    rw [map_sub, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp (hle hr), sub_zero]
  have hp : project (x - r) = 0 := by rw [map_sub, heq, sub_self]
  have hoff : ∀ v : InfinitePlace K, v ≠ w₀ → (x - r) v = 0 := by
    intro v hv
    exact (mul_eq_zero.mp (show (v.mult : ℝ) * (x - r) v = 0 from
      congrFun hp ⟨v, hv⟩)).resolve_left mult_coe_ne_zero
  have hxr : x - r = 0 := by
    funext v
    by_cases hv : v = w₀
    · subst v
      change (∑ v : InfinitePlace K, (v.mult : ℝ) * (x - r) v) = 0 at hd
      rw [Fintype.sum_eq_single w₀ (fun v hv => by rw [hoff v hv, mul_zero])] at hd
      exact (mul_eq_zero.mp hd).resolve_left mult_coe_ne_zero
    · exact hoff v hv
  rwa [sub_eq_zero.mp hxr]

private theorem weightedSum_surjective (K : Type) [Field K] [NumberField K] :
    Function.Surjective (weightedSum K) := by
  classical
  intro a
  let v₀ : InfinitePlace K := w₀
  refine ⟨fun v => if v = v₀ then a / (v₀.mult : ℝ) else 0, ?_⟩
  simp [weightedSum, mul_ite]
  exact mul_div_cancel₀ a mult_coe_ne_zero

theorem OMA.solution : type_of% @OMA.S_mo_263780.main := by
  intro K _ _
  have hk := regulator_ker K
  constructor
  · exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans
      ((weightedSum K).quotKerEquivOfSurjective (weightedSum_surjective K)), fun _ => rfl⟩
  · intro z w
    let x := fun v => (z v).re
    let y := fun v => (w v).re
    change weightedSum K x = weightedSum K y ↔ _
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← hk]
    constructor
    · intro h
      refine ⟨x - y, h, fun v => (tate_iff _ _).mpr ?_⟩
      simp [x, y]
    · rintro ⟨r, hr, h⟩
      have he : x - y = r := by
        funext v
        have hv := (tate_iff _ _).mp (h v)
        simp only [Complex.add_re, Complex.ofReal_re] at hv
        change (z v).re - (w v).re = r v
        rw [hv, add_sub_cancel_left]
      rwa [he]
