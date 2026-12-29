import OMAStatements.S_mo_481899_c2
import Mathlib

open MeasureTheory

namespace OMA.P_mo_481899_c2

open OMA.S_mo_481899_c2

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def T (i : ℕ) : ℝ := (1 / 4) ^ (i + 1)
noncomputable def t (i : ℕ) : ℝ := (-1 / 2) ^ (i + 1)
noncomputable def c (i : ℕ) : ℝ := √(1 - T i ^ 2)
noncomputable def nu (i : ℕ) : E := !₂[c i, T i]

lemma T_pos (i : ℕ) : 0 < T i := by unfold T; positivity
lemma T_le (i : ℕ) : T i ≤ 1 / 4 := by
  unfold T
  rw [pow_succ]
  have : (1 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
lemma t_sq (i : ℕ) : t i ^ 2 = T i := by
  unfold T t
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num
lemma c_sq (i : ℕ) : c i ^ 2 = 1 - T i ^ 2 := by
  unfold c
  rw [Real.sq_sqrt]
  nlinarith [T_pos i, T_le i]
lemma c_nonneg (i : ℕ) : 0 ≤ c i := Real.sqrt_nonneg _
lemma c_le (i : ℕ) : c i ≤ 1 := by nlinarith [c_sq i, c_nonneg i, T_pos i]
lemma le_c (i : ℕ) : 1 - T i ^ 2 ≤ c i := by nlinarith [c_sq i, c_nonneg i, c_le i]
lemma c_big (i : ℕ) : 15 / 16 ≤ c i := by nlinarith [le_c i, T_pos i, T_le i]
lemma t_abs (i : ℕ) : |t i| ≤ 1 / 2 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  rw [t_sq]; linarith [T_le i]

lemma T_inj {i j : ℕ} (h : T i = T j) : i = j := by
  unfold T at h
  have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) h
  omega

lemma nu_norm (i : ℕ) : ‖nu i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [nu, Fin.sum_univ_two, c_sq]

lemma nu_inj : Function.Injective nu := by
  intro i j h
  apply T_inj
  have := congrArg (fun x : E => x 1) h
  simpa [nu] using this

lemma t_inj : Function.Injective t := by
  intro i j h
  apply T_inj
  rw [← t_sq, ← t_sq, h]

/-- the ridge functions in coordinates -/
lemma ridge_eq (i : ℕ) (x : E) :
    ridge (nu i) (t i) x = max (c i * x 0 + T i * x 1 + t i) 0 := by
  unfold ridge
  congr 2
  simp [nu, PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma ridge_cont (i : ℕ) : Continuous (ridge (nu i) (t i)) := by
  unfold ridge
  fun_prop

/-! ### boxes -/

def Box (a b : Fin 2 → ℝ) : Set E := {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

lemma box_eq (a b : Fin 2 → ℝ) : Box a b = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc a b := by
  ext x
  simp [Box, Pi.le_def, forall_and]

lemma box_closed (a b : Fin 2 → ℝ) : IsClosed (Box a b) := by
  rw [box_eq]
  exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

lemma box_compact (a b : Fin 2 → ℝ) : IsCompact (Box a b) := by
  rw [box_eq]
  exact (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.2 isCompact_Icc

lemma box_vol (a b : Fin 2 → ℝ) (h : a ≤ b) :
    volume.real (Box a b) = (b 0 - a 0) * (b 1 - a 1) := by
  rw [box_eq, Measure.real, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal h, Fin.prod_univ_two]

def Om : Set E := Box ![-1, -1] ![1, 1]

lemma mem_Om (x : E) : x ∈ Om ↔ (-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) := by
  simp [Om, Box, Fin.forall_fin_two]

lemma Om_compact : IsCompact Om := box_compact _ _

lemma Om_vol : volume.real Om = 4 := by
  unfold Om
  rw [box_vol]
  · norm_num
  · intro i; fin_cases i <;> norm_num

lemma Om_reg : Om ⊆ closure (interior Om) := by
  have hc : Convex ℝ Om := by
    intro x hx y hy a b ha hb hab
    rw [mem_Om] at *
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hi : (interior Om).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_interior]
    refine ⟨(fun x : E => x 0) ⁻¹' Set.Ioo (-1) 1 ∩ (fun x : E => x 1) ⁻¹' Set.Ioo (-1) 1, ?_, ?_, ?_⟩
    · rintro x ⟨h0, h1⟩
      rw [mem_Om]
      exact ⟨⟨h0.1.le, h0.2.le⟩, h1.1.le, h1.2.le⟩
    · exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
    · simp
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure

lemma intOn {f : E → ℝ} (hf : Continuous f) : IntegrableOn f Om :=
  hf.continuousOn.integrableOn_compact Om_compact

/-! ### linear independence -/

lemma max_diff {a b s : ℝ} (h : a * s + b ≠ 0) :
    DifferentiableAt ℝ (fun s => max (a * s + b) 0) s := by
  have hc : Continuous fun s : ℝ => a * s + b := by fun_prop
  rcases lt_or_gt_of_ne h with h | h
  · have : (fun s => max (a * s + b) 0) =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with u hu
      exact max_eq_right hu.le
    exact (differentiableAt_const _).congr_of_eventuallyEq this
  · have : (fun s => max (a * s + b) 0) =ᶠ[nhds s] fun s => a * s + b := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with u hu
      exact max_eq_left hu.le
    exact DifferentiableAt.congr_of_eventuallyEq (by fun_prop) this

lemma max_not_diff {a b s : ℝ} (ha : a ≠ 0) (h : a * s + b = 0) :
    ¬ DifferentiableAt ℝ (fun s => max (a * s + b) 0) s := by
  intro hd
  apply not_differentiableAt_abs_zero
  have h1 : DifferentiableAt ℝ (fun y : ℝ => s + y / a) 0 := by fun_prop
  have h2 : DifferentiableAt ℝ ((fun s => max (a * s + b) 0) ∘ (fun y : ℝ => s + y / a)) 0 := by
    apply DifferentiableAt.comp
    · simpa using hd
    · exact h1
  have h3 : (abs : ℝ → ℝ) = fun y => 2 * ((fun s => max (a * s + b) 0) ∘ (fun y : ℝ => s + y / a)) y - y := by
    funext y
    have : a * (s + y / a) + b = y := by
      field_simp
      linarith
    simp only [Function.comp, this]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, max_eq_left hy]; ring
    · rw [abs_of_nonpos hy, max_eq_right hy]; ring
  rw [h3]
  exact (h2.const_mul 2).sub differentiableAt_id

lemma break_ne {i j : ℕ} (h : c i * t j = c j * t i) : i = j := by
  apply T_inj
  have h2 : (c i * t j) ^ 2 = (c j * t i) ^ 2 := by rw [h]
  rw [mul_pow, mul_pow, c_sq, c_sq, t_sq, t_sq] at h2
  have h3 : (T j - T i) * (1 + T i * T j) = 0 := by linear_combination h2
  have : 0 < 1 + T i * T j := by have := T_pos i; have := T_pos j; positivity
  rcases mul_eq_zero.1 h3 with h | h <;> linarith

lemma linind : LinearIndependent ℝ (fun (i : ℕ) (x : Om) => ridge (nu i) (t i) x) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  have hci : 0 < c i := by linarith [c_big i]
  set b := -t i / c i with hb
  have hb0 : c i * b + t i = 0 := by rw [hb]; field_simp; ring
  have hb1 : -1 < b ∧ b < 1 := by
    have h1 := abs_le.1 (t_abs i)
    have h2 := c_big i
    constructor <;> nlinarith
  have key : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∑ j ∈ s, g j * max (c j * u + t j) 0 = 0 := by
    intro u hu
    have hm : (!₂[u, 0] : E) ∈ Om := by
      rw [mem_Om]; simp [hu.1.le, hu.2.le]
    have := congrFun hg ⟨_, hm⟩
    simpa [ridge_eq, Finset.sum_apply] using this
  have hd : DifferentiableAt ℝ (fun u => ∑ j ∈ s.erase i, g j * max (c j * u + t j) 0) b := by
    apply DifferentiableAt.fun_sum
    intro j hj
    apply DifferentiableAt.const_mul
    apply max_diff
    intro h
    apply (Finset.mem_erase.1 hj).1
    symm
    apply break_ne
    linear_combination c i * h - c j * hb0
  apply max_not_diff hci.ne' hb0
  have he : (fun u => max (c i * u + t i) 0) =ᶠ[nhds b]
      fun u => (-(g i)⁻¹) * ∑ j ∈ s.erase i, g j * max (c j * u + t j) 0 := by
    filter_upwards [Ioo_mem_nhds hb1.1 hb1.2] with u hu
    have := key u hu
    rw [← Finset.add_sum_erase _ _ hi] at this
    have h2 : ∑ j ∈ s.erase i, g j * max (c j * u + t j) 0 = - (g i * max (c i * u + t i) 0) := by
      linarith
    rw [h2]
    field_simp
  exact (hd.const_mul _).congr_of_eventuallyEq he

/-! ### existence of the discrete delta function -/

lemma exists_w (n : ℕ) (φ : Fin n → E → ℝ) (hc : ∀ i, Continuous (φ i))
    (li : LinearIndependent ℝ (fun (i : Fin n) (x : Om) => φ i x)) (y : Fin n → ℝ) :
    ∃ w ∈ Submodule.span ℝ (Set.range φ), ∀ i, ∫ x in Om, φ i x * w x = y i := by
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x in Om, φ i x * φ j x
  have hK : ∀ a i, K.mulVecLin a i = ∫ x in Om, φ i x * ∑ j, a j * φ j x := by
    intro a i
    have h1 : K.mulVecLin a i = ∑ j, (∫ x in Om, φ i x * φ j x) * a j := rfl
    have h2 : ∀ x, φ i x * ∑ j, a j * φ j x = ∑ j, φ i x * φ j x * a j := by
      intro x
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h1, h2]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm
    · intro j _
      have := hc i; have := hc j
      exact intOn (by fun_prop)
  have hinj : Function.Injective K.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    set g : E → ℝ := fun x => ∑ j, a j * φ j x with hg
    have hgc : Continuous g := by
      apply continuous_finsetSum
      intro j _
      have := hc j
      fun_prop
    have h0 : ∫ x in Om, g x ^ 2 = 0 := by
      have : ∫ x in Om, g x ^ 2 = ∑ i, a i * K.mulVecLin a i := by
        simp only [hK]
        simp only [← integral_const_mul]
        rw [← integral_finsetSum]
        · congr 1; funext x
          change g x ^ 2 = ∑ i, a i * (φ i x * g x)
          rw [sq]
          conv_lhs => rw [hg]
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        · intro j _
          have := hc j
          exact intOn (by fun_prop)
      rw [this, ha]; simp
    have h1 : (fun x => g x ^ 2) =ᵐ[volume.restrict Om] fun _ => (0 : ℝ) :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (intOn (by fun_prop))).1 h0
    have h2 : Set.EqOn (fun x => g x ^ 2) (fun _ => (0 : ℝ)) Om :=
      Measure.eqOn_of_ae_eq h1 (by fun_prop) (by fun_prop) Om_reg
    rw [Fintype.linearIndependent_iff] at li
    funext i
    apply li a
    funext x
    have := h2 x.2
    simpa [hg, Finset.sum_apply] using this
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hinj) y
  refine ⟨∑ j, a j • φ j, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro i
    rw [← ha, hK]
    simp [Finset.sum_apply]

/-! ### Cauchy-Schwarz -/

lemma cs {f w : E → ℝ} (hf : Continuous f) (hw : Continuous w) :
    (∫ x in Om, f x * w x) ^ 2 ≤ (∫ x in Om, f x ^ 2) * ∫ x in Om, w x ^ 2 := by
  have h : ∀ l : ℝ, 0 ≤ (∫ x in Om, w x ^ 2) * (l * l) + (-2 * ∫ x in Om, f x * w x) * l
      + ∫ x in Om, f x ^ 2 := by
    intro l
    have h1 : 0 ≤ ∫ x in Om, (f x - l * w x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h2 : ∫ x in Om, (f x - l * w x) ^ 2 = ∫ x in Om,
        ((l * l) * w x ^ 2 + (-2 * l) * (f x * w x) + f x ^ 2) := by
      congr 1; funext x; ring
    rw [h2, integral_add, integral_add, integral_const_mul, integral_const_mul] at h1
    · linarith
    all_goals exact intOn (by fun_prop)
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-! ### bounds for the norms -/

lemma norm_le (i : ℕ) : ∫ x in Om, ridge (nu i) (t i) x ^ 2 ≤ 36 := by
  have h : ∫ x in Om, ridge (nu i) (t i) x ^ 2 ≤ ∫ x in Om, (9 : ℝ) := by
    apply setIntegral_mono_on
    · have := ridge_cont i; exact intOn (by fun_prop)
    · exact intOn (by fun_prop)
    · exact Om_compact.measurableSet
    · intro x hx
      rw [mem_Om] at hx
      have h1 : 0 ≤ ridge (nu i) (t i) x := by rw [ridge_eq]; exact le_max_right _ _
      have h2 : ridge (nu i) (t i) x ≤ 3 := by
        rw [ridge_eq]
        apply max_le _ (by norm_num)
        have := abs_le.1 (t_abs i)
        have a1 : c i * x 0 ≤ 1 := by nlinarith [c_nonneg i, c_le i]
        have a2 : T i * x 1 ≤ 1 := by nlinarith [T_pos i, T_le i]
        linarith
      nlinarith
  rw [setIntegral_const, Om_vol] at h
  norm_num at h
  exact h

lemma t_ge (i : ℕ) : -1 / 2 ≤ t i := by have := (abs_le.1 (t_abs i)).1; linarith

lemma le_norm (i : ℕ) : 1 / 2048 ≤ ∫ x in Om, ridge (nu i) (t i) x ^ 2 := by
  set B : Set E := Box ![3 / 4, 0] ![1, 1] with hB
  have hBv : volume.real B = 1 / 4 := by
    rw [hB, box_vol]
    · norm_num
    · intro i; fin_cases i <;> norm_num
  have hBm : ∀ x ∈ B, (3 / 4 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
    intro x hx
    simpa [hB, Box, Fin.forall_fin_two] using hx
  have hsub : B ⊆ Om := by
    intro x hx
    have := hBm x hx
    rw [mem_Om]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [this.1.1, this.1.2, this.2.1, this.2.2]
  have hco := ridge_cont i
  have hint : IntegrableOn (fun x => ridge (nu i) (t i) x ^ 2) Om := intOn (by fun_prop)
  have h1 : ∫ x in B, ridge (nu i) (t i) x ^ 2 ≤ ∫ x in Om, ridge (nu i) (t i) x ^ 2 :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have h2 : ∫ x in B, (1 / 25 : ℝ) ≤ ∫ x in B, ridge (nu i) (t i) x ^ 2 := by
    apply setIntegral_mono_on
    · exact (intOn (f := fun _ => (1 / 25 : ℝ)) (by fun_prop)).mono_set hsub
    · exact hint.mono_set hsub
    · exact (box_closed _ _).measurableSet
    · intro x hx
      have := hBm x hx
      have h3 : 1 / 5 ≤ ridge (nu i) (t i) x := by
        rw [ridge_eq]
        apply le_max_of_le_left
        have a1 : 15 / 16 * (3 / 4) ≤ c i * x 0 :=
          mul_le_mul (c_big i) this.1.1 (by norm_num) (c_nonneg i)
        have a2 : 0 ≤ T i * x 1 := mul_nonneg (T_pos i).le this.2.1
        linarith [t_ge i]
      nlinarith
  rw [setIntegral_const, hBv] at h2
  norm_num at h2
  linarith

/-! ### the test function -/

lemma hat_abs {e s : ℝ} (he : 0 < e) :
    |max (s + e) 0 + max (s - e / 2) 0 - 2 * max (s + e / 4) 0| ≤ e := by
  rw [abs_le]
  constructor <;>
  rcases max_cases (s + e) 0 with h1 | h1 <;> rcases max_cases (s - e / 2) 0 with h2 | h2 <;>
    rcases max_cases (s + e / 4) 0 with h3 | h3 <;> linarith [h1.1, h2.1, h3.1]

lemma hat_zero {e s : ℝ} (he : 0 < e) (h : e < |s|) :
    max (s + e) 0 + max (s - e / 2) 0 - 2 * max (s + e / 4) 0 = 0 := by
  rcases lt_abs.1 h with h | h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma ridge_near (i : ℕ) {x : E} (hx : x ∈ Om) :
    |ridge (nu i) (t i) x - max (x 0 + t i) 0| ≤ 2 * T i := by
  rw [ridge_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [mem_Om] at hx
  have h1 := le_c i
  have h2 := c_le i
  have h3 := T_pos i
  have h4 := T_le i
  have h5 : 1 - c i ≤ T i := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]

noncomputable def tf (k : ℕ) (x : E) : ℝ :=
  ridge (nu (2 * k + 1)) (t (2 * k + 1)) x + ridge (nu (2 * k + 2)) (t (2 * k + 2)) x
    - 2 * ridge (nu (2 * k + 3)) (t (2 * k + 3)) x

lemma t1 (k : ℕ) : t (2 * k + 1) = T k := by
  unfold t T
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
lemma t2 (k : ℕ) : t (2 * k + 2) = - (T k / 2) := by
  have := t1 k
  unfold t at *
  rw [pow_succ, this]; ring
lemma t3 (k : ℕ) : t (2 * k + 3) = T k / 4 := by
  have := t2 k
  unfold t at *
  rw [pow_succ, this]; ring

lemma tf_cont (k : ℕ) : Continuous (tf k) := by
  have h1 := ridge_cont (2 * k + 1)
  have h2 := ridge_cont (2 * k + 2)
  have h3 := ridge_cont (2 * k + 3)
  unfold tf
  fun_prop

lemma ridge_zero (i : ℕ) : ridge (nu i) (t i) 0 = max (t i) 0 := by
  simp [ridge]

lemma tf_zero (k : ℕ) : tf k 0 = T k / 2 := by
  unfold tf
  have := T_pos k
  rw [ridge_zero, ridge_zero, ridge_zero, t1, t2, t3, max_eq_left (by linarith),
    max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

lemma tf_near (k : ℕ) {x : E} (hx : x ∈ Om) :
    |tf k x - (max (x 0 + T k) 0 + max (x 0 - T k / 2) 0 - 2 * max (x 0 + T k / 4) 0)|
      ≤ 8 * T k ^ 2 := by
  have h1 := abs_le.1 (ridge_near (2 * k + 1) hx)
  have h2 := abs_le.1 (ridge_near (2 * k + 2) hx)
  have h3 := abs_le.1 (ridge_near (2 * k + 3) hx)
  have e1 : T (2 * k + 1) = T k ^ 2 := by rw [← t_sq, t1]
  have e2 : T (2 * k + 2) = T k ^ 2 / 4 := by rw [← t_sq, t2]; ring
  have e3 : T (2 * k + 3) = T k ^ 2 / 16 := by rw [← t_sq, t3]; ring
  rw [e1, t1] at h1
  rw [e2, t2, ← sub_eq_add_neg] at h2
  rw [e3, t3] at h3
  have := sq_nonneg (T k)
  unfold tf
  rw [t1, t2, t3, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma tf_int (k : ℕ) : ∫ x in Om, tf k x ^ 2 ≤ 520 * T k ^ 3 := by
  have hT := T_pos k
  have hT4 := T_le k
  set S : Set E := Box ![-T k, -1] ![T k, 1] with hS
  have hSv : volume.real S = 4 * T k := by
    rw [hS, box_vol]
    · simp; ring
    · intro i; fin_cases i <;> (simp; try linarith)
  have hSm : ∀ x, x ∈ S ↔ (-T k ≤ x 0 ∧ x 0 ≤ T k) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) := by
    intro x
    simp [hS, Box, Fin.forall_fin_two]
  have hsub : S ⊆ Om := by
    intro x hx
    rw [hSm] at hx
    rw [mem_Om]
    refine ⟨⟨?_, ?_⟩, hx.2⟩ <;> linarith [hx.1.1, hx.1.2]
  have hSmeas : MeasurableSet S := (box_closed _ _).measurableSet
  have hc := tf_cont k
  have hi : IntegrableOn (S.indicator fun _ : E => 2 * T k ^ 2) Om :=
    (intOn (by fun_prop)).indicator hSmeas
  have h : ∫ x in Om, tf k x ^ 2 ≤
      ∫ x in Om, (S.indicator (fun _ : E => 2 * T k ^ 2) x + 128 * T k ^ 4) := by
    apply setIntegral_mono_on
    · exact intOn (by fun_prop)
    · exact hi.add (intOn (by fun_prop))
    · exact Om_compact.measurableSet
    · intro x hx
      have hn := abs_le.1 (tf_near k hx)
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
        have hh := abs_le.1 (hat_abs (s := x 0) hT)
        set F := max (x 0 + T k) 0 + max (x 0 - T k / 2) 0 - 2 * max (x 0 + T k / 4) 0
        have a1 : F ^ 2 ≤ T k ^ 2 := sq_le_sq' hh.1 hh.2
        have a2 : (tf k x - F) ^ 2 ≤ (8 * T k ^ 2) ^ 2 := sq_le_sq' hn.1 hn.2
        nlinarith [sq_nonneg (tf k x - F - F)]
      · rw [Set.indicator_of_notMem hxS]
        have : T k < |x 0| := by
          by_contra hcon
          rw [not_lt, abs_le] at hcon
          exact hxS ((hSm x).2 ⟨hcon, ((mem_Om x).1 hx).2⟩)
        rw [hat_zero hT this, sub_zero] at hn
        have a2 : (tf k x) ^ 2 ≤ (8 * T k ^ 2) ^ 2 := sq_le_sq' hn.1 hn.2
        nlinarith [sq_nonneg (T k ^ 2)]
  rw [integral_add hi (intOn (by fun_prop)), setIntegral_indicator hSmeas,
    Set.inter_eq_right.2 hsub, setIntegral_const, setIntegral_const, hSv, Om_vol] at h
  simp only [smul_eq_mul] at h
  have : T k ^ 4 ≤ T k ^ 3 * (1 / 4) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hT4 (by positivity)
  nlinarith [pow_pos hT 3]

lemma span_cont {n : ℕ} {w : E → ℝ}
    (hw : w ∈ Submodule.span ℝ (Set.range fun i : Fin n => ridge (nu i) (t i))) :
    Continuous w := by
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ridge_cont i
  | zero => exact continuous_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

lemma growth (k : ℕ) (w : E → ℝ)
    (hw : w ∈ Submodule.span ℝ (Set.range fun i : Fin (2 * k + 4) => ridge (nu i) (t i)))
    (h : ∀ i : Fin (2 * k + 4), ∫ x in Om, ridge (nu i) (t i) x * w x = ridge (nu i) (t i) 0) :
    4 ^ k / 520 ≤ ∫ x in Om, w x ^ 2 := by
  have hwc := span_cont hw
  have h1 := h ⟨2 * k + 1, by omega⟩
  have h2 := h ⟨2 * k + 2, by omega⟩
  have h3 := h ⟨2 * k + 3, by omega⟩
  simp only at h1 h2 h3
  have c1 := ridge_cont (2 * k + 1)
  have c2 := ridge_cont (2 * k + 2)
  have c3 := ridge_cont (2 * k + 3)
  have hrep : ∫ x in Om, tf k x * w x = T k / 2 := by
    rw [← tf_zero]
    unfold tf
    rw [← h1, ← h2, ← h3, ← integral_const_mul, ← integral_add, ← integral_sub]
    · congr 1; funext x; ring
    all_goals exact intOn (by fun_prop)
  have hcs := cs (tf_cont k) hwc
  rw [hrep] at hcs
  have hT := T_pos k
  have hD : 0 ≤ ∫ x in Om, w x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h5 := hcs.trans (mul_le_mul_of_nonneg_right (tf_int k) hD)
  set D := ∫ x in Om, w x ^ 2
  have h6 : 1 ≤ 2080 * T k * D := by
    have : T k ^ 2 * 1 ≤ T k ^ 2 * (2080 * T k * D) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h7 : T k * 4 ^ k = 1 / 4 := by
    unfold T
    rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  have h8 : (4 : ℝ) ^ k * 1 ≤ 4 ^ k * (2080 * T k * D) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have h9 : (4 : ℝ) ^ k * (2080 * T k * D) = 520 * D := by
    linear_combination (2080 * D) * h7
  linarith

end OMA.P_mo_481899_c2

open OMA.S_mo_481899_c2 OMA.P_mo_481899_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481899_c2.main) := by
  intro H
  have h0 : (0 : E) ∈ Om := by rw [mem_Om]; simp
  obtain ⟨C, hC⟩ := H 2 Om Om_compact 0 h0 nu t nu_norm nu_inj t_inj linind (1 / 2048) 36
    (by norm_num) le_norm norm_le
  have key : ∀ k : ℕ, (4 : ℝ) ^ k / 520 ≤ C * (2 * k + 4) := by
    intro k
    obtain ⟨w, hw, hr⟩ := exists_w (2 * k + 4) (fun i => ridge (nu i) (t i))
      (fun i => ridge_cont i) (linind.comp (fun i : Fin (2 * k + 4) => (i : ℕ)) Fin.val_injective)
      (fun i => ridge (nu i) (t i) 0)
    have h1 := growth k w hw hr
    have h2 := hC (2 * k + 4) w hw hr
    push_cast at h2
    linarith
  have hlim : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ 1 / 4 ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
  have hpos : (0 : ℝ) < 1 / (3120 * (|C| + 1)) := by positivity
  obtain ⟨k, hk, hk1⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and
    (Filter.eventually_ge_atTop 1)).exists
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rw [pow_one, div_lt_div_iff₀ h4 (by positivity)] at hk
  have h5 := key k
  have h6 : C * (2 * k + 4) ≤ (|C| + 1) * (6 * k) := by
    have := le_abs_self C
    have := abs_nonneg C
    apply mul_le_mul <;> linarith
  have h7 : (4 : ℝ) ^ k ≤ 520 * ((|C| + 1) * (6 * k)) := by linarith
  nlinarith
