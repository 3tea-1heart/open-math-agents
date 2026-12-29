import OMAReductions.R_mo_332387_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_332387_R1_H3_R1_H3

open MeasureTheory Filter Set OMA.S_mo_332387
open scoped Topology

-- Part 1: Defines false closure under reindexing, subgraphs, and compactification

private lemma reindex {ι κ : Type} {s : Set (ι → ℝ)}
    (h : Defines false s) (e : ι → κ) :
    Defines false {z : κ → ℝ | z ∘ e ∈ s} := by
  induction h generalizing κ with
  | poly p =>
    simpa only [Set.mem_setOf_eq, MvPolynomial.aeval_rename] using
      Defines.poly (analytic := false) (MvPolynomial.rename e p)
  | restricted _ _ _ hg _ =>
    cases hg
  | inter _ _ hs ht =>
    exact Defines.inter (hs e) (ht e)
  | compl _ hs =>
    exact Defines.compl (hs e)
  | @proj ι s _ hs =>
    have h := Defines.proj (hs (Option.map e))
    convert h using 1
    ext z
    have he (t : ℝ) : (fun i => Option.elim i t (z ∘ e)) =
        (fun i => Option.elim i t z) ∘ Option.map e := by
      funext i
      cases i <;> rfl
    simp only [Set.mem_setOf_eq, he]

private lemma defines_union {ι : Type} {s t : Set (ι → ℝ)}
    (hs : Defines false s) (ht : Defines false t) : Defines false (s ∪ t) := by
  simpa only [Set.compl_inter, compl_compl] using
    Defines.compl (Defines.inter (Defines.compl hs) (Defines.compl ht))

private lemma eq_poly {ι : Type} (p : MvPolynomial ι ℚ) :
    Defines false {z : ι → ℝ | MvPolynomial.aeval z p = 0} := by
  convert Defines.compl (defines_union (Defines.poly p) (Defines.poly (-p))) using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_union, map_neg]
  constructor
  · intro h; simp [h]
  · intro h; push_neg at h; linarith

private lemma defines_subgraph_pos {n : ℕ} {f : Vec n → ℝ} (hf : HasGraph false f) :
    Defines false { z : Vec (n + 1) | 0 < z 0 ∧ z 0 < f (Fin.tail z) } := by
  let e : Option (Fin n) → Option (Fin (n + 1)) :=
    fun o => Option.elim o none (fun j => some j.succ)
  have h1 := reindex hf e
  have h2 : Defines false { w : Option (Fin (n + 1)) → ℝ | 0 < w (some 0) } := by
    convert Defines.poly (analytic := false) (MvPolynomial.X (some (0 : Fin (n + 1)))) using 1
    ext w
    simp
  have h3 : Defines false { w : Option (Fin (n + 1)) → ℝ | 0 < w none - w (some 0) } := by
    convert Defines.poly (analytic := false)
      (MvPolynomial.X none - MvPolynomial.X (some (0 : Fin (n + 1)))) using 1
    ext w
    simp [map_sub]
  convert Defines.proj (Defines.inter h1 (Defines.inter h2 h3)) using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hz0, hzf⟩
    refine ⟨f (Fin.tail z), ?_, hz0, sub_pos.mpr hzf⟩
    rfl
  · rintro ⟨t, ht, hz0, hsub⟩
    have hteq : t = f (Fin.tail z) := ht
    exact ⟨hz0, sub_pos.mp (hteq ▸ hsub)⟩

private lemma defines_subgraph_neg {n : ℕ} {f : Vec n → ℝ} (hf : HasGraph false f) :
    Defines false { z : Vec (n + 1) | 0 < z 0 ∧ z 0 < -f (Fin.tail z) } := by
  let e : Option (Fin n) → Option (Fin (n + 1)) :=
    fun o => Option.elim o none (fun j => some j.succ)
  have h1 := reindex hf e
  have h2 : Defines false { w : Option (Fin (n + 1)) → ℝ | 0 < w (some 0) } := by
    convert Defines.poly (analytic := false) (MvPolynomial.X (some (0 : Fin (n + 1)))) using 1
    ext w
    simp
  have h3 : Defines false { w : Option (Fin (n + 1)) → ℝ | 0 < -w none - w (some 0) } := by
    convert Defines.poly (analytic := false)
      (-MvPolynomial.X none - MvPolynomial.X (some (0 : Fin (n + 1)))) using 1
    ext w
    simp [map_sub, map_neg]
  convert Defines.proj (Defines.inter h1 (Defines.inter h2 h3)) using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hz0, hzf⟩
    refine ⟨f (Fin.tail z), ?_, hz0, sub_pos.mpr hzf⟩
    rfl
  · rintro ⟨t, ht, hz0, hsub⟩
    have hteq : t = f (Fin.tail z) := ht
    exact ⟨hz0, sub_pos.mp (hteq ▸ hsub)⟩

private noncomputable def ψ (t : ℝ) : ℝ := t / (1 - t ^ 2)
private noncomputable def ψ' (t : ℝ) : ℝ := (1 + t ^ 2) / (1 - t ^ 2) ^ 2

private lemma sq_lt_one_iff_abs {x : ℝ} : x ^ 2 < 1 ↔ |x| < 1 := by
  have h : |x| ^ 2 = x ^ 2 := sq_abs x
  constructor <;> intro hx <;> nlinarith [abs_nonneg x]

private def replaceCoord {m : ℕ} (i : Fin m) (T : Set (Vec m)) : Set (Vec m) :=
  { u : Vec m | |u i| < 1 ∧ Function.update u i (ψ (u i)) ∈ T }

private lemma defines_replaceCoord {m : ℕ} (i : Fin m) {T : Set (Vec m)}
    (hT : Defines false T) : Defines false (replaceCoord i T) := by
  let k : Fin m → Option (Fin m) := fun j => if j = i then none else some j
  have h1 := reindex hT k
  have h2 : Defines false { w : Option (Fin m) → ℝ | 0 < 1 - (w (some i)) ^ 2 } := by
    convert Defines.poly (analytic := false)
      (1 - (MvPolynomial.X (some i) : MvPolynomial (Option (Fin m)) ℚ) ^ 2) using 1
    ext w
    simp [map_sub, map_pow]
  have h3 : Defines false
      { w : Option (Fin m) → ℝ | w none * (1 - (w (some i)) ^ 2) - w (some i) = 0 } := by
    convert eq_poly
      (MvPolynomial.X none * (1 - (MvPolynomial.X (some i) : MvPolynomial (Option (Fin m)) ℚ) ^ 2) -
        MvPolynomial.X (some i)) using 1
    ext w
    simp [map_sub, map_mul, map_pow]
  convert Defines.proj (Defines.inter h1 (Defines.inter h2 h3)) using 1
  ext u
  simp only [replaceCoord, Set.mem_ofPred_eq, Set.mem_inter_iff]
  have hk_upd (t : ℝ) : ((fun o => Option.elim o t u) ∘ k) = Function.update u i t := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [k]
    · simp [k, hji]
  simp only [hk_upd, Option.elim_some]
  constructor
  · rintro ⟨hu1, huT⟩
    have hsq : (u i) ^ 2 < 1 := sq_lt_one_iff_abs.mpr hu1
    have hpos : 0 < 1 - (u i) ^ 2 := sub_pos.mpr hsq
    refine ⟨ψ (u i), huT, hpos, ?_⟩
    dsimp [ψ]
    rw [div_mul_cancel₀ _ hpos.ne', sub_self]
  · rintro ⟨t, huT, hpos, heq⟩
    have hsq : (u i) ^ 2 < 1 := sub_pos.mp hpos
    have hu1 : |u i| < 1 := sq_lt_one_iff_abs.mp hsq
    have ht : t = ψ (u i) := (eq_div_iff hpos.ne').mpr (sub_eq_zero.mp heq)
    exact ⟨hu1, ht ▸ huT⟩

private lemma foldr_replaceCoord_eq {m : ℕ} (S : Set (Vec m)) :
    ∀ (L : List (Fin m)), L.Nodup →
      L.foldr replaceCoord S =
        { u : Vec m | (∀ i ∈ L, |u i| < 1) ∧
          (fun j => if j ∈ L then ψ (u j) else u j) ∈ S }
  | [], _ => by
    ext u
    simp
  | i :: L, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨hiL, hL⟩
    rw [List.foldr_cons, foldr_replaceCoord_eq S L hL]
    ext u
    simp only [replaceCoord, Set.mem_setOf_eq, List.mem_cons]
    constructor
    · rintro ⟨hui, hrest, hmem⟩
      refine ⟨?_, ?_⟩
      · rintro j (rfl | hjL)
        · exact hui
        · have hjne : j ≠ i := fun h => hiL (h ▸ hjL)
          simpa [Function.update_of_ne hjne] using hrest j hjL
      · convert hmem using 1
        funext j
        by_cases hji : j = i
        · subst hji
          simp [hiL]
        · simp [hji]
    · rintro ⟨hall, hmem⟩
      refine ⟨hall i (Or.inl rfl), ?_, ?_⟩
      · intro j hjL
        have hjne : j ≠ i := fun h => hiL (h ▸ hjL)
        rw [Function.update_of_ne hjne]
        exact hall j (Or.inr hjL)
      · convert hmem using 1
        funext j
        by_cases hji : j = i
        · subst hji
          simp [hiL]
        · simp [hji]

private lemma defines_compactify {m : ℕ} {S : Set (Vec m)} (hS : Defines false S) :
    Defines false { u : Vec m | (∀ i, |u i| < 1) ∧ (fun i => ψ (u i)) ∈ S } := by
  have hfold : Defines false ((List.finRange m).foldr replaceCoord S) := by
    induction (List.finRange m) with
    | nil => exact hS
    | cons i L ih => exact defines_replaceCoord i ih
  rw [foldr_replaceCoord_eq S (List.finRange m) (List.nodup_finRange m)] at hfold
  convert hfold using 1
  ext u
  simp [List.mem_finRange]

-- Part 2: Measure-theoretic Cavalieri subgraph and diffeomorphism compactification

private lemma hasDerivAt_ψ {t : ℝ} (ht : |t| < 1) : HasDerivAt ψ (ψ' t) t := by
  have hsq : t ^ 2 < 1 := sq_lt_one_iff_abs.mpr ht
  have hden : 1 - t ^ 2 ≠ 0 := (sub_pos.mpr hsq).ne'
  have hnum_d : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hden_d : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - ((1 + 1 : ℕ) : ℝ) * t ^ 1 * 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)
  have hq := hnum_d.div hden_d hden
  refine hq.congr_deriv ?_
  dsimp [ψ']
  ring

private lemma ψ'_pos {t : ℝ} (ht : |t| < 1) : 0 < ψ' t := by
  dsimp [ψ']
  have hsq : t ^ 2 < 1 := sq_lt_one_iff_abs.mpr ht
  have hden : 0 < 1 - t ^ 2 := sub_pos.mpr hsq
  positivity

private lemma ψ_injOn : Set.InjOn ψ (Set.Ioo (-1 : ℝ) 1) := by
  have hstrict : StrictMonoOn ψ (Set.Ioo (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
    · refine continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2)) ?_
      intro t ht
      have habs : |t| < 1 := abs_lt.mpr ht
      exact (sub_pos.mpr (sq_lt_one_iff_abs.mpr habs)).ne'
    · intro t ht
      rw [interior_Ioo] at ht
      have habs : |t| < 1 := abs_lt.mpr ht
      rw [(hasDerivAt_ψ habs).deriv]
      exact ψ'_pos habs
  exact hstrict.injOn

private lemma ψ_surj (y : ℝ) : ∃ t : ℝ, |t| < 1 ∧ ψ t = y := by
  let s : ℝ := Real.sqrt (1 + 4 * y ^ 2)
  let D : ℝ := 1 + s
  have hsqrt_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have habs_le : |2 * y| ≤ s := by
    dsimp [s]
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith
  let t : ℝ := 2 * y / D
  have ht_abs : |t| < 1 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hD_pos, div_lt_one hD_pos]
    dsimp [D]
    linarith
  refine ⟨t, ht_abs, ?_⟩
  have hsqD : s ^ 2 = 1 + 4 * y ^ 2 := Real.sq_sqrt (by positivity)
  have hident : D ^ 2 - (2 * y) ^ 2 = 2 * D := by
    dsimp [D]
    linear_combination hsqD
  have h1mt2 : 1 - t ^ 2 = 2 / D := by
    dsimp [t]
    rw [div_pow, one_sub_div (pow_ne_zero 2 hD_pos.ne'), hident, sq,
      mul_div_mul_right 2 D hD_pos.ne']
  dsimp [ψ]
  rw [h1mt2]
  dsimp [t]
  field_simp [hD_pos.ne']

private lemma compactify_set_volume {m : ℕ} {S : Set (Vec m)}
    (hS_null : NullMeasurableSet S volume) (hS_fin : volume S < ⊤) :
    let U : Set (Vec m) := { u | (∀ i, |u i| < 1) ∧ (fun i => ψ (u i)) ∈ S }
    Integrable (U.indicator (fun u => ∏ i, ψ' (u i))) volume ∧
      (volume S).toReal = ∫ u, U.indicator (fun u => ∏ i, ψ' (u i)) u := by
  intro U
  let T : Set (Vec m) := toMeasurable volume S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume S
  have hST_ae : S =ᵐ[volume] T := hS_null.toMeasurable_ae_eq.symm
  have hvol_eq : volume T = volume S := measure_toMeasurable S
  have hT_fin : volume T < ⊤ := hvol_eq.trans_lt hS_fin
  have hT_int : Integrable (T.indicator (1 : Vec m → ℝ)) volume :=
    (integrable_indicator_iff hT_meas).mpr (MeasureTheory.integrableOn_const (hs := hT_fin.ne))
  have hST_ind_ae : S.indicator (1 : Vec m → ℝ) =ᵐ[volume] T.indicator (1 : Vec m → ℝ) := by
    filter_upwards [hST_ae] with x hx
    have hmem : x ∈ S ↔ x ∈ T := Iff.of_eq hx
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun ht => h (hmem.mpr ht))]
  have hS_int : Integrable (S.indicator (1 : Vec m → ℝ)) volume :=
    hT_int.congr hST_ind_ae.symm
  have hS_val : (∫ x, S.indicator (1 : Vec m → ℝ) x) = (volume S).toReal := by
    rw [integral_congr_ae hST_ind_ae, MeasureTheory.integral_indicator_one hT_meas,
      Measure.real_def, hvol_eq]
  let Cube : Set (Vec m) := { u | ∀ i, |u i| < 1 }
  have hCube_open : IsOpen Cube := by
    have heq : Cube = ⋂ i : Fin m, (fun u : Vec m => u i) ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
      ext u; simp [Cube, abs_lt]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have hCube_meas : MeasurableSet Cube := hCube_open.measurableSet
  let Ψ : Vec m → Vec m := fun u i => ψ (u i)
  let L : Vec m → (Vec m →L[ℝ] Vec m) :=
    fun u => ContinuousLinearMap.pi
      (fun i => (ψ' (u i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
  have hΨ_deriv : ∀ u ∈ Cube, HasFDerivWithinAt Ψ (L u) Cube u := by
    intro u hu
    apply HasFDerivAt.hasFDerivWithinAt
    rw [hasFDerivAt_pi]
    intro i
    exact (hasDerivAt_ψ (hu i)).comp_hasFDerivAt u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt
  have hΨ_inj : Set.InjOn Ψ Cube := by
    intro u₁ hu₁ u₂ hu₂ hΨeq
    funext i
    exact ψ_injOn (abs_lt.mp (hu₁ i)) (abs_lt.mp (hu₂ i)) (congrFun hΨeq i)
  have hΨ_surj : Ψ '' Cube = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    choose t ht_abs ht_eq using fun i => ψ_surj (x i)
    exact ⟨t, ht_abs, funext ht_eq⟩
  have hdet : ∀ u ∈ Cube, |(L u).det| = ∏ i : Fin m, ψ' (u i) := by
    intro u hu
    have hmat : LinearMap.toMatrix' (L u).toLinearMap = Matrix.diagonal (fun i => ψ' (u i)) := by
      ext i j
      simp [L, Matrix.diagonal, Pi.single_apply]
    have hdet_raw : (L u).det = ∏ i : Fin m, ψ' (u i) := by
      change LinearMap.det (L u).toLinearMap = _
      rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]
    rw [hdet_raw, abs_of_pos (Finset.prod_pos (fun i _ => ψ'_pos (hu i)))]
  let g : Vec m → ℝ := S.indicator (1 : Vec m → ℝ)
  have hg_on : IntegrableOn g (Ψ '' Cube) volume := by
    rw [hΨ_surj]
    exact integrableOn_univ.mpr hS_int
  have hpull_int : IntegrableOn (fun u => |(L u).det| • g (Ψ u)) Cube volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hCube_meas hΨ_deriv hΨ_inj g).mp hg_on
  have hpull_eq : (∫ x in Ψ '' Cube, g x) = ∫ u in Cube, |(L u).det| • g (Ψ u) :=
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      volume hCube_meas hΨ_deriv hΨ_inj g
  have hind_eq : Cube.indicator (fun u => |(L u).det| • g (Ψ u)) =
      U.indicator (fun u => ∏ i : Fin m, ψ' (u i)) := by
    funext u
    by_cases huC : u ∈ Cube
    · rw [Set.indicator_of_mem huC, hdet u huC]
      by_cases huS : Ψ u ∈ S
      · have huU : u ∈ U := ⟨huC, huS⟩
        simp [g, huS, huU]
      · have huU : u ∉ U := fun h => huS h.2
        simp [g, huS, huU]
    · have huU : u ∉ U := fun h => huC h.1
      simp [huC, huU]
  have hU_int : Integrable (U.indicator (fun u => ∏ i, ψ' (u i))) volume := by
    rw [← hind_eq]
    exact (integrable_indicator_iff hCube_meas).mpr hpull_int
  refine ⟨hU_int, ?_⟩
  rw [← hS_val, ← MeasureTheory.setIntegral_univ, ← hΨ_surj, hpull_eq,
    ← MeasureTheory.integral_indicator hCube_meas, hind_eq]

private lemma subgraph_volume_eq {n : ℕ} {g : Vec n → ℝ} (hg : Integrable g volume) :
    let S : Set (Vec (n + 1)) := { z | 0 < z 0 ∧ z 0 < g (Fin.tail z) }
    NullMeasurableSet S volume ∧ volume S < ⊤ ∧
      (volume S).toReal = ∫ x, max (g x) 0 := by
  intro S
  let g_pos : Vec n → ℝ := fun x => max (g x) 0
  have hg_pos : Integrable g_pos volume := hg.sup (integrable_zero _ _ _)
  let R : Set (Vec n × ℝ) := regionBetween (0 : Vec n → ℝ) g_pos Set.univ
  have hR_vol : (volume.prod volume) R = ENNReal.ofReal (∫ x, g_pos x) := by
    have h := volume_regionBetween_eq_integral' (μ := (volume : Measure (Vec n)))
      (f := (0 : Vec n → ℝ)) (g := g_pos) (s := Set.univ)
      (integrableOn_univ.mpr (integrable_zero _ _ _))
      (integrableOn_univ.mpr hg_pos)
      MeasurableSet.univ
      (Filter.Eventually.of_forall (fun _ => le_max_right _ _))
    simpa [R, sub_zero, MeasureTheory.setIntegral_univ] using h
  have hR_null : NullMeasurableSet R (volume.prod volume) :=
    nullMeasurableSet_regionBetween volume aemeasurable_const hg_pos.aemeasurable
      MeasurableSet.univ.nullMeasurableSet
  let E : Vec (n + 1) ≃ᵐ Vec n × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).trans
      (MeasurableEquiv.prodComm)
  have hE_pres : MeasurePreserving E volume (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).trans
      MeasureTheory.Measure.measurePreserving_swap
  have hSR : S = E ⁻¹' R := by
    ext z
    change (0 < z 0 ∧ z 0 < g (Fin.tail z)) ↔
      (Fin.tail z ∈ Set.univ ∧ z 0 ∈ Set.Ioo 0 (max (g (Fin.tail z)) 0))
    simp only [Set.mem_univ, true_and, Set.mem_Ioo]
    constructor
    · rintro ⟨hz0, hzg⟩
      exact ⟨hz0, hzg.trans_le (le_max_left _ _)⟩
    · rintro ⟨hz0, hzmax⟩
      rcases max_cases (g (Fin.tail z)) 0 with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax] at hzmax
        exact ⟨hz0, hzmax⟩
      · rw [hmax] at hzmax
        exact absurd (hz0.trans hzmax) (lt_irrefl 0)
  rw [hSR]
  have hS_null : NullMeasurableSet (E ⁻¹' R) volume :=
    hR_null.preimage hE_pres.quasiMeasurePreserving
  have hS_vol : volume (E ⁻¹' R) = ENNReal.ofReal (∫ x, g_pos x) :=
    (hE_pres.measure_preimage hR_null).trans hR_vol
  have h_nn : 0 ≤ ∫ x, g_pos x := integral_nonneg (fun _ => le_max_right _ _)
  refine ⟨hS_null, ?_, ?_⟩
  · rw [hS_vol]
    exact ENNReal.ofReal_lt_top
  · rw [hS_vol, ENNReal.toReal_ofReal h_nn]

lemma compactify_period : OMA.R_mo_332387_R1_H3_R1.H3 := by
  intro n f hf_graph hf_int
  let S_pos : Set (Vec (n + 1)) := { z | 0 < z 0 ∧ z 0 < f (Fin.tail z) }
  let S_neg : Set (Vec (n + 1)) := { z | 0 < z 0 ∧ z 0 < -f (Fin.tail z) }
  have hS_pos_def : Defines false S_pos := defines_subgraph_pos hf_graph
  have hS_neg_def : Defines false S_neg := defines_subgraph_neg hf_graph
  rcases subgraph_volume_eq hf_int with ⟨hS_pos_null, hS_pos_fin, hS_pos_eq⟩
  rcases subgraph_volume_eq hf_int.neg with ⟨hS_neg_null, hS_neg_fin, hS_neg_eq⟩
  let U_pos : Set (Vec (n + 1)) := { u | (∀ i, |u i| < 1) ∧ (fun i => ψ (u i)) ∈ S_pos }
  let U_neg : Set (Vec (n + 1)) := { u | (∀ i, |u i| < 1) ∧ (fun i => ψ (u i)) ∈ S_neg }
  rcases compactify_set_volume hS_pos_null hS_pos_fin with ⟨hU_pos_int, hU_pos_val⟩
  rcases compactify_set_volume hS_neg_null hS_neg_fin with ⟨hU_neg_int, hU_neg_val⟩
  refine ⟨U_pos, U_neg, defines_compactify hS_pos_def, defines_compactify hS_neg_def,
    fun _ hu => hu.1, fun _ hu => hu.1, hU_pos_int, hU_neg_int, ?_⟩
  have hf_split : f = (fun x => max (f x) 0) - (fun x => max (-f x) 0) := by
    funext x
    simp only [Pi.sub_apply]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hint_pos : Integrable (fun x => max (f x) 0) volume :=
    hf_int.sup (integrable_zero _ _ _)
  have hint_neg : Integrable (fun x => max (-f x) 0) volume :=
    hf_int.neg.sup (integrable_zero _ _ _)
  calc
    (∫ x, f x) = ∫ x, ((fun x => max (f x) 0) x - (fun x => max (-f x) 0) x) :=
      congrArg (fun g => ∫ x, g x) hf_split
    _ = (∫ x, max (f x) 0) - (∫ x, max (-f x) 0) :=
      integral_sub hint_pos hint_neg
    _ = (volume S_pos).toReal - (volume S_neg).toReal :=
      congrArg₂ Sub.sub hS_pos_eq.symm hS_neg_eq.symm
    _ = (∫ u, U_pos.indicator (fun u => ∏ i, ψ' (u i)) u) -
        (∫ u, U_neg.indicator (fun u => ∏ i, ψ' (u i)) u) :=
      congrArg₂ Sub.sub hU_pos_val hU_neg_val

end OMA.P_mo_332387_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_332387_R1_H3_R1.H3 :=
  OMA.P_mo_332387_R1_H3_R1_H3.compactify_period
