import OMAReductions.R_mo_332387_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_332387_R1_H2

open OMA.S_mo_332387 MeasureTheory Set
open MvPolynomial (X C aeval)

private theorem reindex {ι κ : Type} {s : Set (ι → ℝ)}
    (h : Defines true s) (e : ι → κ) :
    Defines true {z : κ → ℝ | z ∘ e ∈ s} := by
  induction h generalizing κ with
  | poly p =>
      simpa only [Set.mem_ofPred_eq, MvPolynomial.aeval_rename] using Defines.poly (analytic := true) (MvPolynomial.rename e p)
  | restricted args out g hg ha =>
      exact Defines.restricted (e ∘ args) (e out) g hg ha
  | inter _ _ hs ht =>
      exact Defines.inter (hs e) (ht e)
  | compl _ hs =>
      exact Defines.compl (hs e)
  | @proj ι s _ hs =>
      have h := Defines.proj (hs (Option.map e))
      convert h using 1
      ext z
      change (∃ t : ℝ, (fun i => Option.elim i t (z ∘ e)) ∈ s) ↔
        ∃ t : ℝ, (fun i => Option.elim i t z) ∘ Option.map e ∈ s
      have he (t : ℝ) : (fun i => Option.elim i t (z ∘ e)) =
          (fun i => Option.elim i t z) ∘ Option.map e := by
        funext i
        cases i <;> rfl
      simp only [he]

private theorem graph_reindex {ι κ : Type} {f : (ι → ℝ) → ℝ}
    (h : HasGraph true f) (e : ι → κ) :
    HasGraph true (fun z => f (z ∘ e)) :=
  reindex h (Option.map e)

private theorem defines_union {ι : Type} {s t : Set (ι → ℝ)}
    (hs : Defines true s) (ht : Defines true t) : Defines true (s ∪ t) := by
  simpa only [Set.compl_inter, compl_compl] using Defines.compl (Defines.inter (Defines.compl hs) (Defines.compl ht))

private theorem eq_poly {ι : Type} (p : MvPolynomial ι ℚ) :
    Defines true {z : ι → ℝ | aeval z p = 0} := by
  convert Defines.compl (defines_union (Defines.poly p) (Defines.poly (-p))) using 1
  ext z
  change aeval z p = 0 ↔ ¬ (0 < aeval z p ∨ 0 < aeval z (-p))
  rw [map_neg]
  constructor
  · intro h
    simp [h]
  · intro h
    push Not at h
    linarith [h.1, h.2]

private theorem compose_graph {ι : Type} {f : (ι → ℝ) → ℝ}
    {g : (Option ι → ℝ) → ℝ} (hf : HasGraph true f) (hg : HasGraph true g) :
    HasGraph true (fun x => g (fun j => Option.elim j (f x) x)) := by
  let e : Option ι → Option (Option ι) := fun j => j.map some
  let k : Option (Option ι) → Option (Option ι) :=
    fun j => Option.elim j (some none) (fun i => Option.elim i none (some ∘ some))
  have h := Defines.proj (Defines.inter (reindex hf e) (reindex hg k))
  unfold HasGraph
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  have he (t : ℝ) : ((fun i => Option.elim i t z) ∘ e) ∘ some = z ∘ some := rfl
  have hk (t : ℝ) : ((fun i => Option.elim i t z) ∘ k) ∘ some =
      (fun j => Option.elim j t (z ∘ some)) := by
    funext i
    cases i <;> rfl
  simp only [he, hk]
  change (z none = g (fun j => Option.elim j (f (z ∘ some)) (z ∘ some))) ↔
    ∃ t : ℝ, (t = f (z ∘ some)) ∧ (z none = g (fun j => Option.elim j t (z ∘ some)))
  constructor
  · intro hz
    exact ⟨_, rfl, hz⟩
  · rintro ⟨_, rfl, hz⟩
    exact hz

private theorem graph_poly {ι : Type} (p : MvPolynomial ι ℚ) :
    HasGraph true (fun z => aeval z p) := by
  have h := eq_poly (X none - MvPolynomial.rename some p)
  simpa only [HasGraph, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
    sub_eq_zero] using h

private theorem graph_bin {ι : Type} {f g : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) (hg : HasGraph true g) (p : MvPolynomial (Option (Option ι)) ℚ) :
    HasGraph true (fun x => aeval (fun j => Option.elim j (f x)
      (fun i => Option.elim i (g x) x)) p) := by
  have h := compose_graph hg (compose_graph (graph_reindex hf some) (graph_poly p))
  exact h

private theorem graph_add {ι : Type} {f g : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) (hg : HasGraph true g) : HasGraph true (f + g) := by
  have h := graph_bin hf hg (X none + X (some none))
  have he (x : ι → ℝ) :
      aeval (fun j => Option.elim j (f x) (fun i => Option.elim i (g x) x))
        (X none + X (some none) : MvPolynomial (Option (Option ι)) ℚ) = (f + g) x := by
    rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  simpa only [he] using h

private theorem graph_mul {ι : Type} {f g : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) (hg : HasGraph true g) : HasGraph true (f * g) := by
  have h := graph_bin hf hg (X none * X (some none))
  have he (x : ι → ℝ) :
      aeval (fun j => Option.elim j (f x) (fun i => Option.elim i (g x) x))
        (X none * X (some none) : MvPolynomial (Option (Option ι)) ℚ) = (f * g) x := by
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  simpa only [he] using h

private theorem graph_piecewise {ι : Type} {s : Set (ι → ℝ)} [DecidablePred (· ∈ s)]
    {f g : (ι → ℝ) → ℝ} (hs : Defines true s) (hf : HasGraph true f) (hg : HasGraph true g) :
    HasGraph true (s.piecewise f g) := by
  unfold HasGraph at hf hg ⊢
  have h := defines_union (Defines.inter (reindex hs some) hf)
    (Defines.inter (Defines.compl (reindex hs some)) hg)
  convert h using 1
  ext z
  by_cases hz : z ∘ some ∈ s <;>
    simp [Set.piecewise, hz]

private theorem graph_inv {ι : Type} {f : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) : HasGraph true (fun z => (f z)⁻¹) := by
  let p : MvPolynomial (Option (Option ι)) ℚ := X (some none)
  have hz := eq_poly p
  have ho := eq_poly (X none : MvPolynomial (Option (Option ι)) ℚ)
  have hm := eq_poly (X none * p - 1)
  have h := defines_union (Defines.inter hz ho) (Defines.inter (Defines.compl hz) hm)
  refine compose_graph (g := fun z => (z none)⁻¹) hf ?_
  unfold HasGraph
  convert h using 1
  ext z
  change z none = (z (some none))⁻¹ ↔
    (aeval z p = 0 ∧ aeval z (X none) = 0) ∨
    (¬ aeval z p = 0 ∧ aeval z (X none * p - 1) = 0)
  simp only [p, MvPolynomial.aeval_X, map_sub, map_mul, map_one, sub_eq_zero]
  by_cases hz : z (some none) = 0
  · simp [hz]
  · simp only [hz, false_and, not_false_eq_true, true_and, false_or]
    simpa only [one_div, one_mul] using (eq_div_iff hz : z none = 1 / z (some none) ↔ _)

end OMA.P_mo_332387_R1_H2

namespace OMA.P_mo_332387_R1_H2

open OMA.S_mo_332387 MeasureTheory Set
open MvPolynomial (X aeval)

private def cube (ι : Type) : Set (ι → ℝ) := Icc 0 1

private theorem cube_defines {ι κ : Type} [Fintype κ] (e : κ → ι) :
    Defines true {z : ι → ℝ | z ∘ e ∈ cube κ} := by
  classical
  have hx (i : κ) : Defines true {z : ι → ℝ | z (e i) ∈ Icc (0 : ℝ) 1} := by
    have l := Defines.compl (Defines.poly (analytic := true) (-X (e i)))
    have r := Defines.compl (Defines.poly (analytic := true) (X (e i) - 1))
    have he : {z : ι → ℝ | z (e i) ∈ Icc (0 : ℝ) 1} =
        ({z | 0 < aeval z (-X (e i) : MvPolynomial ι ℚ)}ᶜ ∩
         {z | 0 < aeval z (X (e i) - 1 : MvPolynomial ι ℚ)}ᶜ) := by
      ext z
      simp [not_lt, sub_pos]
    rw [he]
    exact Defines.inter l r
  have aux (s : Finset κ) :
      Defines true {z : ι → ℝ | ∀ j ∈ s, z (e j) ∈ Icc (0 : ℝ) 1} := by
    induction s using Finset.induction_on with
    | empty =>
        have h := eq_poly (0 : MvPolynomial ι ℚ)
        simpa using h
    | insert i s hi ih =>
        simpa only [Finset.forall_mem_insert, Set.ofPred_and] using Defines.inter (hx i) ih
  have h := aux Finset.univ
  simpa only [Finset.mem_univ, forall_const, cube, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply, Function.comp_apply, forall_and] using h

private noncomputable def density (κ : Type) [Fintype κ] : (κ → ℝ) → ℝ :=
  (cube κ).indicator (fun _ => 1)

private theorem graph_cut {ι κ : Type} [Fintype κ] (e : κ → ι)
    {f : (ι → ℝ) → ℝ} (hf : HasGraph true f) :
    HasGraph true (fun z => (cube κ).indicator (fun _ => f z) (z ∘ e)) := by
  classical
  have hz : HasGraph true (fun _ : ι → ℝ => 0) := by
    simpa only [map_zero] using graph_poly (0 : MvPolynomial ι ℚ)
  have h := graph_piecewise (cube_defines e) hf hz
  have he : (fun z => (cube κ).indicator (fun _ => f z) (z ∘ e)) =
      {z | z ∘ e ∈ cube κ}.piecewise f (fun _ => 0) := by
    funext z
    by_cases hz' : z ∘ e ∈ cube κ <;> simp [Set.indicator, Set.piecewise, hz']
  rw [he]
  exact h

private theorem density_graph {ι κ : Type} [Fintype κ] (e : κ → ι) :
    HasGraph true (fun z => density κ (z ∘ e)) := by
  have h : HasGraph true (fun _ : ι → ℝ => 1) := by
    simpa only [map_one] using graph_poly (1 : MvPolynomial ι ℚ)
  exact graph_cut e h

private theorem density_int (κ : Type) [Fintype κ] :
    Integrable (density κ) ∧ (∫ y, density κ y) = 1 := by
  have hv : volume (cube κ) = 1 := by
    simp [cube, Real.volume_Icc_pi]
  have hm : MeasurableSet (cube κ) := measurableSet_Icc
  constructor
  · exact (integrableOn_const (C := (1 : ℝ)) (by simp [hv])).integrable_indicator hm
  · rw [density, integral_indicator hm, setIntegral_const, measureReal_def, hv]
    simp

private theorem log_kernel (a : ℝ) (ha : 0 < a) :
    let f := fun t : ℝ => (a - 1) / (1 + t * (a - 1))
    Integrable ((Icc (0 : ℝ) 1).indicator f) ∧
      (∫ t, (Icc (0 : ℝ) 1).indicator f t) = Real.log a := by
  dsimp
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 + t * (a - 1) := by
    have h0 := ht.1
    have h1 := ht.2
    rcases le_or_gt 0 (a - 1) with h | h
    · nlinarith [mul_nonneg h0 h]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr h.le)]
  have hc : ContinuousOn (fun t : ℝ => (a - 1) / (1 + t * (a - 1))) (Icc 0 1) := by
    exact continuousOn_const.div (by fun_prop) (fun t ht => (hp t ht).ne')
  constructor
  · exact (hc.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t => Real.log (1 + t * (a - 1)))
          ((a - 1) / (1 + t * (a - 1))) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have h := (((hasDerivAt_id t).mul_const (a - 1)).const_add 1).log (hp t ht).ne'
      simpa [div_eq_mul_inv, mul_comm] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hc.intervalIntegrable_of_Icc zero_le_one)]
    simp

private def Rep {n : ℕ} (g : Vec n → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (f : (Fin n ⊕ κ → ℝ) → ℝ), HasGraph true f ∧
    ∀ x : Vec n, Integrable (fun y : κ → ℝ => f (Sum.elim x y)) ∧
      (∫ y : κ → ℝ, f (Sum.elim x y)) = g x

private theorem rep_basic {n : ℕ} {g : Vec n → ℝ} (hg : HasGraph true g) : Rep g := by
  refine ⟨Fin 1, inferInstance, (fun z => g (z ∘ Sum.inl) * density (Fin 1) (z ∘ Sum.inr)),
    graph_mul (graph_reindex hg Sum.inl) (density_graph Sum.inr), ?_⟩
  intro x
  change Integrable (fun y => g x * density (Fin 1) y) ∧
    (∫ y, g x * density (Fin 1) y) = g x
  exact ⟨(density_int (Fin 1)).1.const_mul (g x),
    by rw [integral_const_mul, (density_int (Fin 1)).2, mul_one]⟩

private theorem rep_log {n : ℕ} {g : Vec n → ℝ}
    (hg : HasGraph true g) (hp : ∀ x, 0 < g x) : Rep (fun x => Real.log (g x)) := by
  let v : (Fin n ⊕ Fin 1 → ℝ) → ℝ := fun z => g (z ∘ Sum.inl) - 1
  let t : (Fin n ⊕ Fin 1 → ℝ) → ℝ := fun z => z (Sum.inr 0)
  have hv : HasGraph true v := by
    have h := graph_bin (graph_reindex hg (Sum.inl : Fin n → Fin n ⊕ Fin 1))
      (graph_poly (0 : MvPolynomial (Fin n ⊕ Fin 1) ℚ)) (X none - 1)
    have he (z : Fin n ⊕ Fin 1 → ℝ) :
        aeval (fun j => Option.elim j (g (z ∘ Sum.inl))
          (fun i => Option.elim i 0 z)) (X none - 1 : MvPolynomial (Option (Option (Fin n ⊕ Fin 1))) ℚ) =
        v z := by
      rw [map_sub, MvPolynomial.aeval_X, map_one]
      rfl
    simpa only [map_zero, he] using h
  have ht : HasGraph true t := by
    simpa only [MvPolynomial.aeval_X] using graph_poly (X (Sum.inr (0 : Fin 1)) :
      MvPolynomial (Fin n ⊕ Fin 1) ℚ)
  have ho : HasGraph true (fun _ : Fin n ⊕ Fin 1 → ℝ => 1) := by
    simpa only [map_one] using graph_poly (1 : MvPolynomial (Fin n ⊕ Fin 1) ℚ)
  let f : (Fin n ⊕ Fin 1 → ℝ) → ℝ := fun z => v z / (1 + t z * v z)
  have hf : HasGraph true f := by
    simpa only [f, div_eq_mul_inv, Pi.mul_def, Pi.add_def] using graph_mul hv (graph_inv (graph_add ho (graph_mul ht hv)))
  refine ⟨Fin 1, inferInstance,
    (fun z => (cube (Fin 1)).indicator (fun _ => f z) (z ∘ Sum.inr)),
    graph_cut Sum.inr hf, ?_⟩
  intro x
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem := volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  let k := (Icc (0 : ℝ) 1).indicator (fun u => (g x - 1) / (1 + u * (g x - 1)))
  have he (y : Fin 1 → ℝ) :
      (cube (Fin 1)).indicator (fun _ => f (Sum.elim x y)) (Sum.elim x y ∘ Sum.inr) =
      k (e y) := by
    have hmem : y ∈ cube (Fin 1) ↔ y 0 ∈ Icc (0 : ℝ) 1 := by
      change ((∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1)) ↔ _
      simp only [Fin.forall_fin_one, Set.mem_Icc]
    simp [k, e, MeasurableEquiv.piUnique, t, v, f, Set.indicator, hmem, Function.comp_def]
  have hk := log_kernel (g x) (hp x)
  simp only [he]
  exact ⟨(hem.integrable_comp_emb e.measurableEmbedding).mpr hk.1,
    (hem.integral_comp' k).trans hk.2⟩

end OMA.P_mo_332387_R1_H2

namespace OMA.P_mo_332387_R1_H2

open OMA.S_mo_332387 MeasureTheory Set

private def left {ι κ η : Type} : ι ⊕ κ → ι ⊕ (κ ⊕ η) :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private def right {ι κ η : Type} : ι ⊕ η → ι ⊕ (κ ⊕ η) :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

private theorem rep_join {n : ℕ} {κ η : Type} [Fintype κ] [Fintype η]
    {g : Vec n → ℝ} {f : (Fin n ⊕ (κ ⊕ η) → ℝ) → ℝ} (hf : HasGraph true f)
    (hi : ∀ x : Vec n,
      Integrable (fun yz : (κ → ℝ) × (η → ℝ) => f (Sum.elim x (Sum.elim yz.1 yz.2)))
        (volume.prod volume) ∧
      (∫ yz : (κ → ℝ) × (η → ℝ), f (Sum.elim x (Sum.elim yz.1 yz.2)) ∂volume.prod volume) = g x) :
    Rep g := by
  refine ⟨κ ⊕ η, inferInstance, f, hf, ?_⟩
  intro x
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ η => ℝ)).symm
  have hem := measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ η => (volume : Measure ℝ))
  let k := fun y : κ ⊕ η → ℝ => f (Sum.elim x y)
  have h := hi x
  exact ⟨(hem.integrable_comp_emb e.measurableEmbedding).mp h.1,
    (hem.integral_comp' k).symm.trans h.2⟩

private theorem rep_add {n : ℕ} {g h : Vec n → ℝ} (rg : Rep g) (rh : Rep h) :
    Rep (g + h) := by
  obtain ⟨κ, _, f, hf, ifib⟩ := rg
  obtain ⟨η, _, j, hj, jfib⟩ := rh
  let f₁ : (Fin n ⊕ (κ ⊕ η) → ℝ) → ℝ := fun z => f (z ∘ left)
  let j₂ : (Fin n ⊕ (κ ⊕ η) → ℝ) → ℝ := fun z => j (z ∘ right)
  let d₁ : (Fin n ⊕ (κ ⊕ η) → ℝ) → ℝ := fun z => density κ (z ∘ (Sum.inr ∘ Sum.inl))
  let d₂ : (Fin n ⊕ (κ ⊕ η) → ℝ) → ℝ := fun z => density η (z ∘ (Sum.inr ∘ Sum.inr))
  refine rep_join (f := f₁ * d₂ + d₁ * j₂)
    (graph_add
      (graph_mul (graph_reindex hf left) (density_graph (Sum.inr ∘ Sum.inr)))
      (graph_mul (density_graph (Sum.inr ∘ Sum.inl)) (graph_reindex hj right))) ?_
  intro x
  let a := fun y => f (Sum.elim x y)
  let b := fun z => j (Sum.elim x z)
  have ha := ifib x
  have hb := jfib x
  have h₁ := ha.1.mul_prod (density_int η).1
  have h₂ := (density_int κ).1.mul_prod hb.1
  have hleft (y : κ → ℝ) (z : η → ℝ) : Sum.elim x (Sum.elim y z) ∘ left = Sum.elim x y := by
    funext i
    cases i <;> rfl
  have hright (y : κ → ℝ) (z : η → ℝ) : Sum.elim x (Sum.elim y z) ∘ right = Sum.elim x z := by
    funext i
    cases i <;> rfl
  dsimp only [Pi.add_apply, Pi.mul_apply, f₁, j₂, d₁, d₂]
  simp only [hleft, hright]
  change Integrable (fun yz => a yz.1 * density η yz.2 + density κ yz.1 * b yz.2)
      (volume.prod volume) ∧
    (∫ yz, a yz.1 * density η yz.2 + density κ yz.1 * b yz.2 ∂volume.prod volume) = _
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_prod_mul a (density η), integral_prod_mul (density κ) b, (density_int κ).2,
    (density_int η).2, mul_one, one_mul, ha.2, hb.2]

private theorem rep_mul {n : ℕ} {g h : Vec n → ℝ} (rg : Rep g) (rh : Rep h) :
    Rep (g * h) := by
  obtain ⟨κ, _, f, hf, ifib⟩ := rg
  obtain ⟨η, _, j, hj, jfib⟩ := rh
  refine rep_join (f := (fun z => f (z ∘ left) * j (z ∘ right)))
    (graph_mul (graph_reindex hf left) (graph_reindex hj right)) ?_
  intro x
  let a := fun y => f (Sum.elim x y)
  let b := fun z => j (Sum.elim x z)
  have ha := ifib x
  have hb := jfib x
  have hleft (y : κ → ℝ) (z : η → ℝ) : Sum.elim x (Sum.elim y z) ∘ left = Sum.elim x y := by
    funext i
    cases i <;> rfl
  have hright (y : κ → ℝ) (z : η → ℝ) : Sum.elim x (Sum.elim y z) ∘ right = Sum.elim x z := by
    funext i
    cases i <;> rfl
  simp only [hleft, hright]
  exact ⟨ha.1.mul_prod hb.1, (integral_prod_mul a b).trans (congrArg₂ (· * ·) ha.2 hb.2)⟩

private theorem represent {n : ℕ} {g : Vec n → ℝ} (hg : Constructible g) : Rep g := by
  induction hg with
  | basic h => exact rep_basic h
  | log h hp => exact rep_log h hp
  | add _ _ hf hg => exact rep_add hf hg
  | mul _ _ hf hg => exact rep_mul hf hg

private theorem rep_fin {n : ℕ} {g : Vec n → ℝ} (h : Rep g) :
    ∃ (m : ℕ) (f : (Fin n ⊕ Fin m → ℝ) → ℝ), HasGraph true f ∧ FiberIntegral f g := by
  obtain ⟨κ, _, f, hf, hi⟩ := h
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, (fun z => f (z ∘ Sum.map id e)), graph_reindex hf (Sum.map id e), ?_⟩
  intro x
  let l := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) => ℝ) e
  have hem := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card κ) => ℝ) e
  let k := fun y : κ → ℝ => f (Sum.elim x y)
  have hcomp (y : Fin (Fintype.card κ) → ℝ) : Sum.elim x y ∘ Sum.map id e =
      Sum.elim x (l.symm y) := by
    funext i
    cases i <;> rfl
  simp only [hcomp]
  exact ⟨((hem.symm l).integrable_comp_emb l.symm.measurableEmbedding).mpr (hi x).1,
    ((hem.symm l).integral_comp' k).trans (hi x).2⟩

end OMA.P_mo_332387_R1_H2

theorem OMA.solution : OMA.R_mo_332387_R1_H2_R1.H2 := by
  intro n g hg
  exact OMA.P_mo_332387_R1_H2.rep_fin (OMA.P_mo_332387_R1_H2.represent hg)
