import OMAReductions.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1
/- Adapted from OpenAI, openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
Apache-2.0. The construction is q32 in OAI.Dynamics.MultipleMixing.WeakLimits. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace Set
open scoped Topology BigOperators

namespace RecoveryRokhlin

variable {I X : Type} [TopologicalSpace X]

abbrev q1 (I X : Type) (n : ℕ) := (Fin n → I) → X

def q2 (S : X → X) (n : ℕ) (y : q1 I X n) : q1 I X n := fun v => S (y v)

def q3 (n : ℕ) (a : Fin (n+1)) (i : I) (y : q1 I X (n+1)) : q1 I X n := fun v => y (a.insertNth i v)

def q9 (T : X → X) (d : I → ℕ) (n : ℕ) (y : q1 I X n) : q1 I X (n+1) :=
  fun v => T^[d (v 0)] (y fun j => v j.succ)

lemma q10 {T : X → X} (hT : Continuous T) (d : I → ℕ) (n : ℕ) : Continuous (q9 T d n) :=
  continuous_pi fun _ => (hT.iterate _).comp (continuous_apply _)

lemma q11 {S : X → X} (hS : Continuous S) (n : ℕ) : Continuous (q2 (I := I) S n) :=
  continuous_pi fun _ => hS.comp (continuous_apply _)

lemma q12 (n : ℕ) (a : Fin (n+1)) (i : I) : Continuous (q3 (X := X) n a i) :=
  continuous_pi fun _ => continuous_apply _

lemma q16 (T : X → X) (d : I → ℕ) (n : ℕ) (a : Fin (n+1)) (i : I) :
    q3 (n+1) a.succ i ∘ q9 T d (n+1) = q9 T d n ∘ q3 n a i := by
  funext y v
  induction v using Fin.consCases
  simp [q3, q9, Fin.insertNth_succ_cons]

variable [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype I] {T : X → X} (hT : Continuous T) (d : ℕ → I → ℕ) (μ : ProbabilityMeasure X)

def q23 : (n : ℕ) → ProbabilityMeasure (q1 I X n)
  | 0 => μ.map (f := fun x (_ : Fin 0 → I) => x) (by fun_prop)
  | n+1 => (Ultrafilter.map (fun b => (q23 n).map (q10 hT (d b) n).measurable.aemeasurable) (.of atTop)).lim

lemma q24 (n : ℕ) : Tendsto (fun b => (q23 hT d μ n).map (q10 hT (d b) n).measurable.aemeasurable)
    (.of atTop : Ultrafilter ℕ) (𝓝 (q23 hT d μ (n+1))) :=
  (Ultrafilter.map _ _).le_nhds_lim

lemma q35 {B : Type} [TopologicalSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    {n : ℕ} {g : q1 I X (n+1) → B} (hg : Continuous g) {ν : ℕ → ProbabilityMeasure B}
    {R : ProbabilityMeasure B} (h : Tendsto ν (.of atTop : Ultrafilter ℕ) (𝓝 R))
    (he : ∀ b, (q23 hT d μ n).toMeasure.map (g ∘ q9 T (d b) n) = ν b) :
    (q23 hT d μ (n+1)).toMeasure.map g = R :=
  congrArg ProbabilityMeasure.toMeasure <| tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_map hg).tendsto _).comp (q24 hT d μ n))
    (h.congr fun b => Subtype.ext <| (he b).symm.trans
      (Measure.map_map hg.measurable (q10 hT _ _).measurable).symm)

lemma q26 {S : X → X} (hS : Continuous S) (hμ : MeasurePreserving S μ μ)
    (hc : Function.Commute S T) (n : ℕ) :
    (q23 hT d μ n).toMeasure.map (q2 S n) = q23 hT d μ n := by
  induction n with
  | zero =>
    have hm : Measurable fun (x : X) (_ : Fin 0 → I) => x := by fun_prop
    exact (Measure.map_map (q11 hS 0).measurable hm).trans <|
      (Measure.map_map hm hμ.measurable).symm.trans <| congrArg (Measure.map _) hμ.map_eq
  | succ n ih =>
    refine q35 hT d μ (q11 hS _) (q24 hT d μ n) fun b => ?_
    have : q2 S (n+1) ∘ q9 T (d b) n = q9 T (d b) n ∘ q2 (I := I) S n :=
      funext fun _ => funext fun _ => hc.iterate_right _ _
    rw [this, ← Measure.map_map (q10 hT _ _).measurable (q11 hS _).measurable, ih]
    rfl

lemma q28 (hμ : MeasurePreserving T μ μ) (i : I) (n : ℕ) (a : Fin (n+1)) :
    (q23 hT d μ (n+1)).toMeasure.map (q3 n a i) = q23 hT d μ n := by
  cases a using Fin.cases with
  | zero =>
    exact q35 hT d μ (q12 _ _ _) tendsto_const_nhds fun b =>
      q26 hT d μ (hT.iterate (d b i)) (hμ.iterate _) (.iterate_self _ _) n
  | succ a =>
    cases n with
    | zero => exact a.elim0
    | succ n =>
      refine q35 hT d μ (q12 _ _ _) (q24 hT d μ n) fun b => ?_
      rw [q16, ← Measure.map_map (q10 hT _ _).measurable (q12 _ _ _).measurable, q28 hμ i n a]
      rfl

lemma q29 (hr : ∀ J : Finset I, J ≠ .univ → ∀ s : J → Set X, (∀ j, MeasurableSet (s j)) →
      Tendsto (fun b => μ.toMeasure (⋂ j : J, T^[d b j] ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ.toMeasure (s j))))
    (J : Finset I) (hJ : J ≠ .univ) (n : ℕ) :
    (q23 hT d μ (n+1)).toMeasure.map (fun y (j : J) => q3 n (Fin.last n) j.1 y) =
      Measure.pi fun _ : J => (q23 hT d μ n).toMeasure := by
  induction n with
  | zero =>
    have hm (b) : Continuous fun x (j : J) => T^[d b j] x := continuous_pi fun _ => hT.iterate _
    have hc : Continuous fun (z : J → X) j (_ : Fin 0 → I) => z j := by fun_prop
    have h : Tendsto (fun b => μ.map (hm b).measurable.aemeasurable) atTop
        (𝓝 (ProbabilityMeasure.pi fun _ => μ)) := by
      apply isPiSystem_pi.tendsto_probabilityMeasure_of_tendsto_of_mem
      · rintro _ ⟨s, hs, rfl⟩
        exact .univ_pi fun j => hs j trivial
      · intro u hu x hx
        obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp hu x hx
        exact ⟨_, ⟨s, fun j _ => (hs j).1.measurableSet, rfl⟩,
          set_pi_mem_nhds finite_univ fun j _ => (hs j).1.mem_nhds (hs j).2, hsub⟩
      · rintro _ ⟨s, hs, rfl⟩
        refine (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp ?_
        convert hr J hJ s (fun j => hs j trivial) using 2 with b
        · refine (Measure.map_apply (hm b).measurable (.univ_pi fun j => hs j trivial)).trans ?_
          congr 1; ext; simp
        · exact Measure.pi_pi _ _
    refine (q35 hT d μ (g := fun y (j : J) => q3 0 (Fin.last 0) j.1 y)
      (continuous_pi fun _ => q12 _ _ _)
      ((((ProbabilityMeasure.continuous_map hc).tendsto _).comp h).mono_left (Ultrafilter.of_le _))
      fun b => ?_).trans (Measure.pi_map_pi (f := fun _ x _ => x) fun _ =>
        Measurable.aemeasurable (by fun_prop))
    exact (Measure.map_map ((continuous_pi fun _ => q12 _ _ _).comp (q10 hT _ _)).measurable
      (by fun_prop)).trans (Measure.map_map hc.measurable (hm b).measurable).symm
  | succ n ih =>
    refine q35 hT d μ (g := fun y (j : J) => q3 (n+1) (Fin.last _) j.1 y)
      (continuous_pi fun _ => q12 _ _ _)
      (((ProbabilityMeasure.continuous_pi (α := fun _ : J => q1 I X (n+1))).tendsto _).comp
        (tendsto_pi_nhds.mpr fun _ => q24 hT d μ n)) fun b => ?_
    have he : (fun y (j : J) => q3 (n+1) (Fin.last _) j.1 y) ∘ q9 T (d b) (n+1) =
        (fun z j => q9 T (d b) n (z j)) ∘ fun y (j : J) => q3 n (Fin.last n) j.1 y :=
      funext fun y => funext fun j => congrFun (q16 T (d b) n (Fin.last n) j.1) y
    rw [he]
    exact (Measure.map_map
      (measurable_pi_lambda _ fun j => (q10 hT _ _).measurable.comp (measurable_pi_apply j))
      (continuous_pi fun _ => q12 _ _ _).measurable).symm.trans <| (congrArg _ ih).trans <|
      Measure.pi_map_pi fun _ => (q10 hT _ _).measurable.aemeasurable

end RecoveryRokhlin

open RecoveryRokhlin

theorem OMA.solution : OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro X I _ _ _ _ _ _ _ _ μ _ S hp d hr f δ hc
  let ν : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  refine ⟨q23 S.continuous d ν, ?_, fun n => ⟨(q11 S.continuous n).measurable,
    q26 S.continuous d ν S.continuous hp (fun _ => rfl) n⟩,
    fun n a i => q28 S.continuous d ν hp i n a, fun n J hJ => q29 S.continuous d ν hr J hJ n, ?_⟩
  · exact (Measure.map_map (measurable_pi_apply _) (by fun_prop)).trans Measure.map_id
  · let F : C(q1 I X 1, ℝ) := ⟨fun y => ∏ i, f i (y fun _ => i), by fun_prop⟩
    refine ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp
      (q24 S.continuous d ν 0)) (.of_forall fun b => ?_)
    have hm : Measurable fun (x : X) (_ : Fin 0 → I) => x := by fun_prop
    change δ ≤ ∫ y, F y ∂((μ.map fun x _ => x).map (q9 S (d b) 0))
    rw [Measure.map_map (q10 S.continuous _ _).measurable hm,
      integral_map ((q10 S.continuous _ _).measurable.comp hm).aemeasurable
        F.continuous.aestronglyMeasurable]
    exact hc b
end
