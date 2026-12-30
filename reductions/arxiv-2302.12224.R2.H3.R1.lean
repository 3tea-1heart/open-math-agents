import OMAReductions.R_arxiv_2302_12224_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2302_12224_R2_H3_R1

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

private def lateMeeting {V : Type} (n : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {w | ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}

private def infiniteSite {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  (G.connectedComponentMk x).supp.Infinite

def H2 : Prop :=
  ∀ (Ω V : Type) [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (G : Ω → SimpleGraph V)
    (σ : Measure Ω) [IsProbabilityMeasure σ]
    (ρ : Measure (ℕ → V)) [IsProbabilityMeasure ρ],
    (∀ᵐ w ∂ρ.prod ρ, {t : ℕ × ℕ | w.1 t.1 = w.2 t.2}.Finite) →
    (∀ n, ∀ᵐ q ∂σ.prod ρ, infiniteSite (G q.1) (q.2 n)) →
    (∀ n, (σ.prod (ρ.prod ρ)) {q | (G q.1).Reachable (q.2.1 n) (q.2.2 n)}
      ≤ (ρ.prod ρ) (lateMeeting n)) →
    ∀ᵐ ω ∂σ, {C : (G ω).ConnectedComponent | C.supp.Infinite}.Infinite

open OMA.S_arxiv_2302_12224

private def traceForest {d : ℕ} (ω : Configuration d) :=
  edgeGraph fun e => ω e = true

private noncomputable def step {d : ℕ} (ω : Configuration d)
    (x z : Vertex ℤ d) : Vertex ℤ d := by
  classical
  exact if infiniteSite (traceForest ω) z then z else x

private noncomputable def prob {d : ℕ} (ω : Configuration d)
    (x y : Vertex ℤ d) : ℝ :=
  (∑ i : Fin d, ((if step ω x (x + Pi.single i 1) = y then 1 else 0) +
    (if step ω x (x - Pi.single i 1) = y then 1 else 0))) / (2*d : ℝ)

private def pathLaw {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d)
    (ρ : Measure (ℕ → Vertex ℤ d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ (u : ℕ → Vertex ℤ d) (n : ℕ),
    ρ.real {w | ∀ i ≤ n, w i = u i} =
      if u 0 = x then ∏ i ∈ Finset.range n, prob ω (u i) (u (i+1)) else 0

private theorem open_measurable {d : ℕ} (e : Edge ℤ d) :
    MeasurableSet {ω : Configuration d | ω e = true} := by
  change MeasurableSet ((fun ω : Configuration d => ω e) ⁻¹' ({true} : Set Bool))
  exact (measurable_pi_apply e) (measurableSet_singleton true)

private theorem adj_measurable {d : ℕ} (x y : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | (traceForest ω).Adj x y} := by
  classical
  let A (u v : Vertex ℤ d) : Set (Configuration d) :=
    ⋃ i : Fin d, if v = u + Pi.single i 1 then {ω | ω (u, i) = true} else ∅
  have hA (u v) : MeasurableSet (A u v) := by
    refine MeasurableSet.iUnion fun i => ?_
    split_ifs
    · exact open_measurable _
    · exact MeasurableSet.empty
  rw [show {ω : Configuration d | (traceForest ω).Adj x y} =
      (if x = y then ∅ else A x y ∪ A y x) by
    ext ω
    by_cases h : x = y
    · subst y
      simp
    · have hmem (u v) : ω ∈ A u v ↔
          ∃ i : Fin d, ω (u, i) = true ∧ v = u + Pi.single i 1 := by
        simp only [A, Set.mem_iUnion]
        apply exists_congr
        intro i
        split_ifs <;> simp_all
      simp [h, traceForest, edgeGraph, SimpleGraph.fromRel_adj, hmem]]
  split_ifs
  · exact MeasurableSet.empty
  · exact (hA _ _).union (hA _ _)

private def reachIn {d : ℕ} (ω : Configuration d) :
    ℕ → Vertex ℤ d → Vertex ℤ d → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, (traceForest ω).Adj x z ∧ reachIn ω n z y

private theorem reachIn_measurable {d : ℕ} (n : ℕ) (x y : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | reachIn ω n x y} := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = y <;> simp [reachIn, h]
  | succ n ih =>
    rw [show {ω : Configuration d | reachIn ω (n + 1) x y} =
      ⋃ z : Vertex ℤ d, {ω | (traceForest ω).Adj x z} ∩ {ω | reachIn ω n z y} by
        ext ω; simp [reachIn]]
    exact MeasurableSet.iUnion fun z => (adj_measurable x z).inter (ih z)

private theorem reachable_measurable {d : ℕ} (x y : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | (traceForest ω).Reachable x y} := by
  have forward (ω : Configuration d) {u v : Vertex ℤ d} (p : (traceForest ω).Walk u v) :
      ∃ n, reachIn ω n u v := by
    induction p with
    | nil => exact ⟨0, rfl⟩
    | cons h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, h, hn⟩
  have backward (ω : Configuration d) {u v : Vertex ℤ d} {n : ℕ}
      (h : reachIn ω n u v) : (traceForest ω).Reachable u v := by
    induction n generalizing u with
    | zero =>
      change u = v at h
      subst v
      exact SimpleGraph.Reachable.rfl
    | succ n ih =>
      obtain ⟨z, hadj, hz⟩ := h
      exact hadj.reachable.trans (ih hz)
  rw [show {ω : Configuration d | (traceForest ω).Reachable x y} =
      ⋃ n : ℕ, {ω | reachIn ω n x y} by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨p⟩ => forward ω p, fun ⟨_, h⟩ => backward ω h⟩]
  exact MeasurableSet.iUnion fun n => reachIn_measurable n x y

private theorem infiniteSite_measurable {d : ℕ} (x : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | infiniteSite (traceForest ω) x} := by
  classical
  let A (s : Finset (Vertex ℤ d)) : Set (Configuration d) :=
    ⋂ y : Vertex ℤ d, if y ∈ s then Set.univ else {ω | (traceForest ω).Reachable x y}ᶜ
  have hA (s) : MeasurableSet (A s) := by
    refine MeasurableSet.iInter fun y => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact (reachable_measurable x y).compl
  have he : {ω : Configuration d | infiniteSite (traceForest ω) x} =
      (⋃ s : Finset (Vertex ℤ d), A s)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    change ¬ ((traceForest ω).connectedComponentMk x).supp.Finite ↔ _
    apply not_congr
    constructor
    · intro hf
      refine ⟨hf.toFinset, Set.mem_iInter.mpr fun y => ?_⟩
      split_ifs with hy
      · exact Set.mem_univ ω
      · intro hxy
        apply hy
        exact hf.mem_toFinset.mpr
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mpr (SimpleGraph.ConnectedComponent.sound hxy.symm))
    · rintro ⟨s, hs⟩
      refine s.finite_toSet.subset fun y hy => ?_
      have h := Set.mem_iInter.mp hs y
      split_ifs at h with hys
      · exact hys
      · exact (h ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mp hy)
          |> SimpleGraph.ConnectedComponent.exact |>.symm)).elim
  rw [he]
  exact (MeasurableSet.iUnion hA).compl

private theorem finiteComponents_measurable (d : ℕ) :
    MeasurableSet {ω : Configuration d |
      {C : (traceForest ω).ConnectedComponent | C.supp.Infinite}.Finite} := by
  classical
  let A (x y : Vertex ℤ d) : Set (Configuration d) :=
    {ω | (traceForest ω).Reachable x y}
  let I (x : Vertex ℤ d) : Set (Configuration d) :=
    {ω | infiniteSite (traceForest ω) x}
  have he : {ω : Configuration d |
      {C : (traceForest ω).ConnectedComponent | C.supp.Infinite}.Finite} =
      ⋃ s : Finset (Vertex ℤ d), ⋂ x : Vertex ℤ d, (I x)ᶜ ∪ ⋃ y ∈ s, A x y := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, I, A]
    let G := traceForest ω
    let C : Set G.ConnectedComponent := {c | c.supp.Infinite}
    have hsurj : Function.Surjective G.connectedComponentMk := fun c =>
      SimpleGraph.ConnectedComponent.ind (β := fun c => ∃ x, G.connectedComponentMk x = c)
        (fun x => ⟨x, rfl⟩) c
    let rep (c : G.ConnectedComponent) := (hsurj c).choose
    have hrep (c : G.ConnectedComponent) : G.connectedComponentMk (rep c) = c :=
      (hsurj c).choose_spec
    constructor
    · intro hf
      change C.Finite at hf
      refine ⟨hf.toFinset.image rep, fun x => ?_⟩
      by_cases hx : infiniteSite G x
      · right
        refine ⟨rep (G.connectedComponentMk x), Finset.mem_image_of_mem rep ?_, ?_⟩
        · exact hf.mem_toFinset.mpr hx
        · exact SimpleGraph.ConnectedComponent.exact (hrep _).symm
      · exact Or.inl hx
    · rintro ⟨s, hs⟩
      change C.Finite
      refine (s.finite_toSet.image G.connectedComponentMk).subset ?_
      refine SimpleGraph.ConnectedComponent.ind fun x hx => ?_
      obtain hnot | ⟨y, hy, hxy⟩ := hs x
      · exact (hnot hx).elim
      · exact ⟨y, hy, SimpleGraph.ConnectedComponent.sound hxy.symm⟩
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iInter fun x =>
    (infiniteSite_measurable x).compl.union
      (MeasurableSet.biUnion s.countable_toSet fun y _ => reachable_measurable x y)
/-- The finite torus forest laws have acyclic subsequential limits. -/
def H1 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 0 < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
    IsTorusLimit β μ → ∀ᵐ ω ∂μ, (traceForest ω).IsAcyclic

/-- The trace resampling law of Halberstam and Hutchcroft, Theorem 1.3,
preserves null events after averaging over the trace. Wilson's algorithm
bounds connectivity of two fixed sites by the probability that their walks
meet. The Markov property averages this bound over the two positions at time n.
The bound uses a single pair and requires no rate for decay of meetings. -/
def H3 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 0 < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
    IsTorusLimit β μ →
    ∃ K : Configuration d → Measure (Configuration d),
      (∀ s : Set (Configuration d), MeasurableSet s → (∀ᵐ ω ∂μ, K ω s = 0) → μ s = 0) ∧
      ∀ᵐ ω ∂μ, IsProbabilityMeasure (K ω) ∧
        ∀ (x : Vertex ℤ d) (ρ : Measure (ℕ → Vertex ℤ d)),
          infiniteSite (traceForest ω) x → pathLaw ω x ρ →
          (∀ n, ∀ᵐ q ∂(K ω).prod ρ, infiniteSite (traceForest q.1) (q.2 n)) ∧
          (∀ n, ((K ω).prod (ρ.prod ρ))
            {q | (traceForest q.1).Reachable (q.2.1 n) (q.2.2 n)} ≤
            (ρ.prod ρ) (lateMeeting n))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2302_12224_R2.H3 := by
  intro hacyclic hamp hkernel d _ β hβ μ _ hlimit hwalk
  obtain ⟨K, htransfer, hK⟩ := hkernel d β hβ μ hlimit
  let bad : Set (Configuration d) := {ω |
    {C : (traceForest ω).ConnectedComponent | C.supp.Infinite}.Finite}
  have hbad : ∀ᵐ ω ∂μ, K ω bad = 0 := by
    filter_upwards [hwalk, hK] with ω hw hω
    obtain ⟨x, ρ, hx, hlaw, hfinite⟩ := hw
    let _ : IsProbabilityMeasure ρ := hlaw.1
    let _ : IsProbabilityMeasure (K ω) := hω.1
    obtain ⟨hsite, hpair⟩ := hω.2 x ρ hx hlaw
    have ha := hamp _ _ (traceForest (d := d)) (K ω) ρ hfinite hsite hpair
    simpa only [bad, Set.Infinite, not_not] using (ae_iff.mp ha)
  have hnull := htransfer bad (finiteComponents_measurable d) hbad
  have hinf : ∀ᵐ ω ∂μ, {C : (traceForest ω).ConnectedComponent | C.supp.Infinite}.Infinite := by
    apply ae_iff.mpr
    simpa only [bad, Set.Infinite, not_not] using hnull
  filter_upwards [hacyclic d β hβ μ hlimit, hinf] with ω ha hi
  exact ⟨ha, hi⟩

end OMA.R_arxiv_2302_12224_R2_H3_R1
