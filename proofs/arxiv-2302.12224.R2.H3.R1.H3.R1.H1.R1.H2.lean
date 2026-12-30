import OMAReductions.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H2

open MeasureTheory ProbabilityTheory Filter
open OMA.S_arxiv_2302_12224 OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
open scoped BigOperators ENNReal Topology Classical

private def infiniteSite {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  (G.connectedComponentMk x).supp.Infinite

private def traceForest {d : ℕ} (ω : Configuration d) :=
  edgeGraph fun e => ω e = true

private def PreservesSites {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ᵐ ω' ∂σ, ∀ x, infiniteSite (traceForest ω) x → infiniteSite (traceForest ω') x

private noncomputable def box (d n : ℕ) : Finset (Vertex ℤ d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

private noncomputable def boxSites {d : ℕ} (ω : Configuration d) (n : ℕ) : Finset (Vertex ℤ d) :=
  (box d n).filter fun x => infiniteSite (traceForest ω) x

private def move {d : ℕ} (x : Vertex ℤ d) (dir : Fin d × Bool) : Vertex ℤ d :=
  if dir.2 then x + Pi.single dir.1 1 else x - Pi.single dir.1 1

private def dirEdge {d : ℕ} (x : Vertex ℤ d) (dir : Fin d × Bool) : Edge ℤ d :=
  if dir.2 then (x, dir.1) else (x - Pi.single dir.1 1, dir.1)

private noncomputable def arbStep {d : ℕ} (ω : Configuration d) (n : ℕ)
    (f : boxSites ω n → Fin d × Bool) : Option (boxSites ω n) → Option (boxSites ω n)
  | none => none
  | some x =>
    let z := move x.1 (f x)
    if h : z ∈ boxSites ω n then some ⟨z, h⟩
    else if infiniteSite (traceForest ω) z then none
    else some x

private def IsWiredArb {d : ℕ} (ω : Configuration d) (n : ℕ)
    (f : boxSites ω n → Fin d × Bool) : Prop :=
  ∀ x : boxSites ω n, ∃ k : ℕ, (arbStep ω n f)^[k] (some x) = none

private noncomputable def wiredArbs {d : ℕ} (ω : Configuration d) (n : ℕ) :
    Finset (boxSites ω n → Fin d × Bool) :=
  Finset.univ.filter fun f => IsWiredArb ω n f

private noncomputable def arbEdges {d : ℕ} {ω : Configuration d} {n : ℕ}
    (f : boxSites ω n → Fin d × Bool) : Finset (Edge ℤ d) :=
  Finset.univ.image fun x : boxSites ω n => dirEdge x.1 (f x)

private noncomputable def arbConfig {d : ℕ} (ω : Configuration d) (n : ℕ)
    (f : boxSites ω n → Fin d × Bool) (e : Edge ℤ d) : Bool :=
  if infiniteSite (traceForest ω) e.1 ∨ infiniteSite (traceForest ω) (e.1 + Pi.single e.2 1)
  then if e ∈ arbEdges f then true else false
  else ω e

private def IsWiredUSFLimit {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  IsProbabilityMeasure σ ∧
  ∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∀ (E : Finset (Edge ℤ d)) (c : Edge ℤ d → Bool),
      Tendsto (fun k =>
        (((wiredArbs ω (ns k)).filter fun f => ∀ e ∈ E, arbConfig ω (ns k) f e = c e).card : ℝ) /
        ((wiredArbs ω (ns k)).card : ℝ))
        atTop (𝓝 (σ {ω' | ∀ e ∈ E, ω' e = c e}).toReal)

private lemma mem_box_iff {d n : ℕ} {x : Vertex ℤ d} :
    x ∈ box d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma box_mono {d : ℕ} {m n : ℕ} (h : m ≤ n) : box d m ⊆ box d n := by
  intro x hx
  rw [mem_box_iff] at hx ⊢
  intro i
  have := hx i
  omega

private lemma exists_box_mem {d : ℕ} (x : Vertex ℤ d) : ∃ n : ℕ, x ∈ box d n := by
  refine ⟨(Finset.univ.sup fun i : Fin d => (x i).natAbs), ?_⟩
  rw [mem_box_iff]
  intro i
  have hi : (x i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (x j).natAbs) :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  omega

private lemma dirEdge_adj {d : ℕ} (x : Vertex ℤ d) (dir : Fin d × Bool)
    {occupied : Edge ℤ d → Prop} (h : occupied (dirEdge x dir)) :
    (edgeGraph occupied).Adj x (move x dir) := by
  rcases dir with ⟨i, b⟩
  cases b
  · simp only [move, dirEdge, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inr ⟨i, h, by abel⟩⟩
    intro heq
    have := congrFun heq i
    simp at this
    omega
  · simp only [move, dirEdge, ↓reduceIte] at h ⊢
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ⟨i, h, rfl⟩⟩
    intro heq
    have := congrFun heq i
    simp at this

private lemma dirEdge_in_box {d n : ℕ} {x : Vertex ℤ d} (hx : x ∈ box d n) (dir : Fin d × Bool) :
    (dirEdge x dir).1 ∈ box d (n + 1) := by
  rw [mem_box_iff] at hx ⊢
  rcases dir with ⟨i, b⟩
  cases b
  · simp only [dirEdge, Bool.false_eq_true, ↓reduceIte]
    intro j
    have hj := hx j
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [Pi.single_eq_of_ne hji]; omega
  · simp only [dirEdge, ↓reduceIte]
    intro j
    have hj := hx j
    omega

private lemma arbStep_eq_some_or_exit {d : ℕ} {ω : Configuration d} {n : ℕ}
    {f : boxSites ω n → Fin d × Bool} (hf : IsWiredArb ω n f) (x : boxSites ω n) :
    infiniteSite (traceForest ω) (move x.1 (f x)) := by
  by_contra hnot
  have hfix : arbStep ω n f (some x) = some x := by
    have hnotin : move x.1 (f x) ∉ boxSites ω n := by
      simp [boxSites, hnot]
    simp [arbStep, hnotin, hnot]
  have hiter : ∀ k, (arbStep ω n f)^[k] (some x) = some x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hfix, ih]
  obtain ⟨k, hk⟩ := hf x
  rw [hiter k] at hk
  exact Option.some_ne_none _ hk

private lemma arbConfig_dirEdge_eq_true {d : ℕ} {ω : Configuration d} {n : ℕ}
    {f : boxSites ω n → Fin d × Bool} (_ : IsWiredArb ω n f) (x : boxSites ω n) :
    arbConfig ω n f (dirEdge x.1 (f x)) = true := by
  have hx : infiniteSite (traceForest ω) x.1 := by
    have := x.2
    simp only [boxSites, Finset.mem_filter] at this
    exact this.2
  have hmem : dirEdge x.1 (f x) ∈ arbEdges f := by
    simp only [arbEdges, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨x, rfl⟩
  have hor : infiniteSite (traceForest ω) (dirEdge x.1 (f x)).1 ∨
      infiniteSite (traceForest ω) ((dirEdge x.1 (f x)).1 + Pi.single (dirEdge x.1 (f x)).2 1) := by
    cases hb : (f x).2
    · right
      simp only [dirEdge, hb, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
      exact hx
    · left
      simp only [dirEdge, hb, ↓reduceIte]
      exact hx
  simp [arbConfig, hor, hmem]

private lemma cylinder_measurable {d : ℕ} (E : Finset (Edge ℤ d)) (c : Edge ℤ d → Bool) :
    MeasurableSet {ω' : Configuration d | ∀ e ∈ E, ω' e = c e} := by
  have heq : {ω' : Configuration d | ∀ e ∈ E, ω' e = c e} =
      ⋂ e ∈ E, {ω' : Configuration d | ω' e = c e} := by
    ext ω'; simp
  rw [heq]
  exact Finset.measurableSet_biInter E fun e _ => by
    change MeasurableSet ((fun ω' : Configuration d => ω' e) ⁻¹' ({c e} : Set Bool))
    exact (measurable_pi_apply e) (measurableSet_singleton (c e))

private lemma pred_limit_of_depends_on {d : ℕ} {ω : Configuration d}
    {σ : Measure (Configuration d)} (hlim : IsWiredUSFLimit ω σ)
    (E : Finset (Edge ℤ d)) (P : Configuration d → Prop)
    (hdep : ∀ ω₁ ω₂ : Configuration d, (∀ e ∈ E, ω₁ e = ω₂ e) → (P ω₁ ↔ P ω₂)) :
    let _ : IsProbabilityMeasure σ := hlim.1
    MeasurableSet {ω' | P ω'} ∧
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun k =>
        (((wiredArbs ω (ns k)).filter fun f => P (arbConfig ω (ns k) f)).card : ℝ) /
        ((wiredArbs ω (ns k)).card : ℝ))
        atTop (𝓝 (σ {ω' | P ω'}).toReal) := by
  let _ : IsProbabilityMeasure σ := hlim.1
  obtain ⟨ns, hmono, hconv⟩ := hlim.2
  let ext (c : E → Bool) : Configuration d := fun e => if h : e ∈ E then c ⟨e, h⟩ else false
  let good : Finset (E → Bool) := Finset.univ.filter fun c => P (ext c)
  have hset : {ω' : Configuration d | P ω'} =
      ⋃ c ∈ good, {ω' : Configuration d | ∀ e ∈ E, ω' e = ext c e} := by
    ext ω'
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hP
      refine ⟨fun e => ω' e.1, ?_, ?_⟩
      · exact (hdep ω' (ext fun e => ω' e.1) fun e he => by simp [ext, he]).mp hP
      · intro e he; simp [ext, he]
    · rintro ⟨c, hc, hagree⟩
      exact (hdep (ext c) ω' fun e he => (hagree e he).symm).mp hc
  have hdisj : Set.PairwiseDisjoint (good : Set (E → Bool))
      (fun c => {ω' : Configuration d | ∀ e ∈ E, ω' e = ext c e}) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω' h₁ h₂
    apply hne
    funext ⟨e, he⟩
    have e1 := h₁ e he
    have e2 := h₂ e he
    simp [ext, he] at e1 e2
    exact e1.symm.trans e2
  have hmeas : MeasurableSet {ω' : Configuration d | P ω'} := by
    rw [hset]
    exact Finset.measurableSet_biUnion good fun c _ => cylinder_measurable E (ext c)
  refine ⟨hmeas, ns, hmono, ?_⟩
  have hμ_sum : (σ {ω' | P ω'}).toReal =
      ∑ c ∈ good, (σ {ω' | ∀ e ∈ E, ω' e = ext c e}).toReal := by
    rw [hset, measure_biUnion_finset hdisj (fun c _ => cylinder_measurable E (ext c))]
    rw [ENNReal.toReal_sum (fun c _ => measure_ne_top σ _)]
  rw [hμ_sum]
  have hterm := tendsto_finsetSum good fun c _ => hconv E (ext c)
  refine hterm.congr fun k => ?_
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have hpart : (wiredArbs ω (ns k)).filter (fun f => P (arbConfig ω (ns k) f)) =
      good.biUnion (fun c => (wiredArbs ω (ns k)).filter fun f =>
        ∀ e ∈ E, arbConfig ω (ns k) f e = ext c e) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_biUnion, good, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hf, hP⟩
      refine ⟨fun e => arbConfig ω (ns k) f e.1, ?_, hf, ?_⟩
      · exact (hdep _ _ fun e he => by simp [ext, he]).mp hP
      · intro e he; simp [ext, he]
    · rintro ⟨c, hc, hf, hagree⟩
      exact ⟨hf, (hdep (ext c) _ fun e he => (hagree e he).symm).mp hc⟩
  rw [hpart, Finset.card_biUnion]
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro f hf₁ hf₂
  simp only [Finset.mem_filter] at hf₁ hf₂
  apply hne
  funext ⟨e, he⟩
  have e1 := hf₁.2 e he
  have e2 := hf₂.2 e he
  simp [ext, he] at e1 e2
  exact e1.symm.trans e2

private lemma adj_exists_dir {d : ℕ} {ω : Configuration d} {x y : Vertex ℤ d}
    (h : (traceForest ω).Adj x y) : ∃ dir : Fin d × Bool, move x dir = y := by
  rcases h with ⟨_, ⟨i, _, rfl⟩ | ⟨i, _, hxy⟩⟩
  · exact ⟨(i, true), by simp [move]⟩
  · exact ⟨(i, false), by simp [move, hxy]⟩

private def exitDist {d : ℕ} (ω : Configuration d) (n : ℕ) : ℕ → boxSites ω n → Prop
  | 0, u => ∃ dir : Fin d × Bool, infiniteSite (traceForest ω) (move u.1 dir) ∧
      move u.1 dir ∉ box d n
  | m + 1, u => ∃ dir : Fin d × Bool, ∃ h : move u.1 dir ∈ boxSites ω n,
      exitDist ω n m ⟨move u.1 dir, h⟩

private lemma exists_exitDist_of_walk {d : ℕ} {ω : Configuration d} {n : ℕ}
    {x y : Vertex ℤ d} (p : (traceForest ω).Walk x y)
    (hx : x ∈ boxSites ω n) (hy : y ∉ box d n) :
    ∃ m : ℕ, exitDist ω n m ⟨x, hx⟩ := by
  induction p with
  | nil =>
    simp only [boxSites, Finset.mem_filter] at hx
    exact (hy hx.1).elim
  | @cons a b c hab q ih =>
    obtain ⟨dir, hdir⟩ := adj_exists_dir hab
    have ha_inf : infiniteSite (traceForest ω) a := by
      simp only [boxSites, Finset.mem_filter] at hx; exact hx.2
    have hb_inf : infiniteSite (traceForest ω) b := by
      have hcc : (traceForest ω).connectedComponentMk a = (traceForest ω).connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.sound hab.reachable
      simpa [infiniteSite, hcc] using ha_inf
    by_cases hb : b ∈ box d n
    · have hbS : b ∈ boxSites ω n := by
        simp only [boxSites, Finset.mem_filter]; exact ⟨hb, hb_inf⟩
      obtain ⟨m, hm⟩ := ih hbS hy
      exact ⟨m + 1, dir, hdir.symm ▸ hbS, by simpa [hdir] using hm⟩
    · exact ⟨0, dir, hdir.symm ▸ hb_inf, hdir.symm ▸ hb⟩

private lemma wiredArbs_nonempty {d : ℕ} (ω : Configuration d) (n : ℕ) :
    (wiredArbs ω n).Nonempty := by
  have hex : ∀ u : boxSites ω n, ∃ m : ℕ, exitDist ω n m u := by
    intro u
    have hu_inf : infiniteSite (traceForest ω) u.1 := by
      have := u.2; simp only [boxSites, Finset.mem_filter] at this; exact this.2
    have hdiff : (((traceForest ω).connectedComponentMk u.1).supp \ (box d n : Set (Vertex ℤ d))).Nonempty :=
      (hu_inf.diff (box d n).finite_toSet).nonempty
    obtain ⟨y, hy_supp, hy_box⟩ := hdiff
    have hreach : (traceForest ω).Reachable u.1 y := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy_supp
      exact (SimpleGraph.ConnectedComponent.exact hy_supp).symm
    obtain ⟨p⟩ := hreach
    exact exists_exitDist_of_walk p u.2 hy_box
  let dist (u : boxSites ω n) : ℕ := Nat.find (hex u)
  have hstep_dir : ∀ u : boxSites ω n, ∃ dir : Fin d × Bool,
      (infiniteSite (traceForest ω) (move u.1 dir) ∧ move u.1 dir ∉ box d n) ∨
      (∃ h : move u.1 dir ∈ boxSites ω n, dist ⟨move u.1 dir, h⟩ < dist u) := by
    intro u
    have hsp : exitDist ω n (dist u) u := Nat.find_spec (hex u)
    cases hdu : dist u with
    | zero =>
      rw [hdu] at hsp
      obtain ⟨dir, hinf, hnb⟩ := hsp
      exact ⟨dir, Or.inl ⟨hinf, hnb⟩⟩
    | succ m =>
      rw [hdu] at hsp
      obtain ⟨dir, hmem, hnext⟩ := hsp
      have hle : dist ⟨move u.1 dir, hmem⟩ ≤ m := Nat.find_min' (hex _) hnext
      exact ⟨dir, Or.inr ⟨hmem, by omega⟩⟩
  let f (u : boxSites ω n) : Fin d × Bool := (hstep_dir u).choose
  have hreach_none : ∀ (k : ℕ) (u : boxSites ω n), dist u ≤ k →
      ∃ r : ℕ, (arbStep ω n f)^[r] (some u) = none := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hsp := (hstep_dir u).choose_spec
      change (infiniteSite (traceForest ω) (move u.1 (f u)) ∧ move u.1 (f u) ∉ box d n) ∨
        (∃ h : move u.1 (f u) ∈ boxSites ω n, dist ⟨move u.1 (f u), h⟩ < dist u) at hsp
      rcases hsp with ⟨hinf, hnb⟩ | ⟨_, hlt⟩
      · have hnotin : move u.1 (f u) ∉ boxSites ω n := by simp [boxSites, hnb]
        exact ⟨1, by simp [arbStep, hnotin, hinf]⟩
      · omega
    | succ k ih =>
      intro u hu
      have hsp := (hstep_dir u).choose_spec
      change (infiniteSite (traceForest ω) (move u.1 (f u)) ∧ move u.1 (f u) ∉ box d n) ∨
        (∃ h : move u.1 (f u) ∈ boxSites ω n, dist ⟨move u.1 (f u), h⟩ < dist u) at hsp
      rcases hsp with ⟨hinf, hnb⟩ | ⟨hmem, hlt⟩
      · have hnotin : move u.1 (f u) ∉ boxSites ω n := by simp [boxSites, hnb]
        exact ⟨1, by simp [arbStep, hnotin, hinf]⟩
      · have hstep : arbStep ω n f (some u) = some ⟨move u.1 (f u), hmem⟩ := by
          simp [arbStep, hmem]
        obtain ⟨r, hr⟩ := ih ⟨move u.1 (f u), hmem⟩ (by omega)
        exact ⟨r + 1, by rw [Function.iterate_succ_apply, hstep, hr]⟩
  refine ⟨f, ?_⟩
  rw [wiredArbs, Finset.mem_filter]
  exact ⟨Finset.mem_univ f, fun u => hreach_none (dist u) u (le_refl _)⟩

end OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H2

open MeasureTheory ProbabilityTheory Filter
open OMA.S_arxiv_2302_12224 OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
open OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H2
open scoped BigOperators ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro d _ ω σ hlim
  let _ : IsProbabilityMeasure σ := hlim.1
  have hsingle : ∀ x : Vertex ℤ d, infiniteSite (traceForest ω) x →
      ∀ᵐ ω' ∂σ, infiniteSite (traceForest ω') x := by
    intro x hx
    obtain ⟨R₀, hR₀⟩ := exists_box_mem x
    have hR : ∀ R : ℕ, R₀ ≤ R →
        ∀ᵐ ω' ∂σ, ∃ y : Vertex ℤ d, y ∉ box d R ∧ (traceForest ω').Reachable x y := by
      intro R hRR₀
      let E : Finset (Edge ℤ d) := (box d (R + 1)) ×ˢ Finset.univ
      let P (ω' : Configuration d) : Prop :=
        ∃ y : Vertex ℤ d, y ∉ box d R ∧ (edgeGraph fun e => e ∈ E ∧ ω' e = true).Reachable x y
      have hdep : ∀ ω₁ ω₂ : Configuration d, (∀ e ∈ E, ω₁ e = ω₂ e) → (P ω₁ ↔ P ω₂) := by
        intro ω₁ ω₂ hagree
        have hsub : (fun e => e ∈ E ∧ ω₁ e = true) = (fun e => e ∈ E ∧ ω₂ e = true) := by
          funext e
          exact propext ⟨fun ⟨he, h1⟩ => ⟨he, hagree e he ▸ h1⟩,
            fun ⟨he, h2⟩ => ⟨he, (hagree e he).symm ▸ h2⟩⟩
        simp only [P, hsub]
      obtain ⟨hmeas, ns, hmono, htend⟩ := pred_limit_of_depends_on hlim E P hdep
      have hev : ∀ᶠ k in atTop,
          (((wiredArbs ω (ns k)).filter fun f => P (arbConfig ω (ns k) f)).card : ℝ) /
          ((wiredArbs ω (ns k)).card : ℝ) = 1 := by
        rw [Filter.eventually_atTop]
        refine ⟨R, fun k hk => ?_⟩
        have hRns : R ≤ ns k := le_trans hk (hmono.id_le k)
        have hfilt : (wiredArbs ω (ns k)).filter (fun f => P (arbConfig ω (ns k) f)) =
            wiredArbs ω (ns k) := by
          rw [Finset.filter_eq_self]
          intro f hf
          simp only [wiredArbs, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hxns : x ∈ boxSites ω (ns k) := by
            simp only [boxSites, Finset.mem_filter]
            exact ⟨box_mono (le_trans hRR₀ hRns) hR₀, hx⟩
          obtain ⟨m, hm⟩ := hf ⟨x, hxns⟩
          have hexit : ∀ (m : ℕ) (u : boxSites ω (ns k)),
              (arbStep ω (ns k) f)^[m] (some u) = none →
              u.1 ∈ box d R →
              ∃ y : Vertex ℤ d, y ∉ box d R ∧
                (edgeGraph fun e => e ∈ E ∧ arbConfig ω (ns k) f e = true).Reachable u.1 y := by
            intro m
            induction m with
            | zero =>
              intro u hu _
              exact (Option.some_ne_none _ hu).elim
            | succ m ih =>
              intro u hu huR
              rw [Function.iterate_succ_apply] at hu
              have hinf_next : infiniteSite (traceForest ω) (move u.1 (f u)) :=
                arbStep_eq_some_or_exit hf u
              have hadj : (edgeGraph fun e => e ∈ E ∧ arbConfig ω (ns k) f e = true).Adj
                  u.1 (move u.1 (f u)) := by
                apply dirEdge_adj u.1 (f u)
                refine ⟨?_, arbConfig_dirEdge_eq_true hf u⟩
                simp only [E, Finset.mem_product, Finset.mem_univ, and_true]
                exact dirEdge_in_box huR (f u)
              by_cases hnextR : move u.1 (f u) ∈ box d R
              · have hnextS : move u.1 (f u) ∈ boxSites ω (ns k) := by
                  simp only [boxSites, Finset.mem_filter]
                  exact ⟨box_mono hRns hnextR, hinf_next⟩
                have hstep : arbStep ω (ns k) f (some u) = some ⟨move u.1 (f u), hnextS⟩ := by
                  simp [arbStep, hnextS]
                rw [hstep] at hu
                obtain ⟨y, hyR, hreach⟩ := ih ⟨move u.1 (f u), hnextS⟩ hu hnextR
                exact ⟨y, hyR, hadj.reachable.trans hreach⟩
              · exact ⟨move u.1 (f u), hnextR, hadj.reachable⟩
          exact hexit m ⟨x, hxns⟩ hm (box_mono hRR₀ hR₀)
        rw [hfilt]
        have hpos : (wiredArbs ω (ns k)).Nonempty := wiredArbs_nonempty ω (ns k)
        have hcard : ((wiredArbs ω (ns k)).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hpos.card_pos.ne'
        exact div_self hcard
      have h1 : (σ {ω' | P ω'}).toReal = 1 :=
        tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      have hμ1 : σ {ω' | P ω'} = 1 := by
        have hfin : σ {ω' | P ω'} ≠ ⊤ := measure_ne_top σ _
        rw [← ENNReal.ofReal_toReal hfin, h1, ENNReal.ofReal_one]
      have hae : ∀ᵐ ω' ∂σ, P ω' := by
        rw [ae_iff]
        have hcompl := prob_compl_eq_one_sub (μ := σ) hmeas
        rw [hμ1, tsub_self] at hcompl
        exact hcompl
      filter_upwards [hae] with ω' ⟨y, hyR, hreach⟩
      refine ⟨y, hyR, ?_⟩
      exact hreach.mono fun u v huv => by
        rcases huv with ⟨hne, ⟨i, ⟨_, hopen⟩, rfl⟩ | ⟨i, ⟨_, hopen⟩, rfl⟩⟩
        · exact ⟨hne, Or.inl ⟨i, hopen, rfl⟩⟩
        · exact ⟨hne, Or.inr ⟨i, hopen, rfl⟩⟩
    have hall : ∀ᵐ ω' ∂σ, ∀ R : ℕ, R₀ ≤ R →
        ∃ y : Vertex ℤ d, y ∉ box d R ∧ (traceForest ω').Reachable x y := by
      rw [ae_all_iff]
      intro R
      by_cases h : R₀ ≤ R
      · filter_upwards [hR R h] with ω' hω' _ using hω'
      · exact Filter.Eventually.of_forall fun ω' h' => (h h').elim
    filter_upwards [hall] with ω' hω'
    intro hfin
    have hbd : ∃ R : ℕ, R₀ ≤ R ∧ ((traceForest ω').connectedComponentMk x).supp ⊆ (box d R : Set (Vertex ℤ d)) := by
      refine ⟨max R₀ (hfin.toFinset.sup fun v => (exists_box_mem v).choose), le_max_left _ _, ?_⟩
      intro v hv
      have hvm : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr hv
      have hle : (exists_box_mem v).choose ≤ max R₀ (hfin.toFinset.sup fun w => (exists_box_mem w).choose) :=
        le_trans (Finset.le_sup (f := fun w => (exists_box_mem w).choose) hvm) (le_max_right _ _)
      exact box_mono hle (exists_box_mem v).choose_spec
    obtain ⟨R, hRR₀, hsub⟩ := hbd
    obtain ⟨y, hyR, hreach⟩ := hω' R hRR₀
    have hymem : y ∈ ((traceForest ω').connectedComponentMk x).supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.sound hreach.symm
    exact hyR (hsub hymem)
  show PreservesSites ω σ
  rw [PreservesSites, ae_all_iff]
  intro x
  by_cases hx : infiniteSite (traceForest ω) x
  · filter_upwards [hsingle x hx] with ω' hω' _ using hω'
  · exact Filter.Eventually.of_forall fun ω' hx' => (hx hx').elim
