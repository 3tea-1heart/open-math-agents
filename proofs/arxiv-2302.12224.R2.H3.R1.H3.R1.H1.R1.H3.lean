import OMAReductions.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H3

open MeasureTheory ProbabilityTheory Filter
open OMA.S_arxiv_2302_12224 OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
open scoped BigOperators ENNReal Topology Classical

private def lateMeeting {V : Type} (n : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {w | ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}

private def infiniteSite {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  (G.connectedComponentMk x).supp.Infinite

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

private def PairBound {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ (x y : Vertex ℤ d) (ρ τ : Measure (ℕ → Vertex ℤ d)),
    infiniteSite (traceForest ω) x → infiniteSite (traceForest ω) y →
    pathLaw ω x ρ → pathLaw ω y τ →
    σ {ω' | (traceForest ω').Reachable x y} ≤ (ρ.prod τ) (lateMeeting 0)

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

-- ============================================================
-- Part 1: Finite Cycle Popping (Confluence & Uniformity)
-- ============================================================

section CyclePopping

variable {d : ℕ} (ω : Configuration d) (n : ℕ)

noncomputable def nextV (u : boxSites ω n) (dir : Fin d × Bool) : Option (boxSites ω n) :=
  let z := move u.1 dir
  if h : z ∈ boxSites ω n then some ⟨z, h⟩
  else if infiniteSite (traceForest ω) z then none
  else some u

lemma arbStep_some_eq_nextV (f : boxSites ω n → Fin d × Bool) (u : boxSites ω n) :
    arbStep ω n f (some u) = nextV ω n u (f u) := rfl

lemma nextV_eq_some_step (u : boxSites ω n) (dir : Fin d × Bool) (w : boxSites ω n)
    (h : nextV ω n u dir = some w) : step ω u.1 (move u.1 dir) = w.1 := by
  classical
  simp only [nextV] at h
  by_cases h1 : move u.1 dir ∈ boxSites ω n
  · simp only [h1, ↓reduceDIte] at h
    have hw : ⟨move u.1 dir, h1⟩ = w := Option.some.inj h
    have hinf : infiniteSite (traceForest ω) (move u.1 dir) := by
      simp only [boxSites, Finset.mem_filter] at h1; exact h1.2
    rw [← hw, step]; simp [hinf]
  · simp only [h1, ↓reduceDIte] at h
    by_cases h2 : infiniteSite (traceForest ω) (move u.1 dir)
    · simp only [h2, ↓reduceIte] at h; exact (Option.some_ne_none w h.symm).elim
    · simp only [h2, ↓reduceIte] at h
      have hw : u = w := Option.some.inj h
      rw [← hw, step]; simp [h2]

lemma move_ne_self (x : Vertex ℤ d) (dir : Fin d × Bool) : move x dir ≠ x := by
  rcases dir with ⟨i, b⟩
  cases b <;> intro h <;> have hi := congrFun h i <;> simp [move] at hi

lemma prob_eq_card_dir (hd : 1 ≤ d) (u : Vertex ℤ d) (z : Vertex ℤ d) :
    prob ω u z = ((Finset.univ.filter fun dir : Fin d × Bool =>
      step ω u (move u dir) = z).card : ℝ) / (Fintype.card (Fin d × Bool) : ℝ) := by
  classical
  have hcard : (Fintype.card (Fin d × Bool) : ℝ) = (2 * d : ℝ) := by
    simp [Fintype.card_prod]; ring
  rw [hcard, prob]
  congr 1
  have hsum : (Finset.univ.filter fun dir : Fin d × Bool => step ω u (move u dir) = z).card =
      ∑ i : Fin d, ((if step ω u (u + Pi.single i 1) = z then 1 else 0) +
        (if step ω u (u - Pi.single i 1) = z then 1 else 0)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp [move]
  rw [hsum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> norm_num

def IsCycle (f : boxSites ω n → Fin d × Bool) (C : Finset (boxSites ω n)) : Prop :=
  C.Nonempty ∧
  (∀ u ∈ C, ∃ v ∈ C, nextV ω n u (f u) = some v) ∧
  (∀ u ∈ C, ∀ v ∈ C, ∃ k : ℕ, (arbStep ω n f)^[k] (some u) = some v)

lemma isCycle_iter_mem {f : boxSites ω n → Fin d × Bool} {C : Finset (boxSites ω n)}
    (hC : IsCycle ω n f C) {u : boxSites ω n} (hu : u ∈ C) (k : ℕ) :
    ∃ v ∈ C, (arbStep ω n f)^[k] (some u) = some v := by
  induction k generalizing u with
  | zero => exact ⟨u, hu, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, hstep⟩ := hC.2.1 u hu
    obtain ⟨v, hv, hiter⟩ := ih hw
    exact ⟨v, hv, by rw [Function.iterate_succ_apply, arbStep_some_eq_nextV, hstep, hiter]⟩

lemma isCycle_eq_or_disjoint {f : boxSites ω n → Fin d × Bool} {C₁ C₂ : Finset (boxSites ω n)}
    (h₁ : IsCycle ω n f C₁) (h₂ : IsCycle ω n f C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  by_cases hd : Disjoint C₁ C₂
  · exact Or.inr hd
  · left
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨w, hw₁, hw₂⟩ := hd
    ext u
    constructor
    · intro hu
      obtain ⟨k, hk⟩ := h₁.2.2 w hw₁ u hu
      obtain ⟨v, hv, hv_eq⟩ := isCycle_iter_mem ω n h₂ hw₂ k
      rw [hk] at hv_eq
      exact Option.some.inj hv_eq ▸ hv
    · intro hu
      obtain ⟨k, hk⟩ := h₂.2.2 w hw₂ u hu
      obtain ⟨v, hv, hv_eq⟩ := isCycle_iter_mem ω n h₁ hw₁ k
      rw [hk] at hv_eq
      exact Option.some.inj hv_eq ▸ hv

lemma isCycle_congr {f₁ f₂ : boxSites ω n → Fin d × Bool} {C : Finset (boxSites ω n)}
    (hagree : ∀ u ∈ C, f₁ u = f₂ u) :
    IsCycle ω n f₁ C ↔ IsCycle ω n f₂ C := by
  have hiter : ∀ (g₁ g₂ : boxSites ω n → Fin d × Bool)
      (hC : ∀ u ∈ C, ∃ v ∈ C, nextV ω n u (g₁ u) = some v)
      (h : ∀ u ∈ C, g₁ u = g₂ u) (k : ℕ) (u : boxSites ω n), u ∈ C →
      (arbStep ω n g₁)^[k] (some u) = (arbStep ω n g₂)^[k] (some u) := by
    intro g₁ g₂ hC h k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u hu
      obtain ⟨w, hw, hw_eq⟩ := hC u hu
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        arbStep_some_eq_nextV, arbStep_some_eq_nextV, ← h u hu, hw_eq]
      exact ih w hw
  constructor
  · intro h₁
    refine ⟨h₁.1, fun u hu => ?_, fun u hu v hv => ?_⟩
    · rw [← hagree u hu]; exact h₁.2.1 u hu
    · obtain ⟨k, hk⟩ := h₁.2.2 u hu v hv
      exact ⟨k, by rw [← hiter f₁ f₂ h₁.2.1 hagree k u hu, hk]⟩
  · intro h₂
    have hagree' : ∀ u ∈ C, f₂ u = f₁ u := fun u hu => (hagree u hu).symm
    refine ⟨h₂.1, fun u hu => ?_, fun u hu v hv => ?_⟩
    · rw [hagree u hu]; exact h₂.2.1 u hu
    · obtain ⟨k, hk⟩ := h₂.2.2 u hu v hv
      exact ⟨k, by rw [← hiter f₂ f₁ h₂.2.1 hagree' k u hu, hk]⟩

lemma not_isCycle_of_isWiredArb {f : boxSites ω n → Fin d × Bool} {C : Finset (boxSites ω n)}
    (hf : IsWiredArb ω n f) (hC : IsCycle ω n f C) : False := by
  obtain ⟨u, hu⟩ := hC.1
  obtain ⟨k, hk⟩ := hf u
  obtain ⟨v, _, hv⟩ := isCycle_iter_mem ω n hC hu k
  rw [hk] at hv
  exact Option.some_ne_none v hv.symm

def PopStep (s : boxSites ω n → ℕ → Fin d × Bool) (h h' : boxSites ω n → ℕ) : Prop :=
  ∃ C : Finset (boxSites ω n), IsCycle ω n (fun u => s u (h u)) C ∧
    h' = fun u => if u ∈ C then h u + 1 else h u

lemma popStep_diamond (s : boxSites ω n → ℕ → Fin d × Bool)
    {h h₁ h₂ : boxSites ω n → ℕ}
    (h1 : PopStep ω n s h h₁) (h2 : PopStep ω n s h h₂) :
    h₁ = h₂ ∨ ∃ h₃, PopStep ω n s h₁ h₃ ∧ PopStep ω n s h₂ h₃ := by
  classical
  rcases h1 with ⟨C₁, hC₁, rfl⟩
  rcases h2 with ⟨C₂, hC₂, rfl⟩
  rcases isCycle_eq_or_disjoint ω n hC₁ hC₂ with rfl | hdisj
  · exact Or.inl rfl
  · right
    refine ⟨fun u => if u ∈ C₁ ∪ C₂ then h u + 1 else h u, ?_, ?_⟩
    · refine ⟨C₂, ?_, ?_⟩
      · refine (isCycle_congr ω n (f₁ := fun u => s u (h u)) fun u hu => ?_).mp hC₂
        have hu1 : u ∉ C₁ := Finset.disjoint_right.mp hdisj hu
        simp [hu1]
      · funext u
        by_cases h1 : u ∈ C₁ <;> by_cases h2 : u ∈ C₂
        · exact (Finset.disjoint_left.mp hdisj h1 h2).elim
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
    · refine ⟨C₁, ?_, ?_⟩
      · refine (isCycle_congr ω n (f₁ := fun u => s u (h u)) fun u hu => ?_).mp hC₁
        have hu2 : u ∉ C₂ := Finset.disjoint_left.mp hdisj hu
        simp [hu2]
      · funext u
        by_cases h1 : u ∈ C₁ <;> by_cases h2 : u ∈ C₂
        · exact (Finset.disjoint_left.mp hdisj h1 h2).elim
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]

lemma popStep_strip (s : boxSites ω n → ℕ → Fin d × Bool)
    {h h₁ h₂ : boxSites ω n → ℕ}
    (h1 : PopStep ω n s h h₁) (h2 : Relation.ReflTransGen (PopStep ω n s) h h₂) :
    ∃ h₃, Relation.ReflTransGen (PopStep ω n s) h₁ h₃ ∧
      (h₂ = h₃ ∨ PopStep ω n s h₂ h₃) := by
  induction h2 generalizing h₁ with
  | refl => exact ⟨h₁, Relation.ReflTransGen.refl, Or.inr h1⟩
  | @tail b c _ hbc ih =>
    obtain ⟨b', h1b', hbb'⟩ := ih h1
    rcases hbb' with rfl | hbb'
    · exact ⟨c, h1b'.tail hbc, Or.inl rfl⟩
    · rcases popStep_diamond ω n s hbc hbb' with rfl | ⟨c', hcc', hb'c'⟩
      · exact ⟨c, h1b', Or.inl rfl⟩
      · exact ⟨c', h1b'.tail hb'c', Or.inr hcc'⟩

lemma popStep_confluent (s : boxSites ω n → ℕ → Fin d × Bool)
    {h h₁ h₂ : boxSites ω n → ℕ}
    (h1 : Relation.ReflTransGen (PopStep ω n s) h h₁)
    (h2 : Relation.ReflTransGen (PopStep ω n s) h h₂) :
    ∃ h₃, Relation.ReflTransGen (PopStep ω n s) h₁ h₃ ∧
      Relation.ReflTransGen (PopStep ω n s) h₂ h₃ := by
  induction h1 generalizing h₂ with
  | refl => exact ⟨h₂, h2, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨b', hbb', h2b'⟩ := ih h2
    obtain ⟨c', hcc', hb'c'⟩ := popStep_strip ω n s hbc hbb'
    refine ⟨c', hcc', ?_⟩
    rcases hb'c' with rfl | hstep
    · exact h2b'
    · exact h2b'.tail hstep

lemma popStep_unique_nf (s : boxSites ω n → ℕ → Fin d × Bool)
    {h₀ h₁ h₂ : boxSites ω n → ℕ}
    (h1 : Relation.ReflTransGen (PopStep ω n s) h₀ h₁)
    (h2 : Relation.ReflTransGen (PopStep ω n s) h₀ h₂)
    (nf1 : IsWiredArb ω n (fun u => s u (h₁ u)))
    (nf2 : IsWiredArb ω n (fun u => s u (h₂ u))) : h₁ = h₂ := by
  obtain ⟨h₃, h13, h23⟩ := popStep_confluent ω n s h1 h2
  have eq1 : h₁ = h₃ := by
    rcases Relation.ReflTransGen.cases_head h13 with rfl | ⟨_, hstep, _⟩
    · rfl
    · rcases hstep with ⟨C, hC, _⟩
      exact (not_isCycle_of_isWiredArb ω n nf1 hC).elim
  have eq2 : h₂ = h₃ := by
    rcases Relation.ReflTransGen.cases_head h23 with rfl | ⟨_, hstep, _⟩
    · rfl
    · rcases hstep with ⟨C, hC, _⟩
      exact (not_isCycle_of_isWiredArb ω n nf2 hC).elim
  exact eq1.trans eq2.symm

lemma popStep_le (s : boxSites ω n → ℕ → Fin d × Bool)
    {h₁ h₂ : boxSites ω n → ℕ}
    (h12 : Relation.ReflTransGen (PopStep ω n s) h₁ h₂) : ∀ u, h₁ u ≤ h₂ u := by
  induction h12 with
  | refl => intro u; exact le_refl _
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨C, _, rfl⟩
    intro u
    specialize ih u
    by_cases hu : u ∈ C <;> simp [hu] <;> omega

-- If u reaches none under h, then no PopStep chain from h can ever change h on u's path
lemma popStep_preserves_reach_none (s : boxSites ω n → ℕ → Fin d × Bool)
    {h₁ h₂ : boxSites ω n → ℕ}
    (h12 : Relation.ReflTransGen (PopStep ω n s) h₁ h₂) :
    ∀ (k : ℕ) (u : boxSites ω n),
      (arbStep ω n (fun v => s v (h₁ v)))^[k] (some u) = none →
      h₂ u = h₁ u ∧ (arbStep ω n (fun v => s v (h₂ v)))^[k] (some u) = none := by
  induction h12 with
  | refl => intro k u hk; exact ⟨rfl, hk⟩
  | @tail b c _ hbc ih =>
    intro k u hk
    obtain ⟨hbu, hbk⟩ := ih k u hk
    rcases hbc with ⟨C, hC, rfl⟩
    have hstep_pres : ∀ (m : ℕ) (v : boxSites ω n),
        (arbStep ω n (fun w => s w (b w)))^[m] (some v) = none →
        v ∉ C ∧ (arbStep ω n (fun w => s w (if w ∈ C then b w + 1 else b w)))^[m] (some v) = none := by
      intro m
      induction m with
      | zero => intro v hv; exact (Option.some_ne_none v hv).elim
      | succ m ihm =>
        intro v hv
        have hvC : v ∉ C := by
          intro hmem
          obtain ⟨w, _, hw⟩ := isCycle_iter_mem ω n hC hmem (m + 1)
          rw [hv] at hw
          exact Option.some_ne_none w hw.symm
        refine ⟨hvC, ?_⟩
        rw [Function.iterate_succ_apply] at hv ⊢
        rw [arbStep_some_eq_nextV] at hv ⊢
        simp only [hvC, ↓reduceIte]
        cases hnxt : nextV ω n v (s v (b v)) with
        | none =>
          rw [hnxt] at hv
          clear hv ihm
          induction m with
          | zero => rfl
          | succ m' ihm' => rw [Function.iterate_succ_apply]; exact ihm'
        | some w =>
          rw [hnxt] at hv
          exact (ihm w hv).2
    obtain ⟨huC, hck⟩ := hstep_pres k u hbk
    exact ⟨by simp [huC, hbu], hck⟩

-- ============================================================
-- Part 2: Finite Stack Space Ω_M and Uniformity
-- ============================================================

def extStack (hd : 1 ≤ d) {M : ℕ} (s : (boxSites ω n × Fin M) → Fin d × Bool)
    (u : boxSites ω n) (j : ℕ) : Fin d × Bool :=
  if hj : j < M then s (u, ⟨j, hj⟩) else (⟨0, by omega⟩, true)

def HasNF (hd : 1 ≤ d) (M : ℕ) (s : (boxSites ω n × Fin M) → Fin d × Bool)
    (h : boxSites ω n → ℕ) : Prop :=
  (∀ u, h u < M) ∧
  Relation.ReflTransGen (PopStep ω n (extStack ω n hd s)) 0 h ∧
  IsWiredArb ω n (fun u => extStack ω n hd s u (h u))

def Term (hd : 1 ≤ d) (M : ℕ) (s : (boxSites ω n × Fin M) → Fin d × Bool) : Prop :=
  ∃ h, HasNF ω n hd M s h

def Output (hd : 1 ≤ d) (M : ℕ) (s : (boxSites ω n × Fin M) → Fin d × Bool)
    (f : boxSites ω n → Fin d × Bool) : Prop :=
  ∃ h, HasNF ω n hd M s h ∧ (fun u => extStack ω n hd s u (h u)) = f

lemma output_unique (hd : 1 ≤ d) {M : ℕ} {s : (boxSites ω n × Fin M) → Fin d × Bool}
    {f₁ f₂ : boxSites ω n → Fin d × Bool}
    (h1 : Output ω n hd M s f₁) (h2 : Output ω n hd M s f₂) : f₁ = f₂ := by
  rcases h1 with ⟨h₁, ⟨_, hr₁, nf₁⟩, rfl⟩
  rcases h2 with ⟨h₂, ⟨_, hr₂, nf₂⟩, rfl⟩
  have := popStep_unique_nf ω n (extStack ω n hd s) hr₁ hr₂ nf₁ nf₂
  subst this; rfl

lemma popStep_swap_transport (hd : 1 ≤ d) {M : ℕ}
    (s : (boxSites ω n × Fin M) → Fin d × Bool)
    (h : boxSites ω n → ℕ) (hh : ∀ u, h u < M)
    (f₂ : boxSites ω n → Fin d × Bool)
    {h₀ : boxSites ω n → ℕ}
    (hr : Relation.ReflTransGen (PopStep ω n (extStack ω n hd s)) h₀ h) :
    let s' : (boxSites ω n × Fin M) → Fin d × Bool :=
      fun p => if (p.2 : ℕ) = h p.1 then f₂ p.1 else s p
    Relation.ReflTransGen (PopStep ω n (extStack ω n hd s')) h₀ h := by
  intro s'
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hab hbh ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hab with ⟨C, hC, rfl⟩
    refine ⟨C, ?_, rfl⟩
    refine (isCycle_congr ω n (f₁ := fun u => extStack ω n hd s u (a u)) fun u hu => ?_).mp hC
    have hle : (if u ∈ C then a u + 1 else a u) ≤ h u := popStep_le ω n _ hbh u
    simp only [hu, ↓reduceIte] at hle
    have hlt : a u < M := lt_of_lt_of_le (by omega) (hh u)
    have hne : a u ≠ h u := by omega
    simp [extStack, hlt, s', hne]

open scoped Classical in
lemma output_card_eq (hd : 1 ≤ d) (M : ℕ)
    {f₁ f₂ : boxSites ω n → Fin d × Bool}
    (hf₁ : IsWiredArb ω n f₁) (hf₂ : IsWiredArb ω n f₂) :
    (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Output ω n hd M s f₁).card =
    (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Output ω n hd M s f₂).card := by
  have hle : ∀ (g₁ g₂ : boxSites ω n → Fin d × Bool),
      IsWiredArb ω n g₁ → IsWiredArb ω n g₂ →
      (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Output ω n hd M s g₁).card ≤
      (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Output ω n hd M s g₂).card := by
    intro g₁ g₂ hg₁ hg₂
    let S₁ := Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Output ω n hd M s g₁
    let S₂ := Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Output ω n hd M s g₂
    let φ (s : (boxSites ω n × Fin M) → Fin d × Bool) : (boxSites ω n × Fin M) → Fin d × Bool :=
      if hs : Output ω n hd M s g₁ then
        let h := hs.choose
        fun p => if (p.2 : ℕ) = h p.1 then g₂ p.1 else s p
      else s
    apply Finset.card_le_card_of_injOn φ
    · intro s hs
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hspec := hs.choose_spec
      set h := hs.choose
      have hφ : φ s = fun p => if (p.2 : ℕ) = h p.1 then g₂ p.1 else s p := by simp [φ, hs, h]
      rw [hφ]
      refine ⟨h, ⟨hspec.1.1, popStep_swap_transport ω n hd s h hspec.1.1 g₂ hspec.1.2.1, ?_⟩, ?_⟩
      · have htop : (fun u => extStack ω n hd (fun p => if (p.2 : ℕ) = h p.1 then g₂ p.1 else s p) u (h u)) = g₂ := by
          funext u; simp [extStack, hspec.1.1 u]
        rw [htop]; exact hg₂
      · funext u; simp [extStack, hspec.1.1 u]
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      set h₁ := hs₁.choose
      set h₂ := hs₂.choose
      have hs1_spec := hs₁.choose_spec
      have hs2_spec := hs₂.choose_spec
      have hφ1 : φ s₁ = fun p => if (p.2 : ℕ) = h₁ p.1 then g₂ p.1 else s₁ p := by simp [φ, hs₁, h₁]
      have hφ2 : φ s₂ = fun p => if (p.2 : ℕ) = h₂ p.1 then g₂ p.1 else s₂ p := by simp [φ, hs₂, h₂]
      have hr1 := popStep_swap_transport ω n hd s₁ h₁ hs1_spec.1.1 g₂ hs1_spec.1.2.1
      have hr2 := popStep_swap_transport ω n hd s₂ h₂ hs2_spec.1.1 g₂ hs2_spec.1.2.1
      rw [← hφ1] at hr1
      rw [← hφ2, ← heq] at hr2
      have hnf1 : IsWiredArb ω n (fun u => extStack ω n hd (φ s₁) u (h₁ u)) := by
        have htop : (fun u => extStack ω n hd (φ s₁) u (h₁ u)) = g₂ := by
          funext u
          have hhu : h₁ u < M := hs1_spec.1.1 u
          rw [hφ1]; simp [extStack, hhu]
        rw [htop]; exact hg₂
      have hnf2 : IsWiredArb ω n (fun u => extStack ω n hd (φ s₁) u (h₂ u)) := by
        have htop : (fun u => extStack ω n hd (φ s₁) u (h₂ u)) = g₂ := by
          funext u
          have hhu : h₂ u < M := hs2_spec.1.1 u
          rw [heq, hφ2]; simp [extStack, hhu]
        rw [htop]; exact hg₂
      have heqh : h₁ = h₂ := popStep_unique_nf ω n (extStack ω n hd (φ s₁)) hr1 hr2 hnf1 hnf2
      funext ⟨u, j⟩
      by_cases hj : (j : ℕ) = h₁ u
      · have hh1u : h₁ u < M := hs1_spec.1.1 u
        have hh2u : h₂ u < M := hs2_spec.1.1 u
        have h1u : s₁ (u, ⟨h₁ u, hh1u⟩) = g₁ u := by
          have htmp : extStack ω n hd s₁ u (h₁ u) = g₁ u := congrFun hs1_spec.2 u
          simpa only [extStack, hh1u, ↓reduceDIte] using htmp
        have h2u : s₂ (u, ⟨h₂ u, hh2u⟩) = g₁ u := by
          have htmp : extStack ω n hd s₂ u (h₂ u) = g₁ u := congrFun hs2_spec.2 u
          simpa only [extStack, hh2u, ↓reduceDIte] using htmp
        have hj1 : j = ⟨h₁ u, hh1u⟩ := Fin.ext hj
        have hj2 : j = ⟨h₂ u, hh2u⟩ := Fin.ext (hj.trans (congrFun heqh u))
        calc s₁ (u, j) = s₁ (u, ⟨h₁ u, hh1u⟩) := by rw [hj1]
          _ = g₁ u := h1u
          _ = s₂ (u, ⟨h₂ u, hh2u⟩) := h2u.symm
          _ = s₂ (u, j) := by rw [← hj2]
      · have hval := congrFun heq (u, j)
        rw [hφ1, hφ2] at hval
        have hj2 : (j : ℕ) ≠ h₂ u := by rwa [← heqh]
        simpa [hj, hj2] using hval
  exact le_antisymm (hle f₁ f₂ hf₁ hf₂) (hle f₂ f₁ hf₂ hf₁)

open scoped Classical in
-- Uniformity identity on terminating stacks
lemma uniform_on_term (hd : 1 ≤ d) (M : ℕ)
    (Q : (boxSites ω n → Fin d × Bool) → Prop) :
    ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => ∃ f, Output ω n hd M s f ∧ Q f).card : ℝ) *
      ((wiredArbs ω n).card : ℝ) =
    ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Term ω n hd M s).card : ℝ) *
      (((wiredArbs ω n).filter Q).card : ℝ) := by
  by_cases hemp : (wiredArbs ω n).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hemp
    simp only [wiredArbs, Finset.mem_filter, Finset.mem_univ, true_and] at hf₀
    let c := (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Output ω n hd M s f₀).card
    have hpart : ∀ (A : Finset (boxSites ω n → Fin d × Bool)), A ⊆ wiredArbs ω n →
        (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          ∃ f ∈ A, Output ω n hd M s f).card = A.card * c := by
      intro A hA
      have heq : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          ∃ f ∈ A, Output ω n hd M s f) =
          A.biUnion fun f => Finset.univ.filter fun s => Output ω n hd M s f := by
        ext s; simp
      rw [heq, Finset.card_biUnion]
      · have hconst : ∀ f ∈ A,
            (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
              Output ω n hd M s f).card = c := by
          intro f hf
          have hfw : IsWiredArb ω n f := by
            have := hA hf; simp only [wiredArbs, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          exact output_card_eq ω n hd M hfw hf₀
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      · intro f₁ _ f₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro s hs₁ hs₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        exact hne (output_unique ω n hd hs₁ hs₂)
    have hQ : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        ∃ f, Output ω n hd M s f ∧ Q f).card =
        (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          ∃ f ∈ (wiredArbs ω n).filter Q, Output ω n hd M s f).card := by
      refine Finset.card_bij (fun s _ => s) ?_ (fun _ _ _ _ h => h) ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wiredArbs] at hs ⊢
        rcases hs with ⟨f, hf, hQf⟩
        rcases hf with ⟨h, ⟨hh, hr, hnf⟩, rfl⟩
        exact ⟨_, ⟨hnf, hQf⟩, ⟨h, ⟨hh, hr, hnf⟩, rfl⟩⟩
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wiredArbs] at hs ⊢
        rcases hs with ⟨f, ⟨_, hQf⟩, hf⟩
        exact ⟨s, ⟨f, hf, hQf⟩, rfl⟩
    have hT : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Term ω n hd M s).card =
        (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          ∃ f ∈ wiredArbs ω n, Output ω n hd M s f).card := by
      refine Finset.card_bij (fun s _ => s) ?_ (fun _ _ _ _ h => h) ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rcases hs with ⟨h, hh, hr, hnf⟩
        exact ⟨fun u => extStack ω n hd s u (h u), by simp [wiredArbs, hnf], h, ⟨hh, hr, hnf⟩, rfl⟩
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rcases hs with ⟨f, _, h, hnf, _⟩
        exact ⟨s, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h, hnf⟩, rfl⟩
    have hQ1 : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        ∃ f, Output ω n hd M s f ∧ Q f).card = ((wiredArbs ω n).filter Q).card * c :=
      hQ.trans (hpart _ (Finset.filter_subset Q _))
    have hT1 : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        Term ω n hd M s).card = (wiredArbs ω n).card * c :=
      hT.trans (hpart _ (Finset.Subset.refl _))
    have hnat : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        ∃ f, Output ω n hd M s f ∧ Q f).card * (wiredArbs ω n).card =
      (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        Term ω n hd M s).card * ((wiredArbs ω n).filter Q).card := by
      rw [hQ1, hT1]; ring
    exact_mod_cast hnat
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp]

-- ============================================================
-- Part 3: One-step marginal bijection on Ω = (V × Fin M) → D
-- ============================================================

lemma card_filter_eq_of_iff {α : Type*} [Fintype α]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q x) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun x _ => x)
    (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact (h x).mp hx)
    (fun _ _ _ _ heq => heq)
    (fun x hx => ⟨x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact (h x).mpr hx, rfl⟩)

lemma card_filter_eq_any {α : Type*} [Fintype α]
    (p q : α → Prop) {dp : DecidablePred p} {dq : DecidablePred q}
    (h : ∀ x, p x ↔ q x) :
    ((@Finset.filter α p dp Finset.univ).card : ℝ) = ((@Finset.filter α q dq Finset.univ).card : ℝ) :=
  congrArg Nat.cast (@card_filter_eq_of_iff α _ p q dp dq h)

lemma card_filter_update_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (seen : Finset α) (pos : α) (hpos : pos ∉ seen)
    (P : (α → β) → Prop) [DecidablePred P]
    (hP : ∀ s₁ s₂ : α → β, (∀ a ∈ seen, s₁ a = s₂ a) → (P s₁ ↔ P s₂))
    (E : β → Prop) [DecidablePred E] :
    (Finset.univ.filter fun s : α → β => P s ∧ E (s pos)).card * Fintype.card β =
    (Finset.univ.filter P).card * (Finset.univ.filter E).card := by
  have h1 : (Finset.univ.filter fun s : α → β => P s ∧ E (s pos)).card * Fintype.card β =
      ((Finset.univ.filter fun s : α → β => P s ∧ E (s pos)) ×ˢ (Finset.univ : Finset β)).card := by
    rw [Finset.card_product, Finset.card_univ]
  have h2 : (Finset.univ.filter P).card * (Finset.univ.filter E).card =
      ((Finset.univ.filter P) ×ˢ (Finset.univ.filter E)).card := by
    rw [Finset.card_product]
  rw [h1, h2]
  apply Finset.card_bij (fun (p : (α → β) × β) _ => (Function.update p.1 pos p.2, p.1 pos))
  · rintro ⟨s, b⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hmem ⊢
    refine ⟨?_, hmem.2⟩
    refine (hP s (Function.update s pos b) fun a ha => ?_).mp hmem.1
    have hne : a ≠ pos := fun h => hpos (h ▸ ha)
    simp [Function.update_of_ne hne]
  · rintro ⟨s₁, b₁⟩ _ ⟨s₂, b₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hupd, hval⟩
    have hb : b₁ = b₂ := by
      have := congrFun hupd pos
      simpa using this
    have hs : s₁ = s₂ := by
      funext a
      by_cases ha : a = pos
      · subst ha; exact hval
      · have := congrFun hupd a
        simpa [Function.update_of_ne ha] using this
    exact Prod.ext hs hb
  · rintro ⟨t, e⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨(Function.update t pos e, t pos), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      refine ⟨?_, by simp [hmem.2]⟩
      refine (hP t (Function.update t pos e) fun a ha => ?_).mp hmem.1
      have hne : a ≠ pos := fun h => hpos (h ▸ ha)
      simp [Function.update_of_ne hne]
    · ext a
      · by_cases ha : a = pos <;> simp [ha]
      · simp

end CyclePopping

-- ============================================================
-- Part 4: Adaptive Walk (splitAt, RevChain, stepState, stepN)
-- ============================================================

section AdaptiveWalk

variable {d : ℕ} (ω : Configuration d) (n : ℕ)

def splitAt {α : Type*} [DecidableEq α] (w : α) : List α → List α × List α
  | [] => ([], [])
  | a :: rest =>
    if a = w then ([w], rest)
    else
      let p := splitAt w rest
      (a :: p.1, p.2)

lemma splitAt_append {α : Type*} [DecidableEq α] (w : α) (l : List α) :
    (splitAt w l).1 ++ (splitAt w l).2 = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [splitAt]
    split_ifs with h
    · subst h; rfl
    · simp [ih]

lemma splitAt_mem_fst {α : Type*} [DecidableEq α] {w : α} {l : List α} (hw : w ∈ l) :
    w ∈ (splitAt w l).1 := by
  induction l with
  | nil => simp at hw
  | cons a rest ih =>
    simp only [splitAt]
    split_ifs with h
    · simp
    · simp only [List.mem_cons] at hw ⊢
      exact Or.inr (ih (hw.resolve_left (Ne.symm h)))

lemma splitAt_nodup {α : Type*} [DecidableEq α] {w : α} {l : List α} (hnd : l.Nodup) :
    (splitAt w l).1.Nodup ∧ (splitAt w l).2.Nodup ∧
    (∀ u, u ∈ (splitAt w l).1 → u ∉ (splitAt w l).2) := by
  have happ := splitAt_append w l
  rw [← happ, List.nodup_append] at hnd
  exact ⟨hnd.1, hnd.2.1, fun u hu1 hu2 => hnd.2.2 u hu1 u hu2 rfl⟩

lemma splitAt_not_mem_snd {α : Type*} [DecidableEq α] {w : α} {l : List α}
    (hnd : l.Nodup) (hw : w ∈ l) : w ∉ (splitAt w l).2 :=
  (splitAt_nodup hnd).2.2 w (splitAt_mem_fst hw)

def RevChain (f : boxSites ω n → Fin d × Bool) : List (boxSites ω n) → boxSites ω n → Prop
  | [], _ => True
  | a :: rest, c => nextV ω n a (f a) = some c ∧ RevChain f rest a

lemma revChain_congr {f₁ f₂ : boxSites ω n → Fin d × Bool} {l : List (boxSites ω n)} {c : boxSites ω n}
    (h : ∀ u ∈ l, f₁ u = f₂ u) : RevChain ω n f₁ l c ↔ RevChain ω n f₂ l c := by
  induction l generalizing c with
  | nil => simp [RevChain]
  | cons a rest ih =>
    simp only [RevChain]
    rw [h a (by simp), ih (fun u hu => h u (by simp [hu]))]

lemma revChain_reach_target {f : boxSites ω n → Fin d × Bool} {l : List (boxSites ω n)} {c : boxSites ω n}
    (hrc : RevChain ω n f l c) :
    ∀ u ∈ l, ∃ k : ℕ, (arbStep ω n f)^[k] (some u) = some c := by
  induction l generalizing c with
  | nil => intro u hu; simp at hu
  | cons a rest ih =>
    rcases hrc with ⟨ha, hrest⟩
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hmem
    · exact ⟨1, by simpa [arbStep_some_eq_nextV] using ha⟩
    · obtain ⟨k, hk⟩ := ih hrest u hmem
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, arbStep_some_eq_nextV, ha]⟩

lemma revChain_reach_in {f : boxSites ω n → Fin d × Bool} {l : List (boxSites ω n)} {c : boxSites ω n}
    (hrc : RevChain ω n f l c) (hc_exit : ∃ k : ℕ, (arbStep ω n f)^[k] (some c) = none) :
    ∀ u ∈ c :: l, ∃ k : ℕ, (arbStep ω n f)^[k] (some u) = none := by
  intro u hu
  simp only [List.mem_cons] at hu
  rcases hu with rfl | hmem
  · exact hc_exit
  · obtain ⟨k₁, hk₁⟩ := revChain_reach_target ω n hrc u hmem
    obtain ⟨k₂, hk₂⟩ := hc_exit
    exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩

lemma revChain_splitAt_snd {f : boxSites ω n → Fin d × Bool} {l : List (boxSites ω n)}
    {c w : boxSites ω n} (hrc : RevChain ω n f l c) (hw : w ∈ l) :
    RevChain ω n f (splitAt w l).2 w := by
  induction l generalizing c with
  | nil => simp at hw
  | cons a rest ih =>
    rcases hrc with ⟨_, hrest⟩
    simp only [splitAt]
    split_ifs with h
    · subst h; exact hrest
    · simp only [List.mem_cons] at hw
      exact ih hrest (hw.resolve_left (Ne.symm h))

lemma revChain_splitAt_cycle {f : boxSites ω n → Fin d × Bool} {l : List (boxSites ω n)}
    {c w : boxSites ω n} (hrc : RevChain ω n f l c) (hw : w ∈ l)
    (hcw : nextV ω n c (f c) = some w) :
    IsCycle ω n f (c :: (splitAt w l).1).toFinset := by
  -- Helper: every element in (splitAt w l).1 reaches c, and w reaches every element in (splitAt w l).1
  have haux : ∀ (l : List (boxSites ω n)) (c : boxSites ω n),
      RevChain ω n f l c → w ∈ l →
      (∀ u ∈ (splitAt w l).1, ∃ v ∈ c :: (splitAt w l).1, nextV ω n u (f u) = some v) ∧
      (∀ u ∈ (splitAt w l).1, ∃ k : ℕ, (arbStep ω n f)^[k] (some u) = some c) ∧
      (∀ u ∈ (splitAt w l).1, ∃ k : ℕ, (arbStep ω n f)^[k] (some w) = some u) := by
    intro l
    induction l with
    | nil => intro _ _ hw'; simp at hw'
    | cons a rest ih =>
      intro c hrc hw'
      rcases hrc with ⟨ha, hrest⟩
      simp only [splitAt]
      split_ifs with h
      · subst h
        refine ⟨?_, ?_, ?_⟩
        · intro u hu; simp at hu; subst hu; exact ⟨c, by simp, ha⟩
        · intro u hu; simp at hu; subst hu; exact ⟨1, by simpa [arbStep_some_eq_nextV] using ha⟩
        · intro u hu; simp at hu; subst hu; exact ⟨0, rfl⟩
      · simp only [List.mem_cons] at hw'
        have hw_rest : w ∈ rest := hw'.resolve_left (Ne.symm h)
        obtain ⟨hclosed, hto_a, hfrom_w⟩ := ih a hrest hw_rest
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact ⟨c, by simp, ha⟩
          · obtain ⟨v, hv, hv_eq⟩ := hclosed u hu'
            exact ⟨v, by simp only [List.mem_cons] at hv ⊢; exact Or.inr hv, hv_eq⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact ⟨1, by simpa [arbStep_some_eq_nextV] using ha⟩
          · obtain ⟨k, hk⟩ := hto_a u hu'
            exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, arbStep_some_eq_nextV, ha]⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact hto_a w (splitAt_mem_fst hw_rest)
          · exact hfrom_w u hu'
  obtain ⟨hclosed, hto_c, hfrom_w⟩ := haux l c hrc hw
  refine ⟨⟨c, by simp⟩, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_toFinset, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨w, by simp [splitAt_mem_fst hw], hcw⟩
    · obtain ⟨v, hv, hv_eq⟩ := hclosed u hu'
      exact ⟨v, by simpa using hv, hv_eq⟩
  · intro u hu v hv
    simp only [List.mem_toFinset, List.mem_cons] at hu hv
    have hu_to_c : ∃ k₁ : ℕ, (arbStep ω n f)^[k₁] (some u) = some c := by
      rcases hu with rfl | hu'
      · exact ⟨0, rfl⟩
      · exact hto_c u hu'
    have hc_to_v : ∃ k₂ : ℕ, (arbStep ω n f)^[k₂] (some c) = some v := by
      rcases hv with rfl | hv'
      · exact ⟨0, rfl⟩
      · obtain ⟨k, hk⟩ := hfrom_w v hv'
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, arbStep_some_eq_nextV, hcw, hk]⟩
    obtain ⟨k₁, hk₁⟩ := hu_to_c
    obtain ⟨k₂, hk₂⟩ := hc_to_v
    exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩

-- Closedness of a set under arbStep (so walks starting in A never leave A before none)
def IsExitClosed (f : boxSites ω n → Fin d × Bool) (A : Finset (boxSites ω n)) : Prop :=
  ∀ u ∈ A, nextV ω n u (f u) = none ∨ ∃ v ∈ A, nextV ω n u (f u) = some v

lemma isExitClosed_iter {f : boxSites ω n → Fin d × Bool} {A : Finset (boxSites ω n)}
    (hA : IsExitClosed ω n f A) {u : boxSites ω n} (hu : u ∈ A) (k : ℕ) :
    (arbStep ω n f)^[k] (some u) = none ∨ ∃ v ∈ A, (arbStep ω n f)^[k] (some u) = some v := by
  induction k generalizing u with
  | zero => exact Or.inr ⟨u, hu, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, arbStep_some_eq_nextV]
    rcases hA u hu with hnone | ⟨w, hw, hsome⟩
    · rw [hnone]
      left
      clear hA hu ih hnone
      induction k with
      | zero => rfl
      | succ k' ih' => rw [Function.iterate_succ_apply, arbStep, ih']
    · rw [hsome]
      exact ih hw

-- State machine for Wilson's adaptive walk
noncomputable def zToNext (z : Vertex ℤ d) : Option (boxSites ω n) :=
  if hz : z ∈ boxSites ω n then some ⟨z, hz⟩ else none

lemma nextV_eq_zToNext_step (u : boxSites ω n) (dir : Fin d × Bool) :
    nextV ω n u dir = zToNext ω n (step ω u.1 (move u.1 dir)) := by
  simp only [nextV, zToNext, step]
  by_cases h1 : move u.1 dir ∈ boxSites ω n
  · have hinf : infiniteSite (traceForest ω) (move u.1 dir) := by
      simp only [boxSites, Finset.mem_filter] at h1; exact h1.2
    simp [h1, hinf]
  · by_cases hinf : infiniteSite (traceForest ω) (move u.1 dir)
    · simp [h1, hinf]
    · simp [h1, hinf, u.2]

abbrev WalkState {d : ℕ} (ω : Configuration d) (n : ℕ) : Type :=
  Finset (boxSites ω n) × (boxSites ω n → ℕ) × List (boxSites ω n) × boxSites ω n

abbrev DoneState {d : ℕ} (ω : Configuration d) (n : ℕ) : Type :=
  Finset (boxSites ω n) × (boxSites ω n → ℕ) × Bool

noncomputable def stepState (st : WalkState ω n) (z : Vertex ℤ d) :
    Sum (DoneState ω n) (WalkState ω n) :=
  match st with
  | (T, h, revPath, curr) =>
    match zToNext ω n z with
    | none => Sum.inl (T ∪ (curr :: revPath).toFinset, h, false)
    | some w =>
      if w ∈ T then
        Sum.inl (T ∪ (curr :: revPath).toFinset, h, true)
      else if w = curr then
        Sum.inr (T, Function.update h curr (h curr + 1), revPath, curr)
      else if w ∈ revPath then
        let p := splitAt w revPath
        let cyc := (curr :: p.1).toFinset
        Sum.inr (T, (fun u => if u ∈ cyc then h u + 1 else h u), p.2, w)
      else
        Sum.inr (T, h, curr :: revPath, w)

noncomputable def stepN (s : boxSites ω n → ℕ → Fin d × Bool) :
    ℕ → Sum (DoneState ω n) (WalkState ω n) → Sum (DoneState ω n) (WalkState ω n)
  | 0, x => x
  | m + 1, Sum.inl done => Sum.inl done
  | m + 1, Sum.inr st =>
    let curr := st.2.2.2
    let h := st.2.1
    let dir := s curr (h curr)
    let z := step ω curr.1 (move curr.1 dir)
    stepN s m (stepState ω n st z)

lemma stepN_add (s : boxSites ω n → ℕ → Fin d × Bool) (m₁ m₂ : ℕ)
    (x : Sum (DoneState ω n) (WalkState ω n)) :
    stepN ω n s (m₁ + m₂) x = stepN ω n s m₂ (stepN ω n s m₁ x) := by
  induction m₁ generalizing x with
  | zero => simp [stepN]
  | succ m₁ ih =>
    cases x with
    | inl done =>
      simp only [Nat.succ_add, stepN]
      clear ih
      induction m₂ with
      | zero => rfl
      | succ m₂ _ => simp [stepN]
    | inr st =>
      simp only [Nat.succ_add, stepN]
      exact ih _

-- Invariant for WalkState
structure WalkInv (s : boxSites ω n → ℕ → Fin d × Bool) (st : WalkState ω n) : Prop where
  nodup : st.2.2.1.Nodup
  curr_not_mem : st.2.2.2 ∉ st.2.2.1
  curr_not_T : st.2.2.2 ∉ st.1
  path_disj_T : ∀ v ∈ st.2.2.1, v ∉ st.1
  T_reach : ∀ v ∈ st.1, ∃ k : ℕ, (arbStep ω n (fun u => s u (st.2.1 u)))^[k] (some v) = none
  chain : RevChain ω n (fun u => s u (st.2.1 u)) st.2.2.1 st.2.2.2

-- Seen coordinates in Fin M
noncomputable def seenSet {M : ℕ} (T : Finset (boxSites ω n)) (h : boxSites ω n → ℕ)
    (revPath : List (boxSites ω n)) : Finset (boxSites ω n × Fin M) :=
  Finset.univ.filter fun p =>
    (p.2 : ℕ) < h p.1 ∨ ((p.2 : ℕ) = h p.1 ∧ (p.1 ∈ T ∨ p.1 ∈ revPath))

lemma height_lt_of_seen_card {M : ℕ} (T : Finset (boxSites ω n)) (h : boxSites ω n → ℕ)
    (revPath : List (boxSites ω n)) (hcard : (seenSet ω n (M := M) T h revPath).card < M)
    (u : boxSites ω n) : h u < M := by
  by_contra hge
  push_neg at hge
  have hsub : (Finset.univ.image fun j : Fin M => (u, j)) ⊆ seenSet ω n (M := M) T h revPath := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and]
    left
    exact lt_of_lt_of_le j.2 hge
  have hinj : (Finset.univ.image fun j : Fin M => (u, j)).card = M := by
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_univ, Fintype.card_fin]
  have hle : (Finset.univ.image fun j : Fin M => (u, j)).card ≤ (seenSet ω n (M := M) T h revPath).card :=
    Finset.card_le_card hsub
  omega

lemma pos_not_mem_seenSet {M : ℕ} {T : Finset (boxSites ω n)} {h : boxSites ω n → ℕ}
    {revPath : List (boxSites ω n)} {curr : boxSites ω n}
    (hcT : curr ∉ T) (hcP : curr ∉ revPath) (hlt : h curr < M) :
    (curr, ⟨h curr, hlt⟩) ∉ seenSet ω n (M := M) T h revPath := by
  simp [seenSet, hcT, hcP]

lemma stepState_seenSet {M : ℕ} (st : WalkState ω n) (z : Vertex ℤ d)
    (hnd : st.2.2.1.Nodup) (hcP : st.2.2.2 ∉ st.2.2.1) (hcT : st.2.2.2 ∉ st.1)
    (hPT : ∀ v ∈ st.2.2.1, v ∉ st.1) (hlt : st.2.1 st.2.2.2 < M) :
    let pos : boxSites ω n × Fin M := (st.2.2.2, ⟨st.2.1 st.2.2.2, hlt⟩)
    match stepState ω n st z with
    | Sum.inl (T', h', _) =>
      seenSet ω n (M := M) T' h' [] = insert pos (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1)
    | Sum.inr st' =>
      seenSet ω n (M := M) st'.1 st'.2.1 st'.2.2.1 =
        insert pos (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1) := by
  classical
  rcases st with ⟨T, h, revPath, curr⟩
  dsimp only [stepState] at *
  cases hzn : zToNext ω n z with
  | none =>
    dsimp only
    ext ⟨u, j⟩
    simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      Fin.ext_iff]
    constructor
    · rintro (hj | ⟨hj, huT | rfl | huP⟩)
      · right; left; exact hj
      · right; right; exact ⟨hj, Or.inl huT⟩
      · left; exact ⟨rfl, hj⟩
      · right; right; exact ⟨hj, Or.inr huP⟩
    · rintro (⟨rfl, hj⟩ | hj | ⟨hj, huT | huP⟩)
      · right; exact ⟨hj, Or.inr (Or.inl rfl)⟩
      · left; exact hj
      · right; exact ⟨hj, Or.inl huT⟩
      · right; exact ⟨hj, Or.inr (Or.inr huP)⟩
  | some w =>
    dsimp only
    split_ifs with hwT hwc hwP
    · ext ⟨u, j⟩
      simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        Fin.ext_iff]
      constructor
      · rintro (hj | ⟨hj, huT | rfl | huP⟩)
        · right; left; exact hj
        · right; right; exact ⟨hj, Or.inl huT⟩
        · left; exact ⟨rfl, hj⟩
        · right; right; exact ⟨hj, Or.inr huP⟩
      · rintro (⟨rfl, hj⟩ | hj | ⟨hj, huT | huP⟩)
        · right; exact ⟨hj, Or.inr (Or.inl rfl)⟩
        · left; exact hj
        · right; exact ⟨hj, Or.inl huT⟩
        · right; exact ⟨hj, Or.inr (Or.inr huP)⟩
    · ext ⟨u, j⟩
      simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq, Fin.ext_iff]
      by_cases huc : u = curr
      · subst huc
        simp only [Function.update_self, hcT, hcP, or_self, and_false, or_false, true_and]
        omega
      · simp [Function.update_of_ne huc, huc]
    · ext ⟨u, j⟩
      set p := splitAt w revPath
      set cyc := (curr :: p.1).toFinset
      have hdisj := (splitAt_nodup (w := w) hnd).2.2
      have happ := splitAt_append w revPath
      have hmem_rev : ∀ v, v ∈ revPath ↔ v ∈ p.1 ∨ v ∈ p.2 := by
        intro v; rw [← happ, List.mem_append]
      simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq, Fin.ext_iff]
      by_cases huc : u = curr
      · subst u
        have hinc : curr ∈ cyc := by simp [cyc]
        have hnotp2 : curr ∉ p.2 := fun h => hcP ((hmem_rev curr).mpr (Or.inr h))
        simp only [hinc, ↓reduceIte, hcT, hnotp2, hcP, or_self, and_false, or_false, true_and]
        omega
      · by_cases hup1 : u ∈ p.1
        · have hinc : u ∈ cyc := by simp [cyc, hup1]
          have hnotp2 : u ∉ p.2 := hdisj u hup1
          have hurev : u ∈ revPath := (hmem_rev u).mpr (Or.inl hup1)
          have hnotT : u ∉ T := hPT u hurev
          simp only [hinc, ↓reduceIte, hnotT, hnotp2, hurev, huc, false_and, false_or, or_self,
            and_false, or_false, or_true, and_true]
          omega
        · have hnotc : u ∉ cyc := by simp [cyc, huc, hup1]
          have hrev_iff : u ∈ revPath ↔ u ∈ p.2 := by
            rw [hmem_rev]; simp [hup1]
          simp [hnotc, huc, hrev_iff]
    · ext ⟨u, j⟩
      simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        List.mem_cons, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro (hj | ⟨hj, huT | rfl | huP⟩)
        · right; left; exact hj
        · right; right; exact ⟨hj, Or.inl huT⟩
        · left; exact ⟨rfl, hj⟩
        · right; right; exact ⟨hj, Or.inr huP⟩
      · rintro (⟨rfl, hj⟩ | hj | ⟨hj, huT | huP⟩)
        · right; exact ⟨hj, Or.inr (Or.inl rfl)⟩
        · left; exact hj
        · right; exact ⟨hj, Or.inl huT⟩
        · right; exact ⟨hj, Or.inr (Or.inr huP)⟩

-- Core correctness of stepState: PopStep, WalkInv preservation, and exit-closedness
lemma stepState_correct (s : boxSites ω n → ℕ → Fin d × Bool) (st : WalkState ω n)
    (hinv : WalkInv ω n s st) :
    let dir := s st.2.2.2 (st.2.1 st.2.2.2)
    let z := step ω st.2.2.2.1 (move st.2.2.2.1 dir)
    match stepState ω n st z with
    | Sum.inl (T', h', hit) =>
      h' = st.2.1 ∧ T' = st.1 ∪ (st.2.2.2 :: st.2.2.1).toFinset ∧
      (∀ v ∈ T', ∃ k : ℕ, (arbStep ω n (fun u => s u (h' u)))^[k] (some v) = none) ∧
      (hit = false → IsExitClosed ω n (fun u => s u (h' u)) (st.2.2.2 :: st.2.2.1).toFinset) ∧
      (hit = true → z ∈ (st.1.image Subtype.val : Finset (Vertex ℤ d)))
    | Sum.inr st' =>
      st'.1 = st.1 ∧ st'.2.2.2.1 = z ∧
      Relation.ReflTransGen (PopStep ω n s) st.2.1 st'.2.1 ∧
      WalkInv ω n s st' := by
  classical
  rcases st with ⟨T, h, revPath, curr⟩
  dsimp only [stepState] at *
  set dir := s curr (h curr)
  set z := step ω curr.1 (move curr.1 dir)
  have hzn_eq : zToNext ω n z = nextV ω n curr dir := (nextV_eq_zToNext_step ω n curr dir).symm
  cases hzn : zToNext ω n z with
  | none =>
    dsimp only
    have hnext : nextV ω n curr dir = none := hzn_eq.symm.trans hzn
    refine ⟨rfl, rfl, ?_, ?_, fun hf => Bool.noConfusion hf⟩
    · intro v hv
      simp only [Finset.mem_union, List.mem_toFinset] at hv
      rcases hv with hvT | hvP
      · exact hinv.T_reach v hvT
      · exact revChain_reach_in ω n hinv.chain ⟨1, by simpa [arbStep_some_eq_nextV] using hnext⟩ v hvP
    · intro _ u hu
      simp only [List.mem_toFinset, List.mem_cons] at hu
      rcases hu with rfl | huP
      · left; exact hnext
      · right
        -- Walk along revPath: every element of revPath has nextV in curr :: revPath
        have hmem_step : ∀ (l : List (boxSites ω n)) (c : boxSites ω n),
            RevChain ω n (fun u => s u (h u)) l c →
            ∀ v ∈ l, ∃ w ∈ (c :: l).toFinset, nextV ω n v (s v (h v)) = some w := by
          intro l
          induction l with
          | nil => intro _ _ v hv; simp at hv
          | cons a rest ih =>
            intro c ⟨ha, hrest⟩ v hv
            simp only [List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact ⟨c, by simp, ha⟩
            · obtain ⟨w, hw, hw_eq⟩ := ih a hrest v hv'
              exact ⟨w, by simp only [List.mem_toFinset, List.mem_cons] at hw ⊢; exact Or.inr hw, hw_eq⟩
        exact hmem_step revPath curr hinv.chain u huP
  | some w =>
    dsimp only
    have hnext : nextV ω n curr dir = some w := hzn_eq.symm.trans hzn
    have hwz : z = w.1 := (nextV_eq_some_step ω n curr dir w hnext)
    split_ifs with hwT hwc hwP
    · refine ⟨rfl, rfl, ?_, fun hf => Bool.noConfusion hf, ?_⟩
      · intro v hv
        simp only [Finset.mem_union, List.mem_toFinset] at hv
        rcases hv with hvT | hvP
        · exact hinv.T_reach v hvT
        · obtain ⟨kw, hkw⟩ := hinv.T_reach w hwT
          have hc_exit : ∃ k, (arbStep ω n (fun u => s u (h u)))^[k] (some curr) = none :=
            ⟨kw + 1, by rw [Function.iterate_succ_apply, arbStep_some_eq_nextV, hnext, hkw]⟩
          exact revChain_reach_in ω n hinv.chain hc_exit v hvP
      · intro _
        rw [hwz]
        exact Finset.mem_image_of_mem Subtype.val hwT
    · -- Self-loop w = curr
      rw [hwc] at hnext hwz
      have hcyc : IsCycle ω n (fun u => s u (h u)) {curr} := by
        refine ⟨⟨curr, by simp⟩, ?_, ?_⟩
        · intro u hu; simp at hu; subst u; exact ⟨curr, by simp, hnext⟩
        · intro u hu v hv; simp at hu hv; subst u; subst v; exact ⟨0, rfl⟩
      have hpop : PopStep ω n s h (Function.update h curr (h curr + 1)) := by
        refine ⟨{curr}, hcyc, ?_⟩
        funext u; by_cases hu : u = curr <;> simp [hu]
      have hrt := Relation.ReflTransGen.single hpop
      refine ⟨rfl, hwz.symm, hrt, ?_⟩
      refine ⟨hinv.nodup, hinv.curr_not_mem, hinv.curr_not_T, hinv.path_disj_T, ?_, ?_⟩
      · intro v hv
        obtain ⟨k, hk⟩ := hinv.T_reach v hv
        exact ⟨k, (popStep_preserves_reach_none ω n s hrt k v hk).2⟩
      · refine (revChain_congr ω n fun u hu => ?_).mp hinv.chain
        have hne : u ≠ curr := fun h => hinv.curr_not_mem (h ▸ hu)
        simp [Function.update_of_ne hne]
    · -- Cycle in revPath
      set p := splitAt w revPath
      set cyc := (curr :: p.1).toFinset
      have hcyc : IsCycle ω n (fun u => s u (h u)) cyc :=
        revChain_splitAt_cycle ω n hinv.chain hwP hnext
      have hpop : PopStep ω n s h (fun u => if u ∈ cyc then h u + 1 else h u) := ⟨cyc, hcyc, rfl⟩
      have hrt := Relation.ReflTransGen.single hpop
      have hnd := splitAt_nodup hinv.nodup (w := w)
      have happ := splitAt_append w revPath
      have hp2_sub : ∀ v ∈ p.2, v ∈ revPath := fun v hv => by
        rw [← happ]; exact List.mem_append_right _ hv
      refine ⟨rfl, hwz.symm, hrt, ?_⟩
      refine ⟨hnd.2.1, splitAt_not_mem_snd hinv.nodup hwP,
        hinv.path_disj_T w hwP, fun v hv => hinv.path_disj_T v (hp2_sub v hv), ?_, ?_⟩
      · intro v hv
        obtain ⟨k, hk⟩ := hinv.T_reach v hv
        exact ⟨k, (popStep_preserves_reach_none ω n s hrt k v hk).2⟩
      · have hrc2 := revChain_splitAt_snd ω n hinv.chain hwP
        refine (revChain_congr ω n fun u hu => ?_).mp hrc2
        have hnotc : u ∉ cyc := by
          simp only [cyc, List.mem_toFinset, List.mem_cons, not_or]
          exact ⟨fun h => hinv.curr_not_mem (h ▸ hp2_sub u hu), fun h => hnd.2.2 u h hu⟩
        simp [hnotc]
    · -- Extend revPath
      refine ⟨rfl, hwz.symm, Relation.ReflTransGen.refl, ?_⟩
      refine ⟨List.nodup_cons.mpr ⟨hinv.curr_not_mem, hinv.nodup⟩, ?_, hwT, ?_, hinv.T_reach, ?_⟩
      · simp [hwc, hwP]
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact hinv.curr_not_T
        · exact hinv.path_disj_T v hv'
      · exact ⟨hnext, hinv.chain⟩

end AdaptiveWalk

-- ============================================================
-- Part 5: Termination Probability Bound for Cycle Popping
-- ============================================================

section TerminationBound

variable {d : ℕ} (ω : Configuration d) (n : ℕ)

-- Pure structural invariant on WalkState (independent of stack s)
structure StructInv (st : WalkState ω n) : Prop where
  nodup : st.2.2.1.Nodup
  curr_not_mem : st.2.2.2 ∉ st.2.2.1
  curr_not_T : st.2.2.2 ∉ st.1
  path_disj_T : ∀ v ∈ st.2.2.1, v ∉ st.1

lemma stepState_structInv (st : WalkState ω n) (z : Vertex ℤ d) (h : StructInv ω n st) :
    match stepState ω n st z with
    | Sum.inl (T', h', _) => st.1 ⊆ T' ∧ st.2.2.2 ∈ T' ∧ h' = st.2.1
    | Sum.inr st' => st'.1 = st.1 ∧ StructInv ω n st' := by
  classical
  rcases st with ⟨T, hv, revPath, curr⟩
  dsimp only [stepState]
  cases hzn : zToNext ω n z with
  | none =>
    dsimp only
    exact ⟨Finset.subset_union_left, by simp, rfl⟩
  | some w =>
    dsimp only
    split_ifs with hwT hwc hwP
    · exact ⟨Finset.subset_union_left, by simp, rfl⟩
    · exact ⟨rfl, ⟨h.nodup, h.curr_not_mem, h.curr_not_T, h.path_disj_T⟩⟩
    · set p := splitAt w revPath
      have hnd := splitAt_nodup h.nodup (w := w)
      have happ := splitAt_append w revPath
      have hp2_sub : ∀ v ∈ p.2, v ∈ revPath := fun v hv' => by
        rw [← happ]; exact List.mem_append_right _ hv'
      exact ⟨rfl, ⟨hnd.2.1, splitAt_not_mem_snd h.nodup hwP,
        h.path_disj_T w hwP, fun v hv' => h.path_disj_T v (hp2_sub v hv')⟩⟩
    · refine ⟨rfl, ⟨List.nodup_cons.mpr ⟨h.curr_not_mem, h.nodup⟩, ?_, hwT, ?_⟩⟩
      · simp [hwc, hwP]
      · intro v hv'
        simp only [List.mem_cons] at hv'
        rcases hv' with rfl | hv''
        · exact h.curr_not_T
        · exact h.path_disj_T v hv''

lemma stepN_struct_and_seen (hd : 1 ≤ d) {M : ℕ} (m : ℕ)
    (st : WalkState ω n) (hstruct : StructInv ω n st)
    (hcard : (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + m ≤ M)
    (s : (boxSites ω n × Fin M) → Fin d × Bool) :
    match stepN ω n (extStack ω n hd s) m (Sum.inr st) with
    | Sum.inl (T', h', _) =>
      st.1 ⊆ T' ∧
      seenSet ω n (M := M) st.1 st.2.1 st.2.2.1 ⊆ seenSet ω n (M := M) T' h' [] ∧
      (seenSet ω n (M := M) T' h' []).card ≤ (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + m ∧
      (∀ s' : (boxSites ω n × Fin M) → Fin d × Bool,
        (∀ p ∈ seenSet ω n (M := M) T' h' [], s p = s' p) →
        stepN ω n (extStack ω n hd s') m (Sum.inr st) = stepN ω n (extStack ω n hd s) m (Sum.inr st))
    | Sum.inr st' =>
      st'.1 = st.1 ∧ StructInv ω n st' ∧
      seenSet ω n (M := M) st.1 st.2.1 st.2.2.1 ⊆ seenSet ω n (M := M) st'.1 st'.2.1 st'.2.2.1 ∧
      (seenSet ω n (M := M) st'.1 st'.2.1 st'.2.2.1).card =
        (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + m ∧
      (∀ s' : (boxSites ω n × Fin M) → Fin d × Bool,
        (∀ p ∈ seenSet ω n (M := M) st'.1 st'.2.1 st'.2.2.1, s p = s' p) →
        stepN ω n (extStack ω n hd s') m (Sum.inr st) = stepN ω n (extStack ω n hd s) m (Sum.inr st)) := by
  induction m generalizing st with
  | zero =>
    exact ⟨rfl, hstruct, Finset.Subset.refl _, by omega, fun _ _ => rfl⟩
  | succ m ih =>
    have hlt : st.2.1 st.2.2.2 < M :=
      height_lt_of_seen_card ω n st.1 st.2.1 st.2.2.1 (by omega) st.2.2.2
    let pos : boxSites ω n × Fin M := (st.2.2.2, ⟨st.2.1 st.2.2.2, hlt⟩)
    have hnotmem : pos ∉ seenSet ω n (M := M) st.1 st.2.1 st.2.2.1 :=
      pos_not_mem_seenSet ω n hstruct.curr_not_T hstruct.curr_not_mem hlt
    let z := step ω st.2.2.2.1 (move st.2.2.2.1 (extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2)))
    have hseen := stepState_seenSet ω n (M := M) st z hstruct.nodup hstruct.curr_not_mem
      hstruct.curr_not_T hstruct.path_disj_T hlt
    have hstr := stepState_structInv ω n st z hstruct
    have hstepN : stepN ω n (extStack ω n hd s) (m + 1) (Sum.inr st) =
        stepN ω n (extStack ω n hd s) m (stepState ω n st z) := rfl
    cases hst1 : stepState ω n st z with
    | inl done =>
      rcases done with ⟨T', h', hit⟩
      rw [hst1] at hseen hstr hstepN
      have hdoneN : ∀ (t : (boxSites ω n → ℕ → Fin d × Bool)),
          stepN ω n t m (Sum.inl (T', h', hit)) = Sum.inl (T', h', hit) := by
        intro t; cases m <;> simp [stepN]
      rw [hdoneN] at hstepN
      rw [hstepN]
      refine ⟨hstr.1, ?_, ?_, ?_⟩
      · rw [hseen]; exact Finset.subset_insert _ _
      · rw [hseen, Finset.card_insert_of_notMem hnotmem]; omega
      · intro s' hagree
        have hpos_eq : s pos = s' pos := hagree pos (by rw [hseen]; exact Finset.mem_insert_self _ _)
        have hdir_eq : extStack ω n hd s' st.2.2.2 (st.2.1 st.2.2.2) =
            extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2) := by
          simp only [extStack, hlt, ↓reduceDIte]
          exact hpos_eq.symm
        change stepN ω n (extStack ω n hd s') m
          (stepState ω n st (step ω st.2.2.2.1 (move st.2.2.2.1 (extStack ω n hd s' st.2.2.2 (st.2.1 st.2.2.2))))) = _
        rw [hdir_eq]
        change stepN ω n (extStack ω n hd s') m (stepState ω n st z) = _
        rw [hst1, hdoneN]
    | inr st₁ =>
      rw [hst1] at hseen hstr hstepN
      have hcard₁ : (seenSet ω n (M := M) st₁.1 st₁.2.1 st₁.2.2.1).card =
          (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + 1 := by
        rw [hseen, Finset.card_insert_of_notMem hnotmem]
      have ih_res := ih st₁ hstr.2 (by omega)
      rw [hstepN]
      cases hres : stepN ω n (extStack ω n hd s) m (Sum.inr st₁) with
      | inl done =>
        rcases done with ⟨T', h', hit⟩
        rw [hres] at ih_res
        refine ⟨hstr.1 ▸ ih_res.1, ?_, ?_, ?_⟩
        · exact (hseen ▸ Finset.subset_insert pos _).trans ih_res.2.1
        · omega
        · intro s' hagree
          have hpos_in : pos ∈ seenSet ω n (M := M) T' h' [] :=
            ih_res.2.1 (by rw [hseen]; exact Finset.mem_insert_self _ _)
          have hdir_eq : extStack ω n hd s' st.2.2.2 (st.2.1 st.2.2.2) =
              extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2) := by
            simp only [extStack, hlt, ↓reduceDIte]
            exact (hagree pos hpos_in).symm
          change stepN ω n (extStack ω n hd s') m
            (stepState ω n st (step ω st.2.2.2.1 (move st.2.2.2.1 (extStack ω n hd s' st.2.2.2 (st.2.1 st.2.2.2))))) = _
          rw [hdir_eq]
          change stepN ω n (extStack ω n hd s') m (stepState ω n st z) = _
          rw [hst1, ih_res.2.2.2 s' hagree]
      | inr st₂ =>
        rw [hres] at ih_res
        refine ⟨ih_res.1.trans hstr.1, ih_res.2.1, ?_, ?_, ?_⟩
        · exact (hseen ▸ Finset.subset_insert pos _).trans ih_res.2.2.1
        · omega
        · intro s' hagree
          have hpos_in : pos ∈ seenSet ω n (M := M) st₂.1 st₂.2.1 st₂.2.2.1 :=
            ih_res.2.2.1 (by rw [hseen]; exact Finset.mem_insert_self _ _)
          have hdir_eq : extStack ω n hd s' st.2.2.2 (st.2.1 st.2.2.2) =
              extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2) := by
            simp only [extStack, hlt, ↓reduceDIte]
            exact (hagree pos hpos_in).symm
          change stepN ω n (extStack ω n hd s') m
            (stepState ω n st (step ω st.2.2.2.1 (move st.2.2.2.1 (extStack ω n hd s' st.2.2.2 (st.2.1 st.2.2.2))))) = _
          rw [hdir_eq]
          change stepN ω n (extStack ω n hd s') m (stepState ω n st z) = _
          rw [hst1, ih_res.2.2.2.2 s' hagree]

-- Distance to none under a fixed wired arborescence f₀ is at most Fintype.card (boxSites ω n)
lemma dist_le_card {f₀ : boxSites ω n → Fin d × Bool} (hf₀ : IsWiredArb ω n f₀)
    (u : boxSites ω n) :
    Nat.find (hf₀ u) ≤ Fintype.card (boxSites ω n) := by
  classical
  set m := Nat.find (hf₀ u)
  set k := Fintype.card (boxSites ω n)
  by_contra hgt
  push_neg at hgt
  -- Map i : Fin (k + 1) to the vertex at step i (all are some since i < m)
  have hsome : ∀ i : Fin (k + 1), ∃ v : boxSites ω n, (arbStep ω n f₀)^[i.1] (some u) = some v := by
    intro i
    cases hval : (arbStep ω n f₀)^[i.1] (some u) with
    | none =>
      have hle : m ≤ i.1 := Nat.find_min' (hf₀ u) hval
      omega
    | some v => exact ⟨v, rfl⟩
  let g : Fin (k + 1) → boxSites ω n := fun i => (hsome i).choose
  have hg : ∀ i : Fin (k + 1), (arbStep ω n f₀)^[i.1] (some u) = some (g i) :=
    fun i => (hsome i).choose_spec
  have hlt_card : Fintype.card (boxSites ω n) < Fintype.card (Fin (k + 1)) := by
    simp [k]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt_card
  have hord : i.1 < j.1 ∨ j.1 < i.1 := by
    have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    omega
  have hshortcut : ∀ a b : Fin (k + 1), a.1 < b.1 → g a = g b → False := by
    intro a b hab hgab
    have hnone : (arbStep ω n f₀)^[m] (some u) = none := Nat.find_spec (hf₀ u)
    have hsplit : m = (m - b.1) + b.1 := by omega
    have hnone2 : (arbStep ω n f₀)^[m - b.1 + a.1] (some u) = none := by
      rw [Function.iterate_add_apply, hg a, hgab, ← hg b, ← Function.iterate_add_apply, ← hsplit, hnone]
    have hle : m ≤ m - b.1 + a.1 := Nat.find_min' (hf₀ u) hnone2
    omega
  rcases hord with h1 | h2
  · exact hshortcut i j h1 heq
  · exact hshortcut j i h2 heq.symm

open scoped Classical in
-- One block of k steps terminates with probability >= 1 / |D|^k
lemma stepN_one_block_isLeft (hd : 1 ≤ d) {M : ℕ}
    {f₀ : boxSites ω n → Fin d × Bool} (hf₀ : IsWiredArb ω n f₀) :
    ∀ (m : ℕ) (st : WalkState ω n),
      StructInv ω n st →
      Nat.find (hf₀ st.2.2.2) = m →
      (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + m ≤ M →
      ∀ (P : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop),
        (∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) st.1 st.2.1 st.2.2.1, s₁ p = s₂ p) → (P s₁ ↔ P s₂)) →
        ((Finset.univ.filter P).card : ℝ) ≤
          ((Finset.univ.filter fun s => P s ∧ (stepN ω n (extStack ω n hd s) m (Sum.inr st)).isLeft).card : ℝ) *
            ((Fintype.card (Fin d × Bool) : ℝ) ^ m) := by
  intro m
  induction m with
  | zero =>
    intro st _ hdist _ _ _
    have h0 : (arbStep ω n f₀)^[0] (some st.2.2.2) = none := hdist ▸ Nat.find_spec (hf₀ st.2.2.2)
    exact (Option.some_ne_none _ h0).elim
  | succ m ih =>
    intro st hstr hdist hcard P hP
    have hlt : st.2.1 st.2.2.2 < M :=
      height_lt_of_seen_card ω n st.1 st.2.1 st.2.2.1 (by omega) st.2.2.2
    let pos : boxSites ω n × Fin M := (st.2.2.2, ⟨st.2.1 st.2.2.2, hlt⟩)
    have hnotmem : pos ∉ seenSet ω n (M := M) st.1 st.2.1 st.2.2.1 :=
      pos_not_mem_seenSet ω n hstr.curr_not_T hstr.curr_not_mem hlt
    let d0 := f₀ st.2.2.2
    let z0 := step ω st.2.2.2.1 (move st.2.2.2.1 d0)
    have hmarg := card_filter_update_eq (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1) pos hnotmem P hP
      (fun dir : Fin d × Bool => dir = d0)
    have hcardE : (Finset.univ.filter fun dir : Fin d × Bool => dir = d0).card = 1 := by
      simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
    rw [hcardE, mul_one] at hmarg
    have hmargR : ((Finset.univ.filter P).card : ℝ) =
        ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => P s ∧ s pos = d0).card : ℝ) *
        (Fintype.card (Fin d × Bool) : ℝ) := by
      exact_mod_cast hmarg.symm
    have hstep_d0 : ∀ s : (boxSites ω n × Fin M) → Fin d × Bool, s pos = d0 →
        stepN ω n (extStack ω n hd s) (m + 1) (Sum.inr st) =
          stepN ω n (extStack ω n hd s) m (stepState ω n st z0) := by
      intro s hs
      have he : extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2) = d0 := by
        simp [extStack, hlt, pos] at hs ⊢; exact hs
      change stepN ω n (extStack ω n hd s) m
        (stepState ω n st (step ω st.2.2.2.1 (move st.2.2.2.1 (extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2))))) = _
      rw [he]
    cases hst1 : stepState ω n st z0 with
    | inl done =>
      -- Terminated in 1 step!
      have hsub : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => P s ∧ s pos = d0) ⊆
          (Finset.univ.filter fun s => P s ∧ (stepN ω n (extStack ω n hd s) (m + 1) (Sum.inr st)).isLeft) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        refine ⟨hs.1, ?_⟩
        rw [hstep_d0 s hs.2, hst1]
        cases m <;> simp [stepN]
      have hle_card : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => P s ∧ s pos = d0).card : ℝ) ≤
          ((Finset.univ.filter fun s => P s ∧ (stepN ω n (extStack ω n hd s) (m + 1) (Sum.inr st)).isLeft).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hDge : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) := by
        have : 1 ≤ Fintype.card (Fin d × Bool) := by simp [Fintype.card_prod]; omega
        exact_mod_cast this
      have hpow : (Fintype.card (Fin d × Bool) : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) ^ (m + 1) := by
        rw [pow_succ']
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDge)
      calc ((Finset.univ.filter P).card : ℝ)
          = ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => P s ∧ s pos = d0).card : ℝ) *
              (Fintype.card (Fin d × Bool) : ℝ) := hmargR
        _ ≤ ((Finset.univ.filter fun s => P s ∧ (stepN ω n (extStack ω n hd s) (m + 1) (Sum.inr st)).isLeft).card : ℝ) *
              (Fintype.card (Fin d × Bool) : ℝ) ^ (m + 1) := by
            exact mul_le_mul hle_card hpow (by positivity) (by positivity)
    | inr st₁ =>
      have hseen := stepState_seenSet ω n (M := M) st z0 hstr.nodup hstr.curr_not_mem
        hstr.curr_not_T hstr.path_disj_T hlt
      have hstr1 := stepState_structInv ω n st z0 hstr
      rw [hst1] at hseen hstr1
      -- Show st₁.2.2.2 has dist = m
      have hzn : zToNext ω n z0 = some st₁.2.2.2 := by
        have hnxt := nextV_eq_zToNext_step ω n st.2.2.2 d0
        cases hq : zToNext ω n z0 with
        | none =>
          exfalso
          rcases st with ⟨T, hv, revPath, curr⟩
          simp [stepState, hq] at hst1
        | some w =>
          rcases st with ⟨T, hv, revPath, curr⟩
          simp only [stepState, hq] at hst1
          by_cases h1 : w ∈ T
          · simp only [h1, ↓reduceIte] at hst1; nomatch hst1
          · simp only [h1, ↓reduceIte] at hst1
            by_cases h2 : w = curr
            · simp only [h2, ↓reduceIte] at hst1
              injection hst1 with hst1'; subst hst1'; exact congrArg some h2
            · simp only [h2, ↓reduceIte] at hst1
              by_cases h3 : w ∈ revPath
              · simp only [h3, ↓reduceIte] at hst1; injection hst1 with hst1'; subst hst1'; rfl
              · simp only [h3, ↓reduceIte] at hst1; injection hst1 with hst1'; subst hst1'; rfl
      have hnext0 : nextV ω n st.2.2.2 d0 = some st₁.2.2.2 :=
        (nextV_eq_zToNext_step ω n st.2.2.2 d0).trans hzn
      have hdist1 : Nat.find (hf₀ st₁.2.2.2) = m := by
        have hspec : (arbStep ω n f₀)^[m + 1] (some st.2.2.2) = none := hdist ▸ Nat.find_spec (hf₀ st.2.2.2)
        rw [Function.iterate_succ_apply, arbStep_some_eq_nextV] at hspec
        have hspec' : (arbStep ω n f₀)^[m] (some st₁.2.2.2) = none := by
          change (arbStep ω n f₀)^[m] (nextV ω n st.2.2.2 d0) = none at hspec
          rwa [hnext0] at hspec
        have hle : Nat.find (hf₀ st₁.2.2.2) ≤ m := Nat.find_min' (hf₀ st₁.2.2.2) hspec'
        have hge : m ≤ Nat.find (hf₀ st₁.2.2.2) := by
          have h1 : (arbStep ω n f₀)^[Nat.find (hf₀ st₁.2.2.2) + 1] (some st.2.2.2) = none := by
            rw [Function.iterate_succ_apply, arbStep_some_eq_nextV]
            change (arbStep ω n f₀)^[Nat.find (hf₀ st₁.2.2.2)] (nextV ω n st.2.2.2 d0) = none
            rw [hnext0]
            exact Nat.find_spec (hf₀ st₁.2.2.2)
          have := Nat.find_min' (hf₀ st.2.2.2) h1
          omega
        omega
      have hcard1 : (seenSet ω n (M := M) st₁.1 st₁.2.1 st₁.2.2.1).card + m ≤ M := by
        rw [hseen, Finset.card_insert_of_notMem hnotmem]; omega
      let P' : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop := fun s => P s ∧ s pos = d0
      have hP' : ∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) st₁.1 st₁.2.1 st₁.2.2.1, s₁ p = s₂ p) →
          (P' s₁ ↔ P' s₂) := by
        intro s₁ s₂ hagree
        have h1 : P s₁ ↔ P s₂ := hP s₁ s₂ fun p hp =>
          hagree p (by rw [hseen]; exact Finset.mem_insert_of_mem hp)
        have h2 : s₁ pos = s₂ pos := hagree pos (by rw [hseen]; exact Finset.mem_insert_self _ _)
        simp only [P', h1, h2]
      have hih := ih st₁ hstr1.2 hdist1 hcard1 P' hP'
      have hih' : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => P s ∧ s pos = d0).card : ℝ) ≤
          ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
            P' s ∧ (stepN ω n (extStack ω n hd s) m (Sum.inr st₁)).isLeft).card : ℝ) *
            (Fintype.card (Fin d × Bool) : ℝ) ^ m :=
        (card_filter_eq_any _ _ (fun _ => Iff.rfl)).trans_le
          (hih.trans (mul_le_mul_of_nonneg_right (card_filter_eq_any _ _ (fun _ => Iff.rfl)).le
            (pow_nonneg (Nat.cast_nonneg _) _)))
      have hle_card : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P' s ∧ (stepN ω n (extStack ω n hd s) m (Sum.inr st₁)).isLeft).card : ℝ) ≤
          ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ (stepN ω n (extStack ω n hd s) (m + 1) (Sum.inr st)).isLeft).card : ℝ) := by
        refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun s => s) ?_ (fun _ _ _ _ h => h))
        intro s hs
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P'] at hs ⊢
        refine ⟨hs.1.1, ?_⟩
        rw [hstep_d0 s hs.1.2, hst1]
        exact hs.2
      have hDnn : (0 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) := Nat.cast_nonneg _
      have h1 : ((Finset.univ.filter P).card : ℝ) ≤
          ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
            P' s ∧ (stepN ω n (extStack ω n hd s) m (Sum.inr st₁)).isLeft).card : ℝ) *
            (Fintype.card (Fin d × Bool) : ℝ) ^ (m + 1) := by
        rw [hmargR, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hih' hDnn
      exact (h1.trans (mul_le_mul_of_nonneg_right hle_card (pow_nonneg hDnn (m + 1)))).trans
        (mul_le_mul_of_nonneg_right (card_filter_eq_any _ _ (fun _ => Iff.rfl)).le (pow_nonneg hDnn (m + 1)))

open scoped Classical in
lemma stepN_one_block_isRight (hd : 1 ≤ d) {M : ℕ}
    {f₀ : boxSites ω n → Fin d × Bool} (hf₀ : IsWiredArb ω n f₀)
    (st : WalkState ω n) (hstr : StructInv ω n st)
    (hcard : (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + Fintype.card (boxSites ω n) ≤ M)
    (P : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop)
    (hP : ∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) st.1 st.2.1 st.2.2.1, s₁ p = s₂ p) → (P s₁ ↔ P s₂)) :
    ((Finset.univ.filter fun s => P s ∧
      (stepN ω n (extStack ω n hd s) (Fintype.card (boxSites ω n)) (Sum.inr st)).isRight).card : ℝ) ≤
    (1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ Fintype.card (boxSites ω n)) *
      ((Finset.univ.filter P).card : ℝ) := by
  set k := Fintype.card (boxSites ω n)
  set m := Nat.find (hf₀ st.2.2.2)
  have hmk : m ≤ k := dist_le_card ω n hf₀ st.2.2.2
  have hL := stepN_one_block_isLeft ω n hd hf₀ m st hstr rfl (by omega) P hP
  have hsub : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      P s ∧ (stepN ω n (extStack ω n hd s) m (Sum.inr st)).isLeft) ⊆
      (Finset.univ.filter fun s =>
      P s ∧ (stepN ω n (extStack ω n hd s) k (Sum.inr st)).isLeft) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have hsplit : k = m + (k - m) := by omega
    rw [hsplit, stepN_add]
    cases hx : stepN ω n (extStack ω n hd s) m (Sum.inr st) with
    | inl done =>
      cases (k - m) <;> simp [stepN]
    | inr _ =>
      rw [hx] at hs; simp at hs
  have hDge : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) := by
    have : 1 ≤ Fintype.card (Fin d × Bool) := by simp [Fintype.card_prod]; omega
    exact_mod_cast this
  have hDpos : (0 : ℝ) < (Fintype.card (Fin d × Bool) : ℝ) ^ k := by positivity
  have hpow : (Fintype.card (Fin d × Bool) : ℝ) ^ m ≤ (Fintype.card (Fin d × Bool) : ℝ) ^ k :=
    pow_le_pow_right₀ hDge hmk
  have hLk : ((Finset.univ.filter P).card : ℝ) ≤
      ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        P s ∧ (stepN ω n (extStack ω n hd s) k (Sum.inr st)).isLeft).card : ℝ) *
        (Fintype.card (Fin d × Bool) : ℝ) ^ k := by
    refine hL.trans ?_
    exact mul_le_mul (by exact_mod_cast Finset.card_le_card hsub) hpow (by positivity) (by positivity)
  have hsum : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      P s ∧ (stepN ω n (extStack ω n hd s) k (Sum.inr st)).isRight).card +
      (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      P s ∧ (stepN ω n (extStack ω n hd s) k (Sum.inr st)).isLeft).card =
      (Finset.univ.filter P).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases stepN ω n (extStack ω n hd s) k (Sum.inr st) <;> simp
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hx : stepN ω n (extStack ω n hd s) k (Sum.inr st) <;> simp [hx] at h1 h2
  have hsumR : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      P s ∧ (stepN ω n (extStack ω n hd s) k (Sum.inr st)).isRight).card : ℝ) +
      ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      P s ∧ (stepN ω n (extStack ω n hd s) k (Sum.inr st)).isLeft).card : ℝ) =
      ((Finset.univ.filter P).card : ℝ) := by exact_mod_cast hsum
  have hdiv : ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Fin d × Bool) : ℝ) ^ k ≤
      ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        P s ∧ (stepN ω n (extStack ω n hd s) k (Sum.inr st)).isLeft).card : ℝ) :=
    (div_le_iff₀ hDpos).mpr hLk
  linarith [show (1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k) * ((Finset.univ.filter P).card : ℝ) =
    ((Finset.univ.filter P).card : ℝ) - ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Fin d × Bool) : ℝ) ^ k by ring]

open scoped Classical in
-- Multi-block bound: q * k steps
lemma stepN_blocks_isRight (hd : 1 ≤ d) {M : ℕ}
    {f₀ : boxSites ω n → Fin d × Bool} (hf₀ : IsWiredArb ω n f₀) :
    ∀ (q : ℕ) (st : WalkState ω n),
      StructInv ω n st →
      (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + q * Fintype.card (boxSites ω n) ≤ M →
      ∀ (P : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop),
        (∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) st.1 st.2.1 st.2.2.1, s₁ p = s₂ p) → (P s₁ ↔ P s₂)) →
        ((Finset.univ.filter fun s => P s ∧
          (stepN ω n (extStack ω n hd s) (q * Fintype.card (boxSites ω n)) (Sum.inr st)).isRight).card : ℝ) ≤
        (1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ Fintype.card (boxSites ω n)) ^ q *
          ((Finset.univ.filter P).card : ℝ) := by
  set k := Fintype.card (boxSites ω n)
  set r : ℝ := 1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k
  have hr_nonneg : 0 ≤ r := by
    have hDge : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) := by
      have : 1 ≤ Fintype.card (Fin d × Bool) := by simp [Fintype.card_prod]; omega
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) ^ k := one_le_pow₀ hDge
    have : 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  intro q
  induction q with
  | zero =>
    intro st _ _ P _
    simp [stepN]
  | succ q ih =>
    intro st hstr hcard P hP
    have hadd_qk : (q + 1) * k = q * k + k := by ring
    let Smid := Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      P s ∧ (stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st)).isRight
    let Sfin := Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      P s ∧ (stepN ω n (extStack ω n hd s) ((q + 1) * k) (Sum.inr st)).isRight
    let States := Smid.image fun s => stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st)
    have hSfin_part : Sfin = States.biUnion fun x =>
        Finset.univ.filter fun s =>
          (P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) = x) ∧
          (stepN ω n (extStack ω n hd s) k x).isRight := by
      ext s
      simp only [Sfin, States, Smid, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [hadd_qk, stepN_add]
      constructor
      · rintro ⟨hPs, hright⟩
        have hmid_right : (stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st)).isRight := by
          cases hx : stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) with
          | inl done =>
            rw [hx] at hright
            have hdone : ∀ m, stepN ω n (extStack ω n hd s) m (Sum.inl done) = Sum.inl done := fun m => by
              cases m <;> simp [stepN]
            rw [hdone k] at hright
            simp at hright
          | inr _ => rfl
        exact ⟨_, ⟨s, ⟨hPs, hmid_right⟩, rfl⟩, ⟨hPs, rfl⟩, hright⟩
      · rintro ⟨x, _, ⟨hPs, rfl⟩, hright⟩
        exact ⟨hPs, hright⟩
    have hSmid_part : Smid = States.biUnion fun x =>
        Finset.univ.filter fun s => P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) = x := by
      ext s
      simp only [Smid, States, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨_, ⟨s, h, rfl⟩, h.1, rfl⟩
      · rintro ⟨x, ⟨s₀, hs₀, rfl⟩, hPs, heq⟩
        exact ⟨hPs, heq.symm ▸ hs₀.2⟩
    have hdisj1 : Set.PairwiseDisjoint (States : Set _) fun x =>
        Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          (P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) = x) ∧
          (stepN ω n (extStack ω n hd s) k x).isRight := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
    have hdisj2 : Set.PairwiseDisjoint (States : Set _) fun x =>
        Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) = x := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hcard_fin : (Sfin.card : ℝ) = ∑ x ∈ States,
        ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          (P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) = x) ∧
          (stepN ω n (extStack ω n hd s) k x).isRight).card : ℝ) := by
      rw [hSfin_part, Finset.card_biUnion hdisj1]; push_cast; rfl
    have hcard_mid : (Smid.card : ℝ) = ∑ x ∈ States,
        ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) = x).card : ℝ) := by
      rw [hSmid_part, Finset.card_biUnion hdisj2]; push_cast; rfl
    have hcard_q : (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + q * k ≤ M := by
      change (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + (q + 1) * k ≤ M at hcard
      omega
    have hstep_le : (Sfin.card : ℝ) ≤ r * (Smid.card : ℝ) := by
      rw [hcard_fin, hcard_mid, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [States, Smid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨s₀, ⟨_, hright₀⟩, rfl⟩ := hx
      cases hval : stepN ω n (extStack ω n hd s₀) (q * k) (Sum.inr st) with
      | inl _ => rw [hval] at hright₀; simp at hright₀
      | inr st₁ =>
        have hss := stepN_struct_and_seen ω n hd (q * k) st hstr hcard_q s₀
        rw [hval] at hss
        let P₁ : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop :=
          fun s => P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st) = Sum.inr st₁
        have hP₁ : ∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) st₁.1 st₁.2.1 st₁.2.2.1, s₁ p = s₂ p) →
            (P₁ s₁ ↔ P₁ s₂) := by
          intro s₁ s₂ hagree
          have hP_eq : P s₁ ↔ P s₂ := hP s₁ s₂ fun p hp => hagree p (hss.2.2.1 hp)
          have hs_eq : stepN ω n (extStack ω n hd s₁) (q * k) (Sum.inr st) = Sum.inr st₁ ↔
              stepN ω n (extStack ω n hd s₂) (q * k) (Sum.inr st) = Sum.inr st₁ := by
            constructor
            · intro h1
              have hss1 := stepN_struct_and_seen ω n hd (q * k) st hstr hcard_q s₁
              rw [h1] at hss1
              rw [hss1.2.2.2.2 s₂ hagree]
            · intro h2
              have hss2 := stepN_struct_and_seen ω n hd (q * k) st hstr hcard_q s₂
              rw [h2] at hss2
              rw [hss2.2.2.2.2 s₁ (fun p hp => (hagree p hp).symm)]
          exact and_congr hP_eq hs_eq
        have hcard1 : (seenSet ω n (M := M) st₁.1 st₁.2.1 st₁.2.2.1).card + k ≤ M := by
          change (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + (q + 1) * k ≤ M at hcard
          omega
        simpa only [k, r, P₁] using stepN_one_block_isRight ω n hd hf₀ st₁ hss.2.1 hcard1 P₁ hP₁
    have hih : (Smid.card : ℝ) ≤ r ^ q * ((Finset.univ.filter P).card : ℝ) :=
      ih st hstr hcard_q P hP
    calc (Sfin.card : ℝ) ≤ r * (Smid.card : ℝ) := hstep_le
      _ ≤ r * (r ^ q * ((Finset.univ.filter P).card : ℝ)) := mul_le_mul_of_nonneg_left hih hr_nonneg
      _ = r ^ (q + 1) * ((Finset.univ.filter P).card : ℝ) := by rw [pow_succ']; ring

-- Sequential Wilson execution over a list of vertices
noncomputable def runAll (s : boxSites ω n → ℕ → Fin d × Bool) (L : ℕ) :
    List (boxSites ω n) → Finset (boxSites ω n) → (boxSites ω n → ℕ) →
    Option (Finset (boxSites ω n) × (boxSites ω n → ℕ))
  | [], T, h => some (T, h)
  | v :: vs, T, h =>
    if v ∈ T then runAll s L vs T h
    else match stepN ω n s L (Sum.inr (T, h, [], v)) with
      | Sum.inl (T', h', _) => runAll s L vs T' h'
      | Sum.inr _ => none

lemma splitAt_getLast {α : Type*} [DecidableEq α] {w : α} {l : List α} (hw : w ∈ l)
    (hne : l ≠ []) :
    (w :: (splitAt w l).2).getLast (List.cons_ne_nil _ _) = l.getLast hne := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    simp only [splitAt]
    split_ifs with h
    · subst h; rfl
    · simp only [List.mem_cons] at hw
      have hw' : w ∈ rest := hw.resolve_left (Ne.symm h)
      have hne' : rest ≠ [] := List.ne_nil_of_mem hw'
      rw [List.getLast_cons hne']
      exact ih hw' hne'

-- Correctness of stepN on WalkInv (preserving start vertex v₀ = last element of curr :: revPath)
lemma stepN_walkInv (s : boxSites ω n → ℕ → Fin d × Bool) (m : ℕ)
    (v₀ : boxSites ω n)
    (st : WalkState ω n) (hinv : WalkInv ω n s st)
    (hv₀ : (st.2.2.2 :: st.2.2.1).getLast (List.cons_ne_nil _ _) = v₀) :
    match stepN ω n s m (Sum.inr st) with
    | Sum.inl (T', h', hit) =>
      st.1 ⊆ T' ∧ v₀ ∈ T' ∧
      Relation.ReflTransGen (PopStep ω n s) st.2.1 h' ∧
      (∀ v ∈ T', ∃ k : ℕ, (arbStep ω n (fun u => s u (h' u)))^[k] (some v) = none) ∧
      (hit = false → IsExitClosed ω n (fun u => s u (h' u)) (T' \ st.1))
    | Sum.inr st' =>
      st'.1 = st.1 ∧
      (st'.2.2.2 :: st'.2.2.1).getLast (List.cons_ne_nil _ _) = v₀ ∧
      Relation.ReflTransGen (PopStep ω n s) st.2.1 st'.2.1 ∧
      WalkInv ω n s st' := by
  induction m generalizing st with
  | zero =>
    exact ⟨rfl, hv₀, Relation.ReflTransGen.refl, hinv⟩
  | succ m ih =>
    have hc := stepState_correct ω n s st hinv
    dsimp only at hc
    set z := step ω st.2.2.2.1 (move st.2.2.2.1 (s st.2.2.2 (st.2.1 st.2.2.2)))
    have hstepN : stepN ω n s (m + 1) (Sum.inr st) = stepN ω n s m (stepState ω n st z) := rfl
    rw [hstepN]
    cases hst1 : stepState ω n st z with
    | inl done =>
      rcases done with ⟨T', h', hit⟩
      rw [hst1] at hc
      have hdone : stepN ω n s m (Sum.inl (T', h', hit)) = Sum.inl (T', h', hit) := by
        cases m <;> simp [stepN]
      rw [hdone]
      dsimp only
      refine ⟨?_, ?_, hc.1 ▸ Relation.ReflTransGen.refl, hc.2.2.1, ?_⟩
      · rw [hc.2.1]; exact Finset.subset_union_left
      · rw [hc.2.1]
        have hmem : v₀ ∈ st.2.2.2 :: st.2.2.1 := hv₀ ▸ List.getLast_mem (List.cons_ne_nil _ _)
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr hmem)
      · intro hfalse
        have hdiff : T' \ st.1 = (st.2.2.2 :: st.2.2.1).toFinset := by
          rw [hc.2.1, Finset.union_sdiff_cancel_left]
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [List.mem_toFinset, List.mem_cons] at hu2
          rcases hu2 with rfl | huP
          · exact hinv.curr_not_T hu1
          · exact hinv.path_disj_T u huP hu1
        rw [hdiff]
        exact hc.2.2.2.1 hfalse
    | inr st₁ =>
      rw [hst1] at hc
      have hv₀₁ : (st₁.2.2.2 :: st₁.2.2.1).getLast (List.cons_ne_nil _ _) = v₀ := by
        rcases st with ⟨T, hv, revPath, curr⟩
        simp only [stepState] at hst1
        cases hzn : zToNext ω n z with
        | none => rw [hzn] at hst1; dsimp only at hst1; nomatch hst1
        | some w =>
          rw [hzn] at hst1
          dsimp only at hst1
          by_cases h1 : w ∈ T
          · simp only [h1, ↓reduceIte] at hst1; nomatch hst1
          · simp only [h1, ↓reduceIte] at hst1
            by_cases h2 : w = curr
            · simp only [h2, ↓reduceIte] at hst1
              injection hst1 with heq; subst heq; exact hv₀
            · simp only [h2, ↓reduceIte] at hst1
              by_cases h3 : w ∈ revPath
              · simp only [h3, ↓reduceIte] at hst1
                injection hst1 with heq; subst heq
                have hne : revPath ≠ [] := List.ne_nil_of_mem h3
                rw [splitAt_getLast h3 hne]
                rwa [List.getLast_cons hne] at hv₀
              · simp only [h3, ↓reduceIte] at hst1
                injection hst1 with heq; subst heq
                rw [List.getLast_cons (List.cons_ne_nil _ _)]
                exact hv₀
      have ih_res := ih st₁ hc.2.2.2 hv₀₁
      cases hres : stepN ω n s m (Sum.inr st₁) with
      | inl done =>
        rcases done with ⟨T', h', hit⟩
        rw [hres] at ih_res
        dsimp only
        refine ⟨hc.1 ▸ ih_res.1, ih_res.2.1, hc.2.2.1.trans ih_res.2.2.1, ih_res.2.2.2.1, ?_⟩
        intro hfalse
        rw [← hc.1]
        exact ih_res.2.2.2.2 hfalse
      | inr st₂ =>
        rw [hres] at ih_res
        dsimp only
        exact ⟨ih_res.1.trans hc.1, ih_res.2.1, hc.2.2.1.trans ih_res.2.2.1, ih_res.2.2.2⟩

open scoped Classical in
lemma runAll_isNone_le (hd : 1 ≤ d) {M : ℕ}
    {f₀ : boxSites ω n → Fin d × Bool} (hf₀ : IsWiredArb ω n f₀) (q : ℕ) :
    ∀ (vs : List (boxSites ω n)) (T : Finset (boxSites ω n)) (h : boxSites ω n → ℕ),
      (seenSet ω n (M := M) T h []).card + vs.length * (q * Fintype.card (boxSites ω n)) ≤ M →
      ∀ (P : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop),
        (∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) T h [], s₁ p = s₂ p) → (P s₁ ↔ P s₂)) →
        ((Finset.univ.filter fun s => P s ∧
          (runAll ω n (extStack ω n hd s) (q * Fintype.card (boxSites ω n)) vs T h).isNone).card : ℝ) ≤
        (vs.length : ℝ) * (1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ Fintype.card (boxSites ω n)) ^ q *
          ((Finset.univ.filter P).card : ℝ) := by
  set k := Fintype.card (boxSites ω n)
  set r : ℝ := 1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k
  have hr_nonneg : 0 ≤ r := by
    have hDge : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) := by
      have : 1 ≤ Fintype.card (Fin d × Bool) := by simp [Fintype.card_prod]; omega
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) ^ k := one_le_pow₀ hDge
    have : 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  intro vs
  induction vs with
  | nil =>
    intro T h _ P _
    simp [runAll]
  | cons v vs ih =>
    intro T h hcard P hP
    have hlen : (v :: vs).length * (q * k) = q * k + vs.length * (q * k) := by
      simp [Nat.succ_mul]; ring
    have hcard_l : (seenSet ω n (M := M) T h []).card + q * k + vs.length * (q * k) ≤ M := by
      change (seenSet ω n (M := M) T h []).card + (v :: vs).length * (q * k) ≤ M at hcard
      rw [hlen] at hcard; omega
    by_cases hvT : v ∈ T
    · have heq : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone) =
          (Finset.univ.filter fun s => P s ∧ (runAll ω n (extStack ω n hd s) (q * k) vs T h).isNone) := by
        ext s; simp [runAll, hvT]
      rw [heq]
      have hih := ih T h (by omega) P hP
      have hle : (vs.length : ℝ) ≤ ((v :: vs).length : ℝ) := by simp
      refine hih.trans ?_
      have hrq : 0 ≤ r ^ q := pow_nonneg hr_nonneg q
      have hPnn : (0 : ℝ) ≤ ((Finset.univ.filter P).card : ℝ) := Nat.cast_nonneg _
      have h1 : (vs.length : ℝ) * r ^ q ≤ ((v :: vs).length : ℝ) * r ^ q :=
        mul_le_mul_of_nonneg_right hle hrq
      exact mul_le_mul_of_nonneg_right h1 hPnn
    · -- v ∉ T: split into stepN failing (isRight) vs stepN succeeding (isLeft) and tail failing
      let st0 : WalkState ω n := (T, h, [], v)
      have hstr0 : StructInv ω n st0 :=
        ⟨List.nodup_nil, List.not_mem_nil, hvT, fun _ hm => (List.not_mem_nil hm).elim⟩
      let Sfail := Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        P s ∧ (stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0)).isRight
      let Scont := Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        P s ∧ (stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0)).isLeft
      let Dones := Scont.image fun s => stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0)
      let Stail := Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        P s ∧ (stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0)).isLeft ∧
          (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone
      have hsub_union : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone) ⊆ Sfail ∪ Stail := by
        intro s hs
        simp only [Finset.mem_union, Sfail, Stail, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        cases hx : stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) with
        | inl _ => exact Or.inr ⟨hs.1, rfl, hs.2⟩
        | inr _ => exact Or.inl ⟨hs.1, rfl⟩
      have hcard_le : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone).card : ℝ) ≤
          (Sfail.card : ℝ) + (Stail.card : ℝ) := by
        have h1 := (Finset.card_le_card hsub_union).trans (Finset.card_union_le Sfail Stail)
        exact_mod_cast h1
      have hcard_st0 : (seenSet ω n (M := M) st0.1 st0.2.1 st0.2.2.1).card + q * k ≤ M := by
        change (seenSet ω n (M := M) T h []).card + q * k ≤ M; omega
      have hfail_le : (Sfail.card : ℝ) ≤ r ^ q * ((Finset.univ.filter P).card : ℝ) :=
        stepN_blocks_isRight ω n hd hf₀ q st0 hstr0 hcard_st0 P hP
      have hStail_part : Stail = Dones.biUnion fun x =>
          Finset.univ.filter fun s =>
            (P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) = x) ∧
            (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone := by
        ext s
        simp only [Stail, Dones, Scont, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hPs, hL, hnone⟩
          exact ⟨_, ⟨s, ⟨hPs, hL⟩, rfl⟩, ⟨hPs, rfl⟩, hnone⟩
        · rintro ⟨x, ⟨s₀, hs₀, rfl⟩, ⟨hPs, heq⟩, hnone⟩
          exact ⟨hPs, heq.symm ▸ hs₀.2, hnone⟩
      have hScont_part : Scont = Dones.biUnion fun x =>
          Finset.univ.filter fun s => P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) = x := by
        ext s
        simp only [Scont, Dones, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h; exact ⟨_, ⟨s, h, rfl⟩, h.1, rfl⟩
        · rintro ⟨x, ⟨s₀, hs₀, rfl⟩, hPs, heq⟩
          exact ⟨hPs, heq.symm ▸ hs₀.2⟩
      have hdisj1 : Set.PairwiseDisjoint (Dones : Set _) fun x =>
          Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
            (P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) = x) ∧
            (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone := by
        intro x₁ _ x₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
      have hdisj2 : Set.PairwiseDisjoint (Dones : Set _) fun x =>
          Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
            P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) = x := by
        intro x₁ _ x₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      have htail_le : (Stail.card : ℝ) ≤ (vs.length : ℝ) * r ^ q * (Scont.card : ℝ) := by
        have hct : (Stail.card : ℝ) = ∑ x ∈ Dones,
            ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
              (P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) = x) ∧
              (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone).card : ℝ) := by
          rw [hStail_part, Finset.card_biUnion hdisj1]; push_cast; rfl
        have hcc : (Scont.card : ℝ) = ∑ x ∈ Dones,
            ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
              P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) = x).card : ℝ) := by
          rw [hScont_part, Finset.card_biUnion hdisj2]; push_cast; rfl
        rw [hct, hcc, Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        simp only [Dones, Scont, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨s₀, ⟨_, hL₀⟩, rfl⟩ := hx
        cases hval : stepN ω n (extStack ω n hd s₀) (q * k) (Sum.inr st0) with
        | inr _ => rw [hval] at hL₀; simp at hL₀
        | inl done =>
          rcases done with ⟨T', h', hit⟩
          have hss := stepN_struct_and_seen ω n hd (q * k) st0 hstr0 hcard_st0 s₀
          rw [hval] at hss
          let P₁ : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop :=
            fun s => P s ∧ stepN ω n (extStack ω n hd s) (q * k) (Sum.inr st0) = Sum.inl (T', h', hit)
          have hP₁ : ∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) T' h' [], s₁ p = s₂ p) → (P₁ s₁ ↔ P₁ s₂) := by
            intro s₁ s₂ hagree
            have hP_eq : P s₁ ↔ P s₂ := hP s₁ s₂ fun p hp => hagree p (hss.2.1 hp)
            have hs_eq : stepN ω n (extStack ω n hd s₁) (q * k) (Sum.inr st0) = Sum.inl (T', h', hit) ↔
                stepN ω n (extStack ω n hd s₂) (q * k) (Sum.inr st0) = Sum.inl (T', h', hit) := by
              constructor
              · intro h1
                have hss1 := stepN_struct_and_seen ω n hd (q * k) st0 hstr0 hcard_st0 s₁
                rw [h1] at hss1
                rw [hss1.2.2.2 s₂ hagree]
              · intro h2
                have hss2 := stepN_struct_and_seen ω n hd (q * k) st0 hstr0 hcard_st0 s₂
                rw [h2] at hss2
                rw [hss2.2.2.2 s₁ (fun p hp => (hagree p hp).symm)]
            exact and_congr hP_eq hs_eq
          have hfilt_eq : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
              P₁ s ∧ (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone) =
              (Finset.univ.filter fun s =>
              P₁ s ∧ (runAll ω n (extStack ω n hd s) (q * k) vs T' h').isNone) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁]
            constructor
            · rintro ⟨⟨hPs, hstep⟩, hnone⟩
              refine ⟨⟨hPs, hstep⟩, ?_⟩
              simp only [runAll, hvT, ↓reduceIte, st0] at hnone
              rwa [hstep] at hnone
            · rintro ⟨⟨hPs, hstep⟩, hnone⟩
              refine ⟨⟨hPs, hstep⟩, ?_⟩
              simp only [runAll, hvT, ↓reduceIte, st0]
              rwa [hstep]
          rw [hfilt_eq]
          have hcard_T' : (seenSet ω n (M := M) T' h' []).card + vs.length * (q * k) ≤ M := by
            have hle_T' : (seenSet ω n (M := M) T' h' []).card ≤ (seenSet ω n (M := M) T h []).card + q * k := hss.2.2.1
            omega
          have hih := ih T' h' hcard_T' P₁ hP₁
          exact (card_filter_eq_any _ _ (fun _ => Iff.rfl)).trans_le
            (hih.trans (mul_le_mul_of_nonneg_left (card_filter_eq_any _ _ (fun _ => Iff.rfl)).le
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nonneg q))))
      have hScont_le : (Scont.card : ℝ) ≤ ((Finset.univ.filter P).card : ℝ) := by
        exact_mod_cast Finset.card_le_card fun s hs => by
          simp only [Scont, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs.1
      have hlenR : ((v :: vs).length : ℝ) = (vs.length : ℝ) + 1 := by simp
      have hrq : 0 ≤ r ^ q := pow_nonneg hr_nonneg q
      calc ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
            P s ∧ (runAll ω n (extStack ω n hd s) (q * k) (v :: vs) T h).isNone).card : ℝ)
          ≤ (Sfail.card : ℝ) + (Stail.card : ℝ) := hcard_le
        _ ≤ r ^ q * ((Finset.univ.filter P).card : ℝ) +
            (vs.length : ℝ) * r ^ q * ((Finset.univ.filter P).card : ℝ) := by
            have h1 : (Stail.card : ℝ) ≤ (vs.length : ℝ) * r ^ q * ((Finset.univ.filter P).card : ℝ) :=
              htail_le.trans (mul_le_mul_of_nonneg_left hScont_le (by positivity))
            linarith
        _ = ((v :: vs).length : ℝ) * r ^ q * ((Finset.univ.filter P).card : ℝ) := by
            rw [hlenR]; ring

lemma runAll_some_correct (hd : 1 ≤ d) {M : ℕ} (L : ℕ)
    (s : (boxSites ω n × Fin M) → Fin d × Bool) :
    ∀ (vs : List (boxSites ω n)) (T : Finset (boxSites ω n)) (h : boxSites ω n → ℕ)
      (T_f : Finset (boxSites ω n)) (h_f : boxSites ω n → ℕ),
      (∀ v ∈ T, ∃ r : ℕ, (arbStep ω n (fun u => extStack ω n hd s u (h u)))^[r] (some v) = none) →
      Relation.ReflTransGen (PopStep ω n (extStack ω n hd s)) 0 h →
      (seenSet ω n (M := M) T h []).card + vs.length * L < M →
      runAll ω n (extStack ω n hd s) L vs T h = some (T_f, h_f) →
      T ⊆ T_f ∧ (∀ v ∈ vs, v ∈ T_f) ∧
      Relation.ReflTransGen (PopStep ω n (extStack ω n hd s)) 0 h_f ∧
      (∀ v ∈ T_f, ∃ r : ℕ, (arbStep ω n (fun u => extStack ω n hd s u (h_f u)))^[r] (some v) = none) ∧
      (seenSet ω n (M := M) T_f h_f []).card < M := by
  intro vs
  induction vs with
  | nil =>
    intro T h T_f h_f hreach hpop hcard hrun
    simp only [runAll, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨Finset.Subset.refl _, by simp, hpop, hreach, by simpa using hcard⟩
  | cons v vs ih =>
    intro T h T_f h_f hreach hpop hcard hrun
    have hlen : (v :: vs).length * L = L + vs.length * L := by simp [Nat.succ_mul]; ring
    simp only [runAll] at hrun
    by_cases hvT : v ∈ T
    · rw [if_pos hvT] at hrun
      obtain ⟨hsub, hvs, hpop', hreach', hcard'⟩ := ih T h T_f h_f hreach hpop (by omega) hrun
      refine ⟨hsub, ?_, hpop', hreach', hcard'⟩
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hsub hvT
      · exact hvs u hu'
    · rw [if_neg hvT] at hrun
      let st0 : WalkState ω n := (T, h, [], v)
      have hstr0 : StructInv ω n st0 :=
        ⟨List.nodup_nil, List.not_mem_nil, hvT, fun _ hm => (List.not_mem_nil hm).elim⟩
      have hinv0 : WalkInv ω n (extStack ω n hd s) st0 :=
        ⟨List.nodup_nil, List.not_mem_nil, hvT, fun _ hm => (List.not_mem_nil hm).elim, hreach, trivial⟩
      cases hstep : stepN ω n (extStack ω n hd s) L (Sum.inr st0) with
      | inr _ => rw [hstep] at hrun; dsimp only at hrun; nomatch hrun
      | inl done =>
        rcases done with ⟨T', h', hit⟩
        rw [hstep] at hrun; dsimp only at hrun
        have hw := stepN_walkInv ω n (extStack ω n hd s) L v st0 hinv0 rfl
        have hcard_L : (seenSet ω n (M := M) T h []).card + L + vs.length * L < M := by
          rw [Nat.add_assoc, ← hlen]; exact hcard
        have hcard_st0 : (seenSet ω n (M := M) st0.1 st0.2.1 st0.2.2.1).card + L ≤ M := by
          change (seenSet ω n (M := M) T h []).card + L ≤ M; omega
        have hss := stepN_struct_and_seen ω n hd L st0 hstr0 hcard_st0 s
        rw [hstep] at hw hss
        have hcard_T' : (seenSet ω n (M := M) T' h' []).card + vs.length * L < M := by
          have hle_T' : (seenSet ω n (M := M) T' h' []).card ≤ (seenSet ω n (M := M) T h []).card + L := hss.2.2.1
          omega
        obtain ⟨hsub, hvs, hpop', hreach', hcard'⟩ :=
          ih T' h' T_f h_f hw.2.2.2.1 (hpop.trans hw.2.2.1) hcard_T' hrun
        refine ⟨hw.1.trans hsub, ?_, hpop', hreach', hcard'⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact hsub hw.2.1
        · exact hvs u hu'

open scoped Classical in
lemma term_prob_ge (hd : 1 ≤ d)
    {f₀ : boxSites ω n → Fin d × Bool} (hf₀ : IsWiredArb ω n f₀) (q : ℕ) :
    let k := Fintype.card (boxSites ω n)
    let M := k * (q * k) + 1
    (1 - (k : ℝ) * (1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k) ^ q) *
      (Fintype.card ((boxSites ω n × Fin M) → Fin d × Bool) : ℝ) ≤
    ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Term ω n hd M s).card : ℝ) := by
  intro k M
  let vs : List (boxSites ω n) := Finset.univ.toList
  have hvs_len : vs.length = k := Finset.length_toList _
  have hseen0 : (seenSet ω n (M := M) ∅ 0 []).card = 0 := by
    simp [seenSet]
  have hsub : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      (runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0).isSome) ⊆
      (Finset.univ.filter fun s => Term ω n hd M s) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    cases hrun : runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0 with
    | none => rw [hrun] at hs; simp at hs
    | some p =>
      rcases p with ⟨T_f, h_f⟩
      have hM_lt : k * (q * k) < M := by simp [M]
      have hcorr := runAll_some_correct ω n hd (q * k) s vs ∅ 0 T_f h_f
        (by simp) Relation.ReflTransGen.refl (by rw [hseen0, hvs_len, zero_add]; exact hM_lt) hrun
      refine ⟨h_f, fun u => height_lt_of_seen_card ω n T_f h_f [] hcorr.2.2.2.2 u,
        hcorr.2.2.1, fun u => hcorr.2.2.2.1 u (hcorr.2.1 u (Finset.mem_toList.mpr (Finset.mem_univ u)))⟩
  have hM_le : k * (q * k) ≤ M := by simp [M]
  have hnone_le := runAll_isNone_le ω n hd hf₀ q vs ∅ 0
    (by rw [hseen0, hvs_len, zero_add]; exact hM_le) (fun _ => True) (fun _ _ _ => Iff.rfl)
  simp only [Finset.filter_true, Finset.card_univ, true_and, hvs_len] at hnone_le
  have hsplit : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      (runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0).isSome).card +
      (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      (runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0).isNone).card =
      Fintype.card ((boxSites ω n × Fin M) → Fin d × Bool) := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0 <;> simp
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hx : runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0 <;> simp [hx] at h1 h2
  have hsplitR : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      (runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0).isSome).card : ℝ) +
      ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      (runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0).isNone).card : ℝ) =
      (Fintype.card ((boxSites ω n × Fin M) → Fin d × Bool) : ℝ) := by exact_mod_cast hsplit
  have hle_term : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
      (runAll ω n (extStack ω n hd s) (q * k) vs ∅ 0).isSome).card : ℝ) ≤
      ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool => Term ω n hd M s).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

end TerminationBound

-- ============================================================
-- Part 6: Trace Probability, Walk 1+2 Coupling, and PairBound
-- ============================================================

section TraceAndPairBound

variable {d : ℕ} (ω : Configuration d) (n : ℕ)

noncomputable def stepNTrace (s : boxSites ω n → ℕ → Fin d × Bool) :
    ℕ → Sum (DoneState ω n) (WalkState ω n) →
    List (Vertex ℤ d) × Sum (DoneState ω n) (WalkState ω n)
  | 0, x => ([], x)
  | m + 1, Sum.inl done => ([], Sum.inl done)
  | m + 1, Sum.inr st =>
    let z := step ω st.2.2.2.1 (move st.2.2.2.1 (s st.2.2.2 (st.2.1 st.2.2.2)))
    let res := stepNTrace s m (stepState ω n st z)
    (z :: res.1, res.2)

lemma stepNTrace_snd (s : boxSites ω n → ℕ → Fin d × Bool) (m : ℕ)
    (x : Sum (DoneState ω n) (WalkState ω n)) :
    (stepNTrace ω n s m x).2 = stepN ω n s m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    cases x with
    | inl done => rfl
    | inr st => exact ih _

noncomputable def replay (st : WalkState ω n) : List (Vertex ℤ d) → Option (DoneState ω n)
  | [] => none
  | z :: rest =>
    match stepState ω n st z with
    | Sum.inl done => if rest = [] then some done else none
    | Sum.inr st' => replay st' rest

lemma stepNTrace_isLeft_replay (s : boxSites ω n → ℕ → Fin d × Bool) (m : ℕ)
    (st : WalkState ω n) (done : DoneState ω n)
    (h : stepN ω n s m (Sum.inr st) = Sum.inl done) :
    replay ω n st (stepNTrace ω n s m (Sum.inr st)).1 = some done ∧
    (stepNTrace ω n s m (Sum.inr st)).1.length ≤ m := by
  induction m generalizing st with
  | zero => simp [stepN] at h
  | succ m ih =>
    set z := step ω st.2.2.2.1 (move st.2.2.2.1 (s st.2.2.2 (st.2.1 st.2.2.2)))
    have hstepN : stepN ω n s (m + 1) (Sum.inr st) = stepN ω n s m (stepState ω n st z) := rfl
    have htrace : (stepNTrace ω n s (m + 1) (Sum.inr st)).1 =
        z :: (stepNTrace ω n s m (stepState ω n st z)).1 := rfl
    rw [htrace]
    cases hst1 : stepState ω n st z with
    | inl d1 =>
      rw [hst1] at hstepN
      have hdoneN : stepN ω n s m (Sum.inl d1) = Sum.inl d1 := by cases m <;> simp [stepN]
      have htrN : (stepNTrace ω n s m (Sum.inl d1)).1 = [] := by cases m <;> simp [stepNTrace]
      rw [hdoneN] at hstepN
      have hd_eq : d1 = done := Sum.inl.inj (hstepN.symm.trans h)
      subst hd_eq
      rw [htrN]
      simp [replay, hst1]
    | inr st₁ =>
      rw [hst1] at hstepN
      obtain ⟨hrep, hlen⟩ := ih st₁ (hstepN.symm.trans h)
      refine ⟨?_, by simp; omega⟩
      simp only [replay, hst1]
      exact hrep

lemma replay_prefix_eq {st : WalkState ω n} {zs₁ zs₂ : List (Vertex ℤ d)}
    {d₁ d₂ : DoneState ω n}
    (h1 : replay ω n st zs₁ = some d₁) (h2 : replay ω n st zs₂ = some d₂)
    (hpref : zs₁ <+: zs₂) : zs₁ = zs₂ := by
  induction zs₁ generalizing st zs₂ with
  | nil => simp [replay] at h1
  | cons z rest ih =>
    rcases hpref with ⟨t, ht⟩
    cases zs₂ with
    | nil => simp at ht
    | cons z₂ rest₂ =>
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      simp only [replay] at h1 h2
      cases hst : stepState ω n st z with
      | inl done =>
        rw [hst] at h1 h2
        by_cases hr1 : rest = []
        · subst hr1
          by_cases ht_nil : t = []
          · simp [ht_nil]
          · simp [ht_nil] at h2
        · simp [hr1] at h1
      | inr st' =>
        rw [hst] at h1 h2
        congr 1
        exact ih h1 h2 ⟨t, rfl⟩

lemma replay_mem_new_T {st : WalkState ω n} {zs : List (Vertex ℤ d)} {done : DoneState ω n}
    (hrep : replay ω n st zs = some done) :
    ∀ v ∈ done.1 \ st.1, v ∈ st.2.2.1 ∨ v.1 ∈ st.2.2.2.1 :: zs := by
  induction zs generalizing st with
  | nil => simp [replay] at hrep
  | cons z rest ih =>
    simp only [replay] at hrep
    cases hst : stepState ω n st z with
    | inl d1 =>
      rw [hst] at hrep
      by_cases hr : rest = []
      · simp only [hr, ↓reduceIte] at hrep
        have hd : d1 = done := Option.some.inj hrep
        subst hd
        intro v hv
        simp only [Finset.mem_sdiff] at hv
        rcases st with ⟨T, h, revPath, curr⟩
        simp only [stepState] at hst
        cases hzn : zToNext ω n z with
        | none =>
          rw [hzn] at hst; dsimp only at hst
          injection hst with heq; subst heq
          have hvP : v = curr ∨ v ∈ revPath := by
            have := hv.1; simp [hv.2] at this; exact this
          rcases hvP with rfl | hmem
          · exact Or.inr (by simp)
          · exact Or.inl hmem
        | some w =>
          rw [hzn] at hst; dsimp only at hst
          by_cases h1 : w ∈ T
          · simp only [h1, ↓reduceIte] at hst
            injection hst with heq; subst heq
            have hvP : v = curr ∨ v ∈ revPath := by
              have := hv.1; simp [hv.2] at this; exact this
            rcases hvP with rfl | hmem
            · exact Or.inr (by simp)
            · exact Or.inl hmem
          · simp only [h1, ↓reduceIte] at hst
            split_ifs at hst <;> exact (Sum.noConfusion hst)
      · simp only [hr, ↓reduceIte] at hrep; exact (Option.some_ne_none _ hrep.symm).elim
    | inr st' =>
      rw [hst] at hrep
      have hst_props : st'.1 = st.1 ∧ st'.2.2.2.1 = z ∧
          ∀ u ∈ st'.2.2.1, u = st.2.2.2 ∨ u ∈ st.2.2.1 := by
        rcases st with ⟨T, h, revPath, curr⟩
        simp only [stepState] at hst
        cases hzn : zToNext ω n z with
        | none => rw [hzn] at hst; dsimp only at hst; nomatch hst
        | some w =>
          rw [hzn] at hst; dsimp only at hst
          have hwz : w.1 = z := by
            simp only [zToNext] at hzn
            by_cases hz : z ∈ boxSites ω n
            · simp only [hz, ↓reduceDIte] at hzn
              have := Option.some.inj hzn; subst this; rfl
            · simp only [hz, ↓reduceDIte] at hzn; nomatch hzn
          by_cases h1 : w ∈ T
          · simp only [h1, ↓reduceIte] at hst; nomatch hst
          · simp only [h1, ↓reduceIte] at hst
            by_cases h2 : w = curr
            · simp only [h2, ↓reduceIte] at hst
              subst h2; injection hst with heq; subst heq
              exact ⟨rfl, hwz, fun u hu => Or.inr hu⟩
            · simp only [h2, ↓reduceIte] at hst
              by_cases h3 : w ∈ revPath
              · simp only [h3, ↓reduceIte] at hst
                injection hst with heq; subst heq
                refine ⟨rfl, hwz, fun u hu => Or.inr ?_⟩
                rw [← splitAt_append w revPath]; simp [hu]
              · simp only [h3, ↓reduceIte] at hst
                injection hst with heq; subst heq
                exact ⟨rfl, hwz, fun u hu => by simpa using hu⟩
      intro v hv
      have hv' : v ∈ done.1 \ st'.1 := hst_props.1.symm ▸ hv
      rcases ih hrep v hv' with huP | huz
      · rcases hst_props.2.2 v huP with rfl | hmem
        · exact Or.inr (by simp)
        · exact Or.inl hmem
      · rw [hst_props.2.1] at huz
        exact Or.inr (by simp [huz])

lemma replay_hit_last {st : WalkState ω n} {zs : List (Vertex ℤ d)} {done : DoneState ω n}
    (hrep : replay ω n st zs = some done) (hhit : done.2.2 = true) :
    ∃ z ∈ zs, z ∈ (st.1.image Subtype.val : Finset (Vertex ℤ d)) := by
  induction zs generalizing st with
  | nil => simp [replay] at hrep
  | cons z rest ih =>
    simp only [replay] at hrep
    cases hst : stepState ω n st z with
    | inl d1 =>
      rw [hst] at hrep
      by_cases hr : rest = []
      · simp only [hr, ↓reduceIte] at hrep
        have hd : d1 = done := Option.some.inj hrep
        subst hd
        refine ⟨z, by simp, ?_⟩
        rcases st with ⟨T, h, revPath, curr⟩
        simp only [stepState] at hst
        cases hzn : zToNext ω n z with
        | none =>
          rw [hzn] at hst; dsimp only at hst
          injection hst with heq; subst heq; simp at hhit
        | some w =>
          rw [hzn] at hst; dsimp only at hst
          have hwz : w.1 = z := by
            simp only [zToNext] at hzn
            by_cases hz : z ∈ boxSites ω n
            · simp only [hz, ↓reduceDIte] at hzn
              have := Option.some.inj hzn; subst this; rfl
            · simp only [hz, ↓reduceDIte] at hzn; exact (Option.some_ne_none _ hzn.symm).elim
          by_cases h1 : w ∈ T
          · rw [← hwz]; exact Finset.mem_image_of_mem Subtype.val h1
          · simp only [h1, ↓reduceIte] at hst
            split_ifs at hst <;> exact (Sum.noConfusion hst)
      · simp only [hr, ↓reduceIte] at hrep; exact (Option.some_ne_none _ hrep.symm).elim
    | inr st' =>
      rw [hst] at hrep
      have hT : st'.1 = st.1 := by
        rcases st with ⟨T, h, revPath, curr⟩
        simp only [stepState] at hst
        cases hzn : zToNext ω n z with
        | none => rw [hzn] at hst; dsimp only at hst; nomatch hst
        | some w =>
          rw [hzn] at hst; dsimp only at hst
          split_ifs at hst <;> (try exact (Sum.noConfusion hst)) <;>
            (injection hst with heq; subst heq; rfl)
      obtain ⟨z', hz', hmem⟩ := ih hrep
      exact ⟨z', by simp [hz'], hT ▸ hmem⟩

-- Trace probability and cylinder sets
noncomputable def traceProb (u : Vertex ℤ d) : List (Vertex ℤ d) → ℝ
  | [] => 1
  | z :: rest => prob ω u z * traceProb z rest

def cyl (u : Vertex ℤ d) (zs : List (Vertex ℤ d)) : Set (ℕ → Vertex ℤ d) :=
  {w | w 0 = u ∧ ∀ i : Fin zs.length, w (i.1 + 1) = zs[i.1]}

lemma cyl_measurable (u : Vertex ℤ d) (zs : List (Vertex ℤ d)) :
    MeasurableSet (cyl u zs) := by
  have h1 : MeasurableSet {w : ℕ → Vertex ℤ d | w 0 = u} := by
    change MeasurableSet ((fun w : ℕ → Vertex ℤ d => w 0) ⁻¹' {u})
    exact (measurable_pi_apply 0) (measurableSet_singleton u)
  have h2 : MeasurableSet {w : ℕ → Vertex ℤ d | ∀ i : Fin zs.length, w (i.1 + 1) = zs[i.1]} := by
    rw [show {w : ℕ → Vertex ℤ d | ∀ i : Fin zs.length, w (i.1 + 1) = zs[i.1]} =
        ⋂ i : Fin zs.length, {w : ℕ → Vertex ℤ d | w (i.1 + 1) = zs[i.1]} by ext w; simp]
    exact MeasurableSet.iInter fun i => by
      change MeasurableSet ((fun w : ℕ → Vertex ℤ d => w (i.1 + 1)) ⁻¹' {zs[i.1]})
      exact (measurable_pi_apply (i.1 + 1)) (measurableSet_singleton _)
  exact h1.inter h2

lemma pathLaw_cyl {u : Vertex ℤ d} {ρ : Measure (ℕ → Vertex ℤ d)}
    (hρ : pathLaw ω u ρ) (zs : List (Vertex ℤ d)) :
    ρ.real (cyl u zs) = traceProb ω u zs := by
  let seq (i : ℕ) : Vertex ℤ d := (u :: zs).getD i u
  have hset : cyl u zs = {w | ∀ i ≤ zs.length, w i = seq i} := by
    ext w
    simp only [cyl, Set.mem_setOf_eq, seq]
    constructor
    · rintro ⟨h0, hi⟩ i hile
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hj : j < zs.length := by omega
        simpa [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, hj] using hi ⟨j, hj⟩
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_le _), fun ⟨j, hj⟩ => ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, hj] using hall (j + 1) (by omega)
  rw [hset, hρ.2 seq zs.length]
  simp only [seq, List.getD_cons_zero, ↓reduceIte]
  -- Show ∏ i ∈ range zs.length, prob ω ((u :: zs).getD i u) ((u :: zs).getD (i + 1) u) = traceProb ω u zs
  have hprod : ∀ (a : Vertex ℤ d) (l : List (Vertex ℤ d)),
      ∏ i ∈ Finset.range l.length, prob ω ((a :: l).getD i a) ((a :: l).getD (i + 1) a) =
        traceProb ω a l := by
    intro a l
    induction l generalizing a with
    | nil => simp [traceProb]
    | cons z rest ih =>
      rw [List.length_cons, Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, traceProb]
      rw [mul_comm]
      congr 1
      refine (Finset.prod_congr rfl fun i hi => ?_).trans (ih z)
      have hi' : i < rest.length := Finset.mem_range.mp hi
      have h1 : (z :: rest).getD i a = (z :: rest).getD i z := by
        simp [List.getD_eq_getElem?_getD, hi'.trans (Nat.lt_succ_self _)]
      have h2 : rest.getD i a = (z :: rest).getD (i + 1) z := by
        simp [List.getD_cons_succ, List.getD_eq_getElem?_getD, hi']
      rw [h1, h2]
  exact hprod u zs

lemma cyl_disjoint_of_not_prefix {u : Vertex ℤ d} {zs₁ zs₂ : List (Vertex ℤ d)}
    (h1 : ¬ (zs₁ <+: zs₂)) (h2 : ¬ (zs₂ <+: zs₁)) :
    Disjoint (cyl u zs₁) (cyl u zs₂) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  -- Show by induction that if w ∈ cyl u zs₁ and w ∈ cyl u zs₂ then one is prefix of the other
  have hpref : ∀ (l₁ l₂ : List (Vertex ℤ d)),
      (∀ i : Fin l₁.length, w (i.1 + 1) = l₁[i.1]) →
      (∀ i : Fin l₂.length, w (i.1 + 1) = l₂[i.1]) →
      l₁ <+: l₂ ∨ l₂ <+: l₁ := by
    intro l₁ l₂ h₁ h₂
    by_cases hle : l₁.length ≤ l₂.length
    · left
      refine ⟨l₂.drop l₁.length, ?_⟩
      apply List.ext_getElem
      · simp [hle]
      · intro i hi1 hi2
        by_cases hil : i < l₁.length
        · rw [List.getElem_append_left hil]
          exact (h₁ ⟨i, hil⟩).symm.trans (h₂ ⟨i, lt_of_lt_of_le hil hle⟩)
        · rw [List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
    · right
      refine ⟨l₁.drop l₂.length, ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases hil : i < l₂.length
        · rw [List.getElem_append_left hil]
          exact (h₂ ⟨i, hil⟩).symm.trans (h₁ ⟨i, by omega⟩)
        · rw [List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
  rcases hpref zs₁ zs₂ hw1.2 hw2.2 with hp1 | hp2
  · exact h1 hp1
  · exact h2 hp2

-- Exact stack count for a fixed replay trace zs
open scoped Classical in
lemma card_replay_eq (hd : 1 ≤ d) {M : ℕ} :
    ∀ (zs : List (Vertex ℤ d)) (L : ℕ) (st : WalkState ω n) (done : DoneState ω n),
      StructInv ω n st →
      replay ω n st zs = some done →
      zs.length ≤ L →
      (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + zs.length ≤ M →
      ∀ (P : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop),
        (∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) st.1 st.2.1 st.2.2.1, s₁ p = s₂ p) → (P s₁ ↔ P s₂)) →
        ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr st)).1 = zs ∧
          (stepN ω n (extStack ω n hd s) L (Sum.inr st)).isLeft).card : ℝ) =
        ((Finset.univ.filter P).card : ℝ) * traceProb ω st.2.2.2.1 zs := by
  intro zs
  induction zs with
  | nil =>
    intro _ st _ _ hrep _ _ _ _
    simp [replay] at hrep
  | cons z rest ih =>
    intro L st done hstr hrep hlen hcard P hP
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hlen; omega⟩
    have hlt : st.2.1 st.2.2.2 < M :=
      height_lt_of_seen_card ω n st.1 st.2.1 st.2.2.1 (by simp at hcard; omega) st.2.2.2
    let pos : boxSites ω n × Fin M := (st.2.2.2, ⟨st.2.1 st.2.2.2, hlt⟩)
    have hnotmem : pos ∉ seenSet ω n (M := M) st.1 st.2.1 st.2.2.1 :=
      pos_not_mem_seenSet ω n hstr.curr_not_T hstr.curr_not_mem hlt
    let E (dir : Fin d × Bool) : Prop := step ω st.2.2.2.1 (move st.2.2.2.1 dir) = z
    have hmarg := card_filter_update_eq (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1) pos hnotmem P hP E
    have hDpos : (Fintype.card (Fin d × Bool) : ℝ) ≠ 0 := by
      have : 0 < Fintype.card (Fin d × Bool) := by simp [Fintype.card_prod]; omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hstep_card : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
        P s ∧ E (s pos)).card : ℝ) = ((Finset.univ.filter P).card : ℝ) * prob ω st.2.2.2.1 z := by
      rw [prob_eq_card_dir ω hd st.2.2.2.1 z, ← mul_div_assoc]
      have hR : ((Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ E (s pos)).card : ℝ) * (Fintype.card (Fin d × Bool) : ℝ) =
          ((Finset.univ.filter P).card : ℝ) * ((Finset.univ.filter E).card : ℝ) := by
        exact_mod_cast hmarg
      exact eq_div_of_mul_eq hDpos hR
    simp only [replay] at hrep
    cases hst1 : stepState ω n st z with
    | inl d1 =>
      rw [hst1] at hrep
      by_cases hr : rest = []
      · subst hr
        have hfilt_eq : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
            P s ∧ (stepNTrace ω n (extStack ω n hd s) (L' + 1) (Sum.inr st)).1 = [z] ∧
            (stepN ω n (extStack ω n hd s) (L' + 1) (Sum.inr st)).isLeft) =
            (Finset.univ.filter fun s => P s ∧ E (s pos)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, E]
          have hdir : extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2) = s pos := by
            simp [extStack, hlt, pos]
          constructor
          · rintro ⟨hPs, htr, _⟩
            refine ⟨hPs, ?_⟩
            simp only [stepNTrace, hdir, List.cons.injEq] at htr
            exact htr.1
          · rintro ⟨hPs, hz_eq⟩
            refine ⟨hPs, ?_, ?_⟩
            · simp only [stepNTrace, hdir, hz_eq, hst1]
              cases L' <;> simp [stepNTrace]
            · simp only [stepN, hdir, hz_eq, hst1]
              cases L' <;> simp [stepN]
        rw [hfilt_eq, hstep_card, traceProb, traceProb, mul_one]
      · simp only [hr, ↓reduceIte] at hrep; exact (Option.some_ne_none _ hrep.symm).elim
    | inr st₁ =>
      rw [hst1] at hrep
      have hseen := stepState_seenSet ω n (M := M) st z hstr.nodup hstr.curr_not_mem
        hstr.curr_not_T hstr.path_disj_T hlt
      have hstr1 := stepState_structInv ω n st z hstr
      rw [hst1] at hseen hstr1
      have hst1_curr : st₁.2.2.2.1 = z := by
        rcases st with ⟨T, h, revPath, curr⟩
        simp only [stepState] at hst1
        cases hzn : zToNext ω n z with
        | none => rw [hzn] at hst1; dsimp only at hst1; nomatch hst1
        | some w =>
          rw [hzn] at hst1; dsimp only at hst1
          have hwz : w.1 = z := by
            simp only [zToNext] at hzn
            by_cases hz : z ∈ boxSites ω n
            · simp only [hz, ↓reduceDIte] at hzn
              have := Option.some.inj hzn; subst this; rfl
            · simp only [hz, ↓reduceDIte] at hzn; nomatch hzn
          by_cases h1 : w ∈ T
          · simp only [h1, ↓reduceIte] at hst1; nomatch hst1
          · simp only [h1, ↓reduceIte] at hst1
            by_cases h2 : w = curr
            · simp only [h2, ↓reduceIte] at hst1
              injection hst1 with heq; subst heq; exact h2.symm ▸ hwz
            · simp only [h2, ↓reduceIte] at hst1
              by_cases h3 : w ∈ revPath
              · simp only [h3, ↓reduceIte] at hst1; injection hst1 with heq; subst heq; exact hwz
              · simp only [h3, ↓reduceIte] at hst1; injection hst1 with heq; subst heq; exact hwz
      let P' : ((boxSites ω n × Fin M) → Fin d × Bool) → Prop := fun s => P s ∧ E (s pos)
      have hP' : ∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) st₁.1 st₁.2.1 st₁.2.2.1, s₁ p = s₂ p) →
          (P' s₁ ↔ P' s₂) := by
        intro s₁ s₂ hagree
        have h1 : P s₁ ↔ P s₂ := hP s₁ s₂ fun p hp =>
          hagree p (by rw [hseen]; exact Finset.mem_insert_of_mem hp)
        have h2 : s₁ pos = s₂ pos := hagree pos (by rw [hseen]; exact Finset.mem_insert_self _ _)
        simp only [P', h1, h2]
      have hfilt_eq : (Finset.univ.filter fun s : (boxSites ω n × Fin M) → Fin d × Bool =>
          P s ∧ (stepNTrace ω n (extStack ω n hd s) (L' + 1) (Sum.inr st)).1 = z :: rest ∧
          (stepN ω n (extStack ω n hd s) (L' + 1) (Sum.inr st)).isLeft) =
          (Finset.univ.filter fun s =>
          P' s ∧ (stepNTrace ω n (extStack ω n hd s) L' (Sum.inr st₁)).1 = rest ∧
          (stepN ω n (extStack ω n hd s) L' (Sum.inr st₁)).isLeft) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P', E]
        have hdir : extStack ω n hd s st.2.2.2 (st.2.1 st.2.2.2) = s pos := by
          simp [extStack, hlt, pos]
        constructor
        · rintro ⟨hPs, htr, hL⟩
          simp only [stepNTrace, hdir, List.cons.injEq] at htr
          rcases htr with ⟨hz_eq, hrest⟩
          rw [hz_eq, hst1] at hrest
          simp only [stepN, hdir, hz_eq, hst1] at hL
          exact ⟨⟨hPs, hz_eq⟩, hrest, hL⟩
        · rintro ⟨⟨hPs, hz_eq⟩, hrest, hL⟩
          refine ⟨hPs, ?_, ?_⟩
          · simp only [stepNTrace, hdir, hz_eq, hst1, hrest]
          · simp only [stepN, hdir, hz_eq, hst1, hL]
      rw [hfilt_eq]
      have hcard1 : (seenSet ω n (M := M) st₁.1 st₁.2.1 st₁.2.2.1).card + rest.length ≤ M := by
        rw [hseen, Finset.card_insert_of_notMem hnotmem]; simp at hcard; omega
      have hih := ih L' st₁ done hstr1.2 hrep (by simp at hlen; omega) hcard1 P' hP'
      simp only [P'] at hih
      rw [hih, hstep_card, hst1_curr, traceProb, mul_assoc]

-- Now define Walk 1 + Walk 2 from x and y and prove finite_wilson_bound
open scoped Classical in
theorem finite_wilson_bound (hd : 1 ≤ d)
    (x y : boxSites ω n) (ρ τ : Measure (ℕ → Vertex ℤ d))
    (hρ : pathLaw ω x.1 ρ) (hτ : pathLaw ω y.1 τ)
    (hne : (wiredArbs ω n).Nonempty) :
    (((wiredArbs ω n).filter fun f =>
      ∃ a b : ℕ, ∃ z : boxSites ω n,
        (arbStep ω n f)^[a] (some x) = some z ∧ (arbStep ω n f)^[b] (some y) = some z).card : ℝ) /
    ((wiredArbs ω n).card : ℝ) ≤ ((ρ.prod τ) (lateMeeting 0)).toReal := by
  let _ : IsProbabilityMeasure ρ := hρ.1
  let _ : IsProbabilityMeasure τ := hτ.1
  obtain ⟨f₀, hf₀⟩ := hne
  simp only [wiredArbs, Finset.mem_filter, Finset.mem_univ, true_and] at hf₀
  set k := Fintype.card (boxSites ω n)
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨x⟩
  set Q : (boxSites ω n → Fin d × Bool) → Prop := fun f =>
    ∃ a b : ℕ, ∃ z : boxSites ω n,
      (arbStep ω n f)^[a] (some x) = some z ∧ (arbStep ω n f)^[b] (some y) = some z
  set p_ust : ℝ := (((wiredArbs ω n).filter Q).card : ℝ) / ((wiredArbs ω n).card : ℝ)
  set p_meet : ℝ := ((ρ.prod τ) (lateMeeting 0)).toReal
  set r : ℝ := 1 - 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k
  have hr_nonneg : 0 ≤ r := by
    have hDge : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) := by
      have : 1 ≤ Fintype.card (Fin d × Bool) := by simp [Fintype.card_prod]; omega
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ (Fintype.card (Fin d × Bool) : ℝ) ^ k := one_le_pow₀ hDge
    have : 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hr_lt_one : r < 1 := by
    have hDpos : (0 : ℝ) < (Fintype.card (Fin d × Bool) : ℝ) ^ k := by
      have : 0 < Fintype.card (Fin d × Bool) := by simp [Fintype.card_prod]; omega
      positivity
    have : 0 < 1 / (Fintype.card (Fin d × Bool) : ℝ) ^ k := by positivity
    linarith
  -- For every q : ℕ, prove (1 - k * r^q) * p_ust ≤ p_meet + 2 * r^q
  have hq_bound : ∀ q : ℕ, (1 - (k : ℝ) * r ^ q) * p_ust ≤ p_meet + 2 * r ^ q := by
    intro q
    set L := q * k
    set M := max (k * L + 1) (2 * L + 1)
    have hM1 : k * L + 1 ≤ M := le_max_left _ _
    have hM2 : 2 * L + 1 ≤ M := le_max_right _ _
    let Ω := (boxSites ω n × Fin M) → Fin d × Bool
    have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      haveI : Nonempty (Fin d × Bool) := ⟨(⟨0, by omega⟩, true)⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    -- 1. Uniformity: card(Term ∧ Q) / |Ω| = (card(Term) / |Ω|) * p_ust
    have hunif := uniform_on_term ω n hd M Q
    have hcard_pos : (0 : ℝ) < ((wiredArbs ω n).card : ℝ) := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨f₀, by simp [wiredArbs, hf₀]⟩)
    have hterm_ge : (1 - (k : ℝ) * r ^ q) * (Fintype.card Ω : ℝ) ≤
        ((Finset.univ.filter fun s : Ω => Term ω n hd M s).card : ℝ) := by
      -- Since M ≥ k * L + 1, runAll_isNone_le with vs = univ.toList gives the bound directly
      let vs : List (boxSites ω n) := Finset.univ.toList
      have hvs_len : vs.length = k := Finset.length_toList _
      have hseen0 : (seenSet ω n (M := M) ∅ 0 []).card = 0 := by simp [seenSet]
      have hsub : (Finset.univ.filter fun s : Ω =>
          (runAll ω n (extStack ω n hd s) L vs ∅ 0).isSome) ⊆
          (Finset.univ.filter fun s : Ω => Term ω n hd M s) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        cases hrun : runAll ω n (extStack ω n hd s) L vs ∅ 0 with
        | none => rw [hrun] at hs; simp at hs
        | some pr =>
          rcases pr with ⟨T_f, h_f⟩
          have hcorr := runAll_some_correct ω n hd L s vs ∅ 0 T_f h_f
            (by simp) Relation.ReflTransGen.refl (by rw [hseen0, hvs_len]; omega) hrun
          refine ⟨h_f, fun u => height_lt_of_seen_card ω n T_f h_f [] hcorr.2.2.2.2 u,
            hcorr.2.2.1, fun u => hcorr.2.2.2.1 u (hcorr.2.1 u (Finset.mem_toList.mpr (Finset.mem_univ u)))⟩
      have hnone_le := runAll_isNone_le ω n hd hf₀ q vs ∅ 0
        (by rw [hseen0, hvs_len, zero_add]; exact le_trans (Nat.le_succ _) hM1) (fun _ => True) (fun _ _ _ => Iff.rfl)
      simp only [Finset.filter_true, Finset.card_univ, true_and, hvs_len] at hnone_le
      have hsplit : ((Finset.univ.filter fun s : Ω =>
          (runAll ω n (extStack ω n hd s) L vs ∅ 0).isSome).card : ℝ) +
          ((Finset.univ.filter fun s : Ω =>
          (runAll ω n (extStack ω n hd s) L vs ∅ 0).isNone).card : ℝ) = (Fintype.card Ω : ℝ) := by
        have hnat : (Finset.univ.filter fun s : Ω =>
            (runAll ω n (extStack ω n hd s) L vs ∅ 0).isSome).card +
            (Finset.univ.filter fun s : Ω =>
            (runAll ω n (extStack ω n hd s) L vs ∅ 0).isNone).card = Fintype.card Ω := by
          rw [← Finset.card_union_of_disjoint]
          · convert Finset.card_univ
            ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases runAll ω n (extStack ω n hd s) L vs ∅ 0 <;> simp
          · rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            cases hx : runAll ω n (extStack ω n hd s) L vs ∅ 0 <;> simp [hx] at h1 h2
        exact_mod_cast hnat
      have hle_t : ((Finset.univ.filter fun s : Ω =>
          (runAll ω n (extStack ω n hd s) L vs ∅ 0).isSome).card : ℝ) ≤
          ((Finset.univ.filter fun s : Ω => Term ω n hd M s).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub
      linarith
    -- 2. Define Walk 1 from x and Walk 2 from y
    let stx : WalkState ω n := (∅, 0, [], x)
    have hstrx : StructInv ω n stx :=
      ⟨List.nodup_nil, List.not_mem_nil, Finset.notMem_empty x, fun _ hm => (List.not_mem_nil hm).elim⟩
    have hseenx : (seenSet ω n (M := M) ∅ 0 []).card = 0 := by simp [seenSet]
    let Sfail1 := Finset.univ.filter fun s : Ω =>
      (stepN ω n (extStack ω n hd s) L (Sum.inr stx)).isRight
    let Sfail2 := Finset.univ.filter fun s : Ω =>
      ∃ T₁ h₁ hit₁, stepN ω n (extStack ω n hd s) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁) ∧
        y ∉ T₁ ∧ (stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).isRight
    let Shit := Finset.univ.filter fun s : Ω =>
      ∃ T₁ h₁ hit₁, stepN ω n (extStack ω n hd s) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁) ∧
        (y ∈ T₁ ∨ ∃ T₂ h₂, stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y)) = Sum.inl (T₂, h₂, true))
    -- 3. Inclusion: (Output ∧ Q) ⊆ Sfail1 ∪ Sfail2 ∪ Shit
    have hincl : (Finset.univ.filter fun s : Ω => ∃ f, Output ω n hd M s f ∧ Q f) ⊆
        (Sfail1 ∪ Sfail2) ∪ Shit := by
      intro s hs
      simp only [Finset.mem_union, Sfail1, Sfail2, Shit, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rcases hs with ⟨f, ⟨h_f, ⟨_, hpop_f, hnf_f⟩, rfl⟩, ⟨a, b, z, hax, hby⟩⟩
      cases h1 : stepN ω n (extStack ω n hd s) L (Sum.inr stx) with
      | inr _ => exact Or.inl (Or.inl rfl)
      | inl d1 =>
        rcases d1 with ⟨T₁, h₁, hit₁⟩
        by_cases hy1 : y ∈ T₁
        · exact Or.inr ⟨T₁, h₁, hit₁, rfl, Or.inl hy1⟩
        · cases h2 : stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y)) with
          | inr _ => exact Or.inl (Or.inr ⟨T₁, h₁, hit₁, rfl, hy1, by simp [h2]⟩)
          | inl d2 =>
            rcases d2 with ⟨T₂, h₂, hit₂⟩
            cases hit₂ with
            | true => exact Or.inr ⟨T₁, h₁, hit₁, rfl, Or.inr ⟨T₂, h₂, h2⟩⟩
            | false =>
              exfalso
              have hinv1 : WalkInv ω n (extStack ω n hd s) stx :=
                ⟨List.nodup_nil, List.not_mem_nil, Finset.notMem_empty x,
                  fun _ hm => (List.not_mem_nil hm).elim, fun _ hm => (Finset.notMem_empty _ hm).elim, trivial⟩
              have hw1 := stepN_walkInv ω n (extStack ω n hd s) L x stx hinv1 rfl
              rw [h1] at hw1
              have hhit1_false : hit₁ = false := by
                cases hit₁ with
                | false => rfl
                | true =>
                  obtain ⟨hrep1, _⟩ := stepNTrace_isLeft_replay ω n (extStack ω n hd s) L stx (T₁, h₁, true) h1
                  obtain ⟨_, _, hmem⟩ := replay_hit_last ω n hrep1 rfl
                  simp [stx] at hmem
              have hclosed1 : IsExitClosed ω n (fun u => extStack ω n hd s u (h₁ u)) T₁ := by
                have := hw1.2.2.2.2 hhit1_false
                simpa [stx] using this
              have hinv2 : WalkInv ω n (extStack ω n hd s) (T₁, h₁, [], y) :=
                ⟨List.nodup_nil, List.not_mem_nil, hy1,
                  fun _ hm => (List.not_mem_nil hm).elim, hw1.2.2.2.1, trivial⟩
              have hw2 := stepN_walkInv ω n (extStack ω n hd s) L y (T₁, h₁, [], y) hinv2 rfl
              rw [h2] at hw2
              have hclosed2 : IsExitClosed ω n (fun u => extStack ω n hd s u (h₂ u)) (T₂ \ T₁) :=
                hw2.2.2.2.2 rfl
              -- Confluence: h₁ ≤ h_f and h₂ ≤ h_f via ReflTransGen PopStep
              have hpop1_f : Relation.ReflTransGen (PopStep ω n (extStack ω n hd s)) h₁ h_f := by
                obtain ⟨h₃, h13, hf3⟩ := popStep_confluent ω n (extStack ω n hd s) hw1.2.2.1 hpop_f
                have eqf : h_f = h₃ := by
                  rcases Relation.ReflTransGen.cases_head hf3 with rfl | ⟨_, hst, _⟩
                  · rfl
                  · rcases hst with ⟨C, hC, _⟩; exact (not_isCycle_of_isWiredArb ω n hnf_f hC).elim
                exact eqf ▸ h13
              have hpop2_f : Relation.ReflTransGen (PopStep ω n (extStack ω n hd s)) h₂ h_f := by
                obtain ⟨h₃, h23, hf3⟩ := popStep_confluent ω n (extStack ω n hd s) (hw1.2.2.1.trans hw2.2.2.1) hpop_f
                have eqf : h_f = h₃ := by
                  rcases Relation.ReflTransGen.cases_head hf3 with rfl | ⟨_, hst, _⟩
                  · rfl
                  · rcases hst with ⟨C, hC, _⟩; exact (not_isCycle_of_isWiredArb ω n hnf_f hC).elim
                exact eqf ▸ h23
              -- h_f agrees with h₁ on T₁ and with h₂ on T₂
              have hf_eq1 : ∀ u ∈ T₁, h_f u = h₁ u := fun u hu => by
                obtain ⟨r1, hr1⟩ := hw1.2.2.2.1 u hu
                exact (popStep_preserves_reach_none ω n (extStack ω n hd s) hpop1_f r1 u hr1).1
              have hf_eq2 : ∀ u ∈ T₂, h_f u = h₂ u := fun u hu => by
                obtain ⟨r2, hr2⟩ := hw2.2.2.2.1 u hu
                exact (popStep_preserves_reach_none ω n (extStack ω n hd s) hpop2_f r2 u hr2).1
              have hclosed1_f : IsExitClosed ω n (fun u => extStack ω n hd s u (h_f u)) T₁ := by
                intro u hu; dsimp only; rw [hf_eq1 u hu]; exact hclosed1 u hu
              have hclosed2_f : IsExitClosed ω n (fun u => extStack ω n hd s u (h_f u)) (T₂ \ T₁) := by
                intro u hu; dsimp only; rw [hf_eq2 u (Finset.sdiff_subset hu)]; exact hclosed2 u hu
              have hxT1 : x ∈ T₁ := hw1.2.1
              have hyT2 : y ∈ T₂ \ T₁ := Finset.mem_sdiff.mpr ⟨hw2.2.1, hy1⟩
              rcases isExitClosed_iter ω n hclosed1_f hxT1 a with hnone | ⟨z1, hz1, hzx⟩
              · rw [hax] at hnone; nomatch hnone
              · rcases isExitClosed_iter ω n hclosed2_f hyT2 b with hnone | ⟨z2, hz2, hzy⟩
                · rw [hby] at hnone; nomatch hnone
                · rw [hax] at hzx; rw [hby] at hzy
                  have hz_eq1 : z = z1 := Option.some.inj hzx
                  have hz_eq2 : z = z2 := Option.some.inj hzy
                  rw [← hz_eq1] at hz1; rw [← hz_eq2] at hz2
                  exact (Finset.mem_sdiff.mp hz2).2 hz1
    -- 4. Bound Sfail1 and Sfail2
    have hcard_stx : (seenSet ω n (M := M) stx.1 stx.2.1 stx.2.2.1).card + L ≤ M := by
      change (seenSet ω n (M := M) ∅ 0 []).card + L ≤ M
      rw [hseenx, zero_add]
      omega
    have hfail1_le : (Sfail1.card : ℝ) ≤ r ^ q * (Fintype.card Ω : ℝ) := by
      have h := stepN_blocks_isRight ω n hd hf₀ q stx hstrx hcard_stx (fun _ => True) (fun _ _ _ => Iff.rfl)
      simp only [true_and, Finset.filter_true, Finset.card_univ] at h
      exact h
    have hfail2_le : (Sfail2.card : ℝ) ≤ r ^ q * (Fintype.card Ω : ℝ) := by
      -- Partition Sfail2 by outcome x1 = Sum.inl (T₁, h₁, hit₁) of walk 1
      let Sdone1 : Finset Ω := Finset.univ.filter fun s => (stepN ω n (extStack ω n hd s) L (Sum.inr stx)).isLeft
      let Dones1 := Sdone1.image fun s => stepN ω n (extStack ω n hd s) L (Sum.inr stx)
      let Ff (x1 : Sum (DoneState ω n) (WalkState ω n)) : Finset Ω :=
        Finset.univ.filter fun s =>
          stepN ω n (extStack ω n hd s) L (Sum.inr stx) = x1 ∧
          match x1 with
          | Sum.inl (T₁, h₁, _) => y ∉ T₁ ∧ (stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).isRight
          | Sum.inr _ => False
      let Fd (x1 : Sum (DoneState ω n) (WalkState ω n)) : Finset Ω :=
        Finset.univ.filter fun s => stepN ω n (extStack ω n hd s) L (Sum.inr stx) = x1
      have hpart : Sfail2 = Dones1.biUnion Ff := by
        ext s
        simp only [Sfail2, Dones1, Sdone1, Ff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨T₁, h₁, hit₁, h1, hy1, h2⟩
          exact ⟨Sum.inl (T₁, h₁, hit₁), ⟨s, h1 ▸ rfl, h1⟩, h1, hy1, h2⟩
        · rintro ⟨x1, _, h1, hrest⟩
          cases x1 with
          | inr _ => exact hrest.elim
          | inl d1 => rcases d1 with ⟨T₁, h₁, hit₁⟩; exact ⟨T₁, h₁, hit₁, h1, hrest.1, hrest.2⟩
      have hdisj : Set.PairwiseDisjoint (Dones1 : Set _) Ff := by
        intro a _ b _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro s h1 h2
        simp only [Ff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
      have hcard_f2 : (Sfail2.card : ℝ) = ∑ x1 ∈ Dones1, ((Ff x1).card : ℝ) := by
        rw [hpart, Finset.card_biUnion hdisj]; push_cast; rfl
      have hcard_d1 : (Sdone1.card : ℝ) = ∑ x1 ∈ Dones1, ((Fd x1).card : ℝ) := by
        have hp : Sdone1 = Dones1.biUnion Fd := by
          ext s; simp only [Sdone1, Dones1, Fd, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨_, ⟨s, h, rfl⟩, rfl⟩, fun ⟨_, ⟨s₀, h₀, rfl⟩, heq⟩ => heq.symm ▸ h₀⟩
        have hd1 : Set.PairwiseDisjoint (Dones1 : Set _) Fd := by
          intro a _ b _ hne; rw [Function.onFun, Finset.disjoint_left]; intro s h1 h2
          simp only [Fd, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.symm.trans h2)
        rw [hp, Finset.card_biUnion hd1]; push_cast; rfl
      have hle_d1 : (Sfail2.card : ℝ) ≤ r ^ q * (Sdone1.card : ℝ) := by
        rw [hcard_f2, hcard_d1, Finset.mul_sum]
        refine Finset.sum_le_sum fun x1 hx1 => ?_
        simp only [Dones1, Sdone1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
        obtain ⟨s₀, hL₀, rfl⟩ := hx1
        cases hval : stepN ω n (extStack ω n hd s₀) L (Sum.inr stx) with
        | inr _ => rw [hval] at hL₀; simp at hL₀
        | inl d1 =>
          rcases d1 with ⟨T₁, h₁, hit₁⟩
          by_cases hy1 : y ∈ T₁
          · have hemp : Ff (Sum.inl (T₁, h₁, hit₁)) = ∅ := by
              ext s; simp [Ff, hy1]
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg (pow_nonneg hr_nonneg q) (Nat.cast_nonneg _)
          · have hss := stepN_struct_and_seen ω n hd L stx hstrx hcard_stx s₀
            rw [hval] at hss
            let P₁ : Ω → Prop := fun s => stepN ω n (extStack ω n hd s) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁)
            have hP₁ : ∀ s₁ s₂, (∀ p ∈ seenSet ω n (M := M) T₁ h₁ [], s₁ p = s₂ p) → (P₁ s₁ ↔ P₁ s₂) := by
              intro s₁ s₂ hagree
              constructor
              · intro h1
                have hss1 := stepN_struct_and_seen ω n hd L stx hstrx hcard_stx s₁
                rw [h1] at hss1
                change stepN ω n (extStack ω n hd s₂) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁)
                rw [hss1.2.2.2 s₂ hagree]
              · intro h2
                have hss2 := stepN_struct_and_seen ω n hd L stx hstrx hcard_stx s₂
                rw [h2] at hss2
                change stepN ω n (extStack ω n hd s₁) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁)
                rw [hss2.2.2.2 s₁ (fun p hp => (hagree p hp).symm)]
            have hstr1 : StructInv ω n (T₁, h₁, [], y) :=
              ⟨List.nodup_nil, List.not_mem_nil, hy1, fun _ hm => (List.not_mem_nil hm).elim⟩
            have hcard1 : (seenSet ω n (M := M) T₁ h₁ []).card + L ≤ M := by
              have hle1 : (seenSet ω n (M := M) T₁ h₁ []).card ≤ (seenSet ω n (M := M) ∅ 0 []).card + L := hss.2.2.1
              rw [hseenx] at hle1; omega
            have hblk := stepN_blocks_isRight ω n hd hf₀ q (T₁, h₁, [], y) hstr1 hcard1 P₁ hP₁
            have hfeq : (Ff (Sum.inl (T₁, h₁, hit₁))).card =
                (Finset.univ.filter fun s : Ω =>
                  P₁ s ∧ (stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).isRight).card := by
              refine Finset.card_bij (fun s _ => s) ?_ (fun _ _ _ _ h => h) ?_
              · intro s hs
                simp only [Ff, Finset.mem_filter, Finset.mem_univ, true_and, P₁] at hs ⊢
                exact ⟨hs.1, hs.2.2⟩
              · intro s hs
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁] at hs
                exact ⟨s, by simp only [Ff, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hs.1, hy1, hs.2⟩, rfl⟩
            have hdeq : (Fd (Sum.inl (T₁, h₁, hit₁))).card = (Finset.univ.filter P₁).card := by
              refine Finset.card_bij (fun s _ => s) ?_ (fun _ _ _ _ h => h) ?_
              · intro s hs
                simp only [Fd, Finset.mem_filter, Finset.mem_univ, true_and, P₁] at hs ⊢
                exact hs
              · intro s hs
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁] at hs
                exact ⟨s, by simp only [Fd, Finset.mem_filter, Finset.mem_univ, true_and]; exact hs, rfl⟩
            rw [hfeq, hdeq]
            exact hblk
      have hsd_le : (Sdone1.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast (Finset.card_le_univ Sdone1)
      exact hle_d1.trans (mul_le_mul_of_nonneg_left hsd_le (pow_nonneg hr_nonneg q))
    -- 5. Bound Shit / |Ω| ≤ p_meet via disjoint cylinders inside lateMeeting 0
    have hhit_le : (Shit.card : ℝ) ≤ p_meet * (Fintype.card Ω : ℝ) := by
      -- Map each s ∈ Shit to its pair of traces (zs₁, zs₂)
      let getTraces (s : Ω) : List (Vertex ℤ d) × List (Vertex ℤ d) :=
        let r1 := stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)
        match r1.2 with
        | Sum.inl (T₁, h₁, _) =>
          if y ∈ T₁ then (r1.1, [])
          else (r1.1, (stepNTrace ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).1)
        | Sum.inr _ => ([], [])
      let Pairs := Shit.image getTraces
      have hShit_part : Shit = Pairs.biUnion fun pr => Shit.filter fun s => getTraces s = pr := by
        ext s; simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hs => ⟨getTraces s, ⟨s, hs, rfl⟩, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
      have hdisj_Shit : Set.PairwiseDisjoint (Pairs : Set _) fun pr => Shit.filter fun s => getTraces s = pr := by
        intro p₁ _ p₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      -- For each pr = (zs₁, zs₂) ∈ Pairs:
      -- (a) card(Shit.filter (getTraces = pr)) / |Ω| = ((ρ.prod τ) (cyl x.1 zs₁ ×ˢ cyl y.1 zs₂)).toReal
      -- (b) cyl x.1 zs₁ ×ˢ cyl y.1 zs₂ ⊆ lateMeeting 0
      -- (c) PairwiseDisjoint on Pairs of cyl x.1 pr.1 ×ˢ cyl y.1 pr.2
      have hpair_info : ∀ pr ∈ Pairs,
          ∃ T₁ h₁ hit₁,
            replay ω n stx pr.1 = some (T₁, h₁, hit₁) ∧ pr.1.length ≤ L ∧
            (y ∈ T₁ ∧ pr.2 = [] ∨
              (y ∉ T₁ ∧ ∃ T₂ h₂, replay ω n (T₁, h₁, [], y) pr.2 = some (T₂, h₂, true) ∧ pr.2.length ≤ L)) := by
        intro pr hpr
        simp only [Pairs, Finset.mem_image] at hpr
        obtain ⟨s, hs, rfl⟩ := hpr
        simp only [Shit, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rcases hs with ⟨T₁, h₁, hit₁, h1, hy1 | ⟨T₂, h₂, h2⟩⟩
        · obtain ⟨hrep1, hlen1⟩ := stepNTrace_isLeft_replay ω n (extStack ω n hd s) L stx (T₁, h₁, hit₁) h1
          have hgt : getTraces s = ((stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1, []) := by
            simp [getTraces, stepNTrace_snd, h1, hy1]
          rw [hgt]
          exact ⟨T₁, h₁, hit₁, hrep1, hlen1, Or.inl ⟨hy1, rfl⟩⟩
        · by_cases hy1 : y ∈ T₁
          · obtain ⟨hrep1, hlen1⟩ := stepNTrace_isLeft_replay ω n (extStack ω n hd s) L stx (T₁, h₁, hit₁) h1
            have hgt : getTraces s = ((stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1, []) := by
              simp [getTraces, stepNTrace_snd, h1, hy1]
            rw [hgt]
            exact ⟨T₁, h₁, hit₁, hrep1, hlen1, Or.inl ⟨hy1, rfl⟩⟩
          · obtain ⟨hrep1, hlen1⟩ := stepNTrace_isLeft_replay ω n (extStack ω n hd s) L stx (T₁, h₁, hit₁) h1
            obtain ⟨hrep2, hlen2⟩ := stepNTrace_isLeft_replay ω n (extStack ω n hd s) L (T₁, h₁, [], y) (T₂, h₂, true) h2
            have hgt : getTraces s = ((stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1,
                (stepNTrace ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).1) := by
              simp [getTraces, stepNTrace_snd, h1, hy1]
            rw [hgt]
            exact ⟨T₁, h₁, hit₁, hrep1, hlen1, Or.inr ⟨hy1, T₂, h₂, hrep2, hlen2⟩⟩
      have hpair_card : ∀ pr ∈ Pairs,
          ((Shit.filter fun s => getTraces s = pr).card : ℝ) ≤
            ((ρ.prod τ) (cyl x.1 pr.1 ×ˢ cyl y.1 pr.2)).toReal * (Fintype.card Ω : ℝ) := by
        intro pr hpr
        obtain ⟨T₁, h₁, hit₁, hrep1, hlen1, hcase⟩ := hpair_info pr hpr
        -- Compute (ρ.prod τ) (cyl x.1 pr.1 ×ˢ cyl y.1 pr.2)
        have hprod_meas : ((ρ.prod τ) (cyl x.1 pr.1 ×ˢ cyl y.1 pr.2)).toReal =
            traceProb ω x.1 pr.1 * traceProb ω y.1 pr.2 := by
          rw [Measure.prod_prod, ENNReal.toReal_mul]
          exact congrArg₂ (· * ·) (pathLaw_cyl ω hρ pr.1) (pathLaw_cyl ω hτ pr.2)
        rw [hprod_meas]
        rcases pr with ⟨zs₁, zs₂⟩
        rcases hcase with ⟨hy1, hpr2⟩ | ⟨hy1, T₂, h₂, hrep2, hlen2⟩
        · -- Case y ∈ T₁, zs₂ = []
          dsimp only at hrep1 hlen1 hpr2 ⊢
          subst hpr2
          rw [traceProb, mul_one]
          have hsub : Shit.filter (fun s => getTraces s = (zs₁, [])) ⊆
              Finset.univ.filter fun s : Ω =>
                True ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1 = zs₁ ∧
                (stepN ω n (extStack ω n hd s) L (Sum.inr stx)).isLeft := by
            intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Shit] at hs ⊢
            rcases hs with ⟨⟨T₁', h₁', hit₁', h1', _⟩, hgt⟩
            have h1_fst : (getTraces s).1 = (stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1 := by
              simp only [getTraces, stepNTrace_snd, h1']; split_ifs <;> rfl
            exact ⟨h1_fst.symm.trans (congrArg Prod.fst hgt), h1' ▸ rfl⟩
          have hcard_zs1 : (seenSet ω n (M := M) stx.1 stx.2.1 stx.2.2.1).card + zs₁.length ≤ M :=
            le_trans (Nat.add_le_add_left hlen1 _) hcard_stx
          have hcard1 := card_replay_eq ω n hd zs₁ L stx (T₁, h₁, hit₁) hstrx hrep1 hlen1
            hcard_zs1 (fun _ => True) (fun _ _ _ => Iff.rfl)
          simp only [Finset.filter_true, Finset.card_univ] at hcard1
          have hle : ((Shit.filter fun s => getTraces s = (zs₁, [])).card : ℝ) ≤
              ((Finset.univ.filter fun s : Ω =>
                True ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1 = zs₁ ∧
                (stepN ω n (extStack ω n hd s) L (Sum.inr stx)).isLeft).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have hcard1' : ((Finset.univ.filter fun s : Ω =>
                True ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1 = zs₁ ∧
                (stepN ω n (extStack ω n hd s) L (Sum.inr stx)).isLeft).card : ℝ) =
              traceProb ω x.1 zs₁ * (Fintype.card Ω : ℝ) :=
            (card_filter_eq_any _ _ (fun _ => Iff.rfl)).trans
              (hcard1.trans (by change (Fintype.card Ω : ℝ) * traceProb ω x.1 zs₁ = _; ring))
          linarith
        · -- Case y ∉ T₁
          dsimp only at hrep1 hlen1 hrep2 hlen2 ⊢
          let P₁ : Ω → Prop := fun s =>
            True ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1 = zs₁ ∧
            (stepN ω n (extStack ω n hd s) L (Sum.inr stx)).isLeft
          have hP₁_eq : ∀ s : Ω, P₁ s →
              stepN ω n (extStack ω n hd s) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁) := by
            intro s ⟨_, htr1, hL1⟩
            cases h1 : stepN ω n (extStack ω n hd s) L (Sum.inr stx) with
            | inr _ => rw [h1] at hL1; simp at hL1
            | inl d1 =>
              have hr1 := (stepNTrace_isLeft_replay ω n (extStack ω n hd s) L stx d1 h1).1
              rw [htr1, hrep1] at hr1
              exact congrArg Sum.inl (Option.some.inj hr1).symm
          -- Pick a witness s₀ ∈ Shit.filter (getTraces = (zs₁, zs₂)) to get seenSet bound for (T₁, h₁)
          by_cases hne_f : (Shit.filter fun s => getTraces s = (zs₁, zs₂)).Nonempty
          · obtain ⟨s₀, hs₀⟩ := hne_f
            simp only [Finset.mem_filter, Shit, Finset.mem_univ, true_and] at hs₀
            have hP₁_s0 : P₁ s₀ := by
              rcases hs₀ with ⟨⟨T₁', h₁', hit₁', h1', _⟩, hgt⟩
              have h1_fst : (getTraces s₀).1 = (stepNTrace ω n (extStack ω n hd s₀) L (Sum.inr stx)).1 := by
                simp only [getTraces, stepNTrace_snd, h1']; split_ifs <;> rfl
              exact ⟨trivial, h1_fst.symm.trans (congrArg Prod.fst hgt), h1' ▸ rfl⟩
            have h1_s0 : stepN ω n (extStack ω n hd s₀) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁) :=
              hP₁_eq s₀ hP₁_s0
            have hss0 := stepN_struct_and_seen ω n hd L stx hstrx hcard_stx s₀
            rw [h1_s0] at hss0
            have hP₁_dep : ∀ s₁ s₂ : Ω,
                (∀ p ∈ seenSet ω n (M := M) T₁ h₁ [], s₁ p = s₂ p) → (P₁ s₁ ↔ P₁ s₂) := by
              have htr_dep : ∀ (m : ℕ) (st : WalkState ω n) (done : DoneState ω n) (s₁ s₂ : Ω),
                  StructInv ω n st →
                  (seenSet ω n (M := M) st.1 st.2.1 st.2.2.1).card + m ≤ M →
                  stepN ω n (extStack ω n hd s₁) m (Sum.inr st) = Sum.inl done →
                  (∀ p ∈ seenSet ω n (M := M) done.1 done.2.1 [], s₁ p = s₂ p) →
                  stepNTrace ω n (extStack ω n hd s₂) m (Sum.inr st) =
                    stepNTrace ω n (extStack ω n hd s₁) m (Sum.inr st) := by
                intro m
                induction m with
                | zero => intro _ _ _ _ _ _ h1 _; simp [stepN] at h1
                | succ m ihm =>
                  intro st done s₁ s₂ hstr hcm h1 hagree
                  have hlt : st.2.1 st.2.2.2 < M :=
                    height_lt_of_seen_card ω n st.1 st.2.1 st.2.2.1 (by omega) st.2.2.2
                  let pos : boxSites ω n × Fin M := (st.2.2.2, ⟨st.2.1 st.2.2.2, hlt⟩)
                  have hnotmem := pos_not_mem_seenSet ω n hstr.curr_not_T hstr.curr_not_mem hlt
                  set z := step ω st.2.2.2.1 (move st.2.2.2.1 (extStack ω n hd s₁ st.2.2.2 (st.2.1 st.2.2.2)))
                  have hseen := stepState_seenSet ω n (M := M) st z hstr.nodup hstr.curr_not_mem
                    hstr.curr_not_T hstr.path_disj_T hlt
                  have hstr1 := stepState_structInv ω n st z hstr
                  cases hst1 : stepState ω n st z with
                  | inl d' =>
                    rw [hst1] at hseen
                    have hstep1 : stepN ω n (extStack ω n hd s₁) (m + 1) (Sum.inr st) = Sum.inl d' := by
                      change stepN ω n (extStack ω n hd s₁) m (stepState ω n st z) = _
                      rw [hst1]; cases m <;> simp [stepN]
                    have hd' : d' = done := Sum.inl.inj (hstep1.symm.trans h1)
                    subst hd'
                    have hpos_eq : s₁ pos = s₂ pos := hagree pos (by rw [hseen]; exact Finset.mem_insert_self _ _)
                    have hdir_eq : extStack ω n hd s₂ st.2.2.2 (st.2.1 st.2.2.2) =
                        extStack ω n hd s₁ st.2.2.2 (st.2.1 st.2.2.2) := by
                      simp [extStack, hlt, pos, hpos_eq]
                    simp only [stepNTrace, hdir_eq]
                    change (z :: (stepNTrace ω n (extStack ω n hd s₂) m (stepState ω n st z)).1,
                      (stepNTrace ω n (extStack ω n hd s₂) m (stepState ω n st z)).2) =
                      (z :: (stepNTrace ω n (extStack ω n hd s₁) m (stepState ω n st z)).1,
                      (stepNTrace ω n (extStack ω n hd s₁) m (stepState ω n st z)).2)
                    rw [hst1]; cases m <;> simp [stepNTrace]
                  | inr st' =>
                    rw [hst1] at hseen hstr1
                    have hcard' : (seenSet ω n (M := M) st'.1 st'.2.1 st'.2.2.1).card + m ≤ M := by
                      rw [hseen, Finset.card_insert_of_notMem hnotmem]; omega
                    have h1' : stepN ω n (extStack ω n hd s₁) m (Sum.inr st') = Sum.inl done := by
                      change stepN ω n (extStack ω n hd s₁) m (stepState ω n st z) = Sum.inl done at h1
                      rwa [hst1] at h1
                    have hss' := stepN_struct_and_seen ω n hd m st' hstr1.2 hcard' s₁
                    rw [h1'] at hss'
                    have hpos_in : pos ∈ seenSet ω n (M := M) done.1 done.2.1 [] :=
                      hss'.2.1 (by rw [hseen]; exact Finset.mem_insert_self _ _)
                    have hdir_eq : extStack ω n hd s₂ st.2.2.2 (st.2.1 st.2.2.2) =
                        extStack ω n hd s₁ st.2.2.2 (st.2.1 st.2.2.2) := by
                      simp [extStack, hlt, pos, hagree pos hpos_in]
                    simp only [stepNTrace, hdir_eq]
                    change (z :: (stepNTrace ω n (extStack ω n hd s₂) m (stepState ω n st z)).1,
                      (stepNTrace ω n (extStack ω n hd s₂) m (stepState ω n st z)).2) =
                      (z :: (stepNTrace ω n (extStack ω n hd s₁) m (stepState ω n st z)).1,
                      (stepNTrace ω n (extStack ω n hd s₁) m (stepState ω n st z)).2)
                    rw [hst1, ihm st' done s₁ s₂ hstr1.2 hcard' h1' hagree]
              intro s₁ s₂ hagree
              constructor
              · intro hp1
                have h1 := hP₁_eq s₁ hp1
                have htr := htr_dep L stx (T₁, h₁, hit₁) s₁ s₂ hstrx hcard_stx h1 hagree
                refine ⟨trivial, ?_, ?_⟩
                · rw [htr]; exact hp1.2.1
                · rw [← stepNTrace_snd, htr, stepNTrace_snd, h1]; rfl
              · intro hp2
                have h2 := hP₁_eq s₂ hp2
                have htr := htr_dep L stx (T₁, h₁, hit₁) s₂ s₁ hstrx hcard_stx h2
                  (fun p hp => (hagree p hp).symm)
                refine ⟨trivial, ?_, ?_⟩
                · rw [htr]; exact hp2.2.1
                · rw [← stepNTrace_snd, htr, stepNTrace_snd, h2]; rfl
            have hstr_y : StructInv ω n (T₁, h₁, [], y) :=
              ⟨List.nodup_nil, List.not_mem_nil, hy1, fun _ hm => (List.not_mem_nil hm).elim⟩
            have hcard_zs1 : (seenSet ω n (M := M) stx.1 stx.2.1 stx.2.2.1).card + zs₁.length ≤ M :=
              le_trans (Nat.add_le_add_left hlen1 _) hcard_stx
            have hcard1 := card_replay_eq ω n hd zs₁ L stx (T₁, h₁, hit₁) hstrx hrep1 hlen1
              hcard_zs1 (fun _ => True) (fun _ _ _ => Iff.rfl)
            simp only [Finset.filter_true, Finset.card_univ] at hcard1
            have hcard2_le : (seenSet ω n (M := M) T₁ h₁ []).card + zs₂.length ≤ M := by
              have hle1 : (seenSet ω n (M := M) T₁ h₁ []).card ≤ (seenSet ω n (M := M) ∅ 0 []).card + L := hss0.2.2.1
              rw [hseenx] at hle1; omega
            have hcard2 := card_replay_eq ω n hd zs₂ L (T₁, h₁, [], y) (T₂, h₂, true)
              hstr_y hrep2 hlen2 hcard2_le P₁ hP₁_dep
            have hsub : Shit.filter (fun s => getTraces s = (zs₁, zs₂)) ⊆
                Finset.univ.filter fun s : Ω =>
                  P₁ s ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).1 = zs₂ ∧
                  (stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).isLeft := by
              intro s hs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Shit] at hs ⊢
              rcases hs with ⟨⟨T₁', h₁', hit₁', h1', hy_case⟩, hgt⟩
              have h1_fst : (getTraces s).1 = (stepNTrace ω n (extStack ω n hd s) L (Sum.inr stx)).1 := by
                simp only [getTraces, stepNTrace_snd, h1']; split_ifs <;> rfl
              have hp1 : P₁ s := ⟨trivial, h1_fst.symm.trans (congrArg Prod.fst hgt), h1' ▸ rfl⟩
              have h1_eq : stepN ω n (extStack ω n hd s) L (Sum.inr stx) = Sum.inl (T₁, h₁, hit₁) :=
                hP₁_eq s hp1
              have hT1_eq : T₁' = T₁ ∧ h₁' = h₁ := by
                have := Sum.inl.inj (h1'.symm.trans h1_eq)
                exact ⟨congrArg Prod.fst this, congrArg (fun p => p.2.1) this⟩
              rcases hT1_eq with ⟨hT1_e, hh1_e⟩
              subst T₁'; subst h₁'
              have h2_snd : (getTraces s).2 = (stepNTrace ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).1 := by
                simp only [getTraces, stepNTrace_snd, h1', hy1, ↓reduceIte]
              refine ⟨hp1, h2_snd.symm.trans (congrArg Prod.snd hgt), ?_⟩
              rcases hy_case with hy_in | ⟨_, _, h2'⟩
              · exact (hy1 hy_in).elim
              · rw [h2']; rfl
            have hle : ((Shit.filter fun s => getTraces s = (zs₁, zs₂)).card : ℝ) ≤
                ((Finset.univ.filter fun s : Ω =>
                  P₁ s ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).1 = zs₂ ∧
                  (stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).isLeft).card : ℝ) := by
              refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun s => s) ?_ (fun _ _ _ _ h => h))
              intro s hs
              exact hsub hs
            have hcard2' : ((Finset.univ.filter fun s : Ω =>
                  P₁ s ∧ (stepNTrace ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).1 = zs₂ ∧
                  (stepN ω n (extStack ω n hd s) L (Sum.inr (T₁, h₁, [], y))).isLeft).card : ℝ) =
                traceProb ω x.1 zs₁ * traceProb ω y.1 zs₂ * (Fintype.card Ω : ℝ) :=
              (card_filter_eq_any _ _ (fun _ => Iff.rfl)).trans <|
              hcard2.trans <|
              (congrArg (· * _) ((card_filter_eq_any _ _ (fun _ => Iff.rfl)).trans hcard1)).trans <| by
                change (Fintype.card Ω : ℝ) * traceProb ω x.1 zs₁ * traceProb ω y.1 zs₂ = _
                ring
            rw [hcard2'] at hle
            exact hle
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_f
            rw [hne_f, Finset.card_empty, Nat.cast_zero]
            have hnn : 0 ≤ ((ρ.prod τ) (cyl x.1 zs₁ ×ˢ cyl y.1 zs₂)).toReal := ENNReal.toReal_nonneg
            rw [hprod_meas] at hnn
            exact mul_nonneg hnn hΩpos.le
      -- Now sum hpair_card over pr ∈ Pairs, using pairwise disjointness inside lateMeeting 0
      have hdisj_cyl : Set.PairwiseDisjoint (Pairs : Set (List (Vertex ℤ d) × List (Vertex ℤ d)))
          fun pr => cyl x.1 pr.1 ×ˢ cyl y.1 pr.2 := by
        intro p₁ hp₁ p₂ hp₂ hne
        obtain ⟨T₁, h₁, hit₁, hrep1, _, hc1⟩ := hpair_info p₁ hp₁
        obtain ⟨T₁', h₁', hit₁', hrep1', _, hc2⟩ := hpair_info p₂ hp₂
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨w1, w2⟩ ⟨hw11, hw12⟩ ⟨hw21, hw22⟩
        apply hne
        have hp1_eq : p₁.1 = p₂.1 := by
          by_contra hne1
          have hnp1 : ¬ (p₁.1 <+: p₂.1) := fun hp => hne1 (replay_prefix_eq ω n hrep1 hrep1' hp)
          have hnp2 : ¬ (p₂.1 <+: p₁.1) := fun hp => hne1 (replay_prefix_eq ω n hrep1' hrep1 hp).symm
          exact Set.disjoint_left.mp (cyl_disjoint_of_not_prefix hnp1 hnp2) hw11 hw21
        have hT_eq : T₁ = T₁' ∧ h₁ = h₁' := by
          rw [hp1_eq, hrep1'] at hrep1
          have := Option.some.inj hrep1
          exact ⟨(congrArg Prod.fst this).symm, (congrArg (fun p => p.2.1) this).symm⟩
        rcases hT_eq with ⟨rfl, rfl⟩
        have hp2_eq : p₁.2 = p₂.2 := by
          rcases hc1 with ⟨hy1, hp12⟩ | ⟨hy1, _, _, hrep2, _⟩
          · rcases hc2 with ⟨_, hp22⟩ | ⟨hy1', _⟩
            · exact hp12.trans hp22.symm
            · exact (hy1' hy1).elim
          · rcases hc2 with ⟨hy1', _⟩ | ⟨_, _, _, hrep2', _⟩
            · exact (hy1 hy1').elim
            · by_contra hne2
              have hnp1 : ¬ (p₁.2 <+: p₂.2) := fun hp => hne2 (replay_prefix_eq ω n hrep2 hrep2' hp)
              have hnp2 : ¬ (p₂.2 <+: p₁.2) := fun hp => hne2 (replay_prefix_eq ω n hrep2' hrep2 hp).symm
              exact Set.disjoint_left.mp (cyl_disjoint_of_not_prefix hnp1 hnp2) hw12 hw22
        exact Prod.ext hp1_eq hp2_eq
      have hsub_meet : (⋃ pr ∈ Pairs, cyl x.1 pr.1 ×ˢ cyl y.1 pr.2) ⊆ lateMeeting 0 := by
        intro ⟨w1, w2⟩ hw
        simp only [Set.mem_iUnion] at hw
        obtain ⟨pr, hpr, hw1, hw2⟩ := hw
        obtain ⟨T₁, h₁, hit₁, hrep1, _, hcase⟩ := hpair_info pr hpr
        have hmem_T1_in_w1 : ∀ v ∈ T₁, ∃ i : ℕ, w1 i = v.1 := by
          intro v hv
          have hv_diff : v ∈ T₁ \ ∅ := by simpa using hv
          rcases replay_mem_new_T ω n hrep1 v hv_diff with hnil | hmem
          · simp [stx] at hnil
          · simp only [stx, List.mem_cons] at hmem
            rcases hmem with h0 | hzs
            · exact ⟨0, hw1.1.trans h0.symm⟩
            · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hzs
              exact ⟨i + 1, (hw1.2 ⟨i, hi⟩).trans heq⟩
        rcases hcase with ⟨hy1, _⟩ | ⟨_, T₂, h₂, hrep2, _⟩
        · obtain ⟨i, hi⟩ := hmem_T1_in_w1 y hy1
          exact ⟨i, 0, Nat.zero_le _, Nat.zero_le _, hi.trans hw2.1.symm⟩
        · obtain ⟨z, hz_mem, hz_T1⟩ := replay_hit_last ω n hrep2 rfl
          simp only [Finset.mem_image] at hz_T1
          obtain ⟨v, hvT1, rfl⟩ := hz_T1
          obtain ⟨i, hi⟩ := hmem_T1_in_w1 v hvT1
          obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hz_mem
          exact ⟨i, j + 1, Nat.zero_le _, Nat.zero_le _, hi.trans (hw2.2 ⟨j, hj⟩ |>.trans heq).symm⟩
      have hsum_meas : (∑ pr ∈ Pairs, ((ρ.prod τ) (cyl x.1 pr.1 ×ˢ cyl y.1 pr.2)).toReal) ≤ p_meet := by
        rw [← ENNReal.toReal_sum (fun pr _ => measure_ne_top (ρ.prod τ) _)]
        rw [← measure_biUnion_finset hdisj_cyl (fun pr _ => (cyl_measurable x.1 pr.1).prod (cyl_measurable y.1 pr.2))]
        exact ENNReal.toReal_mono (measure_ne_top (ρ.prod τ) _) (measure_mono hsub_meet)
      calc (Shit.card : ℝ)
          = ((∑ pr ∈ Pairs, (Shit.filter fun s => getTraces s = pr).card : ℕ) : ℝ) :=
              congrArg Nat.cast ((congrArg Finset.card hShit_part).trans (Finset.card_biUnion hdisj_Shit))
        _ = ∑ pr ∈ Pairs, ((Shit.filter fun s => getTraces s = pr).card : ℝ) :=
              Nat.cast_sum _ _
        _ ≤ ∑ pr ∈ Pairs, ((ρ.prod τ) (cyl x.1 pr.1 ×ˢ cyl y.1 pr.2)).toReal * (Fintype.card Ω : ℝ) :=
              Finset.sum_le_sum hpair_card
        _ = (∑ pr ∈ Pairs, ((ρ.prod τ) (cyl x.1 pr.1 ×ˢ cyl y.1 pr.2)).toReal) * (Fintype.card Ω : ℝ) := by
              rw [Finset.sum_mul]
        _ ≤ p_meet * (Fintype.card Ω : ℝ) :=
              mul_le_mul_of_nonneg_right hsum_meas hΩpos.le
    -- 6. Put everything together!
    have hincl_card : ((Finset.univ.filter fun s : Ω => ∃ f, Output ω n hd M s f ∧ Q f).card : ℝ) ≤
        (Sfail1.card : ℝ) + (Sfail2.card : ℝ) + (Shit.card : ℝ) := by
      have h1 : (Finset.univ.filter fun s : Ω => ∃ f, Output ω n hd M s f ∧ Q f).card ≤
          Sfail1.card + Sfail2.card + Shit.card :=
        (Finset.card_le_card hincl).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have h2 : ((Finset.univ.filter fun s : Ω => ∃ f, Output ω n hd M s f ∧ Q f).card : ℝ) ≤
          ((Sfail1.card + Sfail2.card + Shit.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
      simpa only [Nat.cast_add] using h2
    have hp_ust_nonneg : 0 ≤ p_ust := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((Finset.univ.filter fun s : Ω => Term ω n hd M s).card : ℝ) * p_ust =
        ((Finset.univ.filter fun s : Ω => ∃ f, Output ω n hd M s f ∧ Q f).card : ℝ) := by
      simp only [p_ust]
      have hunif' : ((Finset.univ.filter fun s : Ω => ∃ f, Output ω n hd M s f ∧ Q f).card : ℝ) *
          ((wiredArbs ω n).card : ℝ) =
          ((Finset.univ.filter fun s : Ω => Term ω n hd M s).card : ℝ) *
          (((wiredArbs ω n).filter Q).card : ℝ) :=
        (congrArg (· * _) (card_filter_eq_any _ _ (fun _ => Iff.rfl))).trans <|
        hunif.trans <|
        congrArg (· * _) (card_filter_eq_any _ _ (fun _ => Iff.rfl))
      rw [← mul_div_assoc, ← hunif', mul_div_cancel_right₀ _ hcard_pos.ne']
    have hcomb : (1 - (k : ℝ) * r ^ q) * (Fintype.card Ω : ℝ) * p_ust ≤
        (p_meet + 2 * r ^ q) * (Fintype.card Ω : ℝ) := by
      calc (1 - (k : ℝ) * r ^ q) * (Fintype.card Ω : ℝ) * p_ust
          ≤ ((Finset.univ.filter fun s : Ω => Term ω n hd M s).card : ℝ) * p_ust :=
            mul_le_mul_of_nonneg_right hterm_ge hp_ust_nonneg
        _ = ((Finset.univ.filter fun s : Ω => ∃ f, Output ω n hd M s f ∧ Q f).card : ℝ) := hmul
        _ ≤ (Sfail1.card : ℝ) + (Sfail2.card : ℝ) + (Shit.card : ℝ) := hincl_card
        _ ≤ r ^ q * (Fintype.card Ω : ℝ) + r ^ q * (Fintype.card Ω : ℝ) +
            p_meet * (Fintype.card Ω : ℝ) := by linarith
        _ = (p_meet + 2 * r ^ q) * (Fintype.card Ω : ℝ) := by ring
    exact le_of_mul_le_mul_right (by linarith) hΩpos
  -- Take limit as q → ∞
  have hr_tend : Tendsto (fun q : ℕ => r ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  have hlhs : Tendsto (fun q : ℕ => (1 - (k : ℝ) * r ^ q) * p_ust) atTop (𝓝 p_ust) := by
    have h1 : Tendsto (fun q : ℕ => (1 - (k : ℝ) * r ^ q) * p_ust) atTop (𝓝 ((1 - (k : ℝ) * 0) * p_ust)) :=
      (tendsto_const_nhds.sub (hr_tend.const_mul (k : ℝ))).mul_const p_ust
    simpa using h1
  have hrhs : Tendsto (fun q : ℕ => p_meet + 2 * r ^ q) atTop (𝓝 p_meet) := by
    have h1 : Tendsto (fun q : ℕ => p_meet + 2 * r ^ q) atTop (𝓝 (p_meet + 2 * 0)) :=
      tendsto_const_nhds.add (hr_tend.const_mul 2)
    simpa using h1
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hq_bound)

end TraceAndPairBound

-- ============================================================
-- Part 4: Weak Limit to PairBound (H3_proof)
-- ============================================================

section LimitPairBound

lemma mem_box_iff {d n : ℕ} {x : Vertex ℤ d} :
    x ∈ box d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

lemma box_mono {d : ℕ} {m n : ℕ} (h : m ≤ n) : box d m ⊆ box d n := by
  intro x hx
  rw [mem_box_iff] at hx ⊢
  intro i
  have := hx i
  omega

lemma exists_box_mem {d : ℕ} (x : Vertex ℤ d) : ∃ n : ℕ, x ∈ box d n := by
  refine ⟨(Finset.univ.sup fun i : Fin d => (x i).natAbs), ?_⟩
  rw [mem_box_iff]
  intro i
  have hi : (x i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (x j).natAbs) :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  omega

lemma cylinder_measurable {d : ℕ} (E : Finset (Edge ℤ d)) (c : Edge ℤ d → Bool) :
    MeasurableSet {ω' : Configuration d | ∀ e ∈ E, ω' e = c e} := by
  have heq : {ω' : Configuration d | ∀ e ∈ E, ω' e = c e} =
      ⋂ e ∈ E, {ω' : Configuration d | ω' e = c e} := by
    ext ω'; simp
  rw [heq]
  exact Finset.measurableSet_biInter E fun e _ => by
    change MeasurableSet ((fun ω' : Configuration d => ω' e) ⁻¹' ({c e} : Set Bool))
    exact (measurable_pi_apply e) (measurableSet_singleton (c e))

lemma pred_limit_of_depends_on {d : ℕ} {ω : Configuration d} {σ : Measure (Configuration d)}
    (hlim : IsWiredUSFLimit ω σ) (E : Finset (Edge ℤ d)) (P : Configuration d → Prop)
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

lemma arbStep_eq_some_or_exit {d : ℕ} {ω : Configuration d} {n : ℕ}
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

lemma adj_exists_dir {d : ℕ} {ω : Configuration d} {x y : Vertex ℤ d}
    (h : (traceForest ω).Adj x y) : ∃ dir : Fin d × Bool, move x dir = y := by
  rcases h with ⟨_, ⟨i, _, rfl⟩ | ⟨i, _, hxy⟩⟩
  · exact ⟨(i, true), by simp [move]⟩
  · exact ⟨(i, false), by simp [move, hxy]⟩

def exitDist {d : ℕ} (ω : Configuration d) (n : ℕ) : ℕ → boxSites ω n → Prop
  | 0, u => ∃ dir : Fin d × Bool, infiniteSite (traceForest ω) (move u.1 dir) ∧
      move u.1 dir ∉ box d n
  | m + 1, u => ∃ dir : Fin d × Bool, ∃ h : move u.1 dir ∈ boxSites ω n,
      exitDist ω n m ⟨move u.1 dir, h⟩

lemma exists_exitDist_of_walk {d : ℕ} {ω : Configuration d} {n : ℕ}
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

lemma wiredArbs_nonempty {d : ℕ} (ω : Configuration d) (n : ℕ) :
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

noncomputable def boxEdges (d R : ℕ) : Finset (Edge ℤ d) :=
  ((box d R) ×ˢ Finset.univ).filter fun e => e.1 + Pi.single e.2 1 ∈ box d R

lemma dirEdge_endpoints {d : ℕ} (w : Vertex ℤ d) (dir : Fin d × Bool) (e : Edge ℤ d)
    (h : dirEdge w dir = e) :
    (w = e.1 ∧ move w dir = e.1 + Pi.single e.2 1) ∨
    (w = e.1 + Pi.single e.2 1 ∧ move w dir = e.1) := by
  rcases dir with ⟨i, b⟩
  cases b
  · right
    simp only [dirEdge, move, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [← h]
    exact ⟨(sub_add_cancel w (Pi.single i 1)).symm, rfl⟩
  · left
    simp only [dirEdge, move, ↓reduceIte] at h ⊢
    rw [← h]
    exact ⟨rfl, rfl⟩

lemma arbStep_meet_trans {d : ℕ} {ω : Configuration d} {n : ℕ}
    {f : boxSites ω n → Fin d × Bool} {u v w : boxSites ω n}
    (h1 : ∃ a b : ℕ, ∃ z : boxSites ω n,
      (arbStep ω n f)^[a] (some u) = some z ∧ (arbStep ω n f)^[b] (some v) = some z)
    (h2 : ∃ a b : ℕ, ∃ z : boxSites ω n,
      (arbStep ω n f)^[a] (some v) = some z ∧ (arbStep ω n f)^[b] (some w) = some z) :
    ∃ a b : ℕ, ∃ z : boxSites ω n,
      (arbStep ω n f)^[a] (some u) = some z ∧ (arbStep ω n f)^[b] (some w) = some z := by
  obtain ⟨a₁, b₁, z₁, hu1, hv1⟩ := h1
  obtain ⟨a₂, b₂, z₂, hv2, hw2⟩ := h2
  by_cases hle : b₁ ≤ a₂
  · refine ⟨a₂ - b₁ + a₁, b₂, z₂, ?_, hw2⟩
    rw [Function.iterate_add_apply, hu1, ← hv1, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hv2]
  · have hle' : a₂ ≤ b₁ := by omega
    refine ⟨a₁, b₁ - a₂ + b₂, z₁, hu1, ?_⟩
    rw [Function.iterate_add_apply, hw2, ← hv2, ← Function.iterate_add_apply, Nat.sub_add_cancel hle', hv1]

lemma arbConfig_reach_in_box_implies_meet {d : ℕ} {ω : Configuration d} {R n : ℕ} (hRn : R ≤ n)
    {f : boxSites ω n → Fin d × Bool} (hf : IsWiredArb ω n f)
    {u v : Vertex ℤ d} (hu : u ∈ boxSites ω n)
    (hreach : (edgeGraph fun e => e ∈ boxEdges d R ∧ arbConfig ω n f e = true).Reachable u v) :
    ∃ hv : v ∈ boxSites ω n,
      ∃ a b : ℕ, ∃ z : boxSites ω n,
        (arbStep ω n f)^[a] (some ⟨u, hu⟩) = some z ∧
        (arbStep ω n f)^[b] (some ⟨v, hv⟩) = some z := by
  obtain ⟨p⟩ := hreach
  revert hu
  induction p with
  | nil => intro hu; exact ⟨hu, 0, 0, ⟨_, hu⟩, rfl, rfl⟩
  | @cons a b c hab q ih =>
    intro hu
    have ha_inf : infiniteSite (traceForest ω) a := by
      simp only [boxSites, Finset.mem_filter] at hu; exact hu.2
    -- Extract edge e ∈ boxEdges d R with arbConfig ω n f e = true connecting a and b
    have hedge : ∃ e ∈ boxEdges d R, arbConfig ω n f e = true ∧
        ((a = e.1 ∧ b = e.1 + Pi.single e.2 1) ∨ (b = e.1 ∧ a = e.1 + Pi.single e.2 1)) := by
      rcases hab with ⟨_, ⟨i, ⟨heR, hopen⟩, rfl⟩ | ⟨i, ⟨heR, hopen⟩, rfl⟩⟩
      · exact ⟨(a, i), heR, hopen, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(b, i), heR, hopen, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨e, heR, hopen, hend⟩ := hedge
    have he_inf : infiniteSite (traceForest ω) e.1 ∨
        infiniteSite (traceForest ω) (e.1 + Pi.single e.2 1) := by
      rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl ha_inf
      · exact Or.inr ha_inf
    have he_mem : e ∈ arbEdges f := by
      simp only [arbConfig, he_inf, ↓reduceIte] at hopen
      by_contra hnot
      simp [hnot] at hopen
    simp only [arbEdges, Finset.mem_image, Finset.mem_univ, true_and] at he_mem
    obtain ⟨w, hw_eq⟩ := he_mem
    have hwend := dirEdge_endpoints w.1 (f w) e hw_eq
    have he1_box : e.1 ∈ box d n := by
      simp only [boxEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at heR
      exact box_mono hRn heR.1
    have he2_box : e.1 + Pi.single e.2 1 ∈ box d n := by
      simp only [boxEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at heR
      exact box_mono hRn heR.2
    have hw_inf_move : infiniteSite (traceForest ω) (move w.1 (f w)) :=
      arbStep_eq_some_or_exit hf w
    have hw_inf : infiniteSite (traceForest ω) w.1 := by
      have := w.2; simp only [boxSites, Finset.mem_filter] at this; exact this.2
    have hstep_ab : ∃ hb : b ∈ boxSites ω n,
        ∃ k₁ k₂ : ℕ, ∃ z : boxSites ω n,
          (arbStep ω n f)^[k₁] (some ⟨a, hu⟩) = some z ∧
          (arbStep ω n f)^[k₂] (some ⟨b, hb⟩) = some z := by
      rcases hend with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩ <;> rcases hwend with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
      · -- w.1 = a, move w.1 (f w) = b
        have hbS : b ∈ boxSites ω n := by
          simp only [boxSites, Finset.mem_filter]
          exact ⟨hb_eq ▸ he2_box, hb_eq ▸ hw2 ▸ hw_inf_move⟩
        have hwa : w = ⟨a, hu⟩ := Subtype.ext (hw1.trans ha_eq.symm)
        have hstep : arbStep ω n f (some ⟨a, hu⟩) = some ⟨b, hbS⟩ := by
          rw [← hwa]; simp only [arbStep]
          have hm : move w.1 (f w) = b := hw2.trans hb_eq.symm
          simp [hm, hbS]
        exact ⟨hbS, 1, 0, ⟨b, hbS⟩, by simpa using hstep, rfl⟩
      · -- w.1 = b, move w.1 (f w) = a
        have hbS : b ∈ boxSites ω n := by
          simp only [boxSites, Finset.mem_filter]
          exact ⟨hb_eq ▸ he2_box, hb_eq ▸ hw1 ▸ hw_inf⟩
        have hwb : w = ⟨b, hbS⟩ := Subtype.ext (hw1.trans hb_eq.symm)
        have hstep : arbStep ω n f (some ⟨b, hbS⟩) = some ⟨a, hu⟩ := by
          rw [← hwb]; simp only [arbStep]
          have hm : move w.1 (f w) = a := hw2.trans ha_eq.symm
          simp [hm, hu]
        exact ⟨hbS, 0, 1, ⟨a, hu⟩, rfl, by simpa using hstep⟩
      · -- w.1 = b, move w.1 (f w) = a
        have hbS : b ∈ boxSites ω n := by
          simp only [boxSites, Finset.mem_filter]
          exact ⟨hb_eq ▸ he1_box, hb_eq ▸ hw1 ▸ hw_inf⟩
        have hwb : w = ⟨b, hbS⟩ := Subtype.ext (hw1.trans hb_eq.symm)
        have hstep : arbStep ω n f (some ⟨b, hbS⟩) = some ⟨a, hu⟩ := by
          rw [← hwb]; simp only [arbStep]
          have hm : move w.1 (f w) = a := hw2.trans ha_eq.symm
          simp [hm, hu]
        exact ⟨hbS, 0, 1, ⟨a, hu⟩, rfl, by simpa using hstep⟩
      · -- w.1 = a, move w.1 (f w) = b
        have hbS : b ∈ boxSites ω n := by
          simp only [boxSites, Finset.mem_filter]
          exact ⟨hb_eq ▸ he1_box, hb_eq ▸ hw2 ▸ hw_inf_move⟩
        have hwa : w = ⟨a, hu⟩ := Subtype.ext (hw1.trans ha_eq.symm)
        have hstep : arbStep ω n f (some ⟨a, hu⟩) = some ⟨b, hbS⟩ := by
          rw [← hwa]; simp only [arbStep]
          have hm : move w.1 (f w) = b := hw2.trans hb_eq.symm
          simp [hm, hbS]
        exact ⟨hbS, 1, 0, ⟨b, hbS⟩, by simpa using hstep, rfl⟩
    obtain ⟨hbS, hmeet_ab⟩ := hstep_ab
    obtain ⟨hcS, hmeet_bc⟩ := ih hbS
    exact ⟨hcS, arbStep_meet_trans hmeet_ab hmeet_bc⟩

lemma walk_in_boxEdges {d : ℕ} {ω' : Configuration d} {R : ℕ} {u v : Vertex ℤ d}
    (p : (traceForest ω').Walk u v) (hp : ∀ w ∈ p.support, w ∈ box d R) :
    (edgeGraph fun e => e ∈ boxEdges d R ∧ ω' e = true).Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab q ih =>
    have haR : a ∈ box d R := hp a (by simp)
    have hbR : b ∈ box d R := hp b (by simp)
    have hadj : (edgeGraph fun e => e ∈ boxEdges d R ∧ ω' e = true).Adj a b := by
      rcases hab with ⟨hne, ⟨i, hopen, rfl⟩ | ⟨i, hopen, hba⟩⟩
      · refine ⟨hne, Or.inl ⟨i, ⟨?_, hopen⟩, rfl⟩⟩
        simp only [boxEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨haR, hbR⟩
      · refine ⟨hne, Or.inr ⟨i, ⟨?_, hopen⟩, hba⟩⟩
        simp only [boxEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨hbR, hba ▸ haR⟩
    exact hadj.reachable.trans (ih fun w hw => hp w (by simp [hw]))

theorem H3_proof (d : ℕ) (hd : 1 ≤ d) (ω : Configuration d) (σ : Measure (Configuration d))
    (hlim : IsWiredUSFLimit ω σ) : PairBound ω σ := by
  let _ : IsProbabilityMeasure σ := hlim.1
  intro x y ρ τ hx hy hρ hτ
  let _ : IsProbabilityMeasure ρ := hρ.1
  let _ : IsProbabilityMeasure τ := hτ.1
  let P (R : ℕ) (ω' : Configuration d) : Prop :=
    (edgeGraph fun e => e ∈ boxEdges d R ∧ ω' e = true).Reachable x y
  have hmono_P : Monotone fun R : ℕ => {ω' : Configuration d | P R ω'} := by
    intro R₁ R₂ h12 ω' hreach
    refine hreach.mono fun u v huv => ?_
    rcases huv with ⟨hne, ⟨i, ⟨heR, hopen⟩, rfl⟩ | ⟨i, ⟨heR, hopen⟩, rfl⟩⟩
    · refine ⟨hne, Or.inl ⟨i, ⟨?_, hopen⟩, rfl⟩⟩
      simp only [boxEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at heR ⊢
      exact ⟨box_mono h12 heR.1, box_mono h12 heR.2⟩
    · refine ⟨hne, Or.inr ⟨i, ⟨?_, hopen⟩, rfl⟩⟩
      simp only [boxEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at heR ⊢
      exact ⟨box_mono h12 heR.1, box_mono h12 heR.2⟩
  have hunion : {ω' : Configuration d | (traceForest ω').Reachable x y} =
      ⋃ R : ℕ, {ω' : Configuration d | P R ω'} := by
    ext ω'
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨p⟩
      let R : ℕ := p.support.toFinset.sup fun w => (exists_box_mem w).choose
      refine ⟨R, walk_in_boxEdges p fun w hw => ?_⟩
      have hle : (exists_box_mem w).choose ≤ R :=
        Finset.le_sup (f := fun w => (exists_box_mem w).choose) (List.mem_toFinset.mpr hw)
      exact box_mono hle (exists_box_mem w).choose_spec
    · rintro ⟨R, hreach⟩
      exact hreach.mono fun u v huv => by
        rcases huv with ⟨hne, ⟨i, ⟨_, hopen⟩, rfl⟩ | ⟨i, ⟨_, hopen⟩, rfl⟩⟩
        · exact ⟨hne, Or.inl ⟨i, hopen, rfl⟩⟩
        · exact ⟨hne, Or.inr ⟨i, hopen, rfl⟩⟩
  rw [hunion, hmono_P.measure_iUnion]
  refine iSup_le fun R => ?_
  let R' : ℕ := max R (max (exists_box_mem x).choose (exists_box_mem y).choose)
  have hle_R : σ {ω' | P R ω'} ≤ σ {ω' | P R' ω'} :=
    measure_mono (hmono_P (le_max_left R _))
  refine hle_R.trans ?_
  have hxR' : x ∈ box d R' :=
    box_mono (le_trans (le_max_left _ _) (le_max_right R _)) (exists_box_mem x).choose_spec
  have hyR' : y ∈ box d R' :=
    box_mono (le_trans (le_max_right _ _) (le_max_right R _)) (exists_box_mem y).choose_spec
  have hdep : ∀ ω₁ ω₂ : Configuration d,
      (∀ e ∈ boxEdges d R', ω₁ e = ω₂ e) → (P R' ω₁ ↔ P R' ω₂) := by
    intro ω₁ ω₂ hagree
    have hsub : (fun e => e ∈ boxEdges d R' ∧ ω₁ e = true) =
        (fun e => e ∈ boxEdges d R' ∧ ω₂ e = true) := by
      funext e
      exact propext ⟨fun ⟨he, h1⟩ => ⟨he, hagree e he ▸ h1⟩,
        fun ⟨he, h2⟩ => ⟨he, (hagree e he).symm ▸ h2⟩⟩
    simp only [P, hsub]
  obtain ⟨_, ns, hmono_ns, htend⟩ := pred_limit_of_depends_on hlim (boxEdges d R') (P R') hdep
  have hev : ∀ᶠ k in atTop,
      (((wiredArbs ω (ns k)).filter fun f => P R' (arbConfig ω (ns k) f)).card : ℝ) /
      ((wiredArbs ω (ns k)).card : ℝ) ≤ ((ρ.prod τ) (lateMeeting 0)).toReal := by
    rw [Filter.eventually_atTop]
    refine ⟨R', fun k hk => ?_⟩
    have hR'ns : R' ≤ ns k := le_trans hk (hmono_ns.id_le k)
    have hxS : x ∈ boxSites ω (ns k) := by
      simp only [boxSites, Finset.mem_filter]
      exact ⟨box_mono hR'ns hxR', hx⟩
    have hyS : y ∈ boxSites ω (ns k) := by
      simp only [boxSites, Finset.mem_filter]
      exact ⟨box_mono hR'ns hyR', hy⟩
    have hne : (wiredArbs ω (ns k)).Nonempty := wiredArbs_nonempty ω (ns k)
    have hcard_le : ((wiredArbs ω (ns k)).filter fun f => P R' (arbConfig ω (ns k) f)).card ≤
        ((wiredArbs ω (ns k)).filter fun f =>
          ∃ a b : ℕ, ∃ z : boxSites ω (ns k),
            (arbStep ω (ns k) f)^[a] (some ⟨x, hxS⟩) = some z ∧
            (arbStep ω (ns k) f)^[b] (some ⟨y, hyS⟩) = some z).card := by
      refine Finset.card_le_card fun f hf => ?_
      simp only [Finset.mem_filter] at hf ⊢
      refine ⟨hf.1, ?_⟩
      have hwa : IsWiredArb ω (ns k) f := by
        simp only [wiredArbs, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact hf.1
      obtain ⟨_, a, b, z, ha, hb⟩ := arbConfig_reach_in_box_implies_meet hR'ns hwa hxS hf.2
      exact ⟨a, b, z, ha, hb⟩
    have hdiv_le : (((wiredArbs ω (ns k)).filter fun f => P R' (arbConfig ω (ns k) f)).card : ℝ) /
        ((wiredArbs ω (ns k)).card : ℝ) ≤
        (((wiredArbs ω (ns k)).filter fun f =>
          ∃ a b : ℕ, ∃ z : boxSites ω (ns k),
            (arbStep ω (ns k) f)^[a] (some ⟨x, hxS⟩) = some z ∧
            (arbStep ω (ns k) f)^[b] (some ⟨y, hyS⟩) = some z).card : ℝ) /
        ((wiredArbs ω (ns k)).card : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)
    exact hdiv_le.trans (finite_wilson_bound ω (ns k) hd ⟨x, hxS⟩ ⟨y, hyS⟩ ρ τ hρ hτ hne)
  have hreal : (σ {ω' | P R' ω'}).toReal ≤ ((ρ.prod τ) (lateMeeting 0)).toReal :=
    le_of_tendsto htend hev
  exact (ENNReal.toReal_le_toReal (measure_ne_top σ _) (measure_ne_top (ρ.prod τ) _)).mp hreal

end LimitPairBound

end OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1_H3.H3_proof
