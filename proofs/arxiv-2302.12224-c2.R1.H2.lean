import OMAReductions.R_arxiv_2302_12224_c2_R1

open Filter MeasureTheory OMA.S_arxiv_2302_12224_c2 OMA.R_arxiv_2302_12224_c2_R1
open scoped BigOperators Topology

/-- Signed unit step vector in `ℤ^d`: direction `i : Fin d`, sign `b : Bool`. -/
private def stepVec {d : ℕ} (s : Fin d × Bool) : Vertex ℤ d :=
  if s.2 then Pi.single s.1 1 else -Pi.single s.1 1

/-- Canonical undirected edge label from `x` along step `s`. -/
private def stepEdge {d : ℕ} (x : Vertex ℤ d) (s : Fin d × Bool) : Edge ℤ d :=
  if s.2 then (x, s.1) else (x - Pi.single s.1 1, s.1)

/-- Edge set traced by following a list of steps from `x`. -/
private def stepEdgeSet {d : ℕ} (x : Vertex ℤ d) : List (Fin d × Bool) → Finset (Edge ℤ d)
  | [] => ∅
  | s :: rest => insert (stepEdge x s) (stepEdgeSet (x + stepVec s) rest)

/-- Adjacent vertices in `edgeGraph occupied` differ by a signed unit step with occupied label. -/
private lemma adj_iff_exists_step {d : ℕ} {occupied : Edge ℤ d → Prop}
    {x y : Vertex ℤ d} :
    (edgeGraph occupied).Adj x y →
      ∃ s : Fin d × Bool, y = x + stepVec s ∧ occupied (stepEdge x s) := by
  intro hxy
  rcases hxy.2 with ⟨i, hi, hy⟩ | ⟨i, hi, hx⟩
  · exact ⟨(i, true), by simp [stepVec, hy], by simp [stepEdge, hi]⟩
  · refine ⟨(i, false), ?_, ?_⟩
    · simp only [stepVec, Bool.false_eq_true, ite_false]
      rw [hx]; abel
    · simp only [stepEdge, Bool.false_eq_true, ite_false]
      have hsub : x - Pi.single i 1 = y := by rw [hx]; abel
      rwa [hsub]

private lemma stepEdge_left_mem {d : ℕ} (x : Vertex ℤ d) (s : Fin d × Bool) :
    x = (stepEdge x s).1 ∨ x = (stepEdge x s).1 + Pi.single (stepEdge x s).2 1 := by
  cases hs : s.2
  · right
    simp [stepEdge, hs]
  · left
    simp [stepEdge, hs]

private lemma stepEdge_right_mem {d : ℕ} (x : Vertex ℤ d) (s : Fin d × Bool) :
    x + stepVec s = (stepEdge x s).1 ∨
      x + stepVec s = (stepEdge x s).1 + Pi.single (stepEdge x s).2 1 := by
  cases hs : s.2
  · left
    simp only [stepVec, stepEdge, hs, Bool.false_eq_true, ite_false]
    abel
  · right
    simp [stepVec, stepEdge, hs]

/-- Every simple path of length `L` from `x` yields a step sequence of length `L` whose traced
edge set has cardinality `L`, every edge is occupied, and both endpoints lie in `p.support`. -/
private lemma exists_steps_of_path {d : ℕ} {occupied : Edge ℤ d → Prop} :
    ∀ {x y : Vertex ℤ d} (p : (edgeGraph occupied).Walk x y),
      p.IsPath →
      ∃ L : List (Fin d × Bool),
        L.length = p.length ∧
        (∀ e ∈ stepEdgeSet x L, occupied e) ∧
        (∀ e ∈ stepEdgeSet x L, e.1 ∈ p.support ∧ e.1 + Pi.single e.2 1 ∈ p.support) ∧
        (stepEdgeSet x L).card = L.length := by
  intro x y p
  induction p with
  | nil =>
    intro _
    exact ⟨[], rfl, by simp [stepEdgeSet], by simp [stepEdgeSet], by simp [stepEdgeSet]⟩
  | @cons x y z hxy q ih =>
    intro hp
    obtain ⟨s, hy_eq, hs_occ⟩ := adj_iff_exists_step hxy
    obtain ⟨L, hLlen, hLocc, hLsupp, hLcard⟩ := ih hp.of_cons
    have hx_not_q : x ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hnot_mem : stepEdge x s ∉ stepEdgeSet (x + stepVec s) L := by
      rw [← hy_eq]
      intro hmem
      obtain ⟨h1, h2⟩ := hLsupp (stepEdge x s) hmem
      rcases stepEdge_left_mem x s with hx1 | hx2
      · rw [hx1] at hx_not_q; exact hx_not_q h1
      · rw [hx2] at hx_not_q; exact hx_not_q h2
    refine ⟨s :: L, by simp [hLlen], ?_, ?_, ?_⟩
    · intro e he
      simp only [stepEdgeSet, Finset.mem_insert] at he
      rcases he with rfl | hrest
      · exact hs_occ
      · exact hLocc e (hy_eq.symm ▸ hrest)
    · intro e he
      simp only [stepEdgeSet, Finset.mem_insert] at he
      rcases he with rfl | hrest
      · cases hs : s.2
        · simp only [stepEdge, hs, Bool.false_eq_true, ite_false]
          constructor
          · have hsub : x - Pi.single s.1 1 = y := by
              rw [hy_eq]; simp only [stepVec, hs, Bool.false_eq_true, ite_false]; abel
            rw [hsub]
            exact List.mem_cons_of_mem x q.start_mem_support
          · have hadd : x - Pi.single s.1 1 + Pi.single s.1 1 = x := by abel
            rw [hadd]
            simp
        · simp only [stepEdge, hs, ite_true]
          constructor
          · simp
          · have hadd : x + Pi.single s.1 1 = y := by rw [hy_eq]; simp [stepVec, hs]
            rw [hadd]
            exact List.mem_cons_of_mem x q.start_mem_support
      · obtain ⟨h1, h2⟩ := hLsupp e (hy_eq.symm ▸ hrest)
        exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2⟩
    · rw [stepEdgeSet, Finset.card_insert_of_notMem hnot_mem, ← hy_eq, hLcard, List.length_cons]

/-- Truncating a simple path of length `≥ L` to its first `L` steps. -/
private lemma exists_steps_prefix {d : ℕ} (x : Vertex ℤ d) :
    ∀ (L : ℕ) (M : List (Fin d × Bool)), L ≤ M.length →
      ∃ P : List (Fin d × Bool),
        P.length = L ∧
        stepEdgeSet x P ⊆ stepEdgeSet x M ∧
        ((stepEdgeSet x M).card = M.length → (stepEdgeSet x P).card = L)
  | 0, _, _ => ⟨[], rfl, by simp [stepEdgeSet], fun _ => by simp [stepEdgeSet]⟩
  | L + 1, [], hle => by simp at hle
  | L + 1, s :: rest, hle => by
    have hle' : L ≤ rest.length := by simp at hle; omega
    obtain ⟨P, hPlen, hPsub, hPcard⟩ := exists_steps_prefix (x + stepVec s) L rest hle'
    refine ⟨s :: P, by simp [hPlen], ?_, fun hMcard => ?_⟩
    · intro e he
      simp only [stepEdgeSet, Finset.mem_insert] at he ⊢
      rcases he with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (hPsub hrest)
    · have hnot : stepEdge x s ∉ stepEdgeSet (x + stepVec s) rest := by
        intro hmem
        have h1 : (stepEdgeSet x (s :: rest)).card = (stepEdgeSet (x + stepVec s) rest).card := by
          simp [stepEdgeSet, Finset.insert_eq_of_mem hmem]
        have hbound : ∀ (u : Vertex ℤ d) (K : List (Fin d × Bool)),
            (stepEdgeSet u K).card ≤ K.length := by
          intro u K
          induction K generalizing u with
          | nil => simp [stepEdgeSet]
          | cons t ts ih =>
            exact (Finset.card_insert_le _ _).trans (by simpa using Nat.succ_le_succ (ih (u + stepVec t)))
        have hb := hbound (x + stepVec s) rest
        simp only [List.length_cons] at hMcard
        omega
      have hrest_card : (stepEdgeSet (x + stepVec s) rest).card = rest.length := by
        rw [stepEdgeSet, Finset.card_insert_of_notMem hnot, List.length_cons] at hMcard
        omega
      have hnotP : stepEdge x s ∉ stepEdgeSet (x + stepVec s) P := fun h => hnot (hPsub h)
      rw [stepEdgeSet, Finset.card_insert_of_notMem hnotP, hPcard hrest_card]

/-- Explicit finite box `[-L, L]^d` around `x` in `ℤ^d`. -/
private noncomputable def boxBall {d : ℕ} (x : Vertex ℤ d) (L : ℕ) : Finset (Vertex ℤ d) :=
  (Fintype.piFinset fun i : Fin d => Finset.Icc (x i - (L : ℤ)) (x i + (L : ℤ)))

private lemma mem_boxBall_of_walk_length_lt {d : ℕ} {occupied : Edge ℤ d → Prop} :
    ∀ {x y : Vertex ℤ d} (w : (edgeGraph occupied).Walk x y) {L : ℕ},
      w.length < L → y ∈ boxBall x L
  | x, _, .nil, L, _ => by
    rw [boxBall, Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_Icc]
    omega
  | x, z, SimpleGraph.Walk.cons (v := y) hxy q, L, hlt => by
    have hq_lt : q.length < L - 1 := by simp only [SimpleGraph.Walk.length_cons] at hlt; omega
    have hz := mem_boxBall_of_walk_length_lt q hq_lt
    obtain ⟨s, rfl, _⟩ := adj_iff_exists_step hxy
    rw [boxBall, Fintype.mem_piFinset] at hz ⊢
    intro i
    have hzi := hz i
    simp only [Finset.mem_Icc] at hzi ⊢
    have hstep : ((stepVec s) i).natAbs ≤ 1 := by
      cases hs : s.2
      · by_cases hi : i = s.1
        · subst hi; simp [stepVec, hs]
        · simp [stepVec, hs, Pi.single_eq_of_ne hi]
      · by_cases hi : i = s.1
        · subst hi; simp [stepVec, hs]
        · simp [stepVec, hs, Pi.single_eq_of_ne hi]
    simp only [Pi.add_apply] at hzi
    omega

/-- Any configuration where `x`'s connected component is infinite admits a length-`L` simple
step sequence starting at `x` with all `L` distinct edges open. -/
private lemma exists_open_stepFn_of_infinite_comp {d : ℕ} (ω : Configuration d)
    (x : Vertex ℤ d) (L : ℕ)
    (hinf : ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite) :
    ∃ f : Fin L → Fin d × Bool,
      (stepEdgeSet x (List.ofFn f)).card = L ∧
      ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true := by
  have hex_out : ∃ y ∈ ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp,
      y ∉ (boxBall x L : Set (Vertex ℤ d)) :=
    (hinf.sdiff (boxBall x L).finite_toSet).nonempty
  obtain ⟨y, hy_mem, hy_out⟩ := hex_out
  have hreach : (edgeGraph fun e => ω e = true).Reachable x y := by
    have heq : (edgeGraph fun e => ω e = true).connectedComponentMk y =
        (edgeGraph fun e => ω e = true).connectedComponentMk x := hy_mem
    exact SimpleGraph.ConnectedComponent.exact heq.symm
  obtain ⟨w⟩ := hreach
  let p := w.toPath.1
  have hp : p.IsPath := w.toPath.2
  have hplen : L ≤ p.length := by
    by_contra hlt
    push Not at hlt
    exact hy_out (mem_boxBall_of_walk_length_lt p hlt)
  obtain ⟨M, hMlen, hMocc, _, hMcard⟩ := exists_steps_of_path p hp
  have hLM : L ≤ M.length := by omega
  obtain ⟨P, hPlen, hPsub, hPcard⟩ := exists_steps_prefix x L M hLM
  have hPcardL : (stepEdgeSet x P).card = L := hPcard hMcard
  let f : Fin L → Fin d × Bool := fun i => P.get ⟨i.1, by omega⟩
  have hlist : List.ofFn f = P := by
    apply List.ext_getElem
    · simp [hPlen]
    · intro i hi1 hi2
      simp [f]
  refine ⟨f, ?_, ?_⟩
  · rwa [hlist]
  · intro e he
    rw [hlist] at he
    exact hMocc e (hPsub he)

theorem OMA.solution : OMA.R_arxiv_2302_12224_c2_R1.H2 := by
  intro d hd β hβ hsub μ _ hlim
  rw [ae_iff]
  have hsub_all :
      {ω : Configuration d | ¬ ¬ ∃ C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite} ⊆
      ⋃ x : Vertex ℤ d,
        {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_not] at hω
    obtain ⟨C, hC⟩ := hω
    obtain ⟨x, hx⟩ := C.nonempty_supp
    have heq : (edgeGraph fun e => ω e = true).connectedComponentMk x = C := hx
    exact Set.mem_iUnion.mpr ⟨x, by simpa [heq] using hC⟩
  refine measure_mono_null hsub_all ?_
  refine measure_iUnion_null fun x => ?_
  have hbound : ∀ L : ℕ,
      μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite} ≤
        ENNReal.ofReal ((2 * (d : ℝ) * β) ^ L) := by
    intro L
    let valid : Finset (Fin L → Fin d × Bool) :=
      Finset.univ.filter fun f => (stepEdgeSet x (List.ofFn f)).card = L
    have hcov :
        {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite} ⊆
        ⋃ f ∈ valid, {ω : Configuration d | ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true} := by
      intro ω hω
      obtain ⟨f, hcard, hopen⟩ := exists_open_stepFn_of_infinite_comp ω x L hω
      exact Set.mem_iUnion₂.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, hopen⟩
    calc
      μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite}
          ≤ ∑ f ∈ valid, μ {ω : Configuration d | ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true} :=
            (measure_mono hcov).trans (measure_biUnion_finset_le valid _)
      _ ≤ ∑ _f ∈ valid, ENNReal.ofReal (β ^ L) := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hcard : (stepEdgeSet x (List.ofFn f)).card = L := (Finset.mem_filter.mp hf).2
            have hle := torusLimit_cylinder_le_pow hβ hlim (stepEdgeSet x (List.ofFn f))
            rw [hcard] at hle
            have hfin : μ {ω : Configuration d | ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true} ≠ ⊤ :=
              measure_ne_top μ _
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal hle
      _ = (valid.card : ENNReal) * ENNReal.ofReal (β ^ L) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (Fin L → Fin d × Bool) : ENNReal) * ENNReal.ofReal (β ^ L) := by
            have hle : valid.card ≤ Fintype.card (Fin L → Fin d × Bool) := Finset.card_le_univ valid
            gcongr
      _ = ENNReal.ofReal ((2 * (d : ℝ) * β) ^ L) := by
            have hcard : Fintype.card (Fin L → Fin d × Bool) = (2 * d) ^ L := by
              simp [Fintype.card_pi, Fintype.card_prod, mul_comm]
            rw [hcard]
            have h1 : (((2 * d) ^ L : ℕ) : ENNReal) = ENNReal.ofReal ((((2 * d) ^ L : ℕ) : ℝ)) :=
              (ENNReal.ofReal_natCast ((2 * d) ^ L)).symm
            rw [h1, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            push_cast
            rw [← mul_pow]
  have hzero_real :
      (μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite}).toReal = 0 := by
    have htend0 : Tendsto (fun L : ℕ => (2 * (d : ℝ) * β) ^ L) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsub
    have hle_real : ∀ L : ℕ,
        (μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite}).toReal ≤
          (2 * (d : ℝ) * β) ^ L := by
      intro L
      have hb := hbound L
      have hfin : ENNReal.ofReal ((2 * (d : ℝ) * β) ^ L) ≠ ⊤ := ENNReal.ofReal_ne_top
      have := ENNReal.toReal_mono hfin hb
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    exact le_antisymm (ge_of_tendsto htend0 (Filter.Eventually.of_forall hle_real)) ENNReal.toReal_nonneg
  have hfin : μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite} ≠ ⊤ :=
    measure_ne_top μ _
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right hfin
