import OMAReductions.R_arxiv_2302_12224_c2_R1_H3_R1

open Filter MeasureTheory OMA.S_arxiv_2302_12224_c2 OMA.R_arxiv_2302_12224_c2_R1
open scoped BigOperators Topology

private def stepVec {d : ℕ} (s : Fin d × Bool) : Vertex ℤ d :=
  if s.2 then Pi.single s.1 1 else -Pi.single s.1 1

private def flipStep {d : ℕ} (s : Fin d × Bool) : Fin d × Bool := (s.1, !s.2)

private def stepEdge {d : ℕ} (x : Vertex ℤ d) (s : Fin d × Bool) : Edge ℤ d :=
  if s.2 then (x, s.1) else (x - Pi.single s.1 1, s.1)

private def stepEdgeSet {d : ℕ} (x : Vertex ℤ d) : List (Fin d × Bool) → Finset (Edge ℤ d)
  | [] => ∅
  | s :: rest => insert (stepEdge x s) (stepEdgeSet (x + stepVec s) rest)

private def isNonBacktracking {d : ℕ} : List (Fin d × Bool) → Prop
  | [] => True
  | [_] => True
  | s :: t :: rest => t ≠ flipStep s ∧ isNonBacktracking (t :: rest)

private instance {d : ℕ} : DecidablePred (isNonBacktracking (d := d)) := by
  intro L
  induction L with
  | nil => exact isTrue trivial
  | cons a as ih =>
    cases as with
    | nil => exact isTrue trivial
    | cons b bs =>
      letI := ih
      change Decidable (b ≠ flipStep a ∧ isNonBacktracking (b :: bs))
      infer_instance

private lemma stepEdge_flip_eq {d : ℕ} (x : Vertex ℤ d) (s : Fin d × Bool) :
    stepEdge (x + stepVec s) (flipStep s) = stepEdge x s := by
  cases hs : s.2
  · simp only [stepEdge, stepVec, flipStep, hs, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false]
    ext <;> simp [sub_eq_add_neg]
  · simp only [stepEdge, stepVec, flipStep, hs, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false]
    ext <;> simp

private lemma adj_iff_exists_step {d : ℕ} {occupied : Edge ℤ d → Prop}
    {x y : Vertex ℤ d} :
    (edgeGraph occupied).Adj x y →
      ∃ s : Fin d × Bool, y = x + stepVec s ∧ occupied (stepEdge x s) := by
  intro hxy
  rcases hxy.2 with ⟨i, hi, hy⟩ | ⟨i, hi, hx⟩
  · exact ⟨(i, true), by simp [stepVec, hy], by simp [stepEdge, hi]⟩
  · refine ⟨(i, false), ?_, ?_⟩
    · simp only [stepVec, Bool.false_eq_true, ite_false]; rw [hx]; abel
    · simp only [stepEdge, Bool.false_eq_true, ite_false]
      have hsub : x - Pi.single i 1 = y := by rw [hx]; abel
      rwa [hsub]

private lemma stepEdge_left_mem {d : ℕ} (x : Vertex ℤ d) (s : Fin d × Bool) :
    x = (stepEdge x s).1 ∨ x = (stepEdge x s).1 + Pi.single (stepEdge x s).2 1 := by
  cases hs : s.2
  · right; simp [stepEdge, hs]
  · left; simp [stepEdge, hs]

private lemma exists_nb_steps_of_path {d : ℕ} {occupied : Edge ℤ d → Prop} :
    ∀ {x y : Vertex ℤ d} (p : (edgeGraph occupied).Walk x y),
      p.IsPath →
      ∃ L : List (Fin d × Bool),
        L.length = p.length ∧
        isNonBacktracking L ∧
        (∀ e ∈ stepEdgeSet x L, occupied e) ∧
        (∀ e ∈ stepEdgeSet x L, e.1 ∈ p.support ∧ e.1 + Pi.single e.2 1 ∈ p.support) ∧
        (stepEdgeSet x L).card = L.length := by
  intro x y p
  induction p with
  | nil =>
    intro _
    exact ⟨[], rfl, trivial, by simp [stepEdgeSet], by simp [stepEdgeSet], by simp [stepEdgeSet]⟩
  | @cons x y z hxy q ih =>
    intro hp
    obtain ⟨s, hy_eq, hs_occ⟩ := adj_iff_exists_step hxy
    obtain ⟨L, hLlen, hLnb, hLocc, hLsupp, hLcard⟩ := ih hp.of_cons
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
    have hnb_cons : isNonBacktracking (s :: L) := by
      cases L with
      | nil => trivial
      | cons t rest =>
        refine ⟨?_, hLnb⟩
        intro ht_flip
        apply hnot_mem
        rw [stepEdgeSet, Finset.mem_insert]
        left
        rw [← stepEdge_flip_eq x s, ← ht_flip]
    refine ⟨s :: L, by simp [hLlen], hnb_cons, ?_, ?_, ?_⟩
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
            rw [hsub]; exact List.mem_cons_of_mem x q.start_mem_support
          · have hadd : x - Pi.single s.1 1 + Pi.single s.1 1 = x := by abel
            rw [hadd]; simp
        · simp only [stepEdge, hs, ite_true]
          constructor
          · simp
          · have hadd : x + Pi.single s.1 1 = y := by rw [hy_eq]; simp [stepVec, hs]
            rw [hadd]; exact List.mem_cons_of_mem x q.start_mem_support
      · obtain ⟨h1, h2⟩ := hLsupp e (hy_eq.symm ▸ hrest)
        exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2⟩
    · rw [stepEdgeSet, Finset.card_insert_of_notMem hnot_mem, ← hy_eq, hLcard, List.length_cons]

private lemma nb_take {d : ℕ} :
    ∀ (L : ℕ) (M : List (Fin d × Bool)), isNonBacktracking M → isNonBacktracking (M.take L)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | 1, [_], _ => trivial
  | 1, _ :: _ :: _, _ => trivial
  | _ + 2, [_], _ => trivial
  | L + 2, s :: t :: rest, ⟨hne, hrest⟩ => by
    change isNonBacktracking (s :: t :: rest.take L)
    cases h : rest.take L with
    | nil => exact ⟨hne, trivial⟩
    | cons u us =>
      refine ⟨hne, ?_⟩
      have := nb_take (L + 1) (t :: rest) hrest
      simpa [h] using this

private lemma stepEdgeSet_take_subset {d : ℕ} :
    ∀ (v : Vertex ℤ d) (Q : List (Fin d × Bool)) (k : ℕ),
      stepEdgeSet v (Q.take k) ⊆ stepEdgeSet v Q
  | _, [], _ => by simp [stepEdgeSet]
  | _, _ :: _, 0 => by simp [stepEdgeSet]
  | v, b :: bs, k + 1 => by
    intro e he
    simp only [List.take_succ_cons, stepEdgeSet, Finset.mem_insert] at he ⊢
    rcases he with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (stepEdgeSet_take_subset (v + stepVec b) bs k hrest)

private lemma stepEdgeSet_card_le_length {d : ℕ} :
    ∀ (v : Vertex ℤ d) (Q : List (Fin d × Bool)), (stepEdgeSet v Q).card ≤ Q.length
  | _, [] => by simp [stepEdgeSet]
  | v, b :: bs =>
    (Finset.card_insert_le _ _).trans (by simpa using Nat.succ_le_succ (stepEdgeSet_card_le_length (v + stepVec b) bs))

private lemma stepEdgeSet_take_card {d : ℕ} :
    ∀ (u : Vertex ℤ d) (K : List (Fin d × Bool)) (m : ℕ),
      (stepEdgeSet u K).card = K.length → m ≤ K.length →
      (stepEdgeSet u (K.take m)).card = m
  | _, [], 0, _, _ => by simp [stepEdgeSet]
  | _, [], _ + 1, _, hm => by simp at hm
  | _, _ :: _, 0, _, _ => by simp [stepEdgeSet]
  | u, a :: as, m + 1, hcard, hm => by
    have hnot : stepEdge u a ∉ stepEdgeSet (u + stepVec a) as := by
      intro hmem
      have h1 : (stepEdgeSet u (a :: as)).card = (stepEdgeSet (u + stepVec a) as).card := by
        simp [stepEdgeSet, Finset.insert_eq_of_mem hmem]
      have hb := stepEdgeSet_card_le_length (u + stepVec a) as
      simp only [List.length_cons] at hcard
      omega
    have has_card : (stepEdgeSet (u + stepVec a) as).card = as.length := by
      rw [stepEdgeSet, Finset.card_insert_of_notMem hnot, List.length_cons] at hcard
      omega
    have hnot_t : stepEdge u a ∉ stepEdgeSet (u + stepVec a) (as.take m) :=
      fun h => hnot (stepEdgeSet_take_subset (u + stepVec a) as m h)
    simp only [List.take_succ_cons, stepEdgeSet]
    rw [Finset.card_insert_of_notMem hnot_t,
        stepEdgeSet_take_card (u + stepVec a) as m has_card (by simp at hm; omega)]

private lemma card_nb_lists {d : ℕ} (hd : 1 ≤ d) :
    ∀ m : ℕ,
      (Finset.univ.filter fun f : Fin (m + 1) → Fin d × Bool => isNonBacktracking (List.ofFn f)).card =
        2 * d * (2 * d - 1) ^ m
  | 0 => by
    have hall : (Finset.univ.filter fun f : Fin 1 → Fin d × Bool => isNonBacktracking (List.ofFn f)) =
        Finset.univ := by ext f; simp [isNonBacktracking]
    rw [hall, Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_prod, mul_comm]
  | m + 1 => by
    let S_prev := Finset.univ.filter fun g : Fin (m + 1) → Fin d × Bool => isNonBacktracking (List.ofFn g)
    let S_cur := Finset.univ.filter fun f : Fin (m + 2) → Fin d × Bool => isNonBacktracking (List.ofFn f)
    have hcard_prev := card_nb_lists hd m
    have hnb_tail : ∀ (L : List (Fin d × Bool)) (a b : Fin d × Bool),
        isNonBacktracking (L ++ [a, b]) → b ≠ flipStep a := by
      intro L
      induction L with
      | nil => intro a b h; exact h.1
      | cons c cs ih =>
        intro a b h
        cases cs with
        | nil => exact h.2.1
        | cons _ _ => exact ih a b h.2
    have hnb_app : ∀ (L : List (Fin d × Bool)) (a b : Fin d × Bool),
        isNonBacktracking (L ++ [a]) → b ≠ flipStep a → isNonBacktracking (L ++ [a, b]) := by
      intro L
      induction L with
      | nil => intro a b _ hne; exact ⟨hne, trivial⟩
      | cons c cs ih =>
        intro a b h hne
        cases cs with
        | nil => exact ⟨h.1, hne, trivial⟩
        | cons _ _ => exact ⟨h.1, ih a b h.2 hne⟩
    have hpref : ∀ g : Fin (m + 1) → Fin d × Bool,
        List.ofFn g = (List.ofFn g).take m ++ [g (Fin.last m)] := by
      intro g
      apply List.ext_getElem
      · simp [List.length_take]
      · intro i hi1 hi2
        by_cases hlt : i < m
        · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        · have hieq : i = m := by simp at hi1; omega
          subst hieq
          rw [List.getElem_append_right (by simp [List.length_take]), List.getElem_ofFn]
          simp [Fin.last]
    have hcard_eq : S_cur.card = S_prev.card * (2 * d - 1) := by
      let T := S_prev.sigma fun g => (Finset.univ : Finset (Fin d × Bool)).erase (flipStep (g (Fin.last m)))
      have hbij : S_cur.card = T.card := by
        refine Finset.card_bij (fun f _ => ⟨Fin.init f, f (Fin.last (m + 1))⟩) ?_ ?_ ?_
        · intro f hf
          have hnb : isNonBacktracking (List.ofFn f) := (Finset.mem_filter.mp hf).2
          have hsplit : List.ofFn f = List.ofFn (Fin.init f) ++ [f (Fin.last (m + 1))] := by
            rw [List.ofFn_succ']; simp [Fin.init]
          have hnb_init : isNonBacktracking (List.ofFn (Fin.init f)) := by
            have := nb_take (m + 1) (List.ofFn f) hnb
            rw [hsplit, List.take_append_of_le_length (by simp)] at this
            rwa [List.take_of_length_le (by simp)] at this
          have hlast_ne : f (Fin.last (m + 1)) ≠ flipStep (Fin.init f (Fin.last m)) := by
            rw [hsplit, hpref (Fin.init f), List.append_assoc] at hnb
            exact hnb_tail _ _ _ hnb
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb_init⟩,
            Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩⟩
        · intro f₁ _ f₂ _ heq
          have hinit : Fin.init f₁ = Fin.init f₂ := congrArg Sigma.fst heq
          have hlast : f₁ (Fin.last (m + 1)) = f₂ (Fin.last (m + 1)) := by
            have h := Sigma.mk.inj_iff.mp heq
            exact eq_of_heq h.2
          funext i
          exact Fin.lastCases hlast (fun j => congrFun hinit j) i
        · rintro ⟨g, t⟩ ht
          obtain ⟨hg, hte⟩ := Finset.mem_sigma.mp ht
          have hgnb : isNonBacktracking (List.ofFn g) := (Finset.mem_filter.mp hg).2
          have htne : t ≠ flipStep (g (Fin.last m)) := (Finset.mem_erase.mp hte).1
          let f : Fin (m + 2) → Fin d × Bool := Fin.snoc g t
          have hsplit : List.ofFn f = List.ofFn g ++ [t] := by
            rw [List.ofFn_succ']; simp [f]
          have hfnb : isNonBacktracking (List.ofFn f) := by
            rw [hsplit, hpref g, List.append_assoc]
            exact hnb_app _ _ _ (by rwa [← hpref g]) htne
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfnb⟩, ?_⟩
          exact Sigma.ext (by simp [f]) (by dsimp only; exact heq_of_eq (by simp [f]))
      rw [hbij, Finset.card_sigma]
      have hterm : ∀ g ∈ S_prev,
          ((Finset.univ : Finset (Fin d × Bool)).erase (flipStep (g (Fin.last m)))).card = 2 * d - 1 := by
        intro g _
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod]
        simp [mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hcard_eq, hcard_prev]
    ring

private noncomputable def boxBall {d : ℕ} (x : Vertex ℤ d) (L : ℕ) : Finset (Vertex ℤ d) :=
  Fintype.piFinset fun i : Fin d => Finset.Icc (x i - (L : ℤ)) (x i + (L : ℤ))

private lemma mem_boxBall_of_walk_length_lt {d : ℕ} {occupied : Edge ℤ d → Prop} :
    ∀ {x y : Vertex ℤ d} (w : (edgeGraph occupied).Walk x y) {L : ℕ},
      w.length < L → y ∈ boxBall x L
  | x, _, .nil, L, _ => by
    rw [boxBall, Fintype.mem_piFinset]
    intro i; simp only [Finset.mem_Icc]; omega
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

private lemma exists_nb_open_of_infinite_comp {d : ℕ} (ω : Configuration d)
    (x : Vertex ℤ d) (m : ℕ)
    (hinf : ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite) :
    ∃ f : Fin (m + 1) → Fin d × Bool,
      isNonBacktracking (List.ofFn f) ∧
      (stepEdgeSet x (List.ofFn f)).card = m + 1 ∧
      ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true := by
  obtain ⟨y, hy_mem, hy_out⟩ := (hinf.sdiff (boxBall x (m + 1)).finite_toSet).nonempty
  have hreach : (edgeGraph fun e => ω e = true).Reachable x y :=
    SimpleGraph.ConnectedComponent.exact (show _ = _ from hy_mem).symm
  obtain ⟨w⟩ := hreach
  let p := w.toPath.1
  have hp : p.IsPath := w.toPath.2
  have hplen : m + 1 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    exact hy_out (mem_boxBall_of_walk_length_lt p hlt)
  obtain ⟨M, hMlen, hMnb, hMocc, _, hMcard⟩ := exists_nb_steps_of_path p hp
  let P := M.take (m + 1)
  have hPlen : P.length = m + 1 := by simp [P, List.length_take]; omega
  have hPnb : isNonBacktracking P := nb_take (m + 1) M hMnb
  have hPsub : stepEdgeSet x P ⊆ stepEdgeSet x M := stepEdgeSet_take_subset x M (m + 1)
  have hPcard : (stepEdgeSet x P).card = m + 1 := stepEdgeSet_take_card x M (m + 1) hMcard (by omega)
  let f : Fin (m + 1) → Fin d × Bool := fun i => P.get ⟨i.1, by omega⟩
  have hlist : List.ofFn f = P := by
    apply List.ext_getElem
    · simp [hPlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      rfl
  refine ⟨f, by rwa [hlist], by rwa [hlist], fun e he => hMocc e (hPsub (hlist ▸ he))⟩

theorem OMA.solution : OMA.R_arxiv_2302_12224_c2_R1_H3_R1.H1 := by
  intro d hd β hβ_lo hgap μ _ hlim
  have hd_pos : 1 ≤ d := by omega
  have hβ : 0 < β := by
    have : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    nlinarith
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
  have hbound : ∀ m : ℕ,
      μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite} ≤
        ENNReal.ofReal ((2 * (d : ℝ) * β) * ((2 * (d : ℝ) - 1) * β) ^ m) := by
    intro m
    let valid : Finset (Fin (m + 1) → Fin d × Bool) :=
      Finset.univ.filter fun f =>
        isNonBacktracking (List.ofFn f) ∧ (stepEdgeSet x (List.ofFn f)).card = m + 1
    let nbAll : Finset (Fin (m + 1) → Fin d × Bool) :=
      Finset.univ.filter fun f => isNonBacktracking (List.ofFn f)
    have hcov :
        {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite} ⊆
        ⋃ f ∈ valid, {ω : Configuration d | ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true} := by
      intro ω hω
      obtain ⟨f, hnb, hcard, hopen⟩ := exists_nb_open_of_infinite_comp ω x m hω
      exact Set.mem_iUnion₂.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb, hcard⟩, hopen⟩
    calc
      μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite}
          ≤ ∑ f ∈ valid, μ {ω : Configuration d | ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true} :=
            (measure_mono hcov).trans (measure_biUnion_finset_le valid _)
      _ ≤ ∑ _f ∈ valid, ENNReal.ofReal (β ^ (m + 1)) := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hcard : (stepEdgeSet x (List.ofFn f)).card = m + 1 := (Finset.mem_filter.mp hf).2.2
            have hle := torusLimit_cylinder_le_pow hβ hlim (stepEdgeSet x (List.ofFn f))
            rw [hcard] at hle
            have hfin : μ {ω : Configuration d | ∀ e ∈ stepEdgeSet x (List.ofFn f), ω e = true} ≠ ⊤ :=
              measure_ne_top μ _
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal hle
      _ = (valid.card : ENNReal) * ENNReal.ofReal (β ^ (m + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (nbAll.card : ENNReal) * ENNReal.ofReal (β ^ (m + 1)) := by
            have hle : valid.card ≤ nbAll.card := Finset.card_le_card fun f hf => by
              simp only [valid, nbAll, Finset.mem_filter] at hf ⊢
              exact ⟨hf.1, hf.2.1⟩
            gcongr
      _ = ENNReal.ofReal ((2 * (d : ℝ) * β) * ((2 * (d : ℝ) - 1) * β) ^ m) := by
            have hc := card_nb_lists hd_pos m
            change (nbAll.card : ENNReal) * _ = _
            rw [hc, (ENNReal.ofReal_natCast (2 * d * (2 * d - 1) ^ m)).symm,
                ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hsub_cast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]
              push_cast; rfl
            push_cast
            rw [hsub_cast, pow_succ', mul_pow]
            ring
  have hzero_real :
      (μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite}).toReal = 0 := by
    have hnn : 0 ≤ (2 * (d : ℝ) - 1) * β := by
      have : (0 : ℝ) ≤ 2 * (d : ℝ) - 1 := by
        have : (5 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      positivity
    have htend0 : Tendsto (fun m : ℕ => (2 * (d : ℝ) * β) * ((2 * (d : ℝ) - 1) * β) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hgap).const_mul (2 * (d : ℝ) * β)
    have hle_real : ∀ m : ℕ,
        (μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite}).toReal ≤
          (2 * (d : ℝ) * β) * ((2 * (d : ℝ) - 1) * β) ^ m := by
      intro m
      have hb := hbound m
      have hfin : ENNReal.ofReal ((2 * (d : ℝ) * β) * ((2 * (d : ℝ) - 1) * β) ^ m) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      have := ENNReal.toReal_mono hfin hb
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    exact le_antisymm (ge_of_tendsto htend0 (Filter.Eventually.of_forall hle_real)) ENNReal.toReal_nonneg
  have hfin : μ {ω : Configuration d | ((edgeGraph fun e => ω e = true).connectedComponentMk x).supp.Infinite} ≠ ⊤ :=
    measure_ne_top μ _
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right hfin
