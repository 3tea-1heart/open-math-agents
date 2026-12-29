import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H1_R1

-- Step wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1.H2.R2.H1.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph

namespace OMA.P_Tutte5Flow_Le10

-- Oriented finite multigraph on a finite vertex type V.
private structure MGraph (V : Type) where
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  src : E → V
  dst : E → V

private instance {V : Type} (M : MGraph V) : Fintype M.E := M.fintypeE
private instance {V : Type} (M : MGraph V) : DecidableEq M.E := M.decEqE

private def MGraph.HasEdge {V : Type} (M : MGraph V) (u v : V) : Prop :=
  ∃ e : M.E, (M.src e = u ∧ M.dst e = v) ∨ (M.src e = v ∧ M.dst e = u)

private def MGraph.ReachDel {V : Type} (M : MGraph V) (e0 : M.E) : V → V → Prop :=
  Relation.ReflTransGen fun u v =>
    ∃ e : M.E, e ≠ e0 ∧ ((M.src e = u ∧ M.dst e = v) ∨ (M.src e = v ∧ M.dst e = u))

private def MGraph.Bridgeless {V : Type} (M : MGraph V) : Prop :=
  ∀ e : M.E, M.ReachDel e (M.src e) (M.dst e)

private def MGraph.netFlow {V : Type} [DecidableEq V] (M : MGraph V) (φ : M.E → ZMod 5) (v : V) : ZMod 5 :=
  (∑ e : M.E, if M.src e = v then φ e else 0) - (∑ e : M.E, if M.dst e = v then φ e else 0)

private def MGraph.HasZ5Flow {V : Type} [DecidableEq V] (M : MGraph V) : Prop :=
  ∃ φ : M.E → ZMod 5, (∀ e, φ e ≠ 0) ∧ ∀ v, M.netFlow φ v = 0

private def MGraph.incEdges {V : Type} [DecidableEq V] (M : MGraph V) (v : V) : Finset M.E :=
  Finset.univ.filter fun e => M.src e = v ∨ M.dst e = v

-- 1. Deleting a loop preserves bridgelessness and lifts a ZMod 5 flow.
private lemma lift_del_loop {V : Type} [DecidableEq V] (M : MGraph V) (e0 : M.E)
    (hloop : M.src e0 = M.dst e0) :
    let M' : MGraph V := ⟨{e : M.E // e ≠ e0}, fun e => M.src e.1, fun e => M.dst e.1⟩
    (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ5Flow → M.HasZ5Flow) := by
  intro M'
  constructor
  · intro hbr ⟨e, he⟩
    have hl : ∀ {a b : V}, M.ReachDel e a b → M'.ReachDel ⟨e, he⟩ a b := by
      intro a b hreach
      induction hreach with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨e', he'e, hdir⟩ := hstep
        by_cases he0 : e' = e0
        · subst he0
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [hloop] using ih
        · exact Relation.ReflTransGen.tail ih ⟨⟨e', he0⟩, fun h => he'e (congrArg Subtype.val h), hdir⟩
    exact hl (hbr e)
  · rintro ⟨φ', hnz', hbal'⟩
    refine ⟨fun e => if h : e = e0 then (1 : ZMod 5) else φ' ⟨e, h⟩, ?_, ?_⟩
    · intro e; by_cases h : e = e0
      · simp [h]; decide
      · simp [h, hnz']
    · intro v
      have hsub : ∀ f : M.E → ZMod 5,
          (∑ e : M.E, f e) = f e0 + ∑ e : {e : M.E // e ≠ e0}, f e.1 := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
        congr 1
        refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_erase.mp he).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, rfl⟩
        · intro _ _; rfl
      simp only [MGraph.netFlow]
      rw [hsub (fun e => if M.src e = v then (if h : e = e0 then (1 : ZMod 5) else φ' ⟨e, h⟩) else 0),
          hsub (fun e => if M.dst e = v then (if h : e = e0 then (1 : ZMod 5) else φ' ⟨e, h⟩) else 0)]
      have heq0 : (if M.src e0 = v then (if h : e0 = e0 then (1 : ZMod 5) else φ' ⟨e0, h⟩) else 0) =
          (if M.dst e0 = v then (if h : e0 = e0 then (1 : ZMod 5) else φ' ⟨e0, h⟩) else 0) := by
        rw [hloop]
      have hsum_eq : (∑ e : {e : M.E // e ≠ e0}, if M.src e.1 = v then (if h : e.1 = e0 then (1 : ZMod 5) else φ' ⟨e.1, h⟩) else 0) -
          (∑ e : {e : M.E // e ≠ e0}, if M.dst e.1 = v then (if h : e.1 = e0 then (1 : ZMod 5) else φ' ⟨e.1, h⟩) else 0) =
          M'.netFlow φ' v := by
        simp only [MGraph.netFlow, M']
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> simp [e.2]
      rw [heq0]
      have := hbal' v
      rw [← hsum_eq] at this
      linear_combination this

-- 2. Deleting an isolated vertex (incEdges = ∅) preserves bridgelessness and lifts a ZMod 5 flow.
private lemma lift_del_deg0 {V : Type} [DecidableEq V] (M : MGraph V) (v0 : V)
    (hiso : ∀ e : M.E, M.src e ≠ v0 ∧ M.dst e ≠ v0) :
    let V' := {v : V // v ≠ v0}
    let M' : MGraph V' := ⟨M.E, fun e => ⟨M.src e, (hiso e).1⟩, fun e => ⟨M.dst e, (hiso e).2⟩⟩
    (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ5Flow → M.HasZ5Flow) := by
  intro V' M'
  constructor
  · intro hbr e
    have hreach := hbr e
    have hl : ∀ {a b : V} (ha : a ≠ v0) (hb : b ≠ v0), M.ReachDel e a b →
        M'.ReachDel e ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z h1 h2 ih =>
        obtain ⟨e', he', hdir⟩ := h2
        have hy : y ≠ v0 := by
          rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (hiso e').1
          · exact (hiso e').2
        refine Relation.ReflTransGen.tail (ih hy) ⟨e', he', ?_⟩
        rcases hdir with ⟨h_s, h_d⟩ | ⟨h_s, h_d⟩
        · exact Or.inl ⟨Subtype.ext h_s, Subtype.ext h_d⟩
        · exact Or.inr ⟨Subtype.ext h_s, Subtype.ext h_d⟩
    exact hl (hiso e).1 (hiso e).2 hreach
  · rintro ⟨φ', hnz', hbal'⟩
    refine ⟨φ', hnz', fun v => ?_⟩
    by_cases hv : v = v0
    · rw [hv]
      simp only [MGraph.netFlow]
      have h1 : (∑ e : M.E, if M.src e = v0 then φ' e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => if_neg (hiso e).1
      have h2 : (∑ e : M.E, if M.dst e = v0 then φ' e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => if_neg (hiso e).2
      rw [h1, h2, sub_self]
    · have h0 := hbal' ⟨v, hv⟩
      simp only [MGraph.netFlow, M', V', Subtype.mk.injEq] at h0
      exact h0

-- 3. A loopless bridgeless multigraph has no degree-1 vertex.
private lemma not_deg1_of_bridgeless {V : Type} [DecidableEq V] (M : MGraph V)
    (hbr : M.Bridgeless) (hnl : ∀ e : M.E, M.src e ≠ M.dst e) (v0 : V) :
    (M.incEdges v0).card ≠ 1 := by
  intro hcard
  obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hcard
  have he0_mem : e0 ∈ M.incEdges v0 := by rw [he0_eq]; simp
  have hno_other : ∀ e : M.E, e ≠ e0 → M.src e ≠ v0 ∧ M.dst e ≠ v0 := by
    intro e he
    have hnot : e ∉ M.incEdges v0 := by rw [he0_eq, Finset.mem_singleton]; exact he
    simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    exact hnot
  have hreach_stay : ∀ {a b : V}, M.ReachDel e0 a b → (a = v0 ↔ b = v0) := by
    intro a b hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hstep ih =>
      obtain ⟨e', he', hdir⟩ := hstep
      obtain ⟨hs, hd⟩ := hno_other e' he'
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans (by simp [hs, hd])
      · exact ih.trans (by simp [hs, hd])
  have heq := hreach_stay (hbr e0)
  simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he0_mem
  rcases he0_mem with hs | hd
  · exact hnl e0 (hs.trans (heq.mp hs).symm)
  · exact hnl e0 ((heq.mpr hd).trans hd.symm)

-- 4. Suppressing a degree-2 vertex in a loopless multigraph preserves bridgelessness and lifts a ZMod 5 flow.
private lemma lift_suppress_deg2 {V : Type} [DecidableEq V] (M : MGraph V)
    (hnl : ∀ e : M.E, M.src e ≠ M.dst e) (v0 : V)
    (e1 e2 : M.E) (he12 : e1 ≠ e2) (hinc : M.incEdges v0 = {e1, e2}) :
    let other (e : M.E) : V := if M.src e = v0 then M.dst e else M.src e
    let u1 : V := other e1
    let u2 : V := other e2
    have hu1 : u1 ≠ v0 := by
      have hm1 : e1 ∈ M.incEdges v0 := by rw [hinc]; simp
      simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      dsimp only [u1, other]
      split_ifs with h
      · exact (h ▸ hnl e1).symm
      · rcases hm1 with hs | hd
        · exact absurd hs h
        · exact hd ▸ hnl e1
    have hu2 : u2 ≠ v0 := by
      have hm2 : e2 ∈ M.incEdges v0 := by rw [hinc]; simp
      simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm2
      dsimp only [u2, other]
      split_ifs with h
      · exact (h ▸ hnl e2).symm
      · rcases hm2 with hs | hd
        · exact absurd hs h
        · exact hd ▸ hnl e2
    have hout : ∀ e : M.E, e ≠ e1 → e ≠ e2 → M.src e ≠ v0 ∧ M.dst e ≠ v0 := by
      intro e h1 h2
      have hnot : e ∉ M.incEdges v0 := by rw [hinc]; simp [h1, h2]
      simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      exact hnot
    let V' := {v : V // v ≠ v0}
    let E' := Option {e : M.E // e ≠ e1 ∧ e ≠ e2}
    let src' : E' → V' := fun
      | none => ⟨u1, hu1⟩
      | some e => ⟨M.src e.1, (hout e.1 e.2.1 e.2.2).1⟩
    let dst' : E' → V' := fun
      | none => ⟨u2, hu2⟩
      | some e => ⟨M.dst e.1, (hout e.1 e.2.1 e.2.2).2⟩
    let M' : MGraph V' := ⟨E', src', dst'⟩
    (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ5Flow → M.HasZ5Flow) := by
  intro other u1 u2 hu1 hu2 hout V' E' src' dst' M'
  have hm1 : M.src e1 = v0 ∨ M.dst e1 = v0 := by
    have : e1 ∈ M.incEdges v0 := by rw [hinc]; simp
    simpa only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hm2 : M.src e2 = v0 ∨ M.dst e2 = v0 := by
    have : e2 ∈ M.incEdges v0 := by rw [hinc]; simp
    simpa only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hend1 : (M.src e1 = v0 ∧ M.dst e1 = u1) ∨ (M.src e1 = u1 ∧ M.dst e1 = v0) := by
    dsimp only [u1, other]; rcases hm1 with h | h
    · left; simp [h]
    · right; rw [if_neg (h ▸ hnl e1)]; exact ⟨rfl, h⟩
  have hend2 : (M.src e2 = v0 ∧ M.dst e2 = u2) ∨ (M.src e2 = u2 ∧ M.dst e2 = v0) := by
    dsimp only [u2, other]; rcases hm2 with h | h
    · left; simp [h]
    · right; rw [if_neg (h ▸ hnl e2)]; exact ⟨rfl, h⟩
  constructor
  · intro hbr e'
    -- Helper: lift any M-walk avoiding {e1, e2} (and optionally e0) into M'
    have hstep_lift : ∀ {e0' : E'} {a b : V} (ha : a ≠ v0) (hb : b ≠ v0),
        (∃ e : M.E, (∀ h12 : e ≠ e1 ∧ e ≠ e2, some ⟨e, h12⟩ ≠ e0') ∧
          e ≠ e1 ∧ e ≠ e2 ∧ ((M.src e = a ∧ M.dst e = b) ∨ (M.src e = b ∧ M.dst e = a))) →
        M'.ReachDel e0' ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro e0' a b ha hb ⟨e, hne0, h1, h2, hdir⟩
      refine Relation.ReflTransGen.single ⟨some ⟨e, h1, h2⟩, hne0 ⟨h1, h2⟩, ?_⟩
      rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact Or.inl ⟨Subtype.ext hs, Subtype.ext hd⟩
      · exact Or.inr ⟨Subtype.ext hs, Subtype.ext hd⟩
    cases e' with
    | none =>
      -- Need M'.ReachDel none ⟨u1, hu1⟩ ⟨u2, hu2⟩!
      -- Use M.ReachDel e1 (M.src e1) (M.dst e1), which connects v0 to u1 avoiding e1!
      -- Wait: the FIRST step leaving v0 must use e2 (to u2), and the rest of the walk avoids v0 (hence avoids e1, e2)!
      have hreach_v0_u1 : M.ReachDel e1 v0 u1 := by
        rcases hend1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [← hs, ← hd]; exact hbr e1
        · rw [← hs, ← hd]
          -- ReachDel is symmetric!
          have hsymm : ∀ {a b : V}, M.ReachDel e1 a b → M.ReachDel e1 b a := by
            intro a b hr
            induction hr with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih =>
              obtain ⟨e, he, hdir⟩ := hstep
              exact Relation.ReflTransGen.head ⟨e, he, hdir.symm⟩ ih
          exact hsymm (hbr e1)
      -- Walk from v0 to u1 avoiding e1: prove that for any z ≠ v0, ReachDel e1 v0 z implies M'.ReachDel none ⟨u2, hu2⟩ ⟨z, hz⟩!
      have hwalk_from_v0 : ∀ {z : V} (hr : M.ReachDel e1 v0 z) (hz : z ≠ v0),
          M'.ReachDel none ⟨u2, hu2⟩ ⟨z, hz⟩ := by
        intro z hr
        induction hr with
        | refl => intro hz; exact absurd rfl hz
        | @tail y z' h1 h2 ih =>
          intro hz'
          obtain ⟨e, he1, hdir⟩ := h2
          by_cases he2 : e = e2
          · subst he2
            rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · rcases hend2 with ⟨h2s, h2d⟩ | ⟨h2s, h2d⟩
              · have : z' = u2 := hd.symm.trans h2d
                subst this; exact Relation.ReflTransGen.refl
              · exact absurd (hd.symm.trans h2d) hz'
            · rcases hend2 with ⟨h2s, h2d⟩ | ⟨h2s, h2d⟩
              · exact absurd (hs.symm.trans h2s) hz'
              · have : z' = u2 := hs.symm.trans h2s
                subst this; exact Relation.ReflTransGen.refl
          · have hy : y ≠ v0 := by
              rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact (hout e he1 he2).1
              · exact (hout e he1 he2).2
            exact Relation.ReflTransGen.trans (ih hy)
              (hstep_lift hy hz' ⟨e, fun _ => Option.some_ne_none _, he1, he2, hdir⟩)
      have hsymm' : ∀ {a b : V'}, M'.ReachDel none a b → M'.ReachDel none b a := by
        intro a b hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          obtain ⟨e, he, hdir⟩ := hstep
          exact Relation.ReflTransGen.head ⟨e, he, hdir.symm⟩ ih
      exact hsymm' (hwalk_from_v0 hreach_v0_u1 hu1)
    | some e0 =>
      -- Need M'.ReachDel (some e0) ⟨M.src e0.1, _⟩ ⟨M.dst e0.1, _⟩!
      -- Map M.ReachDel e0.1 along vertices, jumping across v0 using `none` (u1 ↔ u2)!
      have hreach := hbr e0.1
      -- Prove for every z reachable from M.src e0.1 avoiding e0.1:
      -- if z ≠ v0, then M'.ReachDel (some e0) ⟨M.src e0.1, _⟩ ⟨z, hz⟩;
      -- if z = v0, then M'.ReachDel (some e0) ⟨M.src e0.1, _⟩ ⟨u1, hu1⟩ ∧ M'.ReachDel (some e0) ⟨M.src e0.1, _⟩ ⟨u2, hu2⟩!
      have hu1_u2 : M'.ReachDel (some e0) ⟨u1, hu1⟩ ⟨u2, hu2⟩ :=
        Relation.ReflTransGen.single ⟨none, by simp, Or.inl ⟨rfl, rfl⟩⟩
      have hu2_u1 : M'.ReachDel (some e0) ⟨u2, hu2⟩ ⟨u1, hu1⟩ :=
        Relation.ReflTransGen.single ⟨none, by simp, Or.inr ⟨rfl, rfl⟩⟩
      have hinv : ∀ {z : V}, M.ReachDel e0.1 (M.src e0.1) z →
          (∀ hz : z ≠ v0, M'.ReachDel (some e0) ⟨M.src e0.1, (hout e0.1 e0.2.1 e0.2.2).1⟩ ⟨z, hz⟩) ∧
          (z = v0 → M'.ReachDel (some e0) ⟨M.src e0.1, (hout e0.1 e0.2.1 e0.2.2).1⟩ ⟨u1, hu1⟩ ∧
                    M'.ReachDel (some e0) ⟨M.src e0.1, (hout e0.1 e0.2.1 e0.2.2).1⟩ ⟨u2, hu2⟩) := by
        intro z hr
        induction hr with
        | refl =>
          exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h (hout e0.1 e0.2.1 e0.2.2).1⟩
        | @tail y z' h1 h2 ih =>
          obtain ⟨e, he0, hdir⟩ := h2
          by_cases he1 : e = e1
          · subst he1
            rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hend1 with ⟨h1s, h1d⟩ | ⟨h1s, h1d⟩
            · have hy : y = v0 := hs.symm.trans h1s
              have hz : z' = u1 := hd.symm.trans h1d
              subst hz
              exact ⟨fun _ => (ih.2 hy).1, fun h => absurd h hu1⟩
            · have hy : y = u1 := hs.symm.trans h1s
              have hz : z' = v0 := hd.symm.trans h1d
              subst hy
              exact ⟨fun h => absurd hz h, fun _ => ⟨ih.1 hu1, Relation.ReflTransGen.trans (ih.1 hu1) hu1_u2⟩⟩
            · have hy : y = u1 := hd.symm.trans h1d
              have hz : z' = v0 := hs.symm.trans h1s
              subst hy
              exact ⟨fun h => absurd hz h, fun _ => ⟨ih.1 hu1, Relation.ReflTransGen.trans (ih.1 hu1) hu1_u2⟩⟩
            · have hy : y = v0 := hd.symm.trans h1d
              have hz : z' = u1 := hs.symm.trans h1s
              subst hz
              exact ⟨fun _ => (ih.2 hy).1, fun h => absurd h hu1⟩
          · by_cases he2 : e = e2
            · subst he2
              rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hend2 with ⟨h2s, h2d⟩ | ⟨h2s, h2d⟩
              · have hy : y = v0 := hs.symm.trans h2s
                have hz : z' = u2 := hd.symm.trans h2d
                subst hz
                exact ⟨fun _ => (ih.2 hy).2, fun h => absurd h hu2⟩
              · have hy : y = u2 := hs.symm.trans h2s
                have hz : z' = v0 := hd.symm.trans h2d
                subst hy
                exact ⟨fun h => absurd hz h, fun _ => ⟨Relation.ReflTransGen.trans (ih.1 hu2) hu2_u1, ih.1 hu2⟩⟩
              · have hy : y = u2 := hd.symm.trans h2d
                have hz : z' = v0 := hs.symm.trans h2s
                subst hy
                exact ⟨fun h => absurd hz h, fun _ => ⟨Relation.ReflTransGen.trans (ih.1 hu2) hu2_u1, ih.1 hu2⟩⟩
              · have hy : y = v0 := hd.symm.trans h2d
                have hz : z' = u2 := hs.symm.trans h2s
                subst hz
                exact ⟨fun _ => (ih.2 hy).2, fun h => absurd h hu2⟩
            · have hy : y ≠ v0 := by rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact (hout e he1 he2).1; exact (hout e he1 he2).2
              have hz : z' ≠ v0 := by rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact (hout e he1 he2).2; exact (hout e he1 he2).1
              refine ⟨fun _ => Relation.ReflTransGen.trans (ih.1 hy)
                (hstep_lift hy hz ⟨e, fun _ h => he0 (congrArg Subtype.val (Option.some.inj h)), he1, he2, hdir⟩),
                fun h => absurd h hz⟩
      exact (hinv hreach).1 (hout e0.1 e0.2.1 e0.2.2).2
  · rintro ⟨φ', hnz', hbal'⟩
    -- Lift φ' to M: give e1 flow moving u1 -> v0 of value φ' none, and e2 flow moving v0 -> u2 of value φ' none!
    let c : ZMod 5 := φ' none
    let val1 : ZMod 5 := if M.src e1 = v0 then -c else c
    let val2 : ZMod 5 := if M.src e2 = v0 then c else -c
    let φ : M.E → ZMod 5 := fun e =>
      if h1 : e = e1 then val1
      else if h2 : e = e2 then val2
      else φ' (some ⟨e, h1, h2⟩)
    refine ⟨φ, ?_, ?_⟩
    · intro e
      dsimp only [φ]
      split_ifs with h1 h2
      · dsimp only [val1]; split_ifs <;> [exact neg_ne_zero.mpr (hnz' none); exact hnz' none]
      · dsimp only [val2]; split_ifs <;> [exact hnz' none; exact neg_ne_zero.mpr (hnz' none)]
      · exact hnz' (some ⟨e, h1, h2⟩)
    · intro x
      have hsplit : ∀ f : M.E → ZMod 5,
          (∑ e : M.E, f e) = f e1 + f e2 + ∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, f e.1 := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e2⟩)]
        rw [← add_assoc]
        congr 1
        refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1,
          (Finset.mem_erase.mp he).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro ⟨e, h1, h2⟩ _; exact ⟨e, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ e⟩⟩, rfl⟩
        · intro _ _; rfl
      have hc1 : (if M.src e1 = x then φ e1 else 0) - (if M.dst e1 = x then φ e1 else 0) =
          (if u1 = x then c else 0) - (if v0 = x then c else 0) := by
        have hφ1 : φ e1 = val1 := by simp [φ]
        rw [hφ1]; dsimp only [val1]
        rcases hend1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd, if_pos rfl]; split_ifs <;> first | rfl | ring
        · rw [hs, hd, if_neg hu1]
      have hc2 : (if M.src e2 = x then φ e2 else 0) - (if M.dst e2 = x then φ e2 else 0) =
          (if v0 = x then c else 0) - (if u2 = x then c else 0) := by
        have hφ2 : φ e2 = val2 := by simp [φ, he12.symm]
        rw [hφ2]; dsimp only [val2]
        rcases hend2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd, if_pos rfl]
        · rw [hs, hd, if_neg hu2]; split_ifs <;> first | rfl | ring
      simp only [MGraph.netFlow]
      rw [hsplit (fun e => if M.src e = x then φ e else 0),
          hsplit (fun e => if M.dst e = x then φ e else 0)]
      have hcomb : (if M.src e1 = x then φ e1 else 0) + (if M.src e2 = x then φ e2 else 0) +
          (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = x then φ e.1 else 0) -
          ((if M.dst e1 = x then φ e1 else 0) + (if M.dst e2 = x then φ e2 else 0) +
          (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = x then φ e.1 else 0)) =
          ((if M.src e1 = x then φ e1 else 0) - (if M.dst e1 = x then φ e1 else 0)) +
          ((if M.src e2 = x then φ e2 else 0) - (if M.dst e2 = x then φ e2 else 0)) +
          ((∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = x then φ' (some e) else 0) -
           (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = x then φ' (some e) else 0)) := by
        have h1 : ∀ f : M.E → V,
            (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if f e.1 = x then φ e.1 else 0) =
            (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if f e.1 = x then φ' (some e) else 0) := by
          intro f; refine Finset.sum_congr rfl fun e _ => ?_; simp [φ, e.2.1, e.2.2]
        rw [h1 M.src, h1 M.dst]; ring
      rw [hcomb, hc1, hc2]
      by_cases hxv0 : x = v0
      · rw [hxv0]
        rw [if_neg hu1, if_neg hu2]
        have h0s : (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = v0 then φ' (some e) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2.1 e.2.2).1
        have h0d : (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = v0 then φ' (some e) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2.1 e.2.2).2
        rw [h0s, h0d]; ring
      · have h0 := hbal' ⟨x, hxv0⟩
        simp only [MGraph.netFlow, M', V', E', Fintype.sum_option, src', dst', Subtype.mk.injEq] at h0
        have : ((if u1 = x then c else 0) - (if v0 = x then c else 0)) +
            ((if v0 = x then c else 0) - (if u2 = x then c else 0)) +
            ((∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = x then φ' (some e) else 0) -
             (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = x then φ' (some e) else 0)) =
            ((if u1 = x then c else 0) + ∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = x then φ' (some e) else 0) -
            ((if u2 = x then c else 0) + ∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = x then φ' (some e) else 0) := by ring
        rw [this]; exact h0

-- 5. Contracting any subset S of vertices (deleting internal edges D) preserves bridgelessness.
private lemma bridgeless_of_contract {V : Type} [DecidableEq V] (M : MGraph V)
    (hbr : M.Bridgeless) (S : Finset V) (v0 : V) (hv0 : v0 ∈ S)
    (D : Finset M.E) (hD : ∀ e ∈ D, M.src e ∈ S ∧ M.dst e ∈ S) :
    let V' := {v : V // v ∉ S ∨ v = v0}
    let proj : V → V' := fun v => if h : v ∈ S then ⟨v0, Or.inr rfl⟩ else ⟨v, Or.inl h⟩
    let M' : MGraph V' := ⟨{e : M.E // e ∉ D}, fun e => proj (M.src e.1), fun e => proj (M.dst e.1)⟩
    M'.Bridgeless := by
  intro V' proj M' ⟨e, he⟩
  have hl : ∀ {a b : V}, M.ReachDel e a b → M'.ReachDel ⟨e, he⟩ (proj a) (proj b) := by
    intro a b hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨e', he'e, hdir⟩ := hstep
      by_cases he'D : e' ∈ D
      · obtain ⟨hs, hd⟩ := hD e' he'D
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : proj (M.src e') = proj (M.dst e') := by simp [proj, hs, hd]
          rwa [← this]
        · have : proj (M.dst e') = proj (M.src e') := by simp [proj, hs, hd]
          rwa [← this]
      · refine Relation.ReflTransGen.tail ih ⟨⟨e', he'D⟩, fun h => he'e (congrArg Subtype.val h), ?_⟩
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simp [M', h1], by simp [M', h2]⟩
        · exact Or.inr ⟨by simp [M', h1], by simp [M', h2]⟩
  exact hl (hbr e)

-- 6. Unified k-cycle contraction lifting (k ∈ {2, 3, 4}) for ZMod 5 flows.
private lemma lift_cycle_contract {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (v : Fin k → V) (hv_inj : Function.Injective v)
    (cyc : Fin k → M.E) (hcyc_inj : Function.Injective cyc)
    (hcyc_ends : ∀ i : Fin k,
      (M.src (cyc i) = v i ∧ M.dst (cyc i) = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ∨
      (M.src (cyc i) = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ∧ M.dst (cyc i) = v i)) :
    let S : Finset V := Finset.univ.image v
    let D : Finset M.E := Finset.univ.image cyc
    let V' := {x : V // x ∉ S ∨ x = v ⟨0, by omega⟩}
    let proj : V → V' := fun x => if h : x ∈ S then ⟨v ⟨0, by omega⟩, Or.inr rfl⟩ else ⟨x, Or.inl h⟩
    let M' : MGraph V' := ⟨{e : M.E // e ∉ D}, fun e => proj (M.src e.1), fun e => proj (M.dst e.1)⟩
    M'.HasZ5Flow → M.HasZ5Flow := by
  intro S D V' proj M' ⟨φ', hnz', hbal'⟩
  let imb (x : V) : ZMod 5 :=
    (∑ e : {e : M.E // e ∉ D}, if M.src e.1 = x then φ' e else 0) -
    (∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = x then φ' e else 0)
  have himb_out : ∀ x : V, x ∉ S → imb x = 0 := by
    intro x hx
    have h0 := hbal' ⟨x, Or.inl hx⟩
    have hsrc : ∀ e : {e : M.E // e ∉ D}, (proj (M.src e.1) = ⟨x, Or.inl hx⟩) ↔ M.src e.1 = x := by
      intro e
      by_cases hs : M.src e.1 ∈ S
      · simp only [proj, dif_pos hs, V', Subtype.mk.injEq]
        exact ⟨fun h => False.elim (hx (by rw [← h]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)),
               fun h => False.elim (hx (by rw [← h]; exact hs))⟩
      · simp only [proj, dif_neg hs, V', Subtype.mk.injEq]
    have hdst : ∀ e : {e : M.E // e ∉ D}, (proj (M.dst e.1) = ⟨x, Or.inl hx⟩) ↔ M.dst e.1 = x := by
      intro e
      by_cases hd : M.dst e.1 ∈ S
      · simp only [proj, dif_pos hd, V', Subtype.mk.injEq]
        exact ⟨fun h => False.elim (hx (by rw [← h]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)),
               fun h => False.elim (hx (by rw [← h]; exact hd))⟩
      · simp only [proj, dif_neg hd, V', Subtype.mk.injEq]
    simpa only [imb, MGraph.netFlow, M', hsrc, hdst] using h0
  have himb_sum : (∑ i : Fin k, imb (v i)) = 0 := by
    have h0 := hbal' ⟨v ⟨0, by omega⟩, Or.inr rfl⟩
    have hv0_mem : v ⟨0, by omega⟩ ∈ S := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hproj_v0 : ∀ y : V, (proj y = ⟨v ⟨0, by omega⟩, Or.inr rfl⟩) ↔ y ∈ S := by
      intro y
      by_cases hy : y ∈ S
      · simp [proj, dif_pos hy, hy]
      · simp only [proj, dif_neg hy, V', Subtype.mk.injEq, hy, iff_false]
        intro h; rw [h] at hy; exact hy hv0_mem
    have hsum_ind : ∀ f : {e : M.E // e ∉ D} → V,
        (∑ i : Fin k, ∑ e : {e : M.E // e ∉ D}, if f e = v i then φ' e else 0) =
        (∑ e : {e : M.E // e ∉ D}, if f e ∈ S then φ' e else 0) := by
      intro f
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hf : f e ∈ S
      · obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hf
        rw [if_pos hf, Finset.sum_eq_single i0]
        · simp [hi0]
        · intro i _ hne; rw [if_neg (fun h => hne (hv_inj (hi0.trans h).symm))]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · rw [if_neg hf]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg (fun h => hf (by rw [h]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))]
    simp only [imb, Finset.sum_sub_distrib, hsum_ind]
    simpa only [MGraph.netFlow, M', hproj_v0] using h0
  let imbN (r : ℕ) : ZMod 5 := if hr : r < k then imb (v ⟨r, hr⟩) else 0
  let p : ℕ → ZMod 5 := fun j => -(∑ r ∈ Finset.range j, imbN (r + 1))
  have hex_t : ∃ t : ZMod 5, ∀ i : Fin k, t + p i.val ≠ 0 := by
    let bad : Finset (ZMod 5) := Finset.univ.image (fun i : Fin k => -p i.val)
    have hbad_lt : bad.card < (Finset.univ : Finset (ZMod 5)).card := by
      have h1 : bad.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin, ZMod.card] at h1 ⊢
      omega
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    refine ⟨t, fun i h0 => ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)⟩
    linear_combination -h0
  obtain ⟨t, ht⟩ := hex_t
  let cycVal (i : Fin k) : ZMod 5 :=
    if M.src (cyc i) = v i ∧ M.dst (cyc i) = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    then t + p i.val else -(t + p i.val)
  let φ : M.E → ZMod 5 := fun e =>
    if h : e ∈ D then cycVal (Classical.choose (Finset.mem_image.mp h)) else φ' ⟨e, h⟩
  have hφ_cyc : ∀ i : Fin k, φ (cyc i) = cycVal i := by
    intro i
    have hmem : cyc i ∈ D := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [φ, dif_pos hmem]
    congr 1
    exact hcyc_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  have hφ_out : ∀ e : M.E, (h : e ∉ D) → φ e = φ' ⟨e, h⟩ := by
    intro e h; simp [φ, dif_neg h]
  refine ⟨φ, ?_, ?_⟩
  · intro e
    by_cases h : e ∈ D
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      rw [hφ_cyc i]; dsimp only [cycVal]
      split_ifs <;> [exact ht i; exact neg_ne_zero.mpr (ht i)]
    · rw [hφ_out e h]; exact hnz' ⟨e, h⟩
  · intro x
    have hsplit : M.netFlow φ x = imb x +
        ((∑ i : Fin k, if M.src (cyc i) = x then cycVal i else 0) -
         (∑ i : Fin k, if M.dst (cyc i) = x then cycVal i else 0)) := by
      have hsum_split : ∀ g : M.E → ZMod 5,
          (∑ e : M.E, g e) = (∑ e : {e : M.E // e ∉ D}, g e.1) + (∑ i : Fin k, g (cyc i)) := by
        intro g
        have h1 : (∑ e : M.E, g e) = (∑ e ∈ Dᶜ, g e) + (∑ e ∈ D, g e) := by
          rw [add_comm, Finset.sum_add_sum_compl]
        rw [h1]; congr 1
        · refine Finset.sum_bij (fun e he => ⟨e, Finset.mem_compl.mp he⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_compl.mpr he, rfl⟩
          · intro _ _; rfl
        · dsimp only [D]; rw [Finset.sum_image (fun a _ b _ h => hcyc_inj h)]
      simp only [MGraph.netFlow, imb]
      rw [hsum_split (fun e => if M.src e = x then φ e else 0),
          hsum_split (fun e => if M.dst e = x then φ e else 0)]
      have h1 : ∀ f : M.E → V,
          (∑ e : {e : M.E // e ∉ D}, if f e.1 = x then φ e.1 else 0) =
          (∑ e : {e : M.E // e ∉ D}, if f e.1 = x then φ' e else 0) := by
        intro f; refine Finset.sum_congr rfl fun e _ => ?_; rw [hφ_out e.1 e.2]
      have h2 : ∀ f : M.E → V,
          (∑ i : Fin k, if f (cyc i) = x then φ (cyc i) else 0) =
          (∑ i : Fin k, if f (cyc i) = x then cycVal i else 0) := by
        intro f; refine Finset.sum_congr rfl fun i _ => ?_; rw [hφ_cyc i]
      rw [h1 M.src, h1 M.dst, h2 M.src, h2 M.dst]; ring
    rw [hsplit]
    have hcyc_contrib : ∀ i : Fin k,
        (if M.src (cyc i) = x then cycVal i else 0) - (if M.dst (cyc i) = x then cycVal i else 0) =
        (if v i = x then (t + p i.val) else 0) -
        (if v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = x then (t + p i.val) else 0) := by
      intro i
      have hne_end : v i ≠ v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        intro h; have := Fin.mk.inj (hv_inj h)
        by_cases hlast : i.val + 1 = k
        · rw [hlast, Nat.mod_self] at this; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      dsimp only [cycVal]
      rcases hcyc_ends i with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · rw [hs, hd]; simp only [and_self, ↓reduceIte]
      · have hcond : ¬ (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = v i ∧
            v i = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := fun ⟨h1, _⟩ => hne_end h1.symm
        rw [hs, hd]; simp only [hcond, ↓reduceIte]
        split_ifs <;> first | rfl | ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hcyc_contrib]
    rw [Finset.sum_sub_distrib]
    by_cases hxS : x ∈ S
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
      have hsum1 : (∑ i : Fin k, if v i = v j then t + p i.val else 0) = t + p j.val := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; rw [if_neg (fun h => hne (hv_inj h))]
        · intro h; exact absurd (Finset.mem_univ j) h
      let prev : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      have hprev_succ : (prev.val + 1) % k = j.val := by
        dsimp only [prev]
        by_cases hj0 : j.val = 0
        · rw [hj0]; simp only [zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          rw [show k - 1 + 1 = k by omega, Nat.mod_self]
        · have : (j.val + k - 1) % k = j.val - 1 := by
            rw [show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      have hsum2 : (∑ i : Fin k, if v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = v j then t + p i.val else 0) =
          t + p prev.val := by
        rw [Finset.sum_eq_single prev]
        · simp [hprev_succ]
        · intro i _ hne
          rw [if_neg]; intro h
          have heq : (i.val + 1) % k = j.val := Fin.mk.inj (hv_inj h)
          apply hne; apply Fin.ext; dsimp only [prev]
          by_cases hj0 : j.val = 0
          · have : i.val = k - 1 := by
              by_cases hl : i.val + 1 = k
              · omega
              · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
            rw [hj0]; simp only [zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; exact this
          · have : i.val + 1 < k := by
              by_contra hge; have : i.val + 1 = k := by omega
              rw [this, Nat.mod_self] at heq; omega
            rw [Nat.mod_eq_of_lt this] at heq
            have hp : (j.val + k - 1) % k = j.val - 1 := by
              rw [show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        · intro h; exact absurd (Finset.mem_univ prev) h
      rw [hsum1, hsum2]
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hp0 : p j.val = 0 := by rw [hj0]; simp [p]
        have hprev_val : prev.val = k - 1 := by
          dsimp only [prev]; rw [hj0]; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
        have hsum_range : (∑ r ∈ Finset.range k, imbN r) = 0 := by
          have h1 : (∑ r ∈ Finset.range k, imbN r) = ∑ i : Fin k, imb (v i) := by
            rw [← Fin.sum_univ_eq_sum_range imbN k]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [imbN, i.isLt]
          rw [h1, himb_sum]
        have hsplit0 : (∑ r ∈ Finset.range k, imbN r) = (∑ r ∈ Finset.range (k - 1), imbN (r + 1)) + imbN 0 := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, Finset.sum_range_succ']
        have hp_last : p (k - 1) = imb (v ⟨0, by omega⟩) := by
          have h0_eq : imbN 0 = imb (v ⟨0, by omega⟩) := by simp [imbN, show 0 < k by omega]
          dsimp only [p]
          linear_combination -hsum_range + hsplit0 + h0_eq
        rw [hprev_val, hp0, hp_last, ← hj_eq]; ring
      · have hjlt := j.isLt
        have hprev_val : prev.val = j.val - 1 := by
          dsimp only [prev]
          rw [show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hp_step : p j.val = p (j.val - 1) - imb (v j) := by
          have hjeq : j.val = (j.val - 1) + 1 := by omega
          dsimp only [p]
          conv_lhs => rw [hjeq, Finset.sum_range_succ]
          have himb_j : imbN ((j.val - 1) + 1) = imb (v j) := by
            simp only [imbN, dif_pos (show (j.val - 1) + 1 < k by omega)]
            have hfin : (⟨(j.val - 1) + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
            rw [hfin]
          rw [himb_j]; ring
        rw [hprev_val, hp_step]; ring
    · rw [himb_out x hxS]
      have h0a : (∑ i : Fin k, if v i = x then t + p i.val else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (fun h => hxS (by rw [← h]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      have h0b : (∑ i : Fin k, if v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = x then t + p i.val else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (fun h => hxS (by rw [← h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      rw [h0a, h0b]; ring

-- 7. Petersen graph explicit ZMod 5 flow (for any simple, cubic, girth >= 5 graph on 10 vertices).
private def petFlow : Fin 10 → Fin 10 → ZMod 5
  | ⟨1, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 4 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨4, _⟩ => 1 | ⟨4, _⟩, ⟨1, _⟩ => 4
  | ⟨1, _⟩, ⟨5, _⟩ => 1 | ⟨5, _⟩, ⟨1, _⟩ => 4
  | ⟨2, _⟩, ⟨6, _⟩ => 3 | ⟨6, _⟩, ⟨2, _⟩ => 2
  | ⟨2, _⟩, ⟨7, _⟩ => 4 | ⟨7, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨8, _⟩ => 4 | ⟨8, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨9, _⟩ => 2 | ⟨9, _⟩, ⟨3, _⟩ => 3
  | ⟨4, _⟩, ⟨6, _⟩ => 3 | ⟨6, _⟩, ⟨4, _⟩ => 2
  | ⟨4, _⟩, ⟨8, _⟩ => 3 | ⟨8, _⟩, ⟨4, _⟩ => 2
  | ⟨5, _⟩, ⟨7, _⟩ => 4 | ⟨7, _⟩, ⟨5, _⟩ => 1
  | ⟨5, _⟩, ⟨9, _⟩ => 2 | ⟨9, _⟩, ⟨5, _⟩ => 3
  | ⟨6, _⟩, ⟨9, _⟩ => 1 | ⟨9, _⟩, ⟨6, _⟩ => 4
  | ⟨7, _⟩, ⟨8, _⟩ => 3 | ⟨8, _⟩, ⟨7, _⟩ => 2
  | _, _ => 0

private lemma petFlow_anti : ∀ i j : Fin 10, petFlow j i = -petFlow i j := by decide
private lemma petFlow_bal : ∀ i : Fin 10, ∑ j : Fin 10, petFlow i j = 0 := by decide
private lemma petFlow_deg : ∀ i : Fin 10, (Finset.univ.filter fun j : Fin 10 => petFlow i j ≠ 0).card = 3 := by decide
private lemma petFlow_nz_cases : ∀ i j : Fin 10, petFlow i j ≠ 0 →
    (i, j) ∈ ([((0 : Fin 10), (1 : Fin 10)), (1, 0), (0, 2), (2, 0),
      (0, 3), (3, 0), (1, 4), (4, 1), (1, 5), (5, 1), (2, 6), (6, 2),
      (2, 7), (7, 2), (3, 8), (8, 3), (3, 9), (9, 3), (4, 6), (6, 4),
      (4, 8), (8, 4), (5, 7), (7, 5), (5, 9), (9, 5), (6, 9), (9, 6),
      (7, 8), (8, 7)] : List (Fin 10 × Fin 10)) := by decide

private lemma has_neighbors_in_other_layers
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {v0 a a' a'' b b' p1 p2 q1 q2 : V}
    (hv_a : G.Adj v0 a) (hv_a' : G.Adj v0 a') (hv_a'' : G.Adj v0 a'')
    (ha_b : G.Adj a b) (ha_b' : G.Adj a b')
    (ha'_p1 : G.Adj a' p1) (ha'_p2 : G.Adj a' p2)
    (ha''_q1 : G.Adj a'' q1) (ha''_q2 : G.Adj a'' q2)
    (h_ne_aa' : a ≠ a') (h_ne_aa'' : a ≠ a'')
    (h_ne_bv0 : b ≠ v0) (h_ne_ba' : b ≠ a') (h_ne_ba'' : b ≠ a'')
    (h_ne_p1p2 : p1 ≠ p2) (h_ne_q1q2 : q1 ≠ q2)
    (hcov : ∀ w : V, w ∈ ({v0, a, a', a'', b, b', p1, p2, q1, q2} : Finset V)) :
    (G.Adj b p1 ∨ G.Adj b p2) ∧ (G.Adj b q1 ∨ G.Adj b q2) := by
  have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr ha_b.symm
  have hcard : ((G.neighborFinset b).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha_mem, card_neighborFinset_eq_degree, hreg b]
  obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.mp hcard
  have hsub : ∀ z ∈ (G.neighborFinset b).erase a, z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2 := by
    intro z hz
    have hza : z ≠ a := (Finset.mem_erase.mp hz).1
    have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp (Finset.mem_erase.mp hz).2
    have hmem := hcov z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h
    · rw [h] at hbz; exact False.elim (hno3 v0 a b hv_a ha_b hbz)
    · exact False.elim (hza h)
    · rw [h] at hbz
      rcases hno4 v0 a b a' hv_a ha_b hbz hv_a'.symm with h' | h'
      · exact False.elim (h_ne_bv0 h'.symm)
      · exact False.elim (h_ne_aa' h')
    · rw [h] at hbz
      rcases hno4 v0 a b a'' hv_a ha_b hbz hv_a''.symm with h' | h'
      · exact False.elim (h_ne_bv0 h'.symm)
      · exact False.elim (h_ne_aa'' h')
    · rw [h] at hbz; exact False.elim (G.ne_of_adj hbz rfl)
    · rw [h] at hbz; exact False.elim (hno3 a b b' ha_b hbz ha_b'.symm)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hu_mem : u ∈ (G.neighborFinset b).erase a := by rw [heq]; simp
  have hw_mem : w ∈ (G.neighborFinset b).erase a := by rw [heq]; simp
  have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp (Finset.mem_erase.mp hu_mem).2
  have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (Finset.mem_erase.mp hw_mem).2
  have hnot_both_p : ¬ (G.Adj b p1 ∧ G.Adj b p2) := by
    rintro ⟨h1, h2⟩
    rcases hno4 a' p1 b p2 ha'_p1 h1.symm h2 ha'_p2.symm with h | h
    · exact h_ne_ba' h.symm
    · exact h_ne_p1p2 h
  have hnot_both_q : ¬ (G.Adj b q1 ∧ G.Adj b q2) := by
    rintro ⟨h1, h2⟩
    rcases hno4 a'' q1 b q2 ha''_q1 h1.symm h2 ha''_q2.symm with h | h
    · exact h_ne_ba'' h.symm
    · exact h_ne_q1q2 h
  rcases hsub u hu_mem with hu | hu | hu | hu <;>
    rcases hsub w hw_mem with hw | hw | hw | hw
  · exact False.elim (huw (hu.trans hw.symm))
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_p ⟨hbu, hbw⟩)
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbu, Or.inl hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbu, Or.inr hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_p ⟨hbw, hbu⟩)
  · exact False.elim (huw (hu.trans hw.symm))
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbu, Or.inl hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbu, Or.inr hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbw, Or.inl hbu⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbw, Or.inl hbu⟩
  · exact False.elim (huw (hu.trans hw.symm))
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_q ⟨hbu, hbw⟩)
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbw, Or.inr hbu⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbw, Or.inr hbu⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_q ⟨hbw, hbu⟩)
  · exact False.elim (huw (hu.trans hw.symm))

-- Explicit ZMod 5 flow on any simple multigraph with min degree >= 3, girth >= 5, |V| <= 10 (i.e. Petersen).
private lemma petersen_mgraph_z5flow {V : Type} [Fintype V] [DecidableEq V]
    (M : MGraph V) (hcard : Fintype.card V ≤ 10)
    (hnl : ∀ e : M.E, M.src e ≠ M.dst e)
    (hsimple : ∀ e1 e2 : M.E, (M.src e1 = M.src e2 ∧ M.dst e1 = M.dst e2) ∨
      (M.src e1 = M.dst e2 ∧ M.dst e1 = M.src e2) → e1 = e2)
    (hdeg3 : ∀ v : V, 3 ≤ (M.incEdges v).card)
    (hno3 : ∀ a b c : V, M.HasEdge a b → M.HasEdge b c → ¬ M.HasEdge c a)
    (hno4 : ∀ a x b y : V, M.HasEdge a x → M.HasEdge x b → M.HasEdge b y → M.HasEdge y a → a = b ∨ x = y) :
    M.HasZ5Flow := by
  classical
  by_cases hemp : IsEmpty V
  · refine ⟨fun e => False.elim (hemp.false (M.src e)),
      fun e => False.elim (hemp.false (M.src e)), fun v => False.elim (hemp.false v)⟩
  rw [not_isEmpty_iff] at hemp
  let G : SimpleGraph V :=
    { Adj := fun u v => M.HasEdge u v
      symm := ⟨fun _ _ h => let ⟨e, he⟩ := h; ⟨e, he.symm⟩⟩
      loopless := ⟨fun u h => by obtain ⟨e, he⟩ := h; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hnl e (h1.trans h2.symm)⟩ }
  have hdeg_eq : ∀ v : V, G.degree v = (M.incEdges v).card := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => Classical.choose ((G.mem_neighborFinset v w).mp hw)) ?_ ?_ ?_
    · intro w hw
      have hspec := Classical.choose_spec ((G.mem_neighborFinset v w).mp hw)
      simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · intro w1 hw1 w2 hw2 heq
      have h1 := Classical.choose_spec ((G.mem_neighborFinset v w1).mp hw1)
      have h2 := Classical.choose_spec ((G.mem_neighborFinset v w2).mp hw2)
      rw [← heq] at h2
      rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact b1.symm.trans b2
      · exact absurd (a1.trans b2.symm) (hnl _)
      · exact absurd (a2.trans b1.symm) (hnl _)
      · exact a1.symm.trans a2
    · intro e he
      simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with hs | hd
      · refine ⟨M.dst e, (G.mem_neighborFinset v (M.dst e)).mpr ⟨e, Or.inl ⟨hs, rfl⟩⟩, ?_⟩
        have hspec := Classical.choose_spec ((G.mem_neighborFinset v (M.dst e)).mp
          ((G.mem_neighborFinset v (M.dst e)).mpr ⟨e, Or.inl ⟨hs, rfl⟩⟩))
        apply hsimple
        rcases hspec with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.trans hs.symm, b⟩
        · exact Or.inr ⟨a, b.trans hs.symm⟩
      · refine ⟨M.src e, (G.mem_neighborFinset v (M.src e)).mpr ⟨e, Or.inr ⟨rfl, hd⟩⟩, ?_⟩
        have hspec := Classical.choose_spec ((G.mem_neighborFinset v (M.src e)).mp
          ((G.mem_neighborFinset v (M.src e)).mpr ⟨e, Or.inr ⟨rfl, hd⟩⟩))
        apply hsimple
        rcases hspec with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr ⟨a.trans hd.symm, b⟩
        · exact Or.inl ⟨a, b.trans hd.symm⟩
  -- Every vertex has degree exactly 3 (else 1 + d + 2d >= 13 > 10)!
  have hreg : ∀ v : V, G.degree v = 3 := by
    intro v
    have hge3 : 3 ≤ G.degree v := by rw [hdeg_eq]; exact hdeg3 v
    by_contra hne3
    have hge4 : 4 ≤ G.degree v := by omega
    -- Count: {v} ∪ N(v) ∪ ⋃_{a ∈ N(v)} (N(a) \ {v}) are all pairwise disjoint!
    have hdisj_v : ∀ a ∈ G.neighborFinset v, v ∉ G.neighborFinset v ∧
        ∀ b ∈ (G.neighborFinset a).erase v, b ≠ v ∧ b ∉ G.neighborFinset v := by
      intro a ha
      have hva : G.Adj v a := (G.mem_neighborFinset _ _).mp ha
      refine ⟨by simp [SimpleGraph.mem_neighborFinset], fun b hb => ?_⟩
      have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
      have hab : G.Adj a b := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb).2
      exact ⟨hbv, fun hbv' => hno3 v a b hva hab ((G.mem_neighborFinset _ _).mp hbv').symm⟩
    have hdisj_pair : (G.neighborFinset v : Set V).PairwiseDisjoint (fun a => (G.neighborFinset a).erase v) := by
      intro a1 ha1 a2 ha2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have hbv : b ≠ v := (Finset.mem_erase.mp hb1).1
      have hv1 : G.Adj v a1 := (G.mem_neighborFinset _ _).mp ha1
      have hv2 : G.Adj v a2 := (G.mem_neighborFinset _ _).mp ha2
      have h1b : G.Adj a1 b := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb1).2
      have h2b : G.Adj a2 b := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb2).2
      rcases hno4 v a1 b a2 hv1 h1b h2b.symm hv2.symm with h | h
      · exact hbv h.symm
      · exact hne h
    let L2 : Finset V := (G.neighborFinset v).biUnion fun a => (G.neighborFinset a).erase v
    have hL2_card : 2 * G.degree v ≤ L2.card := by
      rw [Finset.card_biUnion hdisj_pair]
      have hterm : ∀ a ∈ G.neighborFinset v, 2 ≤ ((G.neighborFinset a).erase v).card := by
        intro a ha
        have hva : G.Adj v a := (G.mem_neighborFinset _ _).mp ha
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hva.symm),
          card_neighborFinset_eq_degree, hdeg_eq]
        have := hdeg3 a; omega
      have := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree] at this
      omega
    have hdisj_12 : Disjoint (insert v (G.neighborFinset v)) L2 := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb2
      obtain ⟨_, hnb⟩ := hdisj_v a ha
      simp only [Finset.mem_insert] at hb1
      rcases hb1 with rfl | hbN
      · exact (hnb b hba).1 rfl
      · exact (hnb b hba).2 hbN
    have hcard_tot := Finset.card_le_univ (insert v (G.neighborFinset v) ∪ L2)
    rw [Finset.card_union_of_disjoint hdisj_12,
      Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      card_neighborFinset_eq_degree] at hcard_tot
    omega
  -- Now run our Petersen decomposition!
  obtain ⟨v0⟩ := hemp
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, heq0⟩ :=
    Finset.card_eq_three.mp (show (G.neighborFinset v0).card = 3 by rw [card_neighborFinset_eq_degree, hreg v0])
  have hv_a1 : G.Adj v0 a1 := (G.mem_neighborFinset v0 a1).mp (by rw [heq0]; simp)
  have hv_a2 : G.Adj v0 a2 := (G.mem_neighborFinset v0 a2).mp (by rw [heq0]; simp)
  have hv_a3 : G.Adj v0 a3 := (G.mem_neighborFinset v0 a3).mp (by rw [heq0]; simp)
  have hcard1 : ((G.neighborFinset a1).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a1 v0).mpr hv_a1.symm), card_neighborFinset_eq_degree, hreg a1]
  have hcard2 : ((G.neighborFinset a2).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a2 v0).mpr hv_a2.symm), card_neighborFinset_eq_degree, hreg a2]
  have hcard3 : ((G.neighborFinset a3).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a3 v0).mpr hv_a3.symm), card_neighborFinset_eq_degree, hreg a3]
  obtain ⟨b11, b12, hb1, heq1⟩ := Finset.card_eq_two.mp hcard1
  obtain ⟨b21, b22, hb2, heq2⟩ := Finset.card_eq_two.mp hcard2
  obtain ⟨b31, b32, hb3, heq3⟩ := Finset.card_eq_two.mp hcard3
  have get_b : ∀ {a x y : V}, ((G.neighborFinset a).erase v0) = {x, y} →
      x ≠ v0 ∧ y ≠ v0 ∧ G.Adj a x ∧ G.Adj a y := by
    intro a x y h
    have hx : x ∈ (G.neighborFinset a).erase v0 := by rw [h]; simp
    have hy : y ∈ (G.neighborFinset a).erase v0 := by rw [h]; simp
    exact ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1,
      (G.mem_neighborFinset a x).mp (Finset.mem_erase.mp hx).2,
      (G.mem_neighborFinset a y).mp (Finset.mem_erase.mp hy).2⟩
  obtain ⟨hb11_v0, hb12_v0, ha1_b11, ha1_b12⟩ := get_b heq1
  obtain ⟨hb21_v0, hb22_v0, ha2_b21, ha2_b22⟩ := get_b heq2
  obtain ⟨hb31_v0, hb32_v0, ha3_b31, ha3_b32⟩ := get_b heq3
  have ne_va : ∀ {a : V}, G.Adj v0 a → v0 ≠ a := fun h => h.ne
  have ne_ab_same : ∀ {a b : V}, G.Adj a b → a ≠ b := fun h => h.ne
  have ne_ab_diff : ∀ {a a' b : V}, G.Adj v0 a → G.Adj v0 a' → G.Adj a b → a' ≠ b := by
    intro a a' b h1 h2 h3 h; subst h; exact hno3 v0 a a' h1 h3 h2.symm
  have ne_bb_diff : ∀ {a a' b b' : V}, G.Adj v0 a → G.Adj v0 a' → a ≠ a' →
      G.Adj a b → G.Adj a' b' → b ≠ v0 → b ≠ b' := by
    intro a a' b b' h1 h2 haa' h3 h4 hbv0 h; subst h
    rcases hno4 v0 a b a' h1 h3 h4.symm h2.symm with h' | h'
    · exact hbv0 h'.symm
    · exact haa' h'
  have h10_nodup : [v0, a1, a2, a3, b11, b12, b21, b22, b31, b32].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨ne_va hv_a1, ne_va hv_a2, ne_va hv_a3, hb11_v0.symm, hb12_v0.symm,
        hb21_v0.symm, hb22_v0.symm, hb31_v0.symm, hb32_v0.symm⟩,
      ⟨ha12, ha13, ne_ab_same ha1_b11, ne_ab_same ha1_b12,
        ne_ab_diff hv_a2 hv_a1 ha2_b21, ne_ab_diff hv_a2 hv_a1 ha2_b22,
        ne_ab_diff hv_a3 hv_a1 ha3_b31, ne_ab_diff hv_a3 hv_a1 ha3_b32⟩,
      ⟨ha23, ne_ab_diff hv_a1 hv_a2 ha1_b11, ne_ab_diff hv_a1 hv_a2 ha1_b12,
        ne_ab_same ha2_b21, ne_ab_same ha2_b22,
        ne_ab_diff hv_a3 hv_a2 ha3_b31, ne_ab_diff hv_a3 hv_a2 ha3_b32⟩,
      ⟨ne_ab_diff hv_a1 hv_a3 ha1_b11, ne_ab_diff hv_a1 hv_a3 ha1_b12,
        ne_ab_diff hv_a2 hv_a3 ha2_b21, ne_ab_diff hv_a2 hv_a3 ha2_b22,
        ne_ab_same ha3_b31, ne_ab_same ha3_b32⟩,
      ⟨hb1, ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_b21 hb11_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_b22 hb11_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_b31 hb11_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_b32 hb11_v0⟩,
      ⟨ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_b21 hb12_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_b22 hb12_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_b31 hb12_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_b32 hb12_v0⟩,
      ⟨hb2, ne_bb_diff hv_a2 hv_a3 ha23 ha2_b21 ha3_b31 hb21_v0,
        ne_bb_diff hv_a2 hv_a3 ha23 ha2_b21 ha3_b32 hb21_v0⟩,
      ⟨ne_bb_diff hv_a2 hv_a3 ha23 ha2_b22 ha3_b31 hb22_v0,
        ne_bb_diff hv_a2 hv_a3 ha23 ha2_b22 ha3_b32 hb22_v0⟩,
      hb3⟩
  let L0 : List V := [v0, a1, a2, a3, b11, b12, b21, b22, b31, b32]
  have hU_card : L0.toFinset.card = 10 := by rw [List.toFinset_card_of_nodup h10_nodup]; rfl
  have hU_univ : L0.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
  have hcov1 : ∀ w : V, w ∈ ({v0, a1, a2, a3, b11, b12, b21, b22, b31, b32} : Finset V) := by
    intro w; have hw : w ∈ L0.toFinset := by rw [hU_univ]; exact Finset.mem_univ w
    simpa [L0] using List.mem_toFinset.mp hw
  have hb11_nbr := has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a1 hv_a2 hv_a3 ha1_b11 ha1_b12 ha2_b21 ha2_b22 ha3_b31 ha3_b32
    ha12 ha13 hb11_v0 (ne_ab_diff hv_a1 hv_a2 ha1_b11).symm (ne_ab_diff hv_a1 hv_a3 ha1_b11).symm
    hb2 hb3 hcov1
  have hex_x : ∃ x x' : V, x ≠ x' ∧ ({x, x'} : Finset V) = {b21, b22} ∧ G.Adj a2 x ∧ G.Adj a2 x' ∧ G.Adj b11 x := by
    rcases hb11_nbr.1 with h | h
    · exact ⟨b21, b22, hb2, rfl, ha2_b21, ha2_b22, h⟩
    · exact ⟨b22, b21, hb2.symm, Finset.pair_comm _ _, ha2_b22, ha2_b21, h⟩
  have hex_y : ∃ y y' : V, y ≠ y' ∧ ({y, y'} : Finset V) = {b31, b32} ∧ G.Adj a3 y ∧ G.Adj a3 y' ∧ G.Adj b11 y := by
    rcases hb11_nbr.2 with h | h
    · exact ⟨b31, b32, hb3, rfl, ha3_b31, ha3_b32, h⟩
    · exact ⟨b32, b31, hb3.symm, Finset.pair_comm _ _, ha3_b32, ha3_b31, h⟩
  obtain ⟨x, x', hxx', hpair_x, ha2_x, ha2_x', hb11_x⟩ := hex_x
  obtain ⟨y, y', hyy', hpair_y, ha3_y, ha3_y', hb11_y⟩ := hex_y
  have hx_v0 : x ≠ v0 := by
    have : x ∈ ({b21, b22} : Finset V) := by rw [← hpair_x]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hx'_v0 : x' ≠ v0 := by
    have : x' ∈ ({b21, b22} : Finset V) := by rw [← hpair_x]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hy_v0 : y ≠ v0 := by
    have : y ∈ ({b31, b32} : Finset V) := by rw [← hpair_y]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hy'_v0 : y' ≠ v0 := by
    have : y' ∈ ({b31, b32} : Finset V) := by rw [← hpair_y]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hcov_xy : ∀ w : V, w ∈ ({v0, a1, a2, a3, b11, b12, x, x', y, y'} : Finset V) := by
    intro w; have hw := hcov1 w
    have hx_mem : ∀ z : V, z = b21 ∨ z = b22 → z = x ∨ z = x' := by
      intro z hz; have h1 : z ∈ ({b21, b22} : Finset V) := by simpa using hz
      rw [← hpair_x] at h1; simpa using h1
    have hy_mem : ∀ z : V, z = b31 ∨ z = b32 → z = y ∨ z = y' := by
      intro z hz; have h1 : z ∈ ({b31, b32} : Finset V) := by simpa using hz
      rw [← hpair_y] at h1; simpa using h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · rcases hx_mem w (Or.inl rfl) with h | h <;> simp [h]
    · rcases hx_mem w (Or.inr rfl) with h | h <;> simp [h]
    · rcases hy_mem w (Or.inl rfl) with h | h <;> simp [h]
    · rcases hy_mem w (Or.inr rfl) with h | h <;> simp [h]
  have hcov_b12 : ∀ w : V, w ∈ ({v0, a1, a2, a3, b12, b11, x, x', y, y'} : Finset V) := by
    intro w; have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hb12_nbr := has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a1 hv_a2 hv_a3 ha1_b12 ha1_b11 ha2_x ha2_x' ha3_y ha3_y'
    ha12 ha13 hb12_v0 (ne_ab_diff hv_a1 hv_a2 ha1_b12).symm (ne_ab_diff hv_a1 hv_a3 ha1_b12).symm
    hxx' hyy' hcov_b12
  have hb12_x' : G.Adj b12 x' := by
    rcases hb12_nbr.1 with h | h
    · exfalso; rcases hno4 a1 b11 x b12 ha1_b11 hb11_x h.symm ha1_b12.symm with h' | h'
      · exact ne_ab_diff hv_a2 hv_a1 ha2_x h'
      · exact hb1 h'
    · exact h
  have hb12_y' : G.Adj b12 y' := by
    rcases hb12_nbr.2 with h | h
    · exfalso; rcases hno4 a1 b11 y b12 ha1_b11 hb11_y h.symm ha1_b12.symm with h' | h'
      · exact ne_ab_diff hv_a3 hv_a1 ha3_y h'
      · exact hb1 h'
    · exact h
  have hcov_x : ∀ w : V, w ∈ ({v0, a2, a1, a3, x, x', b11, b12, y, y'} : Finset V) := by
    intro w; have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hx_nbr := has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a2 hv_a1 hv_a3 ha2_x ha2_x' ha1_b11 ha1_b12 ha3_y ha3_y'
    ha12.symm ha23 hx_v0 (ne_ab_diff hv_a2 hv_a1 ha2_x).symm (ne_ab_diff hv_a2 hv_a3 ha2_x).symm
    hb1 hyy' hcov_x
  have hx_y' : G.Adj x y' := by
    rcases hx_nbr.2 with h | h
    · exact False.elim (hno3 b11 x y hb11_x h hb11_y.symm)
    · exact h
  have hcov_x' : ∀ w : V, w ∈ ({v0, a2, a1, a3, x', x, b11, b12, y, y'} : Finset V) := by
    intro w; have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hx'_nbr := has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a2 hv_a1 hv_a3 ha2_x' ha2_x ha1_b11 ha1_b12 ha3_y ha3_y'
    ha12.symm ha23 hx'_v0 (ne_ab_diff hv_a2 hv_a1 ha2_x').symm (ne_ab_diff hv_a2 hv_a3 ha2_x').symm
    hb1 hyy' hcov_x'
  have hx'_y : G.Adj x' y := by
    rcases hx'_nbr.2 with h | h
    · exact h
    · exact False.elim (hno3 b12 x' y' hb12_x' h hb12_y'.symm)
  -- Build an explicit equivalence eV : Fin 10 ≃ V for our 10 Petersen vertices!
  let vert : Fin 10 → V
    | ⟨0, _⟩ => v0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
    | ⟨4, _⟩ => b11 | ⟨5, _⟩ => b12 | ⟨6, _⟩ => x | ⟨7, _⟩ => x'
    | ⟨8, _⟩ => y | ⟨9, _⟩ => y'
  have h10_xy_nd : [v0, a1, a2, a3, b11, b12, x, x', y, y'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨ne_va hv_a1, ne_va hv_a2, ne_va hv_a3, hb11_v0.symm, hb12_v0.symm,
        hx_v0.symm, hx'_v0.symm, hy_v0.symm, hy'_v0.symm⟩,
      ⟨ha12, ha13, ne_ab_same ha1_b11, ne_ab_same ha1_b12,
        ne_ab_diff hv_a2 hv_a1 ha2_x, ne_ab_diff hv_a2 hv_a1 ha2_x',
        ne_ab_diff hv_a3 hv_a1 ha3_y, ne_ab_diff hv_a3 hv_a1 ha3_y'⟩,
      ⟨ha23, ne_ab_diff hv_a1 hv_a2 ha1_b11, ne_ab_diff hv_a1 hv_a2 ha1_b12,
        ne_ab_same ha2_x, ne_ab_same ha2_x',
        ne_ab_diff hv_a3 hv_a2 ha3_y, ne_ab_diff hv_a3 hv_a2 ha3_y'⟩,
      ⟨ne_ab_diff hv_a1 hv_a3 ha1_b11, ne_ab_diff hv_a1 hv_a3 ha1_b12,
        ne_ab_diff hv_a2 hv_a3 ha2_x, ne_ab_diff hv_a2 hv_a3 ha2_x',
        ne_ab_same ha3_y, ne_ab_same ha3_y'⟩,
      ⟨hb1, ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_x hb11_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_x' hb11_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_y hb11_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_y' hb11_v0⟩,
      ⟨ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_x hb12_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_x' hb12_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_y hb12_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_y' hb12_v0⟩,
      ⟨hxx', ne_bb_diff hv_a2 hv_a3 ha23 ha2_x ha3_y hx_v0,
        ne_bb_diff hv_a2 hv_a3 ha23 ha2_x ha3_y' hx_v0⟩,
      ⟨ne_bb_diff hv_a2 hv_a3 ha23 ha2_x' ha3_y hx'_v0,
        ne_bb_diff hv_a2 hv_a3 ha23 ha2_x' ha3_y' hx'_v0⟩,
      hyy'⟩
  have hvert_inj : Function.Injective vert := by
    intro i j hij
    have hL : List.ofFn vert = [v0, a1, a2, a3, b11, b12, x, x', y, y'] := rfl
    have hnd : (List.ofFn vert).Nodup := hL ▸ h10_xy_nd
    have hget : (List.ofFn vert)[i.val]'(by simp) = (List.ofFn vert)[j.val]'(by simp) := by
      rw [List.getElem_ofFn, List.getElem_ofFn]; exact hij
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩) hget
    exact Fin.ext (Fin.mk.inj this)
  have hvert_surj : Function.Surjective vert := by
    intro w
    have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
  let eV : Fin 10 ≃ V := Equiv.ofBijective vert ⟨hvert_inj, hvert_surj⟩
  let f10 := petFlow
  have hf10_anti : ∀ i j : Fin 10, f10 j i = -f10 i j := petFlow_anti
  have hf10_bal : ∀ i : Fin 10, ∑ j : Fin 10, f10 i j = 0 := petFlow_bal
  -- Exact adjacency equivalence between G and (f10 i j ≠ 0)!
  have hadj_iff : ∀ i j : Fin 10, G.Adj (eV i) (eV j) ↔ f10 i j ≠ 0 := by
    have hbk : ∀ i j : Fin 10, f10 i j ≠ 0 → G.Adj (eV i) (eV j) := by
      intro i j hij
      have hmem := petFlow_nz_cases i j hij
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv_a1
      · exact hv_a1.symm
      · exact hv_a2
      · exact hv_a2.symm
      · exact hv_a3
      · exact hv_a3.symm
      · exact ha1_b11
      · exact ha1_b11.symm
      · exact ha1_b12
      · exact ha1_b12.symm
      · exact ha2_x
      · exact ha2_x.symm
      · exact ha2_x'
      · exact ha2_x'.symm
      · exact ha3_y
      · exact ha3_y.symm
      · exact ha3_y'
      · exact ha3_y'.symm
      · exact hb11_x
      · exact hb11_x.symm
      · exact hb11_y
      · exact hb11_y.symm
      · exact hb12_x'
      · exact hb12_x'.symm
      · exact hb12_y'
      · exact hb12_y'.symm
      · exact hx_y'
      · exact hx_y'.symm
      · exact hx'_y
      · exact hx'_y.symm
    have hdeg10 : ∀ i : Fin 10, (Finset.univ.filter fun j : Fin 10 => f10 i j ≠ 0).card = 3 := petFlow_deg
    intro i j
    constructor
    · intro hadj
      let S1 : Finset (Fin 10) := Finset.univ.filter fun k => f10 i k ≠ 0
      let S2 : Finset (Fin 10) := Finset.univ.filter fun k => G.Adj (eV i) (eV k)
      have hsub : S1 ⊆ S2 := fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk i k (Finset.mem_filter.mp hk).2⟩
      have hS2_card : S2.card = 3 := by
        rw [← hreg (eV i), ← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun k _ => eV k) ?_ ?_ ?_
        · intro k hk; exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; exact eV.injective h
        · intro w hw; exact ⟨eV.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (G.mem_neighborFinset _ _).mp hw⟩, eV.apply_symm_apply w⟩
      have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (by rw [hS2_card, hdeg10 i])
      have hj2 : j ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      rw [← heq] at hj2
      exact (Finset.mem_filter.mp hj2).2
    · exact hbk i j
  -- Define φ on M.E by φ e := f10 (eV.symm (M.src e)) (eV.symm (M.dst e))!
  let φ : M.E → ZMod 5 := fun e => f10 (eV.symm (M.src e)) (eV.symm (M.dst e))
  refine ⟨φ, ?_, ?_⟩
  · intro e
    have hadj : G.Adj (eV (eV.symm (M.src e))) (eV (eV.symm (M.dst e))) := by
      simpa using (show M.HasEdge (M.src e) (M.dst e) from ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
    exact (hadj_iff _ _).mp hadj
  · intro u
    let i := eV.symm u
    have hu : u = eV i := (eV.apply_symm_apply u).symm
    -- Show M.netFlow φ u = ∑ j : Fin 10, f10 i j = 0!
    have hnet : M.netFlow φ u = ∑ j : Fin 10, f10 i j := by
      -- Every j with f10 i j ≠ 0 corresponds to a unique edge e incident to u!
      have hsum_nz : (∑ j : Fin 10, f10 i j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => f10 i j ≠ 0), f10 i j := by
        symm; exact Finset.sum_filter_of_ne fun _ _ h => h
      rw [hsum_nz]
      have hnet_inc : M.netFlow φ u = ∑ e ∈ M.incEdges u,
          ((if M.src e = u then φ e else 0) - (if M.dst e = u then φ e else 0)) := by
        simp only [MGraph.netFlow, ← Finset.sum_sub_distrib]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hnot
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        simp [hnot.1, hnot.2]
      rw [hnet_inc]
      refine Finset.sum_bij (fun e _ => eV.symm (if M.src e = u then M.dst e else M.src e)) ?_ ?_ ?_ ?_
      · intro e he
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hadj_iff]
        split_ifs with hs
        · simpa [← hu, ← hs] using (show M.HasEdge (M.src e) (M.dst e) from ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
        · rcases he with h1 | hd
          · exact absurd h1 hs
          · simpa [← hu, ← hd] using (show M.HasEdge (M.dst e) (M.src e) from ⟨e, Or.inr ⟨rfl, rfl⟩⟩)
      · intro e1 he1 e2 he2 h
        have h' := eV.symm.injective h
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        apply hsimple
        split_ifs at h' with h1 h2 h2
        · exact Or.inl ⟨h1.trans h2.symm, h'⟩
        · rcases he2 with a | b
          · exact absurd a h2
          · exact Or.inr ⟨h1.trans b.symm, h'⟩
        · rcases he1 with a | b
          · exact absurd a h1
          · exact Or.inr ⟨h', b.trans h2.symm⟩
        · rcases he1 with a1 | b1 <;> rcases he2 with a2 | b2
          · exact absurd a1 h1
          · exact absurd a1 h1
          · exact absurd a2 h2
          · exact Or.inl ⟨h', b1.trans b2.symm⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hadj : M.HasEdge u (eV j) := by rw [hu]; exact (hadj_iff i j).mpr hj
        obtain ⟨e, hdir⟩ := hadj
        refine ⟨e, ?_, ?_⟩
        · simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hdir with ⟨hs, _⟩ | ⟨_, hd⟩ <;> [exact Or.inl hs; exact Or.inr hd]
        · rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · simp [hs, hd]
          · rw [if_neg (hd ▸ hnl e), hs]; simp
      · intro e he
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with hs | hd
        · have hne : M.dst e ≠ u := hs ▸ (hnl e).symm
          rw [if_pos hs, if_neg hne, if_pos hs, sub_zero]
          simp [φ, i, hs]
        · have hne : M.src e ≠ u := hd ▸ hnl e
          rw [if_neg hne, if_pos hd, if_neg hne, zero_sub]
          dsimp only [φ, i]; rw [hd, hf10_anti, neg_neg]
    rw [hnet, hf10_bal i]

-- 8. Master induction: every bridgeless multigraph on <= 10 vertices has a nowhere-zero ZMod 5 flow!
private lemma mgraph_has_z5flow :
    ∀ (N : ℕ) (V : Type) [Fintype V] [DecidableEq V] (M : MGraph V),
      Fintype.card V ≤ 10 → Fintype.card V + Fintype.card M.E ≤ N → M.Bridgeless → M.HasZ5Flow := by
  intro N
  induction N with
  | zero =>
    intro V _ _ M _ hle _
    refine ⟨fun e => False.elim (by have := Fintype.card_pos_iff.mpr ⟨e⟩; omega),
      fun e => False.elim (by have := Fintype.card_pos_iff.mpr ⟨e⟩; omega),
      fun v => False.elim (by have := Fintype.card_pos_iff.mpr ⟨v⟩; omega)⟩
  | succ N ih =>
    intro V _ _ M hcard10 hN hbr
    classical
    -- Case 1: Loop
    by_cases hloop : ∃ e : M.E, M.src e = M.dst e
    · obtain ⟨e0, he0⟩ := hloop
      have ⟨hbr', hlift⟩ := lift_del_loop M e0 he0
      apply hlift
      apply ih V _ hcard10 _ (hbr' hbr)
      have hce : Fintype.card {e : M.E // e ≠ e0} < Fintype.card M.E := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : e0 ∈ Finset.univ.filter (fun e : M.E => e ≠ e0) := h.symm ▸ Finset.mem_univ e0
          simp at this)
      change Fintype.card V + Fintype.card {e : M.E // e ≠ e0} ≤ N
      omega
    push_neg at hloop
    -- Case 2: Degree-0 vertex
    by_cases hdeg0 : ∃ v0 : V, (M.incEdges v0).card = 0
    · obtain ⟨v0, hv0⟩ := hdeg0
      have hiso : ∀ e : M.E, M.src e ≠ v0 ∧ M.dst e ≠ v0 := by
        intro e
        have hnot : e ∉ M.incEdges v0 := by rw [Finset.card_eq_zero.mp hv0]; simp
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        exact hnot
      have ⟨hbr', hlift⟩ := lift_del_deg0 M v0 hiso
      apply hlift
      have hcv : Fintype.card {v : V // v ≠ v0} < Fintype.card V := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : v0 ∈ Finset.univ.filter (fun v : V => v ≠ v0) := h.symm ▸ Finset.mem_univ v0
          simp at this)
      exact ih {v : V // v ≠ v0} _ (by omega) (by change Fintype.card {v : V // v ≠ v0} + Fintype.card M.E ≤ N; omega) (hbr' hbr)
    push_neg at hdeg0
    -- Case 3: Degree-2 vertex
    by_cases hdeg2 : ∃ v0 : V, (M.incEdges v0).card = 2
    · obtain ⟨v0, hv0⟩ := hdeg2
      obtain ⟨e1, e2, he12, hinc⟩ := Finset.card_eq_two.mp hv0
      have ⟨hbr', hlift⟩ := lift_suppress_deg2 M hloop v0 e1 e2 he12 hinc
      apply hlift
      have hcv : Fintype.card {v : V // v ≠ v0} < Fintype.card V := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : v0 ∈ Finset.univ.filter (fun v : V => v ≠ v0) := h.symm ▸ Finset.mem_univ v0
          simp at this)
      have hce : Fintype.card (Option {e : M.E // e ≠ e1 ∧ e ≠ e2}) ≤ Fintype.card M.E := by
        rw [Fintype.card_option]
        have hsub : (Finset.univ.filter fun e : M.E => e ≠ e1 ∧ e ≠ e2) ⊆ (Finset.univ.erase e1).erase e2 := by
          intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact Finset.mem_erase.mpr ⟨he.2, Finset.mem_erase.mpr ⟨he.1, Finset.mem_univ e⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e2⟩),
          Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ] at hle
        rw [Fintype.card_subtype]
        have h2 : 2 ≤ Fintype.card M.E := by
          have : ({e1, e2} : Finset M.E).card ≤ Fintype.card M.E := Finset.card_le_univ _
          rw [Finset.card_pair he12] at this; exact this
        omega
      exact ih {v : V // v ≠ v0} _ (by omega)
        (by change Fintype.card {v : V // v ≠ v0} + Fintype.card (Option {e : M.E // e ≠ e1 ∧ e ≠ e2}) ≤ N; omega)
        (hbr' hbr)
    push_neg at hdeg2
    -- Every vertex has degree >= 3!
    have hdeg3 : ∀ v : V, 3 ≤ (M.incEdges v).card := by
      intro v
      have h0 := hdeg0 v
      have h1 := not_deg1_of_bridgeless M hbr hloop v
      have h2 := hdeg2 v
      omega
    -- Case 4: Parallel edges (2-cycle!)
    by_cases hpar : ∃ e1 e2 : M.E, e1 ≠ e2 ∧
        ((M.src e1 = M.src e2 ∧ M.dst e1 = M.dst e2) ∨ (M.src e1 = M.dst e2 ∧ M.dst e1 = M.src e2))
    · obtain ⟨e1, e2, he12, hsame⟩ := hpar
      let v2 : Fin 2 → V := fun | ⟨0, _⟩ => M.src e1 | ⟨1, _⟩ => M.dst e1
      let cyc2 : Fin 2 → M.E := fun | ⟨0, _⟩ => e1 | ⟨1, _⟩ => e2
      have hv_inj : Function.Injective v2 := by
        intro i j h; fin_cases i <;> fin_cases j <;> simp [v2] at h ⊢
        · exact absurd h (hloop e1)
        · exact absurd h.symm (hloop e1)
      have hc_inj : Function.Injective cyc2 := by
        intro i j h; fin_cases i <;> fin_cases j <;> simp [cyc2] at h ⊢
        · exact absurd h he12
        · exact absurd h.symm he12
      have hc_ends : ∀ i : Fin 2,
          (M.src (cyc2 i) = v2 i ∧ M.dst (cyc2 i) = v2 ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) ∨
          (M.src (cyc2 i) = v2 ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ ∧ M.dst (cyc2 i) = v2 i) := by
        intro i; fin_cases i
        · exact Or.inl ⟨rfl, rfl⟩
        · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h1.symm, h2.symm⟩
          · exact Or.inl ⟨h2.symm, h1.symm⟩
      apply lift_cycle_contract M (by decide) (by decide) v2 hv_inj cyc2 hc_inj hc_ends
      have hD : ∀ e ∈ (Finset.univ.image cyc2), M.src e ∈ (Finset.univ.image v2) ∧ M.dst e ∈ (Finset.univ.image v2) := by
        intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        rcases hc_ends i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h1.symm⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h2.symm⟩⟩
      have hbr' := bridgeless_of_contract M hbr (Finset.univ.image v2) (v2 ⟨0, by decide⟩)
        (Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩) (Finset.univ.image cyc2) hD
      have hcv : Fintype.card {x : V // x ∉ Finset.univ.image v2 ∨ x = v2 ⟨0, by decide⟩} < Fintype.card V := by
        have hnot : v2 ⟨1, by decide⟩ ∉ (Finset.univ.filter fun x : V => x ∉ Finset.univ.image v2 ∨ x = v2 ⟨0, by decide⟩) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not]
          exact ⟨Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩,
            fun h => by have := Fin.mk.inj (hv_inj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨0, by decide⟩) h); omega⟩
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun h => hnot (h.symm ▸ Finset.mem_univ _)))
      have hce : Fintype.card {e : M.E // e ∉ Finset.univ.image cyc2} ≤ Fintype.card M.E :=
        Fintype.card_subtype_le _
      exact ih _ _ (by omega)
        (by change Fintype.card {x : V // _} + Fintype.card {e : M.E // _} ≤ N; omega)
        hbr'
    have hsimple : ∀ e1 e2 : M.E, (M.src e1 = M.src e2 ∧ M.dst e1 = M.dst e2) ∨
        (M.src e1 = M.dst e2 ∧ M.dst e1 = M.src e2) → e1 = e2 := by
      intro e1 e2 h; by_contra hne; exact hpar ⟨e1, e2, hne, h⟩
    -- Case 5: 3-cycle!
    by_cases htri : ∃ a b c : V, M.HasEdge a b ∧ M.HasEdge b c ∧ M.HasEdge c a
    · obtain ⟨a, b, c, ⟨e0, h0⟩, ⟨e1, h1⟩, ⟨e2, h2⟩⟩ := htri
      have hab : a ≠ b := by rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e0; exact (hloop e0).symm
      have hbc : b ≠ c := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e1; exact (hloop e1).symm
      have hca : c ≠ a := by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e2; exact (hloop e2).symm
      let v3 : Fin 3 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
      let cyc3 : Fin 3 → M.E := fun | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1 | ⟨2, _⟩ => e2
      have hv_inj : Function.Injective v3 := by
        intro i j h; fin_cases i <;> fin_cases j <;> simp [v3] at h ⊢
        all_goals first | exact absurd h hab | exact absurd h.symm hab | exact absurd h hbc | exact absurd h.symm hbc | exact absurd h hca | exact absurd h.symm hca
      have hc_ends : ∀ i : Fin 3,
          (M.src (cyc3 i) = v3 i ∧ M.dst (cyc3 i) = v3 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) ∨
          (M.src (cyc3 i) = v3 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ ∧ M.dst (cyc3 i) = v3 i) := by
        intro i; fin_cases i <;> assumption
      have hc_inj : Function.Injective cyc3 := by
        intro i j h
        have h1 := hc_ends i; have h2 := hc_ends j; rw [h] at h1
        have hp : ({v3 i, v3 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩} : Finset V) =
            {v3 j, v3 ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩} := by
          rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
          · rw [← a1, ← b1, a2, b2]
          · rw [← a1, ← b1, a2, b2, Finset.pair_comm]
          · rw [← a1, ← b1, a2, b2, Finset.pair_comm]
          · rw [← a1, ← b1, a2, b2]
        have hi_mem : v3 i ∈ ({v3 j, v3 ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩} : Finset V) := by
          rw [← hp]; simp
        have hi1_mem : v3 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ ∈
            ({v3 j, v3 ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩} : Finset V) := by
          rw [← hp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hi1_mem
        rcases hi_mem with p1 | p1 <;> rcases hi1_mem with p2 | p2
        · exact hv_inj p1
        · exact hv_inj p1
        · have e1 := hv_inj p1; have e2 := hv_inj p2
          fin_cases i <;> fin_cases j <;> simp at e1 e2 ⊢
        · have e1 := hv_inj p1; have e2 := hv_inj p2
          fin_cases i <;> fin_cases j <;> simp at e1 e2 ⊢
      apply lift_cycle_contract M (by decide) (by decide) v3 hv_inj cyc3 hc_inj hc_ends
      have hD : ∀ e ∈ (Finset.univ.image cyc3), M.src e ∈ (Finset.univ.image v3) ∧ M.dst e ∈ (Finset.univ.image v3) := by
        intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        rcases hc_ends i with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
          exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, p1.symm⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, p2.symm⟩⟩
      have hbr' := bridgeless_of_contract M hbr (Finset.univ.image v3) (v3 ⟨0, by decide⟩)
        (Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩) (Finset.univ.image cyc3) hD
      have hcv : Fintype.card {x : V // x ∉ Finset.univ.image v3 ∨ x = v3 ⟨0, by decide⟩} < Fintype.card V := by
        have hnot : v3 ⟨1, by decide⟩ ∉ (Finset.univ.filter fun x : V => x ∉ Finset.univ.image v3 ∨ x = v3 ⟨0, by decide⟩) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not]
          exact ⟨Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩,
            fun h => by have := Fin.mk.inj (hv_inj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨0, by decide⟩) h); omega⟩
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun h => hnot (h.symm ▸ Finset.mem_univ _)))
      have hce : Fintype.card {e : M.E // e ∉ Finset.univ.image cyc3} ≤ Fintype.card M.E :=
        Fintype.card_subtype_le _
      exact ih _ _ (by omega)
        (by change Fintype.card {x : V // _} + Fintype.card {e : M.E // _} ≤ N; omega)
        hbr'
    push_neg at htri
    -- Case 6: 4-cycle!
    by_cases hquad : ∃ a x b y : V, M.HasEdge a x ∧ M.HasEdge x b ∧ M.HasEdge b y ∧ M.HasEdge y a ∧ a ≠ b ∧ x ≠ y
    · obtain ⟨a, x, b, y, ⟨e0, h0⟩, ⟨e1, h1⟩, ⟨e2, h2⟩, ⟨e3, h3⟩, hab, hxy⟩ := hquad
      have hax : a ≠ x := by rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e0; exact (hloop e0).symm
      have hxb : x ≠ b := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e1; exact (hloop e1).symm
      have hby : b ≠ y := by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e2; exact (hloop e2).symm
      have hya : y ≠ a := by rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e3; exact (hloop e3).symm
      let v4 : Fin 4 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => x | ⟨2, _⟩ => b | ⟨3, _⟩ => y
      let cyc4 : Fin 4 → M.E := fun | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1 | ⟨2, _⟩ => e2 | ⟨3, _⟩ => e3
      have hv_inj : Function.Injective v4 := by
        intro i j h; fin_cases i <;> fin_cases j <;> simp [v4] at h ⊢
        all_goals first | exact absurd h hax | exact absurd h.symm hax | exact absurd h hab | exact absurd h.symm hab | exact absurd h hya | exact absurd h.symm hya | exact absurd h hxb | exact absurd h.symm hxb | exact absurd h hxy | exact absurd h.symm hxy | exact absurd h hby | exact absurd h.symm hby
      have hc_ends : ∀ i : Fin 4,
          (M.src (cyc4 i) = v4 i ∧ M.dst (cyc4 i) = v4 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) ∨
          (M.src (cyc4 i) = v4 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ ∧ M.dst (cyc4 i) = v4 i) := by
        intro i; fin_cases i <;> assumption
      have hc_inj : Function.Injective cyc4 := by
        intro i j h
        have h1 := hc_ends i; have h2 := hc_ends j; rw [h] at h1
        have hp : ({v4 i, v4 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset V) =
            {v4 j, v4 ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩} := by
          rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
          · rw [← a1, ← b1, a2, b2]
          · rw [← a1, ← b1, a2, b2, Finset.pair_comm]
          · rw [← a1, ← b1, a2, b2, Finset.pair_comm]
          · rw [← a1, ← b1, a2, b2]
        have hi_mem : v4 i ∈ ({v4 j, v4 ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset V) := by
          rw [← hp]; simp
        have hi1_mem : v4 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ ∈
            ({v4 j, v4 ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset V) := by
          rw [← hp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hi1_mem
        rcases hi_mem with p1 | p1 <;> rcases hi1_mem with p2 | p2
        · exact hv_inj p1
        · exact hv_inj p1
        · have e1 := hv_inj p1; have e2 := hv_inj p2
          fin_cases i <;> fin_cases j <;> simp at e1 e2 ⊢
        · have e1 := hv_inj p1; have e2 := hv_inj p2
          fin_cases i <;> fin_cases j <;> simp at e1 e2 ⊢
      apply lift_cycle_contract M (by decide) (by decide) v4 hv_inj cyc4 hc_inj hc_ends
      have hD : ∀ e ∈ (Finset.univ.image cyc4), M.src e ∈ (Finset.univ.image v4) ∧ M.dst e ∈ (Finset.univ.image v4) := by
        intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        rcases hc_ends i with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
          exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, p1.symm⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, p2.symm⟩⟩
      have hbr' := bridgeless_of_contract M hbr (Finset.univ.image v4) (v4 ⟨0, by decide⟩)
        (Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩) (Finset.univ.image cyc4) hD
      have hcv : Fintype.card {x : V // x ∉ Finset.univ.image v4 ∨ x = v4 ⟨0, by decide⟩} < Fintype.card V := by
        have hnot : v4 ⟨1, by decide⟩ ∉ (Finset.univ.filter fun x : V => x ∉ Finset.univ.image v4 ∨ x = v4 ⟨0, by decide⟩) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not]
          exact ⟨Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩,
            fun h => by have := Fin.mk.inj (hv_inj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨0, by decide⟩) h); omega⟩
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun h => hnot (h.symm ▸ Finset.mem_univ _)))
      have hce : Fintype.card {e : M.E // e ∉ Finset.univ.image cyc4} ≤ Fintype.card M.E :=
        Fintype.card_subtype_le _
      exact ih _ _ (by omega)
        (by change Fintype.card {x : V // _} + Fintype.card {e : M.E // _} ≤ N; omega)
        hbr'
    push Not at hquad
    have hno4 : ∀ a x b y : V, M.HasEdge a x → M.HasEdge x b → M.HasEdge b y → M.HasEdge y a → a = b ∨ x = y := by
      intro a x b y h1 h2 h3 h4
      by_contra h; push Not at h; exact h.2 (hquad a x b y h1 h2 h3 h4 h.1)
    exact petersen_mgraph_z5flow M hcard10 hloop hsimple hdeg3 htri hno4

-- 9. Tutte's lifting theorem: a nowhere-zero ZMod 5 flow lifts to an integer nowhere-zero 5-flow!
private lemma tutte_lift_zmod5_to_int {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (g : V → V → ZMod 5)
    (hg_anti : ∀ u v, g v u = -g u v)
    (hg_zero : ∀ u v, ¬ G.Adj u v → g u v = 0)
    (hg_nz : ∀ u v, G.Adj u v → g u v ≠ 0)
    (hg_bal : ∀ u, ∑ v, g u v = 0) :
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0 := by
  classical
  let Valid (f : V → V → ℤ) : Prop :=
    (∀ u v, f v u = -f u v) ∧
    (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
    (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
    (∀ u, (5 : ℤ) ∣ ∑ v, f u v)
  let pot (f : V → V → ℤ) : ℕ := ∑ u : V, (∑ v : V, f u v).natAbs
  -- Initial lift via centered representative in {-2, -1, 0, 1, 2}
  let liftVal (a : ZMod 5) : ℤ := if a.val ≤ 2 then (a.val : ℤ) else (a.val : ℤ) - 5
  have hlift_anti : ∀ a : ZMod 5, liftVal (-a) = -liftVal a := by decide
  have hlift_cast : ∀ a : ZMod 5, ((liftVal a : ℤ) : ZMod 5) = a := by decide
  have hlift_zero : liftVal 0 = 0 := by decide
  have hlift_nz : ∀ a : ZMod 5, a ≠ 0 → 0 < |liftVal a| ∧ |liftVal a| < 5 := by decide
  let f0 : V → V → ℤ := fun u v => liftVal (g u v)
  have hf0_valid : Valid f0 := by
    refine ⟨fun u v => by dsimp only [f0]; rw [hg_anti, hlift_anti],
      fun u v h => by dsimp only [f0]; rw [hg_zero u v h, hlift_zero],
      fun u v h => hlift_nz (g u v) (hg_nz u v h),
      fun u => ?_⟩
    change ((5 : ℕ) : ℤ) ∣ ∑ v, f0 u v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa only [f0, hlift_cast] using hg_bal u
  -- Helper: improve any valid f with pot f > 0 by strictly reducing pot f!
  have himprove : ∀ f : V → V → ℤ, Valid f → 0 < pot f → ∃ f' : V → V → ℤ, Valid f' ∧ pot f' < pot f := by
    intro f ⟨hf_anti, hf_zero, hf_bnd, hf_dvd⟩ hpos
    -- Sum of all divergences is 0 by antisymmetry
    have hsum_zero : (∑ u : V, ∑ v : V, f u v) = 0 := by
      have h1 : (∑ u : V, ∑ v : V, f u v) = ∑ u : V, ∑ v : V, (-f v u) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hf_anti v u]
      conv_rhs at h1 => rw [Finset.sum_comm]
      simp only [Finset.sum_neg_distrib] at h1
      linarith
    -- Since pot f > 0 and sum = 0, there exists u0 with div f u0 > 0
    have hex_pos : ∃ u0 : V, 0 < ∑ v : V, f u0 v := by
      by_contra hall
      push Not at hall
      have hall0 : ∀ u : V, ∑ v : V, f u v = 0 := by
        intro u
        by_contra hne
        have hlt : ∑ v : V, f u v < 0 := lt_of_le_of_ne (hall u) hne
        have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun x : V => ∑ v : V, f x v) (Finset.mem_univ u)
        have h2 : (∑ x ∈ Finset.univ.erase u, ∑ v : V, f x v) ≤ 0 :=
          Finset.sum_nonpos fun x _ => hall x
        omega
      have hp0 : pot f = 0 := Finset.sum_eq_zero fun u _ => by simp [hall0 u]
      omega
    obtain ⟨u0, hu0_pos⟩ := hex_pos
    -- Reachability along positive-flow edges (f x y > 0)
    let R : V → V → Prop := fun x y => 0 < f x y
    let S : Finset V := Finset.univ.filter fun w => Relation.ReflTransGen R u0 w
    have hu0_S : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    -- Sum of divergences over S equals ∑_{x ∈ S, y ∉ S} f x y ≤ 0
    have hS_sum_le : (∑ x ∈ S, ∑ y : V, f x y) ≤ 0 := by
      have hsplit : (∑ x ∈ S, ∑ y : V, f x y) =
          (∑ x ∈ S, ∑ y ∈ S, f x y) + (∑ x ∈ S, ∑ y ∈ Sᶜ, f x y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_add_sum_compl]
      have hin0 : (∑ x ∈ S, ∑ y ∈ S, f x y) = 0 := by
        have h1 : (∑ x ∈ S, ∑ y ∈ S, f x y) = ∑ x ∈ S, ∑ y ∈ S, (-f y x) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hf_anti y x]
        conv_rhs at h1 => rw [Finset.sum_comm]
        simp only [Finset.sum_neg_distrib] at h1
        linarith
      rw [hsplit, hin0, zero_add]
      refine Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => ?_
      have hxR : Relation.ReflTransGen R u0 x := (Finset.mem_filter.mp hx).2
      have hyNot : ¬ Relation.ReflTransGen R u0 y := fun h => (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_contra hgt; push_neg at hgt
      exact hyNot (Relation.ReflTransGen.tail hxR hgt)
    -- Therefore some w0 ∈ S has div f w0 < 0!
    have hex_neg : ∃ w0 ∈ S, ∑ v : V, f w0 v < 0 := by
      by_contra hall; push_neg at hall
      have h1 := Finset.add_sum_erase S (fun x => ∑ v : V, f x v) hu0_S
      have h2 : 0 ≤ ∑ x ∈ S.erase u0, ∑ v : V, f x v :=
        Finset.sum_nonneg fun x hx => hall x (Finset.mem_erase.mp hx).2
      omega
    obtain ⟨w0, hw0_S, hw0_neg⟩ := hex_neg
    have hreach_u0_w0 : Relation.ReflTransGen R u0 w0 := (Finset.mem_filter.mp hw0_S).2
    -- Extract a SIMPLE (Nodup) directed R-path from u0 to w0!
    have hex_path : ∃ P : List V, P.Nodup ∧ P ≠ [] ∧
        P.head? = some u0 ∧ P.getLast? = some w0 ∧
        ∀ (i : ℕ) (hi : i + 1 < P.length), R P[i] P[i + 1] := by
      -- First get any R-list from u0 to w0
      have hex_any : ∀ {z : V}, Relation.ReflTransGen R u0 z →
          ∃ P : List V, P ≠ [] ∧ P.head? = some u0 ∧ P.getLast? = some z ∧
            ∀ (i : ℕ) (hi : i + 1 < P.length), R P[i] P[i + 1] := by
        intro z hr
        induction hr with
        | refl => exact ⟨[u0], by simp, rfl, rfl, fun i hi => by simp at hi⟩
        | @tail y z' _ hstep ih =>
          obtain ⟨P, hne, hh, hl, hR⟩ := ih
          refine ⟨P ++ [z'], by simp, by simp [List.head?_append, hh], by simp, fun i hi => ?_⟩
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < P.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hR i hlt
          · have hlen := List.length_pos_of_ne_nil hne
            have hlen_app : (P ++ [z']).length = P.length + 1 := by simp
            have hi_eq : i = P.length - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hPy : P[i]'(by omega) = y := by
              rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hl
              simpa [hi_eq] using hl
            have hPz : ([z'])[i + 1 - P.length]'(by simp; omega) = z' := by simp [show i + 1 - P.length = 0 by omega]
            rw [hPy, hPz]; exact hstep
      -- Shorten to Nodup by strong induction on length
      have hshorten : ∀ (n : ℕ) (P : List V), P.length ≤ n → P ≠ [] → P.head? = some u0 → P.getLast? = some w0 →
          (∀ (i : ℕ) (hi : i + 1 < P.length), R P[i] P[i + 1]) →
          ∃ Q : List V, Q.Nodup ∧ Q ≠ [] ∧ Q.head? = some u0 ∧ Q.getLast? = some w0 ∧
            ∀ (i : ℕ) (hi : i + 1 < Q.length), R Q[i] Q[i + 1] := by
        intro n
        induction n with
        | zero => intro P hle hne; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
        | succ n ihn =>
          intro P hle hne hh hl hR
          by_cases hnd : P.Nodup
          · exact ⟨P, hnd, hne, hh, hl, hR⟩
          · -- Extract indices i < j with P[i] = P[j] and splice out [i..j-1]
            have hex_dup : ∃ i j : ℕ, ∃ (hi : i < P.length) (hj : j < P.length), i < j ∧ P[i] = P[j] := by
              by_contra hno; push_neg at hno
              apply hnd; rw [List.nodup_iff_injective_getElem]
              intro a b hab
              rcases lt_trichotomy a.val b.val with hlt | heq | hgt
              · exact absurd hab (hno a.val b.val a.isLt b.isLt hlt)
              · exact Fin.ext heq
              · exact absurd hab.symm (hno b.val a.val b.isLt a.isLt hgt)
            obtain ⟨i, j, hi, hj, hij, hPij⟩ := hex_dup
            let Q := P.take i ++ P.drop j
            have hQ_len : Q.length < P.length := by simp [Q]; omega
            have hQ_ne : Q ≠ [] := by intro h; have := congrArg List.length h; simp [Q] at this; omega
            have hQ_hh : Q.head? = some u0 := by
              by_cases hi0 : i = 0
              · subst hi0; simp only [Q, List.take_zero, List.nil_append]
                rw [List.head?_eq_some_head (by simp [List.drop_eq_nil_iff]; omega),
                  List.head_eq_getElem_zero, List.getElem_drop]
                have hP0 : P[0]'(by omega) = u0 := by
                  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero] at hh; exact hh
                have hPj : P[j + 0]'(by omega) = P[j]'hj := by congr 1
                rw [hPj, ← hPij, hP0]
              · dsimp only [Q]
                have htake_ne : P.take i ≠ [] := by
                  intro h; rw [List.take_eq_nil_iff] at h; rcases h with rfl | rfl <;> contradiction
                rw [List.head?_append_of_ne_nil _ htake_ne]
                rw [List.head?_take, if_neg hi0]; exact hh
            have hQ_hl : Q.getLast? = some w0 := by
              have hd_ne : P.drop j ≠ [] := by simp [List.drop_eq_nil_iff]; omega
              dsimp only [Q]
              rw [List.getLast?_append_of_ne_nil _ hd_ne, List.getLast?_eq_some_getLast hd_ne]
              rw [List.getLast?_eq_some_getLast hne] at hl
              rw [List.getLast_eq_getElem] at hl
              rw [List.getLast_eq_getElem]
              simp only [List.getElem_drop, List.length_drop]
              have : j + (P.length - j - 1) = P.length - 1 := by omega
              simpa [this] using hl
            have hQ_R : ∀ (r : ℕ) (hr : r + 1 < Q.length), R Q[r] Q[r + 1] := by
              intro r hr
              have htake_len : (P.take i).length = i := by simp; omega
              simp only [Q, List.length_append, htake_len, List.length_drop] at hr
              by_cases hr1 : r + 1 < i
              · dsimp only [Q]
                rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
                simpa [List.getElem_take] using hR r (by omega)
              · by_cases hr2 : r + 1 = i
                · dsimp only [Q]
                  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  simp only [List.getElem_take, List.getElem_drop, htake_len, show r + 1 - i = 0 by omega, add_zero, ← hPij]
                  simpa [hr2] using hR r (by omega)
                · dsimp only [Q]
                  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  simp only [List.getElem_drop, htake_len]
                  simpa [show j + (r + 1 - i) = (j + (r - i)) + 1 by omega] using hR (j + (r - i)) (by omega)
            exact ihn Q (by omega) hQ_ne hQ_hh hQ_hl hQ_R
      obtain ⟨P, h1, h2, h3, h4⟩ := hex_any hreach_u0_w0
      exact hshorten P.length P le_rfl h1 h2 h3 h4
    obtain ⟨P, hP_nd, hP_ne, hP_hh, hP_hl, hP_R⟩ := hex_path
    -- Subtract 5 along every directed edge (P[k], P[k+1]) of P!
    have hP_pos : 0 < P.length := List.length_pos_of_ne_nil hP_ne
    let klen := P.length - 1
    let isFwd (a b : V) : Prop := ∃ i : Fin klen, P[i.val]'(by omega) = a ∧ P[i.val + 1]'(by omega) = b
    let f' : V → V → ℤ := fun a b =>
      if isFwd a b then f a b - 5 else if isFwd b a then f a b + 5 else f a b
    have hnot_both : ∀ a b : V, isFwd a b → ¬ isFwd b a := by
      rintro a b ⟨i, rfl, rfl⟩ ⟨j, h1, h2⟩
      have e1 := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hP_nd) (a₁ := ⟨j.val, by omega⟩) (a₂ := ⟨i.val + 1, by omega⟩) h1)
      have e2 := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hP_nd) (a₁ := ⟨j.val + 1, by omega⟩) (a₂ := ⟨i.val, by omega⟩) h2)
      omega
    have hf'_anti : ∀ a b : V, f' b a = -f' a b := by
      intro a b; dsimp only [f']
      by_cases hab : isFwd a b
      · have hnba := hnot_both a b hab
        simp only [hab, hnba, ↓reduceIte]; rw [hf_anti]; ring
      · by_cases hba : isFwd b a
        · simp only [hab, hba, ↓reduceIte]; rw [hf_anti]; ring
        · simp only [hab, hba, ↓reduceIte]; rw [hf_anti]
    have hf'_zero : ∀ a b : V, ¬ G.Adj a b → f' a b = 0 := by
      intro a b hna
      have h0 : f a b = 0 := hf_zero a b hna
      have hnf1 : ¬ isFwd a b := by
        rintro ⟨i, rfl, rfl⟩; have hi := i.isLt; have := hP_R i.val (by omega); dsimp only [R] at this; omega
      have hnf2 : ¬ isFwd b a := by
        rintro ⟨i, rfl, rfl⟩; have hi := i.isLt; have := hP_R i.val (by omega); dsimp only [R] at this
        have hba : f (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) = 0 := hf_zero _ _ (fun h => hna h.symm)
        omega
      simp [f', hnf1, hnf2, h0]
    have hf'_bnd : ∀ a b : V, G.Adj a b → 0 < |f' a b| ∧ |f' a b| < 5 := by
      intro a b hadj
      obtain ⟨hlo, hhi⟩ := hf_bnd a b hadj
      dsimp only [f']
      by_cases hab : isFwd a b
      · rw [if_pos hab]
        obtain ⟨i, rfl, rfl⟩ := hab
        have hi := i.isLt
        have hpos_ab : 0 < f (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) := hP_R i.val (by omega)
        have hle4 : f (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) ≤ 4 := by
          have := (abs_lt.mp hhi).2; omega
        rw [abs_of_neg (by omega)]; omega
      · by_cases hba : isFwd b a
        · rw [if_neg hab, if_pos hba]
          obtain ⟨i, rfl, rfl⟩ := hba
          have hi := i.isLt
          have hpos_ba : 0 < f (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) := hP_R i.val (by omega)
          have hneg_ab : f (P[i.val + 1]'(by omega)) (P[i.val]'(by omega)) < 0 := by rw [hf_anti]; omega
          have hge_m4 : -4 ≤ f (P[i.val + 1]'(by omega)) (P[i.val]'(by omega)) := by
            have := (abs_lt.mp hhi).1; omega
          rw [abs_of_pos (by omega)]; omega
        · rw [if_neg hab, if_neg hba]; exact ⟨hlo, hhi⟩
    -- Compute divergence change at every vertex x!
    have hdiv_eq : ∀ x : V, (∑ y : V, f' x y) =
        (∑ y : V, f x y) - (if x = u0 then 5 else 0) + (if x = w0 then 5 else 0) := by
      intro x
      have hdiff : ∀ y : V, f' x y - f x y =
          (∑ i : Fin klen, if P[i.val]'(by omega) = x ∧ P[i.val + 1]'(by omega) = y then (-5 : ℤ) else 0) +
          (∑ i : Fin klen, if P[i.val]'(by omega) = y ∧ P[i.val + 1]'(by omega) = x then (5 : ℤ) else 0) := by
        intro y
        have hsum_fwd : (∑ i : Fin klen, if P[i.val]'(by omega) = x ∧ P[i.val + 1]'(by omega) = y then (-5 : ℤ) else 0) =
            if isFwd x y then -5 else 0 := by
          by_cases hf : isFwd x y
          · obtain ⟨i0, hi0⟩ := hf
            rw [if_pos ⟨i0, hi0⟩, Finset.sum_eq_single i0]
            · simp [hi0]
            · intro i _ hne; rw [if_neg]; rintro ⟨h1, _⟩
              exact hne (Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hP_nd)
                (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨i0.val, by omega⟩) (h1.trans hi0.1.symm))))
            · intro h; exact absurd (Finset.mem_univ i0) h
          · rw [if_neg hf]
            exact Finset.sum_eq_zero fun i _ => if_neg fun h => hf ⟨i, h⟩
        have hsum_bwd : (∑ i : Fin klen, if P[i.val]'(by omega) = y ∧ P[i.val + 1]'(by omega) = x then (5 : ℤ) else 0) =
            if isFwd y x then 5 else 0 := by
          by_cases hf : isFwd y x
          · obtain ⟨i0, hi0⟩ := hf
            rw [if_pos ⟨i0, hi0⟩, Finset.sum_eq_single i0]
            · simp [hi0]
            · intro i _ hne; rw [if_neg]; rintro ⟨h1, _⟩
              exact hne (Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hP_nd)
                (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨i0.val, by omega⟩) (h1.trans hi0.1.symm))))
            · intro h; exact absurd (Finset.mem_univ i0) h
          · rw [if_neg hf]
            exact Finset.sum_eq_zero fun i _ => if_neg fun h => hf ⟨i, h⟩
        rw [hsum_fwd, hsum_bwd]
        dsimp only [f']
        by_cases h1 : isFwd x y
        · have h2 := hnot_both x y h1; simp only [h1, h2, ↓reduceIte]; ring
        · by_cases h2 : isFwd y x
          · simp only [h1, h2, ↓reduceIte]; ring
          · simp only [h1, h2, ↓reduceIte]; ring
      have htot : (∑ y : V, f' x y) - (∑ y : V, f x y) =
          (∑ i : Fin klen, if P[i.val]'(by omega) = x then (-5 : ℤ) else 0) +
          (∑ i : Fin klen, if P[i.val + 1]'(by omega) = x then (5 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hdiff]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (P[i.val + 1]'(by omega))]
          · simp
          · intro y _ hne; rw [if_neg]; rintro ⟨_, h2⟩; exact hne h2.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (P[i.val]'(by omega))]
          · simp
          · intro y _ hne; rw [if_neg]; rintro ⟨h1, _⟩; exact hne h1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
      have htele : (∑ i : Fin klen, if P[i.val]'(by omega) = x then (-5 : ℤ) else 0) +
          (∑ i : Fin klen, if P[i.val + 1]'(by omega) = x then (5 : ℤ) else 0) =
          -(if x = u0 then (5 : ℤ) else 0) + (if x = w0 then (5 : ℤ) else 0) := by
        have hP0 : P[0]'(List.length_pos_of_ne_nil hP_ne) = u0 := by
          rw [List.head?_eq_some_head hP_ne, Option.some.injEq, List.head_eq_getElem_zero] at hP_hh; exact hP_hh
        have hPl : P[klen]'(by omega) = w0 := by
          rw [List.getLast?_eq_some_getLast hP_ne, Option.some.injEq, List.getLast_eq_getElem] at hP_hl; exact hP_hl
        let F : ℕ → ℤ := fun r => if hr : r < P.length then (if P[r] = x then 5 else 0) else 0
        have hsum1 : (∑ i : Fin klen, if P[i.val]'(by omega) = x then (-5 : ℤ) else 0) =
            -(∑ r ∈ Finset.range klen, F r) := by
          rw [← Fin.sum_univ_eq_sum_range F klen, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [F, dif_pos (show i.val < P.length by omega)]
          split_ifs <;> ring
        have hsum2 : (∑ i : Fin klen, if P[i.val + 1]'(by omega) = x then (5 : ℤ) else 0) =
            ∑ r ∈ Finset.range klen, F (r + 1) := by
          rw [← Fin.sum_univ_eq_sum_range (fun r => F (r + 1)) klen]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [F, dif_pos (show i.val + 1 < P.length by omega)]
        rw [hsum1, hsum2]
        have ht := Finset.sum_range_sub F klen
        have hF0 : F 0 = if x = u0 then 5 else 0 := by
          simp only [F, dif_pos (List.length_pos_of_ne_nil hP_ne), hP0, eq_comm]
        have hFk : F klen = if x = w0 then 5 else 0 := by
          simp only [F, dif_pos (show klen < P.length by omega), hPl, eq_comm]
        rw [hF0, hFk] at ht
        rw [Finset.sum_sub_distrib] at ht
        linarith
      linarith
    have hf'_dvd : ∀ x : V, (5 : ℤ) ∣ ∑ y : V, f' x y := by
      intro x; rw [hdiv_eq x]
      have h1 := hf_dvd x
      have h2 : (5 : ℤ) ∣ (if x = u0 then 5 else 0) := by split_ifs <;> simp
      have h3 : (5 : ℤ) ∣ (if x = w0 then 5 else 0) := by split_ifs <;> simp
      exact dvd_add (dvd_sub h1 h2) h3
    refine ⟨f', ⟨hf'_anti, hf'_zero, hf'_bnd, hf'_dvd⟩, ?_⟩
    -- Show pot f' < pot f (decreases at u0 and w0, unchanged elsewhere)!
    have hu0_ne_w0 : u0 ≠ w0 := by intro h; subst h; omega
    have hdu0_ge5 : 5 ≤ ∑ v : V, f u0 v := by
      obtain ⟨q, hq⟩ := hf_dvd u0; omega
    have hdw0_le5 : ∑ v : V, f w0 v ≤ -5 := by
      obtain ⟨q, hq⟩ := hf_dvd w0; omega
    apply Finset.sum_lt_sum
    · intro x _
      rw [hdiv_eq x]
      by_cases h1 : x = u0
      · subst h1; rw [if_pos rfl, if_neg hu0_ne_w0]; omega
      · by_cases h2 : x = w0
        · subst h2; rw [if_neg h1, if_pos rfl]; omega
        · rw [if_neg h1, if_neg h2]; simp
    · refine ⟨u0, Finset.mem_univ u0, ?_⟩
      rw [hdiv_eq u0, if_pos rfl, if_neg hu0_ne_w0]
      omega
  -- Strong induction on pot f!
  have hdesc : ∀ (k : ℕ) (f : V → V → ℤ), Valid f → pot f ≤ k →
      ∃ f' : V → V → ℤ, Valid f' ∧ pot f' = 0 := by
    intro k
    induction k with
    | zero => intro f hv hle; exact ⟨f, hv, by omega⟩
    | succ k ih =>
      intro f hv hle
      by_cases h0 : pot f = 0
      · exact ⟨f, hv, h0⟩
      · obtain ⟨f', hv', hlt⟩ := himprove f hv (by omega)
        exact ih f' hv' (by omega)
  obtain ⟨f, ⟨h1, h2, h3, _⟩, hp0⟩ := hdesc (pot f0) f0 hf0_valid le_rfl
  refine ⟨f, h1, h2, h3, fun u => ?_⟩
  have h0 : (∑ v : V, f u v).natAbs = 0 :=
    Finset.sum_eq_zero_iff.mp hp0 u (Finset.mem_univ u)
  exact Int.natAbs_eq_zero.mp h0

end OMA.P_Tutte5Flow_Le10

theorem OMA.solution :
    OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H1_R1.H1 := by
  intro V _ G hcard10 hbr _hnot4 _hconn _hnoA
  classical
  -- Build oriented multigraph M from simple graph G using edgeSet subtypes
  let E := {e : Sym2 V // e ∈ G.edgeSet}
  let src : E → V := fun e => (Quot.out e.1).1
  let dst : E → V := fun e => (Quot.out e.1).2
  have hend : ∀ e : E, s(src e, dst e) = e.1 := fun e => by
    dsimp only [src, dst]; exact Quot.out_eq e.1
  have hadj_e : ∀ e : E, G.Adj (src e) (dst e) := fun e => by
    have hm := e.2; rw [← hend e] at hm; exact hm
  let M : OMA.P_Tutte5Flow_Le10.MGraph V := ⟨E, src, dst⟩
  have hM_br : M.Bridgeless := by
    intro e
    have hnb : ¬ G.IsBridge e.1 := hbr e.1 e.2
    rw [← hend e] at hnb
    rw [SimpleGraph.isBridge_iff] at hnb
    have hreach : (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (dst e) := by
      by_contra hnr; exact hnb hnr
    have hl : ∀ {a b : V}, (G.deleteEdges {s(src e, dst e)}).Walk a b → M.ReachDel e a b := by
      intro a b w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons u v' z hadj _ ih =>
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
        let e' : E := ⟨s(u, v'), hadj.1⟩
        have he'_ne : e' ≠ e := by
          intro h; apply hadj.2
          have := congrArg Subtype.val h
          simpa [e', hend e] using this
        have hdir : (src e' = u ∧ dst e' = v') ∨ (src e' = v' ∧ dst e' = u) :=
          Sym2.eq_iff.mp (hend e')
        exact Relation.ReflTransGen.head ⟨e', he'_ne, hdir⟩ ih
    obtain ⟨w⟩ := hreach
    exact hl w
  obtain ⟨φ, hnz, hbal⟩ := OMA.P_Tutte5Flow_Le10.mgraph_has_z5flow
    (Fintype.card V + Fintype.card M.E) V M hcard10 le_rfl hM_br
  -- Convert φ : E → ZMod 5 to antisymmetric g : V → V → ZMod 5
  let g : V → V → ZMod 5 := fun u v =>
    if h : G.Adj u v then
      let e : E := ⟨s(u, v), h⟩
      if src e = u ∧ dst e = v then φ e else -φ e
    else 0
  have hg_zero : ∀ u v, ¬ G.Adj u v → g u v = 0 := fun u v h => dif_neg h
  have hg_nz : ∀ u v, G.Adj u v → g u v ≠ 0 := by
    intro u v h
    simp only [g, dif_pos h]
    split_ifs <;> [exact hnz _; exact neg_ne_zero.mpr (hnz _)]
  have hg_anti : ∀ u v, g v u = -g u v := by
    intro u v
    by_cases h : G.Adj u v
    · have hne : u ≠ v := G.ne_of_adj h
      have he_eq : (⟨s(v, u), h.symm⟩ : E) = ⟨s(u, v), h⟩ := Subtype.ext (Sym2.eq_swap)
      simp only [g, dif_pos h, dif_pos h.symm, he_eq]
      have hdir := Sym2.eq_iff.mp (hend ⟨s(u, v), h⟩)
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnot : ¬ (src ⟨s(u, v), h⟩ = v ∧ dst ⟨s(u, v), h⟩ = u) := fun ⟨a, _⟩ => hne (h1.symm.trans a)
        rw [if_neg hnot, if_pos ⟨h1, h2⟩]
      · have hnot : ¬ (src ⟨s(u, v), h⟩ = u ∧ dst ⟨s(u, v), h⟩ = v) := fun ⟨a, _⟩ => hne (a.symm.trans h1)
        rw [if_pos ⟨h1, h2⟩, if_neg hnot, neg_neg]
    · have h' : ¬ G.Adj v u := fun hv => h hv.symm
      simp [g, h, h']
  have hg_bal : ∀ u, ∑ v, g u v = 0 := by
    intro u
    have h1 : (∑ v : V, g u v) = M.netFlow φ u := by
      have hsum_adj : (∑ v : V, g u v) = ∑ v ∈ G.neighborFinset u, g u v := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hnot
        exact hg_zero u v (fun h => hnot ((G.mem_neighborFinset u v).mpr h))
      have hnet_inc : M.netFlow φ u = ∑ e ∈ M.incEdges u,
          ((if src e = u then φ e else 0) - (if dst e = u then φ e else 0)) := by
        simp only [OMA.P_Tutte5Flow_Le10.MGraph.netFlow, ← Finset.sum_sub_distrib]
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hnot
        simp only [OMA.P_Tutte5Flow_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        simp [M, hnot.1, hnot.2]
      rw [hsum_adj, hnet_inc]
      refine Finset.sum_bij (fun v hv => (⟨s(u, v), (G.mem_neighborFinset u v).mp hv⟩ : E)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [OMA.P_Tutte5Flow_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Sym2.eq_iff.mp (hend ⟨s(u, v), (G.mem_neighborFinset u v).mp hv⟩) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · intro v1 hv1 v2 hv2 heq
        have hne2 : u ≠ v2 := G.ne_of_adj ((G.mem_neighborFinset u v2).mp hv2)
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, b⟩ | ⟨a, _⟩
        · exact b
        · exact absurd a hne2
      · intro e he
        simp only [OMA.P_Tutte5Flow_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with hs | hd
        · refine ⟨dst e, (G.mem_neighborFinset u (dst e)).mpr (hs ▸ hadj_e e), Subtype.ext ?_⟩
          dsimp only [M] at hs
          change s(u, dst e) = e.1
          rw [← hs, hend e]
        · refine ⟨src e, (G.mem_neighborFinset u (src e)).mpr (hd ▸ (hadj_e e).symm), Subtype.ext ?_⟩
          dsimp only [M] at hd
          change s(u, src e) = e.1
          rw [← hd, Sym2.eq_swap, hend e]
      · intro v hv
        have hadj := (G.mem_neighborFinset u v).mp hv
        have hne : u ≠ v := G.ne_of_adj hadj
        simp only [g, dif_pos hadj]
        rcases Sym2.eq_iff.mp (hend ⟨s(u, v), hadj⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_neg (fun hd => hne (hd.symm.trans h2)), sub_zero]
        · have hnot : ¬ (src ⟨s(u, v), hadj⟩ = u ∧ dst ⟨s(u, v), hadj⟩ = v) := fun ⟨a, _⟩ => hne (a.symm.trans h1)
          rw [if_neg hnot, if_neg (fun hs => hne (hs.symm.trans h1)), if_pos h2, zero_sub]
    rw [h1, hbal u]
  exact OMA.P_Tutte5Flow_Le10.tutte_lift_zmod5_to_int G g hg_anti hg_zero hg_nz hg_bal
