import OMAReductions.R_opg_m_n_cycle_covers_R2_H1_R1

-- Step opg-m-n-cycle-covers.R2.H1.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph OMA.S_opg_m_n_cycle_covers

namespace OMA.P_CycleCover_Le10

-- Finite multigraph on a finite vertex type V.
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

private def MGraph.IsCut {V : Type} [DecidableEq V] (M : MGraph V) (S : Finset V) (e : M.E) : Prop :=
  (M.src e ∈ S ∧ M.dst e ∉ S) ∨ (M.src e ∉ S ∧ M.dst e ∈ S)

private instance {V : Type} [DecidableEq V] (M : MGraph V) (S : Finset V) : DecidablePred (M.IsCut S) :=
  fun e => inferInstanceAs (Decidable ((M.src e ∈ S ∧ M.dst e ∉ S) ∨ (M.src e ∉ S ∧ M.dst e ∈ S)))

private def MGraph.cutEdges {V : Type} [DecidableEq V] (M : MGraph V) (S : Finset V) : Finset M.E :=
  Finset.univ.filter fun e => M.IsCut S e

private lemma MGraph.mem_cutEdges {V : Type} [DecidableEq V] (M : MGraph V) (S : Finset V) (e : M.E) :
    e ∈ M.cutEdges S ↔ M.IsCut S e := by
  simp [MGraph.cutEdges]

private lemma MGraph.card_cutEdges {V : Type} [DecidableEq V] (M : MGraph V) (S : Finset V) :
    (M.cutEdges S).card = ∑ e : M.E, if M.IsCut S e then (1 : ℕ) else 0 :=
  Finset.card_filter _ _

private def MGraph.deg {V : Type} [DecidableEq V] (M : MGraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun e => M.src e = v).card + (Finset.univ.filter fun e => M.dst e = v).card

private def MGraph.incEdges {V : Type} [DecidableEq V] (M : MGraph V) (v : V) : Finset M.E :=
  Finset.univ.filter fun e => M.src e = v ∨ M.dst e = v

private lemma MGraph.deg_eq_incEdges_card {V : Type} [DecidableEq V] (M : MGraph V)
    (hnl : ∀ e : M.E, M.src e ≠ M.dst e) (v : V) :
    M.deg v = (M.incEdges v).card := by
  have hunion : M.incEdges v =
      (Finset.univ.filter fun e => M.src e = v) ∪ (Finset.univ.filter fun e => M.dst e = v) := by
    ext e; simp [MGraph.incEdges]
  have hdisj : Disjoint (Finset.univ.filter fun e => M.src e = v)
      (Finset.univ.filter fun e => M.dst e = v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hnl e (h1.trans h2.symm)
  rw [hunion, Finset.card_union_of_disjoint hdisj, MGraph.deg]

-- Cut characterization of bridgelessness: M is bridgeless iff no cut has size 1!
private lemma bridgeless_iff_no_cut_one {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V) :
    M.Bridgeless ↔ ∀ S : Finset V, (M.cutEdges S).card ≠ 1 := by
  classical
  constructor
  · intro hbr S hcard
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard
    have he0_cut : M.IsCut S e0 := by
      have : e0 ∈ M.cutEdges S := by rw [he0]; simp
      exact (Finset.mem_filter.mp this).2
    have hstay : ∀ {a b : V}, M.ReachDel e0 a b → (a ∈ S ↔ b ∈ S) := by
      intro a b hr
      induction hr with
      | refl => exact Iff.rfl
      | @tail y z _ hstep ih =>
        obtain ⟨e, he, hdir⟩ := hstep
        have hnot_cut : ¬ M.IsCut S e := by
          intro hc
          have : e ∈ M.cutEdges S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          rw [he0, Finset.mem_singleton] at this
          exact he this
        have hyz : y ∈ S ↔ z ∈ S := by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · constructor <;> intro h
            · by_contra hz; exact hnot_cut (Or.inl ⟨h, hz⟩)
            · by_contra hy; exact hnot_cut (Or.inr ⟨hy, h⟩)
          · constructor <;> intro h
            · by_contra hz; exact hnot_cut (Or.inr ⟨hz, h⟩)
            · by_contra hy; exact hnot_cut (Or.inl ⟨h, hy⟩)
        exact ih.trans hyz
    have hiff := hstay (hbr e0)
    rcases he0_cut with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h1 (hiff.mpr h2)
  · intro hnocut e0
    by_contra hnr
    let S : Finset V := Finset.univ.filter fun w => M.ReachDel e0 (M.src e0) w
    have hsrc : M.src e0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hdst : M.dst e0 ∉ S := fun h => hnr (Finset.mem_filter.mp h).2
    have hcut_eq : M.cutEdges S = {e0} := by
      ext e
      simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hc
        by_contra hne
        rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · have h1 : M.ReachDel e0 (M.src e0) (M.src e) := (Finset.mem_filter.mp hs).2
          have h2 : M.ReachDel e0 (M.src e0) (M.dst e) :=
            Relation.ReflTransGen.tail h1 ⟨e, hne, Or.inl ⟨rfl, rfl⟩⟩
          exact hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        · have h1 : M.ReachDel e0 (M.src e0) (M.dst e) := (Finset.mem_filter.mp hd).2
          have h2 : M.ReachDel e0 (M.src e0) (M.src e) :=
            Relation.ReflTransGen.tail h1 ⟨e, hne, Or.inr ⟨rfl, rfl⟩⟩
          exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      · rintro rfl; exact Or.inl ⟨hsrc, hdst⟩
    exact hnocut S (by rw [hcut_eq, Finset.card_singleton])

-- Nowhere-zero ZMod 2 × ZMod 2 flow (4-flow / 2-binary-cycle cover).
private def MGraph.netFlow4 {V : Type} [DecidableEq V] (M : MGraph V) (φ : M.E → ZMod 2 × ZMod 2)
    (v : V) : ZMod 2 × ZMod 2 :=
  (∑ e : M.E, if M.src e = v then φ e else 0) + (∑ e : M.E, if M.dst e = v then φ e else 0)

private def MGraph.HasZ4Flow {V : Type} [DecidableEq V] (M : MGraph V) : Prop :=
  ∃ φ : M.E → ZMod 2 × ZMod 2, (∀ e, φ e ≠ 0) ∧ ∀ v, M.netFlow4 φ v = 0

private lemma z4_add_self (a : ZMod 2 × ZMod 2) : a + a = 0 := by revert a; decide

private lemma z4_split_nz (c : ZMod 2 × ZMod 2) (hc : c ≠ 0) :
    ∃ a b : ZMod 2 × ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a + b = c := by
  revert c hc; decide

private lemma z4_quad_fill (a b : ZMod 2 × ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c0 c1 c2 c3 : ZMod 2 × ZMod 2,
      c0 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ c3 ≠ 0 ∧
      a + c0 + c3 = 0 ∧ a + c0 + c1 = 0 ∧ b + c1 + c2 = 0 ∧ b + c2 + c3 = 0 := by
  revert a b ha hb; decide

-- 1. Delete a loop.
private lemma lift_del_loop {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V) (e0 : M.E)
    (hloop : M.src e0 = M.dst e0) :
    let M' : MGraph V := ⟨{e : M.E // e ≠ e0}, fun e => M.src e.1, fun e => M.dst e.1⟩
    (∀ v, M'.deg v ≤ M.deg v) ∧ (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ4Flow → M.HasZ4Flow) := by
  intro M'
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [MGraph.deg, M']
    have h1 : ∀ f : M.E → V,
        (Finset.univ.filter fun e : {e : M.E // e ≠ e0} => f e.1 = v).card ≤
        (Finset.univ.filter fun e : M.E => f e = v).card := by
      intro f
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro e he; simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at he ⊢; exact he
      · intro a _ b _ h; exact Subtype.ext h
    exact Nat.add_le_add (h1 M.src) (h1 M.dst)
  · intro hbr
    rw [bridgeless_iff_no_cut_one] at hbr ⊢
    intro S
    have hcard : (M'.cutEdges S).card = (M.cutEdges S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hne : e ≠ e0 := by
          rintro rfl
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hloop] at h1; exact h2 h1
          · rw [hloop] at h1; exact h1 h2
        exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    rw [hcard]; exact hbr S
  · rintro ⟨φ', hnz', hbal'⟩
    refine ⟨fun e => if h : e = e0 then (1, 0) else φ' ⟨e, h⟩, ?_, ?_⟩
    · intro e; by_cases h : e = e0
      · simp [h]
      · simp [h, hnz']
    · intro v
      have hsub : ∀ f : M.E → ZMod 2 × ZMod 2,
          (∑ e : M.E, f e) = f e0 + ∑ e : {e : M.E // e ≠ e0}, f e.1 := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
        congr 1
        refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_erase.mp he).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, rfl⟩
        · intro _ _; rfl
      simp only [MGraph.netFlow4]
      rw [hsub (fun e => if M.src e = v then (if h : e = e0 then (1, 0) else φ' ⟨e, h⟩) else 0),
          hsub (fun e => if M.dst e = v then (if h : e = e0 then (1, 0) else φ' ⟨e, h⟩) else 0)]
      have hsum_eq : (∑ e : {e : M.E // e ≠ e0}, if M.src e.1 = v then (if h : e.1 = e0 then (1, 0) else φ' ⟨e.1, h⟩) else 0) +
          (∑ e : {e : M.E // e ≠ e0}, if M.dst e.1 = v then (if h : e.1 = e0 then (1, 0) else φ' ⟨e.1, h⟩) else 0) =
          M'.netFlow4 φ' v := by
        simp only [MGraph.netFlow4, M']
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> simp [e.2]
      have hself : (if M.src e0 = v then (if h : e0 = e0 then ((1 : ZMod 2), (0 : ZMod 2)) else φ' ⟨e0, h⟩) else 0) +
          (if M.dst e0 = v then (if h : e0 = e0 then ((1 : ZMod 2), (0 : ZMod 2)) else φ' ⟨e0, h⟩) else 0) = 0 := by
        rw [hloop]; exact z4_add_self _
      have hbalv := hbal' v
      rw [← hsum_eq] at hbalv
      calc _ = ((if M.src e0 = v then (if h : e0 = e0 then (1, 0) else φ' ⟨e0, h⟩) else 0) +
                (if M.dst e0 = v then (if h : e0 = e0 then (1, 0) else φ' ⟨e0, h⟩) else 0)) +
               ((∑ e : {e : M.E // e ≠ e0}, if M.src e.1 = v then (if h : e.1 = e0 then (1, 0) else φ' ⟨e.1, h⟩) else 0) +
                (∑ e : {e : M.E // e ≠ e0}, if M.dst e.1 = v then (if h : e.1 = e0 then (1, 0) else φ' ⟨e.1, h⟩) else 0)) := by abel
        _ = 0 + 0 := by rw [hself, hbalv]
        _ = 0 := zero_add 0

-- 2. Delete a degree-0 vertex.
private lemma lift_del_deg0 {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V) (v0 : V)
    (hiso : ∀ e : M.E, M.src e ≠ v0 ∧ M.dst e ≠ v0) :
    let V' := {v : V // v ≠ v0}
    let M' : MGraph V' := ⟨M.E, fun e => ⟨M.src e, (hiso e).1⟩, fun e => ⟨M.dst e, (hiso e).2⟩⟩
    (∀ v : V', M'.deg v = M.deg v.1) ∧ (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ4Flow → M.HasZ4Flow) := by
  intro V' M'
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨v, hv⟩
    simp only [MGraph.deg, M', V', Subtype.mk.injEq]
  · intro hbr
    rw [bridgeless_iff_no_cut_one] at hbr ⊢
    intro S'
    let S : Finset V := S'.image Subtype.val
    have hmem : ∀ (x : V) (hx : x ≠ v0), x ∈ S ↔ (⟨x, hx⟩ : V') ∈ S' := by
      intro x hx
      simp only [S, Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ => by have : a = ⟨x, hx⟩ := Subtype.ext h; rwa [← this],
        fun h => ⟨⟨x, hx⟩, h, rfl⟩⟩
    have hcut : M'.cutEdges S' = M.cutEdges S := by
      ext e
      rw [MGraph.mem_cutEdges, MGraph.mem_cutEdges]
      simp only [MGraph.IsCut, M']
      rw [← hmem _ (hiso e).1, ← hmem _ (hiso e).2]
    rw [hcut]; exact hbr S
  · rintro ⟨φ', hnz', hbal'⟩
    refine ⟨φ', hnz', fun v => ?_⟩
    by_cases hv : v = v0
    · rw [hv]
      simp only [MGraph.netFlow4]
      have h1 : (∑ e : M.E, if M.src e = v0 then φ' e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => if_neg (hiso e).1
      have h2 : (∑ e : M.E, if M.dst e = v0 then φ' e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => if_neg (hiso e).2
      rw [h1, h2, zero_add]
    · have h0 := hbal' ⟨v, hv⟩
      simp only [MGraph.netFlow4, M', V', Subtype.mk.injEq] at h0
      exact h0

-- 3. No degree-1 vertex in a loopless bridgeless multigraph.
private lemma not_deg1_of_bridgeless {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (hbr : M.Bridgeless) (hnl : ∀ e : M.E, M.src e ≠ M.dst e) (v0 : V) :
    M.deg v0 ≠ 1 := by
  intro hcard
  rw [bridgeless_iff_no_cut_one] at hbr
  apply hbr {v0}
  have hcut : M.cutEdges {v0} = M.incEdges v0 := by
    ext e
    simp only [MGraph.cutEdges, MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      MGraph.IsCut, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact Or.inl h1; exact Or.inr h2]
    · rintro (h1 | h2)
      · exact Or.inl ⟨h1, fun h2 => hnl e (h1.trans h2.symm)⟩
      · exact Or.inr ⟨fun h1 => hnl e (h1.trans h2.symm), h2⟩
  rw [hcut, ← M.deg_eq_incEdges_card hnl v0, hcard]

-- Helper for summing/counting over a type with two distinguished elements removed.
private lemma sum_remove_two {E : Type} [Fintype E] [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (e1 e2 : E) (he12 : e1 ≠ e2) (f : E → M) :
    (∑ e : E, f e) = f e1 + f e2 + ∑ e : {e : E // e ≠ e1 ∧ e ≠ e2}, f e.1 := by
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

-- 4. Suppress a degree-2 vertex (preserves deg, bridgelessness, and lifts Z4Flow!).
private lemma lift_suppress_deg2 {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (hnl : ∀ e : M.E, M.src e ≠ M.dst e) (v0 : V) (e1 e2 : M.E) (he12 : e1 ≠ e2)
    (hinc : M.incEdges v0 = {e1, e2}) :
    let other (e : M.E) : V := if M.src e = v0 then M.dst e else M.src e
    let u1 := other e1
    let u2 := other e2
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
    let src' : E' → V' := fun | none => ⟨u1, hu1⟩ | some e => ⟨M.src e.1, (hout e.1 e.2.1 e.2.2).1⟩
    let dst' : E' → V' := fun | none => ⟨u2, hu2⟩ | some e => ⟨M.dst e.1, (hout e.1 e.2.1 e.2.2).2⟩
    let M' : MGraph V' := ⟨E', src', dst'⟩
    (∀ v : V', M'.deg v = M.deg v.1) ∧ (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ4Flow → M.HasZ4Flow) := by
  intro other u1 u2 hu1 hu2 hout V' E' src' dst' M'
  have hend1 : (M.src e1 = v0 ∧ M.dst e1 = u1) ∨ (M.src e1 = u1 ∧ M.dst e1 = v0) := by
    have hm1 : e1 ∈ M.incEdges v0 := by rw [hinc]; simp
    simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
    dsimp only [u1, other]
    rcases hm1 with h | h
    · left; exact ⟨h, by simp [h]⟩
    · right; exact ⟨by rw [if_neg (h ▸ hnl e1)], h⟩
  have hend2 : (M.src e2 = v0 ∧ M.dst e2 = u2) ∨ (M.src e2 = u2 ∧ M.dst e2 = v0) := by
    have hm2 : e2 ∈ M.incEdges v0 := by rw [hinc]; simp
    simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm2
    dsimp only [u2, other]
    rcases hm2 with h | h
    · left; exact ⟨h, by simp [h]⟩
    · right; exact ⟨by rw [if_neg (h ▸ hnl e2)], h⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Degree preservation: M'.deg ⟨x, hx⟩ = M.deg x
    intro ⟨x, hx⟩
    have hcard_eq : ∀ (E : Type) [Fintype E] (p : E → Prop) [DecidablePred p],
        (Finset.univ.filter p).card = ∑ e : E, if p e then 1 else 0 := fun _ _ p _ => Finset.card_filter p Finset.univ
    simp only [MGraph.deg, M', hcard_eq, E', Fintype.sum_option, src', dst', V', Subtype.mk.injEq]
    rw [sum_remove_two e1 e2 he12 (fun e => if M.src e = x then (1 : ℕ) else 0),
        sum_remove_two e1 e2 he12 (fun e => if M.dst e = x then (1 : ℕ) else 0)]
    have hc1 : (if M.src e1 = x then (1 : ℕ) else 0) + (if M.dst e1 = x then 1 else 0) = if u1 = x then 1 else 0 := by
      rcases hend1 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd, if_neg (Ne.symm hx)] <;> omega
    have hc2 : (if M.src e2 = x then (1 : ℕ) else 0) + (if M.dst e2 = x then 1 else 0) = if u2 = x then 1 else 0 := by
      rcases hend2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd, if_neg (Ne.symm hx)] <;> omega
    omega
  · -- Bridgelessness via cuts!
    intro hbr
    rw [bridgeless_iff_no_cut_one] at hbr ⊢
    intro S'
    let S0 : Finset V := S'.image Subtype.val
    have hmem0 : ∀ (x : V) (hx : x ≠ v0), x ∈ S0 ↔ (⟨x, hx⟩ : V') ∈ S' := by
      intro x hx; simp only [S0, Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ => by have : a = ⟨x, hx⟩ := Subtype.ext h; rwa [← this],
        fun h => ⟨⟨x, hx⟩, h, rfl⟩⟩
    have hv0_not : v0 ∉ S0 := by
      simp only [S0, Finset.mem_image, not_exists, not_and]; rintro ⟨x, hx⟩ _ h; exact hx h
    -- Choose S ⊆ V: put v0 in S iff u1 ∈ S' and u2 ∈ S'; else leave v0 out of S!
    let S : Finset V := if (⟨u1, hu1⟩ : V') ∈ S' ∧ (⟨u2, hu2⟩ : V') ∈ S' then insert v0 S0 else S0
    have hmemS : ∀ (x : V) (hx : x ≠ v0), x ∈ S ↔ (⟨x, hx⟩ : V') ∈ S' := by
      intro x hx; dsimp only [S]
      split_ifs
      · simp only [Finset.mem_insert, hx, false_or]; exact hmem0 x hx
      · exact hmem0 x hx
    have hcard_eq : (M'.cutEdges S').card = (M.cutEdges S).card := by
      rw [MGraph.card_cutEdges, MGraph.card_cutEdges]
      have hopt : (∑ e : M'.E, if M'.IsCut S' e then (1 : ℕ) else 0) =
          (if M'.IsCut S' none then (1 : ℕ) else 0) +
          ∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M'.IsCut S' (some e) then (1 : ℕ) else 0 :=
        Fintype.sum_option _
      rw [hopt, sum_remove_two e1 e2 he12 (fun e => if M.IsCut S e then (1 : ℕ) else 0)]
      have hrest : (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M'.IsCut S' (some e) then (1 : ℕ) else 0) =
          (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.IsCut S e.1 then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : M'.IsCut S' (some e) ↔ M.IsCut S e.1 := by
          simp only [MGraph.IsCut, M', src', dst']
          rw [← hmemS _ (hout e.1 e.2.1 e.2.2).1, ← hmemS _ (hout e.1 e.2.1 e.2.2).2]
        simp [hiff]
      rw [hrest]
      have hfront : (if M'.IsCut S' none then (1 : ℕ) else 0) =
          (if M.IsCut S e1 then 1 else 0) + (if M.IsCut S e2 then 1 else 0) := by
        have h1 : M.IsCut S e1 ↔ ((v0 ∈ S ∧ u1 ∉ S) ∨ (v0 ∉ S ∧ u1 ∈ S)) := by
          simp only [MGraph.IsCut]
          rcases hend1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [hs, hd]
          · rw [hs, hd]
            exact ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
        have h2 : M.IsCut S e2 ↔ ((v0 ∈ S ∧ u2 ∉ S) ∨ (v0 ∉ S ∧ u2 ∈ S)) := by
          simp only [MGraph.IsCut]
          rcases hend2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [hs, hd]
          · rw [hs, hd]
            exact ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
        have h0 : M'.IsCut S' none ↔ ((u1 ∈ S ∧ u2 ∉ S) ∨ (u1 ∉ S ∧ u2 ∈ S)) := by
          simp only [MGraph.IsCut, M', src', dst', ← hmemS u1 hu1, ← hmemS u2 hu2]
        have hv0_iff : v0 ∈ S ↔ u1 ∈ S ∧ u2 ∈ S := by
          dsimp only [S]
          by_cases h : (⟨u1, hu1⟩ : V') ∈ S' ∧ (⟨u2, hu2⟩ : V') ∈ S'
          · rw [if_pos h]
            simp only [Finset.mem_insert, true_or, true_iff]
            exact ⟨Or.inr ((hmem0 u1 hu1).mpr h.1), Or.inr ((hmem0 u2 hu2).mpr h.2)⟩
          · rw [if_neg h]
            simp only [hv0_not, false_iff]
            rintro ⟨a, b⟩; exact h ⟨(hmem0 u1 hu1).mp a, (hmem0 u2 hu2).mp b⟩
        by_cases hu1S : u1 ∈ S <;> by_cases hu2S : u2 ∈ S
        · have hv0S : v0 ∈ S := hv0_iff.mpr ⟨hu1S, hu2S⟩
          simp [h0, h1, h2, hu1S, hu2S, hv0S]
        · have hv0S : v0 ∉ S := fun hh => hu2S (hv0_iff.mp hh).2
          simp [h0, h1, h2, hu1S, hu2S, hv0S]
        · have hv0S : v0 ∉ S := fun hh => hu1S (hv0_iff.mp hh).1
          simp [h0, h1, h2, hu1S, hu2S, hv0S]
        · have hv0S : v0 ∉ S := fun hh => hu1S (hv0_iff.mp hh).1
          simp [h0, h1, h2, hu1S, hu2S, hv0S]
      rw [hfront]
    rw [hcard_eq]; exact hbr S
  · -- Z4Flow lifting: give e1 and e2 the exact same value c = φ' none!
    rintro ⟨φ', hnz', hbal'⟩
    let c : ZMod 2 × ZMod 2 := φ' none
    let φ : M.E → ZMod 2 × ZMod 2 := fun e =>
      if h1 : e = e1 then c else if h2 : e = e2 then c else φ' (some ⟨e, h1, h2⟩)
    refine ⟨φ, ?_, ?_⟩
    · intro e; dsimp only [φ]
      split_ifs with h1 h2
      · exact hnz' none
      · exact hnz' none
      · exact hnz' (some ⟨e, h1, h2⟩)
    · intro x
      have hc1 : (if M.src e1 = x then φ e1 else 0) + (if M.dst e1 = x then φ e1 else 0) =
          (if v0 = x then c else 0) + (if u1 = x then c else 0) := by
        have hφ1 : φ e1 = c := by simp [φ]
        rw [hφ1]; rcases hend1 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd] <;> abel
      have hc2 : (if M.src e2 = x then φ e2 else 0) + (if M.dst e2 = x then φ e2 else 0) =
          (if v0 = x then c else 0) + (if u2 = x then c else 0) := by
        have hφ2 : φ e2 = c := by simp [φ, he12.symm]
        rw [hφ2]; rcases hend2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd] <;> abel
      simp only [MGraph.netFlow4]
      rw [sum_remove_two e1 e2 he12 (fun e => if M.src e = x then φ e else 0),
          sum_remove_two e1 e2 he12 (fun e => if M.dst e = x then φ e else 0)]
      have hrest : ∀ f : M.E → V,
          (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if f e.1 = x then φ e.1 else 0) =
          (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if f e.1 = x then φ' (some e) else 0) := by
        intro f; refine Finset.sum_congr rfl fun e _ => ?_; simp [φ, e.2.1, e.2.2]
      rw [hrest M.src, hrest M.dst]
      have hrearr :
          (if M.src e1 = x then φ e1 else 0) + (if M.src e2 = x then φ e2 else 0) +
          (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = x then φ' (some e) else 0) +
          ((if M.dst e1 = x then φ e1 else 0) + (if M.dst e2 = x then φ e2 else 0) +
          (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = x then φ' (some e) else 0)) =
          ((if M.src e1 = x then φ e1 else 0) + (if M.dst e1 = x then φ e1 else 0)) +
          ((if M.src e2 = x then φ e2 else 0) + (if M.dst e2 = x then φ e2 else 0)) +
          ((∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = x then φ' (some e) else 0) +
           (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = x then φ' (some e) else 0)) := by abel
      rw [hrearr, hc1, hc2]
      have hcancel : ((if v0 = x then c else 0) + (if u1 = x then c else 0)) +
          ((if v0 = x then c else 0) + (if u2 = x then c else 0)) =
          (if u1 = x then c else 0) + (if u2 = x then c else 0) := by
        calc _ = ((if v0 = x then c else 0) + (if v0 = x then c else 0)) +
                 ((if u1 = x then c else 0) + (if u2 = x then c else 0)) := by abel
          _ = 0 + ((if u1 = x then c else 0) + (if u2 = x then c else 0)) := by rw [z4_add_self]
          _ = _ := zero_add _
      rw [hcancel]
      by_cases hxv0 : x = v0
      · rw [hxv0, if_neg hu1, if_neg hu2]
        have h0s : (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = v0 then φ' (some e) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2.1 e.2.2).1
        have h0d : (∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = v0 then φ' (some e) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2.1 e.2.2).2
        rw [h0s, h0d]; simp
      · have h0 := hbal' ⟨x, hxv0⟩
        simp only [MGraph.netFlow4, M', V', E', Fintype.sum_option, src', dst', Subtype.mk.injEq] at h0
        calc _ = ((if u1 = x then c else 0) + ∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.src e.1 = x then φ' (some e) else 0) +
                 ((if u2 = x then c else 0) + ∑ e : {e : M.E // e ≠ e1 ∧ e ≠ e2}, if M.dst e.1 = x then φ' (some e) else 0) := by abel
          _ = 0 := h0

-- 5a. Delete a 3-parallel component θ_3 (u, v with 3 edges e1, e2, e3, deg = 3).
private lemma lift_theta3 {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (u v : V) (huv : u ≠ v) (e1 e2 e3 : M.E) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (he_ends : ∀ e ∈ ({e1, e2, e3} : Finset M.E), (M.src e = u ∧ M.dst e = v) ∨ (M.src e = v ∧ M.dst e = u))
    (hout : ∀ e : M.E, e ∉ ({e1, e2, e3} : Finset M.E) →
      M.src e ≠ u ∧ M.src e ≠ v ∧ M.dst e ≠ u ∧ M.dst e ≠ v) :
    let D : Finset M.E := {e1, e2, e3}
    let V' := {w : V // w ≠ u ∧ w ≠ v}
    let M' : MGraph V' := ⟨{e : M.E // e ∉ D},
      fun e => ⟨M.src e.1, (hout e.1 e.2).1, (hout e.1 e.2).2.1⟩,
      fun e => ⟨M.dst e.1, (hout e.1 e.2).2.2.1, (hout e.1 e.2).2.2.2⟩⟩
    (∀ w : V', M'.deg w ≤ M.deg w.1) ∧ (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ4Flow → M.HasZ4Flow) := by
  intro D V' M'
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨w, hw⟩
    simp only [MGraph.deg, M', V', Subtype.mk.injEq]
    have hle : ∀ f : M.E → V, (Finset.univ.filter fun e : {e : M.E // e ∉ D} => f e.1 = w).card ≤
        (Finset.univ.filter fun e : M.E => f e = w).card := by
      intro f; refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro e he; simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at he ⊢; exact he
      · intro a _ b _ h; exact Subtype.ext h
    exact Nat.add_le_add (hle M.src) (hle M.dst)
  · intro hbr
    rw [bridgeless_iff_no_cut_one] at hbr ⊢
    intro S'
    let S : Finset V := S'.image Subtype.val
    have hmem : ∀ (x : V) (hx : x ≠ u ∧ x ≠ v), x ∈ S ↔ (⟨x, hx⟩ : V') ∈ S' := by
      intro x hx; simp only [S, Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ => by have : a = ⟨x, hx⟩ := Subtype.ext h; rwa [← this],
        fun h => ⟨⟨x, hx⟩, h, rfl⟩⟩
    have huS : u ∉ S := by simp only [S, Finset.mem_image, not_exists, not_and]; rintro ⟨x, hx⟩ _ h; exact hx.1 h
    have hvS : v ∉ S := by simp only [S, Finset.mem_image, not_exists, not_and]; rintro ⟨x, hx⟩ _ h; exact hx.2 h
    have hcard : (M'.cutEdges S').card = (M.cutEdges S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        rw [MGraph.mem_cutEdges] at he ⊢
        simp only [MGraph.IsCut, M'] at he ⊢
        rwa [hmem _ ⟨(hout e.1 e.2).1, (hout e.1 e.2).2.1⟩, hmem _ ⟨(hout e.1 e.2).2.2.1, (hout e.1 e.2).2.2.2⟩]
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        rw [MGraph.mem_cutEdges] at he
        simp only [MGraph.IsCut] at he
        have heD : e ∉ D := by
          intro hmemD
          rcases he_ends e hmemD with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
            rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [hs] at a <;> rw [hd] at b <;> contradiction
        refine ⟨⟨e, heD⟩, ?_, rfl⟩
        rw [MGraph.mem_cutEdges]
        simp only [MGraph.IsCut, M']
        rwa [← hmem _ ⟨(hout e heD).1, (hout e heD).2.1⟩, ← hmem _ ⟨(hout e heD).2.2.1, (hout e heD).2.2.2⟩]
    rw [hcard]; exact hbr S
  · rintro ⟨φ', hnz', hbal'⟩
    let φ : M.E → ZMod 2 × ZMod 2 := fun e =>
      if h : e ∈ D then (if e = e1 then (1, 0) else if e = e2 then (0, 1) else (1, 1))
      else φ' ⟨e, h⟩
    refine ⟨φ, ?_, ?_⟩
    · intro e; dsimp only [φ]
      by_cases h : e ∈ D
      · rw [dif_pos h]; split_ifs <;> decide
      · rw [dif_neg h]; exact hnz' ⟨e, h⟩
    · intro w
      have hsplit : ∀ g : M.E → ZMod 2 × ZMod 2,
          (∑ e : M.E, g e) = g e1 + g e2 + g e3 + ∑ e : {e : M.E // e ∉ D}, g e.1 := by
        intro g
        have h1 : (∑ e : M.E, g e) = (∑ e ∈ D, g e) + (∑ e ∈ Dᶜ, g e) := (Finset.sum_add_sum_compl D g).symm
        rw [h1]; congr 1
        · dsimp only [D]
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
          abel
        · refine Finset.sum_bij (fun e he => ⟨e, Finset.mem_compl.mp he⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_compl.mpr he, rfl⟩
          · intro _ _; rfl
      have hφ1 : φ e1 = (1, 0) := by simp [φ, D]
      have hφ2 : φ e2 = (0, 1) := by simp [φ, D, h12.symm]
      have hφ3 : φ e3 = (1, 1) := by simp [φ, D, h13.symm, h23.symm]
      have hφout : ∀ e : {e : M.E // e ∉ D}, φ e.1 = φ' e := fun e => dif_neg e.2
      have hce : ∀ e ∈ D, (if M.src e = w then φ e else 0) + (if M.dst e = w then φ e else 0) =
          if w = u ∨ w = v then φ e else 0 := by
        intro e he
        rcases he_ends e he with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd]
          by_cases hu : w = u
          · subst hu; simp [huv, huv.symm]
          · by_cases hv : w = v
            · subst hv; simp [huv, huv.symm]
            · simp [Ne.symm hu, Ne.symm hv, hu, hv]
        · rw [hs, hd]
          by_cases hu : w = u
          · subst hu; simp [huv, huv.symm]
          · by_cases hv : w = v
            · subst hv; simp [huv, huv.symm]
            · simp [Ne.symm hu, Ne.symm hv, hu, hv]
      simp only [MGraph.netFlow4]
      rw [hsplit (fun e => if M.src e = w then φ e else 0), hsplit (fun e => if M.dst e = w then φ e else 0)]
      have hcomb : ∀ a1 a2 a3 ar b1 b2 b3 br : ZMod 2 × ZMod 2,
          (a1 + a2 + a3 + ar) + (b1 + b2 + b3 + br) = (a1 + b1) + (a2 + b2) + (a3 + b3) + (ar + br) := fun _ _ _ _ _ _ _ _ => by abel
      rw [hcomb, hce e1 (by simp [D]), hce e2 (by simp [D]), hce e3 (by simp [D]), hφ1, hφ2, hφ3]
      have h3sum : (if w = u ∨ w = v then ((1 : ZMod 2), (0 : ZMod 2)) else 0) +
          (if w = u ∨ w = v then (0, 1) else 0) + (if w = u ∨ w = v then (1, 1) else 0) = 0 := by
        split_ifs <;> decide
      rw [h3sum, zero_add]
      have hrest : ∀ f : M.E → V, (∑ e : {e : M.E // e ∉ D}, if f e.1 = w then φ e.1 else 0) =
          (∑ e : {e : M.E // e ∉ D}, if f e.1 = w then φ' e else 0) := fun f =>
        Finset.sum_congr rfl fun e _ => by rw [hφout e]
      rw [hrest M.src, hrest M.dst]
      by_cases hw : w = u ∨ w = v
      · have h0s : (∑ e : {e : M.E // e ∉ D}, if M.src e.1 = w then φ' e else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (by rcases hw with rfl | rfl; exact (hout e.1 e.2).1; exact (hout e.1 e.2).2.1)
        have h0d : (∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = w then φ' e else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (by rcases hw with rfl | rfl; exact (hout e.1 e.2).2.2.1; exact (hout e.1 e.2).2.2.2)
        rw [h0s, h0d, zero_add]
      · push Not at hw
        have h0 := hbal' ⟨w, hw⟩
        simp only [MGraph.netFlow4, M', V', Subtype.mk.injEq] at h0
        exact h0

-- 5b. Reduce a 2-parallel pair (e1, e2 between u, v with external edges f1=(u,x), f2=(v,y)).
private lemma lift_parallel_2 {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (u v x y : V) (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (e1 e2 f1 f2 : M.E) (hnd : [e1, e2, f1, f2].Nodup)
    (he1 : (M.src e1 = u ∧ M.dst e1 = v) ∨ (M.src e1 = v ∧ M.dst e1 = u))
    (he2 : (M.src e2 = u ∧ M.dst e2 = v) ∨ (M.src e2 = v ∧ M.dst e2 = u))
    (hf1 : (M.src f1 = u ∧ M.dst f1 = x) ∨ (M.src f1 = x ∧ M.dst f1 = u))
    (hf2 : (M.src f2 = v ∧ M.dst f2 = y) ∨ (M.src f2 = y ∧ M.dst f2 = v))
    (hout : ∀ e : M.E, e ∉ ({e1, e2, f1, f2} : Finset M.E) →
      M.src e ≠ u ∧ M.src e ≠ v ∧ M.dst e ≠ u ∧ M.dst e ≠ v) :
    let D : Finset M.E := {e1, e2, f1, f2}
    let V' := {w : V // w ≠ u ∧ w ≠ v}
    let E' := Option {e : M.E // e ∉ D}
    let src' : E' → V' := fun | none => ⟨x, hxu, hxv⟩ | some e => ⟨M.src e.1, (hout e.1 e.2).1, (hout e.1 e.2).2.1⟩
    let dst' : E' → V' := fun | none => ⟨y, hyu, hyv⟩ | some e => ⟨M.dst e.1, (hout e.1 e.2).2.2.1, (hout e.1 e.2).2.2.2⟩
    let M' : MGraph V' := ⟨E', src', dst'⟩
    (∀ w : V', M'.deg w = M.deg w.1) ∧ (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ4Flow → M.HasZ4Flow) := by
  intro D V' E' src' dst' M'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd
  have hsplit : ∀ {A : Type} [AddCommMonoid A] (g : M.E → A),
      (∑ e : M.E, g e) = g e1 + g e2 + g f1 + g f2 + ∑ e : {e : M.E // e ∉ D}, g e.1 := by
    intro A _ g
    have h1 : (∑ e : M.E, g e) = (∑ e ∈ D, g e) + (∑ e ∈ Dᶜ, g e) := (Finset.sum_add_sum_compl D g).symm
    rw [h1]; congr 1
    · dsimp only [D]
      rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
      ac_rfl
    · refine Finset.sum_bij (fun e he => ⟨e, Finset.mem_compl.mp he⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_compl.mpr he, rfl⟩
      · intro _ _; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Degree preservation
    intro ⟨w, hwu, hwv⟩
    have hcf : ∀ (E : Type) [Fintype E] (p : E → Prop) [DecidablePred p],
        (Finset.univ.filter p).card = ∑ e : E, if p e then 1 else 0 := fun _ _ p _ => Finset.card_filter p Finset.univ
    simp only [MGraph.deg, M', hcf, E', Fintype.sum_option, src', dst', V', Subtype.mk.injEq]
    rw [hsplit (fun e => if M.src e = w then (1 : ℕ) else 0), hsplit (fun e => if M.dst e = w then (1 : ℕ) else 0)]
    have c1 : (if M.src e1 = w then (1 : ℕ) else 0) + (if M.dst e1 = w then 1 else 0) = 0 := by
      rcases he1 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd, if_neg (Ne.symm hwu), if_neg (Ne.symm hwv)]
    have c2 : (if M.src e2 = w then (1 : ℕ) else 0) + (if M.dst e2 = w then 1 else 0) = 0 := by
      rcases he2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd, if_neg (Ne.symm hwu), if_neg (Ne.symm hwv)]
    have c3 : (if M.src f1 = w then (1 : ℕ) else 0) + (if M.dst f1 = w then 1 else 0) = if x = w then 1 else 0 := by
      rcases hf1 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd, if_neg (Ne.symm hwu)] <;> omega
    have c4 : (if M.src f2 = w then (1 : ℕ) else 0) + (if M.dst f2 = w then 1 else 0) = if y = w then 1 else 0 := by
      rcases hf2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd, if_neg (Ne.symm hwv)] <;> omega
    omega
  · -- Bridgelessness via cuts!
    intro hbr
    rw [bridgeless_iff_no_cut_one] at hbr ⊢
    intro S'
    let S0 : Finset V := S'.image Subtype.val
    have hmem0 : ∀ (w : V) (hw : w ≠ u ∧ w ≠ v), w ∈ S0 ↔ (⟨w, hw⟩ : V') ∈ S' := by
      intro w hw; simp only [S0, Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ => by have : a = ⟨w, hw⟩ := Subtype.ext h; rwa [← this],
        fun h => ⟨⟨w, hw⟩, h, rfl⟩⟩
    have hu0 : u ∉ S0 := by simp only [S0, Finset.mem_image, not_exists, not_and]; rintro ⟨w, hw⟩ _ h; exact hw.1 h
    have hv0 : v ∉ S0 := by simp only [S0, Finset.mem_image, not_exists, not_and]; rintro ⟨w, hw⟩ _ h; exact hw.2 h
    let S : Finset V := if (⟨x, hxu, hxv⟩ : V') ∈ S' ∧ (⟨y, hyu, hyv⟩ : V') ∈ S' then insert u (insert v S0) else S0
    have hmemS : ∀ (w : V) (hw : w ≠ u ∧ w ≠ v), w ∈ S ↔ (⟨w, hw⟩ : V') ∈ S' := by
      intro w hw; dsimp only [S]
      split_ifs
      · simp only [Finset.mem_insert, hw.1, hw.2, false_or]; exact hmem0 w hw
      · exact hmem0 w hw
    have hcard_eq : (M'.cutEdges S').card = (M.cutEdges S).card := by
      have hcf : ∀ (E : Type) [Fintype E] (p : E → Prop) [DecidablePred p],
          (Finset.univ.filter p).card = ∑ e : E, if p e then 1 else 0 := fun _ _ p _ => Finset.card_filter p Finset.univ
      simp only [MGraph.cutEdges, hcf, M', E', Fintype.sum_option]
      rw [hsplit (fun e => if M.IsCut S e then (1 : ℕ) else 0)]
      have hrest : (∑ e : {e : M.E // e ∉ D}, if M'.IsCut S' (some e) then (1 : ℕ) else 0) =
          (∑ e : {e : M.E // e ∉ D}, if M.IsCut S e.1 then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : M'.IsCut S' (some e) ↔ M.IsCut S e.1 := by
          simp only [MGraph.IsCut, M', src', dst']
          rw [← hmemS _ ⟨(hout e.1 e.2).1, (hout e.1 e.2).2.1⟩, ← hmemS _ ⟨(hout e.1 e.2).2.2.1, (hout e.1 e.2).2.2.2⟩]
        simp [hiff]
      have huv_iff : (u ∈ S ↔ x ∈ S ∧ y ∈ S) ∧ (v ∈ S ↔ x ∈ S ∧ y ∈ S) := by
        dsimp only [S]
        by_cases h : (⟨x, hxu, hxv⟩ : V') ∈ S' ∧ (⟨y, hyu, hyv⟩ : V') ∈ S'
        · rw [if_pos h]
          have hxS : x ∈ insert u (insert v S0) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hmem0 x ⟨hxu, hxv⟩).mpr h.1))
          have hyS : y ∈ insert u (insert v S0) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hmem0 y ⟨hyu, hyv⟩).mpr h.2))
          simp [hxS, hyS]
        · rw [if_neg h]
          simp only [hu0, hv0, false_iff]
          exact ⟨fun ⟨a, b⟩ => h ⟨(hmem0 x ⟨hxu, hxv⟩).mp a, (hmem0 y ⟨hyu, hyv⟩).mp b⟩,
                 fun ⟨a, b⟩ => h ⟨(hmem0 x ⟨hxu, hxv⟩).mp a, (hmem0 y ⟨hyu, hyv⟩).mp b⟩⟩
      have huv_eq : u ∈ S ↔ v ∈ S := huv_iff.1.trans huv_iff.2.symm
      have h_e1 : ¬ M.IsCut S e1 := by
        simp only [MGraph.IsCut]
        rcases he1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h2 (huv_eq.mp h1)
          · exact h1 (huv_eq.mpr h2)
        · rw [hs, hd]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h2 (huv_eq.mpr h1)
          · exact h1 (huv_eq.mp h2)
      have h_e2 : ¬ M.IsCut S e2 := by
        simp only [MGraph.IsCut]
        rcases he2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h2 (huv_eq.mp h1)
          · exact h1 (huv_eq.mpr h2)
        · rw [hs, hd]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h2 (huv_eq.mpr h1)
          · exact h1 (huv_eq.mp h2)
      have h_f1 : M.IsCut S f1 ↔ ((u ∈ S ∧ x ∉ S) ∨ (u ∉ S ∧ x ∈ S)) := by
        simp only [MGraph.IsCut]
        rcases hf1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd]
        · rw [hs, hd]
          exact ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
      have h_f2 : M.IsCut S f2 ↔ ((v ∈ S ∧ y ∉ S) ∨ (v ∉ S ∧ y ∈ S)) := by
        simp only [MGraph.IsCut]
        rcases hf2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd]
        · rw [hs, hd]
          exact ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
      have h_none : M'.IsCut S' none ↔ ((x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)) := by
        simp only [MGraph.IsCut, M', src', dst', ← hmemS x ⟨hxu, hxv⟩, ← hmemS y ⟨hyu, hyv⟩]
      have hfront : (if M'.IsCut S' none then (1 : ℕ) else 0) =
          (if M.IsCut S e1 then 1 else 0) + (if M.IsCut S e2 then 1 else 0) +
          (if M.IsCut S f1 then 1 else 0) + (if M.IsCut S f2 then 1 else 0) := by
        rw [if_neg h_e1, if_neg h_e2]
        by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
        · have huS := huv_iff.1.mpr ⟨hxS, hyS⟩; have hvS := huv_iff.2.mpr ⟨hxS, hyS⟩
          simp [h_none, h_f1, h_f2, hxS, hyS, huS, hvS]
        · have huS : u ∉ S := fun hh => hyS (huv_iff.1.mp hh).2
          have hvS : v ∉ S := fun hh => hyS (huv_iff.2.mp hh).2
          simp [h_none, h_f1, h_f2, hxS, hyS, huS, hvS]
        · have huS : u ∉ S := fun hh => hxS (huv_iff.1.mp hh).1
          have hvS : v ∉ S := fun hh => hxS (huv_iff.2.mp hh).1
          simp [h_none, h_f1, h_f2, hxS, hyS, huS, hvS]
        · have huS : u ∉ S := fun hh => hxS (huv_iff.1.mp hh).1
          have hvS : v ∉ S := fun hh => hxS (huv_iff.2.mp hh).1
          simp [h_none, h_f1, h_f2, hxS, hyS, huS, hvS]
      rw [hrest, hfront]
    rw [hcard_eq]; exact hbr S
  · -- Lift Z4Flow using z4_split_nz!
    rintro ⟨φ', hnz', hbal'⟩
    let c := φ' none
    obtain ⟨a, b, ha, hb, hab⟩ := z4_split_nz c (hnz' none)
    let φ : M.E → ZMod 2 × ZMod 2 := fun e =>
      if h : e ∈ D then (if e = e1 then a else if e = e2 then b else c)
      else φ' (some ⟨e, h⟩)
    refine ⟨φ, ?_, ?_⟩
    · intro e; dsimp only [φ]
      by_cases h : e ∈ D
      · rw [dif_pos h]; split_ifs <;> [exact ha; exact hb; exact hnz' none]
      · rw [dif_neg h]; exact hnz' (some ⟨e, h⟩)
    · intro w
      have hφ1 : φ e1 = a := by simp [φ, D]
      have hφ2 : φ e2 = b := by simp [φ, D, Ne.symm h12]
      have hφf1 : φ f1 = c := by simp [φ, D, Ne.symm h13, Ne.symm h23]
      have hφf2 : φ f2 = c := by simp [φ, D, Ne.symm h14, Ne.symm h24]
      have hφout : ∀ e : {e : M.E // e ∉ D}, φ e.1 = φ' (some e) := fun e => dif_neg e.2
      simp only [MGraph.netFlow4]
      rw [hsplit (fun e => if M.src e = w then φ e else 0), hsplit (fun e => if M.dst e = w then φ e else 0)]
      have hcomb : ∀ a1 a2 a3 a4 ar b1 b2 b3 b4 br : ZMod 2 × ZMod 2,
          (a1 + a2 + a3 + a4 + ar) + (b1 + b2 + b3 + b4 + br) =
          (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (ar + br) := fun _ _ _ _ _ _ _ _ _ _ => by abel
      rw [hcomb]
      have hpair : ∀ (e : M.E) (p q : V), ((M.src e = p ∧ M.dst e = q) ∨ (M.src e = q ∧ M.dst e = p)) →
          (if M.src e = w then φ e else 0) + (if M.dst e = w then φ e else 0) =
          (if p = w then φ e else 0) + (if q = w then φ e else 0) := by
        intro e p q hpq; rcases hpq with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd] <;> abel
      rw [hpair e1 u v he1, hpair e2 u v he2, hpair f1 u x hf1, hpair f2 v y hf2, hφ1, hφ2, hφf1, hφf2]
      have hrest : ∀ f : M.E → V, (∑ e : {e : M.E // e ∉ D}, if f e.1 = w then φ e.1 else 0) =
          (∑ e : {e : M.E // e ∉ D}, if f e.1 = w then φ' (some e) else 0) := fun f =>
        Finset.sum_congr rfl fun e _ => by rw [hφout e]
      rw [hrest M.src, hrest M.dst]
      by_cases hwu : w = u
      · subst hwu
        have h0s : (∑ e : {e : M.E // e ∉ D}, if M.src e.1 = w then φ' (some e) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2).1
        have h0d : (∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = w then φ' (some e) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2).2.2.1
        simp only [h0s, h0d, Ne.symm huv, hxu, hyu, ↓reduceIte]
        calc _ = (a + b) + c := by abel
          _ = c + c := by rw [hab]
          _ = 0 := z4_add_self c
      · by_cases hwv : w = v
        · subst hwv
          have h0s : (∑ e : {e : M.E // e ∉ D}, if M.src e.1 = w then φ' (some e) else 0) = 0 :=
            Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2).2.1
          have h0d : (∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = w then φ' (some e) else 0) = 0 :=
            Finset.sum_eq_zero fun e _ => if_neg (hout e.1 e.2).2.2.2
          simp only [h0s, h0d, huv, hxv, hyv, ↓reduceIte]
          calc _ = (a + b) + c := by abel
            _ = c + c := by rw [hab]
            _ = 0 := z4_add_self c
        · have h0 := hbal' ⟨w, hwu, hwv⟩
          simp only [MGraph.netFlow4, M', V', E', Fintype.sum_option, src', dst', Subtype.mk.injEq] at h0
          simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte]
          calc _ = ((if x = w then c else 0) + ∑ e : {e : M.E // e ∉ D}, if M.src e.1 = w then φ' (some e) else 0) +
                   ((if y = w then c else 0) + ∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = w then φ' (some e) else 0) := by abel
            _ = 0 := h0

-- 6. Contract a 3-cycle in a simple 3-regular bridgeless graph!
private lemma lift_triangle {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e0 e1 e2 fa fb fc : M.E)
    (he0 : (M.src e0 = a ∧ M.dst e0 = b) ∨ (M.src e0 = b ∧ M.dst e0 = a))
    (he1 : (M.src e1 = b ∧ M.dst e1 = c) ∨ (M.src e1 = c ∧ M.dst e1 = b))
    (he2 : (M.src e2 = c ∧ M.dst e2 = a) ∨ (M.src e2 = a ∧ M.dst e2 = c))
    (hinc_a : M.incEdges a = {e0, e2, fa})
    (hinc_b : M.incEdges b = {e0, e1, fb})
    (hinc_c : M.incEdges c = {e1, e2, fc})
    (hfa_out : (M.src fa = a ∧ M.dst fa ∉ ({a, b, c} : Finset V)) ∨ (M.dst fa = a ∧ M.src fa ∉ ({a, b, c} : Finset V)))
    (hfb_out : (M.src fb = b ∧ M.dst fb ∉ ({a, b, c} : Finset V)) ∨ (M.dst fb = b ∧ M.src fb ∉ ({a, b, c} : Finset V)))
    (hfc_out : (M.src fc = c ∧ M.dst fc ∉ ({a, b, c} : Finset V)) ∨ (M.dst fc = c ∧ M.src fc ∉ ({a, b, c} : Finset V))) :
    let T : Finset V := {a, b, c}
    let D : Finset M.E := {e0, e1, e2}
    let V' := {x : V // x ∉ T ∨ x = a}
    let proj : V → V' := fun x => if h : x ∈ T then ⟨a, Or.inr rfl⟩ else ⟨x, Or.inl h⟩
    let M' : MGraph V' := ⟨{e : M.E // e ∉ D}, fun e => proj (M.src e.1), fun e => proj (M.dst e.1)⟩
    (∀ x : V', (x.1 ∉ T → M'.deg x = M.deg x.1) ∧ (x.1 = a → M'.deg x = 3)) ∧
    (M.Bridgeless → M'.Bridgeless) ∧ (M'.HasZ4Flow → M.HasZ4Flow) := by
  intro T D V' proj M'
  -- Distinctness of {e0, e1, e2, fa, fb, fc}
  have he_ne_f : ∀ e ∈ D, ∀ f ∈ ({fa, fb, fc} : Finset M.E), e ≠ f := by
    intro e he f hf heq; subst heq
    have hD_in : M.src e ∈ T ∧ M.dst e ∈ T := by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
      · rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
      · rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · rcases hfa_out with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by first | exact hD_in.2 | exact hD_in.1)
    · rcases hfb_out with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by first | exact hD_in.2 | exact hD_in.1)
    · rcases hfc_out with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by first | exact hD_in.2 | exact hD_in.1)
  have he01 : e0 ≠ e1 := by
    intro h; subst h
    rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hab (h1.symm.trans k1)
    · exact hac (h1.symm.trans k1)
    · exact hac (h2.symm.trans k2)
    · exact hbc (h1.symm.trans k1)
  have he02 : e0 ≠ e2 := by
    intro h; subst h
    rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hac (h1.symm.trans k1)
    · exact hbc (h2.symm.trans k2)
    · exact hbc (h1.symm.trans k1)
    · exact hab (h1.symm.trans k1).symm
  have he12 : e1 ≠ e2 := by
    intro h; subst h
    rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hbc (h1.symm.trans k1)
    · exact hab (h1.symm.trans k1).symm
    · exact hab (h2.symm.trans k2).symm
    · exact hbc (h2.symm.trans k2)
  have hfab : fa ≠ fb := by
    intro h; subst h
    rcases hfa_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfb_out with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hab (h1.symm.trans k1)
    · exact h2 (by rw [k1]; simp [T])
    · exact h2 (by rw [k1]; simp [T])
    · exact hab (h1.symm.trans k1)
  have hfac : fa ≠ fc := by
    intro h; subst h
    rcases hfa_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfc_out with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hac (h1.symm.trans k1)
    · exact h2 (by rw [k1]; simp [T])
    · exact h2 (by rw [k1]; simp [T])
    · exact hac (h1.symm.trans k1)
  have hfbc : fb ≠ fc := by
    intro h; subst h
    rcases hfb_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfc_out with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hbc (h1.symm.trans k1)
    · exact h2 (by rw [k1]; simp [T])
    · exact h2 (by rw [k1]; simp [T])
    · exact hbc (h1.symm.trans k1)
  have hfaD : fa ∉ D := fun h => he_ne_f fa h fa (by simp) rfl
  have hfbD : fb ∉ D := fun h => he_ne_f fb h fb (by simp) rfl
  have hfcD : fc ∉ D := fun h => he_ne_f fc h fc (by simp) rfl
  have hT_inc : ∀ e : M.E, e ∉ D → (M.src e ∈ T ↔ (e = fa ∧ M.src fa = a) ∨ (e = fb ∧ M.src fb = b) ∨ (e = fc ∧ M.src fc = c)) ∧
      (M.dst e ∈ T ↔ (e = fa ∧ M.dst fa = a) ∨ (e = fb ∧ M.dst fb = b) ∨ (e = fc ∧ M.dst fc = c)) := by
    intro e heD
    have hnot0 : e ≠ e0 := fun h => heD (by simp [D, h])
    have hnot1 : e ≠ e1 := fun h => heD (by simp [D, h])
    have hnot2 : e ≠ e2 := fun h => heD (by simp [D, h])
    constructor
    · constructor
      · intro h
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with hs | hs | hs
        · have : e ∈ M.incEdges a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hs⟩
          rw [hinc_a] at this; simp only [Finset.mem_insert, Finset.mem_singleton, hnot0, hnot2, false_or] at this
          exact Or.inl ⟨this, this ▸ hs⟩
        · have : e ∈ M.incEdges b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hs⟩
          rw [hinc_b] at this; simp only [Finset.mem_insert, Finset.mem_singleton, hnot0, hnot1, false_or] at this
          exact Or.inr (Or.inl ⟨this, this ▸ hs⟩)
        · have : e ∈ M.incEdges c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hs⟩
          rw [hinc_c] at this; simp only [Finset.mem_insert, Finset.mem_singleton, hnot1, hnot2, false_or] at this
          exact Or.inr (Or.inr ⟨this, this ▸ hs⟩)
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [T, h]
    · constructor
      · intro h
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with hd | hd | hd
        · have : e ∈ M.incEdges a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hd⟩
          rw [hinc_a] at this; simp only [Finset.mem_insert, Finset.mem_singleton, hnot0, hnot2, false_or] at this
          exact Or.inl ⟨this, this ▸ hd⟩
        · have : e ∈ M.incEdges b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hd⟩
          rw [hinc_b] at this; simp only [Finset.mem_insert, Finset.mem_singleton, hnot0, hnot1, false_or] at this
          exact Or.inr (Or.inl ⟨this, this ▸ hd⟩)
        · have : e ∈ M.incEdges c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hd⟩
          rw [hinc_c] at this; simp only [Finset.mem_insert, Finset.mem_singleton, hnot1, hnot2, false_or] at this
          exact Or.inr (Or.inr ⟨this, this ▸ hd⟩)
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [T, h]
  have hproj_out : ∀ (y : V) (x : V) (hx : x ∉ T), (proj y = ⟨x, Or.inl hx⟩) ↔ y = x := by
    intro y x hx
    by_cases hy : y ∈ T
    · simp only [proj, dif_pos hy, V', Subtype.mk.injEq]
      exact ⟨fun h => False.elim (hx (by rw [← h]; simp [T])), fun h => False.elim (hx (by rw [← h]; exact hy))⟩
    · simp only [proj, dif_neg hy, V', Subtype.mk.injEq]
  have hproj_a : ∀ y : V, (proj y = ⟨a, Or.inr rfl⟩) ↔ y ∈ T := by
    intro y
    by_cases hy : y ∈ T
    · simp [proj, dif_pos hy, hy]
    · simp only [proj, dif_neg hy, V', Subtype.mk.injEq, hy, iff_false]
      intro h; rw [h] at hy; exact hy (by simp [T])
  have hsplit : ∀ {A : Type} [AddCommMonoid A] (g : M.E → A),
      (∑ e : M.E, g e) = g e0 + g e1 + g e2 + ∑ e : {e : M.E // e ∉ D}, g e.1 := by
    intro A _ g
    have h1 : (∑ e : M.E, g e) = (∑ e ∈ D, g e) + (∑ e ∈ Dᶜ, g e) := (Finset.sum_add_sum_compl D g).symm
    rw [h1]; congr 1
    · dsimp only [D]
      rw [Finset.sum_insert (by simp [he01, he02]), Finset.sum_insert (by simp [he12]), Finset.sum_singleton]
      ac_rfl
    · refine Finset.sum_bij (fun e he => ⟨e, Finset.mem_compl.mp he⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_compl.mpr he, rfl⟩
      · intro _ _; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Degree check
    intro ⟨x, hx⟩
    have hcf : ∀ (E : Type) [Fintype E] (p : E → Prop) [DecidablePred p],
        (Finset.univ.filter p).card = ∑ e : E, if p e then 1 else 0 := fun _ _ p _ => Finset.card_filter p Finset.univ
    constructor
    · intro hnotT
      have hnotT' : x ∉ T := hnotT
      have hx_eq : (⟨x, hx⟩ : V') = ⟨x, Or.inl hnotT'⟩ := Subtype.ext rfl
      rw [hx_eq]
      simp only [MGraph.deg, M', hcf, hproj_out _ x hnotT']
      rw [hsplit (fun e => if M.src e = x then (1 : ℕ) else 0), hsplit (fun e => if M.dst e = x then (1 : ℕ) else 0)]
      have hD0 : ∀ e ∈ D, M.src e ≠ x ∧ M.dst e ≠ x := by
        intro e he; simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨fun h => hnotT' (by rw [← h, h1]; simp [T]), fun h => hnotT' (by rw [← h, h2]; simp [T])⟩
        · rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨fun h => hnotT' (by rw [← h, h1]; simp [T]), fun h => hnotT' (by rw [← h, h2]; simp [T])⟩
        · rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨fun h => hnotT' (by rw [← h, h1]; simp [T]), fun h => hnotT' (by rw [← h, h2]; simp [T])⟩
      rw [if_neg (hD0 e0 (by simp [D])).1, if_neg (hD0 e1 (by simp [D])).1, if_neg (hD0 e2 (by simp [D])).1,
          if_neg (hD0 e0 (by simp [D])).2, if_neg (hD0 e1 (by simp [D])).2, if_neg (hD0 e2 (by simp [D])).2]
      omega
    · intro hxa
      have hx_eq : (⟨x, hx⟩ : V') = ⟨a, Or.inr rfl⟩ := Subtype.ext hxa
      rw [hx_eq]
      simp only [MGraph.deg, M', hcf, hproj_a]
      rw [← Finset.sum_add_distrib]
      let F3 : Finset {e : M.E // e ∉ D} := {⟨fa, hfaD⟩, ⟨fb, hfbD⟩, ⟨fc, hfcD⟩}
      have hsub : (∑ e : {e : M.E // e ∉ D}, ((if M.src e.1 ∈ T then (1 : ℕ) else 0) + (if M.dst e.1 ∈ T then 1 else 0))) =
          ∑ e ∈ F3, ((if M.src e.1 ∈ T then (1 : ℕ) else 0) + (if M.dst e.1 ∈ T then 1 else 0)) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hnot
        have h1 : e.1 ≠ fa := fun h => hnot (by have : e = ⟨fa, hfaD⟩ := Subtype.ext h; simp [F3, this])
        have h2 : e.1 ≠ fb := fun h => hnot (by have : e = ⟨fb, hfbD⟩ := Subtype.ext h; simp [F3, this])
        have h3 : e.1 ≠ fc := fun h => hnot (by have : e = ⟨fc, hfcD⟩ := Subtype.ext h; simp [F3, this])
        have hs : M.src e.1 ∉ T := by rw [(hT_inc e.1 e.2).1]; simp [h1, h2, h3]
        have hd : M.dst e.1 ∉ T := by rw [(hT_inc e.1 e.2).2]; simp [h1, h2, h3]
        simp [hs, hd]
      rw [hsub]
      have hf_one : ∀ e ∈ F3, (if M.src e.1 ∈ T then (1 : ℕ) else 0) + (if M.dst e.1 ∈ T then 1 else 0) = 1 := by
        intro e he; simp only [F3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rcases hfa_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
        · rcases hfb_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
        · rcases hfc_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
      rw [Finset.sum_congr rfl hf_one, Finset.sum_const, smul_eq_mul, mul_one]
      dsimp only [F3]
      rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hfab, hfac]),
        Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hfbc]), Finset.card_singleton]
  · -- Bridgelessness via cuts!
    intro hbr
    rw [bridgeless_iff_no_cut_one] at hbr ⊢
    intro S'
    let S : Finset V := Finset.univ.filter fun y => proj y ∈ S'
    have hcard : (M'.cutEdges S').card = (M.cutEdges S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        rw [MGraph.mem_cutEdges] at he ⊢
        simp only [MGraph.IsCut, M', S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        rw [MGraph.mem_cutEdges] at he
        simp only [MGraph.IsCut, S, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have heD : e ∉ D := by
          intro hmemD
          have hboth : M.src e ∈ T ∧ M.dst e ∈ T := by
            simp only [D, Finset.mem_insert, Finset.mem_singleton] at hmemD
            rcases hmemD with rfl | rfl | rfl
            · rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
            · rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
            · rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
          have hp : proj (M.src e) = proj (M.dst e) := by simp [proj, hboth.1, hboth.2]
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hp] at h1; exact h2 h1
          · rw [hp] at h1; exact h1 h2
        refine ⟨⟨e, heD⟩, ?_, rfl⟩
        rw [MGraph.mem_cutEdges]
        exact he
    rw [hcard]; exact hbr S
  · -- Lift Z4Flow: φ(e_ab)=φ'(fc), φ(e_bc)=φ'(fa), φ(e_ca)=φ'(fb)!
    rintro ⟨φ', hnz', hbal'⟩
    let xa := φ' ⟨fa, hfaD⟩
    let xb := φ' ⟨fb, hfbD⟩
    let xc := φ' ⟨fc, hfcD⟩
    have hsum_abc : xa + xb + xc = 0 := by
      have h0 := hbal' ⟨a, Or.inr rfl⟩
      simp only [MGraph.netFlow4, M', hproj_a, ← Finset.sum_add_distrib] at h0
      let F3 : Finset {e : M.E // e ∉ D} := {⟨fa, hfaD⟩, ⟨fb, hfbD⟩, ⟨fc, hfcD⟩}
      have hsub : (∑ e : {e : M.E // e ∉ D}, ((if M.src e.1 ∈ T then φ' e else 0) + (if M.dst e.1 ∈ T then φ' e else 0))) =
          ∑ e ∈ F3, ((if M.src e.1 ∈ T then φ' e else 0) + (if M.dst e.1 ∈ T then φ' e else 0)) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hnot
        have h1 : e.1 ≠ fa := fun h => hnot (by have : e = ⟨fa, hfaD⟩ := Subtype.ext h; simp [F3, this])
        have h2 : e.1 ≠ fb := fun h => hnot (by have : e = ⟨fb, hfbD⟩ := Subtype.ext h; simp [F3, this])
        have h3 : e.1 ≠ fc := fun h => hnot (by have : e = ⟨fc, hfcD⟩ := Subtype.ext h; simp [F3, this])
        have hs : M.src e.1 ∉ T := by rw [(hT_inc e.1 e.2).1]; simp [h1, h2, h3]
        have hd : M.dst e.1 ∉ T := by rw [(hT_inc e.1 e.2).2]; simp [h1, h2, h3]
        simp [hs, hd]
      rw [hsub] at h0
      dsimp only [F3] at h0
      rw [Finset.sum_insert (by simp [Subtype.ext_iff, hfab, hfac]),
        Finset.sum_insert (by simp [Subtype.ext_iff, hfbc]), Finset.sum_singleton] at h0
      have hca : (if M.src fa ∈ T then xa else 0) + (if M.dst fa ∈ T then xa else 0) = xa := by
        rcases hfa_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
      have hcb : (if M.src fb ∈ T then xb else 0) + (if M.dst fb ∈ T then xb else 0) = xb := by
        rcases hfb_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
      have hcc : (if M.src fc ∈ T then xc else 0) + (if M.dst fc ∈ T then xc else 0) = xc := by
        rcases hfc_out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
      rw [hca, hcb, hcc] at h0
      calc xa + xb + xc = xa + (xb + xc) := by abel
        _ = 0 := h0
    let φ : M.E → ZMod 2 × ZMod 2 := fun e =>
      if h : e ∈ D then (if e = e0 then xc else if e = e1 then xa else xb)
      else φ' ⟨e, h⟩
    refine ⟨φ, ?_, ?_⟩
    · intro e; dsimp only [φ]
      by_cases h : e ∈ D
      · rw [dif_pos h]; split_ifs <;> exact hnz' _
      · rw [dif_neg h]; exact hnz' ⟨e, h⟩
    · intro w
      have hφ0 : φ e0 = xc := by simp [φ, D]
      have hφ1 : φ e1 = xa := by simp [φ, D, he01.symm]
      have hφ2 : φ e2 = xb := by simp [φ, D, he02.symm, he12.symm]
      have hφout : ∀ e : {e : M.E // e ∉ D}, φ e.1 = φ' e := fun e => dif_neg e.2
      simp only [MGraph.netFlow4]
      rw [hsplit (fun e => if M.src e = w then φ e else 0), hsplit (fun e => if M.dst e = w then φ e else 0)]
      have hcomb : ∀ a0 a1 a2 ar b0 b1 b2 br : ZMod 2 × ZMod 2,
          (a0 + a1 + a2 + ar) + (b0 + b1 + b2 + br) = (a0 + b0) + (a1 + b1) + (a2 + b2) + (ar + br) := fun _ _ _ _ _ _ _ _ => by abel
      rw [hcomb]
      have hpair : ∀ (e : M.E) (p q : V), ((M.src e = p ∧ M.dst e = q) ∨ (M.src e = q ∧ M.dst e = p)) →
          (if M.src e = w then φ e else 0) + (if M.dst e = w then φ e else 0) =
          (if p = w then φ e else 0) + (if q = w then φ e else 0) := by
        intro e p q hpq; rcases hpq with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd] <;> abel
      rw [hpair e0 a b he0, hpair e1 b c he1, hpair e2 c a he2, hφ0, hφ1, hφ2]
      have hrest : ∀ f : M.E → V, (∑ e : {e : M.E // e ∉ D}, if f e.1 = w then φ e.1 else 0) =
          (∑ e : {e : M.E // e ∉ D}, if f e.1 = w then φ' e else 0) := fun f =>
        Finset.sum_congr rfl fun e _ => by rw [hφout e]
      rw [hrest M.src, hrest M.dst]
      by_cases hwT : w ∈ T
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
        have hsum_single : ∀ (v : V) (fv : M.E) (hfvD : fv ∉ D) (hinc_v : ∀ e : M.E, e ∉ D → (M.src e = v ∨ M.dst e = v) → e = fv)
            (hdir : (M.src fv = v ∧ M.dst fv ≠ v) ∨ (M.dst fv = v ∧ M.src fv ≠ v)),
            (∑ e : {e : M.E // e ∉ D}, if M.src e.1 = v then φ' e else 0) +
            (∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = v then φ' e else 0) = φ' ⟨fv, hfvD⟩ := by
          intro v fv hfvD hinc_v hdir
          rw [← Finset.sum_add_distrib, Finset.sum_eq_single ⟨fv, hfvD⟩]
          · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          · intro e _ hne
            have hs : M.src e.1 ≠ v := fun h => hne (Subtype.ext (hinc_v e.1 e.2 (Or.inl h)))
            have hd : M.dst e.1 ≠ v := fun h => hne (Subtype.ext (hinc_v e.1 e.2 (Or.inr h)))
            simp [hs, hd]
          · intro h; exact absurd (Finset.mem_univ _) h
        rcases hwT with hwa | hwb | hwc
        · rw [hwa]
          simp only [Ne.symm hab, Ne.symm hac, ↓reduceIte]
          rw [hsum_single a fa hfaD (fun e heD h => by
            have hm : e ∈ M.incEdges a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hinc_a] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact absurd (by simp [D]) heD
            · exact absurd (by simp [D]) heD
            · rfl)
            (by rcases hfa_out with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1, fun h => h2 (by rw [h]; exact Finset.mem_insert_self a _)⟩
                · exact Or.inr ⟨h1, fun h => h2 (by rw [h]; exact Finset.mem_insert_self a _)⟩)]
          calc _ = xa + xb + xc := by abel
            _ = 0 := hsum_abc
        · rw [hwb]
          simp only [hab, Ne.symm hbc, ↓reduceIte]
          rw [hsum_single b fb hfbD (fun e heD h => by
            have hm : e ∈ M.incEdges b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hinc_b] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact absurd (by simp [D]) heD
            · exact absurd (by simp [D]) heD
            · rfl)
            (by rcases hfb_out with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1, fun h => h2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _))⟩
                · exact Or.inr ⟨h1, fun h => h2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _))⟩)]
          calc _ = xa + xb + xc := by abel
            _ = 0 := hsum_abc
        · rw [hwc]
          simp only [hac, hbc, ↓reduceIte]
          rw [hsum_single c fc hfcD (fun e heD h => by
            have hm : e ∈ M.incEdges c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hinc_c] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact absurd (by simp [D]) heD
            · exact absurd (by simp [D]) heD
            · rfl)
            (by rcases hfc_out with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1, fun h => h2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))⟩
                · exact Or.inr ⟨h1, fun h => h2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))⟩)]
          calc _ = xa + xb + xc := by abel
            _ = 0 := hsum_abc
      · have hwa : a ≠ w := fun h => hwT (by rw [← h]; simp [T])
        have hwb : b ≠ w := fun h => hwT (by rw [← h]; simp [T])
        have hwc : c ≠ w := fun h => hwT (by rw [← h]; simp [T])
        simp only [hwa, hwb, hwc, ↓reduceIte]
        have h0 := hbal' ⟨w, Or.inl hwT⟩
        simp only [MGraph.netFlow4, M', hproj_out _ w hwT] at h0
        simpa using h0

-- 7. Quartet Lemma + 4-cycle reduction for simple, triangle-free, 3-regular, bridgeless graphs!
private lemma lift_quad_pair {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (v0 v1 v2 v3 w0 w1 w2 w3 : V)
    (hQ_nd : [v0, v1, v2, v3].Nodup)
    (hw_out : ∀ w ∈ ({w0, w1, w2, w3} : Finset V), w ∉ ({v0, v1, v2, v3} : Finset V))
    (e0 e1 e2 e3 f0 f1 f2 f3 : M.E)
    (hE_nd : [e0, e1, e2, e3, f0, f1, f2, f3].Nodup)
    (he0 : (M.src e0 = v0 ∧ M.dst e0 = v1) ∨ (M.src e0 = v1 ∧ M.dst e0 = v0))
    (he1 : (M.src e1 = v1 ∧ M.dst e1 = v2) ∨ (M.src e1 = v2 ∧ M.dst e1 = v1))
    (he2 : (M.src e2 = v2 ∧ M.dst e2 = v3) ∨ (M.src e2 = v3 ∧ M.dst e2 = v2))
    (he3 : (M.src e3 = v3 ∧ M.dst e3 = v0) ∨ (M.src e3 = v0 ∧ M.dst e3 = v3))
    (hf0 : (M.src f0 = v0 ∧ M.dst f0 = w0) ∨ (M.src f0 = w0 ∧ M.dst f0 = v0))
    (hf1 : (M.src f1 = v1 ∧ M.dst f1 = w1) ∨ (M.src f1 = w1 ∧ M.dst f1 = v1))
    (hf2 : (M.src f2 = v2 ∧ M.dst f2 = w2) ∨ (M.src f2 = w2 ∧ M.dst f2 = v2))
    (hf3 : (M.src f3 = v3 ∧ M.dst f3 = w3) ∨ (M.src f3 = w3 ∧ M.dst f3 = v3))
    (hout : ∀ e : M.E, e ∉ ({e0, e1, e2, e3, f0, f1, f2, f3} : Finset M.E) →
      M.src e ∉ ({v0, v1, v2, v3} : Finset V) ∧ M.dst e ∉ ({v0, v1, v2, v3} : Finset V)) :
    let Q : Finset V := {v0, v1, v2, v3}
    let D : Finset M.E := {e0, e1, e2, e3, f0, f1, f2, f3}
    let V' := {x : V // x ∉ Q}
    let E' := Option (Option {e : M.E // e ∉ D})
    let w0' : V' := ⟨w0, hw_out w0 (by simp)⟩
    let w1' : V' := ⟨w1, hw_out w1 (by simp)⟩
    let w2' : V' := ⟨w2, hw_out w2 (by simp)⟩
    let w3' : V' := ⟨w3, hw_out w3 (by simp)⟩
    let srcA : E' → V' := fun | none => w0' | some none => w2' | some (some e) => ⟨M.src e.1, (hout e.1 e.2).1⟩
    let dstA : E' → V' := fun | none => w1' | some none => w3' | some (some e) => ⟨M.dst e.1, (hout e.1 e.2).2⟩
    let MA : MGraph V' := ⟨E', srcA, dstA⟩
    (∀ x : V', MA.deg x = M.deg x.1) ∧ (MA.HasZ4Flow → M.HasZ4Flow) := by
  intro Q D V' E' w0' w1' w2' w3' srcA dstA MA
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hQ_nd hE_nd
  obtain ⟨⟨hv01, hv02, hv03⟩, ⟨hv12, hv13⟩, hv23⟩ := hQ_nd
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩,
    ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩ := hE_nd
  have hsplit : ∀ {A : Type} [AddCommMonoid A] (g : M.E → A),
      (∑ e : M.E, g e) = g e0 + g e1 + g e2 + g e3 + g f0 + g f1 + g f2 + g f3 +
        ∑ e : {e : M.E // e ∉ D}, g e.1 := by
    intro A _ g
    have h1 : (∑ e : M.E, g e) = (∑ e ∈ D, g e) + (∑ e ∈ Dᶜ, g e) := (Finset.sum_add_sum_compl D g).symm
    rw [h1]; congr 1
    · dsimp only [D]
      rw [Finset.sum_insert (by simp [h01, h02, h03, h04, h05, h06, h07]),
        Finset.sum_insert (by simp [h12, h13, h14, h15, h16, h17]),
        Finset.sum_insert (by simp [h23, h24, h25, h26, h27]),
        Finset.sum_insert (by simp [h34, h35, h36, h37]),
        Finset.sum_insert (by simp [h45, h46, h47]),
        Finset.sum_insert (by simp [h56, h57]),
        Finset.sum_insert (by simp [h67]), Finset.sum_singleton]
      ac_rfl
    · refine Finset.sum_bij (fun e he => ⟨e, Finset.mem_compl.mp he⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_compl.mpr he, rfl⟩
      · intro _ _; rfl
  constructor
  · -- Degree preservation
    intro ⟨x, hxQ⟩
    have hx0 : v0 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
    have hx1 : v1 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
    have hx2 : v2 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
    have hx3 : v3 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
    have hcf : ∀ (E : Type) [Fintype E] (p : E → Prop) [DecidablePred p],
        (Finset.univ.filter p).card = ∑ e : E, if p e then 1 else 0 := fun _ _ p _ => Finset.card_filter p Finset.univ
    simp only [MGraph.deg, MA, hcf, E', Fintype.sum_option, srcA, dstA, w0', w1', w2', w3', V', Subtype.mk.injEq]
    rw [hsplit (fun e => if M.src e = x then (1 : ℕ) else 0), hsplit (fun e => if M.dst e = x then (1 : ℕ) else 0)]
    have ce0 : (if M.src e0 = x then (1 : ℕ) else 0) + (if M.dst e0 = x then 1 else 0) = 0 := by
      rcases he0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx0, if_neg hx1]
    have ce1 : (if M.src e1 = x then (1 : ℕ) else 0) + (if M.dst e1 = x then 1 else 0) = 0 := by
      rcases he1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx1, if_neg hx2]
    have ce2 : (if M.src e2 = x then (1 : ℕ) else 0) + (if M.dst e2 = x then 1 else 0) = 0 := by
      rcases he2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx2, if_neg hx3]
    have ce3 : (if M.src e3 = x then (1 : ℕ) else 0) + (if M.dst e3 = x then 1 else 0) = 0 := by
      rcases he3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx3, if_neg hx0]
    have cf0 : (if M.src f0 = x then (1 : ℕ) else 0) + (if M.dst f0 = x then 1 else 0) = if w0 = x then 1 else 0 := by
      rcases hf0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx0] <;> omega
    have cf1 : (if M.src f1 = x then (1 : ℕ) else 0) + (if M.dst f1 = x then 1 else 0) = if w1 = x then 1 else 0 := by
      rcases hf1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx1] <;> omega
    have cf2 : (if M.src f2 = x then (1 : ℕ) else 0) + (if M.dst f2 = x then 1 else 0) = if w2 = x then 1 else 0 := by
      rcases hf2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx2] <;> omega
    have cf3 : (if M.src f3 = x then (1 : ℕ) else 0) + (if M.dst f3 = x then 1 else 0) = if w3 = x then 1 else 0 := by
      rcases hf3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, if_neg hx3] <;> omega
    omega
  · -- Lift Z4Flow using z4_quad_fill!
    rintro ⟨φ', hnz', hbal'⟩
    let a := φ' none
    let b := φ' (some none)
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hq0, hq1, hq2, hq3⟩ :=
      z4_quad_fill a b (hnz' none) (hnz' (some none))
    let φ : M.E → ZMod 2 × ZMod 2 := fun e =>
      if h : e ∈ D then
        if e = e0 then c0 else if e = e1 then c1 else if e = e2 then c2 else if e = e3 then c3
        else if e = f0 then a else if e = f1 then a else b
      else φ' (some (some ⟨e, h⟩))
    refine ⟨φ, ?_, ?_⟩
    · intro e; dsimp only [φ]
      by_cases h : e ∈ D
      · rw [dif_pos h]; split_ifs <;> first | exact hc0 | exact hc1 | exact hc2 | exact hc3 | exact hnz' _
      · rw [dif_neg h]; exact hnz' (some (some ⟨e, h⟩))
    · intro x
      have hφ_e0 : φ e0 = c0 := by simp [φ, D]
      have hφ_e1 : φ e1 = c1 := by simp [φ, D, Ne.symm h01]
      have hφ_e2 : φ e2 = c2 := by simp [φ, D, Ne.symm h02, Ne.symm h12]
      have hφ_e3 : φ e3 = c3 := by simp [φ, D, Ne.symm h03, Ne.symm h13, Ne.symm h23]
      have hφ_f0 : φ f0 = a := by simp [φ, D, Ne.symm h04, Ne.symm h14, Ne.symm h24, Ne.symm h34]
      have hφ_f1 : φ f1 = a := by simp [φ, D, Ne.symm h05, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45]
      have hφ_f2 : φ f2 = b := by simp [φ, D, Ne.symm h06, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56]
      have hφ_f3 : φ f3 = b := by simp [φ, D, Ne.symm h07, Ne.symm h17, Ne.symm h27, Ne.symm h37, Ne.symm h47, Ne.symm h57]
      have hφ_out : ∀ e : {e : M.E // e ∉ D}, φ e.1 = φ' (some (some e)) := fun e => dif_neg e.2
      simp only [MGraph.netFlow4]
      rw [hsplit (fun e => if M.src e = x then φ e else 0), hsplit (fun e => if M.dst e = x then φ e else 0)]
      have hcomb : ∀ x0 x1 x2 x3 x4 x5 x6 x7 xr y0 y1 y2 y3 y4 y5 y6 y7 yr : ZMod 2 × ZMod 2,
          (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + xr) + (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + yr) =
          (x0 + y0) + (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) + (x5 + y5) + (x6 + y6) + (x7 + y7) + (xr + yr) := by
        intros; abel
      rw [hcomb]
      have hpair : ∀ (e : M.E) (p q : V), ((M.src e = p ∧ M.dst e = q) ∨ (M.src e = q ∧ M.dst e = p)) →
          (if M.src e = x then φ e else 0) + (if M.dst e = x then φ e else 0) =
          (if p = x then φ e else 0) + (if q = x then φ e else 0) := by
        intro e p q hpq; rcases hpq with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd] <;> abel
      rw [hpair e0 v0 v1 he0, hpair e1 v1 v2 he1, hpair e2 v2 v3 he2, hpair e3 v3 v0 he3,
          hpair f0 v0 w0 hf0, hpair f1 v1 w1 hf1, hpair f2 v2 w2 hf2, hpair f3 v3 w3 hf3,
          hφ_e0, hφ_e1, hφ_e2, hφ_e3, hφ_f0, hφ_f1, hφ_f2, hφ_f3]
      have hrest : ∀ f : M.E → V, (∑ e : {e : M.E // e ∉ D}, if f e.1 = x then φ e.1 else 0) =
          (∑ e : {e : M.E // e ∉ D}, if f e.1 = x then φ' (some (some e)) else 0) := fun f =>
        Finset.sum_congr rfl fun e _ => by rw [hφ_out e]
      rw [hrest M.src, hrest M.dst]
      by_cases hxQ : x ∈ Q
      · have h0s : (∑ e : {e : M.E // e ∉ D}, if M.src e.1 = x then φ' (some (some e)) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (fun h => (hout e.1 e.2).1 (by rw [h]; exact hxQ))
        have h0d : (∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = x then φ' (some (some e)) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => if_neg (fun h => (hout e.1 e.2).2 (by rw [h]; exact hxQ))
        have hw0x : w0 ≠ x := fun h => hw_out w0 (by simp) (by rw [h]; exact hxQ)
        have hw1x : w1 ≠ x := fun h => hw_out w1 (by simp) (by rw [h]; exact hxQ)
        have hw2x : w2 ≠ x := fun h => hw_out w2 (by simp) (by rw [h]; exact hxQ)
        have hw3x : w3 ≠ x := fun h => hw_out w3 (by simp) (by rw [h]; exact hxQ)
        rw [h0s, h0d, if_neg hw0x, if_neg hw1x, if_neg hw2x, if_neg hw3x]
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
        rcases hxQ with hx0 | hx1 | hx2 | hx3
        · subst hx0
          simp only [Ne.symm hv01, Ne.symm hv02, Ne.symm hv03, ↓reduceIte]
          calc _ = a + c0 + c3 := by abel
            _ = 0 := hq0
        · subst hx1
          simp only [hv01, Ne.symm hv12, Ne.symm hv13, ↓reduceIte]
          calc _ = a + c0 + c1 := by abel
            _ = 0 := hq1
        · subst hx2
          simp only [hv02, hv12, Ne.symm hv23, ↓reduceIte]
          calc _ = b + c1 + c2 := by abel
            _ = 0 := hq2
        · subst hx3
          simp only [hv03, hv13, hv23, ↓reduceIte]
          calc _ = b + c2 + c3 := by abel
            _ = 0 := hq3
      · have hx0 : v0 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
        have hx1 : v1 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
        have hx2 : v2 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
        have hx3 : v3 ≠ x := fun h => hxQ (by rw [← h]; simp [Q])
        simp only [hx0, hx1, hx2, hx3, ↓reduceIte]
        have h0 := hbal' ⟨x, hxQ⟩
        simp only [MGraph.netFlow4, MA, V', E', Fintype.sum_option, srcA, dstA, w0', w1', w2', w3', Subtype.mk.injEq] at h0
        have h0' : ((if w0 = x then a else 0) + ((if w2 = x then b else 0) +
            ∑ e : {e : M.E // e ∉ D}, if M.src e.1 = x then φ' (some (some e)) else 0)) +
          ((if w1 = x then a else 0) + ((if w3 = x then b else 0) +
            ∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = x then φ' (some (some e)) else 0)) = 0 := h0
        calc _ = ((if w0 = x then a else 0) + ((if w2 = x then b else 0) +
                   ∑ e : {e : M.E // e ∉ D}, if M.src e.1 = x then φ' (some (some e)) else 0)) +
                 ((if w1 = x then a else 0) + ((if w3 = x then b else 0) +
                   ∑ e : {e : M.E // e ∉ D}, if M.dst e.1 = x then φ' (some (some e)) else 0)) := by abel
          _ = 0 := h0'

-- Quartet Lemma: at least one of the two 4-cycle splittings MA or MB is bridgeless!
private lemma quartet_bridgeless {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (hbr : M.Bridgeless)
    (v0 v1 v2 v3 w0 w1 w2 w3 : V)
    (hQ_nd : [v0, v1, v2, v3].Nodup)
    (hw_out : ∀ w ∈ ({w0, w1, w2, w3} : Finset V), w ∉ ({v0, v1, v2, v3} : Finset V))
    (e0 e1 e2 e3 f0 f1 f2 f3 : M.E)
    (hE_nd : [e0, e1, e2, e3, f0, f1, f2, f3].Nodup)
    (he0 : (M.src e0 = v0 ∧ M.dst e0 = v1) ∨ (M.src e0 = v1 ∧ M.dst e0 = v0))
    (he1 : (M.src e1 = v1 ∧ M.dst e1 = v2) ∨ (M.src e1 = v2 ∧ M.dst e1 = v1))
    (he2 : (M.src e2 = v2 ∧ M.dst e2 = v3) ∨ (M.src e2 = v3 ∧ M.dst e2 = v2))
    (he3 : (M.src e3 = v3 ∧ M.dst e3 = v0) ∨ (M.src e3 = v0 ∧ M.dst e3 = v3))
    (hf0 : (M.src f0 = v0 ∧ M.dst f0 = w0) ∨ (M.src f0 = w0 ∧ M.dst f0 = v0))
    (hf1 : (M.src f1 = v1 ∧ M.dst f1 = w1) ∨ (M.src f1 = w1 ∧ M.dst f1 = v1))
    (hf2 : (M.src f2 = v2 ∧ M.dst f2 = w2) ∨ (M.src f2 = w2 ∧ M.dst f2 = v2))
    (hf3 : (M.src f3 = v3 ∧ M.dst f3 = w3) ∨ (M.src f3 = w3 ∧ M.dst f3 = v3))
    (hout : ∀ e : M.E, e ∉ ({e0, e1, e2, e3, f0, f1, f2, f3} : Finset M.E) →
      M.src e ∉ ({v0, v1, v2, v3} : Finset V) ∧ M.dst e ∉ ({v0, v1, v2, v3} : Finset V)) :
    let Q : Finset V := {v0, v1, v2, v3}
    let D : Finset M.E := {e0, e1, e2, e3, f0, f1, f2, f3}
    let V' := {x : V // x ∉ Q}
    let E' := Option (Option {e : M.E // e ∉ D})
    let w0' : V' := ⟨w0, hw_out w0 (by simp)⟩
    let w1' : V' := ⟨w1, hw_out w1 (by simp)⟩
    let w2' : V' := ⟨w2, hw_out w2 (by simp)⟩
    let w3' : V' := ⟨w3, hw_out w3 (by simp)⟩
    let MA : MGraph V' := ⟨E',
      fun | none => w0' | some none => w2' | some (some e) => ⟨M.src e.1, (hout e.1 e.2).1⟩,
      fun | none => w1' | some none => w3' | some (some e) => ⟨M.dst e.1, (hout e.1 e.2).2⟩⟩
    let MB : MGraph V' := ⟨E',
      fun | none => w3' | some none => w1' | some (some e) => ⟨M.src e.1, (hout e.1 e.2).1⟩,
      fun | none => w0' | some none => w2' | some (some e) => ⟨M.dst e.1, (hout e.1 e.2).2⟩⟩
    MA.Bridgeless ∨ MB.Bridgeless := by
  intro Q D V' E' w0' w1' w2' w3' MA MB
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotA, hnotB⟩ := hnot
  rw [bridgeless_iff_no_cut_one] at hbr hnotA hnotB
  push Not at hnotA hnotB
  obtain ⟨SA0, hSA0⟩ := hnotA
  obtain ⟨SB0, hSB0⟩ := hnotB
  -- Helper: count edges of H = {e // e ∉ D} crossing any S' ⊆ V'
  let H : MGraph V' := ⟨{e : M.E // e ∉ D},
    fun e => ⟨M.src e.1, (hout e.1 e.2).1⟩,
    fun e => ⟨M.dst e.1, (hout e.1 e.2).2⟩⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hE_nd
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩,
    ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩ := hE_nd
  have hsplit_nat : ∀ g : M.E → ℕ,
      (∑ e : M.E, g e) = g e0 + g e1 + g e2 + g e3 + g f0 + g f1 + g f2 + g f3 +
        ∑ e : {e : M.E // e ∉ D}, g e.1 := by
    intro g
    have h1 : (∑ e : M.E, g e) = (∑ e ∈ D, g e) + (∑ e ∈ Dᶜ, g e) := (Finset.sum_add_sum_compl D g).symm
    rw [h1]; congr 1
    · dsimp only [D]
      rw [Finset.sum_insert (by simp [h01, h02, h03, h04, h05, h06, h07]),
        Finset.sum_insert (by simp [h12, h13, h14, h15, h16, h17]),
        Finset.sum_insert (by simp [h23, h24, h25, h26, h27]),
        Finset.sum_insert (by simp [h34, h35, h36, h37]),
        Finset.sum_insert (by simp [h45, h46, h47]),
        Finset.sum_insert (by simp [h56, h57]),
        Finset.sum_insert (by simp [h67]), Finset.sum_singleton]
      ac_rfl
    · refine Finset.sum_bij (fun e he => ⟨e, Finset.mem_compl.mp he⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_compl.mpr he, rfl⟩
      · intro _ _; rfl
  -- For any X : Finset V', lifting X (disjoint from Q) to V has M-cut = H-cut + #{i | w_i' ∈ X}!
  have hM_cut_lift : ∀ X : Finset V',
      (M.cutEdges (X.image Subtype.val)).card =
        (H.cutEdges X).card + (if w0' ∈ X then 1 else 0) + (if w1' ∈ X then 1 else 0) +
        (if w2' ∈ X then 1 else 0) + (if w3' ∈ X then 1 else 0) := by
    intro X
    let SX : Finset V := X.image Subtype.val
    have hmem : ∀ (z : V) (hz : z ∉ Q), z ∈ SX ↔ (⟨z, hz⟩ : V') ∈ X := by
      intro z hz; simp only [SX, Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ => by have : a = ⟨z, hz⟩ := Subtype.ext h; rwa [← this],
        fun h => ⟨⟨z, hz⟩, h, rfl⟩⟩
    have hQ_out : ∀ q ∈ Q, q ∉ SX := by
      intro q hq h; obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp h; exact hz hq
    have hcf : ∀ (E : Type) [Fintype E] (p : E → Prop) [DecidablePred p],
        (Finset.univ.filter p).card = ∑ e : E, if p e then 1 else 0 := fun _ _ p _ => Finset.card_filter p Finset.univ
    simp only [MGraph.cutEdges, hcf]
    rw [hsplit_nat (fun e => if M.IsCut SX e then (1 : ℕ) else 0)]
    have he_no : ∀ (e : M.E) (p q : V), p ∈ Q → q ∈ Q →
        ((M.src e = p ∧ M.dst e = q) ∨ (M.src e = q ∧ M.dst e = p)) → ¬ M.IsCut SX e := by
      intro e p q hp hq hdir hc
      rcases hdir with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hc with ⟨c, _⟩ | ⟨_, c⟩
      · exact hQ_out p hp (a ▸ c)
      · exact hQ_out q hq (b ▸ c)
      · exact hQ_out q hq (a ▸ c)
      · exact hQ_out p hp (b ▸ c)
    have hf_iff : ∀ (e : M.E) (v w : V) (hv : v ∈ Q) (hw : w ∉ Q),
        ((M.src e = v ∧ M.dst e = w) ∨ (M.src e = w ∧ M.dst e = v)) →
        (M.IsCut SX e ↔ (⟨w, hw⟩ : V') ∈ X) := by
      intro e v w hv hw hdir
      have hv_not : v ∉ SX := hQ_out v hv
      simp only [MGraph.IsCut, ← hmem w hw]
      rcases hdir with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp [hv_not]
    rw [if_neg (he_no e0 v0 v1 (by simp [Q]) (by simp [Q]) he0),
        if_neg (he_no e1 v1 v2 (by simp [Q]) (by simp [Q]) he1),
        if_neg (he_no e2 v2 v3 (by simp [Q]) (by simp [Q]) he2),
        if_neg (he_no e3 v3 v0 (by simp [Q]) (by simp [Q]) he3)]
    have h0 := hf_iff f0 v0 w0 (by simp [Q]) (hw_out w0 (by simp)) hf0
    have h1 := hf_iff f1 v1 w1 (by simp [Q]) (hw_out w1 (by simp)) hf1
    have h2 := hf_iff f2 v2 w2 (by simp [Q]) (hw_out w2 (by simp)) hf2
    have h3 := hf_iff f3 v3 w3 (by simp [Q]) (hw_out w3 (by simp)) hf3
    have hH_eq : (∑ e : {e : M.E // e ∉ D}, if M.IsCut SX e.1 then (1 : ℕ) else 0) =
        (∑ e : H.E, if H.IsCut X e then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : M.IsCut SX e.1 ↔ H.IsCut X e := by
        simp only [MGraph.IsCut, H, ← hmem _ (hout e.1 e.2).1, ← hmem _ (hout e.1 e.2).2]
      simp [hiff]
    rw [hH_eq]
    simp only [h0, h1, h2, h3, w0', w1', w2', w3']
    omega
  -- Also H.cutEdges X = H.cutEdges Xᶜ!
  have hH_compl : ∀ X : Finset V', (H.cutEdges Xᶜ).card = (H.cutEdges X).card := by
    intro X; congr 1; ext e
    rw [MGraph.mem_cutEdges, MGraph.mem_cutEdges]
    simp only [MGraph.IsCut, Finset.mem_compl]
    exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h1, not_not.mp h2⟩; exact Or.inl ⟨not_not.mp h1, h2⟩,
           fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨not_not.mpr h1, h2⟩; exact Or.inl ⟨h1, not_not.mpr h2⟩⟩
  -- Expand MA.cutEdges SA0 and MB.cutEdges SB0
  have hMA_exp : ∀ X : Finset V', (MA.cutEdges X).card =
      (if (w0' ∈ X ∧ w1' ∉ X) ∨ (w0' ∉ X ∧ w1' ∈ X) then 1 else 0) +
      (if (w2' ∈ X ∧ w3' ∉ X) ∨ (w2' ∉ X ∧ w3' ∈ X) then 1 else 0) + (H.cutEdges X).card := by
    intro X
    rw [MGraph.card_cutEdges, MGraph.card_cutEdges]
    have hopt1 : (∑ e : MA.E, if MA.IsCut X e then (1 : ℕ) else 0) =
        (if MA.IsCut X none then (1 : ℕ) else 0) +
        ((if MA.IsCut X (some none) then (1 : ℕ) else 0) +
         ∑ e : H.E, if MA.IsCut X (some (some e)) then (1 : ℕ) else 0) := by
      rw [Fintype.sum_option, Fintype.sum_option]
    rw [hopt1]
    have hrest : (∑ e : H.E, if MA.IsCut X (some (some e)) then (1 : ℕ) else 0) =
        ∑ e : H.E, if H.IsCut X e then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun e _ => if_congr Iff.rfl rfl rfl
    have h1 : (if MA.IsCut X none then (1 : ℕ) else 0) =
        if (w0' ∈ X ∧ w1' ∉ X) ∨ (w0' ∉ X ∧ w1' ∈ X) then 1 else 0 := if_congr Iff.rfl rfl rfl
    have h2 : (if MA.IsCut X (some none) then (1 : ℕ) else 0) =
        if (w2' ∈ X ∧ w3' ∉ X) ∨ (w2' ∉ X ∧ w3' ∈ X) then 1 else 0 := if_congr Iff.rfl rfl rfl
    rw [hrest, h1, h2]
    omega
  have hMB_exp : ∀ X : Finset V', (MB.cutEdges X).card =
      (if (w3' ∈ X ∧ w0' ∉ X) ∨ (w3' ∉ X ∧ w0' ∈ X) then 1 else 0) +
      (if (w1' ∈ X ∧ w2' ∉ X) ∨ (w1' ∉ X ∧ w2' ∈ X) then 1 else 0) + (H.cutEdges X).card := by
    intro X
    rw [MGraph.card_cutEdges, MGraph.card_cutEdges]
    have hopt1 : (∑ e : MB.E, if MB.IsCut X e then (1 : ℕ) else 0) =
        (if MB.IsCut X none then (1 : ℕ) else 0) +
        ((if MB.IsCut X (some none) then (1 : ℕ) else 0) +
         ∑ e : H.E, if MB.IsCut X (some (some e)) then (1 : ℕ) else 0) := by
      rw [Fintype.sum_option, Fintype.sum_option]
    rw [hopt1]
    have hrest : (∑ e : H.E, if MB.IsCut X (some (some e)) then (1 : ℕ) else 0) =
        ∑ e : H.E, if H.IsCut X e then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun e _ => if_congr Iff.rfl rfl rfl
    have h1 : (if MB.IsCut X none then (1 : ℕ) else 0) =
        if (w3' ∈ X ∧ w0' ∉ X) ∨ (w3' ∉ X ∧ w0' ∈ X) then 1 else 0 := if_congr Iff.rfl rfl rfl
    have h2 : (if MB.IsCut X (some none) then (1 : ℕ) else 0) =
        if (w1' ∈ X ∧ w2' ∉ X) ∨ (w1' ∉ X ∧ w2' ∈ X) then 1 else 0 := if_congr Iff.rfl rfl rfl
    rw [hrest, h1, h2]
    omega
  -- From hSA0 and hbr: (H.cutEdges SA0).card = 1 and {w0', w1'} is separated from {w2', w3'} by SA0!
  have hSA_prop : (H.cutEdges SA0).card = 1 ∧
      ((w0' ∈ SA0 ∧ w1' ∈ SA0 ∧ w2' ∉ SA0 ∧ w3' ∉ SA0) ∨ (w0' ∉ SA0 ∧ w1' ∉ SA0 ∧ w2' ∈ SA0 ∧ w3' ∈ SA0)) := by
    rw [hMA_exp] at hSA0
    have hno1 := hbr (SA0.image Subtype.val)
    have hno1c := hbr (SA0ᶜ.image Subtype.val)
    rw [hM_cut_lift SA0] at hno1
    rw [hM_cut_lift SA0ᶜ, hH_compl SA0] at hno1c
    simp only [Finset.mem_compl] at hno1c
    by_cases h0 : w0' ∈ SA0 <;> by_cases h1 : w1' ∈ SA0 <;> by_cases h2 : w2' ∈ SA0 <;> by_cases h3 : w3' ∈ SA0 <;>
      simp only [h0, h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and,
        or_true, or_false, true_or, false_or, ↓reduceIte] at hSA0 hno1 hno1c ⊢ <;>
      first | omega | (refine ⟨by omega, trivial⟩)
  have hSB_prop : (H.cutEdges SB0).card = 1 ∧
      ((w3' ∈ SB0 ∧ w0' ∈ SB0 ∧ w1' ∉ SB0 ∧ w2' ∉ SB0) ∨ (w3' ∉ SB0 ∧ w0' ∉ SB0 ∧ w1' ∈ SB0 ∧ w2' ∈ SB0)) := by
    rw [hMB_exp] at hSB0
    have hno1 := hbr (SB0.image Subtype.val)
    have hno1c := hbr (SB0ᶜ.image Subtype.val)
    rw [hM_cut_lift SB0] at hno1
    rw [hM_cut_lift SB0ᶜ, hH_compl SB0] at hno1c
    simp only [Finset.mem_compl] at hno1c
    by_cases h0 : w0' ∈ SB0 <;> by_cases h1 : w1' ∈ SB0 <;> by_cases h2 : w2' ∈ SB0 <;> by_cases h3 : w3' ∈ SB0 <;>
      simp only [h0, h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and,
        or_true, or_false, true_or, false_or, ↓reduceIte] at hSB0 hno1 hno1c ⊢ <;>
      first | omega | (refine ⟨by omega, trivial⟩)
  -- Orient SA so w0', w1' ∈ SA, w2', w3' ∉ SA; orient SB so w0', w3' ∈ SB, w1', w2' ∉ SB!
  let SA : Finset V' := if w0' ∈ SA0 then SA0 else SA0ᶜ
  let SB : Finset V' := if w0' ∈ SB0 then SB0 else SB0ᶜ
  have hSA_card : (H.cutEdges SA).card = 1 := by
    dsimp only [SA]; split_ifs
    · exact hSA_prop.1
    · rw [hH_compl]; exact hSA_prop.1
  have hSB_card : (H.cutEdges SB).card = 1 := by
    dsimp only [SB]; split_ifs
    · exact hSB_prop.1
    · rw [hH_compl]; exact hSB_prop.1
  have hSA_w : w0' ∈ SA ∧ w1' ∈ SA ∧ w2' ∉ SA ∧ w3' ∉ SA := by
    dsimp only [SA]; rcases hSA_prop.2 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · rw [if_pos a]; exact ⟨a, b, c, d⟩
    · rw [if_neg a]; simp [a, b, c, d]
  have hSB_w : w0' ∈ SB ∧ w3' ∈ SB ∧ w1' ∉ SB ∧ w2' ∉ SB := by
    dsimp only [SB]; rcases hSB_prop.2 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · rw [if_pos b]; exact ⟨b, a, c, d⟩
    · rw [if_neg b]; simp [a, b, c, d]
  -- Define the 4 disjoint corners A = SA ∩ SB, B = SA \ SB, C = SB \ SA, D4 = (SA ∪ SB)ᶜ!
  let A : Finset V' := SA ∩ SB
  let B : Finset V' := SA \ SB
  let C : Finset V' := SB \ SA
  let D4 : Finset V' := (SA ∪ SB)ᶜ
  -- Each corner contains exactly one w_i', so its H-cut must be ≥ 1 (else M-cut = 1)!
  have hcutA : 1 ≤ (H.cutEdges A).card := by
    have h := hbr (A.image Subtype.val); rw [hM_cut_lift A] at h
    have h0 : w0' ∈ A := Finset.mem_inter.mpr ⟨hSA_w.1, hSB_w.1⟩
    have h1 : w1' ∉ A := fun hh => hSB_w.2.2.1 (Finset.mem_inter.mp hh).2
    have h2 : w2' ∉ A := fun hh => hSA_w.2.2.1 (Finset.mem_inter.mp hh).1
    have h3 : w3' ∉ A := fun hh => hSA_w.2.2.2 (Finset.mem_inter.mp hh).1
    simp only [h0, h1, h2, h3, ↓reduceIte] at h; omega
  have hcutB : 1 ≤ (H.cutEdges B).card := by
    have h := hbr (B.image Subtype.val); rw [hM_cut_lift B] at h
    have h0 : w0' ∉ B := fun hh => (Finset.mem_sdiff.mp hh).2 hSB_w.1
    have h1 : w1' ∈ B := Finset.mem_sdiff.mpr ⟨hSA_w.2.1, hSB_w.2.2.1⟩
    have h2 : w2' ∉ B := fun hh => hSA_w.2.2.1 (Finset.mem_sdiff.mp hh).1
    have h3 : w3' ∉ B := fun hh => hSA_w.2.2.2 (Finset.mem_sdiff.mp hh).1
    simp only [h0, h1, h2, h3, ↓reduceIte] at h; omega
  have hcutC : 1 ≤ (H.cutEdges C).card := by
    have h := hbr (C.image Subtype.val); rw [hM_cut_lift C] at h
    have h0 : w0' ∉ C := fun hh => (Finset.mem_sdiff.mp hh).2 hSA_w.1
    have h1 : w1' ∉ C := fun hh => hSB_w.2.2.1 (Finset.mem_sdiff.mp hh).1
    have h2 : w2' ∉ C := fun hh => hSB_w.2.2.2 (Finset.mem_sdiff.mp hh).1
    have h3 : w3' ∈ C := Finset.mem_sdiff.mpr ⟨hSB_w.2.1, hSA_w.2.2.2⟩
    simp only [h0, h1, h2, h3, ↓reduceIte] at h; omega
  have hcutD4 : 1 ≤ (H.cutEdges D4).card := by
    have h := hbr (D4.image Subtype.val); rw [hM_cut_lift D4] at h
    have h0 : w0' ∉ D4 := by simp [D4, hSA_w.1]
    have h1 : w1' ∉ D4 := by simp [D4, hSA_w.2.1]
    have h2 : w2' ∈ D4 := by simp [D4, hSA_w.2.2.1, hSB_w.2.2.2]
    have h3 : w3' ∉ D4 := by simp [D4, hSB_w.2.1]
    simp only [h0, h1, h2, h3, ↓reduceIte] at h; omega
  -- Count edges of H between the 6 unordered pairs of corners {A, B, C, D4}!
  let between (X Y : Finset V') : ℕ :=
    (Finset.univ.filter fun e : H.E => (H.src e ∈ X ∧ H.dst e ∈ Y) ∨ (H.src e ∈ Y ∧ H.dst e ∈ X)).card
  let cAB := between A B; let cAC := between A C; let cAD := between A D4
  let cBC := between B C; let cBD := between B D4; let cCD := between C D4
  have hbw : ∀ X Y : Finset V', between X Y =
      ∑ e : H.E, if (H.src e ∈ X ∧ H.dst e ∈ Y) ∨ (H.src e ∈ Y ∧ H.dst e ∈ X) then (1 : ℕ) else 0 :=
    fun X Y => Finset.card_filter _ _
  -- Every H-edge indicator is determined by which of the 4 regions (SA?, SB?) its endpoints belong to!
  have hSA_eq : (H.cutEdges SA).card = cAC + cAD + cBC + cBD := by
    rw [MGraph.card_cutEdges]
    dsimp only [cAC, cAD, cBC, cBD]
    rw [hbw, hbw, hbw, hbw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MGraph.IsCut, A, B, C, D4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    by_cases h1 : H.src e ∈ SA <;> by_cases h2 : H.src e ∈ SB <;>
      by_cases h3 : H.dst e ∈ SA <;> by_cases h4 : H.dst e ∈ SB <;> simp [h1, h2, h3, h4]
  have hSB_eq : (H.cutEdges SB).card = cAB + cAD + cBC + cCD := by
    rw [MGraph.card_cutEdges]
    dsimp only [cAB, cAD, cBC, cCD]
    rw [hbw, hbw, hbw, hbw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MGraph.IsCut, A, B, C, D4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    by_cases h1 : H.src e ∈ SA <;> by_cases h2 : H.src e ∈ SB <;>
      by_cases h3 : H.dst e ∈ SA <;> by_cases h4 : H.dst e ∈ SB <;> simp [h1, h2, h3, h4]
  have hA_eq : (H.cutEdges A).card = cAB + cAC + cAD := by
    rw [MGraph.card_cutEdges]
    dsimp only [cAB, cAC, cAD]
    rw [hbw, hbw, hbw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MGraph.IsCut, A, B, C, D4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    by_cases h1 : H.src e ∈ SA <;> by_cases h2 : H.src e ∈ SB <;>
      by_cases h3 : H.dst e ∈ SA <;> by_cases h4 : H.dst e ∈ SB <;> simp [h1, h2, h3, h4]
  have hB_eq : (H.cutEdges B).card = cAB + cBC + cBD := by
    rw [MGraph.card_cutEdges]
    dsimp only [cAB, cBC, cBD]
    rw [hbw, hbw, hbw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MGraph.IsCut, A, B, C, D4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    by_cases h1 : H.src e ∈ SA <;> by_cases h2 : H.src e ∈ SB <;>
      by_cases h3 : H.dst e ∈ SA <;> by_cases h4 : H.dst e ∈ SB <;> simp [h1, h2, h3, h4]
  have hC_eq : (H.cutEdges C).card = cAC + cBC + cCD := by
    rw [MGraph.card_cutEdges]
    dsimp only [cAC, cBC, cCD]
    rw [hbw, hbw, hbw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MGraph.IsCut, A, B, C, D4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    by_cases h1 : H.src e ∈ SA <;> by_cases h2 : H.src e ∈ SB <;>
      by_cases h3 : H.dst e ∈ SA <;> by_cases h4 : H.dst e ∈ SB <;> simp [h1, h2, h3, h4]
  have hD4_eq : (H.cutEdges D4).card = cAD + cBD + cCD := by
    rw [MGraph.card_cutEdges]
    dsimp only [cAD, cBD, cCD]
    rw [hbw, hbw, hbw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MGraph.IsCut, A, B, C, D4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    by_cases h1 : H.src e ∈ SA <;> by_cases h2 : H.src e ∈ SB <;>
      by_cases h3 : H.dst e ∈ SA <;> by_cases h4 : H.dst e ∈ SB <;> simp [h1, h2, h3, h4]
  omega

-- Helper: transport bridgelessness of MB in quartet_bridgeless to MA of the rotated 4-cycle (v3, v0, v1, v2)!
private lemma quartet_bridgeless_rot {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V)
    (v0 v1 v2 v3 w0 w1 w2 w3 : V)
    (hw_out : ∀ w ∈ ({w0, w1, w2, w3} : Finset V), w ∉ ({v0, v1, v2, v3} : Finset V))
    (e0 e1 e2 e3 f0 f1 f2 f3 : M.E)
    (hout : ∀ e : M.E, e ∉ ({e0, e1, e2, e3, f0, f1, f2, f3} : Finset M.E) →
      M.src e ∉ ({v0, v1, v2, v3} : Finset V) ∧ M.dst e ∉ ({v0, v1, v2, v3} : Finset V))
    (hw_out' : ∀ w ∈ ({w3, w0, w1, w2} : Finset V), w ∉ ({v3, v0, v1, v2} : Finset V))
    (hout' : ∀ e : M.E, e ∉ ({e3, e0, e1, e2, f3, f0, f1, f2} : Finset M.E) →
      M.src e ∉ ({v3, v0, v1, v2} : Finset V) ∧ M.dst e ∉ ({v3, v0, v1, v2} : Finset V)) :
    let Q : Finset V := {v0, v1, v2, v3}
    let D : Finset M.E := {e0, e1, e2, e3, f0, f1, f2, f3}
    let V' := {x : V // x ∉ Q}
    let E' := Option (Option {e : M.E // e ∉ D})
    let w0' : V' := ⟨w0, hw_out w0 (by simp)⟩
    let w1' : V' := ⟨w1, hw_out w1 (by simp)⟩
    let w2' : V' := ⟨w2, hw_out w2 (by simp)⟩
    let w3' : V' := ⟨w3, hw_out w3 (by simp)⟩
    let MB : MGraph V' := ⟨E',
      fun | none => w3' | some none => w1' | some (some e) => ⟨M.src e.1, (hout e.1 e.2).1⟩,
      fun | none => w0' | some none => w2' | some (some e) => ⟨M.dst e.1, (hout e.1 e.2).2⟩⟩
    let Q' : Finset V := {v3, v0, v1, v2}
    let D' : Finset M.E := {e3, e0, e1, e2, f3, f0, f1, f2}
    let V'' := {x : V // x ∉ Q'}
    let E'' := Option (Option {e : M.E // e ∉ D'})
    let w3'' : V'' := ⟨w3, hw_out' w3 (by simp)⟩
    let w0'' : V'' := ⟨w0, hw_out' w0 (by simp)⟩
    let w1'' : V'' := ⟨w1, hw_out' w1 (by simp)⟩
    let w2'' : V'' := ⟨w2, hw_out' w2 (by simp)⟩
    let MB' : MGraph V'' := ⟨E'',
      fun | none => w3'' | some none => w1'' | some (some e) => ⟨M.src e.1, (hout' e.1 e.2).1⟩,
      fun | none => w0'' | some none => w2'' | some (some e) => ⟨M.dst e.1, (hout' e.1 e.2).2⟩⟩
    MB.Bridgeless → MB'.Bridgeless := by
  intro Q D V' E' w0' w1' w2' w3' MB Q' D' V'' E'' w3'' w0'' w1'' w2'' MB' hMB_br
  have hQ_rot : Q' = Q := by
    ext z; simp only [Q', Q, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
           fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  have hD_rot : D' = D := by
    ext z; simp only [D', D, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
           fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩
  rw [bridgeless_iff_no_cut_one] at hMB_br ⊢
  intro S'
  let S0 : Finset V' := S'.image fun x => ⟨x.1, by rw [← hQ_rot]; exact x.2⟩
  have hmem : ∀ (z : V) (h1 : z ∉ Q') (h2 : z ∉ Q), (⟨z, h2⟩ : V') ∈ S0 ↔ (⟨z, h1⟩ : V'') ∈ S' := by
    intro z h1 h2; simp only [S0, Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ => by have : a = ⟨z, h1⟩ := Subtype.ext (Subtype.mk.inj h); rwa [← this],
      fun h => ⟨⟨z, h1⟩, h, rfl⟩⟩
  have hcut_eq : ∀ (a b : V) (ha1 : a ∉ Q') (ha2 : a ∉ Q) (hb1 : b ∉ Q') (hb2 : b ∉ Q),
      ((⟨a, ha2⟩ : V') ∈ S0 ∧ (⟨b, hb2⟩ : V') ∉ S0 ∨ (⟨a, ha2⟩ : V') ∉ S0 ∧ (⟨b, hb2⟩ : V') ∈ S0) ↔
      ((⟨a, ha1⟩ : V'') ∈ S' ∧ (⟨b, hb1⟩ : V'') ∉ S' ∨ (⟨a, ha1⟩ : V'') ∉ S' ∧ (⟨b, hb1⟩ : V'') ∈ S') := by
    intro a b ha1 ha2 hb1 hb2
    rw [hmem a ha1 ha2, hmem b hb1 hb2]
  have hcard : (MB'.cutEdges S').card = (MB.cutEdges S0).card := by
    refine Finset.card_bij (fun e _ => match e with
      | none => none
      | some none => some none
      | some (some x) => some (some ⟨x.1, by rw [← hD_rot]; exact x.2⟩)) ?_ ?_ ?_
    · intro e he
      have hcut : MB'.IsCut S' e := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases e with _ | _ | ⟨e, heD⟩
      · exact (hcut_eq w3 w0 _ _ _ _).mpr hcut
      · exact (hcut_eq w1 w2 _ _ _ _).mpr hcut
      · exact (hcut_eq (M.src e) (M.dst e) _ _ _ _).mpr hcut
    · intro a _ b _ h
      rcases a with _ | _ | ⟨a, ha⟩ <;> rcases b with _ | _ | ⟨b, hb⟩
      · rfl
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · rfl
      · exact absurd (Option.some.inj h) (by simp)
      · exact absurd h (by simp)
      · exact absurd (Option.some.inj h) (by simp)
      · exact congrArg (some ∘ some) (Subtype.ext (Subtype.mk.inj (Option.some.inj (Option.some.inj h))))
    · intro e he
      have hcut : MB.IsCut S0 e := (Finset.mem_filter.mp he).2
      rcases e with _ | _ | ⟨e, heD⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (hcut_eq w3 w0 _ _ _ _).mp hcut
      · refine ⟨some none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (hcut_eq w1 w2 _ _ _ _).mp hcut
      · refine ⟨some (some ⟨e, by rw [hD_rot]; exact heD⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (hcut_eq (M.src e) (M.dst e) _ _ _ _).mp hcut
  rw [hcard]; exact hMB_br S0

-- 8. Master induction: every bridgeless subcubic multigraph on ≤ 10 vertices EITHER has a Z4Flow
--    OR is a 10-vertex simple 3-regular graph with girth ≥ 5 (i.e. Petersen)!
private def IsPetersenCandidate {V : Type} [Fintype V] [DecidableEq V] (M : MGraph V) : Prop :=
  Fintype.card V = 10 ∧
  (∀ e : M.E, M.src e ≠ M.dst e) ∧
  (∀ e1 e2 : M.E, ((M.src e1 = M.src e2 ∧ M.dst e1 = M.dst e2) ∨ (M.src e1 = M.dst e2 ∧ M.dst e1 = M.src e2)) → e1 = e2) ∧
  (∀ v : V, M.deg v = 3) ∧
  (∀ a b c : V, M.HasEdge a b → M.HasEdge b c → ¬ M.HasEdge c a) ∧
  (∀ a x b y : V, M.HasEdge a x → M.HasEdge x b → M.HasEdge b y → M.HasEdge y a → a = b ∨ x = y)

-- Helper: a simple 3-regular girth ≥ 5 multigraph has ≥ 10 vertices (Moore bound)!
private lemma card_ge_10_of_cubic_girth5 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : MGraph V)
    (hnl : ∀ e : M.E, M.src e ≠ M.dst e)
    (hsimple : ∀ e1 e2 : M.E, ((M.src e1 = M.src e2 ∧ M.dst e1 = M.dst e2) ∨ (M.src e1 = M.dst e2 ∧ M.dst e1 = M.src e2)) → e1 = e2)
    (hreg : ∀ v : V, M.deg v = 3)
    (hno3 : ∀ a b c : V, M.HasEdge a b → M.HasEdge b c → ¬ M.HasEdge c a)
    (hno4 : ∀ a x b y : V, M.HasEdge a x → M.HasEdge x b → M.HasEdge b y → M.HasEdge y a → a = b ∨ x = y) :
    10 ≤ Fintype.card V := by
  classical
  let G : SimpleGraph V :=
    { Adj := fun u v => M.HasEdge u v
      symm := ⟨fun _ _ h => let ⟨e, he⟩ := h; ⟨e, he.symm⟩⟩
      loopless := ⟨fun u h => by obtain ⟨e, he⟩ := h; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hnl e (h1.trans h2.symm)⟩ }
  have hdeg_eq : ∀ v : V, G.degree v = 3 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← hreg v, M.deg_eq_incEdges_card hnl v]
    refine Finset.card_bij (fun w hw => Classical.choose ((G.mem_neighborFinset v w).mp hw)) ?_ ?_ ?_
    · intro w hw
      have hspec := Classical.choose_spec ((G.mem_neighborFinset v w).mp hw)
      simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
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
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hdisj_pair : (G.neighborFinset v0 : Set V).PairwiseDisjoint (fun a => (G.neighborFinset a).erase v0) := by
    intro a1 ha1 a2 ha2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have hbv : b ≠ v0 := (Finset.mem_erase.mp hb1).1
    have hv1 : G.Adj v0 a1 := (G.mem_neighborFinset _ _).mp ha1
    have hv2 : G.Adj v0 a2 := (G.mem_neighborFinset _ _).mp ha2
    have h1b : G.Adj a1 b := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb1).2
    have h2b : G.Adj a2 b := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb2).2
    rcases hno4 v0 a1 b a2 hv1 h1b h2b.symm hv2.symm with h | h
    · exact hbv h.symm
    · exact hne h
  let L2 : Finset V := (G.neighborFinset v0).biUnion fun a => (G.neighborFinset a).erase v0
  have hL2_card : L2.card = 6 := by
    rw [Finset.card_biUnion hdisj_pair]
    have hterm : ∀ a ∈ G.neighborFinset v0, ((G.neighborFinset a).erase v0).card = 2 := by
      intro a ha
      have hva : G.Adj v0 a := (G.mem_neighborFinset _ _).mp ha
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hva.symm), card_neighborFinset_eq_degree, hdeg_eq a]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hdeg_eq v0]
  have hdisj_12 : Disjoint (insert v0 (G.neighborFinset v0)) L2 := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb2
    have hva : G.Adj v0 a := (G.mem_neighborFinset _ _).mp ha
    have hbv : b ≠ v0 := (Finset.mem_erase.mp hba).1
    have hab : G.Adj a b := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hba).2
    simp only [Finset.mem_insert] at hb1
    rcases hb1 with rfl | hbN
    · exact hbv rfl
    · exact hno3 v0 a b hva hab ((G.mem_neighborFinset _ _).mp hbN).symm
  have hcard_tot := Finset.card_le_univ (insert v0 (G.neighborFinset v0) ∪ L2)
  rw [Finset.card_union_of_disjoint hdisj_12,
    Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
    card_neighborFinset_eq_degree, hdeg_eq v0, hL2_card] at hcard_tot
  omega

private lemma mgraph_subcubic_z4flow_or_petersen :
    ∀ (N : ℕ) (V : Type) [Fintype V] [DecidableEq V] (M : MGraph V),
      Fintype.card V ≤ 10 → Fintype.card V + Fintype.card M.E ≤ N →
      (∀ v : V, M.deg v ≤ 3) → M.Bridgeless →
      M.HasZ4Flow ∨ IsPetersenCandidate M := by
  intro N
  induction N with
  | zero =>
    intro V _ _ M _ hle _ _
    left
    refine ⟨fun e => False.elim (by have := Fintype.card_pos_iff.mpr ⟨e⟩; omega),
      fun e => False.elim (by have := Fintype.card_pos_iff.mpr ⟨e⟩; omega),
      fun v => False.elim (by have := Fintype.card_pos_iff.mpr ⟨v⟩; omega)⟩
  | succ N ih =>
    intro V _ _ M hcard10 hN hdeg3le hbr
    classical
    by_cases hemp : IsEmpty V
    · left
      exact ⟨fun e => False.elim (hemp.false (M.src e)),
        fun e => False.elim (hemp.false (M.src e)), fun v => False.elim (hemp.false v)⟩
    rw [not_isEmpty_iff] at hemp
    -- Case 1: Loop
    by_cases hloop : ∃ e : M.E, M.src e = M.dst e
    · obtain ⟨e0, he0⟩ := hloop
      have ⟨hdeg', hbr', hlift⟩ := lift_del_loop M e0 he0
      have hce : Fintype.card {e : M.E // e ≠ e0} < Fintype.card M.E := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : e0 ∈ Finset.univ.filter (fun e : M.E => e ≠ e0) := h.symm ▸ Finset.mem_univ e0
          simp at this)
      rcases ih V _ hcard10 (by change Fintype.card V + Fintype.card {e : M.E // e ≠ e0} ≤ N; omega)
          (fun v => le_trans (hdeg' v) (hdeg3le v)) (hbr' hbr) with hflow | hpet
      · exact Or.inl (hlift hflow)
      · -- Wait: M' had a loop removed from M, so deg(src e0) in M was ≥ deg in M' + 2 = 5 > 3! Impossible!
        exfalso
        have hdeg_s : M.deg (M.src e0) ≥ (M.deg (M.src e0)) := le_rfl
        have h3 := hpet.2.2.2.1 (M.src e0)
        -- Actually M'.deg (src e0) + 2 = M.deg (src e0) ≤ 3, contradicting M'.deg = 3!
        have hle_drop : ∀ f : M.E → V, f e0 = M.src e0 →
            (Finset.univ.filter fun e : {e : M.E // e ≠ e0} => f e.1 = M.src e0).card + 1 ≤
            (Finset.univ.filter fun e : M.E => f e = M.src e0).card := by
          intro f hf
          have hmem : e0 ∈ Finset.univ.filter fun e : M.E => f e = M.src e0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
          rw [← Finset.card_erase_add_one hmem]
          apply Nat.add_le_add_right
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro e he
            simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at he
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
          · intro a _ b _ h; exact Subtype.ext h
        have h1 := hle_drop M.src rfl
        have h2 := hle_drop M.dst he0.symm
        have hM3 := hdeg3le (M.src e0)
        simp only [MGraph.deg] at h3 hM3
        omega
    push Not at hloop
    -- Case 2: Degree-0 vertex
    by_cases hdeg0 : ∃ v0 : V, M.deg v0 = 0
    · obtain ⟨v0, hv0⟩ := hdeg0
      have hiso : ∀ e : M.E, M.src e ≠ v0 ∧ M.dst e ≠ v0 := by
        intro e
        rw [M.deg_eq_incEdges_card hloop v0] at hv0
        have hnot : e ∉ M.incEdges v0 := by rw [Finset.card_eq_zero.mp hv0]; simp
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        exact hnot
      have ⟨hdeg', hbr', hlift⟩ := lift_del_deg0 M v0 hiso
      have hcv : Fintype.card {v : V // v ≠ v0} < Fintype.card V := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : v0 ∈ Finset.univ.filter (fun v : V => v ≠ v0) := h.symm ▸ Finset.mem_univ v0
          simp at this)
      rcases ih {v : V // v ≠ v0} _ (by omega)
          (by change Fintype.card {v : V // v ≠ v0} + Fintype.card M.E ≤ N; omega)
          (fun v => by rw [hdeg' v]; exact hdeg3le v.1) (hbr' hbr) with hflow | hpet
      · exact Or.inl (hlift hflow)
      · exact False.elim (by have := hpet.1; omega)
    push Not at hdeg0
    -- Case 3: Degree-2 vertex
    by_cases hdeg2 : ∃ v0 : V, M.deg v0 = 2
    · obtain ⟨v0, hv0⟩ := hdeg2
      rw [M.deg_eq_incEdges_card hloop v0] at hv0
      obtain ⟨e1, e2, he12, hinc⟩ := Finset.card_eq_two.mp hv0
      have ⟨hdeg', hbr', hlift⟩ := lift_suppress_deg2 M hloop v0 e1 e2 he12 hinc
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
      rcases ih {v : V // v ≠ v0} _ (by omega)
          (by change Fintype.card {v : V // v ≠ v0} + Fintype.card (Option {e : M.E // e ≠ e1 ∧ e ≠ e2}) ≤ N; omega)
          (fun v => by rw [hdeg' v]; exact hdeg3le v.1) (hbr' hbr) with hflow | hpet
      · exact Or.inl (hlift hflow)
      · exact False.elim (by have := hpet.1; omega)
    push Not at hdeg2
    -- Every vertex has degree EXACTLY 3!
    have hreg : ∀ v : V, M.deg v = 3 := by
      intro v
      have h0 := hdeg0 v; have h1 := not_deg1_of_bridgeless M hbr hloop v
      have h2 := hdeg2 v; have h3 := hdeg3le v
      omega
    -- Case 4: Parallel edges
    by_cases hpar : ∃ e1 e2 : M.E, e1 ≠ e2 ∧
        ((M.src e1 = M.src e2 ∧ M.dst e1 = M.dst e2) ∨ (M.src e1 = M.dst e2 ∧ M.dst e1 = M.src e2))
    · obtain ⟨e1, e2, he12, hsame⟩ := hpar
      let u := M.src e1; let v := M.dst e1
      have huv : u ≠ v := hloop e1
      have he1_ends : (M.src e1 = u ∧ M.dst e1 = v) ∨ (M.src e1 = v ∧ M.dst e1 = u) := Or.inl ⟨rfl, rfl⟩
      have he2_ends : (M.src e2 = u ∧ M.dst e2 = v) ∨ (M.src e2 = v ∧ M.dst e2 = u) := by
        rcases hsame with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.symm, b.symm⟩
        · exact Or.inr ⟨b.symm, a.symm⟩
      -- Extract the 3rd incident edge at u and at v!
      have hinc_u_card : (((M.incEdges u).erase e1).erase e2).card = 1 := by
        have h1 : e1 ∈ M.incEdges u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        have h2 : e2 ∈ (M.incEdges u).erase e1 := Finset.mem_erase.mpr ⟨he12.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he2_ends with ⟨a, _⟩ | ⟨_, b⟩ <;> [exact Or.inl a; exact Or.inr b]⟩⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, ← M.deg_eq_incEdges_card hloop u, hreg u]
      have hinc_v_card : (((M.incEdges v).erase e1).erase e2).card = 1 := by
        have h1 : e1 ∈ M.incEdges v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
        have h2 : e2 ∈ (M.incEdges v).erase e1 := Finset.mem_erase.mpr ⟨he12.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he2_ends with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]⟩⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, ← M.deg_eq_incEdges_card hloop v, hreg v]
      obtain ⟨f1, hf1_eq⟩ := Finset.card_eq_one.mp hinc_u_card
      obtain ⟨f2, hf2_eq⟩ := Finset.card_eq_one.mp hinc_v_card
      have hf1_mem : f1 ∈ ((M.incEdges u).erase e1).erase e2 := by rw [hf1_eq]; simp
      have hf2_mem : f2 ∈ ((M.incEdges v).erase e1).erase e2 := by rw [hf2_eq]; simp
      have hf1_ne2 : f1 ≠ e2 := (Finset.mem_erase.mp hf1_mem).1
      have hf1_ne1 : f1 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hf1_mem).2).1
      have hf1_inc : M.src f1 = u ∨ M.dst f1 = u :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hf1_mem).2).2).2
      have hf2_ne2 : f2 ≠ e2 := (Finset.mem_erase.mp hf2_mem).1
      have hf2_ne1 : f2 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hf2_mem).2).1
      have hf2_inc : M.src f2 = v ∨ M.dst f2 = v :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hf2_mem).2).2).2
      have hcv : Fintype.card {w : V // w ≠ u ∧ w ≠ v} < Fintype.card V := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : u ∈ Finset.univ.filter (fun w : V => w ≠ u ∧ w ≠ v) := h.symm ▸ Finset.mem_univ u
          simp at this)
      by_cases hf12 : f1 = f2
      · -- Subcase 4a: θ_3 component {e1, e2, f1}!
        subst hf12
        have hf1_ends : (M.src f1 = u ∧ M.dst f1 = v) ∨ (M.src f1 = v ∧ M.dst f1 = u) := by
          rcases hf1_inc with a | a <;> rcases hf2_inc with b | b
          · exact absurd (a.symm.trans b) huv
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr ⟨b, a⟩
          · exact absurd (a.symm.trans b) huv
        have he_ends : ∀ e ∈ ({e1, e2, f1} : Finset M.E), (M.src e = u ∧ M.dst e = v) ∨ (M.src e = v ∧ M.dst e = u) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        have hout : ∀ e : M.E, e ∉ ({e1, e2, f1} : Finset M.E) →
            M.src e ≠ u ∧ M.src e ≠ v ∧ M.dst e ≠ u ∧ M.dst e ≠ v := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
          have hu_not : e ∉ M.incEdges u := by
            intro hm
            have : e ∈ ((M.incEdges u).erase e1).erase e2 := Finset.mem_erase.mpr ⟨he.2.1, Finset.mem_erase.mpr ⟨he.1, hm⟩⟩
            rw [hf1_eq, Finset.mem_singleton] at this; exact he.2.2 this
          have hv_not : e ∉ M.incEdges v := by
            intro hm
            have : e ∈ ((M.incEdges v).erase e1).erase e2 := Finset.mem_erase.mpr ⟨he.2.1, Finset.mem_erase.mpr ⟨he.1, hm⟩⟩
            rw [hf2_eq, Finset.mem_singleton] at this; exact he.2.2 this
          simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu_not hv_not
          exact ⟨hu_not.1, hv_not.1, hu_not.2, hv_not.2⟩
        have ⟨hdeg', hbr', hlift⟩ := lift_theta3 M u v huv e1 e2 f1 he12 hf1_ne1.symm hf1_ne2.symm he_ends hout
        have hce : Fintype.card {e : M.E // e ∉ ({e1, e2, f1} : Finset M.E)} ≤ Fintype.card M.E := Fintype.card_subtype_le _
        rcases ih {w : V // w ≠ u ∧ w ≠ v} _ (by omega)
            (by change Fintype.card {w : V // _} + Fintype.card {e : M.E // _} ≤ N; omega)
            (fun w => le_trans (hdeg' w) (hdeg3le w.1)) (hbr' hbr) with hflow | hpet
        · exact Or.inl (hlift hflow)
        · exact False.elim (by have := hpet.1; omega)
      · -- Subcase 4b: 2-parallel pair with distinct external edges f1=(u,x), f2=(v,y)!
        let x := if M.src f1 = u then M.dst f1 else M.src f1
        let y := if M.src f2 = v then M.dst f2 else M.src f2
        have hf1_ends : (M.src f1 = u ∧ M.dst f1 = x) ∨ (M.src f1 = x ∧ M.dst f1 = u) := by
          dsimp only [x]; rcases hf1_inc with h | h
          · exact Or.inl ⟨h, by simp [h]⟩
          · exact Or.inr ⟨by rw [if_neg (h ▸ hloop f1)], h⟩
        have hf2_ends : (M.src f2 = v ∧ M.dst f2 = y) ∨ (M.src f2 = y ∧ M.dst f2 = v) := by
          dsimp only [y]; rcases hf2_inc with h | h
          · exact Or.inl ⟨h, by simp [h]⟩
          · exact Or.inr ⟨by rw [if_neg (h ▸ hloop f2)], h⟩
        have hxu : x ≠ u := by rcases hf1_ends with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact (a ▸ b ▸ hloop f1).symm; exact a ▸ b ▸ hloop f1]
        have hyv : y ≠ v := by rcases hf2_ends with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact (a ▸ b ▸ hloop f2).symm; exact a ▸ b ▸ hloop f2]
        have hxv : x ≠ v := by
          intro h; apply hf12
          have hm : f1 ∈ ((M.incEdges v).erase e1).erase e2 := by
            refine Finset.mem_erase.mpr ⟨hf1_ne2, Finset.mem_erase.mpr ⟨hf1_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
            rcases hf1_ends with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr (b.trans h); exact Or.inl (a.trans h)]
          rw [hf2_eq, Finset.mem_singleton] at hm; exact hm
        have hyu : y ≠ u := by
          intro h; apply hf12
          have hm : f2 ∈ ((M.incEdges u).erase e1).erase e2 := by
            refine Finset.mem_erase.mpr ⟨hf2_ne2, Finset.mem_erase.mpr ⟨hf2_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
            rcases hf2_ends with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr (b.trans h); exact Or.inl (a.trans h)]
          rw [hf1_eq, Finset.mem_singleton] at hm; exact hm.symm
        have hnd : [e1, e2, f1, f2].Nodup := by
          simp [he12, hf1_ne1.symm, hf2_ne1.symm, hf1_ne2.symm, hf2_ne2.symm, hf12]
        have hout : ∀ e : M.E, e ∉ ({e1, e2, f1, f2} : Finset M.E) →
            M.src e ≠ u ∧ M.src e ≠ v ∧ M.dst e ≠ u ∧ M.dst e ≠ v := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
          have hu_not : e ∉ M.incEdges u := by
            intro hm
            have : e ∈ ((M.incEdges u).erase e1).erase e2 := Finset.mem_erase.mpr ⟨he.2.1, Finset.mem_erase.mpr ⟨he.1, hm⟩⟩
            rw [hf1_eq, Finset.mem_singleton] at this; exact he.2.2.1 this
          have hv_not : e ∉ M.incEdges v := by
            intro hm
            have : e ∈ ((M.incEdges v).erase e1).erase e2 := Finset.mem_erase.mpr ⟨he.2.1, Finset.mem_erase.mpr ⟨he.1, hm⟩⟩
            rw [hf2_eq, Finset.mem_singleton] at this; exact he.2.2.2 this
          simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu_not hv_not
          exact ⟨hu_not.1, hv_not.1, hu_not.2, hv_not.2⟩
        have ⟨hdeg', hbr', hlift⟩ := lift_parallel_2 M u v x y huv hxu hxv hyu hyv e1 e2 f1 f2 hnd
          he1_ends he2_ends hf1_ends hf2_ends hout
        have hce : Fintype.card (Option {e : M.E // e ∉ ({e1, e2, f1, f2} : Finset M.E)}) ≤ Fintype.card M.E := by
          rw [Fintype.card_option, Fintype.card_subtype]
          have hsub : (Finset.univ.filter fun e : M.E => e ∉ ({e1, e2, f1, f2} : Finset M.E)) ⊆ Finset.univ.erase e1 := by
            intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at he
            exact Finset.mem_erase.mpr ⟨he.1, Finset.mem_univ e⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ] at hle
          have hpos : 1 ≤ Fintype.card M.E := Fintype.card_pos_iff.mpr ⟨e1⟩
          omega
        rcases ih {w : V // w ≠ u ∧ w ≠ v} _ (by omega)
            (by change Fintype.card {w : V // _} + Fintype.card (Option {e : M.E // _}) ≤ N; omega)
            (fun w => by rw [hdeg' w]; exact hdeg3le w.1) (hbr' hbr) with hflow | hpet
        · exact Or.inl (hlift hflow)
        · exact False.elim (by have := hpet.1; omega)
    have hsimple : ∀ e1 e2 : M.E, ((M.src e1 = M.src e2 ∧ M.dst e1 = M.dst e2) ∨
        (M.src e1 = M.dst e2 ∧ M.dst e1 = M.src e2)) → e1 = e2 := by
      intro e1 e2 h; by_contra hne; exact hpar ⟨e1, e2, hne, h⟩
    -- Case 5: 3-cycle!
    by_cases htri : ∃ a b c : V, M.HasEdge a b ∧ M.HasEdge b c ∧ M.HasEdge c a
    · obtain ⟨a, b, c, ⟨e0, he0⟩, ⟨e1, he1⟩, ⟨e2, he2⟩⟩ := htri
      have hab : a ≠ b := by rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e0; exact (hloop e0).symm
      have hbc : b ≠ c := by rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e1; exact (hloop e1).symm
      have hca : c ≠ a := by rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e2; exact (hloop e2).symm
      have he01 : e0 ≠ e1 := by
        intro h; subst h; rcases he0 with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;> rcases he1 with ⟨x2, y2⟩ | ⟨x2, y2⟩
        · exact hab (x1.symm.trans x2)
        · exact hca (x2.symm.trans x1)
        · exact hca (y2.symm.trans y1)
        · exact hbc (x1.symm.trans x2)
      have he02 : e0 ≠ e2 := by
        intro h; subst h; rcases he0 with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;> rcases he2 with ⟨x2, y2⟩ | ⟨x2, y2⟩
        · exact hca (x2.symm.trans x1)
        · exact hbc (y1.symm.trans y2)
        · exact hbc (x1.symm.trans x2)
        · exact hab (x2.symm.trans x1)
      have he12 : e1 ≠ e2 := by
        intro h; subst h; rcases he1 with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;> rcases he2 with ⟨x2, y2⟩ | ⟨x2, y2⟩
        · exact hbc (x1.symm.trans x2)
        · exact hab (x2.symm.trans x1)
        · exact hab (y2.symm.trans y1)
        · exact hbc (y1.symm.trans y2)
      -- Extract unique external edge at a, b, c!
      have get_third : ∀ (v : V) (x y : M.E), x ≠ y → x ∈ M.incEdges v → y ∈ M.incEdges v →
          ∃ f : M.E, M.incEdges v = {x, y, f} ∧ f ≠ x ∧ f ≠ y := by
        intro v x y hxy hx hy
        have hc : (((M.incEdges v).erase x).erase y).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx,
            ← M.deg_eq_incEdges_card hloop v, hreg v]
        obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hc
        have hfm : f ∈ ((M.incEdges v).erase x).erase y := by rw [hf]; simp
        have hfy : f ≠ y := (Finset.mem_erase.mp hfm).1
        have hfx : f ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hfm).2).1
        have hfv : f ∈ M.incEdges v := (Finset.mem_erase.mp (Finset.mem_erase.mp hfm).2).2
        refine ⟨f, ?_, hfx, hfy⟩
        ext e; constructor
        · intro he
          by_cases h1 : e = x
          · simp [h1]
          · by_cases h2 : e = y
            · simp [h2]
            · have : e ∈ ((M.incEdges v).erase x).erase y := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩
              rw [hf, Finset.mem_singleton] at this; simp [this]
        · intro he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
      have he0_a : e0 ∈ M.incEdges a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he0 with ⟨h,_⟩ | ⟨_,h⟩ <;> [exact Or.inl h; exact Or.inr h]⟩
      have he2_a : e2 ∈ M.incEdges a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he2 with ⟨_,h⟩ | ⟨h,_⟩ <;> [exact Or.inr h; exact Or.inl h]⟩
      have he0_b : e0 ∈ M.incEdges b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he0 with ⟨_,h⟩ | ⟨h,_⟩ <;> [exact Or.inr h; exact Or.inl h]⟩
      have he1_b : e1 ∈ M.incEdges b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he1 with ⟨h,_⟩ | ⟨_,h⟩ <;> [exact Or.inl h; exact Or.inr h]⟩
      have he1_c : e1 ∈ M.incEdges c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he1 with ⟨_,h⟩ | ⟨h,_⟩ <;> [exact Or.inr h; exact Or.inl h]⟩
      have he2_c : e2 ∈ M.incEdges c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he2 with ⟨h,_⟩ | ⟨_,h⟩ <;> [exact Or.inl h; exact Or.inr h]⟩
      obtain ⟨fa, hinc_a, hfa0, hfa2⟩ := get_third a e0 e2 he02 he0_a he2_a
      obtain ⟨fb, hinc_b, hfb0, hfb1⟩ := get_third b e0 e1 he01 he0_b he1_b
      obtain ⟨fc, hinc_c, hfc1, hfc2⟩ := get_third c e1 e2 he12 he1_c he2_c
      -- Show fa, fb, fc go OUTSIDE {a, b, c} (by simplicity of M!)
      have mk_out : ∀ (v p q : V) (ep eq f : M.E),
          ((M.src ep = v ∧ M.dst ep = p) ∨ (M.src ep = p ∧ M.dst ep = v)) →
          ((M.src eq = v ∧ M.dst eq = q) ∨ (M.src eq = q ∧ M.dst eq = v)) →
          f ∈ M.incEdges v → f ≠ ep → f ≠ eq →
          (M.src f = v ∧ M.dst f ∉ ({v, p, q} : Finset V)) ∨ (M.dst f = v ∧ M.src f ∉ ({v, p, q} : Finset V)) := by
        intro v p q ep eq f hep heq hfv hfep hfeq
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hfv
        rcases hfv with hs | hd
        · refine Or.inl ⟨hs, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hloop f (hs.trans h.symm), fun h => hfep (hsimple f ep ?_), fun h => hfeq (hsimple f eq ?_)⟩
          · rcases hep with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inl ⟨hs.trans a1.symm, h.trans b1.symm⟩
            · exact Or.inr ⟨hs.trans b1.symm, h.trans a1.symm⟩
          · rcases heq with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inl ⟨hs.trans a1.symm, h.trans b1.symm⟩
            · exact Or.inr ⟨hs.trans b1.symm, h.trans a1.symm⟩
        · refine Or.inr ⟨hd, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hloop f (h.trans hd.symm), fun h => hfep (hsimple f ep ?_), fun h => hfeq (hsimple f eq ?_)⟩
          · rcases hep with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inr ⟨h.trans b1.symm, hd.trans a1.symm⟩
            · exact Or.inl ⟨h.trans a1.symm, hd.trans b1.symm⟩
          · rcases heq with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inr ⟨h.trans b1.symm, hd.trans a1.symm⟩
            · exact Or.inl ⟨h.trans a1.symm, hd.trans b1.symm⟩
      have hfa_out : (M.src fa = a ∧ M.dst fa ∉ ({a, b, c} : Finset V)) ∨ (M.dst fa = a ∧ M.src fa ∉ ({a, b, c} : Finset V)) :=
        mk_out a b c e0 e2 fa he0 he2.symm (by rw [hinc_a]; simp) hfa0 hfa2
      have hfb_out : (M.src fb = b ∧ M.dst fb ∉ ({a, b, c} : Finset V)) ∨ (M.dst fb = b ∧ M.src fb ∉ ({a, b, c} : Finset V)) := by
        have h := mk_out b a c e0 e1 fb he0.symm he1 (by rw [hinc_b]; simp) hfb0 hfb1
        have hset : ({b, a, c} : Finset V) = {a, b, c} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hz => by rcases hz with rfl | rfl | rfl <;> simp, fun hz => by rcases hz with rfl | rfl | rfl <;> simp⟩
        rwa [hset] at h
      have hfc_out : (M.src fc = c ∧ M.dst fc ∉ ({a, b, c} : Finset V)) ∨ (M.dst fc = c ∧ M.src fc ∉ ({a, b, c} : Finset V)) := by
        have h := mk_out c b a e1 e2 fc he1.symm he2 (by rw [hinc_c]; simp) hfc1 hfc2
        have hset : ({c, b, a} : Finset V) = {a, b, c} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hz => by rcases hz with rfl | rfl | rfl <;> simp, fun hz => by rcases hz with rfl | rfl | rfl <;> simp⟩
        rwa [hset] at h
      have ⟨hdeg', hbr', hlift⟩ := lift_triangle M a b c hab hca.symm hbc e0 e1 e2 fa fb fc
        he0 he1 he2 hinc_a hinc_b hinc_c hfa_out hfb_out hfc_out
      have hcv : Fintype.card {x : V // x ∉ ({a, b, c} : Finset V) ∨ x = a} < Fintype.card V := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : b ∈ Finset.univ.filter (fun x : V => x ∉ ({a, b, c} : Finset V) ∨ x = a) := h.symm ▸ Finset.mem_univ b
          simp [hab.symm] at this)
      have hce : Fintype.card {e : M.E // e ∉ ({e0, e1, e2} : Finset M.E)} ≤ Fintype.card M.E := Fintype.card_subtype_le _
      rcases ih _ _ (by omega)
          (by change Fintype.card {x : V // _} + Fintype.card {e : M.E // _} ≤ N; omega)
          (fun x => by
            rcases x.2 with hnot | hxa
            · rw [(hdeg' x).1 hnot]; exact hdeg3le x.1
            · rw [(hdeg' x).2 hxa])
          (hbr' hbr) with hflow | hpet
      · exact Or.inl (hlift hflow)
      · exact False.elim (by have := hpet.1; omega)
    push Not at htri
    -- Case 6: 4-cycle!
    by_cases hquad : ∃ v0 v1 v2 v3 : V, M.HasEdge v0 v1 ∧ M.HasEdge v1 v2 ∧ M.HasEdge v2 v3 ∧ M.HasEdge v3 v0 ∧ v0 ≠ v2 ∧ v1 ≠ v3
    · obtain ⟨v0, v1, v2, v3, ⟨e0, he0⟩, ⟨e1, he1⟩, ⟨e2, he2⟩, ⟨e3, he3⟩, hv02, hv13⟩ := hquad
      have hv01 : v0 ≠ v1 := by rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e0; exact (hloop e0).symm
      have hv12 : v1 ≠ v2 := by rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e1; exact (hloop e1).symm
      have hv23 : v2 ≠ v3 := by rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e2; exact (hloop e2).symm
      have hv30 : v3 ≠ v0 := by rcases he3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hloop e3; exact (hloop e3).symm
      have hQ_nd : [v0, v1, v2, v3].Nodup := by
        simp [hv01, hv02, hv30.symm, hv12, hv13, hv23]
      -- Extract unique external edge f_i and neighbor w_i ∉ Q for each v_i!
      have get_ext : ∀ (v p q r : V) (ep eq : M.E),
          [v, p, q, r].Nodup →
          ((M.src ep = v ∧ M.dst ep = p) ∨ (M.src ep = p ∧ M.dst ep = v)) →
          ((M.src eq = v ∧ M.dst eq = q) ∨ (M.src eq = q ∧ M.dst eq = v)) →
          ¬ M.HasEdge v r →
          ∃ (f : M.E) (w : V), w ∉ ({v, p, q, r} : Finset V) ∧
            ((M.src f = v ∧ M.dst f = w) ∨ (M.src f = w ∧ M.dst f = v)) ∧
            M.incEdges v = {ep, eq, f} := by
        intro v p q r ep eq hnd hep heq hnor
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        obtain ⟨⟨hvp, hvq, hvr⟩, ⟨hpq, hpr⟩, hqr⟩ := hnd
        have hep_ne : ep ≠ eq := by
          intro h; subst h; rcases hep with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases heq with ⟨a2, b2⟩ | ⟨a2, b2⟩
          · exact hpq (b1.symm.trans b2)
          · exact hvq (a1.symm.trans a2)
          · exact hvp (a1.symm.trans a2).symm
          · exact hpq (a1.symm.trans a2)
        have hep_m : ep ∈ M.incEdges v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hep with ⟨h,_⟩ | ⟨_,h⟩ <;> [exact Or.inl h; exact Or.inr h]⟩
        have heq_m : eq ∈ M.incEdges v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases heq with ⟨h,_⟩ | ⟨_,h⟩ <;> [exact Or.inl h; exact Or.inr h]⟩
        have hc : (((M.incEdges v).erase ep).erase eq).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hep_ne.symm, heq_m⟩), Finset.card_erase_of_mem hep_m,
            ← M.deg_eq_incEdges_card hloop v, hreg v]
        obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hc
        have hfm : f ∈ ((M.incEdges v).erase ep).erase eq := by rw [hf]; simp
        have hfeq : f ≠ eq := (Finset.mem_erase.mp hfm).1
        have hfep : f ≠ ep := (Finset.mem_erase.mp (Finset.mem_erase.mp hfm).2).1
        have hfv : f ∈ M.incEdges v := (Finset.mem_erase.mp (Finset.mem_erase.mp hfm).2).2
        have hinc_eq : M.incEdges v = {ep, eq, f} := by
          ext e; constructor
          · intro he
            by_cases h1 : e = ep
            · simp [h1]
            · by_cases h2 : e = eq
              · simp [h2]
              · have : e ∈ ((M.incEdges v).erase ep).erase eq := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩
                rw [hf, Finset.mem_singleton] at this; simp [this]
          · intro he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
        simp only [MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hfv
        rcases hfv with hs | hd
        · refine ⟨f, M.dst f, ?_, Or.inl ⟨hs, rfl⟩, hinc_eq⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hloop f (hs.trans h.symm), fun h => hfep (hsimple f ep ?_),
            fun h => hfeq (hsimple f eq ?_), fun h => hnor ⟨f, Or.inl ⟨hs, h⟩⟩⟩
          · rcases hep with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inl ⟨hs.trans a1.symm, h.trans b1.symm⟩
            · exact Or.inr ⟨hs.trans b1.symm, h.trans a1.symm⟩
          · rcases heq with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inl ⟨hs.trans a1.symm, h.trans b1.symm⟩
            · exact Or.inr ⟨hs.trans b1.symm, h.trans a1.symm⟩
        · refine ⟨f, M.src f, ?_, Or.inr ⟨rfl, hd⟩, hinc_eq⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hloop f (h.trans hd.symm), fun h => hfep (hsimple f ep ?_),
            fun h => hfeq (hsimple f eq ?_), fun h => hnor ⟨f, Or.inr ⟨h, hd⟩⟩⟩
          · rcases hep with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inr ⟨h.trans b1.symm, hd.trans a1.symm⟩
            · exact Or.inl ⟨h.trans a1.symm, hd.trans b1.symm⟩
          · rcases heq with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact Or.inr ⟨h.trans b1.symm, hd.trans a1.symm⟩
            · exact Or.inl ⟨h.trans a1.symm, hd.trans b1.symm⟩
      have hno02 : ¬ M.HasEdge v0 v2 := fun h => htri v0 v1 v2 ⟨e0, he0⟩ ⟨e1, he1⟩ ⟨h.choose, h.choose_spec.symm⟩
      have hno20 : ¬ M.HasEdge v2 v0 := fun h => htri v0 v1 v2 ⟨e0, he0⟩ ⟨e1, he1⟩ h
      have hno13 : ¬ M.HasEdge v1 v3 := fun h => htri v1 v2 v3 ⟨e1, he1⟩ ⟨e2, he2⟩ ⟨h.choose, h.choose_spec.symm⟩
      have hno31 : ¬ M.HasEdge v3 v1 := fun h => htri v1 v2 v3 ⟨e1, he1⟩ ⟨e2, he2⟩ h
      obtain ⟨f0, w0, hw0Q, hf0, hinc0⟩ := get_ext v0 v1 v3 v2 e0 e3 (by simp [hv01, hv30.symm, hv02, hv13, hv12, hv23.symm]) he0 he3.symm hno02
      obtain ⟨f1, w1, hw1Q, hf1, hinc1⟩ := get_ext v1 v0 v2 v3 e0 e1 (by simp [hv01.symm, hv12, hv13, hv02, hv30.symm, hv23]) he0.symm he1 hno13
      obtain ⟨f2, w2, hw2Q, hf2, hinc2⟩ := get_ext v2 v1 v3 v0 e1 e2 (by simp [hv12.symm, hv23, hv02.symm, hv13, hv01.symm, hv30]) he1.symm he2 hno20
      obtain ⟨f3, w3, hw3Q, hf3, hinc3⟩ := get_ext v3 v2 v0 v1 e2 e3 (by simp [hv23.symm, hv30, hv13.symm, hv02.symm, hv12.symm, hv01]) he2.symm he3 hno31
      have hw_out : ∀ w ∈ ({w0, w1, w2, w3} : Finset V), w ∉ ({v0, v1, v2, v3} : Finset V) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · intro h; apply hw0Q; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl <;> simp
        · intro h; apply hw1Q; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl <;> simp
        · intro h; apply hw2Q; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl <;> simp
        · intro h; apply hw3Q; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl <;> simp
      have hE_nd : [e0, e1, e2, e3, f0, f1, f2, f3].Nodup := by
        have pair_ne : ∀ (a b c d : V) (ea eb : M.E),
            ((M.src ea = a ∧ M.dst ea = b) ∨ (M.src ea = b ∧ M.dst ea = a)) →
            ((M.src eb = c ∧ M.dst eb = d) ∨ (M.src eb = d ∧ M.dst eb = c)) →
            ¬ ({a, b} : Finset V) = {c, d} → ea ≠ eb := by
          intro a b c d ea eb ha hb hne h; subst h; apply hne
          rcases ha with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hb with ⟨r, s⟩ | ⟨r, s⟩
          · rw [← p, ← q, r, s]
          · rw [← p, ← q, r, s, Finset.pair_comm]
          · rw [← p, ← q, r, s, Finset.pair_comm]
          · rw [← p, ← q, r, s]
        have f_ne_e : ∀ (u w p q : V) (ef ee : M.E), w ∉ ({v0, v1, v2, v3} : Finset V) →
            p ∈ ({v0, v1, v2, v3} : Finset V) → q ∈ ({v0, v1, v2, v3} : Finset V) →
            ((M.src ef = u ∧ M.dst ef = w) ∨ (M.src ef = w ∧ M.dst ef = u)) →
            ((M.src ee = p ∧ M.dst ee = q) ∨ (M.src ee = q ∧ M.dst ee = p)) → ee ≠ ef := by
          intro u w p q ef ee hw hp hq hf he h; subst h
          rcases hf with ⟨_, b⟩ | ⟨a, _⟩ <;> rcases he with ⟨r, s⟩ | ⟨r, s⟩
          · exact hw (by rw [← b, s]; exact hq)
          · exact hw (by rw [← b, s]; exact hp)
          · exact hw (by rw [← a, r]; exact hp)
          · exact hw (by rw [← a, r]; exact hq)
        have f_ne_f : ∀ (u1 w1 u2 w2 : V) (fa fb : M.E), u1 ≠ u2 →
            w1 ∉ ({v0, v1, v2, v3} : Finset V) → u2 ∈ ({v0, v1, v2, v3} : Finset V) →
            ((M.src fa = u1 ∧ M.dst fa = w1) ∨ (M.src fa = w1 ∧ M.dst fa = u1)) →
            ((M.src fb = u2 ∧ M.dst fb = w2) ∨ (M.src fb = w2 ∧ M.dst fb = u2)) → fa ≠ fb := by
          intro u1 w1 u2 w2 fa fb hne hw1 hu2 ha hb h; subst h
          rcases ha with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hb with ⟨r, s⟩ | ⟨r, s⟩
          · exact hne (p.symm.trans r)
          · exact hw1 (by rw [← q, s]; exact hu2)
          · exact hw1 (by rw [← p, r]; exact hu2)
          · exact hne (q.symm.trans s)
        have hw0 := hw_out w0 (by simp); have hw1 := hw_out w1 (by simp)
        have hw2 := hw_out w2 (by simp); have hw3 := hw_out w3 (by simp)
        have hv0m : v0 ∈ ({v0, v1, v2, v3} : Finset V) := by simp
        have hv1m : v1 ∈ ({v0, v1, v2, v3} : Finset V) := by simp
        have hv2m : v2 ∈ ({v0, v1, v2, v3} : Finset V) := by simp
        have hv3m : v3 ∈ ({v0, v1, v2, v3} : Finset V) := by simp
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨pair_ne v0 v1 v1 v2 e0 e1 he0 he1 (fun h => by have : v0 ∈ ({v1, v2} : Finset V) := (by rw [← h]; simp); simp [hv01, hv02] at this),
                 pair_ne v0 v1 v2 v3 e0 e2 he0 he2 (fun h => by have : v0 ∈ ({v2, v3} : Finset V) := (by rw [← h]; simp); simp [hv02, hv30.symm] at this),
                 pair_ne v0 v1 v3 v0 e0 e3 he0 he3 (fun h => by have : v1 ∈ ({v3, v0} : Finset V) := (by rw [← h]; simp); simp [hv13, hv01.symm] at this),
                 f_ne_e v0 w0 v0 v1 f0 e0 hw0 hv0m hv1m hf0 he0,
                 f_ne_e v1 w1 v0 v1 f1 e0 hw1 hv0m hv1m hf1 he0,
                 f_ne_e v2 w2 v0 v1 f2 e0 hw2 hv0m hv1m hf2 he0,
                 f_ne_e v3 w3 v0 v1 f3 e0 hw3 hv0m hv1m hf3 he0⟩,
                ⟨pair_ne v1 v2 v2 v3 e1 e2 he1 he2 (fun h => by have : v1 ∈ ({v2, v3} : Finset V) := (by rw [← h]; simp); simp [hv12, hv13] at this),
                 pair_ne v1 v2 v3 v0 e1 e3 he1 he3 (fun h => by have : v1 ∈ ({v3, v0} : Finset V) := (by rw [← h]; simp); simp [hv13, hv01.symm] at this),
                 f_ne_e v0 w0 v1 v2 f0 e1 hw0 hv1m hv2m hf0 he1,
                 f_ne_e v1 w1 v1 v2 f1 e1 hw1 hv1m hv2m hf1 he1,
                 f_ne_e v2 w2 v1 v2 f2 e1 hw2 hv1m hv2m hf2 he1,
                 f_ne_e v3 w3 v1 v2 f3 e1 hw3 hv1m hv2m hf3 he1⟩,
                ⟨pair_ne v2 v3 v3 v0 e2 e3 he2 he3 (fun h => by have : v2 ∈ ({v3, v0} : Finset V) := (by rw [← h]; simp); simp [hv23, hv02.symm] at this),
                 f_ne_e v0 w0 v2 v3 f0 e2 hw0 hv2m hv3m hf0 he2,
                 f_ne_e v1 w1 v2 v3 f1 e2 hw1 hv2m hv3m hf1 he2,
                 f_ne_e v2 w2 v2 v3 f2 e2 hw2 hv2m hv3m hf2 he2,
                 f_ne_e v3 w3 v2 v3 f3 e2 hw3 hv2m hv3m hf3 he2⟩,
                ⟨f_ne_e v0 w0 v3 v0 f0 e3 hw0 hv3m hv0m hf0 he3,
                 f_ne_e v1 w1 v3 v0 f1 e3 hw1 hv3m hv0m hf1 he3,
                 f_ne_e v2 w2 v3 v0 f2 e3 hw2 hv3m hv0m hf2 he3,
                 f_ne_e v3 w3 v3 v0 f3 e3 hw3 hv3m hv0m hf3 he3⟩,
                ⟨f_ne_f v0 w0 v1 w1 f0 f1 hv01 hw0 hv1m hf0 hf1,
                 f_ne_f v0 w0 v2 w2 f0 f2 hv02 hw0 hv2m hf0 hf2,
                 f_ne_f v0 w0 v3 w3 f0 f3 hv30.symm hw0 hv3m hf0 hf3⟩,
                ⟨f_ne_f v1 w1 v2 w2 f1 f2 hv12 hw1 hv2m hf1 hf2,
                 f_ne_f v1 w1 v3 w3 f1 f3 hv13 hw1 hv3m hf1 hf3⟩,
                f_ne_f v2 w2 v3 w3 f2 f3 hv23 hw2 hv3m hf2 hf3⟩
      have hout : ∀ e : M.E, e ∉ ({e0, e1, e2, e3, f0, f1, f2, f3} : Finset M.E) →
          M.src e ∉ ({v0, v1, v2, v3} : Finset V) ∧ M.dst e ∉ ({v0, v1, v2, v3} : Finset V) := by
        intro e he
        have hnot_inc : ∀ (v : V), v ∈ ({v0, v1, v2, v3} : Finset V) → e ∉ M.incEdges v := by
          intro v hv hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · rw [hinc0] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> exact he (by simp)
          · rw [hinc1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> exact he (by simp)
          · rw [hinc2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> exact he (by simp)
          · rw [hinc3] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> exact he (by simp)
        exact ⟨fun h => hnot_inc (M.src e) h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩),
               fun h => hnot_inc (M.dst e) h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)⟩
      have hcv : Fintype.card {x : V // x ∉ ({v0, v1, v2, v3} : Finset V)} < Fintype.card V := by
        rw [Fintype.card_subtype, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
          have : v0 ∈ Finset.univ.filter (fun x : V => x ∉ ({v0, v1, v2, v3} : Finset V)) := h.symm ▸ Finset.mem_univ v0
          simp at this)
      have hce : Fintype.card (Option (Option {e : M.E // e ∉ ({e0, e1, e2, e3, f0, f1, f2, f3} : Finset M.E)})) ≤ Fintype.card M.E := by
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_subtype]
        have he01 : e0 ≠ e1 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hE_nd; exact hE_nd.1.1
        have hsub : (Finset.univ.filter fun e : M.E => e ∉ ({e0, e1, e2, e3, f0, f1, f2, f3} : Finset M.E)) ⊆ (Finset.univ.erase e0).erase e1 := by
          intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at he
          exact Finset.mem_erase.mpr ⟨he.2.1, Finset.mem_erase.mpr ⟨he.1, Finset.mem_univ e⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ e0), Finset.card_univ] at hle
        have h2 : 2 ≤ Fintype.card M.E := by
          have : ({e0, e1} : Finset M.E).card ≤ Fintype.card M.E := Finset.card_le_univ _
          rw [Finset.card_pair he01] at this; exact this
        omega
      -- Apply Quartet Lemma!
      rcases quartet_bridgeless M hbr v0 v1 v2 v3 w0 w1 w2 w3 hQ_nd hw_out e0 e1 e2 e3 f0 f1 f2 f3 hE_nd
          he0 he1 he2 he3 hf0 hf1 hf2 hf3 hout with hMA_br | hMB_br
      · have ⟨hdegA, hliftA⟩ := lift_quad_pair M v0 v1 v2 v3 w0 w1 w2 w3 hQ_nd hw_out
          e0 e1 e2 e3 f0 f1 f2 f3 hE_nd he0 he1 he2 he3 hf0 hf1 hf2 hf3 hout
        rcases ih _ _ (by omega)
            (by change Fintype.card {x : V // _} + Fintype.card (Option (Option {e : M.E // _})) ≤ N; omega)
            (fun x => by rw [hdegA x]; exact hdeg3le x.1) hMA_br with hflow | hpet
        · exact Or.inl (hliftA hflow)
        · exact False.elim (by have := hpet.1; omega)
      · -- Rotate (v3, v0, v1, v2) so MB IS MA of the rotated 4-cycle!
        have hQ_rot : ({v3, v0, v1, v2} : Finset V) = {v0, v1, v2, v3} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
        have hD_rot : ({e3, e0, e1, e2, f3, f0, f1, f2} : Finset M.E) = {e0, e1, e2, e3, f0, f1, f2, f3} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩
        have hQ_nd' : [v3, v0, v1, v2].Nodup := by simp [hv30, hv13.symm, hv23.symm, hv01, hv02, hv12]
        have hw_out' : ∀ w ∈ ({w3, w0, w1, w2} : Finset V), w ∉ ({v3, v0, v1, v2} : Finset V) := by
          intro w hw; rw [hQ_rot]; apply hw_out w; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> simp
        have hE_nd' : [e3, e0, e1, e2, f3, f0, f1, f2].Nodup := by
          have hp : List.Perm [e3, e0, e1, e2, f3, f0, f1, f2] [e0, e1, e2, e3, f0, f1, f2, f3] := by
            have p1 : List.Perm [e3, e0, e1, e2] [e0, e1, e2, e3] := by
              trans ([e0, e1, e2] ++ [e3])
              · exact List.perm_append_comm (l₁ := [e3]) (l₂ := [e0, e1, e2])
              · rfl
            have p2 : List.Perm [f3, f0, f1, f2] [f0, f1, f2, f3] := by
              trans ([f0, f1, f2] ++ [f3])
              · exact List.perm_append_comm (l₁ := [f3]) (l₂ := [f0, f1, f2])
              · rfl
            exact p1.append p2
          exact hp.nodup_iff.mpr hE_nd
        have hout' : ∀ e : M.E, e ∉ ({e3, e0, e1, e2, f3, f0, f1, f2} : Finset M.E) →
            M.src e ∉ ({v3, v0, v1, v2} : Finset V) ∧ M.dst e ∉ ({v3, v0, v1, v2} : Finset V) := by
          intro e he; rw [hQ_rot]; exact hout e (by rwa [← hD_rot])
        have ⟨hdegB, hliftB⟩ := lift_quad_pair M v3 v0 v1 v2 w3 w0 w1 w2 hQ_nd' hw_out'
          e3 e0 e1 e2 f3 f0 f1 f2 hE_nd' he3 he0 he1 he2 hf3 hf0 hf1 hf2 hout'
        have hMB_br' := quartet_bridgeless_rot M v0 v1 v2 v3 w0 w1 w2 w3 hw_out e0 e1 e2 e3 f0 f1 f2 f3
          hout hw_out' hout' hMB_br
        have hcv' : Fintype.card {x : V // x ∉ ({v3, v0, v1, v2} : Finset V)} < Fintype.card V := by
          have heq : Fintype.card {x : V // x ∉ ({v3, v0, v1, v2} : Finset V)} =
              Fintype.card {x : V // x ∉ ({v0, v1, v2, v3} : Finset V)} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun x => by rw [hQ_rot])
          omega
        have hce' : Fintype.card (Option (Option {e : M.E // e ∉ ({e3, e0, e1, e2, f3, f0, f1, f2} : Finset M.E)})) ≤ Fintype.card M.E := by
          have heq : Fintype.card {e : M.E // e ∉ ({e3, e0, e1, e2, f3, f0, f1, f2} : Finset M.E)} =
              Fintype.card {e : M.E // e ∉ ({e0, e1, e2, e3, f0, f1, f2, f3} : Finset M.E)} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun e => by rw [hD_rot])
          simp only [Fintype.card_option] at hce ⊢; omega
        rcases ih _ _ (by omega)
            (by change Fintype.card {x : V // _} + Fintype.card (Option (Option {e : M.E // _})) ≤ N; omega)
            (fun x => by rw [hdegB x]; exact hdeg3le x.1) hMB_br' with hflow | hpet
        · exact Or.inl (hliftB hflow)
        · exact False.elim (by have := hpet.1; omega)
    push Not at hquad
    have hno4 : ∀ a x b y : V, M.HasEdge a x → M.HasEdge x b → M.HasEdge b y → M.HasEdge y a → a = b ∨ x = y := by
      intro a x b y h1 h2 h3 h4
      by_contra h; push Not at h; exact h.2 (hquad a x b y h1 h2 h3 h4 h.1)
    have hge10 := card_ge_10_of_cubic_girth5 M hloop hsimple hreg htri hno4
    exact Or.inr ⟨by omega, hloop, hsimple, hreg, htri, hno4⟩

-- 9. Explicit 5-cycle double cover of the Petersen graph on Fin 10!
private def petEdges : List (Fin 10 × Fin 10) :=
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,6),(4,8),(5,7),(5,9),(6,9),(7,8)]

private def petAdj (i j : Fin 10) : Bool :=
  (i, j) ∈ petEdges || (j, i) ∈ petEdges

private def petCycleList : Fin 5 → List (Fin 10 × Fin 10)
  | ⟨0, _⟩ => [(0,1),(0,2),(1,4),(2,6),(4,6)]
  | ⟨1, _⟩ => [(0,2),(0,3),(1,4),(1,5),(2,7),(3,8),(4,8),(5,7)]
  | ⟨2, _⟩ => [(0,1),(0,3),(1,5),(3,9),(5,9)]
  | ⟨3, _⟩ => [(2,6),(2,7),(3,8),(3,9),(6,9),(7,8)]
  | ⟨4, _⟩ => [(4,6),(4,8),(5,7),(5,9),(6,9),(7,8)]

private def petInCycle (c : Fin 5) (i j : Fin 10) : Bool :=
  (i, j) ∈ petCycleList c || (j, i) ∈ petCycleList c

private lemma petAdj_deg : ∀ i : Fin 10, (Finset.univ.filter fun j : Fin 10 => petAdj i j = true).card = 3 := by decide
private lemma petInCycle_sub : ∀ (c : Fin 5) (i j : Fin 10), petInCycle c i j = true → petAdj i j = true := by decide
private lemma petInCycle_even : ∀ (c : Fin 5) (i : Fin 10),
    (Finset.univ.filter fun j : Fin 10 => petInCycle c i j = true).card % 2 = 0 := by decide
private lemma petInCycle_cov2 : ∀ (i j : Fin 10), petAdj i j = true →
    (Finset.univ.filter fun c : Fin 5 => petInCycle c i j = true).card = 2 := by decide
private lemma petAdj_cases : ∀ i j : Fin 10, petAdj i j = true →
    (i, j) ∈ ([((0 : Fin 10), (1 : Fin 10)), (1, 0), (0, 2), (2, 0),
      (0, 3), (3, 0), (1, 4), (4, 1), (1, 5), (5, 1), (2, 6), (6, 2),
      (2, 7), (7, 2), (3, 8), (8, 3), (3, 9), (9, 3), (4, 6), (6, 4),
      (4, 8), (8, 4), (5, 7), (7, 5), (5, 9), (9, 5), (6, 9), (9, 6),
      (7, 8), (8, 7)] : List (Fin 10 × Fin 10)) := by decide

-- Petersen decomposition lemma (same clean 10-vertex BFS structure)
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

private lemma petersen_has_5cdc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10)
    (hreg : ∀ v : V, (G.neighborFinset v).card = 3)
    (hno3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hno4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2 := by
  have hreg' : ∀ v : V, G.degree v = 3 := fun v => by rw [← card_neighborFinset_eq_degree]; exact hreg v
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hneV
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, heq0⟩ := Finset.card_eq_three.mp (hreg v0)
  have hv_a1 : G.Adj v0 a1 := (G.mem_neighborFinset v0 a1).mp (by rw [heq0]; simp)
  have hv_a2 : G.Adj v0 a2 := (G.mem_neighborFinset v0 a2).mp (by rw [heq0]; simp)
  have hv_a3 : G.Adj v0 a3 := (G.mem_neighborFinset v0 a3).mp (by rw [heq0]; simp)
  have hcard1 : ((G.neighborFinset a1).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a1 v0).mpr hv_a1.symm), hreg a1]
  have hcard2 : ((G.neighborFinset a2).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a2 v0).mpr hv_a2.symm), hreg a2]
  have hcard3 : ((G.neighborFinset a3).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a3 v0).mpr hv_a3.symm), hreg a3]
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
  have hb11_nbr := has_neighbors_in_other_layers G hreg' hno4 hno3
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
  have hb12_nbr := has_neighbors_in_other_layers G hreg' hno4 hno3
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
  have hx_nbr := has_neighbors_in_other_layers G hreg' hno4 hno3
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
  have hx'_nbr := has_neighbors_in_other_layers G hreg' hno4 hno3
    hv_a2 hv_a1 hv_a3 ha2_x' ha2_x ha1_b11 ha1_b12 ha3_y ha3_y'
    ha12.symm ha23 hx'_v0 (ne_ab_diff hv_a2 hv_a1 ha2_x').symm (ne_ab_diff hv_a2 hv_a3 ha2_x').symm
    hb1 hyy' hcov_x'
  have hx'_y : G.Adj x' y := by
    rcases hx'_nbr.2 with h | h
    · exact h
    · exact False.elim (hno3 b12 x' y' hb12_x' h hb12_y'.symm)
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
  have hadj_iff : ∀ i j : Fin 10, G.Adj (eV i) (eV j) ↔ petAdj i j = true := by
    have hbk : ∀ i j : Fin 10, petAdj i j = true → G.Adj (eV i) (eV j) := by
      intro i j hij
      have hmem := petAdj_cases i j hij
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
    intro i j
    constructor
    · intro hadj
      let S1 : Finset (Fin 10) := Finset.univ.filter fun k => petAdj i k = true
      let S2 : Finset (Fin 10) := Finset.univ.filter fun k => G.Adj (eV i) (eV k)
      have hsub : S1 ⊆ S2 := fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk i k (Finset.mem_filter.mp hk).2⟩
      have hS2_card : S2.card = 3 := by
        rw [← hreg (eV i)]
        refine Finset.card_bij (fun k _ => eV k) ?_ ?_ ?_
        · intro k hk; exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; exact eV.injective h
        · intro w hw; exact ⟨eV.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (G.mem_neighborFinset _ _).mp hw⟩, eV.apply_symm_apply w⟩
      have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (by rw [hS2_card, petAdj_deg i])
      have hj2 : j ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      rw [← heq] at hj2
      exact (Finset.mem_filter.mp hj2).2
    · exact hbk i j
  -- Define the 5 binary cycles on Sym2 V by mapping petCycleList through eV!
  let C : Fin 5 → Finset (Sym2 V) := fun c =>
    ((petCycleList c).map fun p => s(eV p.1, eV p.2)).toFinset
  have hmem_C : ∀ (c : Fin 5) (i j : Fin 10), s(eV i, eV j) ∈ C c ↔ petInCycle c i j = true := by
    intro c i j
    simp only [C, List.mem_toFinset, List.mem_map, Prod.exists, petInCycle, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, hab, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [← eV.injective h1, ← eV.injective h2]; exact hab
      · right; rw [← eV.injective h1, ← eV.injective h2]; exact hab
    · rintro (h | h)
      · exact ⟨i, j, h, rfl⟩
      · exact ⟨j, i, h, Sym2.eq_swap⟩
  refine ⟨C, ?_, ?_⟩
  · intro c
    constructor
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have h1 : s(eV (eV.symm u), eV (eV.symm v)) ∈ C c := by simpa using he
        have h2 := (hmem_C c (eV.symm u) (eV.symm v)).mp h1
        have h3 := (hadj_iff (eV.symm u) (eV.symm v)).mpr (petInCycle_sub c _ _ h2)
        simpa using h3
    · intro v
      let i := eV.symm v
      have hcard_eq : (Finset.univ.filter fun w : V => s(v, w) ∈ C c).card =
          (Finset.univ.filter fun j : Fin 10 => petInCycle c i j = true).card := by
        refine Finset.card_bij (fun w _ => eV.symm w) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have h1 : s(eV i, eV (eV.symm w)) ∈ C c := by simpa [i] using hw
          exact (hmem_C c i (eV.symm w)).mp h1
        · intro w1 _ w2 _ h; exact eV.symm.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨eV j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eV.symm_apply_apply j⟩
          have h1 := (hmem_C c i j).mpr hj
          simpa [i] using h1
      rw [hcard_eq, Nat.even_iff]
      exact petInCycle_even c i
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      let i := eV.symm u; let j := eV.symm v
      have hadj : petAdj i j = true := (hadj_iff i j).mp (by simpa [i, j] using he)
      have hfilt : (Finset.univ.filter fun c : Fin 5 => s(u, v) ∈ C c) =
          (Finset.univ.filter fun c : Fin 5 => petInCycle c i j = true) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : s(u, v) = s(eV i, eV j) := by simp [i, j]
        rw [this]; exact hmem_C c i j
      rw [hfilt]
      exact petInCycle_cov2 i j hadj

end OMA.P_CycleCover_Le10

theorem OMA.solution : OMA.R_opg_m_n_cycle_covers_R2_H1_R1.H1 := by
  intro V _ _ G hcard10 _hcard4 hbr _hdeg1 hdeg3 _hodd hno2
  classical
  -- Build MGraph M from G
  let E := {e : Sym2 V // e ∈ G.edgeSet}
  let src : E → V := fun e => (Quot.out e.1).1
  let dst : E → V := fun e => (Quot.out e.1).2
  have hend : ∀ e : E, s(src e, dst e) = e.1 := fun e => by
    dsimp only [src, dst]; exact Quot.out_eq e.1
  have hadj_e : ∀ e : E, G.Adj (src e) (dst e) := fun e => by
    have hm := e.2; rw [← hend e] at hm; exact hm
  let M : OMA.P_CycleCover_Le10.MGraph V := ⟨E, src, dst⟩
  have hM_nl : ∀ e : M.E, M.src e ≠ M.dst e := fun e => G.ne_of_adj (hadj_e e)
  have hM_br : M.Bridgeless := by
    intro e
    have hnb : ¬ G.IsBridge e.1 := hbr e.1 e.2
    rw [← hend e, SimpleGraph.isBridge_iff] at hnb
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
  -- Relate M.deg v to (G.neighborSet v).ncard (which equals (G.neighborFinset v).card)
  have hdeg_M : ∀ v : V, M.deg v = (G.neighborFinset v).card := by
    intro v
    rw [M.deg_eq_incEdges_card hM_nl v]
    refine Finset.card_bij (fun e _ => if src e = v then dst e else src e) ?_ ?_ ?_
    · intro e he
      simp only [OMA.P_CycleCover_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      dsimp only [M] at he
      rw [G.mem_neighborFinset]
      split_ifs with hs
      · rw [← hs]; exact hadj_e e
      · rcases he with h1 | hd
        · exact absurd h1 hs
        · rw [← hd]; exact (hadj_e e).symm
    · intro e1 he1 e2 he2 h
      simp only [OMA.P_CycleCover_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      dsimp only [M] at he1 he2
      apply Subtype.ext; rw [← hend e1, ← hend e2]
      split_ifs at h with h1 h2 h2
      · rw [h1, h2, h]
      · rcases he2 with a | b
        · exact absurd a h2
        · rw [h1, b, h, Sym2.eq_swap]
      · rcases he1 with a | b
        · exact absurd a h1
        · rw [b, h2, h, Sym2.eq_swap]
      · rcases he1 with a1 | b1 <;> rcases he2 with a2 | b2
        · exact absurd a1 h1
        · exact absurd a1 h1
        · exact absurd a2 h2
        · rw [b1, b2, h]
    · intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hne : v ≠ w := G.ne_of_adj hadj
      let e : E := ⟨s(v, w), hadj⟩
      refine ⟨e, ?_, ?_⟩
      · simp only [OMA.P_CycleCover_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [M]
        rcases Sym2.eq_iff.mp (hend e) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
      · rcases Sym2.eq_iff.mp (hend e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, h2]
        · rw [if_neg (fun h => hne (h.symm.trans h1)), h1]
  have hM_deg3 : ∀ v : V, M.deg v ≤ 3 := by
    intro v
    rw [hdeg_M v]
    have hnc : (G.neighborFinset v).card = (G.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
    rw [hnc]; exact hdeg3 v
  -- Apply master induction!
  rcases OMA.P_CycleCover_Le10.mgraph_subcubic_z4flow_or_petersen
      (Fintype.card V + Fintype.card M.E) V M hcard10 le_rfl hM_deg3 hM_br with hflow | hpet
  · -- Contradict hno2 using the ZMod 2 × ZMod 2 flow!
    exfalso
    obtain ⟨φ, hnz, hbal⟩ := hflow
    let A : Finset (Sym2 V) := (Finset.univ.filter fun e : E => (φ e).1 = 1).image Subtype.val
    let B : Finset (Sym2 V) := (Finset.univ.filter fun e : E => (φ e).2 = 1).image Subtype.val
    have hbin : ∀ (coord : ZMod 2 × ZMod 2 → ZMod 2)
        (hcoord_bal : ∀ v : V, (∑ e : E, if src e = v then coord (φ e) else 0) +
          (∑ e : E, if dst e = v then coord (φ e) else 0) = 0),
        IsBinaryCycle G ((Finset.univ.filter fun e : E => coord (φ e) = 1).image Subtype.val) := by
      intro coord hcoord_bal
      constructor
      · intro e he
        obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
        exact e'.2
      · intro v
        let S := (Finset.univ.filter fun e : E => coord (φ e) = 1).image Subtype.val
        have hcard_eq : (Finset.univ.filter fun w : V => s(v, w) ∈ S).card =
            (M.incEdges v |>.filter fun e : E => coord (φ e) = 1).card := by
          refine Finset.card_bij (fun w hw => ⟨s(v, w), ?_⟩) ?_ ?_ ?_
          · have hmem : s(v, w) ∈ S := (Finset.mem_filter.mp hw).2
            obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hmem
            rw [← he']; exact e'.2
          · intro w hw
            have hmem : s(v, w) ∈ S := (Finset.mem_filter.mp hw).2
            obtain ⟨e', he', he'_eq⟩ := Finset.mem_image.mp hmem
            have he_val : (⟨s(v, w), by rw [← he'_eq]; exact e'.2⟩ : E) = e' := Subtype.ext he'_eq.symm
            rw [he_val]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              OMA.P_CycleCover_Le10.MGraph.incEdges] at he' ⊢
            refine ⟨?_, he'⟩
            dsimp only [M]
            have hdir := Sym2.eq_iff.mp ((hend e').trans he'_eq)
            rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
          · intro w1 hw1 w2 hw2 h
            have heq : s(v, w1) = s(v, w2) := congrArg Subtype.val h
            have hadj2 : G.Adj v w2 := by
              have hmem : s(v, w2) ∈ S := (Finset.mem_filter.mp hw2).2
              obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hmem
              have := e'.2; rw [he'] at this; exact this
            have hne2 : v ≠ w2 := G.ne_of_adj hadj2
            rcases Sym2.eq_iff.mp heq with ⟨_, b⟩ | ⟨a, _⟩
            · exact b
            · exact absurd a hne2
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              OMA.P_CycleCover_Le10.MGraph.incEdges] at he
            dsimp only [M] at he
            rcases he.1 with hs | hd
            · refine ⟨dst e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩,
                  by rw [← hs, hend e]⟩⟩, Subtype.ext (show s(v, dst e) = e.1 by rw [← hs, hend e])⟩
            · refine ⟨src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩,
                  by rw [← hd, Sym2.eq_swap, hend e]⟩⟩, Subtype.ext (show s(v, src e) = e.1 by rw [← hd, Sym2.eq_swap, hend e])⟩
        -- Show cardinality is 0 mod 2 via hcoord_bal v!
        have hmod2 : (((M.incEdges v |>.filter fun e : E => coord (φ e) = 1).card : ℕ) : ZMod 2) = 0 := by
          have h1 : (((M.incEdges v |>.filter fun e : E => coord (φ e) = 1).card : ℕ) : ZMod 2) =
              ∑ e ∈ M.incEdges v, coord (φ e) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            have hz : coord (φ e) = 0 ∨ coord (φ e) = 1 := by
              generalize coord (φ e) = x; revert x; decide
            rcases hz with h | h <;> simp [h]
          have h2 : (∑ e ∈ M.incEdges v, coord (φ e)) =
              (∑ e : E, if src e = v then coord (φ e) else 0) +
              (∑ e : E, if dst e = v then coord (φ e) else 0) := by
            rw [← Finset.sum_add_distrib]
            have hsub : (∑ e : E, ((if src e = v then coord (φ e) else 0) + (if dst e = v then coord (φ e) else 0))) =
                ∑ e ∈ M.incEdges v, ((if src e = v then coord (φ e) else 0) + (if dst e = v then coord (φ e) else 0)) := by
              symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro e _ hnot
              simp only [OMA.P_CycleCover_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
              dsimp only [M] at hnot
              simp [hnot.1, hnot.2]
            rw [hsub]
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [OMA.P_CycleCover_Le10.MGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
            dsimp only [M] at he
            rcases he with hs | hd
            · rw [if_pos hs, if_neg (fun hd => hM_nl e (hs.trans hd.symm)), add_zero]
            · rw [if_neg (fun hs => hM_nl e (hs.trans hd.symm)), if_pos hd, zero_add]
          rw [h1, h2, hcoord_bal v]
        rw [hcard_eq, even_iff_two_dvd]
        exact (ZMod.natCast_eq_zero_iff _ 2).mp hmod2
    apply hno2
    refine ⟨A, B, hbin Prod.fst (fun v => by
        have h := congrArg Prod.fst (hbal v)
        simpa only [OMA.P_CycleCover_Le10.MGraph.netFlow4, M, Prod.fst_add, Prod.fst_sum, Prod.fst_zero, apply_ite Prod.fst] using h),
      hbin Prod.snd (fun v => by
        have h := congrArg Prod.snd (hbal v)
        simpa only [OMA.P_CycleCover_Le10.MGraph.netFlow4, M, Prod.snd_add, Prod.snd_sum, Prod.snd_zero, apply_ite Prod.snd] using h),
      ?_⟩
    intro e he
    let e' : E := ⟨e, he⟩
    have hnz' : φ e' ≠ (0, 0) := hnz e'
    have hor : (φ e').1 = 1 ∨ (φ e').2 = 1 := by
      generalize φ e' = p at hnz' ⊢
      revert p hnz'; decide
    rcases hor with h1 | h2
    · left; exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    · right; exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  · -- Otherwise G is the Petersen graph → apply explicit 5-CDC!
    obtain ⟨h10, _, _, hregM, hno3M, hno4M⟩ := hpet
    have hAdj_iff : ∀ u v : V, G.Adj u v ↔ M.HasEdge u v := by
      intro u v
      constructor
      · intro h
        refine ⟨⟨s(u, v), h⟩, Sym2.eq_iff.mp (hend ⟨s(u, v), h⟩)⟩
      · rintro ⟨e, hdir⟩
        have ha := hadj_e e
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ha
        · exact ha.symm
    exact OMA.P_CycleCover_Le10.petersen_has_5cdc G h10
      (fun v => by rw [← hdeg_M v]; exact hregM v)
      (fun a b c h1 h2 h3 => hno3M a b c ((hAdj_iff a b).mp h1) ((hAdj_iff b c).mp h2) ((hAdj_iff c a).mp h3))
      (fun a x b y h1 h2 h3 h4 => hno4M a x b y ((hAdj_iff a x).mp h1) ((hAdj_iff x b).mp h2) ((hAdj_iff b y).mp h3) ((hAdj_iff y a).mp h4))
