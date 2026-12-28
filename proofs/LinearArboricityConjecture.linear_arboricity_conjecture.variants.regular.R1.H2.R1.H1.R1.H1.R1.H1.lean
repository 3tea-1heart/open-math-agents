import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://sas.uwaterloo.ca/~rwoldfor/papers/pairwise/paper.pdf
/-!
Use Walecki's path decomposition in the complete graph cases.
In the other two cases the complement is 2-regular. Enumerate its
components one cycle at a time, giving each cycle consecutive labels.
For every possible ordered list of lengths the kernel checks a position
table for a decomposition of the graph with those cycles removed.
Only pairs of consecutive positions within a row can carry an edge.
A gap in a row separates two paths. Each remaining edge is a bridge
because it crosses its own rank cut alone.
-/

section
open SimpleGraph Finset
open scoped Classical

namespace RingBlocks
variable {V : Type} {H : SimpleGraph V}

/-- Directed successor in a list of consecutive, disjoint cycles. -/
def succEdge : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | k::t, i, j =>
      if i < k then (j < k) && ((i+1 == j) || (i+1 == k && j == 0))
      else if j < k then false else succEdge t (i-k) (j-k)

theorem pick_cycle [Fintype V] (H : SimpleGraph V)
    (all : ∀ v, (H.neighborSet v).ncard = 2) (v : V) :
    ∃ p : H.Walk v v, p.IsCycle ∧
      ∀ w, H.connectedComponentMk w = H.connectedComponentMk v ↔
        ∃ i < p.length, p.getVert i = w := by
  have circ : H.IsCycles := fun {w} _ => all w
  have ne := Set.nonempty_of_ncard_ne_zero (by rw [all]; decide : (H.neighborSet v).ncard ≠ 0)
  let c := H.connectedComponentMk v
  obtain ⟨p,hp,eq⟩ := circ.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (show v ∈ c.supp from rfl) ne
  refine ⟨p,hp,fun w => ?_⟩
  rw [← c.mem_supp_iff, ← eq, p.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨i,hi,le⟩
    rcases le.eq_or_lt with rfl|lt
    · rw [p.getVert_length] at hi
      have := hp.three_le_length
      exact ⟨0,by omega,by simpa using hi⟩
    · exact ⟨i,lt,hi⟩
  · rintro ⟨i,lt,hi⟩
    exact ⟨i,hi,lt.le⟩

theorem order_rings [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (all : ∀ v, (H.neighborSet v).ncard = 2) (s : Finset V)
    (closed : ∀ x ∈ s, ∀ y, H.connectedComponentMk y = H.connectedComponentMk x → y ∈ s) :
    ∃ (t : List ℕ) (f : ℕ → V), t.sum = #s ∧ (∀ d ∈ t, 3 ≤ d) ∧
      (∀ v ∈ s, ∃ i < #s, f i = v) ∧
      ∀ i j, succEdge t i j = true → H.Adj (f i) (f j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨v,hv⟩ := ne
      obtain ⟨p,hp,hc⟩ := pick_cycle H all v
      let C := (range p.length).image p.getVert
      have mem (x) : x ∈ C ↔ H.connectedComponentMk x = H.connectedComponentMk v := by
        rw [hc]
        simp only [C, mem_image, mem_range]
      have sub : C ⊆ s := fun x h => closed v hv x ((mem x).mp h)
      have cm : v ∈ C := (mem v).mpr rfl
      have cardC : #C = p.length := by
        unfold C
        rw [card_image_of_injOn, card_range]
        apply hp.getVert_injOn'.mono
        intro i hi
        change i ≤ p.length - 1
        have lt := mem_range.mp hi
        omega
      have lt : s \ C ⊂ s := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hv)).2 cm⟩
      have cl : ∀ x ∈ s \ C, ∀ y, H.connectedComponentMk y = H.connectedComponentMk x →
          y ∈ s \ C := by
        intro x hx y he
        obtain ⟨m,n⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨closed x m y he,fun h => n ((mem x).mpr (he.symm.trans ((mem y).mp h)))⟩
      obtain ⟨t,f,ct,ge,sur,step⟩ := ih _ lt cl
      have add : p.length + #(s \ C) = #s := by
        rw [← cardC,card_sdiff_of_subset sub]
        exact Nat.add_sub_of_le (card_le_card sub)
      let g := fun i => if i < p.length then p.getVert i else f (i-p.length)
      refine ⟨p.length::t,g,?_,?_,?_,?_⟩
      · rw [List.sum_cons,ct,add]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|h
        · exact hp.three_le_length
        · exact ge d h
      · intro x hx
        by_cases h : x ∈ C
        · obtain ⟨i,hi,eq⟩ := (hc _).mp ((mem _).mp h)
          exact ⟨i,by omega,by simp [g,hi,eq]⟩
        · obtain ⟨i,hi,eq⟩ := sur x (mem_sdiff.mpr ⟨hx,h⟩)
          exact ⟨p.length+i,by omega,by simp [g,eq]⟩
      · intro i j h
        rw [succEdge] at h
        by_cases hi : i < p.length
        · rw [if_pos hi] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
          unfold g
          rw [if_pos hi, if_pos h.1]
          rcases h.2 with rfl|⟨a,rfl⟩
          · exact p.adj_getVert_succ hi
          · have e := p.adj_getVert_succ hi
            rw [a, p.getVert_length] at e
            simpa using e
        · rw [if_neg hi] at h
          by_cases hj : j < p.length
          · simp [hj] at h
          · rw [if_neg hj] at h
            unfold g
            rw [if_neg hi,if_neg hj]
            exact step _ _ h
    · rw [not_nonempty_iff_eq_empty.mp ne]
      refine ⟨[], fun _ => Classical.arbitrary V, rfl, ?_, ?_, ?_⟩ <;> simp [succEdge]

theorem number_rings [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (all : ∀ v, (H.neighborSet v).ncard = 2) {n : ℕ} (hn : Fintype.card V = n) :
    ∃ (t : List ℕ) (e : V → Fin n), t.sum = n ∧ (∀ d ∈ t, 3 ≤ d) ∧
      Function.Injective e ∧ ∀ u v, succEdge t (e u).val (e v).val = true → H.Adj u v := by
  obtain ⟨t,f,ct,ge,sur,step⟩ := order_rings H all univ (by simp)
  have inv (v : V) : ∃ i : Fin n, f i.val = v := by
    obtain ⟨i,lt,eq⟩ := sur v (mem_univ _)
    rw [card_univ,hn] at lt
    exact ⟨⟨i,lt⟩,eq⟩
  choose e he using inv
  refine ⟨t,e,by simpa [hn] using ct,ge,?_,?_⟩
  · intro x y h
    exact (he x).symm.trans (by rw [h,he])
  · intro x y h
    simpa only [he] using step _ _ h

end RingBlocks

end

open SimpleGraph LinearArboricityConjecture

namespace PathRanks

variable {V : Type}

def Next (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

local instance (a b : ℕ) : Decidable (Next a b) := by unfold Next; infer_instance

theorem linear (G : SimpleGraph V) (f : V → ℕ) (inj : Function.Injective f)
    (step : ∀ x y, G.Adj x y → Next (f x) (f y)) : IsLinearForest G := by
  have bridge (x y : V) (e : f x + 1 = f y) : G.IsBridge s(x, y) := by
    apply isBridge_iff.mpr
    rintro ⟨p⟩
    have cut {a b : V} (p : (G.deleteEdges {s(x,y)}).Walk a b) : f a ≤ f x → f b ≤ f x := by
      induction p with
      | nil => exact id
      | @cons a b c h q ih =>
        intro ha
        apply ih
        obtain ⟨hadj,havoid⟩ := deleteEdges_adj.mp h
        have hstep := step _ _ hadj
        unfold Next at hstep
        by_contra! bad
        have ha' : a = x := inj (by omega)
        have hb' : b = y := inj (by omega)
        apply havoid
        rw [ha',hb']
        exact Set.mem_singleton _
    have := cut p (le_refl _)
    omega
  constructor
  · rw [isAcyclic_iff_forall_isBridge]
    rintro ⟨x,y⟩ he
    rcases step x y ((G.mem_edgeSet).mp he) with h|h
    · exact bridge _ _ h
    · change G.IsBridge s(x,y)
      rw [Sym2.eq_swap]
      exact bridge _ _ h
  · intro v
    have h : (G.neighborSet v).ncard ≤ ({f v - 1, f v + 1} : Set ℕ).ncard := by
      apply Set.ncard_le_ncard_of_injOn f _ (inj.injOn)
      intro x hx
      have h := step v x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      unfold Next at h
      omega
    apply h.trans
    exact (Set.ncard_insert_le (f v - 1) ({f v + 1} : Set ℕ)).trans (by simp)

theorem arrange {n k : ℕ} (G : SimpleGraph V) (f : V → Fin n) (finj : Function.Injective f)
    (pos : Fin k → Fin n → ℕ)
    (hinj : ∀ i x y, pos i x = pos i y → x = y)
    (covers : ∀ u v, G.Adj u v → ∃ i, Next (pos i (f u)) (pos i (f v)) ∧
      ∀ j, Next (pos j (f u)) (pos j (f v)) → j = i) :
    HasLinearForestDecomposition G k := by
  let D : Fin k → SimpleGraph V := fun i => {
    Adj u v := G.Adj u v ∧ Next (pos i (f u)) (pos i (f v))
    symm := ⟨fun _ _ h => ⟨h.1.symm,(show _ ∨ _ from h.2).elim (fun e => Or.inr e) (fun e => Or.inl e)⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨D, fun i => ⟨linear (D i) (fun u => pos i (f u)) ?_ (fun _ _ h => h.2),
    fun _ _ h => h.1⟩, fun u v => ?_⟩
  · exact fun {_ _} h => finj (hinj i _ _ h)
  · constructor
    · intro e
      obtain ⟨i,h,unique⟩ := covers u v e
      exact ⟨i,⟨e,h⟩,fun j hj => unique _ hj.2⟩
    · rintro ⟨i,h,_⟩
      exact h.1

theorem full6 [Fintype V] (G : SimpleGraph V) (le : Fintype.card V ≤ 6) :
    HasLinearForestDecomposition G 3 := by
  let r : Fin 3 → Fin 6 → ℕ := ![
    ![0,2,4,5,3,1],
    ![1,0,2,4,5,3],
    ![3,1,0,2,4,5]]
  have he : Fintype.card V ≤ Fintype.card (Fin 6) := by simpa using le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have hi : ∀ i x y, r i x = r i y → x = y := by decide +kernel
  have cover : ∀ x y, x ≠ y → ∃ i, Next (r i x) (r i y) ∧
      ∀ j, Next (r j x) (r j y) → j = i := by decide +kernel
  exact arrange G e e.injective r hi (fun x y h => cover _ _ (e.injective.ne h.ne))

theorem full8 [Fintype V] (G : SimpleGraph V) (le : Fintype.card V ≤ 8) :
    HasLinearForestDecomposition G 4 := by
  let r : Fin 4 → Fin 8 → ℕ := ![
    ![0,2,4,6,7,5,3,1],
    ![1,0,2,4,6,7,5,3],
    ![3,1,0,2,4,6,7,5],
    ![5,3,1,0,2,4,6,7]]
  have he : Fintype.card V ≤ Fintype.card (Fin 8) := by simpa using le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have hi : ∀ i x y, r i x = r i y → x = y := by decide +kernel
  have cover : ∀ x y, x ≠ y → ∃ i, Next (r i x) (r i y) ∧
      ∀ j, Next (r j x) (r j y) → j = i := by decide +kernel
  exact arrange G e e.injective r hi (fun x y h => cover _ _ (e.injective.ne h.ne))

theorem full10 [Fintype V] (G : SimpleGraph V) (le : Fintype.card V ≤ 10) :
    HasLinearForestDecomposition G 5 := by
  let r : Fin 5 → Fin 10 → ℕ := ![
    ![0,2,4,6,8,9,7,5,3,1],
    ![1,0,2,4,6,8,9,7,5,3],
    ![3,1,0,2,4,6,8,9,7,5],
    ![5,3,1,0,2,4,6,8,9,7],
    ![7,5,3,1,0,2,4,6,8,9]]
  have he : Fintype.card V ≤ Fintype.card (Fin 10) := by simpa using le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have hi : ∀ i x y, r i x = r i y → x = y := by decide +kernel
  have cover : ∀ x y, x ≠ y → ∃ i, Next (r i x) (r i y) ∧
      ∀ j, Next (r j x) (r j y) → j = i := by decide +kernel
  exact arrange G e e.injective r hi (fun x y h => cover _ _ (e.injective.ne h.ne))

/-- Every unordered pair outside the specified cycles has a unique colour. -/
def Template (n k : ℕ) (t : List ℕ) : Prop :=
  ∃ r : Fin k → Fin n → ℕ,
    (∀ i x y, r i x = r i y → x = y) ∧
    ∀ x y, x ≠ y → RingBlocks.succEdge t x.val y.val = false →
      RingBlocks.succEdge t y.val x.val = false →
      ∃ i, Next (r i x) (r i y) ∧ ∀ j, Next (r j x) (r j y) → j = i

theorem apply_table [Fintype V] [Nonempty V] (G : SimpleGraph V) (n k : ℕ)
    (hn : Fintype.card V = n) (reg : ∀ x, (Gᶜ.neighborSet x).ncard = 2)
    (all : ∀ t : List ℕ, t.sum = n → (∀ d ∈ t, 3 ≤ d) → Template n k t) :
    HasLinearForestDecomposition G k := by
  obtain ⟨t,e,sum,ge,inj,adj⟩ := RingBlocks.number_rings Gᶜ reg hn
  obtain ⟨r,hi,cover⟩ := all t sum ge
  apply arrange G e inj r hi
  intro u v h
  apply cover _ _ (inj.ne h.ne)
  · exact Bool.eq_false_iff.mpr (fun a => (adj u v a).2 h)
  · exact Bool.eq_false_iff.mpr (fun a => (adj v u a).2 h.symm)

theorem tab8 : Template 8 3 [8] := by
  refine ⟨![
    ![0,4,1,5,2,6,3,7],
    ![5,0,3,6,1,4,7,2],
    ![2,7,0,5,3,8,1,6]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab3_5 : Template 8 3 [3,5] := by
  refine ⟨![
    ![0,3,5,1,6,2,4,7],
    ![5,0,2,1,6,3,7,4],
    ![7,2,0,5,3,8,6,1]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab4_4 : Template 8 3 [4,4] := by
  refine ⟨![
    ![0,4,1,5,2,6,3,7],
    ![4,0,6,2,1,7,3,5],
    ![7,5,0,3,8,6,1,4]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab5_3 : Template 8 3 [5,3] := by
  refine ⟨![
    ![0,5,1,3,6,2,4,7],
    ![3,0,6,1,5,4,7,2],
    ![6,2,0,5,8,3,7,1]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tables8 (t : List ℕ) (sum : t.sum = 8) (ge : ∀ d ∈ t, 3 ≤ d) :
    Template 8 3 t := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,s⟩⟩⟩⟩ <;>
    simp only [List.sum_cons, List.sum_nil, List.forall_mem_cons] at sum ge
  · omega
  · have h : a = 8 := by omega
    rcases h with rfl
    exact tab8
  · have h :
        (a = 3 ∧ b = 5) ∨
        (a = 4 ∧ b = 4) ∨
        (a = 5 ∧ b = 3) := by omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact tab3_5
    · exact tab4_4
    · exact tab5_3
  · omega
  · omega

theorem tab10 : Template 10 4 [10] := by
  refine ⟨![
    ![0,5,1,6,2,7,3,8,4,9],
    ![3,0,7,4,1,8,5,2,9,6],
    ![2,7,0,5,3,9,1,6,4,8],
    ![7,5,9,0,2,6,4,10,8,1]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab3_3_4 : Template 10 4 [3,3,4] := by
  refine ⟨![
    ![0,4,6,1,5,7,2,8,3,9],
    ![7,0,3,1,5,9,4,2,6,8],
    ![5,8,0,1,6,3,4,9,2,7],
    ![7,9,2,0,5,8,10,6,3,1]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab3_4_3 : Template 10 4 [3,4,3] := by
  refine ⟨![
    ![0,4,6,1,7,2,8,3,5,9],
    ![7,0,2,1,5,3,8,6,9,4],
    ![7,5,0,3,6,9,1,2,8,4],
    ![7,5,9,0,2,6,4,10,1,8]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab3_7 : Template 10 4 [3,7] := by
  refine ⟨![
    ![0,4,6,1,7,2,8,3,5,9],
    ![6,0,3,1,7,4,2,9,5,8],
    ![8,6,0,1,3,9,5,2,4,7],
    ![9,4,7,0,3,5,10,8,1,6]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab4_3_3 : Template 10 4 [4,3,3] := by
  refine ⟨![
    ![0,6,1,7,2,4,8,3,5,9],
    ![5,0,7,2,1,3,8,6,9,4],
    ![2,7,0,5,3,1,8,9,4,6],
    ![9,2,7,0,5,3,10,1,8,6]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab4_6 : Template 10 4 [4,6] := by
  refine ⟨![
    ![0,5,1,6,2,7,3,8,4,9],
    ![5,0,7,3,1,9,4,2,6,8],
    ![8,2,0,6,5,3,1,9,4,7],
    ![4,8,6,0,3,5,10,7,1,9]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab5_5 : Template 10 4 [5,5] := by
  refine ⟨![
    ![0,6,1,4,7,2,8,3,5,9],
    ![3,0,6,1,7,2,4,9,5,8],
    ![4,6,0,2,8,7,1,5,9,3],
    ![1,9,7,0,5,3,10,6,2,8]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab6_4 : Template 10 4 [6,4] := by
  refine ⟨![
    ![0,5,1,6,2,7,3,8,4,9],
    ![3,0,6,4,1,8,5,2,9,7],
    ![7,3,0,5,9,1,2,4,6,8],
    ![6,2,9,0,7,3,5,10,8,1]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tab7_3 : Template 10 4 [7,3] := by
  refine ⟨![
    ![0,6,1,7,2,4,8,3,5,9],
    ![6,0,4,7,1,9,2,3,5,8],
    ![7,5,0,3,9,4,1,6,2,8],
    ![8,4,6,0,9,7,3,1,10,5]], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem tables10 (t : List ℕ) (sum : t.sum = 10) (ge : ∀ d ∈ t, 3 ≤ d) :
    Template 10 4 t := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,s⟩⟩⟩⟩ <;>
    simp only [List.sum_cons, List.sum_nil, List.forall_mem_cons] at sum ge
  · omega
  · have h : a = 10 := by omega
    rcases h with rfl
    exact tab10
  · have h :
        (a = 3 ∧ b = 7) ∨
        (a = 4 ∧ b = 6) ∨
        (a = 5 ∧ b = 5) ∨
        (a = 6 ∧ b = 4) ∨
        (a = 7 ∧ b = 3) := by omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact tab3_7
    · exact tab4_6
    · exact tab5_5
    · exact tab6_4
    · exact tab7_3
  · have h :
        (a = 3 ∧ b = 3 ∧ c = 4) ∨
        (a = 3 ∧ b = 4 ∧ c = 3) ∨
        (a = 4 ∧ b = 3 ∧ c = 3) := by omega
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact tab3_3_4
    · exact tab3_4_3
    · exact tab4_3_3
  · omega

theorem denseOdd [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (small : Fintype.card V ≤ 10) (hk : 2 ≤ k)
    (reg : ∀ v, (G.neighborSet v).ncard = 2 * k + 1)
    (lo : Fintype.card V + 7 < 8 * k) : HasLinearForestDecomposition G (k+1) := by
  classical
  have deg (v : V) : G.degree v = 2 * k + 1 := by
    have h := reg v
    rw [Set.ncard_eq_toFinset_card'] at h
    change (G.neighborFinset v).card = 2 * k + 1 at h
    rwa [G.card_neighborFinset_eq_degree] at h
  have ds := G.sum_degrees_eq_twice_card_edges
  simp only [deg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at ds
  rw [mul_add, mul_one, ← mul_assoc, mul_comm (Fintype.card V) 2, mul_assoc] at ds
  have bound := degree_lt_card_verts (G := G) (Classical.arbitrary V)
  rw [deg] at bound
  have two (h : Fintype.card V = 2 * k + 4) (v) : (Gᶜ.neighborSet v).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card']
    change (Gᶜ.neighborFinset v).card = 2
    rw [card_neighborFinset_eq_degree, degree_compl, deg]
    omega
  have cases : (k = 2 ∧ Fintype.card V = 6) ∨ (k = 2 ∧ Fintype.card V = 8) ∨
      (k = 3 ∧ Fintype.card V = 8) ∨ (k = 3 ∧ Fintype.card V = 10) ∨
      (k = 4 ∧ Fintype.card V = 10) := by omega
  rcases cases with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact full6 G h.le
  · exact apply_table G 8 3 h (two h) tables8
  · exact full8 G h.le
  · exact apply_table G 10 4 h (two h) tables10
  · exact full10 G h.le

end PathRanks

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V fin ne G dec k n hk degree dense
  exact PathRanks.denseOdd G k n hk degree dense
