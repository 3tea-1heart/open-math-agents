import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1

-- Reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R4.H1.R1.H2.R1 of step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R4.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1_H2_R1


open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

/-
Charge a backward arc v → u to two kinds of gaps in its interval.
For u < z < v the gap (u,z) can be used when z → v, and (z,v)
when u → z. In either case a forward arc across the gap would close
a directed triangle. A single gap may be used more than once.
In particular, we do not require an assignment of disjoint pairs.
The overlap test can be made after dropping redundant witnesses.

Write b for the number of backward arcs, d for the number of uses of
each gap and I for the total uses. The local question asks for two
witnesses per arc, so I = 2b + A with A the total surplus. The global
question concerns only intersections from distinct arcs. Their ordered
sum C counts d(d-1) at each gap. If 2b C ≤ A I, the second moment I+C
and Cauchy give at least 2b different gaps.
-/

private theorem incidence {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (M : Finset β) (W : α → Finset β)
    (hW : ∀ e ∈ E, W e ⊆ M) :
    (∑ e ∈ E, (W e).card) ^ 2 ≤
      M.card * (∑ e ∈ E, ∑ f ∈ E, (W e ∩ W f).card) := by
  let t (e : α) (p : β) : ℕ := if p ∈ W e then 1 else 0
  let d (p : β) := ∑ e ∈ E, t e p
  have count (A : Finset β) (hA : A ⊆ M) :
      (∑ p ∈ M, if p ∈ A then 1 else 0) = A.card := by
    have h : M.filter (· ∈ A) = A := by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp fun h => hA h)
    rw [sum_boole, h, Nat.cast_id]
  have first : (∑ p ∈ M, d p) = ∑ e ∈ E, (W e).card := by
    unfold d
    rw [sum_comm]
    exact sum_congr rfl (fun e he => count _ (hW e he))
  have second : (∑ p ∈ M, (d p) ^ 2) =
      ∑ e ∈ E, ∑ f ∈ E, (W e ∩ W f).card := by
    simp only [d, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [← count (W e ∩ W f) (Subset.trans inter_subset_left (hW e he))]
    apply sum_congr rfl
    intro p _
    by_cases h : p ∈ W e <;> simp [t,h]
  have cs := sum_mul_sq_le_sq_mul_sq M (fun _ => (1:ℕ)) d
  simpa only [one_mul, one_pow, first, second, sum_const, smul_eq_mul, mul_one] using cs

private theorem packing {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (M : Finset β) (W : α → Finset β)
    (hW : ∀ e ∈ E, W e ⊆ M)
    (hmin : ∀ e ∈ E, 2 ≤ (W e).card)
    (hcollision :
      let A := ∑ e ∈ E, ((W e).card - 2)
      2 * E.card * (∑ e ∈ E, ∑ f ∈ E.erase e, (W e ∩ W f).card)
        ≤ A * (2 * E.card + A)) :
    2 * E.card ≤ M.card := by
  by_cases hz : E.card = 0
  · simp [hz]
  let b := 2 * E.card
  let a := ∑ e ∈ E, ((W e).card - 2)
  let c := ∑ e ∈ E, ∑ f ∈ E.erase e, (W e ∩ W f).card
  have hp : 0 < b := mul_pos (by decide) (Nat.pos_of_ne_zero hz)
  have htotal : (∑ e ∈ E, (W e).card) = b + a := by
    calc
      _ = ∑ e ∈ E, (2 + ((W e).card - 2)) := sum_congr rfl fun e he =>
        (Nat.add_sub_of_le (hmin e he)).symm
      _ = b + a := by rw [sum_add_distrib]; simp [b,a,mul_comm]
  have hsecond : (∑ e ∈ E, ∑ f ∈ E, (W e ∩ W f).card) = b + a + c := by
    rw [← htotal]
    unfold c
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun e he => ?_)
    simpa only [inter_self] using
      (add_sum_erase E (fun f => (W e ∩ W f).card) he).symm
  have cs := incidence E M W hW
  rw [htotal,hsecond] at cs
  change b * c ≤ a * (b + a) at hcollision
  have ub : b * (b + a + c) ≤ (b + a)^2 := by
    rw [mul_add]
    exact (Nat.add_le_add_left hcollision _).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_right (ub.trans cs) (by omega)

omit [DecidableEq V] in
private theorem triangle (G : Digraph V)
    (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (r : V → ℕ) {x y z : V} (hxy : r x < r y) (hyz : r y < r z)
    (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z x) : False := by
  have nx : x ≠ y := fun h => hxy.ne (congrArg r h)
  have ny : y ≠ z := fun h => hyz.ne (congrArg r h)
  have nz : x ≠ z := fun h => (hxy.trans hyz).ne (congrArg r h)
  apply hs 3 ![x,y,z] (by decide)
  refine ⟨by decide, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [nx,ny,nz,nx.symm,ny.symm,nz.symm]
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact c

private theorem twice (M T : Finset (V × V)) (r : V → ℕ)
    (ht : ∀ p ∈ M, r p.1 < r p.2 ∧ p ∈ T ∧ p.swap ∈ T) :
    2 * M.card ≤ T.card := by
  have hd : Disjoint M (M.image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hq
    exact (ht q hq').1.not_ge (ht _ hp).1.le
  have hi : Function.Injective (Prod.swap : V × V → V × V) :=
    fun _ _ h => by simpa using congrArg Prod.swap h
  rw [two_mul]
  have he : (M ∪ M.image Prod.swap).card = M.card + (M.image Prod.swap).card :=
    card_union_of_disjoint hd
  rw [card_image_of_injective M hi] at he
  rw [← he]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with h|h
  · exact (ht p h).2.1
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (ht q hq).2.2

omit [DecidableEq V] in
private theorem acyclic (G : Digraph V) (S : Finset V) (F : Finset (V × V))
    (r : V → ℕ) (hr : Set.InjOn r (S : Set V))
    (hf : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → r y < r x → (x,y) ∈ F)
    (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (m : ℕ) (c : Fin m → V) (hc : ∀ i, c i ∈ S) :
    ¬ IsDirectedCycle (deleteArcs G F) c := by
  rintro ⟨hm,_,ha⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => r (c i))
    ⟨⟨0,hm⟩,mem_univ _⟩
  let j := finRotate m i
  have h : G.Adj (c i) (c j) ∧ (c i,c j) ∉ F := ha i
  have he : r (c j) ≤ r (c i) := hi j (mem_univ _)
  rcases he.eq_or_lt with hq|hl
  · have hij : c j = c i := hr (hc j) (hc i) hq
    apply hs 1 (fun _ => c i) (by decide)
    exact ⟨by decide, fun _ _ _ => Subsingleton.elim _ _, fun _ => hij ▸ h.1⟩
  · exact h.2 (hf _ (hc i) _ (hc j) h.1 hl)

/-- In every minimum-backward order, each backward arc has at least
two different missing pairs supported by forward arcs inside its interval. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    ∀ (S : Finset V) (r : V → ℕ), Set.InjOn r (S : Set V) →
      let B (t : V → ℕ) := (S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ t p.2 < t p.1
      (∀ t : V → ℕ, Set.InjOn t (S : Set V) → (B r).card ≤ (B t).card) →
      ∀ e ∈ B r, 2 ≤ ((S ×ˢ S).filter fun p => r p.1 < r p.2 ∧ ¬ G.Adj p.2 p.1 ∧
        ((p.1 = e.2 ∧ r p.2 < r e.1 ∧ G.Adj p.2 e.1) ∨
         (p.2 = e.1 ∧ r e.2 < r p.1 ∧ G.Adj e.2 p.1))).card

/-- Find a minimum-backward order where witness sets from distinct arcs
can be thinned to control collisions. Only witnesses in excess of the
first two may be discarded. Keeping all candidates is allowed. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    ∀ S : Finset V,
      (∀ A : Finset V, A.Nonempty → A ⊂ S →
        ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
          2 * min
            ((A ×ˢ (S \ A)).filter (fun p => G.Adj p.1 p.2)).card
            (((S \ A) ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
        (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) →
      (let B (v : V) := S.filter fun x => G.Adj v x ∨ ∃ w ∈ S, G.Adj v w ∧ G.Adj w x
       let D := (S ×ˢ S).filter fun p => p.2 ∈ B p.1 ∧ ¬ G.Adj p.1 p.2
       D.card < ((D ×ˢ S).filter fun p => G.Adj p.1.2 p.2 ∧ G.Adj p.2 p.1.1).card) →
      (∃ a ∈ S, ∃ b ∈ S,
        2 ≤ (S.filter fun w => G.Adj a w ∧ G.Adj w b).card ∧
        2 ≤ (S.filter fun w => G.Adj b w ∧ G.Adj w a).card) →
      ∃ r : V → ℕ, Set.InjOn r (S : Set V) ∧
      let B (t : V → ℕ) := (S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ t p.2 < t p.1
      (∀ t : V → ℕ, Set.InjOn t (S : Set V) → (B r).card ≤ (B t).card) ∧
      let W (e : V × V) := (S ×ˢ S).filter fun p => r p.1 < r p.2 ∧ ¬ G.Adj p.2 p.1 ∧
        ((p.1 = e.2 ∧ r p.2 < r e.1 ∧ G.Adj p.2 e.1) ∨
         (p.2 = e.1 ∧ r e.2 < r p.1 ∧ G.Adj e.2 p.1))
      ∃ U : V × V → Finset (V × V),
        (∀ e ∈ B r, U e ⊆ W e ∧ min 2 (W e).card ≤ (U e).card) ∧
        let A := ∑ e ∈ B r, ((U e).card - 2)
        2 * (B r).card * (∑ e ∈ B r, ∑ f ∈ (B r).erase e, (U e ∩ U f).card)
          ≤ A * (2 * (B r).card + A)

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1.H2 := by
  intro hlocal hover V _ _ G _ hs S hcut hcom hret hdiag
  obtain ⟨r,hr,hbest,U,hU,hov⟩ := hover V G hs S hcut hcom hret hdiag
  let B (t : V → ℕ) := (S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ t p.2 < t p.1
  let W (e : V × V) := (S ×ˢ S).filter fun p => r p.1 < r p.2 ∧ ¬ G.Adj p.2 p.1 ∧
        ((p.1 = e.2 ∧ r p.2 < r e.1 ∧ G.Adj p.2 e.1) ∨
         (p.2 = e.1 ∧ r e.2 < r p.1 ∧ G.Adj e.2 p.1))
  let T := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
  let M := T.filter (fun p => r p.1 < r p.2)
  have hsub : ∀ e ∈ B r, W e ⊆ M := by
    intro e he p hp
    have hedge := (mem_filter.mp he).2.1
    obtain ⟨hpS,ht,hn,hcases⟩ := mem_filter.mp hp
    have hne : p.1 ≠ p.2 := fun h => ht.ne (congrArg r h)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hpS,hne,?_,hn⟩,ht⟩
    intro ha
    rcases hcases with ⟨h,hm,hb⟩|⟨h,hm,hb⟩
    · exact triangle G hs r ht hm ha hb (by rwa [h])
    · exact triangle G hs r hm ht hb ha (by rwa [h])
  have hmin : ∀ e ∈ B r, 2 ≤ (W e).card := hlocal V G hs S r hr hbest
  have ht (e) (he : e ∈ B r) : 2 ≤ (U e).card := by
    have h : min 2 (W e).card ≤ (U e).card := (hU e he).2
    rwa [min_eq_left (hmin e he)] at h
  have hcount := packing (B r) M U (fun e he =>
    Subset.trans (hU e he).1 (hsub e he)) ht hov
  have hdouble : 2 * M.card ≤ T.card := by
    apply twice _ _ r
    intro p hp
    obtain ⟨hT,ht⟩ := mem_filter.mp hp
    obtain ⟨hS,hne,ha,hb⟩ := mem_filter.mp hT
    exact ⟨ht,hT,mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp hS).2,(mem_product.mp hS).1⟩,Ne.symm hne,hb,ha⟩⟩
  refine ⟨B r,?_,acyclic G S (B r) r hr ?_ hs,?_⟩
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  · intro x hx y hy hxy hlt
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy,hlt⟩
  · change 4 * (B r).card ≤ T.card
    omega

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1_H2_R1
