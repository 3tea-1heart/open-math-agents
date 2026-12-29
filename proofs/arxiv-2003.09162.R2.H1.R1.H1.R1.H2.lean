import OMAReductions.R_arxiv_2003_09162_R2_H1_R1_H1_R1

/-!
# Proof of `arxiv-2003.09162.R2.H1.R1.H1.R1.H2`

We prove `OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1.H2`: no simple graph on `7 ≤ n ≤ 12` vertices with
`m = 3n - 7` edges can be edge-deletion-minimal without a nowhere-zero `ℤ/3ℤ`-flow.

Following the structural framework of Li–Ma–Shi–Wang–Wu (`arXiv:2003.09162`) and Jafari's
`(3, 6)`-tight strong `ℤ/3ℤ`-connectivity theorem (`arXiv:2610.07034`, highlighted in desk note
`#3182745` by `@MattGaiser`), we establish:
1. Cycle-space, Hakimi flow-existence, and coordinate-cover lemmas over `ℤ/3ℤ`.
2. Potential / contraction-criticality theory and sparsity of `ℤ/3ℤ`-reduced graphs.
3. Jafari's theorem that every `(3, 6)`-tight graph on `h ≥ 5` vertices is strongly
   `ℤ/3ℤ`-connected, whence every `ℤ/3ℤ`-reduced graph on `n ≥ 5` vertices has at most `3n - 7`
   edges.
4. Direct analysis of `K_4`, `W_4`, `(5, 8)`, and `(6, 11)` `ℤ/3ℤ`-reduced graphs and an induction
   on `6 ≤ n ≤ 12` showing that no `ℤ/3ℤ`-reduced `(n, 3n - 7)` graph exists for `7 ≤ n ≤ 12`.
5. Edge-deletion minimality of a counterexample to `H2` directly forces `G` itself to be
   `ℤ/3ℤ`-reduced, yielding the desired contradiction.
-/

namespace ThreeFlowCritH2

open Finset

/-- A finite loopless multigraph with reference edge orientation. -/
structure MGraph where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  t : E → V
  h : E → V
  loopless : ∀ e, t e ≠ h e

instance (G : MGraph) : Fintype G.V := G.fV
instance (G : MGraph) : Fintype G.E := G.fE
instance (G : MGraph) : DecidableEq G.V := G.dV
instance (G : MGraph) : DecidableEq G.E := G.dE

section BasicGraph

variable (G : MGraph)

/-- Net boundary `in - out` (matching `H2`: `+f(e)` at `h e`, `-f(e)` at `t e`). -/
def divg {R : Type*} [AddCommGroup R] (f : G.E → R) (v : G.V) : R :=
  ∑ e : G.E, ((if G.h e = v then f e else 0) - (if G.t e = v then f e else 0))

/-- Orientation sign `Bool → ℤ`. -/
def osgn (b : Bool) : ℤ := if b then 1 else -1

/-- Boundary of a Boolean orientation in `ℤ`. -/
def bdyZ (o : G.E → Bool) (v : G.V) : ℤ := divg G (fun e => osgn (o e)) v

/-- Boundary of a Boolean orientation in `ZMod 3`. -/
def bdy3 (o : G.E → Bool) (v : G.V) : ZMod 3 := (bdyZ G o v : ZMod 3)

/-- Edges crossing the cut `(S, Sᶜ)`. -/
def cutEdges (S : Finset G.V) : Finset G.E :=
  univ.filter fun e => (G.h e ∈ S) ≠ (G.t e ∈ S)

/-- Edges with both endpoints inside `S`. -/
def innerEdges (S : Finset G.V) : Finset G.E :=
  univ.filter fun e => G.h e ∈ S ∧ G.t e ∈ S

/-- Degree of vertex `v` in `G`. -/
def deg (v : G.V) : ℕ := (cutEdges G {v}).card

/-- Undirected adjacency in `G`. -/
def Adj (u v : G.V) : Prop :=
  ∃ e : G.E, (G.t e = u ∧ G.h e = v) ∨ (G.t e = v ∧ G.h e = u)

/-- Undirected reachability in `G`. -/
def Reach (u v : G.V) : Prop := Relation.ReflTransGen (Adj G) u v

/-- `G` is connected (every pair of vertices is mutually reachable). -/
def Connected : Prop := ∀ u v : G.V, Reach G u v

/-- `G` is bridgeless: every nonempty proper cut has at least 2 edges. -/
def Bridgeless : Prop :=
  ∀ S : Finset G.V, S.Nonempty → S ≠ univ → 2 ≤ (cutEdges G S).card

/-- `G` is simple (no parallel edges). -/
def Simple : Prop := Function.Injective (fun e : G.E => s(G.t e, G.h e))

/-- Balanced `ZMod 3` boundary. -/
def Balanced (β : G.V → ZMod 3) : Prop := ∑ v : G.V, β v = 0

/-- Feasibility of a `ZMod 3` boundary. -/
def Feasible (β : G.V → ZMod 3) : Prop := ∃ o : G.E → Bool, ∀ v, bdy3 G o v = β v

/-- Strong `ZMod 3`-connectivity. -/
def StronglyZ3Conn : Prop := ∀ β : G.V → ZMod 3, Balanced G β → Feasible G β

/-- Induced subgraph on a vertex subset `S`. -/
abbrev induce (S : Finset G.V) : MGraph where
  V := {v : G.V // v ∈ S}
  E := {e : G.E // G.h e ∈ S ∧ G.t e ∈ S}
  t e := ⟨G.t e.1, e.2.2⟩
  h e := ⟨G.h e.1, e.2.1⟩
  loopless e := fun heq => G.loopless e.1 (congrArg Subtype.val heq)

/-- Spanning subgraph keeping only edges in `F`. -/
abbrev subEdges (F : Finset G.E) : MGraph where
  V := G.V
  E := {e : G.E // e ∈ F}
  t e := G.t e.1
  h e := G.h e.1
  loopless e := G.loopless e.1

/-- `G` is `Z_3`-reduced: no induced subgraph on `≥ 2` vertices is strongly `Z_3`-connected. -/
def Z3Reduced : Prop :=
  ∀ S : Finset G.V, 2 ≤ S.card → ¬ StronglyZ3Conn (induce G S)

/-- `S` is a bond of `G` (both shores nonempty and induce connected subgraphs). -/
def IsBond (S : Finset G.V) : Prop :=
  S.Nonempty ∧ S ≠ univ ∧ Connected (induce G S) ∧ Connected (induce G Sᶜ)

lemma cut_balance {R : Type*} [AddCommGroup R] (f : G.E → R) (S : Finset G.V) :
    ∑ v ∈ S, divg G f v =
      ∑ e : G.E, ((if G.h e ∈ S then f e else 0) - (if G.t e ∈ S then f e else 0)) := by
  unfold divg
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib]
  simp

lemma divg_sum_univ {R : Type*} [AddCommGroup R] (f : G.E → R) :
    ∑ v : G.V, divg G f v = 0 := by
  rw [cut_balance]
  simp

lemma cut_balance_cutEdges {R : Type*} [AddCommGroup R] (f : G.E → R) (S : Finset G.V) :
    ∑ v ∈ S, divg G f v =
      ∑ e ∈ cutEdges G S,
        ((if G.h e ∈ S then f e else 0) - (if G.t e ∈ S then f e else 0)) := by
  rw [cut_balance, ← sum_subset (subset_univ (cutEdges G S))]
  intro e _ he
  simp only [cutEdges, mem_filter, mem_univ, true_and, not_not] at he
  by_cases hh : G.h e ∈ S
  · have ht : G.t e ∈ S := he ▸ hh
    simp [hh, ht]
  · have ht : G.t e ∉ S := fun h => hh (he.symm ▸ h)
    simp [hh, ht]

lemma cutEdges_compl (S : Finset G.V) : cutEdges G Sᶜ = cutEdges G S := by
  ext e
  simp only [cutEdges, mem_filter, mem_univ, true_and, mem_compl]
  tauto

lemma sum_deg_eq_two_inner_add_cut (S : Finset G.V) :
    ∑ v ∈ S, deg G v = 2 * (innerEdges G S).card + (cutEdges G S).card := by
  have hdeg (v : G.V) :
      deg G v = ∑ e : G.E, ((if G.h e = v then 1 else 0) + (if G.t e = v then 1 else 0)) := by
    unfold deg cutEdges
    rw [card_filter]
    refine sum_congr rfl fun e _ => ?_
    have hne := G.loopless e
    by_cases hh : G.h e = v <;> by_cases ht : G.t e = v
    · exact (hne (ht.trans hh.symm)).elim
    · simp [hh, ht]
    · simp [hh, ht]
    · simp [hh, ht]
  simp_rw [hdeg]
  rw [sum_comm]
  have hterm (e : G.E) :
      (∑ v ∈ S, ((if G.h e = v then (1 : ℕ) else 0) + (if G.t e = v then 1 else 0))) =
        (if G.h e ∈ S ∧ G.t e ∈ S then 2 else 0) +
        (if (G.h e ∈ S) ≠ (G.t e ∈ S) then 1 else 0) := by
    rw [sum_add_distrib]
    by_cases hh : G.h e ∈ S <;> by_cases ht : G.t e ∈ S <;> simp [hh, ht]
  simp_rw [hterm, sum_add_distrib]
  congr 1
  · rw [show (2 : ℕ) * (innerEdges G S).card = ∑ e : G.E, if G.h e ∈ S ∧ G.t e ∈ S then 2 else 0 by
      unfold innerEdges
      rw [card_filter, mul_sum]
      refine sum_congr rfl fun e _ => by split_ifs <;> omega]
  · unfold cutEdges
    rw [card_filter]

lemma bdyZ_parity (o : G.E → Bool) (v : G.V) :
    (bdyZ G o v - (deg G v : ℤ)) % 2 = 0 := by
  have h1 : bdyZ G o v = ∑ e : G.E,
      ((if G.h e = v then osgn (o e) else 0) - (if G.t e = v then osgn (o e) else 0)) := rfl
  have h2 : (deg G v : ℤ) = ∑ e : G.E,
      ((if G.h e = v then (1 : ℤ) else 0) + (if G.t e = v then (1 : ℤ) else 0)) := by
    have := sum_deg_eq_two_inner_add_cut G {v}
    have h0 : (innerEdges G {v}).card = 0 := by
      rw [card_eq_zero]
      ext e
      simp only [innerEdges, mem_filter, mem_univ, true_and, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      exact G.loopless e (h2.trans h1.symm)
    have hdeg : deg G v = ∑ e : G.E, ((if G.h e = v then 1 else 0) + (if G.t e = v then 1 else 0)) := by
      unfold deg cutEdges
      rw [card_filter]
      refine sum_congr rfl fun e _ => ?_
      have hne := G.loopless e
      by_cases hh : G.h e = v <;> by_cases ht : G.t e = v
      · exact (hne (ht.trans hh.symm)).elim
      · simp [hh, ht]
      · simp [hh, ht]
      · simp [hh, ht]
    rw [hdeg]
    push_cast
    refine sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [h1, h2, ← sum_sub_distrib]
  have hdvd : (2 : ℤ) ∣ ∑ e : G.E,
      (((if G.h e = v then osgn (o e) else 0) - (if G.t e = v then osgn (o e) else 0)) -
        ((if G.h e = v then (1 : ℤ) else 0) + (if G.t e = v then (1 : ℤ) else 0))) := by
    apply dvd_sum
    intro e _
    have hs : osgn (o e) = 1 ∨ osgn (o e) = -1 := by
      unfold osgn; cases o e <;> simp
    have hne := G.loopless e
    by_cases hh : G.h e = v <;> by_cases ht : G.t e = v
    · exact (hne (ht.trans hh.symm)).elim
    · rcases hs with h | h <;> simp [hh, ht, h]
    · rcases hs with h | h <;> simp [hh, ht, h]
    · simp [hh, ht]
  exact Int.emod_eq_zero_of_dvd hdvd

lemma adj_symm {u v : G.V} (h : Adj G u v) : Adj G v u := by
  rcases h with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨e, Or.inl ⟨h1, h2⟩⟩

lemma reach_symm {u v : G.V} (h : Reach G u v) : Reach G v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm G hab) ih

lemma reach_trans {u v w : G.V} (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Connected component of `u` in `G`. -/
noncomputable def comp (u : G.V) : Finset G.V := by
  classical
  exact univ.filter fun v => Reach G u v

lemma mem_comp_iff {u v : G.V} : v ∈ comp G u ↔ Reach G u v := by
  classical
  simp [comp]

lemma comp_self (u : G.V) : u ∈ comp G u :=
  (mem_comp_iff G).mpr Relation.ReflTransGen.refl

lemma comp_eq_of_mem {u v : G.V} (h : v ∈ comp G u) : comp G v = comp G u := by
  ext w
  rw [mem_comp_iff, mem_comp_iff]
  have huv := (mem_comp_iff G).mp h
  exact ⟨fun hvw => reach_trans G huv hvw, fun huw => reach_trans G (reach_symm G huv) huw⟩

lemma comp_disjoint_or_eq (u v : G.V) : comp G u = comp G v ∨ Disjoint (comp G u) (comp G v) := by
  by_cases h : ∃ w, w ∈ comp G u ∧ w ∈ comp G v
  · rcases h with ⟨w, hwu, hwv⟩
    exact Or.inl ((comp_eq_of_mem G hwu).symm.trans (comp_eq_of_mem G hwv))
  · push Not at h
    exact Or.inr (disjoint_left.mpr fun w hwu hwv => h w hwu hwv)

lemma cutEdges_comp_eq_empty (u : G.V) : cutEdges G (comp G u) = ∅ := by
  ext e
  simp only [cutEdges, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
  rw [mem_comp_iff, mem_comp_iff]
  apply propext
  constructor
  · intro hh
    exact reach_trans G hh (Relation.ReflTransGen.single ⟨e, Or.inr ⟨rfl, rfl⟩⟩)
  · intro ht
    exact reach_trans G ht (Relation.ReflTransGen.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩)

lemma connected_iff_cutEdges_nonempty [Nonempty G.V] :
    Connected G ↔ ∀ S : Finset G.V, S.Nonempty → S ≠ univ → (cutEdges G S).Nonempty := by
  constructor
  · intro hconn S ⟨u, huS⟩ hne
    have hex : ∃ v : G.V, v ∉ S := by
      by_contra! hall
      exact hne (eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hvS⟩ := hex
    have hreach : Reach G u v := hconn u v
    induction hreach with
    | refl => exact (hvS huS).elim
    | @tail b c _ hbc ih =>
      by_cases hb : b ∈ S
      · rcases hbc with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨e, by simp [cutEdges, h1, h2, hb, hvS]⟩
        · exact ⟨e, by simp [cutEdges, h1, h2, hb, hvS]⟩
      · exact ih hb
  · intro hcut u v
    by_contra hnr
    have hne : comp G u ≠ univ := by
      intro heq
      have hv : v ∈ comp G u := heq ▸ mem_univ v
      exact hnr ((mem_comp_iff G).mp hv)
    have hc := hcut (comp G u) ⟨u, comp_self G u⟩ hne
    rw [cutEdges_comp_eq_empty G u] at hc
    exact (not_nonempty_empty hc)

lemma induced_comp_connected (u : G.V) : Connected (induce G (comp G u)) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have hab : Reach G a b :=
    reach_trans G (reach_symm G ((mem_comp_iff G).mp ha)) ((mem_comp_iff G).mp hb)
  have hstep : ∀ x y : G.V, Reach G a x → Adj G x y →
      ∃ (hx : x ∈ comp G u) (hy : y ∈ comp G u),
        Adj (induce G (comp G u)) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hax hxy
    have hx : x ∈ comp G u := (mem_comp_iff G).mpr (reach_trans G ((mem_comp_iff G).mp ha) hax)
    have hy : y ∈ comp G u := (mem_comp_iff G).mpr (reach_trans G ((mem_comp_iff G).mp hx)
      (Relation.ReflTransGen.single hxy))
    rcases hxy with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨hx, hy, ⟨⟨e, h2.symm ▸ hy, h1.symm ▸ hx⟩, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩⟩
    · refine ⟨hx, hy, ⟨⟨e, h2.symm ▸ hx, h1.symm ▸ hy⟩, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩⟩
  have main_ind : ∀ y : G.V, Reach G a y →
      ∀ hy : y ∈ comp G u, Reach (induce G (comp G u)) ⟨a, ha⟩ ⟨y, hy⟩ := by
    intro y hay
    induction hay with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail x z hax hxz ih =>
      intro hz
      obtain ⟨hx, hz', hadj⟩ := hstep x z hax hxz
      exact Relation.ReflTransGen.tail (ih hx) hadj
  exact main_ind b hab hb

/-- Every connected component `D` of `G[Cᶜ]` (where `G` and `G[C]` are connected) has `G[Dᶜ]` connected. -/
lemma bond_of_compl_comp (hconn : Connected G) {C : Finset G.V}
    (hCne : C.Nonempty) (hCconn : Connected (induce G C))
    {w : G.V} (hw : w ∉ C) :
    let H := induce G Cᶜ
    let D : Finset G.V := (comp H ⟨w, mem_compl.mpr hw⟩).map ⟨Subtype.val, Subtype.val_injective⟩
    IsBond G D := by
  intro H D
  have hDsub : D ⊆ Cᶜ := by
    intro x hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := mem_map.mp hx
    exact hy
  have hCsubDc : C ⊆ Dᶜ := by
    intro x hx
    rw [mem_compl]
    intro hxD
    exact (mem_compl.mp (hDsub hxD)) hx
  have hwD : w ∈ D := mem_map.mpr ⟨⟨w, mem_compl.mpr hw⟩, comp_self H _, rfl⟩
  have hDne : D.Nonempty := ⟨w, hwD⟩
  have hDneU : D ≠ univ := by
    obtain ⟨c0, hc0⟩ := hCne
    intro heq
    have := hDsub (heq ▸ mem_univ c0)
    exact (mem_compl.mp this) hc0
  have hDconn : Connected (induce G D) := by
    intro ⟨a, haD⟩ ⟨b, hbD⟩
    obtain ⟨a', ha'mem, rfl⟩ := mem_map.mp haD
    obtain ⟨b', hb'mem, rfl⟩ := mem_map.mp hbD
    have hreach := induced_comp_connected H ⟨w, mem_compl.mpr hw⟩ ⟨a', ha'mem⟩ ⟨b', hb'mem⟩
    have lift_reach : ∀ y : (induce H (comp H ⟨w, mem_compl.mpr hw⟩)).V,
        Reach (induce H (comp H ⟨w, mem_compl.mpr hw⟩)) ⟨a', ha'mem⟩ y →
        Reach (induce G D) ⟨a'.1, mem_map.mpr ⟨a', ha'mem, rfl⟩⟩
          ⟨y.1.1, mem_map.mpr ⟨y.1, y.2, rfl⟩⟩ := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ hpq ih =>
        apply Relation.ReflTransGen.tail ih
        rcases hpq with ⟨⟨⟨e, he1, he2⟩, hpe1, hpe2⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hte : G.t e = p.1.1 := congrArg (fun z => z.1.1) h1
          have hhe : G.h e = q.1.1 := congrArg (fun z => z.1.1) h2
          refine ⟨⟨e, hhe ▸ mem_map.mpr ⟨q.1, q.2, rfl⟩, hte ▸ mem_map.mpr ⟨p.1, p.2, rfl⟩⟩,
            Or.inl ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
        · have hte : G.t e = q.1.1 := congrArg (fun z => z.1.1) h1
          have hhe : G.h e = p.1.1 := congrArg (fun z => z.1.1) h2
          refine ⟨⟨e, hhe ▸ mem_map.mpr ⟨p.1, p.2, rfl⟩, hte ▸ mem_map.mpr ⟨q.1, q.2, rfl⟩⟩,
            Or.inr ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
    exact lift_reach ⟨b', hb'mem⟩ hreach
  -- Now prove `Connected (induce G Dᶜ)`: every vertex in `Dᶜ` reaches `C`, and `C` is connected!
  have hDcconn : Connected (induce G Dᶜ) := by
    obtain ⟨c0, hc0⟩ := hCne
    have hC_in : ∀ c : G.V, ∀ hc : c ∈ C,
        Reach (induce G Dᶜ) ⟨c, hCsubDc hc⟩ ⟨c0, hCsubDc hc0⟩ := by
      intro c hc
      have hrc := hCconn ⟨c, hc⟩ ⟨c0, hc0⟩
      have liftC : ∀ y : (induce G C).V, Reach (induce G C) ⟨c, hc⟩ y →
          Reach (induce G Dᶜ) ⟨c, hCsubDc hc⟩ ⟨y.1, hCsubDc y.2⟩ := by
        intro y hy
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ih =>
          apply Relation.ReflTransGen.tail ih
          rcases hpq with ⟨⟨e, he1, he2⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hte : G.t e = p.1 := congrArg Subtype.val h1
            have hhe : G.h e = q.1 := congrArg Subtype.val h2
            refine ⟨⟨e, hCsubDc he1, hCsubDc he2⟩, Or.inl ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
          · have hte : G.t e = q.1 := congrArg Subtype.val h1
            have hhe : G.h e = p.1 := congrArg Subtype.val h2
            refine ⟨⟨e, hCsubDc he1, hCsubDc he2⟩, Or.inr ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
      exact liftC ⟨c0, hc0⟩ hrc
    have htoC : ∀ x : G.V, ∀ hx : x ∈ Dᶜ,
        Reach (induce G Dᶜ) ⟨x, hx⟩ ⟨c0, hCsubDc hc0⟩ := by
      intro x hx
      by_cases hxC : x ∈ C
      · exact hC_in x hxC
      · -- `x ∈ Cᶜ \ D`: its component `D'` in `H = induce G Cᶜ` is disjoint from `D` and has an edge to `C`!
        let x' : H.V := ⟨x, mem_compl.mpr hxC⟩
        let D' : Finset G.V := (comp H x').map ⟨Subtype.val, Subtype.val_injective⟩
        have hdisj : Disjoint D' D := by
          rw [disjoint_left]
          intro y hy1 hy2
          obtain ⟨y1, hy1m, rfl⟩ := mem_map.mp hy1
          obtain ⟨y2, hy2m, hy12⟩ := mem_map.mp hy2
          have hy_eq : y1 = y2 := Subtype.ext hy12.symm
          subst hy_eq
          have hcomp_eq : comp H x' = comp H ⟨w, mem_compl.mpr hw⟩ :=
            (comp_eq_of_mem H hy1m).symm.trans (comp_eq_of_mem H hy2m)
          have hxD : x ∈ D := mem_map.mpr ⟨x', hcomp_eq ▸ comp_self H x', rfl⟩
          exact (mem_compl.mp hx) hxD
        have hD'sub : D' ⊆ Dᶜ := fun y hy => mem_compl.mpr (disjoint_left.mp hdisj hy)
        -- `D'` is nonempty and ≠ univ (misses `c0 ∈ C`)
        have hD'ne : D'.Nonempty := ⟨x, mem_map.mpr ⟨x', comp_self H x', rfl⟩⟩
        have hD'neU : D' ≠ univ := by
          intro heq
          have : c0 ∈ D' := heq ▸ mem_univ c0
          obtain ⟨⟨y, hyCc⟩, _, hyc0⟩ := mem_map.mp this
          dsimp only [Function.Embedding.coeFn_mk] at hyc0
          rw [← hyc0] at hc0
          exact (mem_compl.mp hyCc) hc0
        -- Since `G` is connected, there is an edge `e` in `cutEdges G D'`.
        have : Nonempty G.V := ⟨c0⟩
        obtain ⟨e, he⟩ := (connected_iff_cutEdges_nonempty G).mp hconn D' hD'ne hD'neU
        simp only [cutEdges, mem_filter, mem_univ, true_and] at he
        -- The endpoint of `e` outside `D'` must be in `C` (otherwise in `Cᶜ`, so reachable in `H` hence in `D'`)!
        have hstep_to_C : ∃ (u : G.V) (hu : u ∈ D') (c : G.V) (hc : c ∈ C),
            Adj (induce G Dᶜ) ⟨u, hD'sub hu⟩ ⟨c, hCsubDc hc⟩ := by
          by_cases hhe : G.h e ∈ D'
          · have hte : G.t e ∉ D' := fun h => he (by simp [hhe, h])
            have htC : G.t e ∈ C := by
              by_contra hnt
              obtain ⟨u', hu'm, hu'eq⟩ := mem_map.mp hhe
              have hadjH : Adj H u' ⟨G.t e, mem_compl.mpr hnt⟩ :=
                ⟨⟨e, mem_compl.mpr (by rw [← hu'eq]; exact (mem_compl.mp u'.2)), mem_compl.mpr hnt⟩,
                  Or.inr ⟨rfl, Subtype.ext hu'eq.symm⟩⟩
              have htD' : G.t e ∈ D' := mem_map.mpr
                ⟨⟨G.t e, mem_compl.mpr hnt⟩,
                  (mem_comp_iff H).mpr (reach_trans H ((mem_comp_iff H).mp hu'm)
                    (Relation.ReflTransGen.single hadjH)), rfl⟩
              exact hte htD'
            exact ⟨G.h e, hhe, G.t e, htC, ⟨⟨e, hD'sub hhe, hCsubDc htC⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
          · have hte : G.t e ∈ D' := by
              by_contra hnt; exact he (by simp [hhe, hnt])
            have hhC : G.h e ∈ C := by
              by_contra hnh
              obtain ⟨u', hu'm, hu'eq⟩ := mem_map.mp hte
              have hadjH : Adj H u' ⟨G.h e, mem_compl.mpr hnh⟩ :=
                ⟨⟨e, mem_compl.mpr hnh, mem_compl.mpr (by rw [← hu'eq]; exact (mem_compl.mp u'.2))⟩,
                  Or.inl ⟨Subtype.ext hu'eq.symm, rfl⟩⟩
              have hhD' : G.h e ∈ D' := mem_map.mpr
                ⟨⟨G.h e, mem_compl.mpr hnh⟩,
                  (mem_comp_iff H).mpr (reach_trans H ((mem_comp_iff H).mp hu'm)
                    (Relation.ReflTransGen.single hadjH)), rfl⟩
              exact hhe hhD'
            exact ⟨G.t e, hte, G.h e, hhC, ⟨⟨e, hCsubDc hhC, hD'sub hte⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
        obtain ⟨u, huD', c, hcC, hadjuc⟩ := hstep_to_C
        obtain ⟨u', hu'm, rfl⟩ := mem_map.mp huD'
        have hxu : Reach (induce G Dᶜ) ⟨x, hx⟩ ⟨u'.1, hD'sub (mem_map.mpr ⟨u', hu'm, rfl⟩)⟩ := by
          have hrH := (mem_comp_iff H).mp hu'm
          have liftH : ∀ y : H.V, Reach H x' y →
              ∀ hyD' : y.1 ∈ D', Reach (induce G Dᶜ) ⟨x, hx⟩ ⟨y.1, hD'sub hyD'⟩ := by
            intro y hy
            induction hy with
            | refl => intro _; exact Relation.ReflTransGen.refl
            | @tail p q hxp hpq ih =>
              intro hqD'
              have hpD' : p.1 ∈ D' := mem_map.mpr ⟨p, (mem_comp_iff H).mpr hxp, rfl⟩
              apply Relation.ReflTransGen.tail (ih hpD')
              rcases hpq with ⟨⟨e, _, _⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · have hte : G.t e = p.1 := congrArg Subtype.val h1
                have hhe : G.h e = q.1 := congrArg Subtype.val h2
                refine ⟨⟨e, hhe ▸ hD'sub hqD', hte ▸ hD'sub hpD'⟩,
                  Or.inl ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
              · have hte : G.t e = q.1 := congrArg Subtype.val h1
                have hhe : G.h e = p.1 := congrArg Subtype.val h2
                refine ⟨⟨e, hhe ▸ hD'sub hpD', hte ▸ hD'sub hqD'⟩,
                  Or.inr ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
          exact liftH u' hrH (mem_map.mpr ⟨u', hu'm, rfl⟩)
        exact reach_trans (induce G Dᶜ) (reach_trans (induce G Dᶜ) hxu
          (Relation.ReflTransGen.single hadjuc)) (hC_in c hcC)
    intro ⟨a, ha⟩ ⟨b, hb⟩
    exact reach_trans (induce G Dᶜ) (htoC a ha) (reach_symm (induce G Dᶜ) (htoC b hb))
  exact ⟨hDne, hDneU, hDconn, hDcconn⟩

/-- Upgrade bond inequality to ALL vertex subsets `S` (first step of Hakimi's lemma). -/
lemma all_cuts_of_bonds (hconn : Connected G) (η : G.V → ℤ) (hsum : ∑ v : G.V, η v = 0)
    (hbond : ∀ S : Finset G.V, IsBond G S → |∑ v ∈ S, η v| ≤ (cutEdges G S).card) :
    ∀ S : Finset G.V, |∑ v ∈ S, η v| ≤ (cutEdges G S).card := by
  classical
  -- Helper: given a nonempty proper `S` with `∑ v ∈ S, η v > |cutEdges G S|`, find a connected
  -- subset `C ⊆ S` with `∑ v ∈ C, η v > |cutEdges G C|`.
  have find_conn : ∀ S : Finset G.V, (cutEdges G S).card < ∑ v ∈ S, η v →
      ∃ C : Finset G.V, C.Nonempty ∧ C ≠ univ ∧ Connected (induce G C) ∧
        (cutEdges G C).card < ∑ v ∈ C, η v := by
    intro S hviol
    let H := induce G S
    let comps : Finset (Finset G.V) :=
      (univ : Finset H.V).image fun u => (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : (comps : Set (Finset G.V)).PairwiseDisjoint id := by
      intro A hA B hB hne
      obtain ⟨u, _, rfl⟩ := mem_image.mp hA
      obtain ⟨v, _, rfl⟩ := mem_image.mp hB
      rcases comp_disjoint_or_eq H u v with heq | hdj
      · exact (hne (by rw [heq])).elim
      · exact disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hx1
          obtain ⟨b, hb, hab⟩ := mem_map.mp hx2
          exact disjoint_left.mp hdj ha (Subtype.ext hab.symm ▸ hb)
    have hcov : comps.biUnion id = S := by
      ext x
      simp only [mem_biUnion, id_eq, comps, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, hx⟩
        obtain ⟨y, _, rfl⟩ := mem_map.mp hx
        exact y.2
      · intro hx
        exact ⟨(comp H ⟨x, hx⟩).map ⟨Subtype.val, Subtype.val_injective⟩,
          ⟨⟨x, hx⟩, rfl⟩, mem_map.mpr ⟨⟨x, hx⟩, comp_self H ⟨x, hx⟩, rfl⟩⟩
    have hsum_eta : ∑ v ∈ S, η v = ∑ C ∈ comps, ∑ v ∈ C, η v := by
      rw [← hcov, sum_biUnion hdisj]; rfl
    have hcut_part : (cutEdges G S).card = ∑ C ∈ comps, (cutEdges G C).card := by
      -- Every edge in `cutEdges G C` (for `C ∈ comps`) cannot have its other end in `S` (else same comp!)
      have hcut_sub : ∀ C ∈ comps, cutEdges G C ⊆ cutEdges G S := by
        intro C hC e he
        obtain ⟨u, _, rfl⟩ := mem_image.mp hC
        simp only [cutEdges, mem_filter, mem_univ, true_and] at he ⊢
        by_cases hh : G.h e ∈ (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩
        · have ht : G.t e ∉ (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩ :=
            fun h => he (by simp [hh, h])
          obtain ⟨a, ha, haeq⟩ := mem_map.mp hh
          have hhS : G.h e ∈ S := haeq ▸ a.2
          have htS : G.t e ∉ S := by
            intro htS
            have hadj : Adj H a ⟨G.t e, htS⟩ :=
              ⟨⟨e, hhS, htS⟩, Or.inr ⟨rfl, Subtype.ext haeq.symm⟩⟩
            exact ht (mem_map.mpr ⟨⟨G.t e, htS⟩,
              (mem_comp_iff H).mpr (reach_trans H ((mem_comp_iff H).mp ha)
                (Relation.ReflTransGen.single hadj)), rfl⟩)
          simp [hhS, htS]
        · have ht : G.t e ∈ (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩ := by
            by_contra hnt; exact he (by simp [hh, hnt])
          obtain ⟨a, ha, haeq⟩ := mem_map.mp ht
          have htS : G.t e ∈ S := haeq ▸ a.2
          have hhS : G.h e ∉ S := by
            intro hhS
            have hadj : Adj H a ⟨G.h e, hhS⟩ :=
              ⟨⟨e, hhS, htS⟩, Or.inl ⟨Subtype.ext haeq.symm, rfl⟩⟩
            exact hh (mem_map.mpr ⟨⟨G.h e, hhS⟩,
              (mem_comp_iff H).mpr (reach_trans H ((mem_comp_iff H).mp ha)
                (Relation.ReflTransGen.single hadj)), rfl⟩)
          simp [hhS, htS]
      have hcut_disj : (comps : Set (Finset G.V)).PairwiseDisjoint (cutEdges G) := by
        intro A hA B hB hne
        simp only [Function.onFun, disjoint_left]
        intro e heA heB
        have heS := hcut_sub A hA heA
        simp only [cutEdges, mem_filter, mem_univ, true_and] at heA heB heS
        have hAsub : A ⊆ S := by rw [← hcov]; exact subset_biUnion_of_mem id hA
        have hBsub : B ⊆ S := by rw [← hcov]; exact subset_biUnion_of_mem id hB
        have hdjAB : Disjoint A B := hdisj hA hB hne
        by_cases hhS : G.h e ∈ S
        · have htS : G.t e ∉ S := fun h => heS (by simp [hhS, h])
          have htA : G.t e ∉ A := fun ht => htS (hAsub ht)
          have htB : G.t e ∉ B := fun ht => htS (hBsub ht)
          have hhA : G.h e ∈ A := by
            by_contra h; exact heA (by simp [h, htA])
          have hhB : G.h e ∈ B := by
            by_contra h; exact heB (by simp [h, htB])
          exact disjoint_left.mp hdjAB hhA hhB
        · have htS : G.t e ∈ S := by by_contra h; exact heS (by simp [hhS, h])
          have hhA : G.h e ∉ A := fun hh => hhS (hAsub hh)
          have hhB : G.h e ∉ B := fun hh => hhS (hBsub hh)
          have htA : G.t e ∈ A := by
            by_contra h; exact heA (by simp [h, hhA])
          have htB : G.t e ∈ B := by
            by_contra h; exact heB (by simp [h, hhB])
          exact disjoint_left.mp hdjAB htA htB
      have hcut_eq : comps.biUnion (cutEdges G) = cutEdges G S := by
        ext e
        simp only [mem_biUnion]
        constructor
        · rintro ⟨C, hC, he⟩; exact hcut_sub C hC he
        · intro heS
          simp only [cutEdges, mem_filter, mem_univ, true_and] at heS
          by_cases hhS : G.h e ∈ S
          · have htS : G.t e ∉ S := fun h => heS (by simp [hhS, h])
            have hhU : G.h e ∈ comps.biUnion id := hcov.symm ▸ hhS
            obtain ⟨C, hC, hhC⟩ := mem_biUnion.mp hhU
            change G.h e ∈ C at hhC
            have hCsub : C ⊆ S := by rw [← hcov]; exact subset_biUnion_of_mem id hC
            have htC : G.t e ∉ C := fun ht => htS (hCsub ht)
            exact ⟨C, hC, by simp [cutEdges, hhC, htC]⟩
          · have htS : G.t e ∈ S := by by_contra h; exact heS (by simp [hhS, h])
            have htU : G.t e ∈ comps.biUnion id := hcov.symm ▸ htS
            obtain ⟨C, hC, htC⟩ := mem_biUnion.mp htU
            change G.t e ∈ C at htC
            have hCsub : C ⊆ S := by rw [← hcov]; exact subset_biUnion_of_mem id hC
            have hhC : G.h e ∉ C := fun hh => hhS (hCsub hh)
            exact ⟨C, hC, by simp [cutEdges, htC, hhC]⟩
      rw [← hcut_eq, card_biUnion hcut_disj]
    rw [hsum_eta, hcut_part, Nat.cast_sum] at hviol
    have hex : ∃ C ∈ comps, ((cutEdges G C).card : ℤ) < ∑ v ∈ C, η v := by
      by_contra! hall
      exact hviol.not_ge (sum_le_sum hall)
    obtain ⟨C, hC, hCviol⟩ := hex
    obtain ⟨u, _, rfl⟩ := mem_image.mp hC
    have hCne : ((comp H u).map ⟨Subtype.val, Subtype.val_injective⟩).Nonempty :=
      ⟨u.1, mem_map.mpr ⟨u, comp_self H u, rfl⟩⟩
    have hCneU : (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩ ≠ univ := by
      intro heq
      rw [heq, hsum] at hCviol
      have : (0 : ℤ) ≤ ((cutEdges G univ).card : ℤ) := Nat.cast_nonneg _
      omega
    have hCconn : Connected (induce G ((comp H u).map ⟨Subtype.val, Subtype.val_injective⟩)) := by
      intro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨a', ha'm, rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb'm, rfl⟩ := mem_map.mp hb
      have hr := induced_comp_connected H u ⟨a', ha'm⟩ ⟨b', hb'm⟩
      have liftR : ∀ y : (induce H (comp H u)).V, Reach (induce H (comp H u)) ⟨a', ha'm⟩ y →
          Reach (induce G ((comp H u).map ⟨Subtype.val, Subtype.val_injective⟩))
            ⟨a'.1, mem_map.mpr ⟨a', ha'm, rfl⟩⟩ ⟨y.1.1, mem_map.mpr ⟨y.1, y.2, rfl⟩⟩ := by
        intro y hy
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ih =>
          apply Relation.ReflTransGen.tail ih
          rcases hpq with ⟨⟨⟨e, _, _⟩, _, _⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hte : G.t e = p.1.1 := congrArg (fun z => z.1.1) h1
            have hhe : G.h e = q.1.1 := congrArg (fun z => z.1.1) h2
            refine ⟨⟨e, hhe ▸ mem_map.mpr ⟨q.1, q.2, rfl⟩, hte ▸ mem_map.mpr ⟨p.1, p.2, rfl⟩⟩,
              Or.inl ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
          · have hte : G.t e = q.1.1 := congrArg (fun z => z.1.1) h1
            have hhe : G.h e = p.1.1 := congrArg (fun z => z.1.1) h2
            refine ⟨⟨e, hhe ▸ mem_map.mpr ⟨p.1, p.2, rfl⟩, hte ▸ mem_map.mpr ⟨q.1, q.2, rfl⟩⟩,
              Or.inr ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
      exact liftR ⟨b', hb'm⟩ hr
    exact ⟨_, hCne, hCneU, hCconn, hCviol⟩
  -- Now prove `∀ S, |∑ v ∈ S, η v| ≤ |cutEdges G S|` by contradiction.
  intro S
  by_contra hbad
  push Not at hbad
  -- Pick `T ∈ {S, Sᶜ}` with `∑ v ∈ T, η v > |cutEdges G T|`
  have hpos : ∃ T : Finset G.V, ((cutEdges G T).card : ℤ) < ∑ v ∈ T, η v := by
    rcases le_total 0 (∑ v ∈ S, η v) with h | h
    · rw [abs_of_nonneg h] at hbad; exact ⟨S, hbad⟩
    · rw [abs_of_nonpos h] at hbad
      refine ⟨Sᶜ, ?_⟩
      rw [cutEdges_compl]
      have hc := sum_add_sum_compl S η
      omega
  obtain ⟨T, hT⟩ := hpos
  obtain ⟨C, hCne, hCneU, hCconn, hCviol⟩ := find_conn T hT
  -- Now apply the same component decomposition to `Cᶜ` with `-η`!
  have hCcviol : ((cutEdges G Cᶜ).card : ℤ) < ∑ v ∈ Cᶜ, (-η v) := by
    rw [cutEdges_compl, sum_neg_distrib]
    have hc := sum_add_sum_compl C η
    omega
  -- Wait: one component `D` of `G[Cᶜ]` has `((cutEdges G D).card : ℤ) < ∑ v ∈ D, (-η v)` AND `IsBond G D`!
  let H := induce G Cᶜ
  let comps : Finset (Finset G.V) :=
    (univ : Finset H.V).image fun u => (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : (comps : Set (Finset G.V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨u, _, rfl⟩ := mem_image.mp hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hB
    rcases comp_disjoint_or_eq H u v with heq | hdj
    · exact (hne (by rw [heq])).elim
    · exact disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx1
        obtain ⟨b, hb, hab⟩ := mem_map.mp hx2
        exact disjoint_left.mp hdj ha (Subtype.ext hab.symm ▸ hb)
  have hcov : comps.biUnion id = Cᶜ := by
    ext x
    simp only [mem_biUnion, id_eq, comps, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, hx⟩
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact y.2
    · intro hx
      exact ⟨(comp H ⟨x, hx⟩).map ⟨Subtype.val, Subtype.val_injective⟩,
        ⟨⟨x, hx⟩, rfl⟩, mem_map.mpr ⟨⟨x, hx⟩, comp_self H ⟨x, hx⟩, rfl⟩⟩
  have hsum_neg : ∑ v ∈ Cᶜ, (-η v) = ∑ D ∈ comps, ∑ v ∈ D, (-η v) := by
    rw [← hcov, sum_biUnion hdisj]; rfl
  -- Same cut partition for `Cᶜ`
  have hcut_le : ∑ D ∈ comps, (cutEdges G D).card = (cutEdges G Cᶜ).card := by
    have hcut_sub : ∀ D ∈ comps, cutEdges G D ⊆ cutEdges G Cᶜ := by
      intro D hD e he
      obtain ⟨u, _, rfl⟩ := mem_image.mp hD
      simp only [cutEdges, mem_filter, mem_univ, true_and] at he ⊢
      by_cases hh : G.h e ∈ (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩
      · have ht : G.t e ∉ (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩ :=
          fun h => he (by simp [hh, h])
        obtain ⟨a, ha, haeq⟩ := mem_map.mp hh
        have hhS : G.h e ∈ Cᶜ := haeq ▸ a.2
        have htS : G.t e ∉ Cᶜ := by
          intro htS
          have hadj : Adj H a ⟨G.t e, htS⟩ :=
            ⟨⟨e, hhS, htS⟩, Or.inr ⟨rfl, Subtype.ext haeq.symm⟩⟩
          exact ht (mem_map.mpr ⟨⟨G.t e, htS⟩,
            (mem_comp_iff H).mpr (reach_trans H ((mem_comp_iff H).mp ha)
              (Relation.ReflTransGen.single hadj)), rfl⟩)
        simp [hhS, htS]
      · have ht : G.t e ∈ (comp H u).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          by_contra hnt; exact he (by simp [hh, hnt])
        obtain ⟨a, ha, haeq⟩ := mem_map.mp ht
        have htS : G.t e ∈ Cᶜ := haeq ▸ a.2
        have hhS : G.h e ∉ Cᶜ := by
          intro hhS
          have hadj : Adj H a ⟨G.h e, hhS⟩ :=
            ⟨⟨e, hhS, htS⟩, Or.inl ⟨Subtype.ext haeq.symm, rfl⟩⟩
          exact hh (mem_map.mpr ⟨⟨G.h e, hhS⟩,
            (mem_comp_iff H).mpr (reach_trans H ((mem_comp_iff H).mp ha)
              (Relation.ReflTransGen.single hadj)), rfl⟩)
        simp [hhS, htS]
    have hcut_disj : (comps : Set (Finset G.V)).PairwiseDisjoint (cutEdges G) := by
      intro A hA B hB hne
      simp only [Function.onFun, disjoint_left]
      intro e heA heB
      have heS := hcut_sub A hA heA
      simp only [cutEdges, mem_filter, mem_univ, true_and] at heA heB heS
      have hAsub : A ⊆ Cᶜ := by rw [← hcov]; exact subset_biUnion_of_mem id hA
      have hBsub : B ⊆ Cᶜ := by rw [← hcov]; exact subset_biUnion_of_mem id hB
      have hdjAB : Disjoint A B := hdisj hA hB hne
      by_cases hhS : G.h e ∈ Cᶜ
      · have htS : G.t e ∉ Cᶜ := fun h => heS (by simp [hhS, h])
        have htA : G.t e ∉ A := fun ht => htS (hAsub ht)
        have htB : G.t e ∉ B := fun ht => htS (hBsub ht)
        have hhA : G.h e ∈ A := by
          by_contra h; exact heA (by simp [h, htA])
        have hhB : G.h e ∈ B := by
          by_contra h; exact heB (by simp [h, htB])
        exact disjoint_left.mp hdjAB hhA hhB
      · have htS : G.t e ∈ Cᶜ := by by_contra h; exact heS (by simp [hhS, h])
        have hhA : G.h e ∉ A := fun hh => hhS (hAsub hh)
        have hhB : G.h e ∉ B := fun hh => hhS (hBsub hh)
        have htA : G.t e ∈ A := by
          by_contra h; exact heA (by simp [h, hhA])
        have htB : G.t e ∈ B := by
          by_contra h; exact heB (by simp [h, hhB])
        exact disjoint_left.mp hdjAB htA htB
    have hcut_eq : comps.biUnion (cutEdges G) = cutEdges G Cᶜ := by
      ext e
      simp only [mem_biUnion]
      constructor
      · rintro ⟨D, hD, he⟩; exact hcut_sub D hD he
      · intro heS
        simp only [cutEdges, mem_filter, mem_univ, true_and] at heS
        by_cases hhS : G.h e ∈ Cᶜ
        · have htS : G.t e ∉ Cᶜ := fun h => heS (by simp [hhS, h])
          have hhU : G.h e ∈ comps.biUnion id := hcov.symm ▸ hhS
          obtain ⟨D, hD, hhD⟩ := mem_biUnion.mp hhU
          change G.h e ∈ D at hhD
          have hDsub : D ⊆ Cᶜ := by rw [← hcov]; exact subset_biUnion_of_mem id hD
          have htD : G.t e ∉ D := fun ht => htS (hDsub ht)
          exact ⟨D, hD, by simp [cutEdges, hhD, htD]⟩
        · have htS : G.t e ∈ Cᶜ := by by_contra h; exact heS (by simp [hhS, h])
          have htU : G.t e ∈ comps.biUnion id := hcov.symm ▸ htS
          obtain ⟨D, hD, htD⟩ := mem_biUnion.mp htU
          change G.t e ∈ D at htD
          have hDsub : D ⊆ Cᶜ := by rw [← hcov]; exact subset_biUnion_of_mem id hD
          have hhD : G.h e ∉ D := fun hh => hhS (hDsub hh)
          exact ⟨D, hD, by simp [cutEdges, htD, hhD]⟩
    rw [← hcut_eq, card_biUnion hcut_disj]
  rw [hsum_neg, ← hcut_le, Nat.cast_sum] at hCcviol
  have hex : ∃ D ∈ comps, ((cutEdges G D).card : ℤ) < ∑ v ∈ D, (-η v) := by
    by_contra! hall
    exact hCcviol.not_ge (sum_le_sum hall)
  obtain ⟨D, hD, hDviol⟩ := hex
  obtain ⟨⟨w, hw⟩, _, rfl⟩ := mem_image.mp hD
  have hDbond : IsBond G ((comp H ⟨w, hw⟩).map ⟨Subtype.val, Subtype.val_injective⟩) :=
    bond_of_compl_comp G hconn hCne hCconn (mem_compl.mp hw)
  have hok := hbond _ hDbond
  rw [sum_neg_distrib] at hDviol
  have habs := neg_le_abs (∑ v ∈ (comp H ⟨w, hw⟩).map ⟨Subtype.val, Subtype.val_injective⟩, η v)
  omega

/-- Hakimi's boundary cut criterion (`lem:boundary-cut-test`). -/
theorem hakimi (hconn : Connected G) (η : G.V → ℤ) (hsum : ∑ v : G.V, η v = 0)
    (hpar : ∀ v : G.V, (η v - (deg G v : ℤ)) % 2 = 0)
    (hbond : ∀ S : Finset G.V, IsBond G S → |∑ v ∈ S, η v| ≤ (cutEdges G S).card) :
    ∃ o : G.E → Bool, ∀ v : G.V, bdyZ G o v = η v := by
  classical
  have hall := all_cuts_of_bonds G hconn η hsum hbond
  -- Note: `bdyZ G o v = d^-(v) - d^+(v)` (with `true` = `t → h`, `false` = `h → t`).
  -- Let `inDeg o v` = number of edges directed INTO `v`, so `bdyZ G o v = 2 * inDeg o v - deg G v`.
  let dirHead (o : G.E → Bool) (e : G.E) : G.V := if o e then G.h e else G.t e
  let dirTail (o : G.E → Bool) (e : G.E) : G.V := if o e then G.t e else G.h e
  let inDeg (o : G.E → Bool) (v : G.V) : ℤ :=
    ((univ.filter fun e : G.E => dirHead o e = v).card : ℤ)
  have hbdy_in (o : G.E → Bool) (v : G.V) :
      bdyZ G o v = 2 * inDeg o v - (deg G v : ℤ) := by
    have hdeg_eq : (deg G v : ℤ) = ∑ e : G.E,
        ((if G.h e = v then (1 : ℤ) else 0) + (if G.t e = v then 1 else 0)) := by
      have h1 : deg G v = ∑ e : G.E, ((if G.h e = v then 1 else 0) + (if G.t e = v then 1 else 0)) := by
        unfold deg cutEdges
        rw [card_filter]
        refine sum_congr rfl fun e _ => ?_
        have hne := G.loopless e
        by_cases hh : G.h e = v <;> by_cases ht : G.t e = v
        · exact (hne (ht.trans hh.symm)).elim
        · simp [hh, ht]
        · simp [hh, ht]
        · simp [hh, ht]
      rw [h1]; push_cast
      refine sum_congr rfl fun e _ => by split_ifs <;> simp
    have hin_eq : inDeg o v = ∑ e : G.E, if dirHead o e = v then (1 : ℤ) else 0 := by
      unfold inDeg; rw [card_filter]; push_cast
      refine sum_congr rfl fun e _ => by split_ifs <;> simp
    unfold bdyZ divg
    rw [hin_eq, hdeg_eq, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have hne := G.loopless e
    cases hoe : o e <;> simp only [dirHead, osgn, hoe, ↓reduceIte]
    · by_cases hh : G.h e = v <;> by_cases ht : G.t e = v
      · exact (hne (ht.trans hh.symm)).elim
      · simp [hh, ht]
      · simp [hh, ht]
      · simp [hh, ht]
    · by_cases hh : G.h e = v <;> by_cases ht : G.t e = v
      · exact (hne (ht.trans hh.symm)).elim
      · simp [hh, ht]
      · simp [hh, ht]
      · simp [hh, ht]
  let b (v : G.V) : ℤ := ((deg G v : ℤ) + η v) / 2
  have hb2 (v : G.V) : 2 * b v = (deg G v : ℤ) + η v := by
    have hp := hpar v
    unfold b
    omega
  have hb_sum : ∑ v : G.V, b v = (Fintype.card G.E : ℤ) := by
    have h2 : 2 * ∑ v : G.V, b v = ∑ v : G.V, ((deg G v : ℤ) + η v) := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => hb2 v
    rw [sum_add_distrib, hsum, add_zero] at h2
    have hdegU := sum_deg_eq_two_inner_add_cut G univ
    have hcutU : (cutEdges G univ).card = 0 := by
      rw [card_eq_zero]; ext e; simp [cutEdges]
    have hinnU : (innerEdges G univ).card = Fintype.card G.E := by
      simp [innerEdges]
    rw [hcutU, add_zero, hinnU] at hdegU
    have hdegUZ : (∑ v : G.V, (deg G v : ℤ)) = 2 * (Fintype.card G.E : ℤ) := by
      exact_mod_cast hdegU
    omega
  have hb_cut (S : Finset G.V) : ((innerEdges G S).card : ℤ) ≤ ∑ v ∈ S, b v := by
    have h2 : 2 * ∑ v ∈ S, b v = ∑ v ∈ S, ((deg G v : ℤ) + η v) := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => hb2 v
    rw [sum_add_distrib] at h2
    have hd := sum_deg_eq_two_inner_add_cut G S
    have hdZ : (∑ v ∈ S, (deg G v : ℤ)) = 2 * ((innerEdges G S).card : ℤ) + (cutEdges G S).card := by
      exact_mod_cast hd
    have hS := hall S
    have hneg := neg_le_abs (∑ v ∈ S, η v)
    omega
  -- Minimize `loss o = ∑ v, (inDeg o v - b v).toNat` over all orientations `o : G.E → Bool`.
  let loss (o : G.E → Bool) : ℕ := ∑ v : G.V, (inDeg o v - b v).toNat
  have hneO : (univ : Finset (G.E → Bool)).Nonempty := ⟨fun _ => true, mem_univ _⟩
  obtain ⟨o, _, hmin⟩ := exists_min_image univ loss hneO
  have hle : ∀ v : G.V, inDeg o v ≤ b v := by
    intro s
    by_contra! hs
    -- Flipping a single edge `e` in `o1` shifts `inDeg` by `-1` at `dirHead o1 e` and `+1` at `dirTail o1 e`.
    have hflip (o1 : G.E → Bool) (e : G.E) (v : G.V) :
        inDeg (Function.update o1 e (!o1 e)) v =
          inDeg o1 v - (if v = dirHead o1 e then 1 else 0) + (if v = dirTail o1 e then 1 else 0) := by
      have hin (o' : G.E → Bool) : inDeg o' v = ∑ e' : G.E, if dirHead o' e' = v then (1 : ℤ) else 0 := by
        unfold inDeg; rw [card_filter]; push_cast
        refine sum_congr rfl fun e' _ => by split_ifs <;> simp
      rw [hin, hin]
      have hterm : ∀ e' : G.E,
          (if dirHead (Function.update o1 e (!o1 e)) e' = v then (1 : ℤ) else 0) =
            (if dirHead o1 e' = v then (1 : ℤ) else 0) +
            if e' = e then ((if v = dirTail o1 e then (1 : ℤ) else 0) - (if v = dirHead o1 e then 1 else 0)) else 0 := by
        intro e'
        by_cases he' : e' = e
        · rw [he']
          have hdh : dirHead (Function.update o1 e (!o1 e)) e = dirTail o1 e := by
            simp only [dirHead, dirTail, Function.update_self]
            cases o1 e <;> rfl
          rw [hdh]
          simp only [eq_comm (a := dirTail o1 e), eq_comm (a := dirHead o1 e)]
          split_ifs <;> omega
        · have hdh : dirHead (Function.update o1 e (!o1 e)) e' = dirHead o1 e' := by
            simp only [dirHead, Function.update_of_ne he']
          rw [hdh, if_neg he', add_zero]
      simp_rw [hterm, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      ring
    -- Maximal transferable vertex set `R` starting from `{s}`:
    -- for every `y ∈ R`, we can shift 1 unit of in-degree from `s` to `y` without touching edges not inside `R`.
    let good (R : Finset G.V) : Prop :=
      s ∈ R ∧ ∀ y ∈ R, ∃ o' : G.E → Bool,
        (∀ v : G.V, inDeg o' v = inDeg o v - (if v = s then 1 else 0) + (if v = y then 1 else 0)) ∧
        (∀ e : G.E, dirHead o e ∉ R ∨ dirTail o e ∉ R → o' e = o e)
    let goodSets : Finset (Finset G.V) := univ.filter good
    have hs_good : {s} ∈ goodSets := by
      refine mem_filter.mpr ⟨mem_univ _, mem_singleton_self s, fun y hy => ?_⟩
      rw [mem_singleton.mp hy]
      exact ⟨o, fun v => by split_ifs <;> omega, fun _ _ => rfl⟩
    obtain ⟨R, hRmem, hRmax⟩ := exists_max_image goodSets Finset.card ⟨{s}, hs_good⟩
    obtain ⟨hsR, hRgood⟩ := (mem_filter.mp hRmem).2
    -- Every edge with `dirHead o e ∈ R` must also have `dirTail o e ∈ R` (otherwise `insert (dirTail o e) R` is good!).
    have hclosed : ∀ e : G.E, dirHead o e ∈ R → dirTail o e ∈ R := by
      intro e hhe
      by_contra hte
      let R' : Finset G.V := insert (dirTail o e) R
      have hR'good : R' ∈ goodSets := by
        refine mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hsR, fun y hy => ?_⟩
        rcases mem_insert.mp hy with rfl | hyR
        · obtain ⟨o1, ho1_deg, ho1_fix⟩ := hRgood (dirHead o e) hhe
          have ho1e : o1 e = o e := ho1_fix e (Or.inr hte)
          refine ⟨Function.update o1 e (!o1 e), fun v => ?_, fun e' he' => ?_⟩
          · rw [hflip o1 e v, ho1_deg v]
            have hdh : dirHead o1 e = dirHead o e := by simp [dirHead, ho1e]
            have hdt : dirTail o1 e = dirTail o e := by simp [dirTail, ho1e]
            rw [hdh, hdt]
            omega
          · have hne : e' ≠ e := by
              rintro rfl
              rcases he' with h | h
              · exact h (mem_insert_of_mem hhe)
              · exact h (mem_insert_self _ _)
            rw [Function.update_of_ne hne]
            exact ho1_fix e' (he'.imp (fun h hmem => h (mem_insert_of_mem hmem))
              (fun h hmem => h (mem_insert_of_mem hmem)))
        · obtain ⟨o1, ho1_deg, ho1_fix⟩ := hRgood y hyR
          exact ⟨o1, ho1_deg, fun e' he' => ho1_fix e' (he'.imp (fun h hmem => h (mem_insert_of_mem hmem))
            (fun h hmem => h (mem_insert_of_mem hmem)))⟩
      have hcard_lt : R.card < R'.card := by
        rw [card_insert_of_notMem hte]; omega
      exact hcard_lt.not_ge (hRmax R' hR'good)
    have hex_t : ∃ t ∈ R, inDeg o t < b t := by
      by_contra! hallR
      have hsum_in : ∑ v ∈ R, inDeg o v ≤ ((innerEdges G R).card : ℤ) := by
        have h1 : ∑ v ∈ R, inDeg o v = ((univ.filter fun e : G.E => dirHead o e ∈ R).card : ℤ) := by
          simp_rw [inDeg]
          rw [← Nat.cast_sum]
          congr 1
          rw [← card_biUnion]
          · congr 1; ext e; simp
          · intro x _ y _ hxy
            simp only [Function.onFun, disjoint_left]
            intro e hex hey
            exact hxy ((mem_filter.mp hex).2.symm.trans (mem_filter.mp hey).2)
        rw [h1]
        have hsub : univ.filter (fun e : G.E => dirHead o e ∈ R) ⊆ innerEdges G R := by
          intro e he
          have hhe : dirHead o e ∈ R := (mem_filter.mp he).2
          have hte : dirTail o e ∈ R := hclosed e hhe
          simp only [innerEdges, mem_filter, mem_univ, true_and]
          cases hoe : o e <;> simp only [dirHead, dirTail, hoe, ↓reduceIte] at hhe hte
          · exact ⟨hte, hhe⟩
          · exact ⟨hhe, hte⟩
        exact_mod_cast card_le_card hsub
      have hgt : ∑ v ∈ R, b v < ∑ v ∈ R, inDeg o v :=
        sum_lt_sum (fun v hv => hallR v hv) ⟨s, hsR, hs⟩
      linarith [hb_cut R]
    obtain ⟨t, htR, htlt⟩ := hex_t
    obtain ⟨o', ho', _⟩ := hRgood t htR
    have hlt_loss : loss o' < loss o := by
      unfold loss
      apply sum_lt_sum
      · intro v _
        have hv := ho' v
        by_cases hvs : v = s
        · rw [hvs] at hv ⊢
          by_cases hst : s = t
          · rw [hst] at hv ⊢; omega
          · simp only [if_true, if_neg hst] at hv; omega
        · by_cases hvt : v = t
          · rw [hvt] at hv ⊢; simp only [if_neg (hvt ▸ hvs), if_true] at hv; omega
          · simp only [if_neg hvs, if_neg hvt] at hv; omega
      · refine ⟨s, mem_univ _, ?_⟩
        have hv := ho' s
        have hst : s ≠ t := by rintro rfl; omega
        simp only [if_true, if_neg hst] at hv
        omega
    exact hlt_loss.not_ge (hmin o' (mem_univ _))
  -- Now `inDeg o v ≤ b v` for all `v`, and both sum to `Fintype.card G.E`, so equality holds!
  have hsum_in : ∑ v : G.V, inDeg o v = (Fintype.card G.E : ℤ) := by
    simp_rw [inDeg]
    rw [← Nat.cast_sum]
    congr 1
    rw [← card_biUnion]
    · have : (univ.biUnion fun v : G.V => univ.filter fun e : G.E => dirHead o e = v) = univ := by
        ext e; simp
      rw [this, card_univ]
    · intro x _ y _ hxy
      simp only [Function.onFun, disjoint_left]
      intro e hex hey
      exact hxy ((mem_filter.mp hex).2.symm.trans (mem_filter.mp hey).2)
  have heq_b : ∀ v : G.V, inDeg o v = b v := by
    intro v
    have hzero : ∑ w : G.V, (b w - inDeg o w) = 0 := by
      rw [sum_sub_distrib, hb_sum, hsum_in, sub_self]
    have hnn : ∀ w ∈ (univ : Finset G.V), 0 ≤ b w - inDeg o w :=
      fun w _ => sub_nonneg.mpr (hle w)
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp hzero v (mem_univ v)
    omega
  refine ⟨o, fun v => ?_⟩
  rw [hbdy_in, heq_b, hb2]
  omega

end BasicGraph

section SpanningTreeAndCycleSpace

open Matrix

variable (G : MGraph)

/-- The finite set of connected components of `G`. -/
noncomputable def compsFinset : Finset (Finset G.V) := by
  classical
  exact (univ : Finset G.V).image (comp G)

/-- Number of connected components of `G`. -/
noncomputable def numComps : ℕ := (compsFinset G).card

lemma mem_compsFinset_iff {X : Finset G.V} : X ∈ compsFinset G ↔ ∃ u : G.V, comp G u = X := by
  classical
  simp [compsFinset]

lemma compsFinset_pairwiseDisjoint :
    (compsFinset G : Set (Finset G.V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨u, rfl⟩ := (mem_compsFinset_iff G).mp hA
  obtain ⟨v, rfl⟩ := (mem_compsFinset_iff G).mp hB
  rcases comp_disjoint_or_eq G u v with heq | hdj
  · exact (hne heq).elim
  · exact hdj

lemma compsFinset_biUnion : (compsFinset G).biUnion id = univ := by
  ext v
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact ⟨comp G v, (mem_compsFinset_iff G).mpr ⟨v, rfl⟩, comp_self G v⟩

lemma compsFinset_nonempty_mem {X : Finset G.V} (hX : X ∈ compsFinset G) : X.Nonempty := by
  obtain ⟨u, rfl⟩ := (mem_compsFinset_iff G).mp hX
  exact ⟨u, comp_self G u⟩

lemma numComps_ge_one [Nonempty G.V] : 1 ≤ numComps G := by
  obtain ⟨u⟩ := ‹Nonempty G.V›
  exact Finset.card_pos.mpr ⟨comp G u, (mem_compsFinset_iff G).mpr ⟨u, rfl⟩⟩

lemma numComps_eq_one_iff [Nonempty G.V] : numComps G = 1 ↔ Connected G := by
  obtain ⟨u0⟩ := ‹Nonempty G.V›
  constructor
  · intro h1 u v
    unfold numComps at h1
    have hmem0 : comp G u0 ∈ compsFinset G := (mem_compsFinset_iff G).mpr ⟨u0, rfl⟩
    have hmemu : comp G u ∈ compsFinset G := (mem_compsFinset_iff G).mpr ⟨u, rfl⟩
    have hmemv : comp G v ∈ compsFinset G := (mem_compsFinset_iff G).mpr ⟨v, rfl⟩
    have hequ : comp G u = comp G u0 := Finset.card_le_one_iff.mp (le_of_eq h1) hmemu hmem0
    have heqv : comp G v = comp G u0 := Finset.card_le_one_iff.mp (le_of_eq h1) hmemv hmem0
    have hu : u ∈ comp G u0 := hequ ▸ comp_self G u
    have hv : v ∈ comp G u0 := heqv ▸ comp_self G v
    exact reach_trans G (reach_symm G ((mem_comp_iff G).mp hu)) ((mem_comp_iff G).mp hv)
  · intro hconn
    have heq : compsFinset G = {univ} := by
      ext X
      rw [mem_compsFinset_iff, mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩
        ext v; simp [mem_comp_iff, hconn u v]
      · rintro rfl
        refine ⟨u0, ?_⟩
        ext v; simp [mem_comp_iff, hconn u0 v]
    unfold numComps
    rw [heq, card_singleton]

lemma numComps_subEdges_empty : numComps (subEdges G ∅) = Fintype.card G.V := by
  classical
  have hcomp (u : G.V) : comp (subEdges G ∅) u = {u} := by
    ext v
    rw [mem_comp_iff, mem_singleton]
    constructor
    · intro h
      induction h with
      | refl => rfl
      | @tail x y _ hxy _ =>
        rcases hxy with ⟨⟨e, he⟩, _⟩
        exact (notMem_empty e he).elim
    · rintro rfl; exact Relation.ReflTransGen.refl
  have himg : compsFinset (subEdges G ∅) = (univ : Finset G.V).image (fun u => ({u} : Finset G.V)) := by
    ext X
    rw [mem_compsFinset_iff, mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, mem_univ u, (hcomp u).symm⟩
    · rintro ⟨u, _, rfl⟩; exact ⟨u, hcomp u⟩
  unfold numComps
  rw [himg, card_image_of_injective _ singleton_injective, card_univ]

lemma reach_subEdges_mono {F₁ F₂ : Finset G.E} (hsub : F₁ ⊆ F₂) {u v : G.V}
    (h : Reach (subEdges G F₁) u v) : Reach (subEdges G F₂) u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    apply Relation.ReflTransGen.tail ih
    rcases hxy with ⟨⟨e, he⟩, hdir⟩
    exact ⟨⟨e, hsub he⟩, hdir⟩

lemma reach_subEdges_univ_iff {u v : G.V} : Reach (subEdges G univ) u v ↔ Reach G u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨⟨e, _⟩, hdir⟩
      exact Relation.ReflTransGen.tail ih ⟨e, hdir⟩
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨e, hdir⟩
      exact Relation.ReflTransGen.tail ih ⟨⟨e, mem_univ e⟩, hdir⟩

lemma reach_subEdges_insert_iff (F : Finset G.E) (e : G.E) (u v : G.V) :
    Reach (subEdges G (insert e F)) u v ↔
      Reach (subEdges G F) u v ∨
      (Reach (subEdges G F) u (G.t e) ∧ Reach (subEdges G F) (G.h e) v) ∨
      (Reach (subEdges G F) u (G.h e) ∧ Reach (subEdges G F) (G.t e) v) := by
  have hsub : F ⊆ insert e F := subset_insert e F
  have hadj_th : Adj (subEdges G (insert e F)) (G.t e) (G.h e) :=
    ⟨⟨e, mem_insert_self e F⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hadj_ht : Adj (subEdges G (insert e F)) (G.h e) (G.t e) :=
    ⟨⟨e, mem_insert_self e F⟩, Or.inr ⟨rfl, rfl⟩⟩
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨⟨e', he'⟩, hdir⟩
      rcases mem_insert.mp he' with rfl | he'F
      · rcases hdir with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · dsimp only [subEdges] at hx hy
          rw [← hx] at ih; rw [← hy]
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
        · dsimp only [subEdges] at hx hy
          rw [← hx] at ih; rw [← hy]
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      · have hstep : Adj (subEdges G F) x y := ⟨⟨e', he'F⟩, hdir⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.ReflTransGen.tail h1 hstep)
        · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.tail h2 hstep⟩)
        · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hstep⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_subEdges_mono G hsub h
    · exact reach_trans _ (reach_subEdges_mono G hsub h1)
        (reach_trans _ (Relation.ReflTransGen.single hadj_th) (reach_subEdges_mono G hsub h2))
    · exact reach_trans _ (reach_subEdges_mono G hsub h1)
        (reach_trans _ (Relation.ReflTransGen.single hadj_ht) (reach_subEdges_mono G hsub h2))

lemma numComps_insert_same (F : Finset G.E) (e : G.E)
    (hreach : Reach (subEdges G F) (G.t e) (G.h e)) :
    numComps (subEdges G (insert e F)) = numComps (subEdges G F) := by
  have hcomp : ∀ u : G.V, comp (subEdges G (insert e F)) u = comp (subEdges G F) u := by
    intro u
    ext v
    rw [mem_comp_iff, mem_comp_iff, reach_subEdges_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact reach_trans _ h1 (reach_trans _ hreach h2)
      · exact reach_trans _ h1 (reach_trans _ (reach_symm _ hreach) h2)
    · exact Or.inl
  have heq : compsFinset (subEdges G (insert e F)) = compsFinset (subEdges G F) := by
    ext X
    rw [mem_compsFinset_iff, mem_compsFinset_iff]
    simp_rw [hcomp]
  unfold numComps
  rw [heq]

lemma numComps_insert_diff (F : Finset G.E) (e : G.E)
    (hreach : ¬ Reach (subEdges G F) (G.t e) (G.h e)) :
    numComps (subEdges G (insert e F)) + 1 = numComps (subEdges G F) := by
  let C1 : Finset G.V := comp (subEdges G F) (G.t e)
  let C2 : Finset G.V := comp (subEdges G F) (G.h e)
  have hne12 : C1 ≠ C2 := by
    intro heq
    have hh : G.h e ∈ C1 := heq ▸ comp_self (subEdges G F) (G.h e)
    exact hreach ((mem_comp_iff _).mp hh)
  have hcomp_in : ∀ u ∈ C1 ∪ C2, comp (subEdges G (insert e F)) u = C1 ∪ C2 := by
    intro u hu
    ext v
    rw [mem_comp_iff, reach_subEdges_insert_iff, mem_union, mem_comp_iff, mem_comp_iff]
    rcases mem_union.mp hu with hu1 | hu2
    · have hut : Reach (subEdges G F) u (G.t e) := reach_symm _ ((mem_comp_iff _).mp hu1)
      constructor
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl (reach_trans _ (reach_symm _ hut) h)
        · exact Or.inr h2
        · exact (hreach (reach_trans _ (reach_symm _ hut) h1)).elim
      · rintro (hv1 | hv2)
        · exact Or.inl (reach_trans _ hut hv1)
        · exact Or.inr (Or.inl ⟨hut, hv2⟩)
    · have huh : Reach (subEdges G F) u (G.h e) := reach_symm _ ((mem_comp_iff _).mp hu2)
      constructor
      · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact Or.inr (reach_trans _ (reach_symm _ huh) h)
        · exact (hreach (reach_symm _ (reach_trans _ (reach_symm _ huh) h1))).elim
        · exact Or.inl h2
      · rintro (hv1 | hv2)
        · exact Or.inr (Or.inr ⟨huh, hv1⟩)
        · exact Or.inl (reach_trans _ huh hv2)
  have hcomp_out : ∀ u ∉ C1 ∪ C2, comp (subEdges G (insert e F)) u = comp (subEdges G F) u := by
    intro u hu
    ext v
    rw [mem_comp_iff, reach_subEdges_insert_iff, mem_comp_iff]
    have hnot1 : ¬ Reach (subEdges G F) u (G.t e) := fun h =>
      hu (mem_union_left _ ((mem_comp_iff _).mpr (reach_symm _ h)))
    have hnot2 : ¬ Reach (subEdges G F) u (G.h e) := fun h =>
      hu (mem_union_right _ ((mem_comp_iff _).mpr (reach_symm _ h)))
    tauto
  have hnotmem : C1 ∪ C2 ∉ compsFinset (subEdges G F) := by
    intro hmem
    obtain ⟨w, hw⟩ := (mem_compsFinset_iff _).mp hmem
    have ht : G.t e ∈ comp (subEdges G F) w := hw.symm ▸ mem_union_left _ (comp_self _ _)
    have hh : G.h e ∈ comp (subEdges G F) w := hw.symm ▸ mem_union_right _ (comp_self _ _)
    exact hreach (reach_trans _ (reach_symm _ ((mem_comp_iff _).mp ht)) ((mem_comp_iff _).mp hh))
  have heq_set : compsFinset (subEdges G (insert e F)) =
      insert (C1 ∪ C2) (((compsFinset (subEdges G F)).erase C1).erase C2) := by
    ext X
    rw [mem_compsFinset_iff, mem_insert, mem_erase, mem_erase, mem_compsFinset_iff]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : u ∈ C1 ∪ C2
      · exact Or.inl (hcomp_in u hu)
      · rw [hcomp_out u hu]
        refine Or.inr ⟨?_, ?_, u, rfl⟩
        · intro heq
          exact hu (mem_union_right _ (heq ▸ comp_self (subEdges G F) u))
        · intro heq
          exact hu (mem_union_left _ (heq ▸ comp_self (subEdges G F) u))
    · rintro (rfl | ⟨hne2, hne1, u, rfl⟩)
      · exact ⟨G.t e, hcomp_in (G.t e) (mem_union_left _ (comp_self _ _))⟩
      · have hu : u ∉ C1 ∪ C2 := by
          intro h
          rcases mem_union.mp h with h1 | h2
          · exact hne1 (comp_eq_of_mem _ h1)
          · exact hne2 (comp_eq_of_mem _ h2)
        exact ⟨u, hcomp_out u hu⟩
  have hC1mem : C1 ∈ compsFinset (subEdges G F) := (mem_compsFinset_iff _).mpr ⟨G.t e, rfl⟩
  have hC2mem : C2 ∈ (compsFinset (subEdges G F)).erase C1 :=
    mem_erase.mpr ⟨hne12.symm, (mem_compsFinset_iff _).mpr ⟨G.h e, rfl⟩⟩
  have hnotmem' : C1 ∪ C2 ∉ ((compsFinset (subEdges G F)).erase C1).erase C2 :=
    fun h => hnotmem (erase_subset _ _ (erase_subset _ _ h))
  unfold numComps
  rw [heq_set, card_insert_of_notMem hnotmem', card_erase_of_mem hC2mem, card_erase_of_mem hC1mem]
  have hge2 : 2 ≤ (compsFinset (subEdges G F)).card := by
    have hsub : ({C1, C2} : Finset (Finset G.V)) ⊆ compsFinset (subEdges G F) := by
      intro X hX
      rcases mem_insert.mp hX with rfl | hX2
      · exact hC1mem
      · rw [mem_singleton.mp hX2]; exact (mem_compsFinset_iff _).mpr ⟨G.h e, rfl⟩
    calc 2 = ({C1, C2} : Finset (Finset G.V)).card := (card_pair hne12).symm
      _ ≤ (compsFinset (subEdges G F)).card := card_le_card hsub
  omega

/-- Every connected graph has a spanning tree `T` of size `|V| - 1` where every `e ∈ T` is a bridge of `T`. -/
lemma exists_spanning_tree [Nonempty G.V] (hconn : Connected G) :
    ∃ T : Finset G.E, Connected (subEdges G T) ∧ T.card + 1 = Fintype.card G.V ∧
      ∀ e ∈ T, ¬ Reach (subEdges G (T.erase e)) (G.t e) (G.h e) := by
  classical
  let connSets : Finset (Finset G.E) := univ.filter fun F => Connected (subEdges G F)
  have huniv_mem : (univ : Finset G.E) ∈ connSets := by
    refine mem_filter.mpr ⟨mem_univ _, fun u v => (reach_subEdges_univ_iff G).mpr (hconn u v)⟩
  obtain ⟨T, hTmem, hTmin⟩ := exists_min_image connSets Finset.card ⟨univ, huniv_mem⟩
  have hTconn : Connected (subEdges G T) := (mem_filter.mp hTmem).2
  have hbridge : ∀ e ∈ T, ¬ Reach (subEdges G (T.erase e)) (G.t e) (G.h e) := by
    intro e he hreach
    have hnc : numComps (subEdges G (T.erase e)) = 1 := by
      have hsame := numComps_insert_same G (T.erase e) e hreach
      rw [insert_erase he] at hsame
      rw [← hsame, (numComps_eq_one_iff _).mpr hTconn]
    have hc : Connected (subEdges G (T.erase e)) := (numComps_eq_one_iff _).mp hnc
    have hmem : T.erase e ∈ connSets := mem_filter.mpr ⟨mem_univ _, hc⟩
    have hle := hTmin (T.erase e) hmem
    have hlt : (T.erase e).card < T.card := card_erase_lt_of_mem he
    omega
  have hformula : ∀ F : Finset G.E, F ⊆ T → numComps (subEdges G F) + F.card = Fintype.card G.V := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      rw [numComps_subEdges_empty, card_empty, add_zero]
    | @insert e F heF ih =>
      intro hsub
      have heT : e ∈ T := hsub (mem_insert_self e F)
      have hFsub : F ⊆ T.erase e := fun x hx =>
        mem_erase.mpr ⟨fun hxe => heF (hxe ▸ hx), hsub (mem_insert_of_mem hx)⟩
      have hFsubT : F ⊆ T := hFsub.trans (erase_subset e T)
      have hnotr : ¬ Reach (subEdges G F) (G.t e) (G.h e) := fun hr =>
        hbridge e heT (reach_subEdges_mono G hFsub hr)
      have hdiff := numComps_insert_diff G F e hnotr
      have hih := ih hFsubT
      rw [card_insert_of_notMem heF]
      omega
  have hTcard := hformula T Subset.rfl
  rw [(numComps_eq_one_iff _).mpr hTconn] at hTcard
  exact ⟨T, hTconn, by omega, hbridge⟩

/-- Routing any zero-sum vertex boundary along a connected edge subset `T` over any commutative ring `R`. -/
lemma tree_routing {R : Type*} [CommRing R] {T : Finset G.E} (hconn : Connected (subEdges G T))
    (b : G.V → R) (hsum : ∑ v : G.V, b v = 0) :
    ∃ a : G.E → R, (∀ e ∉ T, a e = 0) ∧ ∀ v : G.V, divg G a v = b v := by
  classical
  by_cases hne : Nonempty G.V
  · obtain ⟨r⟩ := hne
    have hsingle : ∀ u : G.V, ∃ a : G.E → R, (∀ e ∉ T, a e = 0) ∧
        ∀ v : G.V, divg G a v = (if v = u then (1 : R) else 0) - (if v = r then 1 else 0) := by
      intro u
      have hr : Reach (subEdges G T) r u := hconn r u
      induction hr with
      | refl =>
        exact ⟨0, fun _ _ => rfl, fun v => by simp [divg]⟩
      | @tail x y _ hxy ih =>
        obtain ⟨a, ha_supp, ha_div⟩ := ih
        rcases hxy with ⟨⟨e, heT⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · dsimp only [subEdges] at h1 h2
          refine ⟨fun e' => a e' + if e' = e then (1 : R) else 0, ?_, ?_⟩
          · intro e' he'
            have hne_e : e' ≠ e := fun heq => he' (heq ▸ heT)
            simp [ha_supp e' he', hne_e]
          · intro v
            have hlin : divg G (fun e' => a e' + if e' = e then (1 : R) else 0) v =
                divg G a v + divg G (fun e' => if e' = e then (1 : R) else 0) v := by
              unfold divg; rw [← sum_add_distrib]
              refine sum_congr rfl fun e' _ => by split_ifs <;> ring
            rw [hlin, ha_div v]
            have hunit : divg G (fun e' => if e' = e then (1 : R) else 0) v =
                (if y = v then (1 : R) else 0) - (if x = v then 1 else 0) := by
              unfold divg
              rw [sum_sub_distrib]
              have hA : (∑ e' : G.E, if G.h e' = v then (if e' = e then (1 : R) else 0) else 0) =
                  if y = v then 1 else 0 := by
                rw [Finset.sum_eq_single e]
                · simp [h2]
                · intro e' _ hne'; simp [hne']
                · intro h; exact (h (mem_univ e)).elim
              have hB : (∑ e' : G.E, if G.t e' = v then (if e' = e then (1 : R) else 0) else 0) =
                  if x = v then 1 else 0 := by
                rw [Finset.sum_eq_single e]
                · simp [h1]
                · intro e' _ hne'; simp [hne']
                · intro h; exact (h (mem_univ e)).elim
              rw [hA, hB]
            rw [hunit]
            simp only [eq_comm (a := x), eq_comm (a := y)]
            by_cases hvx : v = x <;> by_cases hvy : v = y <;> simp [hvx, hvy]
        · dsimp only [subEdges] at h1 h2
          refine ⟨fun e' => a e' - if e' = e then (1 : R) else 0, ?_, ?_⟩
          · intro e' he'
            have hne_e : e' ≠ e := fun heq => he' (heq ▸ heT)
            simp [ha_supp e' he', hne_e]
          · intro v
            have hlin : divg G (fun e' => a e' - if e' = e then (1 : R) else 0) v =
                divg G a v - divg G (fun e' => if e' = e then (1 : R) else 0) v := by
              unfold divg; rw [← sum_sub_distrib]
              refine sum_congr rfl fun e' _ => by split_ifs <;> ring
            rw [hlin, ha_div v]
            have hunit : divg G (fun e' => if e' = e then (1 : R) else 0) v =
                (if x = v then (1 : R) else 0) - (if y = v then 1 else 0) := by
              unfold divg
              rw [sum_sub_distrib]
              have hA : (∑ e' : G.E, if G.h e' = v then (if e' = e then (1 : R) else 0) else 0) =
                  if x = v then 1 else 0 := by
                rw [Finset.sum_eq_single e]
                · simp [h2]
                · intro e' _ hne'; simp [hne']
                · intro h; exact (h (mem_univ e)).elim
              have hB : (∑ e' : G.E, if G.t e' = v then (if e' = e then (1 : R) else 0) else 0) =
                  if y = v then 1 else 0 := by
                rw [Finset.sum_eq_single e]
                · simp [h1]
                · intro e' _ hne'; simp [hne']
                · intro h; exact (h (mem_univ e)).elim
              rw [hA, hB]
            rw [hunit]
            simp only [eq_comm (a := x), eq_comm (a := y)]
            by_cases hvx : v = x <;> by_cases hvy : v = y <;> simp [hvx, hvy]
    choose au hau_supp hau_div using hsingle
    refine ⟨fun e => ∑ u : G.V, b u * au u e, ?_, ?_⟩
    · intro e he
      exact sum_eq_zero fun u _ => by rw [hau_supp u e he, mul_zero]
    · intro v
      have hlin : divg G (fun e => ∑ u : G.V, b u * au u e) v =
          ∑ u : G.V, b u * divg G (au u) v := by
        unfold divg
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        by_cases hh : G.h e = v <;> by_cases ht : G.t e = v <;>
          simp [hh, ht]
      rw [hlin]
      simp_rw [hau_div, mul_sub, sum_sub_distrib]
      have h1 : (∑ u : G.V, b u * if v = u then (1 : R) else 0) = b v := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ hne'; simp [hne'.symm]
        · intro h; exact (h (mem_univ v)).elim
      have h2 : (∑ u : G.V, b u * if v = r then (1 : R) else 0) = 0 := by
        by_cases hvr : v = r
        · simp [hvr, hsum]
        · simp [hvr]
      rw [h1, h2, sub_zero]
  · refine ⟨0, fun _ _ => rfl, fun v => (hne ⟨v⟩).elim⟩

/-- Real divergence linear map `divgLin : (G.E → ℝ) →ₗ[ℝ] (G.V → ℝ)`. -/
def divgLin : (G.E → ℝ) →ₗ[ℝ] (G.V → ℝ) where
  toFun := divg G
  map_add' x y := by
    ext v; simp only [Pi.add_apply]; unfold divg; rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    unfold divg; rw [mul_sum]
    refine sum_congr rfl fun e _ => by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Component sum linear map `(G.V → ℝ) →ₗ[ℝ] (compsFinset G → ℝ)`. -/
noncomputable def compSumLin : (G.V → ℝ) →ₗ[ℝ] ({X : Finset G.V // X ∈ compsFinset G} → ℝ) where
  toFun b C := ∑ v ∈ C.1, b v
  map_add' x y := by ext C; exact sum_add_distrib
  map_smul' c x := by
    ext C; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]

lemma range_divgLin_eq_ker_compSumLin :
    LinearMap.range (divgLin G) = LinearMap.ker (compSumLin G) := by
  classical
  ext b
  simp only [LinearMap.mem_range, LinearMap.mem_ker, divgLin, compSumLin, LinearMap.coe_mk,
    AddHom.coe_mk]
  constructor
  · rintro ⟨a, rfl⟩
    ext ⟨X, hX⟩
    obtain ⟨u, rfl⟩ := (mem_compsFinset_iff G).mp hX
    rw [cut_balance_cutEdges G a (comp G u), cutEdges_comp_eq_empty G u, sum_empty]
    rfl
  · intro hb0
    have hcomp_sum : ∀ C : {X : Finset G.V // X ∈ compsFinset G}, ∑ v ∈ C.1, b v = 0 :=
      fun C => congrFun hb0 C
    -- Route `b` separately on each induced component `induce G C.1`!
    have hroute : ∀ C : {X : Finset G.V // X ∈ compsFinset G},
        ∃ a : (induce G C.1).E → ℝ, ∀ v : (induce G C.1).V, divg (induce G C.1) a v = b v.1 := by
      intro C
      obtain ⟨u, hu⟩ := (mem_compsFinset_iff G).mp C.2
      have hconnC : Connected (induce G C.1) := hu ▸ induced_comp_connected G u
      have hconnU : Connected (subEdges (induce G C.1) univ) :=
        fun x y => (reach_subEdges_univ_iff _).mpr (hconnC x y)
      have hsumC : ∑ v : (induce G C.1).V, b v.1 = 0 := by
        rw [← hcomp_sum C]
        exact sum_coe_sort C.1 b
      obtain ⟨a, _, ha⟩ := tree_routing (induce G C.1) hconnU (fun v => b v.1) hsumC
      exact ⟨a, ha⟩
    choose aC haC using hroute
    let aG (e : G.E) : ℝ :=
      ∑ C : {X : Finset G.V // X ∈ compsFinset G},
        if h : G.h e ∈ C.1 ∧ G.t e ∈ C.1 then aC C ⟨e, h⟩ else 0
    refine ⟨aG, ?_⟩
    ext v
    let Cv : {X : Finset G.V // X ∈ compsFinset G} :=
      ⟨comp G v, (mem_compsFinset_iff G).mpr ⟨v, rfl⟩⟩
    rw [← haC Cv ⟨v, comp_self G v⟩]
    unfold divg
    have hsplit : ∑ e : G.E,
        ((if G.h e = v then aG e else 0) - (if G.t e = v then aG e else 0)) =
        ∑ e ∈ univ.filter (fun e : G.E => G.h e ∈ Cv.1 ∧ G.t e ∈ Cv.1),
          ((if G.h e = v then aG e else 0) - (if G.t e = v then aG e else 0)) := by
      rw [← sum_subset (subset_univ _)]
      intro e _ hnot
      simp only [mem_filter, mem_univ, true_and] at hnot
      have hnh : G.h e ≠ v := by
        intro hh
        apply hnot
        refine ⟨hh ▸ comp_self G v, ?_⟩
        rw [mem_comp_iff]
        exact Relation.ReflTransGen.single ⟨e, Or.inr ⟨rfl, hh⟩⟩
      have hnt : G.t e ≠ v := by
        intro ht
        apply hnot
        refine ⟨?_, ht ▸ comp_self G v⟩
        rw [mem_comp_iff]
        exact Relation.ReflTransGen.single ⟨e, Or.inl ⟨ht, rfl⟩⟩
      simp [hnh, hnt]
    rw [hsplit]
    symm
    refine sum_nbij (fun e : (induce G Cv.1).E => e.1) ?_ ?_ ?_ ?_
    · intro e _; exact mem_filter.mpr ⟨mem_univ _, e.2⟩
    · intro e1 _ e2 _ heq; exact Subtype.ext heq
    · intro e he
      have h2 := (mem_filter.mp he).2
      exact ⟨⟨e, h2⟩, mem_univ _, rfl⟩
    · intro e _
      have hval : aG e.1 = aC Cv e := by
        unfold aG
        rw [Finset.sum_eq_single Cv]
        · rw [dif_pos e.2]
        · intro C _ hne
          have hnot : ¬ (G.h e.1 ∈ C.1 ∧ G.t e.1 ∈ C.1) := fun h =>
            disjoint_left.mp (compsFinset_pairwiseDisjoint G Cv.2 C.2
              (fun heq => hne (Subtype.ext heq.symm))) e.2.1 h.1
          rw [dif_neg hnot]
        · intro h; exact (h (mem_univ Cv)).elim
      rw [hval]
      simp [induce, Subtype.ext_iff]

lemma surjective_compSumLin : Function.Surjective (compSumLin G) := by
  classical
  intro c
  have hrep : ∀ C : {X : Finset G.V // X ∈ compsFinset G}, ∃ v : G.V, v ∈ C.1 :=
    fun C => compsFinset_nonempty_mem G C.2
  choose rep hrep_mem using hrep
  refine ⟨fun v => ∑ C : {X : Finset G.V // X ∈ compsFinset G}, if v = rep C then c C else 0, ?_⟩
  ext C0
  simp only [compSumLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_comm]
  rw [Finset.sum_eq_single C0]
  · rw [Finset.sum_eq_single (rep C0)]
    · simp
    · intro v _ hne; simp [hne]
    · intro h; exact (h (hrep_mem C0)).elim
  · intro C _ hne
    refine sum_eq_zero fun v hv => ?_
    have hvn : v ≠ rep C := by
      rintro rfl
      have hdj := compsFinset_pairwiseDisjoint G C0.2 C.2 (fun heq => hne (Subtype.ext heq.symm))
      exact disjoint_left.mp hdj hv (hrep_mem C)
    simp [hvn]
  · intro h; exact (h (mem_univ C0)).elim

lemma finrank_ker_divgLin :
    Module.finrank ℝ (LinearMap.ker (divgLin G)) + Fintype.card G.V =
      Fintype.card G.E + numComps G := by
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (divgLin G)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (compSumLin G)
  rw [Module.finrank_pi_fintype, Module.finrank_self, sum_const, card_univ, smul_eq_mul, mul_one] at hrn1 hrn2
  rw [range_divgLin_eq_ker_compSumLin G] at hrn1
  have hsurj : LinearMap.range (compSumLin G) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_compSumLin G)
  rw [hsurj, finrank_top, Module.finrank_pi_fintype, Module.finrank_self, sum_const, card_univ,
    smul_eq_mul, mul_one, Fintype.card_coe] at hrn2
  unfold numComps
  omega

/-- Fundamental cycle-basis matrix `U : Matrix G.E D ℤ` and exact cycle-space rank identity! -/
theorem exists_cycle_basis [Nonempty G.V] (hconn : Connected G) :
    ∃ (T : Finset G.E) (U : Matrix G.E {e : G.E // e ∈ Tᶜ} ℤ),
      T.card + 1 = Fintype.card G.V ∧
      (∀ f v, divg G (fun e => U e f) v = 0) ∧
      (∀ f1 f2 : {e : G.E // e ∈ Tᶜ}, U f1.1 f2 = if f1 = f2 then 1 else 0) ∧
      (∀ F : Finset G.E,
        Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun e : {e : G.E // e ∈ F} => (fun f : {e : G.E // e ∈ Tᶜ} => (U e.1 f : ℝ)))) +
          numComps (subEdges G Fᶜ) = F.card + 1) := by
  classical
  obtain ⟨T, hTconn, hTcard, hTbridge⟩ := exists_spanning_tree G hconn
  let D := {e : G.E // e ∈ Tᶜ}
  have hroute : ∀ f : D, ∃ a : G.E → ℤ, (∀ e ∉ T, a e = 0) ∧
      ∀ v : G.V, divg G a v = (if v = G.t f.1 then (1 : ℤ) else 0) - (if v = G.h f.1 then 1 else 0) := by
    intro f
    refine tree_routing G hTconn _ ?_
    rw [sum_sub_distrib]
    simp
  choose af haf_supp haf_div using hroute
  let U : Matrix G.E D ℤ := fun e f => af f e + if e = f.1 then 1 else 0
  have hU_divg : ∀ f : D, ∀ v : G.V, divg G (fun e => U e f) v = 0 := by
    intro f v
    have hlin : divg G (fun e => af f e + if e = f.1 then (1 : ℤ) else 0) v =
        divg G (af f) v + divg G (fun e => if e = f.1 then (1 : ℤ) else 0) v := by
      unfold divg; rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [show (fun e => U e f) = (fun e => af f e + if e = f.1 then (1 : ℤ) else 0) from rfl,
      hlin, haf_div f v]
    have hunit : divg G (fun e => if e = f.1 then (1 : ℤ) else 0) v =
        (if G.h f.1 = v then (1 : ℤ) else 0) - (if G.t f.1 = v then 1 else 0) := by
      unfold divg; rw [sum_sub_distrib]
      have hA : (∑ e : G.E, if G.h e = v then (if e = f.1 then (1 : ℤ) else 0) else 0) =
          if G.h f.1 = v then 1 else 0 := by
        rw [Finset.sum_eq_single f.1]
        · simp
        · intro e _ hne; simp [hne]
        · intro h; exact (h (mem_univ _)).elim
      have hB : (∑ e : G.E, if G.t e = v then (if e = f.1 then (1 : ℤ) else 0) else 0) =
          if G.t f.1 = v then 1 else 0 := by
        rw [Finset.sum_eq_single f.1]
        · simp
        · intro e _ hne; simp [hne]
        · intro h; exact (h (mem_univ _)).elim
      rw [hA, hB]
    rw [hunit]
    by_cases h1 : v = G.t f.1 <;> by_cases h2 : v = G.h f.1 <;> simp [h1, h2, eq_comm]
  have hU_diag : ∀ f1 f2 : D, U f1.1 f2 = if f1 = f2 then 1 else 0 := by
    intro f1 f2
    have hnotT : f1.1 ∉ T := mem_compl.mp f1.2
    simp only [U, haf_supp f2 f1.1 hnotT, zero_add]
    by_cases h : f1 = f2
    · subst h; simp
    · have hval : f1.1 ≠ f2.1 := fun hv => h (Subtype.ext hv)
      simp [h, hval]
  let UR : Matrix G.E D ℝ := U.map (Int.cast : ℤ → ℝ)
  have hUR_divg : ∀ x : D → ℝ, ∀ v : G.V, divg G (UR *ᵥ x) v = 0 := by
    intro x v
    have hlin : divg G (UR *ᵥ x) v = ∑ f : D, x f * divg G (fun e => (U e f : ℝ)) v := by
      unfold divg
      simp_rw [Matrix.mulVec, dotProduct, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases hh : G.h e = v <;> by_cases ht : G.t e = v <;>
        simp [hh, ht, UR, mul_comm]
    rw [hlin]
    refine sum_eq_zero fun f _ => ?_
    have h0 : divg G (fun e => (U e f : ℝ)) v = ((divg G (fun e => U e f) v : ℤ) : ℝ) := by
      unfold divg; push_cast; refine sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h0, hU_divg f v, Int.cast_zero, mul_zero]
  have hUR_diag : ∀ x : D → ℝ, ∀ f : D, (UR *ᵥ x) f.1 = x f := by
    intro x f
    simp only [Matrix.mulVec, dotProduct, UR, Matrix.map_apply]
    rw [Finset.sum_eq_single f]
    · simp [hU_diag f f]
    · intro f2 _ hne; simp [hU_diag f f2, hne.symm]
    · intro h; exact (h (mem_univ f)).elim
  have htree_zero : ∀ y : G.E → ℝ, (∀ e ∉ T, y e = 0) → (∀ v : G.V, divg G y v = 0) → y = 0 := by
    intro y hy_supp hy_divg
    ext e
    by_cases heT : e ∈ T
    · let S : Finset G.V := comp (subEdges G (T.erase e)) (G.h e)
      have hhS : G.h e ∈ S := comp_self _ _
      have htS : G.t e ∉ S := fun ht =>
        hTbridge e heT (reach_symm _ ((mem_comp_iff _).mp ht))
      have he_cut : e ∈ cutEdges G S := by simp [cutEdges, hhS, htS]
      have hcut_bal := cut_balance_cutEdges G y S
      have hzero : ∑ v ∈ S, divg G y v = 0 := sum_eq_zero fun v _ => hy_divg v
      rw [hzero] at hcut_bal
      have hsingle : ∑ e' ∈ cutEdges G S,
          ((if G.h e' ∈ S then y e' else 0) - (if G.t e' ∈ S then y e' else 0)) = y e := by
        rw [Finset.sum_eq_single e]
        · simp [hhS, htS]
        · intro e' he' hne
          by_cases he'T : e' ∈ T
          · exfalso
            have he'Te : e' ∈ T.erase e := mem_erase.mpr ⟨hne, he'T⟩
            have hcut_empty := cutEdges_comp_eq_empty (subEdges G (T.erase e)) (G.h e)
            have hin : (⟨e', he'Te⟩ : (subEdges G (T.erase e)).E) ∈
                cutEdges (subEdges G (T.erase e)) S := by
              simp only [cutEdges, mem_filter, mem_univ, true_and] at he' ⊢
              exact he'
            rw [hcut_empty] at hin
            exact notMem_empty _ hin
          · simp [hy_supp e' he'T]
        · intro h; exact (h he_cut).elim
      rw [hsingle] at hcut_bal
      exact hcut_bal.symm
    · exact hy_supp e heT
  have hsurj_ker : ∀ w : G.E → ℝ, (∀ v : G.V, divg G w v = 0) → ∃ x : D → ℝ, UR *ᵥ x = w := by
    intro w hw
    let x : D → ℝ := fun f => w f.1
    refine ⟨x, ?_⟩
    have hy0 : w - UR *ᵥ x = 0 := by
      refine htree_zero (w - UR *ᵥ x) ?_ ?_
      · intro e heT
        have heD : e ∈ Tᶜ := mem_compl.mpr heT
        simp only [Pi.sub_apply, hUR_diag x ⟨e, heD⟩, x, sub_self]
      · intro v
        have hlin : divg G (w - UR *ᵥ x) v = divg G w v - divg G (UR *ᵥ x) v := by
          unfold divg; rw [← sum_sub_distrib]
          refine sum_congr rfl fun e _ => by simp only [Pi.sub_apply]; split_ifs <;> ring
        rw [hlin, hw v, hUR_divg x v, sub_self]
    exact (sub_eq_zero.mp hy0).symm
  -- Now prove the cycle-space rank identity for every `F : Finset G.E`!
  refine ⟨T, U, hTcard, hU_divg, hU_diag, ?_⟩
  intro F
  let UF : Matrix {e : G.E // e ∈ F} D ℝ := fun e f => UR e.1 f
  have hspan_eq_range :
      Submodule.span ℝ (Set.range fun e : {e : G.E // e ∈ F} => (fun f : D => (U e.1 f : ℝ))) =
        LinearMap.range (Matrix.mulVecLin UFᵀ) := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext f
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, UF, UR,
        Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext f
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, UF, UR,
        Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
  have hrank_eq :
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun e : {e : G.E // e ∈ F} => (fun f : D => (U e.1 f : ℝ)))) =
        Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin UF)) := by
    rw [hspan_eq_range]
    change UFᵀ.rank = UF.rank
    exact Matrix.rank_transpose UF
  -- Build a linear equivalence `LinearMap.ker (Matrix.mulVecLin UF) ≃ₗ[ℝ] LinearMap.ker (divgLin (subEdges G Fᶜ))`
  let fwd : LinearMap.ker (Matrix.mulVecLin UF) →ₗ[ℝ] LinearMap.ker (divgLin (subEdges G Fᶜ)) :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨fun e => (UR *ᵥ x) e.1, by
          rw [LinearMap.mem_ker]
          ext v
          change divg (subEdges G Fᶜ) (fun e => (UR *ᵥ x) e.1) v = 0
          have hxF : ∀ e ∈ F, (UR *ᵥ x) e = 0 := fun e he =>
            congrFun (LinearMap.mem_ker.mp hx) ⟨e, he⟩
          have hdiv_eq : divg (subEdges G Fᶜ) (fun e => (UR *ᵥ x) e.1) v = divg G (UR *ᵥ x) v := by
            unfold divg
            rw [← sum_subset (subset_univ Fᶜ)]
            · exact sum_coe_sort Fᶜ (fun e =>
                (if G.h e = v then (UR *ᵥ x) e else 0) - (if G.t e = v then (UR *ᵥ x) e else 0))
            · intro e _ heFc
              have heF : e ∈ F := by simpa using heFc
              simp [hxF e heF]
          rw [hdiv_eq, hUR_divg x v]⟩
      map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => by
        ext e; simp [Matrix.mulVec_add]
      map_smul' := fun c ⟨x, _⟩ => by
        ext e; simp [Matrix.mulVec_smul] }
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨x1, hx1⟩ ⟨x2, hx2⟩ heq
    apply Subtype.ext
    ext f
    have hx1F : ∀ e ∈ F, (UR *ᵥ x1) e = 0 := fun e he => congrFun (LinearMap.mem_ker.mp hx1) ⟨e, he⟩
    have hx2F : ∀ e ∈ F, (UR *ᵥ x2) e = 0 := fun e he => congrFun (LinearMap.mem_ker.mp hx2) ⟨e, he⟩
    dsimp only
    rw [← hUR_diag x1 f, ← hUR_diag x2 f]
    by_cases hfF : f.1 ∈ F
    · rw [hx1F f.1 hfF, hx2F f.1 hfF]
    · exact congrFun (congrArg Subtype.val heq) ⟨f.1, mem_compl.mpr hfF⟩
  have hfwd_surj : Function.Surjective fwd := by
    rintro ⟨w, hw⟩
    let w' : G.E → ℝ := fun e => if he : e ∈ Fᶜ then w ⟨e, he⟩ else 0
    have hw'_div : ∀ v : G.V, divg G w' v = 0 := by
      intro v
      have h0 : divg (subEdges G Fᶜ) w v = 0 := congrFun (LinearMap.mem_ker.mp hw) v
      rw [← h0]
      unfold divg
      rw [← sum_subset (subset_univ Fᶜ)]
      · symm
        rw [← sum_coe_sort Fᶜ (fun e =>
          (if G.h e = v then w' e else 0) - (if G.t e = v then w' e else 0))]
        refine sum_congr rfl fun e _ => ?_
        dsimp only [w']; rw [dif_pos e.2]
      · intro e _ heFc
        dsimp only [w']; rw [dif_neg heFc]; simp
    obtain ⟨x, hx⟩ := hsurj_ker w' hw'_div
    have hx_ker : x ∈ LinearMap.ker (Matrix.mulVecLin UF) := by
      rw [LinearMap.mem_ker]
      ext ⟨e, heF⟩
      change (UR *ᵥ x) e = 0
      rw [hx]
      have heFc : e ∉ Fᶜ := fun h => (mem_compl.mp h) heF
      dsimp only [w']; rw [dif_neg heFc]
    refine ⟨⟨x, hx_ker⟩, ?_⟩
    apply Subtype.ext
    ext ⟨e, heFc⟩
    change (UR *ᵥ x) e = w ⟨e, heFc⟩
    rw [hx]
    dsimp only [w']; rw [dif_pos heFc]
  have hker_dim : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin UF)) =
      Module.finrank ℝ (LinearMap.ker (divgLin (subEdges G Fᶜ))) :=
    (LinearEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩).finrank_eq
  have hrnU := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin UF)
  rw [Module.finrank_pi_fintype, Module.finrank_self, sum_const, card_univ, smul_eq_mul, mul_one,
    Fintype.card_coe] at hrnU
  have hkerFc := finrank_ker_divgLin (subEdges G Fᶜ)
  change Module.finrank ℝ (LinearMap.ker (divgLin (subEdges G Fᶜ))) + Fintype.card G.V =
    Fintype.card {e : G.E // e ∈ Fᶜ} + numComps (subEdges G Fᶜ) at hkerFc
  rw [Fintype.card_coe, card_compl] at hkerFc
  rw [card_compl] at hrnU
  have hTle : T.card ≤ Fintype.card G.E := by
    calc T.card ≤ (univ : Finset G.E).card := card_le_univ T
      _ = Fintype.card G.E := card_univ
  have hFle : F.card ≤ Fintype.card G.E := by
    calc F.card ≤ (univ : Finset G.E).card := card_le_univ F
      _ = Fintype.card G.E := card_univ
  rw [hrank_eq]
  omega

/-- From the spanning-tree inequality on `p`, deduce `∑_{e ∈ F} (1 - p e) ≤ |F| - numComps (G - F) + 1`. -/
lemma p_rank_bound (p : G.E → ℝ) (hp_nn : ∀ e, 0 ≤ p e)
    (hp_sum : ∑ e : G.E, p e = (Fintype.card G.V : ℝ) - 1)
    (hp_sub : ∀ X : Finset G.V, X.Nonempty → ∑ e ∈ innerEdges G X, p e ≤ (X.card : ℝ) - 1)
    (F : Finset G.E) :
    ∑ e ∈ F, (1 - p e) ≤ (F.card : ℝ) - (numComps (subEdges G Fᶜ) : ℝ) + 1 := by
  classical
  let H := subEdges G Fᶜ
  let comps := compsFinset H
  have hdisj_V : (comps : Set (Finset G.V)).PairwiseDisjoint id := compsFinset_pairwiseDisjoint H
  have hcov_V : comps.biUnion id = univ := compsFinset_biUnion H
  have hdisj_E : (comps : Set (Finset G.V)).PairwiseDisjoint (innerEdges G) := by
    intro A hA B hB hne
    simp only [Function.onFun, disjoint_left]
    intro e heA heB
    have hhA : G.h e ∈ A := (mem_filter.mp heA).2.1
    have hhB : G.h e ∈ B := (mem_filter.mp heB).2.1
    exact disjoint_left.mp (hdisj_V hA hB hne) hhA hhB
  have hFc_sub : Fᶜ ⊆ comps.biUnion (innerEdges G) := by
    intro e heFc
    rw [mem_biUnion]
    refine ⟨comp H (G.h e), (mem_compsFinset_iff H).mpr ⟨G.h e, rfl⟩, ?_⟩
    simp only [innerEdges, mem_filter, mem_univ, true_and]
    refine ⟨comp_self H (G.h e), (mem_comp_iff H).mpr ?_⟩
    exact Relation.ReflTransGen.single ⟨⟨e, heFc⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hsum_Fc : ∑ e ∈ Fᶜ, p e ≤ (Fintype.card G.V : ℝ) - (numComps H : ℝ) := by
    calc ∑ e ∈ Fᶜ, p e
        ≤ ∑ e ∈ comps.biUnion (innerEdges G), p e :=
          sum_le_sum_of_subset_of_nonneg hFc_sub fun e _ _ => hp_nn e
      _ = ∑ X ∈ comps, ∑ e ∈ innerEdges G X, p e := sum_biUnion hdisj_E
      _ ≤ ∑ X ∈ comps, ((X.card : ℝ) - 1) :=
          sum_le_sum fun X hX => hp_sub X (compsFinset_nonempty_mem H hX)
      _ = (∑ X ∈ comps, (X.card : ℝ)) - ∑ _X ∈ comps, (1 : ℝ) := by rw [sum_sub_distrib]
      _ = (Fintype.card G.V : ℝ) - (numComps H : ℝ) := by
          congr 1
          · rw [← Nat.cast_sum]
            congr 1
            have hc := card_biUnion hdisj_V
            rw [hcov_V, card_univ] at hc
            simpa only [id_eq] using hc.symm
          · simp [numComps, comps]
  have hpart : ∑ e ∈ F, p e + ∑ e ∈ Fᶜ, p e = ∑ e : G.E, p e := sum_add_sum_compl F p
  have hsum_sub : ∑ e ∈ F, (1 - p e) = (F.card : ℝ) - ∑ e ∈ F, p e := by
    rw [sum_sub_distrib]; simp
  linarith

end SpanningTreeAndCycleSpace

section CoordinateCover

open Matrix Topology

/-- Matrix determinant lemma for rank-1 updates of a positive-definite real matrix. -/
lemma det_add_smul_vecMulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (α : ℝ) (v : ι → ℝ) :
    (M + α • Matrix.vecMulVec v v).det = M.det * (1 + α * dotProduct v (M⁻¹ *ᵥ v)) := by
  have hunit : IsUnit M.det := hM.det_pos.ne'.isUnit
  let A : Matrix ι Unit ℝ := fun i _ => α * (M⁻¹ *ᵥ v) i
  let B : Matrix Unit ι ℝ := fun _ j => v j
  have hmul : M * (1 + A * B) = M + α • Matrix.vecMulVec v v := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    congr 1
    ext i j
    have hMA : (M * A) i () = α * v i := by
      change ∑ k : ι, M i k * A k () = α * v i
      simp only [A]
      calc ∑ k : ι, M i k * (α * (M⁻¹ *ᵥ v) k)
          = α * ∑ k : ι, M i k * (M⁻¹ *ᵥ v) k := by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
        _ = α * (M *ᵥ (M⁻¹ *ᵥ v)) i := rfl
        _ = α * ((M * M⁻¹) *ᵥ v) i := by rw [Matrix.mulVec_mulVec]
        _ = α * ((1 : Matrix ι ι ℝ) *ᵥ v) i := by rw [Matrix.mul_nonsing_inv M hunit]
        _ = α * v i := by simp
    change ∑ k : Unit, (M * A) i k * B k j = α * (v i * v j)
    rw [Fintype.sum_unique]
    change (M * A) i () * B () j = α * (v i * v j)
    rw [hMA]
    simp only [B]
    ring
  rw [← hmul, Matrix.det_mul, Matrix.det_one_add_mul_comm A B]
  congr 1
  rw [Matrix.det_unique]
  change (1 : Matrix Unit Unit ℝ) () () + (B * A) () () = 1 + α * dotProduct v (M⁻¹ *ᵥ v)
  rw [Matrix.one_apply_eq]
  change 1 + ∑ k : ι, B () k * A k () = 1 + α * ∑ k : ι, v k * (M⁻¹ *ᵥ v) k
  simp only [A, B]
  rw [mul_sum]
  exact congrArg (1 + ·) (sum_congr rfl fun k _ => mul_left_comm _ _ _)

/-- Adding a nonnegative rank-1 outer product preserves positive definiteness. -/
lemma posDef_add_smul_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {α : ℝ} (hα : 0 ≤ α) (v : ι → ℝ) :
    (M + α • Matrix.vecMulVec v v).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, ?_⟩
  · have h1 : (M + α • Matrix.vecMulVec v v)ᴴ = Mᴴ + (α • Matrix.vecMulVec v v)ᴴ :=
      Matrix.conjTranspose_add _ _
    rw [Matrix.IsHermitian, h1, hM.1.eq]
    congr 1
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x hx
    have hpos := hM.2 hx
    have hquad : star x ⬝ᵥ ((α • Matrix.vecMulVec v v) *ᵥ x) = α * (dotProduct v x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]
      calc ∑ i, x i * ∑ j, (α * (v i * v j)) * x j
          = ∑ i, α * (x i * v i) * ∑ j, v j * x j := by
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum, mul_sum]
              refine sum_congr rfl fun j _ => by ring
        _ = α * (∑ i, v i * x i) * (∑ j, v j * x j) := by
              have h1 : ∑ i, α * (x i * v i) = α * ∑ i, v i * x i := by
                rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
              rw [← sum_mul, h1]
        _ = α * (∑ i, v i * x i) ^ 2 := by ring
    have hnn : 0 ≤ α * (dotProduct v x) ^ 2 := mul_nonneg hα (sq_nonneg _)
    rw [Matrix.add_mulVec, dotProduct_add, hquad]
    linarith

lemma dotProduct_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : ι → ℝ) :
    0 ≤ dotProduct v (M⁻¹ *ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hinv := (Matrix.posDef_iff_dotProduct_mulVec.mp hM.inv).2 hv
    simpa [star_trivial] using le_of_lt hinv

/-- Weighted Gram matrix `∑ e, w e • (UR e) (UR e)ᵀ`. -/
def weightedGram {E D : Type*} [Fintype E] (UR : Matrix E D ℝ) (w : E → ℝ) : Matrix D D ℝ :=
  ∑ e : E, w e • Matrix.vecMulVec (UR e) (UR e)

lemma dotProduct_weightedGram_mulVec {E D : Type*} [Fintype E] [Fintype D]
    (UR : Matrix E D ℝ) (w : E → ℝ) (x : D → ℝ) :
    dotProduct x (weightedGram UR w *ᵥ x) = ∑ e : E, w e * ((UR *ᵥ x) e) ^ 2 := by
  unfold weightedGram
  have hsum_mv : (∑ e : E, w e • Matrix.vecMulVec (UR e) (UR e)) *ᵥ x =
      ∑ e : E, (w e • Matrix.vecMulVec (UR e) (UR e)) *ᵥ x := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    rw [sum_comm]
  rw [hsum_mv]
  have hdp : dotProduct x (∑ e : E, (w e • Matrix.vecMulVec (UR e) (UR e)) *ᵥ x) =
      ∑ e : E, dotProduct x ((w e • Matrix.vecMulVec (UR e) (UR e)) *ᵥ x) := by
    simp only [dotProduct, Finset.sum_apply, mul_sum]
    rw [sum_comm]
  rw [hdp]
  refine sum_congr rfl fun e _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  calc ∑ i, x i * ∑ j, (w e * (UR e i * UR e j)) * x j
      = ∑ i, w e * (UR e i * x i) * ∑ j, UR e j * x j := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => by ring
    _ = w e * (∑ i, UR e i * x i) ^ 2 := by
          have h1 : ∑ i, w e * (UR e i * x i) = w e * ∑ i, UR e i * x i := by rw [mul_sum]
          rw [← sum_mul, h1]
          ring

lemma weightedGram_posDef {E D : Type*} [Fintype E] [Fintype D] [DecidableEq D]
    {UR : Matrix E D ℝ} (hinj : Function.Injective (Matrix.mulVec UR))
    {w : E → ℝ} (hw : ∀ e, 0 < w e) :
    (weightedGram UR w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [weightedGram, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_comm]
  · intro x hx
    simp only [star_trivial, dotProduct_weightedGram_mulVec]
    have hne : UR *ᵥ x ≠ 0 := fun h0 => hx (hinj (by rw [h0, Matrix.mulVec_zero]))
    obtain ⟨e0, he0⟩ : ∃ e0 : E, (UR *ᵥ x) e0 ≠ 0 := Function.ne_iff.mp hne
    refine sum_pos' (fun e _ => mul_nonneg (le_of_lt (hw e)) (sq_nonneg _))
      ⟨e0, mem_univ e0, mul_pos (hw e0) (sq_pos_of_ne_zero he0)⟩

/-- Lower bound on `det (weightedGram UR w)` from any linearly independent integer row basis `J`. -/
lemma det_weightedGram_ge_of_indep {E D : Type} [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D]
    (U : Matrix E D ℤ) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (J : Finset E) (hJcard : J.card = Fintype.card D)
    (hInd : LinearIndependent ℝ (fun e : {e : E // e ∈ J} => (U.map (Int.cast : ℤ → ℝ)) e.1)) :
    ∏ e ∈ J, w e ≤ (weightedGram (U.map (Int.cast : ℤ → ℝ)) w).det := by
  let UR : Matrix E D ℝ := U.map (Int.cast : ℤ → ℝ)
  let eJD : {e : E // e ∈ J} ≃ D := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hJcard])
  let A : Matrix D D ℝ := fun d1 d2 => UR (eJD.symm d1).1 d2
  let AZ : Matrix D D ℤ := fun d1 d2 => U (eJD.symm d1).1 d2
  have hA_ind : LinearIndependent ℝ (fun d : D => A d) :=
    hInd.comp eJD.symm eJD.symm.injective
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have h0T : Aᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
    obtain ⟨c, hc_ne, hc_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0T
    have hlin : ∑ d : D, c d • A d = 0 := by
      ext d2
      have := congrFun hc_eq d2
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using this
    have hc0 : ∀ d : D, c d = 0 := Fintype.linearIndependent_iff.mp hA_ind c hlin
    exact hc_ne (funext hc0)
  have hAZ_cast : (AZ.det : ℝ) = A.det := by
    have hmap : (Int.castRingHom ℝ).mapMatrix AZ = A := by ext d1 d2; rfl
    exact (RingHom.map_det (Int.castRingHom ℝ) AZ).trans (by rw [hmap])
  have hAZ_ne : AZ.det ≠ 0 := by
    intro h0; apply hA_det_ne; rw [← hAZ_cast, h0, Int.cast_zero]
  have hAsq : (1 : ℝ) ≤ A.det ^ 2 := by
    rw [← hAZ_cast]
    have h1 : (1 : ℤ) ≤ AZ.det ^ 2 := by
      rcases lt_or_gt_of_ne hAZ_ne with h | h <;> nlinarith
    exact_mod_cast h1
  let MJ : Matrix D D ℝ := ∑ e ∈ J, w e • Matrix.vecMulVec (UR e) (UR e)
  have hMJ_eq : MJ = Aᵀ * Matrix.diagonal (fun d : D => w (eJD.symm d).1) * A := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [MJ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.transpose_apply]
    rw [← sum_coe_sort J (fun e => w e * (UR e i * UR e j))]
    exact Fintype.sum_equiv eJD _ _ fun x => by
      simp only [A, eJD.symm_apply_apply]
      ring
  have hMJ_posDef : MJ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [MJ, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, mul_comm]
    · intro x hx
      have hAx_ne : A *ᵥ x ≠ 0 := by
        intro h0
        have hunit : IsUnit A.det := hA_det_ne.isUnit
        have : x = 0 := by
          calc x = (1 : Matrix D D ℝ) *ᵥ x := by simp
            _ = (A⁻¹ * A) *ᵥ x := by rw [Matrix.nonsing_inv_mul A hunit]
            _ = A⁻¹ *ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        exact hx this
      obtain ⟨d0, hd0⟩ : ∃ d0 : D, (A *ᵥ x) d0 ≠ 0 := Function.ne_iff.mp hAx_ne
      have hquad : star x ⬝ᵥ (MJ *ᵥ x) = ∑ d : D, w (eJD.symm d).1 * ((A *ᵥ x) d) ^ 2 := by
        have hMJ_mv : MJ *ᵥ x = ∑ e ∈ J, (w e • Matrix.vecMulVec (UR e) (UR e)) *ᵥ x := by
          ext i
          simp only [MJ, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
          rw [sum_comm]
        rw [hMJ_mv]
        have hdp : star x ⬝ᵥ (∑ e ∈ J, (w e • Matrix.vecMulVec (UR e) (UR e)) *ᵥ x) =
            ∑ e ∈ J, w e * ((UR *ᵥ x) e) ^ 2 := by
          simp only [star_trivial, dotProduct, Finset.sum_apply, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun e _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
          calc ∑ i, x i * ∑ j, (w e * (UR e i * UR e j)) * x j
              = ∑ i, w e * (UR e i * x i) * ∑ j, UR e j * x j := by
                  refine sum_congr rfl fun i _ => ?_
                  rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ => by ring
            _ = w e * (∑ i, UR e i * x i) ^ 2 := by
                  have h1 : ∑ i, w e * (UR e i * x i) = w e * ∑ i, UR e i * x i := by rw [mul_sum]
                  rw [← sum_mul, h1]; ring
        rw [hdp, ← sum_coe_sort J (fun e => w e * ((UR *ᵥ x) e) ^ 2)]
        exact Fintype.sum_equiv eJD _ _ (fun y => by simp [A, Matrix.mulVec, dotProduct])
      rw [hquad]
      exact sum_pos' (fun d _ => mul_nonneg (le_of_lt (hw _)) (sq_nonneg _))
        ⟨d0, mem_univ d0, mul_pos (hw _) (sq_pos_of_ne_zero hd0)⟩
  have hMJ_det : ∏ e ∈ J, w e ≤ MJ.det := by
    rw [hMJ_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hprod : ∏ d : D, w (eJD.symm d).1 = ∏ e ∈ J, w e := by
      rw [← prod_coe_sort J w]
      exact Fintype.prod_equiv eJD.symm _ _ (fun _ => rfl)
    rw [hprod]
    have hprod_nn : 0 ≤ ∏ e ∈ J, w e := prod_nonneg fun e _ => le_of_lt (hw e)
    nlinarith
  -- Add the remaining edges `S ⊆ Jᶜ` one by one without decreasing `.det`!
  have hstep : ∀ S : Finset E, Disjoint S J →
      (MJ + ∑ e ∈ S, w e • Matrix.vecMulVec (UR e) (UR e)).PosDef ∧
      MJ.det ≤ (MJ + ∑ e ∈ S, w e • Matrix.vecMulVec (UR e) (UR e)).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [hMJ_posDef]
    | @insert e S heS ih =>
      intro hdisj
      have hdisjS : Disjoint S J :=
        disjoint_of_subset_left (subset_insert e S) hdisj
      obtain ⟨hpd, hle⟩ := ih hdisjS
      rw [sum_insert heS, ← add_assoc, add_right_comm]
      refine ⟨posDef_add_smul_vecMulVec hpd (le_of_lt (hw e)) (UR e), ?_⟩
      rw [det_add_smul_vecMulVec hpd (w e) (UR e)]
      have hdp := dotProduct_inv_nonneg hpd (UR e)
      have hdet_pos := hpd.det_pos
      have hprod : 0 ≤ w e * dotProduct (UR e) ((MJ + ∑ x ∈ S, w x • Matrix.vecMulVec (UR x) (UR x))⁻¹ *ᵥ UR e) :=
        mul_nonneg (le_of_lt (hw e)) hdp
      nlinarith
  have htot := hstep Jᶜ disjoint_compl_left
  have hsum_all : MJ + ∑ e ∈ Jᶜ, w e • Matrix.vecMulVec (UR e) (UR e) = weightedGram UR w := by
    unfold weightedGram MJ
    exact sum_add_sum_compl J (fun e => w e • Matrix.vecMulVec (UR e) (UR e))
  rw [hsum_all] at htot
  exact le_trans hMJ_det htot.2

/-- Elementary decreasing sort of any finite type by a real function `t`. -/
lemma exists_antitone_equiv {α : Type*} [Fintype α] [DecidableEq α] (t : α → ℝ) :
    ∃ σ : Fin (Fintype.card α) ≃ α, ∀ i j : Fin (Fintype.card α), i ≤ j → t (σ j) ≤ t (σ i) := by
  have haux : ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∃ σ : Fin n ≃ {x : α // x ∈ S}, ∀ i j : Fin n, i ≤ j → t (σ j).1 ≤ t (σ i).1 := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hSe : S = ∅ := card_eq_zero.mp hS
      subst hSe
      exact ⟨{ toFun := fun i => Fin.elim0 i
               invFun := fun x => (notMem_empty x.1 x.2).elim
               left_inv := fun i => Fin.elim0 i
               right_inv := fun x => (notMem_empty x.1 x.2).elim },
        fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro S hS
      have hSne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨x0, hx0S, hx0max⟩ := exists_max_image S t hSne
      have hcard' : (S.erase x0).card = n := by rw [card_erase_of_mem hx0S]; omega
      obtain ⟨σ', hσ'⟩ := ih (S.erase x0) hcard'
      let toF : Fin (n + 1) → {x : α // x ∈ S} := fun i =>
        Fin.cases ⟨x0, hx0S⟩ (fun j => ⟨(σ' j).1, erase_subset x0 S (σ' j).2⟩) i
      let invF : {x : α // x ∈ S} → Fin (n + 1) := fun x =>
        if h : x.1 = x0 then 0 else Fin.succ (σ'.symm ⟨x.1, mem_erase.mpr ⟨h, x.2⟩⟩)
      have hli : Function.LeftInverse invF toF := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simp [toF, invF]
        · intro j
          have hne : (σ' j).1 ≠ x0 := (mem_erase.mp (σ' j).2).1
          simp [toF, invF, hne]
      have hri : Function.RightInverse invF toF := by
        intro x
        by_cases h : x.1 = x0
        · apply Subtype.ext; simp [toF, invF, h]
        · apply Subtype.ext; simp [toF, invF, h]
      refine ⟨⟨toF, invF, hli, hri⟩, ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => le_refl _) (fun j' _ => ?_) j
        simp only [Equiv.coe_fn_mk, toF, Fin.cases_zero, Fin.cases_succ]
        exact hx0max (σ' j').1 (erase_subset x0 S (σ' j').2)
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · exact ((Fin.succ_pos i').not_ge hij).elim
        · simp only [Equiv.coe_fn_mk, toF, Fin.cases_succ]
          exact hσ' i' j' (Fin.succ_le_succ_iff.mp hij)
  obtain ⟨σ, hσ⟩ := haux (Fintype.card α) univ card_univ
  refine ⟨σ.trans (Equiv.subtypeUnivEquiv mem_univ), fun i j hij => hσ i j hij⟩

/-- Greedy row basis + Abel summation lower bound on `log det (weightedGram UR (exp ∘ t))`. -/
lemma greedy_basis_lower_bound {E D : Type} [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D]
    (U : Matrix E D ℤ) (hinj : Function.Injective (Matrix.mulVec (U.map (Int.cast : ℤ → ℝ))))
    (c : E → ℝ)
    (hrank : ∀ F : Finset E, ∑ e ∈ F, c e ≤
      (Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun e : {e : E // e ∈ F} => (U.map (Int.cast : ℤ → ℝ)) e.1)) : ℝ))
    (t : E → ℝ) (ht : ∀ e, 0 ≤ t e) :
    ∑ e : E, c e * t e ≤ Real.log (weightedGram (U.map (Int.cast : ℤ → ℝ)) (fun e => Real.exp (t e))).det := by
  classical
  let UR : Matrix E D ℝ := U.map (Int.cast : ℤ → ℝ)
  let m : ℕ := Fintype.card E
  obtain ⟨σ, hσ⟩ := exists_antitone_equiv t
  let P (k : ℕ) : Finset E := (univ.filter fun i : Fin m => i.1 < k).image σ
  let V (k : ℕ) : Submodule ℝ (D → ℝ) :=
    Submodule.span ℝ (Set.range fun x : {x : E // x ∈ P k} => UR x.1)
  have hP0 : P 0 = ∅ := by ext e; simp [P]
  have hPm : P m = univ := by
    ext e
    simp only [P, mem_image, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨σ.symm e, (σ.symm e).2, σ.apply_symm_apply e⟩
  have hPsucc (k : ℕ) (hk : k < m) : P (k + 1) = insert (σ ⟨k, hk⟩) (P k) := by
    ext e
    simp only [P, mem_image, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hik : i.1 = k
      · left; congr 1; exact Fin.ext hik
      · right; exact ⟨i, by omega, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
  have hnotmemP (k : ℕ) (hk : k < m) : σ ⟨k, hk⟩ ∉ P k := by
    simp only [P, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
    intro i hi heq
    have := σ.injective heq
    have hval : i.1 = k := congrArg Fin.val this
    omega
  let J : Finset E :=
    univ.filter fun e => UR e ∉ V (σ.symm e).1
  have hJstep (k : ℕ) (hk : k < m) :
      J ∩ P (k + 1) =
        if UR (σ ⟨k, hk⟩) ∈ V k then J ∩ P k else insert (σ ⟨k, hk⟩) (J ∩ P k) := by
    have hmemJ : σ ⟨k, hk⟩ ∈ J ↔ UR (σ ⟨k, hk⟩) ∉ V k := by
      simp [J, σ.symm_apply_apply]
    rw [hPsucc k hk]
    split_ifs with h
    · ext e
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨heJ, rfl | heP⟩
        · exact (hmemJ.mp heJ h).elim
        · exact ⟨heJ, heP⟩
      · rintro ⟨heJ, heP⟩; exact ⟨heJ, Or.inr heP⟩
    · ext e
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨heJ, rfl | heP⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨heJ, heP⟩
      · rintro (rfl | ⟨heJ, heP⟩)
        · exact ⟨hmemJ.mpr h, Or.inl rfl⟩
        · exact ⟨heJ, Or.inr heP⟩
  have hgreedy : ∀ k : ℕ, k ≤ m →
      Submodule.span ℝ (Set.range fun x : {x : E // x ∈ J ∩ P k} => UR x.1) = V k ∧
      LinearIndependent ℝ (fun x : {x : E // x ∈ J ∩ P k} => UR x.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hP0, inter_empty]
      refine ⟨?_, ?_⟩
      · unfold V; rw [hP0]
      · rw [Fintype.linearIndependent_iff]
        intro g _ x
        exact (notMem_empty x.1 x.2).elim
    | succ k ih =>
      intro hkm
      have hk : k < m := Nat.lt_of_succ_le hkm
      obtain ⟨hspan_k, hind_k⟩ := ih (le_of_lt hk)
      have hVsucc : V (k + 1) = Submodule.span ℝ (insert (UR (σ ⟨k, hk⟩))
          (Set.range fun x : {x : E // x ∈ P k} => UR x.1)) := by
        unfold V
        congr 1
        ext y
        simp only [Set.mem_range, Set.mem_insert_iff, Subtype.exists, hPsucc k hk, mem_insert]
        constructor
        · rintro ⟨e, rfl | heP, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨e, heP, rfl⟩
        · rintro (rfl | ⟨e, heP, rfl⟩)
          · exact ⟨σ ⟨k, hk⟩, Or.inl rfl, rfl⟩
          · exact ⟨e, Or.inr heP, rfl⟩
      rw [hJstep k hk]
      by_cases hmem : UR (σ ⟨k, hk⟩) ∈ V k
      · rw [if_pos hmem]
        refine ⟨?_, hind_k⟩
        rw [hspan_k, hVsucc, Submodule.span_insert_eq_span hmem]
      · rw [if_neg hmem]
        have hspan_next : Submodule.span ℝ (Set.range fun x : {x : E // x ∈ insert (σ ⟨k, hk⟩) (J ∩ P k)} => UR x.1) =
            V (k + 1) := by
          have hr : (Set.range fun x : {x : E // x ∈ insert (σ ⟨k, hk⟩) (J ∩ P k)} => UR x.1) =
              insert (UR (σ ⟨k, hk⟩)) (Set.range fun x : {x : E // x ∈ J ∩ P k} => UR x.1) := by
            ext y
            simp only [Set.mem_range, Set.mem_insert_iff, Subtype.exists, mem_insert]
            constructor
            · rintro ⟨e, rfl | he, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨e, he, rfl⟩
            · rintro (rfl | ⟨e, he, rfl⟩)
              · exact ⟨σ ⟨k, hk⟩, Or.inl rfl, rfl⟩
              · exact ⟨e, Or.inr he, rfl⟩
          rw [hr, Submodule.span_insert, hspan_k, hVsucc, Submodule.span_insert]
        refine ⟨hspan_next, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let e0 : E := σ ⟨k, hk⟩
        have he0_not : e0 ∉ J ∩ P k := fun h => hnotmemP k hk (mem_inter.mp h).2
        have hsplit' : ∑ x : {x : E // x ∈ insert e0 (J ∩ P k)}, g x • UR x.1 =
            g ⟨e0, mem_insert_self _ _⟩ • UR e0 +
            ∑ x : {x : E // x ∈ J ∩ P k}, g ⟨x.1, mem_insert_of_mem x.2⟩ • UR x.1 := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (⟨e0, mem_insert_self _ _⟩ : {x : E // x ∈ insert e0 (J ∩ P k)}))]
          congr 1
          symm
          refine Finset.sum_nbij (fun x : {x : E // x ∈ J ∩ P k} => ⟨x.1, mem_insert_of_mem x.2⟩) ?_ ?_ ?_ ?_
          · intro x _
            refine mem_erase.mpr ⟨?_, mem_univ _⟩
            intro heq
            have hval : x.1 = e0 := congrArg Subtype.val heq
            exact he0_not (hval ▸ x.2)
          · intro x1 _ x2 _ heq
            exact Subtype.ext (Subtype.mk.inj heq)
          · intro y hy
            have hne : y.1 ≠ e0 := fun heq => (mem_erase.mp hy).1 (Subtype.ext heq)
            have hy' : y.1 ∈ J ∩ P k := (mem_insert.mp y.2).resolve_left hne
            exact ⟨⟨y.1, hy'⟩, mem_univ _, Subtype.ext rfl⟩
          · intro _ _; rfl
        rw [hsplit'] at hg
        have hg0 : g ⟨e0, mem_insert_self _ _⟩ = 0 := by
          by_contra hne0
          have hmem_span : UR e0 ∈ V k := by
            rw [← hspan_k, Submodule.mem_span_range_iff_exists_fun]
            refine ⟨fun x => (- (g ⟨e0, mem_insert_self _ _⟩)⁻¹ * g ⟨x.1, mem_insert_of_mem x.2⟩), ?_⟩
            have h1 : g ⟨e0, mem_insert_self _ _⟩ • UR e0 =
                - ∑ x : {x : E // x ∈ J ∩ P k}, g ⟨x.1, mem_insert_of_mem x.2⟩ • UR x.1 :=
              eq_neg_of_add_eq_zero_left hg
            have h2 := congrArg (fun v => (g ⟨e0, mem_insert_self _ _⟩)⁻¹ • v) h1
            simp only [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_neg, Finset.smul_sum] at h2
            rw [h2, ← Finset.sum_neg_distrib]
            refine sum_congr rfl fun x _ => by
              rw [← neg_smul]
              congr 1; ring
          exact hmem hmem_span
        rw [hg0, zero_smul, zero_add] at hg
        have hgS : ∀ x : {x : E // x ∈ J ∩ P k}, g ⟨x.1, mem_insert_of_mem x.2⟩ = 0 :=
          Fintype.linearIndependent_iff.mp hind_k _ hg
        intro x
        by_cases hx : x.1 = e0
        · have : x = ⟨e0, mem_insert_self _ _⟩ := Subtype.ext hx
          rw [this, hg0]
        · have hx' : x.1 ∈ J ∩ P k := (mem_insert.mp x.2).resolve_left hx
          exact hgS ⟨x.1, hx'⟩
  have hcard_eq : ∀ k : ℕ, k ≤ m → (J ∩ P k).card = Module.finrank ℝ (V k) := by
    intro k hkm
    obtain ⟨hspan, hind⟩ := hgreedy k hkm
    rw [← hspan, finrank_span_eq_card hind, Fintype.card_coe]
  -- At `k = m`, `J ∩ P m = J`, and `finrank (V m) = Fintype.card D` because `UR *ᵥ ·` is injective!
  have hVm_dim : Module.finrank ℝ (V m) = Fintype.card D := by
    have hVm_eq : V m = LinearMap.range (Matrix.mulVecLin URᵀ) := by
      ext y
      rw [LinearMap.mem_range]
      unfold V
      rw [Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨a, rfl⟩
        have hPm_mem : ∀ e : E, e ∈ P m := fun e => hPm.symm ▸ mem_univ e
        refine ⟨fun e => a ⟨e, hPm_mem e⟩, ?_⟩
        ext d
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have heq1 : ∑ x : {x : E // x ∈ P m}, a x * UR x.1 d =
            ∑ e ∈ P m, (if h : e ∈ P m then a ⟨e, h⟩ else 0) * UR e d := by
          rw [← sum_coe_sort (P m)]
          exact sum_congr rfl fun x _ => by rw [dif_pos x.2]
        rw [heq1]
        exact Finset.sum_congr hPm.symm fun e _ => by rw [dif_pos (hPm_mem e), mul_comm]
      · rintro ⟨a, rfl⟩
        refine ⟨fun x => a x.1, ?_⟩
        ext d
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have heq1 : ∑ x : {x : E // x ∈ P m}, a x.1 * UR x.1 d = ∑ e ∈ P m, a e * UR e d :=
          sum_coe_sort (P m) (fun e => a e * UR e d)
        rw [heq1, hPm]
        exact sum_congr rfl fun e _ => mul_comm _ _
    rw [hVm_eq]
    change URᵀ.rank = Fintype.card D
    rw [Matrix.rank_transpose]
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin UR)) = Fintype.card D
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, Module.finrank_self,
      sum_const, card_univ, smul_eq_mul, mul_one]
  have hJ_inter : J ∩ P m = J := by rw [hPm, inter_univ]
  have hJcard : J.card = Fintype.card D := by
    have := hcard_eq m (le_refl m)
    rw [hJ_inter, hVm_dim] at this
    exact this
  have hJind : LinearIndependent ℝ (fun e : {e : E // e ∈ J} => UR e.1) := by
    have := (hgreedy m (le_refl m)).2
    have hEq : J ∩ P m = J := hJ_inter
    exact this.comp (fun x : {e : E // e ∈ J} => ⟨x.1, hEq.symm ▸ x.2⟩)
      (fun x y h => Subtype.ext (Subtype.mk.inj h))
  -- Step 1: Lower bound `log det ≥ ∑ e ∈ J, t e` using `det_weightedGram_ge_of_indep`!
  have hdet_ge : ∏ e ∈ J, Real.exp (t e) ≤
      (weightedGram UR (fun e => Real.exp (t e))).det :=
    det_weightedGram_ge_of_indep U (fun e => Real.exp_pos (t e)) J hJcard hJind
  have hlog_ge : ∑ e ∈ J, t e ≤
      Real.log (weightedGram UR (fun e => Real.exp (t e))).det := by
    rw [← Real.log_exp (∑ e ∈ J, t e), Real.exp_sum]
    exact Real.log_le_log (prod_pos fun e _ => Real.exp_pos (t e)) hdet_ge
  -- Step 2: Abel summation!
  let a (k : ℕ) : ℝ := if h : k < m then t (σ ⟨k, h⟩) else 0
  have ha_anti (k : ℕ) (hk : k < m) : a (k + 1) ≤ a k := by
    by_cases hk1 : k + 1 < m
    · simp only [a, dif_pos hk, dif_pos hk1]
      exact hσ ⟨k, hk⟩ ⟨k + 1, hk1⟩ (by simp [Fin.le_iff_val_le_val])
    · simp only [a, dif_pos hk, dif_neg hk1]
      exact ht _
  have habel (f : E → ℝ) :
      ∑ e : E, f e * t e = ∑ k ∈ range m, (a k - a (k + 1)) * ∑ e ∈ P (k + 1), f e := by
    have hpartial : ∀ n : ℕ, n ≤ m →
        ∑ i ∈ range n, (if h : i < m then f (σ ⟨i, h⟩) * a i else 0) =
          (∑ k ∈ range n, (a k - a (k + 1)) * ∑ e ∈ P (k + 1), f e) +
          a n * ∑ e ∈ P n, f e := by
      intro n
      induction n with
      | zero => intro _; simp [hP0]
      | succ n ih =>
        intro hnm
        have hn : n < m := Nat.lt_of_succ_le hnm
        rw [sum_range_succ, ih (le_of_lt hn), sum_range_succ, dif_pos hn,
          hPsucc n hn, sum_insert (hnotmemP n hn)]
        ring
    have hfull := hpartial m (le_refl m)
    have ham : a m = 0 := by simp [a]
    rw [ham, zero_mul, add_zero] at hfull
    rw [← hfull]
    rw [← Fintype.sum_equiv σ (fun i => f (σ i) * t (σ i)) (fun e => f e * t e) (fun _ => rfl)]
    have hrew : ∑ i : Fin m, f (σ i) * t (σ i) =
        ∑ i : Fin m, (if h : i.1 < m then f (σ ⟨i.1, h⟩) * t (σ ⟨i.1, h⟩) else 0) :=
      sum_congr rfl fun i _ => by rw [dif_pos i.2]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun i => if h : i < m then f (σ ⟨i, h⟩) * t (σ ⟨i, h⟩) else 0)]
    refine sum_congr rfl fun i hi => ?_
    have him : i < m := mem_range.mp hi
    simp only [dif_pos him, a]
  have habel_c := habel c
  have habel_J := habel (fun e => if e ∈ J then (1 : ℝ) else 0)
  have hJ_lhs : ∑ e : E, (if e ∈ J then (1 : ℝ) else 0) * t e = ∑ e ∈ J, t e := by
    rw [← sum_subset (subset_univ J)]
    · refine sum_congr rfl fun e he => by simp [he]
    · intro e _ he; simp [he]
  have hle_J : ∑ e : E, c e * t e ≤ ∑ e ∈ J, t e := by
    rw [habel_c, ← hJ_lhs, habel_J]
    refine sum_le_sum fun k hk => ?_
    have hk1 : k + 1 ≤ m := mem_range.mp hk
    have hdiff_nn : 0 ≤ a k - a (k + 1) := sub_nonneg.mpr (ha_anti k (mem_range.mp hk))
    refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
    have hJsum : ∑ e ∈ P (k + 1), (if e ∈ J then (1 : ℝ) else 0) = ((J ∩ P (k + 1)).card : ℝ) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext e; simp [and_comm]
    rw [hJsum, hcard_eq (k + 1) hk1]
    exact hrank (P (k + 1))
  exact le_trans hle_J hlog_ge

/-- Existence of positive edge weights `w` with leverage scores `ℓ e ≥ (1 - ε) c e`. -/
lemma exists_leverage_weights {E D : Type} [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D]
    (U : Matrix E D ℤ) (hinj : Function.Injective (Matrix.mulVec (U.map (Int.cast : ℤ → ℝ))))
    (c : E → ℝ) (hc_pos : ∀ e, 0 < c e)
    (hrank : ∀ F : Finset E, ∑ e ∈ F, c e ≤
      (Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun e : {e : E // e ∈ F} => (U.map (Int.cast : ℤ → ℝ)) e.1)) : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧
      ∀ e : E, (1 - ε) * c e ≤
        w e * dotProduct ((U.map (Int.cast : ℤ → ℝ)) e)
          ((weightedGram (U.map (Int.cast : ℤ → ℝ)) w)⁻¹ *ᵥ (U.map (Int.cast : ℤ → ℝ)) e) := by
  let UR : Matrix E D ℝ := U.map (Int.cast : ℤ → ℝ)
  let F (t : E → ℝ) : ℝ :=
    Real.log (weightedGram UR (fun e => Real.exp (t e))).det - (1 - ε) * ∑ e : E, c e * t e
  have hF_coerc : ∀ t : E → ℝ, (∀ e, 0 ≤ t e) → ε * ∑ e : E, c e * t e ≤ F t := by
    intro t ht
    have hlb := greedy_basis_lower_bound U hinj c hrank t ht
    unfold F; linarith
  let B (e : E) : ℝ := max 0 (F 0) / (ε * c e) + 1
  have hB_pos (e : E) : 0 < B e := by
    have h1 : 0 ≤ max 0 (F 0) / (ε * c e) :=
      div_nonneg (le_max_left _ _) (le_of_lt (mul_pos hε0 (hc_pos e)))
    linarith
  let K : Set (E → ℝ) := Set.pi Set.univ fun e => Set.Icc (0 : ℝ) (B e)
  have hK_comp : IsCompact K := isCompact_univ_pi fun e => isCompact_Icc
  have h0K : (0 : E → ℝ) ∈ K := fun e _ => ⟨le_refl 0, le_of_lt (hB_pos e)⟩
  have hF_cont : Continuous F := by
    unfold F
    refine Continuous.sub ?_ ?_
    · refine Continuous.log ?_ ?_
      · have hG_cont : Continuous (fun t : E → ℝ => weightedGram UR (fun e => Real.exp (t e))) := by
          unfold weightedGram
          refine continuous_finsetSum univ fun e _ => ?_
          exact Continuous.smul (Real.continuous_exp.comp (continuous_apply e)) continuous_const
        exact hG_cont.matrix_det
      · intro t
        exact (weightedGram_posDef hinj fun e => Real.exp_pos (t e)).det_pos.ne'
    · refine continuous_const.mul (continuous_finsetSum univ fun e _ => ?_)
      exact continuous_const.mul (continuous_apply e)
  obtain ⟨tstar, htstarK, htstar_min⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ hF_cont.continuousOn
  have htstar_nn : ∀ e, 0 ≤ tstar e := fun e => (htstarK e (Set.mem_univ e)).1
  have htstar_global : ∀ t : E → ℝ, (∀ e, 0 ≤ t e) → F tstar ≤ F t := by
    intro t ht
    by_cases htK : t ∈ K
    · exact htstar_min htK
    · have hnot : ∃ e : E, B e < t e := by
        by_contra! hall
        exact htK fun e _ => ⟨ht e, hall e⟩
      obtain ⟨e0, he0⟩ := hnot
      have hle0 : F tstar ≤ F 0 := htstar_min h0K
      have hterm_le : c e0 * t e0 ≤ ∑ e : E, c e * t e :=
        single_le_sum (fun e _ => mul_nonneg (le_of_lt (hc_pos e)) (ht e)) (mem_univ e0)
      have hεc_pos : 0 < ε * c e0 := mul_pos hε0 (hc_pos e0)
      have hgt : F 0 < ε * c e0 * t e0 := by
        have hBmul : ε * c e0 * B e0 = max 0 (F 0) + ε * c e0 := by
          unfold B
          field_simp [hε0.ne', (hc_pos e0).ne']
        have hlt1 : ε * c e0 * B e0 < ε * c e0 * t e0 := mul_lt_mul_of_pos_left he0 hεc_pos
        linarith [le_max_right 0 (F 0)]
      have hcoerc := hF_coerc t ht
      nlinarith
  -- Set `w e = exp (tstar e)` and prove the right-derivative optimality condition!
  let w : E → ℝ := fun e => Real.exp (tstar e)
  let M : Matrix D D ℝ := weightedGram UR w
  have hM_pd : M.PosDef := weightedGram_posDef hinj fun e => Real.exp_pos (tstar e)
  refine ⟨w, fun e => Real.exp_pos (tstar e), ?_⟩
  intro e0
  let ℓ0 : ℝ := w e0 * dotProduct (UR e0) (M⁻¹ *ᵥ UR e0)
  have hℓ0_nn : 0 ≤ ℓ0 := mul_nonneg (Real.exp_pos _).le (dotProduct_inv_nonneg hM_pd (UR e0))
  let g (s : ℝ) : ℝ := Real.log (1 + (Real.exp s - 1) * ℓ0) - (1 - ε) * c e0 * s
  have hg_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s := by
    intro s hs
    let ts : E → ℝ := Function.update tstar e0 (tstar e0 + s)
    have hts_nn : ∀ e, 0 ≤ ts e := by
      intro e
      by_cases he : e = e0
      · subst he; simp only [ts, Function.update_self]; linarith [htstar_nn e]
      · simp only [ts, Function.update_of_ne he]; exact htstar_nn e
    have hM_ts : weightedGram UR (fun e => Real.exp (ts e)) =
        M + ((Real.exp s - 1) * w e0) • Matrix.vecMulVec (UR e0) (UR e0) := by
      unfold weightedGram M
      have hdiff : ∑ e : E, Real.exp (ts e) • Matrix.vecMulVec (UR e) (UR e) =
          (∑ e : E, w e • Matrix.vecMulVec (UR e) (UR e)) +
          ∑ e : E, (if e = e0 then ((Real.exp s - 1) * w e0) • Matrix.vecMulVec (UR e0) (UR e0) else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases he : e = e0
        · subst he
          simp only [ts, w, Function.update_self, Real.exp_add, if_true]
          rw [← add_smul]
          congr 1; ring
        · simp only [ts, w, Function.update_of_ne he, if_neg he, add_zero]
      rw [hdiff, sum_ite_eq', if_pos (mem_univ e0)]
      rfl
    have hdet_ts : (weightedGram UR (fun e => Real.exp (ts e))).det =
        M.det * (1 + (Real.exp s - 1) * ℓ0) := by
      rw [hM_ts, det_add_smul_vecMulVec hM_pd ((Real.exp s - 1) * w e0) (UR e0)]
      congr 1; simp only [ℓ0]; ring
    have hpos_fac : 0 < 1 + (Real.exp s - 1) * ℓ0 := by
      have hexp : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
      nlinarith
    have hsum_ts : ∑ e : E, c e * ts e = (∑ e : E, c e * tstar e) + c e0 * s := by
      have h1 : ∑ e : E, c e * ts e =
          (∑ e : E, c e * tstar e) + ∑ e : E, if e = e0 then c e0 * s else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases he : e = e0
        · subst he; simp only [ts, Function.update_self, if_true]; ring
        · simp only [ts, Function.update_of_ne he, if_neg he, add_zero]
      rw [h1, sum_ite_eq', if_pos (mem_univ e0)]
    have hopt := htstar_global ts hts_nn
    have hFdiff : F ts - F tstar = g s := by
      unfold F g
      rw [hdet_ts, Real.log_mul hM_pd.det_pos.ne' hpos_fac.ne', hsum_ts]
      ring
    linarith
  have hderiv : HasDerivAt g (ℓ0 - (1 - ε) * c e0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s - 1) 1 0 := by
      simpa using (Real.hasDerivAt_exp 0).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ => 1 + (Real.exp s - 1) * ℓ0) (1 * ℓ0) 0 :=
      (h1.mul_const ℓ0).const_add 1
    have h3 : HasDerivAt (fun s : ℝ => Real.log (1 + (Real.exp s - 1) * ℓ0)) (1 * ℓ0 / 1) 0 := by
      have hval : (1 : ℝ) + (Real.exp 0 - 1) * ℓ0 = 1 := by simp
      have hne : (1 : ℝ) + (Real.exp 0 - 1) * ℓ0 ≠ 0 := by rw [hval]; norm_num
      simpa [hval] using h2.log hne
    have h4 : HasDerivAt (fun s : ℝ => (1 - ε) * c e0 * s) ((1 - ε) * c e0 * 1) 0 :=
      (hasDerivAt_id 0).const_mul ((1 - ε) * c e0)
    have h5 : HasDerivAt g (1 * ℓ0 / 1 - (1 - ε) * c e0 * 1) 0 := h3.sub h4
    simpa only [one_mul, div_one, mul_one] using h5
  by_contra hlt
  push Not at hlt
  have hneg : ℓ0 - (1 - ε) * c e0 < 0 := by linarith
  have htend : Filter.Tendsto (fun s : ℝ => s⁻¹ • (g s - g 0)) (𝓝[>] 0) (𝓝 (ℓ0 - (1 - ε) * c e0)) := by
    simpa only [zero_add] using hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (g s - g 0) < 0 :=
    htend.eventually (gt_mem_nhds hneg)
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) < s := self_mem_nhdsWithin
  obtain ⟨s, hs_pos, hs_neg⟩ := (hmem.and hev).exists
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, smul_eq_mul] at hs_neg
  have hgs_nn := hg_nn s (le_of_lt hs_pos)
  have hprod_nn : 0 ≤ s⁻¹ * g s := mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hgs_nn
  linarith

/-- Distance to the nearest integer. -/
noncomputable def distZ (r : ℝ) : ℝ := |r - (round r : ℝ)|

lemma distZ_nonneg (r : ℝ) : 0 ≤ distZ r := abs_nonneg _

lemma distZ_le_abs_sub_int (r : ℝ) (k : ℤ) : distZ r ≤ |r - (k : ℝ)| := by
  unfold distZ
  by_cases h : k = round r
  · subst h; exact le_refl _
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (round r : ℝ)| := by
      have hne : k - round r ≠ 0 := sub_ne_zero.mpr h
      have hge1 : (1 : ℤ) ≤ |k - round r| := Int.one_le_abs hne
      exact_mod_cast hge1
    have hhalf : |r - (round r : ℝ)| ≤ 1 / 2 := abs_sub_round r
    have htri : |(k : ℝ) - (round r : ℝ)| ≤ |r - (k : ℝ)| + |r - (round r : ℝ)| := by
      have heq : (k : ℝ) - (round r : ℝ) = (r - (round r : ℝ)) - (r - (k : ℝ)) := by ring
      rw [heq]
      calc |(r - (round r : ℝ)) - (r - (k : ℝ))|
          ≤ |r - (round r : ℝ)| + |r - (k : ℝ)| := abs_sub _ _
        _ = |r - (k : ℝ)| + |r - (round r : ℝ)| := add_comm _ _
    linarith

lemma distZ_add_int (r : ℝ) (m : ℤ) : distZ (r + (m : ℝ)) = distZ r := by
  apply le_antisymm
  · calc distZ (r + (m : ℝ)) ≤ |(r + (m : ℝ)) - ((round r + m : ℤ) : ℝ)| :=
          distZ_le_abs_sub_int _ _
      _ = |r - (round r : ℝ)| := by push_cast; ring_nf
  · calc distZ r ≤ |r - ((round (r + (m : ℝ)) - m : ℤ) : ℝ)| := distZ_le_abs_sub_int _ _
      _ = |(r + (m : ℝ)) - (round (r + (m : ℝ)) : ℝ)| := by push_cast; ring_nf

lemma distZ_lipschitz (r₁ r₂ : ℝ) : |distZ r₁ - distZ r₂| ≤ |r₁ - r₂| := by
  have h1 : distZ r₁ - distZ r₂ ≤ |r₁ - r₂| := by
    have ha : distZ r₁ ≤ |r₁ - (round r₂ : ℝ)| := distZ_le_abs_sub_int r₁ (round r₂)
    have hb : |r₁ - (round r₂ : ℝ)| ≤ |r₁ - r₂| + |r₂ - (round r₂ : ℝ)| := by
      have heq : r₁ - (round r₂ : ℝ) = (r₁ - r₂) + (r₂ - (round r₂ : ℝ)) := by ring
      rw [heq]; exact abs_add_le _ _
    unfold distZ at *; linarith
  have h2 : distZ r₂ - distZ r₁ ≤ |r₁ - r₂| := by
    have ha : distZ r₂ ≤ |r₂ - (round r₁ : ℝ)| := distZ_le_abs_sub_int r₂ (round r₁)
    have hb : |r₂ - (round r₁ : ℝ)| ≤ |r₂ - r₁| + |r₁ - (round r₁ : ℝ)| := by
      have heq : r₂ - (round r₁ : ℝ) = (r₂ - r₁) + (r₁ - (round r₁ : ℝ)) := by ring
      rw [heq]; exact abs_add_le _ _
    rw [abs_sub_comm r₂ r₁] at hb
    unfold distZ at *; linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma continuous_distZ : Continuous distZ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (distZ_lipschitz y x) hy

/-- Weighted least-squares exchange lemma: achieve `distZ ((UR *ᵥ x) e - b e) ≤ (1 - ℓ e) / 2`. -/
lemma exists_approx_from_weights {E D : Type*} [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D]
    (U : Matrix E D ℤ) (hinj : Function.Injective (Matrix.mulVec (U.map (Int.cast : ℤ → ℝ))))
    (w : E → ℝ) (hw : ∀ e, 0 < w e) (b : E → ℝ) :
    ∃ x : D → ℝ, ∀ e : E,
      distZ ((U.map (Int.cast : ℤ → ℝ) *ᵥ x) e - b e) ≤
        (1 - w e * dotProduct ((U.map (Int.cast : ℤ → ℝ)) e)
          ((weightedGram (U.map (Int.cast : ℤ → ℝ)) w)⁻¹ *ᵥ (U.map (Int.cast : ℤ → ℝ)) e)) / 2 := by
  let UR : Matrix E D ℝ := U.map (Int.cast : ℤ → ℝ)
  let M : Matrix D D ℝ := weightedGram UR w
  have hM_pd : M.PosDef := weightedGram_posDef hinj hw
  have hM_unit : IsUnit M.det := hM_pd.det_pos.ne'.isUnit
  let f (x : D → ℝ) : ℝ := ∑ e : E, w e * (distZ ((UR *ᵥ x) e - b e)) ^ 2
  have hf_per : ∀ (x : D → ℝ) (k : D → ℤ), f (fun d => x d + (k d : ℝ)) = f x := by
    intro x k
    unfold f
    refine sum_congr rfl fun e _ => ?_
    congr 2
    have hshift : (UR *ᵥ fun d => x d + (k d : ℝ)) e - b e =
        ((UR *ᵥ x) e - b e) + ((∑ d : D, U e d * k d : ℤ) : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, UR, Matrix.map_apply]
      push_cast
      have : (∑ d : D, (U e d : ℝ) * (x d + (k d : ℝ))) =
          (∑ d : D, (U e d : ℝ) * x d) + ∑ d : D, (U e d : ℝ) * (k d : ℝ) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun d _ => by ring
      linarith
    rw [hshift, distZ_add_int]
  let Q : Set (D → ℝ) := Set.pi Set.univ fun _ : D => Set.Icc (0 : ℝ) 1
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have h0Q : (0 : D → ℝ) ∈ Q := fun _ _ => ⟨le_refl 0, zero_le_one⟩
  have hf_cont : Continuous f := by
    unfold f
    refine continuous_finsetSum univ fun e _ => ?_
    refine continuous_const.mul ((continuous_distZ.comp ?_).pow 2)
    have hlin : Continuous (fun x : D → ℝ => (UR *ᵥ x) e) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum univ fun d _ => continuous_const.mul (continuous_apply d)
    exact hlin.sub continuous_const
  obtain ⟨xstar, _, hxstar_min⟩ := hQ_comp.exists_isMinOn ⟨0, h0Q⟩ hf_cont.continuousOn
  have hxstar_glob : ∀ x : D → ℝ, f xstar ≤ f x := by
    intro x
    let k : D → ℤ := fun d => - ⌊x d⌋
    let x' : D → ℝ := fun d => x d + (k d : ℝ)
    have hx'Q : x' ∈ Q := by
      intro d _
      simp only [x', k, Int.cast_neg, Set.mem_Icc]
      exact ⟨by linarith [Int.floor_le (x d)], by linarith [Int.lt_floor_add_one (x d)]⟩
    rw [← hf_per x k]
    exact hxstar_min hx'Q
  let zstar (e : E) : ℤ := round ((UR *ᵥ xstar) e - b e)
  let r (e : E) : ℝ := (UR *ᵥ xstar) e - b e - (zstar e : ℝ)
  have hr_opt : ∀ (x : D → ℝ) (z : E → ℤ),
      ∑ e : E, w e * (r e) ^ 2 ≤ ∑ e : E, w e * ((UR *ᵥ x) e - b e - (z e : ℝ)) ^ 2 := by
    intro x z
    have h1 : ∑ e : E, w e * (r e) ^ 2 = f xstar := by
      unfold f distZ r zstar
      refine sum_congr rfl fun e _ => by rw [sq_abs]
    have h2 : f x ≤ ∑ e : E, w e * ((UR *ᵥ x) e - b e - (z e : ℝ)) ^ 2 := by
      unfold f
      refine sum_le_sum fun e _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hw e))
      have hd := distZ_le_abs_sub_int ((UR *ᵥ x) e - b e) (z e)
      calc (distZ ((UR *ᵥ x) e - b e)) ^ 2
          ≤ |((UR *ᵥ x) e - b e) - (z e : ℝ)| ^ 2 :=
            sq_le_sq' (by linarith [distZ_nonneg ((UR *ᵥ x) e - b e)]) hd
        _ = ((UR *ᵥ x) e - b e - (z e : ℝ)) ^ 2 := sq_abs _
    linarith [hxstar_glob x]
  -- Stationarity in `x`: `∑ e, w e * r e * (UR *ᵥ h) e = 0` for all `h : D → ℝ`.
  have hstat : ∀ h : D → ℝ, ∑ e : E, w e * r e * (UR *ᵥ h) e = 0 := by
    intro h
    let A : ℝ := ∑ e : E, w e * r e * (UR *ᵥ h) e
    let B : ℝ := ∑ e : E, w e * ((UR *ᵥ h) e) ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ 2 * A * t + B * t ^ 2 := by
      intro t
      have hle := hr_opt (xstar + t • h) zstar
      have hexp : ∑ e : E, w e * ((UR *ᵥ (xstar + t • h)) e - b e - (zstar e : ℝ)) ^ 2 -
          ∑ e : E, w e * (r e) ^ 2 = 2 * A * t + B * t ^ 2 := by
        rw [← sum_sub_distrib]
        have hterm (e : E) :
            w e * ((UR *ᵥ (xstar + t • h)) e - b e - (zstar e : ℝ)) ^ 2 - w e * (r e) ^ 2 =
              2 * (w e * r e * (UR *ᵥ h) e) * t + (w e * ((UR *ᵥ h) e) ^ 2) * t ^ 2 := by
          have hm : (UR *ᵥ (xstar + t • h)) e = (UR *ᵥ xstar) e + t * (UR *ᵥ h) e := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]; simp [Pi.add_apply, Pi.smul_apply]
          rw [hm]; unfold r; ring
        simp_rw [hterm, sum_add_distrib, ← sum_mul, ← mul_sum]
        ring
      linarith
    have hB_nn : 0 ≤ B := sum_nonneg fun e _ => mul_nonneg (le_of_lt (hw e)) (sq_nonneg _)
    by_contra hA_ne
    have h1 := hquad (- A / (B + 1))
    have hB1 : 0 < B + 1 := by linarith
    have hcalc : 2 * A * (- A / (B + 1)) + B * (- A / (B + 1)) ^ 2 =
        - A ^ 2 * (B + 2) / (B + 1) ^ 2 := by
      field_simp [hB1.ne']; ring
    rw [hcalc] at h1
    have hnum_pos : 0 < A ^ 2 * (B + 2) := mul_pos (sq_pos_of_ne_zero hA_ne) (by linarith)
    have hden_pos : 0 < (B + 1) ^ 2 := sq_pos_of_pos hB1
    have : - A ^ 2 * (B + 2) / (B + 1) ^ 2 < 0 := by
      rw [div_lt_iff₀ hden_pos]; linarith
    linarith
  -- Unit shift at each `e0 : E`!
  refine ⟨xstar, ?_⟩
  intro e0
  let ℓ0 : ℝ := w e0 * dotProduct (UR e0) (M⁻¹ *ᵥ UR e0)
  let h : D → ℝ := w e0 • (M⁻¹ *ᵥ UR e0)
  have hUh_e0 : (UR *ᵥ h) e0 = ℓ0 := by
    simp only [h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ℓ0]
    rfl
  have hUh_sq : ∑ e : E, w e * ((UR *ᵥ h) e) ^ 2 = w e0 * ℓ0 := by
    rw [← dotProduct_weightedGram_mulVec UR w h]
    change dotProduct h (M *ᵥ h) = w e0 * ℓ0
    have hMh : M *ᵥ h = w e0 • UR e0 := by
      simp only [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit,
        Matrix.one_mulVec]
    rw [hMh]
    simp only [h, dotProduct, Pi.smul_apply, smul_eq_mul, ℓ0]
    calc ∑ d : D, w e0 * (M⁻¹ *ᵥ UR e0) d * (w e0 * UR e0 d)
        = w e0 * (w e0 * ∑ d : D, UR e0 d * (M⁻¹ *ᵥ UR e0) d) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun d _ => by ring
      _ = w e0 * (w e0 * dotProduct (UR e0) (M⁻¹ *ᵥ UR e0)) := rfl
  have hshift (s : ℤ) (hs2 : (s : ℝ) ^ 2 = 1) :
      0 ≤ w e0 * (1 - ℓ0 - 2 * (s : ℝ) * r e0) := by
    let x' : D → ℝ := xstar + (s : ℝ) • h
    let z' : E → ℤ := Function.update zstar e0 (zstar e0 + s)
    have hle := hr_opt x' z'
    have hexp : ∑ e : E, w e * ((UR *ᵥ x') e - b e - (z' e : ℝ)) ^ 2 -
        ∑ e : E, w e * (r e) ^ 2 = w e0 * (1 - ℓ0 - 2 * (s : ℝ) * r e0) := by
      rw [← sum_sub_distrib]
      have hterm (e : E) :
          w e * ((UR *ᵥ x') e - b e - (z' e : ℝ)) ^ 2 - w e * (r e) ^ 2 =
            2 * (s : ℝ) * (w e * r e * (UR *ᵥ h) e) +
            (s : ℝ) ^ 2 * (w e * ((UR *ᵥ h) e) ^ 2) +
            if e = e0 then
              (- 2 * (s : ℝ) * w e0 * r e0 - 2 * (s : ℝ) ^ 2 * w e0 * (UR *ᵥ h) e0 + (s : ℝ) ^ 2 * w e0)
            else 0 := by
        have hm : (UR *ᵥ x') e = (UR *ᵥ xstar) e + (s : ℝ) * (UR *ᵥ h) e := by
          simp only [x', Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hm]
        by_cases he : e = e0
        · subst he
          simp only [z', Function.update_self, Int.cast_add, if_true]
          unfold r; ring
        · simp only [z', Function.update_of_ne he, if_neg he, add_zero]
          unfold r; ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
      rw [hstat h, hUh_sq, hUh_e0, hs2]
      ring
    linarith
  have hpos1 := hshift 1 (by norm_num)
  have hneg1 := hshift (-1) (by norm_num)
  push_cast at hpos1 hneg1
  have hw0 := hw e0
  have h1 : 2 * r e0 ≤ 1 - ℓ0 := by nlinarith
  have h2 : - (2 * r e0) ≤ 1 - ℓ0 := by nlinarith
  have habs : |r e0| ≤ (1 - ℓ0) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [distZ, r, zstar] using habs

/-- **Jafari Lemma 26 (`lem:coordinate-cover`):** Coordinatewise real approximation and
integer boundary realization under spanning-tree edge bounds. -/
theorem coordinate_cover (G : MGraph) (hV : 2 ≤ Fintype.card G.V) (hconn : Connected G)
    (p : G.E → ℝ) (hp_pos : ∀ e, 0 < p e) (hp_lt : ∀ e, p e < 1)
    (hp_sum : ∑ e : G.E, p e = (Fintype.card G.V : ℝ) - 1)
    (hp_sub : ∀ X : Finset G.V, X.Nonempty → ∑ e ∈ innerEdges G X, p e ≤ (X.card : ℝ) - 1)
    (β : G.V → ZMod 3) (hbal : Balanced G β) :
    ∃ (u : G.E → ℝ) (η : G.V → ℤ),
      (∀ e, |u e| ≤ 3 * p e) ∧
      (∀ v, (η v : ℝ) = divg G u v) ∧
      (∀ v, (η v : ZMod 3) = β v) ∧
      (∀ v, (η v - (deg G v : ℤ)) % 2 = 0) := by
  classical
  have hVne : Nonempty G.V := Fintype.card_pos_iff.mp (by omega)
  have hEne : (univ : Finset G.E).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ e : G.E, p e = 0 := by rw [← sum_empty (f := p), ← hempty]
    have hV2 : (2 : ℝ) ≤ (Fintype.card G.V : ℝ) := by exact_mod_cast hV
    linarith
  obtain ⟨T, U, _, hU_divg, hU_diag, hU_rank⟩ := exists_cycle_basis G hconn
  let D := {e : G.E // e ∈ Tᶜ}
  let UR : Matrix G.E D ℝ := U.map (Int.cast : ℤ → ℝ)
  have hUR_inj : Function.Injective (Matrix.mulVec UR) := by
    intro x y hxy
    ext f
    have hf : ∀ z : D → ℝ, (UR *ᵥ z) f.1 = z f := by
      intro z
      simp only [Matrix.mulVec, dotProduct, UR, Matrix.map_apply]
      rw [Finset.sum_eq_single f]
      · simp [hU_diag f f]
      · intro f2 _ hne; simp [hU_diag f f2, hne.symm]
      · intro h; exact (h (mem_univ f)).elim
    rw [← hf x, ← hf y, hxy]
  have hUR_divg : ∀ x : D → ℝ, ∀ v : G.V, divg G (UR *ᵥ x) v = 0 := by
    intro x v
    have hlin : divg G (UR *ᵥ x) v = ∑ f : D, x f * divg G (fun e => (U e f : ℝ)) v := by
      unfold divg
      simp_rw [Matrix.mulVec, dotProduct, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases hh : G.h e = v <;> by_cases ht : G.t e = v <;>
        simp [hh, ht, UR, mul_comm]
    rw [hlin]
    refine sum_eq_zero fun f _ => ?_
    have h0 : divg G (fun e => (U e f : ℝ)) v = ((divg G (fun e => U e f) v : ℤ) : ℝ) := by
      unfold divg; push_cast; refine sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h0, hU_divg f v, Int.cast_zero, mul_zero]
  let c (e : G.E) : ℝ := 1 - p e
  have hc_pos : ∀ e, 0 < c e := fun e => sub_pos.mpr (hp_lt e)
  have hrank : ∀ F : Finset G.E, ∑ e ∈ F, c e ≤
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun e : {e : G.E // e ∈ F} => UR e.1)) : ℝ) := by
    intro F
    have h1 := p_rank_bound G p (fun e => le_of_lt (hp_pos e)) hp_sum hp_sub F
    have h2 := hU_rank F
    have h2R : (Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun e : {e : G.E // e ∈ F} => (fun f : D => (U e.1 f : ℝ)))) : ℝ) +
        (numComps (subEdges G Fᶜ) : ℝ) = (F.card : ℝ) + 1 := by exact_mod_cast h2
    have hsame : (fun e : {e : G.E // e ∈ F} => UR e.1) =
        (fun e : {e : G.E // e ∈ F} => (fun f : D => (U e.1 f : ℝ))) := rfl
    rw [hsame]
    linarith
  -- Prescribe the boundary via integer routing!
  let γ (v : G.V) : ZMod 3 := 2 * (β v + ((divg G (fun _ => (1 : ℤ)) v : ℤ) : ZMod 3))
  have hγ_sum : ∑ v : G.V, γ v = 0 := by
    unfold γ
    rw [← mul_sum, sum_add_distrib, hbal, zero_add]
    have h1 : (∑ v : G.V, ((divg G (fun _ => (1 : ℤ)) v : ℤ) : ZMod 3)) =
        ((∑ v : G.V, divg G (fun _ => (1 : ℤ)) v : ℤ) : ZMod 3) := (Int.cast_sum _ _).symm
    rw [h1, divg_sum_univ, Int.cast_zero, mul_zero]
  obtain ⟨v0⟩ := hVne
  let g (v : G.V) : ℤ :=
    if v = v0 then - ∑ w ∈ univ.erase v0, ((γ w).val : ℤ) else ((γ v).val : ℤ)
  have hg_sum : ∑ v : G.V, g v = 0 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ v0)]
    have h1 : g v0 = - ∑ w ∈ univ.erase v0, ((γ w).val : ℤ) := by simp [g]
    have h2 : ∑ w ∈ univ.erase v0, g w = ∑ w ∈ univ.erase v0, ((γ w).val : ℤ) :=
      sum_congr rfl fun w hw => by simp [g, (mem_erase.mp hw).1]
    rw [h1, h2, neg_add_cancel]
  have hg_mod : ∀ v : G.V, (g v : ZMod 3) = γ v := by
    intro v
    by_cases hv : v = v0
    · subst hv
      simp only [g, if_true, Int.cast_neg, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]
      have htot := hγ_sum
      rw [← Finset.add_sum_erase _ _ (mem_univ v)] at htot
      exact (eq_neg_of_add_eq_zero_left htot).symm
    · simp only [g, if_neg hv, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hconnU : Connected (subEdges G univ) := fun u v => (reach_subEdges_univ_iff G).mpr (hconn u v)
  obtain ⟨a, _, ha_div⟩ := tree_routing G hconnU g hg_sum
  let b (e : G.E) : ℝ := ((1 : ℝ) / 2 - (a e : ℝ)) / 3
  -- Minimize `H_b x = sup_{e} (distZ ((UR *ᵥ x) e - b e) - p e / 2)` on compact `[0, 1]^D`!
  let Hb (x : D → ℝ) : ℝ :=
    univ.sup' hEne fun e => distZ ((UR *ᵥ x) e - b e) - p e / 2
  have hHb_per : ∀ (x : D → ℝ) (k : D → ℤ), Hb (fun d => x d + (k d : ℝ)) = Hb x := by
    intro x k
    unfold Hb
    refine Finset.sup'_congr hEne rfl fun e _ => ?_
    congr 1
    have hshift : (UR *ᵥ fun d => x d + (k d : ℝ)) e - b e =
        ((UR *ᵥ x) e - b e) + ((∑ d : D, U e d * k d : ℤ) : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, UR, Matrix.map_apply]
      push_cast
      have : (∑ d : D, (U e d : ℝ) * (x d + (k d : ℝ))) =
          (∑ d : D, (U e d : ℝ) * x d) + ∑ d : D, (U e d : ℝ) * (k d : ℝ) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun d _ => by ring
      linarith
    rw [hshift, distZ_add_int]
  let Q : Set (D → ℝ) := Set.pi Set.univ fun _ : D => Set.Icc (0 : ℝ) 1
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have h0Q : (0 : D → ℝ) ∈ Q := fun _ _ => ⟨le_refl 0, zero_le_one⟩
  have hHb_cont : Continuous Hb := by
    have hsup_cont : ∀ (S : Finset G.E) (hS : S.Nonempty),
        Continuous (fun x : D → ℝ => S.sup' hS fun e => distZ ((UR *ᵥ x) e - b e) - p e / 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hS; exact (not_nonempty_empty hS).elim
      | @insert e S heS ih =>
        intro _
        have he_cont : Continuous (fun x : D → ℝ => distZ ((UR *ᵥ x) e - b e) - p e / 2) := by
          refine (continuous_distZ.comp ?_).sub continuous_const
          have hlin : Continuous (fun x : D → ℝ => (UR *ᵥ x) e) := by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum univ fun d _ => continuous_const.mul (continuous_apply d)
          exact hlin.sub continuous_const
        by_cases hSne : S.Nonempty
        · have heq : (fun x : D → ℝ => (insert e S).sup' (insert_nonempty e S)
              fun e' => distZ ((UR *ᵥ x) e' - b e') - p e' / 2) =
              fun x : D → ℝ => max (distZ ((UR *ᵥ x) e - b e) - p e / 2)
                (S.sup' hSne fun e' => distZ ((UR *ᵥ x) e' - b e') - p e' / 2) := by
            ext x; exact Finset.sup'_insert hSne _
          rw [heq]
          exact he_cont.max (ih hSne)
        · rw [not_nonempty_iff_eq_empty] at hSne
          subst hSne
          simpa using he_cont
    exact hsup_cont univ hEne
  obtain ⟨xopt, _, hxopt_min⟩ := hQ_comp.exists_isMinOn ⟨0, h0Q⟩ hHb_cont.continuousOn
  have hxopt_glob : ∀ x : D → ℝ, Hb xopt ≤ Hb x := by
    intro x
    let k : D → ℤ := fun d => - ⌊x d⌋
    have hx'Q : (fun d => x d + (k d : ℝ)) ∈ Q := by
      intro d _
      simp only [k, Int.cast_neg, Set.mem_Icc]
      exact ⟨by linarith [Int.floor_le (x d)], by linarith [Int.lt_floor_add_one (x d)]⟩
    rw [← hHb_per x k]
    exact hxopt_min hx'Q
  have hHb_le_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → Hb xopt ≤ ε / 2 := by
    intro ε hε0 hε1
    obtain ⟨w, hw, hlev⟩ := exists_leverage_weights U hUR_inj c hc_pos hrank hε0 hε1
    obtain ⟨xε, hxε⟩ := exists_approx_from_weights U hUR_inj w hw b
    refine le_trans (hxopt_glob xε) ?_
    unfold Hb
    rw [Finset.sup'_le_iff]
    intro e _
    have h1 : distZ ((UR *ᵥ xε) e - b e) ≤
        (1 - w e * dotProduct (UR e) ((weightedGram UR w)⁻¹ *ᵥ UR e)) / 2 := hxε e
    have h2 : (1 - ε) * c e ≤ w e * dotProduct (UR e) ((weightedGram UR w)⁻¹ *ᵥ UR e) := hlev e
    have h3 : c e = 1 - p e := rfl
    have h4 : 0 < p e := hp_pos e
    nlinarith
  have hHb_le_zero : Hb xopt ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let ε : ℝ := min (1 / 2) (Hb xopt)
    have hε0 : 0 < ε := lt_min (by norm_num) hpos
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hle := hHb_le_eps ε hε0 hε1
    have hle2 : ε ≤ Hb xopt := min_le_right _ _
    linarith
  let z (e : G.E) : ℤ := round ((UR *ᵥ xopt) e - b e)
  let u (e : G.E) : ℝ := 6 * ((UR *ᵥ xopt) e - b e - (z e : ℝ))
  let η (v : G.V) : ℤ := 2 * divg G a v - divg G (fun _ => (1 : ℤ)) v - 6 * divg G z v
  refine ⟨u, η, ?_, ?_, ?_, ?_⟩
  · intro e
    have hsup : distZ ((UR *ᵥ xopt) e - b e) - p e / 2 ≤ Hb xopt :=
      Finset.le_sup' (fun e' => distZ ((UR *ᵥ xopt) e' - b e') - p e' / 2) (mem_univ e)
    have hd : |(UR *ᵥ xopt) e - b e - (z e : ℝ)| ≤ p e / 2 := by
      unfold distZ at hsup; linarith
    unfold u
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  · intro v
    have hu_eq : ∀ e : G.E, u e = 6 * (UR *ᵥ xopt) e + (2 * (a e : ℝ) - 1) - 6 * (z e : ℝ) := by
      intro e; unfold u b; ring
    have hdiv_u : divg G u v =
        6 * divg G (UR *ᵥ xopt) v + (2 * divg G (fun e => (a e : ℝ)) v -
          divg G (fun _ => (1 : ℝ)) v) - 6 * divg G (fun e => (z e : ℝ)) v := by
      unfold divg
      simp_rw [hu_eq]
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hdiv_u, hUR_divg xopt v, mul_zero, zero_add]
    unfold η
    push_cast
    have hc1 : ((divg G a v : ℤ) : ℝ) = divg G (fun e => (a e : ℝ)) v := by
      unfold divg; push_cast; refine sum_congr rfl fun e _ => by split_ifs <;> simp
    have hc2 : ((divg G (fun _ => (1 : ℤ)) v : ℤ) : ℝ) = divg G (fun _ => (1 : ℝ)) v := by
      unfold divg; push_cast; refine sum_congr rfl fun e _ => by split_ifs <;> simp
    have hc3 : ((divg G z v : ℤ) : ℝ) = divg G (fun e => (z e : ℝ)) v := by
      unfold divg; push_cast; refine sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [hc1, hc2, hc3]
  · intro v
    unfold η
    rw [ha_div v]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [hg_mod v]
    unfold γ
    have h6 : (6 : ZMod 3) = 0 := by decide
    have h4 : (2 : ZMod 3) * 2 = 1 := by decide
    calc (2 : ZMod 3) * (2 * (β v + ((divg G (fun _ => (1 : ℤ)) v : ℤ) : ZMod 3))) -
          ((divg G (fun _ => (1 : ℤ)) v : ℤ) : ZMod 3) - 6 * ((divg G z v : ℤ) : ZMod 3)
        = (2 * 2) * (β v + ((divg G (fun _ => (1 : ℤ)) v : ℤ) : ZMod 3)) -
          ((divg G (fun _ => (1 : ℤ)) v : ℤ) : ZMod 3) - 0 * ((divg G z v : ℤ) : ZMod 3) := by
            rw [← mul_assoc, h6]
      _ = β v := by rw [h4, one_mul, zero_mul, sub_zero, add_sub_cancel_right]
  · intro v
    have hpar := bdyZ_parity G (fun _ => true) v
    have h1 : bdyZ G (fun _ => true) v = divg G (fun _ => (1 : ℤ)) v := rfl
    rw [h1] at hpar
    unfold η
    omega

end CoordinateCover

section JafariPart4A

/-- Potential of a multigraph: `P(G) = 3|V| - |E|`. -/
def potential (G : MGraph) : ℤ :=
  3 * (Fintype.card G.V : ℤ) - (Fintype.card G.E : ℤ)

/-- Contraction saving of a vertex subset `X`: `σ_G(X) = 3(|X| - 1) - e_G(X)`. -/
def saving (G : MGraph) (X : Finset G.V) : ℤ :=
  3 * ((X.card : ℤ) - 1) - ((innerEdges G X).card : ℤ)

/-- `(3, 6)`-tight simple graph on at least 3 vertices. -/
def Tight (G : MGraph) : Prop :=
  Simple G ∧ 3 ≤ Fintype.card G.V ∧ Fintype.card G.E = 3 * Fintype.card G.V - 6 ∧
    ∀ Y : Finset G.V, 3 ≤ Y.card → (innerEdges G Y).card ≤ 3 * Y.card - 6

/-- A spanning subgraph that is strongly `Z_3`-connected makes the whole graph strongly `Z_3`-connected. -/
lemma stronglyZ3_subEdges_mono (G : MGraph) (F : Finset G.E)
    (hF : StronglyZ3Conn (subEdges G F)) : StronglyZ3Conn G := by
  intro β hbal
  let oOut : G.E → Bool := fun _ => true
  let res (v : G.V) : ZMod 3 :=
    β v - ((∑ e ∈ Fᶜ, ((if G.h e = v then osgn (oOut e) else 0) -
      (if G.t e = v then osgn (oOut e) else 0)) : ℤ) : ZMod 3)
  have hres_bal : Balanced (subEdges G F) res := by
    unfold Balanced res
    rw [sum_sub_distrib, hbal, zero_sub, neg_eq_zero]
    rw [← Int.cast_sum]
    have h0 : ∑ v : G.V, ∑ e ∈ Fᶜ, ((if G.h e = v then osgn (oOut e) else 0) -
        (if G.t e = v then osgn (oOut e) else 0)) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun e _ => ?_
      rw [sum_sub_distrib]; simp
    rw [h0, Int.cast_zero]
  obtain ⟨oIn, hoIn⟩ := hF res hres_bal
  refine ⟨fun e => if he : e ∈ F then oIn ⟨e, he⟩ else oOut e, fun v => ?_⟩
  have hsplit : bdyZ G (fun e => if he : e ∈ F then oIn ⟨e, he⟩ else oOut e) v =
      bdyZ (subEdges G F) oIn v +
      ∑ e ∈ Fᶜ, ((if G.h e = v then osgn (oOut e) else 0) -
        (if G.t e = v then osgn (oOut e) else 0)) := by
    unfold bdyZ divg
    rw [← sum_add_sum_compl F]
    congr 1
    · rw [← sum_coe_sort F (fun e =>
        (if G.h e = v then osgn (if he : e ∈ F then oIn ⟨e, he⟩ else oOut e) else 0) -
        (if G.t e = v then osgn (if he : e ∈ F then oIn ⟨e, he⟩ else oOut e) else 0))]
      refine sum_congr rfl fun e _ => by simp [e.2]
    · refine sum_congr rfl fun e he => ?_
      have heF : e ∉ F := mem_compl.mp he
      simp [heF]
  unfold bdy3
  rw [hsplit, Int.cast_add]
  have hIn := hoIn v
  unfold bdy3 at hIn
  rw [hIn]
  unfold res
  ring

/-- A 1-vertex loopless graph is strongly `Z_3`-connected. -/
lemma stronglyZ3_one_vertex (G : MGraph) (h1 : Fintype.card G.V = 1) : StronglyZ3Conn G := by
  intro β hbal
  have hsub : Subsingleton G.V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  have hEempty : IsEmpty G.E := ⟨fun e => G.loopless e (Subsingleton.elim _ _)⟩
  refine ⟨fun e => (IsEmpty.false e).elim, fun v => ?_⟩
  have hbv : β v = 0 := by
    have : univ = ({v} : Finset G.V) := by
      ext w; simp [Subsingleton.elim w v]
    unfold Balanced at hbal
    rw [this, sum_singleton] at hbal
    exact hbal
  rw [hbv]
  unfold bdy3 bdyZ divg
  simp

/-- A 2-vertex loopless graph with at least 2 parallel edges is strongly `Z_3`-connected. -/
lemma stronglyZ3_two_parallel (G : MGraph) (hV : Fintype.card G.V = 2) (hE : 2 ≤ Fintype.card G.E) :
    StronglyZ3Conn G := by
  classical
  have hpair : ∃ e1 e2 : G.E, e1 ≠ e2 := by
    have : 1 < (univ : Finset G.E).card := by rw [card_univ]; omega
    obtain ⟨e1, _, e2, _, hne⟩ := one_lt_card.mp this
    exact ⟨e1, e2, hne⟩
  obtain ⟨e1, e2, hne⟩ := hpair
  refine stronglyZ3_subEdges_mono G {e1, e2} ?_
  intro β hbal
  let u : G.V := G.h e1
  let v : G.V := G.t e1
  have huv : u ≠ v := (G.loopless e1).symm
  have hVuniv : (univ : Finset G.V) = {u, v} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, hV, card_pair huv]
  have hbal_uv : β u + β v = 0 := by
    unfold Balanced at hbal
    rw [hVuniv, sum_pair huv] at hbal
    exact hbal
  have he2_cases : (G.h e2 = u ∧ G.t e2 = v) ∨ (G.h e2 = v ∧ G.t e2 = u) := by
    have hh : G.h e2 ∈ ({u, v} : Finset G.V) := hVuniv ▸ mem_univ _
    have ht : G.t e2 ∈ ({u, v} : Finset G.V) := hVuniv ▸ mem_univ _
    have hne2 := G.loopless e2
    rcases mem_insert.mp hh with h1 | h1
    · rcases mem_insert.mp ht with h2 | h2
      · exact (hne2 (h2.trans h1.symm)).elim
      · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
    · rcases mem_insert.mp ht with h2 | h2
      · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
      · exact (hne2 ((mem_singleton.mp h2).trans (mem_singleton.mp h1).symm)).elim
  -- Choose orientations `(b1, b2)` on `{e1, e2}` achieving `β u` in `ZMod 3`!
  have h3vals : ∀ r : ZMod 3, ∃ s1 s2 : Bool, (osgn s1 : ZMod 3) + (osgn s2 : ZMod 3) = r := by
    decide
  obtain ⟨s1, s2, hs12⟩ := h3vals (β u)
  let s2' : Bool := if G.h e2 = u then s2 else !s2
  let o : (subEdges G {e1, e2}).E → Bool := fun e => if e.1 = e1 then s1 else s2'
  have ho_u : bdy3 (subEdges G {e1, e2}) o u = β u := by
    unfold bdy3 bdyZ divg
    have hsum : ∑ e : (subEdges G {e1, e2}).E,
        ((if G.h e.1 = u then osgn (o e) else 0) - (if G.t e.1 = u then osgn (o e) else 0)) =
        osgn s1 + osgn s2 := by
      have hcard : ({⟨e1, mem_insert_self _ _⟩, ⟨e2, mem_insert_of_mem (mem_singleton_self _)⟩} :
          Finset (subEdges G {e1, e2}).E) = univ := by
        ext ⟨e, he⟩
        simp only [mem_insert, mem_singleton, mem_univ, iff_true, Subtype.mk.injEq]
        exact mem_insert.mp he |>.imp id mem_singleton.mp
      rw [← hcard, sum_pair (fun h => hne (congrArg Subtype.val h))]
      have h1 : o ⟨e1, mem_insert_self _ _⟩ = s1 := by simp [o]
      have h2 : o ⟨e2, mem_insert_of_mem (mem_singleton_self _)⟩ = s2' := by simp [o, hne.symm]
      rw [h1, h2]
      rcases he2_cases with ⟨h2h, h2t⟩ | ⟨h2h, h2t⟩
      · have hs2' : s2' = s2 := by simp [s2', h2h]
        simp [u, v, huv.symm, h2h, h2t, hs2']
      · have hs2' : s2' = !s2 := by simp [s2', h2h, huv.symm]
        have hneg : - osgn (!s2) = osgn s2 := by cases s2 <;> simp [osgn]
        simp [u, v, huv.symm, h2h, h2t, hs2', hneg]
    rw [hsum, Int.cast_add, hs12]
  refine ⟨o, fun w => ?_⟩
  have hw : w ∈ ({u, v} : Finset G.V) := hVuniv ▸ mem_univ w
  rcases mem_insert.mp hw with rfl | hwv
  · exact ho_u
  · rw [mem_singleton.mp hwv]
    have hsum0 : bdy3 (subEdges G {e1, e2}) o u + bdy3 (subEdges G {e1, e2}) o v = 0 := by
      unfold bdy3
      rw [← Int.cast_add]
      have h0 := divg_sum_univ (subEdges G {e1, e2}) (fun e => osgn (o e))
      rw [hVuniv, sum_pair huv] at h0
      change ((bdyZ (subEdges G {e1, e2}) o u + bdyZ (subEdges G {e1, e2}) o v : ℤ) : ZMod 3) = 0
      rw [show bdyZ (subEdges G {e1, e2}) o u + bdyZ (subEdges G {e1, e2}) o v = 0 from h0, Int.cast_zero]
    rw [ho_u] at hsum0
    linear_combination hsum0 - hbal_uv

/-- Quotient multigraph `G / φ` identifying fibers of `φ : G.V → W` and deleting loops. -/
abbrev quotGraph (G : MGraph) {W : Type} [Fintype W] [DecidableEq W] (φ : G.V → W) : MGraph where
  V := W
  E := {e : G.E // φ (G.t e) ≠ φ (G.h e)}
  t e := φ (G.t e.1)
  h e := φ (G.h e.1)
  loopless e := e.2

/-- Induced quotient boundary `quotBdy G φ β w = ∑_{v ∈ φ⁻¹(w)} β v`. -/
def quotBdy (G : MGraph) {W : Type} [Fintype W] [DecidableEq W]
    (φ : G.V → W) (β : G.V → ZMod 3) (w : W) : ZMod 3 :=
  ∑ v ∈ univ.filter (fun v => φ v = w), β v

lemma quotBdy_balanced (G : MGraph) {W : Type} [Fintype W] [DecidableEq W]
    (φ : G.V → W) (β : G.V → ZMod 3) (hbal : Balanced G β) :
    Balanced (quotGraph G φ) (quotBdy G φ β) := by
  unfold Balanced quotBdy
  change ∑ w : W, ∑ v ∈ univ.filter (fun v => φ v = w), β v = 0
  rw [← sum_biUnion]
  · have hcov : (univ : Finset W).biUnion (fun w => univ.filter (fun v => φ v = w)) = univ := by
      ext v; simp
    rw [hcov]; exact hbal
  · intro w1 _ w2 _ hne
    simp only [Function.onFun, disjoint_left]
    intro v hv1 hv2
    exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)

lemma quotGraph_cutEdges_card (G : MGraph) {W : Type} [Fintype W] [DecidableEq W]
    (φ : G.V → W) (S : Finset W) :
    (cutEdges (quotGraph G φ) S).card = (cutEdges G (univ.filter fun v => φ v ∈ S)).card := by
  refine card_nbij (fun e : (quotGraph G φ).E => e.1) ?_ ?_ ?_
  · intro e he
    simpa [cutEdges] using he
  · intro e1 _ e2 _ heq; exact Subtype.ext heq
  · intro e he
    have hne : φ (G.t e) ≠ φ (G.h e) := by
      intro h; simp [cutEdges, h] at he
    exact ⟨⟨e, hne⟩, by simpa [cutEdges] using he, rfl⟩

lemma quotGraph_connected (G : MGraph) {W : Type} [Fintype W] [DecidableEq W]
    (φ : G.V → W) (hsurj : Function.Surjective φ) (hconn : Connected G) :
    Connected (quotGraph G φ) := by
  intro w1 w2
  obtain ⟨u1, rfl⟩ := hsurj w1
  obtain ⟨u2, rfl⟩ := hsurj w2
  have hr := hconn u1 u2
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    by_cases hφ : φ x = φ y
    · rw [← hφ]; exact ih
    · apply Relation.ReflTransGen.tail ih
      rcases hxy with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hne : φ (G.t e) ≠ φ (G.h e) := by rw [h1, h2]; exact hφ
        exact ⟨⟨e, hne⟩, Or.inl ⟨congrArg φ h1, congrArg φ h2⟩⟩
      · have hne : φ (G.t e) ≠ φ (G.h e) := by rw [h1, h2]; exact Ne.symm hφ
        exact ⟨⟨e, hne⟩, Or.inr ⟨congrArg φ h1, congrArg φ h2⟩⟩

lemma quotGraph_bridgeless (G : MGraph) {W : Type} [Fintype W] [DecidableEq W]
    (φ : G.V → W) (hsurj : Function.Surjective φ) (hbl : Bridgeless G) :
    Bridgeless (quotGraph G φ) := by
  intro S hSne hSneU
  rw [quotGraph_cutEdges_card]
  obtain ⟨w0, hw0⟩ := hSne
  obtain ⟨v0, rfl⟩ := hsurj w0
  have hpre_ne : (univ.filter fun v : G.V => φ v ∈ S).Nonempty :=
    ⟨v0, mem_filter.mpr ⟨mem_univ _, hw0⟩⟩
  have hpre_neU : (univ.filter fun v : G.V => φ v ∈ S) ≠ univ := by
    intro heq
    apply hSneU
    ext w
    simp only [mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := hsurj w
    have : v ∈ univ.filter fun v => φ v ∈ S := by rw [heq]; exact mem_univ v
    exact (mem_filter.mp this).2
  exact hbl _ hpre_ne hpre_neU

lemma quotGraph_potential (G : MGraph) {W : Type} [Fintype W] [DecidableEq W] (φ : G.V → W) :
    potential G = potential (quotGraph G φ) +
      ∑ w : W, saving G (univ.filter fun v => φ v = w) := by
  have hV : ∑ w : W, (univ.filter fun v : G.V => φ v = w).card = Fintype.card G.V := by
    rw [← card_biUnion]
    · have : (univ : Finset W).biUnion (fun w => univ.filter fun v : G.V => φ v = w) = univ := by
        ext v; simp
      rw [this, card_univ]
    · intro w1 _ w2 _ hne
      simp only [Function.onFun, disjoint_left]
      intro v hv1 hv2
      exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hE : (Fintype.card (quotGraph G φ).E) +
      ∑ w : W, (innerEdges G (univ.filter fun v => φ v = w)).card = Fintype.card G.E := by
    have hdisj : ((univ : Finset W) : Set W).PairwiseDisjoint
        (fun w => innerEdges G (univ.filter fun v => φ v = w)) := by
      intro w1 _ w2 _ hne
      simp only [Function.onFun, disjoint_left]
      intro e he1 he2
      have h1 := (mem_filter.mp (mem_filter.mp he1).2.1).2
      have h2 := (mem_filter.mp (mem_filter.mp he2).2.1).2
      exact hne (h1.symm.trans h2)
    rw [← card_biUnion hdisj]
    have hpart : (univ.filter fun e : G.E => φ (G.t e) ≠ φ (G.h e)).card +
        ((univ : Finset W).biUnion fun w => innerEdges G (univ.filter fun v => φ v = w)).card =
        Fintype.card G.E := by
      have hdisj2 : Disjoint (univ.filter fun e : G.E => φ (G.t e) ≠ φ (G.h e))
          ((univ : Finset W).biUnion fun w => innerEdges G (univ.filter fun v => φ v = w)) := by
        rw [disjoint_left]
        intro e he1 he2
        obtain ⟨w, _, hw⟩ := mem_biUnion.mp he2
        have hh := (mem_filter.mp (mem_filter.mp hw).2.1).2
        have ht := (mem_filter.mp (mem_filter.mp hw).2.2).2
        exact (mem_filter.mp he1).2 (ht.trans hh.symm)
      have hunion : (univ.filter fun e : G.E => φ (G.t e) ≠ φ (G.h e)) ∪
          ((univ : Finset W).biUnion fun w => innerEdges G (univ.filter fun v => φ v = w)) = univ := by
        ext e
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion, innerEdges, iff_true]
        by_cases h : φ (G.t e) = φ (G.h e)
        · exact Or.inr ⟨φ (G.h e), rfl, h⟩
        · exact Or.inl h
      rw [← card_union_of_disjoint hdisj2, hunion, card_univ]
    have hcardQ : Fintype.card (quotGraph G φ).E =
        (univ.filter fun e : G.E => φ (G.t e) ≠ φ (G.h e)).card := by
      change Fintype.card {e : G.E // φ (G.t e) ≠ φ (G.h e)} = _
      rw [Fintype.card_subtype]
    rw [hcardQ]
    exact hpart
  unfold potential saving
  simp_rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hVZ : (∑ w : W, ((univ.filter fun v : G.V => φ v = w).card : ℤ)) = (Fintype.card G.V : ℤ) := by
    exact_mod_cast hV
  have hEZ : (Fintype.card (quotGraph G φ).E : ℤ) +
      ∑ w : W, ((innerEdges G (univ.filter fun v => φ v = w)).card : ℤ) = (Fintype.card G.E : ℤ) := by
    exact_mod_cast hE
  change 3 * (Fintype.card G.V : ℤ) - (Fintype.card G.E : ℤ) =
    (3 * (Fintype.card W : ℤ) - (Fintype.card (quotGraph G φ).E : ℤ)) + _
  linarith

/-- Contracting a single edge `e₀` identifies `h e₀` with `t e₀`. -/
def contractEdgeMap (G : MGraph) (e0 : G.E) : G.V → {w : G.V // w ≠ G.h e0} := fun v =>
  if hv : v = G.h e0 then ⟨G.t e0, G.loopless e0⟩ else ⟨v, hv⟩

lemma contractEdgeMap_surjective (G : MGraph) (e0 : G.E) :
    Function.Surjective (contractEdgeMap G e0) := fun w =>
  ⟨w.1, by simp [contractEdgeMap, w.2]⟩

abbrev contractEdge (G : MGraph) (e0 : G.E) : MGraph :=
  quotGraph G (contractEdgeMap G e0)

abbrev contractEdgeBdy (G : MGraph) (e0 : G.E) (β : G.V → ZMod 3) :
    {w : G.V // w ≠ G.h e0} → ZMod 3 :=
  quotBdy G (contractEdgeMap G e0) β

/-- Contraction-critical pair `(G, β)`: infeasible, but every single-edge contraction is feasible. -/
def ContractionCritical (G : MGraph) (β : G.V → ZMod 3) : Prop :=
  ¬ Feasible G β ∧ ∀ e : G.E, Feasible (contractEdge G e) (contractEdgeBdy G e β)

/-- Lifting an orientation across a quotient when a single fiber `S` is strongly `Z_3`-connected
and all other fibers are singletons. -/
lemma lift_of_stronglyZ3_set (G : MGraph) (β : G.V → ZMod 3)
    {S : Finset G.V} {s0 : G.V} (hs0 : s0 ∈ S)
    (hSZ3 : StronglyZ3Conn (induce G S)) :
    let φ : G.V → {w : G.V // w ∉ S ∨ w = s0} := fun v =>
      if hv : v ∈ S then ⟨s0, Or.inr rfl⟩ else ⟨v, Or.inl hv⟩
    Feasible (quotGraph G φ) (quotBdy G φ β) → Feasible G β := by
  intro φ ⟨oQ, hoQ⟩
  -- Orient edges outside `innerEdges G S` via `oQ`; lift residual boundary inside `induce G S`!
  have hne_of_not_inner : ∀ e : G.E, e ∉ innerEdges G S → φ (G.t e) ≠ φ (G.h e) := by
    intro e he hEq
    simp only [innerEdges, mem_filter, mem_univ, true_and] at he
    by_cases ht : G.t e ∈ S <;> by_cases hh : G.h e ∈ S
    · exact he ⟨hh, ht⟩
    · have : s0 = G.h e := by
        have := congrArg Subtype.val hEq
        simpa [φ, ht, hh] using this
      exact hh (this ▸ hs0)
    · have : G.t e = s0 := by
        have := congrArg Subtype.val hEq
        simpa [φ, ht, hh] using this
      exact ht (this.symm ▸ hs0)
    · have : G.t e = G.h e := by
        have := congrArg Subtype.val hEq
        simpa [φ, ht, hh] using this
      exact G.loopless e this
  have hnot_inner_of_ne : ∀ e : G.E, φ (G.t e) ≠ φ (G.h e) → e ∉ innerEdges G S := by
    intro e hne hin
    simp only [innerEdges, mem_filter, mem_univ, true_and] at hin
    apply hne
    simp [φ, hin.1, hin.2]
  let outContrib (v : G.V) : ℤ :=
    ∑ e : (quotGraph G φ).E,
      ((if G.h e.1 = v then osgn (oQ e) else 0) - (if G.t e.1 = v then osgn (oQ e) else 0))
  have hout_S : ∑ v ∈ S, outContrib v = bdyZ (quotGraph G φ) oQ ⟨s0, Or.inr rfl⟩ := by
    unfold outContrib bdyZ divg
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_sub_distrib]
    have h1 : (∑ v ∈ S, if G.h e.1 = v then osgn (oQ e) else 0) =
        if (quotGraph G φ).h e = ⟨s0, Or.inr rfl⟩ then osgn (oQ e) else 0 := by
      by_cases hh : G.h e.1 ∈ S
      · have hφh : (quotGraph G φ).h e = ⟨s0, Or.inr rfl⟩ := by simp [quotGraph, φ, hh]
        rw [if_pos hφh, Finset.sum_eq_single (G.h e.1)]
        · simp
        · intro v _ hne; simp [hne.symm]
        · intro h; exact (h hh).elim
      · have hφh : (quotGraph G φ).h e ≠ ⟨s0, Or.inr rfl⟩ := by
          intro heq
          have hval : G.h e.1 = s0 := by
            have := congrArg Subtype.val heq
            simpa [quotGraph, φ, hh] using this
          exact hh (hval.symm ▸ hs0)
        rw [if_neg hφh]
        exact sum_eq_zero fun v hv => if_neg (fun (heq : G.h e.1 = v) => hh (heq.symm ▸ hv))
    have h2 : (∑ v ∈ S, if G.t e.1 = v then osgn (oQ e) else 0) =
        if (quotGraph G φ).t e = ⟨s0, Or.inr rfl⟩ then osgn (oQ e) else 0 := by
      by_cases ht : G.t e.1 ∈ S
      · have hφt : (quotGraph G φ).t e = ⟨s0, Or.inr rfl⟩ := by simp [quotGraph, φ, ht]
        rw [if_pos hφt, Finset.sum_eq_single (G.t e.1)]
        · simp
        · intro v _ hne; simp [hne.symm]
        · intro h; exact (h ht).elim
      · have hφt : (quotGraph G φ).t e ≠ ⟨s0, Or.inr rfl⟩ := by
          intro heq
          have hval : G.t e.1 = s0 := by
            have := congrArg Subtype.val heq
            simpa [quotGraph, φ, ht] using this
          exact ht (hval.symm ▸ hs0)
        rw [if_neg hφt]
        exact sum_eq_zero fun v hv => if_neg (fun (heq : G.t e.1 = v) => ht (heq.symm ▸ hv))
    rw [h1, h2]
  have hout_notS : ∀ v : G.V, ∀ hv : v ∉ S,
      outContrib v = bdyZ (quotGraph G φ) oQ ⟨v, Or.inl hv⟩ := by
    intro v hv
    unfold outContrib bdyZ divg
    refine sum_congr rfl fun e _ => ?_
    have hh_iff : G.h e.1 = v ↔ (quotGraph G φ).h e = ⟨v, Or.inl hv⟩ := by
      constructor
      · intro h; simp [quotGraph, φ, h, hv]
      · intro h
        have hv' := congrArg Subtype.val h
        by_cases hS : G.h e.1 ∈ S
        · simp only [φ, dif_pos hS] at hv'
          rw [← hv'] at hv; exact (hv hs0).elim
        · simpa [quotGraph, φ, dif_neg hS] using hv'
    have ht_iff : G.t e.1 = v ↔ (quotGraph G φ).t e = ⟨v, Or.inl hv⟩ := by
      constructor
      · intro h; simp [quotGraph, φ, h, hv]
      · intro h
        have hv' := congrArg Subtype.val h
        by_cases hS : G.t e.1 ∈ S
        · simp only [φ, dif_pos hS] at hv'
          rw [← hv'] at hv; exact (hv hs0).elim
        · simpa [quotGraph, φ, dif_neg hS] using hv'
    simp [hh_iff, ht_iff]
  let res : (induce G S).V → ZMod 3 := fun v => β v.1 - (outContrib v.1 : ZMod 3)
  have hres_bal : Balanced (induce G S) res := by
    unfold Balanced res
    rw [sum_sub_distrib, ← Int.cast_sum]
    have hS1 : (∑ v : (induce G S).V, β v.1) = quotBdy G φ β ⟨s0, Or.inr rfl⟩ := by
      rw [sum_coe_sort S β]
      unfold quotBdy
      congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hv; simp [φ, hv]
      · intro hEq
        by_cases hv : v ∈ S
        · exact hv
        · have : v = s0 := by
            have := congrArg Subtype.val hEq
            simpa [φ, hv] using this
          exact (hv (this ▸ hs0)).elim
    have hS2 : (∑ v : (induce G S).V, outContrib v.1) = bdyZ (quotGraph G φ) oQ ⟨s0, Or.inr rfl⟩ := by
      rw [sum_coe_sort S outContrib, hout_S]
    rw [hS1, hS2]
    have hQ0 := hoQ ⟨s0, Or.inr rfl⟩
    unfold bdy3 at hQ0
    rw [hQ0, sub_self]
  obtain ⟨oIn, hoIn⟩ := hSZ3 res hres_bal
  let o : G.E → Bool := fun e =>
    if h : G.h e ∈ S ∧ G.t e ∈ S then oIn ⟨e, h⟩
    else oQ ⟨e, hne_of_not_inner e (by simp [innerEdges, h])⟩
  refine ⟨o, fun v => ?_⟩
  have hsplit : bdyZ G o v =
      (if hv : v ∈ S then bdyZ (induce G S) oIn ⟨v, hv⟩ else 0) + outContrib v := by
    unfold bdyZ divg
    rw [← sum_add_sum_compl (innerEdges G S)]
    congr 1
    · by_cases hv : v ∈ S
      · rw [dif_pos hv]
        symm
        refine sum_nbij (fun e : (induce G S).E => e.1) ?_ ?_ ?_ ?_
        · intro e _; simp [innerEdges, e.2]
        · intro e1 _ e2 _ h; exact Subtype.ext h
        · intro e he
          have h2 := (mem_filter.mp he).2
          exact ⟨⟨e, h2⟩, mem_univ _, rfl⟩
        · intro e _
          simp only [o, dif_pos e.2, induce, Subtype.mk.injEq]
      · rw [dif_neg hv]
        refine sum_eq_zero fun e he => ?_
        have h2 := (mem_filter.mp he).2
        have hnh : G.h e ≠ v := fun h => hv (h ▸ h2.1)
        have hnt : G.t e ≠ v := fun h => hv (h ▸ h2.2)
        simp [hnh, hnt]
    · unfold outContrib
      symm
      refine sum_nbij (fun e : (quotGraph G φ).E => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact mem_compl.mpr (hnot_inner_of_ne e.1 e.2)
      · intro e1 _ e2 _ h; exact Subtype.ext h
      · intro e he
        exact ⟨⟨e, hne_of_not_inner e (mem_compl.mp he)⟩, mem_univ _, rfl⟩
      · intro e _
        have hnot : ¬ (G.h e.1 ∈ S ∧ G.t e.1 ∈ S) := by
          have := hnot_inner_of_ne e.1 e.2
          simpa [innerEdges] using this
        simp only [o, dif_neg hnot]
  unfold bdy3
  rw [hsplit, Int.cast_add]
  by_cases hv : v ∈ S
  · rw [dif_pos hv]
    have hIn := hoIn ⟨v, hv⟩
    unfold bdy3 at hIn
    rw [hIn]
    unfold res
    ring
  · rw [dif_neg hv, Int.cast_zero, zero_add, hout_notS v hv]
    have hQ := hoQ ⟨v, Or.inl hv⟩
    unfold bdy3 at hQ
    rw [hQ]
    unfold quotBdy
    have hfilt : (univ.filter fun u : G.V => φ u = ⟨v, Or.inl hv⟩) = {v} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro heq
        have hval := congrArg Subtype.val heq
        by_cases hu : u ∈ S
        · simp only [φ, dif_pos hu] at hval
          exact (hv (hval ▸ hs0)).elim
        · simpa [φ, dif_neg hu] using hval
      · rintro rfl; simp [φ, hv]
    rw [hfilt, sum_singleton]

/-- Every connected bridgeless contraction-critical pair is `Z_3`-reduced on at least 3 vertices. -/
lemma contractionCritical_reduced (G : MGraph) (β : G.V → ZMod 3)
    (hbl : Bridgeless G) (hbal : Balanced G β) (hcc : ContractionCritical G β) :
    Z3Reduced G ∧ 3 ≤ Fintype.card G.V := by
  have hVge3 : 3 ≤ Fintype.card G.V := by
    by_contra hlt
    have hVle2 : Fintype.card G.V ≤ 2 := by omega
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : Fintype.card G.V < 3)) with hlt2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card G.V) with h0 | hpos
      · have hEmp : IsEmpty G.V := Fintype.card_eq_zero_iff.mp h0
        exact hcc.1 ⟨fun e => (IsEmpty.false (G.t e)).elim, fun v => (IsEmpty.false v).elim⟩
      · have h1 : Fintype.card G.V = 1 := by omega
        exact hcc.1 (stronglyZ3_one_vertex G h1 β hbal)
    · -- `|V| = 2` and bridgeless ⇒ `|E| ≥ 2`!
      have hVne : Nonempty G.V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨u⟩ := hVne
      have hneU : ({u} : Finset G.V) ≠ univ := by
        intro heq
        have : Fintype.card G.V = 1 := by rw [← card_univ, ← heq, card_singleton]
        omega
      have hcut2 : 2 ≤ (cutEdges G {u}).card := hbl {u} (singleton_nonempty u) hneU
      have hE2 : 2 ≤ Fintype.card G.E := le_trans hcut2 (by rw [← card_univ]; exact card_le_univ _)
      exact hcc.1 (stronglyZ3_two_parallel G h2 hE2 β hbal)
  refine ⟨?_, hVge3⟩
  intro S hScard hSZ3
  -- First, `induce G S` must have at least one edge (else cannot realize `(1, 2, 0, ...)`!).
  have hE_ne : (innerEdges G S).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < S.card)
    let γ : (induce G S).V → ZMod 3 := fun x =>
      if x.1 = u then 1 else if x.1 = v then 2 else 0
    have hγ_bal : Balanced (induce G S) γ := by
      unfold Balanced
      rw [sum_coe_sort S (fun x => if x = u then (1 : ZMod 3) else if x = v then 2 else 0)]
      have hsub : ({u, v} : Finset G.V) ⊆ S := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx2
        · exact hu
        · rw [mem_singleton.mp hx2]; exact hv
      rw [← sum_subset hsub]
      · rw [sum_pair huv]; simp [huv.symm]; decide
      · intro x _ hnot
        have h1 : x ≠ u := fun h => hnot (h ▸ mem_insert_self _ _)
        have h2 : x ≠ v := fun h => hnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
        simp [h1, h2]
    obtain ⟨o, ho⟩ := hSZ3 γ hγ_bal
    have hou := ho ⟨u, hu⟩
    have hzero : bdy3 (induce G S) o ⟨u, hu⟩ = 0 := by
      unfold bdy3 bdyZ divg
      have hEmpE : IsEmpty (induce G S).E := ⟨fun e => by
        have : e.1 ∈ innerEdges G S := mem_filter.mpr ⟨mem_univ _, e.2⟩
        rw [hempty] at this; exact notMem_empty _ this⟩
      simp
    rw [hzero] at hou
    simp only [γ, if_true] at hou
    exact absurd hou (by decide)
  obtain ⟨e0, he0⟩ := hE_ne
  have he0_mem : G.h e0 ∈ S ∧ G.t e0 ∈ S := (mem_filter.mp he0).2
  have hs0 : G.t e0 ∈ S := he0_mem.2
  -- From `Feasible (contractEdge G e0) (contractEdgeBdy G e0 β)`, project to `G / S`!
  obtain ⟨oE, hoE⟩ := hcc.2 e0
  let φS : G.V → {w : G.V // w ∉ S ∨ w = G.t e0} := fun v =>
    if hv : v ∈ S then ⟨G.t e0, Or.inr rfl⟩ else ⟨v, Or.inl hv⟩
  have hQ_feas : Feasible (quotGraph G φS) (quotBdy G φS β) := by
    have htoE : ∀ e : (quotGraph G φS).E,
        contractEdgeMap G e0 (G.t e.1) ≠ contractEdgeMap G e0 (G.h e.1) := by
      intro e hEq
      apply e.2
      have hval := congrArg Subtype.val hEq
      by_cases ht : G.t e.1 = G.h e0 <;> by_cases hh : G.h e.1 = G.h e0
      · exact (G.loopless e.1 (ht.trans hh.symm)).elim
      · simp only [contractEdgeMap, dif_pos ht, dif_neg hh] at hval
        have h1 : G.t e.1 ∈ S := by rw [ht]; exact he0_mem.1
        have h2 : G.h e.1 ∈ S := by rw [← hval]; exact he0_mem.2
        simp [φS, h1, h2]
      · simp only [contractEdgeMap, dif_neg ht, dif_pos hh] at hval
        have h1 : G.t e.1 ∈ S := by rw [hval]; exact he0_mem.2
        have h2 : G.h e.1 ∈ S := by rw [hh]; exact he0_mem.1
        simp [φS, h1, h2]
      · simp only [contractEdgeMap, dif_neg ht, dif_neg hh] at hval
        exact (G.loopless e.1 hval).elim
    let oS : (quotGraph G φS).E → Bool := fun e => oE ⟨e.1, htoE e⟩
    refine ⟨oS, fun w => ?_⟩
    -- Project vertices `u : (contractEdge G e0).V` whose fiber under `φS` equals `w`!
    let fibW : Finset {u : G.V // u ≠ G.h e0} := univ.filter fun u => φS u.1 = w
    have hsum_bdy : ∑ u ∈ fibW, bdy3 (contractEdge G e0) oE u = quotBdy G φS β w := by
      calc ∑ u ∈ fibW, bdy3 (contractEdge G e0) oE u
          = ∑ u ∈ fibW, contractEdgeBdy G e0 β u := sum_congr rfl fun u _ => hoE u
        _ = quotBdy G φS β w := by
            unfold contractEdgeBdy quotBdy
            rw [← sum_biUnion]
            · congr 1
              ext v
              simp only [mem_biUnion, mem_filter, mem_univ, true_and, fibW]
              constructor
              · rintro ⟨u, huw, huv⟩
                by_cases hvh : v = G.h e0
                · have hu_eq : u = ⟨G.t e0, G.loopless e0⟩ := by
                    simpa [contractEdgeMap, hvh] using huv.symm
                  rw [hu_eq] at huw
                  have hφv : φS v = ⟨G.t e0, Or.inr rfl⟩ := by simp [φS, hvh ▸ he0_mem.1]
                  have hφt : φS (G.t e0) = ⟨G.t e0, Or.inr rfl⟩ := by simp [φS, hs0]
                  rw [hφv, ← hφt, huw]
                · have hu_eq : u.1 = v := by
                    have := congrArg Subtype.val huv
                    simpa [contractEdgeMap, hvh] using this.symm
                  rw [← hu_eq]; exact huw
              · intro hvw
                refine ⟨contractEdgeMap G e0 v, ?_, rfl⟩
                by_cases hvh : v = G.h e0
                · simp only [contractEdgeMap, dif_pos hvh]
                  have hφv : φS v = ⟨G.t e0, Or.inr rfl⟩ := by simp [φS, hvh ▸ he0_mem.1]
                  have hφt : φS (G.t e0) = ⟨G.t e0, Or.inr rfl⟩ := by simp [φS, hs0]
                  rw [hφt, ← hφv, hvw]
                · simp only [contractEdgeMap, dif_neg hvh]; exact hvw
            · intro u1 _ u2 _ hne
              simp only [Function.onFun, disjoint_left]
              intro v hv1 hv2
              exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
    rw [← hsum_bdy]
    unfold bdy3
    rw [← Int.cast_sum]
    congr 1
    -- Compare `bdyZ (quotGraph G φS) oS w` with `∑ u ∈ fibW, bdyZ (contractEdge G e0) oE u`!
    unfold bdyZ
    rw [cut_balance (contractEdge G e0) (fun e => osgn (oE e)) fibW]
    unfold divg
    have hmem_fib : ∀ v : G.V, contractEdgeMap G e0 v ∈ fibW ↔ φS v = w := by
      intro v
      simp only [fibW, mem_filter, mem_univ, true_and]
      by_cases hvh : v = G.h e0
      · simp only [contractEdgeMap, dif_pos hvh]
        have h1 : φS (G.t e0) = ⟨G.t e0, Or.inr rfl⟩ := by simp [φS, hs0]
        have h2 : φS v = ⟨G.t e0, Or.inr rfl⟩ := by simp [φS, hvh ▸ he0_mem.1]
        rw [h1, h2]
      · simp only [contractEdgeMap, dif_neg hvh]
    simp_rw [hmem_fib]
    -- Restrict the RHS sum to edges with `φS (G.t e) ≠ φS (G.h e)`!
    rw [← sum_subset (subset_univ (univ.filter fun e : (contractEdge G e0).E => φS (G.t e.1) ≠ φS (G.h e.1)))]
    · refine sum_nbij (fun e : (quotGraph G φS).E => ⟨e.1, htoE e⟩) ?_ ?_ ?_ ?_
      · intro e _; exact mem_filter.mpr ⟨mem_univ _, e.2⟩
      · intro e1 _ e2 _ heq; exact Subtype.ext (Subtype.mk.inj heq)
      · intro e he
        exact ⟨⟨e.1, (mem_filter.mp he).2⟩, mem_univ _, Subtype.ext rfl⟩
      · intro e _; simp [oS]
    · intro e _ hnot
      simp only [mem_filter, mem_univ, true_and, not_not] at hnot
      rw [hnot]; simp
  exact hcc.1 (lift_of_stronglyZ3_set G β hs0 hSZ3 hQ_feas)

/-- Contracting edges while infeasible terminates in a connected bridgeless `Z_3`-reduced quotient
on at least 3 vertices. -/
lemma exists_contraction_critical :
    ∀ n : ℕ, ∀ (J : MGraph) (γ : J.V → ZMod 3),
      Fintype.card J.V = n → Connected J → Bridgeless J → Balanced J γ → ¬ Feasible J γ →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (φ : J.V → W),
        Function.Surjective φ ∧
        Connected (quotGraph J φ) ∧ Bridgeless (quotGraph J φ) ∧
        Z3Reduced (quotGraph J φ) ∧ 3 ≤ Fintype.card W ∧
        ¬ Feasible (quotGraph J φ) (quotBdy J φ γ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J γ hcard hconn hbl hbal hinfeas
    by_cases hcc : ContractionCritical J γ
    · obtain ⟨hred, hge3⟩ := contractionCritical_reduced J γ hbl hbal hcc
      -- Identity quotient `φ = id` on `J.V`:
      have hQiso_eq : ∀ (o : (quotGraph J id).E → Bool),
          ∃ o' : J.E → Bool, ∀ v, bdy3 J o' v = bdy3 (quotGraph J id) o v := by
        intro o
        refine ⟨fun e => o ⟨e, J.loopless e⟩, fun v => ?_⟩
        unfold bdy3 bdyZ divg
        congr 1
        symm
        refine sum_nbij (fun e : (quotGraph J id).E => e.1) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro e1 _ e2 _ h; exact Subtype.ext h
        · intro e _; exact ⟨⟨e, J.loopless e⟩, mem_univ _, rfl⟩
        · intro e _; rfl
      have hQ_infeas : ¬ Feasible (quotGraph J id) (quotBdy J id γ) := by
        rintro ⟨o, ho⟩
        obtain ⟨o', ho'⟩ := hQiso_eq o
        apply hinfeas
        refine ⟨o', fun v => ?_⟩
        rw [ho' v, ho v]
        unfold quotBdy
        have : (univ.filter fun u : J.V => id u = v) = {v} := by ext u; simp
        rw [this, sum_singleton]
      have hQ_red : Z3Reduced (quotGraph J id) := by
        intro S hS hSZ3
        apply hred S hS
        intro β' hbal'
        obtain ⟨o, ho⟩ := hSZ3 β' hbal'
        refine ⟨fun e => o ⟨⟨e.1, J.loopless e.1⟩, e.2⟩, fun v => ?_⟩
        rw [← ho v]
        unfold bdy3 bdyZ divg
        congr 1
        refine sum_nbij (fun e : (induce J S).E => ⟨⟨e.1, J.loopless e.1⟩, e.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro e1 _ e2 _ h; exact Subtype.ext (congrArg (fun x => x.1.1) h)
        · intro e _; exact ⟨⟨e.1.1, e.2⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      exact ⟨J.V, J.fV, J.dV, id, Function.surjective_id,
        quotGraph_connected J id Function.surjective_id hconn,
        quotGraph_bridgeless J id Function.surjective_id hbl,
        hQ_red, hge3, hQ_infeas⟩
    · unfold ContractionCritical at hcc
      push Not at hcc
      obtain ⟨e0, he0_inf⟩ := hcc hinfeas
      let J1 := contractEdge J e0
      let γ1 := contractEdgeBdy J e0 γ
      have hcard1 : Fintype.card J1.V < n := by
        have h1 : Fintype.card {w : J.V // w ≠ J.h e0} = Fintype.card J.V - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card J.V := Fintype.card_pos_iff.mpr ⟨J.h e0⟩
        change Fintype.card {w : J.V // w ≠ J.h e0} < n
        omega
      have hconn1 : Connected J1 :=
        quotGraph_connected J (contractEdgeMap J e0) (contractEdgeMap_surjective J e0) hconn
      have hbl1 : Bridgeless J1 :=
        quotGraph_bridgeless J (contractEdgeMap J e0) (contractEdgeMap_surjective J e0) hbl
      have hbal1 : Balanced J1 γ1 := quotBdy_balanced J (contractEdgeMap J e0) γ hbal
      obtain ⟨W, fW, dW, ψ, hψ_surj, hW_conn, hW_bl, hW_red, hW_ge3, hW_inf⟩ :=
        ih (Fintype.card J1.V) hcard1 J1 γ1 rfl hconn1 hbl1 hbal1 he0_inf
      -- Compose `φ := ψ ∘ contractEdgeMap J e0`!
      let φ : J.V → W := ψ ∘ contractEdgeMap J e0
      have hφ_surj : Function.Surjective φ := hψ_surj.comp (contractEdgeMap_surjective J e0)
      -- `quotGraph J φ` is isomorphic to `quotGraph J1 ψ` (exact same vertices `W`, bijective edges)!
      let hEdgeEquiv : (quotGraph J φ).E ≃ (quotGraph J1 ψ).E :=
        { toFun := fun e => ⟨⟨e.1, fun hEq => e.2 (congrArg ψ hEq)⟩, e.2⟩
          invFun := fun e => ⟨e.1.1, e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hBdyEq : quotBdy J φ γ = quotBdy J1 ψ γ1 := by
        ext w
        unfold γ1 contractEdgeBdy quotBdy
        symm
        rw [← sum_biUnion]
        · congr 1
          ext v
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, φ, Function.comp_apply]
          constructor
          · rintro ⟨u, huw, huv⟩; rw [huv]; exact huw
          · intro hvw; exact ⟨contractEdgeMap J e0 v, hvw, rfl⟩
        · intro u1 _ u2 _ hne
          simp only [Function.onFun, disjoint_left]
          intro v hv1 hv2
          exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
      have hφ_inf : ¬ Feasible (quotGraph J φ) (quotBdy J φ γ) := by
        rw [hBdyEq]
        rintro ⟨o, ho⟩
        apply hW_inf
        refine ⟨fun e => o (hEdgeEquiv.symm e), fun w => ?_⟩
        rw [← ho w]
        unfold bdy3 bdyZ divg
        congr 1
        exact Fintype.sum_equiv hEdgeEquiv.symm _ _ fun _ => rfl
      have hφ_red : Z3Reduced (quotGraph J φ) := by
        intro S hS hSZ3
        apply hW_red S hS
        intro β' hbal'
        obtain ⟨o, ho⟩ := hSZ3 β' hbal'
        refine ⟨fun e => o ⟨hEdgeEquiv.symm e.1, e.2⟩, fun w => ?_⟩
        rw [← ho w]
        unfold bdy3 bdyZ divg
        congr 1
        refine sum_nbij (fun e : (induce (quotGraph J1 ψ) S).E =>
            (⟨hEdgeEquiv.symm e.1, e.2⟩ : (induce (quotGraph J φ) S).E)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro e1 _ e2 _ h
          exact Subtype.ext (hEdgeEquiv.symm.injective (congrArg Subtype.val h))
        · intro e _
          exact ⟨⟨hEdgeEquiv e.1, e.2⟩, mem_univ _, Subtype.ext (hEdgeEquiv.symm_apply_apply e.1)⟩
        · intro _ _; rfl
      exact ⟨W, fW, dW, φ, hφ_surj,
        quotGraph_connected J φ hφ_surj hconn,
        quotGraph_bridgeless J φ hφ_surj hbl,
        hφ_red, hW_ge3, hφ_inf⟩

/-- **Jafari Lemma 13 (`lem:dense-slack`):** Uniform density with `M ≥ 3h - 5` forces strong `Z_3`-connectivity. -/
theorem dense_slack (H : MGraph) (hV : 3 ≤ Fintype.card H.V) (hconn : Connected H)
    (hM : 3 * Fintype.card H.V - 5 ≤ Fintype.card H.E)
    (hunif : ∀ Y : Finset H.V, Y.Nonempty → Y ≠ univ →
      ((innerEdges H Y).card : ℝ) ≤
        ((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) * ((Y.card : ℝ) - 1)) :
    StronglyZ3Conn H := by
  intro β hbal
  let h : ℝ := Fintype.card H.V
  let M : ℝ := Fintype.card H.E
  have hh3 : (3 : ℝ) ≤ h := by change (3 : ℝ) ≤ (Fintype.card H.V : ℝ); exact_mod_cast hV
  have hMge : 3 * h - 5 ≤ M := by
    have : 3 * Fintype.card H.V - 5 + 5 = 3 * Fintype.card H.V := by omega
    have h1 : 3 * Fintype.card H.V ≤ Fintype.card H.E + 5 := by omega
    have h2 : (3 * Fintype.card H.V : ℝ) ≤ (Fintype.card H.E : ℝ) + 5 := by exact_mod_cast h1
    linarith
  have hMpos : 0 < M := by linarith
  have hhm1 : 0 < h - 1 := by linarith
  let p : H.E → ℝ := fun _ => (h - 1) / M
  have hp_pos : ∀ e, 0 < p e := fun _ => div_pos hhm1 hMpos
  have hp_lt : ∀ e, p e < 1 := fun _ => (div_lt_one hMpos).mpr (by linarith)
  have hp_sum : ∑ e : H.E, p e = h - 1 := by
    simp only [p, sum_const, card_univ, nsmul_eq_mul]
    change M * ((h - 1) / M) = h - 1
    field_simp [hMpos.ne']
  have hp_sub : ∀ X : Finset H.V, X.Nonempty → ∑ e ∈ innerEdges H X, p e ≤ (X.card : ℝ) - 1 := by
    intro X hXne
    by_cases hXU : X = univ
    · subst hXU
      have hall : innerEdges H univ = univ := by ext e; simp [innerEdges]
      rw [hall, hp_sum, card_univ]
    · simp only [p, sum_const, nsmul_eq_mul]
      have hu := hunif X hXne hXU
      have hmul := mul_le_mul_of_nonneg_right hu (le_of_lt (div_pos hhm1 hMpos))
      have hcancel : (M / (h - 1)) * ((X.card : ℝ) - 1) * ((h - 1) / M) = (X.card : ℝ) - 1 := by
        field_simp [hMpos.ne', hhm1.ne']
      linarith
  obtain ⟨u, η, hu_bd, hη_div, hη_mod, hη_par⟩ :=
    coordinate_cover H (by omega) hconn p hp_pos hp_lt hp_sum hp_sub β hbal
  have hη_sum : ∑ v : H.V, η v = 0 := by
    have hR : ((∑ v : H.V, η v : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]
      simp_rw [hη_div]
      exact divg_sum_univ H u
    exact_mod_cast hR
  have hbond : ∀ S : Finset H.V, IsBond H S → |∑ v ∈ S, η v| ≤ (cutEdges H S).card := by
    intro S ⟨hSne, hSneU, hSconn, hScconn⟩
    -- Spanning trees of `H[S]` and `H[Sᶜ]` give `inner S ≥ |S| - 1` and `inner Sᶜ ≥ |Sᶜ| - 1`!
    have hinner_ge (T : Finset H.V) (hTne : T.Nonempty) (hTconn : Connected (induce H T)) :
        T.card - 1 ≤ (innerEdges H T).card := by
      have : Nonempty (induce H T).V := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
      obtain ⟨Tr, _, hTrcard, _⟩ := exists_spanning_tree (induce H T) hTconn
      have hle : Tr.card ≤ Fintype.card (induce H T).E := by
        rw [← card_univ]; exact card_le_univ Tr
      have hcardE : Fintype.card (induce H T).E = (innerEdges H T).card := by
        change Fintype.card {e : H.E // H.h e ∈ T ∧ H.t e ∈ T} = _
        rw [Fintype.card_subtype]; rfl
      have hcardV : Fintype.card (induce H T).V = T.card := Fintype.card_coe T
      omega
    have hScne : Sᶜ.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h; exact hSneU h
    have hiS := hinner_ge S hSne hSconn
    have hiSc := hinner_ge Sᶜ hScne hScconn
    have hpartE : (innerEdges H S).card + (innerEdges H Sᶜ).card + (cutEdges H S).card =
        Fintype.card H.E := by
      have hd1 : Disjoint (innerEdges H S) (innerEdges H Sᶜ) := by
        rw [disjoint_left]; intro e h1 h2
        exact (mem_compl.mp (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.1
      have hd2 : Disjoint (innerEdges H S ∪ innerEdges H Sᶜ) (cutEdges H S) := by
        rw [disjoint_left]; intro e h1 h2
        simp only [cutEdges, mem_filter, mem_univ, true_and] at h2
        rcases mem_union.mp h1 with ha | hb
        · have := (mem_filter.mp ha).2; simp [this.1, this.2] at h2
        · have := (mem_filter.mp hb).2
          have hnh : H.h e ∉ S := mem_compl.mp this.1
          have hnt : H.t e ∉ S := mem_compl.mp this.2
          simp [hnh, hnt] at h2
      have hunion : (innerEdges H S ∪ innerEdges H Sᶜ) ∪ cutEdges H S = univ := by
        ext e
        simp only [mem_union, innerEdges, cutEdges, mem_filter, mem_univ, true_and, mem_compl, iff_true]
        by_cases hh : H.h e ∈ S <;> by_cases ht : H.t e ∈ S <;> simp [hh, ht]
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hunion, card_univ]
    have hS_pos : 1 ≤ S.card := card_pos.mpr hSne
    have hSc_pos : 1 ≤ Sᶜ.card := card_pos.mpr hScne
    have hcard_add : S.card + Sᶜ.card = Fintype.card H.V := card_add_card_compl S
    have hc_lt_M : ((cutEdges H S).card : ℝ) < M := by
      have h1 : (cutEdges H S).card < Fintype.card H.E := by omega
      change ((cutEdges H S).card : ℝ) < (Fintype.card H.E : ℝ)
      exact_mod_cast h1
    have habs_lt : |(∑ v ∈ S, η v : ℤ)| < ((cutEdges H S).card : ℤ) + 2 := by
      have hR_lt : (|(∑ v ∈ S, η v : ℤ)| : ℝ) < ((cutEdges H S).card : ℝ) + 2 := by
        have hsumR : ((∑ v ∈ S, η v : ℤ) : ℝ) =
            ∑ e ∈ cutEdges H S, ((if H.h e ∈ S then u e else 0) - (if H.t e ∈ S then u e else 0)) := by
          rw [Int.cast_sum]
          simp_rw [hη_div]
          exact cut_balance_cutEdges H u S
        rw [← Int.cast_abs, Int.cast_abs, hsumR]
        have htri : |∑ e ∈ cutEdges H S,
            ((if H.h e ∈ S then u e else 0) - (if H.t e ∈ S then u e else 0))| ≤
            ∑ e ∈ cutEdges H S, (3 * ((h - 1) / M)) := by
          calc |∑ e ∈ cutEdges H S,
                ((if H.h e ∈ S then u e else 0) - (if H.t e ∈ S then u e else 0))|
              ≤ ∑ e ∈ cutEdges H S,
                  |(if H.h e ∈ S then u e else 0) - (if H.t e ∈ S then u e else 0)| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ e ∈ cutEdges H S, (3 * ((h - 1) / M)) := by
                refine sum_le_sum fun e he => ?_
                simp only [cutEdges, mem_filter, mem_univ, true_and] at he
                by_cases hh : H.h e ∈ S
                · have ht : H.t e ∉ S := fun h => he (by simp [hh, h])
                  simpa [hh, ht] using hu_bd e
                · have ht : H.t e ∈ S := by by_contra h; exact he (by simp [hh, h])
                  simpa [hh, ht] using hu_bd e
        simp only [sum_const, nsmul_eq_mul] at htri
        have h3bd : 3 * ((h - 1) / M) ≤ 1 + 2 / M := by
          rw [show 1 + 2 / M = (M + 2) / M by field_simp [hMpos.ne']]
          rw [show 3 * ((h - 1) / M) = (3 * (h - 1)) / M by ring]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hMpos)
        have h1 : ((cutEdges H S).card : ℝ) * (3 * ((h - 1) / M)) ≤
            ((cutEdges H S).card : ℝ) * (1 + 2 / M) :=
          mul_le_mul_of_nonneg_left h3bd (Nat.cast_nonneg _)
        have h2 : ((cutEdges H S).card : ℝ) * (2 / M) < 2 := by
          rw [show ((cutEdges H S).card : ℝ) * (2 / M) = 2 * ((cutEdges H S).card : ℝ) / M by ring]
          rw [div_lt_iff₀ hMpos]
          linarith
        linarith
      exact_mod_cast hR_lt
    -- Parity: `∑ v ∈ S, η v ≡ (cutEdges H S).card (mod 2)`!
    have hparS : (∑ v ∈ S, η v - ((cutEdges H S).card : ℤ)) % 2 = 0 := by
      have hdegS := sum_deg_eq_two_inner_add_cut H S
      have hdegSZ : (∑ v ∈ S, (deg H v : ℤ)) =
          2 * ((innerEdges H S).card : ℤ) + ((cutEdges H S).card : ℤ) := by exact_mod_cast hdegS
      have h2dvd : (2 : ℤ) ∣ ∑ v ∈ S, (η v - (deg H v : ℤ)) :=
        dvd_sum fun v _ => Int.dvd_of_emod_eq_zero (hη_par v)
      rw [sum_sub_distrib, hdegSZ] at h2dvd
      obtain ⟨k, hk⟩ := h2dvd
      omega
    rcases abs_cases (∑ v ∈ S, η v) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  obtain ⟨o, ho⟩ := hakimi H hconn η hη_sum hη_par hbond
  refine ⟨o, fun v => ?_⟩
  unfold bdy3
  rw [ho v, hη_mod v]

/-- **Jafari Theorem 14 Part 1:** Every `Z_3`-reduced graph is simple. -/
lemma reduced_simple (G : MGraph) (hred : Z3Reduced G) : Simple G := by
  intro e1 e2 heq
  by_contra hne
  let S : Finset G.V := {G.t e1, G.h e1}
  have hScard : S.card = 2 := card_pair (G.loopless e1)
  have he1_in : G.h e1 ∈ S ∧ G.t e1 ∈ S :=
    ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
  have he2_in : G.h e2 ∈ S ∧ G.t e2 ∈ S := by
    have hpair := Sym2.eq_iff.mp heq
    rcases hpair with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨by rw [← hh]; exact he1_in.1, by rw [← ht]; exact he1_in.2⟩
    · exact ⟨by rw [← ht]; exact he1_in.2, by rw [← hh]; exact he1_in.1⟩
  have hE2 : 2 ≤ Fintype.card (induce G S).E := by
    have hne' : (⟨e1, he1_in⟩ : (induce G S).E) ≠ ⟨e2, he2_in⟩ := fun h => hne (congrArg Subtype.val h)
    calc 2 = ({⟨e1, he1_in⟩, ⟨e2, he2_in⟩} : Finset (induce G S).E).card := (card_pair hne').symm
      _ ≤ (univ : Finset (induce G S).E).card := card_le_univ _
      _ = Fintype.card (induce G S).E := card_univ
  have hV2 : Fintype.card (induce G S).V = 2 := by rw [Fintype.card_coe, hScard]
  exact hred S (by omega) (stronglyZ3_two_parallel (induce G S) hV2 hE2)

/-- Elementary upper bound on edges of a simple graph on a vertex subset `Y`. -/
lemma simple_innerEdges_le_choose (G : MGraph) (hsimp : Simple G) (Y : Finset G.V) :
    2 * (innerEdges G Y).card ≤ Y.card * (Y.card - 1) := by
  -- Every edge maps injectively to a 2-element subset of `Y`, and there are `Y.card.choose 2` of them!
  have hinj : Set.InjOn (fun e : G.E => ({G.t e, G.h e} : Finset G.V)) (innerEdges G Y) := by
    intro e1 _ e2 _ hEq
    dsimp only at hEq
    apply hsimp
    rw [Sym2.eq_iff]
    have ht1 : G.t e1 ∈ ({G.t e2, G.h e2} : Finset G.V) := by rw [← hEq]; exact mem_insert_self _ _
    have hh1 : G.h e1 ∈ ({G.t e2, G.h e2} : Finset G.V) := by
      rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp ht1 with h1 | h1
    · rcases mem_insert.mp hh1 with h2 | h2
      · exact (G.loopless e1 (h1.trans h2.symm)).elim
      · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
    · rcases mem_insert.mp hh1 with h2 | h2
      · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
      · exact (G.loopless e1 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  have hsub : (innerEdges G Y).image (fun e : G.E => ({G.t e, G.h e} : Finset G.V)) ⊆
      Y.powersetCard 2 := by
    intro P hP
    obtain ⟨e, he, rfl⟩ := mem_image.mp hP
    have h2 := (mem_filter.mp he).2
    refine mem_powersetCard.mpr ⟨?_, card_pair (G.loopless e)⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | hv2
    · exact h2.2
    · rw [mem_singleton.mp hv2]; exact h2.1
  have hle : (innerEdges G Y).card ≤ Y.card.choose 2 := by
    calc (innerEdges G Y).card
        = ((innerEdges G Y).image fun e : G.E => ({G.t e, G.h e} : Finset G.V)).card :=
            (card_image_of_injOn hinj).symm
      _ ≤ (Y.powersetCard 2).card := card_le_card hsub
      _ = Y.card.choose 2 := card_powersetCard 2 Y
  have hch := Nat.choose_two_right Y.card
  omega

/-- **Jafari Theorem 14 Part 2 (`thm:reduced-density`):** Every `Z_3`-reduced graph is `(3, 6)`-sparse. -/
theorem reduced_sparse (G : MGraph) (hred : Z3Reduced G) :
    ∀ Y : Finset G.V, 3 ≤ Y.card → (innerEdges G Y).card ≤ 3 * Y.card - 6 := by
  classical
  have hsimp : Simple G := reduced_simple G hred
  by_contra hbad
  push Not at hbad
  let badSets : Finset (Finset G.V) :=
    univ.filter fun Y => 3 ≤ Y.card ∧ 3 * Y.card - 6 < (innerEdges G Y).card
  have hbad_ne : badSets.Nonempty := by
    obtain ⟨Y, hY3, hYgt⟩ := hbad
    exact ⟨Y, mem_filter.mpr ⟨mem_univ _, hY3, hYgt⟩⟩
  obtain ⟨Y, hYmem, hYmin⟩ := exists_min_image badSets Finset.card hbad_ne
  obtain ⟨hY3, hYgt⟩ := (mem_filter.mp hYmem).2
  let h : ℕ := Y.card
  have hch := simple_innerEdges_le_choose G hsimp Y
  have hh5 : 5 ≤ h := by
    have hh3 : 3 ≤ h := hY3
    have h1 : 2 * (3 * h - 5) ≤ h * (h - 1) := by
      have : 3 * h - 5 ≤ (innerEdges G Y).card := by omega
      change 2 * (innerEdges G Y).card ≤ h * (h - 1) at hch
      omega
    rcases h with _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · simp at h1
    · simp at h1
    · omega
  -- Pick `F ⊆ (induce G Y).E` of exact size `M = 3 * h - 5`!
  have hEcard_ge : 3 * h - 5 ≤ (univ : Finset (induce G Y).E).card := by
    have hEq : (univ : Finset (induce G Y).E).card = (innerEdges G Y).card := by
      rw [card_univ]; change Fintype.card {e : G.E // G.h e ∈ Y ∧ G.t e ∈ Y} = _
      rw [Fintype.card_subtype]; rfl
    omega
  obtain ⟨F, _, hFcard⟩ := exists_subset_card_eq hEcard_ge
  let H : MGraph := subEdges (induce G Y) F
  have hHV : Fintype.card H.V = h := Fintype.card_coe Y
  have hHE : Fintype.card H.E = 3 * h - 5 := by
    change Fintype.card {e : (induce G Y).E // e ∈ F} = _
    rw [Fintype.card_coe, hFcard]
  -- Check uniform density on every nonempty proper subset `Z ⊂ H.V`!
  have hunif : ∀ Z : Finset H.V, Z.Nonempty → Z ≠ univ →
      ((innerEdges H Z).card : ℝ) ≤
        ((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) * ((Z.card : ℝ) - 1) := by
    intro Z hZne hZneU
    let Z' : Finset G.V := Z.map ⟨Subtype.val, Subtype.val_injective⟩
    have hZ'card : Z'.card = Z.card := card_map _
    have hZ'sub : Z' ⊆ Y := by
      intro v hv; obtain ⟨x, _, rfl⟩ := mem_map.mp hv; exact x.2
    have hZlt : Z.card < h := by
      have : Z.card < (univ : Finset H.V).card := card_lt_card (ssubset_univ_iff.mpr hZneU)
      rw [card_univ, hHV] at this; exact this
    have hle_G : (innerEdges H Z).card ≤ (innerEdges G Z').card := by
      refine card_le_card_of_injOn (fun e : H.E => e.1.1) ?_ ?_
      · intro e he
        have h2 := (mem_filter.mp (Finset.mem_coe.mp he)).2
        simp only [Finset.mem_coe, innerEdges, mem_filter, mem_univ, true_and]
        exact ⟨mem_map.mpr ⟨H.h e, h2.1, rfl⟩, mem_map.mpr ⟨H.t e, h2.2, rfl⟩⟩
      · intro e1 _ e2 _ heq
        exact Subtype.ext (Subtype.ext heq)
    have hM_eq : (Fintype.card H.E : ℝ) = 3 * (h : ℝ) - 5 := by
      rw [hHE, Nat.cast_sub (by omega : 5 ≤ 3 * h)]
      push_cast; ring
    have hV_eq : (Fintype.card H.V : ℝ) = (h : ℝ) := by exact_mod_cast hHV
    rw [hM_eq, hV_eq]
    have hhm1 : (0 : ℝ) < (h : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh5
      linarith
    by_cases hZ1 : Z.card = 1
    · have h0 : (innerEdges H Z).card = 0 := by
        rw [card_eq_zero]; ext e; simp only [innerEdges, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        have := Finset.card_le_one_iff.mp (le_of_eq hZ1) h1 h2
        exact H.loopless e this.symm
      rw [h0, hZ1]; norm_num
    · by_cases hZ2 : Z.card = 2
      · have hle1 : (innerEdges G Z').card ≤ 1 := by
          have := simple_innerEdges_le_choose G hsimp Z'; rw [hZ'card, hZ2] at this; omega
        have hle1' : ((innerEdges H Z).card : ℝ) ≤ 1 := by exact_mod_cast le_trans hle_G hle1
        rw [hZ2]; norm_num
        rw [le_div_iff₀ hhm1]
        have : (5 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh5
        nlinarith
      · have hZ3 : 3 ≤ Z'.card := by have := card_pos.mpr hZne; omega
        have hZ'notbad : Z' ∉ badSets := by
          intro hmem
          have := hYmin Z' hmem
          omega
        have hsparseZ : (innerEdges G Z').card ≤ 3 * Z'.card - 6 := by
          by_contra hgt
          exact hZ'notbad (mem_filter.mpr ⟨mem_univ _, hZ3, by omega⟩)
        have hleZ : ((innerEdges H Z).card : ℝ) ≤ 3 * (Z.card : ℝ) - 6 := by
          have h1 : (innerEdges H Z).card + 6 ≤ 3 * Z.card := by omega
          have h2 : ((innerEdges H Z).card : ℝ) + 6 ≤ 3 * (Z.card : ℝ) := by exact_mod_cast h1
          linarith
        have hZltR : (Z.card : ℝ) ≤ (h : ℝ) - 1 := by
          have : Z.card + 1 ≤ h := hZlt
          have : (Z.card : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast this
          linarith
        have h3R : (3 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast (show 3 ≤ Z.card by omega)
        have hstep : 3 * (Z.card : ℝ) - 6 ≤ ((3 * (h : ℝ) - 5) / ((h : ℝ) - 1)) * ((Z.card : ℝ) - 1) := by
          rw [show ((3 * (h : ℝ) - 5) / ((h : ℝ) - 1)) * ((Z.card : ℝ) - 1) =
              ((3 * (h : ℝ) - 5) * ((Z.card : ℝ) - 1)) / ((h : ℝ) - 1) by ring]
          rw [le_div_iff₀ hhm1]
          nlinarith
        linarith
  -- Deduce `Connected H` from `hunif`!
  have hHconn : Connected H := by
    have : Nonempty H.V := Fintype.card_pos_iff.mp (by omega)
    rw [← numComps_eq_one_iff]
    by_contra hne1
    have hge2 : 2 ≤ numComps H := by have := numComps_ge_one H; omega
    let comps := compsFinset H
    have hdisjV := compsFinset_pairwiseDisjoint H
    have hcovV := compsFinset_biUnion H
    have hdisjE : (comps : Set (Finset H.V)).PairwiseDisjoint (innerEdges H) := by
      intro A hA B hB hne
      simp only [Function.onFun, disjoint_left]
      intro e heA heB
      exact disjoint_left.mp (hdisjV hA hB hne) (mem_filter.mp heA).2.1 (mem_filter.mp heB).2.1
    have hcovE : comps.biUnion (innerEdges H) = univ := by
      ext e
      simp only [mem_biUnion, innerEdges, mem_filter, mem_univ, true_and, iff_true]
      refine ⟨comp H (H.h e), (mem_compsFinset_iff H).mpr ⟨H.h e, rfl⟩, comp_self H _, ?_⟩
      exact (mem_comp_iff H).mpr (Relation.ReflTransGen.single ⟨e, Or.inr ⟨rfl, rfl⟩⟩)
    have hsumE : (Fintype.card H.E : ℝ) = ∑ X ∈ comps, ((innerEdges H X).card : ℝ) := by
      rw [← Nat.cast_sum, ← card_biUnion hdisjE, hcovE, card_univ]
    have hXneU : ∀ X ∈ comps, X ≠ univ := by
      intro X hX heq
      obtain ⟨u, hu⟩ := (mem_compsFinset_iff H).mp hX
      have hconn' : Connected H := fun a b => by
        have ha : a ∈ comp H u := hu.symm ▸ heq ▸ mem_univ a
        have hb : b ∈ comp H u := hu.symm ▸ heq ▸ mem_univ b
        exact reach_trans H (reach_symm H ((mem_comp_iff H).mp ha)) ((mem_comp_iff H).mp hb)
      exact hne1 ((numComps_eq_one_iff H).mpr hconn')
    have hle_sum : (Fintype.card H.E : ℝ) ≤
        ((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) *
          ((Fintype.card H.V : ℝ) - (numComps H : ℝ)) := by
      calc (Fintype.card H.E : ℝ)
          = ∑ X ∈ comps, ((innerEdges H X).card : ℝ) := hsumE
        _ ≤ ∑ X ∈ comps, (((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) * ((X.card : ℝ) - 1)) :=
            sum_le_sum fun X hX => hunif X (compsFinset_nonempty_mem H hX) (hXneU X hX)
        _ = ((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) * ∑ X ∈ comps, ((X.card : ℝ) - 1) :=
            (mul_sum _ _ _).symm
        _ = ((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) *
              ((Fintype.card H.V : ℝ) - (numComps H : ℝ)) := by
            congr 1
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
            congr 1
            rw [← Nat.cast_sum]
            congr 1
            have hc := card_biUnion hdisjV
            rw [hcovV, card_univ] at hc
            simpa only [id_eq] using hc.symm
    have hMpos : (0 : ℝ) < (Fintype.card H.E : ℝ) := by
      have : 0 < Fintype.card H.E := by omega
      exact_mod_cast this
    have hVm1 : (0 : ℝ) < (Fintype.card H.V : ℝ) - 1 := by
      have : 2 ≤ Fintype.card H.V := by omega
      have : (2 : ℝ) ≤ (Fintype.card H.V : ℝ) := by exact_mod_cast this
      linarith
    have hge2R : (2 : ℝ) ≤ (numComps H : ℝ) := by exact_mod_cast hge2
    have hstrict : ((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) *
        ((Fintype.card H.V : ℝ) - (numComps H : ℝ)) < (Fintype.card H.E : ℝ) := by
      rw [show ((Fintype.card H.E : ℝ) / ((Fintype.card H.V : ℝ) - 1)) *
          ((Fintype.card H.V : ℝ) - (numComps H : ℝ)) =
          (Fintype.card H.E : ℝ) * (((Fintype.card H.V : ℝ) - (numComps H : ℝ)) /
            ((Fintype.card H.V : ℝ) - 1)) by ring]
      have hlt1 : ((Fintype.card H.V : ℝ) - (numComps H : ℝ)) / ((Fintype.card H.V : ℝ) - 1) < 1 := by
        rw [div_lt_one hVm1]; linarith
      nlinarith
    linarith
  have hHZ3 : StronglyZ3Conn H := dense_slack H (by omega) hHconn (by omega) hunif
  exact hred Y (by omega) (stronglyZ3_subEdges_mono (induce G Y) F hHZ3)

/-- **Jafari Lemma 28 (`lem:critical-potential`):** Potential lower bound and equality rigidity
under contraction. -/
lemma critical_potential (J : MGraph) (γ : J.V → ZMod 3)
    (hconn : Connected J) (hbl : Bridgeless J) (hbal : Balanced J γ) (hinf : ¬ Feasible J γ)
    (hsav : ∀ X : Finset J.V, 2 ≤ X.card → 1 ≤ saving J X) :
    6 ≤ potential J ∧ (potential J = 6 → Tight J) := by
  obtain ⟨W, _, _, φ, hsurj, _, _, hQred, hWge3, _⟩ :=
    exists_contraction_critical (Fintype.card J.V) J γ rfl hconn hbl hbal hinf
  have hQsparse := reduced_sparse (quotGraph J φ) hQred univ (by rw [card_univ]; exact hWge3)
  have hQE : Fintype.card (quotGraph J φ).E ≤ 3 * Fintype.card W - 6 := by
    have hall : innerEdges (quotGraph J φ) univ = univ := by ext e; simp [innerEdges]
    rw [hall, card_univ, card_univ] at hQsparse
    exact hQsparse
  have hPQ : 6 ≤ potential (quotGraph J φ) := by
    unfold potential
    change 6 ≤ 3 * (Fintype.card W : ℤ) - (Fintype.card (quotGraph J φ).E : ℤ)
    omega
  have hfib_nn : ∀ w : W, 0 ≤ saving J (univ.filter fun v => φ v = w) := by
    intro w
    obtain ⟨v0, hv0⟩ := hsurj w
    have hpos : 1 ≤ (univ.filter fun v => φ v = w).card :=
      card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ _, hv0⟩⟩
    by_cases h1 : (univ.filter fun v => φ v = w).card = 1
    · unfold saving
      have h0 : (innerEdges J (univ.filter fun v => φ v = w)).card = 0 := by
        rw [card_eq_zero]; ext e
        simp only [innerEdges, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨ha, hb⟩
        exact J.loopless e (hb.trans ha.symm |> fun h => by
          have := Finset.card_le_one_iff.mp (le_of_eq h1) (mem_filter.mpr ⟨mem_univ _, ha⟩)
            (mem_filter.mpr ⟨mem_univ _, hb⟩)
          exact this.symm)
      rw [h1, h0]; norm_num
    · exact le_trans (by norm_num) (hsav _ (by omega))
  have hpot := quotGraph_potential J φ
  have hsum_nn : 0 ≤ ∑ w : W, saving J (univ.filter fun v => φ v = w) :=
    sum_nonneg fun w _ => hfib_nn w
  refine ⟨by linarith, fun hP6 => ?_⟩
  have hsum0 : ∑ w : W, saving J (univ.filter fun v => φ v = w) = 0 := by linarith
  have hfib_card1 : ∀ w : W, (univ.filter fun v => φ v = w).card = 1 := by
    intro w
    have hw0 := (sum_eq_zero_iff_of_nonneg fun w' _ => hfib_nn w').mp hsum0 w (mem_univ w)
    obtain ⟨v0, hv0⟩ := hsurj w
    have hpos : 1 ≤ (univ.filter fun v => φ v = w).card :=
      card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ _, hv0⟩⟩
    by_contra hne1
    have := hsav (univ.filter fun v => φ v = w) (by omega)
    omega
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have h1 := hfib_card1 (φ v)
    exact Finset.card_le_one_iff.mp (le_of_eq h1)
      (mem_filter.mpr ⟨mem_univ _, huv⟩) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  -- Since `φ` is bijective, `J` is isomorphic to `quotGraph J φ`, hence `Z_3`-reduced!
  have hJred : Z3Reduced J := by
    intro S hS hSZ3
    let S' : Finset W := S.image φ
    have hS'card : 2 ≤ S'.card := by rw [card_image_of_injective S hφ_inj]; exact hS
    apply hQred S' hS'card
    intro β' hbal'
    let βJ : (induce J S).V → ZMod 3 := fun v => β' ⟨φ v.1, mem_image_of_mem φ v.2⟩
    let heqV : (induce J S).V ≃ (induce (quotGraph J φ) S').V :=
      { toFun := fun v => ⟨φ v.1, mem_image_of_mem φ v.2⟩
        invFun := fun w => ⟨(mem_image.mp w.2).choose, (mem_image.mp w.2).choose_spec.1⟩
        left_inv := fun v => Subtype.ext (hφ_inj (mem_image.mp (mem_image_of_mem φ v.2)).choose_spec.2)
        right_inv := fun w => Subtype.ext (mem_image.mp w.2).choose_spec.2 }
    have hbalJ : Balanced (induce J S) βJ := by
      unfold Balanced βJ
      exact (Fintype.sum_equiv heqV _ β' (fun _ => rfl)).trans hbal'
    obtain ⟨o, ho⟩ := hSZ3 βJ hbalJ
    let heqE : (induce J S).E ≃ (induce (quotGraph J φ) S').E :=
      { toFun := fun e => ⟨⟨e.1, fun h => J.loopless e.1 (hφ_inj h)⟩,
          mem_image_of_mem φ e.2.1, mem_image_of_mem φ e.2.2⟩
        invFun := fun e => ⟨e.1.1, by
          obtain ⟨v1, hv1, h1⟩ := mem_image.mp e.2.1
          obtain ⟨v2, hv2, h2⟩ := mem_image.mp e.2.2
          exact ⟨(hφ_inj h1) ▸ hv1, (hφ_inj h2) ▸ hv2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨fun e => o (heqE.symm e), fun w => ?_⟩
    have hw := ho (heqV.symm w)
    have hβeq : βJ (heqV.symm w) = β' w := by
      dsimp only [βJ]; congr 1; exact heqV.apply_symm_apply w
    rw [hβeq] at hw
    rw [← hw]
    unfold bdy3 bdyZ divg
    congr 1
    refine Fintype.sum_equiv heqE.symm _ _ fun e => ?_
    have hh_iff : (induce (quotGraph J φ) S').h e = w ↔ (induce J S).h (heqE.symm e) = heqV.symm w := by
      rw [← heqV.injective.eq_iff, heqV.apply_symm_apply]
      rfl
    have ht_iff : (induce (quotGraph J φ) S').t e = w ↔ (induce J S).t (heqE.symm e) = heqV.symm w := by
      rw [← heqV.injective.eq_iff, heqV.apply_symm_apply]
      rfl
    simp [hh_iff, ht_iff]
  have hVcard : Fintype.card J.V = Fintype.card W := Fintype.card_of_bijective ⟨hφ_inj, hsurj⟩
  have hEeq : Fintype.card J.E = 3 * Fintype.card J.V - 6 := by
    unfold potential at hP6; omega
  exact ⟨reduced_simple J hJred, by omega, hEeq, reduced_sparse J hJred⟩

/-- Base case of Theorem 25 (`h = 5`): every `(3, 6)`-tight graph on 5 vertices (`K_5 - e`) is strongly `Z_3`-connected. -/
lemma tight_five_stronglyZ3 (H : MGraph) (hT : Tight H) (hV5 : Fintype.card H.V = 5) :
    StronglyZ3Conn H := by
  classical
  -- Rim decision lemma (`81 * 16` checks via `decide`!):
  have hrim : ∀ b0 b1 b2 b3 : ZMod 3, ∃ x0 x1 x2 x3 : Bool,
      (b0 + (osgn x0 : ZMod 3) - (osgn x3 : ZMod 3) ≠ 0) ∧
      (b1 + (osgn x1 : ZMod 3) - (osgn x0 : ZMod 3) ≠ 0) ∧
      (b2 + (osgn x2 : ZMod 3) - (osgn x1 : ZMod 3) ≠ 0) ∧
      (b3 + (osgn x3 : ZMod 3) - (osgn x2 : ZMod 3) ≠ 0) := by
    decide
  -- In a simple graph on 5 vertices with `9 = 5.choose 2 - 1` edges, there is a unique missing pair `{v0, v2}`!
  have hE9 : Fintype.card H.E = 9 := by have := hT.2.2.1; omega
  have hpair_card : ((univ : Finset H.V).powersetCard 2).card = 10 := by
    rw [card_powersetCard, card_univ, hV5]; decide
  let edgePairs : Finset (Finset H.V) := univ.image fun e : H.E => ({H.t e, H.h e} : Finset H.V)
  have hedgePairs_sub : edgePairs ⊆ (univ : Finset H.V).powersetCard 2 := by
    intro P hP; obtain ⟨e, _, rfl⟩ := mem_image.mp hP
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair (H.loopless e)⟩
  have hedgePairs_card : edgePairs.card = 9 := by
    rw [card_image_of_injective]
    · rw [card_univ, hE9]
    · intro e1 e2 hEq
      dsimp only at hEq
      apply hT.1
      rw [Sym2.eq_iff]
      have ht1 : H.t e1 ∈ ({H.t e2, H.h e2} : Finset H.V) := by rw [← hEq]; exact mem_insert_self _ _
      have hh1 : H.h e1 ∈ ({H.t e2, H.h e2} : Finset H.V) := by
        rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp ht1 with h1 | h1
      · rcases mem_insert.mp hh1 with h2 | h2
        · exact (H.loopless e1 (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
      · rcases mem_insert.mp hh1 with h2 | h2
        · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
        · exact (H.loopless e1 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  have hdiff_card : (((univ : Finset H.V).powersetCard 2) \ edgePairs).card = 1 := by
    have hadd := card_sdiff_add_card_inter ((univ : Finset H.V).powersetCard 2) edgePairs
    rw [inter_eq_right.mpr hedgePairs_sub, hpair_card, hedgePairs_card] at hadd
    omega
  obtain ⟨Pmiss, hPmiss⟩ := card_pos.mp (by omega : 0 < (((univ : Finset H.V).powersetCard 2) \ edgePairs).card)
  have hPmiss_in : Pmiss ∈ (univ : Finset H.V).powersetCard 2 := (mem_sdiff.mp hPmiss).1
  have hPmiss_not : Pmiss ∉ edgePairs := (mem_sdiff.mp hPmiss).2
  have hPmiss_card : Pmiss.card = 2 := (mem_powersetCard.mp hPmiss_in).2
  obtain ⟨v0, v2, hv02, hPmiss_eq⟩ := card_eq_two.mp hPmiss_card
  have hrest_card : (univ \ Pmiss).card = 3 := by
    have hadd := card_sdiff_add_card_inter (univ : Finset H.V) Pmiss
    rw [inter_eq_right.mpr (subset_univ _), card_univ, hV5, hPmiss_card] at hadd
    omega
  obtain ⟨hub, v1, v3, hhub1, hhub3, hv13, hrest_eq⟩ := card_eq_three.mp hrest_card
  -- Every unordered pair ≠ `{v0, v2}` is an edge of `H`!
  have hadj_ne : ∀ a b : H.V, a ≠ b → ({a, b} : Finset H.V) ≠ Pmiss →
      ∃ e : H.E, (H.t e = a ∧ H.h e = b) ∨ (H.t e = b ∧ H.h e = a) := by
    intro a b hab hneP
    have hmem : ({a, b} : Finset H.V) ∈ (univ : Finset H.V).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hab⟩
    have hinE : ({a, b} : Finset H.V) ∈ edgePairs := by
      by_contra hnot
      have h1 : ({a, b} : Finset H.V) ∈ ((univ : Finset H.V).powersetCard 2) \ edgePairs :=
        mem_sdiff.mpr ⟨hmem, hnot⟩
      exact hneP (Finset.card_le_one_iff.mp (le_of_eq hdiff_card) h1 hPmiss)
    obtain ⟨e, _, heq⟩ := mem_image.mp hinE
    have ht : H.t e ∈ ({a, b} : Finset H.V) := heq ▸ mem_insert_self _ _
    have hh : H.h e ∈ ({a, b} : Finset H.V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp ht with h1 | h1
    · rcases mem_insert.mp hh with h2 | h2
      · exact (H.loopless e (h1.trans h2.symm)).elim
      · exact ⟨e, Or.inl ⟨h1, mem_singleton.mp h2⟩⟩
    · rcases mem_insert.mp hh with h2 | h2
      · exact ⟨e, Or.inr ⟨mem_singleton.mp h1, h2⟩⟩
      · exact (H.loopless e ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  -- Verify the 5 vertices `{v0, v1, v2, v3, hub}` are pairwise distinct and cover `univ`!
  have hnot_in_miss : hub ∉ Pmiss ∧ v1 ∉ Pmiss ∧ v3 ∉ Pmiss := by
    have hsub : ({hub, v1, v3} : Finset H.V) = univ \ Pmiss := hrest_eq.symm
    have h1 : hub ∈ univ \ Pmiss := hsub ▸ mem_insert_self _ _
    have h2 : v1 ∈ univ \ Pmiss := hsub ▸ mem_insert_of_mem (mem_insert_self _ _)
    have h3 : v3 ∈ univ \ Pmiss := hsub ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨(mem_sdiff.mp h1).2, (mem_sdiff.mp h2).2, (mem_sdiff.mp h3).2⟩
  have hpair_ne : ∀ a b : H.V, (a ∉ Pmiss ∨ b ∉ Pmiss) → ({a, b} : Finset H.V) ≠ Pmiss := by
    intro a b h heq
    rcases h with ha | hb
    · exact ha (heq ▸ mem_insert_self _ _)
    · exact hb (heq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hv0_in : v0 ∈ Pmiss := hPmiss_eq ▸ mem_insert_self _ _
  have hv2_in : v2 ∈ Pmiss := hPmiss_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  -- Extract the 8 wheel edges: 4 rim edges `r0 (v0-v1), r1 (v1-v2), r2 (v2-v3), r3 (v3-v0)`
  -- and 4 spokes `s0 (hub-v0), s1 (hub-v1), s2 (hub-v2), s3 (hub-v3)`!
  obtain ⟨r0, hr0⟩ := hadj_ne v0 v1 (fun h => hnot_in_miss.2.1 (h ▸ hv0_in)) (hpair_ne _ _ (Or.inr hnot_in_miss.2.1))
  obtain ⟨r1, hr1⟩ := hadj_ne v1 v2 (fun h => hnot_in_miss.2.1 (h.symm ▸ hv2_in)) (hpair_ne _ _ (Or.inl hnot_in_miss.2.1))
  obtain ⟨r2, hr2⟩ := hadj_ne v2 v3 (fun h => hnot_in_miss.2.2 (h ▸ hv2_in)) (hpair_ne _ _ (Or.inr hnot_in_miss.2.2))
  obtain ⟨r3, hr3⟩ := hadj_ne v3 v0 (fun h => hnot_in_miss.2.2 (h.symm ▸ hv0_in)) (hpair_ne _ _ (Or.inl hnot_in_miss.2.2))
  obtain ⟨s0, hs0⟩ := hadj_ne hub v0 (fun h => hnot_in_miss.1 (h ▸ hv0_in)) (hpair_ne _ _ (Or.inl hnot_in_miss.1))
  obtain ⟨s1, hs1⟩ := hadj_ne hub v1 hhub1 (hpair_ne _ _ (Or.inl hnot_in_miss.1))
  obtain ⟨s2, hs2⟩ := hadj_ne hub v2 (fun h => hnot_in_miss.1 (h ▸ hv2_in)) (hpair_ne _ _ (Or.inl hnot_in_miss.1))
  obtain ⟨s3, hs3⟩ := hadj_ne hub v3 hhub3 (hpair_ne _ _ (Or.inl hnot_in_miss.1))
  let W8 : Finset H.E := {r0, r1, r2, r3, s0, s1, s2, s3}
  refine stronglyZ3_subEdges_mono H W8 ?_
  intro β hbal
  obtain ⟨x0, x1, x2, x3, hx0, hx1, hx2, hx3⟩ := hrim (β v0) (β v1) (β v2) (β v3)
  let sv0 : ZMod 3 := β v0 + (osgn x0 : ZMod 3) - (osgn x3 : ZMod 3)
  let sv1 : ZMod 3 := β v1 + (osgn x1 : ZMod 3) - (osgn x0 : ZMod 3)
  let sv2 : ZMod 3 := β v2 + (osgn x2 : ZMod 3) - (osgn x1 : ZMod 3)
  let sv3 : ZMod 3 := β v3 + (osgn x3 : ZMod 3) - (osgn x2 : ZMod 3)
  -- Desired sign on an edge `e` connecting `a → b` with target value `val ∈ {1, -1}` (`val = osgn b`):
  let dir (e : H.E) (a b : H.V) (val : Bool) : Bool :=
    if H.t e = a ∧ H.h e = b then val else !val
  have hcontrib : ∀ (e : H.E) (a b : H.V) (val : Bool),
      ((H.t e = a ∧ H.h e = b) ∨ (H.t e = b ∧ H.h e = a)) → a ≠ b →
      ∀ v : H.V,
        ((if H.h e = v then osgn (dir e a b val) else 0) -
          (if H.t e = v then osgn (dir e a b val) else 0)) =
        (if v = b then osgn val else 0) - (if v = a then osgn val else 0) := by
    intro e a b val hor hab v
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : dir e a b val = val := by simp [dir, h1, h2]
      rw [hd, h1, h2]
      simp only [eq_comm (a := b), eq_comm (a := a)]
    · have hd : dir e a b val = !val := by
        have hnot : ¬ (H.t e = a ∧ H.h e = b) := fun h => hab (h.1.symm.trans h1)
        simp [dir, hnot]
      have hneg : osgn (!val) = - osgn val := by cases val <;> simp [osgn]
      rw [hd, hneg, h1, h2]
      simp only [eq_comm (a := b), eq_comm (a := a)]
      by_cases hva : v = a <;> by_cases hvb : v = b
      · exact (hab (hva.symm.trans hvb)).elim
      · simp [hva, hab]
      · simp [hvb, hab.symm]
      · simp [hva, hvb]
  -- Helper: nonzero `z : ZMod 3` equals `osgn (z == 1)`!
  have hosgn_zmod : ∀ z : ZMod 3, z ≠ 0 → (osgn (decide (z = 1)) : ZMod 3) = z := by decide
  let y0 : Bool := decide (sv0 = 1)
  let y1 : Bool := decide (sv1 = 1)
  let y2 : Bool := decide (sv2 = 1)
  let y3 : Bool := decide (sv3 = 1)
  -- The 8 edges of `W8` are pairwise distinct because their endpoint sets are pairwise distinct!
  have h8dist :
      r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r0 ≠ s0 ∧ r0 ≠ s1 ∧ r0 ≠ s2 ∧ r0 ≠ s3 ∧
      r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ s0 ∧ r1 ≠ s1 ∧ r1 ≠ s2 ∧ r1 ≠ s3 ∧
      r2 ≠ r3 ∧ r2 ≠ s0 ∧ r2 ≠ s1 ∧ r2 ≠ s2 ∧ r2 ≠ s3 ∧
      r3 ≠ s0 ∧ r3 ≠ s1 ∧ r3 ≠ s2 ∧ r3 ≠ s3 ∧
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 := by
    have hne_end : ∀ (e1 e2 : H.E) (a b c d : H.V),
        ((H.t e1 = a ∧ H.h e1 = b) ∨ (H.t e1 = b ∧ H.h e1 = a)) →
        ((H.t e2 = c ∧ H.h e2 = d) ∨ (H.t e2 = d ∧ H.h e2 = c)) →
        ({a, b} : Finset H.V) ≠ {c, d} → e1 ≠ e2 := by
      intro e1 e2 a b c d h1 h2 hne heq
      subst heq
      apply hne
      rcases h1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
        simp [← ht1, ← hh1, ← ht2, ← hh2, pair_comm]
    have hv0_ne1 : v0 ≠ v1 := fun h => hnot_in_miss.2.1 (h ▸ hv0_in)
    have hv0_ne3 : v0 ≠ v3 := fun h => hnot_in_miss.2.2 (h ▸ hv0_in)
    have hv0_neh : v0 ≠ hub := fun h => hnot_in_miss.1 (h ▸ hv0_in)
    have hv2_ne1 : v2 ≠ v1 := fun h => hnot_in_miss.2.1 (h ▸ hv2_in)
    have hv2_ne3 : v2 ≠ v3 := fun h => hnot_in_miss.2.2 (h ▸ hv2_in)
    have hv2_neh : v2 ≠ hub := fun h => hnot_in_miss.1 (h ▸ hv2_in)
    have hpne : ∀ a b c d : H.V, (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → ({a, b} : Finset H.V) ≠ {c, d} := by
      intro a b c d h heq
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : a ∈ ({c, d} : Finset H.V) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with rfl | h'
        · exact h1 rfl
        · exact h2 (mem_singleton.mp h')
      · have : b ∈ ({c, d} : Finset H.V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp this with rfl | h'
        · exact h1 rfl
        · exact h2 (mem_singleton.mp h')
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | exact hne_end _ _ _ _ _ _ hr0 hr1 (hpne _ _ _ _ (Or.inl ⟨hv0_ne1, hv02⟩))
      | exact hne_end _ _ _ _ _ _ hr0 hr2 (hpne _ _ _ _ (Or.inl ⟨hv02, hv0_ne3⟩))
      | exact hne_end _ _ _ _ _ _ hr0 hr3 (hpne _ _ _ _ (Or.inr ⟨hv13, hv0_ne1.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr0 hs0 (hpne _ _ _ _ (Or.inr ⟨hhub1.symm, hv0_ne1.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr0 hs1 (hpne _ _ _ _ (Or.inl ⟨hv0_neh, hv0_ne1⟩))
      | exact hne_end _ _ _ _ _ _ hr0 hs2 (hpne _ _ _ _ (Or.inl ⟨hv0_neh, hv02⟩))
      | exact hne_end _ _ _ _ _ _ hr0 hs3 (hpne _ _ _ _ (Or.inl ⟨hv0_neh, hv0_ne3⟩))
      | exact hne_end _ _ _ _ _ _ hr1 hr2 (hpne _ _ _ _ (Or.inl ⟨hv2_ne1.symm, hv13⟩))
      | exact hne_end _ _ _ _ _ _ hr1 hr3 (hpne _ _ _ _ (Or.inl ⟨hv13, hv0_ne1.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr1 hs0 (hpne _ _ _ _ (Or.inl ⟨hhub1.symm, hv0_ne1.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr1 hs1 (hpne _ _ _ _ (Or.inr ⟨hv2_neh, hv2_ne1⟩))
      | exact hne_end _ _ _ _ _ _ hr1 hs2 (hpne _ _ _ _ (Or.inl ⟨hhub1.symm, hv2_ne1.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr1 hs3 (hpne _ _ _ _ (Or.inl ⟨hhub1.symm, hv13⟩))
      | exact hne_end _ _ _ _ _ _ hr2 hr3 (hpne _ _ _ _ (Or.inl ⟨hv2_ne3, hv02.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr2 hs0 (hpne _ _ _ _ (Or.inl ⟨hv2_neh, hv02.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr2 hs1 (hpne _ _ _ _ (Or.inl ⟨hv2_neh, hv2_ne1⟩))
      | exact hne_end _ _ _ _ _ _ hr2 hs2 (hpne _ _ _ _ (Or.inr ⟨hhub3.symm, hv2_ne3.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr2 hs3 (hpne _ _ _ _ (Or.inl ⟨hv2_neh, hv2_ne3⟩))
      | exact hne_end _ _ _ _ _ _ hr3 hs0 (hpne _ _ _ _ (Or.inl ⟨hhub3.symm, hv0_ne3.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr3 hs1 (hpne _ _ _ _ (Or.inl ⟨hhub3.symm, hv13.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr3 hs2 (hpne _ _ _ _ (Or.inl ⟨hhub3.symm, hv2_ne3.symm⟩))
      | exact hne_end _ _ _ _ _ _ hr3 hs3 (hpne _ _ _ _ (Or.inr ⟨hv0_neh, hv0_ne3⟩))
      | exact hne_end _ _ _ _ _ _ hs0 hs1 (hpne _ _ _ _ (Or.inr ⟨hv0_neh, hv0_ne1⟩))
      | exact hne_end _ _ _ _ _ _ hs0 hs2 (hpne _ _ _ _ (Or.inr ⟨hv0_neh, hv02⟩))
      | exact hne_end _ _ _ _ _ _ hs0 hs3 (hpne _ _ _ _ (Or.inr ⟨hv0_neh, hv0_ne3⟩))
      | exact hne_end _ _ _ _ _ _ hs1 hs2 (hpne _ _ _ _ (Or.inr ⟨hhub1.symm, hv2_ne1.symm⟩))
      | exact hne_end _ _ _ _ _ _ hs1 hs3 (hpne _ _ _ _ (Or.inr ⟨hhub1.symm, hv13⟩))
      | exact hne_end _ _ _ _ _ _ hs2 hs3 (hpne _ _ _ _ (Or.inr ⟨hv2_neh, hv2_ne3⟩))
  let oW : (subEdges H W8).E → Bool := fun e =>
    if e.1 = r0 then dir r0 v0 v1 x0
    else if e.1 = r1 then dir r1 v1 v2 x1
    else if e.1 = r2 then dir r2 v2 v3 x2
    else if e.1 = r3 then dir r3 v3 v0 x3
    else if e.1 = s0 then dir s0 hub v0 y0
    else if e.1 = s1 then dir s1 hub v1 y1
    else if e.1 = s2 then dir s2 hub v2 y2
    else dir s3 hub v3 y3
  -- Compute the boundary of `oW` at every vertex of `H`!
  have hbdy_formula : ∀ w : H.V,
      bdyZ (subEdges H W8) oW w =
        ((if w = v1 then osgn x0 else 0) - (if w = v0 then osgn x0 else 0)) +
        ((if w = v2 then osgn x1 else 0) - (if w = v1 then osgn x1 else 0)) +
        ((if w = v3 then osgn x2 else 0) - (if w = v2 then osgn x2 else 0)) +
        ((if w = v0 then osgn x3 else 0) - (if w = v3 then osgn x3 else 0)) +
        ((if w = v0 then osgn y0 else 0) - (if w = hub then osgn y0 else 0)) +
        ((if w = v1 then osgn y1 else 0) - (if w = hub then osgn y1 else 0)) +
        ((if w = v2 then osgn y2 else 0) - (if w = hub then osgn y2 else 0)) +
        ((if w = v3 then osgn y3 else 0) - (if w = hub then osgn y3 else 0)) := by
    intro w
    unfold bdyZ divg
    let f : H.E → ℤ := fun e =>
      if h : e ∈ W8 then
        (if H.h e = w then osgn (oW ⟨e, h⟩) else 0) - (if H.t e = w then osgn (oW ⟨e, h⟩) else 0)
      else 0
    have hsum_eq : (∑ e : (subEdges H W8).E,
        ((if H.h e.1 = w then osgn (oW e) else 0) - (if H.t e.1 = w then osgn (oW e) else 0))) =
        ∑ e ∈ W8, f e := by
      rw [← sum_coe_sort W8 f]
      exact sum_congr rfl fun e _ => by simp [f, e.2]
    rw [hsum_eq]
    obtain ⟨h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17, h23, h24, h25, h26,
      h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67⟩ := h8dist
    have hnot : r0 ∉ ({r1, r2, r3, s0, s1, s2, s3} : Finset H.E) ∧
        r1 ∉ ({r2, r3, s0, s1, s2, s3} : Finset H.E) ∧
        r2 ∉ ({r3, s0, s1, s2, s3} : Finset H.E) ∧
        r3 ∉ ({s0, s1, s2, s3} : Finset H.E) ∧
        s0 ∉ ({s1, s2, s3} : Finset H.E) ∧
        s1 ∉ ({s2, s3} : Finset H.E) ∧
        s2 ∉ ({s3} : Finset H.E) := by
      simp [h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17, h23, h24, h25, h26,
        h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67]
    unfold W8
    rw [sum_insert hnot.1, sum_insert hnot.2.1, sum_insert hnot.2.2.1, sum_insert hnot.2.2.2.1,
      sum_insert hnot.2.2.2.2.1, sum_insert hnot.2.2.2.2.2.1, sum_insert hnot.2.2.2.2.2.2,
      sum_singleton]
    have hv0_ne1 : v0 ≠ v1 := fun h => hnot_in_miss.2.1 (h ▸ hv0_in)
    have hv1_ne2 : v1 ≠ v2 := fun h => hnot_in_miss.2.1 (h.symm ▸ hv2_in)
    have hv2_ne3 : v2 ≠ v3 := fun h => hnot_in_miss.2.2 (h ▸ hv2_in)
    have hv3_ne0 : v3 ≠ v0 := fun h => hnot_in_miss.2.2 (h.symm ▸ hv0_in)
    have hh_ne0 : hub ≠ v0 := fun h => hnot_in_miss.1 (h ▸ hv0_in)
    have hh_ne2 : hub ≠ v2 := fun h => hnot_in_miss.1 (h ▸ hv2_in)
    have hf0 : f r0 = (if w = v1 then osgn x0 else 0) - (if w = v0 then osgn x0 else 0) := by
      have : r0 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_true]
      exact hcontrib r0 v0 v1 x0 hr0 hv0_ne1 w
    have hf1 : f r1 = (if w = v2 then osgn x1 else 0) - (if w = v1 then osgn x1 else 0) := by
      have : r1 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h01.symm, if_true]
      exact hcontrib r1 v1 v2 x1 hr1 hv1_ne2 w
    have hf2 : f r2 = (if w = v3 then osgn x2 else 0) - (if w = v2 then osgn x2 else 0) := by
      have : r2 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h02.symm, if_neg h12.symm, if_true]
      exact hcontrib r2 v2 v3 x2 hr2 hv2_ne3 w
    have hf3 : f r3 = (if w = v0 then osgn x3 else 0) - (if w = v3 then osgn x3 else 0) := by
      have : r3 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h03.symm, if_neg h13.symm, if_neg h23.symm, if_true]
      exact hcontrib r3 v3 v0 x3 hr3 hv3_ne0 w
    have hf4 : f s0 = (if w = v0 then osgn y0 else 0) - (if w = hub then osgn y0 else 0) := by
      have : s0 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h04.symm, if_neg h14.symm, if_neg h24.symm,
        if_neg h34.symm, if_true]
      exact hcontrib s0 hub v0 y0 hs0 hh_ne0 w
    have hf5 : f s1 = (if w = v1 then osgn y1 else 0) - (if w = hub then osgn y1 else 0) := by
      have : s1 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h05.symm, if_neg h15.symm, if_neg h25.symm,
        if_neg h35.symm, if_neg h45.symm, if_true]
      exact hcontrib s1 hub v1 y1 hs1 hhub1 w
    have hf6 : f s2 = (if w = v2 then osgn y2 else 0) - (if w = hub then osgn y2 else 0) := by
      have : s2 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h06.symm, if_neg h16.symm, if_neg h26.symm,
        if_neg h36.symm, if_neg h46.symm, if_neg h56.symm, if_true]
      exact hcontrib s2 hub v2 y2 hs2 hh_ne2 w
    have hf7 : f s3 = (if w = v3 then osgn y3 else 0) - (if w = hub then osgn y3 else 0) := by
      have : s3 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h07.symm, if_neg h17.symm, if_neg h27.symm,
        if_neg h37.symm, if_neg h47.symm, if_neg h57.symm, if_neg h67.symm]
      exact hcontrib s3 hub v3 y3 hs3 hhub3 w
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]; ring
  have hV_univ : (univ : Finset H.V) = {v0, v1, v2, v3, hub} := by
    ext w
    simp only [mem_univ, true_iff, mem_insert, mem_singleton]
    by_cases hw : w ∈ Pmiss
    · rw [hPmiss_eq] at hw
      rcases mem_insert.mp hw with rfl | hw2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (mem_singleton.mp hw2)))
    · have : w ∈ univ \ Pmiss := mem_sdiff.mpr ⟨mem_univ _, hw⟩
      rw [hrest_eq] at this
      rcases mem_insert.mp this with rfl | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases mem_insert.mp h1 with rfl | h2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_singleton.mp h2))))
  have hv0_ne1 : v0 ≠ v1 := fun h => hnot_in_miss.2.1 (h ▸ hv0_in)
  have hv0_ne3 : v0 ≠ v3 := fun h => hnot_in_miss.2.2 (h ▸ hv0_in)
  have hv0_neh : v0 ≠ hub := fun h => hnot_in_miss.1 (h ▸ hv0_in)
  have hv2_ne1 : v2 ≠ v1 := fun h => hnot_in_miss.2.1 (h ▸ hv2_in)
  have hv2_ne3 : v2 ≠ v3 := fun h => hnot_in_miss.2.2 (h ▸ hv2_in)
  have hv2_neh : v2 ≠ hub := fun h => hnot_in_miss.1 (h ▸ hv2_in)
  have hok0 : bdy3 (subEdges H W8) oW v0 = β v0 := by
    unfold bdy3; rw [hbdy_formula v0]
    simp only [if_true, if_neg hv0_ne1, if_neg hv02, if_neg hv0_ne3, if_neg hv0_neh]
    push_cast
    have hy0 : (osgn y0 : ZMod 3) = sv0 := hosgn_zmod sv0 hx0
    rw [hy0]; unfold sv0; ring
  have hok1 : bdy3 (subEdges H W8) oW v1 = β v1 := by
    unfold bdy3; rw [hbdy_formula v1]
    simp only [if_true, if_neg hv0_ne1.symm, if_neg hv2_ne1.symm, if_neg hv13, if_neg hhub1.symm]
    push_cast
    have hy1 : (osgn y1 : ZMod 3) = sv1 := hosgn_zmod sv1 hx1
    rw [hy1]; unfold sv1; ring
  have hok2 : bdy3 (subEdges H W8) oW v2 = β v2 := by
    unfold bdy3; rw [hbdy_formula v2]
    simp only [if_true, if_neg hv02.symm, if_neg hv2_ne1, if_neg hv2_ne3, if_neg hv2_neh]
    push_cast
    have hy2 : (osgn y2 : ZMod 3) = sv2 := hosgn_zmod sv2 hx2
    rw [hy2]; unfold sv2; ring
  have hok3 : bdy3 (subEdges H W8) oW v3 = β v3 := by
    unfold bdy3; rw [hbdy_formula v3]
    simp only [if_true, if_neg hv0_ne3.symm, if_neg hv13.symm, if_neg hv2_ne3.symm, if_neg hhub3.symm]
    push_cast
    have hy3 : (osgn y3 : ZMod 3) = sv3 := hosgn_zmod sv3 hx3
    rw [hy3]; unfold sv3; ring
  have hokh : bdy3 (subEdges H W8) oW hub = β hub := by
    have hsum1 : ∑ w : H.V, bdy3 (subEdges H W8) oW w = 0 := by
      unfold bdy3 bdyZ; rw [← Int.cast_sum, divg_sum_univ (subEdges H W8), Int.cast_zero]
    have hsum2 : ∑ w : H.V, β w = 0 := hbal
    have h5not : v0 ∉ ({v1, v2, v3, hub} : Finset H.V) ∧ v1 ∉ ({v2, v3, hub} : Finset H.V) ∧
        v2 ∉ ({v3, hub} : Finset H.V) ∧ v3 ∉ ({hub} : Finset H.V) := by
      simp [hv0_ne1, hv02, hv0_ne3, hv0_neh, hv2_ne1.symm, hv13, hhub1.symm, hv2_ne3, hv2_neh, hhub3.symm]
    rw [hV_univ, sum_insert h5not.1, sum_insert h5not.2.1, sum_insert h5not.2.2.1,
      sum_insert h5not.2.2.2, sum_singleton] at hsum1 hsum2
    rw [hok0, hok1, hok2, hok3] at hsum1
    linear_combination hsum1 - hsum2
  refine ⟨oW, fun w => ?_⟩
  have hw : w ∈ ({v0, v1, v2, v3, hub} : Finset H.V) := hV_univ ▸ mem_univ w
  rcases mem_insert.mp hw with rfl | hw1
  · exact hok0
  · rcases mem_insert.mp hw1 with rfl | hw2
    · exact hok1
    · rcases mem_insert.mp hw2 with rfl | hw3
      · exact hok2
      · rcases mem_insert.mp hw3 with rfl | hw4
        · exact hok3
        · rw [mem_singleton.mp hw4]; exact hokh

end JafariPart4A

section JafariPart4B

open Topology Filter

/-- Basic minimum degree and cut lower bounds for `(3, 6)`-tight graphs on `h ≥ 5` vertices. -/
lemma tight_min_deg (H : MGraph) (hT : Tight H) (hV5 : 5 ≤ Fintype.card H.V) (v : H.V) :
    3 ≤ deg H v := by
  have herase : (univ.erase v).card = Fintype.card H.V - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
  have hsp := hT.2.2.2 (univ.erase v) (by omega)
  have hpart : (innerEdges H (univ.erase v)).card + (cutEdges H {v}).card = Fintype.card H.E := by
    have hdisj : Disjoint (innerEdges H (univ.erase v)) (cutEdges H {v}) := by
      rw [disjoint_left]; intro e h1 h2
      have ha := (mem_filter.mp h1).2
      have hb := (mem_filter.mp h2).2
      have hnh : H.h e ≠ v := (mem_erase.mp ha.1).1
      have hnt : H.t e ≠ v := (mem_erase.mp ha.2).1
      simp [hnh, hnt] at hb
    have hunion : innerEdges H (univ.erase v) ∪ cutEdges H {v} = univ := by
      ext e
      simp only [mem_union, innerEdges, cutEdges, mem_filter, mem_univ, true_and, mem_erase,
        mem_singleton, and_true, iff_true]
      by_cases hh : H.h e = v <;> by_cases ht : H.t e = v
      · exact (H.loopless e (ht.trans hh.symm)).elim
      · right; simp [hh, ht]
      · right; simp [hh, ht]
      · left; exact ⟨hh, ht⟩
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hE := hT.2.2.1
  unfold deg
  omega

lemma tight_cut_bounds (H : MGraph) (hT : Tight H) (hV5 : 5 ≤ Fintype.card H.V)
    (S : Finset H.V) (hSne : S.Nonempty) (hSneU : S ≠ univ) :
    3 ≤ (cutEdges H S).card ∧
    (S.card = 2 → 4 ≤ (cutEdges H S).card) ∧
    (3 ≤ S.card → 3 ≤ Sᶜ.card → 6 ≤ (cutEdges H S).card) := by
  have hSpos : 1 ≤ S.card := card_pos.mpr hSne
  have hScne : Sᶜ.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h; exact hSneU h
  have hScpos : 1 ≤ Sᶜ.card := card_pos.mpr hScne
  have hadd : S.card + Sᶜ.card = Fintype.card H.V := card_add_card_compl S
  have hpart : (innerEdges H S).card + (innerEdges H Sᶜ).card + (cutEdges H S).card =
      Fintype.card H.E := by
    have hd1 : Disjoint (innerEdges H S) (innerEdges H Sᶜ) := by
      rw [disjoint_left]; intro e h1 h2
      exact (mem_compl.mp (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.1
    have hd2 : Disjoint (innerEdges H S ∪ innerEdges H Sᶜ) (cutEdges H S) := by
      rw [disjoint_left]; intro e h1 h2
      simp only [cutEdges, mem_filter, mem_univ, true_and] at h2
      rcases mem_union.mp h1 with ha | hb
      · have := (mem_filter.mp ha).2; simp [this.1, this.2] at h2
      · have := (mem_filter.mp hb).2
        have hnh : H.h e ∉ S := mem_compl.mp this.1
        have hnt : H.t e ∉ S := mem_compl.mp this.2
        simp [hnh, hnt] at h2
    have hunion : (innerEdges H S ∪ innerEdges H Sᶜ) ∪ cutEdges H S = univ := by
      ext e
      simp only [mem_union, innerEdges, cutEdges, mem_filter, mem_univ, true_and, mem_compl, iff_true]
      by_cases hh : H.h e ∈ S <;> by_cases ht : H.t e ∈ S <;> simp [hh, ht]
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hunion, card_univ]
  have hdeg_ge : ∀ T : Finset H.V, 3 * T.card ≤ 2 * (innerEdges H T).card + (cutEdges H T).card := by
    intro T
    rw [← sum_deg_eq_two_inner_add_cut H T]
    calc 3 * T.card = ∑ _v ∈ T, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ T, deg H v := sum_le_sum fun v _ => tight_min_deg H hT hV5 v
  have h2case : ∀ T : Finset H.V, T.card = 2 → 4 ≤ (cutEdges H T).card := by
    intro T hT2
    have hd := hdeg_ge T
    have hs := simple_innerEdges_le_choose H hT.1 T
    rw [hT2] at hd hs; omega
  have h33case : 3 ≤ S.card → 3 ≤ Sᶜ.card → 6 ≤ (cutEdges H S).card := by
    intro h3S h3Sc
    have h1 := hT.2.2.2 S h3S
    have h2 := hT.2.2.2 Sᶜ h3Sc
    have hE := hT.2.2.1
    omega
  refine ⟨?_, h2case S, h33case⟩
  by_cases h1 : S.card = 1
  · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
    exact tight_min_deg H hT hV5 v
  · by_cases h2 : S.card = 2
    · have := h2case S h2; omega
    · by_cases hc1 : Sᶜ.card = 1
      · obtain ⟨v, hv⟩ := card_eq_one.mp hc1
        rw [← cutEdges_compl, hv]; exact tight_min_deg H hT hV5 v
      · by_cases hc2 : Sᶜ.card = 2
        · rw [← cutEdges_compl]; have := h2case Sᶜ hc2; omega
        · have := h33case (by omega) (by omega); omega

lemma tight_connected_bridgeless (H : MGraph) (hT : Tight H) (hV5 : 5 ≤ Fintype.card H.V) :
    Connected H ∧ Bridgeless H := by
  have : Nonempty H.V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨(connected_iff_cutEdges_nonempty H).mpr fun S hSne hSneU => ?_, fun S hSne hSneU => ?_⟩
  · have := (tight_cut_bounds H hT hV5 S hSne hSneU).1
    exact card_pos.mp (by omega)
  · have := (tight_cut_bounds H hT hV5 S hSne hSneU).1
    omega

/-- Component count lower bound: `|V| ≤ numComps (G[F]) + |F|`. -/
lemma numComps_add_card_ge (G : MGraph) (F : Finset G.E) :
    Fintype.card G.V ≤ numComps (subEdges G F) + F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [numComps_subEdges_empty, card_empty, add_zero]
  | @insert e F heF ih =>
    rw [card_insert_of_notMem heF]
    by_cases hr : Reach (subEdges G F) (G.t e) (G.h e)
    · rw [numComps_insert_same G F e hr]; omega
    · have hdiff := numComps_insert_diff G F e hr; omega

/-- Every nonempty vertex subset `Z` of a tree `T` induces at most `|Z| - 1` edges. -/
lemma tree_subset_edges (T : MGraph) (hconn : Connected T)
    (hE : Fintype.card T.E + 1 = Fintype.card T.V) (Z : Finset T.V) (hZne : Z.Nonempty) :
    (innerEdges T Z).card ≤ Z.card - 1 := by
  classical
  have : Nonempty T.V := ⟨hZne.choose⟩
  have hbridge : ∀ e : T.E, ¬ Reach (subEdges T (univ.erase e)) (T.t e) (T.h e) := by
    intro e hr
    have hsame := numComps_insert_same T (univ.erase e) e hr
    rw [insert_erase (mem_univ e)] at hsame
    have hconnU : Connected (subEdges T univ) := fun u v => (reach_subEdges_univ_iff T).mpr (hconn u v)
    rw [(numComps_eq_one_iff _).mpr hconnU] at hsame
    have hge := numComps_add_card_ge T (univ.erase e)
    rw [← hsame, card_erase_of_mem (mem_univ e), card_univ] at hge
    have hEpos : 1 ≤ Fintype.card T.E := Fintype.card_pos_iff.mpr ⟨e⟩
    omega
  have hform : ∀ F : Finset T.E, numComps (subEdges T F) + F.card = Fintype.card T.V := by
    intro F
    induction F using Finset.induction_on with
    | empty => rw [numComps_subEdges_empty, card_empty, add_zero]
    | @insert e F heF ih =>
      have hsub : F ⊆ univ.erase e := fun x hx => mem_erase.mpr ⟨fun h => heF (h ▸ hx), mem_univ x⟩
      have hnr : ¬ Reach (subEdges T F) (T.t e) (T.h e) :=
        fun hr => hbridge e (reach_subEdges_mono T hsub hr)
      have hdiff := numComps_insert_diff T F e hnr
      rw [card_insert_of_notMem heF]; omega
  let F : Finset T.E := innerEdges T Z
  let H := subEdges T F
  obtain ⟨z0, hz0⟩ := hZne
  have hcomp_out : ∀ v ∈ Zᶜ, comp H v = {v} := by
    intro v hv
    ext w
    rw [mem_comp_iff, mem_singleton]
    constructor
    · intro hr
      induction hr with
      | refl => rfl
      | @tail x y _ hxy ih =>
        subst ih
        rcases hxy with ⟨⟨e, heF⟩, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact ((mem_compl.mp hv) (h1 ▸ (mem_filter.mp heF).2.2)).elim
        · exact ((mem_compl.mp hv) (h2 ▸ (mem_filter.mp heF).2.1)).elim
    · rintro rfl; exact Relation.ReflTransGen.refl
  have hz0_inZ : ∀ w ∈ comp H z0, w ∈ Z := by
    intro w hw
    have hr := (mem_comp_iff H).mp hw
    induction hr with
    | refl => exact hz0
    | @tail x y _ hxy _ =>
      rcases hxy with ⟨⟨e, heF⟩, ⟨_, h2⟩ | ⟨h1, _⟩⟩
      · exact h2 ▸ (mem_filter.mp heF).2.1
      · exact h1 ▸ (mem_filter.mp heF).2.2
  have hsub_comps : insert (comp H z0) (Zᶜ.image fun v => ({v} : Finset T.V)) ⊆ compsFinset H := by
    intro X hX
    rcases mem_insert.mp hX with rfl | hXimg
    · exact (mem_compsFinset_iff H).mpr ⟨z0, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hXimg
      exact (mem_compsFinset_iff H).mpr ⟨v, hcomp_out v hv⟩
  have hnot_in : comp H z0 ∉ Zᶜ.image fun v => ({v} : Finset T.V) := by
    intro hmem
    obtain ⟨v, hv, heq⟩ := mem_image.mp hmem
    have : z0 ∈ ({v} : Finset T.V) := heq ▸ comp_self H z0
    exact (mem_compl.mp hv) ((mem_singleton.mp this) ▸ hz0)
  have hnc_ge : Zᶜ.card + 1 ≤ numComps H := by
    calc Zᶜ.card + 1
        = (Zᶜ.image fun v => ({v} : Finset T.V)).card + 1 := by
            rw [card_image_of_injective _ singleton_injective]
      _ = (insert (comp H z0) (Zᶜ.image fun v => ({v} : Finset T.V))).card :=
            (card_insert_of_notMem hnot_in).symm
      _ ≤ (compsFinset H).card := card_le_card hsub_comps
  have hEq := hform F
  have hadd := card_add_card_compl Z
  have hZpos : 1 ≤ Z.card := card_pos.mpr ⟨z0, hz0⟩
  change Zᶜ.card + 1 ≤ numComps (subEdges T F) at hnc_ge
  change F.card ≤ Z.card - 1
  omega

/-- Equality-at-a-bond vertex formula (`eq:tree-bond-boundary` in Jafari Lemma 27). -/
lemma tree_bond_formula (H : MGraph) (hT : Tight H) (hV6 : 6 ≤ Fintype.card H.V)
    (u : H.E → ℝ) (η : H.V → ℤ)
    (hu_bd : ∀ e, |u e| ≤ ((Fintype.card H.V : ℝ) - 1) / ((Fintype.card H.V : ℝ) - 2))
    (hη_div : ∀ w, (η w : ℝ) = divg H u w)
    (hη_par : ∀ w, (η w - (deg H w : ℤ)) % 2 = 0)
    (S : Finset H.V) (hSbond : IsBond H S)
    (hviol : ((cutEdges H S).card : ℤ) + 2 ≤ ∑ w ∈ S, η w) :
    (cutEdges H S).card = 2 * Fintype.card H.V - 4 ∧
    ∀ w ∈ S, η w = ((cutEdges H S ∩ cutEdges H {w}).card : ℤ) + 2 -
      ((innerEdges H S ∩ cutEdges H {w}).card : ℤ) := by
  classical
  let h : ℕ := Fintype.card H.V
  let a : ℝ := ((h : ℝ) - 1) / ((h : ℝ) - 2)
  have hhm2 : (0 : ℝ) < (h : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hV6
    linarith
  have ha_eq : a = 1 + 1 / ((h : ℝ) - 2) := by
    unfold a; field_simp [hhm2.ne']; ring
  obtain ⟨hSne, hSneU, hSconn, hScconn⟩ := hSbond
  have hScne : Sᶜ.Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hc; exact hSneU hc
  have hinner_ge (T : Finset H.V) (hTne : T.Nonempty) (hTconn : Connected (induce H T)) :
      T.card - 1 ≤ (innerEdges H T).card := by
    have : Nonempty (induce H T).V := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
    obtain ⟨Tr, _, hTrcard, _⟩ := exists_spanning_tree (induce H T) hTconn
    have hle : Tr.card ≤ Fintype.card (induce H T).E := by rw [← card_univ]; exact card_le_univ Tr
    have hcardE : Fintype.card (induce H T).E = (innerEdges H T).card := by
      change Fintype.card {e : H.E // H.h e ∈ T ∧ H.t e ∈ T} = _
      rw [Fintype.card_subtype]; rfl
    have hcardV : Fintype.card (induce H T).V = T.card := Fintype.card_coe T
    omega
  have hiS := hinner_ge S hSne hSconn
  have hiSc := hinner_ge Sᶜ hScne hScconn
  have hpartE : (innerEdges H S).card + (innerEdges H Sᶜ).card + (cutEdges H S).card =
      Fintype.card H.E := by
    have hd1 : Disjoint (innerEdges H S) (innerEdges H Sᶜ) := by
      rw [disjoint_left]; intro e h1 h2
      exact (mem_compl.mp (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.1
    have hd2 : Disjoint (innerEdges H S ∪ innerEdges H Sᶜ) (cutEdges H S) := by
      rw [disjoint_left]; intro e h1 h2
      simp only [cutEdges, mem_filter, mem_univ, true_and] at h2
      rcases mem_union.mp h1 with ha | hb
      · have := (mem_filter.mp ha).2; simp [this.1, this.2] at h2
      · have := (mem_filter.mp hb).2
        have hnh : H.h e ∉ S := mem_compl.mp this.1
        have hnt : H.t e ∉ S := mem_compl.mp this.2
        simp [hnh, hnt] at h2
    have hunion : (innerEdges H S ∪ innerEdges H Sᶜ) ∪ cutEdges H S = univ := by
      ext e
      simp only [mem_union, innerEdges, cutEdges, mem_filter, mem_univ, true_and, mem_compl, iff_true]
      by_cases hh : H.h e ∈ S <;> by_cases ht : H.t e ∈ S <;> simp [hh, ht]
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hunion, card_univ]
  have hSpos : 1 ≤ S.card := card_pos.mpr hSne
  have hScpos : 1 ≤ Sᶜ.card := card_pos.mpr hScne
  have hadd : S.card + Sᶜ.card = h := card_add_card_compl S
  have hEeq : Fintype.card H.E = 3 * h - 6 := hT.2.2.1
  have hc_le : (cutEdges H S).card ≤ 2 * h - 4 := by omega
  -- Signed flow across `cutEdges H S` into `S`:
  let sgnS (e : H.E) : ℝ := (if H.h e ∈ S then u e else 0) - (if H.t e ∈ S then u e else 0)
  have hsgn_le : ∀ e ∈ cutEdges H S, sgnS e ≤ a := by
    intro e he
    simp only [cutEdges, mem_filter, mem_univ, true_and] at he
    have hbd : |u e| ≤ a := hu_bd e
    by_cases hh : H.h e ∈ S
    · have ht : H.t e ∉ S := fun hc => he (by simp [hh, hc])
      simp only [sgnS, if_pos hh, if_neg ht, sub_zero]
      exact (abs_le.mp hbd).2
    · have ht : H.t e ∈ S := by by_contra hc; exact he (by simp [hh, hc])
      simp only [sgnS, if_neg hh, if_pos ht, zero_sub]
      linarith [(abs_le.mp hbd).1]
  have hsum_cut : ((∑ w ∈ S, η w : ℤ) : ℝ) = ∑ e ∈ cutEdges H S, sgnS e := by
    rw [Int.cast_sum]
    simp_rw [hη_div]
    exact cut_balance_cutEdges H u S
  have hsum_le_ac : ((∑ w ∈ S, η w : ℤ) : ℝ) ≤ a * ((cutEdges H S).card : ℝ) := by
    rw [hsum_cut]
    calc ∑ e ∈ cutEdges H S, sgnS e ≤ ∑ _e ∈ cutEdges H S, a := sum_le_sum hsgn_le
      _ = a * ((cutEdges H S).card : ℝ) := by simp [mul_comm]
  have hac_le : a * ((cutEdges H S).card : ℝ) ≤ ((cutEdges H S).card : ℝ) + 2 := by
    have hcR : ((cutEdges H S).card : ℝ) ≤ 2 * (h : ℝ) - 4 := by
      have : (cutEdges H S).card + 4 ≤ 2 * h := by omega
      have : ((cutEdges H S).card : ℝ) + 4 ≤ 2 * (h : ℝ) := by exact_mod_cast this
      linarith
    rw [ha_eq]
    have hdiv : ((cutEdges H S).card : ℝ) / ((h : ℝ) - 2) ≤ 2 := by
      rw [div_le_iff₀ hhm2]; linarith
    have : (1 + 1 / ((h : ℝ) - 2)) * ((cutEdges H S).card : ℝ) =
        ((cutEdges H S).card : ℝ) + ((cutEdges H S).card : ℝ) / ((h : ℝ) - 2) := by ring
    linarith
  have hviolR : ((cutEdges H S).card : ℝ) + 2 ≤ ((∑ w ∈ S, η w : ℤ) : ℝ) := by exact_mod_cast hviol
  have hc_eqR : ((cutEdges H S).card : ℝ) = 2 * (h : ℝ) - 4 := by
    have h1 : a * ((cutEdges H S).card : ℝ) = ((cutEdges H S).card : ℝ) + 2 := by linarith
    rw [ha_eq] at h1
    have hdist : (1 + 1 / ((h : ℝ) - 2)) * ((cutEdges H S).card : ℝ) =
        ((cutEdges H S).card : ℝ) + ((cutEdges H S).card : ℝ) / ((h : ℝ) - 2) := by ring
    have h2 : ((cutEdges H S).card : ℝ) / ((h : ℝ) - 2) = 2 := by linarith
    have h3 : ((cutEdges H S).card : ℝ) = 2 * ((h : ℝ) - 2) := (div_eq_iff hhm2.ne').mp h2
    linarith
  have hc_eq : (cutEdges H S).card = 2 * h - 4 := by
    have : ((cutEdges H S).card : ℝ) + 4 = 2 * (h : ℝ) := by linarith
    have : (cutEdges H S).card + 4 = 2 * h := by exact_mod_cast this
    omega
  have hiS_eq : (innerEdges H S).card = S.card - 1 := by omega
  have hsumS_eq : ∑ w ∈ S, η w = ((cutEdges H S).card : ℤ) + 2 := by
    have h1 : ((∑ w ∈ S, η w : ℤ) : ℝ) = ((cutEdges H S).card : ℝ) + 2 := by linarith
    exact_mod_cast h1
  have hsgn_eq_a : ∀ e ∈ cutEdges H S, sgnS e = a := by
    have hdiff0 : ∑ e ∈ cutEdges H S, (a - sgnS e) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hsum_cut]
      linarith
    intro e he
    have h0 := (sum_eq_zero_iff_of_nonneg fun e' he' => sub_nonneg.mpr (hsgn_le e' he')).mp hdiff0 e he
    linarith
  refine ⟨hc_eq, ?_⟩
  intro w hwS
  -- `HS = induce H S` is a tree!
  let HS := induce H S
  have hHS_E : Fintype.card HS.E + 1 = Fintype.card HS.V := by
    have h1 : Fintype.card HS.E = (innerEdges H S).card := by
      change Fintype.card {e : H.E // H.h e ∈ S ∧ H.t e ∈ S} = _
      rw [Fintype.card_subtype]; rfl
    have h2 : Fintype.card HS.V = S.card := Fintype.card_coe S
    omega
  have htree_sub : ∀ Z : Finset H.V, Z ⊆ S → Z.Nonempty → (innerEdges H Z).card ≤ Z.card - 1 := by
    intro Z hZS hZne
    let Z' : Finset HS.V := univ.filter fun x => x.1 ∈ Z
    have hZ'card : Z'.card = Z.card := by
      refine card_nbij (fun x : HS.V => x.1) ?_ ?_ ?_
      · intro x hx; exact (mem_filter.mp hx).2
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, hZS hv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
    have hZ'ne : Z'.Nonempty := card_pos.mp (by rw [hZ'card]; exact card_pos.mpr hZne)
    have hbd := tree_subset_edges HS hSconn hHS_E Z' hZ'ne
    have heqE : (innerEdges HS Z').card = (innerEdges H Z).card := by
      refine card_nbij (fun e : HS.E => e.1) ?_ ?_ ?_
      · intro e he
        have h2 := (mem_filter.mp he).2
        simp only [Finset.mem_coe, innerEdges, mem_filter, mem_univ, true_and]
        exact ⟨(mem_filter.mp h2.1).2, (mem_filter.mp h2.2).2⟩
      · intro e1 _ e2 _ h; exact Subtype.ext h
      · intro e he
        have h2 := (mem_filter.mp (Finset.mem_coe.mp he)).2
        exact ⟨⟨e, hZS h2.1, hZS h2.2⟩,
          Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            mem_filter.mpr ⟨mem_univ _, h2.1⟩, mem_filter.mpr ⟨mem_univ _, h2.2⟩⟩), rfl⟩
    omega
  -- Decompose `S.erase w` into connected components `compSets` of `induce H (S.erase w)`!
  let HSw := induce H (S.erase w)
  let compSets : Finset (Finset H.V) :=
    (compsFinset HSw).image fun C => C.map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : (compSets : Set (Finset H.V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨C1, hC1, rfl⟩ := mem_image.mp hA
    obtain ⟨C2, hC2, rfl⟩ := mem_image.mp hB
    have hCne : C1 ≠ C2 := fun h => hne (by rw [h])
    have hdj := compsFinset_pairwiseDisjoint HSw hC1 hC2 hCne
    simp only [Function.onFun, id_eq, disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx1
    obtain ⟨b, hb, hab⟩ := mem_map.mp hx2
    exact disjoint_left.mp hdj ha (Subtype.ext hab.symm ▸ hb)
  have hcov : compSets.biUnion id = S.erase w := by
    ext x
    simp only [mem_biUnion, id_eq, compSets, mem_image]
    constructor
    · rintro ⟨_, ⟨C, _, rfl⟩, hx⟩
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact y.2
    · intro hx
      refine ⟨(comp HSw ⟨x, hx⟩).map ⟨Subtype.val, Subtype.val_injective⟩,
        ⟨comp HSw ⟨x, hx⟩, (mem_compsFinset_iff HSw).mpr ⟨⟨x, hx⟩, rfl⟩, rfl⟩,
        mem_map.mpr ⟨⟨x, hx⟩, comp_self HSw ⟨x, hx⟩, rfl⟩⟩
  -- Properties of each component `K ∈ compSets`!
  have hK_props : ∀ K ∈ compSets,
      K.Nonempty ∧ K ⊆ S.erase w ∧
      (cutEdges H K ∩ innerEdges H S).card = 1 ∧
      cutEdges H K = (cutEdges H K ∩ cutEdges H S) ∪ (cutEdges H K ∩ innerEdges H S) ∧
      ∑ x ∈ K, η x = ((cutEdges H K ∩ cutEdges H S).card : ℤ) + 1 := by
    intro K hK
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hK
    obtain ⟨u0, rfl⟩ := (mem_compsFinset_iff HSw).mp hC
    let K : Finset H.V := (comp HSw u0).map ⟨Subtype.val, Subtype.val_injective⟩
    have hKne : K.Nonempty := ⟨u0.1, mem_map.mpr ⟨u0, comp_self HSw u0, rfl⟩⟩
    have hKsub_er : K ⊆ S.erase w := by
      intro x hx; obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.2
    have hKsub : K ⊆ S := hKsub_er.trans (erase_subset w S)
    have hw_notK : w ∉ K := fun h => (mem_erase.mp (hKsub_er h)).1 rfl
    have hKconn : Connected (induce H K) := by
      intro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨a', ha'm, rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb'm, rfl⟩ := mem_map.mp hb
      have hr := induced_comp_connected HSw u0 ⟨a', ha'm⟩ ⟨b', hb'm⟩
      have liftR : ∀ y : (induce HSw (comp HSw u0)).V, Reach (induce HSw (comp HSw u0)) ⟨a', ha'm⟩ y →
          Reach (induce H K) ⟨a'.1, mem_map.mpr ⟨a', ha'm, rfl⟩⟩
            ⟨y.1.1, mem_map.mpr ⟨y.1, y.2, rfl⟩⟩ := by
        intro y hy
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ih =>
          apply Relation.ReflTransGen.tail ih
          rcases hpq with ⟨⟨⟨e, _, _⟩, _, _⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hte : H.t e = p.1.1 := congrArg (fun z => z.1.1) h1
            have hhe : H.h e = q.1.1 := congrArg (fun z => z.1.1) h2
            refine ⟨⟨e, hhe ▸ mem_map.mpr ⟨q.1, q.2, rfl⟩, hte ▸ mem_map.mpr ⟨p.1, p.2, rfl⟩⟩,
              Or.inl ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
          · have hte : H.t e = q.1.1 := congrArg (fun z => z.1.1) h1
            have hhe : H.h e = p.1.1 := congrArg (fun z => z.1.1) h2
            refine ⟨⟨e, hhe ▸ mem_map.mpr ⟨p.1, p.2, rfl⟩, hte ▸ mem_map.mpr ⟨q.1, q.2, rfl⟩⟩,
              Or.inr ⟨Subtype.ext hte, Subtype.ext hhe⟩⟩
      exact liftR ⟨b', hb'm⟩ hr
    -- Every edge in `cutEdges H K` either goes to `Sᶜ` (so in `cutEdges H S`) or goes to `w` (so in `innerEdges H S`)!
    have hKcut_eq : cutEdges H K = (cutEdges H K ∩ cutEdges H S) ∪ (cutEdges H K ∩ innerEdges H S) := by
      ext e
      simp only [mem_union, mem_inter]
      constructor
      · intro he
        have he' := (mem_filter.mp he).2
        by_cases hh : H.h e ∈ K
        · have ht : H.t e ∉ K := fun hc => he' (by simp [hh, hc])
          by_cases htS : H.t e ∈ S
          · right; exact ⟨he, mem_filter.mpr ⟨mem_univ _, hKsub hh, htS⟩⟩
          · left; exact ⟨he, by simp [cutEdges, hKsub hh, htS]⟩
        · have ht : H.t e ∈ K := by by_contra hc; exact he' (by simp [hh, hc])
          by_cases hhS : H.h e ∈ S
          · right; exact ⟨he, mem_filter.mpr ⟨mem_univ _, hhS, hKsub ht⟩⟩
          · left; exact ⟨he, by simp [cutEdges, hKsub ht, hhS]⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hKcut_disj : Disjoint (cutEdges H K ∩ cutEdges H S) (cutEdges H K ∩ innerEdges H S) := by
      rw [disjoint_left]; intro e h1 h2
      have ha := (mem_filter.mp (mem_inter.mp h1).2).2
      have hb := (mem_filter.mp (mem_inter.mp h2).2).2
      simp [hb.1, hb.2] at ha
    -- Every edge in `cutEdges H K ∩ innerEdges H S` MUST have its outside endpoint equal to `w`!
    have hbridge_to_w : ∀ e ∈ cutEdges H K ∩ innerEdges H S,
        (H.h e ∈ K ∧ H.t e = w) ∨ (H.t e ∈ K ∧ H.h e = w) := by
      intro e he
      have hcut := (mem_filter.mp (mem_inter.mp he).1).2
      have hinn := (mem_filter.mp (mem_inter.mp he).2).2
      by_cases hh : H.h e ∈ K
      · have ht : H.t e ∉ K := fun hc => hcut (by simp [hh, hc])
        left; refine ⟨hh, ?_⟩
        by_contra htw
        obtain ⟨a, ha, haeq⟩ := mem_map.mp hh
        have ht_er : H.t e ∈ S.erase w := mem_erase.mpr ⟨htw, hinn.2⟩
        have hadj : Adj HSw a ⟨H.t e, ht_er⟩ :=
          ⟨⟨e, haeq ▸ a.2, ht_er⟩, Or.inr ⟨rfl, Subtype.ext haeq.symm⟩⟩
        exact ht (mem_map.mpr ⟨⟨H.t e, ht_er⟩,
          (mem_comp_iff HSw).mpr (reach_trans HSw ((mem_comp_iff HSw).mp ha)
            (Relation.ReflTransGen.single hadj)), rfl⟩)
      · have ht : H.t e ∈ K := by by_contra hc; exact hcut (by simp [hh, hc])
        right; refine ⟨ht, ?_⟩
        by_contra hhw
        obtain ⟨a, ha, haeq⟩ := mem_map.mp ht
        have hh_er : H.h e ∈ S.erase w := mem_erase.mpr ⟨hhw, hinn.1⟩
        have hadj : Adj HSw a ⟨H.h e, hh_er⟩ :=
          ⟨⟨e, hh_er, haeq ▸ a.2⟩, Or.inl ⟨Subtype.ext haeq.symm, rfl⟩⟩
        exact hh (mem_map.mpr ⟨⟨H.h e, hh_er⟩,
          (mem_comp_iff HSw).mpr (reach_trans HSw ((mem_comp_iff HSw).mp ha)
            (Relation.ReflTransGen.single hadj)), rfl⟩)
    -- Therefore `(cutEdges H K ∩ innerEdges H S).card = 1`!
    have hKinner_eq : (innerEdges H K).card = K.card - 1 :=
      le_antisymm (htree_sub K hKsub hKne) (hinner_ge K hKne hKconn)
    have hbridge_ge1 : 1 ≤ (cutEdges H K ∩ innerEdges H S).card := by
      -- Since `induce H S` is connected and `K ⊂ S` is nonempty proper (misses `w`), there is an edge!
      let KS : Finset HS.V := univ.filter fun x => x.1 ∈ K
      have hKSne : KS.Nonempty := ⟨⟨u0.1, hKsub (mem_map.mpr ⟨u0, comp_self HSw u0, rfl⟩)⟩,
        mem_filter.mpr ⟨mem_univ _, mem_map.mpr ⟨u0, comp_self HSw u0, rfl⟩⟩⟩
      have hKSneU : KS ≠ univ := by
        intro heq
        have : (⟨w, hwS⟩ : HS.V) ∈ KS := heq ▸ mem_univ _
        exact hw_notK (mem_filter.mp this).2
      have : Nonempty HS.V := ⟨⟨w, hwS⟩⟩
      obtain ⟨e, he⟩ := (connected_iff_cutEdges_nonempty HS).mp hSconn KS hKSne hKSneU
      refine card_pos.mpr ⟨e.1, mem_inter.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, e.2⟩⟩⟩
      simpa [cutEdges, KS] using he
    have hbridge_le1 : (cutEdges H K ∩ innerEdges H S).card ≤ 1 := by
      have hsub_ins : insert w K ⊆ S := insert_subset hwS hKsub
      have hins_le := htree_sub (insert w K) hsub_ins (insert_nonempty w K)
      rw [card_insert_of_notMem hw_notK] at hins_le
      have hdisj_in : Disjoint (innerEdges H K) (cutEdges H K ∩ innerEdges H S) := by
        rw [disjoint_left]; intro e h1 h2
        have ha := (mem_filter.mp h1).2
        have hb := (mem_filter.mp (mem_inter.mp h2).1).2
        simp [ha.1, ha.2] at hb
      have hsub_u : innerEdges H K ∪ (cutEdges H K ∩ innerEdges H S) ⊆ innerEdges H (insert w K) := by
        intro e he
        rcases mem_union.mp he with h1 | h2
        · have ha := (mem_filter.mp h1).2
          exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem ha.1, mem_insert_of_mem ha.2⟩
        · rcases hbridge_to_w e h2 with ⟨hh, ht⟩ | ⟨ht, hh⟩
          · exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hh, ht ▸ mem_insert_self w K⟩
          · exact mem_filter.mpr ⟨mem_univ _, hh ▸ mem_insert_self w K, mem_insert_of_mem ht⟩
      have hcard_le := card_le_card hsub_u
      rw [card_union_of_disjoint hdisj_in] at hcard_le
      have hKpos : 1 ≤ K.card := card_pos.mpr hKne
      omega
    have hbridge_eq1 : (cutEdges H K ∩ innerEdges H S).card = 1 := le_antisymm hbridge_le1 hbridge_ge1
    -- Bound `bK := (cutEdges H K ∩ cutEdges H S).card` between `2` and `2 * h - 6`!
    let bK : ℕ := (cutEdges H K ∩ cutEdges H S).card
    have hcutK_card : (cutEdges H K).card = bK + 1 := by
      rw [hKcut_eq, card_union_of_disjoint hKcut_disj, hbridge_eq1]
    have hbK_ge2 : 2 ≤ bK := by
      have hd := sum_deg_eq_two_inner_add_cut H K
      have h3 : 3 * K.card ≤ ∑ x ∈ K, deg H x := by
        calc 3 * K.card = ∑ _x ∈ K, 3 := by simp [mul_comm]
          _ ≤ ∑ x ∈ K, deg H x := sum_le_sum fun x _ => tight_min_deg H hT (by omega) x
      have hKpos : 1 ≤ K.card := card_pos.mpr hKne
      omega
    have hbK_le : bK ≤ 2 * h - 6 := by
      have hSK_ne : (S \ K).Nonempty := ⟨w, mem_sdiff.mpr ⟨hwS, hw_notK⟩⟩
      have hSK_inner := htree_sub (S \ K) sdiff_subset hSK_ne
      have hSK_cut_sub : cutEdges H (S \ K) ⊆ (cutEdges H S \ (cutEdges H K ∩ cutEdges H S)) ∪
          (cutEdges H K ∩ innerEdges H S) := by
        intro e he
        have he' := (mem_filter.mp he).2
        by_cases hhSK : H.h e ∈ S \ K
        · have htSK : H.t e ∉ S \ K := fun hc => he' (by simp [hhSK, hc])
          have hhS : H.h e ∈ S := (mem_sdiff.mp hhSK).1
          have hhnotK : H.h e ∉ K := (mem_sdiff.mp hhSK).2
          by_cases htS : H.t e ∈ S
          · have htK : H.t e ∈ K := by by_contra hc; exact htSK (mem_sdiff.mpr ⟨htS, hc⟩)
            exact mem_union_right _ (mem_inter.mpr ⟨by simp [cutEdges, hhnotK, htK],
              mem_filter.mpr ⟨mem_univ _, hhS, htS⟩⟩)
          · have htnotK : H.t e ∉ K := fun hc => htS (hKsub hc)
            exact mem_union_left _ (mem_sdiff.mpr ⟨by simp [cutEdges, hhS, htS],
              fun hc => by
                have := (mem_filter.mp (mem_inter.mp hc).1).2
                simp [hhnotK, htnotK] at this⟩)
        · have htSK : H.t e ∈ S \ K := by by_contra hc; exact he' (by simp [hhSK, hc])
          have htS : H.t e ∈ S := (mem_sdiff.mp htSK).1
          have htnotK : H.t e ∉ K := (mem_sdiff.mp htSK).2
          by_cases hhS : H.h e ∈ S
          · have hhK : H.h e ∈ K := by by_contra hc; exact hhSK (mem_sdiff.mpr ⟨hhS, hc⟩)
            exact mem_union_right _ (mem_inter.mpr ⟨by simp [cutEdges, hhK, htnotK],
              mem_filter.mpr ⟨mem_univ _, hhS, htS⟩⟩)
          · have hhnotK : H.h e ∉ K := fun hc => hhS (hKsub hc)
            exact mem_union_left _ (mem_sdiff.mpr ⟨by simp [cutEdges, hhS, htS],
              fun hc => by
                have := (mem_filter.mp (mem_inter.mp hc).1).2
                simp [hhnotK, htnotK] at this⟩)
      have hSK_cut_le : (cutEdges H (S \ K)).card ≤ (cutEdges H S).card - bK + 1 := by
        have h1 := card_le_card hSK_cut_sub
        have h2 := card_union_le (cutEdges H S \ (cutEdges H K ∩ cutEdges H S))
          (cutEdges H K ∩ innerEdges H S)
        have h3 := card_sdiff_add_card_inter (cutEdges H S) (cutEdges H K ∩ cutEdges H S)
        rw [inter_eq_right.mpr inter_subset_right] at h3
        omega
      have hd := sum_deg_eq_two_inner_add_cut H (S \ K)
      have h3 : 3 * (S \ K).card ≤ ∑ x ∈ S \ K, deg H x := by
        calc 3 * (S \ K).card = ∑ _x ∈ S \ K, 3 := by simp [mul_comm]
          _ ≤ ∑ x ∈ S \ K, deg H x := sum_le_sum fun x _ => tight_min_deg H hT (by omega) x
      have hSKpos : 1 ≤ (S \ K).card := card_pos.mpr hSK_ne
      omega
    -- Evaluate `∑ x ∈ K, η x` via `cut_balance_cutEdges` on `K`: forces `∑ x ∈ K, η x = bK + 1`!
    have hsumK_eq : ∑ x ∈ K, η x = (bK : ℤ) + 1 := by
      have hbalK : ((∑ x ∈ K, η x : ℤ) : ℝ) =
          ∑ e ∈ cutEdges H K, ((if H.h e ∈ K then u e else 0) - (if H.t e ∈ K then u e else 0)) := by
        rw [Int.cast_sum]; simp_rw [hη_div]; exact cut_balance_cutEdges H u K
      rw [hKcut_eq, sum_union hKcut_disj] at hbalK
      have hcross_sum : ∑ e ∈ cutEdges H K ∩ cutEdges H S,
          ((if H.h e ∈ K then u e else 0) - (if H.t e ∈ K then u e else 0)) = a * (bK : ℝ) := by
        have hterm : ∀ e ∈ cutEdges H K ∩ cutEdges H S,
            ((if H.h e ∈ K then u e else 0) - (if H.t e ∈ K then u e else 0)) = a := by
          intro e he
          have heK := (mem_filter.mp (mem_inter.mp he).1).2
          have heS := (mem_inter.mp he).2
          have heS' := (mem_filter.mp heS).2
          have hEq := hsgn_eq_a e heS
          by_cases hhK : H.h e ∈ K
          · have htK : H.t e ∉ K := fun hc => heK (by simp [hhK, hc])
            have hhS : H.h e ∈ S := hKsub hhK
            have htS : H.t e ∉ S := fun hc => heS' (by simp [hhS, hc])
            simpa [sgnS, hhK, htK, hhS, htS] using hEq
          · have htK : H.t e ∈ K := by by_contra hc; exact heK (by simp [hhK, hc])
            have htS : H.t e ∈ S := hKsub htK
            have hhS : H.h e ∉ S := fun hc => heS' (by simp [hc, htS])
            simpa [sgnS, hhK, htK, hhS, htS] using hEq
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_comm]
      obtain ⟨eK, heK_eq⟩ := card_eq_one.mp hbridge_eq1
      have hbr_bd : |∑ e ∈ cutEdges H K ∩ innerEdges H S,
          ((if H.h e ∈ K then u e else 0) - (if H.t e ∈ K then u e else 0))| ≤ a := by
        rw [heK_eq, sum_singleton]
        have heK_cut : eK ∈ cutEdges H K := (mem_inter.mp (heK_eq ▸ mem_singleton_self eK)).1
        have heK' := (mem_filter.mp heK_cut).2
        by_cases hhK : H.h eK ∈ K
        · have htK : H.t eK ∉ K := fun hc => heK' (by simp [hhK, hc])
          simpa [hhK, htK] using hu_bd eK
        · have htK : H.t eK ∈ K := by by_contra hc; exact heK' (by simp [hhK, hc])
          simpa [hhK, htK] using hu_bd eK
      rw [hcross_sum] at hbalK
      have hlo : a * ((bK : ℝ) - 1) ≤ ((∑ x ∈ K, η x : ℤ) : ℝ) := by
        have := (abs_le.mp hbr_bd).1; linarith
      have hhi : ((∑ x ∈ K, η x : ℤ) : ℝ) ≤ a * ((bK : ℝ) + 1) := by
        have := (abs_le.mp hbr_bd).2; linarith
      have hbK2R : (2 : ℝ) ≤ (bK : ℝ) := by exact_mod_cast hbK_ge2
      have hbKmaxR : (bK : ℝ) ≤ 2 * (h : ℝ) - 6 := by
        have : bK + 6 ≤ 2 * h := by omega
        have : (bK : ℝ) + 6 ≤ 2 * (h : ℝ) := by exact_mod_cast this
        linarith
      have hlt_lo : ((bK : ℝ) - 1) < a * ((bK : ℝ) - 1) := by
        rw [ha_eq]
        have hpos1 : (0 : ℝ) < 1 / ((h : ℝ) - 2) := div_pos one_pos hhm2
        nlinarith
      have hlt_hi : a * ((bK : ℝ) + 1) < (bK : ℝ) + 3 := by
        rw [ha_eq]
        have hdiv : ((bK : ℝ) + 1) / ((h : ℝ) - 2) < 2 := by
          rw [div_lt_iff₀ hhm2]; linarith
        have : (1 + 1 / ((h : ℝ) - 2)) * ((bK : ℝ) + 1) =
            ((bK : ℝ) + 1) + ((bK : ℝ) + 1) / ((h : ℝ) - 2) := by ring
        linarith
      have hstrict1 : (bK : ℤ) - 1 < ∑ x ∈ K, η x := by
        have : ((bK : ℝ) - 1) < ((∑ x ∈ K, η x : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      have hstrict2 : ∑ x ∈ K, η x < (bK : ℤ) + 3 := by
        have : ((∑ x ∈ K, η x : ℤ) : ℝ) < (bK : ℝ) + 3 := by linarith
        exact_mod_cast this
      have hparK : (∑ x ∈ K, η x - ((bK : ℤ) + 1)) % 2 = 0 := by
        have hd := sum_deg_eq_two_inner_add_cut H K
        have hdZ : (∑ x ∈ K, (deg H x : ℤ)) = 2 * ((innerEdges H K).card : ℤ) + ((bK : ℤ) + 1) := by
          rw [hcutK_card] at hd; exact_mod_cast hd
        have h2dvd : (2 : ℤ) ∣ ∑ x ∈ K, (η x - (deg H x : ℤ)) :=
          dvd_sum fun x _ => Int.dvd_of_emod_eq_zero (hη_par x)
        rw [sum_sub_distrib, hdZ] at h2dvd
        obtain ⟨k, hk⟩ := h2dvd
        omega
      omega
    exact ⟨hKne, hKsub_er, hbridge_eq1, hKcut_eq, hsumK_eq⟩
  -- Sum `∑ x ∈ K, η x = bK + 1` over `K ∈ compSets`!
  have hsum_er : ∑ x ∈ S.erase w, η x =
      (∑ K ∈ compSets, ((cutEdges H K ∩ cutEdges H S).card : ℤ)) + (compSets.card : ℤ) := by
    rw [← hcov, sum_biUnion hdisj]
    have heq : ∑ K ∈ compSets, ∑ x ∈ id K, η x =
        ∑ K ∈ compSets, (((cutEdges H K ∩ cutEdges H S).card : ℤ) + 1) :=
      sum_congr rfl fun K hK => (hK_props K hK).2.2.2.2
    rw [heq, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  -- Count `compSets.card = (innerEdges H S ∩ cutEdges H {w}).card`:
  have hcomp_card : compSets.card = (innerEdges H S ∩ cutEdges H {w}).card := by
    have hdisj_br : (compSets : Set (Finset H.V)).PairwiseDisjoint (fun K => cutEdges H K ∩ innerEdges H S) := by
      intro A hA B hB hne
      simp only [Function.onFun, disjoint_left]
      intro e heA heB
      have hAsub := (hK_props A hA).2.1
      have hBsub := (hK_props B hB).2.1
      have hdjAB := hdisj hA hB hne
      have heA' := (mem_filter.mp (mem_inter.mp heA).1).2
      have heB' := (mem_filter.mp (mem_inter.mp heB).1).2
      -- Both `A` and `B` are disjoint subsets of `S.erase w`! Since `e ∈ cutEdges H A ∩ innerEdges H S`,
      -- its endpoints cannot be in two different components of `S.erase w`!
      by_cases hhA : H.h e ∈ A
      · have hhnotB : H.h e ∉ B := disjoint_left.mp hdjAB hhA
        have htB : H.t e ∈ B := by by_contra hc; exact heB' (by simp [hhnotB, hc])
        have hh_er : H.h e ∈ S.erase w := hAsub hhA
        have ht_er : H.t e ∈ S.erase w := hBsub htB
        -- Then `H.h e` and `H.t e` are adjacent in `HSw`, impossible since `A ≠ B` are components!
        obtain ⟨CA, hCA, rfl⟩ := mem_image.mp hA
        obtain ⟨CB, hCB, rfl⟩ := mem_image.mp hB
        obtain ⟨uA, rfl⟩ := (mem_compsFinset_iff HSw).mp hCA
        obtain ⟨uB, rfl⟩ := (mem_compsFinset_iff HSw).mp hCB
        obtain ⟨a, ha, haeq⟩ := mem_map.mp hhA
        obtain ⟨b, hb, hbeq⟩ := mem_map.mp htB
        have hadj : Adj HSw a b := ⟨⟨e, haeq ▸ a.2, hbeq ▸ b.2⟩,
          Or.inr ⟨Subtype.ext hbeq.symm, Subtype.ext haeq.symm⟩⟩
        have hbA : b ∈ comp HSw uA := (mem_comp_iff HSw).mpr
          (reach_trans HSw ((mem_comp_iff HSw).mp ha) (Relation.ReflTransGen.single hadj))
        exact hhnotB (by
          have heqC : comp HSw uA = comp HSw uB :=
            (comp_eq_of_mem HSw hbA).symm.trans (comp_eq_of_mem HSw hb)
          rw [← heqC]; exact hhA)
      · have htA : H.t e ∈ A := by by_contra hc; exact heA' (by simp [hhA, hc])
        have htnotB : H.t e ∉ B := disjoint_left.mp hdjAB htA
        have hhB : H.h e ∈ B := by by_contra hc; exact heB' (by simp [hc, htnotB])
        obtain ⟨CA, hCA, rfl⟩ := mem_image.mp hA
        obtain ⟨CB, hCB, rfl⟩ := mem_image.mp hB
        obtain ⟨uA, rfl⟩ := (mem_compsFinset_iff HSw).mp hCA
        obtain ⟨uB, rfl⟩ := (mem_compsFinset_iff HSw).mp hCB
        obtain ⟨a, ha, haeq⟩ := mem_map.mp htA
        obtain ⟨b, hb, hbeq⟩ := mem_map.mp hhB
        have hadj : Adj HSw a b := ⟨⟨e, hbeq ▸ b.2, haeq ▸ a.2⟩,
          Or.inl ⟨Subtype.ext haeq.symm, Subtype.ext hbeq.symm⟩⟩
        have hbA : b ∈ comp HSw uA := (mem_comp_iff HSw).mpr
          (reach_trans HSw ((mem_comp_iff HSw).mp ha) (Relation.ReflTransGen.single hadj))
        exact htnotB (by
          have heqC : comp HSw uA = comp HSw uB :=
            (comp_eq_of_mem HSw hbA).symm.trans (comp_eq_of_mem HSw hb)
          rw [← heqC]; exact htA)
    have hcov_br : compSets.biUnion (fun K => cutEdges H K ∩ innerEdges H S) =
        innerEdges H S ∩ cutEdges H {w} := by
      ext e
      simp only [mem_biUnion, mem_inter]
      constructor
      · rintro ⟨K, hK, heK, heS⟩
        refine ⟨heS, ?_⟩
        have hKsub := (hK_props K hK).2.1
        have heK' := (mem_filter.mp heK).2
        have heS' := (mem_filter.mp heS).2
        by_cases hhK : H.h e ∈ K
        · have htK : H.t e ∉ K := fun hc => heK' (by simp [hhK, hc])
          have hhw : H.h e ≠ w := (mem_erase.mp (hKsub hhK)).1
          have htw : H.t e = w := by
            by_contra htw
            have ht_er : H.t e ∈ S.erase w := mem_erase.mpr ⟨htw, heS'.2⟩
            have hhU : H.t e ∈ compSets.biUnion id := hcov.symm ▸ ht_er
            obtain ⟨K', hK', htK'⟩ := mem_biUnion.mp hhU
            change H.t e ∈ K' at htK'
            have hKne : K ≠ K' := fun h => htK (h ▸ htK')
            have hK'cut : e ∈ cutEdges H K' ∩ innerEdges H S :=
              mem_inter.mpr ⟨by
                have hhnotK' : H.h e ∉ K' := disjoint_left.mp (hdisj hK hK' hKne) hhK
                simp [cutEdges, hhnotK', htK'], heS⟩
            exact disjoint_left.mp (hdisj_br hK hK' hKne) (mem_inter.mpr ⟨heK, heS⟩) hK'cut
          simp [cutEdges, hhw, htw]
        · have htK : H.t e ∈ K := by by_contra hc; exact heK' (by simp [hhK, hc])
          have htw : H.t e ≠ w := (mem_erase.mp (hKsub htK)).1
          have hhw : H.h e = w := by
            by_contra hhw
            have hh_er : H.h e ∈ S.erase w := mem_erase.mpr ⟨hhw, heS'.1⟩
            have hhU : H.h e ∈ compSets.biUnion id := hcov.symm ▸ hh_er
            obtain ⟨K', hK', hhK'⟩ := mem_biUnion.mp hhU
            change H.h e ∈ K' at hhK'
            have hKne : K ≠ K' := fun h => hhK (h ▸ hhK')
            have hK'cut : e ∈ cutEdges H K' ∩ innerEdges H S :=
              mem_inter.mpr ⟨by
                have htnotK' : H.t e ∉ K' := disjoint_left.mp (hdisj hK hK' hKne) htK
                simp [cutEdges, hhK', htnotK'], heS⟩
            exact disjoint_left.mp (hdisj_br hK hK' hKne) (mem_inter.mpr ⟨heK, heS⟩) hK'cut
          simp [cutEdges, hhw, htw]
      · rintro ⟨heS, hew⟩
        have heS' := (mem_filter.mp heS).2
        have hew' := (mem_filter.mp hew).2
        by_cases hhw : H.h e = w
        · have htw : H.t e ≠ w := fun hc => H.loopless e (hc.trans hhw.symm)
          have ht_er : H.t e ∈ S.erase w := mem_erase.mpr ⟨htw, heS'.2⟩
          obtain ⟨K, hK, htK⟩ := mem_biUnion.mp (hcov.symm ▸ ht_er)
          change H.t e ∈ K at htK
          have hhw_notK : H.h e ∉ K := fun hc => (mem_erase.mp ((hK_props K hK).2.1 hc)).1 hhw
          exact ⟨K, hK, by simp [cutEdges, hhw_notK, htK], heS⟩
        · have htw : H.t e = w := by by_contra hc; exact hew' (by simp [hhw, hc])
          have hh_er : H.h e ∈ S.erase w := mem_erase.mpr ⟨hhw, heS'.1⟩
          obtain ⟨K, hK, hhK⟩ := mem_biUnion.mp (hcov.symm ▸ hh_er)
          change H.h e ∈ K at hhK
          have htw_notK : H.t e ∉ K := fun hc => (mem_erase.mp ((hK_props K hK).2.1 hc)).1 htw
          exact ⟨K, hK, by simp [cutEdges, hhK, htw_notK], heS⟩
    calc compSets.card
        = ∑ K ∈ compSets, 1 := by simp
      _ = ∑ K ∈ compSets, (cutEdges H K ∩ innerEdges H S).card :=
          sum_congr rfl fun K hK => (hK_props K hK).2.2.1.symm
      _ = (compSets.biUnion fun K => cutEdges H K ∩ innerEdges H S).card := (card_biUnion hdisj_br).symm
      _ = (innerEdges H S ∩ cutEdges H {w}).card := by rw [hcov_br]
  -- Count `∑ K ∈ compSets, bK = (cutEdges H S).card - (cutEdges H S ∩ cutEdges H {w}).card`:
  have hcross_tot : (∑ K ∈ compSets, (cutEdges H K ∩ cutEdges H S).card) +
      (cutEdges H S ∩ cutEdges H {w}).card = (cutEdges H S).card := by
    have hdisj_cr : (compSets : Set (Finset H.V)).PairwiseDisjoint (fun K => cutEdges H K ∩ cutEdges H S) := by
      intro A hA B hB hne
      simp only [Function.onFun, disjoint_left]
      intro e heA heB
      have hAsub := (hK_props A hA).2.1.trans (erase_subset w S)
      have hBsub := (hK_props B hB).2.1.trans (erase_subset w S)
      have hdjAB := hdisj hA hB hne
      have heS := (mem_filter.mp (mem_inter.mp heA).2).2
      have heA' := (mem_filter.mp (mem_inter.mp heA).1).2
      have heB' := (mem_filter.mp (mem_inter.mp heB).1).2
      by_cases hhS : H.h e ∈ S
      · have htS : H.t e ∉ S := fun hc => heS (by simp [hhS, hc])
        have htnotA : H.t e ∉ A := fun hc => htS (hAsub hc)
        have htnotB : H.t e ∉ B := fun hc => htS (hBsub hc)
        have hhA : H.h e ∈ A := by by_contra hc; exact heA' (by simp [hc, htnotA])
        have hhB : H.h e ∈ B := by by_contra hc; exact heB' (by simp [hc, htnotB])
        exact disjoint_left.mp hdjAB hhA hhB
      · have htS : H.t e ∈ S := by by_contra hc; exact heS (by simp [hhS, hc])
        have hhnotA : H.h e ∉ A := fun hc => hhS (hAsub hc)
        have hhnotB : H.h e ∉ B := fun hc => hhS (hBsub hc)
        have htA : H.t e ∈ A := by by_contra hc; exact heA' (by simp [hhnotA, hc])
        have htB : H.t e ∈ B := by by_contra hc; exact heB' (by simp [hhnotB, hc])
        exact disjoint_left.mp hdjAB htA htB
    rw [← card_biUnion hdisj_cr]
    have hdj_w : Disjoint (compSets.biUnion fun K => cutEdges H K ∩ cutEdges H S)
        (cutEdges H S ∩ cutEdges H {w}) := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨K, hK, he⟩ := mem_biUnion.mp h1
      have hKsub := (hK_props K hK).2.1
      have heK := (mem_filter.mp (mem_inter.mp he).1).2
      have heS := (mem_filter.mp (mem_inter.mp h2).1).2
      have hew := (mem_filter.mp (mem_inter.mp h2).2).2
      by_cases hhw : H.h e = w
      · have htS : H.t e ∉ S := fun hc => heS (by simp [hhw ▸ hwS, hc])
        have hhnotK : H.h e ∉ K := fun hc => (mem_erase.mp (hKsub hc)).1 hhw
        have htnotK : H.t e ∉ K := fun hc => htS (erase_subset w S (hKsub hc))
        exact heK (by simp [hhnotK, htnotK])
      · have htw : H.t e = w := by by_contra hc; exact hew (by simp [hhw, hc])
        have hhS : H.h e ∉ S := fun hc => heS (by simp [hc, htw ▸ hwS])
        have hhnotK : H.h e ∉ K := fun hc => hhS (erase_subset w S (hKsub hc))
        have htnotK : H.t e ∉ K := fun hc => (mem_erase.mp (hKsub hc)).1 htw
        exact heK (by simp [hhnotK, htnotK])
    have hunion_cr : (compSets.biUnion fun K => cutEdges H K ∩ cutEdges H S) ∪
        (cutEdges H S ∩ cutEdges H {w}) = cutEdges H S := by
      ext e
      simp only [mem_union, mem_biUnion, mem_inter]
      constructor
      · rintro (⟨_, _, _, heS⟩ | ⟨heS, _⟩) <;> exact heS
      · intro heS
        have heS' := (mem_filter.mp heS).2
        by_cases hhS : H.h e ∈ S
        · have htS : H.t e ∉ S := fun hc => heS' (by simp [hhS, hc])
          by_cases hhw : H.h e = w
          · right; exact ⟨heS, by
              have htw : H.t e ≠ w := fun hc => htS (hc ▸ hwS)
              simp [cutEdges, hhw, htw]⟩
          · left
            obtain ⟨K, hK, hhK⟩ := mem_biUnion.mp (hcov.symm ▸ mem_erase.mpr ⟨hhw, hhS⟩)
            change H.h e ∈ K at hhK
            have htnotK : H.t e ∉ K := fun hc => htS (erase_subset w S ((hK_props K hK).2.1 hc))
            exact ⟨K, hK, by simp [cutEdges, hhK, htnotK], heS⟩
        · have htS : H.t e ∈ S := by by_contra hc; exact heS' (by simp [hhS, hc])
          by_cases htw : H.t e = w
          · right; exact ⟨heS, by
              have hhw : H.h e ≠ w := fun hc => hhS (hc ▸ hwS)
              simp [cutEdges, hhw, htw]⟩
          · left
            obtain ⟨K, hK, htK⟩ := mem_biUnion.mp (hcov.symm ▸ mem_erase.mpr ⟨htw, htS⟩)
            change H.t e ∈ K at htK
            have hhnotK : H.h e ∉ K := fun hc => hhS (erase_subset w S ((hK_props K hK).2.1 hc))
            exact ⟨K, hK, by simp [cutEdges, hhnotK, htK], heS⟩
    rw [← card_union_of_disjoint hdj_w, hunion_cr]
  have hS_split : η w + ∑ x ∈ S.erase w, η x = ∑ x ∈ S, η x := add_sum_erase S η hwS
  have hcrossZ : (∑ K ∈ compSets, ((cutEdges H K ∩ cutEdges H S).card : ℤ)) +
      ((cutEdges H S ∩ cutEdges H {w}).card : ℤ) = ((cutEdges H S).card : ℤ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hcross_tot
  have hcompZ : (compSets.card : ℤ) = ((innerEdges H S ∩ cutEdges H {w}).card : ℤ) := by
    exact_mod_cast hcomp_card
  omega

/-- **Jafari Lemma 27 (`lem:tight-degree-five`):** In a `(3, 6)`-tight graph, a degree-5 vertex with
prescribed boundary `0` makes the balanced boundary feasible. -/
theorem tight_degree_five (H : MGraph) (hT : Tight H) (v : H.V) (hdeg5 : deg H v = 5)
    (β : H.V → ZMod 3) (hbal : Balanced H β) (hβv : β v = 0) : Feasible H β := by
  classical
  -- `6 ≤ h` because `H` is simple and `deg H v = 5`!
  have hV6 : 6 ≤ Fintype.card H.V := by
    have hinj : Set.InjOn (fun e : H.E => if H.t e = v then H.h e else H.t e) (cutEdges H {v}) := by
      intro e1 he1 e2 he2 hEq
      have h1 := (mem_filter.mp (Finset.mem_coe.mp he1)).2
      have h2 := (mem_filter.mp (Finset.mem_coe.mp he2)).2
      apply hT.1; rw [Sym2.eq_iff]
      by_cases ht1 : H.t e1 = v <;> by_cases ht2 : H.t e2 = v
      · simp only [if_pos ht1, if_pos ht2] at hEq; exact Or.inl ⟨ht1.trans ht2.symm, hEq⟩
      · have hh2 : H.h e2 = v := by by_contra hc; exact h2 (by simp [hc, ht2])
        simp only [if_pos ht1, if_neg ht2] at hEq; exact Or.inr ⟨ht1.trans hh2.symm, hEq⟩
      · have hh1 : H.h e1 = v := by by_contra hc; exact h1 (by simp [hc, ht1])
        simp only [if_neg ht1, if_pos ht2] at hEq; exact Or.inr ⟨hEq, hh1.trans ht2.symm⟩
      · have hh1 : H.h e1 = v := by by_contra hc; exact h1 (by simp [hc, ht1])
        have hh2 : H.h e2 = v := by by_contra hc; exact h2 (by simp [hc, ht2])
        simp only [if_neg ht1, if_neg ht2] at hEq; exact Or.inl ⟨hEq, hh1.trans hh2.symm⟩
    have hsub : (cutEdges H {v}).image (fun e : H.E => if H.t e = v then H.h e else H.t e) ⊆ univ.erase v := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := mem_image.mp hw
      have he' := (mem_filter.mp he).2
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      by_cases ht : H.t e = v
      · simp only [if_pos ht]; exact fun hh => H.loopless e (ht.trans hh.symm)
      · simp only [if_neg ht]; exact ht
    have hle : 5 ≤ (univ.erase v).card := by
      rw [← hdeg5]; unfold deg
      rw [← card_image_of_injOn hinj]
      exact card_le_card hsub
    rw [card_erase_of_mem (mem_univ v), card_univ] at hle
    omega
  have hconn : Connected H := (tight_connected_bridgeless H hT (by omega)).1
  let h : ℕ := Fintype.card H.V
  let m : ℕ := Fintype.card H.E
  have hm_eq : m = 3 * h - 6 := hT.2.2.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hhm2 : (0 : ℝ) < (h : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hV6
    linarith
  have hmR_eq : (m : ℝ) = 3 * ((h : ℝ) - 2) := by
    have : m + 6 = 3 * h := by omega
    have : (m : ℝ) + 6 = 3 * (h : ℝ) := by exact_mod_cast this
    linarith
  let a : ℝ := ((h : ℝ) - 1) / ((h : ℝ) - 2)
  let p0 : H.E → ℝ := fun _ => a / 3
  let Δ : H.E → ℝ := fun e => (if e ∈ cutEdges H {v} then (1 : ℝ) else 0) - 5 / (m : ℝ)
  have hΔ_sum : ∑ e : H.E, Δ e = 0 := by
    unfold Δ
    rw [sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hfilt : (univ.filter fun e : H.E => e ∈ cutEdges H {v}) = cutEdges H {v} := by
      ext e; simp
    rw [hfilt, show (cutEdges H {v}).card = 5 from hdeg5]
    change (5 : ℝ) - (m : ℝ) * (5 / (m : ℝ)) = 0
    field_simp [hm_pos.ne']
    ring
  have hp0_sum : ∑ e : H.E, p0 e = (h : ℝ) - 1 := by
    simp only [p0, a, sum_const, card_univ, nsmul_eq_mul]
    change (m : ℝ) * ((((h : ℝ) - 1) / ((h : ℝ) - 2)) / 3) = (h : ℝ) - 1
    rw [hmR_eq]
    field_simp [hhm2.ne']
  -- Strict inequalities at `p0` for all subsets `2 ≤ |X| < h` and `0 < p0 < 1`, so `p^t` works for `0 < t ≤ t0`!
  have hp0_pos : 0 < a / 3 := div_pos (div_pos (by linarith) hhm2) (by norm_num)
  have hp0_lt1 : a / 3 < 1 := by
    unfold a
    rw [div_lt_one (by norm_num : (0 : ℝ) < 3), div_lt_iff₀ hhm2]
    have : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hV6
    linarith
  have hstrict_sub : ∀ X : Finset H.V, 2 ≤ X.card → X.card < h →
      ∑ e ∈ innerEdges H X, p0 e < (X.card : ℝ) - 1 := by
    intro X hX2 hXlt
    simp only [p0, a, sum_const, nsmul_eq_mul]
    by_cases h2 : X.card = 2
    · have hle1 : (innerEdges H X).card ≤ 1 := by
        have := simple_innerEdges_le_choose H hT.1 X; rw [h2] at this; omega
      have hle1R : ((innerEdges H X).card : ℝ) ≤ 1 := by exact_mod_cast hle1
      rw [h2]; norm_num
      have : ((innerEdges H X).card : ℝ) * ((((h : ℝ) - 1) / ((h : ℝ) - 2)) / 3) ≤
          1 * ((((h : ℝ) - 1) / ((h : ℝ) - 2)) / 3) :=
        mul_le_mul_of_nonneg_right hle1R (le_of_lt hp0_pos)
      linarith
    · have hsp : (innerEdges H X).card ≤ 3 * X.card - 6 := hT.2.2.2 X (by omega)
      have hspR : ((innerEdges H X).card : ℝ) ≤ 3 * ((X.card : ℝ) - 2) := by
        have : (innerEdges H X).card + 6 ≤ 3 * X.card := by omega
        have : ((innerEdges H X).card : ℝ) + 6 ≤ 3 * (X.card : ℝ) := by exact_mod_cast this
        linarith
      have hXltR : (X.card : ℝ) < (h : ℝ) := by exact_mod_cast hXlt
      have hstep1 : ((innerEdges H X).card : ℝ) * ((((h : ℝ) - 1) / ((h : ℝ) - 2)) / 3) ≤
          3 * ((X.card : ℝ) - 2) * ((((h : ℝ) - 1) / ((h : ℝ) - 2)) / 3) :=
        mul_le_mul_of_nonneg_right hspR (le_of_lt hp0_pos)
      have hstep2 : 3 * ((X.card : ℝ) - 2) * ((((h : ℝ) - 1) / ((h : ℝ) - 2)) / 3) < (X.card : ℝ) - 1 := by
        rw [show 3 * ((X.card : ℝ) - 2) * ((((h : ℝ) - 1) / ((h : ℝ) - 2)) / 3) =
            (((X.card : ℝ) - 2) * ((h : ℝ) - 1)) / ((h : ℝ) - 2) by ring]
        rw [div_lt_iff₀ hhm2]
        nlinarith
      linarith
  -- Choose a single explicit `t0 > 0` working for all `0 < t ≤ t0`!
  have hΔ_bd : ∀ e : H.E, |Δ e| ≤ 2 := by
    intro e
    unfold Δ
    have h5m : 0 ≤ 5 / (m : ℝ) ∧ 5 / (m : ℝ) ≤ 1 := by
      refine ⟨div_nonneg (by norm_num) (le_of_lt hm_pos), (div_le_one hm_pos).mpr ?_⟩
      have : 5 ≤ m := by omega
      exact_mod_cast this
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  -- Minimum slack across all subsets `2 ≤ |X| < h` (finitely many!):
  let midSets : Finset (Finset H.V) := univ.filter fun X => 2 ≤ X.card ∧ X.card < h
  have hex_t0 : ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t ≤ t0 →
      (∀ e : H.E, 0 < p0 e + t * Δ e) ∧ (∀ e : H.E, p0 e + t * Δ e < 1) ∧
      (∀ X : Finset H.V, X.Nonempty → ∑ e ∈ innerEdges H X, (p0 e + t * Δ e) ≤ (X.card : ℝ) - 1) := by
    -- Positive slack `δ > 0` below all strict gaps:
    have hslack : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a / 3 ∧ δ ≤ 1 - a / 3 ∧
        ∀ X ∈ midSets, δ ≤ ((X.card : ℝ) - 1) - ∑ e ∈ innerEdges H X, p0 e := by
      by_cases hne : midSets.Nonempty
      · obtain ⟨X0, hX0, hX0min⟩ := exists_min_image midSets
          (fun X => ((X.card : ℝ) - 1) - ∑ e ∈ innerEdges H X, p0 e) hne
        have hgap : 0 < ((X0.card : ℝ) - 1) - ∑ e ∈ innerEdges H X0, p0 e :=
          sub_pos.mpr (hstrict_sub X0 (mem_filter.mp hX0).2.1 (mem_filter.mp hX0).2.2)
        refine ⟨min (min (a / 3) (1 - a / 3)) (((X0.card : ℝ) - 1) - ∑ e ∈ innerEdges H X0, p0 e),
          lt_min (lt_min hp0_pos (sub_pos.mpr hp0_lt1)) hgap,
          le_trans (min_le_left _ _) (min_le_left _ _),
          le_trans (min_le_left _ _) (min_le_right _ _),
          fun X hX => le_trans (min_le_right _ _) (hX0min X hX)⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨min (a / 3) (1 - a / 3), lt_min hp0_pos (sub_pos.mpr hp0_lt1),
          min_le_left _ _, min_le_right _ _, fun X hX => by rw [hne] at hX; exact (notMem_empty _ hX).elim⟩
    obtain ⟨δ, hδ0, hδ1, hδ2, hδX⟩ := hslack
    refine ⟨δ / (4 * (m : ℝ)), div_pos hδ0 (by linarith), fun t ht0 htt0 => ?_⟩
    have ht_le : t * 2 * (m : ℝ) ≤ δ / 2 := by
      have : t ≤ δ / (4 * (m : ℝ)) := htt0
      have hmul := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 * (m : ℝ) by linarith)
      have hEq : δ / (4 * (m : ℝ)) * (2 * (m : ℝ)) = δ / 2 := by field_simp [hm_pos.ne']; ring
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    refine ⟨fun e => ?_, fun e => ?_, fun X hXne => ?_⟩
    · have : |t * Δ e| ≤ δ / 2 := by
        rw [abs_mul, abs_of_pos ht0]
        have h1 : t * |Δ e| ≤ t * 2 := mul_le_mul_of_nonneg_left (hΔ_bd e) (le_of_lt ht0)
        nlinarith
      unfold p0
      linarith [(abs_le.mp this).1]
    · have : |t * Δ e| ≤ δ / 2 := by
        rw [abs_mul, abs_of_pos ht0]
        have h1 : t * |Δ e| ≤ t * 2 := mul_le_mul_of_nonneg_left (hΔ_bd e) (le_of_lt ht0)
        nlinarith
      unfold p0
      linarith [(abs_le.mp this).2]
    · by_cases hX1 : X.card = 1
      · have h0 : innerEdges H X = ∅ := by
          ext e; simp only [innerEdges, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          exact H.loopless e (Finset.card_le_one_iff.mp (le_of_eq hX1) h2 h1)
        rw [h0, sum_empty, hX1]; norm_num
      · by_cases hXU : X = univ
        · subst hXU
          have hall : innerEdges H univ = univ := by ext e; simp [innerEdges]
          rw [hall, sum_add_distrib, ← mul_sum, hp0_sum, hΔ_sum, mul_zero, add_zero, card_univ]
        · have hXlt : X.card < h := by
            have := card_lt_card (ssubset_univ_iff.mpr hXU)
            rw [card_univ] at this; exact this
          have hX2 : 2 ≤ X.card := by have := card_pos.mpr hXne; omega
          have hXmid : X ∈ midSets := mem_filter.mpr ⟨mem_univ _, hX2, hXlt⟩
          rw [sum_add_distrib]
          have hpert : ∑ e ∈ innerEdges H X, t * Δ e ≤ δ / 2 := by
            calc ∑ e ∈ innerEdges H X, t * Δ e
                ≤ ∑ _e ∈ innerEdges H X, t * 2 := sum_le_sum fun e _ => by
                    have := (abs_le.mp (hΔ_bd e)).2; nlinarith
              _ = ((innerEdges H X).card : ℝ) * (t * 2) := by simp
              _ ≤ (m : ℝ) * (t * 2) := mul_le_mul_of_nonneg_right
                    (by
                      have hle : (innerEdges H X).card ≤ Fintype.card H.E := by
                        rw [← card_univ]; exact card_le_univ _
                      exact_mod_cast hle)
                    (by linarith)
              _ ≤ δ / 2 := by linarith
          linarith [hδX X hXmid]
  obtain ⟨t0, ht0_pos, ht0_ok⟩ := hex_t0
  -- Assume `¬ Feasible H β` and get a sequence `(u_n, η_n, S_n)` for `t_n = t0 / (n + 1)`!
  by_contra hinfeas
  have hseq : ∀ n : ℕ, ∃ (u : H.E → ℝ) (η : H.V → ℤ) (S : Finset H.V),
      (∀ e, |u e| ≤ 3 * (p0 e + (t0 / ((n : ℝ) + 1)) * Δ e)) ∧
      (∀ w, (η w : ℝ) = divg H u w) ∧
      (∀ w, (η w : ZMod 3) = β w) ∧
      (∀ w, (η w - (deg H w : ℤ)) % 2 = 0) ∧
      IsBond H S ∧ ((cutEdges H S).card : ℤ) + 2 ≤ ∑ w ∈ S, η w := by
    intro n
    let tn : ℝ := t0 / ((n : ℝ) + 1)
    have htn0 : 0 < tn := div_pos ht0_pos (by positivity)
    have htn1 : tn ≤ t0 := div_le_self (le_of_lt ht0_pos) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨hp_pos, hp_lt, hp_sub⟩ := ht0_ok tn htn0 htn1
    have hp_sum : ∑ e : H.E, (p0 e + tn * Δ e) = (Fintype.card H.V : ℝ) - 1 := by
      rw [sum_add_distrib, ← mul_sum, hp0_sum, hΔ_sum, mul_zero, add_zero]
    obtain ⟨u, η, hu, hη_div, hη_mod, hη_par⟩ :=
      coordinate_cover H (by omega) hconn (fun e => p0 e + tn * Δ e) hp_pos hp_lt hp_sum hp_sub β hbal
    have hη_sum : ∑ w : H.V, η w = 0 := by
      have hR : ((∑ w : H.V, η w : ℤ) : ℝ) = 0 := by
        rw [Int.cast_sum]; simp_rw [hη_div]; exact divg_sum_univ H u
      exact_mod_cast hR
    have hnot_all : ¬ ∀ S : Finset H.V, IsBond H S → |∑ w ∈ S, η w| ≤ (cutEdges H S).card := by
      intro hall
      obtain ⟨o, ho⟩ := hakimi H hconn η hη_sum hη_par hall
      exact hinfeas ⟨o, fun w => by unfold bdy3; rw [ho w, hη_mod w]⟩
    push Not at hnot_all
    obtain ⟨S0, hS0bond, hS0viol⟩ := hnot_all
    have hpar_cut : ∀ T : Finset H.V, (∑ w ∈ T, η w - ((cutEdges H T).card : ℤ)) % 2 = 0 := by
      intro T
      have hd := sum_deg_eq_two_inner_add_cut H T
      have hdZ : (∑ w ∈ T, (deg H w : ℤ)) = 2 * ((innerEdges H T).card : ℤ) + ((cutEdges H T).card : ℤ) := by
        exact_mod_cast hd
      have h2dvd : (2 : ℤ) ∣ ∑ w ∈ T, (η w - (deg H w : ℤ)) :=
        dvd_sum fun w _ => Int.dvd_of_emod_eq_zero (hη_par w)
      rw [sum_sub_distrib, hdZ] at h2dvd
      obtain ⟨k, hk⟩ := h2dvd
      omega
    rcases le_total 0 (∑ w ∈ S0, η w) with hnn | hnp
    · rw [abs_of_nonneg hnn] at hS0viol
      have hp := hpar_cut S0
      exact ⟨u, η, S0, hu, hη_div, hη_mod, hη_par, hS0bond, by omega⟩
    · rw [abs_of_nonpos hnp] at hS0viol
      have hSc_bond : IsBond H S0ᶜ := by
        obtain ⟨h1, h2, h3, h4⟩ := hS0bond
        have hScne : S0ᶜ.Nonempty := by
          by_contra hc; rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hc; exact h2 hc
        have hScneU : S0ᶜ ≠ univ := by
          intro hc; obtain ⟨x, hx⟩ := h1; exact (mem_compl.mp (hc ▸ mem_univ x)) hx
        refine ⟨hScne, hScneU, h4, ?_⟩
        simpa [compl_compl] using h3
      have hSc_sum : ∑ w ∈ S0ᶜ, η w = - ∑ w ∈ S0, η w := by
        have := sum_add_sum_compl S0 η; linarith
      have hp := hpar_cut S0ᶜ
      rw [cutEdges_compl] at hp
      exact ⟨u, η, S0ᶜ, hu, hη_div, hη_mod, hη_par, hSc_bond, by rw [cutEdges_compl]; omega⟩
  choose un ηn Sn hun hηn_div hηn_mod hηn_par hSn_bond hSn_viol using hseq
  -- Bound `|un n e| ≤ 3` and `|ηn n w| ≤ 3 * m`, so `(Sn n, ηn n)` takes finitely many values!
  have hun_bd3 : ∀ n e, |un n e| ≤ 3 := by
    intro n e
    have htn0 : 0 < t0 / ((n : ℝ) + 1) := div_pos ht0_pos (by positivity)
    have htn1 : t0 / ((n : ℝ) + 1) ≤ t0 := div_le_self (le_of_lt ht0_pos) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlt := (ht0_ok _ htn0 htn1).2.1 e
    linarith [hun n e]
  have hηn_bd : ∀ n w, ηn n w ∈ Set.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ)) := by
    intro n w
    have hR : |(ηn n w : ℝ)| ≤ 3 * (m : ℝ) := by
      rw [hηn_div n w]
      unfold divg
      calc |∑ e : H.E, ((if H.h e = w then un n e else 0) - (if H.t e = w then un n e else 0))|
          ≤ ∑ e : H.E, |(if H.h e = w then un n e else 0) - (if H.t e = w then un n e else 0)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : H.E, (3 : ℝ) := sum_le_sum fun e _ => by
            by_cases hh : H.h e = w <;> by_cases ht : H.t e = w
            · exact (H.loopless e (ht.trans hh.symm)).elim
            · simpa [hh, ht] using hun_bd3 n e
            · simpa [hh, ht] using hun_bd3 n e
            · simp [hh, ht]
        _ = 3 * (m : ℝ) := by simp [m, mul_comm]
    have hZ : |ηn n w| ≤ 3 * (m : ℤ) := by exact_mod_cast hR
    exact abs_le.mp hZ
  let tag (n : ℕ) : Finset H.V × (H.V → Set.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ))) :=
    (Sn n, fun w => ⟨ηn n w, hηn_bd n w⟩)
  obtain ⟨⟨S, ηbox⟩, hinf_fib⟩ := Finite.exists_infinite_fiber tag
  let eφ := hinf_fib.natEmbedding
  let φ : ℕ → ℕ := fun k => (eφ k).1
  have hφ_inj : Function.Injective φ := fun a b hab => eφ.injective (Subtype.ext hab)
  have hφ_atTop : Tendsto φ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    have hfin : (φ ⁻¹' Set.Iio N).Finite := (Set.finite_Iio N).preimage hφ_inj.injOn
    obtain ⟨K, hK⟩ := hfin.bddAbove
    refine ⟨K + 1, fun k hk => ?_⟩
    by_contra hlt
    have hkmem : k ∈ φ ⁻¹' Set.Iio N := not_le.mp hlt
    have : k ≤ K := hK hkmem
    omega
  have hφ_tend : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_atTop
  have htag (k : ℕ) : tag (φ k) = (S, ηbox) := Set.mem_singleton_iff.mp (eφ k).2
  have hφ_S : ∀ k, Sn (φ k) = S := fun k => congrArg Prod.fst (htag k)
  let η : H.V → ℤ := fun w => (ηbox w).1
  have hφ_η : ∀ k w, ηn (φ k) w = η w := fun k w =>
    congrArg Subtype.val (congrFun (congrArg Prod.snd (htag k)) w)
  -- Compactness of `[-3, 3]^E` gives a convergent subsequence `un (φ (ψ k)) → u`!
  let box : Set (H.E → ℝ) := Set.pi Set.univ fun _ : H.E => Set.Icc (-3 : ℝ) 3
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem_box : ∀ k, un (φ k) ∈ box := fun k e _ => abs_le.mp (hun_bd3 (φ k) e)
  obtain ⟨u, _, ψ, hψ_mono, hu_tend⟩ := hbox_comp.tendsto_subseq hmem_box
  have hψ_tend : Tendsto (fun k => ((φ (ψ k) : ℕ) : ℝ)) atTop atTop :=
    hφ_tend.comp hψ_mono.tendsto_atTop
  have ht_zero : Tendsto (fun k => t0 / (((φ (ψ k) : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hψ_tend.atTop_add tendsto_const_nhds)
  -- Pass to the limit: `|u e| ≤ a` and `divg H u w = η w`!
  have hu_lim : ∀ e : H.E, |u e| ≤ a := by
    intro e
    have h1 : Tendsto (fun k => |un (φ (ψ k)) e|) atTop (𝓝 |u e|) :=
      continuous_abs.continuousAt.tendsto.comp ((continuous_apply e).continuousAt.tendsto.comp hu_tend)
    have h2 : Tendsto (fun k => 3 * (p0 e + (t0 / (((φ (ψ k) : ℕ) : ℝ) + 1)) * Δ e)) atTop (𝓝 a) := by
      have ha3 : 3 * (p0 e + 0 * Δ e) = a := by unfold p0; ring
      rw [← ha3]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.add (ht_zero.mul tendsto_const_nhds))
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => hun (φ (ψ k)) e)
  have hη_lim : ∀ w : H.V, (η w : ℝ) = divg H u w := by
    intro w
    have hdiv_cont : Continuous (fun f : H.E → ℝ => divg H f w) := by
      unfold divg
      refine continuous_finsetSum univ fun e _ => Continuous.sub ?_ ?_
      · by_cases hh : H.h e = w
        · simp only [if_pos hh]; exact continuous_apply e
        · simp only [if_neg hh]; exact continuous_const
      · by_cases ht : H.t e = w
        · simp only [if_pos ht]; exact continuous_apply e
        · simp only [if_neg ht]; exact continuous_const
    have h1 : Tendsto (fun k => divg H (un (φ (ψ k))) w) atTop (𝓝 (divg H u w)) :=
      hdiv_cont.continuousAt.tendsto.comp hu_tend
    have hconst : ∀ k, divg H (un (φ (ψ k))) w = (η w : ℝ) := fun k => by
      rw [← hηn_div (φ (ψ k)) w, hφ_η (ψ k) w]
    simp_rw [hconst] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hSbond : IsBond H S := by rw [← hφ_S 0]; exact hSn_bond (φ 0)
  have hSviol : ((cutEdges H S).card : ℤ) + 2 ≤ ∑ w ∈ S, η w := by
    have h0 := hSn_viol (φ 0)
    rw [hφ_S 0] at h0
    simpa only [hφ_η 0] using h0
  have hη_mod : ∀ w, (η w : ZMod 3) = β w := fun w => by rw [← hφ_η 0 w]; exact hηn_mod (φ 0) w
  have hη_par : ∀ w, (η w - (deg H w : ℤ)) % 2 = 0 := fun w => by rw [← hφ_η 0 w]; exact hηn_par (φ 0) w
  -- Apply `tree_bond_formula` to `(u, η, S)` (and `(-u, -η, Sᶜ)` if `v ∈ Sᶜ`)!
  obtain ⟨hc_eq, hformS⟩ := tree_bond_formula H hT hV6 u η hu_lim hη_lim hη_par S hSbond hSviol
  have hdCv_le3 : (cutEdges H S ∩ cutEdges H {v}).card ≤ 3 := by
    have hpart_v : ∀ T : Finset H.V, v ∈ T →
        (cutEdges H T ∩ cutEdges H {v}).card + (innerEdges H T ∩ cutEdges H {v}).card = 5 := by
      intro T hvT
      have hd : Disjoint (cutEdges H T ∩ cutEdges H {v}) (innerEdges H T ∩ cutEdges H {v}) := by
        rw [disjoint_left]; intro e h1 h2
        have ha := (mem_filter.mp (mem_inter.mp h1).1).2
        have hb := (mem_filter.mp (mem_inter.mp h2).1).2
        simp [hb.1, hb.2] at ha
      have hu : (cutEdges H T ∩ cutEdges H {v}) ∪ (innerEdges H T ∩ cutEdges H {v}) = cutEdges H {v} := by
        ext e; simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro he
          have he' := (mem_filter.mp he).2
          by_cases hh : H.h e = v
          · by_cases htT : H.t e ∈ T
            · right; exact ⟨mem_filter.mpr ⟨mem_univ _, hh ▸ hvT, htT⟩, he⟩
            · left; exact ⟨by simp [cutEdges, hh ▸ hvT, htT], he⟩
          · have ht : H.t e = v := by by_contra hc; exact he' (by simp [hh, hc])
            by_cases hhT : H.h e ∈ T
            · right; exact ⟨mem_filter.mpr ⟨mem_univ _, hhT, ht ▸ hvT⟩, he⟩
            · left; exact ⟨by simp [cutEdges, hhT, ht ▸ hvT], he⟩
      rw [← card_union_of_disjoint hd, hu]; exact hdeg5
    by_cases hvS : v ∈ S
    · have hfv := hformS v hvS
      have hpv := hpart_v S hvS
      have hmod0 : (η v : ZMod 3) = 0 := by rw [hη_mod v, hβv]
      have hdvd3 : (3 : ℤ) ∣ η v := (ZMod.intCast_zmod_eq_zero_iff_dvd (η v) 3).mp hmod0
      obtain ⟨k, hk⟩ := hdvd3
      omega
    · have hvSc : v ∈ Sᶜ := mem_compl.mpr hvS
      have hSc_bond : IsBond H Sᶜ := by
        obtain ⟨h1, h2, h3, h4⟩ := hSbond
        have hScne : Sᶜ.Nonempty := ⟨v, hvSc⟩
        have hScneU : Sᶜ ≠ univ := by
          intro hc; obtain ⟨x, hx⟩ := h1; exact (mem_compl.mp (hc ▸ mem_univ x)) hx
        refine ⟨hScne, hScneU, h4, ?_⟩
        simpa [compl_compl] using h3
      have hneg_div : ∀ w, ((- η w : ℤ) : ℝ) = divg H (-u) w := by
        intro w; rw [Int.cast_neg, hη_lim w]; unfold divg
        rw [← sum_neg_distrib]; refine sum_congr rfl fun e _ => by simp only [Pi.neg_apply]; split_ifs <;> ring
      have hneg_par : ∀ w, (- η w - (deg H w : ℤ)) % 2 = 0 := fun w => by
        have := hη_par w; omega
      have hneg_sum : ∑ w ∈ Sᶜ, (- η w) = ∑ w ∈ S, η w := by
        have htot : ∑ w : H.V, η w = 0 := by
          have hR : ((∑ w : H.V, η w : ℤ) : ℝ) = 0 := by
            rw [Int.cast_sum]; simp_rw [hη_lim]; exact divg_sum_univ H u
          exact_mod_cast hR
        rw [sum_neg_distrib]
        have := sum_add_sum_compl S η
        omega
      have hSc_viol : ((cutEdges H Sᶜ).card : ℤ) + 2 ≤ ∑ w ∈ Sᶜ, (- η w) := by
        rw [cutEdges_compl, hneg_sum]; exact hSviol
      obtain ⟨_, hformSc⟩ := tree_bond_formula H hT hV6 (-u) (-η)
        (fun e => by simpa using hu_lim e) hneg_div hneg_par Sᶜ hSc_bond hSc_viol
      have hfv := hformSc v hvSc
      rw [cutEdges_compl] at hfv
      have hpv := hpart_v Sᶜ hvSc
      rw [cutEdges_compl] at hpv
      have hmod0 : (η v : ZMod 3) = 0 := by rw [hη_mod v, hβv]
      have hdvd3 : (3 : ℤ) ∣ η v := (ZMod.intCast_zmod_eq_zero_iff_dvd (η v) 3).mp hmod0
      obtain ⟨k, hk⟩ := hdvd3
      change - η v = _ at hfv
      omega
  -- Compute `∑ e ∈ cutEdges H S, Δ e ≤ - 1 / 3 < 0` and contradict `k = 0` (`t > 0`)!
  have hΔC_neg : ∑ e ∈ cutEdges H S, Δ e < 0 := by
    unfold Δ
    rw [sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hfilt : (cutEdges H S).filter (fun e => e ∈ cutEdges H {v}) = cutEdges H S ∩ cutEdges H {v} := by
      ext e; simp
    rw [hfilt]
    have hd3 : ((cutEdges H S ∩ cutEdges H {v}).card : ℝ) ≤ 3 := by exact_mod_cast hdCv_le3
    have hcR : ((cutEdges H S).card : ℝ) = 2 * ((h : ℝ) - 2) := by
      have : (cutEdges H S).card + 4 = 2 * h := by omega
      have : ((cutEdges H S).card : ℝ) + 4 = 2 * (h : ℝ) := by exact_mod_cast this
      linarith
    rw [hcR, hmR_eq]
    have h10 : 2 * ((h : ℝ) - 2) * (5 / (3 * ((h : ℝ) - 2))) = 10 / 3 := by
      field_simp [hhm2.ne']; ring
    linarith
  -- Now evaluate at `n0 = φ 0` (`t = t0 / (n0 + 1) > 0`)!
  let n0 : ℕ := φ 0
  let t : ℝ := t0 / ((n0 : ℝ) + 1)
  have ht_pos : 0 < t := div_pos ht0_pos (by positivity)
  have hupper : ((∑ w ∈ S, η w : ℤ) : ℝ) ≤ ∑ e ∈ cutEdges H S, 3 * (p0 e + t * Δ e) := by
    have h1 : ((∑ w ∈ S, η w : ℤ) : ℝ) =
        ∑ e ∈ cutEdges H S, ((if H.h e ∈ S then un n0 e else 0) - (if H.t e ∈ S then un n0 e else 0)) := by
      rw [Int.cast_sum]
      have hη0 : ∀ w, (η w : ℝ) = divg H (un n0) w := fun w => by
        dsimp only [n0]; rw [← hφ_η 0 w]; exact hηn_div (φ 0) w
      simp_rw [hη0]
      exact cut_balance_cutEdges H (un n0) S
    rw [h1]
    refine sum_le_sum fun e he => ?_
    have he' := (mem_filter.mp he).2
    have hbd := hun n0 e
    by_cases hh : H.h e ∈ S
    · have ht' : H.t e ∉ S := fun hc => he' (by simp [hh, hc])
      simp only [if_pos hh, if_neg ht', sub_zero]
      exact (abs_le.mp hbd).2
    · have ht' : H.t e ∈ S := by by_contra hc; exact he' (by simp [hh, hc])
      simp only [if_neg hh, if_pos ht', zero_sub]
      linarith [(abs_le.mp hbd).1]
  have hrhs : ∑ e ∈ cutEdges H S, 3 * (p0 e + t * Δ e) =
      ((cutEdges H S).card : ℝ) + 2 + 3 * t * ∑ e ∈ cutEdges H S, Δ e := by
    have hsplit : ∑ e ∈ cutEdges H S, 3 * (p0 e + t * Δ e) =
        (∑ _e ∈ cutEdges H S, a) + 3 * t * ∑ e ∈ cutEdges H S, Δ e := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => by unfold p0; ring
    rw [hsplit, sum_const, nsmul_eq_mul]
    have haC : ((cutEdges H S).card : ℝ) * a = ((cutEdges H S).card : ℝ) + 2 := by
      have hcR : ((cutEdges H S).card : ℝ) = 2 * ((h : ℝ) - 2) := by
        have : (cutEdges H S).card + 4 = 2 * h := by omega
        have : ((cutEdges H S).card : ℝ) + 4 = 2 * (h : ℝ) := by exact_mod_cast this
        linarith
      rw [hcR]; unfold a; field_simp [hhm2.ne']; ring
    linarith
  have hviolR : ((cutEdges H S).card : ℝ) + 2 ≤ ((∑ w ∈ S, η w : ℤ) : ℝ) := by exact_mod_cast hSviol
  nlinarith

/-- Other endpoint of an edge incident to `u`. -/
def otherEnd (G : MGraph) (u : G.V) (e : G.E) : G.V :=
  if G.t e = u then G.h e else G.t e

lemma otherEnd_ne (G : MGraph) (u : G.V) {e : G.E} (he : e ∈ cutEdges G {u}) :
    otherEnd G u e ≠ u := by
  have he' := (mem_filter.mp he).2
  unfold otherEnd
  by_cases ht : G.t e = u
  · simp only [if_pos ht]; exact fun hh => G.loopless e (ht.trans hh.symm)
  · simp only [if_neg ht]; exact ht

lemma otherEnd_injOn (G : MGraph) (hsimp : Simple G) (u : G.V) :
    Set.InjOn (otherEnd G u) (cutEdges G {u}) := by
  intro e1 he1 e2 he2 hEq
  have h1 := (mem_filter.mp (Finset.mem_coe.mp he1)).2
  have h2 := (mem_filter.mp (Finset.mem_coe.mp he2)).2
  apply hsimp; rw [Sym2.eq_iff]
  unfold otherEnd at hEq
  by_cases ht1 : G.t e1 = u <;> by_cases ht2 : G.t e2 = u
  · simp only [if_pos ht1, if_pos ht2] at hEq; exact Or.inl ⟨ht1.trans ht2.symm, hEq⟩
  · have hh2 : G.h e2 = u := by by_contra hc; exact h2 (by simp [hc, ht2])
    simp only [if_pos ht1, if_neg ht2] at hEq; exact Or.inr ⟨ht1.trans hh2.symm, hEq⟩
  · have hh1 : G.h e1 = u := by by_contra hc; exact h1 (by simp [hc, ht1])
    simp only [if_neg ht1, if_pos ht2] at hEq; exact Or.inr ⟨hEq, hh1.trans ht2.symm⟩
  · have hh1 : G.h e1 = u := by by_contra hc; exact h1 (by simp [hc, ht1])
    have hh2 : G.h e2 = u := by by_contra hc; exact h2 (by simp [hc, ht2])
    simp only [if_neg ht1, if_neg ht2] at hEq; exact Or.inl ⟨hEq, hh1.trans hh2.symm⟩

/-- Vertex-splitting multigraph: delete `u` and replace `l` disjoint pairs of incident edges by `l` new edges. -/
abbrev splitGraph (G : MGraph) (hsimp : Simple G) (u : G.V) {l : ℕ}
    (pairs : Fin l → G.E × G.E)
    (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u})
    (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2) : MGraph where
  V := {w : G.V // w ≠ u}
  E := {e : G.E // G.t e ≠ u ∧ G.h e ≠ u} ⊕ Fin l
  t e := match e with
    | Sum.inl e => ⟨G.t e.1, e.2.1⟩
    | Sum.inr k => ⟨otherEnd G u (pairs k).1, otherEnd_ne G u (hp_inc k).1⟩
  h e := match e with
    | Sum.inl e => ⟨G.h e.1, e.2.2⟩
    | Sum.inr k => ⟨otherEnd G u (pairs k).2, otherEnd_ne G u (hp_inc k).2⟩
  loopless e := by
    cases e with
    | inl e => intro h; exact G.loopless e.1 (congrArg Subtype.val h)
    | inr k =>
      intro h
      have hEq : otherEnd G u (pairs k).1 = otherEnd G u (pairs k).2 := congrArg Subtype.val h
      exact hp_ne k (otherEnd_injOn G hsimp u (hp_inc k).1 (hp_inc k).2 hEq)

lemma splitGraph_potential (G : MGraph) (hsimp : Simple G) (u : G.V) {l : ℕ}
    (pairs : Fin l → G.E × G.E)
    (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u})
    (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2) :
    potential (splitGraph G hsimp u pairs hp_inc hp_ne) =
      potential G - 3 + (deg G u : ℤ) - (l : ℤ) := by
  have hV : Fintype.card {w : G.V // w ≠ u} = Fintype.card G.V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hVpos : 1 ≤ Fintype.card G.V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hEpart : Fintype.card {e : G.E // G.t e ≠ u ∧ G.h e ≠ u} + deg G u = Fintype.card G.E := by
    rw [Fintype.card_subtype]
    unfold deg
    have hd : Disjoint (univ.filter fun e : G.E => G.t e ≠ u ∧ G.h e ≠ u) (cutEdges G {u}) := by
      rw [disjoint_left]; intro e h1 h2
      have ha := (mem_filter.mp h1).2
      have hb := (mem_filter.mp h2).2
      simp [ha.1, ha.2] at hb
    have hu : (univ.filter fun e : G.E => G.t e ≠ u ∧ G.h e ≠ u) ∪ cutEdges G {u} = univ := by
      ext e
      simp only [mem_union, cutEdges, mem_filter, mem_univ, true_and, mem_singleton, iff_true]
      by_cases ht : G.t e = u <;> by_cases hh : G.h e = u
      · exact (G.loopless e (ht.trans hh.symm)).elim
      · right; simp [ht, hh]
      · right; simp [ht, hh]
      · left; exact ⟨ht, hh⟩
    rw [← card_union_of_disjoint hd, hu, card_univ]
  have hE : Fintype.card (splitGraph G hsimp u pairs hp_inc hp_ne).E =
      Fintype.card {e : G.E // G.t e ≠ u ∧ G.h e ≠ u} + l := by
    change Fintype.card ({e : G.E // G.t e ≠ u ∧ G.h e ≠ u} ⊕ Fin l) = _
    rw [Fintype.card_sum, Fintype.card_fin]
  unfold potential
  change 3 * (Fintype.card {w : G.V // w ≠ u} : ℤ) -
      (Fintype.card (splitGraph G hsimp u pairs hp_inc hp_ne).E : ℤ) = _
  omega

lemma splitGraph_saving (G : MGraph) (hsimp : Simple G)
    (hsparse : ∀ Y : Finset G.V, 3 ≤ Y.card → (innerEdges G Y).card ≤ 3 * Y.card - 6)
    (u : G.V) {l : ℕ} (pairs : Fin l → G.E × G.E)
    (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u})
    (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2)
    (hp_disj : ∀ k1 k2, k1 ≠ k2 →
      (pairs k1).1 ≠ (pairs k2).1 ∧ (pairs k1).1 ≠ (pairs k2).2 ∧
      (pairs k1).2 ≠ (pairs k2).1 ∧ (pairs k1).2 ≠ (pairs k2).2)
    (X : Finset {w : G.V // w ≠ u}) :
    (X.card = 2 → 1 ≤ saving (splitGraph G hsimp u pairs hp_inc hp_ne) X) ∧
    (3 ≤ X.card → 2 ≤ saving (splitGraph G hsimp u pairs hp_inc hp_ne) X) := by
  classical
  let G' := splitGraph G hsimp u pairs hp_inc hp_ne
  let X0 : Finset G.V := X.map ⟨Subtype.val, Subtype.val_injective⟩
  have hX0card : X0.card = X.card := card_map _
  have hu_notX0 : u ∉ X0 := by
    intro h; obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2 hw
  -- Count old edges (`Sum.inl`) and new edges (`Sum.inr`) inside `innerEdges G' X`!
  let newInX : Finset (Fin l) :=
    univ.filter fun k => otherEnd G u (pairs k).1 ∈ X0 ∧ otherEnd G u (pairs k).2 ∈ X0
  have hinner_eq : (innerEdges G' X).card = (innerEdges G X0).card + newInX.card := by
    have hsplit : (innerEdges G' X).card =
        ((innerEdges G' X).filter fun e => e.isLeft).card +
        ((innerEdges G' X).filter fun e => !e.isLeft).card := by
      have hd : Disjoint ((innerEdges G' X).filter fun e => e.isLeft)
          ((innerEdges G' X).filter fun e => !e.isLeft) := by
        rw [disjoint_left]; intro e h1 h2
        have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2
        simp [a] at b
      have hu : ((innerEdges G' X).filter fun e => e.isLeft) ∪
          ((innerEdges G' X).filter fun e => !e.isLeft) = innerEdges G' X := by
        ext e; simp only [mem_union, mem_filter]; cases e.isLeft <;> simp
      rw [← card_union_of_disjoint hd, hu]
    rw [hsplit]
    congr 1
    · refine card_nbij (fun e : G'.E => match e with | Sum.inl e => e.1 | Sum.inr k => (pairs k).1) ?_ ?_ ?_
      · intro e he
        obtain ⟨heI, hL⟩ := mem_filter.mp he
        cases e with
        | inr k => simp at hL
        | inl e =>
          have h2 := (mem_filter.mp heI).2
          simp only [Finset.mem_coe, innerEdges, mem_filter, mem_univ, true_and]
          exact ⟨Finset.mem_map.mpr ⟨⟨G.h e.1, e.2.2⟩, h2.1, rfl⟩, Finset.mem_map.mpr ⟨⟨G.t e.1, e.2.1⟩, h2.2, rfl⟩⟩
      · intro e1 he1 e2 he2 heq
        have hL1 := (mem_filter.mp (Finset.mem_coe.mp he1)).2
        have hL2 := (mem_filter.mp (Finset.mem_coe.mp he2)).2
        cases e1 with
        | inr _ => simp at hL1
        | inl e1 =>
          cases e2 with
          | inr _ => simp at hL2
          | inl e2 => exact congrArg Sum.inl (Subtype.ext heq)
      · intro e he
        have h2 := (mem_filter.mp (Finset.mem_coe.mp he)).2
        have htne : G.t e ≠ u := fun h => hu_notX0 (h ▸ h2.2)
        have hhne : G.h e ≠ u := fun h => hu_notX0 (h ▸ h2.1)
        obtain ⟨vh, hvhX, hvheq⟩ := Finset.mem_map.mp h2.1
        obtain ⟨vt, hvtX, hvteq⟩ := Finset.mem_map.mp h2.2
        refine ⟨Sum.inl ⟨e, htne, hhne⟩, Finset.mem_coe.mpr (mem_filter.mpr ⟨?_, by simp⟩), rfl⟩
        simp only [innerEdges, mem_filter, mem_univ, true_and]
        exact ⟨by convert hvhX using 1; exact Subtype.ext hvheq.symm,
          by convert hvtX using 1; exact Subtype.ext hvteq.symm⟩
    · symm
      refine card_nbij (fun k : Fin l => (Sum.inr k : G'.E)) ?_ ?_ ?_
      · intro k hk
        have h2 := (mem_filter.mp hk).2
        refine Finset.mem_coe.mpr (mem_filter.mpr ⟨?_, by simp⟩)
        obtain ⟨v1, hv1X, hv1eq⟩ := Finset.mem_map.mp h2.1
        obtain ⟨v2, hv2X, hv2eq⟩ := Finset.mem_map.mp h2.2
        simp only [innerEdges, mem_filter, mem_univ, true_and]
        exact ⟨by convert hv2X using 1; exact Subtype.ext hv2eq.symm,
          by convert hv1X using 1; exact Subtype.ext hv1eq.symm⟩
      · intro k1 _ k2 _ heq; exact Sum.inr.inj heq
      · intro e he
        obtain ⟨heI, hR⟩ := mem_filter.mp (Finset.mem_coe.mp he)
        cases e with
        | inl _ => simp at hR
        | inr k =>
          have h2 := (mem_filter.mp heI).2
          refine ⟨k, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩), rfl⟩
          · exact Finset.mem_map.mpr ⟨_, h2.2, rfl⟩
          · exact Finset.mem_map.mpr ⟨_, h2.1, rfl⟩
  -- The `2 * newInX.card` paired edges incident to `u` are pairwise distinct edges in `innerEdges G (insert u X0) \ innerEdges G X0`!
  let incEdges : Finset G.E := newInX.biUnion fun k => {(pairs k).1, (pairs k).2}
  have hinc_card : incEdges.card = 2 * newInX.card := by
    have hdisj : (newInX : Set (Fin l)).PairwiseDisjoint fun k => ({(pairs k).1, (pairs k).2} : Finset G.E) := by
      intro k1 _ k2 _ hne
      have hd := hp_disj k1 k2 hne
      simp only [Function.onFun, disjoint_left]
      intro e h1 h2
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with h2' | h2'
      · exact hd.1 h2'
      · exact hd.2.1 (mem_singleton.mp h2')
      · rw [mem_singleton.mp h1'] at h2'; exact hd.2.2.1 h2'
      · exact hd.2.2.2 ((mem_singleton.mp h1').symm.trans (mem_singleton.mp h2'))
    rw [card_biUnion hdisj]
    have h2 : ∀ k ∈ newInX, ({(pairs k).1, (pairs k).2} : Finset G.E).card = 2 :=
      fun k _ => card_pair (hp_ne k)
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hinc_sub : incEdges ⊆ innerEdges G (insert u X0) := by
    intro e he
    obtain ⟨k, hk, hek⟩ := mem_biUnion.mp he
    have hk2 := (mem_filter.mp hk).2
    have hmem_in : ∀ e' : G.E, e' ∈ cutEdges G {u} → otherEnd G u e' ∈ X0 →
        e' ∈ innerEdges G (insert u X0) := by
      intro e' he' hoth
      have he'' := (mem_filter.mp he').2
      unfold otherEnd at hoth
      by_cases ht : G.t e' = u
      · simp only [if_pos ht] at hoth
        exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hoth, ht ▸ mem_insert_self u X0⟩
      · have hh : G.h e' = u := by by_contra hc; exact he'' (by simp [hc, ht])
        simp only [if_neg ht] at hoth
        exact mem_filter.mpr ⟨mem_univ _, hh ▸ mem_insert_self u X0, mem_insert_of_mem hoth⟩
    rcases mem_insert.mp hek with rfl | hek2
    · exact hmem_in _ (hp_inc k).1 hk2.1
    · rw [mem_singleton.mp hek2]; exact hmem_in _ (hp_inc k).2 hk2.2
  have hinc_disj : Disjoint incEdges (innerEdges G X0) := by
    rw [disjoint_left]; intro e h1 h2
    obtain ⟨k, _, hek⟩ := mem_biUnion.mp h1
    have hcut : e ∈ cutEdges G {u} := by
      rcases mem_insert.mp hek with rfl | h'
      · exact (hp_inc k).1
      · rw [mem_singleton.mp h']; exact (hp_inc k).2
    have hcut' := (mem_filter.mp hcut).2
    have h2' := (mem_filter.mp h2).2
    have hnh : G.h e ≠ u := fun hc => hu_notX0 (hc ▸ h2'.1)
    have hnt : G.t e ≠ u := fun hc => hu_notX0 (hc ▸ h2'.2)
    simp [hnh, hnt] at hcut'
  have hX0_sub : innerEdges G X0 ⊆ innerEdges G (insert u X0) := by
    intro e he; have h2 := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem h2.1, mem_insert_of_mem h2.2⟩
  have hadd_le : (innerEdges G X0).card + 2 * newInX.card ≤ (innerEdges G (insert u X0)).card := by
    rw [← hinc_card, add_comm, ← card_union_of_disjoint hinc_disj]
    exact card_le_card (union_subset hinc_sub hX0_sub)
  -- Also `2 * newInX.card ≤ X0.card` since `otherEnd` maps `incEdges` injectively into `X0`!
  have h2new_le : 2 * newInX.card ≤ X0.card := by
    have hinj : Set.InjOn (otherEnd G u) incEdges := by
      intro e1 h1 e2 h2 hEq
      have hm1 : e1 ∈ cutEdges G {u} := by
        obtain ⟨k, _, hk⟩ := mem_biUnion.mp (Finset.mem_coe.mp h1)
        rcases mem_insert.mp hk with rfl | h'
        · exact (hp_inc k).1
        · rw [mem_singleton.mp h']; exact (hp_inc k).2
      have hm2 : e2 ∈ cutEdges G {u} := by
        obtain ⟨k, _, hk⟩ := mem_biUnion.mp (Finset.mem_coe.mp h2)
        rcases mem_insert.mp hk with rfl | h'
        · exact (hp_inc k).1
        · rw [mem_singleton.mp h']; exact (hp_inc k).2
      exact otherEnd_injOn G hsimp u hm1 hm2 hEq
    have hsub : incEdges.image (otherEnd G u) ⊆ X0 := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      obtain ⟨k, hk, hek⟩ := mem_biUnion.mp he
      have hk2 := (mem_filter.mp hk).2
      rcases mem_insert.mp hek with rfl | h'
      · exact hk2.1
      · rw [mem_singleton.mp h']; exact hk2.2
    rw [← hinc_card, ← card_image_of_injOn hinj]
    exact card_le_card hsub
  refine ⟨fun hX2 => ?_, fun hX3 => ?_⟩
  · have h1 := simple_innerEdges_le_choose G hsimp X0
    rw [hX0card, hX2] at h1
    unfold saving
    change 1 ≤ 3 * ((X.card : ℤ) - 1) - ((innerEdges G' X).card : ℤ)
    omega
  · have hsp1 := hsparse X0 (by omega)
    have hsp2 := hsparse (insert u X0) (by rw [card_insert_of_notMem hu_notX0]; omega)
    rw [card_insert_of_notMem hu_notX0] at hsp2
    unfold saving
    change 2 ≤ 3 * ((X.card : ℤ) - 1) - ((innerEdges G' X).card : ℤ)
    omega

lemma splitGraph_connected_bridgeless (G : MGraph) (hsimp : Simple G) (u : G.V) {l : ℕ}
    (pairs : Fin l → G.E × G.E)
    (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u})
    (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2)
    (hV2 : 2 ≤ Fintype.card G.V)
    (hcut2 : ∀ X : Finset G.V, X.Nonempty → u ∉ X → X ≠ univ.erase u →
      2 ≤ (cutEdges G X \ cutEdges G {u}).card) :
    Connected (splitGraph G hsimp u pairs hp_inc hp_ne) ∧
    Bridgeless (splitGraph G hsimp u pairs hp_inc hp_ne) := by
  let G' := splitGraph G hsimp u pairs hp_inc hp_ne
  have hbl : Bridgeless G' := by
    intro S hSne hSneU
    let X : Finset G.V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXne : X.Nonempty := by obtain ⟨w, hw⟩ := hSne; exact ⟨w.1, mem_map.mpr ⟨w, hw, rfl⟩⟩
    have hu_notX : u ∉ X := by intro h; obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2 hw
    have hXneU : X ≠ univ.erase u := by
      intro heq
      apply hSneU
      ext w
      simp only [mem_univ, iff_true]
      have hwX : w.1 ∈ X := heq ▸ mem_erase.mpr ⟨w.2, mem_univ w.1⟩
      obtain ⟨w', hw'S, hw'eq⟩ := mem_map.mp hwX
      exact (Subtype.ext hw'eq) ▸ hw'S
    have h2 := hcut2 X hXne hu_notX hXneU
    have hle : (cutEdges G X \ cutEdges G {u}).card ≤ (cutEdges G' S).card := by
      have hfilt_eq : ((cutEdges G' S).filter fun e => e.isLeft).card =
          (cutEdges G X \ cutEdges G {u}).card := by
        refine card_nbij (fun e : G'.E => match e with
          | Sum.inl e => e.1
          | Sum.inr k => (pairs k).1) ?_ ?_ ?_
        · intro e he
          obtain ⟨heC, hL⟩ := mem_filter.mp he
          cases e with
          | inr _ => simp at hL
          | inl e =>
            have hne : (G.h e.1 ∈ X) ≠ (G.t e.1 ∈ X) := by
              have hC := (mem_filter.mp heC).2
              change (⟨G.h e.1, e.2.2⟩ ∈ S) ≠ (⟨G.t e.1, e.2.1⟩ ∈ S) at hC
              have hh_iff : (⟨G.h e.1, e.2.2⟩ : {w : G.V // w ≠ u}) ∈ S ↔ G.h e.1 ∈ X := by
                simp only [X, Finset.mem_map, Function.Embedding.coeFn_mk]; constructor
                · intro h; exact ⟨⟨G.h e.1, e.2.2⟩, h, rfl⟩
                · rintro ⟨w, hw, hwq⟩; convert hw using 1; exact Subtype.ext hwq.symm
              have ht_iff : (⟨G.t e.1, e.2.1⟩ : {w : G.V // w ≠ u}) ∈ S ↔ G.t e.1 ∈ X := by
                simp only [X, Finset.mem_map, Function.Embedding.coeFn_mk]; constructor
                · intro h; exact ⟨⟨G.t e.1, e.2.1⟩, h, rfl⟩
                · rintro ⟨w, hw, hwq⟩; convert hw using 1; exact Subtype.ext hwq.symm
              simpa [hh_iff, ht_iff] using hC
            refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, ?_⟩)
            simp [cutEdges, e.2.1, e.2.2]
        · intro e1 he1 e2 he2 heq
          have hL1 := (mem_filter.mp (Finset.mem_coe.mp he1)).2
          have hL2 := (mem_filter.mp (Finset.mem_coe.mp he2)).2
          cases e1 with
          | inr _ => simp at hL1
          | inl e1 =>
            cases e2 with
            | inr _ => simp at hL2
            | inl e2 => exact congrArg Sum.inl (Subtype.ext heq)
        · intro e he
          obtain ⟨heX, heu⟩ := mem_sdiff.mp (Finset.mem_coe.mp he)
          have heX' := (mem_filter.mp heX).2
          have hne_u : G.t e ≠ u ∧ G.h e ≠ u := by
            by_contra h
            have hor : G.t e = u ∨ G.h e = u := by tauto
            apply heu
            rcases hor with ht | hh
            · have hh : G.h e ≠ u := fun hc => G.loopless e (ht.trans hc.symm)
              simp [cutEdges, ht, hh]
            · have ht : G.t e ≠ u := fun hc => G.loopless e (hc.trans hh.symm)
              simp [cutEdges, ht, hh]
          refine ⟨Sum.inl ⟨e, hne_u⟩, Finset.mem_coe.mpr (mem_filter.mpr ⟨?_, by simp⟩), rfl⟩
          have hh_iff : (⟨G.h e, hne_u.2⟩ : {w : G.V // w ≠ u}) ∈ S ↔ G.h e ∈ X := by
            simp only [X, Finset.mem_map, Function.Embedding.coeFn_mk]; constructor
            · intro h; exact ⟨⟨G.h e, hne_u.2⟩, h, rfl⟩
            · rintro ⟨w, hw, hwq⟩; convert hw using 1; exact Subtype.ext hwq.symm
          have ht_iff : (⟨G.t e, hne_u.1⟩ : {w : G.V // w ≠ u}) ∈ S ↔ G.t e ∈ X := by
            simp only [X, Finset.mem_map, Function.Embedding.coeFn_mk]; constructor
            · intro h; exact ⟨⟨G.t e, hne_u.1⟩, h, rfl⟩
            · rintro ⟨w, hw, hwq⟩; convert hw using 1; exact Subtype.ext hwq.symm
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          change (⟨G.h e, hne_u.2⟩ ∈ S) ≠ (⟨G.t e, hne_u.1⟩ ∈ S)
          simpa [hh_iff, ht_iff] using heX'
      rw [← hfilt_eq]
      exact card_le_card (filter_subset _ _)
    omega
  have hneV : Nonempty G'.V := by
    have : 1 < (univ : Finset G.V).card := by rw [card_univ]; omega
    obtain ⟨a, _, b, _, hab⟩ := one_lt_card.mp this
    by_cases ha : a = u
    · exact ⟨⟨b, fun hb => hab (ha.trans hb.symm)⟩⟩
    · exact ⟨⟨a, ha⟩⟩
  have hconn : Connected G' := (connected_iff_cutEdges_nonempty G').mpr fun S hSne hSneU =>
    card_pos.mp (by have := hbl S hSne hSneU; omega)
  exact ⟨hconn, hbl⟩

/-- Lifting orientations across `splitGraph`: any orientation of the unpaired incident edges at `u`
with net contribution `β u` at `u` defines a balanced residual boundary `β'` on `G'` whose
orientations lift to `β`-orientations of `G`. -/
lemma splitGraph_lift (G : MGraph) (hsimp : Simple G) (u : G.V) {l : ℕ}
    (pairs : Fin l → G.E × G.E)
    (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u})
    (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2)
    (hp_disj : ∀ k1 k2, k1 ≠ k2 →
      (pairs k1).1 ≠ (pairs k2).1 ∧ (pairs k1).1 ≠ (pairs k2).2 ∧
      (pairs k1).2 ≠ (pairs k2).1 ∧ (pairs k1).2 ≠ (pairs k2).2)
    (β : G.V → ZMod 3) (hbal : Balanced G β)
    (oUnp : G.E → Bool)
    (hunp_u :
      let paired : Finset G.E := univ.biUnion fun k : Fin l => {(pairs k).1, (pairs k).2}
      let unp : Finset G.E := cutEdges G {u} \ paired
      ((∑ e ∈ unp, ((if G.h e = u then osgn (oUnp e) else 0) -
        (if G.t e = u then osgn (oUnp e) else 0)) : ℤ) : ZMod 3) = β u) :
    let G' := splitGraph G hsimp u pairs hp_inc hp_ne
    let paired : Finset G.E := univ.biUnion fun k : Fin l => {(pairs k).1, (pairs k).2}
    let unp : Finset G.E := cutEdges G {u} \ paired
    let β' : G'.V → ZMod 3 := fun w =>
      β w.1 - ((∑ e ∈ unp, ((if G.h e = w.1 then osgn (oUnp e) else 0) -
        (if G.t e = w.1 then osgn (oUnp e) else 0)) : ℤ) : ZMod 3)
    Balanced G' β' ∧ (Feasible G' β' → Feasible G β) := by
  classical
  intro G' paired unp β'
  have hunp_sum : ∑ v : G.V, ∑ e ∈ unp, ((if G.h e = v then osgn (oUnp e) else 0) -
      (if G.t e = v then osgn (oUnp e) else 0)) = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun e _ => by rw [sum_sub_distrib]; simp
  have hbal' : Balanced G' β' := by
    unfold Balanced β'
    rw [sum_sub_distrib, ← Int.cast_sum]
    have hV1 : (∑ w : G'.V, β w.1) = ∑ v ∈ univ.erase u, β v := by
      rw [← sum_coe_sort (univ.erase u) β]
      refine Fintype.sum_equiv
        { toFun := fun w => ⟨w.1, mem_erase.mpr ⟨w.2, mem_univ _⟩⟩
          invFun := fun w => ⟨w.1, (mem_erase.mp w.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    have hV2 : (∑ w : G'.V, ∑ e ∈ unp, ((if G.h e = w.1 then osgn (oUnp e) else 0) -
        (if G.t e = w.1 then osgn (oUnp e) else 0))) =
        ∑ v ∈ univ.erase u, ∑ e ∈ unp, ((if G.h e = v then osgn (oUnp e) else 0) -
          (if G.t e = v then osgn (oUnp e) else 0)) := by
      rw [← sum_coe_sort (univ.erase u)]
      refine Fintype.sum_equiv
        { toFun := fun w => ⟨w.1, mem_erase.mpr ⟨w.2, mem_univ _⟩⟩
          invFun := fun w => ⟨w.1, (mem_erase.mp w.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    rw [hV1, hV2]
    have h1 := add_sum_erase univ β (mem_univ u)
    have h2 := add_sum_erase univ (fun v => ∑ e ∈ unp, ((if G.h e = v then osgn (oUnp e) else 0) -
      (if G.t e = v then osgn (oUnp e) else 0))) (mem_univ u)
    have hβ_er : ∑ v ∈ univ.erase u, β v = - β u := by
      unfold Balanced at hbal; rw [hbal] at h1; exact eq_neg_of_add_eq_zero_right h1
    have hu_er : ∑ v ∈ univ.erase u, ∑ e ∈ unp, ((if G.h e = v then osgn (oUnp e) else 0) -
        (if G.t e = v then osgn (oUnp e) else 0)) =
        - ∑ e ∈ unp, ((if G.h e = u then osgn (oUnp e) else 0) -
          (if G.t e = u then osgn (oUnp e) else 0)) := by
      rw [hunp_sum] at h2; exact eq_neg_of_add_eq_zero_right h2
    rw [hβ_er, hu_er, Int.cast_neg, hunp_u, sub_self]
  refine ⟨hbal', ?_⟩
  rintro ⟨o', ho'⟩
  -- For each paired edge `(pairs k).1` or `(pairs k).2`, orient it so the path `a → u → b` matches `o' (Sum.inr k)`!
  -- Specifically: if `o' (Sum.inr k) = s`, we want flow `osgn s` leaving `a = otherEnd (pairs k).1`, entering `u`, leaving `u`, entering `b = otherEnd (pairs k).2`.
  let orientPair1 (k : Fin l) : Bool :=
    if G.h (pairs k).1 = u then o' (Sum.inr k) else !(o' (Sum.inr k))
  let orientPair2 (k : Fin l) : Bool :=
    if G.t (pairs k).2 = u then o' (Sum.inr k) else !(o' (Sum.inr k))
  have hpair_contrib (k : Fin l) (v : G.V) :
      ((if G.h (pairs k).1 = v then osgn (orientPair1 k) else 0) -
        (if G.t (pairs k).1 = v then osgn (orientPair1 k) else 0)) +
      ((if G.h (pairs k).2 = v then osgn (orientPair2 k) else 0) -
        (if G.t (pairs k).2 = v then osgn (orientPair2 k) else 0)) =
      (if v = otherEnd G u (pairs k).2 then osgn (o' (Sum.inr k)) else 0) -
      (if v = otherEnd G u (pairs k).1 then osgn (o' (Sum.inr k)) else 0) := by
    have h1 := (mem_filter.mp (hp_inc k).1).2
    have h2 := (mem_filter.mp (hp_inc k).2).2
    have hneg : osgn (!(o' (Sum.inr k))) = - osgn (o' (Sum.inr k)) := by
      cases o' (Sum.inr k) <;> simp [osgn]
    have hite (x : G.V) (c : ℤ) : (if x = v then c else 0) = (if v = x then c else 0) := by
      by_cases h : x = v
      · subst h; simp
      · simp [h, Ne.symm h]
    have hp1 : ((if G.h (pairs k).1 = v then osgn (orientPair1 k) else 0) -
        (if G.t (pairs k).1 = v then osgn (orientPair1 k) else 0)) =
        (if v = u then osgn (o' (Sum.inr k)) else 0) -
        (if v = otherEnd G u (pairs k).1 then osgn (o' (Sum.inr k)) else 0) := by
      unfold orientPair1 otherEnd
      by_cases hh : G.h (pairs k).1 = u
      · have ht : G.t (pairs k).1 ≠ u := fun hc => G.loopless _ (hc.trans hh.symm)
        simp only [if_neg ht, hh, if_true, hite]
      · have ht : G.t (pairs k).1 = u := by by_contra hc; exact h1 (by simp [hh, hc])
        simp only [if_neg hh, ht, if_true, hneg, hite]
        by_cases hvu : v = u <;> by_cases hvh : v = G.h (pairs k).1
        · simp only [if_pos hvu, if_pos hvh]; ring
        · simp only [if_pos hvu, if_neg hvh]; ring
        · simp only [if_neg hvu, if_pos hvh]; ring
        · simp only [if_neg hvu, if_neg hvh]
    have hp2 : ((if G.h (pairs k).2 = v then osgn (orientPair2 k) else 0) -
        (if G.t (pairs k).2 = v then osgn (orientPair2 k) else 0)) =
        (if v = otherEnd G u (pairs k).2 then osgn (o' (Sum.inr k)) else 0) -
        (if v = u then osgn (o' (Sum.inr k)) else 0) := by
      unfold orientPair2 otherEnd
      by_cases ht : G.t (pairs k).2 = u
      · have hh : G.h (pairs k).2 ≠ u := fun hc => G.loopless _ (ht.trans hc.symm)
        simp only [ht, if_true, hite]
      · have hh : G.h (pairs k).2 = u := by by_contra hc; exact h2 (by simp [hc, ht])
        simp only [if_neg ht, hh, hneg, hite]
        by_cases hvu : v = u <;> by_cases hvt : v = G.t (pairs k).2
        · simp only [if_pos hvu, if_pos hvt]; ring
        · simp only [if_pos hvu, if_neg hvt]; ring
        · simp only [if_neg hvu, if_pos hvt]; ring
        · simp only [if_neg hvu, if_neg hvt]
    rw [hp1, hp2]; ring
  -- Assemble the full orientation `o : G.E → Bool`!
  let o : G.E → Bool := fun e =>
    if h : G.t e ≠ u ∧ G.h e ≠ u then o' (Sum.inl ⟨e, h⟩)
    else if hk1 : ∃ k : Fin l, (pairs k).1 = e then orientPair1 hk1.choose
    else if hk2 : ∃ k : Fin l, (pairs k).2 = e then orientPair2 hk2.choose
    else oUnp e
  have ho_p1 (k : Fin l) : o (pairs k).1 = orientPair1 k := by
    have hnot : ¬ (G.t (pairs k).1 ≠ u ∧ G.h (pairs k).1 ≠ u) := by
      have hinc := (mem_filter.mp (hp_inc k).1).2
      intro ⟨ht, hh⟩; simp [ht, hh] at hinc
    have hex : ∃ k' : Fin l, (pairs k').1 = (pairs k).1 := ⟨k, rfl⟩
    simp only [o, dif_neg hnot, dif_pos hex]
    have huniq : hex.choose = k := by
      by_contra hne
      exact (hp_disj hex.choose k hne).1 hex.choose_spec
    rw [huniq]
  have ho_p2 (k : Fin l) : o (pairs k).2 = orientPair2 k := by
    have hnot : ¬ (G.t (pairs k).2 ≠ u ∧ G.h (pairs k).2 ≠ u) := by
      have hinc := (mem_filter.mp (hp_inc k).2).2
      intro ⟨ht, hh⟩; simp [ht, hh] at hinc
    have hnot1 : ¬ ∃ k' : Fin l, (pairs k').1 = (pairs k).2 := by
      rintro ⟨k', hk'⟩
      by_cases hkk : k' = k
      · subst hkk; exact hp_ne k' hk'
      · exact (hp_disj k' k hkk).2.1 hk'
    have hex2 : ∃ k' : Fin l, (pairs k').2 = (pairs k).2 := ⟨k, rfl⟩
    simp only [o, dif_neg hnot, dif_neg hnot1, dif_pos hex2]
    have huniq : hex2.choose = k := by
      by_contra hne
      exact (hp_disj hex2.choose k hne).2.2.2 hex2.choose_spec
    rw [huniq]
  have ho_unp : ∀ e ∈ unp, o e = oUnp e := by
    intro e he
    obtain ⟨heC, heP⟩ := mem_sdiff.mp he
    have hnot : ¬ (G.t e ≠ u ∧ G.h e ≠ u) := by
      have hinc := (mem_filter.mp heC).2
      intro ⟨ht, hh⟩; simp [ht, hh] at hinc
    have hnot1 : ¬ ∃ k : Fin l, (pairs k).1 = e := by
      rintro ⟨k, rfl⟩; exact heP (mem_biUnion.mpr ⟨k, mem_univ k, mem_insert_self _ _⟩)
    have hnot2 : ¬ ∃ k : Fin l, (pairs k).2 = e := by
      rintro ⟨k, rfl⟩; exact heP (mem_biUnion.mpr ⟨k, mem_univ k, mem_insert_of_mem (mem_singleton_self _)⟩)
    simp only [o, dif_neg hnot, dif_neg hnot1, dif_neg hnot2]
  -- Partition `G.E` into `E_out` (not incident to `u`), `paired`, and `unp`!
  let Eout : Finset G.E := univ.filter fun e => G.t e ≠ u ∧ G.h e ≠ u
  have hdisj_op : Disjoint Eout (cutEdges G {u}) := by
    rw [disjoint_left]; intro e h1 h2
    have ha := (mem_filter.mp h1).2; have hb := (mem_filter.mp h2).2
    simp [ha.1, ha.2] at hb
  have hunion_oc : Eout ∪ cutEdges G {u} = univ := by
    ext e; simp only [mem_union, Eout, cutEdges, mem_filter, mem_univ, true_and, mem_singleton, iff_true]
    by_cases ht : G.t e = u <;> by_cases hh : G.h e = u
    · exact (G.loopless e (ht.trans hh.symm)).elim
    · right; simp [ht, hh]
    · right; simp [ht, hh]
    · left; exact ⟨ht, hh⟩
  have hpaired_sub : paired ⊆ cutEdges G {u} := by
    intro e he; obtain ⟨k, _, hk⟩ := mem_biUnion.mp he
    rcases mem_insert.mp hk with rfl | hk2
    · exact (hp_inc k).1
    · rw [mem_singleton.mp hk2]; exact (hp_inc k).2
  have hdisj_pu : Disjoint paired unp := disjoint_sdiff
  have hunion_pu : paired ∪ unp = cutEdges G {u} := union_sdiff_of_subset hpaired_sub
  have hpair_disj_sets : ((univ : Finset (Fin l)) : Set (Fin l)).PairwiseDisjoint
      (fun k => ({(pairs k).1, (pairs k).2} : Finset G.E)) := by
    intro k1 _ k2 _ hne
    have hd := hp_disj k1 k2 hne
    simp only [Function.onFun, disjoint_left]
    intro e h1 h2
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with h2' | h2'
    · exact hd.1 h2'
    · exact hd.2.1 (mem_singleton.mp h2')
    · rw [mem_singleton.mp h1'] at h2'; exact hd.2.2.1 h2'
    · exact hd.2.2.2 ((mem_singleton.mp h1').symm.trans (mem_singleton.mp h2'))
  refine ⟨o, fun v => ?_⟩
  have hsplit_v : bdyZ G o v =
      (∑ e ∈ Eout, ((if G.h e = v then osgn (o e) else 0) - (if G.t e = v then osgn (o e) else 0))) +
      (∑ k : Fin l, ((if v = otherEnd G u (pairs k).2 then osgn (o' (Sum.inr k)) else 0) -
        (if v = otherEnd G u (pairs k).1 then osgn (o' (Sum.inr k)) else 0))) +
      (∑ e ∈ unp, ((if G.h e = v then osgn (oUnp e) else 0) -
        (if G.t e = v then osgn (oUnp e) else 0))) := by
    unfold bdyZ divg
    dsimp only
    rw [← hunion_oc, sum_union hdisj_op, ← hunion_pu, sum_union hdisj_pu, ← add_assoc]
    congr 1
    · congr 1
      unfold paired
      rw [sum_biUnion hpair_disj_sets]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_pair (hp_ne k), ho_p1 k, ho_p2 k]
      exact hpair_contrib k v
    · exact sum_congr rfl fun e he => by rw [ho_unp e he]
  unfold bdy3
  rw [hsplit_v]
  by_cases hvu : v = u
  · subst hvu
    have hEout0 : ∑ e ∈ Eout, ((if G.h e = v then osgn (o e) else 0) -
        (if G.t e = v then osgn (o e) else 0)) = 0 :=
      sum_eq_zero fun e he => by have h2 := (mem_filter.mp he).2; simp [h2.1, h2.2]
    have hpair0 : ∑ k : Fin l, ((if v = otherEnd G v (pairs k).2 then osgn (o' (Sum.inr k)) else 0) -
        (if v = otherEnd G v (pairs k).1 then osgn (o' (Sum.inr k)) else 0)) = 0 :=
      sum_eq_zero fun k _ => by
        have h1 := (otherEnd_ne G v (hp_inc k).1).symm
        have h2 := (otherEnd_ne G v (hp_inc k).2).symm
        simp [h1, h2]
    rw [hEout0, hpair0, zero_add, zero_add]
    exact hunp_u
  · have hG'bdy : bdyZ G' o' ⟨v, hvu⟩ =
        (∑ e ∈ Eout, ((if G.h e = v then osgn (o e) else 0) - (if G.t e = v then osgn (o e) else 0))) +
        (∑ k : Fin l, ((if v = otherEnd G u (pairs k).2 then osgn (o' (Sum.inr k)) else 0) -
          (if v = otherEnd G u (pairs k).1 then osgn (o' (Sum.inr k)) else 0))) := by
      have ho_out : ∀ e : {e : G.E // G.t e ≠ u ∧ G.h e ≠ u}, o e.1 = o' (Sum.inl e) := fun e => by
        simp only [o, dif_pos e.2]
      have hite (x : G.V) (c : ℤ) : (if x = v then c else 0) = (if v = x then c else 0) := by
        by_cases h : x = v
        · subst h; simp
        · simp [h, Ne.symm h]
      unfold bdyZ divg
      dsimp only
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [← sum_coe_sort Eout (fun e => (if G.h e = v then osgn (o e) else 0) -
          (if G.t e = v then osgn (o e) else 0))]
        refine Fintype.sum_equiv
          { toFun := fun e => ⟨e.1, mem_filter.mpr ⟨mem_univ _, e.2⟩⟩
            invFun := fun e => ⟨e.1, (mem_filter.mp e.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun e => ?_
        by_cases h1 : G.h e.1 = v <;> by_cases h2 : G.t e.1 = v <;>
          simp [G', splitGraph, ho_out e, h1, h2]
      · refine sum_congr rfl fun k _ => ?_
        dsimp only [G', splitGraph]
        simp only [Subtype.mk.injEq, hite]
    rw [← hG'bdy, Int.cast_add]
    have h' := ho' ⟨v, hvu⟩
    unfold bdy3 at h'
    rw [h']
    unfold β'
    ring

/-- Orienting 1 or 2 incident edges at `u` to achieve any nonzero `β u ∈ ZMod 3`. -/
lemma orient_one_edge (G : MGraph) (u : G.V) (e : G.E) (he : e ∈ cutEdges G {u})
    (r : ZMod 3) (hr : r ≠ 0) :
    ∃ o : G.E → Bool,
      (((if G.h e = u then osgn (o e) else 0) - (if G.t e = u then osgn (o e) else 0) : ℤ) : ZMod 3) = r := by
  have he' := (mem_filter.mp he).2
  have hcases : r = 1 ∨ r = 2 := by revert r hr; decide
  by_cases hh : G.h e = u
  · have ht : G.t e ≠ u := fun hc => G.loopless e (hc.trans hh.symm)
    rcases hcases with rfl | rfl
    · exact ⟨fun _ => true, by simp [hh, ht, osgn]⟩
    · exact ⟨fun _ => false, by simp [hh, ht, osgn]; decide⟩
  · have ht : G.t e = u := by by_contra hc; exact he' (by simp [hh, hc])
    rcases hcases with rfl | rfl
    · exact ⟨fun _ => false, by simp [hh, ht, osgn]⟩
    · exact ⟨fun _ => true, by simp [hh, ht, osgn]; decide⟩

lemma orient_two_edges (G : MGraph) (u : G.V) (e1 e2 : G.E) (hne : e1 ≠ e2)
    (he1 : e1 ∈ cutEdges G {u}) (he2 : e2 ∈ cutEdges G {u})
    (r : ZMod 3) (hr : r ≠ 0) :
    ∃ o : G.E → Bool,
      ((∑ e ∈ ({e1, e2} : Finset G.E),
        ((if G.h e = u then osgn (o e) else 0) - (if G.t e = u then osgn (o e) else 0)) : ℤ) : ZMod 3) = r := by
  -- Orient both edges so each contributes `-r` at `u` (since `(-r) + (-r) = -2r = r` in `ZMod 3`!)
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  obtain ⟨o1, ho1⟩ := orient_one_edge G u e1 he1 (-r) hnr
  obtain ⟨o2, ho2⟩ := orient_one_edge G u e2 he2 (-r) hnr
  refine ⟨fun e => if e = e1 then o1 e else o2 e, ?_⟩
  rw [sum_pair hne, Int.cast_add]
  simp only [if_true, if_neg hne.symm]
  rw [ho1, ho2]
  have h2 : ∀ x : ZMod 3, (-x : ZMod 3) + (-x) = x := by decide
  exact h2 r

/-- **Jafari Theorem 25 (`thm:tight-strong`):** Every `(3, 6)`-tight graph on `h ≥ 5` vertices is
strongly `Z_3`-connected. -/
theorem tight_stronglyZ3 :
    ∀ h : ℕ, 5 ≤ h → ∀ (H : MGraph), Tight H → Fintype.card H.V = h → StronglyZ3Conn H := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hh5 H hT hcard
    by_cases h5 : h = 5
    · exact tight_five_stronglyZ3 H hT (by omega)
    · have hh6 : 6 ≤ h := by omega
      -- Find a vertex `u` with `deg H u ∈ {3, 4, 5}`!
      have hex_u : ∃ u : H.V, deg H u ≤ 5 := by
        by_contra! hall
        have hsum : 6 * h ≤ ∑ v : H.V, deg H v := by
          calc 6 * h = ∑ _v : H.V, 6 := by rw [sum_const, card_univ, hcard, smul_eq_mul, mul_comm]
            _ ≤ ∑ v : H.V, deg H v := sum_le_sum fun v _ => hall v
        have hdeg := sum_deg_eq_two_inner_add_cut H univ
        have hcut0 : (cutEdges H univ).card = 0 := by
          rw [card_eq_zero]; ext e; simp [cutEdges]
        have hinn : (innerEdges H univ).card = Fintype.card H.E := by simp [innerEdges]
        rw [hcut0, add_zero, hinn, hT.2.2.1, hcard] at hdeg
        omega
      obtain ⟨u, hu_le5⟩ := hex_u
      have hu_ge3 : 3 ≤ deg H u := tight_min_deg H hT (by omega) u
      -- Verify the deletion cut bound `2 ≤ (cutEdges H X \ cutEdges H {u}).card` for `H - u`!
      have hcut2 : ∀ X : Finset H.V, X.Nonempty → u ∉ X → X ≠ univ.erase u →
          2 ≤ (cutEdges H X \ cutEdges H {u}).card := by
        intro X hXne huX hXneU
        have hXneUniv : X ≠ univ := fun h => huX (h ▸ mem_univ u)
        let Y : Finset H.V := (univ.erase u) \ X
        have hYne : Y.Nonempty := by
          by_contra hY0; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hY0
          apply hXneU; exact Subset.antisymm (fun x hx => mem_erase.mpr ⟨fun h => huX (h ▸ hx), mem_univ x⟩) hY0
        have huY : u ∉ Y := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
        have hYneUniv : Y ≠ univ := fun h => huY (h ▸ mem_univ u)
        have hXpos : 1 ≤ X.card := card_pos.mpr hXne
        have hYpos : 1 ≤ Y.card := card_pos.mpr hYne
        have hXY : X.card + Y.card = h - 1 := by
          have hsub : X ⊆ univ.erase u := fun x hx => mem_erase.mpr ⟨fun h => huX (h ▸ hx), mem_univ x⟩
          have hadd := card_sdiff_add_card_inter (univ.erase u) X
          rw [inter_eq_right.mpr hsub, card_erase_of_mem (mem_univ u), card_univ, hcard] at hadd
          change Y.card + X.card = h - 1 at hadd
          omega
        -- Helper: for any `Z ⊆ univ.erase u`, `(cutEdges H Z ∩ cutEdges H {u}).card ≤ Z.card` (by simplicity)!
        have hinter_le : ∀ Z : Finset H.V, u ∉ Z → (cutEdges H Z ∩ cutEdges H {u}).card ≤ Z.card := by
          intro Z huZ
          have hsub : (cutEdges H Z ∩ cutEdges H {u}).image (otherEnd H u) ⊆ Z := by
            intro v hv; obtain ⟨e, he, rfl⟩ := mem_image.mp hv
            have heZ := (mem_filter.mp (mem_inter.mp he).1).2
            have heu := (mem_filter.mp (mem_inter.mp he).2).2
            unfold otherEnd
            by_cases ht : H.t e = u
            · simp only [if_pos ht]; by_contra hhZ; exact heZ (by simp [hhZ, ht ▸ huZ])
            · have hh : H.h e = u := by by_contra hc; exact heu (by simp [hc, ht])
              simp only [if_neg ht]; by_contra htZ; exact heZ (by simp [hh ▸ huZ, htZ])
          have hinj : Set.InjOn (otherEnd H u) ((cutEdges H Z ∩ cutEdges H {u} : Finset H.E) : Set H.E) :=
            (otherEnd_injOn H hT.1 u).mono (Finset.coe_subset.mpr Finset.inter_subset_right)
          rw [← card_image_of_injOn hinj]; exact card_le_card hsub
        have hcut_sym : cutEdges H X \ cutEdges H {u} = cutEdges H Y \ cutEdges H {u} := by
          ext e; simp only [Finset.mem_sdiff, cutEdges, mem_filter, mem_univ, true_and, mem_singleton, Y, mem_erase]
          by_cases hhu : H.h e = u <;> by_cases htu : H.t e = u
          · exact (H.loopless e (htu.trans hhu.symm)).elim
          · simp [hhu, htu]
          · simp [hhu, htu]
          · by_cases hhX : H.h e ∈ X <;> by_cases htX : H.t e ∈ X <;> simp [hhu, htu, hhX, htX]
        have hsdiff_eq (Z : Finset H.V) : (cutEdges H Z \ cutEdges H {u}).card +
            (cutEdges H Z ∩ cutEdges H {u}).card = (cutEdges H Z).card :=
          card_sdiff_add_card_inter (cutEdges H Z) (cutEdges H {u})
        by_cases hX1 : X.card = 1
        · have h1 := (tight_cut_bounds H hT (by omega) X hXne hXneUniv).1
          have h2 := hinter_le X huX
          have h3 := hsdiff_eq X
          omega
        · by_cases hX2 : X.card = 2
          · have h1 := (tight_cut_bounds H hT (by omega) X hXne hXneUniv).2.1 hX2
            have h2 := hinter_le X huX
            have h3 := hsdiff_eq X
            omega
          · by_cases hY1 : Y.card = 1
            · rw [hcut_sym]
              have h1 := (tight_cut_bounds H hT (by omega) Y hYne hYneUniv).1
              have h2 := hinter_le Y huY
              have h3 := hsdiff_eq Y
              omega
            · by_cases hY2 : Y.card = 2
              · rw [hcut_sym]
                have h1 := (tight_cut_bounds H hT (by omega) Y hYne hYneUniv).2.1 hY2
                have h2 := hinter_le Y huY
                have h3 := hsdiff_eq Y
                omega
              · -- Both `X` and `Y` have size `≥ 3`! One of them has `≤ 2` edges to `u` since `deg H u ≤ 5`!
                have hdisj_u : Disjoint (cutEdges H X ∩ cutEdges H {u}) (cutEdges H Y ∩ cutEdges H {u}) := by
                  rw [disjoint_left]; intro e h1 h2
                  have heX := (mem_filter.mp (mem_inter.mp h1).1).2
                  have heY := (mem_filter.mp (mem_inter.mp h2).1).2
                  have heu := (mem_filter.mp (mem_inter.mp h1).2).2
                  by_cases ht : H.t e = u
                  · have hhX : H.h e ∈ X := by by_contra hc; exact heX (by simp [hc, ht ▸ huX])
                    have hhY : H.h e ∈ Y := by by_contra hc; exact heY (by simp [hc, ht ▸ huY])
                    exact (mem_sdiff.mp hhY).2 hhX
                  · have hh : H.h e = u := by by_contra hc; exact heu (by simp [hc, ht])
                    have htX : H.t e ∈ X := by by_contra hc; exact heX (by simp [hh ▸ huX, hc])
                    have htY : H.t e ∈ Y := by by_contra hc; exact heY (by simp [hh ▸ huY, hc])
                    exact (mem_sdiff.mp htY).2 htX
                have hsum_u : (cutEdges H X ∩ cutEdges H {u}).card + (cutEdges H Y ∩ cutEdges H {u}).card ≤ 5 := by
                  rw [← card_union_of_disjoint hdisj_u]
                  have hsub : (cutEdges H X ∩ cutEdges H {u}) ∪ (cutEdges H Y ∩ cutEdges H {u}) ⊆ cutEdges H {u} :=
                    union_subset inter_subset_right inter_subset_right
                  exact le_trans (card_le_card hsub) hu_le5
                have hXc3 : 3 ≤ Xᶜ.card := by have := card_add_card_compl X; omega
                have hYc3 : 3 ≤ Yᶜ.card := by have := card_add_card_compl Y; omega
                have hcutX6 := (tight_cut_bounds H hT (by omega) X hXne hXneUniv).2.2 (by omega) hXc3
                have hcutY6 := (tight_cut_bounds H hT (by omega) Y hYne hYneUniv).2.2 (by omega) hYc3
                have h3X := hsdiff_eq X
                have h3Y := hsdiff_eq Y
                rw [← hcut_sym] at h3Y
                omega
      -- Helper to conclude `Feasible H β` from any valid `splitGraph` with `P(H') ∈ {5, 6}`!
      have hsplit_close : ∀ {l : ℕ} (pairs : Fin l → H.E × H.E)
          (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges H {u} ∧ (pairs k).2 ∈ cutEdges H {u})
          (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2)
          (hp_disj : ∀ k1 k2, k1 ≠ k2 →
            (pairs k1).1 ≠ (pairs k2).1 ∧ (pairs k1).1 ≠ (pairs k2).2 ∧
            (pairs k1).2 ≠ (pairs k2).1 ∧ (pairs k1).2 ≠ (pairs k2).2)
          (β : H.V → ZMod 3) (hbal : Balanced H β) (oUnp : H.E → Bool)
          (hunp_u :
            let paired : Finset H.E := univ.biUnion fun k : Fin l => {(pairs k).1, (pairs k).2}
            let unp : Finset H.E := cutEdges H {u} \ paired
            ((∑ e ∈ unp, ((if H.h e = u then osgn (oUnp e) else 0) -
              (if H.t e = u then osgn (oUnp e) else 0)) : ℤ) : ZMod 3) = β u),
          deg H u - l ≤ 3 → Feasible H β := by
        intro l pairs hp_inc hp_ne hp_disj β hbal oUnp hunp_u hdl
        let G' := splitGraph H hT.1 u pairs hp_inc hp_ne
        obtain ⟨hbal', hlift⟩ := splitGraph_lift H hT.1 u pairs hp_inc hp_ne hp_disj β hbal oUnp hunp_u
        apply hlift
        by_contra hinf'
        obtain ⟨hconn', hbl'⟩ := splitGraph_connected_bridgeless H hT.1 u pairs hp_inc hp_ne (by omega) hcut2
        have hsav' : ∀ X : Finset G'.V, 2 ≤ X.card → 1 ≤ saving G' X := by
          intro X hX2
          have hs := splitGraph_saving H hT.1 hT.2.2.2 u pairs hp_inc hp_ne hp_disj X
          by_cases h2 : X.card = 2
          · exact hs.1 h2
          · have : 2 ≤ saving G' X := hs.2 (by omega); omega
        obtain ⟨hP6, hP6_tight⟩ := critical_potential G' _ hconn' hbl' hbal' hinf' hsav'
        have hPeq := splitGraph_potential H hT.1 u pairs hp_inc hp_ne
        have hPH : potential H = 6 := by unfold potential; have := hT.2.2.1; omega
        have hPG'le : potential G' ≤ 6 := by
          have : (deg H u : ℤ) - (l : ℤ) ≤ 3 := by omega
          linarith
        have hPG'6 : potential G' = 6 := le_antisymm hPG'le hP6
        have hT' : Tight G' := hP6_tight hPG'6
        have hV' : Fintype.card G'.V = h - 1 := by
          change Fintype.card {w : H.V // w ≠ u} = h - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        exact hinf' (ih (h - 1) (by omega) (by omega) G' hT' hV' _ hbal')
      -- Now handle all cases of `(deg H u, β u)`!
      intro β hbal
      -- Case `deg H u = 3`
      by_cases hd3 : deg H u = 3
      · obtain ⟨e1, e2, e3, h12, h13, h23, h3eq⟩ := card_eq_three.mp hd3
        have he1 : e1 ∈ cutEdges H {u} := h3eq ▸ mem_insert_self _ _
        have he2 : e2 ∈ cutEdges H {u} := h3eq ▸ mem_insert_of_mem (mem_insert_self _ _)
        have he3 : e3 ∈ cutEdges H {u} := h3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        by_cases hβ0 : β u = 0
        · -- `deg = 3, β u = 0`: split with `l = 0` pairs (orient all 3 edges INTO `u`, sum `+3 = 0` mod 3)!
          let pairs : Fin 0 → H.E × H.E := fun k => Fin.elim0 k
          let oUnp : H.E → Bool := fun e => H.h e = u
          have hunp_u :
              ((∑ e ∈ cutEdges H {u} \ (univ.biUnion fun k : Fin 0 => {(pairs k).1, (pairs k).2}),
                ((if H.h e = u then osgn (oUnp e) else 0) -
                  (if H.t e = u then osgn (oUnp e) else 0)) : ℤ) : ZMod 3) = β u := by
            have hpa : (univ.biUnion fun k : Fin 0 => ({(pairs k).1, (pairs k).2} : Finset H.E)) = ∅ := by simp
            rw [hpa, sdiff_empty]
            have hterm : ∀ e ∈ cutEdges H {u},
                ((if H.h e = u then osgn (oUnp e) else 0) - (if H.t e = u then osgn (oUnp e) else 0)) = 1 := by
              intro e he
              have he' := (mem_filter.mp he).2
              by_cases hh : H.h e = u
              · have ht : H.t e ≠ u := fun hc => H.loopless e (hc.trans hh.symm)
                simp [oUnp, hh, ht, osgn]
              · have ht : H.t e = u := by by_contra hc; exact he' (by simp [hh, hc])
                simp [oUnp, hh, ht, osgn]
            rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one, show (cutEdges H {u}).card = 3 from hd3, hβ0]
            decide
          exact hsplit_close pairs (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
            β hbal oUnp hunp_u (by omega)
        · -- `deg = 3, β u ≠ 0`: split with `l = 1` pair `(e1, e2)`, leaving `e3` unpaired!
          let pairs : Fin 1 → H.E × H.E := fun _ => (e1, e2)
          obtain ⟨oUnp, hoUnp⟩ := orient_one_edge H u e3 he3 (β u) hβ0
          have hunp_eq : cutEdges H {u} \ (univ.biUnion fun k : Fin 1 => ({(pairs k).1, (pairs k).2} : Finset H.E)) = {e3} := by
            ext e
            simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, pairs, h3eq]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩
              · exact (hnot ⟨0, Or.inl rfl⟩).elim
              · exact (hnot ⟨0, Or.inr rfl⟩).elim
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), fun ⟨_, h⟩ => h.elim h13.symm h23.symm⟩
          have hunp_u :
              ((∑ e ∈ cutEdges H {u} \ (univ.biUnion fun k : Fin 1 => {(pairs k).1, (pairs k).2}),
                ((if H.h e = u then osgn (oUnp e) else 0) -
                  (if H.t e = u then osgn (oUnp e) else 0)) : ℤ) : ZMod 3) = β u := by
            rw [hunp_eq, sum_singleton]; exact hoUnp
          exact hsplit_close pairs (fun _ => ⟨he1, he2⟩) (fun _ => h12)
            (fun k1 k2 hne => (hne (Subsingleton.elim k1 k2)).elim)
            β hbal oUnp hunp_u (by omega)
      · by_cases hd4 : deg H u = 4
        · -- Extract 4 distinct edges `e1, e2, e3, e4` in `cutEdges H {u}`!
          have hd4' : (cutEdges H {u}).card = 4 := hd4
          have hne1 : (cutEdges H {u}).Nonempty := card_pos.mp (by omega)
          obtain ⟨e1, he1⟩ := hne1
          have hc3 : ((cutEdges H {u}).erase e1).card = 3 := by rw [card_erase_of_mem he1]; omega
          obtain ⟨e2, e3, e4, h23, h24, h34, her_eq⟩ := card_eq_three.mp hc3
          have h4eq : cutEdges H {u} = {e1, e2, e3, e4} := by rw [← insert_erase he1, her_eq]
          have h12 : e1 ≠ e2 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_self _ _)).1 h.symm
          have h13 : e1 ≠ e3 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_of_mem (mem_insert_self _ _))).1 h.symm
          have h14 : e1 ≠ e4 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 h.symm
          have he2 : e2 ∈ cutEdges H {u} := h4eq ▸ mem_insert_of_mem (mem_insert_self _ _)
          have he3 : e3 ∈ cutEdges H {u} := h4eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
          have he4 : e4 ∈ cutEdges H {u} := h4eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          by_cases hβ0 : β u = 0
          · -- `deg = 4, β u = 0`: `l = 2` pairs `(e1, e2)` and `(e3, e4)`, 0 unpaired!
            let pairs : Fin 2 → H.E × H.E := fun k => if k.1 = 0 then (e1, e2) else (e3, e4)
            have hunp_eq : cutEdges H {u} \ (univ.biUnion fun k : Fin 2 => ({(pairs k).1, (pairs k).2} : Finset H.E)) = ∅ := by
              ext e; simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not, h4eq, mem_insert, mem_singleton]
              rintro (rfl | rfl | rfl | rfl)
              · exact ⟨0, Or.inl rfl⟩
              · exact ⟨0, Or.inr rfl⟩
              · exact ⟨1, Or.inl rfl⟩
              · exact ⟨1, Or.inr rfl⟩
            exact hsplit_close pairs
              (fun k => by fin_cases k <;> simp [pairs, he1, he2, he3, he4])
              (fun k => by fin_cases k <;> simp [pairs, h12, h34])
              (fun k1 k2 hne => by
                fin_cases k1 <;> fin_cases k2
                · exact (hne rfl).elim
                · simp [pairs, h13, h14, h23, h24]
                · simp [pairs, h13.symm, h23.symm, h14.symm, h24.symm]
                · exact (hne rfl).elim)
              β hbal (fun _ => true) (by dsimp only; rw [hunp_eq, sum_empty, Int.cast_zero, hβ0]) (by omega)
          · -- `deg = 4, β u ≠ 0`: `l = 1` pair `(e1, e2)`, leaving `{e3, e4}` unpaired!
            let pairs : Fin 1 → H.E × H.E := fun _ => (e1, e2)
            obtain ⟨oUnp, hoUnp⟩ := orient_two_edges H u e3 e4 h34 he3 he4 (β u) hβ0
            have hunp_eq : cutEdges H {u} \ (univ.biUnion fun k : Fin 1 => ({(pairs k).1, (pairs k).2} : Finset H.E)) = {e3, e4} := by
              ext e; simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, pairs, h4eq]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
                · exact (hnot ⟨0, Or.inl rfl⟩).elim
                · exact (hnot ⟨0, Or.inr rfl⟩).elim
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun ⟨_, h⟩ => h.elim h13.symm h23.symm⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun ⟨_, h⟩ => h.elim h14.symm h24.symm⟩
            exact hsplit_close pairs (fun _ => ⟨he1, he2⟩) (fun _ => h12)
              (fun k1 k2 hne => (hne (Subsingleton.elim k1 k2)).elim)
              β hbal oUnp (by dsimp only; rw [hunp_eq]; exact hoUnp) (by omega)
        · -- `deg H u = 5`:
          have hd5 : deg H u = 5 := by omega
          have hd5' : (cutEdges H {u}).card = 5 := hd5
          by_cases hβ0 : β u = 0
          · exact tight_degree_five H hT u hd5 β hbal hβ0
          · -- `deg = 5, β u ≠ 0`: `l = 2` pairs `(e1, e2)`, `(e3, e4)`, leaving `{e5}` unpaired!
            obtain ⟨e1, he1⟩ := card_pos.mp (by omega : 0 < (cutEdges H {u}).card)
            obtain ⟨e2, he2'⟩ := card_pos.mp (by rw [card_erase_of_mem he1]; omega : 0 < ((cutEdges H {u}).erase e1).card)
            have hc3 : (((cutEdges H {u}).erase e1).erase e2).card = 3 := by
              rw [card_erase_of_mem he2', card_erase_of_mem he1]; omega
            obtain ⟨e3, e4, e5, h34, h35, h45, her_eq⟩ := card_eq_three.mp hc3
            have h12 : e1 ≠ e2 := (mem_erase.mp he2').1.symm
            have he2 : e2 ∈ cutEdges H {u} := erase_subset e1 _ he2'
            have h5eq : cutEdges H {u} = {e1, e2, e3, e4, e5} := by
              rw [← insert_erase he1, ← insert_erase he2', her_eq]
            have hmem_er2 : ∀ x ∈ ({e3, e4, e5} : Finset H.E), x ≠ e1 ∧ x ≠ e2 ∧ x ∈ cutEdges H {u} := by
              intro x hx
              have hx' := her_eq ▸ hx
              have hne2 := (mem_erase.mp hx').1
              have hx1 := (mem_erase.mp hx').2
              exact ⟨(mem_erase.mp hx1).1, hne2, (mem_erase.mp hx1).2⟩
            obtain ⟨h31, h32, he3⟩ := hmem_er2 e3 (mem_insert_self _ _)
            obtain ⟨h41, h42, he4⟩ := hmem_er2 e4 (mem_insert_of_mem (mem_insert_self _ _))
            obtain ⟨h51, h52, he5⟩ := hmem_er2 e5 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            let pairs : Fin 2 → H.E × H.E := fun k => if k.1 = 0 then (e1, e2) else (e3, e4)
            obtain ⟨oUnp, hoUnp⟩ := orient_one_edge H u e5 he5 (β u) hβ0
            have hunp_eq : cutEdges H {u} \ (univ.biUnion fun k : Fin 2 => ({(pairs k).1, (pairs k).2} : Finset H.E)) = {e5} := by
              ext e; simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, h5eq]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl | rfl, hnot⟩
                · exact (hnot ⟨0, Or.inl rfl⟩).elim
                · exact (hnot ⟨0, Or.inr rfl⟩).elim
                · exact (hnot ⟨1, Or.inl rfl⟩).elim
                · exact (hnot ⟨1, Or.inr rfl⟩).elim
                · rfl
              · rintro rfl
                refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun ⟨k, hk⟩ => ?_⟩
                fin_cases k
                · exact hk.elim h51 h52
                · exact hk.elim h35.symm h45.symm
            exact hsplit_close pairs
              (fun k => by fin_cases k <;> simp [pairs, he1, he2, he3, he4])
              (fun k => by fin_cases k <;> simp [pairs, h12, h34])
              (fun k1 k2 hne => by
                fin_cases k1 <;> fin_cases k2
                · exact (hne rfl).elim
                · simp [pairs, h31.symm, h41.symm, h32.symm, h42.symm]
                · simp [pairs, h31, h32, h41, h42]
                · exact (hne rfl).elim)
              β hbal oUnp (by dsimp only; rw [hunp_eq, sum_singleton]; exact hoUnp) (by omega)

/-- **Corollary of Jafari Theorem 25:** Every `Z_3`-reduced graph on `n ≥ 5` vertices has at most `3n - 7` edges! -/
theorem reduced_edges_le (G : MGraph) (hred : Z3Reduced G) (hV5 : 5 ≤ Fintype.card G.V) :
    Fintype.card G.E ≤ 3 * Fintype.card G.V - 7 := by
  have hsp := reduced_sparse G hred univ (by rw [card_univ]; omega)
  have hall : innerEdges G univ = univ := by ext e; simp [innerEdges]
  rw [hall, card_univ, card_univ] at hsp
  by_contra hgt
  have hEeq : Fintype.card G.E = 3 * Fintype.card G.V - 6 := by omega
  have hT : Tight G := ⟨reduced_simple G hred, by omega, hEeq, reduced_sparse G hred⟩
  have hZ3 : StronglyZ3Conn G := tight_stronglyZ3 (Fintype.card G.V) hV5 G hT rfl
  -- `induce G univ` is isomorphic to `G`, contradicting `Z3Reduced G`!
  apply hred univ (by rw [card_univ]; omega)
  intro β hbal
  let βG : G.V → ZMod 3 := fun v => β ⟨v, mem_univ v⟩
  have hbalG : Balanced G βG := by
    unfold Balanced βG
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ).symm βG β (fun _ => rfl)).trans hbal
  obtain ⟨o, ho⟩ := hZ3 βG hbalG
  refine ⟨fun e => o e.1, fun v => ?_⟩
  change bdy3 (induce G univ) (fun e => o e.1) v = βG v.1
  rw [← ho v.1]
  unfold bdy3 bdyZ divg
  congr 1
  exact Fintype.sum_equiv
    { toFun := fun e : (induce G univ).E => e.1
      invFun := fun e : G.E => ⟨e, mem_univ _, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => by simp [Subtype.ext_iff]

end JafariPart4B

/- ## Section 5: Base cases (`K_4`, `W_4`, `(5,8)`, `(6,11)`) and `7 ≤ n ≤ 12` induction -/

section Section5_BaseAndInduction

open Finset

/-- A `Z_3`-reduced graph on at least `2` vertices is not strongly `Z_3`-connected. -/
lemma not_stronglyZ3_of_z3Reduced (G : MGraph) (hred : Z3Reduced G)
    (hV2 : 2 ≤ Fintype.card G.V) : ¬ StronglyZ3Conn G := by
  intro hZ3
  apply hred univ (by rw [card_univ]; omega)
  intro β hbal
  let βG : G.V → ZMod 3 := fun v => β ⟨v, mem_univ v⟩
  have hbalG : Balanced G βG :=
    (Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ).symm βG β (fun _ => rfl)).trans hbal
  obtain ⟨o, ho⟩ := hZ3 βG hbalG
  refine ⟨fun e => o e.1, fun v => ?_⟩
  change bdy3 (induce G univ) (fun e => o e.1) v = βG v.1
  rw [← ho v.1]
  unfold bdy3 bdyZ divg
  congr 1
  exact Fintype.sum_equiv
    { toFun := fun e : (induce G univ).E => e.1
      invFun := fun e : G.E => ⟨e, mem_univ _, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => by simp [Subtype.ext_iff]

/-- If a bijective quotient of `G` is `Z_3`-reduced, then `G` itself is `Z_3`-reduced. -/
lemma z3Reduced_of_quotGraph_bij (G : MGraph) {W : Type} [Fintype W] [DecidableEq W]
    (φ : G.V → W) (hbij : Function.Bijective φ) (hQred : Z3Reduced (quotGraph G φ)) :
    Z3Reduced G := by
  classical
  let eφ : G.V ≃ W := Equiv.ofBijective φ hbij
  intro S hS2 hZ3
  let T : Finset W := S.image φ
  have hT2 : 2 ≤ T.card := by rw [card_image_of_injective S hbij.1]; exact hS2
  apply hQred T hT2
  intro βT hbalT
  let eV : (induce G S).V ≃ (induce (quotGraph G φ) T).V :=
    { toFun := fun x => ⟨φ x.1, mem_image_of_mem φ x.2⟩
      invFun := fun y => ⟨eφ.symm y.1, by
        obtain ⟨a, ha, haq⟩ := mem_image.mp y.2
        have : eφ.symm y.1 = a := eφ.injective (by simp [eφ, haq])
        exact this ▸ ha⟩
      left_inv := fun x => Subtype.ext (eφ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eφ.apply_symm_apply y.1) }
  let eE : (induce G S).E ≃ (induce (quotGraph G φ) T).E :=
    { toFun := fun e => ⟨⟨e.1, fun h => G.loopless e.1 (hbij.1 h)⟩,
        mem_image_of_mem φ e.2.1, mem_image_of_mem φ e.2.2⟩
      invFun := fun e => ⟨e.1.1, by
        obtain ⟨a, ha, haq⟩ := mem_image.mp e.2.1
        exact (hbij.1 haq) ▸ ha, by
        obtain ⟨a, ha, haq⟩ := mem_image.mp e.2.2
        exact (hbij.1 haq) ▸ ha⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let βS : (induce G S).V → ZMod 3 := fun x => βT (eV x)
  have hbalS : Balanced (induce G S) βS :=
    (Fintype.sum_equiv eV βS βT fun _ => rfl).trans hbalT
  obtain ⟨oS, hoS⟩ := hZ3 βS hbalS
  refine ⟨fun e => oS (eE.symm e), fun y => ?_⟩
  have hy : y = eV (eV.symm y) := (eV.apply_symm_apply y).symm
  rw [hy]
  change bdy3 (induce (quotGraph G φ) T) (fun e => oS (eE.symm e)) (eV (eV.symm y)) = βS (eV.symm y)
  rw [← hoS (eV.symm y)]
  unfold bdy3 bdyZ divg
  congr 1
  symm
  refine Fintype.sum_equiv eE _ _ fun e => ?_
  dsimp only [eE, eV]
  rw [eE.symm_apply_apply]
  by_cases h1 : G.h e.1 = (eV.symm y).1 <;> by_cases h2 : G.t e.1 = (eV.symm y).1 <;>
    simp [Subtype.ext_iff, hbij.1.eq_iff, h1, h2]

/-- Properties of `splitGraph` with `l = 0` pairs (i.e., vertex deletion `G - u`). -/
lemma splitGraph0_props (G : MGraph) (hsimp : Simple G) (u : G.V) :
    let pairs0 : Fin 0 → G.E × G.E := fun k => Fin.elim0 k
    let G' := splitGraph G hsimp u pairs0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    Fintype.card G'.V = Fintype.card G.V - 1 ∧
    Fintype.card G'.E = Fintype.card G.E - deg G u ∧
    Simple G' ∧
    (Z3Reduced G → Z3Reduced G') := by
  classical
  intro pairs0 G'
  have hV' : Fintype.card G'.V = Fintype.card G.V - 1 := by
    change Fintype.card {w : G.V // w ≠ u} = Fintype.card G.V - 1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hE' : Fintype.card G'.E = Fintype.card G.E - deg G u := by
    have hP := splitGraph_potential G hsimp u pairs0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    unfold potential at hP
    have hVpos : 1 ≤ Fintype.card G.V := Fintype.card_pos_iff.mpr ⟨u⟩
    have hdeg_le : deg G u ≤ Fintype.card G.E := by
      unfold deg; exact (card_le_univ _).trans_eq (card_univ)
    change 3 * (Fintype.card G'.V : ℤ) - (Fintype.card G'.E : ℤ) = _ at hP
    rw [hV'] at hP
    omega
  have hsimp' : Simple G' := by
    intro e1 e2 heq
    cases e1 with
    | inr k => exact Fin.elim0 k
    | inl e1 =>
      cases e2 with
      | inr k => exact Fin.elim0 k
      | inl e2 =>
        have hmap := congrArg (Sym2.map (Subtype.val : {w : G.V // w ≠ u} → G.V)) heq
        simp only [G', splitGraph, Sym2.map_mk] at hmap
        exact congrArg Sum.inl (Subtype.ext (hsimp hmap))
  refine ⟨hV', hE', hsimp', ?_⟩
  intro hred S hS2 hZ3
  let S0 : Finset G.V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS02 : 2 ≤ S0.card := by rw [card_map]; exact hS2
  have hu_notS0 : u ∉ S0 := by intro h; obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2 hw
  apply hred S0 hS02
  intro β0 hbal0
  let eV : (induce G' S).V ≃ (induce G S0).V :=
    { toFun := fun x => ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨⟨y.1, fun h => hu_notS0 (h ▸ y.2)⟩, by
        obtain ⟨w, hw, hwq⟩ := mem_map.mp y.2
        convert hw using 1; exact Subtype.ext hwq.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eE : (induce G' S).E ≃ (induce G S0).E :=
    { toFun := fun e =>
        match h : e.1 with
        | Sum.inl e1 => ⟨e1.1, by
            have h2 := e.2; rw [h] at h2
            exact ⟨mem_map.mpr ⟨_, h2.1, rfl⟩, mem_map.mpr ⟨_, h2.2, rfl⟩⟩⟩
        | Sum.inr k => Fin.elim0 k
      invFun := fun e =>
        have htne : G.t e.1 ≠ u := fun h => hu_notS0 (h ▸ e.2.2)
        have hhne : G.h e.1 ≠ u := fun h => hu_notS0 (h ▸ e.2.1)
        ⟨Sum.inl ⟨e.1, htne, hhne⟩, by
          obtain ⟨vh, hvh, hvheq⟩ := mem_map.mp e.2.1
          obtain ⟨vt, hvt, hvteq⟩ := mem_map.mp e.2.2
          exact ⟨by convert hvh using 1; exact Subtype.ext hvheq.symm,
            by convert hvt using 1; exact Subtype.ext hvteq.symm⟩⟩
      left_inv := fun e => by
        rcases e with ⟨e1 | k, h2⟩
        · rfl
        · exact Fin.elim0 k
      right_inv := fun _ => rfl }
  let βS : (induce G' S).V → ZMod 3 := fun x => β0 (eV x)
  have hbalS : Balanced (induce G' S) βS :=
    (Fintype.sum_equiv eV βS β0 fun _ => rfl).trans hbal0
  obtain ⟨oS, hoS⟩ := hZ3 βS hbalS
  refine ⟨fun e => oS (eE.symm e), fun y => ?_⟩
  have hy : y = eV (eV.symm y) := (eV.apply_symm_apply y).symm
  rw [hy]
  change bdy3 (induce G S0) (fun e => oS (eE.symm e)) (eV (eV.symm y)) = βS (eV.symm y)
  rw [← hoS (eV.symm y)]
  unfold bdy3 bdyZ divg
  dsimp only
  congr 1
  symm
  refine Fintype.sum_equiv eE _ _ fun e => ?_
  rcases e with ⟨e1 | k, h2⟩
  · have hsym : eE.symm (eE ⟨Sum.inl e1, h2⟩) = ⟨Sum.inl e1, h2⟩ := eE.symm_apply_apply _
    rw [hsym]
    have hlh : ((induce G' S).h ⟨Sum.inl e1, h2⟩ = eV.symm y) ↔ G.h e1.1 = (eV.symm y).1.1 := by
      simp [Subtype.ext_iff, G', splitGraph]
    have hlt : ((induce G' S).t ⟨Sum.inl e1, h2⟩ = eV.symm y) ↔ G.t e1.1 = (eV.symm y).1.1 := by
      simp [Subtype.ext_iff, G', splitGraph]
    have hrh : ((induce G S0).h (eE ⟨Sum.inl e1, h2⟩) = eV (eV.symm y)) ↔ G.h e1.1 = (eV.symm y).1.1 := by
      simp [Subtype.ext_iff, eE, eV]
    have hrt : ((induce G S0).t (eE ⟨Sum.inl e1, h2⟩) = eV (eV.symm y)) ↔ G.t e1.1 = (eV.symm y).1.1 := by
      simp [Subtype.ext_iff, eE, eV]
    simp only [hlh, hlt, hrh, hrt]
  · exact Fin.elim0 k

lemma osgn_true : osgn true = 1 := rfl
lemma osgn_false : osgn false = -1 := rfl

/-- Orienting a single edge incident to `u` either INTO `u` (`into = true`) or OUT OF `u` (`into = false`). -/
def intoEdge (G : MGraph) (u : G.V) (e : G.E) (into : Bool) : Bool :=
  if G.h e = u then into else !into

lemma intoEdge_contrib (G : MGraph) (u : G.V) {e : G.E} (he : e ∈ cutEdges G {u})
    (into : Bool) (v : G.V) :
    ((if G.h e = v then osgn (intoEdge G u e into) else 0) -
      (if G.t e = v then osgn (intoEdge G u e into) else 0)) =
    (if v = u then osgn into else 0) - (if v = otherEnd G u e then osgn into else 0) := by
  have he' := (mem_filter.mp he).2
  have hneg : osgn (!into) = - osgn into := by cases into <;> simp [osgn]
  have hite (x : G.V) (c : ℤ) : (if x = v then c else 0) = (if v = x then c else 0) := by
    by_cases h : x = v
    · subst h; simp
    · simp [h, Ne.symm h]
  unfold intoEdge otherEnd
  by_cases hh : G.h e = u
  · have ht : G.t e ≠ u := fun hc => G.loopless e (hc.trans hh.symm)
    simp only [if_neg ht, hh, if_true, hite]
  · have ht : G.t e = u := by by_contra hc; exact he' (by simp [hh, hc])
    simp only [if_neg hh, ht, if_true, hneg, hite]
    by_cases hvu : v = u <;> by_cases hvh : v = G.h e
    · simp only [if_pos hvu, if_pos hvh]; ring
    · simp only [if_pos hvu, if_neg hvh]; ring
    · simp only [if_neg hvu, if_pos hvh]; ring
    · simp only [if_neg hvu, if_neg hvh]

/-- Every simple `(4, 6)` graph (`K_4`) realizes every nonzero balanced `Z_3`-boundary. -/
lemma k4_feasible_of_ne_zero (H : MGraph) (hsimp : Simple H)
    (hV4 : Fintype.card H.V = 4) (hE6 : Fintype.card H.E = 6)
    (β : H.V → ZMod 3) (hbal : Balanced H β) (hne0 : β ≠ 0) :
    Feasible H β := by
  classical
  have hrim3 : ∀ b0 b1 b2 : ZMod 3, b0 + b1 + b2 ≠ 0 →
      ∃ x0 x1 x2 : Bool,
        b0 + (osgn x0 : ZMod 3) - (osgn x2 : ZMod 3) ≠ 0 ∧
        b1 + (osgn x1 : ZMod 3) - (osgn x0 : ZMod 3) ≠ 0 ∧
        b2 + (osgn x2 : ZMod 3) - (osgn x1 : ZMod 3) ≠ 0 := by decide
  have hosgn_zmod : ∀ z : ZMod 3, z ≠ 0 → (osgn (decide (z = 1)) : ZMod 3) = z := by decide
  have hex_hub : ∃ hub : H.V, β hub ≠ 0 := by
    by_contra! h0; exact hne0 (funext h0)
  obtain ⟨hub, hβhub⟩ := hex_hub
  have her_card : ((univ : Finset H.V).erase hub).card = 3 := by
    rw [card_erase_of_mem (mem_univ hub), card_univ, hV4]
  obtain ⟨v0, v1, v2, hv01, hv02, hv12, her_eq⟩ := card_eq_three.mp her_card
  have hv_ne_hub : v0 ≠ hub ∧ v1 ≠ hub ∧ v2 ≠ hub := by
    have h0 : v0 ∈ (univ : Finset H.V).erase hub := her_eq ▸ mem_insert_self _ _
    have h1 : v1 ∈ (univ : Finset H.V).erase hub := her_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have h2 : v2 ∈ (univ : Finset H.V).erase hub := her_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨(mem_erase.mp h0).1, (mem_erase.mp h1).1, (mem_erase.mp h2).1⟩
  have hV_univ : (univ : Finset H.V) = {v0, v1, v2, hub} := by
    rw [← insert_erase (mem_univ hub), her_eq]
    ext x; simp [or_comm, or_left_comm]
  -- Every unordered pair of distinct vertices is an edge of `H` (since `|E| = 6 = C(4, 2)`).
  let edgePairs : Finset (Finset H.V) := univ.image fun e : H.E => ({H.t e, H.h e} : Finset H.V)
  have hedgePairs_sub : edgePairs ⊆ (univ : Finset H.V).powersetCard 2 := by
    intro P hP; obtain ⟨e, _, rfl⟩ := mem_image.mp hP
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair (H.loopless e)⟩
  have hedgePairs_card : edgePairs.card = 6 := by
    rw [card_image_of_injective]
    · rw [card_univ, hE6]
    · intro e1 e2 heq
      dsimp only at heq
      apply hsimp
      have ht1 : H.t e1 ∈ ({H.t e2, H.h e2} : Finset H.V) := heq ▸ mem_insert_self _ _
      have hh1 : H.h e1 ∈ ({H.t e2, H.h e2} : Finset H.V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [Sym2.eq_iff]
      rcases mem_insert.mp ht1 with h1 | h1
      · rcases mem_insert.mp hh1 with h2 | h2
        · exact (H.loopless e1 (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
      · rcases mem_insert.mp hh1 with h2 | h2
        · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
        · exact (H.loopless e1 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  have hedgePairs_eq : edgePairs = (univ : Finset H.V).powersetCard 2 := by
    apply eq_of_subset_of_card_le hedgePairs_sub
    rw [card_powersetCard, card_univ, hV4, hedgePairs_card]; decide
  have hadj : ∀ a b : H.V, a ≠ b → ∃ e : H.E, (H.t e = a ∧ H.h e = b) ∨ (H.t e = b ∧ H.h e = a) := by
    intro a b hab
    have hmem : ({a, b} : Finset H.V) ∈ edgePairs := by
      rw [hedgePairs_eq]; exact mem_powersetCard.mpr ⟨subset_univ _, card_pair hab⟩
    obtain ⟨e, _, heq⟩ := mem_image.mp hmem
    have ht : H.t e ∈ ({a, b} : Finset H.V) := heq ▸ mem_insert_self _ _
    have hh : H.h e ∈ ({a, b} : Finset H.V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp ht with h1 | h1
    · rcases mem_insert.mp hh with h2 | h2
      · exact (H.loopless e (h1.trans h2.symm)).elim
      · exact ⟨e, Or.inl ⟨h1, mem_singleton.mp h2⟩⟩
    · rcases mem_insert.mp hh with h2 | h2
      · exact ⟨e, Or.inr ⟨mem_singleton.mp h1, h2⟩⟩
      · exact (H.loopless e ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  obtain ⟨r0, hr0⟩ := hadj v0 v1 hv01
  obtain ⟨r1, hr1⟩ := hadj v1 v2 hv12
  obtain ⟨r2, hr2⟩ := hadj v2 v0 hv02.symm
  obtain ⟨s0, hs0⟩ := hadj hub v0 hv_ne_hub.1.symm
  obtain ⟨s1, hs1⟩ := hadj hub v1 hv_ne_hub.2.1.symm
  obtain ⟨s2, hs2⟩ := hadj hub v2 hv_ne_hub.2.2.symm
  have hsum_rim : β v0 + β v1 + β v2 ≠ 0 := by
    have h4not : v0 ∉ ({v1, v2, hub} : Finset H.V) ∧ v1 ∉ ({v2, hub} : Finset H.V) ∧
        v2 ∉ ({hub} : Finset H.V) := by
      simp [hv01, hv02, hv12, hv_ne_hub.1, hv_ne_hub.2.1, hv_ne_hub.2.2]
    have hsum : ∑ w : H.V, β w = 0 := hbal
    rw [hV_univ, sum_insert h4not.1, sum_insert h4not.2.1, sum_insert h4not.2.2, sum_singleton] at hsum
    intro h0; apply hβhub; linear_combination hsum - h0
  obtain ⟨x0, x1, x2, hx0, hx1, hx2⟩ := hrim3 (β v0) (β v1) (β v2) hsum_rim
  let sv0 : ZMod 3 := β v0 + (osgn x0 : ZMod 3) - (osgn x2 : ZMod 3)
  let sv1 : ZMod 3 := β v1 + (osgn x1 : ZMod 3) - (osgn x0 : ZMod 3)
  let sv2 : ZMod 3 := β v2 + (osgn x2 : ZMod 3) - (osgn x1 : ZMod 3)
  let y0 : Bool := decide (sv0 = 1)
  let y1 : Bool := decide (sv1 = 1)
  let y2 : Bool := decide (sv2 = 1)
  let dir (e : H.E) (a b : H.V) (val : Bool) : Bool :=
    if H.t e = a ∧ H.h e = b then val else !val
  have hcontrib : ∀ (e : H.E) (a b : H.V) (val : Bool),
      ((H.t e = a ∧ H.h e = b) ∨ (H.t e = b ∧ H.h e = a)) → a ≠ b →
      ∀ v : H.V,
        ((if H.h e = v then osgn (dir e a b val) else 0) -
          (if H.t e = v then osgn (dir e a b val) else 0)) =
        (if v = b then osgn val else 0) - (if v = a then osgn val else 0) := by
    intro e a b val hor hab v
    have hite (x : H.V) (c : ℤ) : (if x = v then c else 0) = (if v = x then c else 0) := by
      by_cases h : x = v
      · subst h; simp
      · simp [h, Ne.symm h]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : dir e a b val = val := by simp [dir, h1, h2]
      rw [hd, h1, h2]; simp only [hite]
    · have hd : dir e a b val = !val := by
        have hnot : ¬ (H.t e = a ∧ H.h e = b) := fun h => hab (h.1.symm.trans h1)
        simp [dir, hnot]
      have hneg : osgn (!val) = - osgn val := by cases val <;> simp [osgn]
      rw [hd, hneg, h1, h2]; simp only [hite]
      by_cases hva : v = a <;> by_cases hvb : v = b
      · exact (hab (hva.symm.trans hvb)).elim
      · simp only [if_pos hva, if_neg hvb]; ring
      · simp only [if_neg hva, if_pos hvb]; ring
      · simp only [if_neg hva, if_neg hvb]
  have hne_end : ∀ (e1 e2 : H.E) (a b c d : H.V),
      ((H.t e1 = a ∧ H.h e1 = b) ∨ (H.t e1 = b ∧ H.h e1 = a)) →
      ((H.t e2 = c ∧ H.h e2 = d) ∨ (H.t e2 = d ∧ H.h e2 = c)) →
      ((a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) → e1 ≠ e2 := by
    intro e1 e2 a b c d h1 h2 hne heq
    subst heq
    have hpeq : ({a, b} : Finset H.V) = {c, d} := by
      rcases h1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
        simp [← ht1, ← hh1, ← ht2, ← hh2, pair_comm]
    rcases hne with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
    · rcases mem_insert.mp (hpeq ▸ mem_insert_self a {b}) with rfl | h'
      · exact ha1 rfl
      · exact ha2 (mem_singleton.mp h')
    · rcases mem_insert.mp (hpeq ▸ mem_insert_of_mem (mem_singleton_self b)) with rfl | h'
      · exact hb1 rfl
      · exact hb2 (mem_singleton.mp h')
  have h6dist :
      r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ s0 ∧ r0 ≠ s1 ∧ r0 ≠ s2 ∧
      r1 ≠ r2 ∧ r1 ≠ s0 ∧ r1 ≠ s1 ∧ r1 ≠ s2 ∧
      r2 ≠ s0 ∧ r2 ≠ s1 ∧ r2 ≠ s2 ∧
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hne_end _ _ _ _ _ _ hr0 hr1 (Or.inl ⟨hv01, hv02⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hr2 (Or.inr ⟨hv12, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hs0 (Or.inr ⟨hv_ne_hub.2.1, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hs1 (Or.inl ⟨hv_ne_hub.1, hv01⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hs2 (Or.inl ⟨hv_ne_hub.1, hv02⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hr2 (Or.inl ⟨hv12, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hs0 (Or.inl ⟨hv_ne_hub.2.1, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hs1 (Or.inr ⟨hv_ne_hub.2.2, hv12.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hs2 (Or.inl ⟨hv_ne_hub.2.1, hv12⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hs0 (Or.inl ⟨hv_ne_hub.2.2, hv02.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hs1 (Or.inl ⟨hv_ne_hub.2.2, hv12.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hs2 (Or.inr ⟨hv_ne_hub.1, hv02⟩)
    · exact hne_end _ _ _ _ _ _ hs0 hs1 (Or.inr ⟨hv_ne_hub.1, hv01⟩)
    · exact hne_end _ _ _ _ _ _ hs0 hs2 (Or.inr ⟨hv_ne_hub.1, hv02⟩)
    · exact hne_end _ _ _ _ _ _ hs1 hs2 (Or.inr ⟨hv_ne_hub.2.1, hv12⟩)
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := h6dist
  have hE_univ : (univ : Finset H.E) = {r0, r1, r2, s0, s1, s2} := by
    symm; apply eq_of_subset_of_card_le (subset_univ _)
    have hnot : r0 ∉ ({r1, r2, s0, s1, s2} : Finset H.E) ∧ r1 ∉ ({r2, s0, s1, s2} : Finset H.E) ∧
        r2 ∉ ({s0, s1, s2} : Finset H.E) ∧ s0 ∉ ({s1, s2} : Finset H.E) ∧ s1 ∉ ({s2} : Finset H.E) := by
      simp [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    rw [card_insert_of_notMem hnot.1, card_insert_of_notMem hnot.2.1, card_insert_of_notMem hnot.2.2.1,
      card_insert_of_notMem hnot.2.2.2.1, card_insert_of_notMem hnot.2.2.2.2, card_singleton, card_univ, hE6]
  let o : H.E → Bool := fun e =>
    if e = r0 then dir r0 v0 v1 x0
    else if e = r1 then dir r1 v1 v2 x1
    else if e = r2 then dir r2 v2 v0 x2
    else if e = s0 then dir s0 hub v0 y0
    else if e = s1 then dir s1 hub v1 y1
    else dir s2 hub v2 y2
  have hbdy : ∀ w : H.V,
      bdyZ H o w =
        ((if w = v1 then osgn x0 else 0) - (if w = v0 then osgn x0 else 0)) +
        ((if w = v2 then osgn x1 else 0) - (if w = v1 then osgn x1 else 0)) +
        ((if w = v0 then osgn x2 else 0) - (if w = v2 then osgn x2 else 0)) +
        ((if w = v0 then osgn y0 else 0) - (if w = hub then osgn y0 else 0)) +
        ((if w = v1 then osgn y1 else 0) - (if w = hub then osgn y1 else 0)) +
        ((if w = v2 then osgn y2 else 0) - (if w = hub then osgn y2 else 0)) := by
    intro w
    unfold bdyZ divg
    dsimp only
    have hnot : r0 ∉ ({r1, r2, s0, s1, s2} : Finset H.E) ∧ r1 ∉ ({r2, s0, s1, s2} : Finset H.E) ∧
        r2 ∉ ({s0, s1, s2} : Finset H.E) ∧ s0 ∉ ({s1, s2} : Finset H.E) ∧ s1 ∉ ({s2} : Finset H.E) := by
      simp [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    rw [hE_univ, sum_insert hnot.1, sum_insert hnot.2.1, sum_insert hnot.2.2.1,
      sum_insert hnot.2.2.2.1, sum_insert hnot.2.2.2.2, sum_singleton]
    have hf0 : o r0 = dir r0 v0 v1 x0 := by simp [o]
    have hf1 : o r1 = dir r1 v1 v2 x1 := by simp [o, h01.symm]
    have hf2 : o r2 = dir r2 v2 v0 x2 := by simp [o, h02.symm, h12.symm]
    have hf3 : o s0 = dir s0 hub v0 y0 := by simp [o, h03.symm, h13.symm, h23.symm]
    have hf4 : o s1 = dir s1 hub v1 y1 := by simp [o, h04.symm, h14.symm, h24.symm, h34.symm]
    have hf5 : o s2 = dir s2 hub v2 y2 := by simp [o, h05.symm, h15.symm, h25.symm, h35.symm, h45.symm]
    rw [hf0, hf1, hf2, hf3, hf4, hf5,
      hcontrib r0 v0 v1 x0 hr0 hv01 w,
      hcontrib r1 v1 v2 x1 hr1 hv12 w,
      hcontrib r2 v2 v0 x2 hr2 hv02.symm w,
      hcontrib s0 hub v0 y0 hs0 hv_ne_hub.1.symm w,
      hcontrib s1 hub v1 y1 hs1 hv_ne_hub.2.1.symm w,
      hcontrib s2 hub v2 y2 hs2 hv_ne_hub.2.2.symm w]
    ring
  have hok0 : bdy3 H o v0 = β v0 := by
    unfold bdy3; rw [hbdy v0]
    simp only [if_true, if_neg hv01, if_neg hv02, if_neg hv_ne_hub.1]
    push_cast; rw [hosgn_zmod sv0 hx0]; unfold sv0; ring
  have hok1 : bdy3 H o v1 = β v1 := by
    unfold bdy3; rw [hbdy v1]
    simp only [if_true, if_neg hv01.symm, if_neg hv12, if_neg hv_ne_hub.2.1]
    push_cast; rw [hosgn_zmod sv1 hx1]; unfold sv1; ring
  have hok2 : bdy3 H o v2 = β v2 := by
    unfold bdy3; rw [hbdy v2]
    simp only [if_true, if_neg hv02.symm, if_neg hv12.symm, if_neg hv_ne_hub.2.2]
    push_cast; rw [hosgn_zmod sv2 hx2]; unfold sv2; ring
  have hokh : bdy3 H o hub = β hub := by
    have hsum1 : ∑ w : H.V, bdy3 H o w = 0 := by
      unfold bdy3 bdyZ; rw [← Int.cast_sum, divg_sum_univ H, Int.cast_zero]
    have hsum2 : ∑ w : H.V, β w = 0 := hbal
    have h4not : v0 ∉ ({v1, v2, hub} : Finset H.V) ∧ v1 ∉ ({v2, hub} : Finset H.V) ∧
        v2 ∉ ({hub} : Finset H.V) := by
      simp [hv01, hv02, hv12, hv_ne_hub.1, hv_ne_hub.2.1, hv_ne_hub.2.2]
    rw [hV_univ, sum_insert h4not.1, sum_insert h4not.2.1, sum_insert h4not.2.2, sum_singleton] at hsum1 hsum2
    rw [hok0, hok1, hok2] at hsum1
    linear_combination hsum1 - hsum2
  refine ⟨o, fun w => ?_⟩
  have hw : w ∈ ({v0, v1, v2, hub} : Finset H.V) := hV_univ ▸ mem_univ w
  rcases mem_insert.mp hw with rfl | hw1
  · exact hok0
  · rcases mem_insert.mp hw1 with rfl | hw2
    · exact hok1
    · rcases mem_insert.mp hw2 with rfl | hw3
      · exact hok2
      · rw [mem_singleton.mp hw3]; exact hokh

/-- Any graph containing a spanning wheel `W_4` on 5 vertices is strongly `Z_3`-connected. -/
lemma wheel4_stronglyZ3 (H : MGraph)
    (v0 v1 v2 v3 hub : H.V)
    (hdist : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ hub ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ hub ∧
      v2 ≠ v3 ∧ v2 ≠ hub ∧ v3 ≠ hub)
    (hV_univ : (univ : Finset H.V) = {v0, v1, v2, v3, hub})
    (r0 r1 r2 r3 s0 s1 s2 s3 : H.E)
    (hr0 : (H.t r0 = v0 ∧ H.h r0 = v1) ∨ (H.t r0 = v1 ∧ H.h r0 = v0))
    (hr1 : (H.t r1 = v1 ∧ H.h r1 = v2) ∨ (H.t r1 = v2 ∧ H.h r1 = v1))
    (hr2 : (H.t r2 = v2 ∧ H.h r2 = v3) ∨ (H.t r2 = v3 ∧ H.h r2 = v2))
    (hr3 : (H.t r3 = v3 ∧ H.h r3 = v0) ∨ (H.t r3 = v0 ∧ H.h r3 = v3))
    (hs0 : (H.t s0 = hub ∧ H.h s0 = v0) ∨ (H.t s0 = v0 ∧ H.h s0 = hub))
    (hs1 : (H.t s1 = hub ∧ H.h s1 = v1) ∨ (H.t s1 = v1 ∧ H.h s1 = hub))
    (hs2 : (H.t s2 = hub ∧ H.h s2 = v2) ∨ (H.t s2 = v2 ∧ H.h s2 = hub))
    (hs3 : (H.t s3 = hub ∧ H.h s3 = v3) ∨ (H.t s3 = v3 ∧ H.h s3 = hub)) :
    StronglyZ3Conn H := by
  classical
  have hrim : ∀ b0 b1 b2 b3 : ZMod 3,
      ∃ x0 x1 x2 x3 : Bool,
        b0 + (osgn x0 : ZMod 3) - (osgn x3 : ZMod 3) ≠ 0 ∧
        b1 + (osgn x1 : ZMod 3) - (osgn x0 : ZMod 3) ≠ 0 ∧
        b2 + (osgn x2 : ZMod 3) - (osgn x1 : ZMod 3) ≠ 0 ∧
        b3 + (osgn x3 : ZMod 3) - (osgn x2 : ZMod 3) ≠ 0 := by decide
  have hosgn_zmod : ∀ z : ZMod 3, z ≠ 0 → (osgn (decide (z = 1)) : ZMod 3) = z := by decide
  obtain ⟨hv01, hv02, hv03, hv0h, hv12, hv13, hv1h, hv23, hv2h, hv3h⟩ := hdist
  let W8 : Finset H.E := {r0, r1, r2, r3, s0, s1, s2, s3}
  refine stronglyZ3_subEdges_mono H W8 ?_
  intro β hbal
  obtain ⟨x0, x1, x2, x3, hx0, hx1, hx2, hx3⟩ := hrim (β v0) (β v1) (β v2) (β v3)
  let sv0 : ZMod 3 := β v0 + (osgn x0 : ZMod 3) - (osgn x3 : ZMod 3)
  let sv1 : ZMod 3 := β v1 + (osgn x1 : ZMod 3) - (osgn x0 : ZMod 3)
  let sv2 : ZMod 3 := β v2 + (osgn x2 : ZMod 3) - (osgn x1 : ZMod 3)
  let sv3 : ZMod 3 := β v3 + (osgn x3 : ZMod 3) - (osgn x2 : ZMod 3)
  let y0 : Bool := decide (sv0 = 1)
  let y1 : Bool := decide (sv1 = 1)
  let y2 : Bool := decide (sv2 = 1)
  let y3 : Bool := decide (sv3 = 1)
  let dir (e : H.E) (a b : H.V) (val : Bool) : Bool :=
    if H.t e = a ∧ H.h e = b then val else !val
  have hcontrib : ∀ (e : H.E) (a b : H.V) (val : Bool),
      ((H.t e = a ∧ H.h e = b) ∨ (H.t e = b ∧ H.h e = a)) → a ≠ b →
      ∀ v : H.V,
        ((if H.h e = v then osgn (dir e a b val) else 0) -
          (if H.t e = v then osgn (dir e a b val) else 0)) =
        (if v = b then osgn val else 0) - (if v = a then osgn val else 0) := by
    intro e a b val hor hab v
    have hite (x : H.V) (c : ℤ) : (if x = v then c else 0) = (if v = x then c else 0) := by
      by_cases h : x = v
      · subst h; simp
      · simp [h, Ne.symm h]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : dir e a b val = val := by simp [dir, h1, h2]
      rw [hd, h1, h2]; simp only [hite]
    · have hd : dir e a b val = !val := by
        have hnot : ¬ (H.t e = a ∧ H.h e = b) := fun h => hab (h.1.symm.trans h1)
        simp [dir, hnot]
      have hneg : osgn (!val) = - osgn val := by cases val <;> simp [osgn]
      rw [hd, hneg, h1, h2]; simp only [hite]
      by_cases hva : v = a <;> by_cases hvb : v = b
      · exact (hab (hva.symm.trans hvb)).elim
      · simp only [if_pos hva, if_neg hvb]; ring
      · simp only [if_neg hva, if_pos hvb]; ring
      · simp only [if_neg hva, if_neg hvb]
  have hne_end : ∀ (e1 e2 : H.E) (a b c d : H.V),
      ((H.t e1 = a ∧ H.h e1 = b) ∨ (H.t e1 = b ∧ H.h e1 = a)) →
      ((H.t e2 = c ∧ H.h e2 = d) ∨ (H.t e2 = d ∧ H.h e2 = c)) →
      ((a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) → e1 ≠ e2 := by
    intro e1 e2 a b c d h1 h2 hne heq
    subst heq
    have hpeq : ({a, b} : Finset H.V) = {c, d} := by
      rcases h1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
        simp [← ht1, ← hh1, ← ht2, ← hh2, pair_comm]
    rcases hne with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
    · rcases mem_insert.mp (hpeq ▸ mem_insert_self a {b}) with rfl | h'
      · exact ha1 rfl
      · exact ha2 (mem_singleton.mp h')
    · rcases mem_insert.mp (hpeq ▸ mem_insert_of_mem (mem_singleton_self b)) with rfl | h'
      · exact hb1 rfl
      · exact hb2 (mem_singleton.mp h')
  have h8dist :
      r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r0 ≠ s0 ∧ r0 ≠ s1 ∧ r0 ≠ s2 ∧ r0 ≠ s3 ∧
      r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ s0 ∧ r1 ≠ s1 ∧ r1 ≠ s2 ∧ r1 ≠ s3 ∧
      r2 ≠ r3 ∧ r2 ≠ s0 ∧ r2 ≠ s1 ∧ r2 ≠ s2 ∧ r2 ≠ s3 ∧
      r3 ≠ s0 ∧ r3 ≠ s1 ∧ r3 ≠ s2 ∧ r3 ≠ s3 ∧
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hne_end _ _ _ _ _ _ hr0 hr1 (Or.inl ⟨hv01, hv02⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hr2 (Or.inl ⟨hv02, hv03⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hr3 (Or.inr ⟨hv13, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hs0 (Or.inr ⟨hv1h, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hs1 (Or.inl ⟨hv0h, hv01⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hs2 (Or.inl ⟨hv0h, hv02⟩)
    · exact hne_end _ _ _ _ _ _ hr0 hs3 (Or.inl ⟨hv0h, hv03⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hr2 (Or.inl ⟨hv12, hv13⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hr3 (Or.inl ⟨hv13, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hs0 (Or.inl ⟨hv1h, hv01.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hs1 (Or.inr ⟨hv2h, hv12.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hs2 (Or.inl ⟨hv1h, hv12⟩)
    · exact hne_end _ _ _ _ _ _ hr1 hs3 (Or.inl ⟨hv1h, hv13⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hr3 (Or.inl ⟨hv23, hv02.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hs0 (Or.inl ⟨hv2h, hv02.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hs1 (Or.inl ⟨hv2h, hv12.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hs2 (Or.inr ⟨hv3h, hv23.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr2 hs3 (Or.inl ⟨hv2h, hv23⟩)
    · exact hne_end _ _ _ _ _ _ hr3 hs0 (Or.inl ⟨hv3h, hv03.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr3 hs1 (Or.inl ⟨hv3h, hv13.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr3 hs2 (Or.inl ⟨hv3h, hv23.symm⟩)
    · exact hne_end _ _ _ _ _ _ hr3 hs3 (Or.inr ⟨hv0h, hv03⟩)
    · exact hne_end _ _ _ _ _ _ hs0 hs1 (Or.inr ⟨hv0h, hv01⟩)
    · exact hne_end _ _ _ _ _ _ hs0 hs2 (Or.inr ⟨hv0h, hv02⟩)
    · exact hne_end _ _ _ _ _ _ hs0 hs3 (Or.inr ⟨hv0h, hv03⟩)
    · exact hne_end _ _ _ _ _ _ hs1 hs2 (Or.inr ⟨hv1h, hv12⟩)
    · exact hne_end _ _ _ _ _ _ hs1 hs3 (Or.inr ⟨hv1h, hv13⟩)
    · exact hne_end _ _ _ _ _ _ hs2 hs3 (Or.inr ⟨hv2h, hv23⟩)
  let oW : (subEdges H W8).E → Bool := fun e =>
    if e.1 = r0 then dir r0 v0 v1 x0
    else if e.1 = r1 then dir r1 v1 v2 x1
    else if e.1 = r2 then dir r2 v2 v3 x2
    else if e.1 = r3 then dir r3 v3 v0 x3
    else if e.1 = s0 then dir s0 hub v0 y0
    else if e.1 = s1 then dir s1 hub v1 y1
    else if e.1 = s2 then dir s2 hub v2 y2
    else dir s3 hub v3 y3
  have hbdy_formula : ∀ w : H.V,
      bdyZ (subEdges H W8) oW w =
        ((if w = v1 then osgn x0 else 0) - (if w = v0 then osgn x0 else 0)) +
        ((if w = v2 then osgn x1 else 0) - (if w = v1 then osgn x1 else 0)) +
        ((if w = v3 then osgn x2 else 0) - (if w = v2 then osgn x2 else 0)) +
        ((if w = v0 then osgn x3 else 0) - (if w = v3 then osgn x3 else 0)) +
        ((if w = v0 then osgn y0 else 0) - (if w = hub then osgn y0 else 0)) +
        ((if w = v1 then osgn y1 else 0) - (if w = hub then osgn y1 else 0)) +
        ((if w = v2 then osgn y2 else 0) - (if w = hub then osgn y2 else 0)) +
        ((if w = v3 then osgn y3 else 0) - (if w = hub then osgn y3 else 0)) := by
    intro w
    unfold bdyZ divg
    let f : H.E → ℤ := fun e =>
      if h : e ∈ W8 then
        (if H.h e = w then osgn (oW ⟨e, h⟩) else 0) - (if H.t e = w then osgn (oW ⟨e, h⟩) else 0)
      else 0
    have hsum_eq : (∑ e : (subEdges H W8).E,
        ((if H.h e.1 = w then osgn (oW e) else 0) - (if H.t e.1 = w then osgn (oW e) else 0))) =
        ∑ e ∈ W8, f e := by
      rw [← sum_coe_sort W8 f]
      exact sum_congr rfl fun e _ => by simp [f, e.2]
    rw [hsum_eq]
    obtain ⟨h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17, h23, h24, h25, h26,
      h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67⟩ := h8dist
    have hnot : r0 ∉ ({r1, r2, r3, s0, s1, s2, s3} : Finset H.E) ∧
        r1 ∉ ({r2, r3, s0, s1, s2, s3} : Finset H.E) ∧
        r2 ∉ ({r3, s0, s1, s2, s3} : Finset H.E) ∧
        r3 ∉ ({s0, s1, s2, s3} : Finset H.E) ∧
        s0 ∉ ({s1, s2, s3} : Finset H.E) ∧
        s1 ∉ ({s2, s3} : Finset H.E) ∧
        s2 ∉ ({s3} : Finset H.E) := by
      simp [h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17, h23, h24, h25, h26,
        h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67]
    unfold W8
    rw [sum_insert hnot.1, sum_insert hnot.2.1, sum_insert hnot.2.2.1, sum_insert hnot.2.2.2.1,
      sum_insert hnot.2.2.2.2.1, sum_insert hnot.2.2.2.2.2.1, sum_insert hnot.2.2.2.2.2.2,
      sum_singleton]
    have hf0 : f r0 = (if w = v1 then osgn x0 else 0) - (if w = v0 then osgn x0 else 0) := by
      have : r0 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_true]; exact hcontrib r0 v0 v1 x0 hr0 hv01 w
    have hf1 : f r1 = (if w = v2 then osgn x1 else 0) - (if w = v1 then osgn x1 else 0) := by
      have : r1 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h01.symm, if_true]; exact hcontrib r1 v1 v2 x1 hr1 hv12 w
    have hf2 : f r2 = (if w = v3 then osgn x2 else 0) - (if w = v2 then osgn x2 else 0) := by
      have : r2 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h02.symm, if_neg h12.symm, if_true]
      exact hcontrib r2 v2 v3 x2 hr2 hv23 w
    have hf3 : f r3 = (if w = v0 then osgn x3 else 0) - (if w = v3 then osgn x3 else 0) := by
      have : r3 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h03.symm, if_neg h13.symm, if_neg h23.symm, if_true]
      exact hcontrib r3 v3 v0 x3 hr3 hv03.symm w
    have hf4 : f s0 = (if w = v0 then osgn y0 else 0) - (if w = hub then osgn y0 else 0) := by
      have : s0 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h04.symm, if_neg h14.symm, if_neg h24.symm,
        if_neg h34.symm, if_true]; exact hcontrib s0 hub v0 y0 hs0 hv0h.symm w
    have hf5 : f s1 = (if w = v1 then osgn y1 else 0) - (if w = hub then osgn y1 else 0) := by
      have : s1 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h05.symm, if_neg h15.symm, if_neg h25.symm,
        if_neg h35.symm, if_neg h45.symm, if_true]; exact hcontrib s1 hub v1 y1 hs1 hv1h.symm w
    have hf6 : f s2 = (if w = v2 then osgn y2 else 0) - (if w = hub then osgn y2 else 0) := by
      have : s2 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h06.symm, if_neg h16.symm, if_neg h26.symm,
        if_neg h36.symm, if_neg h46.symm, if_neg h56.symm, if_true]
      exact hcontrib s2 hub v2 y2 hs2 hv2h.symm w
    have hf7 : f s3 = (if w = v3 then osgn y3 else 0) - (if w = hub then osgn y3 else 0) := by
      have : s3 ∈ W8 := by simp [W8]
      simp only [f, dif_pos this, oW, if_neg h07.symm, if_neg h17.symm, if_neg h27.symm,
        if_neg h37.symm, if_neg h47.symm, if_neg h57.symm, if_neg h67.symm]
      exact hcontrib s3 hub v3 y3 hs3 hv3h.symm w
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]; ring
  have hok0 : bdy3 (subEdges H W8) oW v0 = β v0 := by
    unfold bdy3; rw [hbdy_formula v0]
    simp only [if_true, if_neg hv01, if_neg hv02, if_neg hv03, if_neg hv0h]
    push_cast; rw [hosgn_zmod sv0 hx0]; unfold sv0; ring
  have hok1 : bdy3 (subEdges H W8) oW v1 = β v1 := by
    unfold bdy3; rw [hbdy_formula v1]
    simp only [if_true, if_neg hv01.symm, if_neg hv12, if_neg hv13, if_neg hv1h]
    push_cast; rw [hosgn_zmod sv1 hx1]; unfold sv1; ring
  have hok2 : bdy3 (subEdges H W8) oW v2 = β v2 := by
    unfold bdy3; rw [hbdy_formula v2]
    simp only [if_true, if_neg hv02.symm, if_neg hv12.symm, if_neg hv23, if_neg hv2h]
    push_cast; rw [hosgn_zmod sv2 hx2]; unfold sv2; ring
  have hok3 : bdy3 (subEdges H W8) oW v3 = β v3 := by
    unfold bdy3; rw [hbdy_formula v3]
    simp only [if_true, if_neg hv03.symm, if_neg hv13.symm, if_neg hv23.symm, if_neg hv3h]
    push_cast; rw [hosgn_zmod sv3 hx3]; unfold sv3; ring
  have hokh : bdy3 (subEdges H W8) oW hub = β hub := by
    have hsum1 : ∑ w : H.V, bdy3 (subEdges H W8) oW w = 0 := by
      unfold bdy3 bdyZ; rw [← Int.cast_sum, divg_sum_univ (subEdges H W8), Int.cast_zero]
    have hsum2 : ∑ w : H.V, β w = 0 := hbal
    have h5not : v0 ∉ ({v1, v2, v3, hub} : Finset H.V) ∧ v1 ∉ ({v2, v3, hub} : Finset H.V) ∧
        v2 ∉ ({v3, hub} : Finset H.V) ∧ v3 ∉ ({hub} : Finset H.V) := by
      simp [hv01, hv02, hv03, hv0h, hv12, hv13, hv1h, hv23, hv2h, hv3h]
    rw [hV_univ, sum_insert h5not.1, sum_insert h5not.2.1, sum_insert h5not.2.2.1,
      sum_insert h5not.2.2.2, sum_singleton] at hsum1 hsum2
    rw [hok0, hok1, hok2, hok3] at hsum1
    linear_combination hsum1 - hsum2
  refine ⟨oW, fun w => ?_⟩
  have hw : w ∈ ({v0, v1, v2, v3, hub} : Finset H.V) := hV_univ ▸ mem_univ w
  rcases mem_insert.mp hw with rfl | hw1
  · exact hok0
  · rcases mem_insert.mp hw1 with rfl | hw2
    · exact hok1
    · rcases mem_insert.mp hw2 with rfl | hw3
      · exact hok2
      · rcases mem_insert.mp hw3 with rfl | hw4
        · exact hok3
        · rw [mem_singleton.mp hw4]; exact hokh

/-- Every `Z_3`-reduced `(5, 8)` graph has at most two infeasible balanced boundaries, forming an
opposite pair `±γ`. -/
lemma five_eight_infeasible_pair (G : MGraph) (hred : Z3Reduced G)
    (hV5 : Fintype.card G.V = 5) (hE8 : Fintype.card G.E = 8) :
    ∃ γ : G.V → ZMod 3, ∀ β : G.V → ZMod 3, Balanced G β → ¬ Feasible G β → β = γ ∨ β = -γ := by
  classical
  have hsimp : Simple G := reduced_simple G hred
  let edgePairs : Finset (Finset G.V) := univ.image fun e : G.E => ({G.t e, G.h e} : Finset G.V)
  have hedgePairs_sub : edgePairs ⊆ (univ : Finset G.V).powersetCard 2 := by
    intro P hP; obtain ⟨e, _, rfl⟩ := mem_image.mp hP
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair (G.loopless e)⟩
  have hedgePairs_card : edgePairs.card = 8 := by
    rw [card_image_of_injective]
    · rw [card_univ, hE8]
    · intro e1 e2 heq
      dsimp only at heq
      apply hsimp
      have ht1 : G.t e1 ∈ ({G.t e2, G.h e2} : Finset G.V) := heq ▸ mem_insert_self _ _
      have hh1 : G.h e1 ∈ ({G.t e2, G.h e2} : Finset G.V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [Sym2.eq_iff]
      rcases mem_insert.mp ht1 with h1 | h1
      · rcases mem_insert.mp hh1 with h2 | h2
        · exact (G.loopless e1 (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
      · rcases mem_insert.mp hh1 with h2 | h2
        · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
        · exact (G.loopless e1 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  have hpair_card : ((univ : Finset G.V).powersetCard 2).card = 10 := by
    rw [card_powersetCard, card_univ, hV5]; decide
  let miss : Finset (Finset G.V) := ((univ : Finset G.V).powersetCard 2) \ edgePairs
  have hmiss_card : miss.card = 2 := by
    have hadd := card_sdiff_add_card_inter ((univ : Finset G.V).powersetCard 2) edgePairs
    rw [inter_eq_right.mpr hedgePairs_sub, hpair_card, hedgePairs_card] at hadd
    change miss.card + 8 = 10 at hadd
    omega
  obtain ⟨P1, P2, hP12, hmiss_eq⟩ := card_eq_two.mp hmiss_card
  have hP1_in : P1 ∈ miss := hmiss_eq ▸ mem_insert_self _ _
  have hP2_in : P2 ∈ miss := hmiss_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hP1_card : P1.card = 2 := (mem_powersetCard.mp (Finset.mem_sdiff.mp hP1_in).1).2
  have hP2_card : P2.card = 2 := (mem_powersetCard.mp (Finset.mem_sdiff.mp hP2_in).1).2
  have hadj_ne : ∀ a b : G.V, a ≠ b → ({a, b} : Finset G.V) ≠ P1 → ({a, b} : Finset G.V) ≠ P2 →
      ∃ e : G.E, (G.t e = a ∧ G.h e = b) ∨ (G.t e = b ∧ G.h e = a) := by
    intro a b hab hne1 hne2
    have hmem : ({a, b} : Finset G.V) ∈ (univ : Finset G.V).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hab⟩
    have hinE : ({a, b} : Finset G.V) ∈ edgePairs := by
      by_contra hnot
      have hm : ({a, b} : Finset G.V) ∈ miss := Finset.mem_sdiff.mpr ⟨hmem, hnot⟩
      rw [hmiss_eq] at hm
      rcases mem_insert.mp hm with h1 | h2
      · exact hne1 h1
      · exact hne2 (mem_singleton.mp h2)
    obtain ⟨e, _, heq⟩ := mem_image.mp hinE
    have ht : G.t e ∈ ({a, b} : Finset G.V) := heq ▸ mem_insert_self _ _
    have hh : G.h e ∈ ({a, b} : Finset G.V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp ht with h1 | h1
    · rcases mem_insert.mp hh with h2 | h2
      · exact (G.loopless e (h1.trans h2.symm)).elim
      · exact ⟨e, Or.inl ⟨h1, mem_singleton.mp h2⟩⟩
    · rcases mem_insert.mp hh with h2 | h2
      · exact ⟨e, Or.inr ⟨mem_singleton.mp h1, h2⟩⟩
      · exact (G.loopless e ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  by_cases hdj : Disjoint P1 P2
  · -- Disjoint missing edges ⇒ `G ≅ W_4`, contradicting `Z3Reduced G`!
    obtain ⟨v0, v2, hv02, hP1_eq⟩ := card_eq_two.mp hP1_card
    obtain ⟨v1, v3, hv13, hP2_eq⟩ := card_eq_two.mp hP2_card
    have hu_card : (P1 ∪ P2).card = 4 := by
      rw [card_union_of_disjoint hdj, hP1_card, hP2_card]
    have hrem_card : ((univ : Finset G.V) \ (P1 ∪ P2)).card = 1 := by
      have hadd := card_sdiff_add_card_inter (univ : Finset G.V) (P1 ∪ P2)
      rw [inter_eq_right.mpr (subset_univ _), card_univ, hV5, hu_card] at hadd
      omega
    obtain ⟨hub, hhub_eq⟩ := card_eq_one.mp hrem_card
    have hhub_not : hub ∉ P1 ∧ hub ∉ P2 := by
      have h1 : hub ∈ (univ : Finset G.V) \ (P1 ∪ P2) := hhub_eq ▸ mem_singleton_self _
      have h2 := (Finset.mem_sdiff.mp h1).2
      rw [mem_union, not_or] at h2; exact h2
    have hv0_P1 : v0 ∈ P1 := hP1_eq ▸ mem_insert_self _ _
    have hv2_P1 : v2 ∈ P1 := hP1_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hv1_P2 : v1 ∈ P2 := hP2_eq ▸ mem_insert_self _ _
    have hv3_P2 : v3 ∈ P2 := hP2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hv0_nP2 : v0 ∉ P2 := disjoint_left.mp hdj hv0_P1
    have hv2_nP2 : v2 ∉ P2 := disjoint_left.mp hdj hv2_P1
    have hv1_nP1 : v1 ∉ P1 := disjoint_right.mp hdj hv1_P2
    have hv3_nP1 : v3 ∉ P1 := disjoint_right.mp hdj hv3_P2
    have hdist : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ hub ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ hub ∧
        v2 ≠ v3 ∧ v2 ≠ hub ∧ v3 ≠ hub :=
      ⟨fun h => hv1_nP1 (h ▸ hv0_P1), hv02, fun h => hv3_nP1 (h ▸ hv0_P1), fun h => hhub_not.1 (h ▸ hv0_P1),
       fun h => hv1_nP1 (h ▸ hv2_P1), hv13, fun h => hhub_not.2 (h ▸ hv1_P2),
       fun h => hv3_nP1 (h ▸ hv2_P1), fun h => hhub_not.1 (h ▸ hv2_P1), fun h => hhub_not.2 (h ▸ hv3_P2)⟩
    have hV_univ : (univ : Finset G.V) = {v0, v1, v2, v3, hub} := by
      ext x; simp only [mem_univ, true_iff, mem_insert, mem_singleton]
      by_cases hx : x ∈ P1 ∪ P2
      · rcases mem_union.mp hx with h1 | h2
        · rw [hP1_eq] at h1; rcases mem_insert.mp h1 with rfl | h1'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (mem_singleton.mp h1')))
        · rw [hP2_eq] at h2; rcases mem_insert.mp h2 with rfl | h2'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_singleton.mp h2'))))
      · have : x ∈ (univ : Finset G.V) \ (P1 ∪ P2) := Finset.mem_sdiff.mpr ⟨mem_univ _, hx⟩
        rw [hhub_eq] at this
        exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp this))))
    have hneP : ∀ a b : G.V, (a ∉ P1 ∨ b ∉ P1) → (a ∉ P2 ∨ b ∉ P2) →
        ({a, b} : Finset G.V) ≠ P1 ∧ ({a, b} : Finset G.V) ≠ P2 := by
      intro a b h1 h2
      constructor
      · intro heq; rcases h1 with ha | hb
        · exact ha (heq ▸ mem_insert_self _ _)
        · exact hb (heq ▸ mem_insert_of_mem (mem_singleton_self _))
      · intro heq; rcases h2 with ha | hb
        · exact ha (heq ▸ mem_insert_self _ _)
        · exact hb (heq ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨r0, hr0⟩ := hadj_ne v0 v1 hdist.1 (hneP _ _ (Or.inr hv1_nP1) (Or.inl hv0_nP2)).1
      (hneP _ _ (Or.inr hv1_nP1) (Or.inl hv0_nP2)).2
    obtain ⟨r1, hr1⟩ := hadj_ne v1 v2 hdist.2.2.2.2.1 (hneP _ _ (Or.inl hv1_nP1) (Or.inr hv2_nP2)).1
      (hneP _ _ (Or.inl hv1_nP1) (Or.inr hv2_nP2)).2
    obtain ⟨r2, hr2⟩ := hadj_ne v2 v3 hdist.2.2.2.2.2.2.2.1 (hneP _ _ (Or.inr hv3_nP1) (Or.inl hv2_nP2)).1
      (hneP _ _ (Or.inr hv3_nP1) (Or.inl hv2_nP2)).2
    obtain ⟨r3, hr3⟩ := hadj_ne v3 v0 hdist.2.2.1.symm (hneP _ _ (Or.inl hv3_nP1) (Or.inr hv0_nP2)).1
      (hneP _ _ (Or.inl hv3_nP1) (Or.inr hv0_nP2)).2
    obtain ⟨s0, hs0⟩ := hadj_ne hub v0 hdist.2.2.2.1.symm (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).1
      (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).2
    obtain ⟨s1, hs1⟩ := hadj_ne hub v1 hdist.2.2.2.2.2.2.1.symm (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).1
      (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).2
    obtain ⟨s2, hs2⟩ := hadj_ne hub v2 hdist.2.2.2.2.2.2.2.2.1.symm (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).1
      (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).2
    obtain ⟨s3, hs3⟩ := hadj_ne hub v3 hdist.2.2.2.2.2.2.2.2.2.symm (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).1
      (hneP _ _ (Or.inl hhub_not.1) (Or.inl hhub_not.2)).2
    exact (not_stronglyZ3_of_z3Reduced G hred (by omega)
      (wheel4_stronglyZ3 G v0 v1 v2 v3 hub hdist hV_univ r0 r1 r2 r3 s0 s1 s2 s3
        hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3)).elim
  · -- Adjacent missing edges sharing vertex `w`: `deg G w = 2` and `G - w ≅ K_4`!
    rw [not_disjoint_iff] at hdj
    obtain ⟨w, hw1, hw2⟩ := hdj
    have hP1e : (P1.erase w).card = 1 := by rw [card_erase_of_mem hw1, hP1_card]
    have hP2e : (P2.erase w).card = 1 := by rw [card_erase_of_mem hw2, hP2_card]
    obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp hP1e
    obtain ⟨x2, hx2_eq⟩ := card_eq_one.mp hP2e
    have hP1_eq : P1 = {w, x1} := by rw [← insert_erase hw1, hx1_eq]
    have hP2_eq : P2 = {w, x2} := by rw [← insert_erase hw2, hx2_eq]
    have hwx1 : w ≠ x1 := (mem_erase.mp (hx1_eq ▸ mem_singleton_self x1)).1.symm
    have hwx2 : w ≠ x2 := (mem_erase.mp (hx2_eq ▸ mem_singleton_self x2)).1.symm
    have hx12 : x1 ≠ x2 := fun h => hP12 (by rw [hP1_eq, hP2_eq, h])
    have h3card : ({w, x1, x2} : Finset G.V).card = 3 := by
      have h1 : w ∉ ({x1, x2} : Finset G.V) := by simp [hwx1, hwx2]
      rw [card_insert_of_notMem h1, card_pair hx12]
    have h2card : ((univ : Finset G.V) \ {w, x1, x2}).card = 2 := by
      have hadd := card_sdiff_add_card_inter (univ : Finset G.V) {w, x1, x2}
      rw [inter_eq_right.mpr (subset_univ _), card_univ, hV5, h3card] at hadd
      omega
    obtain ⟨a, b, hab, hab_eq⟩ := card_eq_two.mp h2card
    have ha_not : a ∉ ({w, x1, x2} : Finset G.V) :=
      (Finset.mem_sdiff.mp (hab_eq ▸ mem_insert_self _ _)).2
    have hb_not : b ∉ ({w, x1, x2} : Finset G.V) :=
      (Finset.mem_sdiff.mp (hab_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hwa : w ≠ a := fun h => ha_not (h ▸ mem_insert_self _ _)
    have hwb : w ≠ b := fun h => hb_not (h ▸ mem_insert_self _ _)
    have hax1 : a ≠ x1 := fun h => ha_not (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hax2 : a ≠ x2 := fun h => ha_not (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hbx1 : b ≠ x1 := fun h => hb_not (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hbx2 : b ≠ x2 := fun h => hb_not (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have ha_neP : ({w, a} : Finset G.V) ≠ P1 ∧ ({w, a} : Finset G.V) ≠ P2 := by
      rw [hP1_eq, hP2_eq]; constructor <;> intro h
      · rcases mem_insert.mp (h ▸ mem_insert_of_mem (mem_singleton_self a)) with h' | h'
        · exact hwa h'.symm
        · exact hax1 (mem_singleton.mp h')
      · rcases mem_insert.mp (h ▸ mem_insert_of_mem (mem_singleton_self a)) with h' | h'
        · exact hwa h'.symm
        · exact hax2 (mem_singleton.mp h')
    have hb_neP : ({w, b} : Finset G.V) ≠ P1 ∧ ({w, b} : Finset G.V) ≠ P2 := by
      rw [hP1_eq, hP2_eq]; constructor <;> intro h
      · rcases mem_insert.mp (h ▸ mem_insert_of_mem (mem_singleton_self b)) with h' | h'
        · exact hwb h'.symm
        · exact hbx1 (mem_singleton.mp h')
      · rcases mem_insert.mp (h ▸ mem_insert_of_mem (mem_singleton_self b)) with h' | h'
        · exact hwb h'.symm
        · exact hbx2 (mem_singleton.mp h')
    obtain ⟨ea, hea_end⟩ := hadj_ne w a hwa ha_neP.1 ha_neP.2
    obtain ⟨eb, heb_end⟩ := hadj_ne w b hwb hb_neP.1 hb_neP.2
    have hea_cut : ea ∈ cutEdges G {w} := by
      rcases hea_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [cutEdges, ht, hh, hwa.symm]
    have heb_cut : eb ∈ cutEdges G {w} := by
      rcases heb_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [cutEdges, ht, hh, hwb.symm]
    have hoa : otherEnd G w ea = a := by
      unfold otherEnd; rcases hea_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hwa.symm]
    have hob : otherEnd G w eb = b := by
      unfold otherEnd; rcases heb_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hwb.symm]
    have hea_ne_eb : ea ≠ eb := fun h => hab (by rw [← hoa, ← hob, h])
    have hcut_w : cutEdges G {w} = {ea, eb} := by
      ext e; simp only [mem_insert, mem_singleton]
      constructor
      · intro he
        have he' := (mem_filter.mp he).2
        have hother_ne : otherEnd G w e ≠ w := otherEnd_ne G w he
        have hpair_in : ({w, otherEnd G w e} : Finset G.V) ∈ edgePairs := by
          refine mem_image.mpr ⟨e, mem_univ _, ?_⟩
          unfold otherEnd
          by_cases ht : G.t e = w
          · simp [ht]
          · have hh : G.h e = w := by by_contra hc; exact he' (by simp [hc, ht])
            simp [ht, hh, pair_comm]
        have hnot1 : otherEnd G w e ≠ x1 := fun hx => by
          rw [hx, ← hP1_eq] at hpair_in
          exact (Finset.mem_sdiff.mp hP1_in).2 hpair_in
        have hnot2 : otherEnd G w e ≠ x2 := fun hx => by
          rw [hx, ← hP2_eq] at hpair_in
          exact (Finset.mem_sdiff.mp hP2_in).2 hpair_in
        have hinab : otherEnd G w e ∈ ({a, b} : Finset G.V) := by
          rw [← hab_eq]; exact Finset.mem_sdiff.mpr ⟨mem_univ _, by simp [hother_ne, hnot1, hnot2]⟩
        rcases mem_insert.mp hinab with h1 | h2
        · left; exact otherEnd_injOn G hsimp w he hea_cut (h1.trans hoa.symm)
        · right; exact otherEnd_injOn G hsimp w he heb_cut ((mem_singleton.mp h2).trans hob.symm)
      · rintro (rfl | rfl)
        · exact hea_cut
        · exact heb_cut
    have hdeg_w : deg G w = 2 := by unfold deg; rw [hcut_w, card_pair hea_ne_eb]
    -- `G' = G - w` is simple `(4, 6)` (`K_4`)!
    let pairs0 : Fin 0 → G.E × G.E := fun k => Fin.elim0 k
    let G' := splitGraph G hsimp w pairs0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    obtain ⟨hV4', hE6', hsimp', _⟩ := splitGraph0_props G hsimp w
    have hV4'' : Fintype.card G'.V = 4 := by rw [hV4', hV5]
    have hE6'' : Fintype.card G'.E = 6 := by rw [hE6', hE8, hdeg_w]
    -- Define the unique opposite infeasible boundary `±γ`!
    let γ : G.V → ZMod 3 := fun v => if v = w ∨ v = a ∨ v = b then 1 else 0
    refine ⟨γ, fun β hbal hinf => ?_⟩
    -- Helper: orienting `ea` with `ba`, `eb` with `bb` forces residual `β' = 0` on `K_4`!
    have hres0 : ∀ (ba bb : Bool), ((osgn ba + osgn bb : ℤ) : ZMod 3) = β w →
        ∀ v : G.V, v ≠ w →
          β v - ((((if v = w then osgn ba else 0) - (if v = a then osgn ba else 0)) +
            ((if v = w then osgn bb else 0) - (if v = b then osgn bb else 0)) : ℤ) : ZMod 3) = 0 := by
      intro ba bb hsum_w
      let oUnp : G.E → Bool := fun e =>
        if e = ea then intoEdge G w ea ba else intoEdge G w eb bb
      have hunp_eq : cutEdges G {w} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)) = {ea, eb} := by
        simp [hcut_w]
      have hcontrib_v : ∀ v : G.V,
          ∑ e ∈ ({ea, eb} : Finset G.E),
            ((if G.h e = v then osgn (oUnp e) else 0) - (if G.t e = v then osgn (oUnp e) else 0)) =
          ((if v = w then osgn ba else 0) - (if v = a then osgn ba else 0)) +
          ((if v = w then osgn bb else 0) - (if v = b then osgn bb else 0)) := by
        intro v
        rw [sum_pair hea_ne_eb]
        have h1 : oUnp ea = intoEdge G w ea ba := by simp [oUnp]
        have h2 : oUnp eb = intoEdge G w eb bb := by simp [oUnp, hea_ne_eb.symm]
        rw [h1, h2, intoEdge_contrib G w hea_cut ba v, intoEdge_contrib G w heb_cut bb v, hoa, hob]
      have hunp_w :
          let paired : Finset G.E := univ.biUnion fun k : Fin 0 => {(pairs0 k).1, (pairs0 k).2}
          let unp : Finset G.E := cutEdges G {w} \ paired
          ((∑ e ∈ unp, ((if G.h e = w then osgn (oUnp e) else 0) -
            (if G.t e = w then osgn (oUnp e) else 0)) : ℤ) : ZMod 3) = β w := by
        dsimp only; rw [hunp_eq, hcontrib_v w]
        simp only [if_true, if_neg hwa, if_neg hwb, sub_zero]
        exact hsum_w
      obtain ⟨hbal', hlift⟩ := splitGraph_lift G hsimp w pairs0
        (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) β hbal oUnp hunp_w
      have hβ'0 : (fun v : G'.V =>
          β v.1 - ((∑ e ∈ cutEdges G {w} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)),
            ((if G.h e = v.1 then osgn (oUnp e) else 0) - (if G.t e = v.1 then osgn (oUnp e) else 0)) : ℤ) : ZMod 3)) = 0 := by
        by_contra hne
        exact hinf (hlift (k4_feasible_of_ne_zero G' hsimp' hV4'' hE6'' _ hbal' hne))
      intro v hvw
      have h0 := congrFun hβ'0 ⟨v, hvw⟩
      dsimp only at h0
      rw [hunp_eq, hcontrib_v v] at h0
      exact h0
    have hbw_cases : β w = 0 ∨ β w = 1 ∨ β w = 2 := by
      have : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
      exact this (β w)
    rcases hbw_cases with h0 | h1 | h2
    · -- `β w = 0`: `(true, false)` vs `(false, true)` give contradictory values at `a`!
      have ha1 := hres0 true false (by simp [osgn, h0]) a hwa.symm
      have ha2 := hres0 false true (by simp [osgn, h0]) a hwa.symm
      simp only [if_neg hwa.symm, if_true, if_neg hab, osgn_true, osgn_false,
        zero_sub, sub_zero, add_zero, neg_neg, Int.cast_neg, Int.cast_one] at ha1 ha2
      have hbad : (1 : ZMod 3) = -1 := by linear_combination ha1 - ha2
      exact absurd hbad (by decide)
    · -- `β w = 1`: `(false, false)` forces `β = γ`!
      left; funext v
      by_cases hvw : v = w
      · subst hvw; simp [γ, h1]
      · have hv := hres0 false false (by rw [h1]; decide) v hvw
        simp only [if_neg hvw, osgn_false] at hv
        by_cases hva : v = a
        · subst hva; simp only [if_true, if_neg hab, zero_sub, neg_neg, sub_zero, add_zero, Int.cast_one] at hv
          simp only [γ, hwa.symm, true_or, or_true, ↓reduceIte]
          linear_combination hv
        · by_cases hvb : v = b
          · subst hvb; simp only [if_neg hva, if_true, zero_sub, neg_neg, sub_zero, zero_add, Int.cast_one] at hv
            simp only [γ, hwb.symm, or_true, ↓reduceIte]
            linear_combination hv
          · simp only [if_neg hva, if_neg hvb, sub_zero, add_zero, Int.cast_zero, sub_zero] at hv
            simp only [γ, hvw, hva, hvb, or_self, ↓reduceIte]; exact hv
    · -- `β w = 2`: `(true, true)` forces `β = -γ`!
      right; funext v
      by_cases hvw : v = w
      · subst hvw; simp only [Pi.neg_apply, γ, true_or, ↓reduceIte, h2]; decide
      · have hv := hres0 true true (by rw [h2]; decide) v hvw
        simp only [if_neg hvw, osgn_true] at hv
        by_cases hva : v = a
        · subst hva; simp only [if_true, if_neg hab, zero_sub, sub_zero, add_zero, Int.cast_neg, Int.cast_one] at hv
          simp only [Pi.neg_apply, γ, hwa.symm, true_or, or_true, ↓reduceIte]
          linear_combination hv
        · by_cases hvb : v = b
          · subst hvb; simp only [if_neg hva, if_true, zero_sub, sub_zero, zero_add, Int.cast_neg, Int.cast_one] at hv
            simp only [Pi.neg_apply, γ, hwb.symm, or_true, ↓reduceIte]
            linear_combination hv
          · simp only [if_neg hva, if_neg hvb, sub_zero, add_zero, Int.cast_zero, sub_zero] at hv
            simp only [Pi.neg_apply, γ, hvw, hva, hvb, or_self, ↓reduceIte, neg_zero]; exact hv

/-- Every `Z_3`-reduced `(6, 11)` graph realizes every nonzero balanced `Z_3`-boundary. -/
lemma six_eleven_reduced_zero (G : MGraph) (hred : Z3Reduced G)
    (hV6 : Fintype.card G.V = 6) (hE11 : Fintype.card G.E = 11)
    (β : G.V → ZMod 3) (hbal : Balanced G β) (hinf : ¬ Feasible G β) : β = 0 := by
  classical
  have hsimp : Simple G := reduced_simple G hred
  -- Minimum degree is at least `3` (else `G - v` is `Z_3`-reduced `(5, ≥ 9)`, contradicting `reduced_edges_le`)!
  have hmin_deg : ∀ v : G.V, 3 ≤ deg G v := by
    intro v
    by_contra hlt
    obtain ⟨hV', hE', _, hred'⟩ := splitGraph0_props G hsimp v
    have hle := reduced_edges_le _ (hred' hred) (by rw [hV', hV6])
    omega
  -- Average degree is `22 / 6 < 4`, so `∃ u, deg G u = 3`!
  have hex_u : ∃ u : G.V, deg G u = 3 := by
    by_contra! hne3
    have hge4 : ∀ v : G.V, 4 ≤ deg G v := fun v => by have := hmin_deg v; have := hne3 v; omega
    have hsum : 24 ≤ ∑ v : G.V, deg G v := by
      calc 24 = ∑ _v : G.V, 4 := by rw [sum_const, card_univ, hV6]; rfl
        _ ≤ ∑ v : G.V, deg G v := sum_le_sum fun v _ => hge4 v
    have hdeg := sum_deg_eq_two_inner_add_cut G univ
    have hcut0 : (cutEdges G univ).card = 0 := by rw [card_eq_zero]; ext e; simp [cutEdges]
    have hinn : (innerEdges G univ).card = 11 := by simp [innerEdges, hE11]
    omega
  obtain ⟨u, hdeg3⟩ := hex_u
  obtain ⟨e1, e2, e3, h12, h13, h23, h3eq⟩ := card_eq_three.mp hdeg3
  have he1 : e1 ∈ cutEdges G {u} := h3eq ▸ mem_insert_self _ _
  have he2 : e2 ∈ cutEdges G {u} := h3eq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have he3 : e3 ∈ cutEdges G {u} := h3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  let v1 := otherEnd G u e1
  let v2 := otherEnd G u e2
  let v3 := otherEnd G u e3
  have hv1u : v1 ≠ u := otherEnd_ne G u he1
  have hv2u : v2 ≠ u := otherEnd_ne G u he2
  have hv3u : v3 ≠ u := otherEnd_ne G u he3
  have hv12 : v1 ≠ v2 := fun h => h12 (otherEnd_injOn G hsimp u he1 he2 h)
  have hv13 : v1 ≠ v3 := fun h => h13 (otherEnd_injOn G hsimp u he1 he3 h)
  have hv23 : v2 ≠ v3 := fun h => h23 (otherEnd_injOn G hsimp u he2 he3 h)
  -- `G' = G - u` is `Z_3`-reduced `(5, 8)`!
  let pairs0 : Fin 0 → G.E × G.E := fun k => Fin.elim0 k
  let G' := splitGraph G hsimp u pairs0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
  obtain ⟨hV5', hE8', _, hred'⟩ := splitGraph0_props G hsimp u
  obtain ⟨γ, hγ⟩ := five_eight_infeasible_pair G' (hred' hred) (by rw [hV5', hV6]) (by rw [hE8', hE11, hdeg3])
  -- Helper: any triple `(b1, b2, b3) : Bool^3` summing to `β u` gives a residual `res b1 b2 b3` in `{γ, -γ}`!
  let res (b1 b2 b3 : Bool) : G'.V → ZMod 3 := fun w =>
    β w.1 + ((if w.1 = v1 then (osgn b1 : ZMod 3) else 0) +
      (if w.1 = v2 then (osgn b2 : ZMod 3) else 0) +
      (if w.1 = v3 then (osgn b3 : ZMod 3) else 0))
  have hres_pair : ∀ (b1 b2 b3 : Bool), ((osgn b1 + osgn b2 + osgn b3 : ℤ) : ZMod 3) = β u →
      res b1 b2 b3 = γ ∨ res b1 b2 b3 = -γ := by
    intro b1 b2 b3 hsum_u
    let oUnp : G.E → Bool := fun e =>
      if e = e1 then intoEdge G u e1 b1
      else if e = e2 then intoEdge G u e2 b2
      else intoEdge G u e3 b3
    have hunp_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)) = {e1, e2, e3} := by
      simp [h3eq]
    have hnot : e1 ∉ ({e2, e3} : Finset G.E) ∧ e2 ∉ ({e3} : Finset G.E) := by simp [h12, h13, h23]
    have hcontrib_v : ∀ v : G.V,
        ∑ e ∈ ({e1, e2, e3} : Finset G.E),
          ((if G.h e = v then osgn (oUnp e) else 0) - (if G.t e = v then osgn (oUnp e) else 0)) =
        ((if v = u then osgn b1 else 0) - (if v = v1 then osgn b1 else 0)) +
        ((if v = u then osgn b2 else 0) - (if v = v2 then osgn b2 else 0)) +
        ((if v = u then osgn b3 else 0) - (if v = v3 then osgn b3 else 0)) := by
      intro v
      rw [sum_insert hnot.1, sum_insert hnot.2, sum_singleton]
      have ho1 : oUnp e1 = intoEdge G u e1 b1 := by simp [oUnp]
      have ho2 : oUnp e2 = intoEdge G u e2 b2 := by simp [oUnp, h12.symm]
      have ho3 : oUnp e3 = intoEdge G u e3 b3 := by simp [oUnp, h13.symm, h23.symm]
      rw [ho1, ho2, ho3, intoEdge_contrib G u he1 b1 v, intoEdge_contrib G u he2 b2 v,
        intoEdge_contrib G u he3 b3 v]
      ring
    have hunp_u :
        let paired : Finset G.E := univ.biUnion fun k : Fin 0 => {(pairs0 k).1, (pairs0 k).2}
        let unp : Finset G.E := cutEdges G {u} \ paired
        ((∑ e ∈ unp, ((if G.h e = u then osgn (oUnp e) else 0) -
          (if G.t e = u then osgn (oUnp e) else 0)) : ℤ) : ZMod 3) = β u := by
      dsimp only; rw [hunp_eq, hcontrib_v u]
      simp only [if_true, if_neg hv1u.symm, if_neg hv2u.symm, if_neg hv3u.symm, sub_zero]
      exact hsum_u
    obtain ⟨hbal', hlift⟩ := splitGraph_lift G hsimp u pairs0
      (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) β hbal oUnp hunp_u
    have hEq_β' : (fun w : G'.V =>
        β w.1 - ((∑ e ∈ cutEdges G {u} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)),
          ((if G.h e = w.1 then osgn (oUnp e) else 0) - (if G.t e = w.1 then osgn (oUnp e) else 0)) : ℤ) : ZMod 3)) =
        res b1 b2 b3 := by
      funext w
      rw [hunp_eq, hcontrib_v w.1]
      simp only [if_neg w.2, zero_sub, res]
      push_cast; ring
    rw [hEq_β'] at hbal' hlift
    exact hγ (res b1 b2 b3) hbal' (fun hf => hinf (hlift hf))
  have hbu_cases : β u = 0 ∨ β u = 1 ∨ β u = 2 := by
    have : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    exact this (β u)
  rcases hbu_cases with h0 | h1 | h2
  · -- `β u = 0`: `(true, true, true)` vs `(false, false, false)` sum to `2 * β|_{G'}` = `γ + (-γ) = 0`!
    have hp := hres_pair true true true (by rw [h0]; decide)
    have hm := hres_pair false false false (by rw [h0]; decide)
    have hne : res true true true ≠ res false false false := by
      intro heq
      have hval := congrFun heq ⟨v1, hv1u⟩
      simp only [res, if_true, if_neg hv12, if_neg hv13, add_zero, osgn_true, osgn_false, Int.cast_one, Int.cast_neg] at hval
      have hbad : (1 : ZMod 3) = -1 := by linear_combination hval
      exact absurd hbad (by decide)
    have hsum0 : ∀ w : G'.V, β w.1 + β w.1 = 0 := by
      intro w
      have hadd0 : res true true true w + res false false false w = 0 := by
        rcases hp with hp | hp <;> rcases hm with hm | hm
        · exact (hne (hp.trans hm.symm)).elim
        · rw [congrFun hp w, congrFun hm w]; simp
        · rw [congrFun hp w, congrFun hm w]; simp
        · exact (hne (hp.trans hm.symm)).elim
      have hc (p : Prop) [Decidable p] :
          (if p then (osgn true : ZMod 3) else 0) + (if p then (osgn false : ZMod 3) else 0) = 0 := by
        split_ifs <;> simp [osgn_true, osgn_false]
      dsimp only [res] at hadd0
      linear_combination hadd0 - hc (w.1 = v1) - hc (w.1 = v2) - hc (w.1 = v3)
    have h2z : ∀ z : ZMod 3, z + z = 0 → z = 0 := by decide
    funext v
    by_cases hvu : v = u
    · subst hvu; exact h0
    · exact h2z (β v) (hsum0 ⟨v, hvu⟩)
  · -- `β u = 1`: 3 pairwise distinct residuals `(false,true,true)`, `(true,false,true)`, `(true,true,false)` in `{γ, -γ}`!
    have hr1 := hres_pair false true true (by rw [h1]; decide)
    have hr2 := hres_pair true false true (by rw [h1]; decide)
    have hr3 := hres_pair true true false (by rw [h1]; decide)
    have h12ne : res false true true ≠ res true false true := fun h => by
      have hv := congrFun h ⟨v1, hv1u⟩
      simp only [res, if_true, if_neg hv12, if_neg hv13, add_zero, osgn_true, osgn_false, Int.cast_one, Int.cast_neg] at hv
      exact absurd (show (-1 : ZMod 3) = 1 by linear_combination hv) (by decide)
    have h13ne : res false true true ≠ res true true false := fun h => by
      have hv := congrFun h ⟨v1, hv1u⟩
      simp only [res, if_true, if_neg hv12, if_neg hv13, add_zero, osgn_true, osgn_false, Int.cast_one, Int.cast_neg] at hv
      exact absurd (show (-1 : ZMod 3) = 1 by linear_combination hv) (by decide)
    have h23ne : res true false true ≠ res true true false := fun h => by
      have hv := congrFun h ⟨v2, hv2u⟩
      simp only [res, if_neg hv12.symm, if_true, if_neg hv23, zero_add, add_zero, osgn_true, osgn_false, Int.cast_one, Int.cast_neg] at hv
      exact absurd (show (-1 : ZMod 3) = 1 by linear_combination hv) (by decide)
    rcases hr1 with hr1 | hr1 <;> rcases hr2 with hr2 | hr2 <;> rcases hr3 with hr3 | hr3
    · exact (h12ne (hr1.trans hr2.symm)).elim
    · exact (h12ne (hr1.trans hr2.symm)).elim
    · exact (h13ne (hr1.trans hr3.symm)).elim
    · exact (h23ne (hr2.trans hr3.symm)).elim
    · exact (h23ne (hr2.trans hr3.symm)).elim
    · exact (h13ne (hr1.trans hr3.symm)).elim
    · exact (h12ne (hr1.trans hr2.symm)).elim
    · exact (h12ne (hr1.trans hr2.symm)).elim
  · -- `β u = 2`: 3 pairwise distinct residuals `(true,false,false)`, `(false,true,false)`, `(false,false,true)` in `{γ, -γ}`!
    have hr1 := hres_pair true false false (by rw [h2]; decide)
    have hr2 := hres_pair false true false (by rw [h2]; decide)
    have hr3 := hres_pair false false true (by rw [h2]; decide)
    have h12ne : res true false false ≠ res false true false := fun h => by
      have hv := congrFun h ⟨v1, hv1u⟩
      simp only [res, if_true, if_neg hv12, if_neg hv13, add_zero, osgn_true, osgn_false, Int.cast_one, Int.cast_neg] at hv
      exact absurd (show (1 : ZMod 3) = -1 by linear_combination hv) (by decide)
    have h13ne : res true false false ≠ res false false true := fun h => by
      have hv := congrFun h ⟨v1, hv1u⟩
      simp only [res, if_true, if_neg hv12, if_neg hv13, add_zero, osgn_true, osgn_false, Int.cast_one, Int.cast_neg] at hv
      exact absurd (show (1 : ZMod 3) = -1 by linear_combination hv) (by decide)
    have h23ne : res false true false ≠ res false false true := fun h => by
      have hv := congrFun h ⟨v2, hv2u⟩
      simp only [res, if_neg hv12.symm, if_true, if_neg hv23, zero_add, add_zero, osgn_true, osgn_false, Int.cast_one, Int.cast_neg] at hv
      exact absurd (show (1 : ZMod 3) = -1 by linear_combination hv) (by decide)
    rcases hr1 with hr1 | hr1 <;> rcases hr2 with hr2 | hr2 <;> rcases hr3 with hr3 | hr3
    · exact (h12ne (hr1.trans hr2.symm)).elim
    · exact (h12ne (hr1.trans hr2.symm)).elim
    · exact (h13ne (hr1.trans hr3.symm)).elim
    · exact (h23ne (hr2.trans hr3.symm)).elim
    · exact (h23ne (hr2.trans hr3.symm)).elim
    · exact (h13ne (hr1.trans hr3.symm)).elim
    · exact (h12ne (hr1.trans hr2.symm)).elim
    · exact (h12ne (hr1.trans hr2.symm)).elim

/-- Helper: in any `Z_3`-reduced `(n, 3n - 7)` graph with `7 ≤ n ≤ 12`, minimum degree is `≥ 3`,
there exists a vertex `u` with `deg G u ∈ {3, 4}`, and `G - u` satisfies the 2-edge-cut condition. -/
lemma reduced_p7_low_deg_cut (G : MGraph) (hred : Z3Reduced G)
    {n : ℕ} (hn7 : 7 ≤ n) (hn12 : n ≤ 12)
    (hV : Fintype.card G.V = n) (hE : Fintype.card G.E = 3 * n - 7) :
    ∃ u : G.V, (deg G u = 3 ∨ deg G u = 4) ∧
      ∀ X : Finset G.V, X.Nonempty → u ∉ X → X ≠ univ.erase u →
        2 ≤ (cutEdges G X \ cutEdges G {u}).card := by
  classical
  have hsimp : Simple G := reduced_simple G hred
  have hsparse := reduced_sparse G hred
  have hmin_deg : ∀ v : G.V, 3 ≤ deg G v := by
    intro v
    by_contra hlt
    obtain ⟨hV', hE', _, hred'⟩ := splitGraph0_props G hsimp v
    have hle := reduced_edges_le _ (hred' hred) (by rw [hV', hV]; omega)
    omega
  have hex_u : ∃ u : G.V, deg G u ≤ 4 := by
    by_contra! hall
    have hsum : 5 * n ≤ ∑ v : G.V, deg G v := by
      calc 5 * n = ∑ _v : G.V, 5 := by rw [sum_const, card_univ, hV, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : G.V, deg G v := sum_le_sum fun v _ => hall v
    have hdeg := sum_deg_eq_two_inner_add_cut G univ
    have hcut0 : (cutEdges G univ).card = 0 := by rw [card_eq_zero]; ext e; simp [cutEdges]
    have hinn : (innerEdges G univ).card = Fintype.card G.E := by simp [innerEdges]
    rw [hcut0, add_zero, hinn, hE] at hdeg
    omega
  obtain ⟨u, hu4⟩ := hex_u
  have hu3 := hmin_deg u
  refine ⟨u, by omega, fun X hXne huX hXneU => ?_⟩
  let Y : Finset G.V := (univ.erase u) \ X
  have hYne : Y.Nonempty := by
    by_contra hY0; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hY0
    apply hXneU; exact Subset.antisymm (fun x hx => mem_erase.mpr ⟨fun h => huX (h ▸ hx), mem_univ x⟩) hY0
  have huY : u ∉ Y := fun h => (mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hXpos : 1 ≤ X.card := card_pos.mpr hXne
  have hYpos : 1 ≤ Y.card := card_pos.mpr hYne
  have hXY : X.card + Y.card = n - 1 := by
    have hsub : X ⊆ univ.erase u := fun x hx => mem_erase.mpr ⟨fun h => huX (h ▸ hx), mem_univ x⟩
    have hadd := card_sdiff_add_card_inter (univ.erase u) X
    rw [inter_eq_right.mpr hsub, card_erase_of_mem (mem_univ u), card_univ, hV] at hadd
    change Y.card + X.card = n - 1 at hadd
    omega
  have hinter_le : ∀ Z : Finset G.V, u ∉ Z → (cutEdges G Z ∩ cutEdges G {u}).card ≤ Z.card := by
    intro Z huZ
    have hsub : (cutEdges G Z ∩ cutEdges G {u}).image (otherEnd G u) ⊆ Z := by
      intro v hv; obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      have heZ := (mem_filter.mp (mem_inter.mp he).1).2
      have heu := (mem_filter.mp (mem_inter.mp he).2).2
      unfold otherEnd
      by_cases ht : G.t e = u
      · simp only [if_pos ht]; by_contra hhZ; exact heZ (by simp [hhZ, ht ▸ huZ])
      · have hh : G.h e = u := by by_contra hc; exact heu (by simp [hc, ht])
        simp only [if_neg ht]; by_contra htZ; exact heZ (by simp [hh ▸ huZ, htZ])
    have hinj : Set.InjOn (otherEnd G u) ((cutEdges G Z ∩ cutEdges G {u} : Finset G.E) : Set G.E) :=
      (otherEnd_injOn G hsimp u).mono (Finset.coe_subset.mpr Finset.inter_subset_right)
    rw [← card_image_of_injOn hinj]; exact card_le_card hsub
  have hcut_sym : cutEdges G X \ cutEdges G {u} = cutEdges G Y \ cutEdges G {u} := by
    ext e; simp only [Finset.mem_sdiff, cutEdges, mem_filter, mem_univ, true_and, mem_singleton, Y, mem_erase]
    by_cases hhu : G.h e = u <;> by_cases htu : G.t e = u
    · exact (G.loopless e (htu.trans hhu.symm)).elim
    · simp [hhu, htu]
    · simp [hhu, htu]
    · by_cases hhX : G.h e ∈ X <;> by_cases htX : G.t e ∈ X <;> simp [hhu, htu, hhX, htX]
  have hsdiff_eq (Z : Finset G.V) : (cutEdges G Z \ cutEdges G {u}).card +
      (cutEdges G Z ∩ cutEdges G {u}).card = (cutEdges G Z).card :=
    card_sdiff_add_card_inter (cutEdges G Z) (cutEdges G {u})
  have hcut_ge_of_1 : ∀ Z : Finset G.V, Z.card = 1 → 3 ≤ (cutEdges G Z).card := by
    intro Z hZ1; obtain ⟨z, rfl⟩ := card_eq_one.mp hZ1; exact hmin_deg z
  have hcut_ge_of_2 : ∀ Z : Finset G.V, Z.card = 2 → 4 ≤ (cutEdges G Z).card := by
    intro Z hZ2
    have hd := sum_deg_eq_two_inner_add_cut G Z
    have h6 : 6 ≤ ∑ z ∈ Z, deg G z := by
      calc 6 = ∑ _z ∈ Z, 3 := by rw [sum_const, hZ2]; rfl
        _ ≤ ∑ z ∈ Z, deg G z := sum_le_sum fun z _ => hmin_deg z
    have hin := simple_innerEdges_le_choose G hsimp Z
    rw [hZ2] at hin
    omega
  have hcut_ge_of_3 : ∀ Z : Finset G.V, 3 ≤ Z.card → 3 ≤ Zᶜ.card → 5 ≤ (cutEdges G Z).card := by
    intro Z hZ3 hZc3
    have hsp1 := hsparse Z hZ3
    have hsp2 := hsparse Zᶜ hZc3
    have hpart : (innerEdges G Z).card + (innerEdges G Zᶜ).card + (cutEdges G Z).card = Fintype.card G.E := by
      have hd1 : Disjoint (innerEdges G Z) (innerEdges G Zᶜ) := by
        rw [disjoint_left]; intro e h1 h2
        exact (mem_compl.mp (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.1
      have hd2 : Disjoint (innerEdges G Z ∪ innerEdges G Zᶜ) (cutEdges G Z) := by
        rw [disjoint_left]; intro e h1 h2
        have hc := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with ha | hb
        · have h' := (mem_filter.mp ha).2; simp [h'.1, h'.2] at hc
        · have h' := (mem_filter.mp hb).2
          simp [mem_compl.mp h'.1, mem_compl.mp h'.2] at hc
      have hall : (innerEdges G Z ∪ innerEdges G Zᶜ) ∪ cutEdges G Z = univ := by
        ext e; simp only [mem_union, innerEdges, cutEdges, mem_filter, mem_univ, true_and, mem_compl, iff_true]
        by_cases hh : G.h e ∈ Z <;> by_cases ht : G.t e ∈ Z <;> simp [hh, ht]
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hall, card_univ]
    have hcc : Z.card + Zᶜ.card = n := by rw [card_add_card_compl, hV]
    omega
  by_cases hX1 : X.card = 1
  · have := hcut_ge_of_1 X hX1; have := hinter_le X huX; have := hsdiff_eq X; omega
  · by_cases hX2 : X.card = 2
    · have := hcut_ge_of_2 X hX2; have := hinter_le X huX; have := hsdiff_eq X; omega
    · by_cases hY1 : Y.card = 1
      · rw [hcut_sym]; have := hcut_ge_of_1 Y hY1; have := hinter_le Y huY; have := hsdiff_eq Y; omega
      · by_cases hY2 : Y.card = 2
        · rw [hcut_sym]; have := hcut_ge_of_2 Y hY2; have := hinter_le Y huY; have := hsdiff_eq Y; omega
        · have hdisj_u : Disjoint (cutEdges G X ∩ cutEdges G {u}) (cutEdges G Y ∩ cutEdges G {u}) := by
            rw [disjoint_left]; intro e h1 h2
            have heX := (mem_filter.mp (mem_inter.mp h1).1).2
            have heY := (mem_filter.mp (mem_inter.mp h2).1).2
            have heu := (mem_filter.mp (mem_inter.mp h1).2).2
            by_cases ht : G.t e = u
            · have hhX : G.h e ∈ X := by by_contra hc; exact heX (by simp [hc, ht ▸ huX])
              have hhY : G.h e ∈ Y := by by_contra hc; exact heY (by simp [hc, ht ▸ huY])
              exact (Finset.mem_sdiff.mp hhY).2 hhX
            · have hh : G.h e = u := by by_contra hc; exact heu (by simp [hc, ht])
              have htX : G.t e ∈ X := by by_contra hc; exact heX (by simp [hh ▸ huX, hc])
              have htY : G.t e ∈ Y := by by_contra hc; exact heY (by simp [hh ▸ huY, hc])
              exact (Finset.mem_sdiff.mp htY).2 htX
          have hsum_u : (cutEdges G X ∩ cutEdges G {u}).card + (cutEdges G Y ∩ cutEdges G {u}).card ≤ 4 := by
            rw [← card_union_of_disjoint hdisj_u]
            exact le_trans (card_le_card (union_subset inter_subset_right inter_subset_right)) hu4
          have hXc3 : 3 ≤ Xᶜ.card := by have := card_add_card_compl X; omega
          have hYc3 : 3 ≤ Yᶜ.card := by have := card_add_card_compl Y; omega
          have hcutX5 := hcut_ge_of_3 X (by omega) hXc3
          have hcutY5 := hcut_ge_of_3 Y (by omega) hYc3
          have h3X := hsdiff_eq X
          have h3Y := hsdiff_eq Y
          rw [← hcut_sym] at h3Y
          omega

/-- For `6 ≤ n ≤ 12`, every `Z_3`-reduced `(n, 3n - 7)` graph realizes every nonzero balanced
`Z_3`-boundary. -/
theorem no_reduced_p7_nonzero :
    ∀ n : ℕ, 6 ≤ n → n ≤ 12 → ∀ (G : MGraph), Z3Reduced G →
      Fintype.card G.V = n → Fintype.card G.E = 3 * n - 7 →
      ∀ β : G.V → ZMod 3, Balanced G β → β ≠ 0 → Feasible G β := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn6 hn12 G hred hV hE β hbal hne0
    by_cases h6 : n = 6
    · subst h6
      by_contra hinf
      exact hne0 (six_eleven_reduced_zero G hred hV hE β hbal hinf)
    · have hn7 : 7 ≤ n := by omega
      have hsimp : Simple G := reduced_simple G hred
      have hsparse := reduced_sparse G hred
      obtain ⟨u, hdeg34, hcut2⟩ := reduced_p7_low_deg_cut G hred hn7 hn12 hV hE
      -- Helper to close any split with `potential G' = 6` (`deg G u - l = 2`):
      have hclose_p6 : ∀ {l : ℕ} (pairs : Fin l → G.E × G.E)
          (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u})
          (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2)
          (hp_disj : ∀ k1 k2, k1 ≠ k2 →
            (pairs k1).1 ≠ (pairs k2).1 ∧ (pairs k1).1 ≠ (pairs k2).2 ∧
            (pairs k1).2 ≠ (pairs k2).1 ∧ (pairs k1).2 ≠ (pairs k2).2)
          (oUnp : G.E → Bool)
          (hunp_u :
            let paired : Finset G.E := univ.biUnion fun k : Fin l => {(pairs k).1, (pairs k).2}
            let unp : Finset G.E := cutEdges G {u} \ paired
            ((∑ e ∈ unp, ((if G.h e = u then osgn (oUnp e) else 0) -
              (if G.t e = u then osgn (oUnp e) else 0)) : ℤ) : ZMod 3) = β u),
          (deg G u : ℤ) - (l : ℤ) ≤ 2 → Feasible G β := by
        intro l pairs hp_inc hp_ne hp_disj oUnp hunp_u hdl
        let G' := splitGraph G hsimp u pairs hp_inc hp_ne
        obtain ⟨hbal', hlift⟩ := splitGraph_lift G hsimp u pairs hp_inc hp_ne hp_disj β hbal oUnp hunp_u
        apply hlift
        by_contra hinf'
        obtain ⟨hconn', hbl'⟩ := splitGraph_connected_bridgeless G hsimp u pairs hp_inc hp_ne (by omega) hcut2
        have hsav' : ∀ X : Finset G'.V, 2 ≤ X.card → 1 ≤ saving G' X := by
          intro X hX2
          have hs := splitGraph_saving G hsimp hsparse u pairs hp_inc hp_ne hp_disj X
          by_cases h2 : X.card = 2
          · exact hs.1 h2
          · have : 2 ≤ saving G' X := hs.2 (by omega); omega
        obtain ⟨hP6, hP6_tight⟩ := critical_potential G' _ hconn' hbl' hbal' hinf' hsav'
        have hPeq := splitGraph_potential G hsimp u pairs hp_inc hp_ne
        have hPG : potential G = 7 := by unfold potential; omega
        change potential G' = potential G - 3 + (deg G u : ℤ) - (l : ℤ) at hPeq
        have hPG'6 : potential G' = 6 := by omega
        have hT' : Tight G' := hP6_tight hPG'6
        have hV' : Fintype.card G'.V = n - 1 := by
          change Fintype.card {w : G.V // w ≠ u} = n - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]
        exact hinf' (tight_stronglyZ3 (n - 1) (by omega) G' hT' hV' _ hbal')
      rcases hdeg34 with hd3 | hd4
      · -- Case `deg G u = 3`
        obtain ⟨e1, e2, e3, h12, h13, h23, h3eq⟩ := card_eq_three.mp hd3
        have he1 : e1 ∈ cutEdges G {u} := h3eq ▸ mem_insert_self _ _
        have he2 : e2 ∈ cutEdges G {u} := h3eq ▸ mem_insert_of_mem (mem_insert_self _ _)
        have he3 : e3 ∈ cutEdges G {u} := h3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        by_cases hβ0 : β u = 0
        · -- `deg = 3, β u = 0`: compare all-in vs all-out on `G - u` (`Z_3`-reduced `(n-1, 3(n-1)-7)`):
          let pairs0 : Fin 0 → G.E × G.E := fun k => Fin.elim0 k
          let G' := splitGraph G hsimp u pairs0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
          obtain ⟨hV', hE', _, hred'⟩ := splitGraph0_props G hsimp u
          have hV'eq : Fintype.card G'.V = n - 1 := by rw [hV', hV]
          have hE'eq : Fintype.card G'.E = 3 * (n - 1) - 7 := by rw [hE', hE, hd3]; omega
          let oIn : G.E → Bool := fun e => intoEdge G u e true
          let oOut : G.E → Bool := fun e => intoEdge G u e false
          have hunp_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)) = {e1, e2, e3} := by
            simp [h3eq]
          have hnot : e1 ∉ ({e2, e3} : Finset G.E) ∧ e2 ∉ ({e3} : Finset G.E) := by simp [h12, h13, h23]
          have hsum_all (b : Bool) (v : G.V) :
              ∑ e ∈ ({e1, e2, e3} : Finset G.E),
                ((if G.h e = v then osgn (intoEdge G u e b) else 0) -
                  (if G.t e = v then osgn (intoEdge G u e b) else 0)) =
              ((if v = u then osgn b else 0) - (if v = otherEnd G u e1 then osgn b else 0)) +
              ((if v = u then osgn b else 0) - (if v = otherEnd G u e2 then osgn b else 0)) +
              ((if v = u then osgn b else 0) - (if v = otherEnd G u e3 then osgn b else 0)) := by
            rw [sum_insert hnot.1, sum_insert hnot.2, sum_singleton,
              intoEdge_contrib G u he1 b v, intoEdge_contrib G u he2 b v, intoEdge_contrib G u he3 b v]
            ring
          have hv1u : otherEnd G u e1 ≠ u := otherEnd_ne G u he1
          have hv2u : otherEnd G u e2 ≠ u := otherEnd_ne G u he2
          have hv3u : otherEnd G u e3 ≠ u := otherEnd_ne G u he3
          have hv12 : otherEnd G u e1 ≠ otherEnd G u e2 := fun h => h12 (otherEnd_injOn G hsimp u he1 he2 h)
          have hv13 : otherEnd G u e1 ≠ otherEnd G u e3 := fun h => h13 (otherEnd_injOn G hsimp u he1 he3 h)
          have hunp_in :
              let paired : Finset G.E := univ.biUnion fun k : Fin 0 => {(pairs0 k).1, (pairs0 k).2}
              let unp : Finset G.E := cutEdges G {u} \ paired
              ((∑ e ∈ unp, ((if G.h e = u then osgn (oIn e) else 0) -
                (if G.t e = u then osgn (oIn e) else 0)) : ℤ) : ZMod 3) = β u := by
            dsimp only; rw [hunp_eq, hsum_all true u]
            simp only [if_true, if_neg hv1u.symm, if_neg hv2u.symm, if_neg hv3u.symm, sub_zero, osgn, hβ0]
            decide
          have hunp_out :
              let paired : Finset G.E := univ.biUnion fun k : Fin 0 => {(pairs0 k).1, (pairs0 k).2}
              let unp : Finset G.E := cutEdges G {u} \ paired
              ((∑ e ∈ unp, ((if G.h e = u then osgn (oOut e) else 0) -
                (if G.t e = u then osgn (oOut e) else 0)) : ℤ) : ZMod 3) = β u := by
            dsimp only; rw [hunp_eq, hsum_all false u]
            simp only [if_true, if_neg hv1u.symm, if_neg hv2u.symm, if_neg hv3u.symm, sub_zero, osgn, hβ0]
            decide
          obtain ⟨hbal_in, hlift_in⟩ := splitGraph_lift G hsimp u pairs0
            (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) β hbal oIn hunp_in
          obtain ⟨hbal_out, hlift_out⟩ := splitGraph_lift G hsimp u pairs0
            (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) β hbal oOut hunp_out
          by_cases h1 : (fun w : G'.V =>
              β w.1 - ((∑ e ∈ cutEdges G {u} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)),
                ((if G.h e = w.1 then osgn (oIn e) else 0) - (if G.t e = w.1 then osgn (oIn e) else 0)) : ℤ) : ZMod 3)) ≠ 0
          · exact hlift_in (ih (n - 1) (by omega) (by omega) (by omega) G' (hred' hred) hV'eq hE'eq _ hbal_in h1)
          · push Not at h1
            have h2 : (fun w : G'.V =>
                β w.1 - ((∑ e ∈ cutEdges G {u} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)),
                  ((if G.h e = w.1 then osgn (oOut e) else 0) - (if G.t e = w.1 then osgn (oOut e) else 0)) : ℤ) : ZMod 3)) ≠ 0 := by
              intro h2
              have hv1 := congrFun h1 ⟨otherEnd G u e1, hv1u⟩
              have hv2 := congrFun h2 ⟨otherEnd G u e1, hv1u⟩
              dsimp only at hv1 hv2
              rw [hunp_eq, hsum_all true _] at hv1
              rw [hunp_eq, hsum_all false _] at hv2
              simp only [if_neg hv1u, if_true, if_neg hv12, if_neg hv13, osgn_true, osgn_false,
                zero_sub, sub_zero, add_zero, neg_neg, Int.cast_neg, Int.cast_one] at hv1 hv2
              have hbad : (1 : ZMod 3) = -1 := by linear_combination hv1 - hv2
              exact absurd hbad (by decide)
            exact hlift_out (ih (n - 1) (by omega) (by omega) (by omega) G' (hred' hred) hV'eq hE'eq _ hbal_out h2)
        · -- `deg = 3, β u ≠ 0`: split with `l = 1` pair `(e1, e2)` → `P(G') = 6`!
          let pairs : Fin 1 → G.E × G.E := fun _ => (e1, e2)
          obtain ⟨oUnp, hoUnp⟩ := orient_one_edge G u e3 he3 (β u) hβ0
          have hunp_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 1 => ({(pairs k).1, (pairs k).2} : Finset G.E)) = {e3} := by
            ext e
            simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, pairs, h3eq]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩
              · exact (hnot ⟨0, Or.inl rfl⟩).elim
              · exact (hnot ⟨0, Or.inr rfl⟩).elim
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), fun ⟨_, h⟩ => h.elim h13.symm h23.symm⟩
          exact hclose_p6 pairs (fun _ => ⟨he1, he2⟩) (fun _ => h12)
            (fun k1 k2 hne => (hne (Subsingleton.elim k1 k2)).elim)
            oUnp (by dsimp only; rw [hunp_eq, sum_singleton]; exact hoUnp) (by omega)
      · -- Case `deg G u = 4`
        have hd4' : (cutEdges G {u}).card = 4 := hd4
        obtain ⟨e1, he1⟩ := card_pos.mp (by omega : 0 < (cutEdges G {u}).card)
        have hc3 : ((cutEdges G {u}).erase e1).card = 3 := by rw [card_erase_of_mem he1]; omega
        obtain ⟨e2, e3, e4, h23, h24, h34, her_eq⟩ := card_eq_three.mp hc3
        have h4eq : cutEdges G {u} = {e1, e2, e3, e4} := by rw [← insert_erase he1, her_eq]
        have h12 : e1 ≠ e2 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_self _ _)).1 h.symm
        have h13 : e1 ≠ e3 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_of_mem (mem_insert_self _ _))).1 h.symm
        have h14 : e1 ≠ e4 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 h.symm
        have he2 : e2 ∈ cutEdges G {u} := h4eq ▸ mem_insert_of_mem (mem_insert_self _ _)
        have he3 : e3 ∈ cutEdges G {u} := h4eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        have he4 : e4 ∈ cutEdges G {u} := h4eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        by_cases hβ0 : β u = 0
        · -- `deg = 4, β u = 0`: `l = 2` pairs `(e1, e2)`, `(e3, e4)` → `P(G') = 6`!
          let pairs : Fin 2 → G.E × G.E := fun k => if k.1 = 0 then (e1, e2) else (e3, e4)
          have hunp_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 2 => ({(pairs k).1, (pairs k).2} : Finset G.E)) = ∅ := by
            ext e
            simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not, h4eq, mem_insert, mem_singleton]
            rintro (rfl | rfl | rfl | rfl)
            · exact ⟨0, Or.inl rfl⟩
            · exact ⟨0, Or.inr rfl⟩
            · exact ⟨1, Or.inl rfl⟩
            · exact ⟨1, Or.inr rfl⟩
          exact hclose_p6 pairs
            (fun k => by fin_cases k <;> simp [pairs, he1, he2, he3, he4])
            (fun k => by fin_cases k <;> simp [pairs, h12, h34])
            (fun k1 k2 hne => by
              fin_cases k1 <;> fin_cases k2
              · exact (hne rfl).elim
              · simp [pairs, h13, h14, h23, h24]
              · simp [pairs, h13.symm, h23.symm, h14.symm, h24.symm]
              · exact (hne rfl).elim)
            (fun _ => true) (by dsimp only; rw [hunp_eq, sum_empty, Int.cast_zero, hβ0]) (by omega)
        · -- `deg = 4, β u ≠ 0`: try TWO disjoint `l = 1` splits (`(e1, e2)` vs `(e3, e4)`)!
          -- First: ANY `l = 1` split at `u` (`P(G') = 7`) that is infeasible for a nonzero balanced `β'` contradicts IH!
          have hp7_split_ok : ∀ (pairs : Fin 1 → G.E × G.E)
              (hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u})
              (hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2)
              (β' : (splitGraph G hsimp u pairs hp_inc hp_ne).V → ZMod 3),
              Balanced (splitGraph G hsimp u pairs hp_inc hp_ne) β' → β' ≠ 0 →
              Feasible (splitGraph G hsimp u pairs hp_inc hp_ne) β' := by
            intro pairs hp_inc hp_ne β' hbal' hβ'ne
            let G' := splitGraph G hsimp u pairs hp_inc hp_ne
            have hp_disj : ∀ k1 k2 : Fin 1, k1 ≠ k2 →
                (pairs k1).1 ≠ (pairs k2).1 ∧ (pairs k1).1 ≠ (pairs k2).2 ∧
                (pairs k1).2 ≠ (pairs k2).1 ∧ (pairs k1).2 ≠ (pairs k2).2 :=
              fun k1 k2 hne => (hne (Subsingleton.elim k1 k2)).elim
            have hV' : Fintype.card G'.V = n - 1 := by
              change Fintype.card {w : G.V // w ≠ u} = n - 1
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]
            have hP'7 : potential G' = 7 := by
              have hPeq := splitGraph_potential G hsimp u pairs hp_inc hp_ne
              have hPG : potential G = 7 := by unfold potential; omega
              change potential G' = potential G - 3 + (deg G u : ℤ) - (1 : ℕ) at hPeq
              omega
            have hE' : Fintype.card G'.E = 3 * (n - 1) - 7 := by
              unfold potential at hP'7; rw [hV'] at hP'7; omega
            by_contra hinf'
            obtain ⟨hconn', hbl'⟩ := splitGraph_connected_bridgeless G hsimp u pairs hp_inc hp_ne (by omega) hcut2
            obtain ⟨W, _, _, φ, hsurj, _, _, hQred, hW3, _⟩ :=
              exists_contraction_critical (n - 1) G' β' hV' hconn' hbl' hbal' hinf'
            let F (w : W) : Finset G'.V := univ.filter fun v => φ v = w
            have hFpos : ∀ w : W, 1 ≤ (F w).card := fun w => by
              obtain ⟨v, hv⟩ := hsurj w
              exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
            have hFsav : ∀ w : W, 0 ≤ saving G' (F w) ∧
                (2 ≤ (F w).card → 1 ≤ saving G' (F w)) ∧
                (3 ≤ (F w).card → 2 ≤ saving G' (F w)) := by
              intro w
              have hs := splitGraph_saving G hsimp hsparse u pairs hp_inc hp_ne hp_disj (F w)
              by_cases h1 : (F w).card = 1
              · obtain ⟨x, hx⟩ := card_eq_one.mp h1
                have hin0 : (innerEdges G' (F w)).card = 0 := by
                  rw [card_eq_zero]; ext e
                  simp only [innerEdges, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
                  intro hh ht
                  rw [hx, mem_singleton] at hh ht
                  exact G'.loopless e (ht.trans hh.symm)
                have hs0 : saving G' (F w) = 0 := by unfold saving; rw [h1, hin0]; omega
                exact ⟨by omega, fun h => by omega, fun h => by omega⟩
              · by_cases h2 : (F w).card = 2
                · have : 1 ≤ saving G' (F w) := hs.1 h2
                  exact ⟨by omega, fun _ => this, fun h => by omega⟩
                · have h3 : 3 ≤ (F w).card := by have := hFpos w; omega
                  have : 2 ≤ saving G' (F w) := hs.2 h3
                  exact ⟨by omega, fun _ => by omega, fun _ => this⟩
            have hQpot := quotGraph_potential G' φ
            rw [hP'7] at hQpot
            change (7 : ℤ) = potential (quotGraph G' φ) + ∑ w : W, saving G' (F w) at hQpot
            have hFsum_card : ∑ w : W, (F w).card = n - 1 := by
              rw [← hV', ← card_univ]
              exact (card_eq_sum_card_fiberwise fun v _ => mem_univ (φ v)).symm
            -- Show `5 ≤ Fintype.card W`!
            have hW5 : 5 ≤ Fintype.card W := by
              by_contra hW4
              have hsum_sav2 : 2 ≤ ∑ w : W, saving G' (F w) := by
                by_cases hex3 : ∃ w : W, 3 ≤ (F w).card
                · obtain ⟨w0, hw0⟩ := hex3
                  exact le_trans ((hFsav w0).2.2 hw0)
                    (single_le_sum (fun w _ => (hFsav w).1) (mem_univ w0))
                · push Not at hex3
                  have hterm : ∀ w : W, ((F w).card : ℤ) - 1 ≤ saving G' (F w) := fun w => by
                    have := hFpos w; have := hex3 w
                    by_cases hc : (F w).card = 1
                    · have := (hFsav w).1; omega
                    · have := (hFsav w).2.1 (by omega); omega
                  calc (2 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) - (Fintype.card W : ℤ) := by omega
                    _ = ∑ w : W, (((F w).card : ℤ) - 1) := by
                      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_sum, hFsum_card]
                    _ ≤ ∑ w : W, saving G' (F w) := sum_le_sum fun w _ => hterm w
              have hQsp := reduced_sparse (quotGraph G' φ) hQred univ (by rw [card_univ]; omega)
              have hallQ : innerEdges (quotGraph G' φ) univ = univ := by ext e; simp [innerEdges]
              rw [hallQ, card_univ, card_univ] at hQsp
              have hQP6 : 6 ≤ potential (quotGraph G' φ) := by
                unfold potential; change 6 ≤ 3 * (Fintype.card W : ℤ) - (Fintype.card (quotGraph G' φ).E : ℤ)
                change Fintype.card (quotGraph G' φ).E ≤ 3 * Fintype.card W - 6 at hQsp
                omega
              omega
            -- Since `5 ≤ Fintype.card W`, `reduced_edges_le` gives `7 ≤ potential Q`, forcing every fiber to have size 1!
            have hQle := reduced_edges_le (quotGraph G' φ) hQred hW5
            have hQP7 : 7 ≤ potential (quotGraph G' φ) := by
              unfold potential; change 7 ≤ 3 * (Fintype.card W : ℤ) - (Fintype.card (quotGraph G' φ).E : ℤ)
              change Fintype.card (quotGraph G' φ).E ≤ 3 * Fintype.card W - 7 at hQle
              omega
            have hsum_sav0 : ∑ w : W, saving G' (F w) = 0 := by
              have hnn : 0 ≤ ∑ w : W, saving G' (F w) := sum_nonneg fun w _ => (hFsav w).1
              omega
            have hF1 : ∀ w : W, (F w).card = 1 := by
              intro w
              have hs0 : saving G' (F w) = 0 :=
                (sum_eq_zero_iff_of_nonneg fun w' _ => (hFsav w').1).mp hsum_sav0 w (mem_univ w)
              by_contra hne1
              have : 1 ≤ saving G' (F w) := (hFsav w).2.1 (by have := hFpos w; omega)
              omega
            have hφ_inj : Function.Injective φ := by
              intro v1 v2 heq
              have h1 : v1 ∈ F (φ v1) := mem_filter.mpr ⟨mem_univ _, rfl⟩
              have h2 : v2 ∈ F (φ v1) := mem_filter.mpr ⟨mem_univ _, heq.symm⟩
              exact Finset.card_le_one_iff.mp (le_of_eq (hF1 (φ v1))) h1 h2
            have hG'red : Z3Reduced G' := z3Reduced_of_quotGraph_bij G' φ ⟨hφ_inj, hsurj⟩ hQred
            exact hinf' (ih (n - 1) (by omega) (by omega) (by omega) G' hG'red hV' hE' β' hbal' hβ'ne)
          -- Construct the two splits!
          let pairs1 : Fin 1 → G.E × G.E := fun _ => (e1, e2)
          let pairs2 : Fin 1 → G.E × G.E := fun _ => (e3, e4)
          obtain ⟨o1, ho1⟩ := orient_two_edges G u e3 e4 h34 he3 he4 (β u) hβ0
          obtain ⟨o2, ho2⟩ := orient_two_edges G u e1 e2 h12 he1 he2 (β u) hβ0
          have hunp1_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 1 => ({(pairs1 k).1, (pairs1 k).2} : Finset G.E)) = {e3, e4} := by
            ext e; simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, pairs1, h4eq]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact (hnot ⟨0, Or.inl rfl⟩).elim
              · exact (hnot ⟨0, Or.inr rfl⟩).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun ⟨_, h⟩ => h.elim h13.symm h23.symm⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun ⟨_, h⟩ => h.elim h14.symm h24.symm⟩
          have hunp2_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 1 => ({(pairs2 k).1, (pairs2 k).2} : Finset G.E)) = {e1, e2} := by
            ext e; simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, pairs2, h4eq]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hnot ⟨0, Or.inl rfl⟩).elim
              · exact (hnot ⟨0, Or.inr rfl⟩).elim
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, fun ⟨_, h⟩ => h.elim h13 h14⟩
              · exact ⟨Or.inr (Or.inl rfl), fun ⟨_, h⟩ => h.elim h23 h24⟩
          obtain ⟨hbal1, hlift1⟩ := splitGraph_lift G hsimp u pairs1
            (fun _ => ⟨he1, he2⟩) (fun _ => h12) (fun k1 k2 hne => (hne (Subsingleton.elim k1 k2)).elim)
            β hbal o1 (by dsimp only; rw [hunp1_eq]; exact ho1)
          obtain ⟨hbal2, hlift2⟩ := splitGraph_lift G hsimp u pairs2
            (fun _ => ⟨he3, he4⟩) (fun _ => h34) (fun k1 k2 hne => (hne (Subsingleton.elim k1 k2)).elim)
            β hbal o2 (by dsimp only; rw [hunp2_eq]; exact ho2)
          by_cases hnz1 : (fun w : (splitGraph G hsimp u pairs1 (fun _ => ⟨he1, he2⟩) (fun _ => h12)).V =>
              β w.1 - ((∑ e ∈ cutEdges G {u} \ (univ.biUnion fun k : Fin 1 => ({(pairs1 k).1, (pairs1 k).2} : Finset G.E)),
                ((if G.h e = w.1 then osgn (o1 e) else 0) - (if G.t e = w.1 then osgn (o1 e) else 0)) : ℤ) : ZMod 3)) ≠ 0
          · exact hlift1 (hp7_split_ok pairs1 (fun _ => ⟨he1, he2⟩) (fun _ => h12) _ hbal1 hnz1)
          · push Not at hnz1
            have hnz2 : (fun w : (splitGraph G hsimp u pairs2 (fun _ => ⟨he3, he4⟩) (fun _ => h34)).V =>
                β w.1 - ((∑ e ∈ cutEdges G {u} \ (univ.biUnion fun k : Fin 1 => ({(pairs2 k).1, (pairs2 k).2} : Finset G.E)),
                  ((if G.h e = w.1 then osgn (o2 e) else 0) - (if G.t e = w.1 then osgn (o2 e) else 0)) : ℤ) : ZMod 3)) ≠ 0 := by
              intro hz2
              let w1 : {w : G.V // w ≠ u} := ⟨otherEnd G u e1, otherEnd_ne G u he1⟩
              have hval1 := congrFun hnz1 w1
              have hval2 := congrFun hz2 w1
              rw [hunp1_eq, sum_pair h34] at hval1
              rw [hunp2_eq, sum_pair h12] at hval2
              -- Neither `e3`, `e4`, nor `e2` is incident to `w1.1 = otherEnd G u e1`!
              have hnot_inc : ∀ e : G.E, e ∈ cutEdges G {u} → e ≠ e1 → G.h e ≠ w1.1 ∧ G.t e ≠ w1.1 := by
                intro e he hne
                have he' := (mem_filter.mp he).2
                have hne_end : otherEnd G u e ≠ w1.1 := fun h => hne (otherEnd_injOn G hsimp u he he1 h)
                unfold otherEnd at hne_end
                by_cases ht : G.t e = u
                · simp only [if_pos ht] at hne_end
                  exact ⟨hne_end, fun h => w1.2 (h.symm.trans ht)⟩
                · have hh : G.h e = u := by by_contra hc; exact he' (by simp [hc, ht])
                  simp only [if_neg ht] at hne_end
                  exact ⟨fun h => w1.2 (h.symm.trans hh), hne_end⟩
              obtain ⟨hh3, ht3⟩ := hnot_inc e3 he3 h13.symm
              obtain ⟨hh4, ht4⟩ := hnot_inc e4 he4 h14.symm
              obtain ⟨hh2, ht2⟩ := hnot_inc e2 he2 h12.symm
              simp only [Pi.zero_apply, if_neg hh3, if_neg ht3, if_neg hh4, if_neg ht4, sub_self, add_zero, Int.cast_zero, sub_zero] at hval1
              simp only [Pi.zero_apply, if_neg hh2, if_neg ht2, sub_self, add_zero] at hval2
              rw [hval1, zero_sub, neg_eq_zero] at hval2
              -- But `e1` IS incident to `w1.1`, contributing `± osgn (o2 e1) ≠ 0` in `ZMod 3`!
              have he1' := (mem_filter.mp he1).2
              by_cases ht1 : G.t e1 = u
              · have hh1 : G.h e1 = w1.1 := by simp [w1, otherEnd, ht1]
                have ht1' : G.t e1 ≠ w1.1 := fun h => w1.2 (h.symm.trans ht1)
                simp only [if_pos hh1, if_neg ht1', sub_zero] at hval2
                cases ho : o2 e1 <;> rw [ho] at hval2 <;> simp [osgn] at hval2
              · have hh1 : G.h e1 = u := by by_contra hc; exact he1' (by simp [hc, ht1])
                have ht1' : G.t e1 = w1.1 := by simp [w1, otherEnd, ht1]
                have hh1' : G.h e1 ≠ w1.1 := fun h => w1.2 (h.symm.trans hh1)
                simp only [if_neg hh1', if_pos ht1', zero_sub, Int.cast_neg, neg_eq_zero] at hval2
                cases ho : o2 e1 <;> rw [ho] at hval2 <;> simp [osgn] at hval2
            exact hlift2 (hp7_split_ok pairs2 (fun _ => ⟨he3, he4⟩) (fun _ => h34) _ hbal2 hnz2)

/-- For `7 ≤ n ≤ 12`, no `Z_3`-reduced `(n, 3n - 7)` graph exists. -/
theorem no_reduced_p7_exists (n : ℕ) (hn7 : 7 ≤ n) (hn12 : n ≤ 12) (G : MGraph)
    (hred : Z3Reduced G) (hV : Fintype.card G.V = n) (hE : Fintype.card G.E = 3 * n - 7) :
    False := by
  classical
  apply not_stronglyZ3_of_z3Reduced G hred (by omega)
  intro β hbal
  by_cases hne0 : β ≠ 0
  · exact no_reduced_p7_nonzero n (by omega) hn12 G hred hV hE β hbal hne0
  · push Not at hne0
    subst hne0
    have hsimp : Simple G := reduced_simple G hred
    have hsparse := reduced_sparse G hred
    obtain ⟨u, hdeg34, hcut2⟩ := reduced_p7_low_deg_cut G hred hn7 hn12 hV hE
    rcases hdeg34 with hd3 | hd4
    · -- `deg G u = 3, β = 0`: orient all 3 incident edges INTO `u` → nonzero residual on `G - u`!
      obtain ⟨e1, e2, e3, h12, h13, h23, h3eq⟩ := card_eq_three.mp hd3
      have he1 : e1 ∈ cutEdges G {u} := h3eq ▸ mem_insert_self _ _
      have he2 : e2 ∈ cutEdges G {u} := h3eq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have he3 : e3 ∈ cutEdges G {u} := h3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      let pairs0 : Fin 0 → G.E × G.E := fun k => Fin.elim0 k
      let G' := splitGraph G hsimp u pairs0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
      obtain ⟨hV', hE', _, hred'⟩ := splitGraph0_props G hsimp u
      let oIn : G.E → Bool := fun e => intoEdge G u e true
      have hunp_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)) = {e1, e2, e3} := by
        simp [h3eq]
      have hnot : e1 ∉ ({e2, e3} : Finset G.E) ∧ e2 ∉ ({e3} : Finset G.E) := by simp [h12, h13, h23]
      have hsum_in (v : G.V) :
          ∑ e ∈ ({e1, e2, e3} : Finset G.E),
            ((if G.h e = v then osgn (oIn e) else 0) - (if G.t e = v then osgn (oIn e) else 0)) =
          ((if v = u then 1 else 0) - (if v = otherEnd G u e1 then 1 else 0)) +
          ((if v = u then 1 else 0) - (if v = otherEnd G u e2 then 1 else 0)) +
          ((if v = u then 1 else 0) - (if v = otherEnd G u e3 then 1 else 0)) := by
        rw [sum_insert hnot.1, sum_insert hnot.2, sum_singleton,
          intoEdge_contrib G u he1 true v, intoEdge_contrib G u he2 true v, intoEdge_contrib G u he3 true v]
        simp only [osgn_true]; ring
      have hv1u : otherEnd G u e1 ≠ u := otherEnd_ne G u he1
      have hv2u : otherEnd G u e2 ≠ u := otherEnd_ne G u he2
      have hv3u : otherEnd G u e3 ≠ u := otherEnd_ne G u he3
      have hv12 : otherEnd G u e1 ≠ otherEnd G u e2 := fun h => h12 (otherEnd_injOn G hsimp u he1 he2 h)
      have hv13 : otherEnd G u e1 ≠ otherEnd G u e3 := fun h => h13 (otherEnd_injOn G hsimp u he1 he3 h)
      have hunp_u :
          let paired : Finset G.E := univ.biUnion fun k : Fin 0 => {(pairs0 k).1, (pairs0 k).2}
          let unp : Finset G.E := cutEdges G {u} \ paired
          ((∑ e ∈ unp, ((if G.h e = u then osgn (oIn e) else 0) -
            (if G.t e = u then osgn (oIn e) else 0)) : ℤ) : ZMod 3) = (0 : G.V → ZMod 3) u := by
        dsimp only; rw [hunp_eq, hsum_in u]
        simp only [if_true, if_neg hv1u.symm, if_neg hv2u.symm, if_neg hv3u.symm, sub_zero, Pi.zero_apply]
        decide
      obtain ⟨hbal', hlift⟩ := splitGraph_lift G hsimp u pairs0
        (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) 0 hbal oIn hunp_u
      have hnz : (fun w : G'.V =>
          (0 : G.V → ZMod 3) w.1 - ((∑ e ∈ cutEdges G {u} \ (univ.biUnion fun k : Fin 0 => ({(pairs0 k).1, (pairs0 k).2} : Finset G.E)),
            ((if G.h e = w.1 then osgn (oIn e) else 0) - (if G.t e = w.1 then osgn (oIn e) else 0)) : ℤ) : ZMod 3)) ≠ 0 := by
        intro hz
        have hv := congrFun hz ⟨otherEnd G u e1, hv1u⟩
        dsimp only at hv
        rw [hunp_eq, hsum_in _] at hv
        simp only [Pi.zero_apply, if_neg hv1u, if_true, if_neg hv12, if_neg hv13] at hv
        exact absurd hv (by decide)
      exact hlift (no_reduced_p7_nonzero (n - 1) (by omega) (by omega) G' (hred' hred)
        (by rw [hV', hV]) (by rw [hE', hE, hd3]; omega) _ hbal' hnz)
    · -- `deg G u = 4, β = 0`: split with `l = 2` pairs → `P(G') = 6` (`Tight`), feasible by `tight_stronglyZ3`!
      have hd4' : (cutEdges G {u}).card = 4 := hd4
      obtain ⟨e1, he1⟩ := card_pos.mp (by omega : 0 < (cutEdges G {u}).card)
      have hc3 : ((cutEdges G {u}).erase e1).card = 3 := by rw [card_erase_of_mem he1]; omega
      obtain ⟨e2, e3, e4, h23, h24, h34, her_eq⟩ := card_eq_three.mp hc3
      have h4eq : cutEdges G {u} = {e1, e2, e3, e4} := by rw [← insert_erase he1, her_eq]
      have h12 : e1 ≠ e2 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_self _ _)).1 h.symm
      have h13 : e1 ≠ e3 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_of_mem (mem_insert_self _ _))).1 h.symm
      have h14 : e1 ≠ e4 := fun h => (mem_erase.mp (her_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 h.symm
      have he2 : e2 ∈ cutEdges G {u} := h4eq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have he3 : e3 ∈ cutEdges G {u} := h4eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      have he4 : e4 ∈ cutEdges G {u} := h4eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      let pairs : Fin 2 → G.E × G.E := fun k => if k.1 = 0 then (e1, e2) else (e3, e4)
      have hp_inc : ∀ k, (pairs k).1 ∈ cutEdges G {u} ∧ (pairs k).2 ∈ cutEdges G {u} :=
        fun k => by fin_cases k <;> simp [pairs, he1, he2, he3, he4]
      have hp_ne : ∀ k, (pairs k).1 ≠ (pairs k).2 :=
        fun k => by fin_cases k <;> simp [pairs, h12, h34]
      have hp_disj : ∀ k1 k2 : Fin 2, k1 ≠ k2 →
          (pairs k1).1 ≠ (pairs k2).1 ∧ (pairs k1).1 ≠ (pairs k2).2 ∧
          (pairs k1).2 ≠ (pairs k2).1 ∧ (pairs k1).2 ≠ (pairs k2).2 := by
        intro k1 k2 hne; fin_cases k1 <;> fin_cases k2
        · exact (hne rfl).elim
        · simp [pairs, h13, h14, h23, h24]
        · simp [pairs, h13.symm, h23.symm, h14.symm, h24.symm]
        · exact (hne rfl).elim
      have hunp_eq : cutEdges G {u} \ (univ.biUnion fun k : Fin 2 => ({(pairs k).1, (pairs k).2} : Finset G.E)) = ∅ := by
        ext e
        simp only [Finset.mem_sdiff, mem_biUnion, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not, h4eq, mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl⟩
        · exact ⟨0, Or.inr rfl⟩
        · exact ⟨1, Or.inl rfl⟩
        · exact ⟨1, Or.inr rfl⟩
      let G' := splitGraph G hsimp u pairs hp_inc hp_ne
      obtain ⟨hbal', hlift⟩ := splitGraph_lift G hsimp u pairs hp_inc hp_ne hp_disj 0 hbal (fun _ => true)
        (by dsimp only; rw [hunp_eq, sum_empty, Int.cast_zero]; rfl)
      apply hlift
      by_contra hinf'
      obtain ⟨hconn', hbl'⟩ := splitGraph_connected_bridgeless G hsimp u pairs hp_inc hp_ne (by omega) hcut2
      have hsav' : ∀ X : Finset G'.V, 2 ≤ X.card → 1 ≤ saving G' X := by
        intro X hX2
        have hs := splitGraph_saving G hsimp hsparse u pairs hp_inc hp_ne hp_disj X
        by_cases h2 : X.card = 2
        · exact hs.1 h2
        · have : 2 ≤ saving G' X := hs.2 (by omega); omega
      obtain ⟨hP6, hP6_tight⟩ := critical_potential G' _ hconn' hbl' hbal' hinf' hsav'
      have hPeq := splitGraph_potential G hsimp u pairs hp_inc hp_ne
      have hPG : potential G = 7 := by unfold potential; omega
      change potential G' = potential G - 3 + (deg G u : ℤ) - (2 : ℕ) at hPeq
      have hT' : Tight G' := hP6_tight (by omega)
      have hV' : Fintype.card G'.V = n - 1 := by
        change Fintype.card {w : G.V // w ≠ u} = n - 1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]
      exact hinf' (tight_stronglyZ3 (n - 1) (by omega) G' hT' hV' _ hbal')

end Section5_BaseAndInduction

end ThreeFlowCritH2

/- ## Section 6: Final assembly of `OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1.H2` -/

theorem OMA.solution : OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1.H2 := by
  classical
  open Finset ThreeFlowCritH2 in
  intro n m hn7 hn12 hm _hmch t h hloopless _hinj hdel
  let G : MGraph := { V := Fin n, E := Fin m, t := t, h := h, loopless := hloopless }
  -- It suffices to prove `Feasible G 0`!
  suffices hfeas : Feasible G 0 by
    obtain ⟨o, ho⟩ := hfeas
    refine ⟨o, fun w => ?_⟩
    have hw := ho w
    unfold bdy3 bdyZ divg at hw
    rw [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
    simpa [G, osgn] using hw
  by_contra hinf
  -- Every single-edge deletion `G \ e` has a nowhere-zero `Z_3`-flow, which forces `Z3Reduced G`!
  have hred : Z3Reduced G := by
    intro S hS2 hZ3
    -- First, `innerEdges G S` must be nonempty (otherwise a balanced `(+1, -1)` boundary on `S` is infeasible).
    have hEne : (innerEdges G S).Nonempty := by
      by_contra hE0
      rw [not_nonempty_iff_eq_empty] at hE0
      obtain ⟨a, haS, b, hbS, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
      let βS : (induce G S).V → ZMod 3 := fun v => if v.1 = a then 1 else if v.1 = b then -1 else 0
      have hbalS : ThreeFlowCritH2.Balanced (induce G S) βS := by
        unfold ThreeFlowCritH2.Balanced βS
        rw [sum_coe_sort S (fun v : G.V => if v = a then (1 : ZMod 3) else if v = b then -1 else 0)]
        have hb_er : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, hbS⟩
        rw [← add_sum_erase S _ haS, ← add_sum_erase (S.erase a) _ hb_er]
        have hrest : ∑ x ∈ (S.erase a).erase b, (if x = a then (1 : ZMod 3) else if x = b then -1 else 0) = 0 :=
          sum_eq_zero fun x hx => by
            have hxb : x ≠ b := (mem_erase.mp hx).1
            have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx).2).1
            simp [hxa, hxb]
        rw [hrest]
        simp [hab.symm]
      obtain ⟨oS, hoS⟩ := hZ3 βS hbalS
      have h0 : bdy3 (induce G S) oS ⟨a, haS⟩ = 0 := by
        unfold bdy3 bdyZ divg
        have hEmp : IsEmpty (induce G S).E := ⟨fun e => by
          have : e.1 ∈ innerEdges G S := mem_filter.mpr ⟨mem_univ _, e.2⟩
          rw [hE0] at this; exact notMem_empty _ this⟩
        simp
      have h1 := hoS ⟨a, haS⟩
      rw [h0] at h1
      simp only [βS, if_true] at h1
      exact absurd h1 (by decide)
    obtain ⟨e0, he0⟩ := hEne
    obtain ⟨o0, ho0⟩ := hdel e0
    let Eout : Finset G.E := univ \ innerEdges G S
    have he0_not : e0 ∉ Eout := fun h => (Finset.mem_sdiff.mp h).2 he0
    -- For every `w ∉ S`, the sum of `o0` over `Eout` equals the `G \ e0` divergence, hence `≡ 0 (mod 3)`!
    have hEout_out : ∀ w : G.V, w ∉ S →
        ((∑ e ∈ Eout, ((if G.h e = w then osgn (o0 e) else 0) -
          (if G.t e = w then osgn (o0 e) else 0)) : ℤ) : ZMod 3) = 0 := by
      intro w hwS
      have hEq : ∑ e ∈ Eout, ((if G.h e = w then osgn (o0 e) else 0) -
            (if G.t e = w then osgn (o0 e) else 0)) =
          ∑ i : Fin m, ((if h i = w then (if e0 = i then 0 else if o0 i then (1 : ℤ) else -1) else 0) -
            (if t i = w then (if e0 = i then 0 else if o0 i then (1 : ℤ) else -1) else 0)) := by
        rw [← sum_subset (subset_univ Eout)]
        · refine sum_congr rfl fun e he => ?_
          have hne : e0 ≠ e := fun h => he0_not (h ▸ he)
          simp [G, osgn, hne]
        · intro e _ henot
          have hin : e ∈ innerEdges G S := by
            by_contra h; exact henot (Finset.mem_sdiff.mpr ⟨mem_univ _, h⟩)
          have h2 := (mem_filter.mp hin).2
          have hh : h e ≠ w := fun hc => hwS (hc ▸ h2.1)
          have ht : t e ≠ w := fun hc => hwS (hc ▸ h2.2)
          simp [hh, ht]
      rw [hEq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ho0 w
    let βS : (induce G S).V → ZMod 3 := fun v =>
      - ((∑ e ∈ Eout, ((if G.h e = v.1 then osgn (o0 e) else 0) -
        (if G.t e = v.1 then osgn (o0 e) else 0)) : ℤ) : ZMod 3)
    have hbalS : ThreeFlowCritH2.Balanced (induce G S) βS := by
      unfold ThreeFlowCritH2.Balanced βS
      rw [sum_neg_distrib, neg_eq_zero, ← Int.cast_sum,
        sum_coe_sort S (fun v : G.V => ∑ e ∈ Eout, ((if G.h e = v then osgn (o0 e) else 0) -
          (if G.t e = v then osgn (o0 e) else 0)))]
      have htot : ∑ v : G.V, ∑ e ∈ Eout, ((if G.h e = v then osgn (o0 e) else 0) -
          (if G.t e = v then osgn (o0 e) else 0)) = 0 := by
        rw [sum_comm]; refine sum_eq_zero fun e _ => by rw [sum_sub_distrib]; simp
      have hsplit := sum_add_sum_compl S (fun v : G.V => ∑ e ∈ Eout,
        ((if G.h e = v then osgn (o0 e) else 0) - (if G.t e = v then osgn (o0 e) else 0)))
      rw [htot] at hsplit
      have hcast : ((∑ v ∈ S, ∑ e ∈ Eout, ((if G.h e = v then osgn (o0 e) else 0) -
            (if G.t e = v then osgn (o0 e) else 0)) : ℤ) : ZMod 3) +
          ((∑ v ∈ Sᶜ, ∑ e ∈ Eout, ((if G.h e = v then osgn (o0 e) else 0) -
            (if G.t e = v then osgn (o0 e) else 0)) : ℤ) : ZMod 3) = 0 := by
        rw [← Int.cast_add, hsplit, Int.cast_zero]
      have hSc0 : ((∑ v ∈ Sᶜ, ∑ e ∈ Eout, ((if G.h e = v then osgn (o0 e) else 0) -
            (if G.t e = v then osgn (o0 e) else 0)) : ℤ) : ZMod 3) = 0 := by
        rw [Int.cast_sum]
        exact sum_eq_zero fun w hw => hEout_out w (mem_compl.mp hw)
      rw [hSc0, add_zero] at hcast
      exact hcast
    obtain ⟨oS, hoS⟩ := hZ3 βS hbalS
    let oFull : G.E → Bool := fun e => if h : G.h e ∈ S ∧ G.t e ∈ S then oS ⟨e, h⟩ else o0 e
    apply hinf
    refine ⟨oFull, fun v => ?_⟩
    have hdisj : Disjoint (innerEdges G S) Eout := disjoint_sdiff
    have hunion : innerEdges G S ∪ Eout = univ := union_sdiff_of_subset (subset_univ _)
    have hsplit_v : bdyZ G oFull v =
        (∑ e ∈ innerEdges G S, ((if G.h e = v then osgn (oFull e) else 0) - (if G.t e = v then osgn (oFull e) else 0))) +
        (∑ e ∈ Eout, ((if G.h e = v then osgn (o0 e) else 0) - (if G.t e = v then osgn (o0 e) else 0))) := by
      unfold bdyZ divg; dsimp only
      rw [← hunion, sum_union hdisj]
      congr 1
      refine sum_congr rfl fun e he => ?_
      have hnot : ¬ (G.h e ∈ S ∧ G.t e ∈ S) := fun h2 =>
        (Finset.mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _, h2⟩)
      simp only [oFull, dif_neg hnot]
    unfold bdy3
    rw [hsplit_v, Int.cast_add, Pi.zero_apply]
    by_cases hvS : v ∈ S
    · have hinner_eq : (∑ e ∈ innerEdges G S,
          ((if G.h e = v then osgn (oFull e) else 0) - (if G.t e = v then osgn (oFull e) else 0))) =
          bdyZ (induce G S) oS ⟨v, hvS⟩ := by
        unfold bdyZ divg; dsimp only
        rw [← sum_coe_sort (innerEdges G S) (fun e => (if G.h e = v then osgn (oFull e) else 0) -
          (if G.t e = v then osgn (oFull e) else 0))]
        symm
        refine Fintype.sum_equiv
          { toFun := fun e => ⟨e.1, mem_filter.mpr ⟨mem_univ _, e.2⟩⟩
            invFun := fun e => ⟨e.1, (mem_filter.mp e.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun e => ?_
        have ho_in : oFull e.1 = oS e := by simp only [oFull, dif_pos e.2]
        by_cases h1 : G.h e.1 = v <;> by_cases h2 : G.t e.1 = v <;>
          simp [Subtype.ext_iff, ho_in, h1, h2]
      rw [hinner_eq]
      have h' := hoS ⟨v, hvS⟩
      unfold bdy3 at h'
      rw [h']
      simp [βS]
    · have hinner0 : ∑ e ∈ innerEdges G S,
          ((if G.h e = v then osgn (oFull e) else 0) - (if G.t e = v then osgn (oFull e) else 0)) = 0 :=
        sum_eq_zero fun e he => by
          have h2 := (mem_filter.mp he).2
          have hh : G.h e ≠ v := fun hc => hvS (hc ▸ h2.1)
          have ht : G.t e ≠ v := fun hc => hvS (hc ▸ h2.2)
          simp [hh, ht]
      rw [hinner0, Int.cast_zero, zero_add]
      exact hEout_out v hvS
  exact no_reduced_p7_exists n hn7 hn12 G hred (by simp [G]) (by simp [G, hm])
