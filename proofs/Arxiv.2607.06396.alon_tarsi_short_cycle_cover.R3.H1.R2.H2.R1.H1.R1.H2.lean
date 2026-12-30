import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1_H1_R1
import Mathlib

/-! The odd components of the 2-factor are separated by cuts of odd
size at least nine. We route an integral unit-capacity flow of value
nine between them and propagate all 84 triples through its acyclic
support. Each triple gives four even subgraphs. Averaging the local
cost of these covers yields the length bound. No order restriction is
needed in this argument.

Nine routes require a sharper estimate at even components. An alternating
balanced core is paired by recursion. Exact counts on this core, followed
by a choice of external partners and a swap of two routes, suffice for
all of the exceptional parameter cases. The choice of routing is fixed
before averaging. No external data or enumeration of graphs is used.

The contraction and three-route idea is related to Hägglund and
Markström, Theorem 4.2 (2013). See also the approach to the cyclic
cut branches described in the upstream reductions for this problem. -/

/- Unit-capacity flows on finite directed multigraphs. Edge names are retained
so that parallel edges correspond to distinct matching edges after contraction. -/

namespace PortFlow

open Finset
variable {D E : Type} [DecidableEq D] [DecidableEq E]

def delta (a x : D) : ℤ := if a = x then 1 else 0

def net (u v : E → D) (P : Finset E) (x : D) : ℤ :=
  ∑ e ∈ P, (delta (u e) x - delta (v e) x)

def flow (u v : E → D) (a b : D) (k : ℕ) (P : Finset E) : Prop :=
  ∀ x, net u v P x = (k : ℤ) * (delta a x - delta b x)

def change (u v : E → D) (P Q : Finset E) (S : Finset D) : Prop :=
  ∀ e, (u e ∉ S ∨ v e ∉ S) → (e ∈ Q ↔ e ∈ P)

def reach (u v : E → D) (P : Finset E) (a : D) (S : Finset D) : Prop :=
  ∀ y ∈ S, ∃ Q, change u v P Q S ∧
    ∀ x, net u v Q x = net u v P x + (delta a x - delta y x)

variable {u v : E → D} {a b : D} {P Q : Finset E} {S : Finset D}

lemma reach.grow (h : reach u v P a S) {z : D}
    (hq : change u v P Q (insert z S))
    (hv : ∀ x, net u v Q x = net u v P x + (delta a x - delta z x)) :
    reach u v P a (insert z S) := by
  intro y hy
  rcases mem_insert.mp hy with rfl | hm
  · exact ⟨Q,hq,hv⟩
  obtain ⟨R,hR,hr⟩ := h y hm
  refine ⟨R,?_,hr⟩
  intro e he
  apply hR
  exact he.imp (mt (mem_insert_of_mem ·)) (mt (mem_insert_of_mem ·))

lemma reach.growOut (h : reach u v P a S) {e : E}
    (hx : u e ∈ S) (hy : v e ∉ S) (hp : e ∉ P) :
    reach u v P a (insert (v e) S) := by
  obtain ⟨Q,hq,hv⟩ := h _ hx
  have hn : e ∉ Q := mt (hq e (Or.inr hy)).mp hp
  apply h.grow (Q := insert e Q)
  · intro i hi
    have he : i ≠ e := by
      rintro rfl
      exact hi.elim (fun t => t (mem_insert_of_mem hx)) (fun t => t (mem_insert_self _ _))
    rw [mem_insert, or_iff_right he]
    exact hq i (hi.imp (mt (mem_insert_of_mem ·)) (mt (mem_insert_of_mem ·)))
  · intro x
    have he : net u v (insert e Q) x = delta (u e) x - delta (v e) x + net u v Q x :=
      sum_insert hn
    rw [he, hv]
    omega

lemma reach.growIn (h : reach u v P a S) {e : E}
    (hx : v e ∈ S) (hy : u e ∉ S) (hp : e ∈ P) :
    reach u v P a (insert (u e) S) := by
  obtain ⟨Q,hq,hv⟩ := h _ hx
  have hn : e ∈ Q := (hq e (Or.inl hy)).mpr hp
  apply h.grow (Q := Q.erase e)
  · intro i hi
    have he : i ≠ e := by
      rintro rfl
      exact hi.elim (fun t => t (mem_insert_self _ _)) (fun t => t (mem_insert_of_mem hx))
    rw [mem_erase, and_iff_right he]
    exact hq i (hi.imp (mt (mem_insert_of_mem ·)) (mt (mem_insert_of_mem ·)))
  · intro x
    have he : delta (u e) x - delta (v e) x + net u v (Q.erase e) x = net u v Q x :=
      add_sum_erase _ (fun i => delta (u i) x - delta (v i) x) hn
    rw [hv] at he
    omega

lemma net_set (u v : E → D) (P : Finset E) (S : Finset D) :
    ∑ x ∈ S, net u v P x =
      ∑ e ∈ P, ((if u e ∈ S then (1:ℤ) else 0) - (if v e ∈ S then 1 else 0)) := by
  unfold net
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  simp [delta]

variable [Fintype E] [Fintype D]

def boundary (u v : E → D) (S : Finset D) :=
  univ.filter fun e => u e ∈ S ∧ v e ∉ S

lemma outgoingNet (hout : ∀ e, u e ∈ S → v e ∉ S → e ∈ P)
    (hin : ∀ e, v e ∈ S → u e ∉ S → e ∉ P) :
    ∑ x ∈ S, net u v P x = ((boundary u v S).card : ℤ) := by
  rw [net_set]
  have hs : boundary u v S ⊆ P := by
    intro i hi
    obtain ⟨_,hi,hj⟩ := mem_filter.mp hi
    exact hout i hi hj
  rw [← sum_subset hs (f := fun e =>
    (if u e ∈ S then (1:ℤ) else 0) - (if v e ∈ S then 1 else 0)) (by
      intro e he h
      by_cases hu : u e ∈ S
      · have hv : v e ∈ S := by
          by_contra hv
          exact h (mem_filter.mpr ⟨mem_univ _,hu,hv⟩)
        simp [hu,hv]
      · have hv : v e ∉ S := fun hv => hin e hv hu he
        simp [hu,hv])]
  have eq : (∑ e ∈ boundary u v S, ((if u e ∈ S then (1:ℤ) else 0) -
      (if v e ∈ S then 1 else 0))) = ∑ _ ∈ boundary u v S, (1 : ℤ) := by
    apply sum_congr rfl
    intro e he
    obtain ⟨_,hu,hv⟩ := mem_filter.mp he
    simp [hu,hv]
  rw [eq]
  simp

lemma improve {k : ℕ} (h : flow u v a b k P)
    (hcut : ∀ S : Finset D, a ∈ S → b ∉ S → k < (boundary u v S).card) :
    ∃ Q, flow u v a b (k + 1) Q := by
  classical
  let good : Finset (Finset D) := univ.filter (fun S => a ∈ S ∧ reach u v P a S)
  have hs : ({a} : Finset D) ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,?_⟩
    intro y hy
    rw [mem_singleton] at hy
    subst y
    exact ⟨P,fun _ _ => Iff.rfl,fun x => by simp⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image good Finset.card ⟨_,hs⟩
  obtain ⟨_,ha,hr⟩ := mem_filter.mp hS
  by_cases hb : b ∈ S
  · obtain ⟨Q,_,hq⟩ := hr b hb
    refine ⟨Q,fun x => ?_⟩
    rw [hq, h x]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hmax : ∀ z ∉ S, ¬ reach u v P a (insert z S) := by
    intro z hz hr'
    have hle := hm (insert z S) (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem ha,hr'⟩)
    rw [card_insert_of_notMem hz] at hle
    omega
  have he : ∑ x ∈ S, net u v P x = ((boundary u v S).card : ℤ) :=
    outgoingNet (fun e hu hv => by
      by_contra hn
      exact hmax _ hv (hr.growOut hu hv hn))
      (fun e hv hu hP => hmax _ hu (hr.growIn hv hu hP))
  have bound := hcut S ha hb
  unfold flow at h
  simp only [h, ← mul_sum, sum_sub_distrib] at he
  simp [delta,ha,hb] at he
  omega

theorem feasible {n : ℕ}
    (hcut : ∀ S : Finset D, a ∈ S → b ∉ S → n ≤ (boundary u v S).card) :
    ∃ P, flow u v a b n P := by
  induction n with
  | zero => exact ⟨∅,fun x => by simp [net]⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih (fun S ha hb => Nat.le_of_succ_le (hcut S ha hb))
    exact improve hP hcut

def closed (u v : E → D) (P : Finset E) (S : Finset D) : Prop :=
  ∀ e ∈ P, u e ∈ S → v e ∈ S

lemma rank_of_sep (sep : ∀ e ∈ P, ∃ S, closed u v P S ∧ v e ∈ S ∧ u e ∉ S) :
    ∃ rank : D → ℕ, ∀ e ∈ P, rank (u e) < rank (v e) := by
  classical
  let above (x : D) := univ.filter (fun S : Finset D => closed u v P S ∧ x ∈ S)
  refine ⟨fun x => (above x).card, fun e he => card_lt_card ?_⟩
  obtain ⟨S,hS,hv,hu⟩ := sep e he
  constructor
  · intro Y hY
    obtain ⟨h,hc,hm⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨h,hc,hc e he hm⟩
  · intro h
    exact hu (mem_filter.mp (h (show S ∈ above (v e) from
      mem_filter.mpr ⟨mem_univ _,hS,hv⟩))).2.2

/-- If an edge cannot be separated by a forward-closed set, find a unit
of return flow on the remaining edges. Removing both shortens the flow. -/
lemma separate {n : ℕ} (h : flow u v a b n P)
    (hm : ∀ Q, flow u v a b n Q → P.card ≤ Q.card) (e : E) (he : e ∈ P) :
    ∃ S, closed u v P S ∧ v e ∈ S ∧ u e ∉ S := by
  classical
  by_contra bad
  let W := P.erase e
  let src := fun i : ↥W => u i.val
  let dst := fun i : ↥W => v i.val
  have hCut : ∀ S : Finset D, v e ∈ S → u e ∉ S → 1 ≤ (boundary src dst S).card := by
    intro S h₁ h₂
    have nc : ¬ closed u v P S := fun hc => bad ⟨S,hc,h₁,h₂⟩
    unfold closed at nc
    push Not at nc
    obtain ⟨i,hi,hu,hv⟩ := nc
    have hne : i ≠ e := fun eq => h₂ (eq ▸ hu)
    let q : ↥W := ⟨i,mem_erase.mpr ⟨hne,hi⟩⟩
    exact card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hu,hv⟩⟩
  obtain ⟨Q,hQ⟩ := feasible hCut
  let R := Q.image (fun i => i.val)
  have hs : R ⊆ W := by
    rintro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact z.property
  have hr (x : D) : net u v R x = delta (v e) x - delta (u e) x := by
    have ht := hQ x
    simp only [Nat.cast_one, one_mul] at ht
    unfold net R
    rw [sum_image (fun i _ j _ eq => Subtype.ext eq)]
    exact ht
  have hi : flow u v a b n (W \ R) := by
    intro x
    have h₁ : delta (u e) x - delta (v e) x + net u v W x = net u v P x :=
      add_sum_erase _ (fun i => delta (u i) x - delta (v i) x) he
    have h₂ : net u v (W \ R) x + net u v R x = net u v W x :=
      sum_sdiff (f := fun i => delta (u i) x - delta (v i) x) hs
    rw [hr] at h₂
    rw [h x] at h₁
    omega
  have hle : P.card ≤ W.card := (hm _ hi).trans (card_le_card sdiff_subset)
  exact (card_erase_lt_of_mem he).not_ge hle

theorem acyclic {n : ℕ} (hcut : ∀ S : Finset D, a ∈ S → b ∉ S → n ≤ (boundary u v S).card) :
    ∃ P, flow u v a b n P ∧ ∃ rank : D → ℕ, ∀ e ∈ P, rank (u e) < rank (v e) := by
  classical
  obtain ⟨Q,hQ⟩ := feasible hcut
  let good := univ.filter (flow u v a b n)
  obtain ⟨P,hP,hm⟩ := exists_min_image good Finset.card ⟨Q,mem_filter.mpr ⟨mem_univ _,hQ⟩⟩
  have hp := (mem_filter.mp hP).2
  exact ⟨P,hp,rank_of_sep (separate hp (fun R hR => hm R (mem_filter.mpr ⟨mem_univ _,hR⟩)))⟩

end PortFlow

namespace OddCut

lemma componentCycle {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    (h : F ≤ G) (hF : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2)
    (D : F.ConnectedComponent) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, F.connectedComponentMk v = D := by
  have hdeg (v : V) : (F.neighborSet v).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact hF v
  have hcyc : F.IsCycles := fun {v} _ => hdeg v
  obtain ⟨a, ha⟩ := D.nonempty_supp
  have hn : (F.neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdeg]; decide)
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hn
  refine ⟨a, p.mapLe h, (SimpleGraph.Walk.isCycle_mapLe h).mpr hp, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hv
  apply (D.mem_supp_iff v).mp
  rw [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph]
  exact hv

end OddCut

namespace PortFlow
open Finset SimpleGraph

/-- A fixed-point-free involution on a finite set partitions the set into pairs. -/
lemma paired_even {V : Type} [DecidableEq V] (g : V → V) (inv : Function.Involutive g)
    (ne : ∀ x, g x ≠ x) (S : Finset V) (stable : ∀ x ∈ S, g x ∈ S) :
    Even S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      have hg : g x ∈ S.erase x := mem_erase.mpr ⟨ne x, stable x hx⟩
      let R := (S.erase x).erase (g x)
      have hs : R ⊂ S := (erase_ssubset hg).trans (erase_ssubset hx)
      have hr : ∀ y ∈ R, g y ∈ R := by
        intro y hy
        obtain ⟨h₁,hy⟩ := mem_erase.mp hy
        obtain ⟨h₂,h₃⟩ := mem_erase.mp hy
        apply mem_erase.mpr
        refine ⟨fun e => h₂ (inv.injective e),mem_erase.mpr ⟨?_,stable y h₃⟩⟩
        intro e
        exact h₁ ((inv y).symm.trans (congrArg g e))
      obtain ⟨a, ha⟩ := ih R hs hr
      have h₁ := card_erase_add_one hx
      have h₂ : R.card + 1 = (S.erase x).card := card_erase_add_one hg
      exact ⟨a+1,by omega⟩
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact ⟨0,rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  {G F : SimpleGraph V} [DecidableRel G.Adj]

lemma complementMatching (h : F ≤ G) (hc : ∀ v, G.degree v = 3)
    (hd : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2) :
    ∃ g : V → V, Function.Involutive g ∧ (∀ v, g v ≠ v) ∧
      (∀ v w, g v = w ↔ G.Adj v w ∧ ¬ F.Adj v w) := by
  classical
  have single (v : V) : ∃ w, G.neighborFinset v \ F.neighborFinset v = {w} := by
    have hs : F.neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw
      exact (G.mem_neighborFinset _ _).mpr (h ((F.mem_neighborFinset _ _).mp hw))
    have hF : F.degree v = 2 := by
      rw [← F.card_neighborSet_eq_degree v, ← Nat.card_eq_fintype_card]
      exact hd v
    apply card_eq_one.mp
    rw [card_sdiff_of_subset hs,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,hc,hF]
  choose g hg using single
  have adj (v w : V) : g v = w ↔ G.Adj v w ∧ ¬ F.Adj v w := by
    have e := congrArg (fun s : Finset V => w ∈ s) (hg v)
    simpa only [mem_sdiff,mem_neighborFinset,mem_singleton,eq_comm (a := w)] using (iff_of_eq e).symm
  refine ⟨g,?_,?_,adj⟩
  · intro v
    obtain ⟨a,b⟩ := (adj v (g v)).mp rfl
    exact (adj (g v) v).mpr ⟨a.symm,fun e => b e.symm⟩
  · intro v e
    exact (adj v v).mp e |>.1.ne rfl

lemma oddUnion {D : Type} [DecidableEq D] (c : V → D) (S : Finset D) (a : D)
    (ha : a ∈ S) (hodd : Odd (Nat.card {v : V // c v = a}))
    (heven : ∀ b ∈ S, b ≠ a → ¬ Odd (Nat.card {v : V // c v = b})) :
    Odd (univ.filter (fun v => c v ∈ S)).card := by
  let k (b : D) := Nat.card {v : V // c v = b}
  have count : (univ.filter (fun v => c v ∈ S)).card = ∑ b ∈ S, k b := by
    have one (b : D) : k b = ∑ v : V, if c v = b then 1 else 0 := by
      simp [k, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [one]
    rw [sum_comm]
    simp
  have ev (R : Finset D) (hr : R ⊆ S.erase a) : Even (∑ b ∈ R, k b) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert b R hn ih =>
      have h := mem_erase.mp (hr (mem_insert_self b R))
      have h' : Even (k b) := Nat.not_odd_iff_even.mp (heven b h.2 h.1)
      rw [sum_insert hn]
      exact h'.add (ih (fun _ hm => hr (mem_insert_of_mem hm)))
  rw [count, ← add_sum_erase _ _ ha]
  exact hodd.add_even (ev _ Subset.rfl)

lemma oddBoundary {D : Type} [DecidableEq D] (c : V → D)
    (g : V → V) (inv : Function.Involutive g) (ne : ∀ x, g x ≠ x) (S : Finset D)
    (h : Odd (univ.filter fun v => c v ∈ S).card) :
    Odd (boundary c (c ∘ g) S).card := by
  let X := univ.filter fun v => c v ∈ S
  let B := boundary c (c ∘ g) S
  have eq : ∀ x, x ∈ X \ B ↔ c x ∈ S ∧ c (g x) ∈ S := by
    intro x
    simp [X,B,boundary]
    tauto
  have hh : Even (X \ B).card := by
    apply paired_even g inv ne
    intro x hx
    obtain ⟨h₁,h₂⟩ := (eq x).mp hx
    exact (eq _).mpr ⟨h₂,by rw [inv x];exact h₁⟩
  have sub : B ⊆ X := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  have ht : (X \ B).card + B.card = X.card := card_sdiff_add_card_eq_card sub
  change Odd X.card at h
  change Odd B.card
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hh
  exact ⟨a-b,by omega⟩

def largeCut (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Prop :=
  ∀ S : Finset V,
    (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
    (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
    t ≤ (G.edgeFinset.filter (fun e =>
      ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card

lemma cutLift [DecidableEq F.ConnectedComponent]
    (h : F ≤ G) (hd : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2)
    (g : V → V) (hg : ∀ v w, g v = w ↔ G.Adj v w ∧ ¬ F.Adj v w)
    (a b : F.ConnectedComponent) (S : Finset F.ConnectedComponent)
    (ha : a ∈ S) (hb : b ∉ S) {t : ℕ} (hcut : largeCut G t) :
    t ≤ (boundary F.connectedComponentMk (F.connectedComponentMk ∘ g) S).card := by
  classical
  let c := F.connectedComponentMk
  let X := univ.filter (fun x => c x ∈ S)
  have hx (v : V) : v ∈ X ↔ c v ∈ S := by simp [X]
  obtain ⟨p,P,hp,hP⟩ := OddCut.componentCycle h hd a
  obtain ⟨q,Q,hq,hQ⟩ := OddCut.componentCycle h hd b
  have low := hcut X ⟨p,P,hp,fun v hv => (hx v).mpr (by rw [show c v = a from hP v hv]; exact ha)⟩
    ⟨q,Q,hq,fun v hv hv' => hb ((hQ v hv) ▸ (hx v).mp hv')⟩
  let B := boundary c (c ∘ g) S
  have surj : G.edgeFinset.filter (fun e =>
        ∃ u ∈ X, ∃ v, v ∉ X ∧ e = s(u, v)) ⊆ B.image (fun u => s(u, g u)) := by
    intro e he
    obtain ⟨he,u,hu,v,hv,rfl⟩ := mem_filter.mp he
    have hadj : G.Adj u v := by simpa using he
    have nu : c u ∈ S := (hx u).mp hu
    have nv : c v ∉ S := fun t => hv ((hx v).mpr t)
    have e : g u = v := by
      apply (hg u v).mpr
      refine ⟨hadj,fun hf => nv ?_⟩
      have eq : c u = c v := ConnectedComponent.sound hf.reachable
      exact eq ▸ nu
    subst v
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,nu,nv⟩,rfl⟩
  exact low.trans ((card_le_card surj).trans card_image_le)

lemma routes [Fintype F.ConnectedComponent] [DecidableEq F.ConnectedComponent]
    (h : F ≤ G) (hc : ∀ v, G.degree v = 3)
    (hd : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2)
    (ho : Nat.card {D : F.ConnectedComponent //
      Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2)
    {t : ℕ} (he : Even t) (hcut : largeCut G t) :
    ∃ (g : V → V) (a b : F.ConnectedComponent) (P : Finset V)
      (r : F.ConnectedComponent → ℕ),
      Function.Involutive g ∧ (∀ x, g x ≠ x) ∧
      (∀ x y, g x = y ↔ G.Adj x y ∧ ¬ F.Adj x y) ∧ a ≠ b ∧
      (∀ x, Odd (Nat.card {v : V // F.connectedComponentMk v = x}) ↔ x = a ∨ x = b) ∧
      flow F.connectedComponentMk (F.connectedComponentMk ∘ g) a b (t+1) P ∧
      ∀ x ∈ P, r (F.connectedComponentMk x) < r (F.connectedComponentMk (g x)) := by
  classical
  obtain ⟨g,inv,ne,hg⟩ := complementMatching h hc hd
  obtain ⟨a,b,hn,hab⟩ := Nat.card_eq_two_iff.mp ho
  let c := F.connectedComponentMk
  have odds (x) : Odd (Nat.card {v : V // c v = x}) ↔ x = a.val ∨ x = b.val := by
    constructor
    · intro hx
      have ht : (⟨x,hx⟩ : {D : F.ConnectedComponent //
          Odd (Nat.card {v : V // F.connectedComponentMk v = D})}) ∈ ({a,b} : Set _) := by
        rw [hab]
        exact Set.mem_univ _
      rcases Set.mem_insert_iff.mp ht with l|r
      · exact Or.inl (congrArg Subtype.val l)
      · exact Or.inr (congrArg Subtype.val (Set.mem_singleton_iff.mp r))
    · rintro (rfl | rfl)
      · exact a.property
      · exact b.property
  have hsep : ∀ S, a.val ∈ S → b.val ∉ S → t+1 ≤ (boundary c (c ∘ g) S).card := by
    intro S ha hb
    have hu := oddUnion c S a.val ha a.property (by
      intro x hx hn hodd
      have he := ((odds x).mp hodd).resolve_left hn
      exact hb (he ▸ hx))
    have hB := oddBoundary c g inv ne S hu
    have hl : t ≤ (boundary c (c ∘ g) S).card := cutLift h hd g hg a.val b.val S ha hb hcut
    obtain ⟨j,hj⟩ := hB
    obtain ⟨l,hl'⟩ := he
    omega
  obtain ⟨P,hP,r,hr⟩ := acyclic hsep
  exact ⟨g,a.val,b.val,P,r,inv,ne,hg,fun e => hn (Subtype.ext e),odds,hP,hr⟩

end PortFlow

namespace PortFlow
open Finset SimpleGraph
variable {D V : Type} [DecidableEq D] [Fintype V] [DecidableEq V]
  {c : V → D} {g : V → V} {P : Finset V} {a b : D} {n : ℕ}

def front (c : V → D) (g : V → V) (P : Finset V) (S : Finset D) :=
  P.filter (fun x => c x ∈ S ∧ c (g x) ∉ S)

lemma front_net {S : Finset D} (hf : flow c (c ∘ g) a b n P)
    (h : ∀ v ∈ P, c (g v) ∈ S → c v ∈ S) :
    ((front c g P S).card : ℤ) = n * ((if a ∈ S then (1:ℤ) else 0) - (if b ∈ S then 1 else 0)) := by
  have h₁ : (∑ x ∈ S, net c (c ∘ g) P x) = ((front c g P S).card : ℤ) := by
    rw [net_set]
    have eq : ((front c g P S).card : ℤ) =
        ∑ e ∈ P, if c e ∈ S ∧ c (g e) ∉ S then (1 : ℤ) else 0 := by
      simp [front]
    rw [eq]
    apply sum_congr rfl
    intro x hx
    by_cases ht : c (g x) ∈ S
    · simp [ht,h x hx ht]
    · simp [ht]
  unfold flow at hf
  simp only [hf, ← mul_sum, sum_sub_distrib] at h₁
  rw [← h₁]
  simp [delta]

def block (c : V → D) (d : D) := univ.filter fun v => c v = d
def region (c : V → D) (S : Finset D) := univ.filter fun v => c v ∈ S

abbrev Mask := Finset (Fin 4)
abbrev Trial (n : ℕ) := Fin (n.choose 3)
abbrev Paint (V : Type) (n : ℕ) := Trial n → V → V → Mask

def marks (g : V → V) (A : Finset V) (M : Paint V n) (i : Trial n) :=
  A.filter fun x => M i x (g x) ≠ {0}

def frame (g : V → V) (A : Finset V) (M : Paint V n) : Prop :=
  A = ∅ ∨ (A.card = n ∧
    (∀ i : Trial n, ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
      M i x (g x) = {1,2} ∧ M i y (g y) = {1,3} ∧ M i z (g z) = {2,3} ∧
      marks g A M i = {x,y,z}) ∧
    ∀ Q ⊆ A, Q.card = 3 → ∃! i, marks g A M i = Q)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def localOK (M : Paint V n) (x : V) :=
  (∀ i y, G.Adj x y → (M i x y).Nonempty) ∧
  (∀ i k, Even ((G.neighborFinset x).filter fun y => k ∈ M i x y).card)

def balanced (M : Paint V n) (X : Finset V) :=
  5 * (∑ x ∈ X, ∑ i, ∑ y ∈ G.neighborFinset x, (M i x y).card)
    ≤ 21 * X.card * n.choose 3

def tiled (M : Paint V n) (X : Finset V) :=
  (∀ x ∈ X, localOK G M x) ∧
  (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → ∀ i, M i x y = M i y x) ∧ balanced G M X

def through (g : V → V) (X A B : Finset V) (M : Paint V n) : Prop :=
  ∃ N : Paint V n, tiled G N X ∧
    (∀ x ∈ X, ∀ i, N i x (g x) =
      if g x ∈ A then M i (g x) x else if x ∈ B then N i x (g x) else {0}) ∧
    frame g B (fun i x => if x ∈ X then N i x else M i x)

/-- A transition is local to the cycle X. The changed frontier ports arrive
from A or depart along B. All other frontier labels must be preserved. -/
def ports (g : V → V) (X A B : Finset V) :=
  (∀ x ∈ A, x ∉ X) ∧ (∀ x ∈ B, g x ∉ X) ∧
  (∀ x ∈ A, x ∉ B ↔ g x ∈ X) ∧ (∀ x ∈ B, x ∉ A ↔ x ∈ X) ∧
  (∀ x ∈ X, g x ∈ A → x ∉ B)

def solved (c : V → D) (g : V → V) (P : Finset V) (n : ℕ) (S : Finset D) :=
  ∃ M : Paint V n, frame g (front c g P S) M ∧ tiled G M (region c S) ∧
    ∀ x ∈ region c S, g x ∉ region c S → x ∉ P → ∀ i, M i x (g x) = {0}

variable {G}

lemma crossing {S : Finset D} {d : D}
    (hd : d ∉ S)
    (one : ∀ x ∈ P, g x ∉ P) :
    ports g (block c d) (front c g P S) (front c g P (insert d S)) := by
  simp only [ports,front,block,mem_filter,mem_insert,mem_univ,true_and]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro x ⟨_,hs,_⟩ eq
    exact hd (eq ▸ hs)
  · rintro x ⟨_,_,ht⟩ eq
    exact ht (.inl eq)
  · rintro x ⟨hp,hs,ht⟩
    simp [hp,hs,ht]
  · rintro x ⟨hp,hx,ht⟩
    have h : c (g x) ∉ S := fun h => ht (.inr h)
    rcases hx with he|hm
    · simp [hp,he,hd]
    · have ne : c x ≠ d := fun he => hd (he ▸ hm)
      simp [hp,hm,ne,h]
  · rintro x _ ⟨he,_⟩ ⟨hp,_⟩
    exact one x hp he

lemma joint {Y X : Finset V} {M N : Paint V n}
    (ht : tiled G M Y)
    (hu : tiled G N X)
    (dis : Disjoint Y X)
    (hx : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∀ i, N i x y = M i y x) :
    tiled G (fun i x => if x ∈ X then N i x else M i x) (Y ∪ X) := by
  obtain ⟨ha,hb,hc⟩ := ht
  obtain ⟨hd,he,hf⟩ := hu
  have out : ∀ x ∈ Y, x ∉ X := fun _ h => disjoint_left.mp dis h
  refine ⟨?_,?_,?_⟩
  · intro x h
    rcases mem_union.mp h with h|h
    · simpa only [localOK, if_neg (out x h)] using ha x h
    · simpa only [localOK, if_pos h] using hd x h

  · intro x h y k e i
    rcases mem_union.mp h with h|h <;> rcases mem_union.mp k with k|k
    · simpa only [if_neg (out x h),if_neg (out y k)] using hb x h y k e i
    · simpa only [if_neg (out x h),if_pos k] using (hx y k x h e.symm i).symm
    · simpa only [if_pos h,if_neg (out y k)] using hx x h y k e i
    · simpa only [if_pos h,if_pos k] using he x h y k e i
  · unfold balanced at hc hf ⊢
    let cost (L : Paint V n) (x : V) := ∑ i, ∑ y ∈ G.neighborFinset x, (L i x y).card
    let R : Paint V n := fun i x => if x ∈ X then N i x else M i x
    have p : ∑ x ∈ Y, cost R x = ∑ x ∈ Y, cost M x := by
      apply sum_congr rfl
      intro x h
      simp only [cost,R, if_neg (out x h)]
    have q : ∑ x ∈ X, cost R x = ∑ x ∈ X, cost N x := by
      apply sum_congr rfl
      intro x h
      simp only [cost,R, if_pos h]
    change 5 * (∑ x ∈ Y ∪ X, cost R x) ≤ _
    rw [sum_union dis,p,q,card_union_of_disjoint dis,mul_add,mul_add,add_mul]
    exact Nat.add_le_add hc hf

lemma extend {S : Finset D} {d : D} (hd : d ∉ S)
    (hv : Function.Involutive g)
    (hg : ∀ x y, G.Adj x y → c x = c y ∨ g x = y)
    (hl : ∀ x ∈ P, c (g x) ∈ S → c x ∈ S)
    (ih : solved G c g P n S)
    (step : ∀ M : Paint V n, frame g (front c g P S) M →
      through G g (block c d) (front c g P S) (front c g P (insert d S)) M) :
    solved G c g P n (insert d S) := by
  obtain ⟨M,hM,hN,hU⟩ := ih
  obtain ⟨N,hR,hm,hnew⟩ := step M hM
  have old (x) : x ∈ region c S ↔ c x ∈ S := by simp [region]
  have fresh (x) : x ∈ block c d ↔ c x = d := by simp [block]
  have union : region c (insert d S) = region c S ∪ block c d := by
    ext x
    simp [region,block,or_comm]
  have dis : Disjoint (region c S) (block c d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hd (((fresh x).mp hy) ▸ (old x).mp hx)
  refine ⟨_,hnew,?_,?_⟩
  · rw [union]
    apply joint hN hR dis
    intro x hx y hy he i
    have xo : c x ∉ S := fun h => disjoint_left.mp dis ((old x).mpr h) hx
    have yo := (old y).mp hy
    have hxy := (hg x y he).resolve_left (fun e => xo (e.symm ▸ yo))
    subst y
    have hn : x ∉ P := fun hp => xo (hl x hp yo)
    rw [hm x hx i]
    by_cases hp : g x ∈ P
    · have hi : g x ∈ front c g P S :=
        mem_filter.mpr ⟨hp,yo,by rw [hv x];exact xo⟩
      rw [if_pos hi]
    · have hi : g x ∉ front c g P S := fun h => hp (mem_filter.mp h).1
      have hq : x ∉ front c g P (insert d S) := fun h => hn (mem_filter.mp h).1
      rw [if_neg hi, if_neg hq]
      have e := hU (g x) hy (by rw [hv x]; exact fun h => xo ((old x).mp h)) hp i
      rw [hv x] at e
      exact e.symm
  · intro x hx ht hp i
    rw [union,mem_union] at hx ht
    have h₁ : g x ∉ region c S := fun h => ht (Or.inl h)
    by_cases hh : x ∈ block c d
    · have hi : g x ∉ front c g P S :=
        fun h => h₁ ((old _).mpr (mem_filter.mp h).2.1)
      have hq : x ∉ front c g P (insert d S) := fun h => hp (mem_filter.mp h).1
      rw [if_pos hh,hm x hh i, if_neg hi, if_neg hq]
    · rw [if_neg hh]
      exact hU x (hx.resolve_right hh) h₁ hp i

lemma front_cases {S : Finset D} (hf : flow c (c ∘ g) a b n P)
    (h : ∀ v ∈ P, c (g v) ∈ S → c v ∈ S) :
    (front c g P S).card = 0 ∨ (front c g P S).card = n := by
  have e := front_net hf h
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp only [ha,hb,sub_zero,sub_self,zero_sub,mul_one,mul_zero,
      mul_neg, ↓reduceIte] at e <;> omega

def transit (c : V → D) (g : V → V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (d : D) : Prop :=
  ∀ A B : Finset V, (A.card = 0 ∨ A.card = n) → (B.card = 0 ∨ B.card = n) →
    (Odd (block c d).card ↔ A.card ≠ B.card) → ports g (block c d) A B →
    ∀ M : Paint V n, frame g A M → through G g (block c d) A B M

lemma local_shape {S : Finset D} {d : D} (hd : d ∉ S)
    (ha : a ≠ b) (hn : 0 < n)
    (hf : flow c (c ∘ g) a b n P)
    (h : ∀ v ∈ P, c (g v) ∈ S → c v ∈ S)
    (h' : ∀ v ∈ P, c (g v) ∈ insert d S → c v ∈ insert d S)
    (ho : Odd (block c d).card ↔ d = a ∨ d = b) :
    Odd (block c d).card ↔ (front c g P S).card ≠ (front c g P (insert d S)).card := by
  rw [ho]
  have f := front_net hf h
  have l := front_net hf h'
  by_cases e : d = a
  · subst d
    simp only [mem_insert, Ne.symm ha, hd, or_false, false_or, eq_self,
      true_or, ↓reduceIte] at l f ⊢
    split_ifs at l f <;> simp only [mul_one,mul_zero,sub_self,zero_sub,sub_zero,mul_neg] at l f <;> simp only [true_iff] <;> omega
  by_cases r : d = b
  · subst d
    simp only [mem_insert,ha,hd, or_false, false_or, or_true, eq_self, ↓reduceIte] at l f ⊢
    split_ifs at l f <;> simp only [mul_one,mul_zero,sub_self,zero_sub,sub_zero,mul_neg] at l f <;> simp only [true_iff] <;> omega
  simp only [mem_insert,Ne.symm r,Ne.symm e,false_or] at l
  have heq := Int.ofNat_inj.mp (f.trans l.symm)
  simp [e,r,heq]

lemma sweep (hf : flow c (c ∘ g) a b n P) (ha : a ≠ b) (hn : 0 < n)
    (ho : ∀ d, Odd (block c d).card ↔ d = a ∨ d = b)
    (hv : Function.Involutive g)
    (hg : ∀ x y, G.Adj x y → c x = c y ∨ g x = y)
    (rank : D → ℕ) (hr : ∀ v ∈ P, rank (c v) < rank (c (g v)))
    (localStep : ∀ d, transit c g G n d)
    (S : Finset D) (down : ∀ v ∈ P, c (g v) ∈ S → c v ∈ S) :
    solved G c g P n S := by
  have one : ∀ x ∈ P, g x ∉ P := by
    intro x hx h
    have lt := hr _ h
    rw [hv] at lt
    exact lt.not_ge (hr x hx).le
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨d,hd,hmax⟩ := exists_max_image S rank hs
      have hl : ∀ v ∈ P, c (g v) ∈ S.erase d → c v ∈ S.erase d := by
        intro x hx h
        have hm := (mem_erase.mp h).2
        refine mem_erase.mpr ⟨?_,down _ hx hm⟩
        intro e
        have lt := hr x hx
        rw [e] at lt
        exact lt.not_ge (hmax (c (g x)) hm)
      have prev := ih _ (erase_ssubset hd) hl
      have hw : ∀ v ∈ P, c (g v) ∈ insert d (S.erase d) → c v ∈ insert d (S.erase d) := by
        rw [insert_erase hd]
        exact down
      have next := extend (d := d) (notMem_erase d S) hv hg hl prev
        (localStep d _ _ (front_cases hf hl) (front_cases hf hw)
          (local_shape (notMem_erase d S) ha hn hf hl hw (ho d))
          (crossing (notMem_erase d S) one))
      rwa [insert_erase hd] at next
    · rw [not_nonempty_iff_eq_empty.mp hs]
      refine ⟨fun _ _ _ => ∅,Or.inl ?_,?_⟩
      · simp [front]
      · simp [tiled,balanced,region]

omit [DecidableEq V] in
lemma select [Nonempty (Trial n)] {M : Paint V n}
    (hm : balanced G M univ) :
    ∃ i, 5 * (∑ v, ∑ w ∈ G.neighborFinset v, (M i v w).card) ≤
        21 * Fintype.card V := by
  by_contra! hall
  have hs := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Trial n)).Nonempty)
    (fun i _ => hall i)
  rw [sum_const,card_univ,smul_eq_mul, ← mul_sum, sum_comm] at hs
  unfold balanced at hm
  rw [card_univ] at hm
  rw [mul_comm (Fintype.card (Trial n))] at hs
  simp only [Trial,Fintype.card_fin] at hs
  exact (not_lt_of_ge hm) hs

end PortFlow

/- Convert symmetric sets of labels on the two orientations of each edge
to even undirected edge sets with the corresponding total size. -/

namespace OddCut
open SimpleGraph

/-- Double counting incidences of vertices, neighbors and labels.
The symmetry condition is needed only on adjacent pairs. -/
lemma masks {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : V → V → Finset (Fin 4))
    (sym : ∀ v w, G.Adj v w → M v w = M w v)
    (cover : ∀ v w, G.Adj v w → (M v w).Nonempty)
    (even : ∀ v i, Even ((G.neighborFinset v).filter (fun w => i ∈ M v w)).card)
    (budget : 5 * (∑ v, ∑ w ∈ G.neighborFinset v, (M v w).card) ≤ 21 * Fintype.card V) :
    ∃ S : Fin 4 → Finset (Sym2 V), (∀ i, S i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((S i).filter (fun e => v ∈ e)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i) ∧
      10 * (∑ i, (S i).card) ≤ 21 * Fintype.card V := by
  classical
  let H (i : Fin 4) : SimpleGraph V := {
    Adj := fun v w => G.Adj v w ∧ i ∈ M v w
    symm := ⟨fun v w h => ⟨h.1.symm, (sym v w h.1) ▸ h.2⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have nbr (i : Fin 4) (v : V) :
      (H i).neighborFinset v = (G.neighborFinset v).filter (fun w => i ∈ M v w) := by
    ext w
    rw [Finset.mem_filter, G.mem_neighborFinset, (H i).mem_neighborFinset]
  refine ⟨fun i => (H i).edgeFinset, ?_, ?_, ?_, ?_⟩
  · intro i
    exact edgeFinset_subset_edgeFinset.mpr (fun _ _ h => h.1)
  · intro i v
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree,
      ← card_neighborFinset_eq_degree, nbr]
    exact even v i
  · intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      have hvw := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      obtain ⟨i, hi⟩ := cover v w hvw
      exact ⟨i, mem_edgeFinset.mpr (((H i).mem_edgeSet).mpr ⟨hvw, hi⟩)⟩
  · have localSum (v : V) :
        ∑ i, (H i).degree v = ∑ w ∈ G.neighborFinset v, (M v w).card := by
      simp only [← card_neighborFinset_eq_degree, nbr, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have total :
        2 * (∑ i, (H i).edgeFinset.card) = ∑ v, ∑ w ∈ G.neighborFinset v, (M v w).card := by
      rw [Finset.mul_sum]
      simp only [← sum_degrees_eq_twice_card_edges]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => localSum v)
    rw [← total, ← Nat.mul_assoc] at budget
    exact budget

end OddCut

namespace PortFlow
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
  {G F : SimpleGraph V} [DecidableRel G.Adj]

lemma avgMasks [DecidableEq F.ConnectedComponent] (h : F ≤ G) (hc : ∀ v, G.degree v = 3)
    (hd : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2)
    (ho : Nat.card {D : F.ConnectedComponent //
      Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2)
    {t : ℕ} (ht : 2 ≤ t) (he : Even t) (hcut : largeCut G t)
    (hloc : ∀ g : V → V, Function.Involutive g → (∀ x, g x ≠ x) →
      (∀ x y, g x = y ↔ G.Adj x y ∧ ¬ F.Adj x y) →
      ∀ d, transit F.connectedComponentMk g G (t+1) d) :
    ∃ S : Fin 4 → Finset (Sym2 V), (∀ i, S i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((S i).filter (fun e => v ∈ e)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i) ∧
      10 * (∑ i, (S i).card) ≤ 21 * Fintype.card V := by
  classical
  have := Fintype.ofFinite F.ConnectedComponent
  obtain ⟨g,a,b,P,r,hi,hn,hg,hab,hodd,hf,hr⟩ := routes h hc hd ho he hcut
  have hs := sweep hf hab (Nat.succ_pos t) (fun d => by
    simpa [block,Nat.card_eq_fintype_card,Fintype.card_subtype] using hodd d)
    hi (G := G) (fun x y hxy => by
      by_cases hF : F.Adj x y
      · exact Or.inl (ConnectedComponent.sound hF.reachable)
      · exact Or.inr ((hg x y).mpr ⟨hxy,hF⟩))
    r hr (hloc g hi hn hg) univ (fun _ _ _ => mem_univ _)
  obtain ⟨M,_,hw,_⟩ := hs
  have heq : region F.connectedComponentMk univ = univ := by simp [region]
  rw [heq] at hw
  obtain ⟨ok,sym,bd⟩ := hw
  have : NeZero ((t+1).choose 3) := ⟨(Nat.choose_pos (by omega : 3 ≤ t+1)).ne'⟩
  obtain ⟨i,hi'⟩ := select bd
  exact OddCut.masks G (M i) (fun x y e => sym x (mem_univ x) y (mem_univ y) e i)
    (fun x y e => (ok x (mem_univ x)).1 i y e)
    (fun x k => (ok x (mem_univ x)).2 i k) hi'

end PortFlow

/- Cycle decomposition and assembly of short covers. -/

namespace OddCut
open SimpleGraph Arxiv.«2607.06396»

variable {V : Type*} [Fintype V] {G H K : SimpleGraph V}

/-- Removing a union of cycles from a graph of degree zero or two leaves
another graph of degree zero or two. Any vertex touched by the removed
cycles loses both of its incident edges. -/
lemma isCycles_diff (h : K ≤ H) (hH : H.IsCycles) (hK : K.IsCycles) :
    (H \ K).IsCycles := by
  intro v hv
  rw [neighborSet_sdiff] at hv ⊢
  have hnv : (H.neighborSet v).Nonempty := hv.mono Set.sdiff_subset
  have hk : K.neighborSet v = ∅ := by
    by_contra hne
    have hkv := Set.nonempty_iff_ne_empty.mpr hne
    have he : K.neighborSet v = H.neighborSet v :=
      Set.eq_of_subset_of_ncard_le (neighborSet_mono h v) (by rw [hH hnv, hK hkv])
    obtain ⟨x, hx, hnx⟩ := hv
    rw [he] at hnx
    exact hnx hx
  simpa only [hk, Set.sdiff_empty] using hH hnv

variable [DecidableEq V]

omit [Fintype V] in
/-- The edges of a cycle have multiplicity one. -/
lemma cycle_edges {a : V} {p : H.Walk a a} (hp : p.IsCycle)
    [Fintype ↑p.toSubgraph.spanningCoe.edgeSet] :
    p.toSubgraph.spanningCoe.edgeFinset = p.edges.toFinset ∧
    p.edges.toFinset.card = p.length := by
  constructor
  · ext e
    rw [mem_edgeFinset, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph,
      List.mem_toFinset]
    rfl
  · rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

/-- Partition the edges of a subgraph into simple cycles in the ambient
graph. Isolated vertices and the empty subgraph are allowed. -/
lemma decompose_cycles [Fintype ↑H.edgeSet] (h : H ≤ G) (hH : H.IsCycles) :
    ∃ C : Multiset (SimpleGraph.Cycle G), totalLength C = H.edgeFinset.card ∧
      ∀ e, e ∈ H.edgeFinset ↔ ∃ c ∈ C, e ∈ c.edges := by
  classical
  generalize hn : H.edgeFinset.card = n
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases hempty : H.edgeFinset = ∅
    · refine ⟨0, ?_, ?_⟩
      · simpa [hempty] using hn
      · simp [hempty]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨a, ha⟩ : ∃ a : V, (H.neighborSet a).Nonempty := by
      induction e using Sym2.inductionOn with
      | _ a b => exact ⟨a, b, (mem_edgeFinset.mp he : H.Adj a b)⟩
    have hac : a ∈ (H.connectedComponentMk a).supp :=
      ((H.connectedComponentMk a).mem_supp_iff a).mpr rfl
    obtain ⟨p, hp, _⟩ := hH.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hac ha
    let K := p.toSubgraph.spanningCoe
    have hK : K ≤ H := p.toSubgraph.spanningCoe_le
    have hsub : K.edgeFinset ⊆ H.edgeFinset := edgeFinset_subset_edgeFinset.mpr hK
    obtain ⟨hE, hlen⟩ := cycle_edges hp
    have hcost : (H \ K).edgeFinset.card + p.length = n := by
      rw [edgeFinset_sdiff, ← hlen, ← hE, Finset.card_sdiff_add_card_eq_card hsub, hn]
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp.not_nil
    have hrest := isCycles_diff hK hH hp.isCycles_spanningCoe_toSubgraph
    obtain ⟨D, hd, hcov⟩ := ih (H \ K).edgeFinset.card (by omega) (H := H \ K)
      (le_trans sdiff_le h) hrest rfl
    let c : SimpleGraph.Cycle G := ⟨a, p.mapLe h, (Walk.isCycle_mapLe h).mpr hp⟩
    have hce : ∀ e, e ∈ c.edges ↔ e ∈ K.edgeFinset := by
      intro f
      change f ∈ (p.mapLe h).edges ↔ f ∈ p.toSubgraph.spanningCoe.edgeFinset
      rw [Walk.edges_mapLe_eq_edges, hE, List.mem_toFinset]
    have hclen : c.length = p.length := Walk.length_mapLe h p
    refine ⟨D + {c}, ?_, ?_⟩
    · rw [totalLength_add, hd]
      simpa only [totalLength, Multiset.map_singleton, Multiset.sum_singleton, hclen] using hcost
    intro f
    rw [edgeFinset_sdiff] at hcov
    constructor
    · intro hf
      by_cases hfk : f ∈ K.edgeFinset
      · exact ⟨c, Multiset.mem_add.mpr (.inr (by simp)), (hce f).mpr hfk⟩
      obtain ⟨d, hdm, hdf⟩ := (hcov f).mp (Finset.mem_sdiff.mpr ⟨hf, hfk⟩)
      exact ⟨d, Multiset.mem_add.mpr (.inl hdm), hdf⟩
    · rintro ⟨d, hd, hdf⟩
      rcases Multiset.mem_add.mp hd with hdm | hdc
      · exact (Finset.mem_sdiff.mp ((hcov f).mpr ⟨d, hdm, hdf⟩)).1
      · obtain rfl := Multiset.mem_singleton.mp hdc
        exact hsub ((hce f).mp hdf)

omit [DecidableEq V] in
/-- A degree-zero-or-two hypothesis in the cardinality notation of the
registered reduction supplies precisely the needed cycle-graph property. -/
lemma isCycles_card (hdeg : ∀ v, Nat.card {u : V // H.Adj v u} = 0 ∨
    Nat.card {u : V // H.Adj v u} = 2) : H.IsCycles := by
  intro v hv
  have hc : (H.neighborSet v).ncard = 0 ∨ (H.neighborSet v).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact hdeg v
  exact hc.resolve_left ((Set.ncard_pos (Set.toFinite _)).mpr hv).ne'

/-- Assemble a cover from any finite family of subgraphs. An edge present
in several members contributes once for each such member. -/
lemma cover_from_cycles [DecidableRel G.Adj] {ι : Type*} [Fintype ι]
    (B : ι → SimpleGraph V) [∀ i, Fintype ↑(B i).edgeSet]
    (h : ∀ i, B i ≤ G) (hB : ∀ i, (B i).IsCycles)
    (hcover : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ (B i).edgeFinset) :
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
      totalLength C = ∑ i, (B i).edgeFinset.card := by
  classical
  choose C hlen hmem using fun i => decompose_cycles (h i) (hB i)
  refine ⟨∑ i, C i, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    obtain ⟨c, hc, hce⟩ := (hmem i e).mp hi
    exact ⟨c, Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hc⟩, hce⟩
  · suffices ∀ s : Finset ι, totalLength (∑ i ∈ s, C i) = ∑ i ∈ s, (B i).edgeFinset.card from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, totalLength_add, hlen, ih, Finset.sum_insert hi]

/-- Direct bridge to the target of the Alon–Tarsi reduction using an
integer edge-count inequality. -/
lemma short_cover_from_cycles [DecidableRel G.Adj] {ι : Type*} [Fintype ι]
    (B : ι → SimpleGraph V) [∀ i, Fintype ↑(B i).edgeSet]
    (h : ∀ i, B i ≤ G) (hB : ∀ i, (B i).IsCycles)
    (hcover : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ (B i).edgeFinset)
    (hbudget : 5 * (∑ i, (B i).edgeFinset.card) ≤ 7 * G.edgeFinset.card) :
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  obtain ⟨C, hc, hlen⟩ := cover_from_cycles B h hB hcover
  exact ⟨C, hc, (totalLength_le_seven_fifths_iff G C).mpr (by rw [hlen]; exact hbudget)⟩

/-- The cut argument can work entirely with finite edge sets. In a cubic
ambient graph even incidence implies degree zero or two. The required
edge budget is given in terms of the number of vertices. -/
lemma short_cover_of_even_sets [DecidableRel G.Adj] {ι : Type*} [Fintype ι]
    (hc : ∀ v, G.degree v = 3) (S : ι → Finset (Sym2 V))
    (hsub : ∀ i, S i ⊆ G.edgeFinset)
    (heven : ∀ i v, Even ((S i).filter fun e => v ∈ e).card)
    (hcover : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i)
    (hbudget : 10 * (∑ i, (S i).card) ≤ 21 * Fintype.card V) :
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  classical
  let B (i : ι) : SimpleGraph V := fromEdgeSet ↑(S i)
  have hes (i : ι) : (B i).edgeFinset = S i := by
    ext e
    rw [mem_edgeFinset]
    dsimp only [B]
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨And.left, fun he => ⟨he, not_isDiag_of_mem_edgeFinset (hsub i he)⟩⟩
  have hle (i : ι) : B i ≤ G :=
    edgeFinset_subset_edgeFinset.mp (by rw [hes]; exact hsub i)
  have hcyc (i : ι) : (B i).IsCycles := by
    apply isCycles_card
    intro v
    have hbound : (B i).degree v ≤ 3 := (degree_le_of_le (hle i)).trans_eq (hc v)
    have he : Even ((B i).degree v) := by
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hes]
      exact heven i v
    have hcard : Nat.card {u : V // (B i).Adj v u} = (B i).degree v := by
      rw [← (B i).card_neighborSet_eq_degree v, ← Nat.card_eq_fintype_card]
      rfl
    rw [hcard]
    obtain ⟨k, hk⟩ := he
    omega
  refine short_cover_from_cycles B hle hcyc ?_ ?_
  · simpa only [hes] using hcover
  · simp only [hes]
    have he := G.sum_degrees_eq_twice_card_edges
    simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul] at he
    omega

end OddCut

namespace PortFlow

def CycleRule (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : SimpleGraph V) [DecidableEq F.ConnectedComponent],
    F ≤ G → (∀ v, G.degree v = 3) →
    (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) →
    ∀ g : V → V, Function.Involutive g → (∀ x, g x ≠ x) →
    (∀ x y, g x = y ↔ G.Adj x y ∧ ¬ F.Adj x y) →
    ∀ d, transit F.connectedComponentMk g G n d

theorem fromRule8 (localPlan : CycleRule 9) :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1_H1_R1.H2 := by
  classical
  intro V _ _ G _ _ _ hc hyp _ hcuta
  obtain ⟨_,_,F,h,hF,ho⟩ := hyp
  obtain ⟨S,hs,he,hc',hb⟩ := avgMasks h hc hF ho (t:=8) (by decide)
    (by decide) hcuta (localPlan V G F h hc hF)
  exact OddCut.short_cover_of_even_sets hc S hs he hc' hb

end PortFlow

/- Enumerating the vertices of one component of a spanning 2-factor. -/

namespace PortFlow
open SimpleGraph

/-- Each component of a 2-regular simple graph has a cyclic ordering,
with every vertex represented exactly once, including the base vertex. -/
lemma enumerate {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableEq F.ConnectedComponent]
    (hd : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2) (d : F.ConnectedComponent) :
    ∃ (m : ℕ) (_ : NeZero m) (e : Fin m → V), 3 ≤ m ∧ Function.Injective e ∧
      (∀ v, F.connectedComponentMk v = d ↔ ∃ i, e i = v) ∧
      ∀ i : Fin m, F.Adj (e i) (e (i+1)) := by
  have hdeg (v : V) : (F.neighborSet v).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact hd v
  have hc : F.IsCycles := fun {v} _ => hdeg v
  obtain ⟨a, ha⟩ := d.nonempty_supp
  have hn : (F.neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdeg]; decide)
  obtain ⟨p, hp, hdv⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hn
  have hm : 3 ≤ p.length := hp.isCircuit.three_le_length
  let _ : NeZero p.length := ⟨by omega⟩
  refine ⟨p.length, inferInstance, fun i => p.getVert i.val, hm, ?_, ?_, ?_⟩
  · intro i j he
    exact Fin.ext (hp.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) he)
  · intro v
    rw [← d.mem_supp_iff, ← hdv, Walk.mem_verts_toSubgraph]
    constructor
    · intro hv
      obtain ⟨n, hn, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨⟨0, by omega⟩, (p.getVert_zero.trans p.getVert_length.symm).trans hn⟩
      · exact ⟨⟨n, hlt⟩, hn⟩
    · rintro ⟨i, rfl⟩
      exact p.getVert_mem_support i.val
  · intro i
    change F.Adj (p.getVert i.val) (p.getVert (i+1).val)
    have ha := p.adj_getVert_succ i.isLt
    rw [Fin.val_add]
    change F.Adj (p.getVert i.val) (p.getVert ((i.val + 1 % p.length) % p.length))
    rw [Nat.add_mod_mod]
    have hle : i.val + 1 ≤ p.length := i.isLt
    rcases hle.eq_or_lt with hl | hl
    · rw [hl, Nat.mod_self, p.getVert_zero]
      rw [hl, p.getVert_length] at ha
      exact ha
    · rw [Nat.mod_eq_of_lt hl]
      exact ha

end PortFlow

/- Optional interface from a cycle ordering to component sums and masks. -/
namespace PortFlow
open Finset SimpleGraph

lemma enumeration_image {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    [DecidableEq F.ConnectedComponent] {d : F.ConnectedComponent}
    {m : ℕ} {e : Fin m → V}
    (range : ∀ v, F.connectedComponentMk v = d ↔ ∃ i, e i = v) :
    univ.filter (fun v => F.connectedComponentMk v = d) = univ.image e := by
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_image, range]

lemma enumeration_size {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    [DecidableEq F.ConnectedComponent] {d : F.ConnectedComponent}
    {m : ℕ} {e : Fin m → V} (inj : Function.Injective e)
    (range : ∀ v, F.connectedComponentMk v = d ↔ ∃ i, e i = v) :
    Nat.card {v // F.connectedComponentMk v = d} = m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, enumeration_image range,
    card_image_of_injective _ inj, card_univ, Fintype.card_fin]

lemma enumeration_neighbors {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (h : F ≤ G) (hc : ∀ v, G.degree v = 3)
    {g : V → V} (hg : ∀ v w, g v = w ↔ G.Adj v w ∧ ¬ F.Adj v w)
    {m : ℕ} [NeZero m] {e : Fin m → V} (hm : 3 ≤ m) (inj : Function.Injective e)
    (adj : ∀ i : Fin m, F.Adj (e i) (e (i+1))) (i : Fin m) :
    e (i-1) ≠ e (i+1) ∧ e (i-1) ≠ g (e i) ∧ e (i+1) ≠ g (e i) ∧
      G.neighborFinset (e i) = {e (i-1), e (i+1), g (e i)} := by
  have prev : F.Adj (e i) (e (i-1)) := by
    simpa only [sub_add_cancel] using (adj (i-1)).symm
  have hi := (hg (e i) (g (e i))).mp rfl
  have hs : e (i-1) ≠ e (i+1) := by
    intro eq
    have he : i + (0:Fin m) = i + (1 + 1) := by
      simpa only [add_zero, add_assoc] using (sub_eq_iff_eq_add.mp (inj eq))
    have hv := congrArg Fin.val (add_left_cancel he)
    change 0 = (1 % m + 1 % m) % m at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 1+1 < m)] at hv
    omega
  have hl : e (i-1) ≠ g (e i) := fun he => hi.2 (he ▸ prev)
  have hr : e (i+1) ≠ g (e i) := fun he => hi.2 (he ▸ adj i)
  refine ⟨hs, hl, hr, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (h prev)
    · exact (G.mem_neighborFinset _ _).mpr (h (adj i))
    · exact (G.mem_neighborFinset _ _).mpr hi.1
  · rw [card_neighborFinset_eq_degree, hc, card_insert_of_notMem (by simp [hs, hl]),
      card_insert_of_notMem (by simp [hr]), card_singleton]
end PortFlow

namespace PortFlow
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {m n : ℕ} [NeZero m]

/-- The masks on three edges meeting at a vertex cover all three edges
and each of the four selected edge sets has even incidence. -/
def admissible (p q r : Mask) :=
  p.Nonempty ∧ q.Nonempty ∧ r.Nonempty ∧ ∀ k : Fin 4,
    Even ((if k ∈ p then 1 else 0) + (if k ∈ q then 1 else 0) +
      (if k ∈ r then 1 else 0) : ℕ)

def weave (e : Fin m → V) (g : V → V) (X A B : Finset V) (M : Paint V n) : Prop :=
  ∃ (P : Trial n → V → Mask) (C : Trial n → Fin m → Mask),
    frame g B (fun i x _ => P i x) ∧
    (∀ i, ∀ x ∉ X, P i x = M i x (g x)) ∧
    (∀ i, ∀ x ∈ X, g x ∈ A → P i x = M i (g x) x) ∧
    (∀ i, ∀ x ∈ X, g x ∉ A → x ∉ B → P i x = {0}) ∧
    (∀ j i, admissible (P i (e j)) (C i j) (C i (j-1))) ∧
    5 * (∑ j, ∑ i, ((P i (e j)).card + (C i j).card + (C i (j-1)).card))
      ≤ 21 * m * n.choose 3

def wordRule (n m : ℕ) [NeZero m] : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (g : V → V),
    Function.Involutive g → (∀ x, g x ≠ x) →
    ∀ e : Fin m → V, Function.Injective e →
    ∀ A B : Finset V, (A.card = 0 ∨ A.card = n) → (B.card = 0 ∨ B.card = n) →
    (Odd m ↔ A.card ≠ B.card) → ports g (univ.image e) A B →
    ∀ M : Paint V n, frame g A M → weave e g (univ.image e) A B M

end PortFlow

namespace PortFlow
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {m n : ℕ} [NeZero m]

lemma frame_congr {g : V → V} {A : Finset V} {M N : Paint V n}
    (eq : ∀ i x, M i x (g x) = N i x (g x)) (h : frame g A M) : frame g A N := by
  unfold frame marks at *
  simp_rw [eq] at h
  exact h

lemma triple (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : V → Mask) (ok : admissible (f a) (f b) (f c)) :
    (∀ y ∈ ({a,b,c} : Finset V), (f y).Nonempty) ∧
    (∀ i, Even (({a,b,c} : Finset V).filter fun y => i ∈ f y).card) ∧
    (∑ y ∈ ({a,b,c} : Finset V), (f y).card) = (f a).card + (f b).card + (f c).card := by
  obtain ⟨ha,hb,hc,h⟩ := ok
  have hn : a ∉ ({b,c} : Finset V) := by simp [hab,hac]
  have hm : b ∉ ({c} : Finset V) := by simp [hbc]
  refine ⟨?_,?_,?_⟩
  · simp [ha,hb,hc]
  · intro i
    rw [← Nat.cast_id (({a,b,c} : Finset V).filter fun y => i ∈ f y).card, ← sum_boole, sum_insert hn, sum_insert hm, sum_singleton, ← add_assoc]
    exact h i
  · rw [sum_insert hn, sum_insert hm, sum_singleton, ← add_assoc]

theorem ofWords (rule : ∀ (m : ℕ) [NeZero m], 3 ≤ m → wordRule n m) : CycleRule n := by
  intro V ft eq G dec F decF sub hc hd g inv ne hg d
  obtain ⟨m,hz,e,hm,inj,hr,adj⟩ := enumerate F hd d
  have he : block F.connectedComponentMk d = univ.image e := enumeration_image hr
  have hsize : (univ.image e).card = m := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  intro A B hA hB odd port M cfg
  rw [he,hsize] at odd
  rw [he] at port ⊢
  obtain ⟨P,C,frameB,same,old,spare,ok,cost⟩ :=
    rule m hm V g inv ne e inj A B hA hB odd port M cfg
  let s := Function.invFun e
  have si (j) : s (e j) = j := Function.leftInverse_invFun inj j
  let N : Paint V n := fun i x y => if y = g x then P i x else
    if y = e (s x + 1) then C i (s x) else C i (s x - 1)
  have np (i x) : N i x (g x) = P i x := if_pos rfl
  have nn (j) := enumeration_neighbors sub hc hg hm inj adj j
  have nf (i j) : N i (e j) (e (j+1)) = C i j := by
    simp [N,si,(nn j).2.2.1]
  have nb (i j) : N i (e j) (e (j-1)) = C i (j-1) := by
    simp [N,si,(nn j).1,(nn j).2.1]
  have nt (j i) :
      (∀ y ∈ G.neighborFinset (e j), (N i (e j) y).Nonempty) ∧
      (∀ k, Even ((G.neighborFinset (e j)).filter fun y => k ∈ N i (e j) y).card) ∧
      (∑ y ∈ G.neighborFinset (e j), (N i (e j) y).card) =
        (P i (e j)).card + (C i j).card + (C i (j-1)).card := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := nn j
    have hj : G.neighborFinset (e j) = {g (e j),e (j+1),e (j-1)} := by
      rw [h₄];ext; simp only [mem_insert,mem_singleton]; tauto
    have hv := triple _ _ _ h₃.symm h₂.symm h₁.symm (N i (e j))
      (by rw [np,nf,nb];exact ok j i)
    rw [hj]
    rw [np,nf,nb] at hv
    exact hv
  refine ⟨N,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨fun i y h => (nt j i).1 y ((G.mem_neighborFinset _ _).mpr h),
      fun i => (nt j i).2.1⟩
  · intro x hx y hy h i
    have zero (v) (hv : v ∈ univ.image e) (hw : g v ∈ univ.image e) :
        P i v = {0} := spare i v hv (fun z => port.1 _ z hw) (fun z => port.2.1 _ z hw)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have hy' := (G.mem_neighborFinset _ _).mpr h
    rw [(nn j).2.2.2,mem_insert,mem_insert,mem_singleton] at hy'
    rcases hy' with rfl|rfl|rfl
    · simpa only [nb,sub_add_cancel] using (nf i (j-1)).symm
    · simpa only [nf,add_sub_cancel_right] using (nb i (j+1)).symm
    · have h0 : g (g (e j)) = e j := inv _
      rw [np,zero _ hx hy]
      have hp := np i (g (e j))
      rw [h0,zero _ hy (h0.symm ▸ hx)] at hp
      exact hp.symm
  · unfold balanced
    rw [hsize,sum_image inj.injOn]
    simp_rw [fun j i => (nt j i).2.2]
    exact cost
  · intro x hx i
    rw [np]
    split
    · exact old i x hx ‹_›
    · split
      · rfl
      · exact spare i x hx ‹_› ‹_›
  · apply frame_congr _ frameB
    intro i x
    by_cases h : x ∈ univ.image e
    · simp only [h,if_true,np]
    · simp only [h,if_false,same i x h]

end PortFlow

namespace PortFlow
open Finset
def tint (k : Fin 3) : Mask :=
  if k = 0 then {1,2} else if k = 1 then {1,3} else {2,3}
def phase {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :=
  (i.val - (S.filter (· < i)).card) % 2
def bill {m : ℕ} (S : Finset (Fin m)) :=
  min (S.filter (fun i => phase S i = 0)).card (S.filter (fun i => phase S i ≠ 0)).card
def ArcRule : Prop :=
  ∀ {m : ℕ} [NeZero m] (S : Finset (Fin m)) (p : Fin m → Mask),
    (∀ x ∉ S, p x = {0}) →
    (∀ x ∈ S, ∃ k, p x = tint k) →
    (Odd m ↔ Odd S.card) →
    (∀ (_ : NeZero S.card), ∃ a : Fin S.card → Fin 3,
      ∀ i, ∃ k, p (S.orderEmbOfFin rfl i) = tint k ∧
        a i ≠ a (i+1) ∧ a i ≠ k ∧ a (i+1) ≠ k) →
    ∃ C : Fin m → Mask, (∀ j, admissible (p j) (C j) (C (j-1))) ∧
        (∑ j, ((p j).card + (C j).card + (C (j-1)).card)) ≤ 4*m + 2*bill S
end PortFlow

/- Extend the colors of the marked arcs to the full cyclic word.
The color changes at marks. The extra bit changes at all other vertices. -/
namespace PortFlow

open Finset

namespace Arc

variable {m : ℕ}

/-- Use the unique nonzero color missing from tint k, and optionally add 0. -/
private def mask (k : Fin 3) (b : Bool) : Mask :=
  let c : Fin 4 := if k = 0 then 3 else if k = 1 then 2 else 1
  if b then {0,c} else {c}

private lemma atMark : ∀ (k x y : Fin 3) (b : Bool), x ≠ y → x ≠ k → y ≠ k →
    admissible (tint k) (mask y b) (mask x b) ∧
      #(tint k) + #(mask y b) + #(mask x b) = 4 + 2 * b.toNat := by
  unfold admissible
  decide

private lemma atGap : ∀ (x : Fin 3) (b : Bool),
    admissible {0} (mask x (!b)) (mask x b) ∧
      #({0} : Mask) + #(mask x (!b)) + #(mask x b) = 4 := by
  unfold admissible
  decide

private def rankLt (S : Finset (Fin m)) (n : ℕ) :=
  #(S.filter fun j => j.val < n)

private lemma rankLt_le (S : Finset (Fin m)) (n : ℕ) : rankLt S n ≤ n := by
  refine le_trans ?_ (card_range n).le
  exact card_le_card_of_injOn Fin.val
    (fun _ hx => mem_range.mpr (mem_filter.mp hx).2) Fin.val_injective.injOn

private lemma rankLt_inside {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    rankLt S (j.val+1) = rankLt S j.val + 1 := by
  have hf : (S.filter fun x => x.val < j.val+1) = insert j (S.filter fun x => x.val < j.val) := by
    ext x
    rw [mem_filter, mem_insert, mem_filter]
    constructor
    · rintro ⟨hx,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he | hl
      · exact Or.inl (Fin.ext he)
      · exact Or.inr ⟨hx,hl⟩
    · rintro (rfl | ⟨hx,h⟩)
      · exact ⟨hj, Nat.lt_succ_self _⟩
      · exact ⟨hx, Nat.lt_succ_of_lt h⟩
  unfold rankLt
  rw [hf, card_insert_of_notMem (by simp)]

private lemma rankLt_outside {S : Finset (Fin m)} {j : Fin m} (hj : j ∉ S) :
    rankLt S (j.val+1) = rankLt S j.val := by
  unfold rankLt
  congr 1
  refine filter_congr fun x hx => ?_
  exact ⟨fun h => lt_of_le_of_ne (Nat.le_of_lt_succ h)
    (fun e => hj (Fin.ext e ▸ hx)), Nat.lt_succ_of_lt⟩

private lemma rankLt_rank (S : Finset (Fin m)) (i : Fin S.card) :
    rankLt S (S.orderEmbOfFin rfl i).val = i.val := by
  let e := S.orderEmbOfFin rfl
  have hf : (S.filter fun j => j.val < (e i).val) =
      (univ.filter fun r => r < i).image e := by
    conv_lhs => arg 2; rw [← image_orderEmbOfFin_univ S rfl]
    rw [filter_image]
    congr 1
    exact filter_congr fun r _ => e.lt_iff_lt
  have hr : (univ.filter fun r => r < i).image Fin.val = range i.val := by
    ext n
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨r,h,rfl⟩
      exact (mem_filter.mp h).2
    · intro hn
      exact ⟨⟨n, lt_trans hn i.isLt⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
  unfold rankLt
  rw [hf, card_image_of_injective _ e.injective,
    ← card_image_of_injective _ Fin.val_injective, hr, card_range]

/-- Lift the compressed circular word to natural indices, using a
constant color on an entirely unmarked component. -/
private lemma getColor (S : Finset (Fin m)) (p : Fin m → Mask)
    (ha : ∀ (_ : NeZero S.card), ∃ a : Fin S.card → Fin 3,
      ∀ i, ∃ k, p (S.orderEmbOfFin rfl i) = tint k ∧
        a i ≠ a (i+1) ∧ a i ≠ k ∧ a (i+1) ≠ k) :
    ∃ a : ℕ → Fin 3, a S.card = a 0 ∧
      ∀ j ∈ S, ∃ k, p j = tint k ∧
        a (rankLt S j.val) ≠ a (rankLt S j.val + 1) ∧
        a (rankLt S j.val) ≠ k ∧ a (rankLt S j.val + 1) ≠ k := by
  by_cases hz : S.card = 0
  · refine ⟨fun _ => 0, rfl, ?_⟩
    intro j hj
    exact (notMem_empty j (card_eq_zero.mp hz ▸ hj)).elim
  · let _ : NeZero S.card := ⟨hz⟩
    obtain ⟨a,h⟩ := ha inferInstance
    refine ⟨fun n => a (Fin.ofNat S.card n), ?_, ?_⟩
    · simp only [Fin.ofNat_eq_cast, Fin.natCast_self, Fin.natCast_zero]
    intro j hj
    have hj' : j ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hj
    obtain ⟨i,rfl⟩ := hj'
    have hs : Fin.ofNat S.card (i.val+1) = i+1 := by
      apply Fin.ext
      rw [Fin.val_ofNat, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    simp only [rankLt_rank, Fin.ofNat_val_eq_self, hs]
    exact h i

private def lamp (b : Bool) (r : ℕ) : Bool :=
  if r = 0 then b else !b

private lemma lamp_next (b : Bool) (n : ℕ) :
    lamp b ((n+1) % 2) = !lamp b (n % 2) := by
  unfold lamp
  split_ifs <;> simp_all <;> omega

private lemma selectLamp (S : Finset (Fin m)) :
    ∃ b : Bool, (∑ j ∈ S, (lamp b (phase S j)).toNat) = bill S := by
  unfold bill
  rcases le_total (S.filter (fun i => phase S i = 0)).card
      (S.filter (fun i => phase S i ≠ 0)).card with h | h
  · refine ⟨true, ?_⟩
    rw [min_eq_left h, card_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : phase S i = 0 <;> simp [lamp, hi]
  · refine ⟨false, ?_⟩
    rw [min_eq_right h, card_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : phase S i = 0 <;> simp [lamp, hi]

private def before (S : Finset (Fin m)) (a : ℕ → Fin 3) (b : Bool) (n : ℕ) :=
  mask (a (rankLt S n)) (lamp b ((n - rankLt S n) % 2))

private lemma wrap (S : Finset (Fin m)) (a : ℕ → Fin 3) (b : Bool)
    (ha : a S.card = a 0) (hpar : Odd m ↔ Odd S.card) :
    before S a b m = before S a b 0 := by
  have h₀ : rankLt S 0 = 0 := by simp [rankLt]
  have hm : rankLt S m = S.card := by
    unfold rankLt
    rw [filter_true_of_mem (fun i _ => i.isLt)]
  have hp : (m - S.card) % 2 = 0 := by
    rw [Nat.odd_iff, Nat.odd_iff] at hpar
    omega
  unfold before
  rw [h₀, hm, ha, hp]

private lemma step [NeZero m] (f : ℕ → Mask) (hf : f m = f 0) (j : Fin m) :
    f (j+1 : Fin m).val = f (j.val+1) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hj : j.val + 1 ≤ m := j.isLt
  rcases Nat.eq_or_lt_of_le hj with e | h
  · rw [e, Nat.mod_self, hf]
  · rw [Nat.mod_eq_of_lt h]

end Arc

open Arc

theorem arcRule : ArcRule := by
  intro m hm S p hgap _ hpar harc
  obtain ⟨a,hend,hmark⟩ := getColor S p harc
  obtain ⟨b,hbill⟩ := selectLamp S
  let R := before S a b
  have hr : R m = R 0 := wrap S a b hend hpar
  let C : Fin m → Mask := fun j => R (j+1 : Fin m).val
  have localCost (j : Fin m) : admissible (p j) (C j) (C (j-1)) ∧
      #(p j) + #(C j) + #(C (j-1)) =
        4 + 2 * (if j ∈ S then (lamp b (phase S j)).toNat else 0) := by
    have hc : C j = R (j.val+1) := step R hr j
    have hp : C (j-1) = R j.val := by simp [C]
    rw [hc,hp]
    unfold R before
    by_cases hj : j ∈ S
    · obtain ⟨k,hk,hxy,hx,hy⟩ := hmark j hj
      rw [if_pos hj, hk, rankLt_inside hj, Nat.add_sub_add_right]
      exact atMark k _ _ _ hxy hx hy
    · have he : j.val + 1 - rankLt S j.val = j.val - rankLt S j.val + 1 := by
        have := rankLt_le S j.val
        omega
      rw [if_neg hj, hgap j hj, rankLt_outside hj, he, lamp_next, Nat.mul_zero, Nat.add_zero]
      exact atGap _ _
  refine ⟨C, fun j => (localCost j).1, ?_⟩
  apply le_of_eq
  rw [sum_congr rfl (fun j _ => (localCost j).2), sum_add_distrib,
    ← mul_sum, sum_ite_mem, univ_inter, hbill, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.mul_comm m 4]

end PortFlow

namespace PortFlow

/-- A normalized certificate uses distinct colors on either side and
the same set of colors on the two sides. Arc i precedes mark i. -/
private def ValidRow {m : ℕ} [NeZero m] (S : Finset (Fin m))
    (arc out : Fin m → Fin 3) : Prop :=
  (∀ i j, i ∈ S → j ∈ S → out i = out j → i = j) ∧
  (∀ k, (∃ i, i ∈ S ∧ out i = k) ↔ ∃ j, j ∉ S ∧ out j = k) ∧
  (∀ i j, i ∉ S → j ∉ S → out i = out j → i = j) ∧
  (∀ i, arc i ≠ arc (i+1) ∧ arc i ≠ out i ∧ arc (i+1) ≠ out i)

private instance {m : ℕ} [NeZero m] (S : Finset (Fin m))
    (a c : Fin m → Fin 3) : Decidable (ValidRow S a c) := by
  unfold ValidRow
  infer_instance

/-- Decimal colors in circular order, with digit 3 standing for zero. -/
private def readColors {m : ℕ} (code : ℕ) (i : Fin m) : Fin 3 :=
  Fin.ofNat 3 (code / 10 ^ (m - 1 - i.val) % 10)

private lemma check2 : ∀ T : Finset (Fin 2), T.card * 2 = 2 →
    ValidRow T (readColors 23) (readColors 11) := by decide

private lemma check4 : ∀ T : Finset (Fin 4), T.card * 2 = 4 →
    ValidRow T (readColors 2313) (readColors 1221) ∨
    ValidRow T (readColors 3132) (readColors 2211) := by decide

private lemma check6 : ∀ T : Finset (Fin 6), T.card * 2 = 6 →
    ValidRow T (readColors 231213) (readColors 123321) ∨
    ValidRow T (readColors 312132) (readColors 233211) ∨
    ValidRow T (readColors 121323) (readColors 332112) := by decide

/-- Successive rotations of a single palindromic word suffice at each
size. We check only subsets, not all maps to the color set. -/
private lemma normalized {m : ℕ} [NeZero m] (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (S : Finset (Fin m)) (h : S.card * 2 = m) :
    ∃ arc out : Fin m → Fin 3, ValidRow S arc out := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨_, _, check2 S h⟩
  · rcases check4 S h with e | e <;> exact ⟨_, _, e⟩
  · rcases check6 S h with e | e | e <;> exact ⟨_, _, e⟩

/-- Two injective assignments on the same finite set of positions differ
by a permutation of the colors. Add one position at a time, swapping only
two colors unused at the earlier positions. -/
private lemma renamePalette {α : Type} [DecidableEq α] (S : Finset α)
    (f g : α → Fin 3) (hf : ∀ i j, i ∈ S → j ∈ S → f i = f j → i = j)
    (hg : ∀ i j, i ∈ S → j ∈ S → g i = g j → i = j) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i ∈ S, σ (f i) = g i := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl _, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a S ha ih =>
    have sub (i) (hi : i ∈ S) : i ∈ insert a S := Finset.mem_insert_of_mem hi
    have mem : a ∈ insert a S := Finset.mem_insert_self a S
    obtain ⟨σ, hσ⟩ := ih (fun i j hi hj => hf i j (sub i hi) (sub j hj))
      (fun i j hi hj => hg i j (sub i hi) (sub j hj))
    refine ⟨σ.trans (Equiv.swap (σ (f a)) (g a)), ?_⟩
    intro i hi
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Equiv.swap_apply_left _ _
    · have hia : i ≠ a := fun e => ha (e ▸ hi)
      have h₁ : σ (f i) ≠ σ (f a) :=
        fun e => hia (hf i a (sub i hi) mem (σ.injective e))
      have h₂ : σ (f i) ≠ g a :=
        fun e => hia (hg i a (sub i hi) mem ((hσ i hi).symm.trans e))
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hσ i hi]

/-- Give each marked port and each intervening arc a color. The marked
inputs keep their colors and the marked outputs use them once each. -/
lemma colorExists (m : ℕ) [NeZero m] (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (incoming : Fin m → Option (Fin 3))
    (hcard : (Finset.univ.filter fun i => (incoming i).isSome).card * 2 = m)
    (hd : ∀ i j k, incoming i = some k → incoming j = some k → i = j) :
    ∃ arc out : Fin m → Fin 3,
      (∀ i k, incoming i = some k → out i = k) ∧
      (∀ k, (∃ i, incoming i = some k) ↔ ∃ j, incoming j = none ∧ out j = k) ∧
      (∀ i j, incoming i = none → incoming j = none → out i = out j → i = j) ∧
      (∀ i, arc i ≠ arc (i+1) ∧ arc i ≠ out i ∧ arc (i+1) ≠ out i) := by
  let S := Finset.univ.filter fun i => (incoming i).isSome
  have mem (i : Fin m) : i ∈ S ↔ ∃ k, incoming i = some k := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
  have nmem (i : Fin m) : i ∉ S ↔ incoming i = none := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Option.not_isSome_iff_eq_none]
  let g (i) := (incoming i).getD 0
  have hg (i) (hi : i ∈ S) : incoming i = some (g i) := by
    obtain ⟨k, hk⟩ := (mem i).mp hi
    simp only [g, hk, Option.getD_some]
  obtain ⟨a, f, hf, balance, dist, good⟩ := normalized hm S hcard
  obtain ⟨σ, hσ⟩ := renamePalette S f g hf (by
    intro i j hi hj e
    exact hd i j (g j) ((hg i hi).trans (congrArg some e)) (hg j hj))
  have keeps (i) (hi : i ∈ S) : incoming i = some (σ (f i)) := by
    rw [hσ i hi, hg i hi]
  refine ⟨fun i => σ (a i), fun i => σ (f i), ?_, ?_, ?_, ?_⟩
  · intro i k hk
    have hi := (mem i).mpr ⟨k, hk⟩
    exact Option.some.inj ((keeps i hi).symm.trans hk)
  · intro k
    constructor
    · rintro ⟨i, hk⟩
      have hi := (mem i).mpr ⟨k, hk⟩
      obtain ⟨j, hj, he⟩ := (balance (f i)).mp ⟨i, hi, rfl⟩
      exact ⟨j, (nmem j).mp hj, (congrArg σ he).trans
        (Option.some.inj ((keeps i hi).symm.trans hk))⟩
    · rintro ⟨j, hj, hk⟩
      obtain ⟨i, hi, he⟩ := (balance (f j)).mpr ⟨j, (nmem j).mpr hj, rfl⟩
      exact ⟨i, (keeps i hi).trans (congrArg some ((congrArg σ he).trans hk))⟩
  · intro i j hi hj e
    exact dist i j ((nmem i).mpr hi) ((nmem j).mpr hj) (σ.injective e)
  · intro i
    obtain ⟨h₁, h₂, h₃⟩ := good i
    exact ⟨fun e => h₁ (σ.injective e), fun e => h₂ (σ.injective e),
      fun e => h₃ (σ.injective e)⟩

/-- At a three-port terminal the preceding arc takes the color of the
opposite mark. -/
lemma terminalColorExists (out : Fin 3 → Fin 3) (h : Function.Bijective out) :
    ∃ arc : Fin 3 → Fin 3,
      ∀ i, arc i ≠ arc (i+1) ∧ arc i ≠ out i ∧ arc (i+1) ≠ out i := by
  have e : ∀ i : Fin 3, i+1 ≠ i+1+1 ∧ i+1 ≠ i ∧ i+1+1 ≠ i := by decide
  refine ⟨fun i => out (i+1), ?_⟩
  intro i
  obtain ⟨h₁, h₂, h₃⟩ := e i
  exact ⟨fun p => h₁ (h.1 p), fun p => h₂ (h.1 p), fun p => h₃ (h.1 p)⟩

end PortFlow

namespace PortFlow
open Finset

variable {V : Type} [DecidableEq V] {n m : ℕ} [NeZero m]

/-- The source labels each triple once. Off the frontier the caller chooses
the default masks, so the old masks outside the component are preserved. -/
lemma sourceFrame (g : V → V) (B : Finset V) (hb : B.card = n)
    (fallback : Trial n → V → Mask) :
    ∃ P : Trial n → V → Mask, frame g B (fun i x _ => P i x) ∧
      ∀ i, ∀ x ∉ B, P i x = fallback i x := by
  let f : Trial n ≃ ↥(B.powersetCard 3) :=
    (Fintype.equivFinOfCardEq (α := ↥(B.powersetCard 3)) (n := n.choose 3)
      (by rw [Fintype.card_coe, card_powersetCard, hb])).symm
  have triples (i : Trial n) := mem_powersetCard.mp (f i).property
  choose a b c ha hc hd he using fun i => card_eq_three.mp (triples i).2
  let P (i : Trial n) (x : V) : Mask :=
    if x ∈ B then
      if x = a i then {1,2} else if x = b i then {1,3} else if x = c i then {2,3} else {0}
    else fallback i x
  have eq (i : Trial n) : marks g B (fun j x _ => P j x) i = (f i).val := by
    ext x
    rw [marks, mem_filter]
    by_cases h : x ∈ B
    · rw [he i, and_iff_right h]
      change P i x ≠ {0} ↔ _
      simp only [P, if_pos h, mem_insert, mem_singleton]
      split_ifs with hx hy hz
      · exact iff_of_true (by decide) (Or.inl hx)
      · exact iff_of_true (by decide) (Or.inr (Or.inl hy))
      · exact iff_of_true (by decide) (Or.inr (Or.inr hz))
      · simp [hx, hy, hz]
    · exact iff_of_false (fun e => h e.1) (fun e => h ((triples i).1 e))
  refine ⟨P, Or.inr ⟨hb, ?_, ?_⟩, ?_⟩
  · intro i
    have sub : ({a i, b i, c i} : Finset V) ⊆ B := by
      rw [← he i]
      exact (triples i).1
    have aB : a i ∈ B := sub (by simp)
    have bB : b i ∈ B := sub (by simp)
    have cB : c i ∈ B := sub (by simp)
    refine ⟨a i, aB, b i, bB, c i, cB, ?_, ?_, ?_, (eq i).trans (he i)⟩
    · simp [P, aB]
    · simp [P, bB, (ha i).symm]
    · simp [P, cB, (hc i).symm, (hd i).symm]
  · intro Q hQ hs
    obtain ⟨i, hi⟩ := f.surjective ⟨Q, mem_powersetCard.mpr ⟨hQ, hs⟩⟩
    have e : (f i).val = Q := congrArg Subtype.val hi
    refine ⟨i, (eq i).trans e, ?_⟩
    intro j hj
    exact f.injective (Subtype.ext (((eq j).symm.trans hj).trans e.symm))
  · intro i x hx
    exact if_neg hx

/-- A terminal has three distinctly labeled marks. Only its cyclic edge
assignment is left to the one-trial arc lemma. -/
abbrev TerminalArc := ∀ (m : ℕ) [NeZero m], Odd m → ∀ R : Fin m → Mask,
  (∃ x y z : Fin m, R x = {1,2} ∧ R y = {1,3} ∧ R z = {2,3} ∧
      ∀ j, j ≠ x → j ≠ y → j ≠ z → R j = {0}) →
  ∃ C : Fin m → Mask, (∀ j, admissible (R j) (C j) (C (j-1))) ∧
    ∑ j, ((R j).card + (C j).card + (C (j-1)).card) ≤ 4*m+2

/-- Read the marked set on either end of the flow. At the source k is
the identity and at the sink k takes a frontier edge to its mate. -/
private lemma terminalCosts (arc : TerminalArc) (hm : Odd m) (hn : 10 ≤ n ∨ 10 ≤ m)
    (e : Fin m → V) (he : Function.Injective e) (g k : V → V)
    (hk : Function.Injective k) (S : Finset V) (hs : S.card = n) (hpos : 0 < n)
    (link : ∀ x ∈ S, k x ∈ univ.image e)
    (W : Paint V n) (hw : frame g S W) (P : Trial n → V → Mask)
    (carry : ∀ i, ∀ x ∈ S, P i (k x) = W i x (g x))
    (other : ∀ i j, (∀ x ∈ S, k x ≠ e j) → P i (e j) = {0}) :
    ∃ C : Trial n → Fin m → Mask,
      (∀ j i, admissible (P i (e j)) (C i j) (C i (j-1))) ∧
      5 * (∑ j, ∑ i, ((P i (e j)).card + (C i j).card + (C i (j-1)).card))
        ≤ 21 * m * n.choose 3 := by
  have le : S.card ≤ (univ.image e).card :=
    card_le_card_of_injOn k (fun x hx => link x hx) (fun _ _ _ _ h => hk h)
  rw [hs, card_image_of_injective _ he, card_univ, Fintype.card_fin] at le
  have big : 10 ≤ m := by omega
  rcases hw with empty | ⟨_, rows, _⟩
  · rw [empty, card_empty] at hs
    omega
  have trial (i : Trial n) :
      ∃ C : Fin m → Mask, (∀ j, admissible (P i (e j)) (C j) (C (j-1))) ∧
        ∑ j, ((P i (e j)).card + (C j).card + (C (j-1)).card) ≤ 4*m+2 := by
    apply arc m hm (fun j => P i (e j))
    obtain ⟨x,hx,y,hy,z,hz,h1,h2,h3,eq⟩ := rows i
    obtain ⟨a,_,ha⟩ := mem_image.mp (link x hx)
    obtain ⟨b,_,hb⟩ := mem_image.mp (link y hy)
    obtain ⟨c,_,hc⟩ := mem_image.mp (link z hz)
    refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
    · rw [ha, carry i x hx, h1]
    · rw [hb, carry i y hy, h2]
    · rw [hc, carry i z hz, h3]
    · intro j ja jb jc
      by_cases h : ∀ w ∈ S, k w ≠ e j
      · exact other i j h
      push Not at h
      obtain ⟨w, hw, ew⟩ := h
      rw [← ew, carry i w hw]
      by_contra ne
      have mem : w ∈ marks g S W i := mem_filter.mpr ⟨hw, ne⟩
      rw [eq, mem_insert, mem_insert, mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · exact ja (he (ew.symm.trans ha.symm))
      · exact jb (he (ew.symm.trans hb.symm))
      · exact jc (he (ew.symm.trans hc.symm))
  choose C had cost using trial
  refine ⟨C, fun j i => had i j, ?_⟩
  rw [sum_comm]
  have one (i : Trial n) :
      5 * (∑ j, ((P i (e j)).card + (C i j).card + (C i (j-1)).card))
        ≤ 21 * m := by
    have := cost i
    omega
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => one i)).trans ?_
  simp [Trial, Nat.mul_comm]

/-- The length condition can also come directly from the cycle, including
the nine-route variant for all odd terminal lengths greater than nine. -/
lemma oddRuleLargeOfArc (arc : TerminalArc) (n m : ℕ) [NeZero m]
    (hn : 10 ≤ n ∨ 10 ≤ m) (hm : Odd m) : wordRule n m := by
  intro V _ _ g hg _ e he A B ha hb parity port M frameA
  have diff := parity.mp hm
  have hpos : 0 < n := by omega
  let X := univ.image e
  have inside (j : Fin m) : e j ∈ X := mem_image_of_mem e (mem_univ _)
  by_cases h : A.card = 0
  · have hB : B.card = n := by omega
    have emp := card_eq_zero.mp h
    have link (x) (hx : x ∈ B) : x ∈ X :=
      (port.2.2.2.1 x hx).mp (by simp [emp])
    obtain ⟨P, hp, off⟩ := sourceFrame g B hB
      (fun i x => if x ∈ X then {0} else M i x (g x))
    obtain ⟨C, had, cost⟩ := terminalCosts arc hm hn e he g id Function.injective_id
      B hB hpos link (fun i x _ => P i x) hp P (fun _ _ _ => rfl) (by
        intro i j outside
        have nb : e j ∉ B := fun hj => outside (e j) hj rfl
        exact (off i (e j) nb).trans (if_pos (inside j)))
    refine ⟨P, C, hp, ?_, ?_, ?_, had, cost⟩
    · intro i x hx
      exact (off i x (fun hxB => hx (link x hxB))).trans (if_neg hx)
    · intro i x _ hx
      simp [emp] at hx
    · intro i x hx _ nb
      exact (off i x nb).trans (if_pos hx)
  · have hA : A.card = n := by omega
    have emp : B = ∅ := card_eq_zero.mp (by omega)
    have link (x) (hx : x ∈ A) : g x ∈ X :=
      (port.2.2.1 x hx).mp (by simp [emp])
    let P (i : Trial n) (x : V) : Mask :=
      if x ∈ X then
        if g x ∈ A then M i (g x) x else {0}
      else M i x (g x)
    obtain ⟨C, had, cost⟩ := terminalCosts arc hm hn e he g g hg.injective
      A hA hpos link M frameA P (by
        intro i x hx
        simp only [P, if_pos (link x hx), hg x, if_pos hx]) (by
        intro i j outside
        have na : g (e j) ∉ A := fun hj => outside (g (e j)) hj (hg (e j))
        simp only [P, if_pos (inside j), if_neg na])
    refine ⟨P, C, Or.inl emp, ?_, ?_, ?_, had, cost⟩
    · intro i x hx
      exact if_neg hx
    · intro i x hx hxA
      change x ∈ X at hx
      simp only [P, if_pos hx, if_pos hxA]
    · intro i x hx hxA _
      change x ∈ X at hx
      simp only [P, if_pos hx, if_neg hxA]

lemma oddRuleOfArc (arc : TerminalArc) (n : ℕ) (hn : 10 ≤ n)
    (m : ℕ) [NeZero m] (hm : Odd m) : wordRule n m :=
  oddRuleLargeOfArc arc n m (Or.inl hn) hm

private lemma terminalIndices (t : ℕ) [NeZero t] (ht : t = 3) :
    ∀ i : Fin t, i+1 ≠ i+1+1 ∧ i+1 ≠ i ∧ i+1+1 ≠ i := by
  have e : ∀ i : Fin 3, i+1 ≠ i+1+1 ∧ i+1 ≠ i ∧ i+1+1 ≠ i := by decide
  subst t
  exact e

/-- Color each arc by the opposite mark. Among three phases the
minority count is at most one. -/
lemma terminalArcOfRule (arc : ArcRule) : TerminalArc := by
  intro m inst hm R h
  obtain ⟨x, y, z, hx, hy, hz, rest⟩ := h
  have hxy : x ≠ y := fun h =>
    (by decide : ({1,2} : Mask) ≠ {1,3}) (hx.symm.trans ((congrArg R h).trans hy))
  have hxz : x ≠ z := fun h =>
    (by decide : ({1,2} : Mask) ≠ {2,3}) (hx.symm.trans ((congrArg R h).trans hz))
  have hyz : y ≠ z := fun h =>
    (by decide : ({1,3} : Mask) ≠ {2,3}) (hy.symm.trans ((congrArg R h).trans hz))
  let S : Finset (Fin m) := {x,y,z}
  have hc : S.card = 3 := card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
  let k (j : Fin m) : Fin 3 := if j = x then 0 else if j = y then 1 else 2
  have kx : k x = 0 := by simp [k]
  have ky : k y = 1 := by simp [k,hxy.symm]
  have kz : k z = 2 := by simp [k,hxz.symm,hyz.symm]
  have label (j) (hj : j ∈ S) : R j = tint (k j) := by
    simp only [S, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp only [hx,hy,hz,kx,ky,kz] <;> decide
  have inj : Set.InjOn k ↑S := by
    intro i hi j hj
    change i ∈ S at hi
    change j ∈ S at hj
    simp only [S, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp only [kx,ky,kz] <;> intro e <;> trivial
  obtain ⟨C, adm, cost⟩ := arc S R (by
    intro j hj
    apply rest j <;> intro e <;> exact hj (by simp [S,e]))
    (fun j hj => ⟨k j, label j hj⟩)
    (by rw [hc]; exact iff_of_true hm ⟨1, rfl⟩) (by
      intro hn
      let d := S.orderEmbOfFin rfl
      have sep : Function.Injective (fun j => k (d j)) := fun i j e =>
        d.injective (inj (S.orderEmbOfFin_mem rfl i) (S.orderEmbOfFin_mem rfl j) e)
      refine ⟨fun i => k (d (i+1)), ?_⟩
      intro i
      obtain ⟨h1,h2,h3⟩ := terminalIndices S.card hc i
      exact ⟨k (d i), label _ (S.orderEmbOfFin_mem rfl i),
        fun e => h1 (sep e), fun e => h2 (sep e), fun e => h3 (sep e)⟩)
  refine ⟨C, adm, cost.trans ?_⟩
  have split := card_filter_add_card_filter_not (s := S) (fun j => phase S j = 0)
  have hb : 2 * bill S ≤ S.card := by
    rw [two_mul, ← split]
    exact Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
  omega

lemma oddRuleOfArcRule (arc : ArcRule) (n : ℕ) (hn : 10 ≤ n)
    (m : ℕ) [NeZero m] (hm : Odd m) : wordRule n m :=
  oddRuleOfArc (terminalArcOfRule arc) n hn m hm

theorem oddRule (n : ℕ) (hn : 10 ≤ n) (m : ℕ) [NeZero m] (hm : Odd m) :
    wordRule n m :=
  oddRuleOfArcRule arcRule n hn m hm

theorem oddRuleLarge (n m : ℕ) [NeZero m] (h : 10 ≤ m) (hm : Odd m) :
    wordRule n m :=
  oddRuleLargeOfArc (terminalArcOfRule arcRule) n m (Or.inr h) hm

end PortFlow

namespace PortFlow
open Finset

def goods {m : ℕ} (I : Finset (Fin m)) (f : Fin m → Fin m) :=
  I.filter fun i => i.val%2 ≠ (f i).val%2

end PortFlow

/- Minority phases and the parity savings for marked positions on a cycle. -/

namespace PortFlow
open Finset

private lemma phase_partition {m : ℕ} (S : Finset (Fin m)) :
    (S.filter (fun i => phase S i = 0)).card +
      (S.filter (fun i => phase S i ≠ 0)).card = S.card :=
  card_filter_add_card_filter_not (s := S) (fun i => phase S i = 0)

lemma bill_le {m : ℕ} (S : Finset (Fin m)) : 2 * bill S ≤ S.card := by
  have hc := phase_partition S
  rw [bill, min_def]
  split <;> omega

/-- Inserting a new maximum adds its position minus the previous cardinality
to the phase sum modulo two. The parity of the sum of the ranks is exactly
the parity of half the cardinality rounded down. -/
lemma phase_parity {m : ℕ} (S : Finset (Fin m)) :
    (∑ i ∈ S, i.val) % 2 =
      ((S.filter (fun i => phase S i ≠ 0)).card + S.card / 2) % 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hnot : a ∉ S := fun h => lt_irrefl a (ha a h)
    have hsize : S.card ≤ a.val := by
      have hs : S.image Fin.val ⊆ range a.val := by
        intro n hn
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (ha i hi)
      have hc := card_le_card hs
      rwa [card_image_of_injective _ Fin.val_injective, card_range] at hc
    have hnew : phase (insert a S) a = (a.val - S.card) % 2 := by
      unfold phase
      rw [filter_insert, if_neg (lt_irrefl a), filter_eq_self.mpr ha]
    have hold : S.filter (fun i => phase (insert a S) i ≠ 0) =
        S.filter (fun i => phase S i ≠ 0) := by
      apply filter_congr
      intro i hi
      unfold phase
      rw [filter_insert, if_neg (not_lt.mpr (ha i hi).le)]
    rw [sum_insert hnot, card_insert_of_notMem hnot, filter_insert, hold, hnew]
    rw [Nat.add_mod, ih, Nat.mod_add_mod, Nat.add_mod_mod]
    have key (k : ℕ) :
        (a.val + (k + S.card / 2)) % 2 =
          (k + (a.val - S.card) % 2 + (S.card + 1) / 2) % 2 := by
      have heq : a.val + (k + S.card / 2) =
          (k + (a.val - S.card) % 2 + (S.card + 1) / 2) +
            2 * ((a.val - S.card) / 2 + S.card / 2) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [key]
    split
    · rw [card_insert_of_notMem (fun h => hnot (mem_filter.mp h).1),
        show (a.val - S.card) % 2 = 1 by omega]
    · rw [show (a.val - S.card) % 2 = 0 by omega, add_zero]

lemma bill_strict {m : ℕ} (S : Finset (Fin m)) (he : Even S.card)
    (ho : Odd (∑ i ∈ S, i.val)) : 2 * bill S < S.card := by
  have hc := phase_partition S
  rw [Nat.odd_iff, phase_parity] at ho
  rw [Nat.even_iff] at he
  rw [bill, min_def]
  split <;> omega

lemma bill_zero {m : ℕ} (a b c d : Fin m) (h : a < b) (i : b < c) (j : c < d)
    (ab : a.val%2 ≠ b.val%2) (bc : b.val%2 ≠ c.val%2) (cd : c.val%2 ≠ d.val%2) :
    bill {a,b,c,d} = 0 := by
  have ac := h.trans i
  have ad := ac.trans j
  have bd := i.trans j
  have hconst : ∀ x ∈ ({a,b,c,d} : Finset (Fin m)), phase {a,b,c,d} x = a.val % 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [phase, filter_insert, filter_singleton, h, i, j, ac, ad, bd, h.not_gt, i.not_gt, j.not_gt,
        ac.not_gt, ad.not_gt, bd.not_gt, h.ne, i.ne, ac.ne] <;> omega
  unfold bill
  by_cases ha : a.val % 2 = 0
  · have hz : ({a,b,c,d} : Finset (Fin m)).filter (fun x => phase {a,b,c,d} x ≠ 0) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun x hx => not_not.mpr ((hconst x hx).trans ha))
    simp [hz]
  · have hz : ({a,b,c,d} : Finset (Fin m)).filter (fun x => phase {a,b,c,d} x = 0) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun x hx he => ha ((hconst x hx).symm.trans he))
    simp [hz]

end PortFlow

/- Counting the loss on one even component for eleven named routes. -/

namespace PortFlow

open Finset

variable {E : Type*} [DecidableEq E]

/-- A prescribed intersection of size k can be completed by any b-element
subset of the complement. Count each completion with weight w. -/
lemma sum_intersection_family {W V : Finset E} (hw : V ⊆ W) {J : Finset (Finset E)} {k : ℕ}
    (hJ : J ⊆ V.powersetCard k) (b w : ℕ) :
    (∑ T ∈ W.powersetCard (k + b), if V ∩ T ∈ J then w else 0) =
      #J * (W.card - #V).choose b * w := by
  rw [← sum_filter, sum_const_nat (m := w) (fun _ _ => rfl)]
  congr 1
  have parts (p : Finset E × Finset E)
      (hp : p ∈ J ×ˢ (W \ V).powersetCard b) :
      V ∩ (p.1 ∪ p.2) = p.1 ∧ (p.1 ∪ p.2) \ V = p.2 ∧ #(p.1 ∪ p.2) = k + b := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨hl, hkl⟩ := mem_powersetCard.mp (hJ h₁)
    obtain ⟨hr, hbr⟩ := mem_powersetCard.mp h₂
    have hd : Disjoint V p.2 := Disjoint.mono_right hr disjoint_sdiff
    refine ⟨?_, ?_, ?_⟩
    · rw [inter_union_distrib_left, inter_eq_right.mpr hl,
        disjoint_iff_inter_eq_empty.mp hd, union_empty]
    · ext x
      rw [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hx => h.2 (hl hx)),
        fun h => ⟨Or.inr h, (mem_sdiff.mp (hr h)).2⟩⟩
    · rw [card_union_of_disjoint (Disjoint.mono_left hl hd), hkl, hbr]
  calc
    _ = #(J ×ˢ (W \ V).powersetCard b) := by
      refine card_bij' (fun T _ => (V ∩ T, T \ V)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨hc, hmem⟩ := mem_filter.mp hT
        have hi := (mem_powersetCard.mp (hJ hmem)).2
        refine mem_product.mpr ⟨hmem, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · exact fun x hx => mem_sdiff.mpr ⟨(mem_powersetCard.mp hc).1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
        · rw [card_sdiff, (mem_powersetCard.mp hc).2, hi, Nat.add_sub_cancel_left]
      · intro p hp
        obtain ⟨hi, _, hc⟩ := parts p hp
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (Subset.trans (mem_powersetCard.mp (hJ (mem_product.mp hp).1)).1 hw) (Subset.trans (mem_powersetCard.mp (mem_product.mp hp).2).1 sdiff_subset), hc⟩,
          hi.symm ▸ (mem_product.mp hp).1⟩
      · intro T _
        change V ∩ T ∪ T \ V = T
        rw [← sdiff_inter_self_right T V, union_sdiff_of_subset inter_subset_right]
      · intro p hp
        exact Prod.ext (parts p hp).1 (parts p hp).2.1
    _ = _ := by
      rw [card_product, card_powersetCard, card_sdiff_of_subset hw]

end PortFlow

namespace PortFlow
open Finset
variable {m : ℕ} {V : Type} [DecidableEq V]

def visiting (I : Finset (Fin m)) (h : Fin m → V) (Q : Finset V) :=
  I.filter fun x => h x ∈ Q

lemma visit_image (I : Finset (Fin m)) (h : Fin m → V) (Q : Finset V) :
    (visiting I h Q).image h = I.image h ∩ Q := by
  ext y
  simp only [visiting,mem_image,mem_filter,mem_inter]
  constructor
  · rintro ⟨x,⟨hx,hq⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hq⟩
  · rintro ⟨⟨x,hx,rfl⟩,hq⟩
    exact ⟨x,⟨hx,hq⟩,rfl⟩

lemma visit_good (I : Finset (Fin m)) (h : Fin m → V) (Q : Finset V) (f : Fin m → Fin m) :
    goods (visiting I h Q) f = visiting (goods I f) h Q := by
  ext y
  simp only [visiting, goods,mem_filter]
  tauto

lemma cost_odd (T : Finset (Fin m)) (f : Fin m → Fin m) (h : Disjoint T (T.image f))
    (hf : Set.InjOn f T) (ho : Odd (goods T f).card) :
    Odd (∑ i ∈ T ∪ T.image f, i.val) := by
  rw [sum_union h, sum_image hf, ← sum_add_distrib, Nat.odd_iff, sum_nat_mod]
  have eq (x : Fin m) : (x.val + (f x).val) % 2 =
      if x.val % 2 ≠ (f x).val % 2 then 1 else 0 := by
    split <;> omega
  simp_rw [eq]
  rw [← sum_filter, sum_const, smul_eq_mul,mul_one]
  exact Nat.odd_iff.mp ho

end PortFlow

namespace PortFlow
open Finset
def EvenArcRule : Prop :=
  ∀ {m : ℕ} [NeZero m] (T U : Finset (Fin m)) (R : Fin m → Mask),
    Even m → Disjoint T U → T.card = U.card → T.card ≤ 3 →
    (∀ j ∈ T, ∃ k, R j = tint k) → Set.InjOn R T →
    ∃ P C : Fin m → Mask, (∀ j ∈ T, P j = R j) ∧
      (∀ j ∉ T ∪ U, P j = {0}) ∧
      U.image P = T.image R ∧
      (∀ j, admissible (P j) (C j) (C (j-1))) ∧
      (∑ j, ((P j).card + (C j).card + (C (j-1)).card)) ≤ 4*m + 2*bill (T ∪ U)
end PortFlow

/- Complete a balanced set of at most three input and output ports,
then lift its valid circular labeling to the whole component. -/
namespace PortFlow

open Finset

theorem evenArcOfRule (arc : ArcRule) : EvenArcRule := by
  intro m hm T U R hpar hd hcard hsize hR hinj
  let S := T ∪ U
  have hcount : S.card = T.card + U.card := card_union_of_disjoint hd
  have heven : Odd m ↔ Odd S.card := by
    rw [Nat.odd_iff, Nat.odd_iff]
    rw [Nat.even_iff] at hpar
    omega
  by_cases hs : S.card = 0
  · have et : T = ∅ := card_eq_zero.mp (by omega)
    have eu : U = ∅ := card_eq_zero.mp (by omega)
    let P : Fin m → Mask := fun _ => {0}
    obtain ⟨C,had,hcost⟩ := arc S P (fun _ _ => rfl)
      (fun j hj => False.elim (notMem_empty j (card_eq_zero.mp hs ▸ hj)))
      heven (fun hn => False.elim (hn.out hs))
    refine ⟨P,C,?_,fun _ _ => rfl,?_,had,hcost⟩
    · simp [et]
    · simp [et,eu]
  let _ : NeZero S.card := ⟨hs⟩
  let label (j : Fin m) := if h : j ∈ T then Classical.choose (hR j h) else 0
  have hlabel (j : Fin m) (hj : j ∈ T) : R j = tint (label j) := by
    simp only [label,dif_pos hj]
    exact Classical.choose_spec (hR j hj)
  let e := S.orderEmbOfFin rfl
  have indexes (j : Fin m) (hj : j ∈ S) : ∃ i, e i = j := by
    change j ∈ Set.range (S.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact hj
  let inc (i : Fin S.card) := if e i ∈ T then some (label (e i)) else none
  have inport (i) (k) : inc i = some k ↔ e i ∈ T ∧ label (e i) = k := by
    by_cases hi : e i ∈ T <;> simp [inc,hi]
  have outport (i) : inc i = none ↔ e i ∈ U := by
    have hi : e i ∈ T ∨ e i ∈ U := mem_union.mp (S.orderEmbOfFin_mem rfl i)
    rcases hi with hi | hi
    · simp [inc,hi,disjoint_left.mp hd hi]
    · simp [inc,hi,disjoint_right.mp hd hi]
  have hinc : (univ.filter fun i => (inc i).isSome).card = T.card := by
    have hset : (univ.filter fun i => (inc i).isSome).image e = T := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
        exact ((inport i k).mp hk).1
      · intro hj
        obtain ⟨i,rfl⟩ := indexes j (subset_union_left hj)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,
          Option.isSome_iff_exists.mpr ⟨_, (inport i _).mpr ⟨hj,rfl⟩⟩⟩, rfl⟩
    rw [← hset, card_image_of_injective _ e.injective]
  have hdist (i j) (k : Fin 3) (hi : inc i = some k) (hj : inc j = some k) : i = j := by
    obtain ⟨ti,ki⟩ := (inport i k).mp hi
    obtain ⟨tj,kj⟩ := (inport j k).mp hj
    apply e.injective
    apply hinj ti tj
    rw [hlabel _ ti, hlabel _ tj, ki, kj]
  obtain ⟨a,out,keeps,bal,_,good⟩ := colorExists S.card (by omega) inc (by omega) hdist
  let P (j) : Mask := if h : j ∈ S then
      tint (out ((S.orderIsoOfFin rfl).symm ⟨j,h⟩)) else {0}
  have paint (i) : P (e i) = tint (out i) := by
    have hi : e i ∈ S := S.orderEmbOfFin_mem rfl i
    have he : (⟨e i,hi⟩ : S) = S.orderIsoOfFin rfl i := Subtype.ext rfl
    unfold P
    rw [dif_pos hi, he, OrderIso.symm_apply_apply]
  have blank (j) (hj : j ∉ S) : P j = {0} := dif_neg hj
  have locked (j) (hj : j ∈ T) : P j = R j := by
    obtain ⟨i,rfl⟩ := indexes j (subset_union_left hj)
    rw [paint, hlabel _ hj, keeps i _ ((inport i _).mpr ⟨hj,rfl⟩)]
  have palettes : U.image P = T.image R := by
    ext c
    rw [mem_image, mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,rfl⟩ := indexes j (subset_union_right hj)
      obtain ⟨k,hk⟩ := (bal (out i)).mpr ⟨i,(outport i).mpr hj,rfl⟩
      obtain ⟨hkT,he⟩ := (inport k _).mp hk
      exact ⟨e k,hkT,by rw [paint,hlabel _ hkT,he]⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,rfl⟩ := indexes j (subset_union_left hj)
      obtain ⟨k,hk,he⟩ := (bal (label (e i))).mp ⟨i,(inport i _).mpr ⟨hj,rfl⟩⟩
      exact ⟨e k,(outport k).mp hk,by rw [paint,he,hlabel _ hj]⟩
  obtain ⟨C,had,hcost⟩ := arc S P blank (by
    intro j hj
    obtain ⟨i,rfl⟩ := indexes j hj
    exact ⟨out i, paint i⟩) heven
    (fun _ => ⟨a,fun i => ⟨out i,paint i,good i⟩⟩)
  exact ⟨P,C,locked,blank,palettes,had,hcost⟩

end PortFlow

namespace PortFlow
open Finset
variable {V : Type} [DecidableEq V] {m n : ℕ}

lemma frame_data {g : V → V} {A : Finset V} {M : Paint V n}
    (ha : A ≠ ∅) (fr : frame g A M) (i : Trial n) :
    let Q := marks g A M i
    let L := fun x => M i x (g x)
    Q.card = 3 ∧ Set.InjOn L Q ∧
    (∀ x ∈ Q, ∃ k, L x = tint k) ∧ (∀ k, ∃ x ∈ Q, L x = tint k) := by
  obtain ⟨x,hx,y,hy,z,hz,h₁,h₂,h₃,he⟩ := (fr.resolve_left ha).2.1 i
  have hxy : x ≠ y := fun h => (by decide : ({1,2} : Mask) ≠ {1,3})
    (h₁.symm.trans (h.symm ▸ h₂))
  have hxz : x ≠ z := fun h => (by decide : ({1,2} : Mask) ≠ {2,3})
    (h₁.symm.trans (h.symm ▸ h₃))
  have hyz : y ≠ z := fun h => (by decide : ({1,3} : Mask) ≠ {2,3})
    (h₂.symm.trans (h.symm ▸ h₃))
  dsimp only
  rw [he]
  refine ⟨by simp [hxy,hxz,hyz],?_,?_,?_⟩
  · intro a ha b hb h
    change M i a (g a) = M i b (g b) at h
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | rfl | (simp only [h₁,h₂,h₃] at h; exact absurd h (by decide))
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨0,h₁⟩
    · exact ⟨1,h₂⟩
    · exact ⟨2,h₃⟩
  · intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl|rfl|rfl
    · exact ⟨x, by simp,h₁⟩
    · exact ⟨y, by simp,h₂⟩
    · exact ⟨z, by simp,h₃⟩

lemma unique_marks {g : V → V} {A : Finset V} {M : Paint V n}
    (ha : A ≠ ∅) (fr : frame g A M) : Function.Injective (marks g A M) := by
  intro i j h
  exact ((fr.resolve_left ha).2.2 _ (filter_subset _ _) (frame_data ha fr j).1).unique h rfl

lemma frame_transfer {g : V → V} {A B : Finset V} {M : Paint V n}
    (ha : A ≠ ∅) (fr : frame g A M) (eq : A.card = B.card)
    (D : V → V) (onto : A.image D = B)
    (P : Trial n → V → Mask)
    (move : ∀ i x, x ∈ A → (P i (D x) ≠ {0} ↔ M i x (g x) ≠ {0}))
    (all : ∀ i x, x ∈ marks g A M i → ∃ y ∈ B, P i y = M i x (g x)) :
    frame g B (fun i y _ => P i y) := by
  have hd : Set.InjOn D A := card_image_iff.mp (by rw [onto,eq])
  have hb : B.card = n := eq.symm.trans (fr.resolve_left ha).1
  let L : Paint V n := fun i y _ => P i y
  have him (i) : marks g B L i = (marks g A M i).image D := by
    ext y
    constructor
    · intro h
      obtain ⟨hy,hp⟩ := mem_filter.mp h
      rw [← onto] at hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(move i x hx).mp hp⟩,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨onto ▸ mem_image_of_mem D ha, (move i x ha).mpr hp⟩
  have ct (i) : (marks g B L i).card = 3 := by
    rw [him,card_image_iff.mpr (hd.mono (show marks g A M i ⊆ A from filter_subset _ _))]
    exact (frame_data ha fr i).1
  have hi : Function.Injective (marks g B L) := by
    intro i j hij
    rw [him,him] at hij
    apply unique_marks ha fr
    have memD (i : Trial n) (x) (hx : x ∈ A) :
        D x ∈ (marks g A M i).image D ↔ x ∈ marks g A M i := by
      refine ⟨fun h => ?_,mem_image_of_mem _⟩
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact hd (mem_filter.mp hy).1 hx he ▸ hy
    ext x
    by_cases hx : x ∈ A
    · rw [← memD _ _ hx,hij,memD _ _ hx]
    · simp [marks,hx]
  refine Or.inr ⟨hb,?_,?_⟩
  · intro i
    obtain ⟨x,hx,y,hy,z,hz,h₁,h₂,h₃,he⟩ := (fr.resolve_left ha).2.1 i
    obtain ⟨a,ha',h₁'⟩ := all i x (by rw [he];simp)
    obtain ⟨b,hb',h₂'⟩ := all i y (by rw [he];simp)
    obtain ⟨c,hc',h₃'⟩ := all i z (by rw [he];simp)
    rw [h₁] at h₁'
    rw [h₂] at h₂'
    rw [h₃] at h₃'
    refine ⟨a, ha', b, hb', c, hc',h₁',h₂',h₃',?_⟩
    change marks g B L i = _
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [marks,L,ha',hb',hc',h₁',h₂',h₃'] <;> decide
    · have ab : a ≠ b := by intro h; rw [h,h₂'] at h₁'; contradiction
      have ac : a ≠ c := by intro h; rw [h,h₃'] at h₁'; contradiction
      have bc : b ≠ c := by intro h; rw [h,h₃'] at h₂'; contradiction
      rw [ct];simp [ab,ac,bc]
  · intro Q sub hc
    have he : univ.image (marks g B L) = B.powersetCard 3 := by
      apply eq_of_subset_of_card_le
      · intro S hs
        obtain ⟨i,_,rfl⟩ := mem_image.mp hs
        exact mem_powersetCard.mpr ⟨filter_subset _ _,ct i⟩
      · rw [card_image_of_injective _ hi,card_powersetCard,hb,card_univ,Fintype.card_fin]
    obtain ⟨i,_,h⟩ := mem_image.mp (show Q ∈ univ.image (marks g B L) by
      rw [he]; exact mem_powersetCard.mpr ⟨sub,hc⟩)
    exact ⟨i,h,fun j h' => hi (h'.trans h.symm)⟩
end PortFlow

namespace PortFlow
open Finset
variable {m n : ℕ} {V : Type} [DecidableEq V]

def Deal (n : ℕ) : Prop :=
  ∀ {m : ℕ}, Even m → 3 ≤ m →
  ∀ {V : Type} [DecidableEq V] (A : Finset V), A.card = n →
  ∀ (I O : Finset (Fin m)) (h : Fin m → V), Function.Injective h →
    I.image h ⊆ A → I.card = O.card → Disjoint I O →
    ∃ f : Fin m → Fin m, I.image f = O ∧
      10 * (∑ Q ∈ A.powersetCard 3, bill (visiting I h Q ∪ (visiting I h Q).image f))
        ≤ m * n.choose 3

omit [DecidableEq V] in
lemma total_cost [NeZero m] {C : Trial n → Fin m → Mask}
    {P : Trial n → V → Mask} {e : Fin m → V} (F : Trial n → ℕ)
    (h : ∀ i, (∑ j, ((P i (e j)).card + (C i j).card + (C i (j-1)).card))
      ≤ 4*m + 2*F i)
    (cost : 10 * ∑ i, F i ≤ m * n.choose 3) :
    5 * (∑ j, ∑ i, ((P i (e j)).card + (C i j).card + (C i (j-1)).card))
      ≤ 21 * m * n.choose 3 := by
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← mul_sum, mul_comm (n.choose 3),mul_assoc] at hh
  rw [sum_comm,mul_assoc 21]
  omega

lemma distribute {g : V → V} {A : Finset V} {M : Paint V n}
    (ha : A ≠ ∅) (fr : frame g A M) (L : Finset V → ℕ) :
    (∑ i, L (marks g A M i)) = ∑ T ∈ A.powersetCard 3, L T := by
  apply sum_bij (fun i _ => marks g A M i)
  · intro i _
    exact mem_powersetCard.mpr ⟨filter_subset _ _, (frame_data ha fr i).1⟩
  · exact fun _ _ _ _ he => unique_marks ha fr he
  · intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨i,hi,_⟩ := (fr.resolve_left ha).2.2 T hs hc
    exact ⟨i,mem_univ _,hi⟩
  · exact fun _ _ => rfl

lemma weave_empty [NeZero m] (arc : EvenArcRule) (hm : Even m) (e : Fin m → V)
    (g : V → V) (M : Paint V n) : weave e g (univ.image e) ∅ ∅ M := by
  obtain ⟨p,c,_,zero,_,hc,hb⟩ := arc (∅ : Finset (Fin m)) ∅ (fun _ => {0}) hm
    (by simp) rfl (by simp) (by simp) (by simp)
  let P (i : Trial n) (x : V) : Mask := if x ∈ univ.image e then {0} else M i x (g x)
  have all (i : Trial n) (j) : P i (e j) = p j := by
    rw [zero j (by simp)]
    exact if_pos (mem_image_of_mem _ (mem_univ _))
  refine ⟨P,fun _ => c, Or.inl rfl, fun i x hx => if_neg hx, by simp,
    fun i x hx _ _ => if_pos hx,?_,?_⟩
  · intro j i
    rw [all];exact hc j
  · apply total_cost (fun _ => 0)
    · intro i
      simp_rw [all]
      simpa [bill] using hb
    · simp

end PortFlow

namespace PortFlow
open Finset
variable {V : Type} [DecidableEq V] {m n : ℕ}

lemma route_map [NeZero m] (A B : Finset V)
    (e h : Fin m → V) (hi : Function.Injective h)
    (I O : Finset (Fin m)) (hI : I.image h = A \ B) (hO : O.image e = B \ A)
    (f : Fin m → Fin m) (hfo : I.image f = O) :
    ∃ D : V → V, A.image D = B ∧ (∀ x ∈ B, D x = x) ∧ (∀ j ∈ I, D (h j) = e (f j)) := by
  let r := Function.invFun h
  let D := fun x => if x ∈ B then x else e (f (r x))
  have db (x) (hx : x ∈ B) : D x = x := if_pos hx
  have dh (j) (hj : j ∈ I) : D (h j) = e (f j) := by
    have hm := mem_image_of_mem h hj
    rw [hI] at hm
    simp [D,(mem_sdiff.mp hm).2,show r (h j) = j from Function.leftInverse_invFun hi _]
  refine ⟨D,?_,db,dh⟩
  have hd : (A \ B).image D = B \ A := by
    rw [← hI,← hO,← hfo,image_image,image_image]
    exact image_congr dh
  have fe : (A ∩ B).image D = A ∩ B := by
    exact (image_congr (g := id) fun x hx => db _ (mem_inter.mp hx).2).trans (by simp)
  conv_lhs => rw [← sdiff_union_inter A B]
  rw [image_union,hd,fe,inter_comm,sdiff_union_inter]

lemma extend_labels [NeZero m] (A B : Finset V) (ne : A ≠ ∅) (eq : A.card = B.card)
    (e h : Fin m → V) (he : Function.Injective e) (hi : Function.Injective h)
    (g : V → V) (hg : Function.Involutive g) (hh : ∀ j, h j = g (e j))
    (ha : ∀ x ∈ A, x ∉ univ.image e)
    (I O : Finset (Fin m)) (hI : I.image h = A \ B) (hO : O.image e = B \ A)
    (ai : ∀ j, j ∈ I ↔ h j ∈ A) (bo : ∀ j, j ∈ O ↔ e j ∈ B)
    (disj : Disjoint I O) (f : Fin m → Fin m) (hfo : I.image f = O)
    (hf : Set.InjOn f I) (M : Paint V n) (fr : frame g A M)
    (T : Trial n → Finset (Fin m)) (hT : ∀ i, T i = visiting I h (marks g A M i))
    (p : Trial n → Fin m → Mask)
    (inb : ∀ i, ∀ j ∈ T i, p i j = M i (h j) (g (h j)))
    (off : ∀ i, ∀ j ∉ T i ∪ (T i).image f, p i j = {0})
    (out : ∀ i, ((T i).image f).image (p i) =
      (T i).image (fun j => M i (h j) (g (h j)))) :
    ∃ P : Trial n → V → Mask, frame g B (fun i x _ => P i x) ∧
      (∀ i, ∀ x ∉ univ.image e, P i x = M i x (g x)) ∧
      (∀ i, ∀ x ∈ univ.image e, g x ∈ A → P i x = M i (g x) x) ∧
      (∀ i, ∀ x ∈ univ.image e, g x ∉ A → x ∉ B → P i x = {0}) ∧
      (∀ i j, P i (e j) = p i j) := by
  obtain ⟨D,onto,db,dh⟩ := route_map A B e h hi I O hI hO f hfo
  let s := Function.invFun e
  let P (i : Trial n) (x : V) := if x ∈ univ.image e then p i (s x) else M i x (g x)
  have pe (i j) : P i (e j) = p i j := by
    simp [P,show s (e j) = j from Function.leftInverse_invFun he _]
  have pa (i x) (hx : x ∈ A) : P i x = M i x (g x) := if_neg (ha x hx)
  have spec (i j) : j ∈ T i ↔ j ∈ I ∧ M i (h j) (g (h j)) ≠ {0} := by
    simp only [hT,visiting,marks,mem_filter,← ai]
    tauto
  have sub (i) : T i ⊆ I := by rw [hT];exact filter_subset _ _
  have subO (i) : (T i).image f ⊆ O := hfo ▸ image_mono _ (sub i)
  have hout (j) (hj : j ∈ I) : f j ∈ O := hfo ▸ mem_image_of_mem _ hj
  have fo (i j) (hj : j ∈ I) : p i (f j) ≠ {0} ↔ j ∈ T i := by
    constructor
    · intro hp
      have hz : f j ∈ T i ∪ (T i).image f := by
        by_contra hn
        exact hp (off i _ hn)
      have hz' := (mem_union.mp hz).resolve_left
        (fun hin => disjoint_left.mp disj (sub i hin) (hout j hj))
      obtain ⟨k,hk,heq⟩ := mem_image.mp hz'
      exact hf (sub i hk) hj heq ▸ hk
    · intro hj'
      have hm := mem_image_of_mem (p i) (mem_image_of_mem f hj')
      rw [out i] at hm
      obtain ⟨k,hk,heq⟩ := mem_image.mp hm
      rw [← heq]
      exact ((spec i k).mp hk).2
  refine ⟨P,frame_transfer ne fr eq D onto P ?_ ?_,fun i x hx => if_neg hx,?_,?_,pe⟩
  · intro i x hx
    by_cases hb : x ∈ B
    · rw [db x hb,pa i x hx]
    have hy := mem_sdiff.mpr ⟨hx,hb⟩
    rw [← hI] at hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [dh j hj,pe,fo i j hj,spec,and_iff_right hj]
  · intro i x hx
    have ax := (mem_filter.mp hx).1
    by_cases hb : x ∈ B
    · exact ⟨x,hb,pa _ x ax⟩
    have hy := mem_sdiff.mpr ⟨ax,hb⟩
    rw [← hI] at hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have ht : j ∈ T i := by rw [hT];exact mem_filter.mpr ⟨hj,hx⟩
    have hm := mem_image_of_mem (fun j => M i (h j) (g (h j))) ht
    rw [← out] at hm
    obtain ⟨k,hk,heq⟩ := mem_image.mp hm
    exact ⟨e k,(bo _).mp (subO i hk),(pe i k).trans heq⟩
  · intro i x hx hin
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have hj : j ∈ I := (ai j).mpr (by rwa [hh])
    have gh : g (h j) = e j := by rw [hh,hg _]
    rw [pe,← hh j]
    conv_rhs => arg 3; rw [← gh]
    by_cases ht : j ∈ T i
    · exact inb i j ht
    · have hu : j ∉ (T i).image f := fun hu => disjoint_left.mp disj hj (subO i hu)
      rw [off _ _ (by simp [ht,hu])]
      exact (not_ne_iff.mp fun h => ht ((spec i j).mpr ⟨hj,h⟩)).symm
  · intro i x hx hin hno
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [pe]
    apply off
    intro hj
    rcases mem_union.mp hj with ht|hu
    · exact hin (by rw [← hh];exact (ai _).mp (sub i ht))
    · exact hno ((bo _).mp (subO i hu))

end PortFlow

namespace PortFlow
open Finset
variable {m n : ℕ} [NeZero m]

theorem evenRule (deal : Deal n) (hm : Even m) (lo : 3 ≤ m) : wordRule n m := by
  intro V ft eqV g hg _ e he A B ha hb par port M fr
  have ceq : A.card = B.card := by
    by_contra h
    have ho := par.mpr h
    rw [Nat.even_iff] at hm
    rw [Nat.odd_iff] at ho
    omega
  by_cases ne : A = ∅
  · have he' : B = ∅ := card_eq_zero.mp (by rw [← ceq,ne,card_empty])
    subst A B
    exact weave_empty (evenArcOfRule arcRule) hm e g M
  have an : A.card = n := (fr.resolve_left ne).1
  let h := g ∘ e
  let I := univ.filter (fun j => h j ∈ A)
  let O := univ.filter (fun j => e j ∈ B)
  have ai (j) : j ∈ I ↔ h j ∈ A := by simp [I]
  have bo (j) : j ∈ O ↔ e j ∈ B := by simp [O]
  have hi : Function.Injective h := hg.injective.comp he
  have ginv (j) : g (h j) = e j := hg (e j)
  have hx (j) : e j ∈ univ.image e := mem_image_of_mem _ (mem_univ _)
  have dis : Disjoint I O := disjoint_left.mpr fun {j} hj ho =>
    port.2.2.2.2 _ (hx j) ((ai j).mp hj) ((bo j).mp ho)
  have hI : I.image h = A \ B := by
    ext x
    constructor
    · intro hx'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx'
      have ha' := (ai j).mp hj
      exact mem_sdiff.mpr ⟨ha',(port.2.2.1 _ ha').mpr (by rw [ginv];exact hx _)⟩
    · intro hs
      obtain ⟨ha',hb'⟩ := mem_sdiff.mp hs
      obtain ⟨j,_,hj⟩ := mem_image.mp ((port.2.2.1 _ ha').mp hb')
      have hz : h j = x := by simp only [h,Function.comp_apply,hj,hg x]
      exact mem_image.mpr ⟨j,(ai j).mpr (hz.symm ▸ ha'),hz⟩
  have hO : O.image e = B \ A := by
    ext x
    constructor
    · intro hx'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx'
      have hb' := (bo j).mp hj
      exact mem_sdiff.mpr ⟨hb',(port.2.2.2.1 _ hb').mpr (hx _)⟩
    · intro hs
      obtain ⟨hb',ha'⟩ := mem_sdiff.mp hs
      obtain ⟨j,_,rfl⟩ := mem_image.mp ((port.2.2.2.1 _ hb').mp ha')
      exact mem_image.mpr ⟨j,(bo j).mpr hb',rfl⟩
  have cIO : I.card = O.card := by
    rw [← card_image_of_injective I hi,← card_image_of_injective O he,hI,hO,
      card_sdiff,card_sdiff,inter_comm,ceq]
  obtain ⟨f,fo,cost⟩ := deal hm lo A an I O h hi (by rw [hI];exact sdiff_subset) cIO dis
  have hf : Set.InjOn f I := card_image_iff.mp (by rw [fo,cIO])
  let T (i) := visiting I h (marks g A M i)
  let R (i : Trial n) (j) := M i (h j) (g (h j))
  have sub (i) : T i ⊆ I := filter_subset _ _
  have subO (i) : (T i).image f ⊆ O := fo ▸ image_mono _ (sub i)
  have mem (i) (j) (hj : j ∈ T i) : h j ∈ marks g A M i := (mem_filter.mp hj).2
  have small (i) : (T i).card ≤ 3 := by
    rw [← card_image_of_injective (T i) hi,← (frame_data ne fr i).1]
    exact card_le_card (image_subset_iff.mpr (mem i))
  have labels (i) (j) (hj : j ∈ T i) : ∃ k, R i j = tint k :=
    (frame_data ne fr i).2.2.1 _ (mem _ _ hj)
  have inj (i) : Set.InjOn (R i) (T i) := by
    intro j hj k hk hR
    exact hi ((frame_data ne fr i).2.1 (mem _ _ hj) (mem _ _ hk) hR)
  choose p C pin po pout ok cheap using fun i =>
    evenArcOfRule arcRule (T i) ((T i).image f) (R i) hm (Disjoint.mono (sub i) (subO i) dis)
      (card_image_iff.mpr (hf.mono (sub i))).symm (small i) (labels i) (inj i)
  obtain ⟨P,fp,same,old,spare,pe⟩ :=
    extend_labels A B ne ceq e h he hi g hg (fun _ => rfl) port.1 I O hI hO ai bo dis
      f fo hf M fr T (fun _ => rfl) p pin po pout
  refine ⟨P,C,fp,same,old,spare,?_,?_⟩
  · intro j i
    rw [pe]
    exact ok i j
  · let L (Q : Finset V) := bill (visiting I h Q ∪ (visiting I h Q).image f)
    apply total_cost (fun i => L (marks g A M i))
    · intro i
      simp_rw [pe]
      exact cheap i
    · rw [distribute ne fr L]
      exact cost

end PortFlow

/- The short odd terminal at width nine. The frame lists the 84 triples
without repetition. Exactly 30 have zero minority cost. -/

namespace PortFlow
open Finset

private lemma nineBills :
    ∑ Q ∈ (univ : Finset (Fin 9)).powersetCard 3, bill Q = 54 := by decide

private lemma distinctThree {t : ℕ} [NeZero t] (ht : t = 3) :
    ∀ i : Fin t, i+1 ≠ i+1+1 ∧ i+1 ≠ i ∧ i+1+1 ≠ i := by
  have h : ∀ i : Fin 3, i+1 ≠ i+1+1 ∧ i+1 ≠ i ∧ i+1+1 ≠ i := by decide
  subst t
  exact h

/-- Apply the arc rule with the opposite mark's color before each mark,
keeping the actual minority cost for summation over trials. -/
private lemma shortArc (Q : Finset (Fin 9)) (R : Fin 9 → Mask)
    (hc : Q.card = 3) (hg : ∀ j ∉ Q, R j = {0})
    (hi : Set.InjOn R Q) (ht : ∀ j ∈ Q, ∃ k, R j = tint k) :
    ∃ C : Fin 9 → Mask, (∀ j, admissible (R j) (C j) (C (j-1))) ∧
      (∑ j, ((R j).card + (C j).card + (C (j-1)).card)) ≤ 4*9 + 2*bill Q := by
  refine arcRule Q R hg ht (by rw [hc]; decide) ?_
  intro hn
  let d := Q.orderEmbOfFin rfl
  choose k hk using fun j => ht (d j) (Q.orderEmbOfFin_mem rfl j)
  have inj : Function.Injective k := by
    intro i j h
    exact d.injective (hi (Q.orderEmbOfFin_mem rfl i) (Q.orderEmbOfFin_mem rfl j)
      ((hk i).trans ((congrArg tint h).trans (hk j).symm)))
  refine ⟨fun i => k (i+1), ?_⟩
  intro i
  obtain ⟨h1,h2,h3⟩ := distinctThree hc i
  exact ⟨k i, hk i, fun e => h1 (inj e), fun e => h2 (inj e), fun e => h3 (inj e)⟩

/-- Pull the frontier triples back through the nine terminal positions. -/
private lemma shortCosts {V : Type} [DecidableEq V]
    (e : Fin 9 → V) (he : Function.Injective e) (g k : V → V)
    (hk : Function.Injective k) (S : Finset V) (hs : S.card = 9)
    (link : ∀ x ∈ S, k x ∈ univ.image e)
    (W : Paint V 9) (hw : frame g S W) (P : Trial 9 → V → Mask)
    (carry : ∀ i, ∀ x ∈ S, P i (k x) = W i x (g x)) :
    ∃ C : Trial 9 → Fin 9 → Mask,
      (∀ j i, admissible (P i (e j)) (C i j) (C i (j-1))) ∧
      5 * (∑ j, ∑ i, ((P i (e j)).card + (C i j).card + (C i (j-1)).card))
        ≤ 21 * 9 * Nat.choose 9 3 := by
  have spos : S ≠ ∅ := by
    intro h
    rw [h, card_empty] at hs
    contradiction
  have im : S.image k = univ.image e := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr link)
    rw [card_image_of_injective _ hk, card_image_of_injective _ he,
      card_univ, Fintype.card_fin, hs]
  let Q (i : Trial 9) := univ.filter fun j : Fin 9 => P i (e j) ≠ {0}
  have pull (i : Trial 9) (j : Fin 9) (hj : j ∈ Q i) :
      ∃ x ∈ marks g S W i, k x = e j ∧ P i (e j) = W i x (g x) := by
    have mem : e j ∈ S.image k := im.symm ▸ mem_image_of_mem e (mem_univ j)
    obtain ⟨x,hx,ex⟩ := mem_image.mp mem
    have h := carry i x hx
    rw [ex] at h
    exact ⟨x, mem_filter.mpr ⟨hx,h ▸ (mem_filter.mp hj).2⟩,ex,h⟩
  have img (i : Trial 9) : (Q i).image e = (marks g S W i).image k := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,ev,_⟩ := pull i j hj
      exact mem_image.mpr ⟨v,hv,ev⟩
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨h,ne⟩ := mem_filter.mp hv
      obtain ⟨j,hj,ej⟩ := mem_image.mp (link v h)
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, ?_⟩,ej⟩
      rwa [ej,carry i v h]
  have count (i) : (Q i).card = 3 := by
    rw [← card_image_of_injective _ he, img, card_image_of_injective _ hk]
    exact (frame_data spos hw i).1
  have unique : Function.Injective Q := by
    intro i j h
    apply unique_marks spos hw
    rw [← image_inj hk, ← img, ← img, h]
  have tot : ∑ i, bill (Q i) ≤ 54 := by
    rw [← nineBills, ← sum_image unique.injOn]
    apply sum_le_sum_of_subset
    exact image_subset_iff.mpr (fun i _ => mem_powersetCard.mpr ⟨subset_univ _, count i⟩)
  have trial (i : Trial 9) :
      ∃ C : Fin 9 → Mask, (∀ j, admissible (P i (e j)) (C j) (C (j-1))) ∧
        (∑ j, ((P i (e j)).card + (C j).card + (C (j-1)).card)) ≤ 4*9 + 2*bill (Q i) := by
    apply shortArc (Q i) (fun j => P i (e j)) (count i)
    · intro j hj
      exact by_contra fun ne => hj (mem_filter.mpr ⟨mem_univ _, ne⟩)
    · intro a ha b hb hab
      obtain ⟨x,hx,ex,h1⟩ := pull i a ha
      obtain ⟨y,hy,ey,h2⟩ := pull i b hb
      have ed := (frame_data spos hw i).2.1 hx hy (h1.symm.trans (hab.trans h2))
      exact he (ex.symm.trans ((congrArg k ed).trans ey))
    · intro j hj
      obtain ⟨x,hx,_,h1⟩ := pull i j hj
      obtain ⟨c,hc⟩ := (frame_data spos hw i).2.2.1 x hx
      exact ⟨c, h1.trans hc⟩
  choose C had cost using trial
  refine ⟨C, fun j i => had i j, ?_⟩
  rw [sum_comm]
  have bound := sum_le_sum (s := univ) (fun i _ => cost i)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at bound
  have card : Fintype.card (Trial 9) = 84 := by rw [Fintype.card_fin]; decide
  rw [card] at bound
  have h9 : Nat.choose 9 3 = 84 := by decide
  omega

/-- Width nine. Large terminals use the pointwise bound. A terminal of
length nine uses the sharper average over its 84 triples. -/
theorem oddRule9 (m : ℕ) [NeZero m] (hm : Odd m) : wordRule 9 m := by
  by_cases big : 10 ≤ m
  · exact oddRuleLarge 9 m big hm
  intro V _ _ g hg _ e he A B ha hb parity port M frameA
  have diff := parity.mp hm
  have hm9 : m = 9 := by
    have size : (univ.image e).card = m := by
      rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
    by_cases h : A.card = 0
    · have emp := card_eq_zero.mp h
      have sub : B ⊆ univ.image e :=
        fun x hx => (port.2.2.2.1 x hx).mp (by simp [emp])
      have := card_le_card sub
      omega
    · have emp : B = ∅ := card_eq_zero.mp (by omega)
      have sub : A.image g ⊆ univ.image e :=
        image_subset_iff.mpr fun x hx => (port.2.2.1 x hx).mp (by simp [emp])
      have bound := card_le_card sub
      rw [card_image_of_injective _ hg.injective] at bound
      omega
  subst m
  let X := univ.image e
  by_cases h : A.card = 0
  · have hB : B.card = 9 := by omega
    have emp := card_eq_zero.mp h
    have link (x) (hx : x ∈ B) : x ∈ X :=
      (port.2.2.2.1 x hx).mp (by simp [emp])
    obtain ⟨P, hp, off⟩ := sourceFrame g B hB
      (fun i x => if x ∈ X then {0} else M i x (g x))
    obtain ⟨C, had, cost⟩ := shortCosts e he g id Function.injective_id
      B hB link (fun i x _ => P i x) hp P (fun _ _ _ => rfl)
    refine ⟨P, C, hp, ?_, ?_, ?_, had, cost⟩
    · intro i x hx
      exact (off i x (fun hxB => hx (link x hxB))).trans (if_neg hx)
    · intro i x _ hx
      simp [emp] at hx
    · intro i x hx _ nb
      exact (off i x nb).trans (if_pos hx)
  · have hA : A.card = 9 := by omega
    have emp : B = ∅ := card_eq_zero.mp (by omega)
    have link (x) (hx : x ∈ A) : g x ∈ X :=
      (port.2.2.1 x hx).mp (by simp [emp])
    let P (i : Trial 9) (x : V) : Mask :=
      if x ∈ X then
        if g x ∈ A then M i (g x) x else {0}
      else M i x (g x)
    obtain ⟨C, had, cost⟩ := shortCosts e he g g hg.injective
      A hA link M frameA P (by
        intro i x hx
        simp only [P, if_pos (link x hx), hg x, if_pos hx])
    refine ⟨P, C, Or.inl emp, ?_, ?_, ?_, had, cost⟩
    · intro i x hx
      exact if_neg hx
    · intro i x hx hxA
      change x ∈ X at hx
      simp only [P, if_pos hx, if_pos hxA]
    · intro i x hx hxA _
      change x ∈ X at hx
      simp only [P, if_pos hx, if_neg hxA]

end PortFlow

namespace PortFlow
open Finset
variable {m : ℕ}

def pay (g : ℕ) := g * (9-g).choose 2 + g.choose 3

def profit (f : Fin m → Fin m) (T : Finset (Fin m)) :=
  2 + bill (T ∪ T.image f) + (goods T f).card % 2 ≤ T.card

instance profitDec (f : Fin m → Fin m) (T : Finset (Fin m)) : Decidable (profit f T) := by
  unfold profit;infer_instance

def bonus (k : ℕ) (I : Finset (Fin m)) (f : Fin m → Fin m) :=
  ((I.powersetCard k).filter (profit f)).card

def Enough (I : Finset (Fin m)) (u : ℕ) (f : Fin m → Fin m) :=
  56 * I.card ≤ 84*u + 5*pay (goods I f).card +
    10*((9-I.card)*bonus 2 I f + bonus 3 I f)

def Loose9 : Prop :=
  ∀ {m : ℕ} (I O : Finset (Fin m)) (u : ℕ), I.card = O.card → Disjoint I O →
    m = 2*(I.card + u) → 6 ≤ I.card → I.card ≤ 9 → 1 ≤ u → u ≤ 3 →
    ∃ f : Fin m → Fin m, I.image f = O ∧ Enough I u f
end PortFlow

namespace PortFlow
open Finset
variable {m : ℕ} {V : Type} [DecidableEq V]

lemma profit_sum (W : Finset V) (hw : W.card = 9) (I : Finset (Fin m))
    (h : Fin m → V) (hi : Function.Injective h) (hs : I.image h ⊆ W)
    (f : Fin m → Fin m) (k b : ℕ) (hb : k+b = 3) :
    (∑ Q ∈ W.powersetCard 3,
      if (visiting I h Q).card = k ∧ profit f (visiting I h Q) then 2 else 0)
    = bonus k I f * (9 - I.card).choose b * 2 := by
  let J := (I.powersetCard k).filter (profit f)
  let p := fun T : Finset (Fin m) => T.image h
  have hp : Function.Injective p := fun _ _ e => (image_inj hi).mp e
  have hJ : J.image p ⊆ (I.image h).powersetCard k := by
    intro T ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    obtain ⟨sub,cd⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
    exact mem_powersetCard.mpr ⟨image_mono _ sub,(card_image_of_injective _ hi).trans cd⟩
  have hp' (S) : p S ∈ J.image p ↔ S ∈ J := by
    refine ⟨fun h => ?_, mem_image_of_mem _⟩
    obtain ⟨T,ht,e⟩ := mem_image.mp h
    exact hp e ▸ ht
  have eq (Q) : I.image h ∩ Q ∈ J.image p ↔
       (visiting I h Q).card = k ∧ profit f (visiting I h Q) := by
    rw [← visit_image]
    change p (visiting I h Q) ∈ J.image p ↔ _
    rw [hp',mem_filter,mem_powersetCard,
      and_iff_right (show visiting I h Q ⊆ I from filter_subset _ _)]
  have hz := sum_intersection_family hs hJ b 2
  rw [hb,hw,card_image_of_injective _ hp,card_image_of_injective _ hi] at hz
  simp_rw [eq] at hz
  exact hz

lemma profit_point (T : Finset (Fin m)) (ht : T.card ≤ 3) (f : Fin m → Fin m)
    (hd : Disjoint T (T.image f)) (hf : Set.InjOn f T) :
    bill (T ∪ T.image f) + (if (goods T f).card = 1 then 1 else 0) +
      (if (goods T f).card = 3 then 1 else 0) +
      (if T.card = 2 ∧ profit f T then 2 else 0) +
      (if T.card = 3 ∧ profit f T then 2 else 0) ≤ T.card := by
  have ct : (T ∪ T.image f).card = 2*T.card := by
    rw [card_union_of_disjoint hd,card_image_iff.mpr hf,two_mul]
  have cl := bill_le (T ∪ T.image f)
  have cs : (goods T f).card ≤ T.card := card_le_card (filter_subset _ _)
  have hh (ho : Odd (goods T f).card) :=
    bill_strict _ (by rw [ct];exact even_two_mul _) (cost_odd T f hd hf ho)
  rw [Nat.odd_iff] at hh
  unfold profit
  split_ifs <;> omega
variable {E : Type} [DecidableEq E]
lemma sum_visits9 {W : Finset E} (hE : W.card = 9) (V : Finset E) (hw : V ⊆ W) :
    (∑ T ∈ W.powersetCard 3, #(V ∩ T)) = #V * 28 := by
  have one (x : E) (hx : x ∈ V) :
      (∑ T ∈ W.powersetCard 3, if x ∈ T then 1 else 0) = 28 := by
    have hf : ({{x}} : Finset (Finset E)) ⊆ ({x} : Finset E).powersetCard 1 :=
      singleton_subset_iff.mpr (mem_powersetCard.mpr ⟨Subset.rfl, card_singleton _⟩)
    have eqv (T : Finset E) : ({x} : Finset E) ∩ T ∈ ({{x}} : Finset (Finset E)) ↔ x ∈ T := by
      rw [mem_singleton, inter_eq_left, singleton_subset_iff]
    have h := sum_intersection_family (singleton_subset_iff.mpr (hw hx)) hf 2 1
    simp only [eqv, hE, card_singleton, Nat.one_mul, Nat.mul_one] at h
    exact h
  calc
    _ = ∑ T ∈ W.powersetCard 3, ∑ x ∈ V, if x ∈ T then 1 else 0 := by
      apply sum_congr rfl
      intro T _
      rw [← card_filter, filter_mem_eq_inter]
    _ = _ := by
      rw [sum_comm]
      exact sum_const_nat (fun x hx => one x hx)

lemma count_good (W : Finset V) (hw : W.card = 9) (I : Finset (Fin m))
    (h : Fin m → V) (hi : Function.Injective h) (hs : I.image h ⊆ W)
    (f : Fin m → Fin m) (k b : ℕ) (hb : k+b = 3) :
    (∑ Q ∈ W.powersetCard 3, if (goods (visiting I h Q) f).card = k then 1 else 0)
      = (goods I f).card.choose k * (9 - (goods I f).card).choose b := by
  let G := (goods I f).image h
  have hg : G ⊆ W := Subset.trans (image_mono h (filter_subset _ _)) hs
  have eq (Q) : G ∩ Q ∈ G.powersetCard k ↔ (goods (visiting I h Q) f).card = k := by
    rw [mem_powersetCard,and_iff_right inter_subset_left, visit_good,
      ← card_image_of_injective (visiting (goods I f) h Q) hi,visit_image]
  have hz := sum_intersection_family hg (J := G.powersetCard k) Subset.rfl b 1
  rw [hb,hw,card_powersetCard,show G.card = _ from card_image_of_injective _ hi,mul_one] at hz
  simp_rw [eq] at hz
  exact hz

theorem cost9 (W : Finset V) (hw : W.card = 9) (I : Finset (Fin m))
    (h : Fin m → V) (hi : Function.Injective h) (hs : I.image h ⊆ W)
    (f : Fin m → Fin m) (hd : Disjoint I (I.image f)) (hf : Set.InjOn f I)
    (u : ℕ) (hm : m = 2*(I.card + u)) (good : Enough I u f) :
    10 * (∑ Q ∈ W.powersetCard 3, bill (visiting I h Q ∪ (visiting I h Q).image f))
      ≤ m * Nat.choose 9 3 := by
  have cv (Q) : (I.image h ∩ Q).card = (visiting I h Q).card := by
    rw [← visit_image,card_image_of_injective _ hi]
  have pt := fun (Q) (hQ : Q ∈ W.powersetCard 3) => by
    have sub : visiting I h Q ⊆ I := filter_subset _ _
    have ht : (visiting I h Q).card ≤ 3 := by
      rw [← cv,← (mem_powersetCard.mp hQ).2]
      exact card_le_card inter_subset_right
    exact profit_point _ ht f (Disjoint.mono sub (image_mono _ sub) hd) (hf.mono sub)
  have hn := sum_le_sum pt
  have sv := sum_visits9 hw _ hs
  simp_rw [cv] at sv
  rw [card_image_of_injective _ hi] at sv
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sv,
    count_good W hw I h hi hs f 1 2 rfl, count_good W hw I h hi hs f 3 0 rfl,
    profit_sum W hw I h hi hs f 2 1 rfl, profit_sum W hw I h hi hs f 3 0 rfl,
    Nat.choose_one_right, Nat.choose_one_right, Nat.choose_zero_right, mul_one,
    Nat.choose_zero_right, mul_one,mul_comm (bonus 2 I f)] at hn
  unfold Enough pay at good
  rw [show Nat.choose 9 3 = 84 by decide]
  omega

end PortFlow

/- Nine routes on a saturated even component. Build a noncrossing pairing
by concatenating balanced intervals and wrapping an interval in a matched
pair. For each interval we count alternating subwords starting in its own
parity (P), or the opposite parity (N). -/
namespace PortFlow
open Finset

namespace Tight
variable {m : ℕ}

def Aligned (X : Finset (Fin m)) (p : Bool) : Prop :=
  ∀ i ∈ X, i.val % 2 = (p.toNat + (X.filter (· < i)).card) % 2

instance alignedDec (X : Finset (Fin m)) (p : Bool) : Decidable (Aligned X p) := by
  unfold Aligned; infer_instance

def Before (X Y : Finset (Fin m)) := ∀ a ∈ X, ∀ b ∈ Y, a < b

lemma Before.mono {X Y A B : Finset (Fin m)} (h : Before X Y) (s : A ⊆ X) (t : B ⊆ Y) :
    Before A B := fun a ha b hb => h a (s ha) b (t hb)

lemma Before.dis {X Y : Finset (Fin m)} (h : Before X Y) : Disjoint X Y :=
  disjoint_left.mpr fun {i} hi hj => lt_irrefl i (h i hi i hj)

variable {I O X Y J K : Finset (Fin m)} {f g : Fin m → Fin m} {p : Bool}

lemma aligned_cat (h : Before X Y) (ev : X.card % 2 = 0) :
    Aligned (X ∪ Y) p ↔ Aligned X p ∧ Aligned Y p := by
  have l (i) (hi : i ∈ X) : ((X ∪ Y).filter (· < i)).card = (X.filter (· < i)).card := by
    rw [filter_union, filter_eq_empty_iff.mpr (show ∀ j ∈ Y, ¬ j < i from
      fun j hj => (h i hi j hj).not_gt),union_empty]
  have r (i) (hi : i ∈ Y) :
      ((X ∪ Y).filter (· < i)).card = X.card + (Y.filter (· < i)).card := by
    rw [filter_union, filter_eq_self.mpr (show ∀ j ∈ X, j < i from fun j hj => h j hj i hi),
      card_union_of_disjoint (h.dis.mono_right (filter_subset _ _))]
  constructor
  · intro e
    constructor
    · intro i hi
      rw [e i (mem_union_left _ hi),l i hi]
    · intro i hi
      rw [e i (mem_union_right _ hi),r i hi]
      omega
  · rintro ⟨e,u⟩ i hi
    rcases mem_union.mp hi with hi|hi
    · rw [e i hi,l i hi]
    · rw [u i hi,r i hi]
      omega

def Outer (a b : Fin m) (X : Finset (Fin m)) :=
  a < b ∧ ∀ i ∈ X, a < i ∧ i < b

lemma aligned_wrap {a b : Fin m} (h : Outer a b X) (ev : X.card % 2 = 0) :
    Aligned (insert a (insert b X)) p ↔
    a.val%2 = p.toNat ∧ b.val%2 = (!p).toNat ∧ Aligned X (!p) := by
  have ab := h.1
  have l : (insert a (insert b X)).filter (· < a) = ∅ := by
    rw [filter_insert, if_neg (lt_irrefl _), filter_insert, if_neg ab.not_gt]
    exact filter_eq_empty_iff.mpr (fun i hi => (h.2 i hi).1.not_gt)
  have na : a ∉ X := fun hi => lt_irrefl _ (h.2 a hi).1
  have r : ((insert a (insert b X)).filter (· < b)).card = X.card + 1 := by
    rw [filter_insert, if_pos ab, filter_insert, if_neg (lt_irrefl _),
      filter_eq_self.mpr (show ∀ i ∈ X, i < b from fun i hi => (h.2 i hi).2),
      card_insert_of_notMem na]
  have k (i) (hi : i ∈ X) :
      ((insert a (insert b X)).filter (· < i)).card = (X.filter (· < i)).card + 1 := by
    rw [filter_insert, if_pos (h.2 i hi).1, filter_insert, if_neg (h.2 i hi).2.not_gt,
      card_insert_of_notMem (fun j => na (mem_filter.mp j).1)]
  have pk : p.toNat + (!p).toNat = 1 := by cases p <;> decide
  constructor
  · intro e
    refine ⟨?_,?_,?_⟩
    · rw [e a (by simp),l,card_empty]; omega
    · rw [e b (by simp),r]; omega
    · intro i hi
      rw [e i (by simp [hi]),k i hi]; omega
  · rintro ⟨ea,eb,e⟩ i hi
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · rw [l,card_empty]; omega
    · rw [r]; omega
    · rw [e i hi,k i hi]; omega

def hits (I : Finset (Fin m)) (f : Fin m → Fin m) (p : Bool) (n : ℕ) :=
  (I.powersetCard n).filter (fun S => Aligned (S ∪ S.image f) p)

def C (I : Finset (Fin m)) (f : Fin m → Fin m) (p : Bool) (n : ℕ) :=
  (hits I f p n).card

lemma hits_iff {n : ℕ} : X ∈ hits I f p n ↔ X ⊆ I ∧ X.card = n ∧ Aligned (X ∪ X.image f) p := by
  simp only [hits, mem_filter,mem_powersetCard,and_assoc]

@[simp] lemma C0 (I : Finset (Fin m)) (f : Fin m → Fin m) (p : Bool) : C I f p 0 = 1 := by
  unfold C hits
  rw [powersetCard_zero,filter_singleton]
  simp [Aligned]

lemma C1 (I : Finset (Fin m)) (f : Fin m → Fin m) (p : Bool) : C I f p 1 ≤ I.card := by
  unfold C hits
  simpa [card_powersetCard] using card_filter_le (I.powersetCard 1) (fun S => Aligned (S ∪ S.image f) p)

lemma inside (e : I.image f = O) (s : X ⊆ I) : X ∪ X.image f ⊆ I ∪ O := by
  rw [← e]
  exact union_subset_union s (image_mono _ s)

lemma even_ports (e : I.image f = O) (d : Disjoint I O) (c : I.card = O.card) (s : X ⊆ I) :
    (X ∪ X.image f).card % 2 = 0 := by
  have inj : Set.InjOn f I := card_image_iff.mp (by rw [e,c])
  rw [card_union_of_disjoint (d.mono s (show X.image f ⊆ O from e ▸ image_mono f s)),
    card_image_iff.mpr (inj.mono s)]
  omega

/-- Concatenation convolves the two families separately. Recover the
two chosen subsets by intersecting with the left and right input sets. -/
lemma C_cat (e : I.image f = O) (e' : J.image f = K) (d : Disjoint I O)
    (c : I.card = O.card) (h : Before (I ∪ O) (J ∪ K)) (p : Bool) (n : ℕ) :
    ∑ i ∈ range (n+1), C I f p i * C J f p (n-i) ≤ C (I ∪ J) f p n := by
  have dij := (h.mono (show I ⊆ I ∪ O from subset_union_left)
    (show J ⊆ J ∪ K from subset_union_left)).dis
  let W := hits (I ∪ J) f p n
  let a (T : Finset (Fin m)) := (I ∩ T).card
  have sub (U V : Finset (Fin m)) (u : U ⊆ I) (v : V ⊆ J) :
      I ∩ (U ∪ V) = U ∧ J ∩ (U ∪ V) = V := by
    have i := disjoint_iff_inter_eq_empty.mp (dij.mono_right v)
    have j := disjoint_iff_inter_eq_empty.mp (dij.symm.mono_right u)
    rw [inter_union_distrib_left, inter_union_distrib_left,
      inter_eq_right.mpr u, inter_eq_right.mpr v, i, j, union_empty, empty_union]
    exact ⟨rfl,rfl⟩
  refine le_trans ?_ (show ∑ i ∈ range (n+1), (W.filter (fun T => a T = i)).card ≤ W.card from ?_)
  · apply sum_le_sum
    intro i hi
    have hin := mem_range.mp hi
    let b (P : Finset (Fin m) × Finset (Fin m)) := P.1 ∪ P.2
    unfold C
    rw [← card_product]
    apply card_le_card_of_injOn b
    · rintro ⟨U,V⟩ hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      obtain ⟨u,cu,au⟩ := hits_iff.mp hu
      obtain ⟨v,cv,av⟩ := hits_iff.mp hv
      apply mem_filter.mpr
      change U ∪ V ∈ hits (I ∪ J) f p n ∧ (I ∩ (U ∪ V)).card = i
      refine ⟨hits_iff.mpr ⟨union_subset_union u v,?_,?_⟩,by rw [(sub U V u v).1,cu]⟩
      · rw [card_union_of_disjoint (dij.mono u v),cu,cv]; omega
      · rw [image_union,union_union_union_comm]
        exact (aligned_cat (h.mono (inside e u) (inside e' v)) (even_ports e d c u)).mpr ⟨au,av⟩
    · rintro ⟨U,V⟩ hp ⟨U',V'⟩ hp' he
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      obtain ⟨hu',hv'⟩ := mem_product.mp hp'
      have r := sub U V (hits_iff.mp hu).1 (hits_iff.mp hv).1
      have r' := sub U' V' (hits_iff.mp hu').1 (hits_iff.mp hv').1
      change U ∪ V = U' ∪ V' at he
      rw [he] at r
      exact Prod.ext (r.1.symm.trans r'.1) (r.2.symm.trans r'.2)
  · rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _

lemma C_restrict (f g : Fin m → Fin m) (e : ∀ i ∈ I, g i = f i) (p : Bool) :
    C I g p = C I f p := by
  funext n
  unfold C hits
  congr 1
  apply filter_congr
  intro T ht
  have im : T.image g = T.image f := image_congr (fun i hi => e i ((mem_powersetCard.mp ht).1 hi))
  rw [im]

lemma C_old {a : Fin m} (s : I ⊆ J) (n : ℕ) (ha : a ∉ I) :
    C I f p n ≤ ((hits J f p n).filter (fun T => a ∉ T)).card := by
  apply card_le_card
  intro T ht
  obtain ⟨u,c,e⟩ := hits_iff.mp ht
  exact mem_filter.mpr ⟨hits_iff.mpr ⟨u.trans s,c,e⟩,fun h => ha (u h)⟩

/-- Enclosing the old word reverses its phase reference. Subsets
including the enclosing strand start at the new first endpoint. -/
lemma C_wrap {a : Fin m} (ha : a ∉ I)
    (fit : ∀ S ⊆ I, Aligned (S ∪ S.image f) (!p) →
      Aligned (insert a (insert (f a) (S ∪ S.image f))) p) (n : ℕ) :
    C I f p (n+1) + C I f (!p) n ≤ C (insert a I) f p (n+1) ∧
    C I f (!p) (n+1) ≤ C (insert a I) f (!p) (n+1) := by
  constructor
  · let W := hits (insert a I) f p (n+1)
    have add : C I f (!p) n ≤ (W.filter (fun S => a ∈ S)).card := by
      apply card_le_card_of_injOn (fun T => insert a T)
      · intro T ht
        obtain ⟨u,c,e⟩ := hits_iff.mp ht
        have hn : a ∉ T := fun h => ha (u h)
        refine mem_filter.mpr ⟨hits_iff.mpr ⟨insert_subset_insert a u,?_,?_⟩,mem_insert_self _ _⟩
        · rw [card_insert_of_notMem hn,c]
        · rw [image_insert,insert_union,union_insert]
          exact fit T u e
      · intro T ht S hs eq
        have hn : a ∉ T := fun h => ha ((hits_iff.mp ht).1 h)
        have hm : a ∉ S := fun h => ha ((hits_iff.mp hs).1 h)
        simpa only [erase_insert hn,erase_insert hm] using congrArg (fun U => U.erase a) eq
    have old := C_old (p := p) (f := f) (subset_insert a I) (n+1) ha
    rw [Nat.add_comm]
    exact (Nat.add_le_add add old).trans (card_filter_add_card_filter_not (s := W) (fun S => a ∈ S)).le
  · exact (C_old (subset_insert a I) (n+1) ha).trans (card_filter_le _ _)

lemma fit_outer {a b : Fin m} (h : Outer a b X) (ev : X.card%2 = 0)
    (al : Aligned (insert a (insert b X)) p) :
    a.val%2 ≠ b.val%2 ∧ Aligned X (!p) ∧
    ∀ Y ⊆ X, Y.card%2 = 0 → Aligned Y (!p) → Aligned (insert a (insert b Y)) p := by
  obtain ⟨ea,eb,e⟩ := (aligned_wrap h ev).mp al
  refine ⟨by rw [ea,eb]; cases p <;> decide,e,?_⟩
  intro Y hy ev' ay
  exact (aligned_wrap (show Outer a b Y from ⟨h.1,fun i hi => h.2 i (hy hi)⟩) ev').mpr ⟨ea,eb,ay⟩

lemma fit_any {a b : Fin m} (h : Outer a b X ∨ Outer b a X) (ev : X.card%2 = 0)
    (al : Aligned (insert a (insert b X)) p) :
    a.val%2 ≠ b.val%2 ∧ Aligned X (!p) ∧
    ∀ Y ⊆ X, Y.card%2 = 0 → Aligned Y (!p) → Aligned (insert a (insert b Y)) p := by
  rcases h with h|h
  · exact fit_outer h ev al
  · rw [insert_comm] at al
    obtain ⟨e,a',f⟩ := fit_outer h ev al
    refine ⟨e.symm,a',?_⟩
    intro Y hy ey ay
    rw [insert_comm]
    exact f Y hy ey ay

def left (I : Finset (Fin m)) (n : ℕ) := I.filter (fun i => i.val < n)

lemma left_step (I : Finset (Fin m)) (n : ℕ) (hn : n < m) :
    (left I (n+1)).card ≤ (left I n).card + 1 := by
  have sub : left I (n+1) ⊆ insert (⟨n,hn⟩ : Fin m) (left I n) := by
    intro i hi
    simp only [left,mem_filter,mem_insert] at hi ⊢
    by_cases h : i.val = n
    · exact Or.inl (Fin.ext h)
    · exact Or.inr ⟨hi.1,by omega⟩
  exact (card_le_card sub).trans (card_insert_le _ _)

def HasCut (I O : Finset (Fin m)) : Prop :=
  ∃ n : ℕ, (left I n).card = (left O n).card ∧ 0 < (left I n).card ∧ (left I n).card < I.card

lemma HasCut.swap (c : I.card = O.card) (h : HasCut I O) : HasCut O I := by
  obtain ⟨n,e,u,v⟩ := h
  exact ⟨n,e.symm,by omega,by omega⟩

/-- The prefix excess must pass through zero before the last endpoint
if both extreme endpoints are inputs. -/
lemma cut_exists {a b : Fin m} (c : I.card = O.card) (ha : a ∈ I) (hb : b ∈ I)
    (ab : a < b) (h : ∀ x ∈ O, a < x ∧ x < b) : HasCut I O := by
  let A := fun n => (left I n).card
  let B := fun n => (left O n).card
  let P := fun n => a.val < n ∧ A n ≤ B n
  have hr : left O b.val = O := filter_eq_self.mpr (fun x hx => (h x hx).2)
  have low (n : ℕ) (hn : n ≤ b.val) : A n < I.card := by
    have sub : left I n ⊆ I.erase b := by
      intro i hi
      obtain ⟨u,t⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨by omega,u⟩
    have := card_le_card sub
    rw [card_erase_of_mem hb] at this
    have pos := card_pos.mpr (show I.Nonempty from ⟨b,hb⟩)
    dsimp [A];omega
  have ends : P b.val := by
    refine ⟨ab,?_⟩
    unfold B
    rw [hr,← c]
    exact (low _ le_rfl).le
  have ex : ∃ n, P n := ⟨_,ends⟩
  classical
  let n := Nat.find ex
  have nle : n ≤ b.val := Nat.find_min' ex ends
  have nn : P n := Nat.find_spec ex
  obtain ⟨na,nb⟩ := nn
  have pos : 0 < A n := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,na⟩⟩
  have step : a.val + 1 < n := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (left O n).card from pos.trans_le nb)
    obtain ⟨hx,l⟩ := mem_filter.mp hx
    have := (h x hx).1
    omega
  have q : ¬ P (n-1) := Nat.find_min ex (show n-1 < n by omega)
  have op : B (n-1) < A (n-1) :=
    lt_of_not_ge (fun e => q ⟨by omega,e⟩)
  have mono : A (n-1) ≤ A n := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,l⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,by omega⟩
  have upper : B n ≤ B (n-1)+1 := by
    have eq := left_step O (n-1) (by omega)
    rw [show n-1+1=n by omega] at eq
    exact eq
  exact ⟨n,show A n = B n by omega,pos,low n nle⟩

lemma peel (c : I.card = O.card) (d : Disjoint I O) (pos : 0 < I.card)
    (nc : ¬ HasCut I O) :
    ∃ a ∈ I, ∃ b ∈ O, Outer a b (I.erase a ∪ O.erase b) ∨ Outer b a (I.erase a ∪ O.erase b) := by
  let R := I ∪ O
  have ne : R.Nonempty := (card_pos.mp pos).mono subset_union_left
  let a := R.min' ne
  let b := R.max' ne
  have ha : a ∈ I ∪ O := R.min'_mem ne
  have hb : b ∈ I ∪ O := R.max'_mem ne
  have bounds (x) (hx : x ∈ I ∪ O) : a ≤ x ∧ x ≤ b :=
    ⟨R.min'_le x hx,R.le_max' x hx⟩
  have ab : a < b := by
    obtain ⟨i,hi⟩ := card_pos.mp pos
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < O.card by omega)
    have ij : i ≠ j := fun e => disjoint_left.mp d (e ▸ hi) hj
    have bi := bounds i (mem_union_left _ hi)
    have bj := bounds j (mem_union_right _ hj)
    omega
  rcases mem_union.mp ha with ai|ao <;> rcases mem_union.mp hb with bi|bo
  · refine (nc (cut_exists c ai bi ab ?_)).elim
    intro x hx
    have v := bounds x (mem_union_right _ hx)
    exact ⟨lt_of_le_of_ne v.1 (fun e => disjoint_left.mp d (e ▸ ai) hx),
      lt_of_le_of_ne v.2 (fun e => disjoint_left.mp d bi (e ▸ hx))⟩
  · refine ⟨a,ai,b,bo,Or.inl ⟨ab,?_⟩⟩
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨n,u⟩ := mem_erase.mp hx
      have v := bounds x (mem_union_left _ u)
      exact ⟨lt_of_le_of_ne v.1 n.symm,lt_of_le_of_ne v.2 (fun e => disjoint_left.mp d (e ▸ u) bo)⟩
    · obtain ⟨n,u⟩ := mem_erase.mp hx
      have v := bounds x (mem_union_right _ u)
      exact ⟨lt_of_le_of_ne v.1 (fun e => disjoint_left.mp d (e ▸ ai) u),lt_of_le_of_ne v.2 n⟩
  · refine ⟨b,bi,a,ao,Or.inr ⟨ab,?_⟩⟩
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨n,u⟩ := mem_erase.mp hx
      have v := bounds x (mem_union_left _ u)
      exact ⟨lt_of_le_of_ne v.1 (fun e => disjoint_left.mp d u (e ▸ ao)),lt_of_le_of_ne v.2 n⟩
    · obtain ⟨n,u⟩ := mem_erase.mp hx
      have v := bounds x (mem_union_right _ u)
      exact ⟨lt_of_le_of_ne v.1 n.symm,lt_of_le_of_ne v.2 (fun e => disjoint_left.mp d bi (e ▸ u))⟩
  · refine (nc (HasCut.swap c.symm (cut_exists c.symm ao bo ab ?_))).elim
    intro x hx
    have v := bounds x (mem_union_left _ hx)
    exact ⟨lt_of_le_of_ne v.1 (fun e => disjoint_left.mp d hx (e ▸ ao)),
      lt_of_le_of_ne v.2 (fun e => disjoint_left.mp d (e ▸ hx) bo)⟩

lemma aligned_full : Aligned (univ : Finset (Fin m)) false := by
  intro i _
  have e : ((univ : Finset (Fin m)).filter (· < i)).image Fin.val = range i.val := by
    ext n
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_filter.mp hj).2
    · intro hn
      exact ⟨⟨n,hn.trans i.isLt⟩,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
  have ce := congrArg Finset.card e
  rw [card_image_of_injective _ Fin.val_injective,card_range] at ce
  simp [ce]

lemma aligned_bill (al : Aligned X p) : bill X = 0 := by
  have phase_eq (i) (hi : i ∈ X) : phase X i = p.toNat := by
    have sub : (X.filter (· < i)).image Fin.val ⊆ range i.val := by
      intro n hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (mem_filter.mp hj).2
    have c := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,card_range] at c
    have h := al i hi
    unfold phase
    cases p <;> simp only [Bool.toNat_false,Bool.toNat_true] at * <;> omega
  unfold bill
  cases p
  · have e : X.filter (fun i => phase X i ≠ 0) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi h => h (phase_eq i hi))
    simp [e]
  · have e : X.filter (fun i => phase X i = 0) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi
      rw [phase_eq i hi]
      decide
    simp [e]

lemma bonus_lower (I : Finset (Fin m)) (f : Fin m → Fin m) (p : Bool)
    (n : ℕ) (hn : 2 ≤ n) (gf : ∀ i ∈ I, i.val % 2 ≠ (f i).val % 2) :
    C I f p n + C I f (!p) n ≤ bonus n I f := by
  have ds : Disjoint (hits I f p n) (hits I f (!p) n) := by
    apply disjoint_left.mpr
    intro T x y
    obtain ⟨_,ct,a⟩ := hits_iff.mp x
    obtain ⟨_,_,b⟩ := hits_iff.mp y
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    have ai := a i (mem_union_left _ hi)
    have bi := b i (mem_union_left _ hi)
    cases p <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] at * <;> omega
  unfold C
  rw [← card_union_of_disjoint ds]
  apply card_le_card
  intro T ht
  have aux (s : Bool) (hT : T ∈ hits I f s n) :
      T ∈ (I.powersetCard n).filter (profit f) := by
    obtain ⟨sub,ct,al⟩ := hits_iff.mp hT
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨sub,ct⟩,?_⟩
    unfold profit
    rw [aligned_bill al]
    have le : goods T f = T := filter_eq_self.mpr (fun i hi => gf i (sub hi))
    rw [le]
    omega
  rcases mem_union.mp ht with h|h
  · exact aux p h
  · exact aux (!p) h

end Tight

end PortFlow

/- A sharper finite companion to the balanced-interval construction.
Each row gives certified lower bounds for the positive and negative
singletons, positive and negative pairs, and total triples. Only the two
closure lemmas and the final minima matter for correctness. -/
namespace PortFlow

namespace Sharp
open Finset Tight
structure Row where
  p : ℕ
  n : ℕ
  u : ℕ
  v : ℕ
  z : ℕ

def Row.cap (x : Row) : Row :=
  ⟨x.n+1, x.p, x.v+x.p, x.u, x.z+x.u⟩

def Row.join (x y : Row) : Row :=
  ⟨x.p+y.p, x.n+y.n, x.u+y.u+x.p*y.p, x.v+y.v+x.n*y.n,
    x.z+y.z + (x.u*y.p+x.p*y.u) + (x.v*y.n+x.n*y.v)⟩

def Row.Fits (x y : Row) : Prop :=
  x.p = y.p ∧ x.n = y.n ∧ x.u = y.u ∧ x.v = y.v ∧ x.z ≤ y.z

instance (x y : Row) : Decidable (x.Fits y) := by unfold Row.Fits; infer_instance

def target : ℕ → ℕ
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | 6 => 8
  | 7 => 14
  | 8 => 20
  | 9 => 30
  | _ => 0

def rows : ℕ → List Row
  | 0 => [⟨0,0,0,0,0⟩]
  | 1 => [⟨1,0,0,0,0⟩]
  | 2 => [⟨1,1,1,0,0⟩, ⟨2,0,1,0,0⟩]
  | 3 => [⟨1,2,2,1,1⟩, ⟨2,1,1,1,1⟩, ⟨2,1,2,0,1⟩, ⟨3,0,3,0,1⟩]
  | 4 => [⟨2,2,3,1,2⟩, ⟨3,1,3,1,2⟩, ⟨2,2,2,2,3⟩, ⟨3,1,2,2,3⟩, ⟨3,1,4,0,3⟩,
      ⟨1,3,3,3,4⟩, ⟨4,0,6,0,4⟩]
  | 5 => [⟨2,3,4,3,5⟩, ⟨2,3,5,2,5⟩, ⟨3,2,3,3,5⟩, ⟨3,2,4,2,5⟩, ⟨3,2,5,1,5⟩,
      ⟨4,1,5,2,5⟩, ⟨4,1,6,1,5⟩, ⟨2,3,3,4,7⟩, ⟨4,1,4,3,7⟩, ⟨4,1,7,0,7⟩,
      ⟨1,4,4,6,10⟩, ⟨5,0,10,0,10⟩]
  | 6 => [⟨3,3,6,3,8⟩, ⟨4,2,6,3,8⟩, ⟨3,3,5,4,9⟩, ⟨4,2,5,4,9⟩, ⟨4,2,7,2,9⟩,
      ⟨2,4,5,6,10⟩, ⟨2,4,6,5,10⟩, ⟨3,3,4,5,10⟩, ⟨3,3,7,2,10⟩, ⟨4,2,4,5,10⟩,
      ⟨4,2,8,1,10⟩, ⟨5,1,9,2,10⟩, ⟨2,4,7,4,11⟩, ⟨5,1,8,3,11⟩, ⟨5,1,10,1,11⟩,
      ⟨2,4,4,7,14⟩, ⟨5,1,7,4,14⟩, ⟨5,1,11,0,14⟩, ⟨1,5,5,10,20⟩, ⟨6,0,15,0,20⟩]
  | 7 => [⟨3,4,7,6,14⟩, ⟨3,4,8,5,14⟩, ⟨3,4,9,4,14⟩, ⟨4,3,6,6,14⟩, ⟨4,3,7,5,14⟩,
      ⟨4,3,8,4,14⟩, ⟨4,3,9,3,14⟩, ⟨5,2,8,5,14⟩, ⟨5,2,9,4,14⟩, ⟨5,2,10,3,14⟩,
      ⟨3,4,6,7,16⟩, ⟨5,2,7,6,16⟩, ⟨5,2,11,2,16⟩, ⟨4,3,5,7,17⟩, ⟨4,3,10,2,17⟩,
      ⟨3,4,5,8,18⟩, ⟨5,2,6,7,18⟩, ⟨5,2,12,1,18⟩, ⟨2,5,6,10,19⟩, ⟨2,5,7,9,19⟩,
      ⟨2,5,8,8,19⟩, ⟨6,1,13,3,19⟩, ⟨6,1,14,2,19⟩, ⟨2,5,9,7,21⟩, ⟨6,1,12,4,21⟩,
      ⟨6,1,15,1,21⟩, ⟨2,5,5,11,25⟩, ⟨6,1,11,5,25⟩, ⟨6,1,16,0,25⟩, ⟨1,6,6,15,35⟩,
      ⟨7,0,21,0,35⟩]
  | 8 => [⟨4,4,10,6,20⟩, ⟨5,3,10,6,20⟩, ⟨4,4,9,7,21⟩, ⟨5,3,9,7,21⟩, ⟨5,3,11,5,21⟩,
      ⟨3,5,9,9,22⟩, ⟨3,5,10,8,22⟩, ⟨4,4,8,8,22⟩, ⟨4,4,11,5,22⟩, ⟨5,3,8,8,22⟩,
      ⟨5,3,12,4,22⟩, ⟨6,2,13,5,22⟩, ⟨3,5,8,10,23⟩, ⟨3,5,11,7,23⟩, ⟨4,4,7,9,23⟩,
      ⟨4,4,12,4,23⟩, ⟨5,3,7,9,23⟩, ⟨5,3,13,3,23⟩, ⟨6,2,12,6,23⟩, ⟨6,2,14,4,23⟩,
      ⟨3,5,12,6,24⟩, ⟨6,2,11,7,24⟩, ⟨6,2,15,3,24⟩, ⟨3,5,7,11,26⟩, ⟨4,4,6,10,27⟩,
      ⟨5,3,14,2,27⟩, ⟨6,2,10,8,27⟩, ⟨6,2,16,2,27⟩, ⟨3,5,6,12,30⟩, ⟨6,2,9,9,30⟩,
      ⟨6,2,17,1,30⟩, ⟨2,6,7,15,32⟩, ⟨2,6,9,13,32⟩, ⟨7,1,19,3,32⟩, ⟨2,6,8,14,33⟩,
      ⟨2,6,10,12,33⟩, ⟨7,1,18,4,33⟩, ⟨7,1,20,2,33⟩, ⟨2,6,11,11,36⟩, ⟨7,1,17,5,36⟩,
      ⟨7,1,21,1,36⟩, ⟨2,6,6,16,41⟩, ⟨7,1,16,6,41⟩, ⟨7,1,22,0,41⟩, ⟨1,7,7,21,56⟩,
      ⟨8,0,28,0,56⟩]
  | 9 => [⟨4,5,11,10,30⟩, ⟨4,5,12,9,30⟩, ⟨4,5,13,8,30⟩, ⟨4,5,14,7,30⟩, ⟨5,4,10,10,30⟩,
      ⟨5,4,11,9,30⟩, ⟨5,4,12,8,30⟩, ⟨5,4,13,7,30⟩, ⟨5,4,14,6,30⟩, ⟨6,3,12,9,30⟩,
      ⟨6,3,13,8,30⟩, ⟨6,3,14,7,30⟩, ⟨6,3,15,6,30⟩, ⟨4,5,10,11,32⟩, ⟨6,3,11,10,32⟩,
      ⟨6,3,16,5,32⟩, ⟨5,4,9,11,33⟩, ⟨5,4,15,5,33⟩, ⟨4,5,9,12,34⟩, ⟨6,3,10,11,34⟩,
      ⟨6,3,17,4,34⟩, ⟨3,6,10,14,35⟩, ⟨3,6,11,13,35⟩, ⟨3,6,12,12,35⟩, ⟨3,6,13,11,35⟩,
      ⟨5,4,8,12,35⟩, ⟨5,4,16,4,35⟩, ⟨7,2,17,7,35⟩, ⟨7,2,18,6,35⟩, ⟨7,2,19,5,35⟩,
      ⟨3,6,9,15,36⟩, ⟨4,5,8,13,36⟩, ⟨4,5,15,6,36⟩, ⟨6,3,9,12,36⟩, ⟨6,3,18,3,36⟩,
      ⟨3,6,14,10,37⟩, ⟨7,2,16,8,37⟩, ⟨7,2,20,4,37⟩, ⟨3,6,15,9,39⟩, ⟨7,2,15,9,39⟩,
      ⟨7,2,21,3,39⟩, ⟨3,6,8,16,41⟩, ⟨4,5,7,14,41⟩, ⟨6,3,19,2,41⟩, ⟨7,2,14,10,43⟩,
      ⟨7,2,22,2,43⟩, ⟨3,6,7,17,47⟩, ⟨7,2,13,11,47⟩, ⟨7,2,23,1,47⟩, ⟨2,7,8,21,51⟩,
      ⟨2,7,10,19,51⟩, ⟨2,7,11,18,51⟩, ⟨8,1,25,4,51⟩, ⟨8,1,26,3,51⟩, ⟨2,7,9,20,53⟩,
      ⟨2,7,12,17,53⟩, ⟨8,1,24,5,53⟩, ⟨8,1,27,2,53⟩, ⟨2,7,13,16,57⟩, ⟨8,1,23,6,57⟩,
      ⟨8,1,28,1,57⟩, ⟨2,7,7,22,63⟩, ⟨8,1,22,7,63⟩, ⟨8,1,29,0,63⟩, ⟨1,8,8,28,84⟩,
      ⟨9,0,36,0,84⟩]
  | _ => []

lemma mins : ∀ h : Fin 10, ∀ x ∈ rows h.val,
    h.val^2/4 ≤ x.u + x.v ∧ target h.val ≤ x.z := by decide +kernel

lemma cap_table : ∀ h : Fin 9, ∀ x ∈ rows h.val, ∃ y ∈ rows (h.val+1),
    y.Fits (x.cap) := by decide +kernel

private lemma join_1 : ∀ k : Fin (10-1), 0 < 1 → 0 < k.val →
    ∀ x ∈ rows 1, ∀ y ∈ rows k.val, ∃ z ∈ rows (1+k.val), z.Fits (x.join y) := by decide +kernel
private lemma join_2 : ∀ k : Fin (10-2), 0 < 2 → 0 < k.val →
    ∀ x ∈ rows 2, ∀ y ∈ rows k.val, ∃ z ∈ rows (2+k.val), z.Fits (x.join y) := by decide +kernel
private lemma join_3 : ∀ k : Fin (10-3), 0 < 3 → 0 < k.val →
    ∀ x ∈ rows 3, ∀ y ∈ rows k.val, ∃ z ∈ rows (3+k.val), z.Fits (x.join y) := by decide +kernel
private lemma join_4 : ∀ k : Fin (10-4), 0 < 4 → 0 < k.val →
    ∀ x ∈ rows 4, ∀ y ∈ rows k.val, ∃ z ∈ rows (4+k.val), z.Fits (x.join y) := by decide +kernel
private lemma join_5 : ∀ k : Fin (10-5), 0 < 5 → 0 < k.val →
    ∀ x ∈ rows 5, ∀ y ∈ rows k.val, ∃ z ∈ rows (5+k.val), z.Fits (x.join y) := by decide +kernel
private lemma join_6 : ∀ k : Fin (10-6), 0 < 6 → 0 < k.val →
    ∀ x ∈ rows 6, ∀ y ∈ rows k.val, ∃ z ∈ rows (6+k.val), z.Fits (x.join y) := by decide +kernel
private lemma join_7 : ∀ k : Fin (10-7), 0 < 7 → 0 < k.val →
    ∀ x ∈ rows 7, ∀ y ∈ rows k.val, ∃ z ∈ rows (7+k.val), z.Fits (x.join y) := by decide +kernel
private lemma join_8 : ∀ k : Fin (10-8), 0 < 8 → 0 < k.val →
    ∀ x ∈ rows 8, ∀ y ∈ rows k.val, ∃ z ∈ rows (8+k.val), z.Fits (x.join y) := by decide +kernel
lemma join_table (h : ℕ) (hp : 0 < h) (hl : h < 9) : ∀ k : Fin (10-h), 0 < h → 0 < k.val →
    ∀ x ∈ rows h, ∀ y ∈ rows k.val, ∃ z ∈ rows (h+k.val), z.Fits (x.join y) := by
  match h with
  | 0 => omega
  | 1 => exact join_1
  | 2 => exact join_2
  | 3 => exact join_3
  | 4 => exact join_4
  | 5 => exact join_5
  | 6 => exact join_6
  | 7 => exact join_7
  | 8 => exact join_8
  | _+9 => omega

def Certified (h : ℕ) (P N : ℕ → ℕ) : Prop :=
  ∃ x ∈ rows h, x.p ≤ P 1 ∧ x.n ≤ N 1 ∧ x.u ≤ P 2 ∧ x.v ≤ N 2 ∧ x.z ≤ P 3 + N 3

lemma cert_wrap {h : ℕ} {P N U V : ℕ → ℕ} (hl : h < 9) (s : Certified h P N)
    (p : N 1 + 1 ≤ U 1) (q : P 1 ≤ V 1)
    (r : N 2 + P 1 ≤ U 2) (w : P 2 ≤ V 2)
    (l : N 3 + P 2 ≤ U 3) (j : P 3 ≤ V 3) :
    Certified (h+1) U V := by
  obtain ⟨x,hx,xp,xn,xu,xv,xz⟩ := s
  obtain ⟨y,hy,yp,yn,yu,yv,yz⟩ := cap_table ⟨h,hl⟩ x hx
  dsimp only [Row.cap] at yp yn yu yv yz
  exact ⟨y,hy,by omega,by omega,by omega,by omega,by omega⟩

lemma cert_cat {h k : ℕ} {P N Q M U V : ℕ → ℕ}
    (hp : 0 < h) (hk : 0 < k) (hl : h+k ≤ 9)
    (s : Certified h P N) (t : Certified k Q M)
    (p : P 1 + Q 1 ≤ U 1) (q : N 1 + M 1 ≤ V 1)
    (r : P 2 + Q 2 + P 1*Q 1 ≤ U 2) (w : N 2 + M 2 + N 1*M 1 ≤ V 2)
    (l : P 3 + Q 3 + (P 2*Q 1 + P 1*Q 2) ≤ U 3)
    (j : N 3 + M 3 + (N 2*M 1 + N 1*M 2) ≤ V 3) : Certified (h+k) U V := by
  obtain ⟨x,hx,xp,xn,xu,xv,xz⟩ := s
  obtain ⟨y,hy,yp,yn,yu,yv,yz⟩ := t
  obtain ⟨z,hz,zp,zn,zu,zv,zz⟩ := join_table h hp (by omega) ⟨k,by omega⟩ hp hk x hx y hy
  dsimp only [Row.join] at zp zn zu zv zz
  have a := Nat.mul_le_mul xp yp
  have b := Nat.mul_le_mul xn yn
  have c := Nat.mul_le_mul xu yp
  have d := Nat.mul_le_mul xp yu
  have e := Nat.mul_le_mul xv yn
  have f := Nat.mul_le_mul xn yv
  exact ⟨z,hz,by omega,by omega,by omega,by omega,by omega⟩

variable {m : ℕ} {I O J K : Finset (Fin m)} {p : Bool}

def Solved (I O : Finset (Fin m)) (p : Bool) : Prop :=
  ∃ f : Fin m → Fin m, I.image f = O ∧ (∀ i ∈ I, i.val%2 ≠ (f i).val%2) ∧
    Certified I.card (C I f p) (C I f (!p))

lemma done_cat (d : Disjoint I O) (c : I.card = O.card)
    (h : Before (I ∪ O) (J ∪ K)) (hp : 0 < I.card) (hq : 0 < J.card)
    (hl : I.card+J.card ≤ 9)
    (a : Solved I O p) (b : Solved J K p) : Solved (I ∪ J) (O ∪ K) p := by
  obtain ⟨f,e,gf,s⟩ := a
  obtain ⟨g,u,gg,t⟩ := b
  have dij := (h.mono (show I ⊆ I ∪ O from subset_union_left)
    (show J ⊆ J ∪ K from subset_union_left)).dis
  let w i := if i ∈ I then f i else g i
  have wi (i) (hi : i ∈ I) : w i = f i := if_pos hi
  have wj (i) (hi : i ∈ J) : w i = g i := if_neg (disjoint_left.mp dij.symm hi)
  have ew : I.image w = O := (image_congr wi).trans e
  have uw : J.image w = K := (image_congr wj).trans u
  refine ⟨w,by rw [image_union,ew,uw],?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [wi i hi]; exact gf i hi
    · rw [wj i hi]; exact gg i hi
  · rw [card_union_of_disjoint dij]
    have cmp (p : Bool) (n : ℕ) := C_cat ew uw d c h p n
    simp_rw [C_restrict f w wi,C_restrict g w wj] at cmp
    apply cert_cat hp hq hl s t
    · have := cmp p 1; simp [sum_range_succ] at this; omega
    · have := cmp (!p) 1; simp [sum_range_succ] at this; omega
    · have := cmp p 2; simp [sum_range_succ] at this; omega
    · have := cmp (!p) 2; simp [sum_range_succ] at this; omega
    · have := cmp p 3; simp [sum_range_succ] at this; omega
    · have := cmp (!p) 3; simp [sum_range_succ] at this; omega

lemma done_wrap {a b : Fin m} (hl : I.card < 9) (d : Disjoint I O) (c : I.card = O.card)
    (ha : a ∉ I) (h : Outer a b (I ∪ O) ∨ Outer b a (I ∪ O))
    (al : Aligned (insert a (insert b (I ∪ O))) p)
    (s : Solved I O (!p)) : Solved (insert a I) (insert b O) p := by
  obtain ⟨f,e,gf,score⟩ := s
  have ev : (I ∪ O).card%2 = 0 := by rw [card_union_of_disjoint d,c];omega
  obtain ⟨ab,_,fit⟩ := fit_any h ev al
  let w i := if i = a then b else f i
  have wa : w a = b := if_pos rfl
  have wi i (hi : i ∈ I) : w i = f i := if_neg (fun e : i = a => ha (e ▸ hi))
  have ew : I.image w = O := (image_congr wi).trans e
  refine ⟨w,by rw [image_insert,wa,ew],?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [wa];exact ab
    · rw [wi i hi];exact gf i hi
  · have use (T) (ht : T ⊆ I) (at' : Aligned (T ∪ T.image w) (!p)) :
        Aligned (insert a (insert (w a) (T ∪ T.image w))) p := by
      rw [wa]
      exact fit _ (inside ew ht) (even_ports ew d c ht) at'
    have cmp (n) := C_wrap ha use n
    rw [Bool.not_not] at score
    simp_rw [← C_restrict f w wi] at score
    rw [card_insert_of_notMem ha]
    apply cert_wrap hl score
    · simpa using (cmp 0).1
    · exact (cmp 0).2
    · exact (cmp 1).1
    · exact (cmp 1).2
    · exact (cmp 2).1
    · exact (cmp 2).2

/-- Split at a proper balanced prefix, or pair the two extremes if
there is no such prefix. The two recursive calls use disjoint intervals. -/
lemma constructSharp (I O : Finset (Fin m)) (c : I.card = O.card) (d : Disjoint I O)
    (hl : I.card ≤ 9) (p : Bool) (al : Aligned (I ∪ O) p) : Solved I O p := by
  classical
  induction I using Finset.strongInductionOn generalizing O p with
  | _ I ih =>
    by_cases pos : 0 < I.card
    · by_cases split : HasCut I O
      · obtain ⟨n,hc,hu,hv⟩ := split
        let A := left I n
        let B := left O n
        let J := I \ A
        let K := O \ B
        have sa : A ⊆ I := filter_subset _ _
        have sb : B ⊆ O := filter_subset _ _
        have sj : J ⊆ I := sdiff_subset
        have sk : K ⊆ O := sdiff_subset
        have a : A ∪ J = I := union_sdiff_of_subset sa
        have b : B ∪ K = O := union_sdiff_of_subset sb
        have cj : J.card = I.card - A.card := card_sdiff_of_subset sa
        have ck : K.card = O.card - B.card := card_sdiff_of_subset sb
        change A.card = B.card at hc
        change 0 < A.card at hu
        change A.card < I.card at hv
        have h : Before (A ∪ B) (J ∪ K) := by
          intro x hx y hy
          have xl : x.val < n := by
            rcases mem_union.mp hx with hx|hx <;> exact (mem_filter.mp hx).2
          have yl : ¬y.val < n := by
            intro l
            rcases mem_union.mp hy with hy|hy
            · obtain ⟨u,v⟩ := mem_sdiff.mp hy
              exact v (mem_filter.mpr ⟨u,l⟩)
            · obtain ⟨u,v⟩ := mem_sdiff.mp hy
              exact v (mem_filter.mpr ⟨u,l⟩)
          omega
        have ev : (A ∪ B).card%2 = 0 := by rw [card_union_of_disjoint (d.mono sa sb),hc]; omega
        have al' : Aligned ((A ∪ B) ∪ (J ∪ K)) p := by
          rw [union_union_union_comm,a,b]
          exact al
        obtain ⟨l,r⟩ := (aligned_cat h ev).mp al'
        have L := ih A ⟨sa, by
          intro contra
          have := card_le_card contra
          omega⟩ B hc (d.mono sa sb) (by omega) p l
        have R := ih J ⟨sj, by
          intro contra
          have := card_le_card contra
          omega⟩ K (by omega) (d.mono sj sk) (by omega) p r
        have comb := done_cat (d.mono sa sb) hc h hu (by omega) (by omega) L R
        rwa [a,b] at comb
      · obtain ⟨a,ha,b,hb,h⟩ := peel c d pos split
        have ce : (I.erase a).card = (O.erase b).card := by
          rw [card_erase_of_mem ha,card_erase_of_mem hb,c]
        have de := d.mono (erase_subset a I) (erase_subset b O)
        have ev : (I.erase a ∪ O.erase b).card%2 = 0 := by
          rw [card_union_of_disjoint de,ce];omega
        have al' : Aligned (insert a (insert b (I.erase a ∪ O.erase b))) p := by
          rw [← union_insert,← insert_union,insert_erase ha,insert_erase hb]
          exact al
        have inner := (fit_any h ev al').2.1
        have L := ih (I.erase a) (erase_ssubset ha) (O.erase b) ce de
          (by rw [card_erase_of_mem ha];omega) (!p) inner
        have comb := done_wrap (by rw [card_erase_of_mem ha];omega) de ce (notMem_erase a I) h al' L
        rwa [insert_erase ha,insert_erase hb] at comb
    · have hi : I = ∅ := card_eq_zero.mp (by omega)
      have ho : O = ∅ := card_eq_zero.mp (by omega)
      subst I O
      refine ⟨id,by simp,by simp,?_⟩
      exact ⟨⟨0,0,0,0,0⟩,by simp [rows],by simp⟩

end Sharp

/-- Sharp alternating-core bounds through nine strands, with the empty
and small cases included. -/
theorem sharpBound {m : ℕ} (I O : Finset (Fin m)) (c : I.card = O.card)
    (d : Disjoint I O) (hi : I.card ≤ 9) (p : Bool) (h : Tight.Aligned (I ∪ O) p) :
    ∃ f : Fin m → Fin m, I.image f = O ∧ (∀ j ∈ I, j.val % 2 ≠ (f j).val % 2) ∧
      I.card^2/4 ≤ bonus 2 I f ∧ Sharp.target I.card ≤ bonus 3 I f := by
  obtain ⟨f,e,gf,x,hx,_,_,xu,xv,xz⟩ := Sharp.constructSharp I O c d hi p h
  obtain ⟨b2,b3⟩ := Sharp.mins ⟨I.card,by omega⟩ x hx
  exact ⟨f,e,gf,b2.trans ((Nat.add_le_add xu xv).trans (Tight.bonus_lower I f p 2 le_rfl gf)),
    b3.trans (xz.trans (Tight.bonus_lower I f p 3 (by decide) gf))⟩

end PortFlow

/- Delete consecutive pairs in an aligned word. When a pair covers a hole
we lose at most one endpoint. Once no holes remain, delete only pairs
of the majority direction until counts agree. -/

namespace PortFlow
open Finset Tight
namespace Extract
variable {m : ℕ} {X I O : Finset (Fin m)} {a b : Fin m} {p : Bool}

def Beside (X : Finset (Fin m)) (a b : Fin m) : Prop :=
  a ≠ b ∧ ∀ i ∈ X, i ≠ a → i ≠ b → (a < i ↔ b < i)

lemma right (h : (X.filter (a < ·)).Nonempty) :
    ∃ b ∈ X, a < b ∧ Beside X a b ∧ ∀ j ∈ X, a < j → b ≤ j := by
  let S := X.filter (a < ·)
  let b := S.min' h
  obtain ⟨hb,hlt⟩ := mem_filter.mp (show b ∈ S from S.min'_mem h)
  have lo (j) (hj : j ∈ X) (l : a < j) : b ≤ j := S.min'_le j (mem_filter.mpr ⟨hj,l⟩)
  refine ⟨b,hb,hlt,⟨hlt.ne,?_⟩,lo⟩
  exact fun i hi _ ib => ⟨fun l => lt_of_le_of_ne (lo i hi l) ib.symm,lt_trans hlt⟩

lemma beside (ha : a ∈ X) (ev : X.card % 2 = 0) :
    ∃ b ∈ X, Beside X a b := by
  by_cases h : (X.filter (a < ·)).Nonempty
  · obtain ⟨b,hb,_,ab,_⟩ := right h
    exact ⟨b,hb,ab⟩
  have hp := card_pos.mpr (show X.Nonempty from ⟨a,ha⟩)
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1 < X.card by omega) a
  have l : j < a := lt_of_le_of_ne (le_of_not_gt fun v => h ⟨j,mem_filter.mpr ⟨hj,v⟩⟩) ne
  let S := X.filter (· < a)
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨hj,l⟩⟩
  let b := S.max' hs
  obtain ⟨hb,bl⟩ := mem_filter.mp (show b ∈ S from S.max'_mem hs)
  refine ⟨b,hb,bl.ne',fun i hi ia _ => ⟨lt_trans bl,?_⟩⟩
  intro bi
  exact lt_of_not_ge fun e => bi.not_ge (S.le_max' i (mem_filter.mpr ⟨hi,lt_of_le_of_ne e ia⟩))

lemma aligned_erase (ha : a ∈ X) (hb : b ∈ X) (ab : Beside X a b)
    (al : Aligned X p) : Aligned ((X.erase a).erase b) p := by
  intro i hi
  obtain ⟨ib,h⟩ := mem_erase.mp hi
  obtain ⟨ia,u⟩ := mem_erase.mp h
  rw [al i u,filter_erase,filter_erase]
  let S := X.filter (· < i)
  by_cases l : a < i
  · have r := (ab.2 i u ia ib).mp l
    have sa : a ∈ S := mem_filter.mpr ⟨ha,l⟩
    have sb : b ∈ S.erase a := mem_erase.mpr ⟨ab.1.symm,mem_filter.mpr ⟨hb,r⟩⟩
    have pos := card_pos.mpr (show (S.erase a).Nonempty from ⟨b,sb⟩)
    rw [card_erase_of_mem sb,card_erase_of_mem sa]
    rw [card_erase_of_mem sa] at pos
    dsimp [S] at pos ⊢
    omega
  · have sa : a ∉ S := fun e => l (mem_filter.mp e).2
    have sb : b ∉ S := fun e => l ((ab.2 i u ia ib).mpr (mem_filter.mp e).2)
    rw [erase_eq_of_notMem sa,erase_eq_of_notMem sb]

/-- If the majority has no consecutive pair, its elements would have
distinct ranks among just the minority positions. -/
lemma majority (gap : O.card + 1 < I.card) :
    ∃ a ∈ I, ∃ b ∈ I, Beside (I ∪ O) a b := by
  by_contra bad
  let f := fun i => (O.filter (· < i)).card
  have inc (i) (hi : i ∈ I) (j) (hj : j ∈ I) (l : i < j) : f i < f j := by
    have hs : ((I ∪ O).filter (i < ·)).Nonempty :=
      ⟨j,mem_filter.mpr ⟨mem_union_left _ hj,l⟩⟩
    obtain ⟨b,hb,ib,ab,lo⟩ := right hs
    have n : b ∉ I := fun h => bad ⟨i,hi,b,h,ab⟩
    have ob := (mem_union.mp hb).resolve_left n
    have bj : b < j := lt_of_le_of_ne (lo j (mem_union_left _ hj) l) (fun e => n (e ▸ hj))
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, lt_trans (mem_filter.mp hk).2 l⟩
    · intro t
      exact ib.not_gt (mem_filter.mp (t (mem_filter.mpr ⟨ob,bj⟩))).2
  have sub : I.card ≤ (range (O.card + 1)).card := by
    apply card_le_card_of_injOn f
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
    · intro i hi j hj e
      rcases lt_trichotomy i j with h|h|h
      · exact ((inc i hi j hj h).ne e).elim
      · exact h
      · exact ((inc j hj i hi h).ne e.symm).elim
  rw [card_range] at sub
  omega

lemma core (X I O : Finset (Fin m)) (s : I ⊆ X) (t : O ⊆ X) (d : Disjoint I O)
    (ev : X.card % 2 = 0) (al : Aligned X p) :
    ∃ A ⊆ I, ∃ B ⊆ O, A.card = B.card ∧
      min I.card O.card + I.card + O.card ≤ A.card + X.card ∧ Aligned (A ∪ B) p := by
  induction X using Finset.strongInductionOn generalizing I O with
  | _ X ih =>
    have step (a b) (ha : a ∈ X) (hb : b ∈ X) (ab : Beside X a b)
        (J K : Finset (Fin m)) (sj : J ⊆ I) (sk : K ⊆ O)
        (ja : a ∉ J) (jb : b ∉ J) (ka : a ∉ K) (kb : b ∉ K)
        (keep : min I.card O.card + I.card + O.card ≤ min J.card K.card + J.card + K.card + 2) :
        ∃ A ⊆ I, ∃ B ⊆ O, A.card = B.card ∧
          min I.card O.card + I.card + O.card ≤ A.card + X.card ∧ Aligned (A ∪ B) p := by
      let Y := (X.erase a).erase b
      have yj : J ⊆ Y := fun i hi => mem_erase.mpr
        ⟨fun e => jb (e ▸ hi),mem_erase.mpr ⟨fun e => ja (e ▸ hi),s (sj hi)⟩⟩
      have yk : K ⊆ Y := fun i hi => mem_erase.mpr
        ⟨fun e => kb (e ▸ hi),mem_erase.mpr ⟨fun e => ka (e ▸ hi),t (sk hi)⟩⟩
      have yx : Y ⊂ X := ⟨fun i hi => (mem_erase.mp (mem_erase.mp hi).2).2,
        fun h => (mem_erase.mp (h hb)).1 rfl⟩
      have yb : b ∈ X.erase a := mem_erase.mpr ⟨ab.1.symm,hb⟩
      have cy : Y.card + 2 = X.card := by
        have pos := card_pos.mpr (show (X.erase a).Nonempty from ⟨b,yb⟩)
        rw [card_erase_of_mem ha] at pos
        unfold Y
        rw [card_erase_of_mem yb,card_erase_of_mem ha]
        omega
      obtain ⟨A,sa,B,sb,c,e,v⟩ := ih Y yx J K yj yk (d.mono sj sk) (by omega)
        (aligned_erase ha hb ab al)
      exact ⟨A,sa.trans sj,B,sb.trans sk,c,by omega,v⟩
    by_cases h : X ⊆ I ∪ O
    · have eq : I ∪ O = X := Subset.antisymm (union_subset s t) h
      have cx : X.card = I.card + O.card := by rw [← eq,card_union_of_disjoint d]
      rcases lt_trichotomy I.card O.card with l|l|l
      · obtain ⟨a,ha,b,hb,ab⟩ := majority (I := O) (O := I) (by omega)
        rw [union_comm,eq] at ab
        refine step a b (t ha) (t hb) ab I ((O.erase a).erase b) Subset.rfl
          ((erase_subset _ _).trans (erase_subset _ _)) (disjoint_right.mp d ha)
          (disjoint_right.mp d hb) (by simp) (by simp) ?_
        rw [card_erase_of_mem (show b ∈ O.erase a from mem_erase.mpr ⟨ab.1.symm,hb⟩),
          card_erase_of_mem ha]
        omega
      · exact ⟨I,Subset.rfl,O,Subset.rfl,l,by omega,by rw [eq]; exact al⟩
      · obtain ⟨a,ha,b,hb,ab⟩ := majority (I := I) (O := O) (by omega)
        rw [eq] at ab
        refine step a b (s ha) (s hb) ab ((I.erase a).erase b) O
          ((erase_subset _ _).trans (erase_subset _ _)) Subset.rfl (by simp) (by simp)
          (disjoint_left.mp d ha) (disjoint_left.mp d hb) ?_
        rw [card_erase_of_mem (show b ∈ I.erase a from mem_erase.mpr ⟨ab.1.symm,hb⟩),
          card_erase_of_mem ha]
        omega
    · obtain ⟨a,ha,na⟩ := not_subset.mp h
      obtain ⟨b,hb,ab⟩ := beside ha ev
      refine step a b ha hb ab (I.erase b) (O.erase b) (erase_subset _ _) (erase_subset _ _)
        (fun h => na (mem_union_left _ (mem_erase.mp h).2)) (notMem_erase _ _)
        (fun h => na (mem_union_right _ (mem_erase.mp h).2)) (notMem_erase _ _) ?_
      by_cases bi : b ∈ I
      · rw [card_erase_of_mem bi,erase_eq_of_notMem (disjoint_left.mp d bi)]
        omega
      · rw [erase_eq_of_notMem bi]
        by_cases bo : b ∈ O
        · rw [card_erase_of_mem bo];omega
        · rw [erase_eq_of_notMem bo];omega

end Extract

end PortFlow

namespace PortFlow
open Finset

variable {m : ℕ}

/-- Each parity class has room for exactly half of the positions in an
even cycle. Mapping a position to its quotient by two gives the bound. -/
lemma room (p t : ℕ) (hm : m = 2*t)
    (X : Finset (Fin m)) (hx : ∀ i ∈ X, i.val % 2 = p) :
    X.card ≤ t := by
  rw [← card_range t]
  refine card_le_card_of_injOn (fun i : Fin m => i.val / 2) ?_ ?_
  · intro i _
    exact mem_range.mpr (show i.val / 2 < t by omega)
  · intro i hi j hj h
    change i.val / 2 = j.val / 2 at h
    have := hx i hi
    have := hx j hj
    exact Fin.ext (by omega)

lemma capacity {I O : Finset (Fin m)} (u : ℕ) (hc : I.card = O.card)
    (hd : Disjoint I O) (hm : m = 2 * (I.card + u)) (f : Fin m → Fin m)
    (hf : I.image f = O)
    (best : ∀ x ∈ I, x.val % 2 = (f x).val % 2 →
      ∀ y ∈ I, y.val % 2 = (f y).val % 2 → x.val % 2 = y.val % 2) :
    I.card ≤ (goods I f).card + u := by
  by_cases good : ∀ x ∈ I, x.val % 2 ≠ (f x).val % 2
  · rw [goods, filter_eq_self.mpr good]
    omega
  push Not at good
  obtain ⟨x, hx, bad⟩ := good
  let p := x.val % 2
  let L := I.filter (fun i => i.val % 2 = p)
  let R := I.filter (fun i => (f i).val % 2 = p)
  have cover : L ∪ R = I := by
    ext i
    simp only [L, R, mem_union, mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hi
      by_cases h : i.val % 2 = (f i).val % 2
      · exact Or.inl ⟨hi, (best x hx bad i hi h).symm⟩
      · by_cases h₁ : i.val % 2 = p
        · exact Or.inl ⟨hi, h₁⟩
        · exact Or.inr ⟨hi, by unfold p at *; omega⟩
  have bads : L ∩ R = I.filter (fun i => i.val % 2 = (f i).val % 2) := by
    ext i
    simp only [L, R, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hi, hl⟩, _, hr⟩
      exact ⟨hi, hl.trans hr.symm⟩
    · rintro ⟨hi, h⟩
      have e := (best x hx bad i hi h).symm
      exact ⟨⟨hi,e⟩,hi,h.symm.trans e⟩
  have dis : Disjoint L (R.image f) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    have mem : i ∈ I.image f := image_subset_image (filter_subset _ I) hj
    rw [hf] at mem
    exact disjoint_left.mp hd (mem_filter.mp hi).1 mem
  have inj : Set.InjOn f ↑I := card_image_iff.mp (hf ▸ hc.symm)
  have ir : Set.InjOn f ↑R := inj.mono (fun i hi => (mem_filter.mp hi).1)
  have cap := room p _ hm (L ∪ R.image f) (by
    intro i hi
    rcases mem_union.mp hi with hl | hr
    · exact (mem_filter.mp hl).2
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp hj).2)
  rw [card_union_of_disjoint dis, card_image_of_injOn ir] at cap
  have total := card_union_add_card_inter L R
  rw [cover,bads] at total
  have count : (I.filter (fun i => i.val%2 = (f i).val%2)).card + (goods I f).card = I.card :=
    card_filter_add_card_filter_not (s := I) (fun i => i.val%2 = (f i).val%2)
  omega

section
variable {I O : Finset (Fin m)}
/-- The two port sets can be paired even if there are no ports. -/
private lemma startLeftover (hc : I.card = O.card) :
    ∃ f : Fin m → Fin m, I.image f = O := by
  let e := Finset.equivOfCardEq hc
  let f (i : Fin m) := if h : i ∈ I then (e ⟨i,h⟩).val else i
  refine ⟨f, ?_⟩
  ext j
  rw [mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa only [f, dif_pos hi] using (e ⟨i,hi⟩).property
  · intro hj
    obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    refine ⟨i.val, i.property, ?_⟩
    simp only [f, dif_pos i.property]
    exact congrArg Subtype.val hi

/-- If two bad strands have opposite parities, exchanging their outputs
turns both good and preserves every already good strand. -/
lemma leftover (hc : I.card = O.card) :
    ∃ f : Fin m → Fin m, I.image f = O ∧
      ∀ x ∈ I, x.val % 2 = (f x).val % 2 →
      ∀ y ∈ I, y.val % 2 = (f y).val % 2 → x.val % 2 = y.val % 2 := by
  let F := univ.filter (fun f : Fin m → Fin m => I.image f = O)
  obtain ⟨f₀, hf₀⟩ := startLeftover hc
  obtain ⟨f,hf,best⟩ := exists_max_image F (fun f => (goods I f).card)
    ⟨f₀, mem_filter.mpr ⟨mem_univ _, hf₀⟩⟩
  refine ⟨f, (mem_filter.mp hf).2, ?_⟩
  intro x hx badx y hy bady
  by_contra ne
  let σ := Equiv.swap x y
  have im : I.image σ = I := by
    have sub : I.image σ ⊆ I := by
      rw [image_subset_iff]
      intro z hz
      rw [show σ z = _ from Equiv.swap_apply_def x y z]
      split_ifs <;> assumption
    exact eq_of_subset_of_card_le sub (card_image_of_injective I σ.injective).ge
  have hs : f ∘ σ ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← image_image, im, (mem_filter.mp hf).2]
  have sub : goods I f ⊆ goods I (f ∘ σ) := by
    intro z hz
    obtain ⟨hz, good⟩ := mem_filter.mp hz
    have zx : z ≠ x := by rintro rfl; exact good badx
    have zy : z ≠ y := by rintro rfl; exact good bady
    refine mem_filter.mpr ⟨hz, ?_⟩
    simpa only [Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne zx zy] using good
  have strict : goods I f ⊂ goods I (f ∘ σ) := by
    refine (ssubset_iff_of_subset sub).mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, ?_⟩
    · simpa only [Function.comp_apply, σ, Equiv.swap_apply_left, ← bady] using ne
    · exact fun e => (mem_filter.mp e).2 badx
  exact (not_lt_of_ge (best _ hs)) (card_lt_card strict)

end

lemma bonus_mono {A I : Finset (Fin m)} {a f : Fin m → Fin m}
    (ha : A ⊆ I) (he : ∀ x ∈ A, f x = a x) (k : ℕ) :
    bonus k A a ≤ bonus k I f := by
  apply card_le_card
  intro T ht
  obtain ⟨hT,hp⟩ := mem_filter.mp ht
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp hT
  have him : T.image f = T.image a := image_congr fun j hj => he j (ts hj)
  have hg : goods T f = goods T a := by
    apply filter_congr
    intro j hj
    rw [he j (ts hj)]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans ts ha,ct⟩,?_⟩
  unfold profit at *
  rwa [hg,him]

lemma extend_core {I O A B : Finset (Fin m)} {a : Fin m → Fin m}
    (c : I.card = O.card) (ab : A.card = B.card) (ha : A ⊆ I) (hb : B ⊆ O)
    (h : A.image a = B) (good : ∀ j ∈ A, j.val % 2 ≠ (a j).val % 2) :
    ∃ f : Fin m → Fin m, I.image f = O ∧
      (∀ j ∈ A, f j = a j) ∧
      (∀ x ∈ I, x.val % 2 = (f x).val % 2 →
        ∀ y ∈ I, y.val % 2 = (f y).val % 2 → x.val % 2 = y.val % 2) := by
  have ce : (I \ A).card = (O \ B).card := by
    rw [card_sdiff_of_subset ha,card_sdiff_of_subset hb,c,ab]
  obtain ⟨b,be,best⟩ := leftover ce
  let f := fun x => if x ∈ A then a x else b x
  have eq (j) (hj : j ∈ A) : f j = a j := if_pos hj
  have out (j) (hj : j ∈ I) (hn : j.val % 2 = (f j).val % 2) :
      j ∈ I \ A ∧ j.val % 2 = (b j).val % 2 := by
    have hn' : j ∉ A := fun h => good j h (hn.trans (congrArg (fun x : Fin m => x.val%2) (eq j h)))
    exact ⟨mem_sdiff.mpr ⟨hj,hn'⟩,by simpa only [f,if_neg hn'] using hn⟩
  refine ⟨f,?_,eq,?_⟩
  · have la : A.image f = B := (image_congr eq).trans h
    have lb : (I \ A).image f = O \ B :=
      (image_congr fun j hj => show f j = b j from if_neg (mem_sdiff.mp hj).2).trans be
    conv_lhs => rw [← sdiff_union_of_subset ha]
    rw [image_union,lb,la,sdiff_union_of_subset hb]
  · intro x hx bx y hy by'
    exact best x (out x hx bx).1 (out x hx bx).2 y (out y hy by').1 (out y hy by').2

def need3 (k : ℕ) : ℕ :=
  match k with
  | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 8 | 7 => 14 | 8 => 20 | 9 => 30 | _ => 0

def need2 (k : ℕ) := k^2/4

end PortFlow

namespace PortFlow
open Finset

lemma pair9 {m : ℕ} (I O : Finset (Fin m)) (hc : I.card = O.card)
    (hd : Disjoint I O) (cap : I.card ≤ 9) (u : ℕ) (hu : m = 2*(I.card+u))
    (small : I.card < 6 ∨ 3 < u ∨ u = 0) :
    ∃ f, I.image f = O ∧ Enough I u f := by
  by_cases z : u = 0
  · subst u
    have full : I ∪ O = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint hd,Fintype.card_fin]
      omega
    obtain ⟨f,e,g,b2,b3⟩ := sharpBound I O hc hd cap false (by rw [full];exact Tight.aligned_full)
    have table : ∀ t : Fin 10, 56*t.val ≤ 5*pay t.val +
        10*((9-t.val)*(t.val^2/4) + Sharp.target t.val) := by decide +kernel
    have l := table ⟨I.card,by omega⟩
    have c := Nat.mul_le_mul_left (9-I.card) b2
    refine ⟨f,e,?_⟩
    unfold Enough
    rw [show goods I f = I from filter_eq_self.mpr g]
    dsimp only at l
    omega
  obtain ⟨f,fo,best⟩ := leftover hc
  have low := capacity u hc hd hu f fo best
  let g := (goods I f).card
  have le : g ≤ I.card := card_le_card (filter_subset _ _)
  have table : ∀ t q : Fin 10, q.val ≤ t.val →
      (t.val < 6 → 56*t.val ≤ 84*max 1 (t.val-q.val) + 5*pay q.val) ∧
      56*t.val ≤ 84*max 4 (t.val-q.val) + 5*pay q.val := by decide +kernel
  obtain ⟨a,b⟩ := table ⟨I.card,by omega⟩ ⟨g,by omega⟩ le
  dsimp only [g] at a b
  refine ⟨f,fo,?_⟩
  unfold Enough
  by_cases h : I.card < 6
  · specialize a h;omega
  · omega

theorem route9 (hl : Loose9) : Deal 9 := by
  intro m hm _ V _ A ha I O h hi hs hc hd
  have cap := card_le_card hs
  rw [card_image_of_injective _ hi,ha] at cap
  have space := card_le_univ (I ∪ O)
  rw [card_union_of_disjoint hd,← hc,Fintype.card_fin] at space
  let u := m/2 - I.card
  have hu : m = 2*(I.card + u) := by
    rw [Nat.even_iff] at hm
    dsimp [u];omega
  suffices ∃ f, I.image f = O ∧ Enough I u f by
    obtain ⟨f,fo,hf⟩ := this
    exact ⟨f,fo,cost9 A ha I h hi hs f (by rw [fo];exact hd)
      (card_image_iff.mp (by rw [fo,hc])) u hu hf⟩
  by_cases loose : 6 ≤ I.card ∧ 1 ≤ u ∧ u ≤ 3
  · exact hl I O u hc hd hu loose.1 cap loose.2.1 loose.2.2
  exact pair9 I O hc hd cap u hu (by omega)

theorem nineRoutes (hl : Loose9) : CycleRule 9 := by
  apply ofWords
  intro m hz lo
  rcases Nat.even_or_odd m with he | ho
  · exact evenRule (route9 hl) he lo
  · exact oddRule9 m ho

end PortFlow

open Finset
namespace PortFlow

def rare (t u g h : ℕ) :=
  ((t = 8 ∧ u = 2 ∧ h = 4 ∧ (g = 6 ∨ g = 7)) ∨
   (t = 9 ∧ u = 2 ∧ (g = 7 ∧ 5 ≤ h ∧ h ≤ 6 ∨ g = 8 ∧ h = 5)) ∨
   (t = 9 ∧ u = 3 ∧ 3 ≤ h ∧ (g = 6 ∧ h ≤ 5 ∨ g = 7 ∧ h ≤ 4)))

instance rareDec (t u g h : ℕ) : Decidable (rare t u g h) := by unfold rare; infer_instance

lemma core_table (t u g h : ℕ) (tl : 6 ≤ t) (tu : t ≤ 9)
    (ul : 1 ≤ u) (uu : u ≤ 3) (gg : g ≤ t) (gd : t ≤ g + u)
    (ht : h ≤ g) (hd : t ≤ h + 2*u) :
    rare t u g h ∨ 56*t ≤ 84*u + 5*pay g + 10*((9-t)*need2 h + need3 h) := by
  have table : ∀ i : Fin 4, ∀ j : Fin 3, ∀ k : Fin 4, ∀ z : Fin 7,
      let t := i.val + 6
      let u := j.val + 1
      let g := t - k.val
      let h := t - z.val
      k.val ≤ u → z.val ≤ 2*u → h ≤ g →
      rare t u g h ∨ 56*t ≤ 84*u + 5*pay g + 10*((9-t)*need2 h + need3 h) := by
    decide +kernel
  have hh := table ⟨t-6,by omega⟩ ⟨u-1,by omega⟩ ⟨t-g,by omega⟩ ⟨t-h,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel tl,Nat.sub_add_cancel ul,Nat.sub_sub_self gg,
    Nat.sub_sub_self (ht.trans gg)] at hh
  exact hh (by omega) (by omega) ht

def Strong9 : Prop :=
  ∀ {m : ℕ} (A B : Finset (Fin m)), A.card = B.card → Disjoint A B → A.card ≤ 9 →
    ∀ p : Bool, Tight.Aligned (A ∪ B) p →
    ∃ a : Fin m → Fin m, A.image a = B ∧ (∀ j ∈ A, j.val%2 ≠ (a j).val%2) ∧
      need2 A.card ≤ bonus 2 A a ∧ need3 A.card ≤ bonus 3 A a

end PortFlow

/- Rank parity test for triples with two good strands and one bad strand.
The two minority ports have equal phase exactly when their open interval
contains an odd number of majority ports. -/
namespace PortFlow
open Finset

namespace Swap
variable {m : ℕ}

def rank (U : Finset (Fin m)) (z : Fin m) := (U.filter (· < z)).card

lemma rank_le (U : Finset (Fin m)) (z : Fin m) : rank U z ≤ z.val := by
  have h : (U.filter (· < z)).image Fin.val ⊆ range z.val := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_filter.mp hj).2
  have c := card_le_card h
  rwa [card_image_of_injective _ Fin.val_injective,card_range] at c

/-- In a sorted word, ranks 0,2,4,... account for exactly half the
positions, rounded up. -/
lemma rank_even (U : Finset (Fin m)) :
    (U.filter (fun i => rank U i % 2 = 0)).card = (U.card + 1) / 2 := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert x U hx ih =>
    have nx : x ∉ U := fun h => lt_irrefl x (hx x h)
    have high : rank (insert x U) x = U.card := by
      rw [rank, filter_insert, if_neg (lt_irrefl _), filter_eq_self.mpr hx]
    have low : U.filter (fun i => rank (insert x U) i % 2 = 0) =
        U.filter (fun i => rank U i % 2 = 0) := by
      apply filter_congr
      intro i hi
      rw [rank, filter_insert, if_neg (hx i hi).not_gt]
      rfl
    rw [filter_insert, high, low, card_insert_of_notMem nx]
    split
    · rw [card_insert_of_notMem (fun h => nx (mem_filter.mp h).1)]
      omega
    · omega

/-- Count the minority phase with respect to either choice of reference bit. -/
lemma bill_by (U : Finset (Fin m)) (a : Fin m) :
    bill U = min (U.filter (fun i => phase U i = a.val%2)).card
      (U.card - (U.filter (fun i => phase U i = a.val%2)).card) := by
  have h := card_filter_add_card_filter_not (s := U) (fun i => phase U i = 0)
  unfold bill
  by_cases p : a.val % 2 = 0
  · rw [p,← h,Nat.add_sub_cancel_left]
  · have eq : U.filter (fun i => phase U i = a.val%2) =
        U.filter (fun i => phase U i ≠ 0) := by
      apply filter_congr
      intro i _
      unfold phase
      omega
    rw [eq,← h,Nat.add_sub_cancel_right,min_comm]

variable {S : Finset (Fin m)} {x y : Fin m}

lemma rank_diff (hxy : x < y) (nx : x ∉ S) :
    rank (insert x (insert y S)) y =
      rank (insert x (insert y S)) x + 1 +
      (S.filter (fun z => x < z ∧ z < y)).card := by
  have split : S.filter (· < y) =
      S.filter (· < x) ∪ S.filter (fun z => x < z ∧ z < y) := by
    ext z
    by_cases hz : z ∈ S
    · have zx : z ≠ x := fun e => nx (e ▸ hz)
      simp only [mem_union,mem_filter,hz,true_and]
      omega
    · simp [hz]
  have ds : Disjoint (S.filter (· < x)) (S.filter (fun z => x < z ∧ z < y)) :=
    disjoint_left.mpr (fun {_} h g => (mem_filter.mp g).2.1.not_gt (mem_filter.mp h).2)
  unfold rank
  rw [filter_insert, if_pos hxy, filter_insert, if_neg (lt_irrefl y),
    card_insert_of_notMem (fun h => nx (mem_filter.mp h).1), split,
    card_union_of_disjoint ds, filter_insert, if_neg (lt_irrefl x), filter_insert,
    if_neg hxy.not_gt]
  omega

lemma count_marked (P : Fin m → Prop) [DecidablePred P]
    (nx : x ∉ S) (ny : y ∉ S) (hxy : x ≠ y) :
    ((insert x (insert y S)).filter P).card =
      (S.filter P).card + (if P x then 1 else 0) + (if P y then 1 else 0) := by
  have ny' : y ∉ S.filter P := fun h => ny (mem_filter.mp h).1
  have nx' : x ∉ S.filter P := fun h => nx (mem_filter.mp h).1
  have nxy : x ∉ insert y (S.filter P) := by simp [hxy,nx']
  rw [filter_insert,filter_insert]
  split_ifs <;> try simp only [card_insert_of_notMem nxy,card_insert_of_notMem nx',
    card_insert_of_notMem ny']
  all_goals omega

lemma bill_interval {n : ℕ} (size : S.card = 2*n)
    (hxy : x < y) (par : x.val%2 = y.val%2)
    (maj : ∀ z ∈ S, z.val%2 ≠ x.val%2) :
    bill (insert x (insert y S)) =
      if (S.filter (fun z => x < z ∧ z < y)).card % 2 = 1 then n-1 else n+1 := by
  let U := insert x (insert y S)
  have nx : x ∉ S := fun h => maj x h rfl
  have ny : y ∉ S := fun h => maj y h par.symm
  have sizeU : U.card = 2*n+2 := by
    unfold U
    rw [card_insert_of_notMem (by simp [hxy.ne,nx]),card_insert_of_notMem ny,size]
  have equal : S.filter (fun z => phase U z = x.val%2) =
      S.filter (fun z => rank U z % 2 ≠ 0) := by
    apply filter_congr
    intro z hz
    have a := rank_le U z
    have b := maj z hz
    change (z.val - rank U z)%2 = x.val%2 ↔ rank U z%2 ≠ 0
    omega
  have hx : phase U x = x.val%2 ↔ rank U x%2 = 0 := by
    have := rank_le U x
    change (x.val - rank U x)%2 = x.val%2 ↔ rank U x%2 = 0
    omega
  have hy : phase U y = x.val%2 ↔ rank U y%2 = 0 := by
    have := rank_le U y
    change (y.val - rank U y)%2 = x.val%2 ↔ rank U y%2 = 0
    omega
  have h₁ := rank_even U
  have h₂ := card_filter_add_card_filter_not (s := S) (fun i => rank U i % 2 = 0)
  have h₃ : rank U y = rank U x + 1 + (S.filter (fun z => x < z ∧ z < y)).card :=
      rank_diff hxy nx
  have h₄ := count_marked (fun z => phase U z = x.val%2) nx ny hxy.ne
  have h₅ := count_marked (fun z => rank U z%2 = 0) nx ny hxy.ne
  rw [equal, if_congr hx rfl rfl, if_congr hy rfl rfl] at h₄
  change bill U = _
  rw [bill_by U x]
  change (U.filter (fun i => phase U i = x.val%2)).card = _ at h₄
  change (U.filter (fun i => rank U i % 2 = 0)).card = _ at h₅
  rw [h₄]
  rw [h₅] at h₁
  by_cases px : rank U x % 2 = 0 <;> by_cases py : rank U y % 2 = 0 <;>
    simp only [px, py, if_true, if_false,ne_eq] at h₁ ⊢ <;> split <;> omega

/-- Strict linear interval, ignoring the order of its two endpoints. -/
def gap (i j k : Fin m) := (i < k ∧ k < j) ∨ (j < k ∧ k < i)

instance gapDec (i j k : Fin m) : Decidable (gap i j k) := by
  unfold gap
  infer_instance

lemma bill_gap {n : ℕ} (size : S.card = 2*n)
    (ne : x ≠ y) (par : x.val%2 = y.val%2)
    (maj : ∀ z ∈ S, z.val%2 ≠ x.val%2) :
    bill (insert x (insert y S)) =
      if (S.filter (gap x y)).card % 2 = 1 then n-1 else n+1 := by
  rcases lt_or_gt_of_ne ne with h|h
  · have g : S.filter (gap x y) = S.filter (fun z => x < z ∧ z < y) := by
      apply filter_congr
      intro z _
      unfold gap
      omega
    rw [g]
    exact bill_interval size h par maj
  · have g : S.filter (gap x y) = S.filter (fun z => y < z ∧ z < x) := by
      apply filter_congr
      intro z _
      unfold gap
      omega
    rw [g,insert_comm x y]
    exact bill_interval size h par.symm (fun z hz e => maj z hz (e.trans par.symm))

lemma bill_six_iff (size : S.card = 4)
    (ne : x ≠ y) (par : x.val%2 = y.val%2)
    (maj : ∀ z ∈ S, z.val%2 ≠ x.val%2) :
    bill (insert x (insert y S)) ≤ 1 ↔ Odd (S.filter (gap x y)).card := by
  rw [bill_gap (n:=2) size ne par maj,Nat.odd_iff]
  split <;> omega

lemma bill_four_iff (size : S.card = 2)
    (ne : x ≠ y) (par : x.val%2 = y.val%2)
    (maj : ∀ z ∈ S, z.val%2 ≠ x.val%2) :
    bill (insert x (insert y S)) = 0 ↔ Odd (S.filter (gap x y)).card := by
  rw [bill_gap (n:=1) size ne par maj,Nat.odd_iff]
  split <;> omega

variable {a b : Fin m}

/-- Moving the last majority port across exactly one of the two minority
ports flips the test. -/
lemma bill_flip (size : S.card = 3) (na : a ∉ S) (nb : b ∉ S)
    (ne : x ≠ y) (par : x.val%2 = y.val%2)
    (maj : ∀ z ∈ S, z.val%2 ≠ x.val%2)
    (pa : a.val%2 ≠ x.val%2) (pb : b.val%2 ≠ x.val%2)
    (split : gap a b x) (out : ¬gap a b y) :
    bill (insert x (insert y (insert a S))) ≤ 1 ↔
      ¬bill (insert x (insert y (insert b S))) ≤ 1 := by
  have cross : gap x y a ↔ ¬gap x y b := by
    unfold gap at split out ⊢
    omega
  have aux (w : Fin m) (nw : w ∉ S) (pw : w.val%2 ≠ x.val%2) :
      bill (insert x (insert y (insert w S))) ≤ 1 ↔
        Odd (((insert w S).filter (gap x y)).card) := by
    apply bill_six_iff (by rw [card_insert_of_notMem nw,size]) ne par
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact pw
    · exact maj _ h
  have fa : a ∉ S.filter (gap x y) := fun h => na (mem_filter.mp h).1
  have fb : b ∉ S.filter (gap x y) := fun h => nb (mem_filter.mp h).1
  rw [aux a na pa, aux b nb pb, filter_insert, filter_insert,Nat.odd_iff,Nat.odd_iff]
  by_cases ha : gap x y a
  · rw [if_pos ha, if_neg (cross.mp ha),card_insert_of_notMem fa]
    omega
  · rw [if_neg ha, if_pos (not_not.mp (mt cross.mpr ha)),card_insert_of_notMem fb]
    omega

/-- For two minority ports T, the three fixed majority ports F(T) consist of
the two good partners and the stationary end of one bad strand. Its fourth
majority port varies between a and b. -/
def Valid (V : Finset (Fin m)) (a b : Fin m)
    (F : Finset (Fin m) → Finset (Fin m)) :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
    x.val%2 = y.val%2 ∧ a.val%2 ≠ x.val%2 ∧ b.val%2 ≠ x.val%2 ∧
      (F {x,y}).card = 3 ∧ a ∉ F {x,y} ∧ b ∉ F {x,y} ∧
      (∀ z ∈ F {x,y}, z.val%2 ≠ x.val%2)

def wins (V : Finset (Fin m)) (F : Finset (Fin m) → Finset (Fin m)) (a : Fin m) :=
  (V.powersetCard 2).filter (fun T => bill (T ∪ insert a (F T)) ≤ 1)

variable {V : Finset (Fin m)} {F D : Finset (Fin m) → Finset (Fin m)}

/-- A variable endpoint with k minority ports between the alternatives
wins at least k(g−k) pair tests summed over the two choices. -/
lemma count_shared (ok : Valid V a b F) :
    (V.filter (gap a b)).card * (V.card - (V.filter (gap a b)).card) +
      2 * (wins V F a ∩ wins V F b).card ≤
      (wins V F a).card + (wins V F b).card := by
  let J := V.filter (gap a b)
  let R := V \ J
  have dis : Disjoint J R := disjoint_sdiff
  let A := wins V F a
  let B := wins V F b
  have mem (x y : Fin m) (hx : x ∈ J) (hy : y ∈ R) :
      ({x,y} : Finset (Fin m)) ∈ (A ∪ B) \ (A ∩ B) := by
    have hxy : x ≠ y := fun eq => disjoint_left.mp dis hx (eq.symm ▸ hy)
    obtain ⟨hv,hs⟩ := mem_filter.mp hx
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hy
    have ho : ¬gap a b y := fun z => hn (mem_filter.mpr ⟨hw,z⟩)
    obtain ⟨par,pa,pb,size,na,nb,maj⟩ := ok x hv y hw hxy
    have L := bill_flip size na nb hxy par maj pa pb hs ho
    have hp : ({x,y} : Finset (Fin m)) ∈ V.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hw⟩, by simp [hxy]⟩
    simp only [A,B,wins,mem_sdiff,mem_union,mem_inter,mem_filter,hp,true_and,insert_union,
      singleton_union]
    exact ⟨or_iff_not_imp_right.mpr L.mpr,fun h => L.mp h.1 h.2⟩
  have ineq : (J ×ˢ R).card ≤ ((A ∪ B) \ (A ∩ B)).card := by
    refine card_le_card_of_injOn (fun p => ({p.1,p.2} : Finset (Fin m))) ?_ ?_
    · intro p hp
      exact mem _ _ (mem_product.mp hp).1 (mem_product.mp hp).2
    · rintro ⟨x,y⟩ h ⟨z,w⟩ i eq
      obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨hz,hw⟩ := mem_product.mp i
      change ({x,y} : Finset (Fin m)) = {z,w} at eq
      have xmem : x ∈ ({z,w} : Finset (Fin m)) := eq ▸ (by simp : x ∈ ({x,y} : Finset (Fin m)))
      have ymem : y ∈ ({z,w} : Finset (Fin m)) := eq ▸ (by simp : y ∈ ({x,y} : Finset (Fin m)))
      rw [mem_insert,mem_singleton] at xmem ymem
      exact Prod.ext (xmem.resolve_right (fun e => disjoint_left.mp dis hx (e.symm ▸ hw)))
        (ymem.resolve_left (fun e => disjoint_left.mp dis hz (e ▸ hy)))
  have rc : R.card = V.card-J.card := card_sdiff_of_subset (filter_subset _ _)
  have inter : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  rw [card_product,rc,card_sdiff_of_subset inter] at ineq
  have ineq' := card_le_card inter
  have hs := card_union_add_card_inter A B
  change J.card * (V.card-J.card) + 2 * (A ∩ B).card ≤ A.card + B.card
  omega

lemma count (ok : Valid V a b F) :
    (V.filter (gap a b)).card * (V.card - (V.filter (gap a b)).card) ≤
      (wins V F a).card + (wins V F b).card := by
  have := count_shared ok
  omega

/-- With some wins common to both orders, retain all of those in addition
to the crossing bound. This applies also when the two endpoints occupy
adjacent slots and the other wins avoid the intervening minority port. -/
lemma swap_count_shared (ok : Valid V a b F) (ok' : Valid V a b D) :
    (V.filter (gap a b)).card * (V.card - (V.filter (gap a b)).card) +
      (wins V F a ∩ wins V F b).card + (wins V D a ∩ wins V D b).card ≤
      max ((wins V F a).card + (wins V D b).card)
        ((wins V F b).card + (wins V D a).card) := by
  have LA := count_shared ok
  have LB := count_shared ok'
  omega

/-- Two competing assignments of the two variable endpoints. One order
achieves at least the number of minority pairs split by the two endpoints. -/
lemma swap_count (ok : Valid V a b F) (ok' : Valid V a b D) :
    (V.filter (gap a b)).card * (V.card - (V.filter (gap a b)).card) ≤
      max ((wins V F a).card + (wins V D b).card)
        ((wins V F b).card + (wins V D a).card) := by
  have LA := count ok
  have LB := count ok'
  omega

/-- Convenient specialization when partners of good strands are given by a
map p, and c is the other, fixed port of a bad strand. -/
lemma valid_fixed (p : Fin m → Fin m) (c : Fin m)
    (inj : Set.InjOn p V)
    (par : ∀ i ∈ V, i.val%2 ≠ a.val%2)
    (parb : b.val%2 = a.val%2) (parc : c.val%2 = a.val%2)
    (pair : ∀ i ∈ V, (p i).val%2 = a.val%2)
    (na : a ∉ V.image p) (nb : b ∉ V.image p) (nc : c ∉ V.image p)
    (ac : a ≠ c) (bc : b ≠ c) :
    Valid V a b (fun T => insert c (T.image p)) := by
  intro x hx y hy ne
  have px := par _ hx
  have py := par _ hy
  have sub : ({x,y} : Finset (Fin m)) ⊆ V :=
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have sub' : ({x,y} : Finset (Fin m)).image p ⊆ V.image p := image_mono _ sub
  refine ⟨by omega,px.symm,by omega,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem (fun h => nc (sub' h)),
      card_image_of_injOn (inj.mono (fun i hi => sub hi))]
    simp [ne]
  · exact fun h => na (sub' ((mem_insert.mp h).resolve_left ac))
  · exact fun h => nb (sub' ((mem_insert.mp h).resolve_left bc))
  · intro z hz
    rcases mem_insert.mp hz with rfl|h
    · omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (pair i (sub hi)) ▸ px.symm

/-- The parity criterion is unaffected by moving between two slots when
the chosen pair is entirely on one side of the two moving endpoints. -/
lemma bill_same (size : S.card = 3) (na : a ∉ S) (nb : b ∉ S)
    (ne : x ≠ y) (par : x.val%2 = y.val%2)
    (maj : ∀ z ∈ S, z.val%2 ≠ x.val%2)
    (pa : a.val%2 ≠ x.val%2) (pb : b.val%2 ≠ x.val%2)
    (same : gap a b x ↔ gap a b y) :
    bill (insert x (insert y (insert a S))) =
      bill (insert x (insert y (insert b S))) := by
  have cross : gap x y a ↔ gap x y b := by
    unfold gap at same ⊢
    omega
  have source (w : Fin m) (nw : w ∉ S) (pw : w.val%2 ≠ x.val%2) :
      bill (insert x (insert y (insert w S))) =
        if ((insert w S).filter (gap x y)).card % 2 = 1 then 2-1 else 2+1 := by
    apply bill_gap (n:=2) (by rw [card_insert_of_notMem nw,size]) ne par
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact pw
    · exact maj _ h
  have fa : a ∉ S.filter (gap x y) := fun h => na (mem_filter.mp h).1
  have fb : b ∉ S.filter (gap x y) := fun h => nb (mem_filter.mp h).1
  rw [source a na pa,source b nb pb,filter_insert,filter_insert]
  by_cases ha : gap x y a
  · rw [if_pos ha,if_pos (cross.mp ha),card_insert_of_notMem fa,card_insert_of_notMem fb]
  · rw [if_neg ha,if_neg (mt cross.mpr ha)]

/-- Wins on any reduced set that cannot distinguish the moving endpoints
are simultaneously counted on both sides of the full swap. -/
lemma wins_reduced (ok : Valid V a b F) {W : Finset (Fin m)} (sub : W ⊆ V)
    (same : ∀ x ∈ W, ∀ y ∈ W, gap a b x ↔ gap a b y) :
    wins W F a ⊆ wins V F a ∩ wins V F b := by
  intro T hT
  obtain ⟨ht,hc⟩ := mem_filter.mp hT
  obtain ⟨s,c⟩ := mem_powersetCard.mp ht
  have t : T ∈ V.powersetCard 2 := mem_powersetCard.mpr ⟨s.trans sub,c⟩
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨t,hc⟩,mem_filter.mpr ⟨t,?_⟩⟩
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp c
  have hx : x ∈ W := s (by simp)
  have hy : y ∈ W := s (by simp)
  obtain ⟨par,pa,pb,size,na,nb,maj⟩ := ok x (sub hx) y (sub hy) ne
  rw [insert_union,singleton_union] at hc ⊢
  rwa [← bill_same size na nb ne par maj pa pb (same x hx y hy)]

/-- Two added majority endpoints in a common slot preserve the zero-pair
test as a winning triple test. -/
lemma bill_cancel (size : S.card = 2) (na : a ∉ S) (nb : b ∉ S) (ab : a ≠ b)
    (ne : x ≠ y) (par : x.val%2 = y.val%2)
    (maj : ∀ z ∈ S, z.val%2 ≠ x.val%2)
    (pa : a.val%2 ≠ x.val%2) (pb : b.val%2 ≠ x.val%2)
    (same : gap a b x ↔ gap a b y) :
    bill (insert x (insert y (insert a (insert b S)))) ≤ 1 ↔
      bill (insert x (insert y S)) = 0 := by
  have cross : gap x y a ↔ gap x y b := by
    unfold gap at same ⊢
    omega
  have sz : (insert a (insert b S)).card = 4 := by
    rw [card_insert_of_notMem (by simp [ab,na]),card_insert_of_notMem nb,size]
  have big : ∀ z ∈ insert a (insert b S), z.val%2 ≠ x.val%2 := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|h
    · exact pa
    · exact pb
    · exact maj _ h
  rw [bill_six_iff sz ne par big, bill_four_iff size ne par maj,Nat.odd_iff,Nat.odd_iff,
    count_marked _ na nb ab]
  by_cases ha : gap x y a
  · rw [if_pos ha,if_pos (cross.mp ha)]
    omega
  · rw [if_neg ha,if_neg (mt cross.mpr ha),add_zero,add_zero]

end Swap
end PortFlow

/- Two-stage core extraction. Retain the whole active alternating
intermediate word and its parity phase, before balancing the directions.
Only one direction may be lost in the second stage. -/

namespace PortFlow
open Finset Tight
namespace Extract
variable {m : ℕ} {X W S C : Finset (Fin m)} {a b : Fin m} {p : Bool}

/-- Delete one hole with a neighbor until the surviving word is active.
One such operation deletes at most one active position. -/
lemma clearHoles (X S : Finset (Fin m)) (s : S ⊆ X)
    (ev : X.card % 2 = 0) (al : Aligned X p) :
    ∃ W ⊆ S, W.card % 2 = 0 ∧ Aligned W p ∧ 2*S.card ≤ W.card + X.card := by
  induction X using Finset.strongInductionOn generalizing S with
  | _ X ih =>
    by_cases h : X ⊆ S
    · have := card_le_card s
      exact ⟨X,h,ev,al,by omega⟩
    obtain ⟨a,ha,na⟩ := not_subset.mp h
    obtain ⟨b,hb,ab⟩ := beside ha ev
    let Y := (X.erase a).erase b
    have ys : S.erase b ⊆ Y := by
      intro i hi
      obtain ⟨ib,hs⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨ib,mem_erase.mpr ⟨fun e => na (e ▸ hs),s hs⟩⟩
    have yx : Y ⊂ X := ⟨fun i hi => (mem_erase.mp (mem_erase.mp hi).2).2,
      fun g => (mem_erase.mp (g hb)).1 rfl⟩
    have yb : b ∈ X.erase a := mem_erase.mpr ⟨ab.1.symm,hb⟩
    have cy : Y.card + 2 = X.card := by
      have pos := card_pos.mpr (show (X.erase a).Nonempty from ⟨b,yb⟩)
      rw [card_erase_of_mem ha] at pos
      unfold Y
      rw [card_erase_of_mem yb,card_erase_of_mem ha]
      omega
    have cs : S.card ≤ (S.erase b).card + 1 := by
      by_cases bs : b ∈ S
      · rw [card_erase_of_mem bs]; omega
      · rw [erase_eq_of_notMem bs];omega
    obtain ⟨V,sv,v,av,cv⟩ := ih Y yx (S.erase b) ys (by omega) (aligned_erase ha hb ab al)
    exact ⟨V,sv.trans (erase_subset _ _),v,av,by omega⟩

end Extract

/-- Both stages preserve the same phase. The intermediate word is even,
which is needed when both directions are counted by actual parity. -/
theorem extract_extra_even {m : ℕ} (I O : Finset (Fin m)) (u : ℕ)
    (c : I.card = O.card) (d : Disjoint I O) (hm : m = 2*(I.card+u)) :
    ∃ W ⊆ I ∪ O, ∃ A ⊆ I, ∃ B ⊆ O, A ∪ B ⊆ W ∧ A.card = B.card ∧
      I.card ≤ A.card + 2*u ∧ 2*(I.card-u) ≤ W.card ∧ (W ⊆ A ∪ O ∨ W ⊆ I ∪ B) ∧
      W.card % 2 = 0 ∧ Aligned W false ∧ Aligned (A ∪ B) false := by
  have card : (univ : Finset (Fin m)).card = m := Fintype.card_fin _
  obtain ⟨W,w,v,al,cw⟩ := Extract.clearHoles univ (I ∪ O) (subset_univ _) (by omega) aligned_full
  rw [card_union_of_disjoint d,card] at cw
  let J := W ∩ I
  let K := W ∩ O
  have sj : J ⊆ I := inter_subset_right
  have sk : K ⊆ O := inter_subset_right
  have eq : J ∪ K = W := by
    unfold J K
    rw [← inter_union_distrib_left,inter_eq_left.mpr w]
  have dj := d.mono sj sk
  have cj : W.card = J.card + K.card := by rw [← eq,card_union_of_disjoint dj]
  obtain ⟨A,sa,B,sb,e,h,ab⟩ := Extract.core W J K inter_subset_left inter_subset_left dj v al
  have ca := card_le_card sj
  have cb := card_le_card sk
  refine ⟨W,w,A,sa.trans sj,B,sb.trans sk,(union_subset_union sa sb).trans (by rw [eq]),
    e,by omega,by omega,?_,v,al,ab⟩
  rcases le_total J.card K.card with l|l
  · have ae : A = J := eq_of_subset_of_card_le sa (by omega)
    rw [ae,← eq]
    exact Or.inl (union_subset_union Subset.rfl sk)
  · have be : B = K := eq_of_subset_of_card_le sb (by omega)
    rw [be,← eq]
    exact Or.inr (union_subset_union sj Subset.rfl)

namespace Extract
variable {m : ℕ} {W C : Finset (Fin m)} {a b : Fin m} {p : Bool}

/-- A trace of consecutive auxiliary-pair deletions, with the original
positions retained. In extract_extra_even all deleted positions are in
the same direction. -/
inductive Peel (p : Bool) (C : Finset (Fin m)) : Finset (Fin m) → Prop
  | done : Peel p C C
  | step {W : Finset (Fin m)} {a b : Fin m}
      (ha : a ∈ W \ C) (hb : b ∈ W \ C)
      (ab : Beside W a b) (par : a.val%2 ≠ b.val%2)
      (sub : C ⊆ W) (al : Aligned W p)
      (next : Peel p C ((W.erase a).erase b)) : Peel p C W

/-- The first surplus position and its successor must both be surplus.
Otherwise the successor's prescribed parity in the core differs from
its parity in the word. -/
theorem peel_of_aligned (s : C ⊆ W) (ew : W.card % 2 = 0) (ec : C.card % 2 = 0)
    (aw : Aligned W p) (ac : Aligned C p) : Peel p C W := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases l : W ⊆ C
    · rw [Subset.antisymm l s]
      exact .done
    let R := W \ C
    have hR : R.Nonempty := sdiff_nonempty.mpr l
    let a := R.min' hR
    have ha : a ∈ R := R.min'_mem hR
    obtain ⟨wa,na⟩ := mem_sdiff.mp ha
    have cr : 1 < R.card := by
      have hp := card_pos.mpr hR
      have eq : R.card = W.card - C.card := card_sdiff_of_subset s
      omega
    obtain ⟨j,hj,ja⟩ := exists_mem_ne cr a
    have aj : a < j := lt_of_le_of_ne (R.min'_le j hj) ja.symm
    obtain ⟨b,wb,ab,adj,lo⟩ := right (show (W.filter (a < ·)).Nonempty from
      ⟨j,mem_filter.mpr ⟨(mem_sdiff.mp hj).1,aj⟩⟩)
    have jump : W.filter (· < b) = insert a (W.filter (· < a)) := by
      ext i
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨wi,ib⟩
        rcases lt_trichotomy i a with ia|ia|ia
        · exact Or.inr ⟨wi,ia⟩
        · exact Or.inl ia
        · exact (ib.not_ge (lo i wi ia)).elim
      · rintro (rfl|⟨wi,ia⟩)
        · exact ⟨wa,ab⟩
        · exact ⟨wi,lt_trans ia ab⟩
    have step : (W.filter (· < b)).card = (W.filter (· < a)).card + 1 := by
      rw [jump,card_insert_of_notMem (by simp)]
    have diff : a.val%2 ≠ b.val%2 := by rw [aw a wa,aw b wb,step];omega
    have nb : b ∉ C := by
      intro cb
      have eq : C.filter (· < b) = W.filter (· < a) := by
        ext i
        simp only [mem_filter]
        constructor
        · rintro ⟨ci,ib⟩
          have wi := s ci
          have h : i ∈ W.filter (· < b) := mem_filter.mpr ⟨wi,ib⟩
          rw [jump] at h
          exact mem_filter.mp ((mem_insert.mp h).resolve_left (fun e => na (e ▸ ci)))
        · rintro ⟨wi,ia⟩
          refine ⟨?_,lt_trans ia ab⟩
          by_contra ni
          exact ia.not_ge (R.min'_le i (mem_sdiff.mpr ⟨wi,ni⟩))
      have e := ac b cb
      rw [eq] at e
      exact diff ((aw a wa).trans e.symm)
    let Y := (W.erase a).erase b
    have yx : Y ⊂ W := ⟨fun i hi => (mem_erase.mp (mem_erase.mp hi).2).2,
      fun h => (mem_erase.mp (h wb)).1 rfl⟩
    have cy : C ⊆ Y := fun i hi => mem_erase.mpr ⟨fun e => nb (e ▸ hi),
      mem_erase.mpr ⟨fun e => na (e ▸ hi),s hi⟩⟩
    have ev : Y.card % 2 = 0 := by
      unfold Y
      rw [card_erase_of_mem (show b ∈ W.erase a from mem_erase.mpr ⟨ab.ne',wb⟩),
        card_erase_of_mem wa]
      omega
    exact .step ha (mem_sdiff.mpr ⟨wb,nb⟩) adj diff s aw
      (ih Y yx cy ev (aligned_erase wa wb adj aw))

end Extract
end PortFlow

/- Auxiliary-pair bonuses for an alternating core. The change of cut
counts open strands by the difference of the two prefix parity counts,
avoiding any explicit planar tree or cyclic rotation. -/
namespace PortFlow
open Finset Tight
namespace Core9
variable {m : ℕ} {I O X : Finset (Fin m)} {f : Fin m → Fin m}
  {a b i j : Fin m}

def rewards (I : Finset (Fin m)) (f : Fin m → Fin m) (a b : Fin m) :=
  I.filter fun i => bill {a,b,i,f i} = 0

def one (a x : Fin m) : ℕ := if x < a ∧ x.val%2 = a.val%2 then 1 else 0
def other (a x : Fin m) : ℕ := if x < a ∧ x.val%2 ≠ a.val%2 then 1 else 0

lemma prefix_diff (h : Aligned X false) (ha : a.val%2 = (X.filter (· < a)).card%2) :
    (∑ x ∈ X, other a x) = (∑ x ∈ X, one a x) + a.val%2 := by
  let T := X.filter (· < a)
  have c : (T.filter (fun x => x.val%2 = 0)).card = (T.card+1)/2 := by
    rw [← Swap.rank_even T]
    congr 1
    apply filter_congr
    intro x hx
    obtain ⟨u,l⟩ := mem_filter.mp hx
    have e := h x u
    have eq : T.filter (· < x) = X.filter (· < x) := by
      ext z
      simp only [T,mem_filter]
      constructor
      · exact fun r => ⟨r.1.1,r.2⟩
      · exact fun r => ⟨⟨r.1,r.2.trans l⟩,r.2⟩
    simp only [Bool.toNat_false,zero_add] at e
    rw [Swap.rank,eq,← e]
  have d := card_filter_add_card_filter_not (s := T) (fun x => x.val%2 = 0)
  have lhs : (∑ x ∈ X, other a x) = (T.filter (fun x => x.val%2 ≠ a.val%2)).card := by
    simp_rw [other]
    rw [← card_filter,show T = X.filter (· < a) from rfl,filter_filter]
  have rhs : (∑ x ∈ X, one a x) = (T.filter (fun x => x.val%2 = a.val%2)).card := by
    simp_rw [one]
    rw [← card_filter,show T = X.filter (· < a) from rfl,filter_filter]
  rw [lhs,rhs]
  change a.val%2 = T.card%2 at ha
  by_cases even : a.val%2 = 0
  · rw [even]; simp only [ne_eq]; omega
  · have ex : T.filter (fun x => x.val%2 ≠ a.val%2) = T.filter (fun x => x.val%2 = 0) := by
      apply filter_congr;intro x _;omega
    have ey : T.filter (fun x => x.val%2 = a.val%2) = T.filter (fun x => x.val%2 ≠ 0) := by
      apply filter_congr;intro x _;omega
    rw [ex,ey];simp only [ne_eq]; omega

lemma line (ab : a < b) (ij : i < j) (e : a.val%2 ≠ b.val%2) (q : i.val%2 ≠ j.val%2)
    (u : i < a ∨ b < i) (v : j < a ∨ b < j) :
    (if i.val%2 = a.val%2 then 1 else 0) + (other a i + other a j) ≤
    (if bill {a,b,i,j} = 0 then 1 else 0) + (one a i + one a j) := by
  rcases u with ia|bi
  · rcases v with ja|bj
    · by_cases same : i.val%2 = a.val%2
      · have eq : ({a,b,i,j} : Finset (Fin m)) = {i,j,a,b} := by ext x; simp [or_left_comm,or_comm]
        rw [eq,bill_zero i j a b ij ja ab q (by omega) e]
        unfold other one
        split_ifs <;> omega
      · unfold other one
        split_ifs <;> omega
    · by_cases same : i.val%2 = a.val%2
      · unfold other one
        split_ifs <;> omega
      · have eq : ({a,b,i,j} : Finset (Fin m)) = {i,a,b,j} := by ext x; simp [or_left_comm]
        rw [eq,bill_zero i a b j ia ab bj same e (by omega)]
        unfold other one
        split_ifs <;> omega
  · by_cases same : i.val%2 = a.val%2
    · rw [bill_zero a b i j ab bi ij e (by omega) q]
      unfold other one
      split_ifs <;> omega
    · unfold other one
      split_ifs <;> omega

lemma line' (ab : a < b) (e : a.val%2 ≠ b.val%2) (q : i.val%2 ≠ j.val%2)
    (u : i < a ∨ b < i) (v : j < a ∨ b < j) :
    (if (min i j).val%2 = a.val%2 then 1 else 0) + (other a i + other a j) ≤
    (if bill {a,b,i,j} = 0 then 1 else 0) + (one a i + one a j) := by
  rcases lt_or_gt_of_ne (show i ≠ j by omega) with l|l
  · rw [min_eq_left l.le]
    exact line ab l e q u v
  · rw [min_eq_right l.le,pair_comm i j,Nat.add_comm (other a i),Nat.add_comm (one a i)]
    exact line ab l e q.symm v u

lemma lower1 (I : Finset (Fin m)) (f : Fin m → Fin m) (p : Bool) :
    C I f p 1 ≤ (I.filter fun i => (min i (f i)).val%2 = p.toNat).card := by
  let H := I.filter fun i => (min i (f i)).val%2 = p.toNat
  have sub : hits I f p 1 ⊆ H.image (fun i => ({i} : Finset (Fin m))) := by
    intro T ht
    obtain ⟨s,c,e⟩ := hits_iff.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp c
    rw [image_singleton] at e
    let x := min i (f i)
    have hx : x ∈ ({i} : Finset (Fin m)) ∪ {f i} := by unfold x;rw [min_def];split <;> simp
    have clear : (({i} : Finset (Fin m)) ∪ {f i}).filter (· < x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro z hz
      simp only [mem_union,mem_singleton] at hz
      unfold x
      rcases hz with rfl|rfl
      · exact (min_le_left _ _).not_gt
      · exact (min_le_right _ _).not_gt
    have eq := e x hx
    rw [clear,card_empty,Nat.add_zero] at eq
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨s (mem_singleton_self _),
      eq.trans (Nat.mod_eq_of_lt (by cases p <;> decide))⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

lemma auxiliary (c : I.card = O.card) (d : Disjoint I O)
    (al : Aligned (I ∪ O) false) (e : I.image f = O)
    (good : ∀ j ∈ I, j.val%2 ≠ (f j).val%2)
    (ab : a < b) (op : a.val%2 ≠ b.val%2)
    (gap : ∀ x ∈ I ∪ O, x < a ∨ b < x)
    (par : a.val%2 = ((I ∪ O).filter (· < a)).card%2)
    (p : Bool) (hp : a.val%2 = p.toNat) :
    C I f p 1 + p.toNat ≤ (rewards I f a b).card := by
  have diff := prefix_diff al par
  have inj : Set.InjOn f I := card_image_iff.mp (by rw [e,c])
  rw [sum_union d,sum_union d,← e,sum_image inj,sum_image inj,← sum_add_distrib,← sum_add_distrib] at diff
  have cmp (i) (hi : i ∈ I) :
      (if (min i (f i)).val%2 = a.val%2 then 1 else 0) + (other a i + other a (f i)) ≤
      (if bill {a,b,i,f i} = 0 then 1 else 0) + (one a i + one a (f i)) :=
    line' ab op (good i hi) (gap i (mem_union_left _ hi))
      (gap (f i) (mem_union_right _ (e ▸ mem_image_of_mem f hi)))
  have tot := sum_le_sum cmp
  rw [sum_add_distrib,← card_filter,diff] at tot
  conv_rhs at tot => rw [sum_add_distrib,← card_filter]
  rw [hp] at tot
  have l := lower1 I f p
  unfold rewards
  omega

/-- At sizes five and six, a shortage of first-parity singletons forces
a compensating gain in the core triple count. -/
lemma row_check : ∀ h : Fin 10, 1 ≤ h.val →
    ∀ x ∈ Sharp.rows h.val, 1 ≤ x.p ∧
    (h.val = 5 → 9 ≤ x.z + 2*x.p ∧ 9 ≤ x.z + 2*(x.n+1)) ∧
    (h.val = 6 → 14 ≤ x.z + 2*x.p ∧ 14 ≤ x.z + 2*(x.n+1)) := by decide +kernel

def Fits (X : Finset (Fin m)) (a b : Fin m) : Prop :=
  a < b ∧ a.val%2 ≠ b.val%2 ∧
  (∀ x ∈ X, x < a ∨ b < x) ∧ a.val%2 = (X.filter (· < a)).card%2

lemma fits_of_insert (ab : a < b) (gap : ∀ x ∈ X, x < a ∨ b < x)
    (al : Aligned (insert a (insert b X)) false) : Fits X a b := by
  have l := al a (by simp)
  have r := al b (by simp)
  have na : a ∉ X := by intro ha; have := gap a ha; omega
  have sub : X.filter (· < b) = X.filter (· < a) := by
    apply filter_congr
    intro x hx
    have := gap x hx
    omega
  rw [filter_insert,if_neg (lt_irrefl _),filter_insert,if_neg ab.not_gt,
    Bool.toNat_false,zero_add] at l
  rw [filter_insert,if_pos ab,filter_insert,if_neg (lt_irrefl _),sub,
    card_insert_of_notMem (fun h => na (mem_filter.mp h).1),Bool.toNat_false,zero_add] at r
  exact ⟨ab,by omega,gap,l⟩

end Core9

open Core9 in
theorem sharpAux {m : ℕ} (I O : Finset (Fin m)) (c : I.card = O.card)
    (d : Disjoint I O) (lo : 1 ≤ I.card) (hi : I.card ≤ 9) (al : Aligned (I ∪ O) false) :
    ∃ f : Fin m → Fin m, I.image f = O ∧ (∀ j ∈ I, j.val % 2 ≠ (f j).val % 2) ∧
      I.card^2/4 ≤ bonus 2 I f ∧ Sharp.target I.card ≤ bonus 3 I f ∧
      ∀ a b, Fits (I ∪ O) a b →
        1 ≤ (rewards I f a b).card ∧
        (I.card = 5 → 9 ≤ bonus 3 I f + 2*(rewards I f a b).card) ∧
        (I.card = 6 → 14 ≤ bonus 3 I f + 2*(rewards I f a b).card) := by
  obtain ⟨f,e,gf,x,hx,xp,xn,xu,xv,xz⟩ := Sharp.constructSharp I O c d hi false al
  obtain ⟨b2,b3⟩ := Sharp.mins ⟨I.card,by omega⟩ x hx
  have pair := (Nat.add_le_add xu xv).trans (Tight.bonus_lower I f false 2 le_rfl gf)
  refine ⟨f,e,gf,b2.trans pair,b3.trans (xz.trans (Tight.bonus_lower I f false 3 (by decide) gf)),?_⟩
  rintro a b ⟨ab,op,gap,par⟩
  have triples := xz.trans (Tight.bonus_lower I f false 3 (by decide) gf)
  obtain ⟨p,q,u⟩ := row_check ⟨I.card,by omega⟩ lo x hx
  dsimp only at q u
  have r := auxiliary c d al e gf ab op gap par
  rw [Bool.not_false] at xn
  by_cases v : a.val%2 = 0
  · have w := r false v
    omega
  · have w := r true (by rw [Bool.toNat_true];omega)
    rw [Bool.toNat_true] at w
    omega

end PortFlow

namespace PortFlow.Core9
open Finset Tight
variable {m : ℕ} {I O X W : Finset (Fin m)} {a b i j : Fin m}

/-- The first two ports in the excess alternate in the gap they occupy
relative to the core. This uses no information about port directions. -/
lemma first_aux (sub : X ⊆ W) (size : X.card+2 ≤ W.card)
    (x : Aligned X false) (w : Aligned W false) :
    ∃ a ∈ W \ X, ∃ b ∈ W \ X, Fits X a b ∧ Aligned ((W.erase a).erase b) false := by
  let U := W \ X
  have n : 2 ≤ U.card := by unfold U;rw [card_sdiff_of_subset sub];omega
  have nu : U.Nonempty := card_pos.mp (by omega)
  let a := U.min' nu
  have ha : a ∈ U := U.min'_mem nu
  have va : a ∈ W := (mem_sdiff.mp ha).1
  have na : a ∉ X := (mem_sdiff.mp ha).2
  let V := U.erase a
  have nv : V.Nonempty := by
    apply card_pos.mp
    unfold V
    rw [card_erase_of_mem ha]
    omega
  let b := V.min' nv
  have hb : b ∈ V := V.min'_mem nv
  have ub := (mem_erase.mp hb).2
  have vb : b ∈ W := (mem_sdiff.mp ub).1
  have ab : a < b := lt_of_le_of_ne (U.min'_le b ub) (mem_erase.mp hb).1.symm
  have endb : b ∉ X := (mem_sdiff.mp ub).2
  have before (i) (hi : i ∈ W) (l : i < b) (ne : i ≠ a) : i ∈ X := by
    by_contra bad
    exact (V.min'_le i (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hi,bad⟩⟩)).not_gt l
  have pre (i) (li : a < i) (le : i ≤ b) :
      (W.filter (· < i)).card = (X.filter (· < i)).card + 1 := by
    have eq : W.filter (· < i) = insert a (X.filter (· < i)) := by
      ext j
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hj,ji⟩
        by_cases ja : j = a
        · exact Or.inl ja
        · exact Or.inr ⟨before j hj (ji.trans_le le) ja,ji⟩
      · rintro (rfl|⟨h,l⟩)
        · exact ⟨va,li⟩
        · exact ⟨sub h,l⟩
    rw [eq,card_insert_of_notMem (fun h => na (mem_filter.mp h).1)]
  have gap (i) (hi : i ∈ X) : i < a ∨ b < i := by
    have an : i ≠ a := fun e => na (e ▸ hi)
    by_contra fail
    have c := pre i (by omega) (by omega)
    have xx := x i hi
    have ww := w i (sub hi)
    omega
  have f : Fits X a b := by
    apply fits_of_insert ab gap
    intro i hi
    have vw : i ∈ W := by
      simp only [mem_insert] at hi
      rcases hi with rfl|rfl|h
      · exact va
      · exact vb
      · exact sub h
    have small : i ≤ b ∨ i ∈ X := by
      simp only [mem_insert] at hi
      rcases hi with h|h|h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr h
    by_cases l : i ≤ b
    · have eq : (insert a (insert b X)).filter (· < i) = W.filter (· < i) := by
        ext j
        simp only [mem_filter,mem_insert]
        constructor
        · rintro ⟨u,y⟩
          refine ⟨?_,y⟩
          rcases u with rfl|rfl|h
          · exact va
          · exact vb
          · exact sub h
        · rintro ⟨u,y⟩
          refine ⟨?_,y⟩
          by_cases h : j = a
          · exact Or.inl h
          · exact Or.inr (Or.inr (before j u (y.trans_le l) h))
      rw [eq]
      exact w i vw
    · have ix := small.resolve_left l
      rw [filter_insert,if_pos (show a < i by omega),filter_insert,if_pos (show b < i by omega),
        card_insert_of_notMem (by simp [ab.ne,na]),card_insert_of_notMem (fun h => endb (mem_filter.mp h).1)]
      have := x i ix
      omega
  have beside : Extract.Beside W a b := by
    refine ⟨ab.ne,?_⟩
    intro i hi na nb
    constructor
    · intro l
      by_contra fail
      have := gap i (before i hi (by omega) na)
      omega
    · exact fun r => ab.trans r
  exact ⟨a,ha,b,ub,f,Extract.aligned_erase va vb beside w⟩

/-- With four or more excess ports, choose a pair avoiding any one
prescribed port. This permits excluding the center of a two-output swap. -/
lemma avoid_aux (sub : X ⊆ W) (size : X.card+4 ≤ W.card)
    (x : Aligned X false) (w : Aligned W false) (c : Fin m) :
    ∃ a ∈ W \ X, ∃ b ∈ W \ X, Fits X a b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,ha,b,hb,f,a'⟩ := first_aux sub (by omega) x w
  by_cases l : a ≠ c ∧ b ≠ c
  · exact ⟨a,ha,b,hb,f,l⟩
  obtain ⟨wa,na⟩ := mem_sdiff.mp ha
  obtain ⟨wb,nb⟩ := mem_sdiff.mp hb
  have sub' : X ⊆ (W.erase a).erase b := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => nb (e ▸ hi),mem_erase.mpr ⟨fun e => na (e ▸ hi),sub hi⟩⟩
  have size' : X.card+2 ≤ ((W.erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨f.1.ne.symm,wb⟩),card_erase_of_mem wa]
    omega
  obtain ⟨i,hi,j,hj,g,_⟩ := first_aux sub' size' x a'
  have lift (k) (hk : k ∈ (W.erase a).erase b \ X) : k ∈ W \ X ∧ k ≠ c := by
    simp only [mem_sdiff,mem_erase] at hk ⊢
    exact ⟨⟨hk.1.2.2,hk.2⟩,by omega⟩
  exact ⟨i,(lift i hi).1,j,(lift j hj).1,g,(lift i hi).2,(lift j hj).2⟩

end PortFlow.Core9

namespace PortFlow.Core9
open Finset Swap
variable {m : ℕ} {I V : Finset (Fin m)} {f o e : Fin m → Fin m}
  {a b y z u v : Fin m} {F : Finset (Fin m) → Finset (Fin m)}

lemma rewards_comm (I : Finset (Fin m)) (f : Fin m → Fin m) (a b : Fin m) :
    rewards I f a b = rewards I f b a := by
  apply filter_congr
  intro i _
  rw [insert_comm a b]

/-- Use a designated endpoint o of each core strand as its minority
representative. The choice is injective by disjointness. -/
lemma strand_injective (df : Disjoint I (I.image f)) (inj : Set.InjOn f I)
    (ho : ∀ i ∈ I, o i = i ∨ o i = f i) : Set.InjOn o I := by
  intro i hi j hj eq
  rcases ho i hi with l|l <;> rcases ho j hj with r|r
  · exact l.symm.trans (eq.trans r)
  · have ex : i = f j := l.symm.trans (eq.trans r)
    exact (disjoint_left.mp df hi (mem_image.mpr ⟨j,hj,ex.symm⟩)).elim
  · have ex : j = f i := r.symm.trans (eq.symm.trans l)
    exact (disjoint_left.mp df hj (mem_image.mpr ⟨i,hi,ex.symm⟩)).elim
  · exact inj hi hj (l.symm.trans (eq.trans r))

/-- The auxiliary quartet indexed by i is counted on the two minority
positions o i and z, after the two same-slot majority inputs u,v cancel.
V may omit the one center of an adjacent-slot swap. -/
lemma auxiliary_wins (ok : Valid V y b F) (hz : z ∈ V)
    (inj : Set.InjOn o I) (nz : ∀ i ∈ I, o i ≠ z)
    (oriented : ∀ i ∈ I, {o i,e i} = ({i,f i} : Finset (Fin m)))
    (eq : ∀ i ∈ I, o i ∈ V → F {o i,z} = {u,v,e i})
    (same : ∀ x ∈ V, gap u v x ↔ gap u v z) :
    ((rewards I f y z).filter (fun i => o i ∈ V)).card ≤ (wins V F y).card := by
  apply card_le_card_of_injOn (fun i => ({o i,z} : Finset (Fin m)))
  · intro i hi
    obtain ⟨hi,vi⟩ := mem_filter.mp hi
    obtain ⟨ii,zero⟩ := mem_filter.mp hi
    have ne := nz i ii
    obtain ⟨par,py,_,size,ny,_,all⟩ := ok (o i) vi z hz ne
    rw [eq i ii vi] at size ny all
    have nu : u ∉ ({v,e i} : Finset (Fin m)) := by
      intro he
      rw [insert_eq_of_mem he] at size
      have := card_insert_le v ({e i} : Finset (Fin m))
      rw [card_singleton] at this
      omega
    rw [card_insert_of_notMem nu] at size
    have nv : v ≠ e i := by
      intro he
      rw [he] at size
      simp at size
    simp only [mem_insert,mem_singleton,not_or] at nu ny
    have cancel : bill {o i,z,u,v,y,e i} ≤ 1 ↔ bill {o i,z,y,e i} = 0 := by
      apply bill_cancel (by simp [ny.2.2]) (by simp [Ne.symm ny.1,nu.2])
        (by simp [Ne.symm ny.2.1,nv]) nu.1 ne par _ (all _ (by simp)) (all _ (by simp)) (same _ vi)
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact py
      · exact all _ (by simp)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨vi,singleton_subset_iff.mpr hz⟩,by simp [ne]⟩,?_⟩
    change bill (({o i,z} : Finset (Fin m)) ∪ insert y (F {o i,z})) ≤ 1
    rw [eq i ii vi,insert_union,singleton_union,
      show ({o i,z,y,u,v,e i} : Finset (Fin m)) = {o i,z,u,v,y,e i} by
        ext q;simp [or_left_comm]]
    apply cancel.mpr
    rw [show ({o i,z,y,e i} : Finset (Fin m)) = {y,z,o i,e i} by ext q;simp [or_left_comm],
      oriented i ii]
    exact zero
  · intro i hi j hj h
    have ii : i ∈ I := (mem_filter.mp (mem_filter.mp hi).1).1
    have jj : j ∈ I := (mem_filter.mp (mem_filter.mp hj).1).1
    change ({o i,z} : Finset (Fin m)) = {o j,z} at h
    have mem : o i ∈ ({o j,z} : Finset (Fin m)) := by rw [← h];simp
    exact inj ii jj ((mem_insert.mp mem).resolve_right (fun t => nz i ii (mem_singleton.mp t)))

lemma omit_one {X : Finset (Fin m)} (inj : Set.InjOn o I) (c : Fin m)
    (except : ∀ i ∈ I, o i ∈ V ∨ o i = c) (s : X ⊆ I) :
    X.card ≤ (X.filter (fun i => o i ∈ V)).card + 1 := by
  have h : (X.filter (fun i => o i ∉ V)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ii,u⟩ := mem_filter.mp hi
    obtain ⟨jj,v⟩ := mem_filter.mp hj
    exact inj (s ii) (s jj)
      (((except i (s ii)).resolve_left u).trans ((except j (s jj)).resolve_left v).symm)
  rw [← card_filter_add_card_filter_not (s := X) (fun i => o i ∈ V)]
  exact Nat.add_le_add_left h _

end PortFlow.Core9

/- Orient the surviving word so that all auxiliary ends are outputs.
On the exceptional rows, stop the deletion trace at exactly 2(t-u)
positions and expose a sharp paired core with the global parity counts. -/
namespace PortFlow
open Finset

def SharpExtras {m : ℕ} (A B : Finset (Fin m)) (f : Fin m → Fin m) : Prop :=
  ∀ a b, Core9.Fits (A ∪ B) a b →
    1 ≤ (Core9.rewards A f a b).card ∧
    (A.card = 5 → 9 ≤ bonus 3 A f + 2*(Core9.rewards A f a b).card) ∧
    (A.card = 6 → 14 ≤ bonus 3 A f + 2*(Core9.rewards A f a b).card)

def Hard9 : Prop :=
  ∀ {m : ℕ} (I O : Finset (Fin m)) (u : ℕ), I.card = O.card → Disjoint I O →
    m = 2*(I.card + u) →
    ∀ A ⊆ I, ∀ B ⊆ O, A.card = B.card →
    ∀ W : Finset (Fin m), W ⊆ A ∪ O → A ∪ B ⊆ W → W.card = 2*(I.card-u) →
    Tight.Aligned W false → Tight.Aligned (A ∪ B) false → Extract.Peel false (A ∪ B) W →
    ∀ f : Fin m → Fin m, I.image f = O → A.image f = B →
      (∀ j ∈ A, j.val%2 ≠ (f j).val%2) →
      need2 A.card ≤ bonus 2 A f → need3 A.card ≤ bonus 3 A f →
    ∀ e : ℕ, e < 2 → (∀ x ∈ I, x.val%2 = (f x).val%2 → x.val%2 = e) →
      (goods I f).card = ((I ∪ O).filter fun x => x.val%2 ≠ e).card →
      rare I.card u (goods I f).card A.card → SharpExtras A B f →
      ∃ k : Fin m → Fin m, I.image k = O ∧ Enough I u k

variable {m : ℕ}

theorem Extract.Peel.stop {C W : Finset (Fin m)} {p : Bool}
    (h : Extract.Peel p C W) (ac : Tight.Aligned C p)
    (n : ℕ) (lo : C.card ≤ 2*n) (hi : 2*n ≤ W.card) (ev : W.card%2 = 0) :
    ∃ V ⊆ W, C ⊆ V ∧ V.card = 2*n ∧ Tight.Aligned V p ∧ Extract.Peel p C V := by
  induction h with
  | done => exact ⟨C,Subset.rfl,Subset.rfl,by omega,ac,.done⟩
  | @step W a b ha hb adj diff sub al next ih =>
    by_cases eq : W.card = 2*n
    · exact ⟨W,Subset.rfl,sub,eq,al,.step ha hb adj diff sub al next⟩
    have card : ((W.erase a).erase b).card = W.card-1-1 := by
      rw [card_erase_of_mem (show b ∈ W.erase a from
        mem_erase.mpr ⟨adj.1.symm,(mem_sdiff.mp hb).1⟩),card_erase_of_mem (mem_sdiff.mp ha).1]
    obtain ⟨V,sv,rest⟩ := ih (by omega) (by omega)
    exact ⟨V,sv.trans ((erase_subset _ _).trans (erase_subset _ _)),rest⟩

namespace Prep9
variable {I O A B W T : Finset (Fin m)} {f g : Fin m → Fin m}

/-- All bad strands have the same parity e at both ends. Every other
strand supplies exactly one actual position of the other parity. -/
lemma parity (c : I.card = O.card) (d : Disjoint I O) (fo : I.image f = O)
    (best : ∀ x ∈ I, x.val % 2 = (f x).val % 2 →
      ∀ y ∈ I, y.val % 2 = (f y).val % 2 → x.val % 2 = y.val % 2) :
    ∃ e : ℕ, e < 2 ∧ (∀ x ∈ I, x.val%2 = (f x).val%2 → x.val%2 = e) ∧
      (goods I f).card = ((I ∪ O).filter fun x => x.val%2 ≠ e).card := by
  have ex : ∃ e : ℕ, e < 2 ∧ ∀ x ∈ I, x.val%2 = (f x).val%2 → x.val%2 = e := by
    by_cases h : ∃ x ∈ I, x.val%2 = (f x).val%2
    · obtain ⟨x,hx,bx⟩ := h
      exact ⟨x.val%2,by omega,fun y hy by' => best y hy by' x hx bx⟩
    · exact ⟨0,by decide,fun x hx bx => (h ⟨x,hx,bx⟩).elim⟩
  obtain ⟨e,he,bad⟩ := ex
  refine ⟨e,he,bad,?_⟩
  let L := I.filter (fun x => x.val%2 ≠ e)
  let R := I.filter (fun x => (f x).val%2 ≠ e)
  have eq : goods I f = L ∪ R := by
    ext i
    simp only [goods,L,R,mem_union,mem_filter]
    constructor
    · rintro ⟨hi,ne⟩
      by_cases ip : i.val%2 = e
      · exact Or.inr ⟨hi,by omega⟩
      · exact Or.inl ⟨hi,ip⟩
    · rintro (⟨hi,ne⟩|⟨hi,ne⟩)
      · exact ⟨hi,fun u => ne (bad i hi u)⟩
      · exact ⟨hi,fun u => ne (u.symm.trans (bad i hi u))⟩
  have lr : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro i ix iy
    obtain ⟨hi,l⟩ := mem_filter.mp ix
    have r := (mem_filter.mp iy).2
    exact l (bad i hi (by omega))
  have ir : R.image f ⊆ O := by
    rw [← fo]
    exact image_subset_image (filter_subset _ _)
  have inj : Set.InjOn f ↑I := card_image_iff.mp (by rw [fo,c])
  have eq' : ((I ∪ O).filter fun x => x.val%2 ≠ e) = L ∪ R.image f := by
    rw [filter_union,← fo,filter_image]
  rw [eq,eq',card_union_of_disjoint lr,
    card_union_of_disjoint (d.mono (show L ⊆ I from filter_subset _ _) ir),
    card_image_of_injOn (inj.mono (show R ⊆ I from filter_subset _ _))]

lemma undo (left : ∀ i ∈ I, g (f i) = i) (s : T ⊆ I) :
    (T.image f).image g = T ∧ (T.image f).card = T.card ∧
      (goods (T.image f) g).card = (goods T f).card := by
  have inj : Set.InjOn f ↑T := by
    intro i hi j hj e
    rw [← left i (s hi),e,left j (s hj)]
  refine ⟨?_,card_image_of_injOn inj,?_⟩
  · rw [image_image]
    exact (image_congr (show ∀ i ∈ T, (g ∘ f) i = id i from fun i hi => left i (s hi))).trans image_id
  · unfold goods
    rw [filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
    congr 1
    apply filter_congr
    intro i hi
    rw [left i (s hi),ne_comm]

lemma reverse_bonus (left : ∀ i ∈ I, g (f i) = i) (k : ℕ) :
    bonus k I f ≤ bonus k (I.image f) g := by
  apply card_le_card_of_injOn (fun T => T.image f)
  · intro T ht
    obtain ⟨ct,b⟩ := mem_filter.mp ht
    obtain ⟨s,n⟩ := mem_powersetCard.mp ct
    obtain ⟨e,ce,gc⟩ := undo left s
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_subset_image s,ce.trans n⟩,?_⟩
    unfold profit at *
    rw [e,union_comm,gc,ce]
    exact b
  · intro T ht U hu eq
    have ts := (mem_powersetCard.mp (mem_filter.mp ht).1).1
    have us := (mem_powersetCard.mp (mem_filter.mp hu).1).1
    change T.image f = U.image f at eq
    rw [← (undo left ts).1,eq,(undo left us).1]

lemma reverse_enough (c : I.card = O.card) {u : ℕ}
    (h : ∃ f : Fin m → Fin m, I.image f = O ∧ Enough I u f) :
    ∃ g : Fin m → Fin m, O.image g = I ∧ Enough O u g := by
  classical
  obtain ⟨f,fo,en⟩ := h
  have inj : Set.InjOn f ↑I := card_image_iff.mp (by rw [fo,c])
  let g := fun j => if h : ∃ i ∈ I, f i = j then h.choose else j
  have left (i) (hi : i ∈ I) : g (f i) = i := by
    have ex : ∃ x ∈ I, f x = f i := ⟨i,hi,rfl⟩
    rw [show g (f i) = ex.choose from dif_pos ex]
    exact inj ex.choose_spec.1 hi ex.choose_spec.2
  obtain ⟨e,ce,gc⟩ := undo left Subset.rfl
  rw [← fo]
  refine ⟨g,e,?_⟩
  unfold Enough at *
  rw [ce,gc]
  exact en.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (reverse_bonus left 2)) (reverse_bonus left 3))) _)

lemma augmented (sharp : Strong9) (cab : A.card = B.card) (dab : Disjoint A B) (tu : A.card ≤ 9)
    (al : Tight.Aligned (A ∪ B) false) :
    ∃ f : Fin m → Fin m, A.image f = B ∧ (∀ j ∈ A, j.val%2 ≠ (f j).val%2) ∧
      need2 A.card ≤ bonus 2 A f ∧ need3 A.card ≤ bonus 3 A f ∧
      (1 ≤ A.card → SharpExtras A B f) := by
  by_cases h : 1 ≤ A.card
  · obtain ⟨a,e,g,p,q,r⟩ := sharpAux A B cab dab h tu al
    exact ⟨a,e,g,p,q,fun _ => r⟩
  obtain ⟨a,e,g,p,q⟩ := sharp A B cab dab tu false al
  exact ⟨a,e,g,p,q,fun l => (h l).elim⟩

lemma extras_mono (eq : ∀ i ∈ A, f i = g i) (h : SharpExtras A B g) : SharpExtras A B f := by
  refine fun a b ab => ?_
  obtain ⟨lo,p,q⟩ := h a b ab
  have re : Core9.rewards A f a b = Core9.rewards A g a b := by
    apply filter_congr
    intro i hi
    rw [eq i hi]
  rw [re]
  have cmp := bonus_mono (show A ⊆ A from Subset.rfl) eq 3
  exact ⟨lo,fun e => (p e).trans (Nat.add_le_add_right cmp _),
    fun e => (q e).trans (Nat.add_le_add_right cmp _)⟩

lemma oriented (sharp : Strong9) (hard : Hard9) (u : ℕ)
    (c : I.card = O.card) (d : Disjoint I O) (hm : m = 2*(I.card+u))
    (tl : 6 ≤ I.card) (tu : I.card ≤ 9) (ul : 1 ≤ u) (uu : u ≤ 3)
    (ha : A ⊆ I) (hb : B ⊆ O) (cab : A.card = B.card)
    (hs : I.card ≤ A.card + 2*u) (w : W ⊆ A ∪ O) (incl : A ∪ B ⊆ W)
    (size : 2*(I.card-u) ≤ W.card) (ev : W.card%2 = 0)
    (aw : Tight.Aligned W false) (ac : Tight.Aligned (A ∪ B) false) :
    ∃ k : Fin m → Fin m, I.image k = O ∧ Enough I u k := by
  have dab := d.mono ha hb
  obtain ⟨a,ab,ga,b2,b3,extras⟩ := augmented sharp cab dab ((card_le_card ha).trans tu) ac
  obtain ⟨f,fo,eq,best⟩ := extend_core c cab ha hb ab ga
  have fb := (image_congr eq).trans ab
  have gf (j) (hj : j ∈ A) : j.val%2 ≠ (f j).val%2 := by rw [eq j hj];exact ga j hj
  have p2 := b2.trans (bonus_mono (show A ⊆ A from Subset.rfl) eq 2)
  have p3 := b3.trans (bonus_mono (show A ⊆ A from Subset.rfl) eq 3)
  have gg : (goods I f).card ≤ I.card := card_le_card (filter_subset _ _)
  have low : A.card ≤ (goods I f).card :=
    card_le_card fun j hj => mem_filter.mpr ⟨ha hj,gf j hj⟩
  have gap := capacity u c d hm f fo best
  rcases core_table _ _ _ _ tl tu ul uu gg gap low hs with r|l
  · have lens : 1 ≤ A.card ∧ A.card ≤ I.card-u := by unfold rare at r;omega
    have count : (A ∪ B).card = 2*A.card := by rw [card_union_of_disjoint dab];omega
    have trace := Extract.peel_of_aligned incl ev (by omega) aw ac
    obtain ⟨V,sv,vc,cv,av,tr⟩ := trace.stop ac (I.card-u) (by omega) size ev
    obtain ⟨e,he,bad,ct⟩ := parity c d fo best
    exact hard I O u c d hm A ha B hb cab V (sv.trans w) vc cv av ac tr f fo fb gf p2 p3
      e he bad ct r (extras_mono eq (extras lens.1))
  · refine ⟨f,fo,l.trans ?_⟩
    have sb (k) := bonus_mono ha (show ∀ j ∈ A, f j = f j from fun _ _ => rfl) k
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (p2.trans (sb 2))) (p3.trans (sb 3)))) _

end Prep9

theorem by_extra (sharp : Strong9) (hard : Hard9) : Loose9 := by
  intro m I O u c d hm tl tu ul uu
  obtain ⟨W,_,A,ha,B,hb,vc,cab,hs,size,w,ev,aw,ac⟩ := extract_extra_even I O u c d hm
  rcases w with w|w
  · exact Prep9.oriented sharp hard u c d hm tl tu ul uu ha hb cab hs w vc size ev aw ac
  · apply Prep9.reverse_enough c.symm
    rw [union_comm] at w vc ac
    exact Prep9.oriented sharp hard u c.symm d.symm (by omega) (by omega) (by omega) ul uu
      hb ha cab.symm (by omega) w vc (by omega) ev aw ac

end PortFlow

/- Connect minority-port wins with distinct profitable sets of three inputs. -/
namespace PortFlow.Links

open Finset Swap

variable {m : ℕ}
variable {I O G : Finset (Fin m)} {a b c d : Fin m} {f h : Fin m → Fin m}

/-- The minority port of a good strand, relative to the parity of a bad strand. -/
def minor (a : Fin m) (f : Fin m → Fin m) (i : Fin m) :=
  if i.val%2 = a.val%2 then f i else i

def major (a : Fin m) (f : Fin m → Fin m) (i : Fin m) :=
  if i.val%2 = a.val%2 then i else f i

def V (G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m) := G.image (minor a f)

noncomputable def source (G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m) (x : Fin m) :=
  if hx : x ∈ V G a f then Classical.choose (mem_image.mp hx) else x

noncomputable def partner (G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m) :=
  major a f ∘ source G a f

noncomputable def base (G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m)
    (c : Fin m) (T : Finset (Fin m)) := insert c (T.image (partner G a f))

lemma source_spec {x : Fin m} (hx : x ∈ V G a f) :
    source G a f x ∈ G ∧ minor a f (source G a f x) = x := by
  rw [source,dif_pos hx]
  exact Classical.choose_spec (mem_image.mp hx)

lemma source_inj (G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m) :
    Set.InjOn (source G a f) (V G a f) := by
  intro x hx y hy eq
  exact (source_spec hx).2.symm.trans
    ((congrArg (minor a f) eq).trans (source_spec hy).2)

lemma ends {x : Fin m} (hx : x ∈ V G a f) :
    ({x,partner G a f x} : Finset (Fin m)) = {source G a f x,f (source G a f x)} := by
  have aux (i : Fin m) : ({minor a f i,major a f i} : Finset (Fin m)) = {i,f i} := by
    unfold minor major
    split
    · exact pair_comm _ _
    · rfl
  have e := aux (source G a f x)
  rw [(source_spec hx).2] at e
  exact e

lemma ports {T : Finset (Fin m)} (s : T ⊆ V G a f) :
    T ∪ T.image (partner G a f) =
      T.image (source G a f) ∪ (T.image (source G a f)).image f := by
  rw [image_image]
  ext z
  have hz : ∀ i ∈ T, (z = i ∨ partner G a f i = z) ↔
      (source G a f i = z ∨ f (source G a f i) = z) := by
    intro i hi
    have h := congrArg (fun X : Finset (Fin m) => z ∈ X) (ends (s hi))
    simpa only [mem_insert,mem_singleton,eq_comm (a:=z) (b:=partner G a f i),
      eq_comm (a:=z) (b:=source G a f i),eq_comm (a:=z) (b:=f (source G a f i))] using
      Iff.of_eq h
  rw [mem_union,mem_image,mem_union,mem_image,mem_image]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ : ∃ i ∈ T, z = i ∨ partner G a f i = z := by
      rcases h with h|⟨i,hi,he⟩
      · exact ⟨z,h,Or.inl rfl⟩
      · exact ⟨i,hi,Or.inr he⟩
    rcases (hz i hi).mp he with he|he
    · exact Or.inl ⟨i,hi,he⟩
    · exact Or.inr ⟨i,hi,he⟩
  · intro h
    obtain ⟨i,hi,he⟩ : ∃ i ∈ T, source G a f i = z ∨ f (source G a f i) = z := by
      rcases h with ⟨i,hi,he⟩|⟨i,hi,he⟩
      · exact ⟨i,hi,Or.inl he⟩
      · exact ⟨i,hi,Or.inr he⟩
    rcases (hz i hi).mpr he with he|he
    · exact Or.inl (he.symm ▸ hi)
    · exact Or.inr ⟨i,hi,he⟩

lemma goods_sub (I : Finset (Fin m)) (f : Fin m → Fin m) : goods I f ⊆ I :=
  filter_subset _ _

lemma bad (ha : a ∈ I) (na : a ∉ goods I f) : a.val%2 = (f a).val%2 :=
  by_contra fun ne => na (mem_filter.mpr ⟨ha,ne⟩)

/-- A winning pair of minority ports identifies a triple by taking its two
source inputs and adjoining one specified bad input. -/
noncomputable def tag (G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m)
    (c : Fin m) (T : Finset (Fin m)) := insert c (T.image (source G a f))

lemma source_sub {T : Finset (Fin m)} (s : T ⊆ V G a f) :
    T.image (source G a f) ⊆ G := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (source_spec (s hx)).1

lemma tag_inv (nc : c ∉ G) {T : Finset (Fin m)} (s : T ⊆ V G a f) :
    ((tag G a f c T).erase c).image (minor a f) = T := by
  have h : c ∉ T.image (source G a f) := fun e => nc (source_sub s e)
  rw [tag,erase_insert h,image_image]
  exact (image_congr (g := id) (fun i hi => (source_spec (s hi)).2)).trans image_id

def paid (I : Finset (Fin m)) (f : Fin m → Fin m) :=
  (I.powersetCard 3).filter (profit f)

lemma paid_sub (s : G ⊆ I) (eq : ∀ i ∈ G, h i = f i) :
    paid G f ⊆ paid I h := by
  intro T hT
  obtain ⟨hm,hp⟩ := mem_filter.mp hT
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hm
  have he : T.image h = T.image f := image_congr (fun i hi => eq i (sub hi))
  have hg : goods T h = goods T f := by
    apply filter_congr
    intro i hi
    rw [eq i (sub hi)]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans s,card⟩,?_⟩
  unfold profit
  rw [he,hg]
  exact hp

lemma tag_paid (s : G ⊆ I) (good : ∀ i ∈ G, i.val%2 ≠ (f i).val%2)
    (eq : ∀ i ∈ G, h i = f i)
    (hc : c ∈ I) (nc : c ∉ G) (bc : c.val%2 = (h c).val%2)
    {T : Finset (Fin m)} (hw : T ∈ wins (V G a f) (base G a f c) (h c)) :
    tag G a f c T ∈ paid I h := by
  obtain ⟨hm,hcost⟩ := mem_filter.mp hw
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hm
  let X := T.image (source G a f)
  have sx : X ⊆ G := source_sub sub
  have nx : c ∉ X := fun e => nc (sx e)
  have cx : X.card = 2 :=
    (card_image_of_injOn ((source_inj G a f).mono (fun i hi => sub hi))).trans card
  have ct : (insert c X).card = 3 := by rw [card_insert_of_notMem nx,cx]
  have hg : goods (insert c X) h = X := by
    unfold goods
    rw [filter_insert,if_neg (not_not.mpr bc)]
    exact filter_eq_self.mpr (fun i hi => by rw [eq i (sx hi)]; exact good i (sx hi))
  have he : X.image h = X.image f := image_congr (fun i hi => eq i (sx hi))
  have cu : T ∪ insert (h c) (base G a f c T) = insert c X ∪ (insert c X).image h := by
    rw [base, union_insert, union_insert, ports sub, image_insert, he, insert_union,
      union_insert, insert_comm]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hc,sx.trans s⟩,ct⟩,?_⟩
  change bill (T ∪ insert (h c) (base G a f c T)) ≤ 1 at hcost
  rw [cu] at hcost
  unfold profit tag
  change 2 + bill (insert c X ∪ (insert c X).image h) + (goods (insert c X) h).card % 2 ≤
    (insert c X).card
  rw [hg,cx,ct]
  omega

noncomputable def tagged (G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m)
    (c d : Fin m) := (wins (V G a f) (base G a f c) d).image (tag G a f c)

lemma tagged_count (nc : c ∉ G) :
    (tagged G a f c d).card = (wins (V G a f) (base G a f c) d).card := by
  apply card_image_of_injOn
  intro S hs T ht he
  have ss := (mem_powersetCard.mp (mem_filter.mp hs).1).1
  have st := (mem_powersetCard.mp (mem_filter.mp ht).1).1
  exact (tag_inv nc ss).symm.trans ((congrArg
    (fun X : Finset (Fin m) => (X.erase c).image (minor a f)) he).trans (tag_inv nc st))

lemma tagged_mem {U : Finset (Fin m)} (hu : U ∈ tagged G a f c d) :
    c ∈ U ∧ U ⊆ insert c G := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hu
  have st := (mem_powersetCard.mp (mem_filter.mp hT).1).1
  exact ⟨mem_insert_self _ _,insert_subset_insert c (source_sub st)⟩

lemma tagged_sub (s : G ⊆ I) (good : ∀ i ∈ G, i.val%2 ≠ (f i).val%2)
    (eq : ∀ i ∈ G, h i = f i)
    (hc : c ∈ I) (nc : c ∉ G) (bc : c.val%2 = (h c).val%2) :
    tagged G a f c (h c) ⊆ paid I h := by
  intro U hu
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hu
  exact tag_paid s good eq hc nc bc hT

lemma tagged_dis (nc : c ∉ G) :
    Disjoint (paid G f) (tagged G a f c d) := by
  apply disjoint_left.mpr
  intro U hp hw
  exact nc ((mem_powersetCard.mp (mem_filter.mp hp).1).1 (tagged_mem hw).1)

/-- Keep every winning triple of good inputs, then add the wins obtained
by adjoining one specified bad input. -/
lemma one_for (a : Fin m) (s : G ⊆ I) (good : ∀ i ∈ G, i.val%2 ≠ (f i).val%2)
    (eq : ∀ i ∈ G, h i = f i)
    (hc : c ∈ I) (nc : c ∉ G) (bc : c.val%2 = (h c).val%2) :
    bonus 3 G f + (wins (V G a f) (base G a f c) (h c)).card ≤ bonus 3 I h := by
  change (paid G f).card + _ ≤ (paid I h).card
  rw [← tagged_count nc,← card_union_of_disjoint (tagged_dis nc)]
  exact card_le_card (union_subset (paid_sub s eq) (tagged_sub s good eq hc nc bc))

/-- Two bad inputs give disjoint families, since a triple tagged by one
contains that input and all its other inputs lie in G. -/
lemma two_for (a : Fin m) (s : G ⊆ I) (good : ∀ i ∈ G, i.val%2 ≠ (f i).val%2)
    (eq : ∀ i ∈ G, h i = f i)
    (hc : c ∈ I) (nc : c ∉ G) (bc : c.val%2 = (h c).val%2)
    (hd : d ∈ I) (nd : d ∉ G) (bd : d.val%2 = (h d).val%2) (ne : c ≠ d) :
    bonus 3 G f + (wins (V G a f) (base G a f c) (h c)).card +
      (wins (V G a f) (base G a f d) (h d)).card ≤ bonus 3 I h := by
  have dis : Disjoint (paid G f ∪ tagged G a f c (h c)) (tagged G a f d (h d)) := by
    apply disjoint_union_left.mpr
    refine ⟨tagged_dis nd,disjoint_left.mpr ?_⟩
    intro U hc hd
    exact nc ((mem_insert.mp ((tagged_mem hd).2 (tagged_mem hc).1)).resolve_left ne)
  change (paid G f).card + _ + _ ≤ (paid I h).card
  rw [← tagged_count nc,← tagged_count nd,← card_union_of_disjoint (tagged_dis nc),
    ← card_union_of_disjoint dis]
  exact card_le_card (union_subset (union_subset (paid_sub s eq)
    (tagged_sub s good eq hc nc bc)) (tagged_sub s good eq hd nd bd))

lemma one (_map : I.image f = O) (_hc : I.card = O.card) (_hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) :
    let G := goods I f
    bonus 3 G f + (wins (V G a f) (base G a f a) (f a)).card ≤ bonus 3 I f :=
  one_for a (goods_sub _ _) (fun _ h => (mem_filter.mp h).2) (fun _ _ => rfl)
    ha na (bad ha na)

lemma two (_map : I.image f = O) (_hc : I.card = O.card) (_hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f) (ne : a ≠ b) :
    let G := goods I f
    bonus 3 G f + (wins (V G a f) (base G a f a) (f a)).card +
      (wins (V G a f) (base G a f b) (f b)).card ≤ bonus 3 I f :=
  two_for a (goods_sub _ _) (fun _ h => (mem_filter.mp h).2) (fun _ _ => rfl)
    ha na (bad ha na) hb nb (bad hb nb) ne

lemma image_mem (map : I.image f = O) {i : Fin m} (hi : i ∈ I) : f i ∈ O := by
  rw [← map]
  exact mem_image_of_mem f hi

lemma image_inj (map : I.image f = O) (hc : I.card = O.card) : Set.InjOn f I :=
  card_image_iff.mp (by rw [map,hc])

lemma pick_inj (map : I.image f = O) (hc : I.card = O.card) (hd : Disjoint I O)
    {p : Fin m → Fin m} (sel : ∀ i, p i = i ∨ p i = f i) : Set.InjOn p I := by
  intro i hi j hj eq
  rcases sel i with xi|xi <;> rcases sel j with xj|xj <;> rw [xi,xj] at eq
  · exact eq
  · exact (disjoint_left.mp hd hi (eq.symm ▸ image_mem map hj)).elim
  · exact (disjoint_left.mp hd hj (eq ▸ image_mem map hi)).elim
  · exact image_inj map hc hi hj eq

lemma minor_inj (a : Fin m) (map : I.image f = O) (hc : I.card = O.card)
    (hd : Disjoint I O) : Set.InjOn (minor a f) I :=
  pick_inj map hc hd (fun i => by unfold minor; split <;> simp)

lemma V_card (a : Fin m) (map : I.image f = O) (hc : I.card = O.card)
    (hd : Disjoint I O) (s : G ⊆ I) : (V G a f).card = G.card :=
  card_image_of_injOn ((minor_inj a map hc hd).mono (fun _ hi => s hi))

lemma partner_inj (a : Fin m) (map : I.image f = O) (hc : I.card = O.card)
    (hd : Disjoint I O) (s : G ⊆ I) : Set.InjOn (partner G a f) (V G a f) := by
  have p : Set.InjOn (major a f) I :=
    pick_inj map hc hd (fun i => by unfold major;split <;> simp)
  intro x hx y hy eq
  apply source_inj G a f hx hy
  exact p (s (source_spec hx).1) (s (source_spec hy).1) eq

lemma parity {x : Fin m} (hx : x ∈ V (goods I f) a f) :
    x.val%2 ≠ a.val%2 ∧ (partner (goods I f) a f x).val%2 = a.val%2 := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ goods I f, minor a f i = x ∧ major a f i = partner (goods I f) a f x :=
    ⟨_,(source_spec hx).1,(source_spec hx).2,rfl⟩
  have good : i.val%2 ≠ (f i).val%2 := (mem_filter.mp hi).2
  rw [← he.2,← he.1]
  unfold minor major
  split <;> omega

lemma unused (a : Fin m) (map : I.image f = O) (hc : I.card = O.card)
    (hd : Disjoint I O) (hc' : c ∈ I) (nc : c ∉ goods I f) :
    let G := goods I f
    c ∉ (V G a f).image (partner G a f) ∧ f c ∉ (V G a f).image (partner G a f) := by
  have e := (ports (a := a) (f := f) (G := goods I f) Subset.rfl)
  have s := source_sub (a := a) (f := f) (G := goods I f) Subset.rfl
  let X := (V (goods I f) a f).image (source (goods I f) a f)
  have sub : X ⊆ I := s.trans (goods_sub _ _)
  have no : c ∉ X := fun hi => nc (s hi)
  constructor
  · intro h
    rcases mem_union.mp (e ▸ mem_union_right (V (goods I f) a f) h :
        c ∈ X ∪ X.image f) with h|h
    · exact no h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact disjoint_left.mp hd hc' (image_mem map (sub hi))
  · intro h
    rcases mem_union.mp (e ▸ mem_union_right (V (goods I f) a f) h :
        f c ∈ X ∪ X.image f) with h|h
    · exact disjoint_left.mp hd (sub h) (image_mem map hc')
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact no ((image_inj map hc (sub hi) hc' eq) ▸ hi)

lemma valid (map : I.image f = O) (hc : I.card = O.card) (hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (par : a.val%2 = b.val%2) (hd' : d ∈ I) (nd : d ∉ goods I f)
    (par' : a.val%2 = d.val%2) :
    Valid (V (goods I f) a f) (f a) (f b) (base (goods I f) a f d) := by
  have ea := bad ha na
  have eb := bad hb nb
  have xa := unused a map hc hd ha na
  have xb := unused a map hc hd hb nb
  have xd := unused a map hc hd hd' nd
  refine valid_fixed _ _ (partner_inj a map hc hd (goods_sub I f)) ?_ (by omega)
    (by omega) ?_ xa.2 xb.2 xd.1 ?_ ?_
  · intro i hi
    rw [← ea]
    exact (parity hi).1
  · intro i hi
    rw [← ea]
    exact (parity hi).2
  · exact fun e => disjoint_left.mp hd hd' (e ▸ image_mem map ha)
  · exact fun e => disjoint_left.mp hd hd' (e ▸ image_mem map hb)

/-- Retain the good-strand face when exchanging the images of two bad inputs. -/
lemma two_swapped (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (ne : a ≠ b) (par : a.val%2 = b.val%2) :
    let G := goods I f
    bonus 3 G f + (wins (V G a f) (base G a f a) (f b)).card +
      (wins (V G a f) (base G a f b) (f a)).card ≤ bonus 3 I (f ∘ Equiv.swap a b) := by
  have ea := bad ha na
  have eb := bad hb nb
  let h := f ∘ Equiv.swap a b
  have A : h a = f b := by simp [h]
  have B : h b = f a := by simp [h]
  have same : ∀ i ∈ goods I f, h i = f i := by
    intro i hi
    have ia : i ≠ a := fun e => na (e ▸ hi)
    have ib : i ≠ b := fun e => nb (e ▸ hi)
    simp only [h,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ia ib]
  have H := two_for a (goods_sub I f) (fun _ hi => (mem_filter.mp hi).2)
    same ha na (by rw [A];omega) hb nb (by rw [B];omega) ne
  rw [A,B] at H
  exact H

/-- A swap pays for the crossing pairs, in addition to all wins on either
bad strand that survive the exchange. -/
theorem swap_output_shared (map : I.image f = O) (hc : I.card = O.card) (hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (ne : a ≠ b) (par : a.val%2 = b.val%2) :
    let G := goods I f
    let Z := V G a f
    let k := (Z.filter (gap (f a) (f b))).card
    bonus 3 G f + k*(Z.card-k) +
      (wins Z (base G a f a) (f a) ∩ wins Z (base G a f a) (f b)).card +
      (wins Z (base G a f b) (f a) ∩ wins Z (base G a f b) (f b)).card ≤
      max (bonus 3 I f) (bonus 3 I (f ∘ Equiv.swap a b)) := by
  have A := two map hc hd ha na hb nb ne
  have B := two_swapped ha na hb nb ne par
  have C := swap_count_shared (valid map hc hd ha na hb nb par ha na rfl)
    (valid map hc hd ha na hb nb par hb nb par)
  dsimp only at A B ⊢
  omega

theorem swap_output (map : I.image f = O) (hc : I.card = O.card) (hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (ne : a ≠ b) (par : a.val%2 = b.val%2) :
    let G := goods I f
    let Z := V G a f
    let k := (Z.filter (gap (f a) (f b))).card
    bonus 3 G f + k*(Z.card-k) ≤ max (bonus 3 I f) (bonus 3 I (f ∘ Equiv.swap a b)) := by
  have H := swap_output_shared map hc hd ha na hb nb ne par
  dsimp only at H ⊢
  omega

lemma valid_input (map : I.image f = O) (hc : I.card = O.card) (hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (par : a.val%2 = b.val%2) (hd' : d ∈ I) (nd : d ∉ goods I f)
    (par' : a.val%2 = d.val%2) :
    Valid (V (goods I f) a f) a b (base (goods I f) a f (f d)) := by
  have ed := bad hd' nd
  have xa := unused a map hc hd ha na
  have xb := unused a map hc hd hb nb
  have xd := unused a map hc hd hd' nd
  refine valid_fixed _ _ (partner_inj a map hc hd (goods_sub I f))
    (fun _ hi => (parity hi).1) par.symm (by omega) (fun _ hi => (parity hi).2)
    xa.1 xb.1 xd.2 ?_ ?_
  · exact fun e => disjoint_left.mp hd ha (e.symm ▸ image_mem map hd')
  · exact fun e => disjoint_left.mp hd hb (e.symm ▸ image_mem map hd')

lemma wins_comm (Z G : Finset (Fin m)) (a : Fin m) (f : Fin m → Fin m) (c d : Fin m) :
    wins Z (base G a f c) d = wins Z (base G a f d) c := by
  apply filter_congr
  intro T _
  rw [base,base,insert_comm d c]

/-- Equivalent estimate counting minority ports between the bad inputs
instead of their outputs. -/
theorem swap_input_shared (map : I.image f = O) (hc : I.card = O.card) (hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (ne : a ≠ b) (par : a.val%2 = b.val%2) :
    let G := goods I f
    let Z := V G a f
    let k := (Z.filter (gap a b)).card
    bonus 3 G f + k*(Z.card-k) +
      (wins Z (base G a f (f a)) a ∩ wins Z (base G a f (f a)) b).card +
      (wins Z (base G a f (f b)) a ∩ wins Z (base G a f (f b)) b).card ≤
      max (bonus 3 I f) (bonus 3 I (f ∘ Equiv.swap a b)) := by
  have A := two map hc hd ha na hb nb ne
  have B := two_swapped ha na hb nb ne par
  have C := swap_count_shared (valid_input map hc hd ha na hb nb par ha na rfl)
    (valid_input map hc hd ha na hb nb par hb nb par)
  dsimp only at A B ⊢
  rw [wins_comm _ _ _ _ a (f a),wins_comm _ _ _ _ b (f b)] at A
  rw [wins_comm _ _ _ _ a (f b),wins_comm _ _ _ _ b (f a)] at B
  omega

theorem swap_input (map : I.image f = O) (hc : I.card = O.card) (hd : Disjoint I O)
    (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (ne : a ≠ b) (par : a.val%2 = b.val%2) :
    let G := goods I f
    let Z := V G a f
    let k := (Z.filter (gap a b)).card
    bonus 3 G f + k*(Z.card-k) ≤ max (bonus 3 I f) (bonus 3 I (f ∘ Equiv.swap a b)) := by
  have H := swap_input_shared map hc hd ha na hb nb ne par
  dsimp only at H ⊢
  omega

/-- If all bad strands have one parity, the projected minority ports
are exactly the active positions with the other parity. -/
lemma V_eq (map : I.image f = O)
    (all : ∀ i ∈ I, i ∉ goods I f → i.val%2 = a.val%2) :
    V (goods I f) a f = (I ∪ O).filter (fun i => i.val%2 ≠ a.val%2) := by
  ext x
  constructor
  · intro hx
    refine mem_filter.mpr ⟨?_,(parity hx).1⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have mem := goods_sub I f hi
    unfold minor
    split
    · exact mem_union_right _ (image_mem map mem)
    · exact mem_union_left _ mem
  · intro hx
    obtain ⟨h,par⟩ := mem_filter.mp hx
    rcases mem_union.mp h with h|h
    · have hgood : x ∈ goods I f := by_contra (fun h' => par (all x h h'))
      exact mem_image.mpr ⟨x,hgood,if_neg par⟩
    · rw [← map] at h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hgood : i ∈ goods I f := by
        by_contra h'
        exact par ((bad hi h').symm.trans (all i hi h'))
      have diff : i.val%2 ≠ (f i).val%2 := (mem_filter.mp hgood).2
      exact mem_image.mpr ⟨i,hgood,if_pos (show i.val%2 = a.val%2 by omega)⟩

lemma swap_map (map : I.image f = O) (ha : a ∈ I) (hb : b ∈ I) :
    I.image (f ∘ Equiv.swap a b) = O := by
  have perm : I.image (Equiv.swap a b) = I := by
    have s : I.image (Equiv.swap a b) ⊆ I := by
      rw [image_subset_iff]
      intro i hi
      rw [show Equiv.swap a b i = _ from Equiv.swap_apply_def a b i]
      split_ifs <;> assumption
    exact eq_of_subset_of_card_le s (card_image_of_injective _ (Equiv.swap a b).injective).ge
  rw [← image_image,perm,map]

lemma swap_goods (ha : a ∈ I) (na : a ∉ goods I f) (hb : b ∈ I) (nb : b ∉ goods I f)
    (par : a.val%2 = b.val%2) :
    goods I (f ∘ Equiv.swap a b) = goods I f := by
  have ea := bad ha na
  have eb := bad hb nb
  apply filter_congr
  intro i _
  by_cases ia : i = a
  · rw [ia,Function.comp_apply,Equiv.swap_apply_left]
    omega
  by_cases ib : i = b
  · rw [ib,Function.comp_apply,Equiv.swap_apply_right]
    omega
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ia ib]

end PortFlow.Links

/- In a cyclically alternating even word, two distinct ports of one
parity have opposite-parity separators on both arcs. Three such ports
admit a swap splitting at least two marked positions on each side. -/

namespace PortFlow.Slots
open Finset Swap
variable {m : ℕ} {a b c : Fin m}

def Wide (V : Finset (Fin m)) (a b : Fin m) : Prop :=
  2 ≤ (V.filter (gap a b)).card ∧ (V.filter (gap a b)).card + 2 ≤ V.card

lemma flip (V : Finset (Fin m)) (a b : Fin m) :
    V.filter (gap a b) = V.filter (gap b a) := by
  apply filter_congr
  intro _ _
  exact or_comm

lemma wide_swap (V : Finset (Fin m)) (a b : Fin m) :
    Wide V a b ↔ Wide V b a := by
  unfold Wide
  rw [flip V a b]

lemma inside (W : Finset (Fin m)) (al : Tight.Aligned W false)
    (ha : a ∈ W) (hb : b ∈ W) (same : a.val%2 = b.val%2) (lt : a < b) :
    ∃ x ∈ W, a < x ∧ x < b ∧ x.val%2 ≠ a.val%2 := by
  obtain ⟨x,hx,ax,_,lo⟩ := Extract.right
    (show (W.filter (a < ·)).Nonempty from ⟨b,mem_filter.mpr ⟨hb,lt⟩⟩)
  have eq : W.filter (· < x) = insert a (W.filter (· < a)) := by
    ext i
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hi,ix⟩
      have n : ¬a < i := fun t => ix.not_ge (lo i hi t)
      by_cases v : i = a
      · exact Or.inl v
      · exact Or.inr ⟨hi,by omega⟩
    · rintro (rfl|⟨hi,l⟩)
      · exact ⟨ha,ax⟩
      · exact ⟨hi,l.trans ax⟩
  have ap := al a ha
  have xp := al x hx
  rw [eq,card_insert_of_notMem (by simp)] at xp
  have xb := lo b hb lt
  exact ⟨x,hx,ax,by omega,by omega⟩

lemma outside (W : Finset (Fin m)) (ev : W.card%2 = 0) (al : Tight.Aligned W false)
    (ha : a ∈ W) (hb : b ∈ W) :
    ∃ x ∈ W, ¬gap a b x ∧ x.val%2 ≠ a.val%2 := by
  have ne : W.Nonempty := ⟨a,ha⟩
  by_cases e : a.val%2 = 0
  · let x := W.max' ne
    have hx : x ∈ W := W.max'_mem ne
    have high (i) (hi : i ∈ W) : i ≤ x := W.le_max' i hi
    have eq : W.filter (· < x) = W.erase x := by
      ext i
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.2.ne,h.1⟩,fun h => ⟨h.2,lt_of_le_of_ne (high i h.2) h.1⟩⟩
    have xp := al x hx
    rw [eq,card_erase_of_mem hx,Bool.toNat_false,zero_add] at xp
    have pos := card_pos.mpr ne
    have ax := high a ha
    have bx := high b hb
    exact ⟨x,hx,by unfold gap; omega,by omega⟩
  · let x := W.min' ne
    have hx : x ∈ W := W.min'_mem ne
    have low (i) (hi : i ∈ W) : x ≤ i := W.min'_le i hi
    have eq : W.filter (· < x) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi => (low i hi).not_gt)
    have xp := al x hx
    rw [eq,card_empty,Bool.toNat_false,zero_add] at xp
    have xa := low a ha
    have xb := low b hb
    exact ⟨x,hx,by unfold gap; omega,by omega⟩

lemma two (W V : Finset (Fin m)) (e : ℕ)
    (ev : W.card%2 = 0) (al : Tight.Aligned W false)
    (sub : W.filter (fun x => x.val%2 ≠ e) ⊆ V)
    {a b : Fin m} (ha : a ∈ W) (hb : b ∈ W)
    (pa : a.val%2 = e) (pb : b.val%2 = e) (ne : a ≠ b) :
    1 ≤ (V.filter (gap a b)).card ∧ (V.filter (gap a b)).card < V.card := by
  constructor
  · apply card_pos.mpr
    rcases lt_or_gt_of_ne ne with h|h
    · obtain ⟨x,hx,ax,xb,k⟩ := inside W al ha hb (pa.trans pb.symm) h
      exact ⟨x,mem_filter.mpr ⟨sub (mem_filter.mpr ⟨hx,by omega⟩),Or.inl ⟨ax,xb⟩⟩⟩
    · obtain ⟨x,hx,bx,xa,k⟩ := inside W al hb ha (pb.trans pa.symm) h
      exact ⟨x,mem_filter.mpr ⟨sub (mem_filter.mpr ⟨hx,by omega⟩),Or.inr ⟨bx,xa⟩⟩⟩
  · obtain ⟨x,hx,nx,k⟩ := outside W ev al ha hb
    have xv : x ∈ V := sub (mem_filter.mpr ⟨hx,by omega⟩)
    exact card_lt_card ⟨filter_subset _ _,fun h => nx (mem_filter.mp (h xv)).2⟩

/-- The two inner intervals are disjoint and cover the outer interval,
except possibly for b itself. There is no requirement that b be outside V. -/
lemma between (V : Finset (Fin m)) (ab : a < b) (bc : b < c) :
    (V.filter (gap a b)).card + (V.filter (gap b c)).card ≤ (V.filter (gap a c)).card ∧
    (V.filter (gap a c)).card ≤ (V.filter (gap a b)).card + (V.filter (gap b c)).card + 1 := by
  have d : Disjoint (V.filter (gap a b)) (V.filter (gap b c)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have l := (mem_filter.mp hi).2
    have r := (mem_filter.mp hj).2
    unfold gap at *
    omega
  rw [← card_union_of_disjoint d]
  constructor
  · apply card_le_card
    intro i hi
    simp only [mem_union,mem_filter,gap] at hi ⊢
    exact ⟨hi.elim And.left And.left,by omega⟩
  · refine le_trans ?_ (card_insert_le b _)
    apply card_le_card
    intro i hi
    obtain ⟨u,t⟩ := mem_filter.mp hi
    simp only [mem_insert,mem_union,mem_filter,u,true_and,gap]
    unfold gap at t
    omega

lemma ordered (V : Finset (Fin m)) (size : 6 ≤ V.card)
    (ab : a < b) (bc : b < c)
    (l : 1 ≤ (V.filter (gap a b)).card)
    (r : 1 ≤ (V.filter (gap b c)).card)
    (h : (V.filter (gap a c)).card < V.card) :
    Wide V a b ∨ Wide V a c ∨ Wide V b c := by
  have := between V ab bc
  unfold Wide
  omega

lemma three (W V : Finset (Fin m)) (e : ℕ)
    (ev : W.card%2 = 0) (al : Tight.Aligned W false)
    (sub : W.filter (fun x => x.val%2 ≠ e) ⊆ V) (size : 6 ≤ V.card)
    {a b c : Fin m} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (pa : a.val%2 = e) (pb : b.val%2 = e) (pc : c.val%2 = e)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Wide V a b ∨ Wide V a c ∨ Wide V b c := by
  have abc {i j k : Fin m} (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W)
      (pi : i.val%2 = e) (pj : j.val%2 = e) (pk : k.val%2 = e)
      (ij : i < j) (jk : j < k) :
      Wide V i j ∨ Wide V i k ∨ Wide V j k :=
    ordered V size ij jk (two W V e ev al sub hi hj pi pj ij.ne).1
      (two W V e ev al sub hj hk pj pk jk.ne).1
      (two W V e ev al sub hi hk pi pk (ij.trans jk).ne).2
  have ba := wide_swap V b a
  have ca := wide_swap V c a
  have cb := wide_swap V c b
  rcases lt_or_gt_of_ne ab with l|l
  · rcases lt_or_gt_of_ne bc with r|r
    · exact abc ha hb hc pa pb pc l r
    · rcases lt_or_gt_of_ne ac with t|t
      · rcases abc ha hc hb pa pc pb t r with h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (cb.mp h))
      · rcases abc hc ha hb pc pa pb t l with h|h|h
        · exact Or.inr (Or.inl (ca.mp h))
        · exact Or.inr (Or.inr (cb.mp h))
        · exact Or.inl h
  · rcases lt_or_gt_of_ne ac with r|r
    · rcases abc hb ha hc pb pa pc l r with h|h|h
      · exact Or.inl (ba.mp h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rcases lt_or_gt_of_ne bc with t|t
      · rcases abc hb hc ha pb pc pa t r with h|h|h
        · exact Or.inr (Or.inr h)
        · exact Or.inl (ba.mp h)
        · exact Or.inr (Or.inl (ca.mp h))
      · rcases abc hc hb ha pc pb pa t l with h|h|h
        · exact Or.inr (Or.inr (cb.mp h))
        · exact Or.inr (Or.inl (ca.mp h))
        · exact Or.inl (ba.mp h)

end PortFlow.Slots

namespace PortFlow.Slots
open Finset Swap
variable {m : ℕ} {V : Finset (Fin m)} {a b : Fin m}

lemma split_product {k n r : ℕ} (left : r ≤ k) (right : k+r ≤ n) :
    r*(n-r) ≤ k*(n-k) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le left
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le right
  have e : n-r = r+x+y := by omega
  have eq : n-k = r+y := by omega
  rw [e,eq,hx,Nat.add_mul,Nat.mul_add r (r+x),Nat.mul_add r r y,Nat.mul_add x,
    Nat.mul_add r r x,Nat.mul_comm x r]
  omega

lemma Wide.product (wide : Wide V a b) :
    2*(V.card-2) ≤ (V.filter (gap a b)).card * (V.card - (V.filter (gap a b)).card) :=
  split_product wide.1 wide.2

lemma product
    (h : 1 ≤ (V.filter (gap a b)).card ∧ (V.filter (gap a b)).card < V.card) :
    V.card-1 ≤ (V.filter (gap a b)).card * (V.card - (V.filter (gap a b)).card) := by
  simpa only [one_mul] using split_product h.1 h.2

/-- If the swap splits off a single minority position then deleting
that position places both outputs in one slot of the reduced word. -/
lemma narrow
    (h : 1 ≤ (V.filter (gap a b)).card ∧ (V.filter (gap a b)).card < V.card)
    (nw : ¬ Wide V a b) :
    ∃ c ∈ V, ∀ x ∈ V.erase c, ∀ y ∈ V.erase c, gap a b x ↔ gap a b y := by
  unfold Wide at nw
  by_cases l : (V.filter (gap a b)).card = 1
  · obtain ⟨c,hc⟩ := card_eq_one.mp l
    have cv := (mem_filter.mp (show c ∈ V.filter (gap a b) by rw [hc];simp)).1
    have off (i) (hi : i ∈ V.erase c) : ¬gap a b i := by
      obtain ⟨ne,u⟩ := mem_erase.mp hi
      intro t
      have w := mem_filter.mpr (show i ∈ V ∧ gap a b i from ⟨u,t⟩)
      exact ne (mem_singleton.mp (hc ▸ w))
    exact ⟨c,cv,fun x hx y hy => iff_of_false (off x hx) (off y hy)⟩
  · have eq := card_filter_add_card_filter_not (s := V) (gap a b)
    obtain ⟨c,hc⟩ := card_eq_one.mp
      (show (V.filter (fun i => ¬gap a b i)).card = 1 by omega)
    have cv := (mem_filter.mp (show c ∈ V.filter (fun i => ¬gap a b i) by rw [hc];simp)).1
    have on' (i) (hi : i ∈ V.erase c) : gap a b i := by
      obtain ⟨ne,u⟩ := mem_erase.mp hi
      by_contra t
      have w : i ∈ V.filter (fun i => ¬gap a b i) := mem_filter.mpr ⟨u,t⟩
      exact ne (mem_singleton.mp (hc ▸ w))
    exact ⟨c,cv,fun x hx y hy => iff_of_true (on' x hx) (on' y hy)⟩

end PortFlow.Slots

namespace PortFlow.Nine
open Finset
variable {m : ℕ} {I O A B : Finset (Fin m)} {e u : ℕ} {f k : Fin m → Fin m} {a b x y : Fin m}

def low (S : Finset (Fin m)) (e : ℕ) := S.filter fun x => x.val%2 ≠ e
def high (S : Finset (Fin m)) (e : ℕ) := S.filter fun x => x.val%2 = e
lemma hlo (S : Finset (Fin m)) (e : ℕ) :
    (high S e).card + (low S e).card = S.card :=
  card_filter_add_card_filter_not (s := S) (fun x => x.val%2 = e)

structure Partial (I O : Finset (Fin m)) (e : ℕ) (f : Fin m → Fin m) : Prop where
  eq : I.card = O.card
  dis : Disjoint I O
  onto : I.image f = O
  maj : ∀ i ∈ I, i.val%2 = (f i).val%2 → i.val%2 = e

lemma Partial.inj (h : Partial I O e f) : Set.InjOn f I :=
  card_image_iff.mp (h.onto ▸ h.eq.symm)
lemma Partial.out (h : Partial I O e f) (hx : x ∈ I) : f x ∈ O :=
  h.onto ▸ mem_image_of_mem f hx

lemma splitLow (d : Disjoint I O) (e : ℕ) :
    (low (I ∪ O) e).card = (low I e).card + (low O e).card := by
  unfold low
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) d)]

lemma Partial.count (h : Partial I O e f) (he : e < 2) :
    (goods I f).card = (low (I ∪ O) e).card := by
  let R := I.filter fun i => (f i).val%2 ≠ e
  have t : R.image f = low O e := by
    rw [low,← h.onto,filter_image]
  have cr : (low O e).card = R.card := by
    rw [← t,card_image_of_injOn (h.inj.mono (fun i hi => (mem_filter.mp hi).1))]
  have r : goods I f = low I e ∪ R := by
    ext i
    simp only [low,R,goods,mem_filter,mem_union]
    constructor
    · rintro ⟨hi,o⟩
      by_cases t : i.val%2 = e
      · exact Or.inr ⟨hi,by omega⟩
      · exact Or.inl ⟨hi,t⟩
    · rintro (⟨hi,o⟩|⟨hi,o⟩)
      · exact ⟨hi,fun q => o (h.maj _ hi q)⟩
      · exact ⟨hi,fun q => o (q.symm.trans (h.maj _ hi q))⟩
  have d : Disjoint (low I e) R := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hi,ni⟩ := mem_filter.mp hi
    have nj := (mem_filter.mp hj).2
    exact ni (h.maj i hi (by omega))
  rw [splitLow h.dis,cr,r,card_union_of_disjoint d]

lemma low_diff (ha : A ⊆ I) (e : ℕ) :
    (low (I \ A) e).card + (low A e).card = (low I e).card := by
  unfold low
  rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) sdiff_disjoint),
    ← filter_union,sdiff_union_of_subset ha]

lemma Partial.extend (p : Partial A B e f) (ha : A ⊆ I) (hb : B ⊆ O)
    (eq : I.card = O.card) (dis : Disjoint I O) (he : e < 2)
    (room : (low (I ∪ O) e).card + A.card ≤ I.card + (goods A f).card) :
    ∃ k, Partial I O e k ∧ ∀ x ∈ A, k x = f x := by
  have ce : (I \ A).card = (O \ B).card := by
    rw [card_sdiff_of_subset ha,card_sdiff_of_subset hb,eq,p.eq]
  obtain ⟨b,be,best⟩ := leftover ce
  have dd : Disjoint (I \ A) (O \ B) := Disjoint.mono sdiff_subset sdiff_subset dis
  have bound : (low ((I \ A) ∪ (O \ B)) e).card ≤ (I \ A).card := by
    rw [p.count he,splitLow dis,splitLow p.dis] at room
    have ta := low_diff ha e
    have tb := low_diff hb e
    rw [splitLow dd,card_sdiff_of_subset ha]
    omega
  have bm (i) (hi : i ∈ I \ A) (bi : i.val%2 = (b i).val%2) : i.val%2 = e := by
    by_contra ne
    have q : Partial (I \ A) (O \ B) (i.val%2) b :=
      ⟨ce,dd,be,fun j hj bj => best j hj bj i hi bi⟩
    have t := q.count (by omega)
    have change : low ((I \ A) ∪ (O \ B)) (i.val%2) = high ((I \ A) ∪ (O \ B)) e := by
      apply filter_congr
      intro j _
      omega
    rw [change] at t
    have t' := hlo ((I \ A) ∪ (O \ B)) e
    rw [card_union_of_disjoint dd] at t'
    have strict : goods (I \ A) b ⊂ I \ A :=
      (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨i,hi,fun h => (mem_filter.mp h).2 bi⟩
    have := card_lt_card strict
    omega
  let k := fun x => if x ∈ A then f x else b x
  have ke (j) (hj : j ∈ A) : k j = f j := if_pos hj
  refine ⟨k,⟨eq,dis,?_,?_⟩,ke⟩
  · have la : A.image k = B := (image_congr ke).trans p.onto
    have lb : (I \ A).image k = O \ B :=
      (image_congr fun j hj => show k j = b j from if_neg (mem_sdiff.mp hj).2).trans be
    conv_lhs => rw [← sdiff_union_of_subset ha]
    rw [image_union,lb,la,sdiff_union_of_subset hb]
  · intro j hj nj
    by_cases t : j ∈ A
    · rw [ke j t] at nj
      exact p.maj j t nj
    · rw [show k j = b j from if_neg t] at nj
      exact bm j (mem_sdiff.mpr ⟨hj,t⟩) nj

lemma Partial.add (p : Partial A B e f) (nx : x ∉ A) (ny : y ∉ B)
    (d : Disjoint (insert x A) (insert y B)) (px : x.val%2 = e) :
    ∃ k, Partial (insert x A) (insert y B) e k ∧
      (∀ i ∈ A, k i = f i) ∧ k x = y ∧
      (goods (insert x A) k).card + (if y.val%2 = e then 1 else 0) = (goods A f).card + 1 := by
  let k := fun i => if i = x then y else f i
  have ke (i) (hi : i ∈ A) : k i = f i := if_neg (fun h : i = x => nx (h ▸ hi))
  have eq : k x = y := if_pos rfl
  refine ⟨k,⟨?_,d,?_,?_⟩,ke,eq,?_⟩
  · rw [card_insert_of_notMem nx,card_insert_of_notMem ny,p.eq]
  · rw [image_insert,eq,image_congr ke,p.onto]
  · intro i hi ni
    rcases mem_insert.mp hi with rfl|t
    · exact px
    · rw [ke _ t] at ni
      exact p.maj _ t ni
  · have gh : goods A k = goods A f := filter_congr fun i hi => by rw [ke i hi]
    unfold goods at *
    rw [filter_insert,gh,px,eq]
    by_cases hy : y.val%2 = e
    · simp [hy]
    · rw [if_pos (Ne.symm hy),if_neg hy,card_insert_of_notMem (fun h => nx (mem_filter.mp h).1)]

structure Fix (I O A : Finset (Fin m)) (e : ℕ) (f k : Fin m → Fin m) : Prop
  extends Partial I O e k where
  keep : ∀ i ∈ A, k i = f i

structure Setup (I O A B : Finset (Fin m)) (e : ℕ) (f : Fin m → Fin m) : Prop where
  core : Partial A B e f
  good : ∀ i ∈ A, i.val%2 ≠ (f i).val%2
  left : A ⊆ I
  right : B ⊆ O
  eq : I.card = O.card
  dis : Disjoint I O
  he : e < 2

variable {c z : Fin m}
def extra (I A : Finset (Fin m)) (e : ℕ) := high (I \ A) e
lemma extra_sub (h : x ∈ extra I A e) : x ∈ I := (mem_sdiff.mp (mem_filter.mp h).1).1
lemma extra_out (h : x ∈ extra I A e) : x ∉ A := (mem_sdiff.mp (mem_filter.mp h).1).2
lemma extra_par (h : x ∈ extra I A e) : x.val%2 = e := (mem_filter.mp h).2

lemma Setup.gc (h : Setup I O A B e f) : goods A f = A := filter_eq_self.mpr h.good
lemma Setup.lc (h : Setup I O A B e f) : (low (A ∪ B) e).card = A.card :=
  (h.core.count h.he).symm.trans (congrArg card h.gc)

lemma Setup.pick2 (h : Setup I O A B e f) (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (hx : x ∈ extra I A e) (hy : y ∈ extra O B e)
    (ha : a ∈ extra I A e) (hb : b ∈ extra O B e)
    (ax : a ≠ x) (by0 : b ≠ y) :
    ∃ k, Fix I O A e f k ∧ k x = y ∧ k a = b := by
  have s0 := insert_subset_iff.mpr ⟨extra_sub hx,h.left⟩
  have nx0 : x ∉ A := by
    exact extra_out hx
  have r0 := insert_subset_iff.mpr ⟨extra_sub hy,h.right⟩
  have ny0 : y ∉ B := by
    exact extra_out hy
  obtain ⟨g0,hg0,e0,p0,t0⟩ := h.core.add nx0 ny0 (Disjoint.mono s0 r0 h.dis) (extra_par hx)
  rw [if_pos (extra_par hy),h.gc] at t0
  have s1 := insert_subset_iff.mpr ⟨extra_sub ha,s0⟩
  have na0 : a ∉ insert x (A) := by
    simp only [mem_insert,ax,extra_out ha,or_self,not_false_eq_true]
  have r1 := insert_subset_iff.mpr ⟨extra_sub hb,r0⟩
  have nb0 : b ∉ insert y (B) := by
    simp only [mem_insert,by0,extra_out hb,or_self,not_false_eq_true]
  obtain ⟨g1,hg1,e1,p1,t1⟩ := hg0.add na0 nb0 (Disjoint.mono s1 r1 h.dis) (extra_par ha)
  rw [if_pos (extra_par hb)] at t1
  obtain ⟨k,hk,ek⟩ := hg1.extend s1 r1 h.eq h.dis h.he (by rw [card_insert_of_notMem na0,card_insert_of_notMem nx0];omega)
  refine ⟨k,⟨hk,fun i hi => (ek i (mem_insert_of_mem (mem_insert_of_mem hi))).trans ((e1 i (mem_insert_of_mem hi)).trans (e0 i hi))⟩,?_,?_⟩
  · exact (ek x (mem_insert_of_mem (mem_insert_self _ _))).trans ((e1 x (mem_insert_self _ _)).trans (p0))
  · exact (ek a (mem_insert_self _ _)).trans (p1)

lemma Setup.pick2aux (h : Setup I O A B e f) (lt : (low (I ∪ O) e).card + 1 ≤ I.card)
    (hx : x ∈ extra I A e) (hy : y ∈ extra O B e)
    (ha : a ∈ extra I A e) (hz : z ∈ O \ B) (nz : z.val%2 ≠ e)
    (ax : a ≠ x)  :
    ∃ k, Fix I O A e f k ∧ k x = y ∧ k a = z := by
  have s0 := insert_subset_iff.mpr ⟨extra_sub hx,h.left⟩
  have nx0 : x ∉ A := by
    exact extra_out hx
  have r0 := insert_subset_iff.mpr ⟨extra_sub hy,h.right⟩
  have ny0 : y ∉ B := by
    exact extra_out hy
  obtain ⟨g0,hg0,e0,p0,t0⟩ := h.core.add nx0 ny0 (Disjoint.mono s0 r0 h.dis) (extra_par hx)
  rw [if_pos (extra_par hy),h.gc] at t0
  have s1 := insert_subset_iff.mpr ⟨extra_sub ha,s0⟩
  have na0 : a ∉ insert x (A) := by
    simp only [mem_insert,ax,extra_out ha,or_self,not_false_eq_true]
  have r1 := insert_subset_iff.mpr ⟨(mem_sdiff.mp hz).1,r0⟩
  have nz0 : z ∉ insert y (B) := by
    have zy : z ≠ y := fun l => nz (l.symm ▸ extra_par hy)
    simp only [mem_insert,zy,(mem_sdiff.mp hz).2,or_self,not_false_eq_true]
  obtain ⟨g1,hg1,e1,p1,t1⟩ := hg0.add na0 nz0 (Disjoint.mono s1 r1 h.dis) (extra_par ha)
  rw [if_neg nz] at t1
  obtain ⟨k,hk,ek⟩ := hg1.extend s1 r1 h.eq h.dis h.he (by rw [card_insert_of_notMem na0,card_insert_of_notMem nx0];omega)
  refine ⟨k,⟨hk,fun i hi => (ek i (mem_insert_of_mem (mem_insert_of_mem hi))).trans ((e1 i (mem_insert_of_mem hi)).trans (e0 i hi))⟩,?_,?_⟩
  · exact (ek x (mem_insert_of_mem (mem_insert_self _ _))).trans ((e1 x (mem_insert_self _ _)).trans (p0))
  · exact (ek a (mem_insert_self _ _)).trans (p1)

lemma Setup.pick3aux (h : Setup I O A B e f) (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (hx : x ∈ extra I A e) (hy : y ∈ extra O B e)
    (ha : a ∈ extra I A e) (hb : b ∈ extra O B e)
    (hc : c ∈ extra I A e) (hz : z ∈ O \ B) (nz : z.val%2 ≠ e)
    (ax : a ≠ x) (cx : c ≠ x) (ca : c ≠ a) (by0 : b ≠ y)   :
    ∃ k, Fix I O A e f k ∧ k x = y ∧ k a = b ∧ k c = z := by
  have s0 := insert_subset_iff.mpr ⟨extra_sub hx,h.left⟩
  have nx0 : x ∉ A := by
    exact extra_out hx
  have r0 := insert_subset_iff.mpr ⟨extra_sub hy,h.right⟩
  have ny0 : y ∉ B := by
    exact extra_out hy
  obtain ⟨g0,hg0,e0,p0,t0⟩ := h.core.add nx0 ny0 (Disjoint.mono s0 r0 h.dis) (extra_par hx)
  rw [if_pos (extra_par hy),h.gc] at t0
  have s1 := insert_subset_iff.mpr ⟨extra_sub ha,s0⟩
  have na0 : a ∉ insert x (A) := by
    simp only [mem_insert,ax,extra_out ha,or_self,not_false_eq_true]
  have r1 := insert_subset_iff.mpr ⟨extra_sub hb,r0⟩
  have nb0 : b ∉ insert y (B) := by
    simp only [mem_insert,by0,extra_out hb,or_self,not_false_eq_true]
  obtain ⟨g1,hg1,e1,p1,t1⟩ := hg0.add na0 nb0 (Disjoint.mono s1 r1 h.dis) (extra_par ha)
  rw [if_pos (extra_par hb)] at t1
  have s2 := insert_subset_iff.mpr ⟨extra_sub hc,s1⟩
  have nc0 : c ∉ insert a (insert x (A)) := by
    simp only [mem_insert,cx,ca,extra_out hc,or_self,not_false_eq_true]
  have r2 := insert_subset_iff.mpr ⟨(mem_sdiff.mp hz).1,r1⟩
  have nz0 : z ∉ insert b (insert y (B)) := by
    have zy : z ≠ y := fun l => nz (l.symm ▸ extra_par hy)
    have zb : z ≠ b := fun l => nz (l.symm ▸ extra_par hb)
    simp only [mem_insert,zy,zb,(mem_sdiff.mp hz).2,or_self,not_false_eq_true]
  obtain ⟨g2,hg2,e2,p2,t2⟩ := hg1.add nc0 nz0 (Disjoint.mono s2 r2 h.dis) (extra_par hc)
  rw [if_neg nz] at t2
  obtain ⟨k,hk,ek⟩ := hg2.extend s2 r2 h.eq h.dis h.he (by rw [card_insert_of_notMem nc0,card_insert_of_notMem na0,card_insert_of_notMem nx0];omega)
  refine ⟨k,⟨hk,fun i hi => (ek i (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hi)))).trans ((e2 i (mem_insert_of_mem (mem_insert_of_mem hi))).trans ((e1 i (mem_insert_of_mem hi)).trans (e0 i hi)))⟩,?_,?_,?_⟩
  · exact (ek x (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))).trans ((e2 x (mem_insert_of_mem (mem_insert_self _ _))).trans ((e1 x (mem_insert_self _ _)).trans (p0)))
  · exact (ek a (mem_insert_of_mem (mem_insert_self _ _))).trans ((e2 a (mem_insert_self _ _)).trans (p1))
  · exact (ek c (mem_insert_self _ _)).trans (p2)

end PortFlow.Nine

/- Joint use of the input and output separations. A reduced family of
wins that survives an output swap adds to the full output crossing count. -/

namespace PortFlow.Nine

open Finset Swap Links

variable {m : ℕ} {I O A G Z W : Finset (Fin m)} {e : ℕ}
  {f k : Fin m → Fin m} {x a y b : Fin m}

def separated (V : Finset (Fin m)) (a b : Fin m) :=
  1 ≤ (V.filter (Swap.gap a b)).card ∧ (V.filter (Swap.gap a b)).card < V.card

/-- On the reduced minority set W the two outputs are in the same slot.
Consequently either input can be counted against the same fixed output y,
and these wins are common to both full output assignments. -/
lemma joint_reduced (sub : W ⊆ Z) (sep : separated W x a)
    (same : ∀ i ∈ W, ∀ j ∈ W, gap y b i ↔ gap y b j)
    (vx : Valid Z y b (base G x k x))
    (va : Valid Z y b (base G x k a))
    (inpt : Valid Z x a (base G x k y)) :
    W.card - 1 ≤
      (wins Z (base G x k x) y ∩ wins Z (base G x k x) b).card +
      (wins Z (base G x k a) y ∩ wins Z (base G x k a) b).card := by
  have v : Valid W x a (base G x k y) :=
    fun i hi j hj ne => inpt i (sub hi) j (sub hj) ne
  have cross := (Slots.product sep).trans (Swap.count v)
  rw [wins_comm W G x k y x, wins_comm W G x k y a] at cross
  exact cross.trans (Nat.add_le_add (card_le_card (wins_reduced vx sub same))
    (card_le_card (wins_reduced va sub same)))

/-- Allow an arbitrary reduced minority set, without needing to identify
which of the two full output assignments attains the lower bound. -/
theorem joint_subset (p : Fix I O A e f k)
    (hx : x ∈ extra I A e) (ha : a ∈ extra I A e)
    (ex : (k x).val%2 = e) (ea : (k a).val%2 = e) (ne : x ≠ a)
    (sub : W ⊆ low (I ∪ O) e) (hsep : separated W x a)
    (out : separated (low (I ∪ O) e) (k x) (k a))
    (same : ∀ i ∈ W, ∀ j ∈ W, gap (k x) (k a) i ↔ gap (k x) (k a) j) :
    bonus 3 (goods I k) k + ((low (I ∪ O) e).card - 1) + (W.card - 1) ≤
      max (bonus 3 I k) (bonus 3 I (k ∘ Equiv.swap x a)) := by
  have ix := extra_sub hx
  have ia := extra_sub ha
  have xp := extra_par hx
  have ap := extra_par ha
  have nx : x ∉ goods I k := fun h => (mem_filter.mp h).2 (xp.trans ex.symm)
  have na : a ∉ goods I k := fun h => (mem_filter.mp h).2 (ap.trans ea.symm)
  have par : x.val%2 = a.val%2 := xp.trans ap.symm
  have proj : V (goods I k) x k = low (I ∪ O) e := by
    rw [V_eq (a:=x) p.onto (fun i hi ni => (p.maj i hi (bad hi ni)).trans xp.symm)]
    rw [xp]
    rfl
  have vx := valid p.onto p.eq p.dis ix nx ia na par ix nx rfl
  have va := valid p.onto p.eq p.dis ix nx ia na par ia na par
  have vi := valid_input p.onto p.eq p.dis ix nx ia na par ix nx rfl
  have bound := swap_output_shared p.onto p.eq p.dis ix nx ia na ne par
  dsimp only at bound
  rw [proj] at vx va vi bound
  have full := Slots.product out
  have reduced := joint_reduced sub hsep same vx va vi
  omega

theorem joint (p : Fix I O A e f k) (hx : x ∈ extra I A e) (ha : a ∈ extra I A e)
    (ex : (k x).val%2 = e) (ea : (k a).val%2 = e) (ne : x ≠ a) (c : Fin m)
    (hsep : separated ((low (I ∪ O) e).erase c) x a)
    (out : separated (low (I ∪ O) e) (k x) (k a))
    (same : ∀ i ∈ (low (I ∪ O) e).erase c, ∀ j ∈ (low (I ∪ O) e).erase c,
      Swap.gap (k x) (k a) i ↔ Swap.gap (k x) (k a) j) :
    bonus 3 (goods I k) k + ((low (I ∪ O) e).card - 1) + ((low (I ∪ O) e).card - 2) ≤
      max (bonus 3 I k) (bonus 3 I (k ∘ Equiv.swap x a)) := by
  have bound := joint_subset p hx ha ex ea ne (erase_subset _ _) hsep out same
  by_cases h : c ∈ low (I ∪ O) e
  · rw [card_erase_of_mem h] at bound
    omega
  · rw [erase_eq_of_notMem h] at bound
    omega

end PortFlow.Nine

/- Count spare output ports on an alternating extension of the balanced core. -/

namespace PortFlow.Nine
open Finset

variable {m : ℕ} {I O A B W : Finset (Fin m)} {e u : ℕ} {f : Fin m → Fin m}
  {x y b : Fin m}

def spare (W A B : Finset (Fin m)) := W \ (A ∪ B)

structure Stock (I O A B W : Finset (Fin m)) (e u : ℕ) (f : Fin m → Fin m) : Prop
    extends Setup I O A B e f where
  wsub : W ⊆ A ∪ O
  csub : A ∪ B ⊆ W
  size : W.card = 2*(I.card-u)
  align : Tight.Aligned W false
  pair : Tight.Aligned (A ∪ B) false
  plus : SharpExtras A B f

namespace Stock

variable (s : Stock I O A B W e u f)
include s

lemma ws : W ⊆ I ∪ O := s.wsub.trans (union_subset_union s.left Subset.rfl)

lemma ls : low W e ⊆ low (I ∪ O) e :=
  filter_subset_filter _ s.ws

lemma ev : W.card % 2 = 0 := by rw [s.size]; omega

lemma spare_out (h : x ∈ spare W A B) : x ∈ O \ B := by
  obtain ⟨hx,nx⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨(mem_union.mp (s.wsub hx)).resolve_left
    (fun ha => nx (mem_union_left _ ha)),fun hb => nx (mem_union_right _ hb)⟩

lemma yout (h : x ∈ high (spare W A B) e) : x ∈ extra O B e :=
  mem_filter.mpr ⟨s.spare_out (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma ysep (h : y ∈ high (spare W A B) e) (h' : b ∈ high (spare W A B) e)
    (ne : y ≠ b) : separated (low (I ∪ O) e) y b :=
  Slots.two W _ e s.ev s.align s.ls
    (mem_sdiff.mp (mem_filter.mp h).1).1 (mem_sdiff.mp (mem_filter.mp h').1).1
    (mem_filter.mp h).2 (mem_filter.mp h').2 ne

lemma hs : (A ∪ B).card = 2*A.card := by
  rw [card_union_of_disjoint s.core.dis,← s.core.eq]
  omega

/-- Alternation identifies the parity of a surviving position with its rank.
Even and odd ranks are equinumerous because the length is even. -/
lemma low_size : (low W e).card = I.card-u := by
  have even : (high W 0).card = I.card-u := by
    have t : high W 0 = W.filter (fun i => Swap.rank W i % 2 = 0) := by
      apply filter_congr
      intro i hi
      have h := s.align i hi
      rw [Bool.toNat_false,zero_add] at h
      rw [h]
      rfl
    rw [t,Swap.rank_even,s.size]
    omega
  by_cases ez : e = 0
  · rw [ez]
    have := hlo W 0
    have := s.size
    omega
  · have h : low W e = high W 0 := by
      apply filter_congr
      intro i _
      have := s.he
      omega
    rw [h,even]

/-- Each spare output of either parity has a counterpart of the other
parity, since both the surviving word and its core are balanced. -/
lemma spare_count :
    (high (spare W A B) e).card + A.card = I.card-u ∧
    (low (spare W A B) e).card + A.card = I.card-u := by
  have w := low_diff s.csub e
  rw [s.low_size,s.toSetup.lc] at w
  have len : (spare W A B).card = W.card - (A ∪ B).card :=
    card_sdiff_of_subset s.csub
  have both := hlo (spare W A B) e
  rw [len,s.size,s.hs] at both
  change (low (spare W A B) e).card + A.card = I.card-u at w
  omega

/-- Outside the core, the two direction counts differ only by the
number of minority positions available on the opposite side. -/
lemma extra_counts :
    (extra I A e).card + (low (I ∪ O) e).card = I.card + (low (O \ B) e).card ∧
    (extra O B e).card + (low (I ∪ O) e).card = I.card + (low (I \ A) e).card := by
  have L := hlo (I \ A) e
  have R := hlo (O \ B) e
  rw [card_sdiff_of_subset s.left] at L
  rw [card_sdiff_of_subset s.right] at R
  have h := s.toSetup.lc
  rw [splitLow s.core.dis] at h
  have la := low_diff s.left e
  have lb := low_diff s.right e
  have sizeA := card_le_card s.left
  have eq := s.eq
  have core := s.core.eq
  unfold extra
  rw [splitLow s.dis]
  omega

lemma stock :
    (high (spare W A B) e).card + A.card = I.card-u ∧
    (extra I A e).card + (low (I ∪ O) e).card ≥ I.card + (high (spare W A B) e).card ∧
    (extra O B e).card + (low (I ∪ O) e).card ≥ I.card := by
  obtain ⟨hi,lo⟩ := s.spare_count
  obtain ⟨left,right⟩ := s.extra_counts
  have sub : low (spare W A B) e ⊆ low (O \ B) e :=
    filter_subset_filter _ (fun _ hx => s.spare_out hx)
  have := card_le_card sub
  omega

end Stock
end PortFlow.Nine

/- Lift core auxiliary pairs to wins of a full pairing, with either of
two designated bad outputs. The reference and fixed input may coincide. -/
namespace PortFlow.Nine
open Finset Swap Links
variable {m : ℕ} {I O A B : Finset (Fin m)} {e : ℕ}
  {f k : Fin m → Fin m} {x a : Fin m}

lemma aux_low (p : Fix I O A e f k) (hx : x ∈ extra I A e) :
    Links.V (goods I k) x k = low (I ∪ O) e := by
  have xp := extra_par hx
  rw [V_eq (a:=x) p.onto (fun i hi ni => (p.maj i hi (bad hi ni)).trans xp.symm)]
  rw [xp];rfl

lemma aux_valid (p : Fix I O A e f k)
    (hx : x ∈ extra I A e) (ha : a ∈ extra I A e)
    (ex : (k x).val%2 = e) (ea : (k a).val%2 = e) :
    Valid (low (I ∪ O) e) (k x) (k a) (base (goods I k) x k a) := by
  have nx : x ∉ goods I k := fun h => (mem_filter.mp h).2 ((extra_par hx).trans ex.symm)
  have na : a ∉ goods I k := fun h => (mem_filter.mp h).2 ((extra_par ha).trans ea.symm)
  have pa := (extra_par hx).trans (extra_par ha).symm
  rw [← aux_low p hx]
  exact valid p.onto p.eq p.dis (extra_sub hx) nx (extra_sub ha) na pa (extra_sub ha) na pa

lemma aux_partner (p : Fix I O A e f k) (x : Fin m) {i : Fin m}
    (h : i ∈ goods I k) :
    partner (goods I k) x k (minor x k i) = major x k i := by
  have mv : minor x k i ∈ V (goods I k) x k := mem_image_of_mem (minor x k) h
  obtain ⟨u,v⟩ := source_spec mv
  have r := minor_inj x p.onto p.eq p.dis (goods_sub I k u) (goods_sub I k h) v
  rw [partner,Function.comp_apply,r]

lemma aux_member (s : Setup I O A B e f) (p : Fix I O A e f k)
    {i : Fin m} (hi : i ∈ A) : i ∈ goods I k :=
  mem_filter.mpr ⟨s.left hi,by rw [p.keep i hi];exact s.good i hi⟩

lemma aux_wins_y (s : Setup I O A B e f) (p : Fix I O A e f k)
    (hx : x ∈ extra I A e) (ha : a ∈ extra I A e)
    (ex : (k x).val%2 = e) (ea : (k a).val%2 = e)
    (v : Fin m) (hv : v ∈ extra I A e)
    (z : Fin m) (hz : z ∈ O \ B) (nz : z.val%2 ≠ e) (ev : k v = z)
    (W : Finset (Fin m)) (sw : W ⊆ low (I ∪ O) e) (zw : z ∈ W)
    (same : ∀ i ∈ W, Swap.gap a v i ↔ Swap.gap a v z)
    (y : Fin m) (hy : y = k a ∨ y = k x) :
    ((Core9.rewards A f y z).filter (fun i => Links.minor x k i ∈ W)).card ≤
      (Swap.wins W (Links.base (goods I k) x k a) y).card := by
  have ok : Valid W y y (base (goods I k) x k a) := by
    intro i hi j hj ne
    obtain ⟨par,px,pa,sz,nx,na,mj⟩ := aux_valid p hx ha ex ea i (sw hi) j (sw hj) ne
    rcases hy with rfl|rfl
    · exact ⟨par,pa,pa,sz,na,na,mj⟩
    · exact ⟨par,px,px,sz,nx,nx,mj⟩
  have gz : v ∈ goods I k := mem_filter.mpr
    ⟨extra_sub hv,by rw [ev,extra_par hv]; exact nz.symm⟩
  have vz : minor x k v = z := by
    rw [minor,if_pos ((extra_par hv).trans (extra_par hx).symm),ev]
  have zv : partner (goods I k) x k z = v := by
    rw [← vz,aux_partner p x gz,major,if_pos ((extra_par hv).trans (extra_par hx).symm)]
  have inj := minor_inj x p.onto p.eq p.dis
  have noz (i) (hi : i ∈ A) : minor x k i ≠ z := by
    by_cases il : i.val%2 = x.val%2
    · rw [minor,if_pos il,p.keep i hi]
      exact fun l => (mem_sdiff.mp hz).2 (l ▸ s.core.out hi)
    · rw [minor,if_neg il]
      exact fun l => disjoint_left.mp p.dis (s.left hi) (l.symm ▸ (mem_sdiff.mp hz).1)
  refine Core9.auxiliary_wins ok zw (inj.mono (fun i hi => s.left hi)) noz
    (e := major x k) ?_ ?_ same
  · intro i hi
    rw [← p.keep i hi]
    unfold minor major
    split
    · exact pair_comm _ _
    · rfl
  · intro i hi _
    rw [base,image_insert,image_singleton,aux_partner p x (aux_member s p hi),zv,
      pair_comm (major x k i) v]

end PortFlow.Nine

/- One extra triple is enough for the exceptional rows with one bad
strand. Pick a rewarding core strand first. Among three available inputs
of the majority parity, two agree on the single interval being tested. -/
namespace PortFlow.Nine
open Finset Swap
variable {m : ℕ} {I O A B : Finset (Fin m)} {e : ℕ} {f k : Fin m → Fin m}

lemma two_same {v z : Fin m} (nv : v.val%2 ≠ e) (nz : z.val%2 ≠ e)
    (size : 3 ≤ (extra I A e).card) :
    ∃ x ∈ extra I A e, ∃ a ∈ extra I A e, x ≠ a ∧ (gap x a v ↔ gap x a z) := by
  let test (x : Fin m) := decide (gap v z x)
  have large : (univ : Finset Bool).card < (extra I A e).card := by
    rw [show (univ : Finset Bool).card = 2 by decide];omega
  obtain ⟨x,hx,a,ha,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to large
    (f := test) (fun _ _ => mem_univ _)
  unfold test at same
  have eq : gap v z x ↔ gap v z a := by
    rw [← decide_eq_true_iff (p := gap v z x),← decide_eq_true_iff (p := gap v z a),same]
  have px := extra_par hx
  have pa := extra_par ha
  refine ⟨x,hx,a,ha,ne,?_⟩
  unfold gap at eq ⊢
  omega

lemma single_bonus (s : Setup I O A B e f) (hk : Fix I O A e f k)
    {i x a : Fin m} (hi : i ∈ A) (hx : x ∈ extra I A e) (ha : a ∈ extra I A e)
    (ne : x ≠ a) (bad : x.val%2 = (k x).val%2) (good : a.val%2 ≠ (k a).val%2)
    (cost : bill (({x,a,i} : Finset (Fin m)) ∪ ({x,a,i} : Finset (Fin m)).image k) ≤ 1) :
    bonus 3 A f + 1 ≤ bonus 3 I k := by
  have xi : x ≠ i := fun eq => extra_out hx (eq ▸ hi)
  have ai : a ≠ i := fun eq => extra_out ha (eq ▸ hi)
  have t : ({x,a,i} : Finset (Fin m)).card = 3 := by simp [ne,xi,ai]
  have sub : ({x,a,i} : Finset (Fin m)) ⊆ I :=
    insert_subset_iff.mpr ⟨extra_sub hx,insert_subset_iff.mpr ⟨extra_sub ha,
      singleton_subset_iff.mpr (s.left hi)⟩⟩
  have paid : ({x,a,i} : Finset (Fin m)) ∈ Links.paid I k := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,t⟩,?_⟩
    have gc : goods {x,a,i} k = {a,i} := by
      unfold goods
      rw [filter_insert,if_neg (not_not.mpr bad)]
      apply filter_eq_self.mpr
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact good
      · rw [hk.keep _ hi];exact s.good _ hi
    unfold profit
    rw [gc,t,show ({a,i} : Finset (Fin m)).card = 2 by simp [ai]]
    omega
  have strict : Links.paid A f ⊂ Links.paid I k := by
    refine (ssubset_iff_of_subset (Links.paid_sub s.left hk.keep)).mpr ⟨_,paid,?_⟩
    intro h
    exact extra_out hx ((mem_powersetCard.mp (mem_filter.mp h).1).1 (by simp))
  exact card_lt_card strict

theorem single (s : Setup I O A B e f) (lt : (low (I ∪ O) e).card < I.card)
    (size : 3 ≤ (extra I A e).card)
    (y : Fin m) (hy : y ∈ extra O B e) (z : Fin m) (hz : z ∈ O \ B) (nz : z.val%2 ≠ e)
    (rew : 1 ≤ (Core9.rewards A f y z).card) :
    ∃ k, Fix I O A e f k ∧ bonus 3 A f + 1 ≤ bonus 3 I k := by
  obtain ⟨i,hi⟩ := card_pos.mp rew
  obtain ⟨hi,zero⟩ := mem_filter.mp hi
  have gi := s.good i hi
  have py := extra_par hy
  have he := s.he
  have orient : ∃ v w : Fin m, v.val%2 ≠ e ∧ w.val%2 = e ∧
      ({i,f i} : Finset (Fin m)) = {v,w} := by
    by_cases ip : i.val%2 = e
    · exact ⟨f i,i,by omega,ip,pair_comm _ _⟩
    · exact ⟨i,f i,ip,by omega,rfl⟩
  obtain ⟨v,w,nv,pw,orient⟩ := orient
  have sub : ({v,w} : Finset (Fin m)) ⊆ A ∪ B := by
    rw [← orient]
    exact insert_subset_iff.mpr ⟨mem_union_left _ hi,
      singleton_subset_iff.mpr (mem_union_right _ (s.core.out hi))⟩
  have vc : v ∈ A ∪ B := sub (by simp)
  have wc : w ∈ A ∪ B := sub (by simp)
  have old (j : Fin m) (hj : j ∈ O \ B) : j ∉ A ∪ B := by
    obtain ⟨jo,jb⟩ := mem_sdiff.mp hj
    exact fun h => disjoint_left.mp s.dis (s.left ((mem_union.mp h).resolve_right jb)) jo
  have yw : y ≠ w := fun q => old y (mem_filter.mp hy).1 (q ▸ wc)
  have vz : v ≠ z := fun q => old z hz (q ▸ vc)
  have cancel (x) (hx : x ∈ extra I A e) : x ∉ ({y,w} : Finset (Fin m)) := by
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact disjoint_left.mp s.dis (extra_sub hx) (extra_sub hy)
    · have xc : x ∈ A ∪ B := (mem_singleton.mp h).symm ▸ wc
      exact disjoint_left.mp s.dis (extra_sub hx)
        (s.right ((mem_union.mp xc).resolve_left (extra_out hx)))
  obtain ⟨x,hx,a,ha,ne,same⟩ := two_same nv nz size
  have px := extra_par hx
  have pa := extra_par ha
  obtain ⟨k,hk,kx,ka⟩ := s.pick2aux lt hx hy ha hz nz ne.symm
  have maj : ∀ j ∈ ({y,w} : Finset (Fin m)), j.val%2 ≠ v.val%2 := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> omega
  have bill0 : bill {v,z,y,w} = 0 := by
    rw [orient] at zero
    rwa [show ({v,z,y,w} : Finset (Fin m)) = {y,z,v,w} by ext j; simp [or_left_comm]]
  have bill1 := (bill_cancel (by simp [yw]) (cancel x hx) (cancel a ha) ne vz
    (by omega) maj (by omega) (by omega) same).mpr bill0
  refine ⟨k,hk,single_bonus s hk hi hx ha ne (by rw [kx,px,py]) (by rw [ka,pa];exact nz.symm) ?_⟩
  have cover : ({x,a,i} : Finset (Fin m)) ∪ ({x,a,i} : Finset (Fin m)).image k =
      {v,z,x,a,y,w} := by
    rw [image_insert,image_insert,image_singleton,kx,ka,hk.keep _ hi]
    have eq : ({x,a,i} : Finset (Fin m)) ∪ {y,z,f i} = {x,a,y,z,i,f i} := by
      ext j
      simp [or_left_comm]
    rw [eq,orient]
    ext j
    simp [or_left_comm,or_comm]
  rwa [cover]

end PortFlow.Nine

namespace PortFlow.Nine
open Finset
variable {m : ℕ} {I O A B : Finset (Fin m)} {e u : ℕ} {f k : Fin m → Fin m} {a b x y : Fin m}

variable {V W : Finset (Fin m)} {c z : Fin m} {N : ℕ}

lemma twoPick {S : Finset (Fin m)} (h : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ a ∈ S, a ≠ x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx]; omega)
  exact ⟨x,hx,a,(mem_erase.mp ha).2,(mem_erase.mp ha).1⟩

lemma threePick {S : Finset (Fin m)} (h : 3 ≤ S.card) :
    ∃ x ∈ S, ∃ a ∈ S, ∃ c ∈ S, a ≠ x ∧ c ≠ x ∧ c ≠ a := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,ha,c,hc,ca⟩ := twoPick (show 2 ≤ (S.erase x).card by rw [card_erase_of_mem hx]; omega)
  exact ⟨x,hx,a,(mem_erase.mp ha).2,c,(mem_erase.mp hc).2,(mem_erase.mp ha).1,
    (mem_erase.mp hc).1,ca⟩

def Cap (I O A : Finset (Fin m)) (e : ℕ) (f : Fin m → Fin m) (N : ℕ) :=
  ∀ k, Fix I O A e f k → bonus 3 I k < N

lemma Fix.flip (p : Fix I O A e f k) (hx : x ∈ extra I A e) (ha : a ∈ extra I A e)
    : Fix I O A e f (k ∘ Equiv.swap x a) := by
  refine ⟨⟨p.eq,p.dis, Links.swap_map p.onto (extra_sub hx) (extra_sub ha),?_⟩,?_⟩
  · intro i hi ni
    by_cases ix : i = x
    · subst i;exact extra_par hx
    by_cases ia : i = a
    · subst i;exact extra_par ha
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ix ia] at ni
    exact p.maj _ hi ni
  · intro i hi
    have ix : i ≠ x := fun h => extra_out hx (h ▸ hi)
    have ia : i ≠ a := fun h => extra_out ha (h ▸ hi)
    simpa only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ix ia] using p.keep i hi

lemma Cap.max (lim : Cap I O A e f N) (p : Fix I O A e f k)
    (hx : x ∈ extra I A e) (ha : a ∈ extra I A e) :
    max (bonus 3 I k) (bonus 3 I (k ∘ Equiv.swap x a)) < N :=
  max_lt (lim k p) (lim _ (p.flip hx ha))

lemma Fix.proj (p : Fix I O A e f k) (hx : x ∈ extra I A e) :
    Links.V (goods I k) x k = low (I ∪ O) e := by
  rw [Links.V_eq (a:=x) p.onto
    (fun i hi ni => (p.maj i hi (Links.bad hi ni)).trans (extra_par hx).symm)]
  rw [extra_par hx];rfl

lemma Fix.more (p : Fix I O A e f k) (s : Setup I O A B e f) :
    bonus 3 A f ≤ bonus 3 (goods I k) k := by
  apply bonus_mono _ p.keep
  exact fun i hi => mem_filter.mpr ⟨s.left hi, by rw [p.keep _ hi];exact s.good _ hi⟩

lemma skip (hx : x ∈ extra I A e) (ex : (k x).val%2 = e) : x ∉ goods I k :=
  fun h => (mem_filter.mp h).2 ((extra_par hx).trans ex.symm)

def weigh (V : Finset (Fin m)) (x a : Fin m) :=
  (V.filter (Swap.gap x a)).card * (V.card - (V.filter (Swap.gap x a)).card)

lemma Cap.dual (lim : Cap I O A e f N) (s : Setup I O A B e f)
    (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (hx : x ∈ extra I A e) (hy : y ∈ extra O B e)
    (ha : a ∈ extra I A e) (hb : b ∈ extra O B e) (ne : x ≠ a) (ny : y ≠ b) :
    bonus 3 A f + weigh (low (I ∪ O) e) x a < N ∧
    bonus 3 A f + weigh (low (I ∪ O) e) y b < N := by
  obtain ⟨k,p,ex,ea⟩ := s.pick2 lt hx hy ha hb ne.symm ny.symm
  have nx := skip (k:=k) hx (ex ▸ extra_par hy)
  have na := skip (k:=k) ha (ea ▸ extra_par hb)
  have par := (extra_par hx).trans (extra_par ha).symm
  have l := Links.swap_input p.onto p.eq p.dis (extra_sub hx) nx (extra_sub ha) na ne par
  have r := Links.swap_output p.onto p.eq p.dis (extra_sub hx) nx (extra_sub ha) na ne par
  dsimp only at l r
  rw [p.proj hx] at l r
  rw [ex,ea] at r
  have q := lim.max p hx ha
  unfold weigh
  have := p.more s
  constructor <;> omega

def together (V S : Finset (Fin m)) :=
  ∀ x ∈ S, ∀ a ∈ S, ∀ i ∈ V, ∀ j ∈ V, Swap.gap x a i ↔ Swap.gap x a j

lemma gather {S : Finset (Fin m)}
    (h : ∀ x ∈ S, ∀ a ∈ S, x ≠ a → ¬separated V x a) : together V S := by
  intro x hx a ha i hi j hj
  by_cases ne : x = a
  · subst a;unfold Swap.gap;omega
  have same := h x hx a ha ne
  have agree (i) (hi : i ∈ V) (j) (hj : j ∈ V) (p : Swap.gap x a i) : Swap.gap x a j := by
    by_contra q
    have sub : (V.filter (Swap.gap x a)) ⊂ V :=
      (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨j,hj,fun h => q (mem_filter.mp h).2⟩
    exact same ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,p⟩⟩,card_lt_card sub⟩
  exact ⟨agree i hi j hj,agree j hj i hi⟩

lemma Cap.sides (lim : Cap I O A e f N) (s : Setup I O A B e f)
    (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (ins : 2 ≤ (extra I A e).card) (outs : 2 ≤ (extra O B e).card)
    (small : N ≤ bonus 3 A f + ((low (I ∪ O) e).card - 1)) :
    together (low (I ∪ O) e) (extra I A e) ∧ together (low (I ∪ O) e) (extra O B e) := by
  constructor
  · apply gather
    intro x hx a ha ne sep
    obtain ⟨y,hy,b,hb,by0⟩ := twoPick outs
    exact (not_lt_of_ge (small.trans (Nat.add_le_add_left (Slots.product sep) _)))
      (lim.dual s lt hx hy ha hb ne by0.symm).1
  · apply gather
    intro y hy b hb ne sep
    obtain ⟨x,hx,a,ha,ax⟩ := twoPick ins
    exact (not_lt_of_ge (small.trans (Nat.add_le_add_left (Slots.product sep) _)))
      (lim.dual s lt hx hy ha hb ax.symm ne).2

lemma Cap.boost (lim : Cap I O A e f N) (s : Setup I O A B e f)
    (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (ins : 3 ≤ (extra I A e).card)
    (hy : y ∈ extra O B e) (hb : b ∈ extra O B e) (by0 : b ≠ y)
    (hz : z ∈ O \ B) (nz : z.val%2 ≠ e)
    (sw : W ⊆ low (I ∪ O) e) (zw : z ∈ W)
    (allX : together W (extra I A e))
    (same : ∀ i ∈ W, ∀ j ∈ W, Swap.gap y b i ↔ Swap.gap y b j) :
    bonus 3 A f + weigh (low (I ∪ O) e) y b + 2*(Core9.rewards A f y z).card <
      N + 2*((low (I ∪ O) e).card - W.card) := by
  obtain ⟨x,hx,a,ha,v,hv,ax,vx,va⟩ := threePick ins
  obtain ⟨k,p,ex,ea,ev⟩ := s.pick3aux lt hx hy ha hb hv hz nz ax vx va by0
  have px : (k x).val%2 = e := ex ▸ extra_par hy
  have pa : (k a).val%2 = e := ea ▸ extra_par hb
  have nx := skip hx px
  have na := skip ha pa
  have par := (extra_par hx).trans (extra_par ha).symm
  have ix := extra_sub hx
  have ia := extra_sub ha
  have bound := Links.swap_output_shared p.onto p.eq p.dis ix nx ia na ax.symm par
  have valid := Links.valid p.onto p.eq p.dis ix nx ia na par ix nx rfl
  have valid' := Links.valid p.onto p.eq p.dis ix nx ia na par ia na par
  dsimp only at bound
  rw [p.proj hx,ex,ea] at bound valid valid'
  have up := lim.max p hx ha
  have left := (aux_wins_y s p hx hx px px v hv z hz nz ev W sw zw
    (fun i hi => allX x hx v hv i hi z zw) y (Or.inl ex.symm)).trans
      (card_le_card (Swap.wins_reduced valid sw same))
  have right := (aux_wins_y s p hx ha px pa v hv z hz nz ev W sw zw
    (fun i hi => allX a ha v hv i hi z zw) y (Or.inr ex.symm)).trans
      (card_le_card (Swap.wins_reduced valid' sw same))
  let R := Core9.rewards A f y z
  let o := Links.minor x k
  have l : (R.filter fun i => o i ∉ W).card ≤ ((low (I ∪ O) e) \ W).card := by
    apply card_le_card_of_injOn o
    · intro i hi
      obtain ⟨hi,ni⟩ := mem_filter.mp hi
      have ai : i ∈ A := (mem_filter.mp hi).1
      have gi : i ∈ goods I k := mem_filter.mpr ⟨s.left ai, by
        rw [p.keep i ai];exact s.good _ ai⟩
      refine mem_sdiff.mpr ⟨?_,ni⟩
      rw [← p.proj hx]
      exact mem_image_of_mem _ gi
    · exact (Links.minor_inj x p.onto p.eq p.dis).mono
        (fun _ hi => s.left (mem_filter.mp (mem_filter.mp hi).1).1)
  rw [card_sdiff_of_subset sw] at l
  have tot := card_filter_add_card_filter_not (s:=R) (fun i => o i ∈ W)
  have := p.more s
  unfold weigh
  unfold R o at l tot
  omega

end PortFlow.Nine

namespace PortFlow.Nine
open Finset
variable {m : ℕ} {I O A B : Finset (Fin m)} {e u : ℕ} {f k : Fin m → Fin m} {a b x y : Fin m}

variable {V W : Finset (Fin m)} {c z : Fin m} {N : ℕ}

def Want (A : Finset (Fin m)) (f : Fin m → Fin m) (y z : Fin m) :=
  1 ≤ (Core9.rewards A f y z).card ∧
    (A.card = 5 → 9 ≤ bonus 3 A f + 2*(Core9.rewards A f y z).card) ∧
    (A.card = 6 → 14 ≤ bonus 3 A f + 2*(Core9.rewards A f y z).card)

lemma Stock.aux (s : Stock I O A B W e u f) (P : Fin m → Prop)
    (h : ∃ i ∈ spare W A B, ∃ j ∈ spare W A B, Core9.Fits (A ∪ B) i j ∧ P i ∧ P j) :
    ∃ y ∈ high (spare W A B) e, ∃ z ∈ O \ B, z.val%2 ≠ e ∧ P z ∧ Want A f y z := by
  obtain ⟨i,hi,j,hj,fit,pi,pj⟩ := h
  have w := s.plus i j fit
  have he := s.he
  have ne := fit.2.1
  by_cases l : i.val%2 = e
  · exact ⟨i,mem_filter.mpr ⟨hi,l⟩,j,s.spare_out hj,by omega,pj,w⟩
  · rw [Core9.rewards_comm] at w
    exact ⟨j,mem_filter.mpr ⟨hj,by omega⟩,i,s.spare_out hi,l,pi,w⟩

lemma Stock.first (s : Stock I O A B W e u f) (en : A.card+1 ≤ I.card-u) :
    ∃ y ∈ extra O B e, ∃ z ∈ O \ B, z.val%2 ≠ e ∧ Want A f y z := by
  obtain ⟨i,hi,j,hj,hf,_⟩ := Core9.first_aux s.csub (by rw [s.size,s.hs];omega) s.pair s.align
  obtain ⟨y,hy,z,hz,nz,_,q⟩ := s.aux (fun _ => True) ⟨i,hi,j,hj,hf,trivial,trivial⟩
  exact ⟨y,s.yout hy,z,hz,nz,q⟩

lemma Cap.three (lim : Cap I O A e f N) (s : Stock I O A B W e u f)
    (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (ins : 2 ≤ (extra I A e).card)
    (g : 6 ≤ (low (I ∪ O) e).card)
    (outs : 3 ≤ (high (spare W A B) e).card) :
    bonus 3 A f + 2*((low (I ∪ O) e).card - 2) < N := by
  obtain ⟨x,hx,a,ha,ax⟩ := twoPick ins
  obtain ⟨y,hy,b,hb,c,hc,by0,cy,cb⟩ := threePick outs
  have out {i j} (hi : i ∈ high (spare W A B) e) (hj : j ∈ high (spare W A B) e)
      (ne : i ≠ j) (w : Slots.Wide (low (I ∪ O) e) i j) :
      bonus 3 A f + 2*((low (I ∪ O) e).card - 2) < N :=
    lt_of_le_of_lt (Nat.add_le_add_left w.product _)
      (lim.dual s.toSetup lt hx (s.yout hi) ha (s.yout hj) ax.symm ne).2
  have w {i} (hi : i ∈ high (spare W A B) e) : i ∈ W := (mem_sdiff.mp (mem_filter.mp hi).1).1
  rcases Slots.three W _ e s.ev s.align s.ls g (w hy) (w hb) (w hc) (mem_filter.mp hy).2
    (mem_filter.mp hb).2 (mem_filter.mp hc).2 by0.symm cy.symm cb.symm with q|q|q
  · exact out hy hb by0.symm q
  · exact out hy hc cy.symm q
  · exact out hb hc cb.symm q

lemma gather_contra (sep : separated V a b)
    (h : ∀ i ∈ V, ∀ j ∈ V, Swap.gap a b i ↔ Swap.gap a b j) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp sep.1
  obtain ⟨hi,p⟩ := mem_filter.mp hi
  have w := sep.2
  rw [filter_eq_self.mpr (fun j hj => (h i hi j hj).mp p)] at w
  exact (Nat.lt_irrefl _) w

lemma Cap.small (lim : Cap I O A e f N) (s : Stock I O A B W e u f)
    (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (ins : 3 ≤ (extra I A e).card) (outs : 2 ≤ (extra O B e).card)
    (en : A.card+1 ≤ I.card-u)
    (lowN : N ≤ bonus 3 A f + ((low (I ∪ O) e).card - 1))
    (size : A.card = 6 ∧ N ≤ 14 ∨ N ≤ bonus 3 A f + 2 ∨ A.card+2 ≤ I.card-u) :
    False := by
  obtain ⟨allX,allY⟩ := lim.sides s.toSetup lt (by omega) outs lowN
  by_cases many : A.card+2 ≤ I.card-u
  · have enough := s.stock.1
    obtain ⟨y,hy,b,hb,by0⟩ := twoPick (show 2 ≤ (high (spare W A B) e).card by omega)
    exact gather_contra (s.ysep hy hb by0.symm) (allY y (s.yout hy) b (s.yout hb))
  obtain ⟨y,hy,z,hz,nz,q⟩ := s.first en
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((extra O B e).erase y).card by rw [card_erase_of_mem hy];omega)
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have zw : z ∈ low (I ∪ O) e :=
    mem_filter.mpr ⟨mem_union_right _ (mem_sdiff.mp hz).1,nz⟩
  have more := lim.boost s.toSetup lt ins hy hb ne hz nz Subset.rfl zw allX (allY y hy b hb)
  have := q.1
  have := q.2.2
  omega

lemma Cap.special (lim : Cap I O A e f 13) (s : Stock I O A B W e u f)
    (lt : (low (I ∪ O) e).card + 2 ≤ I.card)
    (g : (low (I ∪ O) e).card = 7)
    (h : A.card = 5) (d : A.card+2 = I.card-u)
    (base : 5 ≤ bonus 3 A f) : False := by
  obtain ⟨count,ins,_⟩ := s.stock
  let Y := high (spare W A B) e
  let V := low (I ∪ O) e
  have size : Y.card = 2 := by unfold Y;omega
  obtain ⟨i,j,ne,t⟩ := card_eq_two.mp size
  have hi : i ∈ Y := by rw [t];simp
  have hj : j ∈ Y := by rw [t];simp
  have sep := s.ysep hi hj ne
  obtain ⟨x,hx,a,ha,ax⟩ := twoPick (show 2 ≤ (extra I A e).card by omega)
  have xsep : ¬Slots.Wide V i j := by
    intro w
    have gap : 2*((low (I ∪ O) e).card-2) ≤ weigh (low (I ∪ O) e) i j := w.product
    have p := (lim.dual s.toSetup lt hx (s.yout hi) ha (s.yout hj) ax.symm ne).2
    omega
  obtain ⟨c,hc,same⟩ := Slots.narrow sep xsep
  have allX : together (V.erase c) (extra I A e) := by
    apply gather
    intro l hl r hr lr split
    obtain ⟨k,p,li,rj⟩ := s.pick2 lt hl (s.yout hi) hr (s.yout hj) lr.symm ne.symm
    have ex : (k l).val%2 = e := li ▸ extra_par (s.yout hi)
    have ea : (k r).val%2 = e := rj ▸ extra_par (s.yout hj)
    have multi := joint p hl hr ex ea lr c split (by rw [li,rj];exact sep) (by rw [li,rj];exact same)
    have bound := lim.max p hl hr
    have := p.more s.toSetup
    omega
  obtain ⟨y,hy,z,hz,nz,zc,q⟩ := s.aux (· ≠ c)
    (Core9.avoid_aux s.csub (by rw [s.size,s.hs];omega) s.pair s.align c)
  have zw : z ∈ (low (I ∪ O) e).erase c :=
    mem_erase.mpr ⟨zc,mem_filter.mpr ⟨mem_union_right _ (mem_sdiff.mp hz).1,nz⟩⟩
  have choose : ∃ b ∈ Y, b ≠ y ∧ ∀ l ∈ V.erase c, ∀ r ∈ V.erase c,
      Swap.gap y b l ↔ Swap.gap y b r := by
    have hY : y ∈ Y := hy
    rw [t,mem_insert,mem_singleton] at hY
    rcases hY with rfl|rfl
    · exact ⟨j,hj,ne.symm,same⟩
    · refine ⟨i,hi,ne,fun l hl r hr => ?_⟩
      simpa only [Swap.gap,or_comm] using same l hl r hr
  obtain ⟨b,hb,by0,both⟩ := choose
  have more := lim.boost s.toSetup lt (by omega) (s.yout hy) (s.yout hb) by0
    hz nz (erase_subset _ _) zw allX both
  rw [card_erase_of_mem hc] at more
  have part : (low (I ∪ O) e).card-1 ≤ weigh (low (I ∪ O) e) y b :=
    Slots.product (s.ysep hy hb by0.symm)
  have := q.2.1 h
  omega

def tariff (t u g h : ℕ) :=
  (56*t+9 - (84*u + 5*pay g + 10*((9-t)*need2 h)))/10

theorem atlas (t u g h : ℕ) (r : rare t u g h) :
    let N := tariff t u g h
    6 ≤ g ∧ h+1 ≤ t-u ∧
      (g+1 = t ∧ h+2 ≤ t-u ∧ N ≤ need3 h + 1 ∨
      g+2 ≤ t ∧
        (N ≤ need3 h + (g-1) ∧ (h = 6 ∧ N ≤ 14 ∨ N ≤ need3 h + 2 ∨ h+2 ≤ t-u) ∨
         h+3 ≤ t-u ∧ N ≤ need3 h + 2*(g-2) ∨
         g = 7 ∧ h = 5 ∧ h+2 = t-u ∧ N = 13)) := by
  have bounds : t = 8 ∨ t = 9 := by unfold rare at r;omega
  have L : u = 2 ∨ u = 3 := by unfold rare at r;omega
  have M : g = 6 ∨ g = 7 ∨ g = 8 := by unfold rare at r;omega
  have H : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by unfold rare at r;omega
  rcases bounds with rfl|rfl <;> rcases L with rfl|rfl <;>
    rcases M with rfl|rfl|rfl <;> rcases H with rfl|rfl|rfl|rfl <;> revert r <;> decide +kernel

lemma Stock.break_cap (s : Stock I O A B W e u f)
    (r : rare I.card u (low (I ∪ O) e).card A.card)
    (tr : need3 A.card ≤ bonus 3 A f) :
    ¬Cap I O A e f (tariff I.card u (low (I ∪ O) e).card A.card) := by
  intro lim
  obtain ⟨count,ins,outs⟩ := s.stock
  obtain ⟨gs,en,t⟩ := atlas _ _ _ _ r
  rcases t with ⟨lg,s2,v⟩|⟨lt,v⟩
  · obtain ⟨y,hy,z,hz,nz,q⟩ := s.first en
    obtain ⟨k,p,t⟩ := single s.toSetup (by omega) (by omega) y hy z hz nz q.1
    have := lim k p
    omega
  rcases v with ⟨small,cases⟩|⟨enough,n⟩|⟨g,h,d,fee⟩
  · exact lim.small s lt (by omega) (by omega) en (by omega) (by omega)
  · have := lim.three s lt (by omega) gs (by omega)
    omega
  · rw [fee] at lim
    exact lim.special s lt g h d (by rw [h] at tr;exact tr)

theorem hard : Hard9 := by
  intro m I O u eq dis hm A ha B hb ab W wsub csub size al pair peel f fo ao good p2 p3 e he maj count r plus
  have core : Partial A B e f :=
    ⟨ab,Disjoint.mono ha hb dis,ao,fun i hi q => (good i hi q).elim⟩
  have s : Stock I O A B W e u f :=
    ⟨⟨core,good,ha,hb,eq,dis,he⟩,wsub,csub,size,al,pair,plus⟩
  rw [count] at r
  have ok := s.break_cap r p3
  unfold Cap at ok
  push Not at ok
  obtain ⟨k,p,bound⟩ := ok
  refine ⟨k,p.onto,?_⟩
  unfold Enough
  rw [p.count he]
  have low2 := Nat.mul_le_mul_left (9-I.card) (p2.trans (bonus_mono ha p.keep 2))
  unfold tariff at bound
  omega

theorem done : CycleRule 9 := by
  apply nineRoutes
  refine by_extra ?_ hard
  intro m A B c d h p a
  exact sharpBound A B c d h p a

end PortFlow.Nine

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1_H1_R1.H2 := by
  exact PortFlow.fromRule8 PortFlow.Nine.done
