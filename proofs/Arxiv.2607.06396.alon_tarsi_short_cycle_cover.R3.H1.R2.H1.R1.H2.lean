import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H1_R1
import Mathlib

/-! The odd components of the 2-factor are separated by cuts of odd
size at least eleven. We route an integral unit-capacity flow of value
eleven between them and propagate all 165 triples through its acyclic
support. Each triple gives four even subgraphs. Averaging the local
cost of these covers yields the length bound. No order restriction is
needed in this argument.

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
    simp only [ha,hb,if_false,sub_zero,sub_self,zero_sub,mul_one,mul_zero,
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

theorem fromRule10 (localPlan : CycleRule 11) :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H1_R1.H2 := by
  classical
  intro V _ _ G _ _ _ hc hyp hcuta
  obtain ⟨_,_,F,h,hF,ho⟩ := hyp
  obtain ⟨S,hs,he,hc',hb⟩ := avgMasks h hc hF ho (t:=10) (by decide)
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

def pairsOK {m : ℕ} (I O : Finset (Fin m)) (u : ℕ) (f : Fin m → Fin m) :=
  I.image f = O ∧ I.card ≤ (goods I f).card + u ∧
    (u = 0 → ∃ J : Finset (Finset (Fin m)), J ⊆ I.powersetCard 2 ∧ I.card - 1 ≤ J.card ∧
      ∀ T ∈ J, bill (T ∪ T.image f) = 0)

def PairRule : Prop :=
  ∀ {m : ℕ} (I O : Finset (Fin m)) (u : ℕ), I.card = O.card → Disjoint I O →
    m = 2 * (I.card + u) → ∃ f : Fin m → Fin m, pairsOK I O u f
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

/- A pairing of a saturated component, with a zero-bill witness for
each link between successive stages in the pairing construction. -/

namespace PortFlow
open Finset

namespace Saturated
variable {m : ℕ}

/-- The original parities alternate down the sorted remaining positions. -/
def Alternates (R : Finset (Fin m)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x < y → (∀ z ∈ R, x < z → z < y → False) →
    x.val % 2 ≠ y.val % 2

/-- The newly removed positions a,b occupy a single gap of R. -/
def Gap (R : Finset (Fin m)) (a b : Fin m) : Prop :=
  a < b ∧ ∀ z ∈ R, z < a ∨ b < z

lemma alternating_univ : Alternates (univ : Finset (Fin m)) := by
  intro x _ y _ hxy hgap
  have hs : y.val = x.val + 1 := by
    by_contra h
    exact hgap ⟨x.val + 1, by omega⟩ (mem_univ _)
      (by change x.val < x.val + 1; omega) (by change x.val + 1 < y.val; omega)
  omega

/-- A closest input-output pair has no surviving position between its ends. -/
lemma adjacent (I O : Finset (Fin m)) (hI : I.Nonempty) (hO : O.Nonempty)
    (hd : Disjoint I O) :
    ∃ x ∈ I, ∃ y ∈ O, Gap (I.erase x ∪ O.erase y) x y ∨
      Gap (I.erase x ∪ O.erase y) y x := by
  obtain ⟨r, hr⟩ := hI
  obtain ⟨s, hs⟩ := hO
  let dist (p : Fin m × Fin m) := (p.1.val - p.2.val) + (p.2.val - p.1.val)
  obtain ⟨⟨x,y⟩, hmem, hmin⟩ := (I ×ˢ O).exists_min_image dist
    ⟨(r,s), mem_product.mpr ⟨hr,hs⟩⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hmem
  have hxy : x ≠ y := fun e => disjoint_left.mp hd hx (e.symm ▸ hy)
  have flank (z : Fin m) (hz : z ∈ I.erase x ∪ O.erase y) :
      (z < x ∧ z < y) ∨ (x < z ∧ y < z) := by
    rcases mem_union.mp hz with h | h
    · obtain ⟨hne, hi⟩ := mem_erase.mp h
      have hb := hmin (z,y) (mem_product.mpr ⟨hi,hy⟩)
      dsimp only [dist] at hb
      omega
    · obtain ⟨hne, ho⟩ := mem_erase.mp h
      have hb := hmin (x,z) (mem_product.mpr ⟨hx,ho⟩)
      dsimp only [dist] at hb
      omega
  refine ⟨x,hx,y,hy,?_⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact Or.inl ⟨h, fun z hz => (flank z hz).imp And.left And.right⟩
  · exact Or.inr ⟨h, fun z hz => (flank z hz).imp And.right And.left⟩

variable {R : Finset (Fin m)} {a b : Fin m}

lemma removed_pair (hg : Gap R a b) (hs : Alternates (insert a (insert b R))) :
    a.val % 2 ≠ b.val % 2 := by
  apply hs a (by simp) b (by simp) hg.1
  intro z hz hl hr
  simp only [mem_insert] at hz
  rcases hz with h | h | h
  · exact hl.ne h.symm
  · exact hr.ne h
  · have := hg.2 z h
    omega

/-- Erasing two adjacent positions preserves alternation. -/
lemma drop (hg : Gap R a b) (hs : Alternates (insert a (insert b R))) :
    Alternates R := by
  intro x hx y hy hxy hgap
  have hx' : x ∈ insert a (insert b R) := by simp [hx]
  have hy' : y ∈ insert a (insert b R) := by simp [hy]
  have h₁ := hg.1
  have h₂ := hg.2 x hx
  have h₃ := hg.2 y hy
  by_cases hcross : x < a ∧ b < y
  · have hxa : x.val % 2 ≠ a.val % 2 := by
      apply hs x hx' a (by simp) hcross.1
      intro z hz hl hr
      simp only [mem_insert] at hz
      rcases hz with h | h | h
      · exact hr.ne h
      · omega
      · exact hgap z h hl (by omega)
    have hby : b.val % 2 ≠ y.val % 2 := by
      apply hs b (by simp) y hy' hcross.2
      intro z hz hl hr
      simp only [mem_insert] at hz
      rcases hz with h | h | h
      · omega
      · exact hl.ne h.symm
      · exact hgap z h (by omega) hr
    have := removed_pair hg hs
    omega
  · apply hs x hx' y hy' hxy
    intro z hz hl hr
    simp only [mem_insert] at hz
    rcases hz with h | h | h
    · omega
    · omega
    · exact hgap z h hl hr

/-- A position nearest the gap gives an alternating quartet with its
partner, whichever side of the gap contains that partner. -/
lemma link (hg : Gap R a b) (hs : Alternates (insert a (insert b R)))
    (hne : R.Nonempty) :
    ∃ z ∈ R, ∀ w ∈ R, z.val % 2 ≠ w.val % 2 → bill {a,b,z,w} = 0 := by
  let dist (z : Fin m) := (a.val - z.val) + (z.val - a.val)
  obtain ⟨z,hz,hmin⟩ := R.exists_min_image dist hne
  have hz' : z ∈ insert a (insert b R) := by simp [hz]
  have hab := hg.1
  have pab := removed_pair hg hs
  refine ⟨z,hz,?_⟩
  rcases hg.2 z hz with hza | hbz
  · have outer (w : Fin m) (hw : w ∈ R) : w ≤ z ∨ b < w := by
      have h := hmin w hw
      have := hg.2 w hw
      dsimp only [dist] at h
      omega
    have pza : z.val % 2 ≠ a.val % 2 := by
      apply hs z hz' a (by simp) hza
      intro v hv hl hr
      simp only [mem_insert] at hv
      rcases hv with h | h | h
      · omega
      · omega
      · have := outer v h
        omega
    intro w hw pzw
    rcases outer w hw with hwz | hbw
    · have eqs : ({a,b,z,w} : Finset (Fin m)) = {w,z,a,b} := by
        ext v
        simp [or_left_comm, or_comm]
      rw [eqs]
      exact bill_zero w z a b (by omega) hza hab pzw.symm pza pab
    · have eqs : ({a,b,z,w} : Finset (Fin m)) = {z,a,b,w} := by
        ext v
        simp [or_left_comm]
      rw [eqs]
      exact bill_zero z a b w hza hab hbw pza pab (by omega)
  · have outer (w : Fin m) (hw : w ∈ R) : w < a ∨ z ≤ w := by
      have h := hmin w hw
      have := hg.2 w hw
      dsimp only [dist] at h
      omega
    have pbz : b.val % 2 ≠ z.val % 2 := by
      apply hs b (by simp) z hz' hbz
      intro v hv hl hr
      simp only [mem_insert] at hv
      rcases hv with h | h | h
      · omega
      · omega
      · have := outer v h
        omega
    intro w hw pzw
    rcases outer w hw with hwa | hzw
    · have eqs : ({a,b,z,w} : Finset (Fin m)) = {w,a,b,z} := by
        ext v
        simp [or_left_comm, or_comm]
      rw [eqs]
      exact bill_zero w a b z hwa hab hbz (by omega) pab pbz
    · exact bill_zero a b z w hab hbz (by omega) pab pbz pzw

variable {I O : Finset (Fin m)} {f : Fin m → Fin m}

/-- Convert the link into a witness indexed by an input, even when
the nearest surviving position is an output. -/
lemma bonus (hg : Gap (I ∪ O) a b) (hs : Alternates (insert a (insert b (I ∪ O))))
    (hmap : I.image f = O) (hgood : ∀ i ∈ I, i.val % 2 ≠ (f i).val % 2)
    (hne : I.Nonempty) : ∃ i ∈ I, bill {a,b,i,f i} = 0 := by
  obtain ⟨z, hz, hlink⟩ := link hg hs (hne.mono subset_union_left)
  rcases mem_union.mp hz with hz | hz
  · have hfz : f z ∈ O := hmap ▸ mem_image_of_mem f hz
    exact ⟨z, hz, hlink (f z) (mem_union_right I hfz) (hgood z hz)⟩
  · rw [← hmap] at hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    refine ⟨i, hi, ?_⟩
    rw [pair_comm i (f i)]
    exact hlink i (mem_union_left O hi) (hgood i hi).symm

/-- Reinsert one input-output pair. Old two-input witnesses survive,
and a fresh one uses the newly inserted input. -/
lemma extend (hx : a ∉ I)
    (hg : Gap (I ∪ O) a b ∨ Gap (I ∪ O) b a)
    (hs : Alternates (insert a (insert b (I ∪ O))))
    (hf : pairsOK I O 0 f) :
    ∃ g : Fin m → Fin m, pairsOK (insert a I) (insert b O) 0 g := by
  obtain ⟨hmap, hcount, hbonus⟩ := hf
  have good : ∀ i ∈ I, i.val % 2 ≠ (f i).val % 2 := by
    have heq : goods I f = I :=
      eq_of_subset_of_card_le (filter_subset _ I) (by simpa using hcount)
    exact filter_eq_self.mp heq
  have both : a.val % 2 ≠ b.val % 2 ∧
      (I.Nonempty → ∃ i ∈ I, bill {a,b,i,f i} = 0) := by
    rcases hg with h | h
    · exact ⟨removed_pair h hs, bonus h hs hmap good⟩
    · rw [insert_comm a b] at hs
      refine ⟨(removed_pair h hs).symm, fun hI => ?_⟩
      obtain ⟨i,hi,hzero⟩ := bonus h hs hmap good hI
      exact ⟨i,hi,by rw [insert_comm a b, hzero]⟩
  let g := fun i => if i = a then b else f i
  have ga : g a = b := by simp [g]
  have gi (i : Fin m) (hi : i ∈ I) : g i = f i := by
    have hia : i ≠ a := fun e => hx (e ▸ hi)
    exact if_neg hia
  have remap (T : Finset (Fin m)) (hT : T ⊆ I) : T.image g = T.image f :=
    image_congr (fun i hi => gi i (hT hi))
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [image_insert, ga, remap I Subset.rfl, hmap]
  · have hg' : goods (insert a I) g = insert a I := by
      apply filter_eq_self.mpr
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [ga]; exact both.1
      · rw [gi i hi]
        exact good i hi
    rw [hg']
    exact le_rfl
  · intro _
    obtain ⟨J, hJ, hc, hz⟩ := hbonus rfl
    have hJ' : J ⊆ (insert a I).powersetCard 2 := by
      intro T hT
      obtain ⟨sub, card⟩ := mem_powersetCard.mp (hJ hT)
      exact mem_powersetCard.mpr ⟨sub.trans (subset_insert _ _),card⟩
    have hz' : ∀ T ∈ J, bill (T ∪ T.image g) = 0 := by
      intro T hT
      rw [remap T (mem_powersetCard.mp (hJ hT)).1, hz T hT]
    rw [card_insert_of_notMem hx]
    by_cases hi : I.Nonempty
    · obtain ⟨i, him, hzero⟩ := both.2 hi
      have hne : a ≠ i := fun e => hx (e.symm ▸ him)
      have hnew : ({a,i} : Finset (Fin m)) ∉ J := by
        intro hj
        exact hx ((mem_powersetCard.mp (hJ hj)).1 (by simp))
      refine ⟨insert {a,i} J, insert_subset_iff.mpr ⟨?_, hJ'⟩, ?_, ?_⟩
      · exact mem_powersetCard.mpr ⟨by simp [him], by simp [hne]⟩
      · rw [card_insert_of_notMem hnew]
        omega
      · intro T hT
        rcases mem_insert.mp hT with rfl | ht
        · rw [image_insert, image_singleton, ga, gi i him]
          have hu : ({a,i} : Finset (Fin m)) ∪ {b,f i} = {a,b,i,f i} := by
            ext z
            simp [or_left_comm]
          rw [hu, hzero]
        · exact hz' _ ht
    · refine ⟨J, hJ', ?_, hz'⟩
      rw [not_nonempty_iff_eq_empty.mp hi, card_empty]
      omega

/-- The alternating property is the only positional invariant needed
to recurse on a proper subset of the original positions. -/
lemma construct (I O : Finset (Fin m)) (hc : I.card = O.card)
    (hd : Disjoint I O) (hs : Alternates (I ∪ O)) :
    ∃ f : Fin m → Fin m, pairsOK I O 0 f := by
  induction I using Finset.strongInductionOn generalizing O with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · have hO : O.Nonempty := card_pos.mp (hc ▸ card_pos.mpr hI)
      obtain ⟨a,ha,b,hb,hg⟩ := adjacent I O hI hO hd
      have he : Alternates (insert a (insert b (I.erase a ∪ O.erase b))) := by
        rw [← union_insert, ← insert_union, insert_erase ha, insert_erase hb]
        exact hs
      have halt : Alternates (I.erase a ∪ O.erase b) := by
        rcases hg with h | h
        · exact drop h he
        · rw [insert_comm] at he
          exact drop h he
      obtain ⟨f,hf⟩ := ih (I.erase a) (erase_ssubset ha) (O.erase b)
        (by rw [card_erase_of_mem ha, card_erase_of_mem hb, hc])
        (hd.mono (erase_subset _ _) (erase_subset _ _)) halt
      have result := extend (notMem_erase a I) hg he hf
      rwa [insert_erase ha, insert_erase hb] at result
    · have hie := not_nonempty_iff_eq_empty.mp hI
      have hoe : O = ∅ := card_eq_zero.mp (by rw [← hc, hie, card_empty])
      subst I O
      refine ⟨id, by simp, by simp, fun _ => ⟨∅, empty_subset _, ?_, ?_⟩⟩ <;> simp

end Saturated

/-- A saturated component admits all-good pairs, together with at least
one fewer distinct zero-bill two-input sets than the number of pairs. -/
theorem saturated {m : ℕ} (I O : Finset (Fin m)) (hc : I.card = O.card)
    (hd : Disjoint I O) (hm : m = 2 * (I.card + 0)) :
    ∃ f : Fin m → Fin m, pairsOK I O 0 f := by
  have hu : I ∪ O = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd, Fintype.card_fin]
    omega
  exact Saturated.construct I O hc hd (by rw [hu]; exact Saturated.alternating_univ)

end PortFlow

namespace PortFlow
open Finset

variable {m : ℕ} {I O : Finset (Fin m)}

/-- The two port sets can be paired even if there are no ports. -/
private lemma initialPairing (hc : I.card = O.card) :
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
private lemma bestPairing (hc : I.card = O.card) :
    ∃ f : Fin m → Fin m, I.image f = O ∧
      ∀ x ∈ I, x.val % 2 = (f x).val % 2 →
      ∀ y ∈ I, y.val % 2 = (f y).val % 2 → x.val % 2 = y.val % 2 := by
  let F := univ.filter (fun f : Fin m → Fin m => I.image f = O)
  obtain ⟨f₀, hf₀⟩ := initialPairing hc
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

/-- Each parity class has room for exactly half of the positions in an
even cycle. Mapping a position to its quotient by two gives the bound. -/
private lemma parityCapacity (p t : ℕ) (hm : m = 2*t)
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

/-- There is at least one inactive pair. All bad strands of a maximal
pairing lie in one parity class, so the excess of that class over one
endpoint per strand is bounded by the unused capacity u. -/
theorem unsaturated {m : ℕ} (I O : Finset (Fin m)) (u : ℕ) (hu : u ≠ 0)
    (hc : I.card = O.card) (hd : Disjoint I O)
    (hm : m = 2 * (I.card + u)) :
    ∃ f : Fin m → Fin m, pairsOK I O u f := by
  obtain ⟨f, hf, best⟩ := bestPairing hc
  refine ⟨f, hf, ?_, fun h => False.elim (hu h)⟩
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
  have cap := parityCapacity p _ hm (L ∪ R.image f) (by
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

/-- Each route is present in exactly 45 of the 165 triples. -/
lemma sum_visits {W : Finset E} (hE : W.card = 11) (V : Finset E) (hw : V ⊆ W) :
    (∑ T ∈ W.powersetCard 3, #(V ∩ T)) = #V * 45 := by
  have one (x : E) (hx : x ∈ V) :
      (∑ T ∈ W.powersetCard 3, if x ∈ T then 1 else 0) = 45 := by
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

/-- Sum the basic pointwise bound, keeping the single savings for
one or three good visits and the double savings for designated pairs. -/
lemma loss_count {W : Finset E} (hE : W.card = 11) (V G : Finset E) (L : Finset E → ℕ) (hw : V ⊆ W) (hg : G ⊆ V)
    (hle : ∀ T ∈ W.powersetCard 3, L T ≤ #(V ∩ T))
    (hlt : ∀ T ∈ W.powersetCard 3, Odd #(G ∩ T) → L T < #(V ∩ T))
    {J : Finset (Finset E)} (hJ : J ⊆ V.powersetCard 2)
    (hpair : ∀ T ∈ W.powersetCard 3,
      V ∩ T ∈ J → #(G ∩ T) = 2 ∧ L T = 0) :
    (∑ T ∈ W.powersetCard 3, L T) +
        #G * (11 - #G).choose 2 + (#G).choose 3 + #J * (11 - #V) * 2 ≤ #V * 45 := by
  have hs :
      (∑ T ∈ W.powersetCard 3,
        (L T + (if G ∩ T ∈ G.powersetCard 1 then 1 else 0) +
        (if G ∩ T ∈ G.powersetCard 3 then 1 else 0) +
        (if V ∩ T ∈ J then 2 else 0))) ≤
      ∑ T ∈ W.powersetCard 3, #(V ∩ T) := by
    apply sum_le_sum
    intro T hT
    by_cases hp : V ∩ T ∈ J
    · obtain ⟨hg, hz⟩ := hpair T hT hp
      have hv := (mem_powersetCard.mp (hJ hp)).2
      simp [hp, hz, mem_powersetCard, hg, hv]
    · have h₀ := hle T hT
      have h₁ := hlt T hT
      rw [Nat.odd_iff] at h₁
      simp only [hp, if_false, mem_powersetCard, inter_subset_left, true_and]
      split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_visits hE V hw] at hs
  have s₁ := sum_intersection_family (Subset.trans hg hw) (J := G.powersetCard 1) Subset.rfl 2 1
  have s₃ := sum_intersection_family (Subset.trans hg hw) (J := G.powersetCard 3) Subset.rfl 0 1
  have s₂ := sum_intersection_family hw hJ 1 2
  simp only [hE, card_powersetCard, Nat.choose_one_right,
    Nat.choose_zero_right, Nat.mul_one] at s₁ s₂ s₃
  rw [s₁, s₃, s₂] at hs
  exact hs

/-- Expected loss on one component, clearing the denominator 165.
V is the set of visiting routes, G its good routes. The designated pairs
are needed only when the component's order is exactly twice #V. -/
theorem loss_bound {W : Finset E} (hE : W.card = 11) (V G : Finset E) (u : ℕ)
    (L : Finset E → ℕ) (hw : V ⊆ W) (hG : G ⊆ V) (hgap : #V ≤ #G + u)
    (hle : ∀ T ∈ W.powersetCard 3, L T ≤ #(V ∩ T))
    (hlt : ∀ T ∈ W.powersetCard 3, Odd #(G ∩ T) → L T < #(V ∩ T))
    (hbonus : u = 0 → ∃ J : Finset (Finset E), J ⊆ V.powersetCard 2 ∧ #V - 1 ≤ #J ∧
      ∀ T ∈ W.powersetCard 3, V ∩ T ∈ J → L T = 0) :
    5 * (∑ T ∈ W.powersetCard 3, L T) ≤ 165 * (#V + u) := by
  have hg : #G ≤ 11 := by rw [← hE];exact card_le_card (Subset.trans hG hw)
  by_cases hu : u = 0
  · obtain ⟨J, hJ, hcard, hzero⟩ := hbonus hu
    have heq : G = V := eq_of_subset_of_card_le hG (by omega)
    subst G
    have hs := loss_count hE V V L hw Subset.rfl hle hlt hJ fun T hT hp =>
      ⟨(mem_powersetCard.mp (hJ hp)).2, hzero T hT hp⟩
    have table : ∀ i : Fin 12, 12 * i.val ≤
        i.val * (11 - i.val).choose 2 + i.val.choose 3 + (i.val - 1) * (11 - i.val) * 2 := by
      decide
    have hsave := table ⟨#V, by omega⟩
    dsimp only at hsave
    have hmul := Nat.mul_le_mul_right (11 - #V) hcard
    omega
  · have hs := loss_count hE V G L hw hG hle hlt (J := ∅) (empty_subset _)
      (fun _ _ h => (notMem_empty _ h).elim)
    rw [card_empty, Nat.zero_mul, Nat.zero_mul, Nat.add_zero] at hs
    -- One unit of u pays for a gap of one plus at least 21 further savings.
    have table : ∀ i : Fin 12, 12 * i.val ≤
        i.val * (11 - i.val).choose 2 + i.val.choose 3 + 21 := by
      decide
    have hsave := table ⟨#G, by omega⟩
    dsimp only at hsave
    omega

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

lemma visit_cost (W : Finset V) (hw : W.card = 11)
    (I O : Finset (Fin m)) (h : Fin m → V) (hi : Function.Injective h)
    (hs : I.image h ⊆ W) (hc : I.card = O.card) (hd : Disjoint I O)
    (u : ℕ) (f : Fin m → Fin m) (good : pairsOK I O u f) :
    5 * (∑ Q ∈ W.powersetCard 3, bill (visiting I h Q ∪ (visiting I h Q).image f))
      ≤ 165 * (I.card + u) := by
  obtain ⟨hfo,hgap,hbonus⟩ := good
  have hf : Set.InjOn f I := card_image_iff.mp (hfo ▸ hc.symm)
  have ct (Q : Finset V) : (visiting I h Q ∪ (visiting I h Q).image f).card =
      2 * (visiting I h Q).card := by
    have sub : visiting I h Q ⊆ I := filter_subset _ _
    have hO : (visiting I h Q).image f ⊆ O := hfo ▸ image_mono _ sub
    rw [card_union_of_disjoint (Disjoint.mono sub hO hd),
      card_image_iff.mpr (hf.mono sub),two_mul]
  have cv (S : Finset (Fin m)) (Q : Finset V) :
      (S.image h ∩ Q).card = (visiting S h Q).card := by
    rw [← visit_image,card_image_of_injective _ hi]
  have hI := card_image_of_injective I hi
  rw [← hI]
  refine loss_bound hw (I.image h) ((goods I f).image h) u _ hs
    (image_mono h (filter_subset _ _)) ?_ ?_ ?_ ?_
  · rwa [hI, card_image_of_injective _ hi]
  · intro Q _
    rw [cv]
    have hp := bill_le (visiting I h Q ∪ (visiting I h Q).image f)
    rw [ct] at hp
    omega
  · intro Q _ ho
    rw [cv,← visit_good] at ho
    rw [cv]
    have sub : visiting I h Q ⊆ I := filter_subset _ _
    have hO : (visiting I h Q).image f ⊆ O := hfo ▸ image_mono _ sub
    have hp := bill_strict _ (by rw [ct];exact even_two_mul _)
      (cost_odd (visiting I h Q) f (Disjoint.mono sub hO hd) (hf.mono sub) ho)
    rw [ct] at hp
    omega
  · intro hu
    obtain ⟨J,hJ,hcard,hzero⟩ := hbonus hu
    have inj : Function.Injective (fun T : Finset (Fin m) => T.image h) := by
      intro S T eq
      exact (image_inj hi).mp eq
    refine ⟨J.image (fun T => T.image h),?_,?_,?_⟩
    · intro T ht
      obtain ⟨R,hr,rfl⟩ := mem_image.mp ht
      obtain ⟨sub,cd⟩ := mem_powersetCard.mp (hJ hr)
      exact mem_powersetCard.mpr ⟨image_mono _ sub,(card_image_of_injective _ hi).trans cd⟩
    · rwa [card_image_of_injective _ inj,hI]
    · intro Q _ hiQ
      rw [← visit_image] at hiQ
      obtain ⟨T,ht,eq⟩ := mem_image.mp hiQ
      exact hzero _ (inj eq ▸ ht)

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

theorem deal11 (choosePairs : PairRule) : Deal 11 := by
  intro m hm _ V _ A ha I O h hi hs hc hd
  have ht := card_le_univ (I ∪ O)
  rw [card_union_of_disjoint hd,← hc,Fintype.card_fin] at ht
  let u := m / 2 - I.card
  have hu : m = 2 * (I.card + u) := by
    rw [Nat.even_iff] at hm
    dsimp [u];omega
  obtain ⟨f,good⟩ := choosePairs I O u hc hd hu
  refine ⟨f,good.1,?_⟩
  have hcost := visit_cost A ha I O h hi hs hc hd u f good
  rw [show Nat.choose 11 3 = 165 by decide]
  omega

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

theorem pair_all : PairRule := by
  intro m I O u hc hd hm
  by_cases h : u = 0
  · subst u; exact saturated I O hc hd hm
  · exact unsaturated I O u h hc hd hm

theorem eleven : CycleRule 11 := by
  apply ofWords
  intro m hz lo
  rcases Nat.even_or_odd m with he | ho
  · exact evenRule (deal11 pair_all) he lo
  · exact oddRule 11 (by decide) m ho

end PortFlow

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H1_R1.H2 := by
  exact PortFlow.fromRule10 PortFlow.eleven
