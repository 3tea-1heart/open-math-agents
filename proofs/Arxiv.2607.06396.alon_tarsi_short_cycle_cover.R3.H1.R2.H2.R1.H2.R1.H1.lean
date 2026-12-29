import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
The order bound and the cyclic cut hypothesis force every component of
the two-factor to have order five. Use the complementary matching to
route five units, then average over triples. The two unselected vertices
are adjacent for five of the ten triples, giving zero excess. The other
five cost one each. The mean is exactly the allowed half per pentagon.

The flow and even-subgraph construction reuses our cut-eight proof,
PR #390171, specialized to pentagons. The contraction and three-route
method is related to Hägglund and Markström (2013), Theorem 4.2.
-/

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

lemma onFive (rule : ∀ (r : ℕ) [NeZero r], r = 5 → wordRule n r) {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {F : SimpleGraph W}
    [DecidableEq F.ConnectedComponent] (sub : F ≤ G) (hc : ∀ v, G.degree v = 3)
    (hd : ∀ v : W, Nat.card {u : W // F.Adj v u} = 2)
    (g : W → W) (inv : Function.Involutive g) (ne : ∀ x, g x ≠ x)
    (hg : ∀ x y, g x = y ↔ G.Adj x y ∧ ¬ F.Adj x y)
    (d : F.ConnectedComponent) (sz : (block F.connectedComponentMk d).card = 5) :
    transit F.connectedComponentMk g G n d := by
  obtain ⟨m,hz,e,hm,inj,hr,adj⟩ := enumerate F hd d
  have he : block F.connectedComponentMk d = univ.image e := enumeration_image hr
  have hsize : (univ.image e).card = m := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  rw [he,hsize] at sz
  intro A B hA hB odd port M cfg
  rw [he,hsize] at odd
  rw [he] at port ⊢
  obtain ⟨P,C,frameB,same,old,spare,ok,cost⟩ :=
    rule m sz W g inv ne e inj A B hA hB odd port M cfg
  let s := Function.invFun e
  have si (j) : s (e j) = j := Function.leftInverse_invFun inj j
  let N : Paint W n := fun i x y => if y = g x then P i x else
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

end PortFlow

/- The short odd terminal at width five. The frame lists all ten triples
without repetition. Five have minority cost zero and five cost one. -/

namespace PortFlow
open Finset

private lemma fiveBills :
    ∑ Q ∈ (univ : Finset (Fin 5)).powersetCard 3, bill Q = 5 := by decide

private lemma distinctThree {t : ℕ} [NeZero t] (ht : t = 3) :
    ∀ i : Fin t, i+1 ≠ i+1+1 ∧ i+1 ≠ i ∧ i+1+1 ≠ i := by
  have h : ∀ i : Fin 3, i+1 ≠ i+1+1 ∧ i+1 ≠ i ∧ i+1+1 ≠ i := by decide
  subst t
  exact h

/-- Apply the arc rule with the opposite mark's color before each mark,
keeping the actual minority cost for summation over trials. -/
private lemma shortArc (Q : Finset (Fin 5)) (R : Fin 5 → Mask)
    (hc : Q.card = 3) (hg : ∀ j ∉ Q, R j = {0})
    (hi : Set.InjOn R Q) (ht : ∀ j ∈ Q, ∃ k, R j = tint k) :
    ∃ C : Fin 5 → Mask, (∀ j, admissible (R j) (C j) (C (j-1))) ∧
      (∑ j, ((R j).card + (C j).card + (C (j-1)).card)) ≤ 4*5 + 2*bill Q := by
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

/-- Pull the frontier triples back through the five terminal positions. -/
private lemma shortCosts {V : Type} [DecidableEq V]
    (e : Fin 5 → V) (he : Function.Injective e) (g k : V → V)
    (hk : Function.Injective k) (S : Finset V) (hs : S.card = 5)
    (link : ∀ x ∈ S, k x ∈ univ.image e)
    (W : Paint V 5) (hw : frame g S W) (P : Trial 5 → V → Mask)
    (carry : ∀ i, ∀ x ∈ S, P i (k x) = W i x (g x)) :
    ∃ C : Trial 5 → Fin 5 → Mask,
      (∀ j i, admissible (P i (e j)) (C i j) (C i (j-1))) ∧
      5 * (∑ j, ∑ i, ((P i (e j)).card + (C i j).card + (C i (j-1)).card))
        ≤ 21 * 5 * Nat.choose 5 3 := by
  have spos : S ≠ ∅ := by
    intro h
    rw [h, card_empty] at hs
    contradiction
  have im : S.image k = univ.image e := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr link)
    rw [card_image_of_injective _ hk, card_image_of_injective _ he,
      card_univ, Fintype.card_fin, hs]
  let Q (i : Trial 5) := univ.filter fun j : Fin 5 => P i (e j) ≠ {0}
  have pull (i : Trial 5) (j : Fin 5) (hj : j ∈ Q i) :
      ∃ x ∈ marks g S W i, k x = e j ∧ P i (e j) = W i x (g x) := by
    have mem : e j ∈ S.image k := im.symm ▸ mem_image_of_mem e (mem_univ j)
    obtain ⟨x,hx,ex⟩ := mem_image.mp mem
    have h := carry i x hx
    rw [ex] at h
    exact ⟨x, mem_filter.mpr ⟨hx,h ▸ (mem_filter.mp hj).2⟩,ex,h⟩
  have img (i : Trial 5) : (Q i).image e = (marks g S W i).image k := by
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
  have tot : ∑ i, bill (Q i) ≤ 5 := by
    refine le_trans ?_ fiveBills.le
    rw [← sum_image unique.injOn]
    apply sum_le_sum_of_subset
    exact image_subset_iff.mpr (fun i _ => mem_powersetCard.mpr ⟨subset_univ _, count i⟩)
  have trial (i : Trial 5) :
      ∃ C : Fin 5 → Mask, (∀ j, admissible (P i (e j)) (C j) (C (j-1))) ∧
        (∑ j, ((P i (e j)).card + (C j).card + (C (j-1)).card)) ≤ 4*5 + 2*bill (Q i) := by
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
  have card : Fintype.card (Trial 5) = 10 := by rw [Fintype.card_fin]; decide
  rw [card] at bound
  have h5 : Nat.choose 5 3 = 10 := by decide
  omega

/-- At width five the cost averaged over all ten triples reaches the
required bound on each of the two odd terminals. -/
theorem oddRule5 : wordRule 5 5 := by
  intro V _ _ g hg _ e he A B ha hb parity port M frameA
  have diff := parity.mp ⟨2, rfl⟩
  let X := univ.image e
  by_cases h : A.card = 0
  · have hB : B.card = 5 := by omega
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
  · have hA : A.card = 5 := by omega
    have emp : B = ∅ := card_eq_zero.mp (by omega)
    have link (x) (hx : x ∈ A) : g x ∈ X :=
      (port.2.2.1 x hx).mp (by simp [emp])
    let P (i : Trial 5) (x : V) : Mask :=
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
open Finset SimpleGraph

lemma pentagons {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph V}
    [DecidableEq F.ConnectedComponent] (sub : F ≤ G) (small : Fintype.card V ≤ 10)
    (hd : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2)
    (ho : Nat.card {D : F.ConnectedComponent //
      Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2)
    (cut : largeCut G 5) (g : V → V)
    (hg : ∀ x y, g x = y ↔ G.Adj x y ∧ ¬ F.Adj x y)
    (d : F.ConnectedComponent) : (block F.connectedComponentMk d).card = 5 := by
  classical
  obtain ⟨a,b,ne,_⟩ := Nat.card_eq_two_iff.mp ho
  obtain ⟨c,hc⟩ : ∃ c : F.ConnectedComponent, c ≠ d := by
    by_cases h : a.val = d
    · exact ⟨b.val,fun e => ne (Subtype.ext (h.trans e.symm))⟩
    · exact ⟨a.val,h⟩
  have lower (i j : F.ConnectedComponent) (h : j ≠ i) :
      5 ≤ (block F.connectedComponentMk i).card := by
    have hl := cutLift sub hd g hg i j {i} (by simp) (by simpa using h) cut
    apply hl.trans
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,mem_singleton.mp (mem_filter.mp hv).2.1⟩
  have dis : Disjoint (block F.connectedComponentMk d) (block F.connectedComponentMk c) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      hc ((mem_filter.mp h₂).2.symm.trans (mem_filter.mp h₁).2)
  have bound := card_le_univ (block F.connectedComponentMk d ∪ block F.connectedComponentMk c)
  rw [card_union_of_disjoint dis] at bound
  have ld := lower d c hc
  have lc := lower c d hc.symm
  omega

end PortFlow

open PortFlow in
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ small _ hc hyp _ _
  obtain ⟨_,cut,F,h,hF,ho⟩ := hyp
  have lo : largeCut G 4 := fun S a b => le_trans (by decide : 4 ≤ 5) (cut S a b)
  obtain ⟨S,hs,he,hc',hb⟩ := avgMasks h hc hF ho (t:=4) (by decide)
    (by decide) lo (fun g hi hn hg d =>
      onFive (fun r _ h => by subst r; exact oddRule5) h hc hF g hi hn hg d (pentagons h small hF ho cut g hg d))
  exact OddCut.short_cover_of_even_sets hc S hs he hc' hb

