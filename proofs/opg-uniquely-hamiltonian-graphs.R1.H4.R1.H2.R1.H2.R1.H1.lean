import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R1_H2_R1

-- Credit: @minimumnz
-- Source: https://www.openproblemgarden.org/op/uniquely_hamiltonian_graphs
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63cccbf61e94649ca4b1eece9101c2a5c094991b/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H2.R1.H1.lean#L580-L619 (via LTS Wiki)
-- The ordered-walk construction also carries the earlier contributors' credits.
-- Credit: @Deldor14 for the general-degree extension and application.
-- Adapted from the merged Hall and Thomason proofs on the R1.H3 branch (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/515459b03fff89e1eea152b62bd0d2d76acfa2f8/proofs/opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/515459b03fff89e1eea152b62bd0d2d76acfa2f8/proofs/opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/515459b03fff89e1eea152b62bd0d2d76acfa2f8/proofs/opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1.H2.lean
/-!
Sheehan's conjecture, small orders. Target split by @walterreade. We use @lzvxck's Hamilton cycle definition.
The construction of a walk from an ordered list adapts @Deldor14's proof above.

For n from five to ten, minimum degree four suffices. In fact, starting from
ANY Hamilton cycle we can find another with at most two new edges through n=7,
three through n=9, and four for n=10. Thus the bound concerns the distance
from the prescribed cycle, including the closing edge. It does not assert a
size-independent bound or settle the unrestricted conjecture.

Number the vertices along the input cycle. A binary tree queries chords.
A low-degree leaf proves that some vertex has at most one possible chord.
A tour leaf gives a permutation whose first edge is a chord and whose entire
closed walk is certified. The trees can be found by splitting on chords in
reconnections of at most four cut arcs. Their discovery method need not be
trusted. The kernel checks each tree and the general soundness proof below.
The code treating an arbitrary n and bound k can be reused with further trees.
-/

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs
namespace ChordSearch
open Finset

/-- Cyclic distance one on indices strictly below n. -/
def near (n i j : ℕ) : Bool :=
  i+1 == j || j+1 == i || (i+1 == n && j == 0) || (j+1 == n && i == 0)

/-- The code is symmetric, and division by n decodes it on valid indices. -/
def code (n i j : ℕ) := n * min i j + max i j

/-- Counts traversals outside the reference cycle. Include the starting
    vertex again at the end to count the closing edge. -/
def cost (n : ℕ) : List ℕ → ℕ
  | x :: y :: t => (if near n x y then 0 else 1) + cost n (y :: t)
  | _ => 0

def path (n yes : ℕ) : List ℕ → Bool
  | x :: y :: t => (near n x y || yes.testBit (code n x y)) && path n yes (y :: t)
  | _ => true

/-- Split on an edge, show a row permits at most one chord, or give a new tour. -/
inductive Tree where
  | b (e : ℕ) (pos neg : Tree)
  | l (i j : ℕ)
  | c (a b : ℕ) (t : List ℕ)

def check (n k yes no : ℕ) : Tree → Bool
  | .b e p q => check n k (yes ||| 2^e) no p && check n k yes (no ||| 2^e) q
  | .l i j => decide (i < n) && (List.range n).all fun x =>
      x == i || x == j || near n i x || no.testBit (code n i x)
  | .c a b t =>
    let u := a :: b :: t
    let v := u ++ [a]
    decide (u.length = n) && (u.all fun i => decide (i < n)) && decide u.Nodup &&
      !near n a b && path n yes v && decide (cost n v ≤ k)

def consistent (A : ℕ → Prop) (mask : ℕ) := ∀ e, mask.testBit e = true → A e

theorem add_bit {A : ℕ → Prop} {m e : ℕ} (hm : consistent A m) (he : A e) :
    consistent A (m ||| 2^e) := by
  intro i h
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hm i h
  · exact (of_decide_eq_true h : e = i) ▸ he

theorem path_sound {n yes : ℕ} {M : ℕ → Prop} (hy : consistent M yes)
    {v : List ℕ} (hv : path n yes v = true) :
    v.IsChain (fun x y => near n x y = true ∨ M (code n x y)) := by
  induction v with
  | nil => exact .nil
  | cons x s ih =>
    cases s with
    | nil => exact .singleton _
    | cons y t =>
      rw [path, Bool.and_eq_true, Bool.or_eq_true] at hv
      exact List.isChain_cons_cons.mpr ⟨hv.1.imp_right (hy _), ih hv.2⟩

/-- Every row contains two distinct chords. The exception j permits
    the low-degree leaf to discard one candidate without querying it. -/
def dense (n : ℕ) (M : ℕ → Prop) : Prop :=
  ∀ i, i < n → ∀ j, ∃ x, x < n ∧ x ≠ i ∧ x ≠ j ∧ near n i x = false ∧ M (code n i x)

def tour (n k : ℕ) (M : ℕ → Prop) : Prop :=
  ∃ a b t, let u : List ℕ := a :: b :: t
           u.Nodup ∧ u.length = n ∧ (∀ i ∈ u, i < n) ∧ near n a b = false ∧
           cost n (u ++ [a]) ≤ k ∧
           (u ++ [a]).IsChain (fun x y => near n x y = true ∨ M (code n x y))

theorem sound {n k : ℕ} {M : ℕ → Prop} (hd : dense n M) {p : Tree} {yes no : ℕ}
    (h : check n k yes no p = true) (hy : consistent M yes)
    (hn : consistent (fun e => ¬ M e) no) : tour n k M := by
  induction p generalizing yes no with
  | b e p q ihp ihq =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : M e
    · exact ihp h.1 (add_bit hy he) hn
    · exact ihq h.2 hy (add_bit hn he)
  | l i j =>
    rw [check, Bool.and_eq_true] at h
    obtain ⟨x, hx, h1, h2, h3, h4⟩ := hd i (of_decide_eq_true h.1) j
    have ht := List.all_eq_true.mp h.2 x (List.mem_range.mpr hx)
    apply False.elim
    exact hn _ (by simpa [h1, h2, h3] using ht) h4
  | c a b t =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hlen, hlt⟩, hnd⟩, hab⟩, hpath⟩, hk⟩ := h
    exact ⟨a, b, t, hnd, hlen, hlt, hab, hk, path_sound hy hpath⟩

theorem certify {n k : ℕ} {M : ℕ → Prop} (hd : dense n M) (p : Tree)
    (h : check n k 0 0 p = true) : tour n k M :=
  sound hd h (by intro e he; simp at he) (by intro e he; simp at he)

section Realization

variable {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}

theorem index_inj (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (h : c.getVert i = c.getVert j) : i = j :=
  hc.getVert_injOn' (by change i ≤ c.length - 1; omega)
    (by change j ≤ c.length - 1; omega) h

theorem index_surj (hc : IsHamiltonCycle G c) (x : V) :
    ∃ i, i < c.length ∧ c.getVert i = x := by
  obtain ⟨i, h, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.2 x)
  rcases hi.eq_or_lt with hi | hi
  · exact ⟨0, by have := hc.1.three_le_length; omega, by simpa [hi] using h⟩
  · exact ⟨i, hi, h⟩

theorem length_card [Fintype V] (hc : IsHamiltonCycle G c) :
    c.length = Fintype.card V := by
  let f : Fin c.length → V := fun i => c.getVert i.val
  have hf : Function.Bijective f := by
    constructor
    · exact fun i j h => Fin.ext (index_inj hc.1 i.isLt j.isLt h)
    · intro x
      obtain ⟨i, hi, he⟩ := index_surj hc x
      exact ⟨⟨i, hi⟩, he⟩
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (Equiv.ofBijective f hf))

theorem next_eq {i j : ℕ} (hc : c.IsCycle) (hi : i < c.length) (hj : j < c.length) :
    c.getVert (i + 1) = c.getVert j ↔
    i + 1 = j ∨ i + 1 = c.length ∧ j = 0 := by
  by_cases he : i + 1 = c.length
  · rw [he, c.getVert_length.trans c.getVert_zero.symm]
    constructor
    · intro h
      have := index_inj hc (by omega) hj h
      omega
    · intro h
      rw [show j = 0 by omega]
  · constructor
    · exact fun h => .inl (index_inj hc (by omega) hj h)
    · intro h
      rw [show i + 1 = j by omega]

theorem near_iff (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length) :
    near c.length i j = true ↔ s(c.getVert i, c.getVert j) ∈ c.edges := by
  simp only [near, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    c.mk_mem_edges_iff_exists, Sym2.eq_iff]
  constructor
  · intro h
    by_cases h1 : i + 1 = j ∨ i + 1 = c.length ∧ j = 0
    · exact ⟨i, hi, .inl ⟨rfl, (next_eq hc hi hj).mpr h1⟩⟩
    · exact ⟨j, hj, .inr ⟨rfl, (next_eq hc hj hi).mpr (by omega)⟩⟩
  · rintro ⟨r, hr, ⟨h1,h2⟩ | ⟨h1,h2⟩⟩
    · have := index_inj hc hr hi h1
      have := (next_eq hc hr hj).mp h2
      omega
    · have := index_inj hc hr hj h1
      have := (next_eq hc hr hi).mp h2
      omega

def present (c : G.Walk v v) (e : ℕ) : Prop :=
  G.Adj (c.getVert (e / c.length)) (c.getVert (e % c.length))

theorem decode {i j : ℕ} (hi : i < c.length) (hj : j < c.length) :
    present c (code c.length i j) ↔ G.Adj (c.getVert i) (c.getVert j) := by
  have hm : max i j < c.length := max_lt hi hj
  rw [present, code, Nat.mul_add_div (by omega : 0 < c.length), Nat.div_eq_of_lt hm,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, adj_comm]

theorem degree_rows [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hc : IsHamiltonCycle G c) (hg : ∀ x, 4 ≤ G.degree x) :
    dense c.length (present c) := by
  intro i hi j
  by_contra h
  let prev := if i = 0 then c.length - 1 else i - 1
  let succ := if i + 1 = c.length then 0 else i + 1
  have sub : G.neighborFinset (c.getVert i) ⊆
      {c.getVert prev, c.getVert succ, c.getVert j} := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := index_surj hc x
    rw [G.mem_neighborFinset] at hx
    have hri : r ≠ i := fun he => hx.ne (congrArg c.getVert he.symm)
    have hh : r = prev ∨ r = succ ∨ r = j := by
      by_contra hn
      apply h
      refine ⟨r, hr, hri, by tauto, ?_, (decode hi hr).mpr hx⟩
      simp only [near, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne,
        beq_iff_eq]
      unfold prev succ at hn
      split_ifs at hn <;> omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hh with h1 | h1 | h1 <;> simp [h1]
  have hb := (Finset.card_le_card sub).trans Finset.card_le_three
  rw [G.card_neighborFinset_eq_degree] at hb
  have := hg (c.getVert i)
  omega

variable [DecidableEq V]

theorem bound_new (hc : c.IsCycle) (p : List ℕ) (hp : ∀ i ∈ p, i < c.length) :
    let s := p.map c.getVert
    Finset.card ((List.zipWith (s(·, ·)) s s.tail).toFinset \ c.edges.toFinset) ≤ cost c.length p := by
  induction p with
  | nil => simp [cost]
  | cons x t ih =>
    cases t with
    | nil => simp [cost]
    | cons y u =>
      have hy : ∀ i ∈ y :: u, i < c.length :=
        fun i hi => hp i (List.mem_cons_of_mem _ hi)
      have hx := hp x (by simp)
      have hnext := hy y (by simp)
      have hrest := ih hy
      simp only [List.map_cons, List.tail_cons, List.zipWith_cons_cons,
        List.toFinset_cons, cost] at hrest ⊢
      by_cases h : near c.length x y = true
      · have hm := List.mem_toFinset.mpr ((near_iff hc hx hnext).mp h)
        rw [if_pos h, zero_add, Finset.insert_sdiff_of_mem _ hm]
        exact hrest
      · have hm : s(c.getVert x, c.getVert y) ∉ c.edges.toFinset :=
          fun he => h ((near_iff hc hx hnext).mpr (List.mem_toFinset.mp he))
        rw [if_neg h, add_comm, Finset.insert_sdiff_of_notMem _ hm]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hrest 1)

variable [Fintype V]

/- The ofSupport construction follows @Deldor14, exists_cycle_of_order.
   Here the supplied chain already closes, so the Hamiltonian property
   follows directly from its length and the nodup tail. -/
theorem realize {a : V} {s : List V} (hnd : (a :: s).Nodup)
    (hchain : ((a :: s) ++ [a]).IsChain G.Adj)
    (hlen : (a :: s).length = Fintype.card V) (hsize : 3 ≤ Fintype.card V) :
    ∃ d : G.Walk a a, IsHamiltonCycle G d ∧ d.support = (a :: s) ++ [a] := by
  let u := (a :: s) ++ [a]
  have hn : u ≠ [] := by simp [u]
  have hfirst : u.head hn = a := by simp [u]
  have hend : u.getLast hn = a := by simp [u]
  let q := Walk.ofSupport u hn hchain
  let d : G.Walk a a := q.copy hfirst hend
  have hsupp : d.support = (a :: s) ++ [a] :=
    (q.support_copy hfirst hend).trans (Walk.support_ofSupport hn hchain)
  have hdlen : d.length = Fintype.card V := by
    have hh := d.length_support
    rw [hsupp, List.length_append, List.length_singleton, hlen] at hh
    omega
  have hdn : ¬ d.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hd : d.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩
    apply Walk.IsPath.mk'
    rw [d.support_tail_of_not_nil hdn, hsupp]
    change (s ++ [a]).Nodup
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hnd
    refine List.nodup_append'.mpr ⟨hs, by simp, ?_⟩
    intro x hx hxa
    exact ha (List.mem_singleton.mp hxa ▸ hx)
  have ham := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hd, hdlen⟩
  exact ⟨d, ⟨hd, ham.mem_support⟩, hsupp⟩

/-- Realize a tour certificate as a distinct Hamilton cycle with at most k new edges. -/
theorem from_tour (hc : IsHamiltonCycle G c) {k : ℕ}
    (ht : tour c.length k (present c)) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset ∧
      #(d.edges.toFinset \ c.edges.toFinset) ≤ k := by
  obtain ⟨a, b, t, hnd, hl, hv, hab, hk, hp⟩ := ht
  let u := a :: b :: t
  have ha := hv a (by simp)
  have hb := hv b (by simp)
  have hi : ∀ i ∈ u ++ [a], i < c.length := by
    intro i him
    rcases List.mem_append.mp him with h | h
    · exact hv i h
    · exact List.mem_singleton.mp h ▸ ha
  have hmap : (u.map c.getVert).Nodup :=
    hnd.map_on fun i h j h' => index_inj hc.1 (hv i h) (hv j h')
  have hlen : (u.map c.getVert).length = Fintype.card V :=
    (List.length_map _).trans (hl.trans (length_card hc))
  have hchain : ((u ++ [a]).map c.getVert).IsChain G.Adj := by
    rw [List.isChain_map, List.isChain_iff_getElem]
    intro i hii
    have h1 := hi _ (List.getElem_mem (l := u ++ [a]) (n := i) (by omega))
    have h2 := hi _ (List.getElem_mem (l := u ++ [a]) (n := i+1) hii)
    rcases List.isChain_iff_getElem.mp hp i hii with h | h
    · exact c.adj_of_mem_edges ((near_iff hc.1 h1 h2).mp h)
    · exact (decode h1 h2).mp h
  rw [List.map_append] at hchain
  have h3 := (length_card hc) ▸ hc.1.three_le_length
  obtain ⟨d, hd, hs⟩ := realize hmap hchain hlen h3
  refine ⟨_, d, hd, ?_, ?_⟩
  · have hmem : s(c.getVert a, c.getVert b) ∈ d.edges := by
      rw [Walk.edges_eq_zipWith_support, hs]
      simp
    intro he
    have hm := List.mem_toFinset.mpr hmem
    rw [he] at hm
    have := (near_iff hc.1 ha hb).mpr (List.mem_toFinset.mp hm)
    simp [hab] at this
  · have hds : d.support = (u ++ [a]).map c.getVert := by
      rw [List.map_append]
      exact hs
    rw [Walk.edges_eq_zipWith_support (p := d), hds]
    exact (bound_new hc.1 _ hi).trans hk

end Realization

def limit (n : ℕ) : ℕ := if n ≤ 7 then 2 else if n ≤ 9 then 3 else 4

namespace Certificates

open ChordSearch.Tree


def tree5 : Tree :=
  b 3 (b 2 (b 9 (c 1 4 [3,2,0]) (l 4 2)) (l 2 4)) (l 3 1)

set_option maxHeartbeats 60000000 in
theorem ok5 : check 5 2 0 0 tree5 = true := by decide +kernel

def tree6 : Tree :=
  b 3 (b 17 (c 2 5 [4,3,0,1]) (b 16 (b 2 (b 23 (c 4 2 [1,0,5,3]) (l 5 1)) (l 2 4)) (l 2 0))) (b 4
    (b 2 (b 23 (c 3 5 [4,0,1,2]) (l 3 1)) (l 0 4)) (l 0 2))

set_option maxHeartbeats 60000000 in
theorem ok6 : check 6 2 0 0 tree6 = true := by decide +kernel

def tree7 : Tree :=
  b 3 (b 20 (c 2 6 [5,4,3,0,1]) (b 11 (c 3 0 [6,5,4,1,2]) (b 13 (b 5 (c 5 0 [6,1,2,3,4]) (b 2 (c 1
    6 [5,4,3,2,0]) (b 4 (b 19 (b 18 (b 10 (c 3 1 [0,6,5,4,2]) (b 12 (c 4 0 [6,5,1,2,3]) (l 1 6)))
    (l 2 5)) (l 2 4)) (l 0 3)))) (b 12 (b 10 (b 34 (b 27 (b 5 (c 4 6 [5,0,1,2,3]) (b 18 (c 3 1
    [0,6,5,4,2]) (b 19 (c 5 2 [1,0,6,3,4]) (l 2 0)))) (l 6 4)) (l 6 3)) (l 1 5)) (l 1 3))))) (b 4
    (b 27 (c 3 6 [5,4,0,1,2]) (b 26 (b 10 (b 18 (c 3 1 [0,6,5,4,2]) (b 2 (c 2 0 [6,5,4,3,1]) (b 5
    (b 20 (b 19 (b 34 (c 4 6 [5,0,1,2,3]) (b 11 (c 4 1 [0,6,5,2,3]) (l 4 0))) (l 2 6)) (l 2 5)) (l
    0 4)))) (l 3 5)) (l 3 1))) (b 5 (b 2 (b 34 (c 4 6 [5,0,1,2,3]) (b 18 (b 11 (b 13 (c 5 0
    [6,1,2,3,4]) (b 27 (b 20 (b 10 (c 3 1 [0,6,5,4,2]) (b 12 (c 5 1 [0,6,2,3,4]) (l 1 4))) (l 6
    3)) (l 6 2))) (l 4 2)) (l 4 1))) (l 0 5)) (l 0 2)))

set_option maxHeartbeats 60000000 in
theorem ok7 : check 7 2 0 0 tree7 = true := by decide +kernel

def tree8 : Tree :=
  b 4 (b 31 (c 3 7 [6,5,4,0,1,2]) (b 13 (c 4 0 [7,6,5,1,2,3]) (b 15 (b 2 (c 1 7 [6,5,4,3,2,0]) (b
    6 (c 6 0 [7,1,2,3,4,5]) (b 21 (c 1 7 [6,5,2,3,4,0]) (b 3 (c 0 3 [2,1,7,6,5,4]) (b 5 (c 0 4
    [3,2,1,7,6,5]) (l 0 4)))))) (b 11 (b 20 (c 3 1 [0,7,6,5,4,2]) (b 2 (c 2 0 [7,6,5,4,3,1]) (b 23
    (c 1 3 [2,7,6,5,4,0]) (b 22 (b 21 (c 2 5 [4,3,1,0,7,6]) (l 2 6)) (l 2 5))))) (b 14 (b 12 (b 21
    (c 4 1 [0,7,6,5,2,3]) (b 23 (c 6 1 [0,7,2,3,4,5]) (b 47 (c 4 0 [7,5,6,1,2,3]) (l 7 4)))) (l 1
    6)) (l 1 4)))))) (b 22 (b 13 (c 5 1 [0,7,6,2,3,4]) (b 31 (c 6 2 [1,0,7,3,4,5]) (b 11 (b 20 (c
    3 1 [0,7,6,5,4,2]) (b 2 (c 2 0 [7,6,5,4,3,1]) (b 21 (c 2 5 [4,3,1,0,7,6]) (b 23 (c 2 6
    [5,4,3,1,0,7]) (l 2 6))))) (b 3 (b 23 (c 2 7 [6,5,4,3,0,1]) (b 12 (c 3 0 [7,6,5,4,1,2]) (b 15
    (c 2 6 [5,4,3,0,7,1]) (l 1 6)))) (b 30 (b 29 (b 20 (c 4 2 [1,0,7,6,5,3]) (b 21 (c 5 2
    [1,0,7,6,3,4]) (b 38 (c 5 3 [2,1,0,7,6,4]) (b 39 (c 6 3 [2,1,0,7,4,5]) (l 4 1))))) (l 3 6)) (l
    3 5)))))) (b 6 (b 47 (c 5 7 [6,0,1,2,3,4]) (b 15 (c 6 0 [7,1,2,3,4,5]) (b 31 (b 21 (c 2 5
    [4,3,7,6,0,1]) (b 23 (c 2 7 [3,4,5,6,0,1]) (b 20 (b 2 (b 39 (c 3 7 [4,5,6,0,1,2]) (l 7 3)) (l
    2 4)) (l 2 0)))) (b 39 (b 23 (b 14 (c 6 1 [0,7,2,3,4,5]) (b 3 (c 2 7 [6,5,4,3,0,1]) (b 30 (c 6
    3 [2,1,0,7,4,5]) (b 29 (c 3 5 [4,7,6,0,1,2]) (l 3 1))))) (l 7 4)) (l 7 2))))) (b 2 (b 15 (c 1
    7 [6,5,4,3,2,0]) (b 11 (c 2 0 [7,6,5,4,3,1]) (b 14 (b 23 (c 6 1 [0,7,2,3,4,5]) (b 5 (c 5 0
    [7,6,1,2,3,4]) (b 3 (b 12 (c 3 0 [7,6,5,4,1,2]) (b 13 (c 1 5 [4,3,2,0,7,6]) (l 1 6))) (l 0
    2)))) (b 13 (b 12 (c 1 4 [3,2,0,7,6,5]) (l 1 5)) (l 1 4))))) (b 5 (b 3 (b 23 (c 2 7
    [6,5,4,3,0,1]) (b 21 (b 20 (b 11 (c 3 1 [0,7,6,5,4,2]) (b 12 (c 4 1 [0,7,6,5,2,3]) (b 29 (c 4
    2 [1,0,7,6,5,3]) (b 30 (c 5 2 [1,0,7,6,3,4]) (b 31 (c 2 4 [3,7,6,5,0,1]) (l 3 0)))))) (l 2 5))
    (l 2 4))) (l 0 5)) (l 0 3)))))

set_option maxHeartbeats 60000000 in
theorem ok8 : check 8 3 0 0 tree8 = true := by decide +kernel

def tree9 : Tree :=
  b 4 (b 35 (c 3 8 [7,6,5,4,0,1,2]) (b 14 (c 4 0 [8,7,6,5,1,2,3]) (b 15 (b 25 (c 6 1
    [0,8,7,2,3,4,5]) (b 5 (c 5 0 [8,7,6,1,2,3,4]) (b 32 (c 3 5 [4,0,8,7,6,1,2]) (b 34 (c 3 7
    [8,0,4,5,6,1,2]) (b 52 (c 4 0 [8,7,5,6,1,2,3]) (b 53 (b 23 (b 13 (c 4 1 [0,8,7,6,5,2,3]) (b 33
    (c 5 2 [1,0,8,7,6,3,4]) (b 12 (c 2 5 [6,7,8,0,4,3,1]) (l 3 0)))) (l 5 8)) (l 5 2))))))) (b 17
    (b 2 (c 1 8 [7,6,5,4,3,2,0]) (b 7 (c 7 0 [8,1,2,3,4,5,6]) (b 23 (c 1 8 [7,6,5,2,3,4,0]) (b 3
    (c 0 3 [2,1,8,7,6,5,4]) (b 5 (c 0 4 [3,2,1,8,7,6,5]) (b 6 (b 53 (c 5 8 [7,6,0,1,2,3,4]) (b 52
    (c 5 7 [6,0,8,1,2,3,4]) (l 5 3))) (l 0 4))))))) (b 12 (b 22 (c 3 1 [0,8,7,6,5,4,2]) (b 2 (c 2
    0 [8,7,6,5,4,3,1]) (b 26 (c 1 3 [2,8,7,6,5,4,0]) (b 23 (c 2 5 [6,7,8,0,4,3,1]) (b 25 (b 24 (c
    2 6 [5,4,3,1,0,8,7]) (l 2 7)) (l 2 6)))))) (b 16 (b 13 (b 23 (c 4 1 [0,8,7,6,5,2,3]) (b 26 (c
    7 1 [0,8,2,3,4,5,6]) (b 3 (c 3 0 [8,7,6,5,4,1,2]) (b 6 (c 6 0 [8,7,1,2,3,4,5]) (b 33 (c 3 6
    [5,4,0,8,7,1,2]) (b 34 (b 32 (c 3 5 [6,7,8,0,4,1,2]) (l 3 7)) (l 3 5))))))) (l 1 7)) (l 1
    4))))))) (b 5 (b 44 (c 4 8 [7,6,5,0,1,2,3]) (b 15 (c 5 0 [8,7,6,1,2,3,4]) (b 24 (b 14 (c 5 1
    [0,8,7,6,2,3,4]) (b 34 (c 6 2 [1,0,8,7,3,4,5]) (b 17 (c 1 8 [7,6,2,3,4,5,0]) (b 35 (c 2 6
    [7,8,3,4,5,0,1]) (b 12 (c 2 6 [7,8,0,5,4,3,1]) (b 16 (b 13 (b 23 (c 4 1 [0,8,7,6,5,2,3]) (b 26
    (c 7 1 [0,8,2,3,4,5,6]) (b 62 (c 5 0 [8,6,7,1,2,3,4]) (l 8 5)))) (l 1 7)) (l 1 4))))))) (b 42
    (b 32 (c 5 3 [2,1,0,8,7,6,4]) (b 52 (c 6 4 [3,2,1,0,8,7,5]) (b 35 (c 3 8 [7,6,4,5,0,1,2]) (b
    53 (c 4 6 [7,8,5,0,1,2,3]) (b 14 (c 4 6 [7,8,0,5,1,2,3]) (b 23 (b 13 (c 4 1 [0,8,7,6,5,2,3])
    (b 33 (c 5 2 [1,0,8,7,6,3,4]) (b 12 (c 3 1 [0,8,7,6,4,5,2]) (b 17 (b 16 (c 4 6
    [5,0,8,7,1,2,3]) (l 1 8)) (l 1 7))))) (l 5 0))))))) (b 13 (b 23 (c 4 1 [0,8,7,6,5,2,3]) (b 3
    (c 3 0 [8,7,6,5,4,1,2]) (b 26 (c 1 4 [3,2,8,7,6,5,0]) (b 33 (c 3 6 [7,8,0,5,4,1,2]) (b 62 (b 6
    (b 52 (c 7 5 [4,3,2,1,0,8,6]) (b 53 (c 5 8 [7,6,0,1,2,3,4]) (b 16 (c 6 0 [8,7,1,2,3,4,5]) (b 7
    (c 6 8 [7,0,1,2,3,4,5]) (b 34 (c 3 7 [8,0,6,5,4,1,2]) (b 43 (c 4 7 [8,6,5,0,1,2,3]) (l 7
    2))))))) (l 6 8)) (l 6 0)))))) (b 43 (b 22 (b 12 (c 3 1 [0,8,7,6,5,4,2]) (b 32 (c 4 2
    [1,0,8,7,6,5,3]) (b 33 (c 6 3 [2,1,0,8,7,4,5]) (b 62 (c 4 7 [8,6,5,0,1,2,3]) (l 6 0))))) (l 4
    7)) (l 4 2))))))) (b 25 (b 15 (c 6 1 [0,8,7,2,3,4,5]) (b 35 (c 7 2 [1,0,8,3,4,5,6]) (b 14 (b
    24 (c 5 1 [0,8,7,6,2,3,4]) (b 62 (c 5 1 [0,8,6,7,2,3,4]) (b 42 (c 4 6 [5,1,0,8,7,2,3]) (b 33
    (b 6 (b 23 (c 5 2 [1,0,8,7,6,3,4]) (b 43 (c 6 3 [2,1,0,8,7,4,5]) (b 53 (c 5 8 [7,6,0,1,2,3,4])
    (b 16 (c 6 0 [8,7,1,2,3,4,5]) (b 2 (c 2 0 [8,7,6,3,4,5,1]) (b 26 (c 1 5 [4,3,2,8,7,6,0]) (b 22
    (c 3 6 [7,8,0,1,5,4,2]) (l 2 7)))))))) (l 6 3)) (l 6 0))))) (b 12 (b 22 (c 3 1
    [0,8,7,6,5,4,2]) (b 2 (c 2 0 [8,7,6,5,4,3,1]) (b 24 (c 2 6 [5,4,3,1,0,8,7]) (b 26 (c 2 7
    [6,5,4,3,1,0,8]) (b 23 (b 13 (c 4 1 [0,8,7,6,5,2,3]) (b 33 (c 5 2 [1,0,8,7,6,3,4]) (b 42 (c 3
    1 [0,8,7,6,4,5,2]) (b 44 (c 3 1 [0,8,4,5,6,7,2]) (l 4 7))))) (l 2 7)))))) (b 13 (b 23 (c 4 1
    [0,8,7,6,5,2,3]) (b 3 (c 3 0 [8,7,6,5,4,1,2]) (b 33 (c 3 6 [5,4,1,0,8,7,2]) (b 34 (b 32 (b 22
    (c 4 2 [1,0,8,7,6,5,3]) (b 24 (c 6 2 [1,0,8,7,3,4,5]) (b 42 (c 5 3 [2,1,0,8,7,6,4]) (b 62 (c 6
    8 [0,1,2,7,3,4,5]) (l 6 0))))) (l 3 7)) (l 3 5))))) (b 17 (b 16 (b 2 (c 1 8 [7,6,5,4,3,2,0])
    (b 26 (c 7 1 [0,8,2,3,4,5,6]) (b 6 (c 6 0 [8,7,1,2,3,4,5]) (b 7 (c 7 0 [8,1,2,3,4,5,6]) (l 0
    3))))) (l 1 8)) (l 1 7))))))) (b 7 (b 17 (c 7 0 [8,1,2,3,4,5,6]) (b 62 (c 6 8 [7,0,1,2,3,4,5])
    (b 44 (b 34 (c 7 3 [2,1,0,8,4,5,6]) (b 33 (c 3 6 [5,4,8,7,0,1,2]) (b 35 (c 3 8
    [4,5,6,7,0,1,2]) (b 53 (c 4 8 [5,6,7,0,1,2,3]) (b 26 (b 16 (c 7 1 [0,8,2,3,4,5,6]) (b 3 (c 2 8
    [7,6,5,4,3,0,1]) (b 32 (b 12 (c 2 8 [0,7,6,5,4,3,1]) (l 3 5)) (l 3 1)))) (l 8 4)))))) (b 26 (b
    16 (c 7 1 [0,8,2,3,4,5,6]) (b 3 (c 2 8 [7,6,5,4,3,0,1]) (b 15 (c 1 6 [5,4,3,2,8,7,0]) (b 35 (c
    2 8 [3,4,5,6,7,0,1]) (b 53 (b 43 (c 7 4 [3,2,1,0,8,5,6]) (b 6 (c 5 8 [7,6,0,1,2,3,4]) (b 2 (b
    12 (c 2 0 [8,7,6,5,4,3,1]) (b 14 (b 13 (c 1 4 [3,2,0,8,7,6,5]) (l 1 5)) (l 1 4))) (l 0 7))))
    (l 8 2)))))) (b 53 (b 35 (b 43 (c 7 4 [3,2,1,0,8,5,6]) (b 6 (c 5 8 [7,6,0,1,2,3,4]) (b 24 (c 2
    6 [5,4,3,8,7,0,1]) (b 42 (c 4 6 [5,8,7,0,1,2,3]) (b 22 (b 13 (c 3 8 [0,7,6,5,4,1,2]) (l 4 2))
    (l 4 1)))))) (l 8 5)) (l 8 3)))))) (b 2 (b 17 (c 1 8 [7,6,5,4,3,2,0]) (b 12 (c 2 0
    [8,7,6,5,4,3,1]) (b 14 (b 24 (c 5 1 [0,8,7,6,2,3,4]) (b 44 (c 1 5 [6,7,8,4,3,2,0]) (b 15 (c 1
    5 [4,3,2,0,8,7,6]) (b 33 (c 2 0 [8,7,6,3,4,5,1]) (b 13 (c 1 4 [3,2,0,8,7,6,5]) (b 16 (b 26 (c
    7 1 [0,8,2,3,4,5,6]) (b 6 (c 6 0 [8,7,1,2,3,4,5]) (b 3 (b 62 (c 1 7 [8,6,5,4,3,2,0]) (l 6 4))
    (l 0 2)))) (l 1 5))))))) (b 16 (b 26 (c 7 1 [0,8,2,3,4,5,6]) (b 6 (c 6 0 [8,7,1,2,3,4,5]) (b 3
    (b 13 (c 3 0 [8,7,6,5,4,1,2]) (b 15 (c 1 6 [5,4,3,2,0,8,7]) (l 1 7))) (l 0 2)))) (b 15 (b 13
    (b 23 (c 4 1 [0,8,7,6,5,2,3]) (b 3 (c 3 0 [8,7,6,5,4,1,2]) (b 6 (b 53 (c 5 8 [7,6,0,1,2,3,4])
    (b 52 (c 5 7 [8,0,6,1,2,3,4]) (l 5 3))) (l 0 2)))) (l 1 6)) (l 1 4)))))) (b 6 (b 3 (b 26 (c 2
    8 [7,6,5,4,3,0,1]) (b 13 (c 3 0 [8,7,6,5,4,1,2]) (b 53 (c 5 8 [7,6,0,1,2,3,4]) (b 16 (c 6 0
    [8,7,1,2,3,4,5]) (b 22 (b 12 (c 3 1 [0,8,7,6,5,4,2]) (b 32 (c 4 2 [1,0,8,7,6,5,3]) (b 17 (c 1
    8 [7,6,5,4,2,3,0]) (b 15 (b 14 (c 2 4 [3,0,8,7,6,5,1]) (l 1 6)) (l 1 5))))) (b 24 (b 23 (b 14
    (c 5 1 [0,8,7,6,2,3,4]) (b 33 (c 5 2 [1,0,8,7,6,3,4]) (b 34 (c 6 2 [1,0,8,7,3,4,5]) (b 52 (b
    43 (b 62 (c 7 5 [4,3,2,1,0,8,6]) (b 42 (c 6 4 [3,2,1,0,8,7,5]) (b 44 (c 2 5 [6,7,8,4,3,0,1])
    (l 4 7)))) (l 7 5)) (l 7 4))))) (l 2 6)) (l 2 5))))))) (l 0 6)) (l 0 3))))))

set_option maxHeartbeats 60000000 in
theorem ok9 : check 9 3 0 0 tree9 = true := by decide +kernel

def tree10 : Tree :=
  b 15 (b 26 (c 5 1 [0,9,8,7,6,2,3,4]) (b 4 (c 4 0 [9,8,7,6,5,1,2,3]) (b 6 (b 59 (c 5 9
    [8,7,6,0,1,2,3,4]) (b 17 (c 6 0 [9,8,7,1,2,3,4,5]) (b 29 (c 1 5 [4,3,2,9,8,7,6,0]) (b 47 (c 4
    7 [8,9,0,6,5,1,2,3]) (b 27 (b 16 (c 6 1 [0,9,8,7,2,3,4,5]) (b 38 (c 7 2 [1,0,9,8,3,4,5,6]) (b
    19 (c 1 9 [8,7,2,3,4,5,6,0]) (b 39 (c 2 7 [8,9,3,4,5,6,0,1]) (b 13 (c 2 7 [8,9,0,6,5,4,3,1])
    (b 46 (c 4 6 [5,1,0,9,8,7,2,3]) (b 48 (c 4 8 [9,0,1,5,6,7,2,3]) (b 68 (c 5 1
    [0,9,8,6,7,2,3,4]) (b 18 (c 1 5 [4,3,2,7,6,0,9,8]) (b 14 (c 1 4 [3,2,7,8,9,0,6,5]) (l 1
    5))))))))))) (b 49 (b 5 (c 4 9 [8,7,6,5,0,1,2,3]) (b 38 (c 8 3 [2,1,0,9,4,5,6,7]) (b 35 (c 3 5
    [4,9,8,7,6,0,1,2]) (b 37 (c 3 7 [8,9,4,5,6,0,1,2]) (b 57 (c 4 9 [8,7,5,6,0,1,2,3]) (b 79 (b 7
    (c 0 6 [5,1,2,3,4,9,8,7]) (l 7 9)) (l 7 0))))))) (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 35
    (c 4 2 [1,0,9,8,7,6,5,3]) (b 36 (c 3 6 [7,8,9,0,1,5,4,2]) (b 3 (c 2 4 [3,0,9,8,7,6,5,1]) (b 39
    (c 1 5 [4,2,3,9,8,7,6,0]) (b 38 (b 37 (c 3 7 [6,5,4,2,1,0,9,8]) (l 3 8)) (l 3 7))))))) (b 28
    (b 39 (c 8 2 [1,0,9,3,4,5,6,7]) (b 69 (c 5 1 [0,9,6,7,8,2,3,4]) (b 79 (c 1 5
    [4,3,2,8,9,7,6,0]) (l 9 1)))) (b 25 (b 2 (b 14 (c 4 1 [0,9,8,7,6,5,2,3]) (b 48 (b 46 (c 4 6
    [7,8,9,0,1,5,2,3]) (l 4 8)) (l 4 6))) (l 2 5)) (l 2 0)))))))))) (b 2 (b 19 (c 1 9
    [8,7,6,5,4,3,2,0]) (b 13 (c 2 0 [9,8,7,6,5,4,3,1]) (b 49 (c 1 5 [6,7,8,9,4,3,2,0]) (b 36 (c 2
    0 [9,8,7,6,3,4,5,1]) (b 14 (c 1 4 [3,2,0,9,8,7,6,5]) (b 16 (c 1 5 [4,3,2,0,9,8,7,6]) (b 46 (b
    35 (c 5 3 [2,1,0,9,8,7,6,4]) (b 57 (c 6 4 [3,2,1,0,9,8,7,5]) (b 25 (c 4 6 [7,8,9,0,1,5,2,3])
    (b 27 (c 4 6 [5,1,0,9,8,7,2,3]) (b 3 (c 3 0 [9,8,7,6,4,5,1,2]) (b 5 (c 4 6 [7,8,9,0,5,1,2,3])
    (b 39 (c 1 5 [4,6,7,8,9,3,2,0]) (b 38 (b 37 (c 2 0 [9,8,7,3,4,6,5,1]) (l 3 8)) (l 3 7)))))))))
    (b 69 (b 68 (b 57 (c 7 5 [4,3,2,1,0,9,8,6]) (b 79 (c 8 6 [5,4,3,2,1,0,9,7]) (b 58 (c 8 5
    [4,3,2,1,0,9,6,7]) (b 7 (c 6 9 [8,7,0,1,2,3,4,5]) (b 17 (c 1 7 [8,9,6,5,4,3,2,0]) (b 18 (c 1 5
    [4,3,2,0,9,6,7,8]) (l 1 5))))))) (l 6 9)) (l 6 8))))))))) (b 28 (b 17 (c 7 1
    [0,9,8,2,3,4,5,6]) (b 39 (c 8 2 [1,0,9,3,4,5,6,7]) (b 47 (c 4 7 [6,5,1,0,9,8,2,3]) (b 49 (c 4
    9 [0,1,5,6,7,8,2,3]) (b 69 (c 5 1 [0,9,6,7,8,2,3,4]) (b 46 (b 35 (c 5 3 [2,1,0,9,8,7,6,4]) (b
    57 (c 6 4 [3,2,1,0,9,8,7,5]) (b 25 (c 4 6 [7,8,9,0,1,5,2,3]) (b 27 (c 4 6 [5,1,0,9,8,7,2,3])
    (b 3 (c 3 0 [9,8,7,6,4,5,1,2]) (b 5 (c 4 6 [7,8,9,0,5,1,2,3]) (b 8 (b 7 (b 18 (c 7 0
    [9,8,1,2,3,4,5,6]) (b 79 (c 7 9 [8,0,1,2,3,4,5,6]) (b 37 (c 3 7 [6,4,5,1,0,9,8,2]) (l 7 0))))
    (l 0 8)) (l 0 7)))))))) (b 36 (b 25 (c 5 2 [1,0,9,8,7,6,3,4]) (b 59 (c 5 9 [0,1,2,8,7,6,3,4])
    (b 24 (c 3 6 [7,8,9,0,1,5,4,2]) (b 48 (b 14 (b 3 (c 3 0 [9,8,7,6,5,4,1,2]) (b 37 (c 7 3
    [2,1,0,9,8,4,5,6]) (b 57 (c 5 7 [6,3,2,1,0,9,8,4]) (b 27 (c 3 6 [5,4,1,0,9,8,7,2]) (b 29 (c 4
    8 [7,6,5,1,0,9,2,3]) (l 2 8)))))) (l 4 8)) (l 4 1))))) (b 68 (b 16 (b 27 (c 6 1
    [0,9,8,7,2,3,4,5]) (b 5 (c 5 0 [9,8,7,6,1,2,3,4]) (b 57 (c 7 5 [4,3,2,1,0,9,8,6]) (b 79 (c 8 6
    [5,4,3,2,1,0,9,7]) (b 37 (b 7 (c 2 8 [9,0,7,3,4,5,6,1]) (l 7 3)) (l 7 0)))))) (l 6 8)) (l 6
    1))))))))) (b 8 (b 79 (c 7 9 [8,0,1,2,3,4,5,6]) (b 19 (c 8 0 [9,1,2,3,4,5,6,7]) (b 49 (c 4 9
    [0,8,7,6,5,1,2,3]) (b 29 (b 18 (c 8 1 [0,9,2,3,4,5,6,7]) (b 3 (c 2 9 [8,7,6,5,4,3,0,1]) (b 17
    (c 1 7 [6,5,4,3,2,9,8,0]) (b 39 (c 2 9 [3,4,5,6,7,8,0,1]) (b 48 (c 4 8 [7,6,5,1,0,9,2,3]) (b
    13 (c 2 9 [0,8,7,6,5,4,3,1]) (b 16 (c 1 5 [4,3,2,9,0,8,7,6]) (b 14 (c 1 4 [3,2,9,0,8,7,6,5])
    (l 1 5))))))))) (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 35 (c 4 2 [1,0,9,8,7,6,5,3]) (b 36 (c
    3 6 [7,8,9,0,1,5,4,2]) (b 3 (c 2 4 [3,0,9,8,7,6,5,1]) (b 39 (c 2 4 [3,9,0,8,7,6,5,1]) (b 38 (b
    37 (c 3 7 [6,5,4,2,1,0,9,8]) (l 3 8)) (l 3 7))))))) (b 27 (b 25 (b 14 (c 4 1
    [0,9,8,7,6,5,2,3]) (b 16 (c 6 1 [0,9,8,7,2,3,4,5]) (b 36 (c 5 2 [1,0,9,8,7,6,3,4]) (b 38 (c 7
    2 [1,0,9,8,3,4,5,6]) (b 39 (c 2 7 [6,5,4,3,9,8,0,1]) (b 69 (c 1 5 [4,3,2,7,6,9,8,0]) (l 9
    5))))))) (l 2 7)) (l 2 5))))))) (b 48 (b 37 (c 7 3 [2,1,0,9,8,4,5,6]) (b 59 (c 8 4
    [3,2,1,0,9,5,6,7]) (b 27 (c 4 8 [9,0,1,5,6,7,2,3]) (b 29 (c 4 8 [7,6,5,1,0,9,2,3]) (b 25 (b 24
    (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 14 (c 4 1 [0,9,8,7,6,5,2,3]) (b 35 (c 4 2
    [1,0,9,8,7,6,5,3]) (b 36 (c 5 2 [1,0,9,8,7,6,3,4]) (b 17 (c 4 8 [9,0,1,7,6,5,2,3]) (b 46 (c 4
    6 [7,8,9,0,1,5,2,3]) (b 39 (c 4 8 [7,6,5,2,1,0,9,3]) (b 38 (b 3 (c 2 4 [3,0,9,8,7,6,5,1]) (l 3
    8)) (l 3 0))))))))) (l 2 5)) (l 2 4)))))) (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 35 (c 4 2
    [1,0,9,8,7,6,5,3]) (b 36 (c 3 6 [7,8,9,0,1,5,4,2]) (b 3 (c 2 4 [3,0,9,8,7,6,5,1]) (b 7 (b 5 (b
    49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 16 (c 5 0 [9,8,7,6,1,2,3,4]) (b 18 (c 7 0 [9,8,1,2,3,4,5,6])
    (b 69 (c 6 9 [8,7,0,1,2,3,4,5]) (b 68 (b 46 (c 4 6 [7,8,9,0,5,1,2,3]) (l 6 8)) (l 6 4)))))) (l
    0 7)) (l 0 5)))))) (b 46 (b 35 (c 5 3 [2,1,0,9,8,7,6,4]) (b 57 (c 6 4 [3,2,1,0,9,8,7,5]) (b 25
    (c 4 6 [7,8,9,0,1,5,2,3]) (b 29 (b 27 (c 4 6 [5,1,0,9,8,7,2,3]) (l 2 9)) (l 2 7))))) (b 68 (b
    57 (c 7 5 [4,3,2,1,0,9,8,6]) (b 79 (c 8 6 [5,4,3,2,1,0,9,7]) (b 27 (c 5 1 [0,9,8,6,7,2,3,4])
    (b 29 (b 25 (b 14 (c 4 1 [0,9,8,7,6,5,2,3]) (b 49 (b 47 (c 4 7 [6,8,9,0,1,5,2,3]) (l 4 9)) (l
    4 7))) (l 2 9)) (l 2 5))))) (b 3 (b 29 (c 2 9 [8,7,6,5,4,3,0,1]) (b 27 (b 25 (b 14 (c 4 1
    [0,9,8,7,6,5,2,3]) (b 49 (c 2 5 [6,7,8,9,4,3,0,1]) (l 4 7))) (l 2 7)) (l 2 5))) (b 7 (b 5 (b
    49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 47 (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 29 (c 1 4
    [3,2,9,8,7,6,5,0]) (l 2 7))) (l 4 7)) (l 4 1))) (l 0 7)) (l 0 5))))))))))))) (b 17 (b 28 (c 7
    1 [0,9,8,2,3,4,5,6]) (b 6 (c 6 0 [9,8,7,1,2,3,4,5]) (b 26 (b 37 (c 6 2 [1,0,9,8,7,3,4,5]) (b 3
    (c 2 6 [5,4,3,0,9,8,7,1]) (b 58 (c 5 8 [9,0,1,7,6,2,3,4]) (b 5 (b 49 (c 4 9 [8,7,6,5,0,1,2,3])
    (b 16 (c 5 0 [9,8,7,6,1,2,3,4]) (b 68 (c 5 0 [9,8,6,7,1,2,3,4]) (b 19 (c 1 9
    [8,7,6,2,3,4,5,0]) (b 39 (c 2 6 [7,8,9,3,4,5,0,1]) (b 46 (c 4 6 [5,0,9,8,7,1,2,3]) (b 13 (c 2
    6 [7,8,9,0,5,4,3,1]) (b 48 (c 4 8 [9,0,5,6,7,1,2,3]) (b 69 (c 1 7 [8,9,6,2,3,4,5,0]) (b 36 (c
    2 6 [3,4,5,0,9,8,7,1]) (l 6 2))))))))))) (b 38 (b 27 (c 7 2 [1,0,9,8,3,4,5,6]) (b 49 (c 8 3
    [2,1,0,9,4,5,6,7]) (b 2 (c 2 0 [9,8,3,4,5,6,7,1]) (b 4 (c 3 8 [9,0,4,5,6,7,1,2]) (b 8 (b 7 (c
    2 6 [5,4,3,8,9,0,7,1]) (l 0 8)) (l 0 7)))))) (b 8 (b 79 (c 7 9 [8,0,1,2,3,4,5,6]) (b 19 (c 8 0
    [9,1,2,3,4,5,6,7]) (b 29 (c 1 7 [6,5,4,3,2,9,8,0]) (b 69 (c 6 9 [0,8,7,1,2,3,4,5]) (b 59 (c 1
    7 [6,2,3,4,5,9,8,0]) (b 49 (b 39 (c 3 9 [4,5,6,7,8,0,1,2]) (l 9 4)) (l 9 3))))))) (b 4 (b 39
    (c 3 9 [8,7,6,5,4,0,1,2]) (b 36 (c 3 6 [5,4,0,9,8,7,1,2]) (b 35 (c 2 6 [5,3,4,0,9,8,7,1]) (l 3
    1)))) (b 7 (b 2 (b 19 (c 1 9 [8,7,6,5,4,3,2,0]) (b 13 (c 2 0 [9,8,7,6,5,4,3,1]) (b 18 (c 7 0
    [9,8,1,2,3,4,5,6]) (b 68 (c 6 8 [9,0,7,1,2,3,4,5]) (l 8 4))))) (l 0 7)) (l 0 2))))))))) (b 4
    (b 39 (c 3 9 [8,7,6,5,4,0,1,2]) (b 36 (c 3 6 [5,4,0,9,8,7,1,2]) (b 38 (c 3 8
    [9,0,4,5,6,7,1,2]) (b 58 (c 4 0 [9,8,5,6,7,1,2,3]) (b 68 (b 57 (c 7 5 [4,3,2,1,0,9,8,6]) (b 79
    (c 8 6 [5,4,3,2,1,0,9,7]) (b 5 (c 5 0 [9,8,6,7,1,2,3,4]) (b 27 (c 6 8 [9,0,1,7,2,3,4,5]) (b 29
    (c 6 8 [7,1,0,9,2,3,4,5]) (b 7 (c 6 8 [9,0,7,1,2,3,4,5]) (b 35 (c 3 5 [4,0,9,8,6,7,1,2]) (b 59
    (c 4 0 [9,5,6,8,7,1,2,3]) (l 5 2))))))))) (b 18 (b 29 (c 8 1 [0,9,2,3,4,5,6,7]) (b 7 (c 7 0
    [9,8,1,2,3,4,5,6]) (b 2 (c 1 7 [6,5,4,3,2,0,9,8]) (b 37 (c 3 7 [6,5,4,0,9,8,1,2]) (b 59 (c 4 0
    [9,5,6,7,8,1,2,3]) (b 25 (c 1 7 [6,5,2,3,4,0,9,8]) (b 27 (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2])
    (b 35 (c 4 2 [1,0,9,8,7,6,5,3]) (l 3 0))) (l 2 7)) (l 2 4)))))))) (b 48 (b 8 (b 37 (c 7 3
    [2,1,0,9,8,4,5,6]) (b 59 (c 8 4 [3,2,1,0,9,5,6,7]) (b 79 (c 7 9 [8,0,1,2,3,4,5,6]) (b 19 (c 8
    0 [9,1,2,3,4,5,6,7]) (b 25 (c 4 8 [9,0,1,7,6,5,2,3]) (b 29 (c 1 7 [6,5,4,3,2,9,8,0]) (b 69 (c
    6 9 [0,8,7,1,2,3,4,5]) (l 9 4)))))))) (l 8 4)) (l 8 0)))))))) (b 48 (b 37 (c 7 3
    [2,1,0,9,8,4,5,6]) (b 59 (c 8 4 [3,2,1,0,9,5,6,7]) (b 25 (c 4 8 [9,0,1,7,6,5,2,3]) (b 3 (c 3 0
    [9,8,4,5,6,7,1,2]) (b 5 (c 4 8 [9,0,5,6,7,1,2,3]) (b 2 (b 19 (c 1 9 [8,7,6,5,4,3,2,0]) (b 13
    (c 2 0 [9,8,7,6,5,4,3,1]) (b 18 (c 1 7 [6,5,4,3,2,0,9,8]) (b 38 (c 2 0 [9,8,3,4,5,6,7,1]) (b
    69 (c 1 7 [8,9,6,5,4,3,2,0]) (b 16 (c 1 6 [5,4,3,2,0,9,8,7]) (b 14 (b 39 (c 1 4
    [5,6,7,8,9,3,2,0]) (b 36 (c 1 4 [5,6,3,2,0,9,8,7]) (l 3 5))) (l 1 7)))))))) (b 8 (b 7 (b 18 (c
    7 0 [9,8,1,2,3,4,5,6]) (b 79 (c 7 9 [8,0,1,2,3,4,5,6]) (b 19 (c 8 0 [9,1,2,3,4,5,6,7]) (b 69
    (c 6 9 [8,7,0,1,2,3,4,5]) (b 29 (c 1 7 [6,5,4,3,2,9,8,0]) (b 27 (b 24 (b 49 (b 39 (c 2 7
    [6,5,4,3,9,8,0,1]) (l 9 4)) (l 9 3)) (l 2 7)) (l 2 4))))))) (l 0 8)) (l 0 7)))))))) (b 68 (b
    57 (c 7 5 [4,3,2,1,0,9,8,6]) (b 79 (c 8 6 [5,4,3,2,1,0,9,7]) (b 5 (c 5 0 [9,8,6,7,1,2,3,4]) (b
    27 (c 6 8 [9,0,1,7,2,3,4,5]) (b 29 (c 6 8 [7,1,0,9,2,3,4,5]) (b 7 (c 6 8 [9,0,7,1,2,3,4,5]) (b
    2 (b 19 (c 1 9 [8,7,6,5,4,3,2,0]) (b 13 (c 2 0 [9,8,7,6,5,4,3,1]) (b 18 (c 1 7
    [6,5,4,3,2,0,9,8]) (b 38 (c 2 0 [9,8,3,4,5,6,7,1]) (b 69 (c 1 7 [8,9,6,5,4,3,2,0]) (b 16 (c 1
    6 [5,4,3,2,0,9,8,7]) (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 24 (b 3 (c 3 0
    [9,8,7,6,5,4,1,2]) (b 8 (b 35 (c 4 2 [1,0,9,8,7,6,5,3]) (b 59 (c 1 7 [6,8,9,5,4,3,2,0]) (l 5
    8))) (l 0 2))) (l 2 0))) (l 1 7)))))))) (b 8 (b 3 (b 25 (c 2 5 [4,3,0,9,8,6,7,1]) (l 2 4)) (l
    0 8)) (l 0 3))))))))) (b 8 (b 79 (c 7 9 [8,0,1,2,3,4,5,6]) (b 19 (c 8 0 [9,1,2,3,4,5,6,7]) (b
    29 (c 1 7 [6,5,4,3,2,9,8,0]) (b 69 (c 6 9 [0,8,7,1,2,3,4,5]) (b 49 (b 5 (c 4 9
    [8,7,6,5,0,1,2,3]) (b 38 (c 8 3 [2,1,0,9,4,5,6,7]) (b 37 (c 3 7 [6,5,4,9,8,0,1,2]) (b 39 (c 3
    9 [4,5,6,7,8,0,1,2]) (b 59 (c 4 9 [5,6,7,8,0,1,2,3]) (l 9 4)))))) (b 59 (b 39 (b 27 (c 2 7
    [6,5,4,3,9,8,0,1]) (b 47 (c 4 7 [6,5,9,8,0,1,2,3]) (b 14 (c 3 9 [0,8,7,6,5,4,1,2]) (b 46 (c 4
    6 [5,9,0,8,7,1,2,3]) (l 4 2))))) (l 9 5)) (l 9 3))))))) (b 2 (b 19 (c 1 9 [8,7,6,5,4,3,2,0])
    (b 13 (c 2 0 [9,8,7,6,5,4,3,1]) (b 18 (c 1 7 [6,5,4,3,2,0,9,8]) (b 58 (b 38 (c 2 0
    [9,8,3,4,5,6,7,1]) (l 8 5)) (l 8 3))))) (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 35 (c 4 2
    [1,0,9,8,7,6,5,3]) (b 38 (c 3 8 [9,0,1,7,6,5,4,2]) (b 58 (b 18 (b 29 (c 8 1 [0,9,2,3,4,5,6,7])
    (b 47 (c 7 4 [3,2,1,0,9,8,5,6]) (b 7 (c 7 0 [9,8,1,2,3,4,5,6]) (b 5 (b 3 (c 1 7
    [6,5,4,2,3,0,9,8]) (l 0 5)) (l 0 3))))) (l 8 5)) (l 8 1))))) (b 46 (b 35 (c 5 3
    [2,1,0,9,8,7,6,4]) (b 57 (c 6 4 [3,2,1,0,9,8,7,5]) (b 5 (c 4 6 [5,0,9,8,7,1,2,3]) (b 7 (b 3 (b
    29 (c 2 9 [8,7,6,5,4,3,0,1]) (b 27 (b 25 (c 2 5 [6,4,3,0,9,8,7,1]) (l 2 7)) (l 2 5))) (l 0 7))
    (l 0 3))))) (b 5 (b 49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 47 (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3])
    (b 29 (c 1 4 [3,2,9,8,7,6,5,0]) (l 2 7))) (l 4 7)) (l 4 1))) (b 7 (b 3 (b 29 (c 2 9
    [8,7,6,5,4,3,0,1]) (b 27 (b 25 (b 14 (c 4 1 [0,9,8,7,6,5,2,3]) (b 49 (c 2 5 [6,7,8,9,4,3,0,1])
    (l 4 7))) (l 2 7)) (l 2 5))) (l 0 7)) (l 0 3))))))))))))) (b 59 (b 48 (c 8 4
    [3,2,1,0,9,5,6,7]) (b 6 (c 5 9 [8,7,6,0,1,2,3,4]) (b 4 (b 39 (c 3 9 [8,7,6,5,4,0,1,2]) (b 36
    (c 3 6 [7,8,9,5,4,0,1,2]) (b 18 (c 4 0 [9,5,6,7,8,1,2,3]) (b 16 (b 27 (c 6 1
    [0,9,8,7,2,3,4,5]) (b 5 (c 5 0 [9,8,7,6,1,2,3,4]) (b 28 (c 5 9 [0,1,6,7,8,2,3,4]) (b 2 (c 1 6
    [7,8,9,5,4,3,2,0]) (b 35 (c 3 5 [4,0,9,8,7,6,1,2]) (b 37 (c 3 7 [8,9,0,4,5,6,1,2]) (b 57 (c 4
    0 [9,8,7,5,6,1,2,3]) (b 8 (c 5 9 [0,8,7,6,1,2,3,4]) (b 7 (c 0 4 [3,2,1,6,5,9,8,7]) (b 3 (c 0 3
    [2,1,6,7,8,9,5,4]) (l 0 4))))))))))) (b 13 (b 24 (c 3 1 [0,9,8,7,6,5,4,2]) (b 2 (c 2 0
    [9,8,7,6,5,4,3,1]) (b 29 (c 1 3 [2,9,8,7,6,5,4,0]) (b 25 (c 2 5 [6,7,8,9,0,4,3,1]) (b 26 (c 1
    3 [2,6,7,8,9,5,4,0]) (b 28 (c 2 8 [7,6,5,9,0,4,3,1]) (l 2 7))))))) (b 19 (b 14 (b 25 (c 4 1
    [0,9,8,7,6,5,2,3]) (b 2 (c 1 9 [8,7,6,5,4,3,2,0]) (b 3 (c 3 0 [9,8,7,6,5,4,1,2]) (b 8 (c 8 0
    [9,1,2,3,4,5,6,7]) (b 5 (c 0 4 [3,2,1,9,8,7,6,5]) (b 7 (b 69 (c 6 9 [8,7,0,1,2,3,4,5]) (b 38
    (c 3 8 [7,6,5,4,0,9,1,2]) (b 37 (b 35 (c 3 5 [6,7,8,9,0,4,1,2]) (l 3 7)) (l 3 5)))) (l 0
    4))))))) (l 1 9)) (l 1 4))))))) (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 3 (c 3 0
    [9,8,7,6,5,4,1,2]) (b 28 (c 4 1 [0,9,5,6,7,8,2,3]) (b 8 (b 79 (c 7 9 [8,0,1,2,3,4,5,6]) (b 19
    (c 8 0 [9,1,2,3,4,5,6,7]) (b 69 (c 5 9 [6,7,8,0,1,2,3,4]) (b 47 (c 4 7 [6,5,9,8,0,1,2,3]) (b
    49 (c 4 9 [5,6,7,8,0,1,2,3]) (b 39 (c 3 9 [0,8,7,6,5,4,1,2]) (b 29 (c 1 4 [3,2,9,5,6,7,8,0])
    (l 9 5)))))))) (b 5 (b 49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 16 (c 5 0 [9,8,7,6,1,2,3,4]) (b 29 (c 1
    4 [3,2,9,8,7,6,5,0]) (b 46 (c 4 6 [7,8,9,5,0,1,2,3]) (b 36 (c 3 6 [7,8,9,0,5,4,1,2]) (b 26 (c
    1 4 [3,2,6,7,8,9,5,0]) (b 69 (b 68 (b 57 (c 7 5 [4,3,2,1,0,9,8,6]) (b 79 (c 8 6
    [5,4,3,2,1,0,9,7]) (b 58 (c 8 5 [4,3,2,1,0,9,6,7]) (b 7 (c 6 9 [8,7,0,1,2,3,4,5]) (b 2 (b 19
    (c 1 9 [8,7,6,5,4,3,2,0]) (b 13 (c 2 0 [9,8,7,6,5,4,3,1]) (b 18 (c 5 0 [9,6,7,8,1,2,3,4]) (l 1
    4)))) (l 0 5)))))) (l 6 9)) (l 6 8)))))))) (b 7 (b 2 (b 19 (c 1 9 [8,7,6,5,4,3,2,0]) (b 13 (c
    2 0 [9,8,7,6,5,4,3,1]) (b 18 (c 7 0 [9,8,1,2,3,4,5,6]) (b 16 (c 1 6 [7,8,9,5,4,3,2,0]) (l 1
    4))))) (l 0 7)) (l 0 2))))))) (b 18 (b 29 (c 8 1 [0,9,2,3,4,5,6,7]) (b 7 (c 7 0
    [9,8,1,2,3,4,5,6]) (b 26 (c 5 9 [0,1,8,7,6,2,3,4]) (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 35
    (c 4 2 [1,0,9,8,7,6,5,3]) (b 39 (c 3 9 [0,1,8,7,6,5,4,2]) (b 38 (c 4 2 [1,0,9,5,6,7,8,3]) (b
    36 (c 3 6 [7,8,1,0,9,5,4,2]) (b 37 (b 3 (c 2 4 [5,6,7,3,0,9,8,1]) (l 3 7)) (l 3 0))))))) (b 46
    (b 35 (c 5 3 [2,1,0,9,8,7,6,4]) (b 57 (c 6 4 [3,2,1,0,9,8,7,5]) (b 5 (c 4 6 [7,8,9,5,0,1,2,3])
    (b 38 (c 5 9 [0,1,2,3,8,7,6,4]) (b 58 (c 5 8 [7,6,4,3,2,1,0,9]) (b 25 (c 4 6
    [7,8,1,0,9,5,2,3]) (l 5 9))))))) (b 49 (b 47 (b 36 (c 6 3 [2,1,0,9,8,7,4,5]) (b 5 (c 4 9
    [8,7,6,5,0,1,2,3]) (b 38 (c 8 3 [2,1,0,9,4,5,6,7]) (b 58 (c 7 4 [3,2,1,0,9,8,5,6]) (b 25 (c 4
    9 [0,1,8,7,6,5,2,3]) (b 3 (c 3 0 [9,4,5,6,7,8,1,2]) (b 8 (c 4 7 [6,5,9,8,0,1,2,3]) (l 0
    2)))))))) (l 4 9)) (l 4 7))))))) (b 16 (b 27 (c 6 1 [0,9,8,7,2,3,4,5]) (b 5 (c 5 0
    [9,8,7,6,1,2,3,4]) (b 28 (c 5 9 [0,1,6,7,8,2,3,4]) (b 2 (c 1 6 [7,8,9,5,4,3,2,0]) (b 8 (c 5 9
    [0,8,7,6,1,2,3,4]) (b 7 (b 3 (b 29 (c 2 9 [8,7,6,5,4,3,0,1]) (b 69 (c 6 9 [8,7,0,1,2,3,4,5])
    (b 26 (c 2 6 [7,8,9,5,4,3,0,1]) (b 25 (c 2 5 [4,3,0,9,8,7,6,1]) (l 2 4))))) (l 0 7)) (l 0
    3))))))) (b 19 (b 13 (b 24 (c 3 1 [0,9,8,7,6,5,4,2]) (b 2 (c 1 9 [8,7,6,5,4,3,2,0]) (b 8 (c 8
    0 [9,1,2,3,4,5,6,7]) (b 46 (b 35 (c 5 3 [2,1,0,9,8,7,6,4]) (b 57 (c 6 4 [3,2,1,0,9,8,7,5]) (b
    5 (c 4 6 [7,8,9,5,0,1,2,3]) (b 7 (c 4 6 [5,9,8,7,0,1,2,3]) (l 0 3))))) (b 49 (b 47 (b 36 (c 6
    3 [2,1,0,9,8,7,4,5]) (b 5 (c 4 9 [8,7,6,5,0,1,2,3]) (b 7 (b 3 (b 29 (c 2 9 [8,7,6,5,4,3,0,1])
    (b 38 (c 8 3 [2,1,0,9,4,5,6,7]) (b 58 (c 7 4 [3,2,1,0,9,8,5,6]) (b 68 (c 5 9
    [8,6,7,0,1,2,3,4]) (l 8 2))))) (l 0 7)) (l 0 3)))) (l 4 9)) (l 4 7)))))) (l 1 9)) (l 1
    3)))))))) (b 37 (b 26 (c 6 2 [1,0,9,8,7,3,4,5]) (b 48 (c 7 3 [2,1,0,9,8,4,5,6]) (b 14 (b 25 (c
    4 1 [0,9,8,7,6,5,2,3]) (b 3 (c 3 0 [9,8,7,6,5,4,1,2]) (b 28 (c 3 7 [6,5,4,1,0,9,8,2]) (b 6 (c
    3 7 [8,9,0,6,5,4,1,2]) (b 5 (b 49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 16 (c 5 0 [9,8,7,6,1,2,3,4]) (b
    29 (c 1 4 [3,2,9,8,7,6,5,0]) (b 36 (c 3 6 [7,8,9,0,5,4,1,2]) (b 46 (c 3 7 [8,9,0,5,6,4,1,2])
    (b 69 (b 68 (c 3 7 [6,8,9,0,5,4,1,2]) (l 6 9)) (l 6 8))))))) (b 58 (b 47 (c 7 4
    [3,2,1,0,9,8,5,6]) (b 69 (c 8 5 [4,3,2,1,0,9,6,7]) (b 24 (c 4 2 [1,0,9,8,5,6,7,3]) (b 46 (c 5
    8 [9,0,1,2,3,7,6,4]) (b 27 (c 4 1 [0,9,8,5,6,7,2,3]) (b 29 (b 2 (c 2 0 [9,8,5,6,7,3,4,1]) (l 2
    9)) (l 2 0))))))) (b 57 (b 35 (b 24 (c 4 2 [1,0,9,8,7,6,5,3]) (b 46 (c 5 3 [2,1,0,9,8,7,6,4])
    (b 68 (c 7 5 [4,3,2,1,0,9,8,6]) (b 2 (c 2 0 [9,8,7,6,5,3,4,1]) (b 29 (b 27 (b 16 (c 6 1
    [0,9,8,7,2,3,4,5]) (b 69 (b 36 (c 3 6 [5,4,1,0,9,8,7,2]) (l 6 9)) (l 6 3))) (l 2 9)) (l 2
    7)))))) (l 5 7)) (l 5 3)))))))) (b 16 (b 27 (c 6 1 [0,9,8,7,2,3,4,5]) (b 5 (c 5 0
    [9,8,7,6,1,2,3,4]) (b 24 (c 3 7 [8,9,0,1,6,5,4,2]) (b 2 (c 2 0 [9,8,7,3,4,5,6,1]) (b 4 (c 3 7
    [8,9,0,4,5,6,1,2]) (b 25 (b 36 (c 5 2 [1,0,9,8,7,6,3,4]) (b 68 (c 5 2 [1,0,9,8,6,7,3,4]) (b 46
    (c 4 6 [5,2,1,0,9,8,7,3]) (b 49 (b 47 (c 4 7 [8,9,0,1,6,5,2,3]) (l 4 9)) (l 4 7))))) (b 29 (b
    28 (c 2 8 [7,3,4,5,6,1,0,9]) (l 2 9)) (l 2 8)))))))) (b 18 (b 29 (c 8 1 [0,9,2,3,4,5,6,7]) (b
    7 (c 7 0 [9,8,1,2,3,4,5,6]) (b 4 (c 3 7 [6,5,4,0,9,8,1,2]) (b 49 (b 5 (c 4 9
    [8,7,6,5,0,1,2,3]) (b 38 (c 8 3 [2,1,0,9,4,5,6,7]) (b 6 (c 3 7 [8,9,4,5,6,0,1,2]) (b 8 (c 3 7
    [6,5,4,9,8,0,1,2]) (b 3 (c 3 0 [9,4,5,6,7,8,1,2]) (l 0 2)))))) (b 24 (b 13 (c 3 1
    [0,9,8,7,6,5,4,2]) (b 19 (b 2 (c 1 9 [8,7,6,5,4,3,2,0]) (b 35 (c 4 2 [1,0,9,8,7,6,5,3]) (b 8
    (c 8 0 [9,1,2,3,4,5,6,7]) (b 3 (c 1 9 [8,7,6,5,4,2,3,0]) (b 6 (c 1 9 [8,7,3,2,4,5,6,0]) (l 0
    5)))))) (l 1 8))) (b 47 (b 46 (b 35 (c 5 3 [2,1,0,9,8,7,6,4]) (b 36 (c 6 3 [2,1,0,9,8,7,4,5])
    (b 57 (c 6 4 [3,2,1,0,9,8,7,5]) (b 58 (c 7 4 [3,2,1,0,9,8,5,6]) (b 25 (c 4 6
    [5,2,1,0,9,8,7,3]) (l 5 0)))))) (l 4 7)) (l 4 6))))))) (b 19 (b 13 (b 24 (c 3 1
    [0,9,8,7,6,5,4,2]) (b 2 (c 1 9 [8,7,6,5,4,3,2,0]) (b 8 (c 8 0 [9,1,2,3,4,5,6,7]) (b 28 (b 39
    (c 8 2 [1,0,9,3,4,5,6,7]) (b 3 (c 2 8 [7,6,5,4,3,0,9,1]) (b 7 (c 1 9 [8,2,3,4,5,6,7,0]) (b 27
    (c 2 7 [6,5,4,3,1,0,9,8]) (b 29 (c 2 8 [7,6,5,4,3,1,0,9]) (b 25 (b 36 (c 5 2
    [1,0,9,8,7,6,3,4]) (b 4 (c 1 9 [8,7,6,5,2,3,4,0]) (b 6 (c 2 8 [7,3,4,5,6,0,9,1]) (l 0 5)))) (l
    2 8))))))) (b 4 (b 39 (c 3 9 [8,7,6,5,4,0,1,2]) (b 29 (c 1 3 [2,9,8,7,6,5,4,0]) (b 27 (b 25 (c
    1 9 [8,7,6,5,2,3,4,0]) (l 2 7)) (l 2 5)))) (b 6 (b 27 (c 1 9 [8,7,2,3,4,5,6,0]) (b 29 (c 2 9
    [8,7,3,4,5,6,0,1]) (l 2 5))) (b 68 (b 57 (c 7 5 [4,3,2,1,0,9,8,6]) (b 79 (c 8 6
    [5,4,3,2,1,0,9,7]) (b 25 (c 5 2 [1,0,9,8,6,7,3,4]) (b 29 (b 27 (c 6 8 [9,0,1,2,7,3,4,5]) (l 2
    9)) (l 2 7))))) (b 58 (b 38 (b 27 (c 7 2 [1,0,9,8,3,4,5,6]) (b 29 (b 25 (b 3 (c 2 9
    [8,7,6,5,4,3,0,1]) (b 7 (c 2 9 [8,3,4,5,6,7,0,1]) (l 0 5))) (l 2 9)) (l 2 5))) (l 8 5)) (l 8
    3))))))))) (l 1 9)) (l 1 3))))))) (b 39 (b 28 (c 8 2 [1,0,9,3,4,5,6,7]) (b 4 (c 3 9
    [8,7,6,5,4,0,1,2]) (b 48 (b 7 (c 3 9 [8,4,5,6,7,0,1,2]) (b 25 (c 4 8 [7,6,5,2,1,0,9,3]) (b 5
    (b 49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 16 (c 5 0 [9,8,7,6,1,2,3,4]) (b 24 (c 2 4
    [3,9,8,7,6,5,0,1]) (b 26 (c 2 6 [7,8,9,3,4,5,0,1]) (b 46 (c 3 9 [8,7,6,4,5,0,1,2]) (b 79 (c 4
    8 [9,7,6,5,0,1,2,3]) (b 19 (c 4 8 [7,6,5,0,9,1,2,3]) (b 14 (c 3 9 [0,5,6,7,8,4,1,2]) (b 18 (b
    13 (b 47 (c 4 7 [6,5,0,9,8,1,2,3]) (l 4 8)) (l 1 8)) (l 1 3)))))))))) (b 57 (b 46 (c 6 4
    [3,2,1,0,9,8,7,5]) (b 68 (c 7 5 [4,3,2,1,0,9,8,6]) (b 36 (c 5 7 [6,3,2,1,0,9,8,4]) (b 69 (c 6
    9 [0,1,2,3,4,8,7,5]) (b 26 (c 4 8 [7,5,6,2,1,0,9,3]) (b 16 (b 6 (c 5 7 [8,9,0,6,1,2,3,4]) (l 6
    1)) (l 6 0))))))) (b 58 (b 35 (b 24 (c 4 2 [1,0,9,8,7,6,5,3]) (b 46 (c 5 3 [2,1,0,9,8,7,6,4])
    (b 47 (c 7 4 [3,2,1,0,9,8,5,6]) (b 79 (c 7 9 [0,1,2,3,4,8,5,6]) (l 7 2))))) (l 5 8)) (l 5
    3)))))) (b 47 (b 36 (c 6 3 [2,1,0,9,8,7,4,5]) (b 58 (c 7 4 [3,2,1,0,9,8,5,6]) (b 6 (c 3 9
    [8,7,4,5,6,0,1,2]) (b 25 (b 14 (c 4 1 [0,9,8,7,6,5,2,3]) (b 38 (c 4 7 [6,5,2,1,0,9,8,3]) (b 16
    (c 4 7 [8,9,0,1,6,5,2,3]) (b 8 (c 2 5 [6,7,4,3,9,8,0,1]) (b 68 (c 4 7 [8,6,5,2,1,0,9,3]) (l 8
    1)))))) (b 5 (b 49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 16 (c 5 0 [9,8,7,6,1,2,3,4]) (b 24 (c 2 4
    [3,9,8,7,6,5,0,1]) (b 26 (c 2 6 [7,8,9,3,4,5,0,1]) (b 46 (c 3 9 [8,7,6,4,5,0,1,2]) (b 14 (b 69
    (c 4 7 [8,9,6,5,0,1,2,3]) (l 6 8)) (l 4 7))))))) (b 57 (b 35 (b 24 (c 4 2 [1,0,9,8,7,6,5,3])
    (b 46 (c 5 3 [2,1,0,9,8,7,6,4]) (b 68 (c 7 5 [4,3,2,1,0,9,8,6]) (b 26 (c 4 7
    [8,9,0,1,2,6,5,3]) (b 69 (b 16 (b 27 (c 6 1 [0,9,8,7,2,3,4,5]) (b 29 (b 2 (c 1 6
    [5,4,7,8,9,3,2,0]) (l 2 9)) (l 2 0))) (l 6 9)) (l 6 1)))))) (l 5 7)) (l 5 3))))))) (b 7 (b 18
    (c 7 0 [9,8,1,2,3,4,5,6]) (b 69 (c 6 9 [8,7,0,1,2,3,4,5]) (b 26 (c 2 6 [5,4,3,9,8,7,0,1]) (b
    14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 3 (c 3 0 [9,8,7,6,5,4,1,2]) (b 2 (c 1 4
    [5,6,7,8,9,3,2,0]) (b 38 (c 3 8 [9,0,7,6,5,4,1,2]) (b 8 (c 3 9 [0,8,7,6,5,4,1,2]) (b 68 (c 3 9
    [0,7,8,6,5,4,1,2]) (l 8 5))))))) (b 16 (b 27 (c 6 1 [0,9,8,7,2,3,4,5]) (b 5 (c 5 0
    [9,8,7,6,1,2,3,4]) (b 29 (c 1 6 [5,4,3,2,9,8,7,0]) (b 58 (c 5 8 [9,0,7,6,1,2,3,4]) (b 24 (c 1
    6 [5,4,2,3,9,8,7,0]) (b 25 (b 2 (c 1 6 [7,8,9,3,4,5,2,0]) (l 2 5)) (l 2 0))))))) (b 19 (b 13
    (b 24 (c 3 1 [0,9,8,7,6,5,4,2]) (b 49 (b 46 (b 2 (c 1 9 [8,7,6,5,4,3,2,0]) (b 35 (c 5 3
    [2,1,0,9,8,7,6,4]) (b 5 (c 4 9 [8,7,6,5,0,1,2,3]) (b 38 (c 8 3 [2,1,0,9,4,5,6,7]) (b 57 (c 6 4
    [3,2,1,0,9,8,7,5]) (b 58 (c 4 9 [8,5,6,7,0,1,2,3]) (l 5 2))))))) (l 4 9)) (l 4 6))) (l 1 9))
    (l 1 3))))))) (b 27 (b 16 (c 6 1 [0,9,8,7,2,3,4,5]) (b 38 (c 7 2 [1,0,9,8,3,4,5,6]) (b 6 (c 2
    7 [8,9,3,4,5,6,0,1]) (b 8 (c 2 7 [6,5,4,3,9,8,0,1]) (b 68 (c 6 8 [7,2,1,0,9,3,4,5]) (b 58 (b
    18 (b 29 (c 8 1 [0,9,2,3,4,5,6,7]) (b 69 (c 8 5 [4,3,2,1,0,9,6,7]) (b 2 (c 2 0
    [9,3,4,5,6,7,8,1]) (b 5 (b 3 (c 2 7 [6,5,4,3,0,9,8,1]) (l 0 5)) (l 0 3))))) (l 8 5)) (l 8
    1))))))) (b 79 (b 57 (b 46 (c 6 4 [3,2,1,0,9,8,7,5]) (b 68 (c 7 5 [4,3,2,1,0,9,8,6]) (b 8 (c 7
    9 [8,0,1,2,3,4,5,6]) (b 6 (b 25 (c 2 5 [4,3,9,8,7,6,0,1]) (b 69 (c 5 7 [8,9,6,0,1,2,3,4]) (b
    49 (c 4 9 [8,7,5,6,0,1,2,3]) (b 24 (c 2 4 [3,9,8,7,5,6,0,1]) (l 4 1))))) (b 26 (b 5 (c 2 6
    [7,8,9,3,4,5,0,1]) (b 3 (b 2 (b 19 (c 1 9 [8,7,6,5,4,3,2,0]) (b 13 (c 2 0 [9,8,7,6,5,4,3,1])
    (b 29 (c 2 9 [8,7,6,5,4,3,0,1]) (b 14 (c 3 0 [9,8,7,6,5,4,1,2]) (b 18 (c 1 8
    [9,7,6,5,4,3,2,0]) (l 1 6)))))) (l 0 3)) (l 0 2))) (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 35
    (c 4 2 [1,0,9,8,7,6,5,3]) (b 3 (c 2 4 [5,6,7,8,9,3,0,1]) (b 5 (c 2 4 [3,9,8,7,6,5,0,1]) (l 0
    2))))) (b 49 (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 29 (b 2 (c 1 4 [5,6,7,8,9,3,2,0]) (l 2
    9)) (l 2 0))) (l 4 9)) (l 4 1)))))))) (l 7 9)) (l 7 5)))))))) (b 19 (b 2 (c 1 9
    [8,7,6,5,4,3,2,0]) (b 8 (c 8 0 [9,1,2,3,4,5,6,7]) (b 5 (b 49 (c 4 9 [8,7,6,5,0,1,2,3]) (b 16
    (c 5 0 [9,8,7,6,1,2,3,4]) (b 4 (c 0 4 [3,2,1,9,8,7,6,5]) (b 6 (c 0 5 [4,3,2,1,9,8,7,6]) (b 26
    (c 1 9 [8,7,6,2,3,4,5,0]) (b 48 (c 4 8 [7,6,5,0,9,1,2,3]) (b 28 (b 3 (c 2 8 [7,6,5,4,3,0,9,1])
    (b 7 (c 1 9 [8,2,3,4,5,6,7,0]) (l 0 5))) (b 46 (b 35 (c 5 3 [2,1,0,9,8,7,6,4]) (b 57 (c 6 4
    [3,2,1,0,9,8,7,5]) (b 3 (c 0 3 [2,1,9,8,7,6,4,5]) (b 7 (c 0 5 [6,4,3,2,1,9,8,7]) (l 0 5)))))
    (b 24 (b 13 (c 3 1 [0,9,8,7,6,5,4,2]) (b 35 (c 4 2 [1,0,9,8,7,6,5,3]) (b 3 (c 1 9
    [8,7,6,5,4,2,3,0]) (b 7 (b 38 (c 2 4 [3,8,7,6,5,0,9,1]) (l 3 6)) (l 0 5))))) (b 47 (b 14 (b 25
    (c 4 1 [0,9,8,7,6,5,2,3]) (b 29 (c 1 4 [3,2,9,8,7,6,5,0]) (l 2 7))) (l 4 7)) (l 4 1)))))))))))
    (b 35 (b 24 (c 4 2 [1,0,9,8,7,6,5,3]) (b 46 (c 5 3 [2,1,0,9,8,7,6,4]) (b 4 (b 25 (c 1 9
    [8,7,6,5,2,3,4,0]) (b 3 (c 0 3 [2,1,9,8,7,6,5,4]) (b 29 (c 2 9 [8,7,6,5,3,4,0,1]) (b 49 (c 3 5
    [6,7,8,9,4,0,1,2]) (b 38 (c 3 8 [7,6,5,4,0,9,1,2]) (b 14 (c 3 5 [6,7,8,9,0,4,1,2]) (b 16 (c 3
    5 [4,0,9,8,7,6,1,2]) (b 6 (c 0 4 [5,3,2,1,9,8,7,6]) (b 7 (b 18 (c 7 0 [9,8,1,2,3,4,5,6]) (b 13
    (b 69 (c 6 9 [8,7,0,1,2,3,4,5]) (b 79 (b 68 (c 8 6 [5,4,3,2,1,0,9,7]) (b 36 (c 0 4
    [5,6,3,2,1,9,8,7]) (l 6 2))) (l 9 1))) (l 1 9))) (l 0 4)))))))))) (b 6 (b 27 (c 1 9
    [8,7,2,3,4,5,6,0]) (b 49 (c 3 5 [4,9,8,7,6,0,1,2]) (b 7 (c 0 6 [5,4,3,2,1,9,8,7]) (b 3 (b 29
    (c 2 9 [8,7,6,5,4,3,0,1]) (b 14 (c 3 0 [9,8,7,6,5,4,1,2]) (b 48 (c 3 5 [4,8,7,6,0,9,1,2]) (l 4
    7)))) (l 0 6))))) (b 7 (b 3 (b 29 (c 2 9 [8,7,6,5,4,3,0,1]) (b 14 (c 3 0 [9,8,7,6,5,4,1,2]) (b
    18 (c 7 0 [9,8,1,2,3,4,5,6]) (b 69 (c 6 9 [8,7,0,1,2,3,4,5]) (b 28 (c 2 8 [7,6,5,4,3,0,9,1])
    (b 68 (c 6 8 [7,0,9,1,2,3,4,5]) (b 26 (c 0 3 [4,5,6,2,1,9,8,7]) (b 27 (b 25 (b 36 (c 5 2
    [1,0,9,8,7,6,3,4]) (l 6 1)) (l 2 7)) (l 2 5))))))))) (l 0 7)) (l 0 3)))))) (b 57 (b 46 (c 6 4
    [3,2,1,0,9,8,7,5]) (b 68 (c 7 5 [4,3,2,1,0,9,8,6]) (b 6 (b 27 (c 1 9 [8,7,2,3,4,5,6,0]) (b 7
    (c 0 6 [5,4,3,2,1,9,8,7]) (b 69 (c 5 7 [8,9,6,0,1,2,3,4]) (b 49 (c 4 9 [8,7,5,6,0,1,2,3]) (b
    18 (c 5 7 [6,0,9,8,1,2,3,4]) (b 58 (c 5 8 [7,6,0,9,1,2,3,4]) (b 25 (b 14 (c 4 1
    [0,9,8,7,6,5,2,3]) (b 36 (c 5 2 [1,0,9,8,7,6,3,4]) (b 4 (c 1 9 [8,7,6,5,2,3,4,0]) (b 3 (c 0 3
    [4,5,2,1,9,8,7,6]) (l 0 6))))) (l 5 7)))))))) (b 3 (b 29 (c 2 9 [8,7,6,5,4,3,0,1]) (b 14 (c 3
    0 [9,8,7,6,5,4,1,2]) (b 4 (c 0 3 [2,1,9,8,7,6,5,4]) (b 7 (b 18 (c 7 0 [9,8,1,2,3,4,5,6]) (b 69
    (c 6 9 [8,7,0,1,2,3,4,5]) (b 24 (c 1 9 [8,7,6,5,4,2,3,0]) (b 28 (c 2 8 [7,6,5,4,3,0,9,1]) (b
    26 (c 0 3 [4,5,6,2,1,9,8,7]) (b 27 (b 25 (b 36 (c 5 2 [1,0,9,8,7,6,3,4]) (l 6 1)) (l 2 7)) (l
    2 5))))))) (l 0 3))))) (b 7 (b 4 (b 18 (c 7 0 [9,8,1,2,3,4,5,6]) (b 69 (c 6 9
    [8,7,0,1,2,3,4,5]) (b 25 (c 1 9 [8,7,6,5,2,3,4,0]) (b 58 (c 0 4 [3,2,1,9,8,5,6,7]) (l 5 7)))))
    (l 0 7)) (l 0 4)))))) (b 58 (b 25 (b 14 (c 4 1 [0,9,8,7,6,5,2,3]) (b 36 (c 5 2
    [1,0,9,8,7,6,3,4]) (b 47 (c 7 4 [3,2,1,0,9,8,5,6]) (b 69 (c 8 5 [4,3,2,1,0,9,6,7]) (b 4 (c 1 9
    [8,7,6,5,2,3,4,0]) (b 6 (c 5 8 [7,6,0,9,1,2,3,4]) (b 7 (b 3 (b 29 (c 2 9 [8,7,6,5,4,3,0,1]) (b
    18 (c 7 0 [9,8,1,2,3,4,5,6]) (b 24 (c 1 9 [8,7,6,5,4,2,3,0]) (b 49 (c 2 5 [6,7,8,9,4,3,0,1])
    (b 48 (c 0 3 [2,1,9,8,4,5,6,7]) (l 4 6)))))) (l 0 7)) (l 0 3)))))))) (l 5 8)) (l 5 2))))))) (b
    13 (b 24 (c 3 1 [0,9,8,7,6,5,4,2]) (b 2 (c 2 0 [9,8,7,6,5,4,3,1]) (b 29 (b 18 (c 8 1
    [0,9,2,3,4,5,6,7]) (b 3 (c 2 9 [8,7,6,5,4,3,0,1]) (b 4 (c 1 3 [2,9,8,7,6,5,4,0]) (b 28 (c 2 8
    [7,6,5,4,3,1,0,9]) (b 8 (c 2 9 [0,8,7,6,5,4,3,1]) (b 7 (b 69 (c 6 9 [8,7,0,1,2,3,4,5]) (b 16
    (c 1 6 [5,4,3,2,9,8,7,0]) (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 5 (c 1 4 [3,2,9,8,7,6,5,0])
    (b 6 (c 0 6 [5,4,3,1,2,9,8,7]) (l 0 7)))) (l 1 3)))) (b 6 (b 5 (c 0 5 [4,3,1,2,9,8,7,6]) (l 0
    6)) (l 0 5)))))))) (b 79 (b 68 (c 8 6 [5,4,3,2,1,0,9,7]) (b 8 (c 7 9 [8,0,1,2,3,4,5,6]) (b 28
    (b 3 (c 2 8 [9,7,6,5,4,3,0,1]) (b 38 (c 7 9 [0,1,2,8,3,4,5,6]) (b 18 (c 7 9 [0,1,8,2,3,4,5,6])
    (b 7 (c 2 8 [9,0,7,6,5,4,3,1]) (b 27 (c 2 7 [6,5,4,3,1,0,9,8]) (b 16 (c 6 1 [0,9,7,8,2,3,4,5])
    (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 26 (c 2 6 [5,4,3,1,0,9,7,8]) (l 2 8))) (l 1 3))))))))
    (b 26 (b 38 (c 6 2 [1,0,9,7,8,3,4,5]) (b 5 (c 2 6 [7,8,9,0,5,4,3,1]) (b 25 (c 2 5
    [4,3,1,0,9,8,7,6]) (b 27 (c 2 6 [5,4,3,1,0,9,8,7]) (l 2 6))))) (b 27 (b 25 (b 14 (c 4 1
    [0,9,8,7,6,5,2,3]) (b 16 (c 6 1 [0,9,8,7,2,3,4,5]) (b 18 (b 36 (c 5 2 [1,0,9,8,7,6,3,4]) (b 38
    (c 7 2 [1,0,9,8,3,4,5,6]) (b 7 (c 7 0 [9,8,1,2,3,4,5,6]) (b 3 (c 2 7 [6,5,4,3,0,9,8,1]) (b 35
    (b 46 (c 5 3 [2,1,0,9,8,7,6,4]) (b 69 (c 6 9 [0,1,8,7,2,3,4,5]) (l 6 0))) (l 3 1)))))) (l 1
    3)))) (l 2 7)) (l 2 5)))))) (b 69 (b 49 (b 5 (c 4 9 [8,7,6,5,0,1,2,3]) (b 38 (c 8 3
    [2,1,0,9,4,5,6,7]) (b 58 (c 8 5 [4,3,2,1,0,9,6,7]) (b 7 (c 6 9 [8,7,0,1,2,3,4,5]) (b 28 (c 3 1
    [0,9,4,5,6,7,8,2]) (b 57 (b 46 (c 6 4 [3,2,1,0,9,8,7,5]) (b 68 (c 7 5 [4,3,2,1,0,9,8,6]) (b 6
    (c 5 7 [8,9,6,0,1,2,3,4]) (b 8 (c 5 7 [6,9,8,0,1,2,3,4]) (b 4 (b 3 (b 48 (c 6 9
    [0,1,2,3,4,8,7,5]) (l 8 1)) (l 0 4)) (l 0 3)))))) (b 35 (b 25 (b 47 (b 27 (b 14 (c 4 1
    [0,9,8,7,6,5,2,3]) (b 16 (c 6 1 [0,9,8,7,2,3,4,5]) (b 18 (c 4 9 [0,1,8,7,6,5,2,3]) (l 1 3))))
    (l 7 4)) (l 7 2)) (l 5 3)) (l 5 2)))))))) (l 9 6)) (l 9 4)))))) (b 35 (b 24 (c 4 2
    [1,0,9,8,7,6,5,3]) (b 46 (c 5 3 [2,1,0,9,8,7,6,4]) (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 3
    (c 3 0 [9,8,7,6,5,4,1,2]) (b 26 (c 3 5 [4,1,0,9,8,7,6,2]) (b 2 (c 2 0 [9,8,7,6,5,3,4,1]) (b 4
    (c 3 5 [6,7,8,9,0,4,1,2]) (b 29 (b 18 (c 8 1 [0,9,2,3,4,5,6,7]) (b 16 (b 27 (c 6 1
    [0,9,8,7,2,3,4,5]) (b 28 (c 2 8 [7,6,5,3,4,1,0,9]) (l 2 9))) (l 1 4))) (b 28 (b 27 (c 2 7
    [6,5,3,4,1,0,9,8]) (l 2 8)) (l 2 7)))))))) (b 18 (b 16 (b 27 (c 6 1 [0,9,8,7,2,3,4,5]) (b 29
    (c 8 1 [0,9,2,3,4,5,6,7]) (b 5 (c 5 0 [9,8,7,6,1,2,3,4]) (b 7 (c 7 0 [9,8,1,2,3,4,5,6]) (b 4
    (c 3 5 [4,0,9,8,7,6,1,2]) (b 79 (b 68 (c 8 6 [5,4,3,2,1,0,9,7]) (b 8 (c 7 9 [8,0,1,2,3,4,5,6])
    (b 2 (c 1 8 [9,7,6,5,4,3,2,0]) (b 6 (c 6 0 [9,7,8,1,2,3,4,5]) (l 0 3))))) (b 57 (b 47 (b 69 (b
    49 (b 36 (c 6 3 [2,1,0,9,8,7,4,5]) (b 38 (c 8 3 [2,1,0,9,4,5,6,7]) (b 3 (c 3 0
    [9,4,5,6,7,8,1,2]) (l 3 5)))) (l 9 6)) (l 9 4)) (l 7 5)) (l 7 4)))))))) (l 1 8)) (l 1 6)))))
    (b 57 (b 46 (c 6 4 [3,2,1,0,9,8,7,5]) (b 68 (c 7 5 [4,3,2,1,0,9,8,6]) (b 16 (b 27 (c 6 1
    [0,9,8,7,2,3,4,5]) (b 5 (c 5 0 [9,8,7,6,1,2,3,4]) (b 26 (c 5 7 [8,9,0,1,6,2,3,4]) (b 28 (c 5 7
    [6,1,0,9,8,2,3,4]) (b 4 (c 4 0 [9,8,7,5,6,1,2,3]) (b 6 (c 5 7 [8,9,0,6,1,2,3,4]) (b 3 (b 29 (c
    2 9 [8,7,6,5,4,3,0,1]) (b 14 (c 3 0 [9,8,7,6,5,4,1,2]) (b 18 (b 7 (c 7 0 [9,8,1,2,3,4,5,6]) (b
    49 (c 3 0 [9,4,5,6,7,8,1,2]) (b 79 (b 69 (b 8 (c 7 9 [8,0,1,2,3,4,5,6]) (b 2 (c 1 8
    [9,7,6,5,4,3,2,0]) (l 0 3))) (l 9 7)) (l 9 6)))) (l 1 6)))) (b 38 (b 36 (b 25 (c 5 2
    [1,0,9,8,7,6,3,4]) (b 58 (b 47 (c 6 3 [2,1,0,9,8,7,4,5]) (b 49 (c 8 3 [2,1,0,9,4,5,6,7]) (b 69
    (c 8 5 [4,3,2,1,0,9,6,7]) (b 79 (b 29 (c 5 8 [7,6,1,0,9,2,3,4]) (l 9 7)) (l 9 2))))) (l 5 7)))
    (l 3 8)) (l 3 6))))))))) (b 18 (b 14 (b 25 (c 4 1 [0,9,8,7,6,5,2,3]) (b 29 (c 8 1
    [0,9,2,3,4,5,6,7]) (b 3 (c 3 0 [9,8,7,6,5,4,1,2]) (b 38 (b 36 (b 27 (c 7 2 [1,0,9,8,3,4,5,6])
    (b 47 (c 6 3 [2,1,0,9,8,7,4,5]) (b 49 (c 8 3 [2,1,0,9,4,5,6,7]) (b 79 (b 69 (b 7 (c 7 0
    [9,8,1,2,3,4,5,6]) (b 8 (c 7 9 [8,0,1,2,3,4,5,6]) (b 58 (c 8 5 [4,3,2,1,0,9,6,7]) (b 5 (c 5 0
    [9,6,7,8,1,2,3,4]) (l 5 7))))) (l 9 7)) (l 9 6))))) (l 3 8)) (l 3 6))))) (l 1 8)) (l 1 4)))))
    (b 79 (b 68 (c 8 6 [5,4,3,2,1,0,9,7]) (b 8 (c 7 9 [8,0,1,2,3,4,5,6]) (b 38 (b 27 (c 7 2
    [1,0,9,8,3,4,5,6]) (b 49 (c 8 3 [2,1,0,9,4,5,6,7]) (b 4 (c 3 8 [9,7,6,5,4,0,1,2]) (b 26 (c 6 2
    [1,0,9,7,8,3,4,5]) (b 28 (c 7 9 [0,1,2,8,3,4,5,6]) (b 48 (c 7 9 [0,1,2,3,8,4,5,6]) (b 14 (b 25
    (c 4 1 [0,9,8,7,6,5,2,3]) (b 58 (b 5 (b 3 (c 3 0 [9,8,7,6,5,4,1,2]) (b 36 (c 3 6
    [7,8,9,0,5,4,1,2]) (l 3 8))) (l 5 8)) (l 5 0))) (b 18 (b 16 (b 29 (c 8 1 [0,9,2,3,4,5,6,7]) (b
    69 (b 5 (c 5 0 [9,8,7,6,1,2,3,4]) (b 58 (c 8 5 [4,3,2,1,0,9,6,7]) (l 5 2))) (l 9 7))) (l 1 8))
    (l 1 6))))))))) (b 36 (b 3 (b 29 (c 2 9 [8,7,6,5,4,3,0,1]) (b 14 (c 3 0 [9,8,7,6,5,4,1,2]) (b
    18 (b 16 (b 27 (c 6 1 [0,9,8,7,2,3,4,5]) (b 25 (c 5 2 [1,0,9,8,7,6,3,4]) (b 58 (b 5 (c 5 0
    [9,8,7,6,1,2,3,4]) (l 5 8)) (l 5 0)))) (l 1 8)) (l 1 6)))) (l 3 6)) (l 3 0))))) (b 14 (b 25 (c
    4 1 [0,9,8,7,6,5,2,3]) (b 58 (b 5 (b 3 (c 3 0 [9,8,7,6,5,4,1,2]) (b 38 (b 36 (c 3 6
    [7,8,9,0,5,4,1,2]) (l 3 8)) (l 3 6))) (l 5 8)) (l 5 0))) (b 18 (b 16 (b 27 (c 6 1
    [0,9,8,7,2,3,4,5]) (b 47 (b 7 (c 7 0 [9,8,1,2,3,4,5,6]) (l 7 4)) (l 7 0))) (l 1 8)) (l 1
    6))))))))))))

set_option maxHeartbeats 60000000 in
theorem ok10 : check 10 4 0 0 tree10 = true := by decide +kernel

end Certificates

open Certificates

theorem small_tour {n : ℕ} {M : ℕ → Prop} (lo : 5 ≤ n) (hi : n ≤ 10)
    (h : dense n M) : tour n (limit n) M := by
  interval_cases n
  · exact certify h tree5 ok5
  · exact certify h tree6 ok6
  · exact certify h tree7 ok7
  · exact certify h tree8 ok8
  · exact certify h tree9 ok9
  · exact certify h tree10 ok10

/-- This stronger form needs neither regularity nor a coloring assumption. -/
theorem second {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lo : 5 ≤ Fintype.card V) (hi : Fintype.card V ≤ 10)
    (hg : ∀ x, 4 ≤ G.degree x) {v : V} {c : G.Walk v v} (hc : IsHamiltonCycle G c) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset ∧
      #(d.edges.toFinset \ c.edges.toFinset) ≤ limit (Fintype.card V) := by
  rw [← length_card hc] at lo hi ⊢
  exact from_tour hc (small_tour lo hi (degree_rows hc hg))

end ChordSearch

theorem OMA.solution : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ hi lo _ reg v c hc
  obtain ⟨w, d, hd, hne, _⟩ :=
    ChordSearch.second (by omega) hi (G := G) (fun x => (reg.degree_eq x).ge) hc
  exact ⟨w, d, hd, hne⟩
