import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @jmillertasirio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b851ce096a904f6508d2352aac9416fde525d448/proofs/Erdos64.erdos_64.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
/-
Explore partial graphs, starting with labels 0 and 1 for the two
marked vertices. A missing neighbour is either one of the labels
already present, or is assigned the next unused label. Thus a single
new-label branch suffices even when several vertices are unnamed.
The leaves give explicit cycles of length four or eight, or too many neighbours.
-/

namespace SmallPaths
open SimpleGraph Finset

abbrev Edges := List (ℕ × ℕ)
def degreeAt (i : ℕ) := if i < 2 then 2 else 3
abbrev linked (E : Edges) (i j : ℕ) := (i,j) ∈ E ∨ (j,i) ∈ E
abbrev fresh (n : ℕ) (l : List ℕ) := l.Nodup ∧ ∀ i ∈ l, i < n

variable {V : Type} {G : SimpleGraph V}
  {x y : V} {n : ℕ} {E : Edges} {f : ℕ → V}

structure Fits (G : SimpleGraph V) (x y : V) (n : ℕ) (E : Edges) (f : ℕ → V) : Prop where
  two : 2 ≤ n
  left : f 0 = x
  right : f 1 = y
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  adj : ∀ i j, (i,j) ∈ E → i < n ∧ j < n ∧ G.Adj (f i) (f j)

variable (h : Fits G x y n E f)
include h

theorem distinct {l : List ℕ} (hl : fresh n l) : (l.map f).Nodup :=
  hl.1.map_on fun i hi j hj => h.inj i (hl.2 i hi) j (hl.2 j hj)

theorem edge {i j : ℕ} (e : linked E i j) : G.Adj (f i) (f j) :=
  e.elim (fun t => (h.adj i j t).2.2) (fun t => (h.adj j i t).2.2.symm)

theorem route {a b : ℕ} {l : List ℕ} (hs : (a :: (l ++ [b])).IsChain (linked E)) :
    ∃ w : G.Walk (f a) (f b), w.support = (a :: (l ++ [b])).map f := by
  have build (u v : V) (s : List V) (ne : s ≠ []) (hc : s.IsChain G.Adj)
      (hu : u = s.head ne) (hv : v = s.getLast ne) :
      ∃ w : G.Walk u v, w.support = s := by
    subst u v
    exact ⟨Walk.ofSupport s ne hc, Walk.support_ofSupport ..⟩
  apply build _ _ _ (by simp)
  · rw [List.isChain_map]
    exact hs.imp fun _ _ e => edge h e
  · simp
  · simp

def Win (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem loopWin {a : ℕ} {l : List ℕ}
    (hs : (a :: (l ++ [a])).IsChain (linked E)) (nd : fresh n (l ++ [a]))
    (sz : l.length = 3 ∨ l.length = 7) : Win G := by
  obtain ⟨w,hw⟩ := route h hs
  have len := w.length_support
  rw [hw, List.length_map, List.length_cons, List.length_append] at len
  simp only [List.length_singleton] at len
  have hc : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def,
      Walk.support_tail_of_not_nil w (by intro hn; have := hn.length_eq_zero; omega), hw]
    exact ⟨distinct h nd, by omega⟩
  rcases sz with u | u
  · exact ⟨2,_,w,le_rfl,hc,by omega⟩
  · exact ⟨3,_,w,by decide,hc,by omega⟩


variable [Fintype V] [DecidableRel G.Adj]

structure Bounds (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop where
  small : Fintype.card V ≤ 10
  sep : x ≠ y
  gap : ¬ G.Adj x y
  dx : G.degree x = 2
  dy : G.degree y = 2
  reg : ∀ z, z ≠ x → z ≠ y → G.degree z = 3

variable (b : Bounds G x y)
include b

theorem deg {i : ℕ} (hi : i < n) : G.degree (f i) = degreeAt i := by
  unfold degreeAt
  have hn := h.two
  split
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [h.left,b.dx]
    · rw [h.right,b.dy]
  · apply b.reg
    · rw [← h.left]
      exact fun e => absurd (h.inj _ hi 0 (by omega) e) (by omega)
    · rw [← h.right]
      exact fun e => absurd (h.inj _ hi 1 (by omega) e) (by omega)

theorem full {a : ℕ} {l : List ℕ} (ha : a < n) (nd : fresh n l)
    (es : ∀ j ∈ l, linked E a j) : l.length ≤ degreeAt a := by
  classical
  have sub : (l.map f).toFinset ⊆ G.neighborFinset (f a) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (G.mem_neighborFinset _ _).mpr (edge h (es j hj))
  have := card_le_card sub
  rwa [List.toFinset_card_of_nodup (distinct h nd), List.length_map,
    G.card_neighborFinset_eq_degree, deg h b ha] at this

private theorem extend (z : V) :
    ∃ (j : ℕ) (g : ℕ → V), j ≤ n ∧ j < 10 ∧ g j = z ∧
      (∀ i < n, g i = f i) ∧ Fits G x y (max n (j+1)) E g := by
  by_cases ex : ∃ j < n, f j = z
  · obtain ⟨j,hj,rfl⟩ := ex
    have bound := Fintype.card_le_of_injective (fun i : Fin n => f i)
      (fun i k e => Fin.ext (h.inj _ i.isLt _ k.isLt e))
    rw [Fintype.card_fin] at bound
    have := b.small
    exact ⟨j,f,by omega,by omega,rfl,fun _ _ => rfl,by rwa [max_eq_left hj]⟩
  push Not at ex
  let g := fun i => if i = n then z else f i
  have same : ∀ i < n, g i = f i := fun i hi => if_neg (by omega)
  have zn : g n = z := if_pos rfl
  have inj : ∀ i < n+1, ∀ j < n+1, g i = g j → i = j := by
    intro i hi j hj e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
    · by_contra ne
      exact ex j (by omega) (by rw [← same j (by omega), ← e, zn])
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · exact (ex i hi' (by rw [← same i hi', e, zn])).elim
    · rw [same i hi', same j hj'] at e
      exact h.inj i hi' j hj' e
  have bound := Fintype.card_le_of_injective (fun i : Fin (n+1) => g i)
    (fun i k e => Fin.ext (inj _ i.isLt _ k.isLt e))
  rw [Fintype.card_fin] at bound
  have := b.small
  have hn := h.two
  refine ⟨n,g,le_rfl,by omega,zn,same,?_⟩
  rw [max_eq_right (by omega)]
  refine ⟨by omega, (same 0 (by omega)).trans h.left, (same 1 (by omega)).trans h.right,
    inj, ?_⟩
  intro i j hij
  obtain ⟨hi,hj,e⟩ := h.adj i j hij
  exact ⟨by omega,by omega,by rwa [same _ hi, same _ hj]⟩

abbrev possible (a n : ℕ) (l : List ℕ) (j : ℕ) :=
  j ≤ n ∧ j ≠ a ∧ j ∉ l ∧ ¬ (a < 2 ∧ j < 2)

theorem branch {a : ℕ} {l : List ℕ} (ha : a < n) (seen : ∀ j ∈ l, j < n) (hlt : l.length < degreeAt a)
    (step : ∀ j < 10, possible a n l j → ∀ g : ℕ → V,
        Fits G x y (max n (j+1)) ((a,j)::E) g → Win G) : Win G := by
  classical
  have card : (l.map f).toFinset.card < (G.neighborFinset (f a)).card := by
    rw [G.card_neighborFinset_eq_degree, deg h b ha]
    exact lt_of_le_of_lt (List.toFinset_card_le _) (by simpa using hlt)
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card card
  have az := (G.mem_neighborFinset _ _).mp hz
  obtain ⟨j,g,hj,cap,hz',same,ok⟩ := extend h b z
  have e : G.Adj (g a) (g j) := by rwa [same _ ha,hz']
  have ne : j ≠ a := fun eq => e.ne (congrArg g eq.symm)
  have miss : j ∉ l := by
    intro mem
    by_cases jn : j < n
    · exact out (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨j,mem,(same j jn).symm.trans hz'⟩))
    · exact (jn (seen j mem)).elim
  have pair : ¬ (a < 2 ∧ j < 2) := by
    rintro ⟨u,v⟩
    rcases (show a = 0 ∧ j = 1 ∨ a = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [ok.left,ok.right] at e
      exact b.gap e
    · rw [ok.left,ok.right] at e
      exact b.gap e.symm
  apply step j cap ⟨hj,ne,miss,pair⟩ g
  refine { ok with adj := ?_ }
  intro u v huv
  rcases List.mem_cons.mp huv with eq | old
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨by omega,by omega,e⟩
  · exact ok.adj u v old

omit h b

inductive Tree where
  | skip
  | cycle (a : ℕ) (l : List ℕ)
  | excess (a : ℕ) (l : List ℕ)
  | fork (a : ℕ) (l : List ℕ) (ts : List Tree)

def check : ℕ → Tree → ℕ → Edges → Bool
  | 0, _, _, _ => false
  | _+1, .skip, _, _ => false
  | _+1, .cycle a l, n, E => decide ((a :: (l ++ [a])).IsChain (linked E) ∧
       fresh n (l ++ [a]) ∧ (l.length = 3 ∨ l.length = 7))
  | _+1, .excess a l, n, E => decide (a < n ∧ fresh n l ∧
       (∀ j ∈ l, linked E a j) ∧ degreeAt a < l.length)
  | d+1, .fork a l ts, n, E =>
      decide (a < n ∧ (∀ i ∈ l, i < n) ∧ l.length < degreeAt a) &&
      (List.range 10).all (fun j => if possible a n l j then
        check d (ts.getD j .skip) (max n (j+1)) ((a,j)::E) else true)

theorem sound (b : Bounds G x y) (d : ℕ) (t : Tree) (h : Fits G x y n E f)
    (ok : check d t n E = true) : Win G := by
  induction d generalizing n E f t with
  | zero => simp [check] at ok
  | succ d ih =>
    cases t with
    | skip => simp [check] at ok
    | cycle a l =>
      rw [check, decide_eq_true_eq] at ok
      exact loopWin h ok.1 ok.2.1 ok.2.2
    | excess a l =>
      rw [check, decide_eq_true_eq] at ok
      exact (not_lt.mpr (full h b ok.1 ok.2.1 ok.2.2.1) ok.2.2.2).elim
    | fork a l ts =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      apply branch h b ok.1.1 ok.1.2.1 ok.1.2.2
      intro j hj possibleJ g fit
      have step := ok.2 j (List.mem_range.mpr hj)
      rw [if_pos possibleJ] at step
      exact ih _ fit step

-- 各部分木は、そこへ到達するまでの辺と頂点番号を固定して検証する。
private def subtree1 : Tree :=
  .cycle 0 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree1 (b : Bounds G x y) (h : Fits G x y 4 [(0,2),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 14 subtree1 h (by decide +kernel)

private def subtree2 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree2 (b : Bounds G x y) (h : Fits G x y 5 [(2,0),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree2 h (by decide +kernel)

private def subtree3 : Tree :=
  .cycle 2 [3,0,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree3 (b : Bounds G x y) (h : Fits G x y 5 [(2,4),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree3 h (by decide +kernel)

private def subtree4 : Tree :=
  .cycle 5 [2,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree4 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree4 h (by decide +kernel)

private def subtree5 : Tree :=
  .cycle 5 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree5 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree5 h (by decide +kernel)

private def subtree6 : Tree :=
  .cycle 5 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree6 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree6 h (by decide +kernel)

private def subtree7 : Tree :=
  .cycle 5 [2,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree7 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree7 h (by decide +kernel)

private def subtree8 : Tree :=
  .cycle 5 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree8 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree8 h (by decide +kernel)

private def subtree9 : Tree :=
  .cycle 5 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree9 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree9 h (by decide +kernel)

private def subtree10 : Tree :=
  .cycle 4 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree10 (b : Bounds G x y) (h : Fits G x y 7 [(4,1),(5,6),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree10 h (by decide +kernel)

private def subtree11 : Tree :=
  .cycle 4 [0,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree11 (b : Bounds G x y) (h : Fits G x y 7 [(4,2),(5,6),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree11 h (by decide +kernel)

private def subtree12 : Tree :=
  .cycle 4 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree12 (b : Bounds G x y) (h : Fits G x y 7 [(4,3),(5,6),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree12 h (by decide +kernel)

private def subtree13 : Tree :=
  .fork 6 [5,4] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.cycle 6 [4,5,2],.cycle 6 [5,2,3],.skip,.skip,.skip,.fork 7 [6] [.cycle 7 [6,4,0],.cycle 7 [6,5,4,0,3,2,1],.cycle 7 [6,5,2],.excess 3 [1,0,2,7],.cycle 7 [6,5,2,1,3,0,4],.cycle 7 [6,4,0,3,1,2,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,4,0],.cycle 7 [6,5,4,0,3,2,1],.cycle 7 [6,5,2],.excess 3 [1,0,2,7],.cycle 7 [6,5,2,1,3,0,4],.cycle 7 [6,4,0,3,1,2,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,0,3,2],.cycle 9 [7,6,4,5,2,1,3],.cycle 9 [7,6,5,2,3,0,4],.cycle 9 [7,6,5],.excess 6 [5,4,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,0,3,2],.cycle 9 [7,6,4,5,2,1,3],.cycle 9 [7,6,5,2,3,0,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree13 (b : Bounds G x y) (h : Fits G x y 7 [(4,6),(5,6),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree13 h (by decide +kernel)

private def subtree14 : Tree :=
  .fork 7 [4] [.excess 0 [3,4,7],.excess 1 [2,3,7],.cycle 7 [4,5,2],.cycle 7 [4,0,3],.skip,.excess 5 [2,4,6,7],.cycle 7 [4,0,3,1,2,5,6],.skip,.fork 7 [4,8] [.excess 0 [3,4,7],.excess 1 [2,3,7],.cycle 7 [4,5,2],.cycle 7 [4,0,3],.skip,.excess 5 [2,4,6,7],.cycle 7 [4,0,3,1,2,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,3,5,6],.cycle 6 [5,2,3],.excess 4 [0,5,7,6],.skip,.skip,.cycle 6 [5,2,1,3,0,4,7],.cycle 6 [5,2,3,0,4,7,8],.cycle 6 [5,2,3,0,4,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree14 (b : Bounds G x y) (h : Fits G x y 8 [(4,7),(5,6),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree14 h (by decide +kernel)

private theorem certifyFork1 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [0,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 4 7 [0,5] 0) admissible).elim
  · exact certifySubtree10 b extension
  · exact certifySubtree11 b extension
  · exact certifySubtree12 b extension
  · exact ((by decide : ¬ possible 4 7 [0,5] 4) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [0,5] 5) admissible).elim
  · exact certifySubtree13 b extension
  · exact certifySubtree14 b extension
  · exact ((by decide : ¬ possible 4 7 [0,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [0,5] 9) admissible).elim

private theorem certifyFork2 (b : Bounds G x y) (h : Fits G x y 6 [(5,4),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [2,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree7 b extension
  · exact certifySubtree8 b extension
  · exact ((by decide : ¬ possible 5 6 [2,4] 2) admissible).elim
  · exact certifySubtree9 b extension
  · exact ((by decide : ¬ possible 5 6 [2,4] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2,4] 5) admissible).elim
  · exact certifyFork1 b extension
  · exact ((by decide : ¬ possible 5 6 [2,4] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2,4] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2,4] 9) admissible).elim

private def subtree15 : Tree :=
  .cycle 5 [2,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree15 (b : Bounds G x y) (h : Fits G x y 7 [(5,0),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree15 h (by decide +kernel)

private def subtree16 : Tree :=
  .cycle 5 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree16 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree16 h (by decide +kernel)

private def subtree17 : Tree :=
  .cycle 5 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree17 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree17 h (by decide +kernel)

private def subtree18 : Tree :=
  .cycle 4 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree18 (b : Bounds G x y) (h : Fits G x y 7 [(4,1),(5,4),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree18 h (by decide +kernel)

private def subtree19 : Tree :=
  .cycle 4 [0,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree19 (b : Bounds G x y) (h : Fits G x y 7 [(4,2),(5,4),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree19 h (by decide +kernel)

private def subtree20 : Tree :=
  .cycle 4 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree20 (b : Bounds G x y) (h : Fits G x y 7 [(4,3),(5,4),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree20 h (by decide +kernel)

private def subtree21 : Tree :=
  .fork 6 [5,4] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.cycle 6 [4,5,2],.cycle 6 [5,2,3],.skip,.skip,.skip,.fork 7 [6] [.cycle 7 [6,4,0],.cycle 7 [6,5,4,0,3,2,1],.cycle 7 [6,5,2],.excess 3 [1,0,2,7],.cycle 7 [6,5,2,1,3,0,4],.cycle 7 [6,4,0,3,1,2,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,4,0],.cycle 7 [6,5,4,0,3,2,1],.cycle 7 [6,5,2],.excess 3 [1,0,2,7],.cycle 7 [6,5,2,1,3,0,4],.cycle 7 [6,4,0,3,1,2,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,0,3,2],.cycle 9 [7,6,4,5,2,1,3],.cycle 9 [7,6,5,2,3,0,4],.cycle 9 [7,6,5],.excess 6 [5,4,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,0,3,2],.cycle 9 [7,6,4,5,2,1,3],.cycle 9 [7,6,5,2,3,0,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree21 (b : Bounds G x y) (h : Fits G x y 7 [(4,6),(5,4),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree21 h (by decide +kernel)

private def subtree22 : Tree :=
  .fork 7 [4] [.excess 0 [3,4,7],.excess 1 [2,3,7],.cycle 7 [4,5,2],.cycle 7 [4,0,3],.skip,.excess 5 [2,6,4,7],.cycle 7 [4,0,3,1,2,5,6],.skip,.fork 7 [4,8] [.excess 0 [3,4,7],.excess 1 [2,3,7],.cycle 7 [4,5,2],.cycle 7 [4,0,3],.skip,.excess 5 [2,6,4,7],.cycle 7 [4,0,3,1,2,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,3,5,6],.cycle 6 [5,2,3],.excess 4 [0,5,7,6],.skip,.skip,.cycle 6 [5,2,1,3,0,4,7],.cycle 6 [5,2,3,0,4,7,8],.cycle 6 [5,2,3,0,4,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree22 (b : Bounds G x y) (h : Fits G x y 8 [(4,7),(5,4),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree22 h (by decide +kernel)

private theorem certifyFork3 (b : Bounds G x y) (h : Fits G x y 7 [(5,4),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [0,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 4 7 [0,5] 0) admissible).elim
  · exact certifySubtree18 b extension
  · exact certifySubtree19 b extension
  · exact certifySubtree20 b extension
  · exact ((by decide : ¬ possible 4 7 [0,5] 4) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [0,5] 5) admissible).elim
  · exact certifySubtree21 b extension
  · exact certifySubtree22 b extension
  · exact ((by decide : ¬ possible 4 7 [0,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [0,5] 9) admissible).elim

private def subtree23 : Tree :=
  .excess 0 [3,4,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree23 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree23 h (by decide +kernel)

private def subtree24 : Tree :=
  .cycle 7 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree24 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree24 h (by decide +kernel)

private def subtree25 : Tree :=
  .excess 2 [1,3,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree25 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree25 h (by decide +kernel)

private def subtree26 : Tree :=
  .cycle 7 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree26 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree26 h (by decide +kernel)

private def subtree27 : Tree :=
  .fork 7 [5,4] [.excess 0 [3,4,7],.cycle 7 [5,2,1],.excess 2 [1,3,5,7],.cycle 7 [5,2,3],.skip,.skip,.cycle 7 [4,0,3,1,2,5,6],.skip,.fork 4 [0,7] [.skip,.cycle 4 [0,3,1],.cycle 4 [0,3,2],.excess 3 [1,0,2,4],.skip,.excess 5 [2,6,7,4],.cycle 4 [7,5,6],.skip,.cycle 4 [0,3,1,2,5,7,8],.fork 9 [4] [.cycle 9 [4,7,5,2,1,3,0],.excess 1 [2,3,9],.excess 2 [1,3,5,9],.cycle 9 [4,0,3],.skip,.cycle 9 [4,7,5],.cycle 9 [4,0,3,1,2,5,6],.cycle 9 [4,0,3,1,2,5,7],.cycle 9 [4,0,3,2,5,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree27 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree27 h (by decide +kernel)

private def subtree28 : Tree :=
  .fork 7 [5,6] [.excess 0 [3,4,7],.cycle 7 [5,2,1],.cycle 7 [6,5,2],.cycle 7 [5,2,3],.cycle 7 [6,5,2,1,3,0,4],.skip,.skip,.skip,.fork 6 [5,7] [.excess 0 [3,4,6],.cycle 6 [5,2,1],.cycle 6 [7,5,2],.cycle 6 [5,2,3],.cycle 6 [7,5,2,1,3,0,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 9 [6] [.cycle 9 [6,7,5,2,1,3,0],.excess 1 [2,3,9],.cycle 9 [6,5,2],.excess 3 [1,0,2,9],.cycle 9 [6,5,2,1,3,0,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree28 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree28 h (by decide +kernel)

private def subtree29 : Tree :=
  .fork 8 [7] [.excess 0 [3,4,8],.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,0,2,8],.cycle 8 [7,5,2,1,3,0,4],.excess 5 [2,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [3,4,8],.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,0,2,8],.cycle 8 [7,5,2,1,3,0,4],.excess 5 [2,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree29 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree29 h (by decide +kernel)

private theorem certifyFork4 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree23 b extension
  · exact certifySubtree24 b extension
  · exact certifySubtree25 b extension
  · exact certifySubtree26 b extension
  · exact certifySubtree27 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifySubtree28 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifySubtree29 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork5 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [2,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree15 b extension
  · exact certifySubtree16 b extension
  · exact ((by decide : ¬ possible 5 7 [2,6] 2) admissible).elim
  · exact certifySubtree17 b extension
  · exact certifyFork3 b extension
  · exact ((by decide : ¬ possible 5 7 [2,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [2,6] 6) admissible).elim
  · exact certifyFork4 b extension
  · exact ((by decide : ¬ possible 5 7 [2,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [2,6] 9) admissible).elim

private theorem certifyFork6 (b : Bounds G x y) (h : Fits G x y 6 [(2,5),(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree4 b extension
  · exact certifySubtree5 b extension
  · exact ((by decide : ¬ possible 5 6 [2] 2) admissible).elim
  · exact certifySubtree6 b extension
  · exact certifyFork2 b extension
  · exact ((by decide : ¬ possible 5 6 [2] 5) admissible).elim
  · exact certifyFork5 b extension
  · exact ((by decide : ¬ possible 5 6 [2] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2] 9) admissible).elim

private theorem certifyFork7 (b : Bounds G x y) (h : Fits G x y 5 [(3,2),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree2 b extension
  · exact ((by decide : ¬ possible 2 5 [1,3] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 2) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 3) admissible).elim
  · exact certifySubtree3 b extension
  · exact certifyFork6 b extension
  · exact ((by decide : ¬ possible 2 5 [1,3] 6) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 9) admissible).elim

private def subtree30 : Tree :=
  .cycle 4 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree30 (b : Bounds G x y) (h : Fits G x y 5 [(4,1),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree30 h (by decide +kernel)

private def subtree31 : Tree :=
  .cycle 4 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree31 (b : Bounds G x y) (h : Fits G x y 5 [(4,2),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree31 h (by decide +kernel)

private def subtree32 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree32 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree32 h (by decide +kernel)

private def subtree33 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree33 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree33 h (by decide +kernel)

private def subtree34 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree34 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree34 h (by decide +kernel)

private def subtree35 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree35 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree35 h (by decide +kernel)

private def subtree36 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree36 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree36 h (by decide +kernel)

private def subtree37 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree37 (b : Bounds G x y) (h : Fits G x y 7 [(2,0),(5,6),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree37 h (by decide +kernel)

private def subtree38 : Tree :=
  .cycle 2 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree38 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(5,6),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree38 h (by decide +kernel)

private def subtree39 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree39 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(5,6),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree39 h (by decide +kernel)

private def subtree40 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.skip,.cycle 6 [5,4,3],.cycle 6 [2,5,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,0,4,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,0,4,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree40 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(5,6),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree40 h (by decide +kernel)

private def subtree41 : Tree :=
  .fork 7 [2] [.excess 0 [3,4,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,2,6,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 7 [2,8] [.excess 0 [3,4,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,2,6,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,5,7,6],.cycle 6 [5,4,3],.excess 4 [0,3,5,6],.skip,.skip,.cycle 6 [5,4,0,3,1,2,7],.cycle 6 [5,4,3,1,2,7,8],.cycle 6 [5,4,3,1,2,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree41 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(5,6),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree41 h (by decide +kernel)

private theorem certifyFork8 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree37 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 2) admissible).elim
  · exact certifySubtree38 b extension
  · exact certifySubtree39 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 5) admissible).elim
  · exact certifySubtree40 b extension
  · exact certifySubtree41 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 9) admissible).elim

private theorem certifyFork9 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree34 b extension
  · exact certifySubtree35 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 2) admissible).elim
  · exact certifySubtree36 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 5) admissible).elim
  · exact certifyFork8 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 9) admissible).elim

private def subtree42 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree42 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree42 h (by decide +kernel)

private def subtree43 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree43 (b : Bounds G x y) (h : Fits G x y 7 [(5,0),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree43 h (by decide +kernel)

private def subtree44 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree44 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree44 h (by decide +kernel)

private def subtree45 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree45 (b : Bounds G x y) (h : Fits G x y 7 [(2,0),(5,2),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree45 h (by decide +kernel)

private def subtree46 : Tree :=
  .cycle 2 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree46 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(5,2),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree46 h (by decide +kernel)

private def subtree47 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree47 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(5,2),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree47 h (by decide +kernel)

private def subtree48 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.skip,.cycle 6 [5,4,3],.cycle 6 [2,5,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,0,4,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,0,4,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree48 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(5,2),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree48 h (by decide +kernel)

private def subtree49 : Tree :=
  .fork 7 [2] [.excess 0 [3,4,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,6,2,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 7 [2,8] [.excess 0 [3,4,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,6,2,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,5,7,6],.cycle 6 [5,4,3],.excess 4 [0,3,5,6],.skip,.skip,.cycle 6 [5,4,0,3,1,2,7],.cycle 6 [5,4,3,1,2,7,8],.cycle 6 [5,4,3,1,2,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree49 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(5,2),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree49 h (by decide +kernel)

private theorem certifyFork10 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree45 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 2) admissible).elim
  · exact certifySubtree46 b extension
  · exact certifySubtree47 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 5) admissible).elim
  · exact certifySubtree48 b extension
  · exact certifySubtree49 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 9) admissible).elim

private def subtree50 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree50 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree50 h (by decide +kernel)

private def subtree51 : Tree :=
  .cycle 7 [5,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree51 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree51 h (by decide +kernel)

private def subtree52 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree52 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree52 h (by decide +kernel)

private def subtree53 : Tree :=
  .fork 7 [5,2] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.skip,.cycle 7 [5,4,3],.excess 4 [0,3,5,7],.skip,.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 2 [1,7] [.cycle 2 [1,3,0],.skip,.skip,.excess 3 [1,0,4,2],.cycle 2 [1,3,4],.excess 5 [4,6,7,2],.cycle 2 [7,5,6],.skip,.cycle 2 [1,3,0,4,5,7,8],.fork 9 [2] [.excess 0 [3,4,9],.cycle 9 [2,7,5,4,0,3,1],.skip,.cycle 9 [2,1,3],.excess 4 [0,3,5,9],.cycle 9 [2,7,5],.cycle 9 [2,1,3,0,4,5,6],.cycle 9 [2,1,3,0,4,5,7],.cycle 9 [2,1,3,4,5,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree53 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree53 h (by decide +kernel)

private def subtree54 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree54 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree54 h (by decide +kernel)

private def subtree55 : Tree :=
  .excess 4 [0,3,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree55 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree55 h (by decide +kernel)

private def subtree56 : Tree :=
  .fork 7 [5,6] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.cycle 7 [6,5,4,0,3,1,2],.cycle 7 [5,4,3],.cycle 7 [6,5,4],.skip,.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,4,0],.excess 1 [2,3,6],.cycle 6 [7,5,4,0,3,1,2],.cycle 6 [5,4,3],.cycle 6 [7,5,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 9 [6] [.excess 0 [3,4,9],.cycle 9 [6,7,5,4,0,3,1],.cycle 9 [6,5,4,0,3,1,2],.excess 3 [1,0,4,9],.cycle 9 [6,5,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree56 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree56 h (by decide +kernel)

private def subtree57 : Tree :=
  .fork 8 [7] [.excess 0 [3,4,8],.excess 1 [2,3,8],.cycle 8 [7,5,4,0,3,1,2],.excess 3 [1,0,4,8],.cycle 8 [7,5,4],.excess 5 [4,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [3,4,8],.excess 1 [2,3,8],.cycle 8 [7,5,4,0,3,1,2],.excess 3 [1,0,4,8],.cycle 8 [7,5,4],.excess 5 [4,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree57 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree57 h (by decide +kernel)

private theorem certifyFork11 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree51 b extension
  · exact certifySubtree52 b extension
  · exact certifySubtree53 b extension
  · exact certifySubtree54 b extension
  · exact certifySubtree55 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifySubtree56 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifySubtree57 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork12 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree43 b extension
  · exact certifySubtree44 b extension
  · exact certifyFork10 b extension
  · exact certifySubtree50 b extension
  · exact ((by decide : ¬ possible 5 7 [4,6] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 6) admissible).elim
  · exact certifyFork11 b extension
  · exact ((by decide : ¬ possible 5 7 [4,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 9) admissible).elim

private theorem certifyFork13 (b : Bounds G x y) (h : Fits G x y 6 [(4,5),(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree32 b extension
  · exact certifySubtree33 b extension
  · exact certifyFork9 b extension
  · exact certifySubtree42 b extension
  · exact ((by decide : ¬ possible 5 6 [4] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 5) admissible).elim
  · exact certifyFork12 b extension
  · exact ((by decide : ¬ possible 5 6 [4] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 9) admissible).elim

private theorem certifyFork14 (b : Bounds G x y) (h : Fits G x y 5 [(3,4),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [0,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 4 5 [0,3] 0) admissible).elim
  · exact certifySubtree30 b extension
  · exact certifySubtree31 b extension
  · exact ((by decide : ¬ possible 4 5 [0,3] 3) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [0,3] 4) admissible).elim
  · exact certifyFork13 b extension
  · exact ((by decide : ¬ possible 4 5 [0,3] 6) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [0,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [0,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [0,3] 9) admissible).elim

private def subtree58 : Tree :=
  .excess 0 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree58 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree58 h (by decide +kernel)

private def subtree59 : Tree :=
  .excess 1 [2,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree59 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree59 h (by decide +kernel)

private def subtree60 : Tree :=
  .cycle 5 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree60 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree60 h (by decide +kernel)

private def subtree61 : Tree :=
  .cycle 5 [3,0,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree61 (b : Bounds G x y) (h : Fits G x y 6 [(5,4),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree61 h (by decide +kernel)

private def subtree62 : Tree :=
  .excess 0 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree62 (b : Bounds G x y) (h : Fits G x y 7 [(5,0),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree62 h (by decide +kernel)

private def subtree63 : Tree :=
  .excess 1 [2,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree63 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree63 h (by decide +kernel)

private def subtree64 : Tree :=
  .cycle 5 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree64 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree64 h (by decide +kernel)

private def subtree65 : Tree :=
  .cycle 5 [3,0,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree65 (b : Bounds G x y) (h : Fits G x y 7 [(5,4),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree65 h (by decide +kernel)

private def subtree66 : Tree :=
  .cycle 7 [5,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree66 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree66 h (by decide +kernel)

private def subtree67 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree67 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree67 h (by decide +kernel)

private def subtree68 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree68 (b : Bounds G x y) (h : Fits G x y 8 [(2,0),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree68 h (by decide +kernel)

private def subtree69 : Tree :=
  .cycle 2 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree69 (b : Bounds G x y) (h : Fits G x y 8 [(2,3),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree69 h (by decide +kernel)

private def subtree70 : Tree :=
  .cycle 4 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree70 (b : Bounds G x y) (h : Fits G x y 8 [(4,1),(2,4),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree70 h (by decide +kernel)

private def subtree71 : Tree :=
  .cycle 4 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree71 (b : Bounds G x y) (h : Fits G x y 8 [(4,3),(2,4),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree71 h (by decide +kernel)

private def subtree72 : Tree :=
  .cycle 4 [0,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree72 (b : Bounds G x y) (h : Fits G x y 8 [(4,5),(2,4),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree72 h (by decide +kernel)

private def subtree73 : Tree :=
  .cycle 4 [0,3,1,2,7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree73 (b : Bounds G x y) (h : Fits G x y 8 [(4,6),(2,4),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree73 h (by decide +kernel)

private def subtree74 : Tree :=
  .fork 6 [5] [.cycle 6 [5,3,1,2,7,4,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.excess 7 [5,2,4,6],.fork 6 [5,8] [.cycle 6 [5,3,1,2,7,4,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.excess 7 [5,2,4,6],.skip,.fork 9 [6] [.cycle 9 [6,5,3,1,2,4,0],.cycle 9 [6,5,3,0,4,2,1],.cycle 9 [6,5,3,0,4,7,2],.cycle 9 [6,5,3],.cycle 9 [6,5,3,1,2,7,4],.excess 5 [3,6,7,9],.skip,.cycle 9 [6,5,3,1,2,4,7],.fork 9 [6,8] [.cycle 9 [6,5,3,1,2,4,0],.cycle 9 [6,5,3,0,4,2,1],.cycle 9 [6,5,3,0,4,7,2],.cycle 9 [6,5,3],.cycle 9 [6,5,3,1,2,7,4],.cycle 9 [8,6,5],.skip,.cycle 9 [6,5,3,1,2,4,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree74 (b : Bounds G x y) (h : Fits G x y 8 [(4,7),(2,4),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree74 h (by decide +kernel)

private def subtree75 : Tree :=
  .fork 7 [5,2] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.skip,.cycle 7 [2,1,3],.excess 4 [0,2,8,7],.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.cycle 6 [7,5,3],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.skip,.cycle 6 [7,5,3,1,2,4,8],.fork 9 [6] [.cycle 9 [6,5,3,1,2,4,0],.cycle 9 [6,5,3,0,4,2,1],.cycle 9 [6,7,5,3,0,4,2],.cycle 9 [6,5,3],.cycle 9 [6,7,5,3,1,2,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,3,0,4,2,7],.cycle 9 [6,5,3,1,2,4,8],.skip]],.skip,.cycle 7 [2,4,8],.fork 9 [7] [.cycle 9 [7,5,3,1,2,4,0],.cycle 9 [7,5,3,0,4,2,1],.excess 2 [1,7,4,9],.cycle 9 [7,5,3],.cycle 9 [7,2,4],.excess 5 [3,6,7,9],.cycle 9 [7,5,6],.skip,.cycle 9 [7,5,3,1,2,4,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree75 (b : Bounds G x y) (h : Fits G x y 9 [(4,8),(2,4),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree75 h (by decide +kernel)

private theorem certifyFork15 (b : Bounds G x y) (h : Fits G x y 8 [(2,4),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [0,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 4 8 [0,2] 0) admissible).elim
  · exact certifySubtree70 b extension
  · exact ((by decide : ¬ possible 4 8 [0,2] 2) admissible).elim
  · exact certifySubtree71 b extension
  · exact ((by decide : ¬ possible 4 8 [0,2] 4) admissible).elim
  · exact certifySubtree72 b extension
  · exact certifySubtree73 b extension
  · exact certifySubtree74 b extension
  · exact certifySubtree75 b extension
  · exact ((by decide : ¬ possible 4 8 [0,2] 9) admissible).elim

private def subtree76 : Tree :=
  .cycle 2 [1,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree76 (b : Bounds G x y) (h : Fits G x y 8 [(2,5),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree76 h (by decide +kernel)

private def subtree77 : Tree :=
  .cycle 2 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree77 (b : Bounds G x y) (h : Fits G x y 8 [(2,6),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree77 h (by decide +kernel)

private def subtree78 : Tree :=
  .fork 6 [5] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.cycle 6 [7,5,3],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.skip,.cycle 6 [7,2,8],.fork 9 [6] [.cycle 9 [6,5,7,2,1,3,0],.excess 1 [2,3,9],.cycle 9 [6,7,2],.cycle 9 [6,5,3],.cycle 9 [6,7,2,1,3,0,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,5,3,1,2,8],.skip]],.fork 7 [5,2] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.skip,.cycle 7 [2,1,3],.cycle 7 [2,8,6,5,3,0,4],.skip,.cycle 7 [2,8,6],.skip,.cycle 7 [5,6,8],.fork 6 [5,8] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.cycle 6 [8,2,7],.skip,.cycle 6 [5,7,9]]],.fork 6 [5,9] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.fork 9 [6] [.cycle 9 [6,5,7,2,1,3,0],.excess 1 [2,3,9],.cycle 9 [6,7,2],.cycle 9 [6,5,3],.cycle 9 [6,7,2,1,3,0,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,5,3,1,2,8],.skip],.fork 7 [5,2] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.skip,.cycle 7 [2,1,3],.cycle 7 [2,8,6,5,3,0,4],.skip,.cycle 7 [2,8,6],.skip,.cycle 7 [5,6,8],.cycle 7 [5,3,1,2,8,6,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree78 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree78 h (by decide +kernel)

private theorem certifyFork16 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree68 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 8 [1,7] 2) admissible).elim
  · exact certifySubtree69 b extension
  · exact certifyFork15 b extension
  · exact certifySubtree76 b extension
  · exact certifySubtree77 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 7) admissible).elim
  · exact certifySubtree78 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 9) admissible).elim

private def subtree79 : Tree :=
  .excess 3 [1,0,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree79 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree79 h (by decide +kernel)

private def subtree80 : Tree :=
  .cycle 4 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree80 (b : Bounds G x y) (h : Fits G x y 8 [(4,1),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree80 h (by decide +kernel)

private def subtree81 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree81 (b : Bounds G x y) (h : Fits G x y 8 [(2,0),(4,2),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree81 h (by decide +kernel)

private def subtree82 : Tree :=
  .cycle 2 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree82 (b : Bounds G x y) (h : Fits G x y 8 [(2,3),(4,2),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree82 h (by decide +kernel)

private def subtree83 : Tree :=
  .cycle 2 [1,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree83 (b : Bounds G x y) (h : Fits G x y 8 [(2,5),(4,2),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree83 h (by decide +kernel)

private def subtree84 : Tree :=
  .cycle 2 [1,3,0,4,7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree84 (b : Bounds G x y) (h : Fits G x y 8 [(2,6),(4,2),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree84 h (by decide +kernel)

private def subtree85 : Tree :=
  .fork 6 [5] [.cycle 6 [5,3,1,2,7,4,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,4],.skip,.skip,.excess 7 [5,4,2,6],.fork 6 [5,8] [.cycle 6 [5,3,1,2,7,4,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,4],.skip,.skip,.excess 7 [5,4,2,6],.skip,.fork 9 [6] [.cycle 9 [6,5,3,1,2,4,0],.cycle 9 [6,5,3,0,4,2,1],.cycle 9 [6,5,3,0,4,7,2],.cycle 9 [6,5,3],.cycle 9 [6,5,3,1,2,7,4],.excess 5 [3,6,7,9],.skip,.cycle 9 [6,5,3,1,2,4,7],.fork 9 [6,8] [.cycle 9 [6,5,3,1,2,4,0],.cycle 9 [6,5,3,0,4,2,1],.cycle 9 [6,5,3,0,4,7,2],.cycle 9 [6,5,3],.cycle 9 [6,5,3,1,2,7,4],.cycle 9 [8,6,5],.skip,.cycle 9 [6,5,3,1,2,4,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree85 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(4,2),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree85 h (by decide +kernel)

private def subtree86 : Tree :=
  .fork 7 [5,4] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.excess 2 [1,4,8,7],.cycle 7 [4,0,3],.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.cycle 6 [7,5,3],.cycle 6 [5,7,4],.skip,.skip,.skip,.cycle 6 [7,5,3,0,4,2,8],.fork 9 [6] [.cycle 9 [6,5,3,1,2,4,0],.cycle 9 [6,5,3,0,4,2,1],.cycle 9 [6,7,5,3,0,4,2],.cycle 9 [6,5,3],.cycle 9 [6,7,5,3,1,2,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,3,1,2,4,7],.cycle 9 [6,5,3,0,4,2,8],.skip]],.skip,.cycle 7 [4,2,8],.fork 9 [7] [.cycle 9 [7,5,3,1,2,4,0],.cycle 9 [7,5,3,0,4,2,1],.cycle 9 [7,4,2],.cycle 9 [7,5,3],.excess 4 [0,7,2,9],.excess 5 [3,6,7,9],.cycle 9 [7,5,6],.skip,.cycle 9 [7,5,3,0,4,2,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree86 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(4,2),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree86 h (by decide +kernel)

private theorem certifyFork17 (b : Bounds G x y) (h : Fits G x y 8 [(4,2),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree81 b extension
  · exact ((by decide : ¬ possible 2 8 [1,4] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 8 [1,4] 2) admissible).elim
  · exact certifySubtree82 b extension
  · exact ((by decide : ¬ possible 2 8 [1,4] 4) admissible).elim
  · exact certifySubtree83 b extension
  · exact certifySubtree84 b extension
  · exact certifySubtree85 b extension
  · exact certifySubtree86 b extension
  · exact ((by decide : ¬ possible 2 8 [1,4] 9) admissible).elim

private def subtree87 : Tree :=
  .cycle 4 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree87 (b : Bounds G x y) (h : Fits G x y 8 [(4,3),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree87 h (by decide +kernel)

private def subtree88 : Tree :=
  .cycle 4 [0,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree88 (b : Bounds G x y) (h : Fits G x y 8 [(4,5),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree88 h (by decide +kernel)

private def subtree89 : Tree :=
  .cycle 4 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree89 (b : Bounds G x y) (h : Fits G x y 8 [(4,6),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree89 h (by decide +kernel)

private def subtree90 : Tree :=
  .fork 6 [5] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,4],.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.cycle 6 [7,5,3],.cycle 6 [5,7,4],.skip,.skip,.skip,.cycle 6 [7,4,8],.fork 9 [6] [.excess 0 [3,4,9],.cycle 9 [6,5,7,4,0,3,1],.cycle 9 [6,7,4,0,3,1,2],.cycle 9 [6,5,3],.cycle 9 [6,7,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,5,3,0,4,8],.skip]],.fork 7 [5,4] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.cycle 7 [4,8,6,5,3,1,2],.cycle 7 [4,0,3],.skip,.skip,.cycle 7 [4,8,6],.skip,.cycle 7 [5,6,8],.fork 6 [5,8] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,4],.skip,.skip,.cycle 6 [8,4,7],.skip,.cycle 6 [5,7,9]]],.fork 6 [5,9] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.excess 3 [1,0,5,6],.cycle 6 [5,7,4],.skip,.skip,.fork 9 [6] [.excess 0 [3,4,9],.cycle 9 [6,5,7,4,0,3,1],.cycle 9 [6,7,4,0,3,1,2],.cycle 9 [6,5,3],.cycle 9 [6,7,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,5,3,0,4,8],.skip],.fork 7 [5,4] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.cycle 7 [4,8,6,5,3,1,2],.cycle 7 [4,0,3],.skip,.skip,.cycle 7 [4,8,6],.skip,.cycle 7 [5,6,8],.cycle 7 [5,3,0,4,8,6,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree90 (b : Bounds G x y) (h : Fits G x y 9 [(4,8),(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree90 h (by decide +kernel)

private theorem certifyFork18 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [0,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 4 8 [0,7] 0) admissible).elim
  · exact certifySubtree80 b extension
  · exact certifyFork17 b extension
  · exact certifySubtree87 b extension
  · exact ((by decide : ¬ possible 4 8 [0,7] 4) admissible).elim
  · exact certifySubtree88 b extension
  · exact certifySubtree89 b extension
  · exact ((by decide : ¬ possible 4 8 [0,7] 7) admissible).elim
  · exact certifySubtree90 b extension
  · exact ((by decide : ¬ possible 4 8 [0,7] 9) admissible).elim

private def subtree91 : Tree :=
  .cycle 7 [5,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree91 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree91 h (by decide +kernel)

private def subtree92 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree92 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree92 h (by decide +kernel)

private def subtree93 : Tree :=
  .fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,2],.cycle 6 [7,5,3],.cycle 6 [5,7,2,1,3,0,4],.skip,.skip,.skip,.fork 8 [6] [.cycle 8 [6,5,7,2,1,3,0],.excess 1 [2,3,8],.cycle 8 [6,7,2],.cycle 8 [6,5,3],.cycle 8 [6,7,2,1,3,0,4],.cycle 8 [6,7,5],.skip,.cycle 8 [6,5,7],.skip,.fork 8 [6,9] [.cycle 8 [6,5,7,2,1,3,0],.excess 1 [2,3,8],.cycle 8 [6,7,2],.cycle 8 [6,5,3],.cycle 8 [6,7,2,1,3,0,4],.cycle 8 [6,7,5],.skip,.cycle 8 [6,5,7],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree93 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree93 h (by decide +kernel)

private def subtree94 : Tree :=
  .cycle 7 [6,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree94 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree94 h (by decide +kernel)

private def subtree95 : Tree :=
  .fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [5,7,4,0,3,1,2],.cycle 6 [7,5,3],.cycle 6 [5,7,4],.skip,.skip,.skip,.fork 8 [6] [.excess 0 [3,4,8],.cycle 8 [6,5,7,4,0,3,1],.cycle 8 [6,7,4,0,3,1,2],.cycle 8 [6,5,3],.cycle 8 [6,7,4],.cycle 8 [6,7,5],.skip,.cycle 8 [6,5,7],.skip,.fork 8 [6,9] [.excess 0 [3,4,8],.cycle 8 [6,5,7,4,0,3,1],.cycle 8 [6,7,4,0,3,1,2],.cycle 8 [6,5,3],.cycle 8 [6,7,4],.cycle 8 [6,7,5],.skip,.cycle 8 [6,5,7],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree95 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree95 h (by decide +kernel)

private def subtree96 : Tree :=
  .cycle 6 [5,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree96 (b : Bounds G x y) (h : Fits G x y 9 [(6,0),(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree96 h (by decide +kernel)

private def subtree97 : Tree :=
  .cycle 6 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree97 (b : Bounds G x y) (h : Fits G x y 9 [(6,1),(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree97 h (by decide +kernel)

private def subtree98 : Tree :=
  .fork 8 [7] [.cycle 8 [7,5,6,2,1,3,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.cycle 8 [7,5,3],.cycle 8 [7,6,2,1,3,0,4],.cycle 8 [7,6,5],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,5,6,2,1,3,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.cycle 8 [7,5,3],.cycle 8 [7,6,2,1,3,0,4],.cycle 8 [7,6,5],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree98 (b : Bounds G x y) (h : Fits G x y 9 [(6,2),(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree98 h (by decide +kernel)

private def subtree99 : Tree :=
  .cycle 6 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree99 (b : Bounds G x y) (h : Fits G x y 9 [(6,3),(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree99 h (by decide +kernel)

private def subtree100 : Tree :=
  .fork 8 [7] [.excess 0 [3,4,8],.cycle 8 [7,5,6,4,0,3,1],.cycle 8 [7,6,4,0,3,1,2],.cycle 8 [7,5,3],.cycle 8 [7,6,4],.cycle 8 [7,6,5],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [3,4,8],.cycle 8 [7,5,6,4,0,3,1],.cycle 8 [7,6,4,0,3,1,2],.cycle 8 [7,5,3],.cycle 8 [7,6,4],.cycle 8 [7,6,5],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree100 (b : Bounds G x y) (h : Fits G x y 9 [(6,4),(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree100 h (by decide +kernel)

private def subtree101 : Tree :=
  .cycle 6 [5,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree101 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree101 h (by decide +kernel)

private def subtree102 : Tree :=
  .fork 9 [6] [.excess 0 [3,4,9],.excess 1 [2,3,9],.fork 9 [6,2] [.excess 0 [3,4,9],.excess 1 [2,3,9],.skip,.cycle 9 [6,5,3],.fork 4 [0,9] [.skip,.cycle 4 [0,3,1],.cycle 4 [0,3,5,7,6,9,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,1,2,9,6,5],.cycle 4 [9,2,1,3,5,7,6],.cycle 4 [0,3,1,2,9,6,7],.cycle 4 [9,2,1,3,5,7,8],.skip],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip],.cycle 9 [6,5,3],.fork 9 [6,4] [.excess 0 [3,4,9],.excess 1 [2,3,9],.fork 4 [0,9] [.skip,.cycle 4 [0,3,1],.cycle 4 [0,3,5,7,6,9,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,1,2,9,6,5],.cycle 4 [9,2,1,3,5,7,6],.cycle 4 [0,3,1,2,9,6,7],.cycle 4 [9,2,1,3,5,7,8],.skip],.cycle 9 [6,5,3],.skip,.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree102 (b : Bounds G x y) (h : Fits G x y 10 [(6,9),(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree102 h (by decide +kernel)

private theorem certifyFork19 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [5,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree96 b extension
  · exact certifySubtree97 b extension
  · exact certifySubtree98 b extension
  · exact certifySubtree99 b extension
  · exact certifySubtree100 b extension
  · exact ((by decide : ¬ possible 6 9 [5,7] 5) admissible).elim
  · exact ((by decide : ¬ possible 6 9 [5,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 9 [5,7] 7) admissible).elim
  · exact certifySubtree101 b extension
  · exact certifySubtree102 b extension

private theorem certifyFork20 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree91 b extension
  · exact certifySubtree92 b extension
  · exact certifySubtree93 b extension
  · exact certifySubtree94 b extension
  · exact certifySubtree95 b extension
  · exact ((by decide : ¬ possible 7 8 [5,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [5,6] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [5,6] 7) admissible).elim
  · exact certifyFork19 b extension
  · exact ((by decide : ¬ possible 7 8 [5,6] 9) admissible).elim

private def subtree103 : Tree :=
  .excess 0 [3,4,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree103 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree103 h (by decide +kernel)

private def subtree104 : Tree :=
  .excess 1 [2,3,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree104 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree104 h (by decide +kernel)

private def subtree105 : Tree :=
  .excess 0 [3,4,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree105 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree105 h (by decide +kernel)

private def subtree106 : Tree :=
  .excess 1 [2,3,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree106 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree106 h (by decide +kernel)

private def subtree107 : Tree :=
  .cycle 8 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree107 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree107 h (by decide +kernel)

private def subtree108 : Tree :=
  .cycle 7 [5,3,1,2,8,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree108 (b : Bounds G x y) (h : Fits G x y 9 [(7,0),(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree108 h (by decide +kernel)

private def subtree109 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree109 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree109 h (by decide +kernel)

private def subtree110 : Tree :=
  .fork 4 [0,8] [.skip,.cycle 4 [0,3,1],.cycle 4 [8,7,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,1,2,8,7,5],.cycle 4 [0,3,1,2,7,5,6],.cycle 4 [8,2,7],.skip,.fork 9 [4] [.cycle 9 [4,8,7,2,1,3,0],.cycle 9 [4,0,3,5,7,2,1],.cycle 9 [4,0,3,5,7,8,2],.cycle 9 [4,0,3],.skip,.cycle 9 [4,0,3,1,2,7,5],.cycle 9 [4,8,2,1,3,5,6],.cycle 9 [4,0,3,1,2,8,7],.cycle 9 [4,0,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree110 (b : Bounds G x y) (h : Fits G x y 9 [(7,2),(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree110 h (by decide +kernel)

private def subtree111 : Tree :=
  .excess 3 [1,0,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree111 (b : Bounds G x y) (h : Fits G x y 9 [(7,3),(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree111 h (by decide +kernel)

private def subtree112 : Tree :=
  .fork 2 [1,8] [.cycle 2 [1,3,0],.skip,.skip,.excess 3 [1,0,5,2],.cycle 2 [8,7,4],.cycle 2 [1,3,0,4,8,7,5],.cycle 2 [1,3,0,4,7,5,6],.cycle 2 [8,4,7],.skip,.fork 9 [2] [.cycle 9 [2,1,3,5,7,4,0],.cycle 9 [2,8,7,4,0,3,1],.skip,.cycle 9 [2,1,3],.cycle 9 [2,1,3,5,7,8,4],.cycle 9 [2,1,3,0,4,7,5],.cycle 9 [2,8,4,0,3,5,6],.cycle 9 [2,1,3,0,4,8,7],.cycle 9 [2,1,3,0,4,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree112 (b : Bounds G x y) (h : Fits G x y 9 [(7,4),(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree112 h (by decide +kernel)

private def subtree113 : Tree :=
  .fork 6 [5,7] [.cycle 6 [5,3,1,2,8,4,0],.cycle 6 [5,3,1],.cycle 6 [7,5,3,0,4,8,2],.cycle 6 [7,5,3],.cycle 6 [7,5,3,1,2,8,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 4 [0,8] [.skip,.cycle 4 [0,3,1],.cycle 4 [0,3,5,6,7,8,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,1,2,8,7,5],.cycle 4 [0,3,1,2,8,7,6],.cycle 4 [8,2,1,3,5,6,7],.skip,.cycle 4 [8,2,1,3,5,6,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree113 (b : Bounds G x y) (h : Fits G x y 9 [(7,6),(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree113 h (by decide +kernel)

private def subtree114 : Tree :=
  .fork 9 [7] [.excess 0 [3,4,9],.excess 1 [2,3,9],.cycle 9 [7,5,3,0,4,8,2],.cycle 9 [7,5,3],.cycle 9 [7,5,3,1,2,8,4],.excess 5 [3,6,7,9],.cycle 9 [7,5,6],.skip,.excess 8 [7,2,4,9],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree114 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree114 h (by decide +kernel)

private theorem certifyFork21 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree108 b extension
  · exact certifySubtree109 b extension
  · exact certifySubtree110 b extension
  · exact certifySubtree111 b extension
  · exact certifySubtree112 b extension
  · exact ((by decide : ¬ possible 7 9 [5,8] 5) admissible).elim
  · exact certifySubtree113 b extension
  · exact ((by decide : ¬ possible 7 9 [5,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [5,8] 8) admissible).elim
  · exact certifySubtree114 b extension

private def subtree115 : Tree :=
  .excess 5 [3,6,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree115 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree115 h (by decide +kernel)

private def subtree116 : Tree :=
  .cycle 8 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree116 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree116 h (by decide +kernel)

private def subtree117 : Tree :=
  .fork 7 [5,8] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.fork 9 [8] [.excess 0 [3,4,9],.cycle 9 [8,2,1],.cycle 9 [8,7,2],.excess 3 [1,0,5,9],.cycle 9 [8,7,2,1,3,0,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,5,6],.cycle 9 [8,2,7],.skip,.skip],.excess 3 [1,0,5,7],.fork 4 [0,7] [.skip,.cycle 4 [0,3,1],.cycle 4 [7,8,2],.cycle 4 [7,5,3],.skip,.cycle 4 [0,3,1,2,8,7,5],.cycle 4 [7,5,6],.skip,.excess 8 [7,2,9,4],.cycle 4 [7,5,3,1,2,8,9]],.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [7,8,2],.cycle 6 [7,5,3],.cycle 6 [7,8,2,1,3,0,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.cycle 6 [7,5,3,1,2,8,9]],.skip,.skip,.fork 9 [8,7] [.excess 0 [3,4,9],.cycle 9 [8,2,1],.cycle 9 [7,8,2],.cycle 9 [7,5,3],.cycle 9 [7,8,2,1,3,0,4],.cycle 9 [8,7,5],.cycle 9 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree117 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree117 h (by decide +kernel)

private theorem certifyFork22 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree105 b extension
  · exact certifySubtree106 b extension
  · exact ((by decide : ¬ possible 8 9 [7,2] 2) admissible).elim
  · exact certifySubtree107 b extension
  · exact certifyFork21 b extension
  · exact certifySubtree115 b extension
  · exact certifySubtree116 b extension
  · exact ((by decide : ¬ possible 8 9 [7,2] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7,2] 8) admissible).elim
  · exact certifySubtree117 b extension

private def subtree118 : Tree :=
  .cycle 8 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree118 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree118 h (by decide +kernel)

private def subtree119 : Tree :=
  .excess 0 [3,4,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree119 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree119 h (by decide +kernel)

private def subtree120 : Tree :=
  .excess 1 [2,3,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree120 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree120 h (by decide +kernel)

private def subtree121 : Tree :=
  .cycle 7 [5,3,1,2,8,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree121 (b : Bounds G x y) (h : Fits G x y 9 [(7,0),(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree121 h (by decide +kernel)

private def subtree122 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree122 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree122 h (by decide +kernel)

private def subtree123 : Tree :=
  .fork 4 [0,8] [.skip,.cycle 4 [0,3,1],.cycle 4 [8,7,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,1,2,8,7,5],.cycle 4 [0,3,1,2,7,5,6],.cycle 4 [8,2,7],.skip,.fork 9 [4] [.cycle 9 [4,8,7,2,1,3,0],.cycle 9 [4,0,3,5,7,2,1],.cycle 9 [4,0,3,5,7,8,2],.cycle 9 [4,0,3],.skip,.cycle 9 [4,0,3,1,2,7,5],.cycle 9 [4,8,2,1,3,5,6],.cycle 9 [4,0,3,1,2,8,7],.cycle 9 [4,0,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree123 (b : Bounds G x y) (h : Fits G x y 9 [(7,2),(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree123 h (by decide +kernel)

private def subtree124 : Tree :=
  .excess 3 [1,0,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree124 (b : Bounds G x y) (h : Fits G x y 9 [(7,3),(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree124 h (by decide +kernel)

private def subtree125 : Tree :=
  .fork 2 [1,8] [.cycle 2 [1,3,0],.skip,.skip,.excess 3 [1,0,5,2],.cycle 2 [8,7,4],.cycle 2 [1,3,0,4,8,7,5],.cycle 2 [1,3,0,4,7,5,6],.cycle 2 [8,4,7],.skip,.fork 9 [2] [.cycle 9 [2,1,3,5,7,4,0],.cycle 9 [2,8,7,4,0,3,1],.skip,.cycle 9 [2,1,3],.cycle 9 [2,1,3,5,7,8,4],.cycle 9 [2,1,3,0,4,7,5],.cycle 9 [2,8,4,0,3,5,6],.cycle 9 [2,1,3,0,4,8,7],.cycle 9 [2,1,3,0,4,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree125 (b : Bounds G x y) (h : Fits G x y 9 [(7,4),(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree125 h (by decide +kernel)

private def subtree126 : Tree :=
  .fork 6 [5,7] [.cycle 6 [5,3,1,2,8,4,0],.cycle 6 [5,3,1],.cycle 6 [7,5,3,0,4,8,2],.cycle 6 [7,5,3],.cycle 6 [7,5,3,1,2,8,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 4 [0,8] [.skip,.cycle 4 [0,3,1],.cycle 4 [0,3,5,6,7,8,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,1,2,8,7,5],.cycle 4 [0,3,1,2,8,7,6],.cycle 4 [8,2,1,3,5,6,7],.skip,.cycle 4 [8,2,1,3,5,6,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree126 (b : Bounds G x y) (h : Fits G x y 9 [(7,6),(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree126 h (by decide +kernel)

private def subtree127 : Tree :=
  .fork 9 [7] [.excess 0 [3,4,9],.excess 1 [2,3,9],.cycle 9 [7,5,3,0,4,8,2],.cycle 9 [7,5,3],.cycle 9 [7,5,3,1,2,8,4],.excess 5 [3,6,7,9],.cycle 9 [7,5,6],.skip,.excess 8 [7,4,2,9],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree127 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree127 h (by decide +kernel)

private theorem certifyFork23 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree121 b extension
  · exact certifySubtree122 b extension
  · exact certifySubtree123 b extension
  · exact certifySubtree124 b extension
  · exact certifySubtree125 b extension
  · exact ((by decide : ¬ possible 7 9 [5,8] 5) admissible).elim
  · exact certifySubtree126 b extension
  · exact ((by decide : ¬ possible 7 9 [5,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [5,8] 8) admissible).elim
  · exact certifySubtree127 b extension

private def subtree128 : Tree :=
  .cycle 8 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree128 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree128 h (by decide +kernel)

private def subtree129 : Tree :=
  .excess 5 [3,6,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree129 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree129 h (by decide +kernel)

private def subtree130 : Tree :=
  .cycle 8 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree130 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree130 h (by decide +kernel)

private def subtree131 : Tree :=
  .fork 7 [5,8] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.fork 4 [0,8] [.skip,.cycle 4 [0,3,1],.cycle 4 [8,7,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,5],.cycle 4 [0,3,1,2,7,5,6],.excess 7 [5,8,2,4],.skip,.cycle 4 [0,3,1,2,7,8,9]],.excess 3 [1,0,5,7],.fork 9 [8] [.cycle 9 [8,4,0],.excess 1 [2,3,9],.cycle 9 [8,7,4,0,3,1,2],.excess 3 [1,0,5,9],.cycle 9 [8,7,4],.cycle 9 [8,7,5],.cycle 9 [8,7,4,0,3,5,6],.cycle 9 [8,4,7],.skip,.skip],.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [7,8,4,0,3,1,2],.cycle 6 [7,5,3],.cycle 6 [7,8,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.cycle 6 [7,5,3,0,4,8,9]],.skip,.skip,.fork 9 [8,7] [.cycle 9 [8,4,0],.excess 1 [2,3,9],.cycle 9 [7,8,4,0,3,1,2],.cycle 9 [7,5,3],.cycle 9 [7,8,4],.cycle 9 [8,7,5],.cycle 9 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree131 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree131 h (by decide +kernel)

private theorem certifyFork24 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree119 b extension
  · exact certifySubtree120 b extension
  · exact certifyFork23 b extension
  · exact certifySubtree128 b extension
  · exact ((by decide : ¬ possible 8 9 [7,4] 4) admissible).elim
  · exact certifySubtree129 b extension
  · exact certifySubtree130 b extension
  · exact ((by decide : ¬ possible 8 9 [7,4] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7,4] 8) admissible).elim
  · exact certifySubtree131 b extension

private def subtree132 : Tree :=
  .excess 5 [3,6,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree132 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree132 h (by decide +kernel)

private def subtree133 : Tree :=
  .cycle 8 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree133 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree133 h (by decide +kernel)

private def subtree134 : Tree :=
  .excess 0 [3,4,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree134 (b : Bounds G x y) (h : Fits G x y 10 [(8,0),(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree134 h (by decide +kernel)

private def subtree135 : Tree :=
  .excess 1 [2,3,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree135 (b : Bounds G x y) (h : Fits G x y 10 [(8,1),(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree135 h (by decide +kernel)

private def subtree136 : Tree :=
  .fork 7 [5,8] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.fork 9 [8] [.excess 0 [3,4,9],.cycle 9 [8,2,1],.cycle 9 [8,7,2],.excess 3 [1,0,5,9],.cycle 9 [8,7,2,1,3,0,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,5,6],.cycle 9 [8,2,7],.skip,.skip],.excess 3 [1,0,5,7],.fork 4 [0,7] [.skip,.cycle 4 [0,3,1],.cycle 4 [7,8,2],.cycle 4 [7,5,3],.skip,.cycle 4 [0,3,1,2,8,7,5],.cycle 4 [7,5,6],.skip,.excess 8 [7,9,2,4],.cycle 4 [7,5,3,1,2,8,9]],.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [7,8,2],.cycle 6 [7,5,3],.cycle 6 [7,8,2,1,3,0,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.cycle 6 [7,5,3,1,2,8,9]],.skip,.skip,.fork 9 [8,7] [.excess 0 [3,4,9],.cycle 9 [8,2,1],.cycle 9 [7,8,2],.cycle 9 [7,5,3],.cycle 9 [7,8,2,1,3,0,4],.cycle 9 [8,7,5],.cycle 9 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree136 (b : Bounds G x y) (h : Fits G x y 10 [(8,2),(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree136 h (by decide +kernel)

private def subtree137 : Tree :=
  .cycle 8 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree137 (b : Bounds G x y) (h : Fits G x y 10 [(8,3),(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree137 h (by decide +kernel)

private def subtree138 : Tree :=
  .fork 7 [5,8] [.cycle 7 [5,3,0],.cycle 7 [5,3,1],.fork 4 [0,8] [.skip,.cycle 4 [0,3,1],.cycle 4 [8,7,2],.excess 3 [1,0,5,4],.skip,.cycle 4 [0,3,5],.cycle 4 [0,3,1,2,7,5,6],.excess 7 [5,8,2,4],.skip,.cycle 4 [0,3,1,2,7,8,9]],.excess 3 [1,0,5,7],.fork 9 [8] [.cycle 9 [8,4,0],.excess 1 [2,3,9],.cycle 9 [8,7,4,0,3,1,2],.excess 3 [1,0,5,9],.cycle 9 [8,7,4],.cycle 9 [8,7,5],.cycle 9 [8,7,4,0,3,5,6],.cycle 9 [8,4,7],.skip,.skip],.skip,.fork 6 [5,7] [.cycle 6 [5,3,0],.cycle 6 [5,3,1],.cycle 6 [7,8,4,0,3,1,2],.cycle 6 [7,5,3],.cycle 6 [7,8,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.cycle 6 [7,5,3,0,4,8,9]],.skip,.skip,.fork 9 [8,7] [.cycle 9 [8,4,0],.excess 1 [2,3,9],.cycle 9 [7,8,4,0,3,1,2],.cycle 9 [7,5,3],.cycle 9 [7,8,4],.cycle 9 [8,7,5],.cycle 9 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree138 (b : Bounds G x y) (h : Fits G x y 10 [(8,4),(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree138 h (by decide +kernel)

private def subtree139 : Tree :=
  .excess 5 [3,6,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree139 (b : Bounds G x y) (h : Fits G x y 10 [(8,5),(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree139 h (by decide +kernel)

private def subtree140 : Tree :=
  .cycle 8 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree140 (b : Bounds G x y) (h : Fits G x y 10 [(8,6),(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree140 h (by decide +kernel)

private theorem certifyFork25 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7,9]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree134 b extension
  · exact certifySubtree135 b extension
  · exact certifySubtree136 b extension
  · exact certifySubtree137 b extension
  · exact certifySubtree138 b extension
  · exact certifySubtree139 b extension
  · exact certifySubtree140 b extension
  · exact ((by decide : ¬ possible 8 10 [7,9] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 10 [7,9] 8) admissible).elim
  · exact ((by decide : ¬ possible 8 10 [7,9] 9) admissible).elim

private theorem certifyFork26 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree103 b extension
  · exact certifySubtree104 b extension
  · exact certifyFork22 b extension
  · exact certifySubtree118 b extension
  · exact certifyFork24 b extension
  · exact certifySubtree132 b extension
  · exact certifySubtree133 b extension
  · exact ((by decide : ¬ possible 8 9 [7] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7] 8) admissible).elim
  · exact certifyFork25 b extension

private theorem certifyFork27 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree66 b extension
  · exact certifySubtree67 b extension
  · exact certifyFork16 b extension
  · exact certifySubtree79 b extension
  · exact certifyFork18 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifyFork20 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifyFork26 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork28 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [3,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree62 b extension
  · exact certifySubtree63 b extension
  · exact certifySubtree64 b extension
  · exact ((by decide : ¬ possible 5 7 [3,6] 3) admissible).elim
  · exact certifySubtree65 b extension
  · exact ((by decide : ¬ possible 5 7 [3,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [3,6] 6) admissible).elim
  · exact certifyFork27 b extension
  · exact ((by decide : ¬ possible 5 7 [3,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [3,6] 9) admissible).elim

private theorem certifyFork29 (b : Bounds G x y) (h : Fits G x y 6 [(3,5),(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree58 b extension
  · exact certifySubtree59 b extension
  · exact certifySubtree60 b extension
  · exact ((by decide : ¬ possible 5 6 [3] 3) admissible).elim
  · exact certifySubtree61 b extension
  · exact ((by decide : ¬ possible 5 6 [3] 5) admissible).elim
  · exact certifyFork28 b extension
  · exact ((by decide : ¬ possible 5 6 [3] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [3] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [3] 9) admissible).elim

private theorem certifyFork30 (b : Bounds G x y) (h : Fits G x y 5 [(0,4),(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 3) (l := [1,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 3 5 [1,0] 0) admissible).elim
  · exact ((by decide : ¬ possible 3 5 [1,0] 1) admissible).elim
  · exact certifyFork7 b extension
  · exact ((by decide : ¬ possible 3 5 [1,0] 3) admissible).elim
  · exact certifyFork14 b extension
  · exact certifyFork29 b extension
  · exact ((by decide : ¬ possible 3 5 [1,0] 6) admissible).elim
  · exact ((by decide : ¬ possible 3 5 [1,0] 7) admissible).elim
  · exact ((by decide : ¬ possible 3 5 [1,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 3 5 [1,0] 9) admissible).elim

private theorem certifyFork31 (b : Bounds G x y) (h : Fits G x y 4 [(3,0),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 4 [3] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 4 [3] 1) admissible).elim
  · exact certifySubtree1 b extension
  · exact ((by decide : ¬ possible 0 4 [3] 3) admissible).elim
  · exact certifyFork30 b extension
  · exact ((by decide : ¬ possible 0 4 [3] 5) admissible).elim
  · exact ((by decide : ¬ possible 0 4 [3] 6) admissible).elim
  · exact ((by decide : ¬ possible 0 4 [3] 7) admissible).elim
  · exact ((by decide : ¬ possible 0 4 [3] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 4 [3] 9) admissible).elim

private def subtree141 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree141 (b : Bounds G x y) (h : Fits G x y 4 [(2,0),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 13 subtree141 h (by decide +kernel)

private def subtree142 : Tree :=
  .cycle 0 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree142 (b : Bounds G x y) (h : Fits G x y 5 [(0,2),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree142 h (by decide +kernel)

private def subtree143 : Tree :=
  .cycle 0 [3,2,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree143 (b : Bounds G x y) (h : Fits G x y 5 [(0,4),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree143 h (by decide +kernel)

private def subtree144 : Tree :=
  .cycle 5 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree144 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree144 h (by decide +kernel)

private def subtree145 : Tree :=
  .cycle 5 [0,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree145 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree145 h (by decide +kernel)

private def subtree146 : Tree :=
  .excess 3 [1,2,0,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree146 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree146 h (by decide +kernel)

private def subtree147 : Tree :=
  .cycle 5 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree147 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree147 h (by decide +kernel)

private def subtree148 : Tree :=
  .cycle 5 [0,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree148 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree148 h (by decide +kernel)

private def subtree149 : Tree :=
  .cycle 5 [4,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree149 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree149 h (by decide +kernel)

private def subtree150 : Tree :=
  .cycle 4 [2,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree150 (b : Bounds G x y) (h : Fits G x y 7 [(4,0),(5,6),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree150 h (by decide +kernel)

private def subtree151 : Tree :=
  .cycle 4 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree151 (b : Bounds G x y) (h : Fits G x y 7 [(4,1),(5,6),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree151 h (by decide +kernel)

private def subtree152 : Tree :=
  .cycle 4 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree152 (b : Bounds G x y) (h : Fits G x y 7 [(4,3),(5,6),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree152 h (by decide +kernel)

private def subtree153 : Tree :=
  .fork 6 [5,4] [.cycle 6 [4,5,0],.cycle 6 [4,2,1],.cycle 6 [5,4,2],.cycle 6 [5,0,3],.skip,.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,3,2,1],.cycle 7 [6,4,2],.excess 3 [1,2,0,7],.cycle 7 [6,5,0,3,1,2,4],.cycle 7 [6,4,2,1,3,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,3,2,1],.cycle 7 [6,4,2],.excess 3 [1,2,0,7],.cycle 7 [6,5,0,3,1,2,4],.cycle 7 [6,4,2,1,3,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,4,2,3,0],.cycle 9 [7,6,5,0,3,2,1],.cycle 9 [7,6,5,0,3,1,2],.cycle 9 [7,6,5,4,2,1,3],.cycle 9 [7,6,5,0,3,2,4],.cycle 9 [7,6,5],.excess 6 [5,4,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,4,2,3,0],.cycle 9 [7,6,5,0,3,2,1],.cycle 9 [7,6,5,0,3,1,2],.cycle 9 [7,6,5,4,2,1,3],.cycle 9 [7,6,5,0,3,2,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree153 (b : Bounds G x y) (h : Fits G x y 7 [(4,6),(5,6),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree153 h (by decide +kernel)

private def subtree154 : Tree :=
  .fork 7 [4] [.cycle 7 [4,5,0],.cycle 7 [4,2,1],.excess 2 [1,3,4,7],.cycle 7 [4,2,3],.skip,.excess 5 [0,4,6,7],.cycle 7 [4,2,1,3,0,5,6],.skip,.fork 7 [4,8] [.cycle 7 [4,5,0],.cycle 7 [4,2,1],.excess 2 [1,3,4,7],.cycle 7 [4,2,3],.skip,.excess 5 [0,4,6,7],.cycle 7 [4,2,1,3,0,5,6],.skip,.skip,.fork 6 [5] [.excess 0 [3,5,6],.excess 1 [2,3,6],.cycle 6 [5,4,2],.cycle 6 [5,0,3],.excess 4 [2,5,7,6],.skip,.skip,.cycle 6 [5,0,3,1,2,4,7],.cycle 6 [5,0,3,2,4,7,8],.cycle 6 [5,0,3,2,4,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree154 (b : Bounds G x y) (h : Fits G x y 8 [(4,7),(5,6),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree154 h (by decide +kernel)

private theorem certifyFork32 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [2,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree150 b extension
  · exact certifySubtree151 b extension
  · exact ((by decide : ¬ possible 4 7 [2,5] 2) admissible).elim
  · exact certifySubtree152 b extension
  · exact ((by decide : ¬ possible 4 7 [2,5] 4) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [2,5] 5) admissible).elim
  · exact certifySubtree153 b extension
  · exact certifySubtree154 b extension
  · exact ((by decide : ¬ possible 4 7 [2,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [2,5] 9) admissible).elim

private theorem certifyFork33 (b : Bounds G x y) (h : Fits G x y 6 [(5,4),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [0,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 6 [0,4] 0) admissible).elim
  · exact certifySubtree147 b extension
  · exact certifySubtree148 b extension
  · exact certifySubtree149 b extension
  · exact ((by decide : ¬ possible 5 6 [0,4] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0,4] 5) admissible).elim
  · exact certifyFork32 b extension
  · exact ((by decide : ¬ possible 5 6 [0,4] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0,4] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0,4] 9) admissible).elim

private def subtree155 : Tree :=
  .cycle 5 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree155 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree155 h (by decide +kernel)

private def subtree156 : Tree :=
  .cycle 5 [0,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree156 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree156 h (by decide +kernel)

private def subtree157 : Tree :=
  .excess 3 [1,2,0,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree157 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree157 h (by decide +kernel)

private def subtree158 : Tree :=
  .cycle 4 [2,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree158 (b : Bounds G x y) (h : Fits G x y 7 [(4,0),(5,4),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree158 h (by decide +kernel)

private def subtree159 : Tree :=
  .cycle 4 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree159 (b : Bounds G x y) (h : Fits G x y 7 [(4,1),(5,4),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree159 h (by decide +kernel)

private def subtree160 : Tree :=
  .cycle 4 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree160 (b : Bounds G x y) (h : Fits G x y 7 [(4,3),(5,4),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree160 h (by decide +kernel)

private def subtree161 : Tree :=
  .fork 6 [5,4] [.cycle 6 [4,5,0],.cycle 6 [4,2,1],.cycle 6 [5,4,2],.cycle 6 [5,0,3],.skip,.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,3,2,1],.cycle 7 [6,4,2],.excess 3 [1,2,0,7],.cycle 7 [6,5,0,3,1,2,4],.cycle 7 [6,4,2,1,3,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,3,2,1],.cycle 7 [6,4,2],.excess 3 [1,2,0,7],.cycle 7 [6,5,0,3,1,2,4],.cycle 7 [6,4,2,1,3,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,4,2,3,0],.cycle 9 [7,6,5,0,3,2,1],.cycle 9 [7,6,5,0,3,1,2],.cycle 9 [7,6,5,4,2,1,3],.cycle 9 [7,6,5,0,3,2,4],.cycle 9 [7,6,5],.excess 6 [5,4,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,4,2,3,0],.cycle 9 [7,6,5,0,3,2,1],.cycle 9 [7,6,5,0,3,1,2],.cycle 9 [7,6,5,4,2,1,3],.cycle 9 [7,6,5,0,3,2,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree161 (b : Bounds G x y) (h : Fits G x y 7 [(4,6),(5,4),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree161 h (by decide +kernel)

private def subtree162 : Tree :=
  .fork 7 [4] [.cycle 7 [4,5,0],.cycle 7 [4,2,1],.excess 2 [1,3,4,7],.cycle 7 [4,2,3],.skip,.excess 5 [0,6,4,7],.cycle 7 [4,2,1,3,0,5,6],.skip,.fork 7 [4,8] [.cycle 7 [4,5,0],.cycle 7 [4,2,1],.excess 2 [1,3,4,7],.cycle 7 [4,2,3],.skip,.excess 5 [0,6,4,7],.cycle 7 [4,2,1,3,0,5,6],.skip,.skip,.fork 6 [5] [.excess 0 [3,5,6],.excess 1 [2,3,6],.cycle 6 [5,4,2],.cycle 6 [5,0,3],.excess 4 [2,5,7,6],.skip,.skip,.cycle 6 [5,0,3,1,2,4,7],.cycle 6 [5,0,3,2,4,7,8],.cycle 6 [5,0,3,2,4,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree162 (b : Bounds G x y) (h : Fits G x y 8 [(4,7),(5,4),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree162 h (by decide +kernel)

private theorem certifyFork34 (b : Bounds G x y) (h : Fits G x y 7 [(5,4),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [2,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree158 b extension
  · exact certifySubtree159 b extension
  · exact ((by decide : ¬ possible 4 7 [2,5] 2) admissible).elim
  · exact certifySubtree160 b extension
  · exact ((by decide : ¬ possible 4 7 [2,5] 4) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [2,5] 5) admissible).elim
  · exact certifySubtree161 b extension
  · exact certifySubtree162 b extension
  · exact ((by decide : ¬ possible 4 7 [2,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [2,5] 9) admissible).elim

private def subtree163 : Tree :=
  .excess 0 [3,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree163 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree163 h (by decide +kernel)

private def subtree164 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree164 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree164 h (by decide +kernel)

private def subtree165 : Tree :=
  .excess 2 [1,3,4,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree165 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree165 h (by decide +kernel)

private def subtree166 : Tree :=
  .cycle 7 [5,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree166 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree166 h (by decide +kernel)

private def subtree167 : Tree :=
  .fork 7 [5,4] [.excess 0 [3,5,7],.cycle 7 [4,2,1],.excess 2 [1,3,4,7],.cycle 7 [5,0,3],.skip,.skip,.cycle 7 [4,2,1,3,0,5,6],.skip,.fork 4 [2,7] [.cycle 4 [2,3,0],.cycle 4 [2,3,1],.skip,.cycle 4 [2,1,3],.skip,.excess 5 [0,6,7,4],.cycle 4 [7,5,6],.skip,.cycle 4 [2,1,3,0,5,7,8],.fork 9 [4] [.excess 0 [3,5,9],.cycle 9 [4,2,1],.cycle 9 [4,7,5,0,3,1,2],.cycle 9 [4,2,3],.skip,.cycle 9 [4,7,5],.cycle 9 [4,2,1,3,0,5,6],.cycle 9 [4,2,1,3,0,5,7],.cycle 9 [4,2,3,0,5,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree167 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree167 h (by decide +kernel)

private def subtree168 : Tree :=
  .fork 7 [5,6] [.cycle 7 [6,5,0],.excess 1 [2,3,7],.excess 2 [1,3,4,7],.cycle 7 [5,0,3],.cycle 7 [6,5,0,3,1,2,4],.skip,.skip,.skip,.fork 6 [5,7] [.cycle 6 [7,5,0],.excess 1 [2,3,6],.excess 2 [1,3,4,6],.cycle 6 [5,0,3],.cycle 6 [7,5,0,3,1,2,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 9 [6] [.cycle 9 [6,5,0],.cycle 9 [6,7,5,0,3,2,1],.cycle 9 [6,7,5,0,3,1,2],.excess 3 [1,2,0,9],.cycle 9 [6,5,0,3,1,2,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree168 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree168 h (by decide +kernel)

private def subtree169 : Tree :=
  .fork 8 [7] [.cycle 8 [7,5,0],.excess 1 [2,3,8],.excess 2 [1,3,4,8],.excess 3 [1,2,0,8],.cycle 8 [7,5,0,3,1,2,4],.excess 5 [0,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,5,0],.excess 1 [2,3,8],.excess 2 [1,3,4,8],.excess 3 [1,2,0,8],.cycle 8 [7,5,0,3,1,2,4],.excess 5 [0,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree169 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree169 h (by decide +kernel)

private theorem certifyFork35 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree163 b extension
  · exact certifySubtree164 b extension
  · exact certifySubtree165 b extension
  · exact certifySubtree166 b extension
  · exact certifySubtree167 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifySubtree168 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifySubtree169 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork36 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [0,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 7 [0,6] 0) admissible).elim
  · exact certifySubtree155 b extension
  · exact certifySubtree156 b extension
  · exact certifySubtree157 b extension
  · exact certifyFork34 b extension
  · exact ((by decide : ¬ possible 5 7 [0,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [0,6] 6) admissible).elim
  · exact certifyFork35 b extension
  · exact ((by decide : ¬ possible 5 7 [0,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [0,6] 9) admissible).elim

private theorem certifyFork37 (b : Bounds G x y) (h : Fits G x y 6 [(0,5),(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 6 [0] 0) admissible).elim
  · exact certifySubtree144 b extension
  · exact certifySubtree145 b extension
  · exact certifySubtree146 b extension
  · exact certifyFork33 b extension
  · exact ((by decide : ¬ possible 5 6 [0] 5) admissible).elim
  · exact certifyFork36 b extension
  · exact ((by decide : ¬ possible 5 6 [0] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0] 9) admissible).elim

private theorem certifyFork38 (b : Bounds G x y) (h : Fits G x y 5 [(2,4),(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 5 [3] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [3] 1) admissible).elim
  · exact certifySubtree142 b extension
  · exact ((by decide : ¬ possible 0 5 [3] 3) admissible).elim
  · exact certifySubtree143 b extension
  · exact certifyFork37 b extension
  · exact ((by decide : ¬ possible 0 5 [3] 6) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [3] 7) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [3] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [3] 9) admissible).elim

private theorem certifyFork39 (b : Bounds G x y) (h : Fits G x y 4 [(3,0),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree141 b extension
  · exact ((by decide : ¬ possible 2 4 [1,3] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 4 [1,3] 2) admissible).elim
  · exact ((by decide : ¬ possible 2 4 [1,3] 3) admissible).elim
  · exact certifyFork38 b extension
  · exact ((by decide : ¬ possible 2 4 [1,3] 5) admissible).elim
  · exact ((by decide : ¬ possible 2 4 [1,3] 6) admissible).elim
  · exact ((by decide : ¬ possible 2 4 [1,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 2 4 [1,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 4 [1,3] 9) admissible).elim

private def subtree170 : Tree :=
  .cycle 0 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree170 (b : Bounds G x y) (h : Fits G x y 5 [(0,3),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree170 h (by decide +kernel)

private def subtree171 : Tree :=
  .cycle 0 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree171 (b : Bounds G x y) (h : Fits G x y 5 [(0,4),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree171 h (by decide +kernel)

private def subtree172 : Tree :=
  .cycle 5 [0,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree172 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree172 h (by decide +kernel)

private def subtree173 : Tree :=
  .excess 2 [1,3,0,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree173 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree173 h (by decide +kernel)

private def subtree174 : Tree :=
  .cycle 5 [0,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree174 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree174 h (by decide +kernel)

private def subtree175 : Tree :=
  .cycle 5 [0,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree175 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree175 h (by decide +kernel)

private def subtree176 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree176 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree176 h (by decide +kernel)

private def subtree177 : Tree :=
  .cycle 5 [0,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree177 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree177 h (by decide +kernel)

private def subtree178 : Tree :=
  .cycle 4 [3,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree178 (b : Bounds G x y) (h : Fits G x y 7 [(4,0),(5,6),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree178 h (by decide +kernel)

private def subtree179 : Tree :=
  .cycle 4 [3,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree179 (b : Bounds G x y) (h : Fits G x y 7 [(4,1),(5,6),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree179 h (by decide +kernel)

private def subtree180 : Tree :=
  .cycle 4 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree180 (b : Bounds G x y) (h : Fits G x y 7 [(4,2),(5,6),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree180 h (by decide +kernel)

private def subtree181 : Tree :=
  .fork 6 [5,4] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.cycle 6 [5,0,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [6,4,3],.cycle 7 [6,5,0,2,1,3,4],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [6,4,3],.cycle 7 [6,5,0,2,1,3,4],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,4,3,2,0],.cycle 9 [7,6,5,0,2,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,5,0,2,1,3],.cycle 9 [7,6,5,0,2,3,4],.cycle 9 [7,6,5],.excess 6 [5,4,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,4,3,2,0],.cycle 9 [7,6,5,0,2,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,5,0,2,1,3],.cycle 9 [7,6,5,0,2,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree181 (b : Bounds G x y) (h : Fits G x y 7 [(4,6),(5,6),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree181 h (by decide +kernel)

private def subtree182 : Tree :=
  .fork 7 [4] [.cycle 7 [4,5,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.excess 5 [0,4,6,7],.cycle 7 [4,3,1,2,0,5,6],.skip,.fork 7 [4,8] [.cycle 7 [4,5,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.excess 5 [0,4,6,7],.cycle 7 [4,3,1,2,0,5,6],.skip,.skip,.fork 6 [5] [.excess 0 [2,5,6],.excess 1 [2,3,6],.cycle 6 [5,0,2],.cycle 6 [5,4,3],.excess 4 [3,5,7,6],.skip,.skip,.cycle 6 [5,0,2,1,3,4,7],.cycle 6 [5,0,2,3,4,7,8],.cycle 6 [5,0,2,3,4,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree182 (b : Bounds G x y) (h : Fits G x y 8 [(4,7),(5,6),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree182 h (by decide +kernel)

private theorem certifyFork40 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [3,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree178 b extension
  · exact certifySubtree179 b extension
  · exact certifySubtree180 b extension
  · exact ((by decide : ¬ possible 4 7 [3,5] 3) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [3,5] 4) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [3,5] 5) admissible).elim
  · exact certifySubtree181 b extension
  · exact certifySubtree182 b extension
  · exact ((by decide : ¬ possible 4 7 [3,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [3,5] 9) admissible).elim

private theorem certifyFork41 (b : Bounds G x y) (h : Fits G x y 6 [(5,4),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [0,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 6 [0,4] 0) admissible).elim
  · exact certifySubtree175 b extension
  · exact certifySubtree176 b extension
  · exact certifySubtree177 b extension
  · exact ((by decide : ¬ possible 5 6 [0,4] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0,4] 5) admissible).elim
  · exact certifyFork40 b extension
  · exact ((by decide : ¬ possible 5 6 [0,4] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0,4] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0,4] 9) admissible).elim

private def subtree183 : Tree :=
  .cycle 5 [0,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree183 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree183 h (by decide +kernel)

private def subtree184 : Tree :=
  .excess 2 [1,3,0,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree184 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree184 h (by decide +kernel)

private def subtree185 : Tree :=
  .cycle 5 [0,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree185 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree185 h (by decide +kernel)

private def subtree186 : Tree :=
  .cycle 4 [3,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree186 (b : Bounds G x y) (h : Fits G x y 7 [(4,0),(5,4),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree186 h (by decide +kernel)

private def subtree187 : Tree :=
  .cycle 4 [3,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree187 (b : Bounds G x y) (h : Fits G x y 7 [(4,1),(5,4),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree187 h (by decide +kernel)

private def subtree188 : Tree :=
  .cycle 4 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree188 (b : Bounds G x y) (h : Fits G x y 7 [(4,2),(5,4),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree188 h (by decide +kernel)

private def subtree189 : Tree :=
  .fork 6 [5,4] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.cycle 6 [5,0,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [6,4,3],.cycle 7 [6,5,0,2,1,3,4],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,0],.cycle 7 [6,4,5,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [6,4,3],.cycle 7 [6,5,0,2,1,3,4],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,4,3,2,0],.cycle 9 [7,6,5,0,2,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,5,0,2,1,3],.cycle 9 [7,6,5,0,2,3,4],.cycle 9 [7,6,5],.excess 6 [5,4,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,4,3,2,0],.cycle 9 [7,6,5,0,2,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,5,0,2,1,3],.cycle 9 [7,6,5,0,2,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree189 (b : Bounds G x y) (h : Fits G x y 7 [(4,6),(5,4),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree189 h (by decide +kernel)

private def subtree190 : Tree :=
  .fork 7 [4] [.cycle 7 [4,5,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.excess 5 [0,6,4,7],.cycle 7 [4,3,1,2,0,5,6],.skip,.fork 7 [4,8] [.cycle 7 [4,5,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.excess 5 [0,6,4,7],.cycle 7 [4,3,1,2,0,5,6],.skip,.skip,.fork 6 [5] [.excess 0 [2,5,6],.excess 1 [2,3,6],.cycle 6 [5,0,2],.cycle 6 [5,4,3],.excess 4 [3,5,7,6],.skip,.skip,.cycle 6 [5,0,2,1,3,4,7],.cycle 6 [5,0,2,3,4,7,8],.cycle 6 [5,0,2,3,4,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree190 (b : Bounds G x y) (h : Fits G x y 8 [(4,7),(5,4),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree190 h (by decide +kernel)

private theorem certifyFork42 (b : Bounds G x y) (h : Fits G x y 7 [(5,4),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [3,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree186 b extension
  · exact certifySubtree187 b extension
  · exact certifySubtree188 b extension
  · exact ((by decide : ¬ possible 4 7 [3,5] 3) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [3,5] 4) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [3,5] 5) admissible).elim
  · exact certifySubtree189 b extension
  · exact certifySubtree190 b extension
  · exact ((by decide : ¬ possible 4 7 [3,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 7 [3,5] 9) admissible).elim

private def subtree191 : Tree :=
  .excess 0 [2,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree191 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree191 h (by decide +kernel)

private def subtree192 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree192 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree192 h (by decide +kernel)

private def subtree193 : Tree :=
  .cycle 7 [5,0,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree193 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree193 h (by decide +kernel)

private def subtree194 : Tree :=
  .excess 3 [1,2,4,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree194 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree194 h (by decide +kernel)

private def subtree195 : Tree :=
  .fork 7 [5,4] [.excess 0 [2,5,7],.cycle 7 [4,3,1],.cycle 7 [5,0,2],.excess 3 [1,2,4,7],.skip,.skip,.cycle 7 [4,3,1,2,0,5,6],.skip,.fork 4 [3,7] [.cycle 4 [3,2,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.excess 5 [0,6,7,4],.cycle 4 [7,5,6],.skip,.cycle 4 [3,1,2,0,5,7,8],.fork 9 [4] [.excess 0 [2,5,9],.cycle 9 [4,3,1],.cycle 9 [4,3,2],.cycle 9 [4,7,5,0,2,1,3],.skip,.cycle 9 [4,7,5],.cycle 9 [4,3,1,2,0,5,6],.cycle 9 [4,3,1,2,0,5,7],.cycle 9 [4,3,2,0,5,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree195 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree195 h (by decide +kernel)

private def subtree196 : Tree :=
  .fork 7 [5,6] [.cycle 7 [6,5,0],.excess 1 [2,3,7],.cycle 7 [5,0,2],.excess 3 [1,2,4,7],.cycle 7 [6,5,0,2,1,3,4],.skip,.skip,.skip,.fork 6 [5,7] [.cycle 6 [7,5,0],.excess 1 [2,3,6],.cycle 6 [5,0,2],.excess 3 [1,2,4,6],.cycle 6 [7,5,0,2,1,3,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 9 [6] [.cycle 9 [6,5,0],.cycle 9 [6,7,5,0,2,3,1],.excess 2 [1,3,0,9],.cycle 9 [6,7,5,0,2,1,3],.cycle 9 [6,5,0,2,1,3,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree196 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree196 h (by decide +kernel)

private def subtree197 : Tree :=
  .fork 8 [7] [.cycle 8 [7,5,0],.excess 1 [2,3,8],.excess 2 [1,3,0,8],.excess 3 [1,2,4,8],.cycle 8 [7,5,0,2,1,3,4],.excess 5 [0,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,5,0],.excess 1 [2,3,8],.excess 2 [1,3,0,8],.excess 3 [1,2,4,8],.cycle 8 [7,5,0,2,1,3,4],.excess 5 [0,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree197 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree197 h (by decide +kernel)

private theorem certifyFork43 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree191 b extension
  · exact certifySubtree192 b extension
  · exact certifySubtree193 b extension
  · exact certifySubtree194 b extension
  · exact certifySubtree195 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifySubtree196 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifySubtree197 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork44 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [0,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 7 [0,6] 0) admissible).elim
  · exact certifySubtree183 b extension
  · exact certifySubtree184 b extension
  · exact certifySubtree185 b extension
  · exact certifyFork42 b extension
  · exact ((by decide : ¬ possible 5 7 [0,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [0,6] 6) admissible).elim
  · exact certifyFork43 b extension
  · exact ((by decide : ¬ possible 5 7 [0,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [0,6] 9) admissible).elim

private theorem certifyFork45 (b : Bounds G x y) (h : Fits G x y 6 [(0,5),(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 6 [0] 0) admissible).elim
  · exact certifySubtree172 b extension
  · exact certifySubtree173 b extension
  · exact certifySubtree174 b extension
  · exact certifyFork41 b extension
  · exact ((by decide : ¬ possible 5 6 [0] 5) admissible).elim
  · exact certifyFork44 b extension
  · exact ((by decide : ¬ possible 5 6 [0] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [0] 9) admissible).elim

private theorem certifyFork46 (b : Bounds G x y) (h : Fits G x y 5 [(2,0),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 5 [2] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [2] 1) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [2] 2) admissible).elim
  · exact certifySubtree170 b extension
  · exact certifySubtree171 b extension
  · exact certifyFork45 b extension
  · exact ((by decide : ¬ possible 0 5 [2] 6) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [2] 7) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [2] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 5 [2] 9) admissible).elim

private def subtree198 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree198 (b : Bounds G x y) (h : Fits G x y 5 [(2,4),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 13 subtree198 h (by decide +kernel)

private def subtree199 : Tree :=
  .cycle 5 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree199 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree199 h (by decide +kernel)

private def subtree200 : Tree :=
  .cycle 5 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree200 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree200 h (by decide +kernel)

private def subtree201 : Tree :=
  .cycle 5 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree201 (b : Bounds G x y) (h : Fits G x y 6 [(5,4),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree201 h (by decide +kernel)

private def subtree202 : Tree :=
  .excess 2 [1,3,5,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree202 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree202 h (by decide +kernel)

private def subtree203 : Tree :=
  .cycle 0 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree203 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree203 h (by decide +kernel)

private def subtree204 : Tree :=
  .fork 4 [3,0] [.skip,.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.cycle 4 [0,5,6],.fork 7 [4] [.excess 0 [5,4,7],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.cycle 7 [4,0,5],.fork 7 [4,6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.cycle 7 [4,0,5],.skip,.skip,.fork 6 [5,7] [.cycle 6 [7,4,3,1,2,5,0],.cycle 6 [5,2,1],.excess 2 [1,3,5,6],.cycle 6 [5,2,3],.cycle 6 [5,0,4],.skip,.skip,.skip,.cycle 6 [5,2,1,3,4,7,8],.fork 9 [6] [.cycle 9 [6,5,2,1,3,4,0],.cycle 9 [6,5,0,4,3,2,1],.cycle 9 [6,5,2],.cycle 9 [6,7,4,0,5,2,3],.cycle 9 [6,7,4],.cycle 9 [6,7,4,3,1,2,5],.skip,.cycle 9 [6,5,2,1,3,4,7],.cycle 9 [6,5,2,3,4,7,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,4,3,1,2,5,0],.cycle 8 [7,4,0,5,2,3,1],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.excess 4 [3,0,7,8],.excess 5 [2,0,6,8],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,4,3,1,2,5,0],.cycle 8 [7,4,0,5,2,3,1],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.excess 4 [3,0,7,8],.excess 5 [2,0,6,8],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree204 (b : Bounds G x y) (h : Fits G x y 7 [(0,4),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree204 h (by decide +kernel)

private def subtree205 : Tree :=
  .cycle 6 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree205 (b : Bounds G x y) (h : Fits G x y 7 [(6,1),(0,6),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree205 h (by decide +kernel)

private def subtree206 : Tree :=
  .cycle 6 [0,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree206 (b : Bounds G x y) (h : Fits G x y 7 [(6,2),(0,6),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree206 h (by decide +kernel)

private def subtree207 : Tree :=
  .cycle 6 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree207 (b : Bounds G x y) (h : Fits G x y 7 [(6,3),(0,6),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree207 h (by decide +kernel)

private def subtree208 : Tree :=
  .fork 4 [3,6] [.cycle 4 [6,5,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.skip,.fork 7 [4] [.cycle 7 [4,3,1,2,5,6,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.cycle 7 [4,6,0,5,2,1,3],.skip,.cycle 7 [4,6,5],.cycle 7 [4,3,1,2,5,0,6],.skip,.fork 7 [4,8] [.cycle 7 [4,3,1,2,5,6,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.cycle 7 [4,6,0,5,2,1,3],.skip,.cycle 7 [4,6,5],.cycle 7 [4,3,1,2,5,0,6],.skip,.skip,.fork 9 [7] [.cycle 9 [7,4,3,1,2,5,0],.cycle 9 [7,4,6,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [7,4,3],.excess 4 [3,6,7,9],.excess 5 [2,0,6,9],.cycle 9 [7,4,3,1,2,5,6],.skip,.fork 9 [7,8] [.cycle 9 [7,4,3,1,2,5,0],.cycle 9 [7,4,6,5,2,3,1],.cycle 9 [8,7,4,6,0,5,2],.cycle 9 [7,4,3],.cycle 9 [8,7,4],.cycle 9 [8,7,4,3,1,2,5],.cycle 9 [7,4,3,1,2,5,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree208 (b : Bounds G x y) (h : Fits G x y 7 [(6,4),(0,6),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree208 h (by decide +kernel)

private def subtree209 : Tree :=
  .fork 7 [6] [.cycle 7 [6,5,0],.excess 1 [2,3,7],.cycle 7 [6,5,2],.excess 3 [1,2,4,7],.cycle 7 [6,0,5,2,1,3,4],.cycle 7 [6,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,0],.excess 1 [2,3,7],.cycle 7 [6,5,2],.excess 3 [1,2,4,7],.cycle 7 [6,0,5,2,1,3,4],.cycle 7 [6,0,5],.skip,.skip,.skip,.fork 4 [3] [.excess 0 [5,6,4],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.excess 6 [5,0,7,4],.cycle 4 [3,1,2,5,0,6,7],.cycle 4 [3,1,2,5,6,7,8],.cycle 4 [3,1,2,5,6,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree209 (b : Bounds G x y) (h : Fits G x y 8 [(6,7),(0,6),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree209 h (by decide +kernel)

private theorem certifyFork47 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [5,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 6 7 [5,0] 0) admissible).elim
  · exact certifySubtree205 b extension
  · exact certifySubtree206 b extension
  · exact certifySubtree207 b extension
  · exact certifySubtree208 b extension
  · exact ((by decide : ¬ possible 6 7 [5,0] 5) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [5,0] 6) admissible).elim
  · exact certifySubtree209 b extension
  · exact ((by decide : ¬ possible 6 7 [5,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [5,0] 9) admissible).elim

private def subtree210 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree210 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree210 h (by decide +kernel)

private def subtree211 : Tree :=
  .cycle 7 [0,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree211 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree211 h (by decide +kernel)

private def subtree212 : Tree :=
  .excess 3 [1,2,4,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree212 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree212 h (by decide +kernel)

private def subtree213 : Tree :=
  .fork 7 [0,4] [.skip,.cycle 7 [4,3,1],.cycle 7 [0,5,2],.excess 3 [1,2,4,7],.skip,.excess 5 [2,0,6,7],.cycle 7 [0,5,6],.skip,.fork 8 [7] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree213 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree213 h (by decide +kernel)

private def subtree214 : Tree :=
  .excess 5 [2,0,6,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree214 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree214 h (by decide +kernel)

private def subtree215 : Tree :=
  .cycle 7 [0,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree215 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree215 h (by decide +kernel)

private def subtree216 : Tree :=
  .fork 7 [0,8] [.skip,.excess 1 [2,3,7],.cycle 7 [0,5,2],.excess 3 [1,2,4,7],.fork 8 [7] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.skip]],.excess 5 [2,0,6,7],.cycle 7 [0,5,6],.skip,.skip,.fork 4 [3] [.excess 0 [5,7,4],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.fork 6 [5,4] [.excess 0 [5,7,6],.cycle 6 [5,2,1],.cycle 6 [4,3,2],.cycle 6 [5,2,3],.skip,.skip,.skip,.cycle 6 [5,0,7],.cycle 6 [4,3,2,5,0,7,8],.cycle 6 [4,3,2,5,0,7,9]],.excess 7 [0,8,9,4],.cycle 4 [3,1,2,5,0,7,8],.cycle 4 [3,1,2,5,0,7,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree216 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree216 h (by decide +kernel)

private theorem certifyFork48 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree210 b extension
  · exact certifySubtree211 b extension
  · exact certifySubtree212 b extension
  · exact certifySubtree213 b extension
  · exact certifySubtree214 b extension
  · exact certifySubtree215 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree216 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork49 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [5] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [5] 1) admissible).elim
  · exact certifySubtree202 b extension
  · exact certifySubtree203 b extension
  · exact certifySubtree204 b extension
  · exact ((by decide : ¬ possible 0 7 [5] 5) admissible).elim
  · exact certifyFork47 b extension
  · exact certifyFork48 b extension
  · exact ((by decide : ¬ possible 0 7 [5] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [5] 9) admissible).elim

private theorem certifyFork50 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [2,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 6 [2,0] 0) admissible).elim
  · exact certifySubtree199 b extension
  · exact ((by decide : ¬ possible 5 6 [2,0] 2) admissible).elim
  · exact certifySubtree200 b extension
  · exact certifySubtree201 b extension
  · exact ((by decide : ¬ possible 5 6 [2,0] 5) admissible).elim
  · exact certifyFork49 b extension
  · exact ((by decide : ¬ possible 5 6 [2,0] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2,0] 9) admissible).elim

private def subtree217 : Tree :=
  .cycle 5 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree217 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree217 h (by decide +kernel)

private def subtree218 : Tree :=
  .cycle 5 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree218 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree218 h (by decide +kernel)

private def subtree219 : Tree :=
  .cycle 5 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree219 (b : Bounds G x y) (h : Fits G x y 6 [(5,4),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 12 subtree219 h (by decide +kernel)

private def subtree220 : Tree :=
  .excess 2 [1,3,5,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree220 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree220 h (by decide +kernel)

private def subtree221 : Tree :=
  .cycle 0 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree221 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree221 h (by decide +kernel)

private def subtree222 : Tree :=
  .fork 4 [3,0] [.skip,.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.cycle 4 [0,5,6],.fork 7 [4] [.excess 0 [5,4,7],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.cycle 7 [4,0,5],.fork 7 [4,6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.excess 3 [1,2,4,7],.skip,.cycle 7 [4,0,5],.skip,.skip,.fork 6 [5,7] [.cycle 6 [7,4,3,1,2,5,0],.cycle 6 [5,2,1],.excess 2 [1,3,5,6],.cycle 6 [5,2,3],.cycle 6 [5,0,4],.skip,.skip,.skip,.cycle 6 [5,2,1,3,4,7,8],.fork 9 [6] [.cycle 9 [6,5,2,1,3,4,0],.cycle 9 [6,5,0,4,3,2,1],.cycle 9 [6,5,2],.cycle 9 [6,7,4,0,5,2,3],.cycle 9 [6,7,4],.cycle 9 [6,7,4,3,1,2,5],.skip,.cycle 9 [6,5,2,1,3,4,7],.cycle 9 [6,5,2,3,4,7,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,4,3,1,2,5,0],.cycle 8 [7,4,0,5,2,3,1],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.excess 4 [3,0,7,8],.excess 5 [2,6,0,8],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,4,3,1,2,5,0],.cycle 8 [7,4,0,5,2,3,1],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.excess 4 [3,0,7,8],.excess 5 [2,6,0,8],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree222 (b : Bounds G x y) (h : Fits G x y 7 [(0,4),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree222 h (by decide +kernel)

private def subtree223 : Tree :=
  .cycle 6 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree223 (b : Bounds G x y) (h : Fits G x y 7 [(6,1),(0,6),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree223 h (by decide +kernel)

private def subtree224 : Tree :=
  .cycle 6 [0,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree224 (b : Bounds G x y) (h : Fits G x y 7 [(6,2),(0,6),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree224 h (by decide +kernel)

private def subtree225 : Tree :=
  .cycle 6 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree225 (b : Bounds G x y) (h : Fits G x y 7 [(6,3),(0,6),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree225 h (by decide +kernel)

private def subtree226 : Tree :=
  .fork 4 [3,6] [.cycle 4 [6,5,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.skip,.fork 7 [4] [.cycle 7 [4,3,1,2,5,6,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.cycle 7 [4,6,0,5,2,1,3],.skip,.cycle 7 [4,6,5],.cycle 7 [4,3,1,2,5,0,6],.skip,.fork 7 [4,8] [.cycle 7 [4,3,1,2,5,6,0],.cycle 7 [4,3,1],.cycle 7 [4,3,2],.cycle 7 [4,6,0,5,2,1,3],.skip,.cycle 7 [4,6,5],.cycle 7 [4,3,1,2,5,0,6],.skip,.skip,.fork 9 [7] [.cycle 9 [7,4,3,1,2,5,0],.cycle 9 [7,4,6,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [7,4,3],.excess 4 [3,6,7,9],.excess 5 [2,6,0,9],.cycle 9 [7,4,3,1,2,5,6],.skip,.fork 9 [7,8] [.cycle 9 [7,4,3,1,2,5,0],.cycle 9 [7,4,6,5,2,3,1],.cycle 9 [8,7,4,6,0,5,2],.cycle 9 [7,4,3],.cycle 9 [8,7,4],.cycle 9 [8,7,4,3,1,2,5],.cycle 9 [7,4,3,1,2,5,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree226 (b : Bounds G x y) (h : Fits G x y 7 [(6,4),(0,6),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree226 h (by decide +kernel)

private def subtree227 : Tree :=
  .fork 7 [6] [.cycle 7 [6,5,0],.excess 1 [2,3,7],.cycle 7 [6,5,2],.excess 3 [1,2,4,7],.cycle 7 [6,0,5,2,1,3,4],.cycle 7 [6,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,0],.excess 1 [2,3,7],.cycle 7 [6,5,2],.excess 3 [1,2,4,7],.cycle 7 [6,0,5,2,1,3,4],.cycle 7 [6,0,5],.skip,.skip,.skip,.fork 4 [3] [.excess 0 [5,6,4],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.excess 6 [5,0,7,4],.cycle 4 [3,1,2,5,0,6,7],.cycle 4 [3,1,2,5,6,7,8],.cycle 4 [3,1,2,5,6,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree227 (b : Bounds G x y) (h : Fits G x y 8 [(6,7),(0,6),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree227 h (by decide +kernel)

private theorem certifyFork51 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [5,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 6 7 [5,0] 0) admissible).elim
  · exact certifySubtree223 b extension
  · exact certifySubtree224 b extension
  · exact certifySubtree225 b extension
  · exact certifySubtree226 b extension
  · exact ((by decide : ¬ possible 6 7 [5,0] 5) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [5,0] 6) admissible).elim
  · exact certifySubtree227 b extension
  · exact ((by decide : ¬ possible 6 7 [5,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [5,0] 9) admissible).elim

private def subtree228 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree228 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree228 h (by decide +kernel)

private def subtree229 : Tree :=
  .cycle 7 [0,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree229 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree229 h (by decide +kernel)

private def subtree230 : Tree :=
  .excess 3 [1,2,4,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree230 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree230 h (by decide +kernel)

private def subtree231 : Tree :=
  .fork 7 [0,4] [.skip,.cycle 7 [4,3,1],.cycle 7 [0,5,2],.excess 3 [1,2,4,7],.skip,.excess 5 [2,6,0,7],.cycle 7 [0,5,6],.skip,.fork 8 [7] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree231 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree231 h (by decide +kernel)

private def subtree232 : Tree :=
  .excess 5 [2,6,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree232 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree232 h (by decide +kernel)

private def subtree233 : Tree :=
  .cycle 7 [0,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree233 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree233 h (by decide +kernel)

private def subtree234 : Tree :=
  .fork 7 [0,8] [.skip,.excess 1 [2,3,7],.cycle 7 [0,5,2],.excess 3 [1,2,4,7],.fork 8 [7] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,4,3,1,2,5,0],.excess 1 [2,3,8],.excess 2 [1,3,5,8],.cycle 8 [7,4,3],.cycle 8 [7,0,5,2,1,3,4],.cycle 8 [7,0,5],.cycle 8 [7,4,3,1,2,5,6],.skip,.skip,.skip]],.excess 5 [2,6,0,7],.cycle 7 [0,5,6],.skip,.skip,.fork 4 [3] [.excess 0 [5,7,4],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.fork 6 [5,4] [.excess 0 [5,7,6],.cycle 6 [5,2,1],.cycle 6 [4,3,2],.cycle 6 [5,2,3],.skip,.skip,.skip,.cycle 6 [5,0,7],.cycle 6 [4,3,2,5,0,7,8],.cycle 6 [4,3,2,5,0,7,9]],.excess 7 [0,8,9,4],.cycle 4 [3,1,2,5,0,7,8],.cycle 4 [3,1,2,5,0,7,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree234 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree234 h (by decide +kernel)

private theorem certifyFork52 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree228 b extension
  · exact certifySubtree229 b extension
  · exact certifySubtree230 b extension
  · exact certifySubtree231 b extension
  · exact certifySubtree232 b extension
  · exact certifySubtree233 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree234 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork53 (b : Bounds G x y) (h : Fits G x y 7 [(5,0),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [5] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [5] 1) admissible).elim
  · exact certifySubtree220 b extension
  · exact certifySubtree221 b extension
  · exact certifySubtree222 b extension
  · exact ((by decide : ¬ possible 0 7 [5] 5) admissible).elim
  · exact certifyFork51 b extension
  · exact certifyFork52 b extension
  · exact ((by decide : ¬ possible 0 7 [5] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [5] 9) admissible).elim

private def subtree235 : Tree :=
  .cycle 5 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree235 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree235 h (by decide +kernel)

private def subtree236 : Tree :=
  .cycle 5 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree236 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree236 h (by decide +kernel)

private def subtree237 : Tree :=
  .cycle 5 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree237 (b : Bounds G x y) (h : Fits G x y 7 [(5,4),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree237 h (by decide +kernel)

private def subtree238 : Tree :=
  .cycle 0 [7,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree238 (b : Bounds G x y) (h : Fits G x y 8 [(0,2),(7,0),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree238 h (by decide +kernel)

private def subtree239 : Tree :=
  .excess 3 [1,2,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree239 (b : Bounds G x y) (h : Fits G x y 8 [(0,3),(7,0),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree239 h (by decide +kernel)

private def subtree240 : Tree :=
  .fork 7 [5,0] [.skip,.cycle 7 [5,2,1],.excess 2 [1,3,5,7],.cycle 7 [5,2,3],.fork 6 [5] [.cycle 6 [5,2,1,3,4,7,0],.cycle 6 [5,2,1],.cycle 6 [5,7,0,4,3,1,2],.cycle 6 [5,2,3],.cycle 6 [5,7,4],.skip,.skip,.cycle 6 [5,2,1,3,4,0,7],.fork 6 [5,8] [.cycle 6 [5,2,1,3,4,7,0],.cycle 6 [5,2,1],.cycle 6 [5,7,0,4,3,1,2],.cycle 6 [5,2,3],.cycle 6 [5,7,4],.skip,.skip,.cycle 6 [5,2,1,3,4,0,7],.skip,.fork 9 [6] [.cycle 9 [6,5,2,1,3,4,0],.cycle 9 [6,5,7,0,4,3,1],.cycle 9 [6,5,2],.excess 3 [1,2,4,9],.excess 4 [3,0,7,9],.excess 5 [2,6,7,9],.skip,.cycle 9 [6,5,2,1,3,4,7],.fork 9 [6,8] [.cycle 9 [6,5,2,1,3,4,0],.cycle 9 [6,5,7,0,4,3,1],.cycle 9 [6,5,2],.cycle 9 [8,6,5,7,0,4,3],.cycle 9 [8,6,5,2,1,3,4],.cycle 9 [8,6,5],.skip,.cycle 9 [6,5,2,1,3,4,7],.skip,.skip],.skip]]],.skip,.cycle 7 [0,4,3,1,2,5,6],.skip,.fork 8 [7] [.cycle 8 [7,5,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.cycle 8 [7,0,4],.cycle 8 [7,0,4,3,1,2,5],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,5,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.cycle 8 [7,0,4],.cycle 8 [7,0,4,3,1,2,5],.cycle 8 [7,5,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree240 (b : Bounds G x y) (h : Fits G x y 8 [(0,4),(7,0),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree240 h (by decide +kernel)

private def subtree241 : Tree :=
  .excess 5 [2,6,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree241 (b : Bounds G x y) (h : Fits G x y 8 [(0,5),(7,0),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree241 h (by decide +kernel)

private def subtree242 : Tree :=
  .cycle 0 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree242 (b : Bounds G x y) (h : Fits G x y 8 [(0,6),(7,0),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree242 h (by decide +kernel)

private def subtree243 : Tree :=
  .fork 8 [0] [.skip,.excess 1 [2,3,8],.excess 2 [1,3,5,8],.excess 3 [1,2,4,8],.cycle 8 [0,7,5,2,1,3,4],.cycle 8 [0,7,5],.fork 8 [0,6] [.skip,.excess 1 [2,3,8],.cycle 8 [6,5,2],.excess 3 [1,2,4,8],.cycle 8 [0,7,5,2,1,3,4],.cycle 8 [0,7,5],.skip,.cycle 8 [6,5,7],.skip,.fork 7 [5,0] [.skip,.cycle 7 [5,2,1],.excess 2 [1,3,5,7],.cycle 7 [5,2,3],.cycle 7 [0,8,6,5,2,3,4],.skip,.cycle 7 [0,8,6],.skip,.cycle 7 [5,6,8],.cycle 7 [0,8,9]]],.fork 8 [0,7] [.skip,.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.cycle 8 [0,7,5,2,1,3,4],.cycle 8 [0,7,5],.cycle 8 [7,5,6],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,0,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [8,0,7,5,2,1,3],.cycle 9 [8,0,7,5,2,3,4],.cycle 9 [8,7,5],.fork 9 [8,6] [.cycle 9 [8,7,0],.cycle 9 [8,0,7,5,2,3,1],.cycle 9 [6,5,2],.cycle 9 [8,0,7,5,2,1,3],.cycle 9 [8,0,7,5,2,3,4],.cycle 9 [8,7,5],.skip,.cycle 9 [8,0,7],.skip,.skip],.cycle 9 [8,0,7],.skip,.skip]],.skip,.fork 9 [8] [.excess 0 [7,8,9],.cycle 9 [8,0,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [8,0,7,5,2,1,3],.cycle 9 [8,0,7,5,2,3,4],.excess 5 [2,6,7,9],.fork 9 [8,6] [.excess 0 [7,8,9],.cycle 9 [8,0,7,5,2,3,1],.cycle 9 [6,5,2],.cycle 9 [8,0,7,5,2,1,3],.cycle 9 [8,0,7,5,2,3,4],.excess 5 [2,6,7,9],.skip,.cycle 9 [8,0,7],.skip,.skip],.cycle 9 [8,0,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree243 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,0),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree243 h (by decide +kernel)

private theorem certifyFork54 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 8 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 8 [7] 1) admissible).elim
  · exact certifySubtree238 b extension
  · exact certifySubtree239 b extension
  · exact certifySubtree240 b extension
  · exact certifySubtree241 b extension
  · exact certifySubtree242 b extension
  · exact ((by decide : ¬ possible 0 8 [7] 7) admissible).elim
  · exact certifySubtree243 b extension
  · exact ((by decide : ¬ possible 0 8 [7] 9) admissible).elim

private def subtree244 : Tree :=
  .cycle 7 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree244 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree244 h (by decide +kernel)

private def subtree245 : Tree :=
  .excess 2 [1,3,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree245 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree245 h (by decide +kernel)

private def subtree246 : Tree :=
  .cycle 7 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree246 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree246 h (by decide +kernel)

private def subtree247 : Tree :=
  .fork 6 [5] [.cycle 6 [5,2,1,3,4,7,0],.cycle 6 [5,2,1],.cycle 6 [5,7,0,4,3,1,2],.cycle 6 [5,2,3],.cycle 6 [5,7,4],.skip,.skip,.cycle 6 [5,2,1,3,4,0,7],.fork 6 [5,8] [.cycle 6 [5,2,1,3,4,7,0],.cycle 6 [5,2,1],.cycle 6 [5,7,0,4,3,1,2],.cycle 6 [5,2,3],.cycle 6 [5,7,4],.skip,.skip,.cycle 6 [5,2,1,3,4,0,7],.skip,.fork 9 [6] [.cycle 9 [6,5,2,1,3,4,0],.cycle 9 [6,5,7,4,3,2,1],.cycle 9 [6,5,2],.excess 3 [1,2,4,9],.excess 4 [3,7,0,9],.excess 5 [2,6,7,9],.skip,.cycle 9 [6,5,2,1,3,4,7],.fork 9 [6,8] [.cycle 9 [6,5,2,1,3,4,0],.cycle 9 [6,5,7,4,3,2,1],.cycle 9 [6,5,2],.cycle 9 [8,6,5,7,0,4,3],.cycle 9 [8,6,5,2,1,3,4],.cycle 9 [8,6,5],.skip,.cycle 9 [6,5,2,1,3,4,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree247 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(4,0),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree247 h (by decide +kernel)

private def subtree248 : Tree :=
  .cycle 7 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree248 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(4,0),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree248 h (by decide +kernel)

private def subtree249 : Tree :=
  .cycle 7 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree249 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(4,0),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree249 h (by decide +kernel)

private def subtree250 : Tree :=
  .cycle 7 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree250 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(4,0),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree250 h (by decide +kernel)

private def subtree251 : Tree :=
  .fork 6 [5,7] [.cycle 6 [7,5,2,1,3,4,0],.cycle 6 [5,2,1],.cycle 6 [7,5,2],.cycle 6 [5,2,3],.cycle 6 [5,7,4],.skip,.skip,.skip,.fork 0 [4] [.skip,.skip,.cycle 0 [4,3,2],.cycle 0 [4,7,6,5,2,1,3],.skip,.cycle 0 [4,7,5],.cycle 0 [4,3,1,2,5,7,6],.cycle 0 [4,3,1,2,5,6,7],.cycle 0 [4,3,1,2,5,6,8],.fork 9 [0] [.skip,.cycle 9 [0,4,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [0,4,3],.excess 4 [3,7,0,9],.excess 5 [2,6,7,9],.cycle 9 [0,4,3,1,2,5,6],.cycle 9 [0,4,3,1,2,5,7],.cycle 9 [0,4,3,2,5,6,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree251 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(4,0),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree251 h (by decide +kernel)

private def subtree252 : Tree :=
  .fork 8 [7] [.cycle 8 [7,5,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,5,2],.cycle 8 [7,4,3],.excess 4 [3,7,0,8],.excess 5 [2,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,5,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,5,2],.cycle 8 [7,4,3],.excess 4 [3,7,0,8],.excess 5 [2,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree252 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(4,0),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree252 h (by decide +kernel)

private theorem certifyFork55 (b : Bounds G x y) (h : Fits G x y 8 [(4,0),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree247 b extension
  · exact certifySubtree248 b extension
  · exact certifySubtree249 b extension
  · exact certifySubtree250 b extension
  · exact ((by decide : ¬ possible 7 8 [5,4] 4) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [5,4] 5) admissible).elim
  · exact certifySubtree251 b extension
  · exact ((by decide : ¬ possible 7 8 [5,4] 7) admissible).elim
  · exact certifySubtree252 b extension
  · exact ((by decide : ¬ possible 7 8 [5,4] 9) admissible).elim

private def subtree253 : Tree :=
  .cycle 4 [3,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree253 (b : Bounds G x y) (h : Fits G x y 8 [(4,1),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree253 h (by decide +kernel)

private def subtree254 : Tree :=
  .cycle 4 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree254 (b : Bounds G x y) (h : Fits G x y 8 [(4,2),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree254 h (by decide +kernel)

private def subtree255 : Tree :=
  .cycle 4 [3,2,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree255 (b : Bounds G x y) (h : Fits G x y 8 [(4,5),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree255 h (by decide +kernel)

private def subtree256 : Tree :=
  .cycle 4 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree256 (b : Bounds G x y) (h : Fits G x y 8 [(4,6),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree256 h (by decide +kernel)

private def subtree257 : Tree :=
  .fork 0 [7] [.skip,.skip,.cycle 0 [7,5,2],.cycle 0 [7,4,3],.excess 4 [3,7,8,0],.excess 5 [2,6,7,0],.cycle 0 [7,5,6],.skip,.cycle 0 [7,5,2,1,3,4,8],.fork 9 [0] [.skip,.excess 1 [2,3,9],.excess 2 [1,3,5,9],.excess 3 [1,2,4,9],.cycle 9 [0,7,5,2,1,3,4],.cycle 9 [0,7,5],.cycle 9 [0,7,4,3,2,5,6],.excess 7 [5,4,0,9],.cycle 9 [0,7,5,2,3,4,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree257 (b : Bounds G x y) (h : Fits G x y 9 [(7,0),(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree257 h (by decide +kernel)

private def subtree258 : Tree :=
  .cycle 7 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree258 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree258 h (by decide +kernel)

private def subtree259 : Tree :=
  .cycle 7 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree259 (b : Bounds G x y) (h : Fits G x y 9 [(7,2),(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree259 h (by decide +kernel)

private def subtree260 : Tree :=
  .cycle 7 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree260 (b : Bounds G x y) (h : Fits G x y 9 [(7,3),(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree260 h (by decide +kernel)

private def subtree261 : Tree :=
  .fork 6 [5,7] [.fork 0 [6] [.skip,.skip,.cycle 0 [6,5,2],.excess 3 [1,2,4,0],.cycle 0 [6,7,5,2,1,3,4],.cycle 0 [6,7,5],.skip,.cycle 0 [6,5,2,1,3,4,7],.cycle 0 [6,5,2,1,3,4,8],.fork 9 [0] [.skip,.cycle 9 [0,6,5,7,4,3,1],.cycle 9 [0,6,5,7,4,3,2],.cycle 9 [0,6,7,5,2,1,3],.cycle 9 [0,6,5,2,1,3,4],.cycle 9 [0,6,5],.excess 6 [5,7,0,9],.cycle 9 [0,6,5,2,3,4,7],.cycle 9 [0,6,5,2,3,4,8],.skip]],.cycle 6 [5,2,1],.cycle 6 [7,5,2],.cycle 6 [5,2,3],.cycle 6 [5,7,4],.skip,.skip,.skip,.cycle 6 [7,5,2,1,3,4,8],.fork 9 [6] [.fork 9 [6,0] [.skip,.cycle 9 [6,5,7,4,3,2,1],.cycle 9 [6,5,2],.excess 3 [1,2,4,9],.cycle 9 [6,7,5,2,1,3,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,2,1,3,4,7],.cycle 9 [6,5,2,1,3,4,8],.skip],.cycle 9 [6,5,7,4,3,2,1],.cycle 9 [6,5,2],.excess 3 [1,2,4,9],.cycle 9 [6,7,5,2,1,3,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,2,1,3,4,7],.cycle 9 [6,5,2,1,3,4,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree261 (b : Bounds G x y) (h : Fits G x y 9 [(7,6),(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree261 h (by decide +kernel)

private def subtree262 : Tree :=
  .fork 8 [4,7] [.fork 0 [8] [.skip,.skip,.excess 2 [1,3,5,0],.cycle 0 [8,4,3],.cycle 0 [8,7,5,2,1,3,4],.cycle 0 [8,7,5],.cycle 0 [8,4,3,1,2,5,6],.cycle 0 [8,4,3,1,2,5,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,4,7,5,2,1],.cycle 9 [0,8,7,4,3,1,2],.cycle 9 [0,8,4,7,5,2,3],.cycle 9 [0,8,4],.cycle 9 [0,8,4,3,1,2,5],.cycle 9 [0,8,4,3,2,5,6],.cycle 9 [0,8,4,3,2,5,7],.excess 8 [4,7,0,9],.skip]],.cycle 8 [4,3,1],.cycle 8 [4,3,2],.cycle 8 [7,4,3],.skip,.cycle 8 [4,7,5],.cycle 8 [7,5,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,4,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [8,4,3],.cycle 9 [8,7,5,2,1,3,4],.cycle 9 [8,7,5],.cycle 9 [8,4,3,1,2,5,6],.cycle 9 [8,4,3,1,2,5,7],.skip,.skip],.cycle 9 [8,4,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [8,4,3],.cycle 9 [8,7,5,2,1,3,4],.cycle 9 [8,7,5],.cycle 9 [8,4,3,1,2,5,6],.cycle 9 [8,4,3,1,2,5,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree262 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree262 h (by decide +kernel)

private def subtree263 : Tree :=
  .fork 9 [7] [.fork 9 [7,0] [.skip,.excess 1 [2,3,9],.cycle 9 [7,5,2],.cycle 9 [7,4,3],.excess 4 [3,7,8,9],.excess 5 [2,6,7,9],.cycle 9 [7,5,6],.skip,.cycle 9 [7,5,2,1,3,4,8],.skip],.excess 1 [2,3,9],.cycle 9 [7,5,2],.cycle 9 [7,4,3],.excess 4 [3,7,8,9],.excess 5 [2,6,7,9],.cycle 9 [7,5,6],.skip,.cycle 9 [7,5,2,1,3,4,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree263 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree263 h (by decide +kernel)

private theorem certifyFork56 (b : Bounds G x y) (h : Fits G x y 9 [(4,8),(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree257 b extension
  · exact certifySubtree258 b extension
  · exact certifySubtree259 b extension
  · exact certifySubtree260 b extension
  · exact ((by decide : ¬ possible 7 9 [5,4] 4) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [5,4] 5) admissible).elim
  · exact certifySubtree261 b extension
  · exact ((by decide : ¬ possible 7 9 [5,4] 7) admissible).elim
  · exact certifySubtree262 b extension
  · exact certifySubtree263 b extension

private theorem certifyFork57 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [3,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork55 b extension
  · exact certifySubtree253 b extension
  · exact certifySubtree254 b extension
  · exact ((by decide : ¬ possible 4 8 [3,7] 3) admissible).elim
  · exact ((by decide : ¬ possible 4 8 [3,7] 4) admissible).elim
  · exact certifySubtree255 b extension
  · exact certifySubtree256 b extension
  · exact ((by decide : ¬ possible 4 8 [3,7] 7) admissible).elim
  · exact certifyFork56 b extension
  · exact ((by decide : ¬ possible 4 8 [3,7] 9) admissible).elim

private def subtree264 : Tree :=
  .fork 0 [7] [.skip,.skip,.cycle 0 [7,5,2],.excess 3 [1,2,4,0],.cycle 0 [7,6,5,2,1,3,4],.cycle 0 [7,6,5],.cycle 0 [7,5,6],.skip,.fork 8 [0] [.skip,.cycle 8 [0,7,6,5,2,3,1],.excess 2 [1,3,5,8],.cycle 8 [0,7,6,5,2,1,3],.cycle 8 [0,7,5,2,1,3,4],.cycle 8 [0,7,5],.cycle 8 [0,7,6],.excess 7 [5,6,0,8],.skip,.fork 8 [0,9] [.skip,.cycle 8 [0,7,6,5,2,3,1],.excess 2 [1,3,5,8],.cycle 8 [0,7,6,5,2,1,3],.cycle 8 [0,7,5,2,1,3,4],.cycle 8 [0,7,5],.cycle 8 [0,7,6],.excess 7 [5,6,0,8],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree264 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree264 h (by decide +kernel)

private def subtree265 : Tree :=
  .cycle 7 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree265 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree265 h (by decide +kernel)

private def subtree266 : Tree :=
  .cycle 7 [6,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree266 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree266 h (by decide +kernel)

private def subtree267 : Tree :=
  .cycle 7 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree267 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree267 h (by decide +kernel)

private def subtree268 : Tree :=
  .fork 4 [3,7] [.cycle 4 [3,1,2,5,7,6,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.cycle 4 [7,5,6],.skip,.fork 0 [6] [.skip,.skip,.cycle 0 [6,5,2],.excess 3 [1,2,4,0],.cycle 0 [6,7,5,2,1,3,4],.cycle 0 [6,7,5],.skip,.cycle 0 [6,5,2,1,3,4,7],.cycle 0 [6,5,2,1,3,4,8],.fork 9 [0] [.skip,.cycle 9 [0,6,5,7,4,3,1],.cycle 9 [0,6,5,7,4,3,2],.cycle 9 [0,6,7,5,2,1,3],.cycle 9 [0,6,5,2,1,3,4],.cycle 9 [0,6,5],.excess 6 [5,7,0,9],.cycle 9 [0,6,5,2,3,4,7],.cycle 9 [0,6,5,2,3,4,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree268 (b : Bounds G x y) (h : Fits G x y 8 [(6,0),(7,4),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree268 h (by decide +kernel)

private def subtree269 : Tree :=
  .cycle 6 [5,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree269 (b : Bounds G x y) (h : Fits G x y 8 [(6,1),(7,4),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree269 h (by decide +kernel)

private def subtree270 : Tree :=
  .cycle 6 [7,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree270 (b : Bounds G x y) (h : Fits G x y 8 [(6,2),(7,4),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree270 h (by decide +kernel)

private def subtree271 : Tree :=
  .cycle 6 [5,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree271 (b : Bounds G x y) (h : Fits G x y 8 [(6,3),(7,4),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree271 h (by decide +kernel)

private def subtree272 : Tree :=
  .cycle 6 [5,7,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree272 (b : Bounds G x y) (h : Fits G x y 8 [(6,4),(7,4),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree272 h (by decide +kernel)

private def subtree273 : Tree :=
  .fork 4 [3,7] [.fork 0 [4] [.skip,.skip,.cycle 0 [4,3,2],.cycle 0 [4,7,6,5,2,1,3],.skip,.cycle 0 [4,7,5],.cycle 0 [4,3,1,2,5,7,6],.cycle 0 [4,3,1,2,5,6,7],.cycle 0 [4,3,1,2,5,6,8],.fork 9 [0] [.skip,.cycle 9 [0,4,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [0,4,3],.excess 4 [3,7,0,9],.excess 5 [2,6,7,9],.cycle 9 [0,4,3,1,2,5,6],.cycle 9 [0,4,3,1,2,5,7],.cycle 9 [0,4,3,2,5,6,8],.skip]],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.cycle 4 [7,5,6],.skip,.cycle 4 [3,1,2,5,7,6,8],.fork 9 [4] [.fork 9 [4,0] [.skip,.cycle 9 [4,3,1],.cycle 9 [4,3,2],.cycle 9 [4,7,6,5,2,1,3],.skip,.cycle 9 [4,7,5],.cycle 9 [4,3,1,2,5,7,6],.cycle 9 [4,3,1,2,5,6,7],.cycle 9 [4,3,1,2,5,6,8],.skip],.cycle 9 [4,3,1],.cycle 9 [4,3,2],.cycle 9 [4,7,6,5,2,1,3],.skip,.cycle 9 [4,7,5],.cycle 9 [4,3,1,2,5,7,6],.cycle 9 [4,3,1,2,5,6,7],.cycle 9 [4,3,1,2,5,6,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree273 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(7,4),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree273 h (by decide +kernel)

private theorem certifyFork58 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [5,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree268 b extension
  · exact certifySubtree269 b extension
  · exact certifySubtree270 b extension
  · exact certifySubtree271 b extension
  · exact certifySubtree272 b extension
  · exact ((by decide : ¬ possible 6 8 [5,7] 5) admissible).elim
  · exact ((by decide : ¬ possible 6 8 [5,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 8 [5,7] 7) admissible).elim
  · exact certifySubtree273 b extension
  · exact ((by decide : ¬ possible 6 8 [5,7] 9) admissible).elim

private def subtree274 : Tree :=
  .fork 8 [7] [.fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.cycle 8 [7,6,5,2,1,3,4],.cycle 8 [7,6,5],.cycle 8 [7,5,6],.skip,.skip,.fork 6 [5,7] [.cycle 6 [7,8,0],.cycle 6 [5,2,1],.cycle 6 [7,5,2],.cycle 6 [5,2,3],.fork 4 [3,6] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.skip,.cycle 4 [6,5,7],.cycle 4 [3,1,2,5,6,7,8],.cycle 4 [3,1,2,5,7,8,9]],.skip,.skip,.skip,.cycle 6 [5,7,8],.cycle 6 [7,8,9]]],.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.cycle 8 [7,6,5,2,1,3,4],.cycle 8 [7,6,5],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.fork 6 [5,7] [.cycle 6 [7,8,0],.cycle 6 [5,2,1],.cycle 6 [7,5,2],.cycle 6 [5,2,3],.fork 4 [3,6] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.skip,.cycle 4 [6,5,7],.cycle 4 [3,1,2,5,6,7,8],.cycle 4 [3,1,2,5,7,8,9]],.skip,.skip,.skip,.cycle 6 [5,7,8],.cycle 6 [7,8,9]],.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.cycle 8 [7,6,5,2,1,3,4],.cycle 8 [7,6,5],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree274 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree274 h (by decide +kernel)

private theorem certifyFork59 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree264 b extension
  · exact certifySubtree265 b extension
  · exact certifySubtree266 b extension
  · exact certifySubtree267 b extension
  · exact certifyFork58 b extension
  · exact ((by decide : ¬ possible 7 8 [5,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [5,6] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [5,6] 7) admissible).elim
  · exact certifySubtree274 b extension
  · exact ((by decide : ¬ possible 7 8 [5,6] 9) admissible).elim

private def subtree275 : Tree :=
  .fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.fork 0 [8] [.skip,.skip,.excess 2 [1,3,5,0],.cycle 0 [8,4,3],.cycle 0 [8,7,5,2,1,3,4],.cycle 0 [8,7,5],.cycle 0 [8,4,3,1,2,5,6],.cycle 0 [8,4,3,1,2,5,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [0,8,7,5,2,1,3],.cycle 9 [0,8,7,5,2,3,4],.cycle 9 [0,8,4,3,1,2,5],.cycle 9 [0,8,4,3,2,5,6],.cycle 9 [0,8,7],.excess 8 [7,0,4,9],.skip]],.excess 5 [2,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 4 [3] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.fork 4 [3,6] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.skip,.cycle 4 [6,5,7],.excess 8 [7,0,9,4],.cycle 4 [3,1,2,5,7,8,9]],.fork 4 [3,7] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.cycle 4 [7,5,6],.skip,.excess 8 [7,0,9,4],.cycle 4 [3,1,2,5,7,8,9]],.excess 8 [7,0,9,4],.cycle 4 [3,1,2,5,7,8,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree275 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree275 h (by decide +kernel)

private def subtree276 : Tree :=
  .excess 1 [2,3,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree276 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree276 h (by decide +kernel)

private def subtree277 : Tree :=
  .cycle 8 [7,5,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree277 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree277 h (by decide +kernel)

private def subtree278 : Tree :=
  .excess 3 [1,2,4,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree278 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree278 h (by decide +kernel)

private def subtree279 : Tree :=
  .fork 8 [7,4] [.fork 0 [8] [.skip,.skip,.excess 2 [1,3,5,0],.cycle 0 [8,4,3],.cycle 0 [8,7,5,2,1,3,4],.cycle 0 [8,7,5],.cycle 0 [8,4,3,1,2,5,6],.cycle 0 [8,4,3,1,2,5,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,2,3,1],.excess 2 [1,3,5,9],.cycle 9 [0,8,7,5,2,1,3],.cycle 9 [0,8,7,5,2,3,4],.cycle 9 [0,8,4,3,1,2,5],.cycle 9 [0,8,4,3,2,5,6],.cycle 9 [0,8,7],.excess 8 [7,4,0,9],.skip]],.cycle 8 [4,3,1],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.skip,.excess 5 [2,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.excess 1 [2,3,9],.excess 2 [1,3,5,9],.cycle 9 [8,4,3],.cycle 9 [8,7,5,2,1,3,4],.cycle 9 [8,7,5],.cycle 9 [8,4,3,1,2,5,6],.cycle 9 [8,4,3,1,2,5,7],.skip,.skip],.excess 1 [2,3,9],.excess 2 [1,3,5,9],.cycle 9 [8,4,3],.cycle 9 [8,7,5,2,1,3,4],.cycle 9 [8,7,5],.cycle 9 [8,4,3,1,2,5,6],.cycle 9 [8,4,3,1,2,5,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree279 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree279 h (by decide +kernel)

private def subtree280 : Tree :=
  .excess 5 [2,6,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree280 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree280 h (by decide +kernel)

private def subtree281 : Tree :=
  .cycle 8 [7,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree281 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree281 h (by decide +kernel)

private def subtree282 : Tree :=
  .fork 8 [7,9] [.fork 4 [3] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.fork 4 [3,6] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.skip,.cycle 4 [6,5,7],.excess 8 [7,9,0,4],.cycle 4 [3,1,2,5,7,8,9]],.fork 4 [3,7] [.cycle 4 [3,1,2,5,7,8,0],.cycle 4 [3,2,1],.cycle 4 [3,1,2],.skip,.skip,.cycle 4 [3,2,5],.cycle 4 [7,5,6],.skip,.excess 8 [7,9,0,4],.cycle 4 [3,1,2,5,7,8,9]],.excess 8 [7,9,0,4],.cycle 4 [3,1,2,5,7,8,9]],.excess 1 [2,3,8],.cycle 8 [7,5,2],.excess 3 [1,2,4,8],.fork 9 [8] [.fork 9 [8,0] [.skip,.excess 1 [2,3,9],.excess 2 [1,3,5,9],.cycle 9 [8,4,3],.cycle 9 [8,7,5,2,1,3,4],.cycle 9 [8,7,5],.cycle 9 [8,4,3,1,2,5,6],.cycle 9 [8,4,3,1,2,5,7],.skip,.skip],.excess 1 [2,3,9],.excess 2 [1,3,5,9],.cycle 9 [8,4,3],.cycle 9 [8,7,5,2,1,3,4],.cycle 9 [8,7,5],.cycle 9 [8,4,3,1,2,5,6],.cycle 9 [8,4,3,1,2,5,7],.skip,.skip],.excess 5 [2,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree282 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree282 h (by decide +kernel)

private theorem certifyFork60 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree275 b extension
  · exact certifySubtree276 b extension
  · exact certifySubtree277 b extension
  · exact certifySubtree278 b extension
  · exact certifySubtree279 b extension
  · exact certifySubtree280 b extension
  · exact certifySubtree281 b extension
  · exact ((by decide : ¬ possible 8 9 [7] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7] 8) admissible).elim
  · exact certifySubtree282 b extension

private theorem certifyFork61 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork54 b extension
  · exact certifySubtree244 b extension
  · exact certifySubtree245 b extension
  · exact certifySubtree246 b extension
  · exact certifyFork57 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifyFork59 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifyFork60 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork62 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [2,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork53 b extension
  · exact certifySubtree235 b extension
  · exact ((by decide : ¬ possible 5 7 [2,6] 2) admissible).elim
  · exact certifySubtree236 b extension
  · exact certifySubtree237 b extension
  · exact ((by decide : ¬ possible 5 7 [2,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [2,6] 6) admissible).elim
  · exact certifyFork61 b extension
  · exact ((by decide : ¬ possible 5 7 [2,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [2,6] 9) admissible).elim

private theorem certifyFork63 (b : Bounds G x y) (h : Fits G x y 6 [(2,5),(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork50 b extension
  · exact certifySubtree217 b extension
  · exact ((by decide : ¬ possible 5 6 [2] 2) admissible).elim
  · exact certifySubtree218 b extension
  · exact certifySubtree219 b extension
  · exact ((by decide : ¬ possible 5 6 [2] 5) admissible).elim
  · exact certifyFork62 b extension
  · exact ((by decide : ¬ possible 5 6 [2] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [2] 9) admissible).elim

private theorem certifyFork64 (b : Bounds G x y) (h : Fits G x y 5 [(3,4),(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork46 b extension
  · exact ((by decide : ¬ possible 2 5 [1,3] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 2) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 3) admissible).elim
  · exact certifySubtree198 b extension
  · exact certifyFork63 b extension
  · exact ((by decide : ¬ possible 2 5 [1,3] 6) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 5 [1,3] 9) admissible).elim

private theorem certifyFork65 (b : Bounds G x y) (h : Fits G x y 4 [(3,2),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 3) (l := [1,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork39 b extension
  · exact ((by decide : ¬ possible 3 4 [1,2] 1) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1,2] 2) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1,2] 3) admissible).elim
  · exact certifyFork64 b extension
  · exact ((by decide : ¬ possible 3 4 [1,2] 5) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1,2] 6) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1,2] 7) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1,2] 8) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1,2] 9) admissible).elim

private def subtree283 : Tree :=
  .excess 1 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree283 (b : Bounds G x y) (h : Fits G x y 5 [(4,1),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 13 subtree283 h (by decide +kernel)

private def subtree284 : Tree :=
  .cycle 4 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree284 (b : Bounds G x y) (h : Fits G x y 5 [(4,2),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 13 subtree284 h (by decide +kernel)

private def subtree285 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree285 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree285 h (by decide +kernel)

private def subtree286 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree286 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree286 h (by decide +kernel)

private def subtree287 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree287 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree287 h (by decide +kernel)

private def subtree288 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree288 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree288 h (by decide +kernel)

private def subtree289 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree289 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree289 h (by decide +kernel)

private def subtree290 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree290 (b : Bounds G x y) (h : Fits G x y 7 [(2,0),(5,6),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree290 h (by decide +kernel)

private def subtree291 : Tree :=
  .cycle 2 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree291 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(5,6),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree291 h (by decide +kernel)

private def subtree292 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree292 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(5,6),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree292 h (by decide +kernel)

private def subtree293 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.skip,.cycle 6 [5,4,3],.cycle 6 [2,5,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree293 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(5,6),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree293 h (by decide +kernel)

private def subtree294 : Tree :=
  .fork 7 [2] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,2,6,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 7 [2,8] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,2,6,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,5,7,6],.cycle 6 [5,4,3],.excess 4 [3,0,5,6],.skip,.skip,.cycle 6 [5,4,0,3,1,2,7],.cycle 6 [5,4,3,1,2,7,8],.cycle 6 [5,4,3,1,2,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree294 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(5,6),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree294 h (by decide +kernel)

private theorem certifyFork66 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree290 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 2) admissible).elim
  · exact certifySubtree291 b extension
  · exact certifySubtree292 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 5) admissible).elim
  · exact certifySubtree293 b extension
  · exact certifySubtree294 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 9) admissible).elim

private theorem certifyFork67 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree287 b extension
  · exact certifySubtree288 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 2) admissible).elim
  · exact certifySubtree289 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 5) admissible).elim
  · exact certifyFork66 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 9) admissible).elim

private def subtree295 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree295 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree295 h (by decide +kernel)

private def subtree296 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree296 (b : Bounds G x y) (h : Fits G x y 7 [(5,0),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree296 h (by decide +kernel)

private def subtree297 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree297 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree297 h (by decide +kernel)

private def subtree298 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree298 (b : Bounds G x y) (h : Fits G x y 7 [(2,0),(5,2),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree298 h (by decide +kernel)

private def subtree299 : Tree :=
  .cycle 2 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree299 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(5,2),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree299 h (by decide +kernel)

private def subtree300 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree300 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(5,2),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree300 h (by decide +kernel)

private def subtree301 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.skip,.cycle 6 [5,4,3],.cycle 6 [2,5,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree301 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(5,2),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree301 h (by decide +kernel)

private def subtree302 : Tree :=
  .fork 7 [2] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,6,2,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 7 [2,8] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,6,2,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,5,7,6],.cycle 6 [5,4,3],.excess 4 [3,0,5,6],.skip,.skip,.cycle 6 [5,4,0,3,1,2,7],.cycle 6 [5,4,3,1,2,7,8],.cycle 6 [5,4,3,1,2,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree302 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(5,2),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree302 h (by decide +kernel)

private theorem certifyFork68 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree298 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 2) admissible).elim
  · exact certifySubtree299 b extension
  · exact certifySubtree300 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 5) admissible).elim
  · exact certifySubtree301 b extension
  · exact certifySubtree302 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 9) admissible).elim

private def subtree303 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree303 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree303 h (by decide +kernel)

private def subtree304 : Tree :=
  .cycle 7 [5,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree304 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree304 h (by decide +kernel)

private def subtree305 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree305 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree305 h (by decide +kernel)

private def subtree306 : Tree :=
  .fork 7 [5,2] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.skip,.cycle 7 [5,4,3],.excess 4 [3,0,5,7],.skip,.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 2 [1,7] [.cycle 2 [1,3,0],.skip,.skip,.excess 3 [1,4,0,2],.cycle 2 [1,3,4],.excess 5 [4,6,7,2],.cycle 2 [7,5,6],.skip,.cycle 2 [1,3,0,4,5,7,8],.fork 9 [2] [.excess 0 [4,3,9],.cycle 9 [2,7,5,4,0,3,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,0,5,9],.cycle 9 [2,7,5],.cycle 9 [2,1,3,0,4,5,6],.cycle 9 [2,1,3,0,4,5,7],.cycle 9 [2,1,3,4,5,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree306 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree306 h (by decide +kernel)

private def subtree307 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree307 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree307 h (by decide +kernel)

private def subtree308 : Tree :=
  .excess 4 [3,0,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree308 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree308 h (by decide +kernel)

private def subtree309 : Tree :=
  .fork 7 [5,6] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.cycle 7 [6,5,4,0,3,1,2],.cycle 7 [5,4,3],.cycle 7 [6,5,4],.skip,.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,4,0],.excess 1 [2,3,6],.cycle 6 [7,5,4,0,3,1,2],.cycle 6 [5,4,3],.cycle 6 [7,5,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 9 [6] [.excess 0 [4,3,9],.cycle 9 [6,7,5,4,0,3,1],.cycle 9 [6,5,4,0,3,1,2],.excess 3 [1,4,0,9],.cycle 9 [6,5,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree309 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree309 h (by decide +kernel)

private def subtree310 : Tree :=
  .fork 8 [7] [.excess 0 [4,3,8],.excess 1 [2,3,8],.cycle 8 [7,5,4,0,3,1,2],.excess 3 [1,4,0,8],.cycle 8 [7,5,4],.excess 5 [4,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [4,3,8],.excess 1 [2,3,8],.cycle 8 [7,5,4,0,3,1,2],.excess 3 [1,4,0,8],.cycle 8 [7,5,4],.excess 5 [4,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree310 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree310 h (by decide +kernel)

private theorem certifyFork69 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree304 b extension
  · exact certifySubtree305 b extension
  · exact certifySubtree306 b extension
  · exact certifySubtree307 b extension
  · exact certifySubtree308 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifySubtree309 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifySubtree310 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork70 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree296 b extension
  · exact certifySubtree297 b extension
  · exact certifyFork68 b extension
  · exact certifySubtree303 b extension
  · exact ((by decide : ¬ possible 5 7 [4,6] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 6) admissible).elim
  · exact certifyFork69 b extension
  · exact ((by decide : ¬ possible 5 7 [4,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 9) admissible).elim

private theorem certifyFork71 (b : Bounds G x y) (h : Fits G x y 6 [(3,0),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree285 b extension
  · exact certifySubtree286 b extension
  · exact certifyFork67 b extension
  · exact certifySubtree295 b extension
  · exact ((by decide : ¬ possible 5 6 [4] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 5) admissible).elim
  · exact certifyFork70 b extension
  · exact ((by decide : ¬ possible 5 6 [4] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 9) admissible).elim

private def subtree311 : Tree :=
  .cycle 2 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree311 (b : Bounds G x y) (h : Fits G x y 6 [(2,0),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree311 h (by decide +kernel)

private def subtree312 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree312 (b : Bounds G x y) (h : Fits G x y 6 [(2,4),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree312 h (by decide +kernel)

private def subtree313 : Tree :=
  .cycle 2 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree313 (b : Bounds G x y) (h : Fits G x y 6 [(2,5),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree313 h (by decide +kernel)

private def subtree314 : Tree :=
  .cycle 0 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree314 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree314 h (by decide +kernel)

private def subtree315 : Tree :=
  .excess 3 [1,4,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree315 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree315 h (by decide +kernel)

private def subtree316 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree316 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(0,5),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree316 h (by decide +kernel)

private def subtree317 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree317 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(0,5),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree317 h (by decide +kernel)

private def subtree318 : Tree :=
  .cycle 5 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree318 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(0,5),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree318 h (by decide +kernel)

private def subtree319 : Tree :=
  .fork 6 [2,5] [.cycle 6 [5,4,0],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,2,1,3,4,5,0],.cycle 7 [6,2,1],.cycle 7 [6,5,0,4,3,1,2],.cycle 7 [6,2,3],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,4,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,2,1,3,4,5,0],.cycle 7 [6,2,1],.cycle 7 [6,5,0,4,3,1,2],.cycle 7 [6,2,3],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,4,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,2,1,3,4,0],.cycle 9 [7,6,5,4,3,2,1],.cycle 9 [7,6,2],.excess 3 [1,4,2,9],.excess 4 [3,0,5,9],.cycle 9 [7,6,2,1,3,4,5],.excess 6 [2,5,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,2,1,3,4,0],.cycle 9 [7,6,5,4,3,2,1],.cycle 9 [7,6,2],.cycle 9 [8,7,6,5,0,4,3],.cycle 9 [8,7,6,2,1,3,4],.cycle 9 [7,6,2,1,3,4,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree319 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(0,5),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree319 h (by decide +kernel)

private def subtree320 : Tree :=
  .fork 7 [5] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.excess 2 [1,3,6,7],.cycle 7 [5,4,3],.cycle 7 [5,0,4],.skip,.cycle 7 [5,0,4,3,1,2,6],.skip,.fork 7 [5,8] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.excess 2 [1,3,6,7],.cycle 7 [5,4,3],.cycle 7 [5,0,4],.skip,.cycle 7 [5,0,4,3,1,2,6],.skip,.skip,.fork 6 [2] [.excess 0 [4,5,6],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.excess 5 [4,0,7,6],.skip,.cycle 6 [2,1,3,4,0,5,7],.cycle 6 [2,1,3,4,5,7,8],.cycle 6 [2,1,3,4,5,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree320 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(0,5),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree320 h (by decide +kernel)

private theorem certifyFork72 (b : Bounds G x y) (h : Fits G x y 7 [(0,5),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 7 [4,0] 0) admissible).elim
  · exact certifySubtree316 b extension
  · exact certifySubtree317 b extension
  · exact certifySubtree318 b extension
  · exact ((by decide : ¬ possible 5 7 [4,0] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,0] 5) admissible).elim
  · exact certifySubtree319 b extension
  · exact certifySubtree320 b extension
  · exact ((by decide : ¬ possible 5 7 [4,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,0] 9) admissible).elim

private def subtree321 : Tree :=
  .fork 6 [2,0] [.skip,.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.cycle 6 [0,4,5],.skip,.fork 7 [6] [.excess 0 [4,6,7],.cycle 7 [6,2,1],.excess 2 [1,3,6,7],.cycle 7 [6,2,3],.cycle 7 [6,0,4],.fork 7 [6,5] [.cycle 7 [5,4,3,1,2,6,0],.cycle 7 [6,2,1],.excess 2 [1,3,6,7],.cycle 7 [6,2,3],.cycle 7 [6,0,4],.skip,.skip,.skip,.fork 5 [4,7] [.cycle 5 [7,6,2,1,3,4,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.excess 3 [1,4,2,5],.skip,.skip,.cycle 5 [4,0,6],.skip,.cycle 5 [4,3,1,2,6,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,6,0],.cycle 9 [5,4,0,6,2,3,1],.cycle 9 [5,7,6,0,4,3,2],.cycle 9 [5,4,3],.cycle 9 [5,7,6,2,1,3,4],.skip,.cycle 9 [5,7,6],.cycle 9 [5,4,3,1,2,6,7],.cycle 9 [5,4,3,2,6,7,8],.skip]]],.skip,.skip,.fork 8 [7] [.cycle 8 [7,6,2,1,3,4,0],.cycle 8 [7,6,0,4,3,2,1],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.excess 4 [3,0,5,8],.cycle 8 [7,6,2,1,3,4,5],.excess 6 [2,0,7,8],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,2,1,3,4,0],.cycle 8 [7,6,0,4,3,2,1],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.excess 4 [3,0,5,8],.cycle 8 [7,6,2,1,3,4,5],.excess 6 [2,0,7,8],.skip,.skip,.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree321 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree321 h (by decide +kernel)

private def subtree322 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree322 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree322 h (by decide +kernel)

private def subtree323 : Tree :=
  .excess 2 [1,3,6,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree323 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree323 h (by decide +kernel)

private def subtree324 : Tree :=
  .cycle 7 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree324 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree324 h (by decide +kernel)

private def subtree325 : Tree :=
  .excess 4 [3,0,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree325 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree325 h (by decide +kernel)

private def subtree326 : Tree :=
  .cycle 7 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree326 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree326 h (by decide +kernel)

private def subtree327 : Tree :=
  .fork 7 [0,6] [.skip,.cycle 7 [6,2,1],.excess 2 [1,3,6,7],.cycle 7 [0,4,3],.excess 4 [3,0,5,7],.cycle 7 [0,4,5],.skip,.skip,.fork 8 [7] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree327 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree327 h (by decide +kernel)

private def subtree328 : Tree :=
  .fork 7 [0,8] [.skip,.excess 1 [2,3,7],.excess 2 [1,3,6,7],.cycle 7 [0,4,3],.excess 4 [3,0,5,7],.cycle 7 [0,4,5],.fork 8 [7] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.skip]],.skip,.skip,.fork 6 [2] [.excess 0 [4,7,6],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.fork 6 [2,5] [.cycle 6 [5,4,0],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.skip,.skip,.excess 7 [0,8,9,6],.cycle 6 [2,1,3,4,0,7,8],.cycle 6 [2,1,3,4,0,7,9]],.skip,.excess 7 [0,8,9,6],.cycle 6 [2,1,3,4,0,7,8],.cycle 6 [2,1,3,4,0,7,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree328 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree328 h (by decide +kernel)

private theorem certifyFork73 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree322 b extension
  · exact certifySubtree323 b extension
  · exact certifySubtree324 b extension
  · exact certifySubtree325 b extension
  · exact certifySubtree326 b extension
  · exact certifySubtree327 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree328 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork74 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [4] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 1) admissible).elim
  · exact certifySubtree314 b extension
  · exact certifySubtree315 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 4) admissible).elim
  · exact certifyFork72 b extension
  · exact certifySubtree321 b extension
  · exact certifyFork73 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 9) admissible).elim

private theorem certifyFork75 (b : Bounds G x y) (h : Fits G x y 6 [(3,2),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree311 b extension
  · exact ((by decide : ¬ possible 2 6 [1,3] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 2) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 3) admissible).elim
  · exact certifySubtree312 b extension
  · exact certifySubtree313 b extension
  · exact certifyFork74 b extension
  · exact ((by decide : ¬ possible 2 6 [1,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 9) admissible).elim

private def subtree329 : Tree :=
  .cycle 5 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree329 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree329 h (by decide +kernel)

private def subtree330 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree330 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree330 h (by decide +kernel)

private def subtree331 : Tree :=
  .cycle 5 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree331 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree331 h (by decide +kernel)

private def subtree332 : Tree :=
  .cycle 2 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree332 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(0,2),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree332 h (by decide +kernel)

private def subtree333 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree333 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(0,2),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree333 h (by decide +kernel)

private def subtree334 : Tree :=
  .cycle 2 [1,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree334 (b : Bounds G x y) (h : Fits G x y 7 [(2,5),(0,2),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree334 h (by decide +kernel)

private def subtree335 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,3,1],.skip,.cycle 6 [5,4,3],.cycle 6 [5,3,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,5,3,4,0,2,1],.excess 2 [1,0,6,7],.cycle 7 [6,5,4,0,2,1,3],.cycle 7 [6,5,4],.excess 5 [4,3,6,7],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,5,3,4,0,2,1],.excess 2 [1,0,6,7],.cycle 7 [6,5,4,0,2,1,3],.cycle 7 [6,5,4],.excess 5 [4,3,6,7],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,3,1,2,0],.cycle 9 [7,6,5,4,0,2,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,0,4,5,3],.cycle 9 [7,6,2,1,3,5,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,3,1,2,0],.cycle 9 [7,6,5,4,0,2,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,0,4,5,3],.cycle 9 [7,6,2,1,3,5,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree335 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(0,2),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree335 h (by decide +kernel)

private def subtree336 : Tree :=
  .fork 7 [2] [.excess 0 [4,2,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,0,4],.excess 5 [4,3,6,7],.fork 7 [2,6] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,5,3,4,0,2,1],.skip,.cycle 7 [2,1,3],.cycle 7 [2,0,4],.excess 5 [4,3,6,7],.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,4,0],.cycle 6 [5,3,1],.excess 2 [1,0,7,6],.cycle 6 [5,4,3],.cycle 6 [5,3,4],.skip,.skip,.skip,.cycle 6 [5,4,3,1,2,7,8],.fork 9 [6] [.cycle 9 [6,5,4,3,1,2,0],.cycle 9 [6,5,3,4,0,2,1],.cycle 9 [6,7,2],.cycle 9 [6,5,4,0,2,1,3],.cycle 9 [6,5,4],.cycle 9 [6,7,2,1,3,4,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,5,4,0,2,7,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,5,8],.excess 4 [3,0,5,8],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,5,8],.excess 4 [3,0,5,8],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree336 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(0,2),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree336 h (by decide +kernel)

private theorem certifyFork76 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 2 7 [1,0] 0) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 2) admissible).elim
  · exact certifySubtree332 b extension
  · exact certifySubtree333 b extension
  · exact certifySubtree334 b extension
  · exact certifySubtree335 b extension
  · exact certifySubtree336 b extension
  · exact ((by decide : ¬ possible 2 7 [1,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 9) admissible).elim

private def subtree337 : Tree :=
  .cycle 0 [4,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree337 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree337 h (by decide +kernel)

private def subtree338 : Tree :=
  .cycle 0 [4,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree338 (b : Bounds G x y) (h : Fits G x y 7 [(0,5),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree338 h (by decide +kernel)

private def subtree339 : Tree :=
  .cycle 0 [4,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree339 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree339 h (by decide +kernel)

private def subtree340 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree340 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree340 h (by decide +kernel)

private def subtree341 : Tree :=
  .fork 7 [0,2] [.skip,.excess 1 [2,3,7],.skip,.cycle 7 [0,4,3],.excess 4 [3,0,5,7],.cycle 7 [0,4,5],.fork 6 [5,7] [.cycle 6 [5,4,3,1,2,7,0],.cycle 6 [5,3,1],.cycle 6 [7,0,4,5,3,1,2],.cycle 6 [5,4,3],.cycle 6 [5,3,1,2,7,0,4],.skip,.skip,.skip,.fork 2 [1,7] [.cycle 2 [1,3,4,5,6,7,0],.skip,.skip,.excess 3 [1,4,5,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,0,7,6,5],.cycle 2 [1,3,5,4,0,7,6],.skip,.cycle 2 [1,3,4,0,7,6,8],.fork 9 [2] [.cycle 9 [2,1,3,5,6,7,0],.cycle 9 [2,7,0,4,5,3,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,0,5,9],.excess 5 [4,3,6,9],.cycle 9 [2,1,3,4,0,7,6],.cycle 9 [2,1,3,4,5,6,7],.cycle 9 [2,1,3,4,5,6,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree341 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree341 h (by decide +kernel)

private def subtree342 : Tree :=
  .cycle 7 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree342 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree342 h (by decide +kernel)

private def subtree343 : Tree :=
  .excess 4 [3,0,5,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree343 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree343 h (by decide +kernel)

private def subtree344 : Tree :=
  .cycle 7 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree344 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree344 h (by decide +kernel)

private def subtree345 : Tree :=
  .fork 6 [5,7] [.cycle 6 [5,4,0],.cycle 6 [5,3,1],.cycle 6 [7,0,4,5,3,1,2],.cycle 6 [5,4,3],.cycle 6 [5,3,4],.skip,.skip,.skip,.fork 8 [6] [.cycle 8 [6,7,0],.cycle 8 [6,7,0,4,5,3,1],.cycle 8 [6,7,0,4,3,1,2],.cycle 8 [6,5,3],.cycle 8 [6,5,4],.excess 5 [4,3,6,8],.skip,.fork 8 [6,7] [.cycle 8 [6,7,0],.cycle 8 [6,7,0,4,5,3,1],.cycle 8 [6,7,0,4,3,1,2],.cycle 8 [6,5,3],.cycle 8 [6,5,4],.cycle 8 [7,6,5],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,6,7,0,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,6,7,0,4,5,3],.excess 4 [3,0,5,9],.cycle 9 [8,6,5],.cycle 9 [8,7,0,4,3,5,6],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip]],.skip,.fork 9 [8] [.excess 0 [4,7,9],.cycle 9 [8,6,7,0,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,6,7,0,4,5,3],.excess 4 [3,0,5,9],.cycle 9 [8,6,5],.excess 6 [5,7,8,9],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree345 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree345 h (by decide +kernel)

private def subtree346 : Tree :=
  .fork 8 [7] [.excess 0 [4,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.fork 8 [7,6] [.excess 0 [4,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,4,5,3,1,2],.cycle 8 [6,5,3],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,4,5,3,1],.cycle 9 [8,7,0,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,0,5,9],.cycle 9 [8,6,5],.cycle 9 [8,7,0,4,3,5,6],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip]],.skip,.skip,.fork 8 [7,9] [.excess 0 [4,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,4,5,3,1],.cycle 9 [8,7,0,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,0,5,9],.cycle 9 [8,6,5],.cycle 9 [8,7,0,4,3,5,6],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree346 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree346 h (by decide +kernel)

private theorem certifyFork77 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree340 b extension
  · exact certifySubtree341 b extension
  · exact certifySubtree342 b extension
  · exact certifySubtree343 b extension
  · exact certifySubtree344 b extension
  · exact certifySubtree345 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree346 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork78 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [4] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 1) admissible).elim
  · exact certifyFork76 b extension
  · exact certifySubtree337 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 4) admissible).elim
  · exact certifySubtree338 b extension
  · exact certifySubtree339 b extension
  · exact certifyFork77 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 9) admissible).elim

private theorem certifyFork79 (b : Bounds G x y) (h : Fits G x y 6 [(3,5),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree329 b extension
  · exact certifySubtree330 b extension
  · exact certifySubtree331 b extension
  · exact ((by decide : ¬ possible 5 6 [4,3] 3) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 5) admissible).elim
  · exact certifyFork78 b extension
  · exact ((by decide : ¬ possible 5 6 [4,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 9) admissible).elim

private def subtree347 : Tree :=
  .cycle 6 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree347 (b : Bounds G x y) (h : Fits G x y 7 [(6,0),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree347 h (by decide +kernel)

private def subtree348 : Tree :=
  .excess 1 [2,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree348 (b : Bounds G x y) (h : Fits G x y 7 [(6,1),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree348 h (by decide +kernel)

private def subtree349 : Tree :=
  .cycle 6 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree349 (b : Bounds G x y) (h : Fits G x y 7 [(6,2),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree349 h (by decide +kernel)

private def subtree350 : Tree :=
  .excess 4 [3,0,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree350 (b : Bounds G x y) (h : Fits G x y 7 [(6,4),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree350 h (by decide +kernel)

private def subtree351 : Tree :=
  .cycle 6 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree351 (b : Bounds G x y) (h : Fits G x y 7 [(6,5),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree351 h (by decide +kernel)

private def subtree352 : Tree :=
  .cycle 6 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree352 (b : Bounds G x y) (h : Fits G x y 8 [(6,0),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree352 h (by decide +kernel)

private def subtree353 : Tree :=
  .excess 1 [2,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree353 (b : Bounds G x y) (h : Fits G x y 8 [(6,1),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree353 h (by decide +kernel)

private def subtree354 : Tree :=
  .cycle 6 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree354 (b : Bounds G x y) (h : Fits G x y 8 [(6,2),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree354 h (by decide +kernel)

private def subtree355 : Tree :=
  .excess 4 [3,0,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree355 (b : Bounds G x y) (h : Fits G x y 8 [(6,4),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree355 h (by decide +kernel)

private def subtree356 : Tree :=
  .cycle 6 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree356 (b : Bounds G x y) (h : Fits G x y 8 [(6,5),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree356 h (by decide +kernel)

private def subtree357 : Tree :=
  .fork 5 [4] [.excess 0 [4,2,5],.cycle 5 [4,3,1],.cycle 5 [4,0,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,2,1,3,6,7],.cycle 5 [4,0,2,1,3,6,8],.fork 5 [4,9] [.excess 0 [4,2,5],.cycle 5 [4,3,1],.cycle 5 [4,0,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,2,1,3,6,7],.cycle 5 [4,0,2,1,3,6,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree357 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree357 h (by decide +kernel)

private def subtree358 : Tree :=
  .excess 3 [1,4,6,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree358 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree358 h (by decide +kernel)

private def subtree359 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree359 (b : Bounds G x y) (h : Fits G x y 9 [(5,1),(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree359 h (by decide +kernel)

private def subtree360 : Tree :=
  .fork 2 [1,5] [.cycle 2 [5,4,0],.skip,.skip,.cycle 2 [5,4,3],.cycle 2 [1,3,4],.skip,.cycle 2 [1,3,6],.fork 7 [6,2] [.cycle 7 [6,3,1,2,5,4,0],.cycle 7 [6,3,1],.skip,.cycle 7 [2,1,3],.cycle 7 [6,3,1,2,5,0,4],.excess 5 [4,0,2,7],.skip,.skip,.cycle 7 [2,5,0,4,3,6,8],.fork 9 [7] [.cycle 9 [7,6,3,1,2,5,0],.cycle 9 [7,6,3,4,5,2,1],.cycle 9 [7,6,3,4,0,5,2],.cycle 9 [7,6,3],.cycle 9 [7,6,3,1,2,5,4],.cycle 9 [7,2,1,3,4,0,5],.cycle 9 [7,2,5,0,4,3,6],.skip,.cycle 9 [7,6,8],.skip]],.fork 8 [6,2] [.cycle 8 [6,3,1,2,5,4,0],.cycle 8 [6,3,1],.skip,.cycle 8 [2,1,3],.cycle 8 [6,3,1,2,5,0,4],.excess 5 [4,0,2,8],.skip,.cycle 8 [2,5,0,4,3,6,7],.skip,.fork 9 [8] [.cycle 9 [8,6,3,1,2,5,0],.cycle 9 [8,6,3,4,5,2,1],.cycle 9 [8,6,3,4,0,5,2],.cycle 9 [8,6,3],.cycle 9 [8,6,3,1,2,5,4],.cycle 9 [8,2,1,3,4,0,5],.cycle 9 [8,2,5,0,4,3,6],.cycle 9 [8,6,7],.skip,.skip]],.fork 9 [2] [.cycle 9 [2,5,0],.excess 1 [2,3,9],.skip,.cycle 9 [2,1,3],.cycle 9 [2,5,4],.excess 5 [4,0,2,9],.excess 6 [3,7,8,9],.cycle 9 [2,5,0,4,3,6,7],.cycle 9 [2,5,0,4,3,6,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree360 (b : Bounds G x y) (h : Fits G x y 9 [(5,2),(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree360 h (by decide +kernel)

private def subtree361 : Tree :=
  .cycle 5 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree361 (b : Bounds G x y) (h : Fits G x y 9 [(5,3),(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree361 h (by decide +kernel)

private def subtree362 : Tree :=
  .cycle 5 [4,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree362 (b : Bounds G x y) (h : Fits G x y 9 [(5,6),(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree362 h (by decide +kernel)

private def subtree363 : Tree :=
  .fork 8 [6] [.excess 0 [4,5,8],.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 8 [6,7] [.cycle 8 [7,5,0],.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.cycle 8 [7,6,3],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,6,3,4,5,0],.cycle 9 [8,6,7,5,4,3,1],.cycle 9 [8,7,5,4,3,1,2],.cycle 9 [8,6,3],.excess 4 [3,0,5,9],.cycle 9 [8,7,6,3,4,0,5],.cycle 9 [8,7,6],.cycle 9 [8,6,3,4,0,5,7],.skip,.skip]],.skip,.fork 8 [6,9] [.excess 0 [4,5,8],.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 9 [8] [.cycle 9 [8,7,6,3,4,5,0],.cycle 9 [8,6,7,5,4,3,1],.cycle 9 [8,7,5,4,3,1,2],.cycle 9 [8,6,3],.excess 4 [3,0,5,9],.cycle 9 [8,7,6,3,4,0,5],.cycle 9 [8,7,6],.cycle 9 [8,6,3,4,0,5,7],.skip,.skip],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree363 (b : Bounds G x y) (h : Fits G x y 9 [(5,7),(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree363 h (by decide +kernel)

private def subtree364 : Tree :=
  .fork 7 [6] [.excess 0 [4,5,7],.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.excess 3 [1,4,6,7],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [8,5,0],.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.cycle 7 [8,6,3],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,8,6,3,4,5,0],.cycle 9 [7,6,8,5,4,3,1],.cycle 9 [7,8,5,4,3,1,2],.cycle 9 [7,6,3],.excess 4 [3,0,5,9],.cycle 9 [7,8,6,3,4,0,5],.cycle 9 [7,8,6],.skip,.cycle 9 [7,6,3,4,0,5,8],.skip]],.fork 7 [6,9] [.excess 0 [4,5,7],.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.excess 3 [1,4,6,7],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 9 [7] [.cycle 9 [7,8,6,3,4,5,0],.cycle 9 [7,6,8,5,4,3,1],.cycle 9 [7,8,5,4,3,1,2],.cycle 9 [7,6,3],.excess 4 [3,0,5,9],.cycle 9 [7,8,6,3,4,0,5],.cycle 9 [7,8,6],.skip,.cycle 9 [7,6,3,4,0,5,8],.skip],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree364 (b : Bounds G x y) (h : Fits G x y 9 [(5,8),(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree364 h (by decide +kernel)

private def subtree365 : Tree :=
  .fork 9 [5] [.cycle 9 [5,4,0],.excess 1 [2,3,9],.fork 2 [1,9] [.cycle 2 [9,5,0],.skip,.skip,.excess 3 [1,4,6,2],.cycle 2 [1,3,4],.excess 5 [4,0,9,2],.cycle 2 [1,3,6],.cycle 2 [9,5,0,4,3,6,7],.cycle 2 [9,5,0,4,3,6,8],.skip],.cycle 9 [5,4,3],.cycle 9 [5,0,4],.skip,.excess 6 [3,7,8,9],.fork 7 [6,9] [.cycle 7 [9,5,0],.cycle 7 [6,3,1],.cycle 7 [9,5,0,4,3,1,2],.excess 3 [1,4,6,7],.cycle 7 [6,3,4],.excess 5 [4,0,9,7],.skip,.skip,.cycle 7 [9,5,0,4,3,6,8],.skip],.fork 8 [6,9] [.cycle 8 [9,5,0],.cycle 8 [6,3,1],.cycle 8 [9,5,0,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [6,3,4],.excess 5 [4,0,9,8],.skip,.cycle 8 [9,5,0,4,3,6,7],.skip,.skip],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree365 (b : Bounds G x y) (h : Fits G x y 10 [(5,9),(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree365 h (by decide +kernel)

private theorem certifyFork80 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 9 [4,0] 0) admissible).elim
  · exact certifySubtree359 b extension
  · exact certifySubtree360 b extension
  · exact certifySubtree361 b extension
  · exact ((by decide : ¬ possible 5 9 [4,0] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 9 [4,0] 5) admissible).elim
  · exact certifySubtree362 b extension
  · exact certifySubtree363 b extension
  · exact certifySubtree364 b extension
  · exact certifySubtree365 b extension

private def subtree366 : Tree :=
  .cycle 0 [4,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree366 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree366 h (by decide +kernel)

private def subtree367 : Tree :=
  .fork 5 [4] [.excess 0 [4,7,5],.cycle 5 [4,3,1],.cycle 5 [4,0,7,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,7],.fork 5 [4,8] [.excess 0 [4,7,5],.cycle 5 [4,3,1],.cycle 5 [4,0,7,6,3,1,2],.cycle 5 [8,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,7],.skip,.fork 7 [6,0] [.skip,.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.cycle 7 [0,4,3],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,8,7,0],.cycle 9 [5,4,0,7,6,3,1],.cycle 9 [5,8,7,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,0,5,9],.skip,.cycle 9 [5,8,6],.cycle 9 [5,8,6,3,4,0,7],.excess 8 [6,5,7,9],.skip],.cycle 7 [0,4,3,6,8,5,9]]],.fork 5 [4,9] [.excess 0 [4,7,5],.cycle 5 [4,3,1],.cycle 5 [4,0,7,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,7],.fork 7 [6,0] [.skip,.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.cycle 7 [0,4,3],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,8,7,0],.cycle 9 [5,4,0,7,6,3,1],.cycle 9 [5,8,7,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,0,5,9],.skip,.cycle 9 [5,8,6],.cycle 9 [5,8,6,3,4,0,7],.excess 8 [6,5,7,9],.skip],.cycle 7 [0,4,3,6,8,5,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree367 (b : Bounds G x y) (h : Fits G x y 9 [(0,7),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree367 h (by decide +kernel)

private def subtree368 : Tree :=
  .fork 5 [4] [.excess 0 [4,8,5],.cycle 5 [4,3,1],.cycle 5 [4,0,8,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.fork 5 [4,7] [.excess 0 [4,8,5],.cycle 5 [4,3,1],.cycle 5 [4,0,8,6,3,1,2],.cycle 5 [7,6,3],.skip,.skip,.cycle 5 [4,3,6],.skip,.cycle 5 [4,0,8],.fork 8 [6,0] [.skip,.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.cycle 8 [0,4,3],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,7,8,0],.cycle 9 [5,4,0,8,6,3,1],.cycle 9 [5,7,8,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,0,5,9],.skip,.cycle 9 [5,7,6],.excess 7 [6,5,8,9],.cycle 9 [5,7,6,3,4,0,8],.skip],.skip,.cycle 8 [0,4,3,6,7,5,9]]],.cycle 5 [4,0,8],.fork 5 [4,9] [.excess 0 [4,8,5],.cycle 5 [4,3,1],.cycle 5 [4,0,8,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.fork 8 [6,0] [.skip,.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.cycle 8 [0,4,3],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,7,8,0],.cycle 9 [5,4,0,8,6,3,1],.cycle 9 [5,7,8,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,0,5,9],.skip,.cycle 9 [5,7,6],.excess 7 [6,5,8,9],.cycle 9 [5,7,6,3,4,0,8],.skip],.skip,.cycle 8 [0,4,3,6,7,5,9]],.cycle 5 [4,0,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree368 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree368 h (by decide +kernel)

private def subtree369 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree369 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree369 h (by decide +kernel)

private def subtree370 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree370 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree370 h (by decide +kernel)

private def subtree371 : Tree :=
  .cycle 9 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree371 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree371 h (by decide +kernel)

private def subtree372 : Tree :=
  .excess 4 [3,0,5,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree372 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree372 h (by decide +kernel)

private def subtree373 : Tree :=
  .cycle 9 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree373 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree373 h (by decide +kernel)

private def subtree374 : Tree :=
  .excess 6 [3,7,8,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree374 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree374 h (by decide +kernel)

private def subtree375 : Tree :=
  .fork 7 [6,9] [.excess 0 [4,9,7],.cycle 7 [6,3,1],.fork 8 [6] [.cycle 8 [6,3,1,2,7,9,0],.cycle 8 [6,3,1],.cycle 8 [6,3,4,0,9,7,2],.cycle 8 [6,7,2,9,0,4,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [6,7,2,1,3,4,5],.skip,.cycle 8 [6,3,4,0,9,2,7],.skip,.cycle 8 [6,7,9]],.excess 3 [1,4,6,7],.cycle 7 [6,3,1,2,9,0,4],.fork 5 [4,7] [.cycle 5 [7,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [7,6,3,4,0,9,2],.cycle 5 [7,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,7,6],.skip,.cycle 5 [7,6,8],.cycle 5 [4,0,9]],.skip,.skip,.fork 8 [6,7] [.cycle 8 [7,6,3,1,2,9,0],.cycle 8 [6,3,1],.cycle 8 [7,6,3,4,0,9,2],.cycle 8 [7,6,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [7,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 8 [6,7,9]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree375 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree375 h (by decide +kernel)

private def subtree376 : Tree :=
  .fork 8 [6,9] [.excess 0 [4,9,8],.cycle 8 [6,3,1],.fork 7 [6] [.cycle 7 [6,3,1,2,8,9,0],.cycle 7 [6,3,1],.cycle 7 [6,3,4,0,9,8,2],.cycle 7 [6,8,2,9,0,4,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [6,8,2,1,3,4,5],.skip,.skip,.cycle 7 [6,3,4,0,9,2,8],.cycle 7 [6,8,9]],.excess 3 [1,4,6,8],.cycle 8 [6,3,1,2,9,0,4],.fork 5 [4,8] [.cycle 5 [8,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [8,6,3,4,0,9,2],.cycle 5 [8,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,8,6],.cycle 5 [8,6,7],.skip,.cycle 5 [4,0,9]],.skip,.fork 7 [6,8] [.cycle 7 [8,6,3,1,2,9,0],.cycle 7 [6,3,1],.cycle 7 [8,6,3,4,0,9,2],.cycle 7 [8,6,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [8,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 7 [6,8,9]],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree376 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree376 h (by decide +kernel)

private theorem certifyFork81 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0,2] 0) admissible).elim
  · exact certifySubtree370 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 2) admissible).elim
  · exact certifySubtree371 b extension
  · exact certifySubtree372 b extension
  · exact certifySubtree373 b extension
  · exact certifySubtree374 b extension
  · exact certifySubtree375 b extension
  · exact certifySubtree376 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 9) admissible).elim

private def subtree377 : Tree :=
  .cycle 9 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree377 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree377 h (by decide +kernel)

private def subtree378 : Tree :=
  .excess 4 [3,0,5,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree378 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree378 h (by decide +kernel)

private def subtree379 : Tree :=
  .cycle 9 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree379 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree379 h (by decide +kernel)

private def subtree380 : Tree :=
  .excess 6 [3,7,8,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree380 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree380 h (by decide +kernel)

private def subtree381 : Tree :=
  .fork 9 [0,7] [.skip,.excess 1 [2,3,9],.fork 7 [6,9] [.excess 0 [4,9,7],.cycle 7 [6,3,1],.fork 8 [6] [.cycle 8 [6,3,1,2,7,9,0],.cycle 8 [6,3,1],.cycle 8 [6,3,4,0,9,7,2],.cycle 8 [6,7,2,9,0,4,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [6,7,2,1,3,4,5],.skip,.cycle 8 [6,3,4,0,9,2,7],.skip,.cycle 8 [6,7,9]],.excess 3 [1,4,6,7],.cycle 7 [6,3,1,2,9,0,4],.fork 5 [4,7] [.cycle 5 [7,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [7,6,3,4,0,9,2],.cycle 5 [7,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,7,6],.skip,.cycle 5 [7,6,8],.cycle 5 [4,0,9]],.skip,.skip,.fork 8 [6,7] [.cycle 8 [7,6,3,1,2,9,0],.cycle 8 [6,3,1],.cycle 8 [7,6,3,4,0,9,2],.cycle 8 [7,6,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [7,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 8 [6,7,9]],.skip],.cycle 9 [0,4,3],.excess 4 [3,0,5,9],.cycle 9 [0,4,5],.excess 6 [3,7,8,9],.skip,.cycle 9 [7,6,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree381 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree381 h (by decide +kernel)

private def subtree382 : Tree :=
  .fork 9 [0,8] [.skip,.excess 1 [2,3,9],.fork 8 [6,9] [.excess 0 [4,9,8],.cycle 8 [6,3,1],.fork 7 [6] [.cycle 7 [6,3,1,2,8,9,0],.cycle 7 [6,3,1],.cycle 7 [6,3,4,0,9,8,2],.cycle 7 [6,8,2,9,0,4,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [6,8,2,1,3,4,5],.skip,.skip,.cycle 7 [6,3,4,0,9,2,8],.cycle 7 [6,8,9]],.excess 3 [1,4,6,8],.cycle 8 [6,3,1,2,9,0,4],.fork 5 [4,8] [.cycle 5 [8,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [8,6,3,4,0,9,2],.cycle 5 [8,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,8,6],.cycle 5 [8,6,7],.skip,.cycle 5 [4,0,9]],.skip,.fork 7 [6,8] [.cycle 7 [8,6,3,1,2,9,0],.cycle 7 [6,3,1],.cycle 7 [8,6,3,4,0,9,2],.cycle 7 [8,6,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [8,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 7 [6,8,9]],.skip,.skip],.cycle 9 [0,4,3],.excess 4 [3,0,5,9],.cycle 9 [0,4,5],.excess 6 [3,7,8,9],.cycle 9 [8,6,7],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree382 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree382 h (by decide +kernel)

private theorem certifyFork82 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0] 0) admissible).elim
  · exact certifySubtree369 b extension
  · exact certifyFork81 b extension
  · exact certifySubtree377 b extension
  · exact certifySubtree378 b extension
  · exact certifySubtree379 b extension
  · exact certifySubtree380 b extension
  · exact certifySubtree381 b extension
  · exact certifySubtree382 b extension
  · exact ((by decide : ¬ possible 9 10 [0] 9) admissible).elim

private theorem certifyFork83 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [4] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [4] 1) admissible).elim
  · exact certifySubtree357 b extension
  · exact certifySubtree358 b extension
  · exact ((by decide : ¬ possible 0 9 [4] 4) admissible).elim
  · exact certifyFork80 b extension
  · exact certifySubtree366 b extension
  · exact certifySubtree367 b extension
  · exact certifySubtree368 b extension
  · exact certifyFork82 b extension

private theorem certifyFork84 (b : Bounds G x y) (h : Fits G x y 8 [(6,7),(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [3,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree352 b extension
  · exact certifySubtree353 b extension
  · exact certifySubtree354 b extension
  · exact ((by decide : ¬ possible 6 8 [3,7] 3) admissible).elim
  · exact certifySubtree355 b extension
  · exact certifySubtree356 b extension
  · exact ((by decide : ¬ possible 6 8 [3,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 8 [3,7] 7) admissible).elim
  · exact certifyFork83 b extension
  · exact ((by decide : ¬ possible 6 8 [3,7] 9) admissible).elim

private theorem certifyFork85 (b : Bounds G x y) (h : Fits G x y 7 [(3,6),(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree347 b extension
  · exact certifySubtree348 b extension
  · exact certifySubtree349 b extension
  · exact ((by decide : ¬ possible 6 7 [3] 3) admissible).elim
  · exact certifySubtree350 b extension
  · exact certifySubtree351 b extension
  · exact ((by decide : ¬ possible 6 7 [3] 6) admissible).elim
  · exact certifyFork84 b extension
  · exact ((by decide : ¬ possible 6 7 [3] 8) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [3] 9) admissible).elim

private theorem certifyFork86 (b : Bounds G x y) (h : Fits G x y 6 [(4,5),(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 3) (l := [1,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork71 b extension
  · exact ((by decide : ¬ possible 3 6 [1,4] 1) admissible).elim
  · exact certifyFork75 b extension
  · exact ((by decide : ¬ possible 3 6 [1,4] 3) admissible).elim
  · exact ((by decide : ¬ possible 3 6 [1,4] 4) admissible).elim
  · exact certifyFork79 b extension
  · exact certifyFork85 b extension
  · exact ((by decide : ¬ possible 3 6 [1,4] 7) admissible).elim
  · exact ((by decide : ¬ possible 3 6 [1,4] 8) admissible).elim
  · exact ((by decide : ¬ possible 3 6 [1,4] 9) admissible).elim

private theorem certifyFork87 (b : Bounds G x y) (h : Fits G x y 5 [(4,0),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [3,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 4 5 [3,0] 0) admissible).elim
  · exact certifySubtree283 b extension
  · exact certifySubtree284 b extension
  · exact ((by decide : ¬ possible 4 5 [3,0] 3) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3,0] 4) admissible).elim
  · exact certifyFork86 b extension
  · exact ((by decide : ¬ possible 4 5 [3,0] 6) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3,0] 7) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3,0] 9) admissible).elim

private def subtree383 : Tree :=
  .excess 1 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree383 (b : Bounds G x y) (h : Fits G x y 5 [(4,1),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 14 subtree383 h (by decide +kernel)

private def subtree384 : Tree :=
  .cycle 4 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree384 (b : Bounds G x y) (h : Fits G x y 5 [(4,2),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 14 subtree384 h (by decide +kernel)

private def subtree385 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree385 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree385 h (by decide +kernel)

private def subtree386 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree386 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree386 h (by decide +kernel)

private def subtree387 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree387 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree387 h (by decide +kernel)

private def subtree388 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree388 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree388 h (by decide +kernel)

private def subtree389 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree389 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree389 h (by decide +kernel)

private def subtree390 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree390 (b : Bounds G x y) (h : Fits G x y 7 [(2,0),(5,6),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree390 h (by decide +kernel)

private def subtree391 : Tree :=
  .cycle 2 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree391 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(5,6),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree391 h (by decide +kernel)

private def subtree392 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree392 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(5,6),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree392 h (by decide +kernel)

private def subtree393 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.skip,.cycle 6 [5,4,3],.cycle 6 [2,5,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree393 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(5,6),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree393 h (by decide +kernel)

private def subtree394 : Tree :=
  .fork 7 [2] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,2,6,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 7 [2,8] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,2,6,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,5,7,6],.cycle 6 [5,4,3],.excess 4 [3,5,0,6],.skip,.skip,.cycle 6 [5,4,0,3,1,2,7],.cycle 6 [5,4,3,1,2,7,8],.cycle 6 [5,4,3,1,2,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree394 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(5,6),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree394 h (by decide +kernel)

private theorem certifyFork88 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree390 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 2) admissible).elim
  · exact certifySubtree391 b extension
  · exact certifySubtree392 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 5) admissible).elim
  · exact certifySubtree393 b extension
  · exact certifySubtree394 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 9) admissible).elim

private theorem certifyFork89 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree387 b extension
  · exact certifySubtree388 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 2) admissible).elim
  · exact certifySubtree389 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 5) admissible).elim
  · exact certifyFork88 b extension
  · exact ((by decide : ¬ possible 5 6 [4,2] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,2] 9) admissible).elim

private def subtree395 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree395 (b : Bounds G x y) (h : Fits G x y 6 [(5,3),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree395 h (by decide +kernel)

private def subtree396 : Tree :=
  .cycle 5 [4,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree396 (b : Bounds G x y) (h : Fits G x y 7 [(5,0),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree396 h (by decide +kernel)

private def subtree397 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree397 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree397 h (by decide +kernel)

private def subtree398 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree398 (b : Bounds G x y) (h : Fits G x y 7 [(2,0),(5,2),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree398 h (by decide +kernel)

private def subtree399 : Tree :=
  .cycle 2 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree399 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(5,2),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree399 h (by decide +kernel)

private def subtree400 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree400 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(5,2),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree400 h (by decide +kernel)

private def subtree401 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.skip,.cycle 6 [5,4,3],.cycle 6 [2,5,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,2,1,3,4,0],.cycle 7 [6,2,1],.cycle 7 [6,5,4,0,3,1,2],.excess 3 [1,4,0,7],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,0,4,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,2,1,3,0],.cycle 9 [7,6,5,4,0,3,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,5,4,0,3],.cycle 9 [7,6,5,2,1,3,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree401 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(5,2),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree401 h (by decide +kernel)

private def subtree402 : Tree :=
  .fork 7 [2] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,6,2,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 7 [2,8] [.excess 0 [4,3,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,5,4],.excess 5 [4,6,2,7],.cycle 7 [2,1,3,0,4,5,6],.skip,.skip,.fork 6 [5] [.cycle 6 [5,4,0],.cycle 6 [5,2,1],.excess 2 [1,5,7,6],.cycle 6 [5,4,3],.excess 4 [3,5,0,6],.skip,.skip,.cycle 6 [5,4,0,3,1,2,7],.cycle 6 [5,4,3,1,2,7,8],.cycle 6 [5,4,3,1,2,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree402 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(5,2),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree402 h (by decide +kernel)

private theorem certifyFork90 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree398 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 2) admissible).elim
  · exact certifySubtree399 b extension
  · exact certifySubtree400 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 5) admissible).elim
  · exact certifySubtree401 b extension
  · exact certifySubtree402 b extension
  · exact ((by decide : ¬ possible 2 7 [1,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,5] 9) admissible).elim

private def subtree403 : Tree :=
  .cycle 5 [4,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree403 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree403 h (by decide +kernel)

private def subtree404 : Tree :=
  .cycle 7 [5,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree404 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree404 h (by decide +kernel)

private def subtree405 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree405 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree405 h (by decide +kernel)

private def subtree406 : Tree :=
  .fork 7 [5,2] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.skip,.cycle 7 [5,4,3],.excess 4 [3,5,0,7],.skip,.cycle 7 [2,1,3,0,4,5,6],.skip,.fork 2 [1,7] [.cycle 2 [1,3,0],.skip,.skip,.excess 3 [1,4,0,2],.cycle 2 [1,3,4],.excess 5 [4,6,7,2],.cycle 2 [7,5,6],.skip,.cycle 2 [1,3,0,4,5,7,8],.fork 9 [2] [.excess 0 [4,3,9],.cycle 9 [2,7,5,4,0,3,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,0,9],.cycle 9 [2,7,5],.cycle 9 [2,1,3,0,4,5,6],.cycle 9 [2,1,3,0,4,5,7],.cycle 9 [2,1,3,4,5,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree406 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree406 h (by decide +kernel)

private def subtree407 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree407 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree407 h (by decide +kernel)

private def subtree408 : Tree :=
  .excess 4 [3,5,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree408 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree408 h (by decide +kernel)

private def subtree409 : Tree :=
  .fork 7 [5,6] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.cycle 7 [6,5,4,0,3,1,2],.cycle 7 [5,4,3],.cycle 7 [6,5,4],.skip,.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,4,0],.excess 1 [2,3,6],.cycle 6 [7,5,4,0,3,1,2],.cycle 6 [5,4,3],.cycle 6 [7,5,4],.skip,.skip,.skip,.cycle 6 [5,7,8],.fork 9 [6] [.excess 0 [4,3,9],.cycle 9 [6,7,5,4,0,3,1],.cycle 9 [6,5,4,0,3,1,2],.excess 3 [1,4,0,9],.cycle 9 [6,5,4],.cycle 9 [6,7,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree409 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree409 h (by decide +kernel)

private def subtree410 : Tree :=
  .fork 8 [7] [.excess 0 [4,3,8],.excess 1 [2,3,8],.cycle 8 [7,5,4,0,3,1,2],.excess 3 [1,4,0,8],.cycle 8 [7,5,4],.excess 5 [4,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [4,3,8],.excess 1 [2,3,8],.cycle 8 [7,5,4,0,3,1,2],.excess 3 [1,4,0,8],.cycle 8 [7,5,4],.excess 5 [4,6,7,8],.cycle 8 [7,5,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree410 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree410 h (by decide +kernel)

private theorem certifyFork91 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree404 b extension
  · exact certifySubtree405 b extension
  · exact certifySubtree406 b extension
  · exact certifySubtree407 b extension
  · exact certifySubtree408 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifySubtree409 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifySubtree410 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork92 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree396 b extension
  · exact certifySubtree397 b extension
  · exact certifyFork90 b extension
  · exact certifySubtree403 b extension
  · exact ((by decide : ¬ possible 5 7 [4,6] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 5) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 6) admissible).elim
  · exact certifyFork91 b extension
  · exact ((by decide : ¬ possible 5 7 [4,6] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,6] 9) admissible).elim

private theorem certifyFork93 (b : Bounds G x y) (h : Fits G x y 6 [(3,0),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree385 b extension
  · exact certifySubtree386 b extension
  · exact certifyFork89 b extension
  · exact certifySubtree395 b extension
  · exact ((by decide : ¬ possible 5 6 [4] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 5) admissible).elim
  · exact certifyFork92 b extension
  · exact ((by decide : ¬ possible 5 6 [4] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4] 9) admissible).elim

private def subtree411 : Tree :=
  .cycle 2 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree411 (b : Bounds G x y) (h : Fits G x y 6 [(2,0),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree411 h (by decide +kernel)

private def subtree412 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree412 (b : Bounds G x y) (h : Fits G x y 6 [(2,4),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree412 h (by decide +kernel)

private def subtree413 : Tree :=
  .cycle 2 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree413 (b : Bounds G x y) (h : Fits G x y 6 [(2,5),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree413 h (by decide +kernel)

private def subtree414 : Tree :=
  .cycle 0 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree414 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree414 h (by decide +kernel)

private def subtree415 : Tree :=
  .excess 3 [1,4,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree415 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree415 h (by decide +kernel)

private def subtree416 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree416 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(0,5),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree416 h (by decide +kernel)

private def subtree417 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree417 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(0,5),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree417 h (by decide +kernel)

private def subtree418 : Tree :=
  .cycle 5 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree418 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(0,5),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree418 h (by decide +kernel)

private def subtree419 : Tree :=
  .fork 6 [2,5] [.cycle 6 [5,4,0],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,2,1,3,4,5,0],.cycle 7 [6,2,1],.cycle 7 [6,5,0,4,3,1,2],.cycle 7 [6,2,3],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,4,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,2,1,3,4,5,0],.cycle 7 [6,2,1],.cycle 7 [6,5,0,4,3,1,2],.cycle 7 [6,2,3],.cycle 7 [6,5,4],.cycle 7 [6,2,1,3,4,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,2,1,3,4,0],.cycle 9 [7,6,5,4,3,2,1],.cycle 9 [7,6,2],.excess 3 [1,4,2,9],.excess 4 [3,5,0,9],.cycle 9 [7,6,2,1,3,4,5],.excess 6 [2,5,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,2,1,3,4,0],.cycle 9 [7,6,5,4,3,2,1],.cycle 9 [7,6,2],.cycle 9 [8,7,6,5,0,4,3],.cycle 9 [8,7,6,2,1,3,4],.cycle 9 [7,6,2,1,3,4,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree419 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(0,5),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree419 h (by decide +kernel)

private def subtree420 : Tree :=
  .fork 7 [5] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.excess 2 [1,3,6,7],.cycle 7 [5,4,3],.cycle 7 [5,0,4],.skip,.cycle 7 [5,0,4,3,1,2,6],.skip,.fork 7 [5,8] [.cycle 7 [5,4,0],.excess 1 [2,3,7],.excess 2 [1,3,6,7],.cycle 7 [5,4,3],.cycle 7 [5,0,4],.skip,.cycle 7 [5,0,4,3,1,2,6],.skip,.skip,.fork 6 [2] [.excess 0 [4,5,6],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.excess 5 [4,0,7,6],.skip,.cycle 6 [2,1,3,4,0,5,7],.cycle 6 [2,1,3,4,5,7,8],.cycle 6 [2,1,3,4,5,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree420 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(0,5),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree420 h (by decide +kernel)

private theorem certifyFork94 (b : Bounds G x y) (h : Fits G x y 7 [(0,5),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 7 [4,0] 0) admissible).elim
  · exact certifySubtree416 b extension
  · exact certifySubtree417 b extension
  · exact certifySubtree418 b extension
  · exact ((by decide : ¬ possible 5 7 [4,0] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,0] 5) admissible).elim
  · exact certifySubtree419 b extension
  · exact certifySubtree420 b extension
  · exact ((by decide : ¬ possible 5 7 [4,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,0] 9) admissible).elim

private def subtree421 : Tree :=
  .fork 6 [2,0] [.skip,.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.cycle 6 [0,4,5],.skip,.fork 7 [6] [.excess 0 [4,6,7],.cycle 7 [6,2,1],.excess 2 [1,3,6,7],.cycle 7 [6,2,3],.cycle 7 [6,0,4],.fork 7 [6,5] [.cycle 7 [5,4,3,1,2,6,0],.cycle 7 [6,2,1],.excess 2 [1,3,6,7],.cycle 7 [6,2,3],.cycle 7 [6,0,4],.skip,.skip,.skip,.fork 5 [4,7] [.cycle 5 [7,6,2,1,3,4,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.excess 3 [1,4,2,5],.skip,.skip,.cycle 5 [4,0,6],.skip,.cycle 5 [4,3,1,2,6,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,6,0],.cycle 9 [5,4,0,6,2,3,1],.cycle 9 [5,7,6,0,4,3,2],.cycle 9 [5,4,3],.cycle 9 [5,7,6,2,1,3,4],.skip,.cycle 9 [5,7,6],.cycle 9 [5,4,3,1,2,6,7],.cycle 9 [5,4,3,2,6,7,8],.skip]]],.skip,.skip,.fork 8 [7] [.cycle 8 [7,6,2,1,3,4,0],.cycle 8 [7,6,0,4,3,2,1],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.excess 4 [3,5,0,8],.cycle 8 [7,6,2,1,3,4,5],.excess 6 [2,0,7,8],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,2,1,3,4,0],.cycle 8 [7,6,0,4,3,2,1],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.excess 4 [3,5,0,8],.cycle 8 [7,6,2,1,3,4,5],.excess 6 [2,0,7,8],.skip,.skip,.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree421 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree421 h (by decide +kernel)

private def subtree422 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree422 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree422 h (by decide +kernel)

private def subtree423 : Tree :=
  .excess 2 [1,3,6,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree423 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree423 h (by decide +kernel)

private def subtree424 : Tree :=
  .cycle 7 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree424 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree424 h (by decide +kernel)

private def subtree425 : Tree :=
  .excess 4 [3,5,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree425 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree425 h (by decide +kernel)

private def subtree426 : Tree :=
  .cycle 7 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree426 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree426 h (by decide +kernel)

private def subtree427 : Tree :=
  .fork 7 [0,6] [.skip,.cycle 7 [6,2,1],.excess 2 [1,3,6,7],.cycle 7 [0,4,3],.excess 4 [3,5,0,7],.cycle 7 [0,4,5],.skip,.skip,.fork 8 [7] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree427 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree427 h (by decide +kernel)

private def subtree428 : Tree :=
  .fork 7 [0,8] [.skip,.excess 1 [2,3,7],.excess 2 [1,3,6,7],.cycle 7 [0,4,3],.excess 4 [3,5,0,7],.cycle 7 [0,4,5],.fork 8 [7] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,2,1,3,4,0],.excess 1 [2,3,8],.cycle 8 [7,6,2],.excess 3 [1,4,2,8],.cycle 8 [7,0,4],.cycle 8 [7,6,2,1,3,4,5],.cycle 8 [7,0,4,3,1,2,6],.skip,.skip,.skip]],.skip,.skip,.fork 6 [2] [.excess 0 [4,7,6],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.fork 6 [2,5] [.cycle 6 [5,4,0],.cycle 6 [2,3,1],.skip,.cycle 6 [2,1,3],.cycle 6 [2,3,4],.skip,.skip,.excess 7 [0,8,9,6],.cycle 6 [2,1,3,4,0,7,8],.cycle 6 [2,1,3,4,0,7,9]],.skip,.excess 7 [0,8,9,6],.cycle 6 [2,1,3,4,0,7,8],.cycle 6 [2,1,3,4,0,7,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree428 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree428 h (by decide +kernel)

private theorem certifyFork95 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree422 b extension
  · exact certifySubtree423 b extension
  · exact certifySubtree424 b extension
  · exact certifySubtree425 b extension
  · exact certifySubtree426 b extension
  · exact certifySubtree427 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree428 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork96 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [4] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 1) admissible).elim
  · exact certifySubtree414 b extension
  · exact certifySubtree415 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 4) admissible).elim
  · exact certifyFork94 b extension
  · exact certifySubtree421 b extension
  · exact certifyFork95 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 9) admissible).elim

private theorem certifyFork97 (b : Bounds G x y) (h : Fits G x y 6 [(3,2),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree411 b extension
  · exact ((by decide : ¬ possible 2 6 [1,3] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 2) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 3) admissible).elim
  · exact certifySubtree412 b extension
  · exact certifySubtree413 b extension
  · exact certifyFork96 b extension
  · exact ((by decide : ¬ possible 2 6 [1,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 6 [1,3] 9) admissible).elim

private def subtree429 : Tree :=
  .cycle 5 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree429 (b : Bounds G x y) (h : Fits G x y 6 [(5,0),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree429 h (by decide +kernel)

private def subtree430 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree430 (b : Bounds G x y) (h : Fits G x y 6 [(5,1),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree430 h (by decide +kernel)

private def subtree431 : Tree :=
  .cycle 5 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree431 (b : Bounds G x y) (h : Fits G x y 6 [(5,2),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree431 h (by decide +kernel)

private def subtree432 : Tree :=
  .cycle 2 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree432 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(0,2),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree432 h (by decide +kernel)

private def subtree433 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree433 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(0,2),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree433 h (by decide +kernel)

private def subtree434 : Tree :=
  .cycle 2 [1,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree434 (b : Bounds G x y) (h : Fits G x y 7 [(2,5),(0,2),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree434 h (by decide +kernel)

private def subtree435 : Tree :=
  .fork 6 [5,2] [.cycle 6 [5,4,0],.cycle 6 [5,3,1],.skip,.cycle 6 [5,4,3],.cycle 6 [5,3,4],.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,5,3,4,0,2,1],.excess 2 [1,0,6,7],.cycle 7 [6,5,4,0,2,1,3],.cycle 7 [6,5,4],.excess 5 [4,3,6,7],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,5,3,4,0,2,1],.excess 2 [1,0,6,7],.cycle 7 [6,5,4,0,2,1,3],.cycle 7 [6,5,4],.excess 5 [4,3,6,7],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,5,3,1,2,0],.cycle 9 [7,6,5,4,0,2,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,0,4,5,3],.cycle 9 [7,6,2,1,3,5,4],.cycle 9 [7,6,5],.excess 6 [5,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,5,3,1,2,0],.cycle 9 [7,6,5,4,0,2,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,2,0,4,5,3],.cycle 9 [7,6,2,1,3,5,4],.cycle 9 [7,6,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree435 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(0,2),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree435 h (by decide +kernel)

private def subtree436 : Tree :=
  .fork 7 [2] [.excess 0 [4,2,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.cycle 7 [2,0,4],.excess 5 [4,3,6,7],.fork 7 [2,6] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,5,3,4,0,2,1],.skip,.cycle 7 [2,1,3],.cycle 7 [2,0,4],.excess 5 [4,3,6,7],.skip,.skip,.fork 6 [5,7] [.cycle 6 [5,4,0],.cycle 6 [5,3,1],.excess 2 [1,0,7,6],.cycle 6 [5,4,3],.cycle 6 [5,3,4],.skip,.skip,.skip,.cycle 6 [5,4,3,1,2,7,8],.fork 9 [6] [.cycle 9 [6,5,4,3,1,2,0],.cycle 9 [6,5,3,4,0,2,1],.cycle 9 [6,7,2],.cycle 9 [6,5,4,0,2,1,3],.cycle 9 [6,5,4],.cycle 9 [6,7,2,1,3,4,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,5,4,0,2,7,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,5,8],.excess 4 [3,5,0,8],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,5,8],.excess 4 [3,5,0,8],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree436 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(0,2),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree436 h (by decide +kernel)

private theorem certifyFork98 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 2 7 [1,0] 0) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 2) admissible).elim
  · exact certifySubtree432 b extension
  · exact certifySubtree433 b extension
  · exact certifySubtree434 b extension
  · exact certifySubtree435 b extension
  · exact certifySubtree436 b extension
  · exact ((by decide : ¬ possible 2 7 [1,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 9) admissible).elim

private def subtree437 : Tree :=
  .cycle 0 [4,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree437 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree437 h (by decide +kernel)

private def subtree438 : Tree :=
  .cycle 0 [4,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree438 (b : Bounds G x y) (h : Fits G x y 7 [(0,5),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree438 h (by decide +kernel)

private def subtree439 : Tree :=
  .cycle 0 [4,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree439 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree439 h (by decide +kernel)

private def subtree440 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree440 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree440 h (by decide +kernel)

private def subtree441 : Tree :=
  .fork 7 [0,2] [.skip,.excess 1 [2,3,7],.skip,.cycle 7 [0,4,3],.excess 4 [3,5,0,7],.cycle 7 [0,4,5],.fork 6 [5,7] [.cycle 6 [5,4,3,1,2,7,0],.cycle 6 [5,3,1],.cycle 6 [7,0,4,5,3,1,2],.cycle 6 [5,4,3],.cycle 6 [5,3,1,2,7,0,4],.skip,.skip,.skip,.fork 2 [1,7] [.cycle 2 [1,3,4,5,6,7,0],.skip,.skip,.excess 3 [1,4,5,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,0,7,6,5],.cycle 2 [1,3,5,4,0,7,6],.skip,.cycle 2 [1,3,4,0,7,6,8],.fork 9 [2] [.cycle 9 [2,1,3,5,6,7,0],.cycle 9 [2,7,0,4,5,3,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,0,9],.excess 5 [4,3,6,9],.cycle 9 [2,1,3,4,0,7,6],.cycle 9 [2,1,3,4,5,6,7],.cycle 9 [2,1,3,4,5,6,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,5,4,0],.cycle 8 [7,2,1],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.cycle 8 [7,2,1,3,4,5,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree441 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree441 h (by decide +kernel)

private def subtree442 : Tree :=
  .cycle 7 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree442 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree442 h (by decide +kernel)

private def subtree443 : Tree :=
  .excess 4 [3,5,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree443 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree443 h (by decide +kernel)

private def subtree444 : Tree :=
  .cycle 7 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree444 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree444 h (by decide +kernel)

private def subtree445 : Tree :=
  .fork 6 [5,7] [.cycle 6 [5,4,0],.cycle 6 [5,3,1],.cycle 6 [7,0,4,5,3,1,2],.cycle 6 [5,4,3],.cycle 6 [5,3,4],.skip,.skip,.skip,.fork 8 [6] [.cycle 8 [6,7,0],.cycle 8 [6,7,0,4,5,3,1],.cycle 8 [6,7,0,4,3,1,2],.cycle 8 [6,5,3],.cycle 8 [6,5,4],.excess 5 [4,3,6,8],.skip,.fork 8 [6,7] [.cycle 8 [6,7,0],.cycle 8 [6,7,0,4,5,3,1],.cycle 8 [6,7,0,4,3,1,2],.cycle 8 [6,5,3],.cycle 8 [6,5,4],.cycle 8 [7,6,5],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,6,7,0,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,6,7,0,4,5,3],.excess 4 [3,5,0,9],.cycle 9 [8,6,5],.cycle 9 [8,7,0,4,3,5,6],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip]],.skip,.fork 9 [8] [.excess 0 [4,7,9],.cycle 9 [8,6,7,0,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,6,7,0,4,5,3],.excess 4 [3,5,0,9],.cycle 9 [8,6,5],.excess 6 [5,7,8,9],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree445 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree445 h (by decide +kernel)

private def subtree446 : Tree :=
  .fork 8 [7] [.excess 0 [4,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.fork 8 [7,6] [.excess 0 [4,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,4,5,3,1,2],.cycle 8 [6,5,3],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,4,5,3,1],.cycle 9 [8,7,0,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,5,0,9],.cycle 9 [8,6,5],.cycle 9 [8,7,0,4,3,5,6],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip]],.skip,.skip,.fork 8 [7,9] [.excess 0 [4,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,4,5,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [7,0,4],.excess 5 [4,3,6,8],.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,4,5,3,1],.cycle 9 [8,7,0,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,5,0,9],.cycle 9 [8,6,5],.cycle 9 [8,7,0,4,3,5,6],.cycle 9 [8,6,5,3,4,0,7],.skip,.skip],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree446 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree446 h (by decide +kernel)

private theorem certifyFork99 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree440 b extension
  · exact certifySubtree441 b extension
  · exact certifySubtree442 b extension
  · exact certifySubtree443 b extension
  · exact certifySubtree444 b extension
  · exact certifySubtree445 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree446 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork100 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [4] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 1) admissible).elim
  · exact certifyFork98 b extension
  · exact certifySubtree437 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 4) admissible).elim
  · exact certifySubtree438 b extension
  · exact certifySubtree439 b extension
  · exact certifyFork99 b extension
  · exact ((by decide : ¬ possible 0 7 [4] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [4] 9) admissible).elim

private theorem certifyFork101 (b : Bounds G x y) (h : Fits G x y 6 [(3,5),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree429 b extension
  · exact certifySubtree430 b extension
  · exact certifySubtree431 b extension
  · exact ((by decide : ¬ possible 5 6 [4,3] 3) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 5) admissible).elim
  · exact certifyFork100 b extension
  · exact ((by decide : ¬ possible 5 6 [4,3] 7) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 6 [4,3] 9) admissible).elim

private def subtree447 : Tree :=
  .cycle 6 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree447 (b : Bounds G x y) (h : Fits G x y 7 [(6,0),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree447 h (by decide +kernel)

private def subtree448 : Tree :=
  .excess 1 [2,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree448 (b : Bounds G x y) (h : Fits G x y 7 [(6,1),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree448 h (by decide +kernel)

private def subtree449 : Tree :=
  .cycle 6 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree449 (b : Bounds G x y) (h : Fits G x y 7 [(6,2),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree449 h (by decide +kernel)

private def subtree450 : Tree :=
  .excess 4 [3,5,0,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree450 (b : Bounds G x y) (h : Fits G x y 7 [(6,4),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree450 h (by decide +kernel)

private def subtree451 : Tree :=
  .cycle 6 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree451 (b : Bounds G x y) (h : Fits G x y 7 [(6,5),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree451 h (by decide +kernel)

private def subtree452 : Tree :=
  .cycle 6 [3,4,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree452 (b : Bounds G x y) (h : Fits G x y 8 [(6,0),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree452 h (by decide +kernel)

private def subtree453 : Tree :=
  .excess 1 [2,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree453 (b : Bounds G x y) (h : Fits G x y 8 [(6,1),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree453 h (by decide +kernel)

private def subtree454 : Tree :=
  .cycle 6 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree454 (b : Bounds G x y) (h : Fits G x y 8 [(6,2),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree454 h (by decide +kernel)

private def subtree455 : Tree :=
  .excess 4 [3,5,0,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree455 (b : Bounds G x y) (h : Fits G x y 8 [(6,4),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree455 h (by decide +kernel)

private def subtree456 : Tree :=
  .cycle 6 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree456 (b : Bounds G x y) (h : Fits G x y 8 [(6,5),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree456 h (by decide +kernel)

private def subtree457 : Tree :=
  .fork 5 [4] [.excess 0 [4,2,5],.cycle 5 [4,3,1],.cycle 5 [4,0,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,2,1,3,6,7],.cycle 5 [4,0,2,1,3,6,8],.fork 5 [4,9] [.excess 0 [4,2,5],.cycle 5 [4,3,1],.cycle 5 [4,0,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,2,1,3,6,7],.cycle 5 [4,0,2,1,3,6,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree457 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree457 h (by decide +kernel)

private def subtree458 : Tree :=
  .excess 3 [1,4,6,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree458 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree458 h (by decide +kernel)

private def subtree459 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree459 (b : Bounds G x y) (h : Fits G x y 9 [(5,1),(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree459 h (by decide +kernel)

private def subtree460 : Tree :=
  .fork 2 [1,5] [.cycle 2 [5,4,0],.skip,.skip,.cycle 2 [5,4,3],.cycle 2 [1,3,4],.skip,.cycle 2 [1,3,6],.fork 7 [6,2] [.cycle 7 [6,3,1,2,5,4,0],.cycle 7 [6,3,1],.skip,.cycle 7 [2,1,3],.cycle 7 [6,3,1,2,5,0,4],.excess 5 [4,0,2,7],.skip,.skip,.cycle 7 [2,5,0,4,3,6,8],.fork 9 [7] [.cycle 9 [7,6,3,1,2,5,0],.cycle 9 [7,6,3,4,5,2,1],.cycle 9 [7,6,3,4,0,5,2],.cycle 9 [7,6,3],.cycle 9 [7,6,3,1,2,5,4],.cycle 9 [7,2,1,3,4,0,5],.cycle 9 [7,2,5,0,4,3,6],.skip,.cycle 9 [7,6,8],.skip]],.fork 8 [6,2] [.cycle 8 [6,3,1,2,5,4,0],.cycle 8 [6,3,1],.skip,.cycle 8 [2,1,3],.cycle 8 [6,3,1,2,5,0,4],.excess 5 [4,0,2,8],.skip,.cycle 8 [2,5,0,4,3,6,7],.skip,.fork 9 [8] [.cycle 9 [8,6,3,1,2,5,0],.cycle 9 [8,6,3,4,5,2,1],.cycle 9 [8,6,3,4,0,5,2],.cycle 9 [8,6,3],.cycle 9 [8,6,3,1,2,5,4],.cycle 9 [8,2,1,3,4,0,5],.cycle 9 [8,2,5,0,4,3,6],.cycle 9 [8,6,7],.skip,.skip]],.fork 9 [2] [.cycle 9 [2,5,0],.excess 1 [2,3,9],.skip,.cycle 9 [2,1,3],.cycle 9 [2,5,4],.excess 5 [4,0,2,9],.excess 6 [3,7,8,9],.cycle 9 [2,5,0,4,3,6,7],.cycle 9 [2,5,0,4,3,6,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree460 (b : Bounds G x y) (h : Fits G x y 9 [(5,2),(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree460 h (by decide +kernel)

private def subtree461 : Tree :=
  .cycle 5 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree461 (b : Bounds G x y) (h : Fits G x y 9 [(5,3),(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree461 h (by decide +kernel)

private def subtree462 : Tree :=
  .cycle 5 [4,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree462 (b : Bounds G x y) (h : Fits G x y 9 [(5,6),(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree462 h (by decide +kernel)

private def subtree463 : Tree :=
  .fork 8 [6] [.excess 0 [4,5,8],.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 8 [6,7] [.cycle 8 [7,5,0],.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.cycle 8 [7,6,3],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,6,3,4,5,0],.cycle 9 [8,6,7,5,4,3,1],.cycle 9 [8,7,5,4,3,1,2],.cycle 9 [8,6,3],.excess 4 [3,5,0,9],.cycle 9 [8,7,6,3,4,0,5],.cycle 9 [8,7,6],.cycle 9 [8,6,3,4,0,5,7],.skip,.skip]],.skip,.fork 8 [6,9] [.excess 0 [4,5,8],.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 9 [8] [.cycle 9 [8,7,6,3,4,5,0],.cycle 9 [8,6,7,5,4,3,1],.cycle 9 [8,7,5,4,3,1,2],.cycle 9 [8,6,3],.excess 4 [3,5,0,9],.cycle 9 [8,7,6,3,4,0,5],.cycle 9 [8,7,6],.cycle 9 [8,6,3,4,0,5,7],.skip,.skip],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree463 (b : Bounds G x y) (h : Fits G x y 9 [(5,7),(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree463 h (by decide +kernel)

private def subtree464 : Tree :=
  .fork 7 [6] [.excess 0 [4,5,7],.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.excess 3 [1,4,6,7],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [8,5,0],.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.cycle 7 [8,6,3],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,8,6,3,4,5,0],.cycle 9 [7,6,8,5,4,3,1],.cycle 9 [7,8,5,4,3,1,2],.cycle 9 [7,6,3],.excess 4 [3,5,0,9],.cycle 9 [7,8,6,3,4,0,5],.cycle 9 [7,8,6],.skip,.cycle 9 [7,6,3,4,0,5,8],.skip]],.fork 7 [6,9] [.excess 0 [4,5,7],.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.excess 3 [1,4,6,7],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 9 [7] [.cycle 9 [7,8,6,3,4,5,0],.cycle 9 [7,6,8,5,4,3,1],.cycle 9 [7,8,5,4,3,1,2],.cycle 9 [7,6,3],.excess 4 [3,5,0,9],.cycle 9 [7,8,6,3,4,0,5],.cycle 9 [7,8,6],.skip,.cycle 9 [7,6,3,4,0,5,8],.skip],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree464 (b : Bounds G x y) (h : Fits G x y 9 [(5,8),(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree464 h (by decide +kernel)

private def subtree465 : Tree :=
  .fork 9 [5] [.cycle 9 [5,4,0],.excess 1 [2,3,9],.fork 2 [1,9] [.cycle 2 [9,5,0],.skip,.skip,.excess 3 [1,4,6,2],.cycle 2 [1,3,4],.excess 5 [4,0,9,2],.cycle 2 [1,3,6],.cycle 2 [9,5,0,4,3,6,7],.cycle 2 [9,5,0,4,3,6,8],.skip],.cycle 9 [5,4,3],.cycle 9 [5,0,4],.skip,.excess 6 [3,7,8,9],.fork 7 [6,9] [.cycle 7 [9,5,0],.cycle 7 [6,3,1],.cycle 7 [9,5,0,4,3,1,2],.excess 3 [1,4,6,7],.cycle 7 [6,3,4],.excess 5 [4,0,9,7],.skip,.skip,.cycle 7 [9,5,0,4,3,6,8],.skip],.fork 8 [6,9] [.cycle 8 [9,5,0],.cycle 8 [6,3,1],.cycle 8 [9,5,0,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [6,3,4],.excess 5 [4,0,9,8],.skip,.cycle 8 [9,5,0,4,3,6,7],.skip,.skip],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree465 (b : Bounds G x y) (h : Fits G x y 10 [(5,9),(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree465 h (by decide +kernel)

private theorem certifyFork102 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 9 [4,0] 0) admissible).elim
  · exact certifySubtree459 b extension
  · exact certifySubtree460 b extension
  · exact certifySubtree461 b extension
  · exact ((by decide : ¬ possible 5 9 [4,0] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 9 [4,0] 5) admissible).elim
  · exact certifySubtree462 b extension
  · exact certifySubtree463 b extension
  · exact certifySubtree464 b extension
  · exact certifySubtree465 b extension

private def subtree466 : Tree :=
  .cycle 0 [4,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree466 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree466 h (by decide +kernel)

private def subtree467 : Tree :=
  .fork 5 [4] [.excess 0 [4,7,5],.cycle 5 [4,3,1],.cycle 5 [4,0,7,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,7],.fork 5 [4,8] [.excess 0 [4,7,5],.cycle 5 [4,3,1],.cycle 5 [4,0,7,6,3,1,2],.cycle 5 [8,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,7],.skip,.fork 7 [6,0] [.skip,.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.cycle 7 [0,4,3],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,8,7,0],.cycle 9 [5,4,0,7,6,3,1],.cycle 9 [5,8,7,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,5,0,9],.skip,.cycle 9 [5,8,6],.cycle 9 [5,8,6,3,4,0,7],.excess 8 [6,5,7,9],.skip],.cycle 7 [0,4,3,6,8,5,9]]],.fork 5 [4,9] [.excess 0 [4,7,5],.cycle 5 [4,3,1],.cycle 5 [4,0,7,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,0,7],.fork 7 [6,0] [.skip,.cycle 7 [6,3,1],.cycle 7 [6,8,5,4,3,1,2],.cycle 7 [0,4,3],.cycle 7 [6,3,4],.cycle 7 [6,8,5],.skip,.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,8,7,0],.cycle 9 [5,4,0,7,6,3,1],.cycle 9 [5,8,7,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,5,0,9],.skip,.cycle 9 [5,8,6],.cycle 9 [5,8,6,3,4,0,7],.excess 8 [6,5,7,9],.skip],.cycle 7 [0,4,3,6,8,5,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree467 (b : Bounds G x y) (h : Fits G x y 9 [(0,7),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree467 h (by decide +kernel)

private def subtree468 : Tree :=
  .fork 5 [4] [.excess 0 [4,8,5],.cycle 5 [4,3,1],.cycle 5 [4,0,8,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.fork 5 [4,7] [.excess 0 [4,8,5],.cycle 5 [4,3,1],.cycle 5 [4,0,8,6,3,1,2],.cycle 5 [7,6,3],.skip,.skip,.cycle 5 [4,3,6],.skip,.cycle 5 [4,0,8],.fork 8 [6,0] [.skip,.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.cycle 8 [0,4,3],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,7,8,0],.cycle 9 [5,4,0,8,6,3,1],.cycle 9 [5,7,8,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,5,0,9],.skip,.cycle 9 [5,7,6],.excess 7 [6,5,8,9],.cycle 9 [5,7,6,3,4,0,8],.skip],.skip,.cycle 8 [0,4,3,6,7,5,9]]],.cycle 5 [4,0,8],.fork 5 [4,9] [.excess 0 [4,8,5],.cycle 5 [4,3,1],.cycle 5 [4,0,8,6,3,1,2],.excess 3 [1,4,6,5],.skip,.skip,.cycle 5 [4,3,6],.fork 8 [6,0] [.skip,.cycle 8 [6,3,1],.cycle 8 [6,7,5,4,3,1,2],.cycle 8 [0,4,3],.cycle 8 [6,3,4],.cycle 8 [6,7,5],.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,7,8,0],.cycle 9 [5,4,0,8,6,3,1],.cycle 9 [5,7,8,6,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,5,0,9],.skip,.cycle 9 [5,7,6],.excess 7 [6,5,8,9],.cycle 9 [5,7,6,3,4,0,8],.skip],.skip,.cycle 8 [0,4,3,6,7,5,9]],.cycle 5 [4,0,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree468 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree468 h (by decide +kernel)

private def subtree469 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree469 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree469 h (by decide +kernel)

private def subtree470 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree470 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree470 h (by decide +kernel)

private def subtree471 : Tree :=
  .cycle 9 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree471 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree471 h (by decide +kernel)

private def subtree472 : Tree :=
  .excess 4 [3,5,0,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree472 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree472 h (by decide +kernel)

private def subtree473 : Tree :=
  .cycle 9 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree473 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree473 h (by decide +kernel)

private def subtree474 : Tree :=
  .excess 6 [3,7,8,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree474 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree474 h (by decide +kernel)

private def subtree475 : Tree :=
  .fork 7 [6,9] [.excess 0 [4,9,7],.cycle 7 [6,3,1],.fork 8 [6] [.cycle 8 [6,3,1,2,7,9,0],.cycle 8 [6,3,1],.cycle 8 [6,3,4,0,9,7,2],.cycle 8 [6,7,2,9,0,4,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [6,7,2,1,3,4,5],.skip,.cycle 8 [6,3,4,0,9,2,7],.skip,.cycle 8 [6,7,9]],.excess 3 [1,4,6,7],.cycle 7 [6,3,1,2,9,0,4],.fork 5 [4,7] [.cycle 5 [7,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [7,6,3,4,0,9,2],.cycle 5 [7,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,7,6],.skip,.cycle 5 [7,6,8],.cycle 5 [4,0,9]],.skip,.skip,.fork 8 [6,7] [.cycle 8 [7,6,3,1,2,9,0],.cycle 8 [6,3,1],.cycle 8 [7,6,3,4,0,9,2],.cycle 8 [7,6,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [7,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 8 [6,7,9]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree475 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree475 h (by decide +kernel)

private def subtree476 : Tree :=
  .fork 8 [6,9] [.excess 0 [4,9,8],.cycle 8 [6,3,1],.fork 7 [6] [.cycle 7 [6,3,1,2,8,9,0],.cycle 7 [6,3,1],.cycle 7 [6,3,4,0,9,8,2],.cycle 7 [6,8,2,9,0,4,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [6,8,2,1,3,4,5],.skip,.skip,.cycle 7 [6,3,4,0,9,2,8],.cycle 7 [6,8,9]],.excess 3 [1,4,6,8],.cycle 8 [6,3,1,2,9,0,4],.fork 5 [4,8] [.cycle 5 [8,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [8,6,3,4,0,9,2],.cycle 5 [8,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,8,6],.cycle 5 [8,6,7],.skip,.cycle 5 [4,0,9]],.skip,.fork 7 [6,8] [.cycle 7 [8,6,3,1,2,9,0],.cycle 7 [6,3,1],.cycle 7 [8,6,3,4,0,9,2],.cycle 7 [8,6,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [8,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 7 [6,8,9]],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree476 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree476 h (by decide +kernel)

private theorem certifyFork103 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0,2] 0) admissible).elim
  · exact certifySubtree470 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 2) admissible).elim
  · exact certifySubtree471 b extension
  · exact certifySubtree472 b extension
  · exact certifySubtree473 b extension
  · exact certifySubtree474 b extension
  · exact certifySubtree475 b extension
  · exact certifySubtree476 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 9) admissible).elim

private def subtree477 : Tree :=
  .cycle 9 [0,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree477 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree477 h (by decide +kernel)

private def subtree478 : Tree :=
  .excess 4 [3,5,0,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree478 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree478 h (by decide +kernel)

private def subtree479 : Tree :=
  .cycle 9 [0,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree479 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree479 h (by decide +kernel)

private def subtree480 : Tree :=
  .excess 6 [3,7,8,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree480 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree480 h (by decide +kernel)

private def subtree481 : Tree :=
  .fork 9 [0,7] [.skip,.excess 1 [2,3,9],.fork 7 [6,9] [.excess 0 [4,9,7],.cycle 7 [6,3,1],.fork 8 [6] [.cycle 8 [6,3,1,2,7,9,0],.cycle 8 [6,3,1],.cycle 8 [6,3,4,0,9,7,2],.cycle 8 [6,7,2,9,0,4,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [6,7,2,1,3,4,5],.skip,.cycle 8 [6,3,4,0,9,2,7],.skip,.cycle 8 [6,7,9]],.excess 3 [1,4,6,7],.cycle 7 [6,3,1,2,9,0,4],.fork 5 [4,7] [.cycle 5 [7,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [7,6,3,4,0,9,2],.cycle 5 [7,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,7,6],.skip,.cycle 5 [7,6,8],.cycle 5 [4,0,9]],.skip,.skip,.fork 8 [6,7] [.cycle 8 [7,6,3,1,2,9,0],.cycle 8 [6,3,1],.cycle 8 [7,6,3,4,0,9,2],.cycle 8 [7,6,3],.cycle 8 [6,3,1,2,9,0,4],.cycle 8 [7,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 8 [6,7,9]],.skip],.cycle 9 [0,4,3],.excess 4 [3,5,0,9],.cycle 9 [0,4,5],.excess 6 [3,7,8,9],.skip,.cycle 9 [7,6,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree481 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree481 h (by decide +kernel)

private def subtree482 : Tree :=
  .fork 9 [0,8] [.skip,.excess 1 [2,3,9],.fork 8 [6,9] [.excess 0 [4,9,8],.cycle 8 [6,3,1],.fork 7 [6] [.cycle 7 [6,3,1,2,8,9,0],.cycle 7 [6,3,1],.cycle 7 [6,3,4,0,9,8,2],.cycle 7 [6,8,2,9,0,4,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [6,8,2,1,3,4,5],.skip,.skip,.cycle 7 [6,3,4,0,9,2,8],.cycle 7 [6,8,9]],.excess 3 [1,4,6,8],.cycle 8 [6,3,1,2,9,0,4],.fork 5 [4,8] [.cycle 5 [8,6,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [8,6,3,4,0,9,2],.cycle 5 [8,6,3],.skip,.skip,.cycle 5 [4,3,1,2,9,8,6],.cycle 5 [8,6,7],.skip,.cycle 5 [4,0,9]],.skip,.fork 7 [6,8] [.cycle 7 [8,6,3,1,2,9,0],.cycle 7 [6,3,1],.cycle 7 [8,6,3,4,0,9,2],.cycle 7 [8,6,3],.cycle 7 [6,3,1,2,9,0,4],.cycle 7 [8,9,2,1,3,4,5],.skip,.skip,.skip,.cycle 7 [6,8,9]],.skip,.skip],.cycle 9 [0,4,3],.excess 4 [3,5,0,9],.cycle 9 [0,4,5],.excess 6 [3,7,8,9],.cycle 9 [8,6,7],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree482 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree482 h (by decide +kernel)

private theorem certifyFork104 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0] 0) admissible).elim
  · exact certifySubtree469 b extension
  · exact certifyFork103 b extension
  · exact certifySubtree477 b extension
  · exact certifySubtree478 b extension
  · exact certifySubtree479 b extension
  · exact certifySubtree480 b extension
  · exact certifySubtree481 b extension
  · exact certifySubtree482 b extension
  · exact ((by decide : ¬ possible 9 10 [0] 9) admissible).elim

private theorem certifyFork105 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [4] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [4] 1) admissible).elim
  · exact certifySubtree457 b extension
  · exact certifySubtree458 b extension
  · exact ((by decide : ¬ possible 0 9 [4] 4) admissible).elim
  · exact certifyFork102 b extension
  · exact certifySubtree466 b extension
  · exact certifySubtree467 b extension
  · exact certifySubtree468 b extension
  · exact certifyFork104 b extension

private theorem certifyFork106 (b : Bounds G x y) (h : Fits G x y 8 [(6,7),(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [3,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree452 b extension
  · exact certifySubtree453 b extension
  · exact certifySubtree454 b extension
  · exact ((by decide : ¬ possible 6 8 [3,7] 3) admissible).elim
  · exact certifySubtree455 b extension
  · exact certifySubtree456 b extension
  · exact ((by decide : ¬ possible 6 8 [3,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 8 [3,7] 7) admissible).elim
  · exact certifyFork105 b extension
  · exact ((by decide : ¬ possible 6 8 [3,7] 9) admissible).elim

private theorem certifyFork107 (b : Bounds G x y) (h : Fits G x y 7 [(3,6),(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree447 b extension
  · exact certifySubtree448 b extension
  · exact certifySubtree449 b extension
  · exact ((by decide : ¬ possible 6 7 [3] 3) admissible).elim
  · exact certifySubtree450 b extension
  · exact certifySubtree451 b extension
  · exact ((by decide : ¬ possible 6 7 [3] 6) admissible).elim
  · exact certifyFork106 b extension
  · exact ((by decide : ¬ possible 6 7 [3] 8) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [3] 9) admissible).elim

private theorem certifyFork108 (b : Bounds G x y) (h : Fits G x y 6 [(4,0),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 3) (l := [1,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork93 b extension
  · exact ((by decide : ¬ possible 3 6 [1,4] 1) admissible).elim
  · exact certifyFork97 b extension
  · exact ((by decide : ¬ possible 3 6 [1,4] 3) admissible).elim
  · exact ((by decide : ¬ possible 3 6 [1,4] 4) admissible).elim
  · exact certifyFork101 b extension
  · exact certifyFork107 b extension
  · exact ((by decide : ¬ possible 3 6 [1,4] 7) admissible).elim
  · exact ((by decide : ¬ possible 3 6 [1,4] 8) admissible).elim
  · exact ((by decide : ¬ possible 3 6 [1,4] 9) admissible).elim

private def subtree483 : Tree :=
  .excess 1 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree483 (b : Bounds G x y) (h : Fits G x y 6 [(4,1),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 13 subtree483 h (by decide +kernel)

private def subtree484 : Tree :=
  .cycle 4 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree484 (b : Bounds G x y) (h : Fits G x y 6 [(4,2),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 13 subtree484 h (by decide +kernel)

private def subtree485 : Tree :=
  .cycle 0 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree485 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree485 h (by decide +kernel)

private def subtree486 : Tree :=
  .excess 4 [3,5,6,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree486 (b : Bounds G x y) (h : Fits G x y 7 [(0,4),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree486 h (by decide +kernel)

private def subtree487 : Tree :=
  .cycle 0 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree487 (b : Bounds G x y) (h : Fits G x y 7 [(0,5),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree487 h (by decide +kernel)

private def subtree488 : Tree :=
  .cycle 0 [3,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree488 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree488 h (by decide +kernel)

private def subtree489 : Tree :=
  .cycle 7 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree489 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree489 h (by decide +kernel)

private def subtree490 : Tree :=
  .cycle 7 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree490 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree490 h (by decide +kernel)

private def subtree491 : Tree :=
  .cycle 7 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree491 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree491 h (by decide +kernel)

private def subtree492 : Tree :=
  .cycle 7 [0,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree492 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree492 h (by decide +kernel)

private def subtree493 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree493 (b : Bounds G x y) (h : Fits G x y 8 [(2,0),(7,5),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree493 h (by decide +kernel)

private def subtree494 : Tree :=
  .cycle 2 [7,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree494 (b : Bounds G x y) (h : Fits G x y 8 [(2,3),(7,5),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree494 h (by decide +kernel)

private def subtree495 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree495 (b : Bounds G x y) (h : Fits G x y 8 [(2,4),(7,5),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree495 h (by decide +kernel)

private def subtree496 : Tree :=
  .fork 6 [4] [.cycle 6 [4,3,1,2,5,7,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.excess 5 [4,7,2,6],.skip,.cycle 6 [4,5,7],.fork 6 [4,8] [.cycle 6 [4,3,1,2,5,7,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.excess 5 [4,7,2,6],.skip,.cycle 6 [4,5,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,4,3,0,7,5,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,5,7],.fork 9 [6,8] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,4,3,0,7,5,2],.cycle 9 [6,4,3],.cycle 9 [8,6,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,5,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree496 (b : Bounds G x y) (h : Fits G x y 8 [(2,5),(7,5),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree496 h (by decide +kernel)

private def subtree497 : Tree :=
  .cycle 2 [1,3,0,7,5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree497 (b : Bounds G x y) (h : Fits G x y 8 [(2,6),(7,5),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree497 h (by decide +kernel)

private def subtree498 : Tree :=
  .fork 5 [4,7] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.excess 2 [1,7,8,5],.cycle 5 [7,0,3],.skip,.skip,.fork 6 [4,5] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.cycle 6 [5,4,3,0,7,2,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,5,4,3,0,7,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,0,7,2,8],.skip]],.skip,.cycle 5 [7,2,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,7,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [0,2,5,9],.cycle 9 [5,4,3,0,7,2,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree498 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(7,5),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree498 h (by decide +kernel)

private theorem certifyFork109 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree493 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 8 [1,7] 2) admissible).elim
  · exact certifySubtree494 b extension
  · exact certifySubtree495 b extension
  · exact certifySubtree496 b extension
  · exact certifySubtree497 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 7) admissible).elim
  · exact certifySubtree498 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 9) admissible).elim

private def subtree499 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree499 (b : Bounds G x y) (h : Fits G x y 8 [(2,0),(7,6),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree499 h (by decide +kernel)

private def subtree500 : Tree :=
  .cycle 2 [7,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree500 (b : Bounds G x y) (h : Fits G x y 8 [(2,3),(7,6),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree500 h (by decide +kernel)

private def subtree501 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree501 (b : Bounds G x y) (h : Fits G x y 8 [(2,4),(7,6),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree501 h (by decide +kernel)

private def subtree502 : Tree :=
  .cycle 2 [1,3,0,7,6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree502 (b : Bounds G x y) (h : Fits G x y 8 [(2,5),(7,6),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree502 h (by decide +kernel)

private def subtree503 : Tree :=
  .fork 5 [4] [.cycle 5 [4,3,1,2,6,7,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.excess 6 [4,7,2,5],.cycle 5 [4,6,7],.fork 5 [4,8] [.cycle 5 [4,3,1,2,6,7,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.excess 6 [4,7,2,5],.cycle 5 [4,6,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,4,3,0,7,6,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,6,7],.fork 9 [5,8] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,4,3,0,7,6,2],.cycle 9 [5,4,3],.cycle 9 [8,5,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,6,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree503 (b : Bounds G x y) (h : Fits G x y 8 [(2,6),(7,6),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree503 h (by decide +kernel)

private def subtree504 : Tree :=
  .fork 6 [4,7] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.excess 2 [1,7,8,6],.cycle 6 [7,0,3],.skip,.fork 5 [4,6] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.cycle 5 [6,4,3,0,7,2,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,6,4,3,0,7,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,0,7,2,8],.skip]],.skip,.skip,.cycle 6 [7,2,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,7,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [0,2,6,9],.cycle 9 [6,4,3,0,7,2,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree504 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(7,6),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree504 h (by decide +kernel)

private theorem certifyFork110 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree499 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 8 [1,7] 2) admissible).elim
  · exact certifySubtree500 b extension
  · exact certifySubtree501 b extension
  · exact certifySubtree502 b extension
  · exact certifySubtree503 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 7) admissible).elim
  · exact certifySubtree504 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 9) admissible).elim

private def subtree505 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree505 (b : Bounds G x y) (h : Fits G x y 9 [(2,0),(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree505 h (by decide +kernel)

private def subtree506 : Tree :=
  .cycle 2 [7,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree506 (b : Bounds G x y) (h : Fits G x y 9 [(2,3),(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree506 h (by decide +kernel)

private def subtree507 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree507 (b : Bounds G x y) (h : Fits G x y 9 [(2,4),(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree507 h (by decide +kernel)

private def subtree508 : Tree :=
  .fork 5 [4,2] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.skip,.cycle 5 [2,1,3],.skip,.skip,.fork 6 [4,5] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,2,1,3,0,7],.cycle 6 [5,4,3,1,2,7,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,5,4,3,0,7,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,0,7,2,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip]],.excess 7 [0,2,8,5],.cycle 5 [2,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.excess 2 [1,7,5,9],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.cycle 9 [5,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree508 (b : Bounds G x y) (h : Fits G x y 9 [(2,5),(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree508 h (by decide +kernel)

private def subtree509 : Tree :=
  .fork 6 [4,2] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.skip,.cycle 6 [2,1,3],.skip,.fork 5 [4,6] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,2,1,3,0,7],.cycle 5 [6,4,3,1,2,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,6,4,3,0,7,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,0,7,2,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip]],.skip,.excess 7 [0,2,8,6],.cycle 6 [2,7,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.excess 2 [1,7,6,9],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.cycle 9 [6,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree509 (b : Bounds G x y) (h : Fits G x y 9 [(2,6),(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree509 h (by decide +kernel)

private def subtree510 : Tree :=
  .fork 8 [7,2] [.cycle 8 [2,7,0],.cycle 8 [7,2,1],.skip,.cycle 8 [7,0,3],.excess 4 [3,5,6,8],.fork 5 [4,8] [.cycle 5 [4,3,1,2,8,7,0],.cycle 5 [4,3,1],.cycle 5 [8,7,2],.excess 3 [1,4,0,5],.skip,.skip,.cycle 5 [8,7,2,1,3,4,6],.cycle 5 [8,2,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,4,3,0,7,8,2],.cycle 9 [5,4,3],.cycle 9 [5,8,7,2,1,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,4,3,1,2,8,7],.cycle 9 [5,4,3,1,2,7,8],.skip]],.fork 6 [4,8] [.cycle 6 [4,3,1,2,8,7,0],.cycle 6 [4,3,1],.cycle 6 [8,7,2],.excess 3 [1,4,0,6],.skip,.cycle 6 [8,7,2,1,3,4,5],.skip,.cycle 6 [8,2,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,4,3,0,7,8,2],.cycle 9 [6,4,3],.cycle 9 [6,8,7,2,1,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,4,3,1,2,8,7],.cycle 9 [6,4,3,1,2,7,8],.skip]],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,0,9],.excess 4 [3,5,6,9],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,2,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree510 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree510 h (by decide +kernel)

private def subtree511 : Tree :=
  .fork 9 [2] [.cycle 9 [2,7,0],.excess 1 [2,3,9],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.fork 9 [2,5] [.cycle 9 [2,7,0],.cycle 9 [5,4,3,0,7,2,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [0,2,8,9],.cycle 9 [2,7,8],.skip],.fork 9 [2,6] [.cycle 9 [2,7,0],.cycle 9 [6,4,3,0,7,2,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [0,2,8,9],.cycle 9 [2,7,8],.skip],.excess 7 [0,2,8,9],.cycle 9 [2,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree511 (b : Bounds G x y) (h : Fits G x y 10 [(2,9),(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree511 h (by decide +kernel)

private theorem certifyFork111 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree505 b extension
  · exact ((by decide : ¬ possible 2 9 [1,7] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 9 [1,7] 2) admissible).elim
  · exact certifySubtree506 b extension
  · exact certifySubtree507 b extension
  · exact certifySubtree508 b extension
  · exact certifySubtree509 b extension
  · exact ((by decide : ¬ possible 2 9 [1,7] 7) admissible).elim
  · exact certifySubtree510 b extension
  · exact certifySubtree511 b extension

private theorem certifyFork112 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0,2] 0) admissible).elim
  · exact certifySubtree490 b extension
  · exact ((by decide : ¬ possible 7 8 [0,2] 2) admissible).elim
  · exact certifySubtree491 b extension
  · exact certifySubtree492 b extension
  · exact certifyFork109 b extension
  · exact certifyFork110 b extension
  · exact ((by decide : ¬ possible 7 8 [0,2] 7) admissible).elim
  · exact certifyFork111 b extension
  · exact ((by decide : ¬ possible 7 8 [0,2] 9) admissible).elim

private def subtree512 : Tree :=
  .excess 3 [1,4,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree512 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree512 h (by decide +kernel)

private def subtree513 : Tree :=
  .cycle 7 [0,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree513 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree513 h (by decide +kernel)

private def subtree514 : Tree :=
  .cycle 7 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree514 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree514 h (by decide +kernel)

private def subtree515 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree515 (b : Bounds G x y) (h : Fits G x y 8 [(2,0),(7,2),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree515 h (by decide +kernel)

private def subtree516 : Tree :=
  .cycle 2 [7,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree516 (b : Bounds G x y) (h : Fits G x y 8 [(2,3),(7,2),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree516 h (by decide +kernel)

private def subtree517 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree517 (b : Bounds G x y) (h : Fits G x y 8 [(2,4),(7,2),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree517 h (by decide +kernel)

private def subtree518 : Tree :=
  .fork 6 [4] [.cycle 6 [4,3,1,2,5,7,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.excess 5 [4,7,2,6],.skip,.cycle 6 [4,5,7],.fork 6 [4,8] [.cycle 6 [4,3,1,2,5,7,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.excess 5 [4,7,2,6],.skip,.cycle 6 [4,5,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,4,3,0,7,5,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,5,7],.fork 9 [6,8] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,4,3,0,7,5,2],.cycle 9 [6,4,3],.cycle 9 [8,6,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,5,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree518 (b : Bounds G x y) (h : Fits G x y 8 [(2,5),(7,2),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree518 h (by decide +kernel)

private def subtree519 : Tree :=
  .cycle 2 [1,3,0,7,5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree519 (b : Bounds G x y) (h : Fits G x y 8 [(2,6),(7,2),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree519 h (by decide +kernel)

private def subtree520 : Tree :=
  .fork 5 [4,7] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.excess 2 [1,7,8,5],.cycle 5 [7,0,3],.skip,.skip,.fork 6 [4,5] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.cycle 6 [5,4,3,0,7,2,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,5,4,3,0,7,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,0,7,2,8],.skip]],.skip,.cycle 5 [7,2,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,7,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [0,5,2,9],.cycle 9 [5,4,3,0,7,2,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree520 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(7,2),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree520 h (by decide +kernel)

private theorem certifyFork113 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree515 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 8 [1,7] 2) admissible).elim
  · exact certifySubtree516 b extension
  · exact certifySubtree517 b extension
  · exact certifySubtree518 b extension
  · exact certifySubtree519 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 7) admissible).elim
  · exact certifySubtree520 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 9) admissible).elim

private def subtree521 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree521 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree521 h (by decide +kernel)

private def subtree522 : Tree :=
  .cycle 7 [0,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree522 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree522 h (by decide +kernel)

private def subtree523 : Tree :=
  .cycle 7 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree523 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree523 h (by decide +kernel)

private def subtree524 : Tree :=
  .fork 6 [4] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.fork 6 [4,5] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.cycle 6 [5,7,8],.fork 9 [6] [.excess 0 [3,7,9],.cycle 9 [6,4,5,7,0,3,1],.cycle 9 [6,5,7,0,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,5,4,3,0,7,8],.skip]],.skip,.cycle 6 [4,5,7],.fork 6 [4,8] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.cycle 6 [8,7,5],.skip,.cycle 6 [4,5,7],.skip,.fork 5 [4,7] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [7,8,6,4,3,1,2],.cycle 5 [7,0,3],.skip,.skip,.cycle 5 [7,8,6],.skip,.cycle 5 [4,6,8],.cycle 5 [4,3,0,7,8,6,9]]],.fork 6 [4,9] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.fork 9 [6] [.excess 0 [3,7,9],.cycle 9 [6,4,5,7,0,3,1],.cycle 9 [6,5,7,0,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,5,4,3,0,7,8],.skip],.skip,.cycle 6 [4,5,7],.fork 5 [4,7] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [7,8,6,4,3,1,2],.cycle 5 [7,0,3],.skip,.skip,.cycle 5 [7,8,6],.skip,.cycle 5 [4,6,8],.cycle 5 [4,3,0,7,8,6,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree524 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree524 h (by decide +kernel)

private theorem certifyFork114 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0,5] 0) admissible).elim
  · exact certifySubtree514 b extension
  · exact certifyFork113 b extension
  · exact certifySubtree521 b extension
  · exact certifySubtree522 b extension
  · exact ((by decide : ¬ possible 7 8 [0,5] 5) admissible).elim
  · exact certifySubtree523 b extension
  · exact ((by decide : ¬ possible 7 8 [0,5] 7) admissible).elim
  · exact certifySubtree524 b extension
  · exact ((by decide : ¬ possible 7 8 [0,5] 9) admissible).elim

private def subtree525 : Tree :=
  .cycle 7 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree525 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree525 h (by decide +kernel)

private def subtree526 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree526 (b : Bounds G x y) (h : Fits G x y 8 [(2,0),(7,2),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree526 h (by decide +kernel)

private def subtree527 : Tree :=
  .cycle 2 [7,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree527 (b : Bounds G x y) (h : Fits G x y 8 [(2,3),(7,2),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree527 h (by decide +kernel)

private def subtree528 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree528 (b : Bounds G x y) (h : Fits G x y 8 [(2,4),(7,2),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree528 h (by decide +kernel)

private def subtree529 : Tree :=
  .cycle 2 [1,3,0,7,6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree529 (b : Bounds G x y) (h : Fits G x y 8 [(2,5),(7,2),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree529 h (by decide +kernel)

private def subtree530 : Tree :=
  .fork 5 [4] [.cycle 5 [4,3,1,2,6,7,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.excess 6 [4,7,2,5],.cycle 5 [4,6,7],.fork 5 [4,8] [.cycle 5 [4,3,1,2,6,7,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.excess 6 [4,7,2,5],.cycle 5 [4,6,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,4,3,0,7,6,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,6,7],.fork 9 [5,8] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,4,3,0,7,6,2],.cycle 9 [5,4,3],.cycle 9 [8,5,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,6,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree530 (b : Bounds G x y) (h : Fits G x y 8 [(2,6),(7,2),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree530 h (by decide +kernel)

private def subtree531 : Tree :=
  .fork 6 [4,7] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.excess 2 [1,7,8,6],.cycle 6 [7,0,3],.skip,.fork 5 [4,6] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.cycle 5 [6,4,3,0,7,2,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,6,4,3,0,7,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,0,7,2,8],.skip]],.skip,.skip,.cycle 6 [7,2,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,7,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [0,6,2,9],.cycle 9 [6,4,3,0,7,2,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree531 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(7,2),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree531 h (by decide +kernel)

private theorem certifyFork115 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree526 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 8 [1,7] 2) admissible).elim
  · exact certifySubtree527 b extension
  · exact certifySubtree528 b extension
  · exact certifySubtree529 b extension
  · exact certifySubtree530 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 7) admissible).elim
  · exact certifySubtree531 b extension
  · exact ((by decide : ¬ possible 2 8 [1,7] 9) admissible).elim

private def subtree532 : Tree :=
  .cycle 7 [6,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree532 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree532 h (by decide +kernel)

private def subtree533 : Tree :=
  .cycle 7 [0,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree533 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree533 h (by decide +kernel)

private def subtree534 : Tree :=
  .cycle 7 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree534 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree534 h (by decide +kernel)

private def subtree535 : Tree :=
  .fork 5 [4] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.fork 5 [4,6] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.cycle 5 [6,7,8],.fork 9 [5] [.excess 0 [3,7,9],.cycle 9 [5,4,6,7,0,3,1],.cycle 9 [5,6,7,0,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,6,7],.cycle 9 [5,6,4,3,0,7,8],.skip]],.cycle 5 [4,6,7],.fork 6 [4,7] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [7,8,5,4,3,1,2],.cycle 6 [7,0,3],.skip,.cycle 6 [7,8,5],.skip,.skip,.cycle 6 [4,5,8],.fork 5 [4,8] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.cycle 5 [8,7,6],.cycle 5 [4,6,7],.skip,.cycle 5 [4,6,9]]],.fork 5 [4,9] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.fork 9 [5] [.excess 0 [3,7,9],.cycle 9 [5,4,6,7,0,3,1],.cycle 9 [5,6,7,0,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,6,7],.cycle 9 [5,6,4,3,0,7,8],.skip],.cycle 5 [4,6,7],.fork 6 [4,7] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [7,8,5,4,3,1,2],.cycle 6 [7,0,3],.skip,.cycle 6 [7,8,5],.skip,.skip,.cycle 6 [4,5,8],.cycle 6 [4,3,0,7,8,5,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree535 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree535 h (by decide +kernel)

private theorem certifyFork116 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0,6] 0) admissible).elim
  · exact certifySubtree525 b extension
  · exact certifyFork115 b extension
  · exact certifySubtree532 b extension
  · exact certifySubtree533 b extension
  · exact certifySubtree534 b extension
  · exact ((by decide : ¬ possible 7 8 [0,6] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [0,6] 7) admissible).elim
  · exact certifySubtree535 b extension
  · exact ((by decide : ¬ possible 7 8 [0,6] 9) admissible).elim

private def subtree536 : Tree :=
  .cycle 7 [0,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree536 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree536 h (by decide +kernel)

private def subtree537 : Tree :=
  .cycle 2 [1,3,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree537 (b : Bounds G x y) (h : Fits G x y 9 [(2,0),(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree537 h (by decide +kernel)

private def subtree538 : Tree :=
  .cycle 2 [7,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree538 (b : Bounds G x y) (h : Fits G x y 9 [(2,3),(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree538 h (by decide +kernel)

private def subtree539 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree539 (b : Bounds G x y) (h : Fits G x y 9 [(2,4),(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree539 h (by decide +kernel)

private def subtree540 : Tree :=
  .fork 5 [4,2] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.skip,.cycle 5 [2,1,3],.skip,.skip,.fork 6 [4,5] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,2,1,3,0,7],.cycle 6 [5,4,3,1,2,7,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,5,4,3,0,7,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,0,7,2,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip]],.excess 7 [0,8,2,5],.cycle 5 [2,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.excess 2 [1,7,5,9],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.cycle 9 [5,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree540 (b : Bounds G x y) (h : Fits G x y 9 [(2,5),(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree540 h (by decide +kernel)

private def subtree541 : Tree :=
  .fork 6 [4,2] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.skip,.cycle 6 [2,1,3],.skip,.fork 5 [4,6] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,2,1,3,0,7],.cycle 5 [6,4,3,1,2,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,6,4,3,0,7,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,0,7,2,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip]],.skip,.excess 7 [0,8,2,6],.cycle 6 [2,7,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.excess 2 [1,7,6,9],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.cycle 9 [6,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree541 (b : Bounds G x y) (h : Fits G x y 9 [(2,6),(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree541 h (by decide +kernel)

private def subtree542 : Tree :=
  .fork 8 [7,2] [.cycle 8 [2,7,0],.cycle 8 [7,2,1],.skip,.cycle 8 [7,0,3],.excess 4 [3,5,6,8],.fork 5 [4,8] [.cycle 5 [4,3,1,2,8,7,0],.cycle 5 [4,3,1],.cycle 5 [8,7,2],.excess 3 [1,4,0,5],.skip,.skip,.cycle 5 [8,7,2,1,3,4,6],.cycle 5 [8,2,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,0,7,2,1],.cycle 9 [5,4,3,0,7,8,2],.cycle 9 [5,4,3],.cycle 9 [5,8,7,2,1,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,4,3,1,2,8,7],.cycle 9 [5,4,3,1,2,7,8],.skip]],.fork 6 [4,8] [.cycle 6 [4,3,1,2,8,7,0],.cycle 6 [4,3,1],.cycle 6 [8,7,2],.excess 3 [1,4,0,6],.skip,.cycle 6 [8,7,2,1,3,4,5],.skip,.cycle 6 [8,2,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,0,7,2,1],.cycle 9 [6,4,3,0,7,8,2],.cycle 9 [6,4,3],.cycle 9 [6,8,7,2,1,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,4,3,1,2,8,7],.cycle 9 [6,4,3,1,2,7,8],.skip]],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,0,9],.excess 4 [3,5,6,9],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,2,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree542 (b : Bounds G x y) (h : Fits G x y 9 [(2,8),(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree542 h (by decide +kernel)

private def subtree543 : Tree :=
  .fork 9 [2] [.cycle 9 [2,7,0],.excess 1 [2,3,9],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.fork 9 [2,5] [.cycle 9 [2,7,0],.cycle 9 [5,4,3,0,7,2,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [0,8,2,9],.cycle 9 [2,7,8],.skip],.fork 9 [2,6] [.cycle 9 [2,7,0],.cycle 9 [6,4,3,0,7,2,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [0,8,2,9],.cycle 9 [2,7,8],.skip],.excess 7 [0,8,2,9],.cycle 9 [2,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree543 (b : Bounds G x y) (h : Fits G x y 10 [(2,9),(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree543 h (by decide +kernel)

private theorem certifyFork117 (b : Bounds G x y) (h : Fits G x y 9 [(7,2),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree537 b extension
  · exact ((by decide : ¬ possible 2 9 [1,7] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 9 [1,7] 2) admissible).elim
  · exact certifySubtree538 b extension
  · exact certifySubtree539 b extension
  · exact certifySubtree540 b extension
  · exact certifySubtree541 b extension
  · exact ((by decide : ¬ possible 2 9 [1,7] 7) admissible).elim
  · exact certifySubtree542 b extension
  · exact certifySubtree543 b extension

private def subtree544 : Tree :=
  .excess 3 [1,4,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree544 (b : Bounds G x y) (h : Fits G x y 9 [(7,3),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree544 h (by decide +kernel)

private def subtree545 : Tree :=
  .cycle 7 [0,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree545 (b : Bounds G x y) (h : Fits G x y 9 [(7,4),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree545 h (by decide +kernel)

private def subtree546 : Tree :=
  .fork 6 [4] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.fork 6 [4,5] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.cycle 6 [5,7,8],.fork 9 [6] [.excess 0 [3,7,9],.cycle 9 [6,4,5,7,0,3,1],.cycle 9 [6,5,7,0,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,5,4,3,0,7,8],.skip]],.skip,.cycle 6 [4,5,7],.fork 6 [4,8] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.cycle 6 [8,7,5],.skip,.cycle 6 [4,5,7],.skip,.fork 5 [4,7] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [7,8,6,4,3,1,2],.cycle 5 [7,0,3],.skip,.skip,.cycle 5 [7,8,6],.skip,.cycle 5 [4,6,8],.cycle 5 [4,3,0,7,8,6,9]]],.fork 6 [4,9] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [4,5,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.fork 9 [6] [.excess 0 [3,7,9],.cycle 9 [6,4,5,7,0,3,1],.cycle 9 [6,5,7,0,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,5,7],.cycle 9 [6,5,4,3,0,7,8],.skip],.skip,.cycle 6 [4,5,7],.fork 5 [4,7] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [7,8,6,4,3,1,2],.cycle 5 [7,0,3],.skip,.skip,.cycle 5 [7,8,6],.skip,.cycle 5 [4,6,8],.cycle 5 [4,3,0,7,8,6,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree546 (b : Bounds G x y) (h : Fits G x y 9 [(7,5),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree546 h (by decide +kernel)

private def subtree547 : Tree :=
  .fork 5 [4] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.fork 5 [4,6] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.cycle 5 [6,7,8],.fork 9 [5] [.excess 0 [3,7,9],.cycle 9 [5,4,6,7,0,3,1],.cycle 9 [5,6,7,0,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,6,7],.cycle 9 [5,6,4,3,0,7,8],.skip]],.cycle 5 [4,6,7],.fork 6 [4,7] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [7,8,5,4,3,1,2],.cycle 6 [7,0,3],.skip,.cycle 6 [7,8,5],.skip,.skip,.cycle 6 [4,5,8],.fork 5 [4,8] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.cycle 5 [8,7,6],.cycle 5 [4,6,7],.skip,.cycle 5 [4,6,9]]],.fork 5 [4,9] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [4,6,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.fork 9 [5] [.excess 0 [3,7,9],.cycle 9 [5,4,6,7,0,3,1],.cycle 9 [5,6,7,0,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,6,7],.cycle 9 [5,6,4,3,0,7,8],.skip],.cycle 5 [4,6,7],.fork 6 [4,7] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [7,8,5,4,3,1,2],.cycle 6 [7,0,3],.skip,.cycle 6 [7,8,5],.skip,.skip,.cycle 6 [4,5,8],.cycle 6 [4,3,0,7,8,5,9]],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree547 (b : Bounds G x y) (h : Fits G x y 9 [(7,6),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree547 h (by decide +kernel)

private def subtree548 : Tree :=
  .excess 0 [3,7,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree548 (b : Bounds G x y) (h : Fits G x y 10 [(9,0),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree548 h (by decide +kernel)

private def subtree549 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree549 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree549 h (by decide +kernel)

private def subtree550 : Tree :=
  .fork 8 [7] [.excess 0 [3,7,8],.excess 1 [2,3,8],.cycle 8 [7,9,2],.cycle 8 [7,0,3],.excess 4 [3,5,6,8],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [9,7,0],.cycle 8 [9,2,1],.cycle 8 [7,9,2],.cycle 8 [7,0,3],.excess 4 [3,5,6,8],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree550 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree550 h (by decide +kernel)

private def subtree551 : Tree :=
  .cycle 9 [7,0,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree551 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree551 h (by decide +kernel)

private def subtree552 : Tree :=
  .excess 4 [3,5,6,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree552 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree552 h (by decide +kernel)

private def subtree553 : Tree :=
  .fork 9 [7,5] [.excess 0 [3,7,9],.excess 1 [2,3,9],.fork 8 [7] [.excess 0 [3,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,3,4,5,9,2],.cycle 8 [7,0,3],.excess 4 [3,5,6,8],.cycle 8 [7,0,3,1,2,9,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.excess 9 [7,5,2,8]],.cycle 9 [7,0,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.skip,.fork 5 [4,9] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [9,8,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.cycle 5 [9,8,7,0,3,4,6],.cycle 5 [9,8,7],.cycle 5 [9,7,8],.skip],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree553 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree553 h (by decide +kernel)

private def subtree554 : Tree :=
  .fork 9 [7,6] [.excess 0 [3,7,9],.excess 1 [2,3,9],.fork 8 [7] [.excess 0 [3,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,3,4,6,9,2],.cycle 8 [7,0,3],.excess 4 [3,5,6,8],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,0,3,1,2,9,6],.skip,.skip,.excess 9 [7,6,2,8]],.cycle 9 [7,0,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.skip,.fork 6 [4,9] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [9,8,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.cycle 6 [9,8,7,0,3,4,5],.skip,.cycle 6 [9,8,7],.cycle 6 [9,7,8],.skip],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree554 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree554 h (by decide +kernel)

private def subtree555 : Tree :=
  .fork 9 [7,8] [.cycle 9 [8,7,0],.excess 1 [2,3,9],.fork 8 [7,9] [.cycle 8 [9,7,0],.cycle 8 [9,2,1],.cycle 8 [7,9,2],.cycle 8 [7,0,3],.excess 4 [3,5,6,8],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.skip],.cycle 9 [7,0,3],.excess 4 [3,5,6,9],.fork 5 [4,9] [.cycle 5 [4,3,0],.cycle 5 [4,3,1],.cycle 5 [9,8,7,0,3,1,2],.excess 3 [1,4,0,5],.skip,.skip,.cycle 5 [9,8,7,0,3,4,6],.cycle 5 [9,8,7],.cycle 5 [9,7,8],.skip],.fork 6 [4,9] [.cycle 6 [4,3,0],.cycle 6 [4,3,1],.cycle 6 [9,8,7,0,3,1,2],.excess 3 [1,4,0,6],.skip,.cycle 6 [9,8,7,0,3,4,5],.skip,.cycle 6 [9,8,7],.cycle 6 [9,7,8],.skip],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree555 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree555 h (by decide +kernel)

private theorem certifyFork118 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree548 b extension
  · exact certifySubtree549 b extension
  · exact certifySubtree550 b extension
  · exact certifySubtree551 b extension
  · exact certifySubtree552 b extension
  · exact certifySubtree553 b extension
  · exact certifySubtree554 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 7) admissible).elim
  · exact certifySubtree555 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 9) admissible).elim

private theorem certifyFork119 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 9 [0,8] 0) admissible).elim
  · exact certifySubtree536 b extension
  · exact certifyFork117 b extension
  · exact certifySubtree544 b extension
  · exact certifySubtree545 b extension
  · exact certifySubtree546 b extension
  · exact certifySubtree547 b extension
  · exact ((by decide : ¬ possible 7 9 [0,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [0,8] 8) admissible).elim
  · exact certifyFork118 b extension

private theorem certifyFork120 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree489 b extension
  · exact certifyFork112 b extension
  · exact certifySubtree512 b extension
  · exact certifySubtree513 b extension
  · exact certifyFork114 b extension
  · exact certifyFork116 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifyFork119 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork121 (b : Bounds G x y) (h : Fits G x y 7 [(3,0),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [3] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [3] 1) admissible).elim
  · exact certifySubtree485 b extension
  · exact ((by decide : ¬ possible 0 7 [3] 3) admissible).elim
  · exact certifySubtree486 b extension
  · exact certifySubtree487 b extension
  · exact certifySubtree488 b extension
  · exact certifyFork120 b extension
  · exact ((by decide : ¬ possible 0 7 [3] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [3] 9) admissible).elim

private def subtree556 : Tree :=
  .cycle 0 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree556 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree556 h (by decide +kernel)

private def subtree557 : Tree :=
  .cycle 0 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree557 (b : Bounds G x y) (h : Fits G x y 7 [(0,4),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree557 h (by decide +kernel)

private def subtree558 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree558 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(0,5),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree558 h (by decide +kernel)

private def subtree559 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree559 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(0,5),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree559 h (by decide +kernel)

private def subtree560 : Tree :=
  .cycle 5 [0,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree560 (b : Bounds G x y) (h : Fits G x y 7 [(5,3),(0,5),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree560 h (by decide +kernel)

private def subtree561 : Tree :=
  .fork 6 [4,5] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.fork 7 [6] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,4,5,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [6,4,3],.cycle 7 [6,5,4],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,5,4,3,1,2,0],.cycle 7 [6,4,5,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [6,4,3],.cycle 7 [6,5,4],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,4,3,1,2,0],.cycle 9 [7,6,4,5,0,2,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,4,5,0,2,3],.cycle 9 [7,6,4],.cycle 9 [7,6,4,3,2,0,5],.excess 6 [4,5,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,4,3,1,2,0],.cycle 9 [7,6,4,5,0,2,1],.cycle 9 [7,6,5,4,3,1,2],.cycle 9 [7,6,4,5,0,2,3],.cycle 9 [7,6,4],.cycle 9 [7,6,4,3,2,0,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree561 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(0,5),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree561 h (by decide +kernel)

private def subtree562 : Tree :=
  .fork 7 [5] [.excess 0 [2,5,7],.excess 1 [2,3,7],.cycle 7 [5,0,2],.cycle 7 [5,4,3],.excess 4 [3,5,6,7],.skip,.cycle 7 [5,4,6],.skip,.fork 7 [5,8] [.excess 0 [2,5,7],.excess 1 [2,3,7],.cycle 7 [5,0,2],.cycle 7 [5,4,3],.excess 4 [3,5,6,7],.skip,.cycle 7 [5,4,6],.skip,.skip,.fork 6 [4] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.excess 3 [1,4,2,6],.skip,.excess 5 [4,0,7,6],.skip,.cycle 6 [4,3,1,2,0,5,7],.cycle 6 [4,3,2,0,5,7,8],.cycle 6 [4,3,2,0,5,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree562 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(0,5),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree562 h (by decide +kernel)

private theorem certifyFork122 (b : Bounds G x y) (h : Fits G x y 7 [(0,5),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 5 7 [4,0] 0) admissible).elim
  · exact certifySubtree558 b extension
  · exact certifySubtree559 b extension
  · exact certifySubtree560 b extension
  · exact ((by decide : ¬ possible 5 7 [4,0] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,0] 5) admissible).elim
  · exact certifySubtree561 b extension
  · exact certifySubtree562 b extension
  · exact ((by decide : ¬ possible 5 7 [4,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,0] 9) admissible).elim

private def subtree563 : Tree :=
  .cycle 6 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree563 (b : Bounds G x y) (h : Fits G x y 7 [(6,1),(0,6),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree563 h (by decide +kernel)

private def subtree564 : Tree :=
  .cycle 6 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree564 (b : Bounds G x y) (h : Fits G x y 7 [(6,2),(0,6),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree564 h (by decide +kernel)

private def subtree565 : Tree :=
  .cycle 6 [0,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree565 (b : Bounds G x y) (h : Fits G x y 7 [(6,3),(0,6),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree565 h (by decide +kernel)

private def subtree566 : Tree :=
  .fork 5 [4,6] [.cycle 5 [4,6,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.fork 7 [5] [.cycle 7 [5,6,4,3,1,2,0],.cycle 7 [5,4,6,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [5,4,3],.cycle 7 [5,6,4],.skip,.cycle 7 [5,4,3,1,2,0,6],.skip,.fork 7 [5,8] [.cycle 7 [5,6,4,3,1,2,0],.cycle 7 [5,4,6,0,2,3,1],.excess 2 [1,3,0,7],.cycle 7 [5,4,3],.cycle 7 [5,6,4],.skip,.cycle 7 [5,4,3,1,2,0,6],.skip,.skip,.fork 9 [7] [.cycle 9 [7,5,4,3,1,2,0],.cycle 9 [7,5,4,6,0,2,1],.cycle 9 [7,5,6,4,3,1,2],.cycle 9 [7,5,4,6,0,2,3],.cycle 9 [7,5,4],.excess 5 [4,6,7,9],.cycle 9 [7,5,4,3,2,0,6],.skip,.fork 9 [7,8] [.cycle 9 [7,5,4,3,1,2,0],.cycle 9 [7,5,4,6,0,2,1],.cycle 9 [7,5,6,4,3,1,2],.cycle 9 [7,5,4,6,0,2,3],.cycle 9 [7,5,4],.cycle 9 [8,7,5],.cycle 9 [7,5,4,3,2,0,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree566 (b : Bounds G x y) (h : Fits G x y 7 [(6,5),(0,6),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree566 h (by decide +kernel)

private def subtree567 : Tree :=
  .fork 7 [6] [.excess 0 [2,6,7],.excess 1 [2,3,7],.cycle 7 [6,0,2],.cycle 7 [6,4,3],.excess 4 [3,5,6,7],.cycle 7 [6,4,5],.skip,.skip,.fork 7 [6,8] [.excess 0 [2,6,7],.excess 1 [2,3,7],.cycle 7 [6,0,2],.cycle 7 [6,4,3],.excess 4 [3,5,6,7],.cycle 7 [6,4,5],.skip,.skip,.skip,.fork 5 [4] [.cycle 5 [4,6,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.excess 3 [1,4,2,5],.skip,.skip,.excess 6 [4,0,7,5],.cycle 5 [4,3,1,2,0,6,7],.cycle 5 [4,3,2,0,6,7,8],.cycle 5 [4,3,2,0,6,7,9]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree567 (b : Bounds G x y) (h : Fits G x y 8 [(6,7),(0,6),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree567 h (by decide +kernel)

private theorem certifyFork123 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [4,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 6 7 [4,0] 0) admissible).elim
  · exact certifySubtree563 b extension
  · exact certifySubtree564 b extension
  · exact certifySubtree565 b extension
  · exact ((by decide : ¬ possible 6 7 [4,0] 4) admissible).elim
  · exact certifySubtree566 b extension
  · exact ((by decide : ¬ possible 6 7 [4,0] 6) admissible).elim
  · exact certifySubtree567 b extension
  · exact ((by decide : ¬ possible 6 7 [4,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [4,0] 9) admissible).elim

private def subtree568 : Tree :=
  .cycle 7 [0,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree568 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree568 h (by decide +kernel)

private def subtree569 : Tree :=
  .excess 2 [1,3,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree569 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree569 h (by decide +kernel)

private def subtree570 : Tree :=
  .cycle 7 [0,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree570 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree570 h (by decide +kernel)

private def subtree571 : Tree :=
  .excess 4 [3,5,6,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree571 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree571 h (by decide +kernel)

private def subtree572 : Tree :=
  .fork 7 [0,5] [.skip,.cycle 7 [0,2,1],.excess 2 [1,3,0,7],.cycle 7 [0,2,3],.excess 4 [3,5,6,7],.skip,.cycle 7 [5,4,6],.skip,.fork 5 [4,7] [.excess 0 [2,7,5],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.excess 3 [1,4,2,5],.skip,.skip,.cycle 5 [7,0,2,1,3,4,6],.skip,.cycle 5 [4,3,1,2,0,7,8],.fork 9 [5] [.cycle 9 [5,7,0],.excess 1 [2,3,9],.excess 2 [1,3,0,9],.cycle 9 [5,4,3],.cycle 9 [5,7,0,2,1,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,4,3,1,2,0,7],.cycle 9 [5,4,3,2,0,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree572 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree572 h (by decide +kernel)

private def subtree573 : Tree :=
  .fork 7 [0,6] [.skip,.cycle 7 [0,2,1],.excess 2 [1,3,0,7],.cycle 7 [0,2,3],.excess 4 [3,5,6,7],.cycle 7 [6,4,5],.skip,.skip,.fork 6 [4,7] [.excess 0 [2,7,6],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.excess 3 [1,4,2,6],.skip,.cycle 6 [7,0,2,1,3,4,5],.skip,.skip,.cycle 6 [4,3,1,2,0,7,8],.fork 9 [6] [.cycle 9 [6,7,0],.excess 1 [2,3,9],.excess 2 [1,3,0,9],.cycle 9 [6,4,3],.cycle 9 [6,7,0,2,1,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,4,3,1,2,0,7],.cycle 9 [6,4,3,2,0,7,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree573 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree573 h (by decide +kernel)

private def subtree574 : Tree :=
  .fork 8 [7] [.excess 0 [2,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,2],.excess 3 [1,4,2,8],.excess 4 [3,5,6,8],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [2,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,2],.excess 3 [1,4,2,8],.excess 4 [3,5,6,8],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree574 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree574 h (by decide +kernel)

private theorem certifyFork124 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree568 b extension
  · exact certifySubtree569 b extension
  · exact certifySubtree570 b extension
  · exact certifySubtree571 b extension
  · exact certifySubtree572 b extension
  · exact certifySubtree573 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree574 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork125 (b : Bounds G x y) (h : Fits G x y 7 [(2,0),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [2] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [2] 1) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [2] 2) admissible).elim
  · exact certifySubtree556 b extension
  · exact certifySubtree557 b extension
  · exact certifyFork122 b extension
  · exact certifyFork123 b extension
  · exact certifyFork124 b extension
  · exact ((by decide : ¬ possible 0 7 [2] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [2] 9) admissible).elim

private def subtree575 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree575 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree575 h (by decide +kernel)

private def subtree576 : Tree :=
  .cycle 2 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree576 (b : Bounds G x y) (h : Fits G x y 7 [(2,5),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree576 h (by decide +kernel)

private def subtree577 : Tree :=
  .cycle 2 [3,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree577 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree577 h (by decide +kernel)

private def subtree578 : Tree :=
  .cycle 7 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree578 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree578 h (by decide +kernel)

private def subtree579 : Tree :=
  .cycle 7 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree579 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree579 h (by decide +kernel)

private def subtree580 : Tree :=
  .cycle 7 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree580 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree580 h (by decide +kernel)

private def subtree581 : Tree :=
  .fork 6 [4] [.cycle 6 [4,3,1,2,7,5,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [4,5,0,7,2,1,3],.skip,.cycle 6 [4,3,1,2,7,0,5],.skip,.cycle 6 [4,5,7],.fork 6 [4,8] [.cycle 6 [4,3,1,2,7,5,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [4,5,0,7,2,1,3],.skip,.cycle 6 [4,3,1,2,7,0,5],.skip,.cycle 6 [4,5,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,5,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,3,1,2,7,5],.skip,.excess 7 [2,0,5,9],.fork 9 [6,8] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,5,7,2,3,1],.cycle 9 [8,6,4,5,0,7,2],.cycle 9 [6,4,3],.cycle 9 [8,6,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [8,6,4,3,1,2,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree581 (b : Bounds G x y) (h : Fits G x y 8 [(5,0),(7,5),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree581 h (by decide +kernel)

private def subtree582 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree582 (b : Bounds G x y) (h : Fits G x y 8 [(5,1),(7,5),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree582 h (by decide +kernel)

private def subtree583 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree583 (b : Bounds G x y) (h : Fits G x y 8 [(5,2),(7,5),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree583 h (by decide +kernel)

private def subtree584 : Tree :=
  .cycle 5 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree584 (b : Bounds G x y) (h : Fits G x y 8 [(5,3),(7,5),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree584 h (by decide +kernel)

private def subtree585 : Tree :=
  .fork 6 [4,5] [.cycle 6 [5,4,3,1,2,7,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.fork 0 [7] [.skip,.skip,.cycle 0 [7,5,6,4,3,1,2],.cycle 0 [7,2,3],.cycle 0 [7,5,4],.cycle 0 [7,2,1,3,4,6,5],.cycle 0 [7,2,1,3,4,5,6],.skip,.cycle 0 [7,2,1,3,4,6,8],.fork 9 [0] [.skip,.cycle 9 [0,7,5,4,3,2,1],.cycle 9 [0,7,2],.excess 3 [1,4,2,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,2,1,3,4,5],.cycle 9 [0,7,2,1,3,4,6],.excess 7 [2,0,5,9],.cycle 9 [0,7,2,3,4,6,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree585 (b : Bounds G x y) (h : Fits G x y 8 [(5,6),(7,5),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree585 h (by decide +kernel)

private def subtree586 : Tree :=
  .fork 8 [5] [.cycle 8 [5,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [5,7,2],.cycle 8 [5,4,3],.excess 4 [3,5,6,8],.skip,.cycle 8 [5,4,6],.excess 7 [2,0,5,8],.skip,.fork 8 [5,9] [.cycle 8 [5,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [5,7,2],.cycle 8 [5,4,3],.excess 4 [3,5,6,8],.skip,.cycle 8 [5,4,6],.excess 7 [2,0,5,8],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree586 (b : Bounds G x y) (h : Fits G x y 9 [(5,8),(7,5),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree586 h (by decide +kernel)

private theorem certifyFork126 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree581 b extension
  · exact certifySubtree582 b extension
  · exact certifySubtree583 b extension
  · exact certifySubtree584 b extension
  · exact ((by decide : ¬ possible 5 8 [4,7] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 8 [4,7] 5) admissible).elim
  · exact certifySubtree585 b extension
  · exact ((by decide : ¬ possible 5 8 [4,7] 7) admissible).elim
  · exact certifySubtree586 b extension
  · exact ((by decide : ¬ possible 5 8 [4,7] 9) admissible).elim

private def subtree587 : Tree :=
  .fork 5 [4] [.cycle 5 [4,3,1,2,7,6,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [4,6,0,7,2,1,3],.skip,.skip,.cycle 5 [4,3,1,2,7,0,6],.cycle 5 [4,6,7],.fork 5 [4,8] [.cycle 5 [4,3,1,2,7,6,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [4,6,0,7,2,1,3],.skip,.skip,.cycle 5 [4,3,1,2,7,0,6],.cycle 5 [4,6,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,6,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,3,1,2,7,6],.excess 7 [2,0,6,9],.fork 9 [5,8] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,6,7,2,3,1],.cycle 9 [8,5,4,6,0,7,2],.cycle 9 [5,4,3],.cycle 9 [8,5,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [8,5,4,3,1,2,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree587 (b : Bounds G x y) (h : Fits G x y 8 [(6,0),(7,6),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree587 h (by decide +kernel)

private def subtree588 : Tree :=
  .cycle 6 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree588 (b : Bounds G x y) (h : Fits G x y 8 [(6,1),(7,6),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree588 h (by decide +kernel)

private def subtree589 : Tree :=
  .cycle 6 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree589 (b : Bounds G x y) (h : Fits G x y 8 [(6,2),(7,6),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree589 h (by decide +kernel)

private def subtree590 : Tree :=
  .cycle 6 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree590 (b : Bounds G x y) (h : Fits G x y 8 [(6,3),(7,6),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree590 h (by decide +kernel)

private def subtree591 : Tree :=
  .fork 5 [4,6] [.cycle 5 [6,4,3,1,2,7,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.fork 0 [7] [.skip,.skip,.cycle 0 [7,6,5,4,3,1,2],.cycle 0 [7,2,3],.cycle 0 [7,6,4],.cycle 0 [7,2,1,3,4,6,5],.cycle 0 [7,2,1,3,4,5,6],.skip,.cycle 0 [7,2,1,3,4,5,8],.fork 9 [0] [.skip,.cycle 9 [0,7,6,4,3,2,1],.cycle 9 [0,7,2],.excess 3 [1,4,2,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,2,1,3,4,5],.cycle 9 [0,7,2,1,3,4,6],.excess 7 [2,0,6,9],.cycle 9 [0,7,2,3,4,5,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree591 (b : Bounds G x y) (h : Fits G x y 8 [(6,5),(7,6),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree591 h (by decide +kernel)

private def subtree592 : Tree :=
  .fork 8 [6] [.cycle 8 [6,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [6,7,2],.cycle 8 [6,4,3],.excess 4 [3,5,6,8],.cycle 8 [6,4,5],.skip,.excess 7 [2,0,6,8],.skip,.fork 8 [6,9] [.cycle 8 [6,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [6,7,2],.cycle 8 [6,4,3],.excess 4 [3,5,6,8],.cycle 8 [6,4,5],.skip,.excess 7 [2,0,6,8],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree592 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(7,6),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree592 h (by decide +kernel)

private theorem certifyFork127 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree587 b extension
  · exact certifySubtree588 b extension
  · exact certifySubtree589 b extension
  · exact certifySubtree590 b extension
  · exact ((by decide : ¬ possible 6 8 [4,7] 4) admissible).elim
  · exact certifySubtree591 b extension
  · exact ((by decide : ¬ possible 6 8 [4,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 8 [4,7] 7) admissible).elim
  · exact certifySubtree592 b extension
  · exact ((by decide : ¬ possible 6 8 [4,7] 9) admissible).elim

private def subtree593 : Tree :=
  .excess 2 [1,3,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree593 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree593 h (by decide +kernel)

private def subtree594 : Tree :=
  .cycle 0 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree594 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree594 h (by decide +kernel)

private def subtree595 : Tree :=
  .excess 4 [3,5,6,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree595 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree595 h (by decide +kernel)

private def subtree596 : Tree :=
  .fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,3,2],.excess 3 [1,4,2,5],.skip,.skip,.cycle 5 [0,7,2,1,3,4,6],.excess 7 [2,0,8,5],.cycle 5 [0,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.excess 1 [2,3,9],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.cycle 9 [5,0,7,2,1,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,0,7],.cycle 9 [5,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree596 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree596 h (by decide +kernel)

private def subtree597 : Tree :=
  .fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,3,2],.excess 3 [1,4,2,6],.skip,.cycle 6 [0,7,2,1,3,4,5],.skip,.excess 7 [2,0,8,6],.cycle 6 [0,7,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.excess 1 [2,3,9],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.cycle 9 [6,0,7,2,1,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,0,7],.cycle 9 [6,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree597 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree597 h (by decide +kernel)

private def subtree598 : Tree :=
  .fork 8 [7,0] [.skip,.cycle 8 [7,2,1],.cycle 8 [0,7,2],.cycle 8 [7,2,3],.excess 4 [3,5,6,8],.cycle 8 [0,7,2,1,3,4,5],.cycle 8 [0,7,2,1,3,4,6],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.excess 1 [2,3,9],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,0,7,2,1,3,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,0,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree598 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree598 h (by decide +kernel)

private def subtree599 : Tree :=
  .fork 9 [0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,2],.excess 3 [1,4,2,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,2,1,3,4,5],.cycle 9 [0,7,2,1,3,4,6],.excess 7 [2,0,8,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree599 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree599 h (by decide +kernel)

private theorem certifyFork128 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree593 b extension
  · exact certifySubtree594 b extension
  · exact certifySubtree595 b extension
  · exact certifySubtree596 b extension
  · exact certifySubtree597 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifySubtree598 b extension
  · exact certifySubtree599 b extension

private theorem certifyFork129 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [2,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [2,0] 0) admissible).elim
  · exact certifySubtree578 b extension
  · exact ((by decide : ¬ possible 7 8 [2,0] 2) admissible).elim
  · exact certifySubtree579 b extension
  · exact certifySubtree580 b extension
  · exact certifyFork126 b extension
  · exact certifyFork127 b extension
  · exact ((by decide : ¬ possible 7 8 [2,0] 7) admissible).elim
  · exact certifyFork128 b extension
  · exact ((by decide : ¬ possible 7 8 [2,0] 9) admissible).elim

private def subtree600 : Tree :=
  .cycle 7 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree600 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree600 h (by decide +kernel)

private def subtree601 : Tree :=
  .cycle 7 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree601 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree601 h (by decide +kernel)

private def subtree602 : Tree :=
  .cycle 7 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree602 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree602 h (by decide +kernel)

private def subtree603 : Tree :=
  .fork 6 [4] [.cycle 6 [4,3,1,2,7,5,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [4,5,0,7,2,1,3],.skip,.cycle 6 [4,3,1,2,7,0,5],.skip,.cycle 6 [4,5,7],.fork 6 [4,8] [.cycle 6 [4,3,1,2,7,5,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [4,5,0,7,2,1,3],.skip,.cycle 6 [4,3,1,2,7,0,5],.skip,.cycle 6 [4,5,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,5,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,3,1,2,7,5],.skip,.excess 7 [2,5,0,9],.fork 9 [6,8] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,5,7,2,3,1],.cycle 9 [8,6,4,5,0,7,2],.cycle 9 [6,4,3],.cycle 9 [8,6,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [8,6,4,3,1,2,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree603 (b : Bounds G x y) (h : Fits G x y 8 [(5,0),(7,0),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree603 h (by decide +kernel)

private def subtree604 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree604 (b : Bounds G x y) (h : Fits G x y 8 [(5,1),(7,0),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree604 h (by decide +kernel)

private def subtree605 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree605 (b : Bounds G x y) (h : Fits G x y 8 [(5,2),(7,0),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree605 h (by decide +kernel)

private def subtree606 : Tree :=
  .cycle 5 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree606 (b : Bounds G x y) (h : Fits G x y 8 [(5,3),(7,0),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree606 h (by decide +kernel)

private def subtree607 : Tree :=
  .fork 6 [4,5] [.cycle 6 [5,4,3,1,2,7,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.fork 0 [7] [.skip,.skip,.cycle 0 [7,5,6,4,3,1,2],.cycle 0 [7,2,3],.cycle 0 [7,5,4],.cycle 0 [7,2,1,3,4,6,5],.cycle 0 [7,2,1,3,4,5,6],.skip,.cycle 0 [7,2,1,3,4,6,8],.fork 9 [0] [.skip,.cycle 9 [0,7,5,4,3,2,1],.cycle 9 [0,7,2],.excess 3 [1,4,2,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,2,1,3,4,5],.cycle 9 [0,7,2,1,3,4,6],.excess 7 [2,5,0,9],.cycle 9 [0,7,2,3,4,6,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree607 (b : Bounds G x y) (h : Fits G x y 8 [(5,6),(7,0),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree607 h (by decide +kernel)

private def subtree608 : Tree :=
  .fork 8 [5] [.cycle 8 [5,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [5,7,2],.cycle 8 [5,4,3],.excess 4 [3,5,6,8],.skip,.cycle 8 [5,4,6],.excess 7 [2,5,0,8],.skip,.fork 8 [5,9] [.cycle 8 [5,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [5,7,2],.cycle 8 [5,4,3],.excess 4 [3,5,6,8],.skip,.cycle 8 [5,4,6],.excess 7 [2,5,0,8],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree608 (b : Bounds G x y) (h : Fits G x y 9 [(5,8),(7,0),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree608 h (by decide +kernel)

private theorem certifyFork130 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree603 b extension
  · exact certifySubtree604 b extension
  · exact certifySubtree605 b extension
  · exact certifySubtree606 b extension
  · exact ((by decide : ¬ possible 5 8 [4,7] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 8 [4,7] 5) admissible).elim
  · exact certifySubtree607 b extension
  · exact ((by decide : ¬ possible 5 8 [4,7] 7) admissible).elim
  · exact certifySubtree608 b extension
  · exact ((by decide : ¬ possible 5 8 [4,7] 9) admissible).elim

private def subtree609 : Tree :=
  .cycle 7 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree609 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree609 h (by decide +kernel)

private def subtree610 : Tree :=
  .cycle 7 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree610 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree610 h (by decide +kernel)

private def subtree611 : Tree :=
  .cycle 7 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree611 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree611 h (by decide +kernel)

private def subtree612 : Tree :=
  .cycle 7 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree612 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree612 h (by decide +kernel)

private def subtree613 : Tree :=
  .fork 0 [5] [.skip,.skip,.cycle 0 [5,7,2],.cycle 0 [5,4,3],.excess 4 [3,5,6,0],.skip,.cycle 0 [5,4,6],.excess 7 [2,5,8,0],.cycle 0 [5,4,3,1,2,7,8],.fork 9 [0] [.skip,.excess 1 [2,3,9],.excess 2 [1,3,7,9],.excess 3 [1,4,2,9],.cycle 9 [0,5,4],.excess 5 [4,7,0,9],.cycle 9 [0,5,7,2,3,4,6],.cycle 9 [0,5,4,3,1,2,7],.cycle 9 [0,5,4,3,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree613 (b : Bounds G x y) (h : Fits G x y 9 [(5,0),(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree613 h (by decide +kernel)

private def subtree614 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree614 (b : Bounds G x y) (h : Fits G x y 9 [(5,1),(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree614 h (by decide +kernel)

private def subtree615 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree615 (b : Bounds G x y) (h : Fits G x y 9 [(5,2),(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree615 h (by decide +kernel)

private def subtree616 : Tree :=
  .cycle 5 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree616 (b : Bounds G x y) (h : Fits G x y 9 [(5,3),(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree616 h (by decide +kernel)

private def subtree617 : Tree :=
  .fork 6 [4,5] [.fork 0 [6] [.skip,.skip,.excess 2 [1,3,7,0],.cycle 0 [6,4,3],.cycle 0 [6,5,4],.cycle 0 [6,4,3,1,2,7,5],.skip,.cycle 0 [6,5,4,3,1,2,7],.cycle 0 [6,4,3,1,2,7,8],.fork 9 [0] [.skip,.cycle 9 [0,6,4,5,7,2,1],.cycle 9 [0,6,5,4,3,1,2],.cycle 9 [0,6,4,5,7,2,3],.cycle 9 [0,6,4],.cycle 9 [0,6,4,3,2,7,5],.excess 6 [4,5,0,9],.cycle 9 [0,6,4,3,1,2,7],.cycle 9 [0,6,4,3,2,7,8],.skip]],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.cycle 6 [5,4,3,1,2,7,8],.fork 9 [6] [.fork 9 [6,0] [.skip,.cycle 9 [6,4,5,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip],.cycle 9 [6,4,5,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree617 (b : Bounds G x y) (h : Fits G x y 9 [(5,6),(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree617 h (by decide +kernel)

private def subtree618 : Tree :=
  .fork 8 [7,5] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,2],.excess 3 [1,4,2,0],.cycle 0 [8,5,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,2,1,3,4,6],.cycle 0 [8,5,4,3,1,2,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,4,3,2],.cycle 9 [0,8,5,7,2,1,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,3,4,5],.cycle 9 [0,8,7,2,3,4,6],.cycle 9 [0,8,7],.excess 8 [7,5,0,9],.skip]],.cycle 8 [7,2,1],.cycle 8 [5,7,2],.cycle 8 [7,2,3],.cycle 8 [7,5,4],.skip,.cycle 8 [5,4,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,7,5,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,5,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,5,4,3,1,2,7],.skip,.skip],.cycle 9 [8,7,5,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,5,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,5,4,3,1,2,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree618 (b : Bounds G x y) (h : Fits G x y 9 [(5,8),(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree618 h (by decide +kernel)

private def subtree619 : Tree :=
  .fork 9 [5] [.fork 9 [5,0] [.skip,.excess 1 [2,3,9],.cycle 9 [5,7,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [2,5,8,9],.cycle 9 [5,4,3,1,2,7,8],.skip],.excess 1 [2,3,9],.cycle 9 [5,7,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [2,5,8,9],.cycle 9 [5,4,3,1,2,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree619 (b : Bounds G x y) (h : Fits G x y 10 [(5,9),(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree619 h (by decide +kernel)

private theorem certifyFork131 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree613 b extension
  · exact certifySubtree614 b extension
  · exact certifySubtree615 b extension
  · exact certifySubtree616 b extension
  · exact ((by decide : ¬ possible 5 9 [4,7] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 9 [4,7] 5) admissible).elim
  · exact certifySubtree617 b extension
  · exact ((by decide : ¬ possible 5 9 [4,7] 7) admissible).elim
  · exact certifySubtree618 b extension
  · exact certifySubtree619 b extension

private theorem certifyFork132 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [2,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork130 b extension
  · exact certifySubtree609 b extension
  · exact ((by decide : ¬ possible 7 8 [2,5] 2) admissible).elim
  · exact certifySubtree610 b extension
  · exact certifySubtree611 b extension
  · exact ((by decide : ¬ possible 7 8 [2,5] 5) admissible).elim
  · exact certifySubtree612 b extension
  · exact ((by decide : ¬ possible 7 8 [2,5] 7) admissible).elim
  · exact certifyFork131 b extension
  · exact ((by decide : ¬ possible 7 8 [2,5] 9) admissible).elim

private def subtree620 : Tree :=
  .fork 5 [4] [.cycle 5 [4,3,1,2,7,6,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [4,6,0,7,2,1,3],.skip,.skip,.cycle 5 [4,3,1,2,7,0,6],.cycle 5 [4,6,7],.fork 5 [4,8] [.cycle 5 [4,3,1,2,7,6,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [4,6,0,7,2,1,3],.skip,.skip,.cycle 5 [4,3,1,2,7,0,6],.cycle 5 [4,6,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,6,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,3,1,2,7,6],.excess 7 [2,6,0,9],.fork 9 [5,8] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,6,7,2,3,1],.cycle 9 [8,5,4,6,0,7,2],.cycle 9 [5,4,3],.cycle 9 [8,5,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [8,5,4,3,1,2,7],.skip,.skip],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree620 (b : Bounds G x y) (h : Fits G x y 8 [(6,0),(7,0),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree620 h (by decide +kernel)

private def subtree621 : Tree :=
  .cycle 6 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree621 (b : Bounds G x y) (h : Fits G x y 8 [(6,1),(7,0),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree621 h (by decide +kernel)

private def subtree622 : Tree :=
  .cycle 6 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree622 (b : Bounds G x y) (h : Fits G x y 8 [(6,2),(7,0),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree622 h (by decide +kernel)

private def subtree623 : Tree :=
  .cycle 6 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree623 (b : Bounds G x y) (h : Fits G x y 8 [(6,3),(7,0),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree623 h (by decide +kernel)

private def subtree624 : Tree :=
  .fork 5 [4,6] [.cycle 5 [6,4,3,1,2,7,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.fork 0 [7] [.skip,.skip,.cycle 0 [7,6,5,4,3,1,2],.cycle 0 [7,2,3],.cycle 0 [7,6,4],.cycle 0 [7,2,1,3,4,6,5],.cycle 0 [7,2,1,3,4,5,6],.skip,.cycle 0 [7,2,1,3,4,5,8],.fork 9 [0] [.skip,.cycle 9 [0,7,6,4,3,2,1],.cycle 9 [0,7,2],.excess 3 [1,4,2,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,2,1,3,4,5],.cycle 9 [0,7,2,1,3,4,6],.excess 7 [2,6,0,9],.cycle 9 [0,7,2,3,4,5,8],.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree624 (b : Bounds G x y) (h : Fits G x y 8 [(6,5),(7,0),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree624 h (by decide +kernel)

private def subtree625 : Tree :=
  .fork 8 [6] [.cycle 8 [6,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [6,7,2],.cycle 8 [6,4,3],.excess 4 [3,5,6,8],.cycle 8 [6,4,5],.skip,.excess 7 [2,6,0,8],.skip,.fork 8 [6,9] [.cycle 8 [6,4,3,1,2,7,0],.excess 1 [2,3,8],.cycle 8 [6,7,2],.cycle 8 [6,4,3],.excess 4 [3,5,6,8],.cycle 8 [6,4,5],.skip,.excess 7 [2,6,0,8],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree625 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(7,0),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree625 h (by decide +kernel)

private theorem certifyFork133 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree620 b extension
  · exact certifySubtree621 b extension
  · exact certifySubtree622 b extension
  · exact certifySubtree623 b extension
  · exact ((by decide : ¬ possible 6 8 [4,7] 4) admissible).elim
  · exact certifySubtree624 b extension
  · exact ((by decide : ¬ possible 6 8 [4,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 8 [4,7] 7) admissible).elim
  · exact certifySubtree625 b extension
  · exact ((by decide : ¬ possible 6 8 [4,7] 9) admissible).elim

private def subtree626 : Tree :=
  .cycle 7 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree626 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree626 h (by decide +kernel)

private def subtree627 : Tree :=
  .cycle 7 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree627 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree627 h (by decide +kernel)

private def subtree628 : Tree :=
  .cycle 7 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree628 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree628 h (by decide +kernel)

private def subtree629 : Tree :=
  .cycle 7 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree629 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree629 h (by decide +kernel)

private def subtree630 : Tree :=
  .fork 0 [6] [.skip,.skip,.cycle 0 [6,7,2],.cycle 0 [6,4,3],.excess 4 [3,5,6,0],.cycle 0 [6,4,5],.skip,.excess 7 [2,6,8,0],.cycle 0 [6,4,3,1,2,7,8],.fork 9 [0] [.skip,.excess 1 [2,3,9],.excess 2 [1,3,7,9],.excess 3 [1,4,2,9],.cycle 9 [0,6,4],.cycle 9 [0,6,7,2,3,4,5],.excess 6 [4,7,0,9],.cycle 9 [0,6,4,3,1,2,7],.cycle 9 [0,6,4,3,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree630 (b : Bounds G x y) (h : Fits G x y 9 [(6,0),(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree630 h (by decide +kernel)

private def subtree631 : Tree :=
  .cycle 6 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree631 (b : Bounds G x y) (h : Fits G x y 9 [(6,1),(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree631 h (by decide +kernel)

private def subtree632 : Tree :=
  .cycle 6 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree632 (b : Bounds G x y) (h : Fits G x y 9 [(6,2),(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree632 h (by decide +kernel)

private def subtree633 : Tree :=
  .cycle 6 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree633 (b : Bounds G x y) (h : Fits G x y 9 [(6,3),(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree633 h (by decide +kernel)

private def subtree634 : Tree :=
  .fork 5 [4,6] [.fork 0 [5] [.skip,.skip,.excess 2 [1,3,7,0],.cycle 0 [5,4,3],.cycle 0 [5,6,4],.skip,.cycle 0 [5,4,3,1,2,7,6],.cycle 0 [5,6,4,3,1,2,7],.cycle 0 [5,4,3,1,2,7,8],.fork 9 [0] [.skip,.cycle 9 [0,5,4,6,7,2,1],.cycle 9 [0,5,6,4,3,1,2],.cycle 9 [0,5,4,6,7,2,3],.cycle 9 [0,5,4],.excess 5 [4,6,0,9],.cycle 9 [0,5,4,3,2,7,6],.cycle 9 [0,5,4,3,1,2,7],.cycle 9 [0,5,4,3,2,7,8],.skip]],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.cycle 5 [6,4,3,1,2,7,8],.fork 9 [5] [.fork 9 [5,0] [.skip,.cycle 9 [5,4,6,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip],.cycle 9 [5,4,6,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree634 (b : Bounds G x y) (h : Fits G x y 9 [(6,5),(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree634 h (by decide +kernel)

private def subtree635 : Tree :=
  .fork 8 [7,6] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,2],.excess 3 [1,4,2,0],.cycle 0 [8,6,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,2,1,3,4,6],.cycle 0 [8,6,4,3,1,2,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,4,3,2],.cycle 9 [0,8,6,7,2,1,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,3,4,5],.cycle 9 [0,8,7,2,3,4,6],.cycle 9 [0,8,7],.excess 8 [7,6,0,9],.skip]],.cycle 8 [7,2,1],.cycle 8 [6,7,2],.cycle 8 [7,2,3],.cycle 8 [7,6,4],.cycle 8 [6,4,5],.skip,.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,7,6,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,6,4,3,1,2,7],.skip,.skip],.cycle 9 [8,7,6,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,6,4,3,1,2,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree635 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree635 h (by decide +kernel)

private def subtree636 : Tree :=
  .fork 9 [6] [.fork 9 [6,0] [.skip,.excess 1 [2,3,9],.cycle 9 [6,7,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [2,6,8,9],.cycle 9 [6,4,3,1,2,7,8],.skip],.excess 1 [2,3,9],.cycle 9 [6,7,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [2,6,8,9],.cycle 9 [6,4,3,1,2,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree636 (b : Bounds G x y) (h : Fits G x y 10 [(6,9),(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree636 h (by decide +kernel)

private theorem certifyFork134 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree630 b extension
  · exact certifySubtree631 b extension
  · exact certifySubtree632 b extension
  · exact certifySubtree633 b extension
  · exact ((by decide : ¬ possible 6 9 [4,7] 4) admissible).elim
  · exact certifySubtree634 b extension
  · exact ((by decide : ¬ possible 6 9 [4,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 9 [4,7] 7) admissible).elim
  · exact certifySubtree635 b extension
  · exact certifySubtree636 b extension

private theorem certifyFork135 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [2,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork133 b extension
  · exact certifySubtree626 b extension
  · exact ((by decide : ¬ possible 7 8 [2,6] 2) admissible).elim
  · exact certifySubtree627 b extension
  · exact certifySubtree628 b extension
  · exact certifySubtree629 b extension
  · exact ((by decide : ¬ possible 7 8 [2,6] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [2,6] 7) admissible).elim
  · exact certifyFork134 b extension
  · exact ((by decide : ¬ possible 7 8 [2,6] 9) admissible).elim

private def subtree637 : Tree :=
  .excess 2 [1,3,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree637 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree637 h (by decide +kernel)

private def subtree638 : Tree :=
  .cycle 0 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree638 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree638 h (by decide +kernel)

private def subtree639 : Tree :=
  .excess 4 [3,5,6,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree639 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree639 h (by decide +kernel)

private def subtree640 : Tree :=
  .fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,3,2],.excess 3 [1,4,2,5],.skip,.skip,.cycle 5 [0,7,2,1,3,4,6],.excess 7 [2,8,0,5],.cycle 5 [0,7,8],.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.excess 1 [2,3,9],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.cycle 9 [5,0,7,2,1,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,0,7],.cycle 9 [5,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree640 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree640 h (by decide +kernel)

private def subtree641 : Tree :=
  .fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,3,2],.excess 3 [1,4,2,6],.skip,.cycle 6 [0,7,2,1,3,4,5],.skip,.excess 7 [2,8,0,6],.cycle 6 [0,7,8],.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.excess 1 [2,3,9],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.cycle 9 [6,0,7,2,1,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,0,7],.cycle 9 [6,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree641 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree641 h (by decide +kernel)

private def subtree642 : Tree :=
  .fork 8 [7,0] [.skip,.cycle 8 [7,2,1],.cycle 8 [0,7,2],.cycle 8 [7,2,3],.excess 4 [3,5,6,8],.cycle 8 [0,7,2,1,3,4,5],.cycle 8 [0,7,2,1,3,4,6],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.excess 1 [2,3,9],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,0,7,2,1,3,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,0,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree642 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree642 h (by decide +kernel)

private def subtree643 : Tree :=
  .fork 9 [0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,2],.excess 3 [1,4,2,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,2,1,3,4,5],.cycle 9 [0,7,2,1,3,4,6],.excess 7 [2,8,0,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree643 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree643 h (by decide +kernel)

private theorem certifyFork136 (b : Bounds G x y) (h : Fits G x y 9 [(7,0),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree637 b extension
  · exact certifySubtree638 b extension
  · exact certifySubtree639 b extension
  · exact certifySubtree640 b extension
  · exact certifySubtree641 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifySubtree642 b extension
  · exact certifySubtree643 b extension

private def subtree644 : Tree :=
  .cycle 7 [2,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree644 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree644 h (by decide +kernel)

private def subtree645 : Tree :=
  .cycle 7 [2,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree645 (b : Bounds G x y) (h : Fits G x y 9 [(7,3),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree645 h (by decide +kernel)

private def subtree646 : Tree :=
  .cycle 7 [2,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree646 (b : Bounds G x y) (h : Fits G x y 9 [(7,4),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree646 h (by decide +kernel)

private def subtree647 : Tree :=
  .fork 0 [5] [.skip,.skip,.cycle 0 [5,7,2],.cycle 0 [5,4,3],.excess 4 [3,5,6,0],.skip,.cycle 0 [5,4,6],.excess 7 [2,8,5,0],.cycle 0 [5,4,3,1,2,7,8],.fork 9 [0] [.skip,.excess 1 [2,3,9],.excess 2 [1,3,7,9],.excess 3 [1,4,2,9],.cycle 9 [0,5,4],.excess 5 [4,7,0,9],.cycle 9 [0,5,7,2,3,4,6],.cycle 9 [0,5,4,3,1,2,7],.cycle 9 [0,5,4,3,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree647 (b : Bounds G x y) (h : Fits G x y 9 [(5,0),(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree647 h (by decide +kernel)

private def subtree648 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree648 (b : Bounds G x y) (h : Fits G x y 9 [(5,1),(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree648 h (by decide +kernel)

private def subtree649 : Tree :=
  .cycle 5 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree649 (b : Bounds G x y) (h : Fits G x y 9 [(5,2),(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree649 h (by decide +kernel)

private def subtree650 : Tree :=
  .cycle 5 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree650 (b : Bounds G x y) (h : Fits G x y 9 [(5,3),(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree650 h (by decide +kernel)

private def subtree651 : Tree :=
  .fork 6 [4,5] [.fork 0 [6] [.skip,.skip,.excess 2 [1,3,7,0],.cycle 0 [6,4,3],.cycle 0 [6,5,4],.cycle 0 [6,4,3,1,2,7,5],.skip,.cycle 0 [6,5,4,3,1,2,7],.cycle 0 [6,4,3,1,2,7,8],.fork 9 [0] [.skip,.cycle 9 [0,6,4,5,7,2,1],.cycle 9 [0,6,5,4,3,1,2],.cycle 9 [0,6,4,5,7,2,3],.cycle 9 [0,6,4],.cycle 9 [0,6,4,3,2,7,5],.excess 6 [4,5,0,9],.cycle 9 [0,6,4,3,1,2,7],.cycle 9 [0,6,4,3,2,7,8],.skip]],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,5,7],.cycle 6 [5,4,3,1,2,7,8],.fork 9 [6] [.fork 9 [6,0] [.skip,.cycle 9 [6,4,5,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip],.cycle 9 [6,4,5,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,5,4,3,1,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree651 (b : Bounds G x y) (h : Fits G x y 9 [(5,6),(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree651 h (by decide +kernel)

private def subtree652 : Tree :=
  .fork 8 [7,5] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,2],.excess 3 [1,4,2,0],.cycle 0 [8,5,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,2,1,3,4,6],.cycle 0 [8,5,4,3,1,2,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,4,3,2],.cycle 9 [0,8,5,7,2,1,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,3,4,5],.cycle 9 [0,8,7,2,3,4,6],.cycle 9 [0,8,7],.excess 8 [7,5,0,9],.skip]],.cycle 8 [7,2,1],.cycle 8 [5,7,2],.cycle 8 [7,2,3],.cycle 8 [7,5,4],.skip,.cycle 8 [5,4,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,7,5,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,5,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,5,4,3,1,2,7],.skip,.skip],.cycle 9 [8,7,5,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,5,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,5,4,3,1,2,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree652 (b : Bounds G x y) (h : Fits G x y 9 [(5,8),(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree652 h (by decide +kernel)

private def subtree653 : Tree :=
  .fork 9 [5] [.fork 9 [5,0] [.skip,.excess 1 [2,3,9],.cycle 9 [5,7,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [2,8,5,9],.cycle 9 [5,4,3,1,2,7,8],.skip],.excess 1 [2,3,9],.cycle 9 [5,7,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [2,8,5,9],.cycle 9 [5,4,3,1,2,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree653 (b : Bounds G x y) (h : Fits G x y 10 [(5,9),(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree653 h (by decide +kernel)

private theorem certifyFork137 (b : Bounds G x y) (h : Fits G x y 9 [(7,5),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree647 b extension
  · exact certifySubtree648 b extension
  · exact certifySubtree649 b extension
  · exact certifySubtree650 b extension
  · exact ((by decide : ¬ possible 5 9 [4,7] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 9 [4,7] 5) admissible).elim
  · exact certifySubtree651 b extension
  · exact ((by decide : ¬ possible 5 9 [4,7] 7) admissible).elim
  · exact certifySubtree652 b extension
  · exact certifySubtree653 b extension

private def subtree654 : Tree :=
  .fork 0 [6] [.skip,.skip,.cycle 0 [6,7,2],.cycle 0 [6,4,3],.excess 4 [3,5,6,0],.cycle 0 [6,4,5],.skip,.excess 7 [2,8,6,0],.cycle 0 [6,4,3,1,2,7,8],.fork 9 [0] [.skip,.excess 1 [2,3,9],.excess 2 [1,3,7,9],.excess 3 [1,4,2,9],.cycle 9 [0,6,4],.cycle 9 [0,6,7,2,3,4,5],.excess 6 [4,7,0,9],.cycle 9 [0,6,4,3,1,2,7],.cycle 9 [0,6,4,3,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree654 (b : Bounds G x y) (h : Fits G x y 9 [(6,0),(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree654 h (by decide +kernel)

private def subtree655 : Tree :=
  .cycle 6 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree655 (b : Bounds G x y) (h : Fits G x y 9 [(6,1),(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree655 h (by decide +kernel)

private def subtree656 : Tree :=
  .cycle 6 [4,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree656 (b : Bounds G x y) (h : Fits G x y 9 [(6,2),(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree656 h (by decide +kernel)

private def subtree657 : Tree :=
  .cycle 6 [7,2,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree657 (b : Bounds G x y) (h : Fits G x y 9 [(6,3),(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree657 h (by decide +kernel)

private def subtree658 : Tree :=
  .fork 5 [4,6] [.fork 0 [5] [.skip,.skip,.excess 2 [1,3,7,0],.cycle 0 [5,4,3],.cycle 0 [5,6,4],.skip,.cycle 0 [5,4,3,1,2,7,6],.cycle 0 [5,6,4,3,1,2,7],.cycle 0 [5,4,3,1,2,7,8],.fork 9 [0] [.skip,.cycle 9 [0,5,4,6,7,2,1],.cycle 9 [0,5,6,4,3,1,2],.cycle 9 [0,5,4,6,7,2,3],.cycle 9 [0,5,4],.excess 5 [4,6,0,9],.cycle 9 [0,5,4,3,2,7,6],.cycle 9 [0,5,4,3,1,2,7],.cycle 9 [0,5,4,3,2,7,8],.skip]],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,6,7],.cycle 5 [6,4,3,1,2,7,8],.fork 9 [5] [.fork 9 [5,0] [.skip,.cycle 9 [5,4,6,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip],.cycle 9 [5,4,6,7,2,3,1],.excess 2 [1,3,7,9],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,6,4,3,1,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree658 (b : Bounds G x y) (h : Fits G x y 9 [(6,5),(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree658 h (by decide +kernel)

private def subtree659 : Tree :=
  .fork 8 [7,6] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,2],.excess 3 [1,4,2,0],.cycle 0 [8,6,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,2,1,3,4,6],.cycle 0 [8,6,4,3,1,2,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,4,3,2],.cycle 9 [0,8,6,7,2,1,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,3,4,5],.cycle 9 [0,8,7,2,3,4,6],.cycle 9 [0,8,7],.excess 8 [7,6,0,9],.skip]],.cycle 8 [7,2,1],.cycle 8 [6,7,2],.cycle 8 [7,2,3],.cycle 8 [7,6,4],.cycle 8 [6,4,5],.skip,.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,7,6,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,6,4,3,1,2,7],.skip,.skip],.cycle 9 [8,7,6,4,3,2,1],.cycle 9 [8,7,2],.excess 3 [1,4,2,9],.cycle 9 [8,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,6,4,3,1,2,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree659 (b : Bounds G x y) (h : Fits G x y 9 [(6,8),(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree659 h (by decide +kernel)

private def subtree660 : Tree :=
  .fork 9 [6] [.fork 9 [6,0] [.skip,.excess 1 [2,3,9],.cycle 9 [6,7,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [2,8,6,9],.cycle 9 [6,4,3,1,2,7,8],.skip],.excess 1 [2,3,9],.cycle 9 [6,7,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [2,8,6,9],.cycle 9 [6,4,3,1,2,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree660 (b : Bounds G x y) (h : Fits G x y 10 [(6,9),(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree660 h (by decide +kernel)

private theorem certifyFork138 (b : Bounds G x y) (h : Fits G x y 9 [(7,6),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [4,7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree654 b extension
  · exact certifySubtree655 b extension
  · exact certifySubtree656 b extension
  · exact certifySubtree657 b extension
  · exact ((by decide : ¬ possible 6 9 [4,7] 4) admissible).elim
  · exact certifySubtree658 b extension
  · exact ((by decide : ¬ possible 6 9 [4,7] 6) admissible).elim
  · exact ((by decide : ¬ possible 6 9 [4,7] 7) admissible).elim
  · exact certifySubtree659 b extension
  · exact certifySubtree660 b extension

private def subtree661 : Tree :=
  .fork 9 [7] [.fork 0 [9] [.skip,.skip,.cycle 0 [9,7,2],.excess 3 [1,4,2,0],.excess 4 [3,5,6,0],.cycle 0 [9,7,2,1,3,4,5],.cycle 0 [9,7,2,1,3,4,6],.excess 7 [2,8,9,0],.cycle 0 [9,7,8],.skip],.cycle 9 [7,2,1],.excess 2 [1,3,7,9],.cycle 9 [7,2,3],.excess 4 [3,5,6,9],.fork 9 [7,5] [.fork 5 [4,9] [.cycle 5 [4,3,1,2,7,9,0],.cycle 5 [4,3,1],.cycle 5 [4,3,2],.excess 3 [1,4,2,5],.skip,.skip,.cycle 5 [9,7,2,1,3,4,6],.excess 7 [2,8,9,5],.cycle 5 [9,7,8],.skip],.cycle 9 [7,2,1],.excess 2 [1,3,7,9],.cycle 9 [7,2,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.skip,.cycle 9 [5,4,3,1,2,7,8],.skip],.fork 9 [7,6] [.fork 6 [4,9] [.cycle 6 [4,3,1,2,7,9,0],.cycle 6 [4,3,1],.cycle 6 [4,3,2],.excess 3 [1,4,2,6],.skip,.cycle 6 [9,7,2,1,3,4,5],.skip,.excess 7 [2,8,9,6],.cycle 6 [9,7,8],.skip],.cycle 9 [7,2,1],.excess 2 [1,3,7,9],.cycle 9 [7,2,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.skip,.cycle 9 [6,4,3,1,2,7,8],.skip],.skip,.fork 9 [7,8] [.fork 8 [7,9] [.cycle 8 [7,9,0],.cycle 8 [7,2,1],.cycle 8 [9,7,2],.cycle 8 [7,2,3],.excess 4 [3,5,6,8],.cycle 8 [9,7,2,1,3,4,5],.cycle 8 [9,7,2,1,3,4,6],.skip,.skip,.skip],.cycle 9 [7,2,1],.cycle 9 [8,7,2],.cycle 9 [7,2,3],.excess 4 [3,5,6,9],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,2,1,3,4,6],.skip,.skip,.skip],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree661 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree661 h (by decide +kernel)

private theorem certifyFork139 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [2,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork136 b extension
  · exact certifySubtree644 b extension
  · exact ((by decide : ¬ possible 7 9 [2,8] 2) admissible).elim
  · exact certifySubtree645 b extension
  · exact certifySubtree646 b extension
  · exact certifyFork137 b extension
  · exact certifyFork138 b extension
  · exact ((by decide : ¬ possible 7 9 [2,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [2,8] 8) admissible).elim
  · exact certifySubtree661 b extension

private theorem certifyFork140 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork129 b extension
  · exact certifySubtree600 b extension
  · exact ((by decide : ¬ possible 7 8 [2] 2) admissible).elim
  · exact certifySubtree601 b extension
  · exact certifySubtree602 b extension
  · exact certifyFork132 b extension
  · exact certifyFork135 b extension
  · exact ((by decide : ¬ possible 7 8 [2] 7) admissible).elim
  · exact certifyFork139 b extension
  · exact ((by decide : ¬ possible 7 8 [2] 9) admissible).elim

private theorem certifyFork141 (b : Bounds G x y) (h : Fits G x y 7 [(3,2),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork125 b extension
  · exact ((by decide : ¬ possible 2 7 [1,3] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,3] 2) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,3] 3) admissible).elim
  · exact certifySubtree575 b extension
  · exact certifySubtree576 b extension
  · exact certifySubtree577 b extension
  · exact certifyFork140 b extension
  · exact ((by decide : ¬ possible 2 7 [1,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,3] 9) admissible).elim

private def subtree662 : Tree :=
  .cycle 2 [0,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree662 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(0,2),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree662 h (by decide +kernel)

private def subtree663 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree663 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(0,2),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree663 h (by decide +kernel)

private def subtree664 : Tree :=
  .cycle 2 [1,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree664 (b : Bounds G x y) (h : Fits G x y 7 [(2,5),(0,2),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree664 h (by decide +kernel)

private def subtree665 : Tree :=
  .fork 6 [4,2] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.skip,.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.fork 7 [6] [.cycle 7 [6,4,5,3,1,2,0],.cycle 7 [6,4,3,5,0,2,1],.excess 2 [1,0,6,7],.cycle 7 [6,4,3],.excess 4 [3,5,6,7],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.fork 7 [6,8] [.cycle 7 [6,4,5,3,1,2,0],.cycle 7 [6,4,3,5,0,2,1],.excess 2 [1,0,6,7],.cycle 7 [6,4,3],.excess 4 [3,5,6,7],.cycle 7 [6,4,3,1,2,0,5],.skip,.skip,.skip,.fork 9 [7] [.cycle 9 [7,6,4,3,1,2,0],.cycle 9 [7,6,4,5,0,2,1],.cycle 9 [7,6,4,3,5,0,2],.cycle 9 [7,6,2,0,5,4,3],.cycle 9 [7,6,4],.cycle 9 [7,6,2,1,3,4,5],.excess 6 [4,2,7,9],.skip,.fork 9 [7,8] [.cycle 9 [7,6,4,3,1,2,0],.cycle 9 [7,6,4,5,0,2,1],.cycle 9 [7,6,4,3,5,0,2],.cycle 9 [7,6,2,0,5,4,3],.cycle 9 [7,6,4],.cycle 9 [7,6,2,1,3,4,5],.cycle 9 [8,7,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree665 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(0,2),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree665 h (by decide +kernel)

private def subtree666 : Tree :=
  .fork 7 [2] [.excess 0 [5,2,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.excess 4 [3,5,6,7],.cycle 7 [2,0,5],.fork 7 [2,6] [.cycle 7 [6,4,5,3,1,2,0],.cycle 7 [6,4,3,5,0,2,1],.skip,.cycle 7 [2,1,3],.excess 4 [3,5,6,7],.cycle 7 [2,0,5],.skip,.skip,.fork 6 [4,7] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.excess 2 [1,0,7,6],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.skip,.cycle 6 [4,3,5,0,2,7,8],.fork 9 [6] [.cycle 9 [6,4,5,3,1,2,0],.cycle 9 [6,4,3,5,0,2,1],.cycle 9 [6,7,2],.cycle 9 [6,4,3],.cycle 9 [6,7,2,1,3,5,4],.cycle 9 [6,4,3,1,2,0,5],.skip,.cycle 9 [6,4,3,5,0,2,7],.cycle 9 [6,4,3,1,2,7,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,4,5,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,5,8],.excess 4 [3,5,6,8],.excess 5 [4,3,0,8],.cycle 8 [7,2,1,3,5,4,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,4,5,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,5,8],.excess 4 [3,5,6,8],.excess 5 [4,3,0,8],.cycle 8 [7,2,1,3,5,4,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree666 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(0,2),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree666 h (by decide +kernel)

private theorem certifyFork142 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 2 7 [1,0] 0) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 2) admissible).elim
  · exact certifySubtree662 b extension
  · exact certifySubtree663 b extension
  · exact certifySubtree664 b extension
  · exact certifySubtree665 b extension
  · exact certifySubtree666 b extension
  · exact ((by decide : ¬ possible 2 7 [1,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 9) admissible).elim

private def subtree667 : Tree :=
  .cycle 0 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree667 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree667 h (by decide +kernel)

private def subtree668 : Tree :=
  .cycle 0 [5,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree668 (b : Bounds G x y) (h : Fits G x y 7 [(0,4),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree668 h (by decide +kernel)

private def subtree669 : Tree :=
  .cycle 0 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree669 (b : Bounds G x y) (h : Fits G x y 7 [(0,6),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree669 h (by decide +kernel)

private def subtree670 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree670 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree670 h (by decide +kernel)

private def subtree671 : Tree :=
  .fork 7 [0,2] [.skip,.excess 1 [2,3,7],.skip,.cycle 7 [0,5,3],.cycle 7 [0,5,4],.excess 5 [4,3,0,7],.fork 6 [4,7] [.cycle 6 [4,5,3,1,2,7,0],.cycle 6 [4,3,1],.cycle 6 [7,0,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,1,2,7,0,5],.skip,.skip,.fork 2 [1,7] [.cycle 2 [1,3,5,4,6,7,0],.skip,.skip,.excess 3 [1,4,5,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,7,0,5],.cycle 2 [1,3,4,5,0,7,6],.skip,.cycle 2 [1,3,5,0,7,6,8],.fork 9 [2] [.cycle 9 [2,1,3,4,6,7,0],.cycle 9 [2,7,0,5,4,3,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.excess 5 [4,3,0,9],.cycle 9 [2,1,3,5,0,7,6],.cycle 9 [2,1,3,4,5,0,7],.cycle 9 [2,1,3,5,4,6,8],.skip]]],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,4,5,0],.cycle 8 [7,2,1],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,5,8],.excess 4 [3,5,6,8],.cycle 8 [7,0,5],.cycle 8 [7,2,1,3,5,4,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,4,5,0],.cycle 8 [7,2,1],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,5,8],.excess 4 [3,5,6,8],.cycle 8 [7,0,5],.cycle 8 [7,2,1,3,5,4,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree671 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree671 h (by decide +kernel)

private def subtree672 : Tree :=
  .cycle 7 [0,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree672 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree672 h (by decide +kernel)

private def subtree673 : Tree :=
  .cycle 7 [0,5,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree673 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree673 h (by decide +kernel)

private def subtree674 : Tree :=
  .excess 5 [4,3,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree674 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree674 h (by decide +kernel)

private def subtree675 : Tree :=
  .fork 6 [4,7] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.cycle 6 [7,0,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.skip,.fork 8 [6] [.cycle 8 [6,7,0],.cycle 8 [6,7,0,5,4,3,1],.cycle 8 [6,7,0,5,3,1,2],.cycle 8 [6,4,3],.excess 4 [3,5,6,8],.cycle 8 [6,4,5],.skip,.fork 8 [6,7] [.cycle 8 [6,7,0],.cycle 8 [6,7,0,5,4,3,1],.cycle 8 [6,7,0,5,3,1,2],.cycle 8 [6,4,3],.cycle 8 [7,6,4],.cycle 8 [6,4,5],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,6,7,0,5,3,1],.cycle 9 [8,6,4,5,3,1,2],.cycle 9 [8,6,7,0,5,4,3],.cycle 9 [8,6,4],.excess 5 [4,3,0,9],.cycle 9 [8,7,0,5,3,4,6],.cycle 9 [8,6,4,3,5,0,7],.skip,.skip]],.skip,.fork 9 [8] [.excess 0 [5,7,9],.cycle 9 [8,6,7,0,5,3,1],.cycle 9 [8,6,4,5,3,1,2],.cycle 9 [8,6,7,0,5,4,3],.cycle 9 [8,6,4],.excess 5 [4,3,0,9],.excess 6 [4,7,8,9],.cycle 9 [8,6,4,3,5,0,7],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree675 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree675 h (by decide +kernel)

private def subtree676 : Tree :=
  .fork 8 [7] [.excess 0 [5,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,5,8],.excess 4 [3,5,6,8],.cycle 8 [7,0,5],.fork 8 [7,6] [.excess 0 [5,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,5,4,3,1,2],.cycle 8 [6,4,3],.excess 4 [3,5,6,8],.cycle 8 [7,0,5],.skip,.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,5,4,3,1],.cycle 9 [8,7,0,5,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,6,4],.excess 5 [4,3,0,9],.cycle 9 [8,7,0,5,3,4,6],.cycle 9 [8,6,4,3,5,0,7],.skip,.skip]],.skip,.skip,.fork 8 [7,9] [.excess 0 [5,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,5,8],.excess 4 [3,5,6,8],.cycle 8 [7,0,5],.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,5,4,3,1],.cycle 9 [8,7,0,5,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,6,4],.excess 5 [4,3,0,9],.cycle 9 [8,7,0,5,3,4,6],.cycle 9 [8,6,4,3,5,0,7],.skip,.skip],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree676 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree676 h (by decide +kernel)

private theorem certifyFork143 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree670 b extension
  · exact certifySubtree671 b extension
  · exact certifySubtree672 b extension
  · exact certifySubtree673 b extension
  · exact certifySubtree674 b extension
  · exact certifySubtree675 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree676 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork144 (b : Bounds G x y) (h : Fits G x y 7 [(5,0),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [5] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [5] 1) admissible).elim
  · exact certifyFork142 b extension
  · exact certifySubtree667 b extension
  · exact certifySubtree668 b extension
  · exact ((by decide : ¬ possible 0 7 [5] 5) admissible).elim
  · exact certifySubtree669 b extension
  · exact certifyFork143 b extension
  · exact ((by decide : ¬ possible 0 7 [5] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [5] 9) admissible).elim

private def subtree677 : Tree :=
  .cycle 5 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree677 (b : Bounds G x y) (h : Fits G x y 7 [(5,1),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree677 h (by decide +kernel)

private def subtree678 : Tree :=
  .cycle 5 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree678 (b : Bounds G x y) (h : Fits G x y 7 [(5,2),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree678 h (by decide +kernel)

private def subtree679 : Tree :=
  .cycle 5 [3,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree679 (b : Bounds G x y) (h : Fits G x y 7 [(5,6),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree679 h (by decide +kernel)

private def subtree680 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree680 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree680 h (by decide +kernel)

private def subtree681 : Tree :=
  .fork 0 [7] [.skip,.skip,.fork 6 [4] [.cycle 6 [4,5,3,1,2,7,0],.cycle 6 [4,3,1],.excess 2 [1,7,0,6],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,1,2,0,7,5],.skip,.cycle 6 [4,5,3,1,2,0,7],.fork 6 [4,8] [.cycle 6 [4,5,3,1,2,7,0],.cycle 6 [4,3,1],.excess 2 [1,7,0,6],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,1,2,0,7,5],.skip,.cycle 6 [4,5,3,1,2,0,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,5,7,2,1],.cycle 9 [6,4,3,5,7,0,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,0,7],.fork 9 [6,8] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,5,7,2,1],.cycle 9 [6,4,3,5,7,0,2],.cycle 9 [6,4,3],.cycle 9 [8,6,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,0,7],.skip,.skip],.skip]]],.cycle 0 [7,5,3],.cycle 0 [7,5,4],.excess 5 [4,3,7,0],.cycle 0 [7,2,1,3,5,4,6],.skip,.fork 8 [0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,5,4,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [0,7,2,1,3,5,4],.cycle 8 [0,7,5],.cycle 8 [0,7,2,1,3,4,6],.excess 7 [5,0,2,8],.skip,.fork 8 [0,9] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,5,4,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [0,7,2,1,3,5,4],.cycle 8 [0,7,5],.cycle 8 [0,7,2,1,3,4,6],.excess 7 [5,0,2,8],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree681 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree681 h (by decide +kernel)

private def subtree682 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree682 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree682 h (by decide +kernel)

private def subtree683 : Tree :=
  .cycle 7 [5,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree683 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree683 h (by decide +kernel)

private def subtree684 : Tree :=
  .cycle 7 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree684 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree684 h (by decide +kernel)

private def subtree685 : Tree :=
  .fork 8 [7] [.cycle 8 [7,5,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,5,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree685 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree685 h (by decide +kernel)

private def subtree686 : Tree :=
  .cycle 0 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree686 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree686 h (by decide +kernel)

private def subtree687 : Tree :=
  .cycle 0 [7,5,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree687 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree687 h (by decide +kernel)

private def subtree688 : Tree :=
  .excess 5 [4,3,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree688 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree688 h (by decide +kernel)

private def subtree689 : Tree :=
  .fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [0,7,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.cycle 6 [4,5,7],.cycle 6 [0,7,8],.fork 2 [1] [.excess 0 [7,6,2],.skip,.skip,.excess 3 [1,4,5,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,0,7,5],.cycle 2 [1,3,4,5,7,0,6],.cycle 2 [1,3,5,4,6,0,7],.cycle 2 [1,3,4,6,0,7,8],.cycle 2 [1,3,5,7,0,6,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree689 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree689 h (by decide +kernel)

private def subtree690 : Tree :=
  .fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,5,4,3,1,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [0,7,5],.fork 6 [4,8] [.cycle 6 [8,7,0],.cycle 6 [4,3,1],.cycle 6 [8,7,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.cycle 6 [4,5,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,5,7,8,0],.cycle 9 [6,8,7,5,4,3,1],.cycle 9 [6,8,7,5,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,8,0,7,5,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,8,7],.cycle 9 [6,4,3,5,7,0,8],.skip]],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,0,7,5,4,3,1],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,5,6,9],.cycle 9 [8,7,5],.cycle 9 [8,0,7,5,3,4,6],.cycle 9 [8,0,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree690 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree690 h (by decide +kernel)

private def subtree691 : Tree :=
  .fork 9 [0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,5,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,5],.fork 9 [0,6] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,5,4,3,1,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [0,7,5],.skip,.excess 7 [5,0,8,9],.cycle 9 [0,7,8],.skip],.excess 7 [5,0,8,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree691 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree691 h (by decide +kernel)

private theorem certifyFork145 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree685 b extension
  · exact certifySubtree686 b extension
  · exact certifySubtree687 b extension
  · exact certifySubtree688 b extension
  · exact certifySubtree689 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifySubtree690 b extension
  · exact certifySubtree691 b extension

private theorem certifyFork146 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [5,0] 0) admissible).elim
  · exact certifySubtree680 b extension
  · exact certifySubtree681 b extension
  · exact certifySubtree682 b extension
  · exact certifySubtree683 b extension
  · exact ((by decide : ¬ possible 7 8 [5,0] 5) admissible).elim
  · exact certifySubtree684 b extension
  · exact ((by decide : ¬ possible 7 8 [5,0] 7) admissible).elim
  · exact certifyFork145 b extension
  · exact ((by decide : ¬ possible 7 8 [5,0] 9) admissible).elim

private def subtree692 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree692 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree692 h (by decide +kernel)

private def subtree693 : Tree :=
  .fork 0 [7] [.skip,.skip,.fork 6 [4] [.cycle 6 [4,5,3,1,2,7,0],.cycle 6 [4,3,1],.excess 2 [1,7,0,6],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,1,2,0,7,5],.skip,.cycle 6 [4,5,3,1,2,0,7],.fork 6 [4,8] [.cycle 6 [4,5,3,1,2,7,0],.cycle 6 [4,3,1],.excess 2 [1,7,0,6],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,1,2,0,7,5],.skip,.cycle 6 [4,5,3,1,2,0,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,5,7,2,1],.cycle 9 [6,4,3,5,7,0,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,0,7],.fork 9 [6,8] [.cycle 9 [6,4,3,1,2,7,0],.cycle 9 [6,4,3,5,7,2,1],.cycle 9 [6,4,3,5,7,0,2],.cycle 9 [6,4,3],.cycle 9 [8,6,4],.cycle 9 [6,4,3,1,2,7,5],.skip,.cycle 9 [6,4,3,1,2,0,7],.skip,.skip],.skip]]],.cycle 0 [7,5,3],.cycle 0 [7,5,4],.excess 5 [4,3,7,0],.cycle 0 [7,2,1,3,5,4,6],.skip,.fork 8 [0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,5,4,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [0,7,2,1,3,5,4],.cycle 8 [0,7,5],.cycle 8 [0,7,2,1,3,4,6],.excess 7 [5,2,0,8],.skip,.fork 8 [0,9] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,5,4,3,1,2],.excess 3 [1,4,5,8],.cycle 8 [0,7,2,1,3,5,4],.cycle 8 [0,7,5],.cycle 8 [0,7,2,1,3,4,6],.excess 7 [5,2,0,8],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree693 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree693 h (by decide +kernel)

private def subtree694 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree694 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree694 h (by decide +kernel)

private def subtree695 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree695 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree695 h (by decide +kernel)

private def subtree696 : Tree :=
  .cycle 7 [5,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree696 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree696 h (by decide +kernel)

private def subtree697 : Tree :=
  .cycle 7 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree697 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree697 h (by decide +kernel)

private def subtree698 : Tree :=
  .fork 0 [8] [.skip,.skip,.cycle 0 [8,7,5,4,3,1,2],.excess 3 [1,4,5,0],.cycle 0 [8,7,2,1,3,5,4],.cycle 0 [8,7,5],.cycle 0 [8,7,2,1,3,4,6],.excess 7 [5,2,8,0],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,1,3,5],.cycle 9 [0,8,7,5,3,4,6],.cycle 9 [0,8,7],.fork 9 [0,8] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,1,3,5],.cycle 9 [0,8,7,5,3,4,6],.cycle 9 [0,8,7],.skip,.skip],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree698 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree698 h (by decide +kernel)

private def subtree699 : Tree :=
  .cycle 8 [7,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree699 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree699 h (by decide +kernel)

private def subtree700 : Tree :=
  .fork 8 [7,2] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,5,4,3,1,2],.excess 3 [1,4,5,0],.cycle 0 [8,7,2,1,3,5,4],.cycle 0 [8,7,5],.cycle 0 [8,7,2,1,3,4,6],.cycle 0 [8,2,1,3,4,5,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,3,1,2],.cycle 9 [0,8,2,7,5,4,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,1,3,5],.cycle 9 [0,8,7,5,3,4,6],.cycle 9 [0,8,7],.excess 8 [7,2,0,9],.skip]],.cycle 8 [7,2,1],.skip,.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [2,7,5],.cycle 8 [7,2,1,3,5,4,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,2,1],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,2,1,3,4,5,7],.skip,.skip],.cycle 9 [8,2,1],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,2,1,3,4,5,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree700 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree700 h (by decide +kernel)

private def subtree701 : Tree :=
  .cycle 8 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree701 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree701 h (by decide +kernel)

private def subtree702 : Tree :=
  .cycle 8 [7,5,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree702 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree702 h (by decide +kernel)

private def subtree703 : Tree :=
  .excess 5 [4,3,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree703 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree703 h (by decide +kernel)

private def subtree704 : Tree :=
  .cycle 8 [7,2,1,3,5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree704 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree704 h (by decide +kernel)

private def subtree705 : Tree :=
  .fork 9 [8] [.fork 9 [8,0] [.skip,.excess 1 [2,3,9],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.excess 7 [5,2,8,9],.skip,.skip],.excess 1 [2,3,9],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.excess 7 [5,2,8,9],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree705 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree705 h (by decide +kernel)

private theorem certifyFork147 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree698 b extension
  · exact certifySubtree699 b extension
  · exact certifySubtree700 b extension
  · exact certifySubtree701 b extension
  · exact certifySubtree702 b extension
  · exact certifySubtree703 b extension
  · exact certifySubtree704 b extension
  · exact ((by decide : ¬ possible 8 9 [7] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7] 8) admissible).elim
  · exact certifySubtree705 b extension

private theorem certifyFork148 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree693 b extension
  · exact certifySubtree694 b extension
  · exact ((by decide : ¬ possible 7 8 [5,2] 2) admissible).elim
  · exact certifySubtree695 b extension
  · exact certifySubtree696 b extension
  · exact ((by decide : ¬ possible 7 8 [5,2] 5) admissible).elim
  · exact certifySubtree697 b extension
  · exact ((by decide : ¬ possible 7 8 [5,2] 7) admissible).elim
  · exact certifyFork147 b extension
  · exact ((by decide : ¬ possible 7 8 [5,2] 9) admissible).elim

private def subtree706 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree706 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree706 h (by decide +kernel)

private def subtree707 : Tree :=
  .cycle 7 [5,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree707 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree707 h (by decide +kernel)

private def subtree708 : Tree :=
  .cycle 7 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree708 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree708 h (by decide +kernel)

private def subtree709 : Tree :=
  .fork 8 [7] [.cycle 8 [7,5,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,5,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree709 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree709 h (by decide +kernel)

private def subtree710 : Tree :=
  .cycle 0 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree710 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree710 h (by decide +kernel)

private def subtree711 : Tree :=
  .cycle 0 [7,5,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree711 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree711 h (by decide +kernel)

private def subtree712 : Tree :=
  .excess 5 [4,3,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree712 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree712 h (by decide +kernel)

private def subtree713 : Tree :=
  .fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [0,7,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.cycle 6 [4,5,7],.cycle 6 [0,7,8],.fork 2 [1] [.excess 0 [7,6,2],.skip,.skip,.excess 3 [1,4,5,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,0,7,5],.cycle 2 [1,3,4,5,7,0,6],.cycle 2 [1,3,5,4,6,0,7],.cycle 2 [1,3,4,6,0,7,8],.cycle 2 [1,3,5,7,0,6,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree713 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree713 h (by decide +kernel)

private def subtree714 : Tree :=
  .fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,5,4,3,1,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [0,7,5],.fork 6 [4,8] [.cycle 6 [8,7,0],.cycle 6 [4,3,1],.cycle 6 [8,7,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.cycle 6 [4,5,7],.skip,.fork 9 [6] [.cycle 9 [6,4,3,5,7,8,0],.cycle 9 [6,8,7,5,4,3,1],.cycle 9 [6,8,7,5,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,8,0,7,5,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,8,7],.cycle 9 [6,4,3,5,7,0,8],.skip]],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,0,7,5,4,3,1],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,5,6,9],.cycle 9 [8,7,5],.cycle 9 [8,0,7,5,3,4,6],.cycle 9 [8,0,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree714 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree714 h (by decide +kernel)

private def subtree715 : Tree :=
  .fork 9 [0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,5,4,3,1,2],.excess 3 [1,4,5,9],.excess 4 [3,5,6,9],.cycle 9 [0,7,5],.fork 9 [0,6] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,5,4,3,1,2],.cycle 9 [6,4,3],.excess 4 [3,5,6,9],.cycle 9 [0,7,5],.skip,.excess 7 [5,8,0,9],.cycle 9 [0,7,8],.skip],.excess 7 [5,8,0,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree715 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree715 h (by decide +kernel)

private theorem certifyFork149 (b : Bounds G x y) (h : Fits G x y 9 [(7,0),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree709 b extension
  · exact certifySubtree710 b extension
  · exact certifySubtree711 b extension
  · exact certifySubtree712 b extension
  · exact certifySubtree713 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifySubtree714 b extension
  · exact certifySubtree715 b extension

private def subtree716 : Tree :=
  .cycle 7 [5,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree716 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree716 h (by decide +kernel)

private def subtree717 : Tree :=
  .fork 0 [8] [.skip,.skip,.cycle 0 [8,7,5,4,3,1,2],.excess 3 [1,4,5,0],.cycle 0 [8,7,2,1,3,5,4],.cycle 0 [8,7,5],.cycle 0 [8,7,2,1,3,4,6],.excess 7 [5,8,2,0],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,1,3,5],.cycle 9 [0,8,7,5,3,4,6],.cycle 9 [0,8,7],.fork 9 [0,8] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,1,3,5],.cycle 9 [0,8,7,5,3,4,6],.cycle 9 [0,8,7],.skip,.skip],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree717 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree717 h (by decide +kernel)

private def subtree718 : Tree :=
  .cycle 8 [7,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree718 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree718 h (by decide +kernel)

private def subtree719 : Tree :=
  .fork 8 [7,2] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,5,4,3,1,2],.excess 3 [1,4,5,0],.cycle 0 [8,7,2,1,3,5,4],.cycle 0 [8,7,5],.cycle 0 [8,7,2,1,3,4,6],.cycle 0 [8,2,1,3,4,5,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,5,4,3,1],.cycle 9 [0,8,7,5,3,1,2],.cycle 9 [0,8,2,7,5,4,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,2,1,3,5],.cycle 9 [0,8,7,5,3,4,6],.cycle 9 [0,8,7],.excess 8 [7,2,0,9],.skip]],.cycle 8 [7,2,1],.skip,.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [2,7,5],.cycle 8 [7,2,1,3,5,4,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,2,1],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,2,1,3,4,5,7],.skip,.skip],.cycle 9 [8,2,1],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.cycle 9 [8,2,1,3,4,5,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree719 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree719 h (by decide +kernel)

private def subtree720 : Tree :=
  .cycle 8 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree720 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree720 h (by decide +kernel)

private def subtree721 : Tree :=
  .cycle 8 [7,5,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree721 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree721 h (by decide +kernel)

private def subtree722 : Tree :=
  .excess 5 [4,3,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree722 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree722 h (by decide +kernel)

private def subtree723 : Tree :=
  .cycle 8 [7,2,1,3,5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree723 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree723 h (by decide +kernel)

private def subtree724 : Tree :=
  .fork 9 [8] [.fork 9 [8,0] [.skip,.excess 1 [2,3,9],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.excess 7 [5,8,2,9],.skip,.skip],.excess 1 [2,3,9],.cycle 9 [8,7,5,4,3,1,2],.excess 3 [1,4,5,9],.cycle 9 [8,7,2,1,3,5,4],.cycle 9 [8,7,5],.cycle 9 [8,7,2,1,3,4,6],.excess 7 [5,8,2,9],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree724 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree724 h (by decide +kernel)

private theorem certifyFork150 (b : Bounds G x y) (h : Fits G x y 9 [(7,2),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree717 b extension
  · exact certifySubtree718 b extension
  · exact certifySubtree719 b extension
  · exact certifySubtree720 b extension
  · exact certifySubtree721 b extension
  · exact certifySubtree722 b extension
  · exact certifySubtree723 b extension
  · exact ((by decide : ¬ possible 8 9 [7] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7] 8) admissible).elim
  · exact certifySubtree724 b extension

private def subtree725 : Tree :=
  .cycle 7 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree725 (b : Bounds G x y) (h : Fits G x y 9 [(7,3),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree725 h (by decide +kernel)

private def subtree726 : Tree :=
  .cycle 7 [5,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree726 (b : Bounds G x y) (h : Fits G x y 9 [(7,4),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree726 h (by decide +kernel)

private def subtree727 : Tree :=
  .cycle 7 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree727 (b : Bounds G x y) (h : Fits G x y 9 [(7,6),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree727 h (by decide +kernel)

private def subtree728 : Tree :=
  .fork 0 [9] [.skip,.skip,.cycle 0 [9,7,5,4,3,1,2],.excess 3 [1,4,5,0],.excess 4 [3,5,6,0],.cycle 0 [9,7,5],.fork 9 [7,0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,6,4,5,3,1,2],.cycle 9 [7,5,3],.cycle 9 [7,5,4],.excess 5 [4,3,7,9],.fork 8 [7] [.cycle 8 [7,5,3,4,6,9,0],.cycle 8 [7,9,0,6,4,3,1],.cycle 8 [7,9,6,4,3,1,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [7,9,0,6,4,3,5],.cycle 8 [7,9,6],.skip,.skip,.cycle 8 [7,5,3,4,6,0,9]],.skip,.cycle 9 [0,6,4,3,5,7,8],.skip],.excess 7 [5,8,9,0],.cycle 0 [9,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree728 (b : Bounds G x y) (h : Fits G x y 10 [(9,0),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree728 h (by decide +kernel)

private def subtree729 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree729 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree729 h (by decide +kernel)

private def subtree730 : Tree :=
  .fork 8 [7] [.fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [7,9,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.cycle 8 [7,5,4,3,1,2,9]],.excess 1 [2,3,8],.cycle 8 [7,9,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.cycle 8 [7,5,4,3,1,2,9]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree730 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree730 h (by decide +kernel)

private def subtree731 : Tree :=
  .cycle 9 [7,5,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree731 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree731 h (by decide +kernel)

private def subtree732 : Tree :=
  .cycle 9 [7,5,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree732 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree732 h (by decide +kernel)

private def subtree733 : Tree :=
  .excess 5 [4,3,7,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree733 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree733 h (by decide +kernel)

private def subtree734 : Tree :=
  .fork 6 [4,9] [.fork 2 [1] [.cycle 2 [1,3,5,7,9,6,0],.skip,.skip,.excess 3 [1,4,5,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,9,7,5],.cycle 2 [1,3,4,5,7,9,6],.cycle 2 [1,3,5,4,6,9,7],.cycle 2 [1,3,4,6,9,7,8],.fork 2 [1,9] [.cycle 2 [1,3,5,7,9,6,0],.skip,.skip,.excess 3 [1,4,5,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,9,7,5],.cycle 2 [1,3,4,5,7,9,6],.cycle 2 [1,3,5,4,6,9,7],.cycle 2 [1,3,4,6,9,7,8],.skip]],.cycle 6 [4,3,1],.cycle 6 [9,7,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.cycle 6 [4,5,7],.cycle 6 [9,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree734 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree734 h (by decide +kernel)

private def subtree735 : Tree :=
  .fork 9 [7,8] [.fork 0 [9] [.skip,.skip,.cycle 0 [9,7,5,4,3,1,2],.excess 3 [1,4,5,0],.excess 4 [3,5,6,0],.cycle 0 [9,7,5],.cycle 0 [9,8,7,5,3,4,6],.cycle 0 [9,8,7],.cycle 0 [9,7,8],.skip],.excess 1 [2,3,9],.cycle 9 [8,7,5,4,3,1,2],.cycle 9 [7,5,3],.cycle 9 [7,5,4],.cycle 9 [8,7,5],.fork 8 [7,9] [.fork 6 [4,9] [.cycle 6 [4,3,5,7,9,8,0],.cycle 6 [4,3,1],.cycle 6 [9,7,5,4,3,1,2],.cycle 6 [4,5,3],.skip,.cycle 6 [4,3,5],.skip,.cycle 6 [4,5,7],.cycle 6 [9,7,8],.skip],.cycle 8 [7,9,6,4,5,3,1],.cycle 8 [7,9,6,4,3,1,2],.cycle 8 [7,5,3],.cycle 8 [7,5,4],.cycle 8 [9,7,5],.cycle 8 [7,9,6],.skip,.skip,.skip],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree735 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree735 h (by decide +kernel)

private theorem certifyFork151 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree728 b extension
  · exact certifySubtree729 b extension
  · exact certifySubtree730 b extension
  · exact certifySubtree731 b extension
  · exact certifySubtree732 b extension
  · exact certifySubtree733 b extension
  · exact certifySubtree734 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 7) admissible).elim
  · exact certifySubtree735 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 9) admissible).elim

private theorem certifyFork152 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork149 b extension
  · exact certifySubtree716 b extension
  · exact certifyFork150 b extension
  · exact certifySubtree725 b extension
  · exact certifySubtree726 b extension
  · exact ((by decide : ¬ possible 7 9 [5,8] 5) admissible).elim
  · exact certifySubtree727 b extension
  · exact ((by decide : ¬ possible 7 9 [5,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [5,8] 8) admissible).elim
  · exact certifyFork151 b extension

private theorem certifyFork153 (b : Bounds G x y) (h : Fits G x y 8 [(5,7),(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork146 b extension
  · exact certifySubtree692 b extension
  · exact certifyFork148 b extension
  · exact certifySubtree706 b extension
  · exact certifySubtree707 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 5) admissible).elim
  · exact certifySubtree708 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 7) admissible).elim
  · exact certifyFork152 b extension
  · exact ((by decide : ¬ possible 7 8 [5] 9) admissible).elim

private theorem certifyFork154 (b : Bounds G x y) (h : Fits G x y 7 [(3,5),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 5) (l := [4,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork144 b extension
  · exact certifySubtree677 b extension
  · exact certifySubtree678 b extension
  · exact ((by decide : ¬ possible 5 7 [4,3] 3) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,3] 4) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,3] 5) admissible).elim
  · exact certifySubtree679 b extension
  · exact certifyFork153 b extension
  · exact ((by decide : ¬ possible 5 7 [4,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 5 7 [4,3] 9) admissible).elim

private def subtree736 : Tree :=
  .cycle 2 [0,6,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree736 (b : Bounds G x y) (h : Fits G x y 7 [(2,3),(0,2),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree736 h (by decide +kernel)

private def subtree737 : Tree :=
  .cycle 2 [1,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree737 (b : Bounds G x y) (h : Fits G x y 7 [(2,4),(0,2),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree737 h (by decide +kernel)

private def subtree738 : Tree :=
  .fork 5 [4,2] [.cycle 5 [4,6,0],.cycle 5 [4,3,1],.skip,.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.fork 7 [5] [.cycle 7 [5,4,6,3,1,2,0],.cycle 7 [5,4,3,6,0,2,1],.excess 2 [1,0,5,7],.cycle 7 [5,4,3],.excess 4 [3,5,6,7],.skip,.cycle 7 [5,4,3,1,2,0,6],.skip,.fork 7 [5,8] [.cycle 7 [5,4,6,3,1,2,0],.cycle 7 [5,4,3,6,0,2,1],.excess 2 [1,0,5,7],.cycle 7 [5,4,3],.excess 4 [3,5,6,7],.skip,.cycle 7 [5,4,3,1,2,0,6],.skip,.skip,.fork 9 [7] [.cycle 9 [7,5,4,3,1,2,0],.cycle 9 [7,5,4,6,0,2,1],.cycle 9 [7,5,4,3,6,0,2],.cycle 9 [7,5,2,0,6,4,3],.cycle 9 [7,5,4],.excess 5 [4,2,7,9],.cycle 9 [7,5,2,1,3,4,6],.skip,.fork 9 [7,8] [.cycle 9 [7,5,4,3,1,2,0],.cycle 9 [7,5,4,6,0,2,1],.cycle 9 [7,5,4,3,6,0,2],.cycle 9 [7,5,2,0,6,4,3],.cycle 9 [7,5,4],.cycle 9 [8,7,5],.cycle 9 [7,5,2,1,3,4,6],.skip,.skip,.skip],.skip]]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree738 (b : Bounds G x y) (h : Fits G x y 7 [(2,5),(0,2),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree738 h (by decide +kernel)

private def subtree739 : Tree :=
  .cycle 2 [1,3,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree739 (b : Bounds G x y) (h : Fits G x y 7 [(2,6),(0,2),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree739 h (by decide +kernel)

private def subtree740 : Tree :=
  .fork 7 [2] [.excess 0 [6,2,7],.excess 1 [2,3,7],.skip,.cycle 7 [2,1,3],.excess 4 [3,5,6,7],.fork 7 [2,5] [.cycle 7 [5,4,6,3,1,2,0],.cycle 7 [5,4,3,6,0,2,1],.skip,.cycle 7 [2,1,3],.excess 4 [3,5,6,7],.skip,.cycle 7 [2,0,6],.skip,.fork 5 [4,7] [.cycle 5 [4,6,0],.cycle 5 [4,3,1],.excess 2 [1,0,7,5],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.skip,.cycle 5 [4,3,6,0,2,7,8],.fork 9 [5] [.cycle 9 [5,4,6,3,1,2,0],.cycle 9 [5,4,3,6,0,2,1],.cycle 9 [5,7,2],.cycle 9 [5,4,3],.cycle 9 [5,7,2,1,3,6,4],.skip,.cycle 9 [5,4,3,1,2,0,6],.cycle 9 [5,4,3,6,0,2,7],.cycle 9 [5,4,3,1,2,7,8],.skip]]],.cycle 7 [2,0,6],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,4,6,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,6,8],.excess 4 [3,5,6,8],.cycle 8 [7,2,1,3,6,4,5],.excess 6 [4,3,0,8],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,4,6,0],.cycle 8 [7,2,1],.excess 2 [1,0,7,8],.excess 3 [1,4,6,8],.excess 4 [3,5,6,8],.cycle 8 [7,2,1,3,6,4,5],.excess 6 [4,3,0,8],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree740 (b : Bounds G x y) (h : Fits G x y 8 [(2,7),(0,2),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree740 h (by decide +kernel)

private theorem certifyFork155 (b : Bounds G x y) (h : Fits G x y 7 [(0,2),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 2) (l := [1,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 2 7 [1,0] 0) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 1) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 2) admissible).elim
  · exact certifySubtree736 b extension
  · exact certifySubtree737 b extension
  · exact certifySubtree738 b extension
  · exact certifySubtree739 b extension
  · exact certifySubtree740 b extension
  · exact ((by decide : ¬ possible 2 7 [1,0] 8) admissible).elim
  · exact ((by decide : ¬ possible 2 7 [1,0] 9) admissible).elim

private def subtree741 : Tree :=
  .cycle 0 [6,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree741 (b : Bounds G x y) (h : Fits G x y 7 [(0,3),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree741 h (by decide +kernel)

private def subtree742 : Tree :=
  .cycle 0 [6,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree742 (b : Bounds G x y) (h : Fits G x y 7 [(0,4),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree742 h (by decide +kernel)

private def subtree743 : Tree :=
  .cycle 0 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree743 (b : Bounds G x y) (h : Fits G x y 7 [(0,5),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree743 h (by decide +kernel)

private def subtree744 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree744 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree744 h (by decide +kernel)

private def subtree745 : Tree :=
  .fork 7 [0,2] [.skip,.excess 1 [2,3,7],.skip,.cycle 7 [0,6,3],.cycle 7 [0,6,4],.fork 5 [4,7] [.cycle 5 [4,6,3,1,2,7,0],.cycle 5 [4,3,1],.cycle 5 [7,0,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,1,2,7,0,6],.skip,.fork 2 [1,7] [.cycle 2 [1,3,6,4,5,7,0],.skip,.skip,.excess 3 [1,4,6,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,0,7,5],.cycle 2 [1,3,4,5,7,0,6],.skip,.cycle 2 [1,3,6,0,7,5,8],.fork 9 [2] [.cycle 9 [2,1,3,4,5,7,0],.cycle 9 [2,7,0,6,4,3,1],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.cycle 9 [2,1,3,6,0,7,5],.excess 6 [4,3,0,9],.cycle 9 [2,1,3,4,6,0,7],.cycle 9 [2,1,3,6,4,5,8],.skip]]],.excess 6 [4,3,0,7],.skip,.fork 8 [7] [.cycle 8 [7,2,1,3,4,6,0],.cycle 8 [7,2,1],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,6,8],.excess 4 [3,5,6,8],.cycle 8 [7,2,1,3,6,4,5],.cycle 8 [7,0,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,2,1,3,4,6,0],.cycle 8 [7,2,1],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,6,8],.excess 4 [3,5,6,8],.cycle 8 [7,2,1,3,6,4,5],.cycle 8 [7,0,6],.skip,.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree745 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree745 h (by decide +kernel)

private def subtree746 : Tree :=
  .cycle 7 [0,6,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree746 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree746 h (by decide +kernel)

private def subtree747 : Tree :=
  .cycle 7 [0,6,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree747 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree747 h (by decide +kernel)

private def subtree748 : Tree :=
  .fork 5 [4,7] [.cycle 5 [4,6,0],.cycle 5 [4,3,1],.cycle 5 [7,0,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.skip,.fork 8 [5] [.cycle 8 [5,7,0],.cycle 8 [5,7,0,6,4,3,1],.cycle 8 [5,7,0,6,3,1,2],.cycle 8 [5,4,3],.excess 4 [3,5,6,8],.skip,.cycle 8 [5,4,6],.fork 8 [5,7] [.cycle 8 [5,7,0],.cycle 8 [5,7,0,6,4,3,1],.cycle 8 [5,7,0,6,3,1,2],.cycle 8 [5,4,3],.cycle 8 [7,5,4],.skip,.cycle 8 [5,4,6],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,5,7,0,6,3,1],.cycle 9 [8,5,4,6,3,1,2],.cycle 9 [8,5,7,0,6,4,3],.cycle 9 [8,5,4],.cycle 9 [8,7,0,6,3,4,5],.excess 6 [4,3,0,9],.cycle 9 [8,5,4,3,6,0,7],.skip,.skip]],.skip,.fork 9 [8] [.excess 0 [6,7,9],.cycle 9 [8,5,7,0,6,3,1],.cycle 9 [8,5,4,6,3,1,2],.cycle 9 [8,5,7,0,6,4,3],.cycle 9 [8,5,4],.excess 5 [4,7,8,9],.excess 6 [4,3,0,9],.cycle 9 [8,5,4,3,6,0,7],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree748 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree748 h (by decide +kernel)

private def subtree749 : Tree :=
  .excess 6 [4,3,0,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree749 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree749 h (by decide +kernel)

private def subtree750 : Tree :=
  .fork 8 [7] [.excess 0 [6,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,6,8],.excess 4 [3,5,6,8],.fork 8 [7,5] [.excess 0 [6,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,6,4,3,1,2],.cycle 8 [5,4,3],.excess 4 [3,5,6,8],.skip,.cycle 8 [7,0,6],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,6,4,3,1],.cycle 9 [8,7,0,6,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,5,4],.cycle 9 [8,7,0,6,3,4,5],.excess 6 [4,3,0,9],.cycle 9 [8,5,4,3,6,0,7],.skip,.skip]],.cycle 8 [7,0,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [6,7,8],.excess 1 [2,3,8],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,6,8],.excess 4 [3,5,6,8],.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,7,0,6,4,3,1],.cycle 9 [8,7,0,6,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,5,4],.cycle 9 [8,7,0,6,3,4,5],.excess 6 [4,3,0,9],.cycle 9 [8,5,4,3,6,0,7],.skip,.skip],.cycle 8 [7,0,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree750 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree750 h (by decide +kernel)

private theorem certifyFork156 (b : Bounds G x y) (h : Fits G x y 8 [(0,7),(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [0] 0) admissible).elim
  · exact certifySubtree744 b extension
  · exact certifySubtree745 b extension
  · exact certifySubtree746 b extension
  · exact certifySubtree747 b extension
  · exact certifySubtree748 b extension
  · exact certifySubtree749 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 7) admissible).elim
  · exact certifySubtree750 b extension
  · exact ((by decide : ¬ possible 7 8 [0] 9) admissible).elim

private theorem certifyFork157 (b : Bounds G x y) (h : Fits G x y 7 [(6,0),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 7 [6] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [6] 1) admissible).elim
  · exact certifyFork155 b extension
  · exact certifySubtree741 b extension
  · exact certifySubtree742 b extension
  · exact certifySubtree743 b extension
  · exact ((by decide : ¬ possible 0 7 [6] 6) admissible).elim
  · exact certifyFork156 b extension
  · exact ((by decide : ¬ possible 0 7 [6] 8) admissible).elim
  · exact ((by decide : ¬ possible 0 7 [6] 9) admissible).elim

private def subtree751 : Tree :=
  .cycle 6 [4,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree751 (b : Bounds G x y) (h : Fits G x y 7 [(6,1),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree751 h (by decide +kernel)

private def subtree752 : Tree :=
  .cycle 6 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree752 (b : Bounds G x y) (h : Fits G x y 7 [(6,2),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree752 h (by decide +kernel)

private def subtree753 : Tree :=
  .cycle 6 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree753 (b : Bounds G x y) (h : Fits G x y 7 [(6,5),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree753 h (by decide +kernel)

private def subtree754 : Tree :=
  .cycle 7 [6,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree754 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree754 h (by decide +kernel)

private def subtree755 : Tree :=
  .fork 0 [7] [.skip,.skip,.fork 5 [4] [.cycle 5 [4,6,3,1,2,7,0],.cycle 5 [4,3,1],.excess 2 [1,7,0,5],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,1,2,0,7,6],.cycle 5 [4,6,3,1,2,0,7],.fork 5 [4,8] [.cycle 5 [4,6,3,1,2,7,0],.cycle 5 [4,3,1],.excess 2 [1,7,0,5],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,1,2,0,7,6],.cycle 5 [4,6,3,1,2,0,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,6,7,2,1],.cycle 9 [5,4,3,6,7,0,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,0,7],.fork 9 [5,8] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,6,7,2,1],.cycle 9 [5,4,3,6,7,0,2],.cycle 9 [5,4,3],.cycle 9 [8,5,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,0,7],.skip,.skip],.skip]]],.cycle 0 [7,6,3],.cycle 0 [7,6,4],.cycle 0 [7,2,1,3,6,4,5],.excess 6 [4,3,7,0],.skip,.fork 8 [0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,6,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [0,7,2,1,3,6,4],.cycle 8 [0,7,2,1,3,4,5],.cycle 8 [0,7,6],.excess 7 [6,0,2,8],.skip,.fork 8 [0,9] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,6,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [0,7,2,1,3,6,4],.cycle 8 [0,7,2,1,3,4,5],.cycle 8 [0,7,6],.excess 7 [6,0,2,8],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree755 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree755 h (by decide +kernel)

private def subtree756 : Tree :=
  .cycle 7 [6,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree756 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree756 h (by decide +kernel)

private def subtree757 : Tree :=
  .cycle 7 [6,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree757 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree757 h (by decide +kernel)

private def subtree758 : Tree :=
  .cycle 7 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree758 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree758 h (by decide +kernel)

private def subtree759 : Tree :=
  .fork 8 [7] [.cycle 8 [7,6,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree759 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree759 h (by decide +kernel)

private def subtree760 : Tree :=
  .cycle 0 [7,6,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree760 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree760 h (by decide +kernel)

private def subtree761 : Tree :=
  .cycle 0 [7,6,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree761 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree761 h (by decide +kernel)

private def subtree762 : Tree :=
  .fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [0,7,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,6,7],.cycle 5 [0,7,8],.fork 2 [1] [.excess 0 [7,5,2],.skip,.skip,.excess 3 [1,4,6,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,7,0,5],.cycle 2 [1,3,4,5,0,7,6],.cycle 2 [1,3,6,4,5,0,7],.cycle 2 [1,3,4,5,0,7,8],.cycle 2 [1,3,6,7,0,5,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree762 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree762 h (by decide +kernel)

private def subtree763 : Tree :=
  .excess 6 [4,3,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree763 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree763 h (by decide +kernel)

private def subtree764 : Tree :=
  .fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,6,4,3,1,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.fork 5 [4,8] [.cycle 5 [8,7,0],.cycle 5 [4,3,1],.cycle 5 [8,7,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,6,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,7,8,0],.cycle 9 [5,8,7,6,4,3,1],.cycle 9 [5,8,7,6,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,8,0,7,6,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,8,7],.cycle 9 [5,4,3,6,7,0,8],.skip]],.cycle 8 [0,7,6],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,0,7,6,4,3,1],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.excess 4 [3,5,6,9],.cycle 9 [8,0,7,6,3,4,5],.cycle 9 [8,7,6],.cycle 9 [8,0,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree764 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree764 h (by decide +kernel)

private def subtree765 : Tree :=
  .fork 9 [0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,6,4,3,1,2],.excess 3 [1,4,6,9],.excess 4 [3,5,6,9],.fork 9 [0,5] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,6,4,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [0,7,6],.excess 7 [6,0,8,9],.cycle 9 [0,7,8],.skip],.cycle 9 [0,7,6],.excess 7 [6,0,8,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree765 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree765 h (by decide +kernel)

private theorem certifyFork158 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree759 b extension
  · exact certifySubtree760 b extension
  · exact certifySubtree761 b extension
  · exact certifySubtree762 b extension
  · exact certifySubtree763 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifySubtree764 b extension
  · exact certifySubtree765 b extension

private theorem certifyFork159 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [6,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [6,0] 0) admissible).elim
  · exact certifySubtree754 b extension
  · exact certifySubtree755 b extension
  · exact certifySubtree756 b extension
  · exact certifySubtree757 b extension
  · exact certifySubtree758 b extension
  · exact ((by decide : ¬ possible 7 8 [6,0] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [6,0] 7) admissible).elim
  · exact certifyFork158 b extension
  · exact ((by decide : ¬ possible 7 8 [6,0] 9) admissible).elim

private def subtree766 : Tree :=
  .cycle 7 [6,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree766 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree766 h (by decide +kernel)

private def subtree767 : Tree :=
  .fork 0 [7] [.skip,.skip,.fork 5 [4] [.cycle 5 [4,6,3,1,2,7,0],.cycle 5 [4,3,1],.excess 2 [1,7,0,5],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,1,2,0,7,6],.cycle 5 [4,6,3,1,2,0,7],.fork 5 [4,8] [.cycle 5 [4,6,3,1,2,7,0],.cycle 5 [4,3,1],.excess 2 [1,7,0,5],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,1,2,0,7,6],.cycle 5 [4,6,3,1,2,0,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,6,7,2,1],.cycle 9 [5,4,3,6,7,0,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,0,7],.fork 9 [5,8] [.cycle 9 [5,4,3,1,2,7,0],.cycle 9 [5,4,3,6,7,2,1],.cycle 9 [5,4,3,6,7,0,2],.cycle 9 [5,4,3],.cycle 9 [8,5,4],.skip,.cycle 9 [5,4,3,1,2,7,6],.cycle 9 [5,4,3,1,2,0,7],.skip,.skip],.skip]]],.cycle 0 [7,6,3],.cycle 0 [7,6,4],.cycle 0 [7,2,1,3,6,4,5],.excess 6 [4,3,7,0],.skip,.fork 8 [0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,6,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [0,7,2,1,3,6,4],.cycle 8 [0,7,2,1,3,4,5],.cycle 8 [0,7,6],.excess 7 [6,2,0,8],.skip,.fork 8 [0,9] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,6,4,3,1,2],.excess 3 [1,4,6,8],.cycle 8 [0,7,2,1,3,6,4],.cycle 8 [0,7,2,1,3,4,5],.cycle 8 [0,7,6],.excess 7 [6,2,0,8],.skip,.skip]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree767 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree767 h (by decide +kernel)

private def subtree768 : Tree :=
  .cycle 7 [6,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree768 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree768 h (by decide +kernel)

private def subtree769 : Tree :=
  .cycle 7 [6,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree769 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree769 h (by decide +kernel)

private def subtree770 : Tree :=
  .cycle 7 [6,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree770 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree770 h (by decide +kernel)

private def subtree771 : Tree :=
  .cycle 7 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree771 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree771 h (by decide +kernel)

private def subtree772 : Tree :=
  .fork 0 [8] [.skip,.skip,.cycle 0 [8,7,6,4,3,1,2],.excess 3 [1,4,6,0],.cycle 0 [8,7,2,1,3,6,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,6],.excess 7 [6,2,8,0],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,6,3,4,5],.cycle 9 [0,8,7,2,1,3,6],.cycle 9 [0,8,7],.fork 9 [0,8] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,6,3,4,5],.cycle 9 [0,8,7,2,1,3,6],.cycle 9 [0,8,7],.skip,.skip],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree772 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree772 h (by decide +kernel)

private def subtree773 : Tree :=
  .cycle 8 [7,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree773 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree773 h (by decide +kernel)

private def subtree774 : Tree :=
  .fork 8 [7,2] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,6,4,3,1,2],.excess 3 [1,4,6,0],.cycle 0 [8,7,2,1,3,6,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,6],.cycle 0 [8,2,1,3,4,6,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,3,1,2],.cycle 9 [0,8,2,7,6,4,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,6,3,4,5],.cycle 9 [0,8,7,2,1,3,6],.cycle 9 [0,8,7],.excess 8 [7,2,0,9],.skip]],.cycle 8 [7,2,1],.skip,.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,2,1,3,6,4,5],.cycle 8 [2,7,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,2,1],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.cycle 9 [8,2,1,3,4,6,7],.skip,.skip],.cycle 9 [8,2,1],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.cycle 9 [8,2,1,3,4,6,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree774 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree774 h (by decide +kernel)

private def subtree775 : Tree :=
  .cycle 8 [7,6,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree775 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree775 h (by decide +kernel)

private def subtree776 : Tree :=
  .cycle 8 [7,6,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree776 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree776 h (by decide +kernel)

private def subtree777 : Tree :=
  .cycle 8 [7,2,1,3,6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree777 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree777 h (by decide +kernel)

private def subtree778 : Tree :=
  .excess 6 [4,3,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree778 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree778 h (by decide +kernel)

private def subtree779 : Tree :=
  .fork 9 [8] [.fork 9 [8,0] [.skip,.excess 1 [2,3,9],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.excess 7 [6,2,8,9],.skip,.skip],.excess 1 [2,3,9],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.excess 7 [6,2,8,9],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree779 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree779 h (by decide +kernel)

private theorem certifyFork160 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree772 b extension
  · exact certifySubtree773 b extension
  · exact certifySubtree774 b extension
  · exact certifySubtree775 b extension
  · exact certifySubtree776 b extension
  · exact certifySubtree777 b extension
  · exact certifySubtree778 b extension
  · exact ((by decide : ¬ possible 8 9 [7] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7] 8) admissible).elim
  · exact certifySubtree779 b extension

private theorem certifyFork161 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [6,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree767 b extension
  · exact certifySubtree768 b extension
  · exact ((by decide : ¬ possible 7 8 [6,2] 2) admissible).elim
  · exact certifySubtree769 b extension
  · exact certifySubtree770 b extension
  · exact certifySubtree771 b extension
  · exact ((by decide : ¬ possible 7 8 [6,2] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [6,2] 7) admissible).elim
  · exact certifyFork160 b extension
  · exact ((by decide : ¬ possible 7 8 [6,2] 9) admissible).elim

private def subtree780 : Tree :=
  .cycle 7 [6,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree780 (b : Bounds G x y) (h : Fits G x y 8 [(7,3),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree780 h (by decide +kernel)

private def subtree781 : Tree :=
  .cycle 7 [6,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree781 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree781 h (by decide +kernel)

private def subtree782 : Tree :=
  .cycle 7 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree782 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree782 h (by decide +kernel)

private def subtree783 : Tree :=
  .fork 8 [7] [.cycle 8 [7,6,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.cycle 8 [7,6,4,3,1,2,0],.excess 1 [2,3,8],.cycle 8 [7,0,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree783 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree783 h (by decide +kernel)

private def subtree784 : Tree :=
  .cycle 0 [7,6,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree784 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree784 h (by decide +kernel)

private def subtree785 : Tree :=
  .cycle 0 [7,6,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree785 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree785 h (by decide +kernel)

private def subtree786 : Tree :=
  .fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [0,7,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,6,7],.cycle 5 [0,7,8],.fork 2 [1] [.excess 0 [7,5,2],.skip,.skip,.excess 3 [1,4,6,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,7,0,5],.cycle 2 [1,3,4,5,0,7,6],.cycle 2 [1,3,6,4,5,0,7],.cycle 2 [1,3,4,5,0,7,8],.cycle 2 [1,3,6,7,0,5,9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree786 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree786 h (by decide +kernel)

private def subtree787 : Tree :=
  .excess 6 [4,3,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree787 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree787 h (by decide +kernel)

private def subtree788 : Tree :=
  .fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [0,7,6,4,3,1,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.fork 5 [4,8] [.cycle 5 [8,7,0],.cycle 5 [4,3,1],.cycle 5 [8,7,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,6,7],.skip,.fork 9 [5] [.cycle 9 [5,4,3,6,7,8,0],.cycle 9 [5,8,7,6,4,3,1],.cycle 9 [5,8,7,6,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,8,0,7,6,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,8,7],.cycle 9 [5,4,3,6,7,0,8],.skip]],.cycle 8 [0,7,6],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,0],.cycle 9 [8,0,7,6,4,3,1],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.excess 4 [3,5,6,9],.cycle 9 [8,0,7,6,3,4,5],.cycle 9 [8,7,6],.cycle 9 [8,0,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree788 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree788 h (by decide +kernel)

private def subtree789 : Tree :=
  .fork 9 [0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,6,4,3,1,2],.excess 3 [1,4,6,9],.excess 4 [3,5,6,9],.fork 9 [0,5] [.skip,.excess 1 [2,3,9],.cycle 9 [0,7,6,4,3,1,2],.cycle 9 [5,4,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [0,7,6],.excess 7 [6,8,0,9],.cycle 9 [0,7,8],.skip],.cycle 9 [0,7,6],.excess 7 [6,8,0,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree789 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree789 h (by decide +kernel)

private theorem certifyFork162 (b : Bounds G x y) (h : Fits G x y 9 [(7,0),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree783 b extension
  · exact certifySubtree784 b extension
  · exact certifySubtree785 b extension
  · exact certifySubtree786 b extension
  · exact certifySubtree787 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifySubtree788 b extension
  · exact certifySubtree789 b extension

private def subtree790 : Tree :=
  .cycle 7 [6,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree790 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree790 h (by decide +kernel)

private def subtree791 : Tree :=
  .fork 0 [8] [.skip,.skip,.cycle 0 [8,7,6,4,3,1,2],.excess 3 [1,4,6,0],.cycle 0 [8,7,2,1,3,6,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,6],.excess 7 [6,8,2,0],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,6,3,4,5],.cycle 9 [0,8,7,2,1,3,6],.cycle 9 [0,8,7],.fork 9 [0,8] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,6,3,4,5],.cycle 9 [0,8,7,2,1,3,6],.cycle 9 [0,8,7],.skip,.skip],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree791 (b : Bounds G x y) (h : Fits G x y 9 [(8,0),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree791 h (by decide +kernel)

private def subtree792 : Tree :=
  .cycle 8 [7,2,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree792 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree792 h (by decide +kernel)

private def subtree793 : Tree :=
  .fork 8 [7,2] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,7,6,4,3,1,2],.excess 3 [1,4,6,0],.cycle 0 [8,7,2,1,3,6,4],.cycle 0 [8,7,2,1,3,4,5],.cycle 0 [8,7,6],.cycle 0 [8,2,1,3,4,6,7],.skip,.fork 9 [0] [.skip,.cycle 9 [0,8,7,6,4,3,1],.cycle 9 [0,8,7,6,3,1,2],.cycle 9 [0,8,2,7,6,4,3],.cycle 9 [0,8,7,2,1,3,4],.cycle 9 [0,8,7,6,3,4,5],.cycle 9 [0,8,7,2,1,3,6],.cycle 9 [0,8,7],.excess 8 [7,2,0,9],.skip]],.cycle 8 [7,2,1],.skip,.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,2,1,3,6,4,5],.cycle 8 [2,7,6],.skip,.skip,.fork 9 [8] [.fork 9 [8,0] [.skip,.cycle 9 [8,2,1],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.cycle 9 [8,2,1,3,4,6,7],.skip,.skip],.cycle 9 [8,2,1],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.cycle 9 [8,2,1,3,4,6,7],.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree793 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree793 h (by decide +kernel)

private def subtree794 : Tree :=
  .cycle 8 [7,6,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree794 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree794 h (by decide +kernel)

private def subtree795 : Tree :=
  .cycle 8 [7,6,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree795 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree795 h (by decide +kernel)

private def subtree796 : Tree :=
  .cycle 8 [7,2,1,3,6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree796 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree796 h (by decide +kernel)

private def subtree797 : Tree :=
  .excess 6 [4,3,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree797 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree797 h (by decide +kernel)

private def subtree798 : Tree :=
  .fork 9 [8] [.fork 9 [8,0] [.skip,.excess 1 [2,3,9],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.excess 7 [6,8,2,9],.skip,.skip],.excess 1 [2,3,9],.cycle 9 [8,7,6,4,3,1,2],.excess 3 [1,4,6,9],.cycle 9 [8,7,2,1,3,6,4],.cycle 9 [8,7,2,1,3,4,5],.cycle 9 [8,7,6],.excess 7 [6,8,2,9],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree798 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree798 h (by decide +kernel)

private theorem certifyFork163 (b : Bounds G x y) (h : Fits G x y 9 [(7,2),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree791 b extension
  · exact certifySubtree792 b extension
  · exact certifySubtree793 b extension
  · exact certifySubtree794 b extension
  · exact certifySubtree795 b extension
  · exact certifySubtree796 b extension
  · exact certifySubtree797 b extension
  · exact ((by decide : ¬ possible 8 9 [7] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7] 8) admissible).elim
  · exact certifySubtree798 b extension

private def subtree799 : Tree :=
  .cycle 7 [6,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree799 (b : Bounds G x y) (h : Fits G x y 9 [(7,3),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree799 h (by decide +kernel)

private def subtree800 : Tree :=
  .cycle 7 [6,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree800 (b : Bounds G x y) (h : Fits G x y 9 [(7,4),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree800 h (by decide +kernel)

private def subtree801 : Tree :=
  .cycle 7 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree801 (b : Bounds G x y) (h : Fits G x y 9 [(7,5),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree801 h (by decide +kernel)

private def subtree802 : Tree :=
  .fork 0 [9] [.skip,.skip,.cycle 0 [9,7,6,4,3,1,2],.excess 3 [1,4,6,0],.excess 4 [3,5,6,0],.fork 9 [7,0] [.skip,.excess 1 [2,3,9],.cycle 9 [0,5,4,6,3,1,2],.cycle 9 [7,6,3],.cycle 9 [7,6,4],.fork 8 [7] [.cycle 8 [7,6,3,4,5,9,0],.cycle 8 [7,9,0,5,4,3,1],.cycle 8 [7,9,5,4,3,1,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,9,5],.cycle 8 [7,9,0,5,4,3,6],.skip,.skip,.cycle 8 [7,6,3,4,5,0,9]],.excess 6 [4,3,7,9],.skip,.cycle 9 [0,5,4,3,6,7,8],.skip],.cycle 0 [9,7,6],.excess 7 [6,8,9,0],.cycle 0 [9,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree802 (b : Bounds G x y) (h : Fits G x y 10 [(9,0),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree802 h (by decide +kernel)

private def subtree803 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree803 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree803 h (by decide +kernel)

private def subtree804 : Tree :=
  .fork 8 [7] [.fork 8 [7,0] [.skip,.excess 1 [2,3,8],.cycle 8 [7,9,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.cycle 8 [7,6,4,3,1,2,9]],.excess 1 [2,3,8],.cycle 8 [7,9,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.cycle 8 [7,6,4,3,1,2,9]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree804 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree804 h (by decide +kernel)

private def subtree805 : Tree :=
  .cycle 9 [7,6,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree805 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree805 h (by decide +kernel)

private def subtree806 : Tree :=
  .cycle 9 [7,6,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree806 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree806 h (by decide +kernel)

private def subtree807 : Tree :=
  .fork 5 [4,9] [.fork 2 [1] [.cycle 2 [1,3,6,7,9,5,0],.skip,.skip,.excess 3 [1,4,6,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,7,9,5],.cycle 2 [1,3,4,5,9,7,6],.cycle 2 [1,3,6,4,5,9,7],.cycle 2 [1,3,4,5,9,7,8],.fork 2 [1,9] [.cycle 2 [1,3,6,7,9,5,0],.skip,.skip,.excess 3 [1,4,6,2],.cycle 2 [1,3,4],.cycle 2 [1,3,4,6,7,9,5],.cycle 2 [1,3,4,5,9,7,6],.cycle 2 [1,3,6,4,5,9,7],.cycle 2 [1,3,4,5,9,7,8],.skip]],.cycle 5 [4,3,1],.cycle 5 [9,7,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,6,7],.cycle 5 [9,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree807 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree807 h (by decide +kernel)

private def subtree808 : Tree :=
  .excess 6 [4,3,7,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree808 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree808 h (by decide +kernel)

private def subtree809 : Tree :=
  .fork 9 [7,8] [.fork 0 [9] [.skip,.skip,.cycle 0 [9,7,6,4,3,1,2],.excess 3 [1,4,6,0],.excess 4 [3,5,6,0],.cycle 0 [9,8,7,6,3,4,5],.cycle 0 [9,7,6],.cycle 0 [9,8,7],.cycle 0 [9,7,8],.skip],.excess 1 [2,3,9],.cycle 9 [8,7,6,4,3,1,2],.cycle 9 [7,6,3],.cycle 9 [7,6,4],.fork 8 [7,9] [.fork 5 [4,9] [.cycle 5 [4,3,6,7,9,8,0],.cycle 5 [4,3,1],.cycle 5 [9,7,6,4,3,1,2],.cycle 5 [4,6,3],.skip,.skip,.cycle 5 [4,3,6],.cycle 5 [4,6,7],.cycle 5 [9,7,8],.skip],.cycle 8 [7,9,5,4,6,3,1],.cycle 8 [7,9,5,4,3,1,2],.cycle 8 [7,6,3],.cycle 8 [7,6,4],.cycle 8 [7,9,5],.cycle 8 [9,7,6],.skip,.skip,.skip],.cycle 9 [8,7,6],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree809 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree809 h (by decide +kernel)

private theorem certifyFork164 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree802 b extension
  · exact certifySubtree803 b extension
  · exact certifySubtree804 b extension
  · exact certifySubtree805 b extension
  · exact certifySubtree806 b extension
  · exact certifySubtree807 b extension
  · exact certifySubtree808 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 7) admissible).elim
  · exact certifySubtree809 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 9) admissible).elim

private theorem certifyFork165 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [6,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork162 b extension
  · exact certifySubtree790 b extension
  · exact certifyFork163 b extension
  · exact certifySubtree799 b extension
  · exact certifySubtree800 b extension
  · exact certifySubtree801 b extension
  · exact ((by decide : ¬ possible 7 9 [6,8] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [6,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [6,8] 8) admissible).elim
  · exact certifyFork164 b extension

private theorem certifyFork166 (b : Bounds G x y) (h : Fits G x y 8 [(6,7),(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork159 b extension
  · exact certifySubtree766 b extension
  · exact certifyFork161 b extension
  · exact certifySubtree780 b extension
  · exact certifySubtree781 b extension
  · exact certifySubtree782 b extension
  · exact ((by decide : ¬ possible 7 8 [6] 6) admissible).elim
  · exact ((by decide : ¬ possible 7 8 [6] 7) admissible).elim
  · exact certifyFork165 b extension
  · exact ((by decide : ¬ possible 7 8 [6] 9) admissible).elim

private theorem certifyFork167 (b : Bounds G x y) (h : Fits G x y 7 [(3,6),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 6) (l := [4,3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork157 b extension
  · exact certifySubtree751 b extension
  · exact certifySubtree752 b extension
  · exact ((by decide : ¬ possible 6 7 [4,3] 3) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [4,3] 4) admissible).elim
  · exact certifySubtree753 b extension
  · exact ((by decide : ¬ possible 6 7 [4,3] 6) admissible).elim
  · exact certifyFork166 b extension
  · exact ((by decide : ¬ possible 6 7 [4,3] 8) admissible).elim
  · exact ((by decide : ¬ possible 6 7 [4,3] 9) admissible).elim

private def subtree810 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree810 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree810 h (by decide +kernel)

private def subtree811 : Tree :=
  .cycle 7 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree811 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree811 h (by decide +kernel)

private def subtree812 : Tree :=
  .excess 4 [3,5,6,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree812 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree812 h (by decide +kernel)

private def subtree813 : Tree :=
  .cycle 7 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree813 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree813 h (by decide +kernel)

private def subtree814 : Tree :=
  .cycle 7 [3,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree814 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree814 h (by decide +kernel)

private def subtree815 : Tree :=
  .fork 8 [7] [.excess 0 [7,2,8],.cycle 8 [7,3,1],.cycle 8 [7,0,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [7,2,8],.cycle 8 [7,3,1],.cycle 8 [7,0,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree815 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree815 h (by decide +kernel)

private def subtree816 : Tree :=
  .excess 3 [1,4,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree816 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree816 h (by decide +kernel)

private def subtree817 : Tree :=
  .cycle 0 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree817 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree817 h (by decide +kernel)

private def subtree818 : Tree :=
  .fork 8 [7] [.excess 0 [7,5,8],.cycle 8 [7,3,1],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,5],.fork 8 [7,6] [.excess 0 [7,5,8],.cycle 8 [7,3,1],.cycle 8 [7,0,5,4,3,1,2],.cycle 8 [6,4,3],.cycle 8 [7,3,4],.cycle 8 [7,0,5],.skip,.skip,.skip,.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [0,7,3],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,6,5,0],.cycle 9 [8,7,0,5,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,6,4],.cycle 9 [8,6,4,3,7,0,5],.excess 6 [4,8,5,9],.excess 7 [3,0,8,9],.skip,.skip],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.cycle 5 [0,7,3,4,6,8,9]]],.skip,.skip,.fork 8 [7,9] [.excess 0 [7,5,8],.cycle 8 [7,3,1],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,5],.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [0,7,3],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,6,5,0],.cycle 9 [8,7,0,5,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,6,4],.cycle 9 [8,6,4,3,7,0,5],.excess 6 [4,8,5,9],.excess 7 [3,0,8,9],.skip,.skip],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.cycle 5 [0,7,3,4,6,8,9]],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree818 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree818 h (by decide +kernel)

private def subtree819 : Tree :=
  .fork 8 [7] [.excess 0 [7,6,8],.cycle 8 [7,3,1],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.fork 8 [7,5] [.excess 0 [7,6,8],.cycle 8 [7,3,1],.cycle 8 [7,0,6,4,3,1,2],.cycle 8 [5,4,3],.cycle 8 [7,3,4],.skip,.cycle 8 [7,0,6],.skip,.skip,.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [0,7,3],.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,5,6,0],.cycle 9 [8,7,0,6,4,3,1],.cycle 9 [8,5,6,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,5,4],.excess 5 [4,8,6,9],.cycle 9 [8,5,4,3,7,0,6],.excess 7 [3,0,8,9],.skip,.skip],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.cycle 6 [0,7,3,4,5,8,9]]],.cycle 8 [7,0,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [7,6,8],.cycle 8 [7,3,1],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [0,7,3],.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,5,6,0],.cycle 9 [8,7,0,6,4,3,1],.cycle 9 [8,5,6,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,5,4],.excess 5 [4,8,6,9],.cycle 9 [8,5,4,3,7,0,6],.excess 7 [3,0,8,9],.skip,.skip],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.cycle 6 [0,7,3,4,5,8,9]],.cycle 8 [7,0,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree819 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree819 h (by decide +kernel)

private def subtree820 : Tree :=
  .cycle 8 [7,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree820 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree820 h (by decide +kernel)

private def subtree821 : Tree :=
  .fork 2 [1,8] [.cycle 2 [8,7,0],.skip,.skip,.cycle 2 [8,7,3],.cycle 2 [1,3,4],.fork 5 [4,2] [.cycle 5 [4,3,1,2,8,7,0],.cycle 5 [4,3,1],.skip,.cycle 5 [2,1,3],.skip,.skip,.cycle 5 [2,8,0,7,3,4,6],.cycle 5 [4,3,1,2,8,0,7],.excess 8 [7,0,2,5],.fork 9 [5] [.cycle 9 [5,4,3,1,2,8,0],.cycle 9 [5,4,3,7,8,2,1],.cycle 9 [5,4,3,7,0,8,2],.cycle 9 [5,4,3],.cycle 9 [5,2,8,0,7,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,4,3,1,2,8,7],.cycle 9 [5,2,1,3,7,0,8],.skip]],.fork 6 [4,2] [.cycle 6 [4,3,1,2,8,7,0],.cycle 6 [4,3,1],.skip,.cycle 6 [2,1,3],.skip,.cycle 6 [2,8,0,7,3,4,5],.skip,.cycle 6 [4,3,1,2,8,0,7],.excess 8 [7,0,2,6],.fork 9 [6] [.cycle 9 [6,4,3,1,2,8,0],.cycle 9 [6,4,3,7,8,2,1],.cycle 9 [6,4,3,7,0,8,2],.cycle 9 [6,4,3],.cycle 9 [6,2,8,0,7,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,4,3,1,2,8,7],.cycle 9 [6,2,1,3,7,0,8],.skip]],.cycle 2 [1,3,7],.skip,.fork 9 [2] [.cycle 9 [2,8,0],.excess 1 [2,3,9],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.cycle 9 [2,8,0,7,3,4,5],.cycle 9 [2,8,0,7,3,4,6],.cycle 9 [2,8,7],.excess 8 [7,0,2,9],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree821 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree821 h (by decide +kernel)

private def subtree822 : Tree :=
  .cycle 8 [0,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree822 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree822 h (by decide +kernel)

private def subtree823 : Tree :=
  .cycle 8 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree823 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree823 h (by decide +kernel)

private def subtree824 : Tree :=
  .fork 6 [4] [.excess 0 [7,8,6],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.excess 3 [1,4,7,6],.skip,.fork 6 [4,5] [.cycle 6 [5,8,0],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.fork 9 [6] [.cycle 9 [6,5,4,3,7,8,0],.cycle 9 [6,4,5,8,7,3,1],.cycle 9 [6,5,8,7,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,7,0,8,5],.skip,.excess 7 [3,0,8,9],.cycle 9 [6,5,4,3,7,0,8],.skip]],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.fork 6 [4,9] [.excess 0 [7,8,6],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.excess 3 [1,4,7,6],.skip,.fork 9 [6] [.cycle 9 [6,5,4,3,7,8,0],.cycle 9 [6,4,5,8,7,3,1],.cycle 9 [6,5,8,7,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,7,0,8,5],.skip,.excess 7 [3,0,8,9],.cycle 9 [6,5,4,3,7,0,8],.skip],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree824 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree824 h (by decide +kernel)

private def subtree825 : Tree :=
  .fork 5 [4] [.excess 0 [7,8,5],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.excess 3 [1,4,7,5],.skip,.skip,.fork 5 [4,6] [.cycle 5 [6,8,0],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,3,7],.cycle 5 [4,6,8],.fork 9 [5] [.cycle 9 [5,6,4,3,7,8,0],.cycle 9 [5,4,6,8,7,3,1],.cycle 9 [5,6,8,7,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,7,0,8,6],.excess 7 [3,0,8,9],.cycle 9 [5,6,4,3,7,0,8],.skip]],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.fork 5 [4,9] [.excess 0 [7,8,5],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.excess 3 [1,4,7,5],.skip,.skip,.fork 9 [5] [.cycle 9 [5,6,4,3,7,8,0],.cycle 9 [5,4,6,8,7,3,1],.cycle 9 [5,6,8,7,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,7,0,8,6],.excess 7 [3,0,8,9],.cycle 9 [5,6,4,3,7,0,8],.skip],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree825 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree825 h (by decide +kernel)

private def subtree826 : Tree :=
  .fork 9 [8] [.cycle 9 [8,7,0],.excess 1 [2,3,9],.fork 2 [1,9] [.cycle 2 [9,8,0],.skip,.skip,.excess 3 [1,4,7,2],.cycle 2 [1,3,4],.cycle 2 [9,8,0,7,3,4,5],.cycle 2 [9,8,0,7,3,4,6],.cycle 2 [1,3,7],.excess 8 [7,0,9,2],.skip],.cycle 9 [8,7,3],.excess 4 [3,5,6,9],.fork 5 [4,9] [.cycle 5 [9,8,0],.cycle 5 [4,3,1],.cycle 5 [9,8,0,7,3,1,2],.excess 3 [1,4,7,5],.skip,.skip,.cycle 5 [9,8,0,7,3,4,6],.cycle 5 [4,3,7],.excess 8 [7,0,9,5],.skip],.fork 6 [4,9] [.cycle 6 [9,8,0],.cycle 6 [4,3,1],.cycle 6 [9,8,0,7,3,1,2],.excess 3 [1,4,7,6],.skip,.cycle 6 [9,8,0,7,3,4,5],.skip,.cycle 6 [4,3,7],.excess 8 [7,0,9,6],.skip],.cycle 9 [8,0,7],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree826 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree826 h (by decide +kernel)

private theorem certifyFork168 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 8 9 [7,0] 0) admissible).elim
  · exact certifySubtree820 b extension
  · exact certifySubtree821 b extension
  · exact certifySubtree822 b extension
  · exact certifySubtree823 b extension
  · exact certifySubtree824 b extension
  · exact certifySubtree825 b extension
  · exact ((by decide : ¬ possible 8 9 [7,0] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7,0] 8) admissible).elim
  · exact certifySubtree826 b extension

private def subtree827 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree827 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree827 h (by decide +kernel)

private def subtree828 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree828 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree828 h (by decide +kernel)

private def subtree829 : Tree :=
  .cycle 9 [0,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree829 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree829 h (by decide +kernel)

private def subtree830 : Tree :=
  .excess 4 [3,5,6,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree830 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree830 h (by decide +kernel)

private def subtree831 : Tree :=
  .fork 5 [4,9] [.excess 0 [7,9,5],.cycle 5 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,5,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,5,8],.cycle 8 [7,0,9,2,5,4,3],.cycle 8 [7,3,1,2,9,5,4],.excess 5 [4,9,2,8],.cycle 8 [7,3,1,2,5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,5],.skip,.skip,.fork 6 [4,5] [.cycle 6 [5,4,3,1,2,9,0],.cycle 6 [4,3,1],.cycle 6 [5,4,3,7,0,9,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,3,1,2,9,0,7],.cycle 6 [5,9,2,1,3,7,8],.cycle 6 [4,5,9]],.cycle 5 [4,3,1,2,9,0,7],.fork 8 [7,5] [.cycle 8 [5,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [5,4,3,7,0,9,2],.cycle 8 [5,4,3],.cycle 8 [7,3,1,2,9,5,4],.skip,.cycle 8 [5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree831 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree831 h (by decide +kernel)

private def subtree832 : Tree :=
  .fork 6 [4,9] [.excess 0 [7,9,6],.cycle 6 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,6,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,6,8],.cycle 8 [7,0,9,2,6,4,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [7,3,1,2,6,4,5],.excess 6 [4,9,2,8],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,6],.skip,.fork 5 [4,6] [.cycle 5 [6,4,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [6,4,3,7,0,9,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,3,1,2,9,0,7],.cycle 5 [6,9,2,1,3,7,8],.cycle 5 [4,6,9]],.skip,.cycle 6 [4,3,1,2,9,0,7],.fork 8 [7,6] [.cycle 8 [6,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [6,4,3,7,0,9,2],.cycle 8 [6,4,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [6,4,5],.skip,.skip,.skip,.cycle 8 [7,0,9]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree832 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree832 h (by decide +kernel)

private def subtree833 : Tree :=
  .excess 7 [3,0,8,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree833 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree833 h (by decide +kernel)

private def subtree834 : Tree :=
  .cycle 9 [0,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree834 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree834 h (by decide +kernel)

private theorem certifyFork169 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0,2] 0) admissible).elim
  · exact certifySubtree828 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 2) admissible).elim
  · exact certifySubtree829 b extension
  · exact certifySubtree830 b extension
  · exact certifySubtree831 b extension
  · exact certifySubtree832 b extension
  · exact certifySubtree833 b extension
  · exact certifySubtree834 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 9) admissible).elim

private def subtree835 : Tree :=
  .cycle 9 [0,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree835 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree835 h (by decide +kernel)

private def subtree836 : Tree :=
  .excess 4 [3,5,6,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree836 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree836 h (by decide +kernel)

private def subtree837 : Tree :=
  .fork 9 [0,5] [.skip,.excess 1 [2,3,9],.fork 5 [4,9] [.excess 0 [7,9,5],.cycle 5 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,5,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,5,8],.cycle 8 [7,0,9,5,2,1,3],.cycle 8 [7,3,1,2,9,5,4],.excess 5 [4,9,2,8],.cycle 8 [7,3,1,2,5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,5],.skip,.skip,.fork 6 [4,5] [.cycle 6 [5,4,3,1,2,9,0],.cycle 6 [4,3,1],.cycle 6 [5,4,3,7,0,9,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,3,1,2,9,0,7],.cycle 6 [5,9,2,1,3,7,8],.cycle 6 [4,5,9]],.cycle 5 [4,3,1,2,9,0,7],.fork 8 [7,5] [.cycle 8 [5,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [5,4,3,7,0,9,2],.cycle 8 [5,4,3],.cycle 8 [7,3,1,2,9,5,4],.skip,.cycle 8 [5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.skip],.cycle 9 [0,7,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [3,0,8,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree837 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree837 h (by decide +kernel)

private def subtree838 : Tree :=
  .fork 9 [0,6] [.skip,.excess 1 [2,3,9],.fork 6 [4,9] [.excess 0 [7,9,6],.cycle 6 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,6,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,6,8],.cycle 8 [7,0,9,6,2,1,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [7,3,1,2,6,4,5],.excess 6 [4,9,2,8],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,6],.skip,.fork 5 [4,6] [.cycle 5 [6,4,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [6,4,3,7,0,9,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,3,1,2,9,0,7],.cycle 5 [6,9,2,1,3,7,8],.cycle 5 [4,6,9]],.skip,.cycle 6 [4,3,1,2,9,0,7],.fork 8 [7,6] [.cycle 8 [6,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [6,4,3,7,0,9,2],.cycle 8 [6,4,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [6,4,5],.skip,.skip,.skip,.cycle 8 [7,0,9]],.skip],.cycle 9 [0,7,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [3,0,8,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree838 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree838 h (by decide +kernel)

private def subtree839 : Tree :=
  .excess 7 [3,0,8,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree839 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree839 h (by decide +kernel)

private def subtree840 : Tree :=
  .cycle 9 [0,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree840 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree840 h (by decide +kernel)

private theorem certifyFork170 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0] 0) admissible).elim
  · exact certifySubtree827 b extension
  · exact certifyFork169 b extension
  · exact certifySubtree835 b extension
  · exact certifySubtree836 b extension
  · exact certifySubtree837 b extension
  · exact certifySubtree838 b extension
  · exact certifySubtree839 b extension
  · exact certifySubtree840 b extension
  · exact ((by decide : ¬ possible 9 10 [0] 9) admissible).elim

private theorem certifyFork171 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree815 b extension
  · exact certifySubtree816 b extension
  · exact certifySubtree817 b extension
  · exact certifySubtree818 b extension
  · exact certifySubtree819 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifyFork168 b extension
  · exact certifyFork170 b extension

private theorem certifyFork172 (b : Bounds G x y) (h : Fits G x y 8 [(7,0),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [3,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 7 8 [3,0] 0) admissible).elim
  · exact certifySubtree810 b extension
  · exact certifySubtree811 b extension
  · exact ((by decide : ¬ possible 7 8 [3,0] 3) admissible).elim
  · exact certifySubtree812 b extension
  · exact certifySubtree813 b extension
  · exact certifySubtree814 b extension
  · exact ((by decide : ¬ possible 7 8 [3,0] 7) admissible).elim
  · exact certifyFork171 b extension
  · exact ((by decide : ¬ possible 7 8 [3,0] 9) admissible).elim

private def subtree841 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree841 (b : Bounds G x y) (h : Fits G x y 8 [(7,1),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree841 h (by decide +kernel)

private def subtree842 : Tree :=
  .cycle 7 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree842 (b : Bounds G x y) (h : Fits G x y 8 [(7,2),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree842 h (by decide +kernel)

private def subtree843 : Tree :=
  .excess 4 [3,5,6,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree843 (b : Bounds G x y) (h : Fits G x y 8 [(7,4),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree843 h (by decide +kernel)

private def subtree844 : Tree :=
  .cycle 7 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree844 (b : Bounds G x y) (h : Fits G x y 8 [(7,5),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree844 h (by decide +kernel)

private def subtree845 : Tree :=
  .cycle 7 [3,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree845 (b : Bounds G x y) (h : Fits G x y 8 [(7,6),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 11 subtree845 h (by decide +kernel)

private def subtree846 : Tree :=
  .fork 8 [7] [.excess 0 [7,2,8],.cycle 8 [7,3,1],.cycle 8 [7,0,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [7,2,8],.cycle 8 [7,3,1],.cycle 8 [7,0,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,2,1,3,4,5],.cycle 8 [7,0,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree846 (b : Bounds G x y) (h : Fits G x y 9 [(0,2),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree846 h (by decide +kernel)

private def subtree847 : Tree :=
  .excess 3 [1,4,7,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree847 (b : Bounds G x y) (h : Fits G x y 9 [(0,3),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree847 h (by decide +kernel)

private def subtree848 : Tree :=
  .cycle 0 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree848 (b : Bounds G x y) (h : Fits G x y 9 [(0,4),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree848 h (by decide +kernel)

private def subtree849 : Tree :=
  .fork 8 [7] [.excess 0 [7,5,8],.cycle 8 [7,3,1],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,5],.fork 8 [7,6] [.excess 0 [7,5,8],.cycle 8 [7,3,1],.cycle 8 [7,0,5,4,3,1,2],.cycle 8 [6,4,3],.cycle 8 [7,3,4],.cycle 8 [7,0,5],.skip,.skip,.skip,.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [0,7,3],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,6,5,0],.cycle 9 [8,7,0,5,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,6,4],.cycle 9 [8,6,4,3,7,0,5],.excess 6 [4,8,5,9],.excess 7 [3,8,0,9],.skip,.skip],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.cycle 5 [0,7,3,4,6,8,9]]],.skip,.skip,.fork 8 [7,9] [.excess 0 [7,5,8],.cycle 8 [7,3,1],.cycle 8 [7,0,5,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,0,5],.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [0,7,3],.skip,.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,6,5,0],.cycle 9 [8,7,0,5,4,3,1],.cycle 9 [8,6,5,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,6,4],.cycle 9 [8,6,4,3,7,0,5],.excess 6 [4,8,5,9],.excess 7 [3,8,0,9],.skip,.skip],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.cycle 5 [0,7,3,4,6,8,9]],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree849 (b : Bounds G x y) (h : Fits G x y 9 [(0,5),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree849 h (by decide +kernel)

private def subtree850 : Tree :=
  .fork 8 [7] [.excess 0 [7,6,8],.cycle 8 [7,3,1],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.fork 8 [7,5] [.excess 0 [7,6,8],.cycle 8 [7,3,1],.cycle 8 [7,0,6,4,3,1,2],.cycle 8 [5,4,3],.cycle 8 [7,3,4],.skip,.cycle 8 [7,0,6],.skip,.skip,.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [0,7,3],.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,5,6,0],.cycle 9 [8,7,0,6,4,3,1],.cycle 9 [8,5,6,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,5,4],.excess 5 [4,8,6,9],.cycle 9 [8,5,4,3,7,0,6],.excess 7 [3,8,0,9],.skip,.skip],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.cycle 6 [0,7,3,4,5,8,9]]],.cycle 8 [7,0,6],.skip,.skip,.fork 8 [7,9] [.excess 0 [7,6,8],.cycle 8 [7,3,1],.cycle 8 [7,0,6,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [0,7,3],.skip,.fork 9 [8] [.cycle 9 [8,7,3,4,5,6,0],.cycle 9 [8,7,0,6,4,3,1],.cycle 9 [8,5,6,4,3,1,2],.cycle 9 [8,7,3],.cycle 9 [8,5,4],.excess 5 [4,8,6,9],.cycle 9 [8,5,4,3,7,0,6],.excess 7 [3,8,0,9],.skip,.skip],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.cycle 6 [0,7,3,4,5,8,9]],.cycle 8 [7,0,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree850 (b : Bounds G x y) (h : Fits G x y 9 [(0,6),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree850 h (by decide +kernel)

private def subtree851 : Tree :=
  .cycle 8 [7,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree851 (b : Bounds G x y) (h : Fits G x y 9 [(8,1),(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree851 h (by decide +kernel)

private def subtree852 : Tree :=
  .fork 2 [1,8] [.cycle 2 [8,7,0],.skip,.skip,.cycle 2 [8,7,3],.cycle 2 [1,3,4],.fork 5 [4,2] [.cycle 5 [4,3,1,2,8,7,0],.cycle 5 [4,3,1],.skip,.cycle 5 [2,1,3],.skip,.skip,.cycle 5 [2,8,0,7,3,4,6],.cycle 5 [4,3,1,2,8,0,7],.excess 8 [7,0,2,5],.fork 9 [5] [.cycle 9 [5,4,3,1,2,8,0],.cycle 9 [5,4,3,7,8,2,1],.cycle 9 [5,4,3,7,0,8,2],.cycle 9 [5,4,3],.cycle 9 [5,2,8,0,7,3,4],.skip,.cycle 9 [5,4,6],.cycle 9 [5,4,3,1,2,8,7],.cycle 9 [5,2,1,3,7,0,8],.skip]],.fork 6 [4,2] [.cycle 6 [4,3,1,2,8,7,0],.cycle 6 [4,3,1],.skip,.cycle 6 [2,1,3],.skip,.cycle 6 [2,8,0,7,3,4,5],.skip,.cycle 6 [4,3,1,2,8,0,7],.excess 8 [7,0,2,6],.fork 9 [6] [.cycle 9 [6,4,3,1,2,8,0],.cycle 9 [6,4,3,7,8,2,1],.cycle 9 [6,4,3,7,0,8,2],.cycle 9 [6,4,3],.cycle 9 [6,2,8,0,7,3,4],.cycle 9 [6,4,5],.skip,.cycle 9 [6,4,3,1,2,8,7],.cycle 9 [6,2,1,3,7,0,8],.skip]],.cycle 2 [1,3,7],.skip,.fork 9 [2] [.cycle 9 [2,8,0],.excess 1 [2,3,9],.skip,.cycle 9 [2,1,3],.excess 4 [3,5,6,9],.cycle 9 [2,8,0,7,3,4,5],.cycle 9 [2,8,0,7,3,4,6],.cycle 9 [2,8,7],.excess 8 [7,0,2,9],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree852 (b : Bounds G x y) (h : Fits G x y 9 [(8,2),(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree852 h (by decide +kernel)

private def subtree853 : Tree :=
  .cycle 8 [0,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree853 (b : Bounds G x y) (h : Fits G x y 9 [(8,3),(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree853 h (by decide +kernel)

private def subtree854 : Tree :=
  .cycle 8 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree854 (b : Bounds G x y) (h : Fits G x y 9 [(8,4),(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree854 h (by decide +kernel)

private def subtree855 : Tree :=
  .fork 6 [4] [.excess 0 [7,8,6],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.excess 3 [1,4,7,6],.skip,.fork 6 [4,5] [.cycle 6 [5,8,0],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.fork 9 [6] [.cycle 9 [6,5,4,3,7,8,0],.cycle 9 [6,4,5,8,7,3,1],.cycle 9 [6,5,8,7,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,7,0,8,5],.skip,.excess 7 [3,8,0,9],.cycle 9 [6,5,4,3,7,0,8],.skip]],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.fork 6 [4,9] [.excess 0 [7,8,6],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.excess 3 [1,4,7,6],.skip,.fork 9 [6] [.cycle 9 [6,5,4,3,7,8,0],.cycle 9 [6,4,5,8,7,3,1],.cycle 9 [6,5,8,7,3,1,2],.cycle 9 [6,4,3],.cycle 9 [6,5,4],.cycle 9 [6,4,3,7,0,8,5],.skip,.excess 7 [3,8,0,9],.cycle 9 [6,5,4,3,7,0,8],.skip],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree855 (b : Bounds G x y) (h : Fits G x y 9 [(8,5),(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree855 h (by decide +kernel)

private def subtree856 : Tree :=
  .fork 5 [4] [.excess 0 [7,8,5],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.excess 3 [1,4,7,5],.skip,.skip,.fork 5 [4,6] [.cycle 5 [6,8,0],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,3,7],.cycle 5 [4,6,8],.fork 9 [5] [.cycle 9 [5,6,4,3,7,8,0],.cycle 9 [5,4,6,8,7,3,1],.cycle 9 [5,6,8,7,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,7,0,8,6],.excess 7 [3,8,0,9],.cycle 9 [5,6,4,3,7,0,8],.skip]],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.fork 5 [4,9] [.excess 0 [7,8,5],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.excess 3 [1,4,7,5],.skip,.skip,.fork 9 [5] [.cycle 9 [5,6,4,3,7,8,0],.cycle 9 [5,4,6,8,7,3,1],.cycle 9 [5,6,8,7,3,1,2],.cycle 9 [5,4,3],.cycle 9 [5,6,4],.skip,.cycle 9 [5,4,3,7,0,8,6],.excess 7 [3,8,0,9],.cycle 9 [5,6,4,3,7,0,8],.skip],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree856 (b : Bounds G x y) (h : Fits G x y 9 [(8,6),(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree856 h (by decide +kernel)

private def subtree857 : Tree :=
  .fork 9 [8] [.cycle 9 [8,7,0],.excess 1 [2,3,9],.fork 2 [1,9] [.cycle 2 [9,8,0],.skip,.skip,.excess 3 [1,4,7,2],.cycle 2 [1,3,4],.cycle 2 [9,8,0,7,3,4,5],.cycle 2 [9,8,0,7,3,4,6],.cycle 2 [1,3,7],.excess 8 [7,0,9,2],.skip],.cycle 9 [8,7,3],.excess 4 [3,5,6,9],.fork 5 [4,9] [.cycle 5 [9,8,0],.cycle 5 [4,3,1],.cycle 5 [9,8,0,7,3,1,2],.excess 3 [1,4,7,5],.skip,.skip,.cycle 5 [9,8,0,7,3,4,6],.cycle 5 [4,3,7],.excess 8 [7,0,9,5],.skip],.fork 6 [4,9] [.cycle 6 [9,8,0],.cycle 6 [4,3,1],.cycle 6 [9,8,0,7,3,1,2],.excess 3 [1,4,7,6],.skip,.cycle 6 [9,8,0,7,3,4,5],.skip,.cycle 6 [4,3,7],.excess 8 [7,0,9,6],.skip],.cycle 9 [8,0,7],.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree857 (b : Bounds G x y) (h : Fits G x y 10 [(8,9),(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree857 h (by decide +kernel)

private theorem certifyFork173 (b : Bounds G x y) (h : Fits G x y 9 [(0,8),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 8) (l := [7,0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 8 9 [7,0] 0) admissible).elim
  · exact certifySubtree851 b extension
  · exact certifySubtree852 b extension
  · exact certifySubtree853 b extension
  · exact certifySubtree854 b extension
  · exact certifySubtree855 b extension
  · exact certifySubtree856 b extension
  · exact ((by decide : ¬ possible 8 9 [7,0] 7) admissible).elim
  · exact ((by decide : ¬ possible 8 9 [7,0] 8) admissible).elim
  · exact certifySubtree857 b extension

private def subtree858 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree858 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree858 h (by decide +kernel)

private def subtree859 : Tree :=
  .excess 1 [2,3,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree859 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree859 h (by decide +kernel)

private def subtree860 : Tree :=
  .cycle 9 [0,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree860 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree860 h (by decide +kernel)

private def subtree861 : Tree :=
  .excess 4 [3,5,6,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree861 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree861 h (by decide +kernel)

private def subtree862 : Tree :=
  .fork 5 [4,9] [.excess 0 [7,9,5],.cycle 5 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,5,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,5,8],.cycle 8 [7,0,9,2,5,4,3],.cycle 8 [7,3,1,2,9,5,4],.excess 5 [4,9,2,8],.cycle 8 [7,3,1,2,5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,5],.skip,.skip,.fork 6 [4,5] [.cycle 6 [5,4,3,1,2,9,0],.cycle 6 [4,3,1],.cycle 6 [5,4,3,7,0,9,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,3,1,2,9,0,7],.cycle 6 [5,9,2,1,3,7,8],.cycle 6 [4,5,9]],.cycle 5 [4,3,1,2,9,0,7],.fork 8 [7,5] [.cycle 8 [5,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [5,4,3,7,0,9,2],.cycle 8 [5,4,3],.cycle 8 [7,3,1,2,9,5,4],.skip,.cycle 8 [5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree862 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree862 h (by decide +kernel)

private def subtree863 : Tree :=
  .fork 6 [4,9] [.excess 0 [7,9,6],.cycle 6 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,6,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,6,8],.cycle 8 [7,0,9,2,6,4,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [7,3,1,2,6,4,5],.excess 6 [4,9,2,8],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,6],.skip,.fork 5 [4,6] [.cycle 5 [6,4,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [6,4,3,7,0,9,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,3,1,2,9,0,7],.cycle 5 [6,9,2,1,3,7,8],.cycle 5 [4,6,9]],.skip,.cycle 6 [4,3,1,2,9,0,7],.fork 8 [7,6] [.cycle 8 [6,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [6,4,3,7,0,9,2],.cycle 8 [6,4,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [6,4,5],.skip,.skip,.skip,.cycle 8 [7,0,9]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree863 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree863 h (by decide +kernel)

private def subtree864 : Tree :=
  .excess 7 [3,8,0,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree864 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree864 h (by decide +kernel)

private def subtree865 : Tree :=
  .cycle 9 [0,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree865 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 7 subtree865 h (by decide +kernel)

private theorem certifyFork174 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0,2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0,2] 0) admissible).elim
  · exact certifySubtree859 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 2) admissible).elim
  · exact certifySubtree860 b extension
  · exact certifySubtree861 b extension
  · exact certifySubtree862 b extension
  · exact certifySubtree863 b extension
  · exact certifySubtree864 b extension
  · exact certifySubtree865 b extension
  · exact ((by decide : ¬ possible 9 10 [0,2] 9) admissible).elim

private def subtree866 : Tree :=
  .cycle 9 [0,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree866 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree866 h (by decide +kernel)

private def subtree867 : Tree :=
  .excess 4 [3,5,6,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree867 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree867 h (by decide +kernel)

private def subtree868 : Tree :=
  .fork 9 [0,5] [.skip,.excess 1 [2,3,9],.fork 5 [4,9] [.excess 0 [7,9,5],.cycle 5 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,5,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,5,8],.cycle 8 [7,0,9,5,2,1,3],.cycle 8 [7,3,1,2,9,5,4],.excess 5 [4,9,2,8],.cycle 8 [7,3,1,2,5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,5],.skip,.skip,.fork 6 [4,5] [.cycle 6 [5,4,3,1,2,9,0],.cycle 6 [4,3,1],.cycle 6 [5,4,3,7,0,9,2],.cycle 6 [5,4,3],.skip,.skip,.skip,.cycle 6 [4,3,1,2,9,0,7],.cycle 6 [5,9,2,1,3,7,8],.cycle 6 [4,5,9]],.cycle 5 [4,3,1,2,9,0,7],.fork 8 [7,5] [.cycle 8 [5,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [5,4,3,7,0,9,2],.cycle 8 [5,4,3],.cycle 8 [7,3,1,2,9,5,4],.skip,.cycle 8 [5,4,6],.skip,.skip,.cycle 8 [7,0,9]],.skip],.cycle 9 [0,7,3],.excess 4 [3,5,6,9],.skip,.cycle 9 [5,4,6],.excess 7 [3,8,0,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree868 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree868 h (by decide +kernel)

private def subtree869 : Tree :=
  .fork 9 [0,6] [.skip,.excess 1 [2,3,9],.fork 6 [4,9] [.excess 0 [7,9,6],.cycle 6 [4,3,1],.fork 8 [7] [.cycle 8 [7,3,1,2,6,9,0],.cycle 8 [7,3,1],.excess 2 [1,9,6,8],.cycle 8 [7,0,9,6,2,1,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [7,3,1,2,6,4,5],.excess 6 [4,9,2,8],.skip,.skip,.cycle 8 [7,0,9]],.excess 3 [1,4,7,6],.skip,.fork 5 [4,6] [.cycle 5 [6,4,3,1,2,9,0],.cycle 5 [4,3,1],.cycle 5 [6,4,3,7,0,9,2],.cycle 5 [6,4,3],.skip,.skip,.skip,.cycle 5 [4,3,1,2,9,0,7],.cycle 5 [6,9,2,1,3,7,8],.cycle 5 [4,6,9]],.skip,.cycle 6 [4,3,1,2,9,0,7],.fork 8 [7,6] [.cycle 8 [6,4,3,1,2,9,0],.cycle 8 [7,3,1],.cycle 8 [6,4,3,7,0,9,2],.cycle 8 [6,4,3],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [6,4,5],.skip,.skip,.skip,.cycle 8 [7,0,9]],.skip],.cycle 9 [0,7,3],.excess 4 [3,5,6,9],.cycle 9 [6,4,5],.skip,.excess 7 [3,8,0,9],.cycle 9 [0,7,8],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree869 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree869 h (by decide +kernel)

private def subtree870 : Tree :=
  .excess 7 [3,8,0,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree870 (b : Bounds G x y) (h : Fits G x y 10 [(9,7),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree870 h (by decide +kernel)

private def subtree871 : Tree :=
  .cycle 9 [0,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree871 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree871 h (by decide +kernel)

private theorem certifyFork175 (b : Bounds G x y) (h : Fits G x y 10 [(0,9),(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [0]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 9 10 [0] 0) admissible).elim
  · exact certifySubtree858 b extension
  · exact certifyFork174 b extension
  · exact certifySubtree866 b extension
  · exact certifySubtree867 b extension
  · exact certifySubtree868 b extension
  · exact certifySubtree869 b extension
  · exact certifySubtree870 b extension
  · exact certifySubtree871 b extension
  · exact ((by decide : ¬ possible 9 10 [0] 9) admissible).elim

private theorem certifyFork176 (b : Bounds G x y) (h : Fits G x y 9 [(7,0),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 9 [7] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 9 [7] 1) admissible).elim
  · exact certifySubtree846 b extension
  · exact certifySubtree847 b extension
  · exact certifySubtree848 b extension
  · exact certifySubtree849 b extension
  · exact certifySubtree850 b extension
  · exact ((by decide : ¬ possible 0 9 [7] 7) admissible).elim
  · exact certifyFork173 b extension
  · exact certifyFork175 b extension

private def subtree872 : Tree :=
  .excess 1 [2,3,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree872 (b : Bounds G x y) (h : Fits G x y 9 [(7,1),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree872 h (by decide +kernel)

private def subtree873 : Tree :=
  .cycle 7 [3,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree873 (b : Bounds G x y) (h : Fits G x y 9 [(7,2),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree873 h (by decide +kernel)

private def subtree874 : Tree :=
  .excess 4 [3,5,6,7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree874 (b : Bounds G x y) (h : Fits G x y 9 [(7,4),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree874 h (by decide +kernel)

private def subtree875 : Tree :=
  .cycle 7 [3,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree875 (b : Bounds G x y) (h : Fits G x y 9 [(7,5),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree875 h (by decide +kernel)

private def subtree876 : Tree :=
  .cycle 7 [3,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree876 (b : Bounds G x y) (h : Fits G x y 9 [(7,6),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 10 subtree876 h (by decide +kernel)

private def subtree877 : Tree :=
  .fork 9 [7,0] [.skip,.cycle 9 [7,3,1],.fork 8 [7] [.cycle 8 [7,9,0],.cycle 8 [7,3,1],.cycle 8 [7,9,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.excess 9 [7,0,2,8]],.excess 3 [1,4,7,9],.cycle 9 [7,3,4],.fork 5 [4,9] [.excess 0 [9,2,5],.cycle 5 [4,3,1],.cycle 5 [9,0,2],.cycle 5 [9,7,3],.skip,.skip,.cycle 5 [9,0,2,1,3,4,6],.cycle 5 [4,3,1,2,0,9,7],.cycle 5 [9,7,8],.skip],.fork 6 [4,9] [.excess 0 [9,2,6],.cycle 6 [4,3,1],.cycle 6 [9,0,2],.cycle 6 [9,7,3],.skip,.cycle 6 [9,0,2,1,3,4,5],.skip,.cycle 6 [4,3,1,2,0,9,7],.cycle 6 [9,7,8],.skip],.skip,.fork 8 [7,9] [.cycle 8 [7,9,0],.cycle 8 [7,3,1],.cycle 8 [9,0,2],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.cycle 8 [9,0,2,1,3,4,5],.cycle 8 [9,0,2,1,3,4,6],.skip,.skip,.skip],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree877 (b : Bounds G x y) (h : Fits G x y 10 [(0,2),(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree877 h (by decide +kernel)

private def subtree878 : Tree :=
  .cycle 0 [9,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree878 (b : Bounds G x y) (h : Fits G x y 10 [(0,3),(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree878 h (by decide +kernel)

private def subtree879 : Tree :=
  .excess 4 [3,5,6,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree879 (b : Bounds G x y) (h : Fits G x y 10 [(0,4),(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree879 h (by decide +kernel)

private def subtree880 : Tree :=
  .fork 9 [7,0] [.skip,.cycle 9 [7,3,1],.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [0,9,2],.excess 3 [1,4,7,5],.skip,.skip,.cycle 5 [0,9,2,1,3,4,6],.cycle 5 [4,3,7],.cycle 5 [4,3,1,2,9,7,8],.excess 9 [7,0,2,5]],.excess 3 [1,4,7,9],.cycle 9 [7,3,4],.fork 2 [1] [.excess 0 [9,5,2],.skip,.skip,.excess 3 [1,4,7,2],.cycle 2 [1,3,4],.excess 5 [4,0,9,2],.cycle 2 [1,3,7,9,5,4,6],.cycle 2 [1,3,4,5,0,9,7],.cycle 2 [1,3,4,5,9,7,8],.excess 9 [7,0,5,2]],.fork 6 [4,9] [.cycle 6 [4,5,0],.cycle 6 [4,3,1],.cycle 6 [9,0,5,4,3,1,2],.cycle 6 [9,7,3],.skip,.cycle 6 [9,0,5],.skip,.cycle 6 [4,3,7],.cycle 6 [9,7,8],.skip],.skip,.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [0,9,8,7,3,1,2],.excess 3 [1,4,7,5],.skip,.skip,.cycle 5 [0,9,8,7,3,4,6],.cycle 5 [4,3,7],.cycle 5 [0,9,8],.excess 9 [7,0,8,5]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree880 (b : Bounds G x y) (h : Fits G x y 10 [(0,5),(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree880 h (by decide +kernel)

private def subtree881 : Tree :=
  .fork 9 [7,0] [.skip,.cycle 9 [7,3,1],.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [0,9,2],.excess 3 [1,4,7,6],.skip,.cycle 6 [0,9,2,1,3,4,5],.skip,.cycle 6 [4,3,7],.cycle 6 [4,3,1,2,9,7,8],.excess 9 [7,0,2,6]],.excess 3 [1,4,7,9],.cycle 9 [7,3,4],.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,9,7,3,1,2],.excess 3 [1,4,7,6],.skip,.cycle 6 [0,9,5],.skip,.cycle 6 [4,3,7],.cycle 6 [0,9,5,4,3,7,8],.cycle 6 [4,5,9]],.fork 2 [1] [.excess 0 [9,6,2],.skip,.skip,.excess 3 [1,4,7,2],.cycle 2 [1,3,4],.cycle 2 [1,3,7,9,6,4,5],.excess 6 [4,0,9,2],.cycle 2 [1,3,4,6,0,9,7],.cycle 2 [1,3,4,6,9,7,8],.excess 9 [7,0,6,2]],.skip,.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [0,9,8,7,3,1,2],.excess 3 [1,4,7,6],.skip,.cycle 6 [0,9,8,7,3,4,5],.skip,.cycle 6 [4,3,7],.cycle 6 [0,9,8],.excess 9 [7,0,8,6]],.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree881 (b : Bounds G x y) (h : Fits G x y 10 [(0,6),(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree881 h (by decide +kernel)

private def subtree882 : Tree :=
  .excess 7 [3,8,9,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree882 (b : Bounds G x y) (h : Fits G x y 10 [(0,7),(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree882 h (by decide +kernel)

private def subtree883 : Tree :=
  .cycle 0 [9,7,8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree883 (b : Bounds G x y) (h : Fits G x y 10 [(0,8),(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree883 h (by decide +kernel)

private theorem certifyFork177 (b : Bounds G x y) (h : Fits G x y 10 [(9,0),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 0) (l := [9]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 0 10 [9] 0) admissible).elim
  · exact ((by decide : ¬ possible 0 10 [9] 1) admissible).elim
  · exact certifySubtree877 b extension
  · exact certifySubtree878 b extension
  · exact certifySubtree879 b extension
  · exact certifySubtree880 b extension
  · exact certifySubtree881 b extension
  · exact certifySubtree882 b extension
  · exact certifySubtree883 b extension
  · exact ((by decide : ¬ possible 0 10 [9] 9) admissible).elim

private def subtree884 : Tree :=
  .cycle 9 [7,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree884 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree884 h (by decide +kernel)

private def subtree885 : Tree :=
  .fork 8 [7] [.fork 8 [7,0] [.skip,.cycle 8 [7,3,1],.cycle 8 [7,9,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.fork 0 [8] [.skip,.skip,.cycle 0 [8,9,2],.cycle 0 [8,7,3],.cycle 0 [8,7,9,2,1,3,4],.cycle 0 [8,9,2,1,3,4,5],.cycle 0 [8,9,2,1,3,4,6],.cycle 0 [8,9,7],.skip,.cycle 0 [8,7,9]]],.cycle 8 [7,3,1],.cycle 8 [7,9,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.fork 8 [7,9] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,9,2],.cycle 0 [8,7,3],.cycle 0 [8,7,9,2,1,3,4],.cycle 0 [8,9,2,1,3,4,5],.cycle 0 [8,9,2,1,3,4,6],.cycle 0 [8,9,7],.skip,.cycle 0 [8,7,9]],.cycle 8 [7,3,1],.cycle 8 [7,9,2],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.skip]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree885 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree885 h (by decide +kernel)

private def subtree886 : Tree :=
  .excess 3 [1,4,7,9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree886 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree886 h (by decide +kernel)

private def subtree887 : Tree :=
  .cycle 9 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree887 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 9 subtree887 h (by decide +kernel)

private def subtree888 : Tree :=
  .fork 8 [7] [.cycle 8 [7,9,0],.cycle 8 [7,3,1],.cycle 8 [7,9,5,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.cycle 8 [7,9,5],.fork 8 [7,6] [.cycle 8 [7,9,0],.cycle 8 [7,3,1],.cycle 8 [7,9,5,4,3,1,2],.cycle 8 [6,4,3],.cycle 8 [7,3,4],.cycle 8 [7,9,5],.skip,.skip,.skip,.excess 9 [7,5,0,8]],.skip,.skip,.excess 9 [7,5,0,8]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree888 (b : Bounds G x y) (h : Fits G x y 10 [(9,0),(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree888 h (by decide +kernel)

private def subtree889 : Tree :=
  .cycle 9 [7,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree889 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree889 h (by decide +kernel)

private def subtree890 : Tree :=
  .fork 8 [7] [.fork 8 [7,0] [.skip,.cycle 8 [7,3,1],.cycle 8 [7,9,5,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,1,2,9,5,4],.cycle 8 [7,9,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.excess 9 [7,5,2,8]],.cycle 8 [7,3,1],.cycle 8 [7,9,5,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,1,2,9,5,4],.cycle 8 [7,9,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.excess 9 [7,5,2,8]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree890 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree890 h (by decide +kernel)

private def subtree891 : Tree :=
  .cycle 9 [5,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree891 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree891 h (by decide +kernel)

private def subtree892 : Tree :=
  .cycle 9 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree892 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree892 h (by decide +kernel)

private def subtree893 : Tree :=
  .cycle 9 [5,4,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree893 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree893 h (by decide +kernel)

private def subtree894 : Tree :=
  .fork 8 [7,9] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,9,5,4,3,1,2],.cycle 0 [8,7,3],.excess 4 [3,5,6,0],.cycle 0 [8,9,5],.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,9,7,3,1,2],.cycle 6 [0,8,7,9,5,4,3],.skip,.cycle 6 [0,8,9,7,3,4,5],.skip,.cycle 6 [4,3,7],.excess 8 [7,9,0,6],.cycle 6 [4,5,9]],.cycle 0 [8,9,7],.skip,.cycle 0 [8,7,9]],.cycle 8 [7,3,1],.cycle 8 [7,9,5,4,3,1,2],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.cycle 8 [7,9,5],.fork 6 [4,8] [.fork 5 [4,9] [.cycle 5 [4,3,7,9,8,6,0],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [9,7,3],.skip,.skip,.cycle 5 [9,8,6],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.skip],.cycle 6 [4,3,1],.cycle 6 [4,5,9,7,3,1,2],.cycle 6 [8,7,3],.skip,.cycle 6 [8,9,5],.skip,.cycle 6 [4,3,7],.skip,.cycle 6 [4,5,9]],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree894 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree894 h (by decide +kernel)

private theorem certifyFork178 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [7,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree888 b extension
  · exact certifySubtree889 b extension
  · exact certifySubtree890 b extension
  · exact certifySubtree891 b extension
  · exact certifySubtree892 b extension
  · exact ((by decide : ¬ possible 9 10 [7,5] 5) admissible).elim
  · exact certifySubtree893 b extension
  · exact ((by decide : ¬ possible 9 10 [7,5] 7) admissible).elim
  · exact certifySubtree894 b extension
  · exact ((by decide : ¬ possible 9 10 [7,5] 9) admissible).elim

private def subtree895 : Tree :=
  .fork 8 [7] [.cycle 8 [7,9,0],.cycle 8 [7,3,1],.cycle 8 [7,9,6,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,4],.fork 8 [7,5] [.cycle 8 [7,9,0],.cycle 8 [7,3,1],.cycle 8 [7,9,6,4,3,1,2],.cycle 8 [5,4,3],.cycle 8 [7,3,4],.skip,.cycle 8 [7,9,6],.skip,.skip,.excess 9 [7,6,0,8]],.cycle 8 [7,9,6],.skip,.skip,.excess 9 [7,6,0,8]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree895 (b : Bounds G x y) (h : Fits G x y 10 [(9,0),(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree895 h (by decide +kernel)

private def subtree896 : Tree :=
  .cycle 9 [7,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree896 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree896 h (by decide +kernel)

private def subtree897 : Tree :=
  .fork 8 [7] [.fork 8 [7,0] [.skip,.cycle 8 [7,3,1],.cycle 8 [7,9,6,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,6],.skip,.skip,.excess 9 [7,6,2,8]],.cycle 8 [7,3,1],.cycle 8 [7,9,6,4,3,1,2],.excess 3 [1,4,7,8],.cycle 8 [7,3,1,2,9,6,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,6],.skip,.skip,.excess 9 [7,6,2,8]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree897 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree897 h (by decide +kernel)

private def subtree898 : Tree :=
  .cycle 9 [6,4,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree898 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree898 h (by decide +kernel)

private def subtree899 : Tree :=
  .cycle 9 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree899 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree899 h (by decide +kernel)

private def subtree900 : Tree :=
  .cycle 9 [6,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree900 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree900 h (by decide +kernel)

private def subtree901 : Tree :=
  .fork 8 [7,9] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,9,6,4,3,1,2],.cycle 0 [8,7,3],.excess 4 [3,5,6,0],.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,6,9,7,3,1,2],.cycle 5 [0,8,7,9,6,4,3],.skip,.skip,.cycle 5 [0,8,9,7,3,4,6],.cycle 5 [4,3,7],.excess 8 [7,9,0,5],.cycle 5 [4,6,9]],.cycle 0 [8,9,6],.cycle 0 [8,9,7],.skip,.cycle 0 [8,7,9]],.cycle 8 [7,3,1],.cycle 8 [7,9,6,4,3,1,2],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.fork 6 [4,9] [.fork 5 [4,8] [.cycle 5 [4,3,7,8,9,6,0],.cycle 5 [4,3,1],.cycle 5 [4,6,9,7,3,1,2],.cycle 5 [8,7,3],.skip,.skip,.cycle 5 [8,9,6],.cycle 5 [4,3,7],.skip,.cycle 5 [4,6,9]],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [9,7,3],.skip,.cycle 6 [9,8,5],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.skip],.cycle 8 [7,9,6],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree901 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree901 h (by decide +kernel)

private theorem certifyFork179 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [7,6]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree895 b extension
  · exact certifySubtree896 b extension
  · exact certifySubtree897 b extension
  · exact certifySubtree898 b extension
  · exact certifySubtree899 b extension
  · exact certifySubtree900 b extension
  · exact ((by decide : ¬ possible 9 10 [7,6] 6) admissible).elim
  · exact ((by decide : ¬ possible 9 10 [7,6] 7) admissible).elim
  · exact certifySubtree901 b extension
  · exact ((by decide : ¬ possible 9 10 [7,6] 9) admissible).elim

private def subtree902 : Tree :=
  .fork 8 [7,9] [.cycle 8 [7,9,0],.cycle 8 [7,3,1],.fork 0 [9] [.skip,.skip,.cycle 0 [9,8,2],.cycle 0 [9,7,3],.cycle 0 [9,7,8,2,1,3,4],.cycle 0 [9,8,2,1,3,4,5],.cycle 0 [9,8,2,1,3,4,6],.cycle 0 [9,8,7],.cycle 0 [9,7,8],.skip],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.fork 0 [9] [.skip,.skip,.cycle 0 [9,8,5,4,3,1,2],.cycle 0 [9,7,3],.excess 4 [3,5,6,0],.cycle 0 [9,8,5],.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [0,9,7,8,5,4,3],.skip,.cycle 6 [0,9,8,7,3,4,5],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.excess 9 [7,8,0,6]],.cycle 0 [9,8,7],.cycle 0 [9,7,8],.skip],.fork 0 [9] [.skip,.skip,.cycle 0 [9,8,6,4,3,1,2],.cycle 0 [9,7,3],.excess 4 [3,5,6,0],.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [0,9,7,8,6,4,3],.skip,.skip,.cycle 5 [0,9,8,7,3,4,6],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.excess 9 [7,8,0,5]],.cycle 0 [9,8,6],.cycle 0 [9,8,7],.cycle 0 [9,7,8],.skip],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree902 (b : Bounds G x y) (h : Fits G x y 10 [(9,0),(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree902 h (by decide +kernel)

private def subtree903 : Tree :=
  .cycle 9 [7,3,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree903 (b : Bounds G x y) (h : Fits G x y 10 [(9,1),(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree903 h (by decide +kernel)

private def subtree904 : Tree :=
  .fork 8 [7,9] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,9,2],.cycle 0 [8,7,3],.cycle 0 [8,7,9,2,1,3,4],.cycle 0 [8,9,2,1,3,4,5],.cycle 0 [8,9,2,1,3,4,6],.cycle 0 [8,9,7],.skip,.cycle 0 [8,7,9]],.cycle 8 [7,3,1],.cycle 8 [7,9,2],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.cycle 8 [7,9,2,1,3,4,5],.cycle 8 [7,9,2,1,3,4,6],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree904 (b : Bounds G x y) (h : Fits G x y 10 [(9,2),(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree904 h (by decide +kernel)

private def subtree905 : Tree :=
  .cycle 9 [8,7,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree905 (b : Bounds G x y) (h : Fits G x y 10 [(9,3),(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree905 h (by decide +kernel)

private def subtree906 : Tree :=
  .cycle 9 [7,3,4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree906 (b : Bounds G x y) (h : Fits G x y 10 [(9,4),(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree906 h (by decide +kernel)

private def subtree907 : Tree :=
  .fork 8 [7,9] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,9,5,4,3,1,2],.cycle 0 [8,7,3],.excess 4 [3,5,6,0],.cycle 0 [8,9,5],.fork 6 [4,0] [.skip,.cycle 6 [4,3,1],.cycle 6 [4,5,9,7,3,1,2],.cycle 6 [0,8,7,9,5,4,3],.skip,.cycle 6 [0,8,9,7,3,4,5],.skip,.cycle 6 [4,3,7],.excess 8 [7,9,0,6],.cycle 6 [4,5,9]],.cycle 0 [8,9,7],.skip,.cycle 0 [8,7,9]],.cycle 8 [7,3,1],.cycle 8 [7,9,5,4,3,1,2],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.cycle 8 [7,9,5],.fork 6 [4,8] [.fork 5 [4,9] [.cycle 5 [4,3,7,9,8,6,0],.cycle 5 [4,3,1],.cycle 5 [4,6,8,7,3,1,2],.cycle 5 [9,7,3],.skip,.skip,.cycle 5 [9,8,6],.cycle 5 [4,3,7],.cycle 5 [4,6,8],.skip],.cycle 6 [4,3,1],.cycle 6 [4,5,9,7,3,1,2],.cycle 6 [8,7,3],.skip,.cycle 6 [8,9,5],.skip,.cycle 6 [4,3,7],.skip,.cycle 6 [4,5,9]],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree907 (b : Bounds G x y) (h : Fits G x y 10 [(9,5),(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree907 h (by decide +kernel)

private def subtree908 : Tree :=
  .fork 8 [7,9] [.fork 0 [8] [.skip,.skip,.cycle 0 [8,9,6,4,3,1,2],.cycle 0 [8,7,3],.excess 4 [3,5,6,0],.fork 5 [4,0] [.skip,.cycle 5 [4,3,1],.cycle 5 [4,6,9,7,3,1,2],.cycle 5 [0,8,7,9,6,4,3],.skip,.skip,.cycle 5 [0,8,9,7,3,4,6],.cycle 5 [4,3,7],.excess 8 [7,9,0,5],.cycle 5 [4,6,9]],.cycle 0 [8,9,6],.cycle 0 [8,9,7],.skip,.cycle 0 [8,7,9]],.cycle 8 [7,3,1],.cycle 8 [7,9,6,4,3,1,2],.cycle 8 [9,7,3],.cycle 8 [7,3,4],.fork 6 [4,9] [.fork 5 [4,8] [.cycle 5 [4,3,7,8,9,6,0],.cycle 5 [4,3,1],.cycle 5 [4,6,9,7,3,1,2],.cycle 5 [8,7,3],.skip,.skip,.cycle 5 [8,9,6],.cycle 5 [4,3,7],.skip,.cycle 5 [4,6,9]],.cycle 6 [4,3,1],.cycle 6 [4,5,8,7,3,1,2],.cycle 6 [9,7,3],.skip,.cycle 6 [9,8,5],.skip,.cycle 6 [4,3,7],.cycle 6 [4,5,8],.skip],.cycle 8 [7,9,6],.skip,.skip,.skip]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certifySubtree908 (b : Bounds G x y) (h : Fits G x y 10 [(9,6),(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  exact sound b 8 subtree908 h (by decide +kernel)

private theorem certifyFork180 (b : Bounds G x y) (h : Fits G x y 10 [(9,8),(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [7,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifySubtree902 b extension
  · exact certifySubtree903 b extension
  · exact certifySubtree904 b extension
  · exact certifySubtree905 b extension
  · exact certifySubtree906 b extension
  · exact certifySubtree907 b extension
  · exact certifySubtree908 b extension
  · exact ((by decide : ¬ possible 9 10 [7,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 9 10 [7,8] 8) admissible).elim
  · exact ((by decide : ¬ possible 9 10 [7,8] 9) admissible).elim

private theorem certifyFork181 (b : Bounds G x y) (h : Fits G x y 10 [(7,9),(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 9) (l := [7]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork177 b extension
  · exact certifySubtree884 b extension
  · exact certifySubtree885 b extension
  · exact certifySubtree886 b extension
  · exact certifySubtree887 b extension
  · exact certifyFork178 b extension
  · exact certifyFork179 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 7) admissible).elim
  · exact certifyFork180 b extension
  · exact ((by decide : ¬ possible 9 10 [7] 9) admissible).elim

private theorem certifyFork182 (b : Bounds G x y) (h : Fits G x y 9 [(7,8),(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [3,8]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork176 b extension
  · exact certifySubtree872 b extension
  · exact certifySubtree873 b extension
  · exact ((by decide : ¬ possible 7 9 [3,8] 3) admissible).elim
  · exact certifySubtree874 b extension
  · exact certifySubtree875 b extension
  · exact certifySubtree876 b extension
  · exact ((by decide : ¬ possible 7 9 [3,8] 7) admissible).elim
  · exact ((by decide : ¬ possible 7 9 [3,8] 8) admissible).elim
  · exact certifyFork181 b extension

private theorem certifyFork183 (b : Bounds G x y) (h : Fits G x y 8 [(3,7),(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 7) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork172 b extension
  · exact certifySubtree841 b extension
  · exact certifySubtree842 b extension
  · exact ((by decide : ¬ possible 7 8 [3] 3) admissible).elim
  · exact certifySubtree843 b extension
  · exact certifySubtree844 b extension
  · exact certifySubtree845 b extension
  · exact ((by decide : ¬ possible 7 8 [3] 7) admissible).elim
  · exact certifyFork182 b extension
  · exact ((by decide : ¬ possible 7 8 [3] 9) admissible).elim

private theorem certifyFork184 (b : Bounds G x y) (h : Fits G x y 7 [(4,6),(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 3) (l := [1,4]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork121 b extension
  · exact ((by decide : ¬ possible 3 7 [1,4] 1) admissible).elim
  · exact certifyFork141 b extension
  · exact ((by decide : ¬ possible 3 7 [1,4] 3) admissible).elim
  · exact ((by decide : ¬ possible 3 7 [1,4] 4) admissible).elim
  · exact certifyFork154 b extension
  · exact certifyFork167 b extension
  · exact certifyFork183 b extension
  · exact ((by decide : ¬ possible 3 7 [1,4] 8) admissible).elim
  · exact ((by decide : ¬ possible 3 7 [1,4] 9) admissible).elim

private theorem certifyFork185 (b : Bounds G x y) (h : Fits G x y 6 [(4,5),(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [3,5]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork108 b extension
  · exact certifySubtree483 b extension
  · exact certifySubtree484 b extension
  · exact ((by decide : ¬ possible 4 6 [3,5] 3) admissible).elim
  · exact ((by decide : ¬ possible 4 6 [3,5] 4) admissible).elim
  · exact ((by decide : ¬ possible 4 6 [3,5] 5) admissible).elim
  · exact certifyFork184 b extension
  · exact ((by decide : ¬ possible 4 6 [3,5] 7) admissible).elim
  · exact ((by decide : ¬ possible 4 6 [3,5] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 6 [3,5] 9) admissible).elim

private theorem certifyFork186 (b : Bounds G x y) (h : Fits G x y 5 [(3,4),(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 4) (l := [3]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork87 b extension
  · exact certifySubtree383 b extension
  · exact certifySubtree384 b extension
  · exact ((by decide : ¬ possible 4 5 [3] 3) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3] 4) admissible).elim
  · exact certifyFork185 b extension
  · exact ((by decide : ¬ possible 4 5 [3] 6) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3] 7) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3] 8) admissible).elim
  · exact ((by decide : ¬ possible 4 5 [3] 9) admissible).elim

private theorem certifyFork187 (b : Bounds G x y) (h : Fits G x y 4 [(1,3),(1,2)] f) : Win G := by
  apply branch h b (a := 3) (l := [1]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact certifyFork31 b extension
  · exact ((by decide : ¬ possible 3 4 [1] 1) admissible).elim
  · exact certifyFork65 b extension
  · exact ((by decide : ¬ possible 3 4 [1] 3) admissible).elim
  · exact certifyFork186 b extension
  · exact ((by decide : ¬ possible 3 4 [1] 5) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1] 6) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1] 7) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1] 8) admissible).elim
  · exact ((by decide : ¬ possible 3 4 [1] 9) admissible).elim

private theorem certifyFork188 (b : Bounds G x y) (h : Fits G x y 3 [(1,2)] f) : Win G := by
  apply branch h b (a := 1) (l := [2]) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 1 3 [2] 0) admissible).elim
  · exact ((by decide : ¬ possible 1 3 [2] 1) admissible).elim
  · exact ((by decide : ¬ possible 1 3 [2] 2) admissible).elim
  · exact certifyFork187 b extension
  · exact ((by decide : ¬ possible 1 3 [2] 4) admissible).elim
  · exact ((by decide : ¬ possible 1 3 [2] 5) admissible).elim
  · exact ((by decide : ¬ possible 1 3 [2] 6) admissible).elim
  · exact ((by decide : ¬ possible 1 3 [2] 7) admissible).elim
  · exact ((by decide : ¬ possible 1 3 [2] 8) admissible).elim
  · exact ((by decide : ¬ possible 1 3 [2] 9) admissible).elim

private theorem certifyFork189 (b : Bounds G x y) (h : Fits G x y 2 [] f) : Win G := by
  apply branch h b (a := 1) (l := []) (by decide) (by decide) (by decide)
  intro j cap admissible g extension
  interval_cases j
  · exact ((by decide : ¬ possible 1 2 [] 0) admissible).elim
  · exact ((by decide : ¬ possible 1 2 [] 1) admissible).elim
  · exact certifyFork188 b extension
  · exact ((by decide : ¬ possible 1 2 [] 3) admissible).elim
  · exact ((by decide : ¬ possible 1 2 [] 4) admissible).elim
  · exact ((by decide : ¬ possible 1 2 [] 5) admissible).elim
  · exact ((by decide : ¬ possible 1 2 [] 6) admissible).elim
  · exact ((by decide : ¬ possible 1 2 [] 7) admissible).elim
  · exact ((by decide : ¬ possible 1 2 [] 8) admissible).elim
  · exact ((by decide : ¬ possible 1 2 [] 9) admissible).elim

theorem certified (b : Bounds G x y) : Win G := by
  apply certifyFork189 b (f := fun i => if i = 0 then x else y)
  refine ⟨le_rfl,rfl,rfl,?_,by simp⟩
  intro i hi j hj eq
  have := b.sep
  split at eq <;> split at eq <;> first | omega | grind

end SmallPaths

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro V G _ _ x y small sep gap dx dy reg _ t _ _
  left
  exact SmallPaths.certified ⟨small,sep,gap,dx,dy,reg⟩
