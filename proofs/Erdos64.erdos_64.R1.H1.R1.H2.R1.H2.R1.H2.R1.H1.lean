import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b851ce096a904f6508d2352aac9416fde525d448/proofs/Erdos64.erdos_64.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
/-!
Explore partial graphs, starting with labels 0 and 1 for the two
marked vertices. A missing neighbour is either one of the labels
already present, or is assigned the next unused label. Thus a single
new-label branch suffices even when several vertices are unnamed.
The leaves give explicit paths, cycles, or too many neighbours.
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

def Win (G : SimpleGraph V) (x y : V) : Prop :=
  (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∨
  ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ (p.length + 3 = 2^k ∨ p.length + 4 = 2^k)

theorem loopWin {a : ℕ} {l : List ℕ}
    (hs : (a :: (l ++ [a])).IsChain (linked E)) (nd : fresh n (l ++ [a]))
    (sz : l.length = 3 ∨ l.length = 7) : Win G x y := by
  obtain ⟨w,hw⟩ := route h hs
  have len := w.length_support
  rw [hw, List.length_map, List.length_cons, List.length_append] at len
  simp only [List.length_singleton] at len
  have hc : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def,
      Walk.support_tail_of_not_nil w (by intro hn; have := hn.length_eq_zero; omega), hw]
    exact ⟨distinct h nd, by omega⟩
  left
  rcases sz with u | u
  · exact ⟨2,_,w,le_rfl,hc,by omega⟩
  · exact ⟨3,_,w,by decide,hc,by omega⟩

theorem pathWin {l : List ℕ}
    (hs : (0 :: (l ++ [1])).IsChain (linked E)) (nd : fresh n (0 :: (l ++ [1])))
    (sz : l.length = 3 ∨ l.length = 4) : Win G x y := by
  obtain ⟨w,hw⟩ := route h hs
  have len := w.length_support
  rw [hw, List.length_map, List.length_cons, List.length_append] at len
  simp only [List.length_singleton] at len
  right
  rw [← h.left, ← h.right]
  exact ⟨3,w,by decide,by rw [Walk.isPath_def, hw]; exact distinct h nd,by omega⟩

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
        Fits G x y (max n (j+1)) ((a,j)::E) g → Win G x y) : Win G x y := by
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
  | path (l : List ℕ)
  | excess (a : ℕ) (l : List ℕ)
  | fork (a : ℕ) (l : List ℕ) (ts : List Tree)

def check : ℕ → Tree → ℕ → Edges → Bool
  | 0, _, _, _ => false
  | _+1, .skip, _, _ => false
  | _+1, .cycle a l, n, E => decide ((a :: (l ++ [a])).IsChain (linked E) ∧
       fresh n (l ++ [a]) ∧ (l.length = 3 ∨ l.length = 7))
  | _+1, .path l, n, E => decide ((0 :: (l ++ [1])).IsChain (linked E) ∧
       fresh n (0 :: (l ++ [1])) ∧ (l.length = 3 ∨ l.length = 4))
  | _+1, .excess a l, n, E => decide (a < n ∧ fresh n l ∧
       (∀ j ∈ l, linked E a j) ∧ degreeAt a < l.length)
  | d+1, .fork a l ts, n, E =>
      decide (a < n ∧ (∀ i ∈ l, i < n) ∧ l.length < degreeAt a) &&
      (List.range 10).all (fun j => if possible a n l j then
        check d (ts.getD j .skip) (max n (j+1)) ((a,j)::E) else true)

theorem sound (b : Bounds G x y) (d : ℕ) (t : Tree) (h : Fits G x y n E f)
    (ok : check d t n E = true) : Win G x y := by
  induction d generalizing n E f t with
  | zero => simp [check] at ok
  | succ d ih =>
    cases t with
    | skip => simp [check] at ok
    | cycle a l =>
      rw [check, decide_eq_true_eq] at ok
      exact loopWin h ok.1 ok.2.1 ok.2.2
    | path l =>
      rw [check, decide_eq_true_eq] at ok
      exact pathWin h ok.1 ok.2.1 ok.2.2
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

theorem start (b : Bounds G x y) (t : Tree) (ok : check 18 t 2 [] = true) : Win G x y := by
  apply sound b 18 t (f := fun i => if i = 0 then x else y) _ ok
  refine ⟨le_rfl,rfl,rfl,?_,by simp⟩
  intro i hi j hj eq
  have := b.sep
  split at eq <;> split at eq <;> first | omega | grind

-- Each list of children is indexed by the label of the new neighbour.
set_option maxHeartbeats 6000000 in
private def casesTree : Tree :=
  .fork 0 [] [
  .skip,
  .skip,
  .fork 0 [2] [
  .skip,
  .skip,
  .skip,
  .fork 1 [] [
  .skip,
  .skip,
  .fork 1 [2] [
  .skip,
  .skip,
  .skip,
  .cycle 1 [2,0,3],
  .fork 2 [0,1] [
  .skip,
  .skip,
  .skip,
  .fork 3 [0,2] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .skip,
  .path [2,3,4],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,3,4],
  .excess 3 [0,2,4,5],
  .skip,
  .path [3,5,4],
  .fork 4 [1,6] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,3,4],
  .excess 3 [0,2,4,5],
  .skip,
  .path [3,5,4],
  .skip,
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,3,5],
  .skip,
  .excess 4 [1,5,6,7],
  .skip,
  .path [3,5,6,4],
  .path [3,5,7,4],
  .fork 5 [3,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,3,5],
  .skip,
  .excess 4 [1,5,6,7],
  .skip,
  .path [3,5,6,4],
  .path [3,5,7,4],
  .skip,
  .fork 6 [4] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,3,6],
  .excess 3 [0,2,5,6],
  .skip,
  .excess 5 [3,6,8,9],
  .skip,
  .fork 6 [4,7] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,3,6],
  .excess 3 [0,2,5,6],
  .skip,
  .excess 5 [3,6,8,9],
  .skip,
  .skip,
  .cycle 6 [4,1,2,0,3,5,8],
  .cycle 6 [4,1,2,0,3,5,9]],
  .cycle 6 [4,1,2,0,3,5,8],
  .cycle 6 [4,1,2,0,3,5,9]]]]]]],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .path [3,4,2],
  .skip,
  .fork 3 [0] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,4],
  .skip,
  .excess 4 [1,2,3,5],
  .path [3,5,4],
  .fork 3 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,4],
  .skip,
  .excess 4 [1,2,3,5],
  .path [3,5,4],
  .skip,
  .fork 5 [4] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,4,5],
  .excess 3 [0,5,6,7],
  .skip,
  .skip,
  .path [3,6,5,4],
  .path [3,7,5,4],
  .fork 5 [4,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,4,5],
  .excess 3 [0,5,6,7],
  .skip,
  .skip,
  .path [3,6,5,4],
  .path [3,7,5,4],
  .skip,
  .fork 6 [3] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,4,6],
  .skip,
  .excess 4 [1,2,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .fork 6 [3,7] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,4,6],
  .skip,
  .excess 4 [1,2,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .skip,
  .cycle 6 [3,0,2,1,4,5,8],
  .cycle 6 [3,0,2,1,4,5,9]],
  .cycle 6 [3,0,2,1,4,5,8],
  .cycle 6 [3,0,2,1,4,5,9]]]]]]],
  .fork 3 [0] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,5],
  .skip,
  .fork 3 [0,4] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,5],
  .skip,
  .skip,
  .path [3,5,2],
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .skip,
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .fork 5 [2,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .skip,
  .fork 6 [3] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .fork 6 [3,8] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [3,9] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .cycle 6 [9,5,8]]]]]]],
  .path [3,5,2],
  .fork 3 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,5],
  .skip,
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .skip,
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .fork 5 [2,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .skip,
  .fork 6 [3] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .fork 6 [3,8] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [3,9] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .cycle 6 [9,5,8]]]]]],
  .path [3,5,2],
  .skip,
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .excess 3 [0,4,6,7],
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .path [3,7,4],
  .fork 4 [1,8] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .excess 3 [0,4,6,7],
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .path [3,7,4],
  .skip,
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,5,6,7],
  .excess 4 [1,5,8,9],
  .skip,
  .path [3,6,5,2],
  .path [3,7,5,2],
  .path [2,5,8,4],
  .path [2,5,9,4]]]]]]]],
  .fork 1 [3] [
  .skip,
  .skip,
  .cycle 1 [3,0,2],
  .skip,
  .fork 3 [0,1] [
  .skip,
  .skip,
  .fork 2 [0,3] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .skip,
  .path [3,2,4],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,5],
  .excess 3 [0,1,2,4],
  .skip,
  .path [2,5,4],
  .fork 4 [1,6] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,5],
  .excess 3 [0,1,2,4],
  .skip,
  .path [2,5,4],
  .skip,
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .skip,
  .excess 3 [0,1,2,5],
  .excess 4 [1,5,6,7],
  .skip,
  .path [2,5,6,4],
  .path [2,5,7,4],
  .fork 5 [2,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .skip,
  .excess 3 [0,1,2,5],
  .excess 4 [1,5,6,7],
  .skip,
  .path [2,5,6,4],
  .path [2,5,7,4],
  .skip,
  .fork 6 [4] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .excess 2 [0,3,5,6],
  .excess 3 [0,1,2,6],
  .skip,
  .excess 5 [2,6,8,9],
  .skip,
  .fork 6 [4,7] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .excess 2 [0,3,5,6],
  .excess 3 [0,1,2,6],
  .skip,
  .excess 5 [2,6,8,9],
  .skip,
  .skip,
  .cycle 6 [4,1,3,0,2,5,8],
  .cycle 6 [4,1,3,0,2,5,9]],
  .cycle 6 [4,1,3,0,2,5,8],
  .cycle 6 [4,1,3,0,2,5,9]]]]]]],
  .skip,
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .path [2,4,3],
  .skip,
  .skip,
  .fork 2 [0] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,4],
  .excess 4 [1,2,3,5],
  .path [2,5,4],
  .fork 2 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,4],
  .excess 4 [1,2,3,5],
  .path [2,5,4],
  .skip,
  .fork 5 [4] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,5,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .skip,
  .path [2,6,5,4],
  .path [2,7,5,4],
  .fork 5 [4,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,5,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .skip,
  .path [2,6,5,4],
  .path [2,7,5,4],
  .skip,
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,4,6],
  .excess 4 [1,3,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .fork 6 [2,7] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,4,6],
  .excess 4 [1,3,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .skip,
  .cycle 6 [2,0,3,1,4,5,8],
  .cycle 6 [2,0,3,1,4,5,9]],
  .cycle 6 [2,0,3,1,4,5,8],
  .cycle 6 [2,0,3,1,4,5,9]]]]]]],
  .fork 2 [0] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,5],
  .fork 2 [0,4] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,5],
  .skip,
  .path [2,5,3],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .fork 5 [3,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .skip,
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [2,9] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .cycle 6 [9,5,8]]]]]]],
  .path [2,5,3],
  .fork 2 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,5],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .fork 5 [3,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .skip,
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [2,9] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .cycle 6 [9,5,8]]]]]],
  .path [2,5,3],
  .skip,
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .path [2,7,4],
  .fork 4 [1,8] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .path [2,7,4],
  .skip,
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,5,6,7],
  .skip,
  .excess 4 [1,5,8,9],
  .skip,
  .path [2,6,5,3],
  .path [2,7,5,3],
  .path [3,5,8,4],
  .path [3,5,9,4]]]]]]]],
  .fork 1 [4] [
  .skip,
  .skip,
  .fork 2 [0,1] [
  .skip,
  .skip,
  .skip,
  .fork 3 [0,2] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .skip,
  .path [2,3,4],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,3,4],
  .excess 3 [0,2,4,5],
  .skip,
  .path [3,5,4],
  .fork 4 [1,6] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,3,4],
  .excess 3 [0,2,4,5],
  .skip,
  .path [3,5,4],
  .skip,
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,3,5],
  .skip,
  .excess 4 [1,5,6,7],
  .skip,
  .path [3,5,6,4],
  .path [3,5,7,4],
  .fork 5 [3,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,3,5],
  .skip,
  .excess 4 [1,5,6,7],
  .skip,
  .path [3,5,6,4],
  .path [3,5,7,4],
  .skip,
  .fork 6 [4] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,3,6],
  .excess 3 [0,2,5,6],
  .skip,
  .excess 5 [3,6,8,9],
  .skip,
  .fork 6 [4,7] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,3,6],
  .excess 3 [0,2,5,6],
  .skip,
  .excess 5 [3,6,8,9],
  .skip,
  .skip,
  .cycle 6 [4,1,2,0,3,5,8],
  .cycle 6 [4,1,2,0,3,5,9]],
  .cycle 6 [4,1,2,0,3,5,8],
  .cycle 6 [4,1,2,0,3,5,9]]]]]]],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .path [3,4,2],
  .skip,
  .fork 3 [0] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,4],
  .skip,
  .excess 4 [1,2,3,5],
  .path [3,5,4],
  .fork 3 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,4],
  .skip,
  .excess 4 [1,2,3,5],
  .path [3,5,4],
  .skip,
  .fork 5 [4] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,4,5],
  .excess 3 [0,5,6,7],
  .skip,
  .skip,
  .path [3,6,5,4],
  .path [3,7,5,4],
  .fork 5 [4,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .excess 2 [0,1,4,5],
  .excess 3 [0,5,6,7],
  .skip,
  .skip,
  .path [3,6,5,4],
  .path [3,7,5,4],
  .skip,
  .fork 6 [3] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,4,6],
  .skip,
  .excess 4 [1,2,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .fork 6 [3,7] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,4,6],
  .skip,
  .excess 4 [1,2,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .skip,
  .cycle 6 [3,0,2,1,4,5,8],
  .cycle 6 [3,0,2,1,4,5,9]],
  .cycle 6 [3,0,2,1,4,5,8],
  .cycle 6 [3,0,2,1,4,5,9]]]]]]],
  .fork 3 [0] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,5],
  .skip,
  .fork 3 [0,4] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,5],
  .skip,
  .skip,
  .path [3,5,2],
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .skip,
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .fork 5 [2,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .skip,
  .fork 6 [3] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .fork 6 [3,8] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [3,9] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .cycle 6 [9,5,8]]]]]]],
  .path [3,5,2],
  .fork 3 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .excess 2 [0,1,3,5],
  .skip,
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .skip,
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .fork 5 [2,8] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,4,5,6],
  .excess 4 [1,3,5,7],
  .skip,
  .path [3,6,5,2],
  .path [2,5,7,4],
  .skip,
  .fork 6 [3] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .fork 6 [3,8] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [3,9] [
  .excess 0 [2,3,6],
  .excess 1 [2,4,6],
  .excess 2 [0,1,5,6],
  .skip,
  .excess 4 [1,3,6,7],
  .excess 5 [2,6,8,9],
  .skip,
  .path [3,6,7,4],
  .cycle 6 [9,5,8]]]]]],
  .path [3,5,2],
  .skip,
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .excess 3 [0,4,6,7],
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .path [3,7,4],
  .fork 4 [1,8] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,1,4,5],
  .excess 3 [0,4,6,7],
  .skip,
  .path [2,5,4],
  .path [3,6,4],
  .path [3,7,4],
  .skip,
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [2,4,5],
  .skip,
  .excess 3 [0,5,6,7],
  .excess 4 [1,5,8,9],
  .skip,
  .path [3,6,5,2],
  .path [3,7,5,2],
  .path [2,5,8,4],
  .path [2,5,9,4]]]]]]],
  .fork 3 [0,1] [
  .skip,
  .skip,
  .fork 2 [0,3] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .skip,
  .path [3,2,4],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,5],
  .excess 3 [0,1,2,4],
  .skip,
  .path [2,5,4],
  .fork 4 [1,6] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,5],
  .excess 3 [0,1,2,4],
  .skip,
  .path [2,5,4],
  .skip,
  .fork 5 [2] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .skip,
  .excess 3 [0,1,2,5],
  .excess 4 [1,5,6,7],
  .skip,
  .path [2,5,6,4],
  .path [2,5,7,4],
  .fork 5 [2,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .skip,
  .excess 3 [0,1,2,5],
  .excess 4 [1,5,6,7],
  .skip,
  .path [2,5,6,4],
  .path [2,5,7,4],
  .skip,
  .fork 6 [4] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .excess 2 [0,3,5,6],
  .excess 3 [0,1,2,6],
  .skip,
  .excess 5 [2,6,8,9],
  .skip,
  .fork 6 [4,7] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .excess 2 [0,3,5,6],
  .excess 3 [0,1,2,6],
  .skip,
  .excess 5 [2,6,8,9],
  .skip,
  .skip,
  .cycle 6 [4,1,3,0,2,5,8],
  .cycle 6 [4,1,3,0,2,5,9]],
  .cycle 6 [4,1,3,0,2,5,8],
  .cycle 6 [4,1,3,0,2,5,9]]]]]]],
  .skip,
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .path [2,4,3],
  .skip,
  .skip,
  .fork 2 [0] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,4],
  .excess 4 [1,2,3,5],
  .path [2,5,4],
  .fork 2 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,4],
  .excess 4 [1,2,3,5],
  .path [2,5,4],
  .skip,
  .fork 5 [4] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,5,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .skip,
  .path [2,6,5,4],
  .path [2,7,5,4],
  .fork 5 [4,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,5,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .skip,
  .path [2,6,5,4],
  .path [2,7,5,4],
  .skip,
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,4,6],
  .excess 4 [1,3,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .fork 6 [2,7] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,4,6],
  .excess 4 [1,3,5,6],
  .excess 5 [4,6,8,9],
  .skip,
  .skip,
  .cycle 6 [2,0,3,1,4,5,8],
  .cycle 6 [2,0,3,1,4,5,9]],
  .cycle 6 [2,0,3,1,4,5,8],
  .cycle 6 [2,0,3,1,4,5,9]]]]]]],
  .fork 2 [0] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,5],
  .fork 2 [0,4] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,5],
  .skip,
  .path [2,5,3],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .fork 5 [3,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .skip,
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [2,9] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .cycle 6 [9,5,8]]]]]]],
  .path [2,5,3],
  .fork 2 [0,6] [
  .skip,
  .excess 1 [2,3,4],
  .skip,
  .excess 3 [0,1,2,5],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .fork 5 [3,8] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5,3],
  .path [3,5,7,4],
  .skip,
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .cycle 6 [8,5,9]],
  .fork 6 [2,9] [
  .excess 0 [2,3,6],
  .excess 1 [3,4,6],
  .skip,
  .excess 3 [0,1,5,6],
  .excess 4 [1,2,6,7],
  .excess 5 [3,6,8,9],
  .skip,
  .path [2,6,7,4],
  .cycle 6 [9,5,8]]]]]],
  .path [2,5,3],
  .skip,
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .path [2,7,4],
  .fork 4 [1,8] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,1,4,5],
  .skip,
  .path [3,5,4],
  .path [2,6,4],
  .path [2,7,4],
  .skip,
  .fork 5 [3] [
  .excess 0 [2,3,5],
  .excess 1 [3,4,5],
  .excess 2 [0,5,6,7],
  .skip,
  .excess 4 [1,5,8,9],
  .skip,
  .path [2,6,5,3],
  .path [2,7,5,3],
  .path [3,5,8,4],
  .path [3,5,9,4]]]]]]],
  .skip,
  .fork 2 [0] [
  .skip,
  .excess 1 [2,4,5],
  .skip,
  .fork 2 [0,3] [
  .skip,
  .excess 1 [2,4,5],
  .skip,
  .skip,
  .path [3,2,4],
  .path [3,2,5],
  .fork 3 [0,2] [
  .skip,
  .excess 1 [3,4,5],
  .skip,
  .skip,
  .path [2,3,4],
  .path [2,3,5],
  .cycle 3 [0,2,6],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,6],
  .excess 3 [0,2,4,7],
  .skip,
  .fork 4 [1,5] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,6],
  .excess 3 [0,2,4,7],
  .skip,
  .skip,
  .path [2,6,4],
  .path [3,7,4],
  .fork 5 [1,4] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,3,5,6],
  .excess 3 [0,2,5,7],
  .skip,
  .skip,
  .path [2,6,5],
  .path [3,7,5],
  .cycle 5 [1,4,8],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,2,6,7],
  .excess 4 [1,5,6,8],
  .excess 5 [1,4,6,9],
  .skip,
  .cycle 6 [2,3,7],
  .path [2,6,8,4],
  .path [2,6,9,5]]]],
  .path [2,6,4],
  .path [3,7,4],
  .fork 4 [1,8] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,6],
  .excess 3 [0,2,4,7],
  .skip,
  .fork 5 [1,4] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,3,5,6],
  .excess 3 [0,2,5,7],
  .skip,
  .skip,
  .path [2,6,5],
  .path [3,7,5],
  .cycle 5 [1,4,8],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,2,6,7],
  .excess 4 [1,5,6,8],
  .excess 5 [1,4,6,9],
  .skip,
  .cycle 6 [2,3,7],
  .path [2,6,8,4],
  .path [2,6,9,5]]],
  .path [2,6,4],
  .path [3,7,4],
  .skip,
  .fork 5 [1] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,3,5,6],
  .excess 3 [0,2,5,7],
  .excess 4 [1,5,8,9],
  .skip,
  .path [2,6,5],
  .path [3,7,5],
  .cycle 5 [1,4,8],
  .cycle 5 [1,4,9]]]]]],
  .fork 2 [0,4] [
  .skip,
  .excess 1 [2,4,5],
  .skip,
  .path [3,2,4],
  .skip,
  .cycle 2 [4,1,5],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .cycle 4 [2,0,3],
  .skip,
  .path [2,4,5],
  .path [2,6,4],
  .fork 3 [0] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,4,6],
  .skip,
  .excess 4 [1,2,3,7],
  .fork 3 [0,5] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,4,6],
  .skip,
  .excess 4 [1,2,3,7],
  .skip,
  .path [2,6,3,5],
  .path [3,7,4],
  .fork 5 [1,3] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5],
  .path [2,4,7,5],
  .path [3,8,5],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .path [2,6,9,5]],
  .path [2,6,9,5]]]],
  .path [3,6,2,4],
  .path [3,7,4],
  .fork 3 [0,8] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,4,6],
  .skip,
  .excess 4 [1,2,3,7],
  .fork 5 [1,3] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5],
  .path [2,4,7,5],
  .path [3,8,5],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .path [2,6,9,5]],
  .path [2,6,9,5]]],
  .path [3,6,2,4],
  .path [3,7,4],
  .skip,
  .fork 5 [1] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,4,5,6],
  .excess 3 [0,5,8,9],
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5],
  .path [2,4,7,5],
  .path [3,8,5],
  .path [3,9,5]]]]]],
  .fork 2 [0,5] [
  .skip,
  .excess 1 [2,4,5],
  .skip,
  .path [3,2,5],
  .cycle 2 [5,1,4],
  .skip,
  .fork 5 [1,2] [
  .excess 0 [2,3,5],
  .skip,
  .skip,
  .cycle 5 [2,0,3],
  .path [2,5,4],
  .skip,
  .path [2,6,5],
  .fork 3 [0] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,5,6],
  .skip,
  .fork 3 [0,4] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,5,6],
  .skip,
  .skip,
  .excess 5 [1,2,3,7],
  .path [2,6,3,4],
  .path [3,7,5],
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .skip,
  .excess 5 [1,2,4,7],
  .path [2,6,4],
  .path [2,5,7,4],
  .path [3,8,4],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .skip,
  .path [2,6,9,4]],
  .path [2,6,9,4]]]],
  .excess 5 [1,2,3,7],
  .path [3,6,2,5],
  .path [3,7,5],
  .fork 3 [0,8] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,5,6],
  .skip,
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .skip,
  .excess 5 [1,2,4,7],
  .path [2,6,4],
  .path [2,5,7,4],
  .path [3,8,4],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .skip,
  .path [2,6,9,4]],
  .path [2,6,9,4]]],
  .excess 5 [1,2,3,7],
  .path [3,6,2,5],
  .path [3,7,5],
  .skip,
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,5,6],
  .excess 3 [0,4,8,9],
  .skip,
  .excess 5 [1,2,4,7],
  .path [2,6,4],
  .path [2,5,7,4],
  .path [3,8,4],
  .path [3,9,4]]]]]],
  .fork 2 [0,6] [
  .skip,
  .excess 1 [2,4,5],
  .skip,
  .fork 3 [0,2] [
  .skip,
  .excess 1 [3,4,5],
  .skip,
  .skip,
  .path [2,3,4],
  .path [2,3,5],
  .cycle 3 [0,2,6],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,6],
  .excess 3 [0,2,4,7],
  .skip,
  .fork 4 [1,5] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,6],
  .excess 3 [0,2,4,7],
  .skip,
  .skip,
  .path [2,6,4],
  .path [3,7,4],
  .fork 5 [1,4] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,3,5,6],
  .excess 3 [0,2,5,7],
  .skip,
  .skip,
  .path [2,6,5],
  .path [3,7,5],
  .cycle 5 [1,4,8],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,2,6,7],
  .excess 4 [1,5,6,8],
  .excess 5 [1,4,6,9],
  .skip,
  .cycle 6 [2,3,7],
  .path [2,6,8,4],
  .path [2,6,9,5]]]],
  .path [2,6,4],
  .path [3,7,4],
  .fork 4 [1,8] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,3,4,6],
  .excess 3 [0,2,4,7],
  .skip,
  .fork 5 [1,4] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,3,5,6],
  .excess 3 [0,2,5,7],
  .skip,
  .skip,
  .path [2,6,5],
  .path [3,7,5],
  .cycle 5 [1,4,8],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,2,6,7],
  .excess 4 [1,5,6,8],
  .excess 5 [1,4,6,9],
  .skip,
  .cycle 6 [2,3,7],
  .path [2,6,8,4],
  .path [2,6,9,5]]],
  .path [2,6,4],
  .path [3,7,4],
  .skip,
  .fork 5 [1] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,3,5,6],
  .excess 3 [0,2,5,7],
  .excess 4 [1,5,8,9],
  .skip,
  .path [2,6,5],
  .path [3,7,5],
  .cycle 5 [1,4,8],
  .cycle 5 [1,4,9]]]]],
  .fork 4 [1,2] [
  .excess 0 [2,3,4],
  .skip,
  .skip,
  .cycle 4 [2,0,3],
  .skip,
  .path [2,4,5],
  .path [2,6,4],
  .fork 3 [0] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,4,6],
  .skip,
  .excess 4 [1,2,3,7],
  .fork 3 [0,5] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,4,6],
  .skip,
  .excess 4 [1,2,3,7],
  .skip,
  .path [2,6,3,5],
  .path [3,7,4],
  .fork 5 [1,3] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5],
  .path [2,4,7,5],
  .path [3,8,5],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .path [2,6,9,5]],
  .path [2,6,9,5]]]],
  .path [3,6,2,4],
  .path [3,7,4],
  .fork 3 [0,8] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,4,6],
  .skip,
  .excess 4 [1,2,3,7],
  .fork 5 [1,3] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5],
  .path [2,4,7,5],
  .path [3,8,5],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,5,6,8],
  .excess 4 [1,2,6,7],
  .excess 5 [1,3,6,9],
  .skip,
  .path [2,6,7,4],
  .skip,
  .path [2,6,9,5]],
  .path [2,6,9,5]]],
  .path [3,6,2,4],
  .path [3,7,4],
  .skip,
  .fork 5 [1] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,4,5,6],
  .excess 3 [0,5,8,9],
  .excess 4 [1,2,5,7],
  .skip,
  .path [2,6,5],
  .path [2,4,7,5],
  .path [3,8,5],
  .path [3,9,5]]]]],
  .fork 5 [1,2] [
  .excess 0 [2,3,5],
  .skip,
  .skip,
  .cycle 5 [2,0,3],
  .path [2,5,4],
  .skip,
  .path [2,6,5],
  .fork 3 [0] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,5,6],
  .skip,
  .fork 3 [0,4] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,5,6],
  .skip,
  .skip,
  .excess 5 [1,2,3,7],
  .path [2,6,3,4],
  .path [3,7,5],
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .skip,
  .excess 5 [1,2,4,7],
  .path [2,6,4],
  .path [2,5,7,4],
  .path [3,8,4],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .skip,
  .path [2,6,9,4]],
  .path [2,6,9,4]]]],
  .excess 5 [1,2,3,7],
  .path [3,6,2,5],
  .path [3,7,5],
  .fork 3 [0,8] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,5,6],
  .skip,
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,5,6],
  .skip,
  .skip,
  .excess 5 [1,2,4,7],
  .path [2,6,4],
  .path [2,5,7,4],
  .path [3,8,4],
  .fork 6 [2] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .fork 6 [2,8] [
  .excess 0 [2,3,6],
  .excess 1 [4,5,6],
  .skip,
  .excess 3 [0,4,6,8],
  .excess 4 [1,3,6,9],
  .excess 5 [1,2,6,7],
  .skip,
  .path [2,6,7,5],
  .skip,
  .path [2,6,9,4]],
  .path [2,6,9,4]]],
  .excess 5 [1,2,3,7],
  .path [3,6,2,5],
  .path [3,7,5],
  .skip,
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,5,6],
  .excess 3 [0,4,8,9],
  .skip,
  .excess 5 [1,2,4,7],
  .path [2,6,4],
  .path [2,5,7,4],
  .path [3,8,4],
  .path [3,9,4]]]]],
  .skip,
  .fork 3 [0] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,6,7],
  .skip,
  .fork 3 [0,4] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,6,7],
  .skip,
  .skip,
  .cycle 3 [4,1,5],
  .path [2,6,3,4],
  .path [2,7,3,4],
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .skip,
  .skip,
  .path [3,4,5],
  .path [2,6,4],
  .path [2,7,4],
  .path [3,8,4],
  .fork 5 [1] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,5,6,7],
  .excess 3 [0,4,5,8],
  .excess 4 [1,3,5,9],
  .skip,
  .path [2,6,5],
  .path [2,7,5],
  .path [3,8,5],
  .path [3,4,9,5]]]],
  .fork 3 [0,5] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,6,7],
  .skip,
  .cycle 3 [5,1,4],
  .skip,
  .path [2,6,3,5],
  .path [2,7,3,5],
  .fork 5 [1,3] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,5,6,7],
  .skip,
  .path [3,5,4],
  .skip,
  .path [2,6,5],
  .path [2,7,5],
  .path [3,8,5],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,4,5,8],
  .skip,
  .excess 5 [1,3,4,9],
  .path [2,6,4],
  .path [2,7,4],
  .path [3,8,4],
  .path [3,5,9,4]]]],
  .cycle 3 [0,2,6],
  .cycle 3 [0,2,7],
  .fork 3 [0,8] [
  .skip,
  .excess 1 [3,4,5],
  .excess 2 [0,3,6,7],
  .skip,
  .fork 4 [1,3] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .skip,
  .skip,
  .path [3,4,5],
  .path [2,6,4],
  .path [2,7,4],
  .path [3,8,4],
  .fork 5 [1] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,5,6,7],
  .excess 3 [0,4,5,8],
  .excess 4 [1,3,5,9],
  .skip,
  .path [2,6,5],
  .path [2,7,5],
  .path [3,8,5],
  .path [3,4,9,5]]],
  .fork 5 [1,3] [
  .excess 0 [2,3,5],
  .skip,
  .excess 2 [0,5,6,7],
  .skip,
  .path [3,5,4],
  .skip,
  .path [2,6,5],
  .path [2,7,5],
  .path [3,8,5],
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,4,5,8],
  .skip,
  .excess 5 [1,3,4,9],
  .path [2,6,4],
  .path [2,7,4],
  .path [3,8,4],
  .path [3,5,9,4]]],
  .cycle 3 [0,2,6],
  .cycle 3 [0,2,7],
  .skip,
  .fork 4 [1] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,4,8,9],
  .skip,
  .fork 4 [1,5] [
  .excess 0 [2,3,4],
  .skip,
  .excess 2 [0,4,6,7],
  .excess 3 [0,4,8,9],
  .skip,
  .skip,
  .path [2,6,4],
  .path [2,7,4],
  .path [3,8,4],
  .path [3,9,4]],
  .path [2,6,4],
  .path [2,7,4],
  .path [3,8,4],
  .path [3,9,4]]]]]]]]]]

set_option maxHeartbeats 6000000 in
theorem certified (b : Bounds G x y) : Win G x y := by
  apply start b casesTree
  decide +kernel

end SmallPaths

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  -- 有限グラフの検証には辺の条件とパス長の空白の仮定を使わない。
  intro V G _ _ x y small sep gap dx dy reg _ _
  exact SmallPaths.certified ⟨small,sep,gap,dx,dy,reg⟩
