import OMAReductions.R_bondy_small_cycle_double_cover_R2_H2_R1
import Mathlib
/-!
# Small cycle double covers: disconnected graphs on at most ten vertices

`OMA.solution` proves H1 of the imported reduction: a bridgeless, not connected
simple graph with an edge, on n vertices with 4 ≤ n ≤ 10 and no vertex of degree
one, has a cycle double cover by at most n - 1 cycles. Bondy's conjecture (1990)
states the bound n - 1 for all bridgeless simple graphs on n ≥ 3 vertices. It stays
open, and the connected ten-vertex case is not proved in full here.

Outline. A graph that is not connected splits into two smaller graphs, so it is
enough to bound every bridgeless graph on 1 to 9 vertices (`small_cover_le_nine`).
That is an induction on the number of vertices. Separations by at most two
vertices are treated first. Otherwise a vertex of smallest degree is considered,
and covers of smaller graphs are changed into a cover of the given graph. One part
of the degree three case uses a statement about chains of cycles (`Chains`). Several
cases of degree four or more use covers with extra properties (`Library`). Finite
parts of the proofs of both are Boolean checks, some of them on tables of numerals,
evaluated by the kernel with `decide +kernel`.

The argument, the tables and the Lean text were written by an AI model
(GPT-6.3 Astra). No priority or novelty is claimed for these small orders.
-/
namespace Bondy
open SimpleGraph OMA.S_bondy_small_cycle_double_cover
open scoped Classical
noncomputable section
abbrev Words (V : Type) := List (List V)
variable {V W : Type}
def links (p : List V) : List (Sym2 V) :=
  p.zipWith (fun x y => s(x,y)) p.tail
def wrap (p : List V) : List (Sym2 V) := links (p ++ p.take 1)
def Valid (G : SimpleGraph V) (p : List V) : Prop :=
  3 ≤ p.length ∧ p.Nodup ∧ ∀ e ∈ wrap p, e ∈ G.edgeSet
def Uses (w : List V) (e : Sym2 V) : Prop := e ∈ wrap w
def Bridgeless (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ¬ G.IsBridge e
def force (G : SimpleGraph V) (E : Set (Sym2 V)) := G ⊔ fromEdgeSet E
def Apart (e f : Sym2 V) : Prop := ∀ x ∈ e, x ∉ f
def Inside (S : Finset V) (e : Sym2 V) : Prop := ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S
def Missing (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) : Prop :=
  Inside S e ∧ e ∉ G.edgeSet
def HasPair (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ e f, Missing G S e ∧ Missing G S f ∧ Apart e f
def Pendant (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a ∈ S, (∃ b ∈ S, G.Adj a b) ∧ ∀ e, Missing G S e → a ∈ e
def CliqueIso (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∀ e, Inside S e → (e ∉ G.edgeSet ↔ a ∈ e)
def MinusTriangle (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ T : Finset V, T ⊆ S ∧ T.card = 3 ∧ ∀ e, Missing G S e ↔ Inside T e
def Special (G : SimpleGraph V) (S : Finset V) : Prop :=
  CliqueIso G S ∨ MinusTriangle G S
def KConn [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ T : Finset V, T.card < k → (G.induce (↑T : Set V)ᶜ).Connected
abbrev Away (v : V) := {x : V // x ≠ v}
def dropV (G : SimpleGraph V) (v : V) : SimpleGraph (Away v) :=
  G.comap Subtype.val
variable [DecidableEq V]
def total (C : Words V) (e : Sym2 V) := (C.flatMap wrap).count e
def Cover (G : SimpleGraph V) (C : Words V) : Prop :=
  (∀ w ∈ C, Valid G w) ∧ ∀ e ∈ G.edgeSet, total C e = 2
def Budget (G : SimpleGraph V) (b : ℕ) := ∃ C, Cover G C ∧ C.length ≤ b
def both (C : Words V) (e f : Sym2 V) :=
  (C.filter fun w => decide (Uses w e ∧ Uses w f)).length
def Hits (C : Words V) (e f : Sym2 V) (z : V) : Prop :=
  ∃ w ∈ C, z ∈ w ∧ (Uses w e ∨ Uses w f)
def FanPath (C : Words V) (S : Finset V) (p : List V)
    (col : Fin (links p).length → Fin C.length) : Prop :=
  p.Nodup ∧ S ⊆ p.toFinset ∧ (∃ a ∈ S, p.head? = some a) ∧
  (∃ b ∈ S, p.getLast? = some b) ∧
  (∀ i, Uses (C.get (col i)) ((links p).get i)) ∧
  ∀ i j, i.val < j.val → (col i = col j ↔
    ∀ k : Fin p.length, i.val < k.val → k.val ≤ j.val → p.get k ∉ S)
def Fan (C : Words V) (S : Finset V) : Prop := ∃ p col, FanPath C S p col
variable [Fintype V]
def nbr (G : SimpleGraph V) (v : V) : Finset (Away v) :=
  Finset.univ.filter (fun x => G.Adj v x.val)
def Small (G : SimpleGraph V) := Budget G (Fintype.card V - 1)
def AtMost (n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (H : SimpleGraph X),
    1 ≤ Fintype.card X → Fintype.card X ≤ n → Bridgeless H → Small H
def Minimum (G : SimpleGraph V) (v : V) : Prop := ∀ x, G.degree v ≤ G.degree x
def Eligible (H : SimpleGraph V) (S : Finset V) : Prop :=
  5 ≤ S.card ∧ (∀ x ∈ S, S.card - 1 ≤ H.degree x) ∧
  (∀ x ∉ S, S.card ≤ H.degree x) ∧ (S.card = 5 → Special H S)
def PairOK (H : SimpleGraph V) (e f : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧ f ∈ H.edgeSet ∧ Apart e f
def Fifth (H : SimpleGraph V) (e f : Sym2 V) (z : V) : Prop :=
  z ∉ e ∧ z ∉ f ∧ ∀ x, x ≠ z → 5 ≤ H.degree x
structure Library (H : SimpleGraph V) : Prop where
  pair : ∀ e f, PairOK H e f →
    ∃ C, Cover H C ∧ C.length + both C e f ≤ Fintype.card V
  fifth : ∀ e f z, PairOK H e f → Fifth H e f z →
    ∃ C, Cover H C ∧ C.length + both C e f ≤ Fintype.card V - 1 ∧ Hits C e f z
  fan : ∀ S, Eligible H S →
    ∃ C, Cover H C ∧ C.length ≤ Fintype.card V - 1 ∧ Fan C S
def LibraryAt (n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (H : SimpleGraph X),
    Fintype.card X = n → 5 ≤ n → (∀ x, 4 ≤ H.degree x) → Library H
end
end Bondy
namespace Bondy
open SimpleGraph OMA.S_bondy_small_cycle_double_cover
open scoped Classical
noncomputable section
section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
def side (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  G.comap Subtype.val
structure Separation (G : SimpleGraph V) (L R : Finset V) : Prop where
  all : L ∪ R = Finset.univ
  left : (L \ R).Nonempty
  right : (R \ L).Nonempty
  cross : ∀ a ∈ L \ R, ∀ b ∈ R \ L, ¬ G.Adj a b
def boundary (S : Finset V) (x y : V) : Set (Sym2 S) :=
  {e | e.map Subtype.val = s(x,y)}
def capped (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  force (side G S) (boundary S x y)
def Arc (p w : List V) : Prop :=
  ∃ q : List V, ∃ k, p ++ q = w.rotate k ∨ p ++ q = w.reverse.rotate k
def Independent (G : SimpleGraph V) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
def Selected (T C : Words V) : Prop := ∃ R, C.Perm (T ++ R)
def Meets (p q : List V) := ∃ a ∈ p, a ∈ q
def Joint (C : Words V) (u z : V) := ∃ w ∈ C, u ∈ w ∧ z ∈ w
def Linear (T : Words V) (u z : V) : Prop :=
  u ≠ z ∧ 2 ≤ T.length ∧ (∀ p ∈ T, p.Nodup ∧ 2 ≤ p.length) ∧
  (∀ i : Fin T.length, (u ∈ T.get i ↔ i.val = 0) ∧
    (z ∈ T.get i ↔ i.val + 1 = T.length)) ∧
  ∀ i j : Fin T.length, i.val < j.val → (Meets (T.get i) (T.get j) ↔ i.val + 1 = j.val)
def compress (T : Words V) (u z : V) : Words V :=
  T.map fun p => p.filter fun a => decide (a = u ∨ a = z ∨ 2 ≤ T.flatten.count a)
def Shortest (C T : Words V) (u z : V) : Prop :=
  Selected T C ∧ Linear T u z ∧
    ∀ Q, Selected Q C → Linear Q u z → T.length ≤ Q.length
def PathEnds (p : List V) (u z : V) :=
  p.head? = some u ∧ p.getLast? = some z ∧ 3 ≤ p.length ∧ p.Nodup
def PartitionOK (T : Words V) (u z : V) (p q : List V) (R : Words V) : Prop :=
  PathEnds p u z ∧ PathEnds q u z ∧ (∀ w ∈ R, 3 ≤ w.length ∧ w.Nodup) ∧
  R.length + 1 ≤ T.length ∧
  (T.flatMap wrap).Perm (links p ++ links q ++ R.flatMap wrap)
def Splits (T : Words V) (u z : V) : Prop := ∃ p q R, PartitionOK T u z p q R
def SameRing (p q : List ℕ) : Prop := ∃ i, q = p.rotate i ∨ q = p.reverse.rotate i
def Named (T : Words V) (u z : V) (U : Words ℕ) : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ (∀ a, f a < 10) ∧
    ((f u = 8 ∧ f z = 9 ∧ List.Forall₂ (fun a b => SameRing (a.map f) b) T U) ∨
     (f u = 9 ∧ f z = 8 ∧ List.Forall₂ (fun a b => SameRing (a.map f) b) T.reverse U))
def zeros : Words ℕ :=
  [[1,0,3,2,5,4], [1,0,3,2,6,5,4], [1,0,4,3,2,6,5],
   [1,0,3,2,5,4,7,6], [1,0,3,2,6,7,5,4], [1,0,3,2,7,5,6,4],
   [1,0,3,2,7,6,5,4], [1,0,4,3,2,7,6,5], [1,0,4,5,3,2,7,6],
   [1,0,5,3,4,2,7,6], [1,0,5,4,3,2,7,6], [1,0,6,7,4,5,2,3],
   [2,1,0,4,3,7,6,5], [2,3,7,6,1,0,4,5]]
def duoForm (p : List ℕ) : Words ℕ := [8 :: List.range p.length, 9 :: p]
def triple : Words ℕ := [[8,0,1,2,3],[0,1,4,5,3,2,6,7],[9,4,5,7,6]]
def ZeroForm (U : Words ℕ) : Prop := U = triple ∨ ∃ p ∈ zeros, U = duoForm p
def Exceptional (T : Words V) (u z : V) : Prop :=
  ∃ U, ZeroForm U ∧ Named T u z U
def BadPair (p q : List V) (u z : V) : Prop :=
  Exceptional (compress [p,q] u z) u z
def orbit (p : List ℕ) : Words ℕ :=
  [p, (List.range p.length).map (fun i => p.idxOf i)].flatMap fun q =>
    let r := q.map (fun i => p.length - 1 - i)
    [q, q.reverse, r, r.reverse]
def middleOK (a k j : ℕ) (p : List ℕ) : Prop :=
  p.Perm (List.range' a (k+j)) ∧ p.head? = some a ∧
  p.filter (fun i => decide (a+k ≤ i)) = List.range' (a+k) j ∧
  min (p[1]?.getD 10) (a+k) ≤ min (p.getLast?.getD 10) (a+k)
def tailOK (a k : ℕ) : List ℕ → Words ℕ → Prop
  | [], ws => ∃ p : List ℕ, ws = [9 :: p] ∧ p.Perm (List.range' a k) ∧
      p.head?.getD 10 ≤ p.getLast?.getD 10
  | j :: js, ws => ∃ p rest, ws = p :: rest ∧ middleOK a k j p ∧ tailOK (a+k) j js rest
def Normal (b : ℕ) (U : Words ℕ) : Prop :=
  ∃ k ks rest, U = (8 :: List.range k) :: rest ∧
    (∀ i ∈ k :: ks, 0 < i) ∧ k + ks.sum ≤ b ∧ (k :: ks) ≤ (k :: ks).reverse ∧
    tailOK 0 k ks rest ∧ (ks = [] → ∃ p, U = duoForm p ∧ ∀ q ∈ orbit p, p ≤ q)
def ChainLaw (b : ℕ) (two : Bool) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (T : Words X) (a c : X),
    Fintype.card X ≤ b+2 → Linear T a c → compress T a c = T →
    decide (T.length = 2) = two → Splits T a c ∨ Exceptional T a c
def Chains (b : ℕ) : Prop := ChainLaw b true ∧ ChainLaw b false
def linkCheck (U : Words ℕ) (p q : List ℕ) (R : Words ℕ) : Bool :=
  let lhs := U.flatMap wrap
  let rhs := links p ++ links q ++ R.flatMap wrap
  let ok := fun w : List ℕ => decide (3 ≤ w.length ∧ w.Nodup) && w.all (· < 10)
  (p :: q :: R).all ok && [p,q].all (fun t => t.head? == some 8 && t.getLast? == some 9) &&
    decide (R.length + 1 ≤ U.length) && (lhs ++ rhs).all (fun e => lhs.count e == rhs.count e)
def CheckedChains (b : ℕ) (two : Bool) : Prop :=
  ∀ U, Normal b U → decide (U.length = 2) = two →
    ZeroForm U ∨ ∃ p q R, linkCheck U p q R = true
def Partner (d : List ℕ) (t : ℕ) (p : List ℕ) : Prop :=
  p.Nodup ∧ p.head? = some t ∧ (∀ i ∈ p, i < 10) ∧ t ∉ d ∧ d.head? ≠ none ∧
  (∀ i ∈ d.head?.toList, i ∉ p) ∧
  ∃ z ∈ zeros, ∃ r ∈ orbit z, ∃ s : List ℕ, s.Sublist d.tail ∧ s.length = r.length ∧
    p.tail.filter (fun i => d.contains i) = r.map (fun i => s[i]?.getD 10)
def terminalNbr (w : List ℕ) : Finset ℕ :=
  {w[1]?.getD 10, w.getLast?.getD 10}
def AtMostTwice (T : Words ℕ) : Prop := ∀ e, total T e ≤ 2
def Retained (d p q : List ℕ) : Prop :=
  (∃ l : ℕ, 6 ≤ l ∧ l ≤ 8 ∧ d = 8 :: List.range l) ∧
  Partner d 9 p ∧ Partner d 9 q ∧ terminalNbr p = terminalNbr q ∧ AtMostTwice [d,p,q]
structure OpenSpoke (G : SimpleGraph V) (u z : V) : Prop where
  ne : u ≠ z
  pos : 0 < G.degree z
  missing : ¬ G.Adj u z
  ends : ∃ x y, x ≠ y ∧ G.neighborFinset u = {x,y} ∧ ¬ G.Adj x y ∧ ¬ G.Adj z x ∧ ¬ G.Adj z y
def Ends (e f : Sym2 V) (a : V) : Prop := a ∈ e ∨ a ∈ f
def TwoMissing (G : SimpleGraph V) (v : V) (e f : Sym2 (Away v)) :=
  Missing (dropV G v) (nbr G v) e ∧ Missing (dropV G v) (nbr G v) f ∧ Apart e f
def paired (G : SimpleGraph V) (v : V) (e f : Sym2 (Away v)) :=
  force (dropV G v) {e,f}
structure FourRest (G : SimpleGraph V) (v : V) (a b c d : Away v) : Prop where
  distinct : [a,b,c,d].Nodup
  neighbors : nbr G v = {a,b,c,d}
  missing : ¬ (dropV G v).Adj a b
  ac : (dropV G v).Adj a c
  cd : (dropV G v).Adj c d
  last : (dropV G v).Adj a d ∨ (dropV G v).Adj b c
abbrev Graph (j : ℕ) := SimpleGraph (Fin j)
abbrev Reps (j : ℕ) := List (Graph j)
def graphSize (H : SimpleGraph V) := H.edgeFinset.card
def LevelOK (H : Graph j) := ∀ x, j - 5 ≤ H.degree x
def Represents (Q : Reps j) (B : Graph j) := ∃ A ∈ Q, Nonempty (A ≃g B)
def Exhausts (Q : Reps j) := ∀ B, LevelOK B → Represents Q B
def score (B : Graph j) (i : Fin j) :=
  ∑ a ∈ B.neighborFinset i, 16 ^ B.degree a
def parent (B : Graph (j+1)) := B.comap (Fin.castSucc : Fin j → Fin (j+1))
def newNbr (B : Graph (j+1)) :=
  Finset.univ.filter fun i : Fin j => B.Adj (Fin.last j) i.castSucc
def nmask (B : Graph (j+1)) := ∑ i ∈ newNbr B, 2 ^ i.val
def Candidate (P : Reps j) (B : Graph (j+1)) :=
  parent B ∈ P ∧
  let d := B.degree (Fin.last j)
  j + 1 - 5 ≤ d ∧ (∀ i, d ≤ (parent B).degree i + 1) ∧
    ∀ i, (parent B).degree i < d → i ∈ newNbr B
def TwinReject (B : Graph (j+1)) :=
  ∃ i ∈ newNbr B, ∃ a : Fin j, a < i ∧ a ∉ newNbr B ∧
    ∀ b, b ≠ a → b ≠ i → ((parent B).Adj a b ↔ (parent B).Adj i b)
def ScoreReject (B : Graph (j+1)) :=
  ∃ i : Fin j, B.degree i.castSucc = B.degree (Fin.last j) ∧
    score B i.castSucc < score B (Fin.last j)
def ClosedLevel (P : Reps j) (Q : Reps (j+1)) (part : ℕ → Prop) :=
  ∀ B, Candidate P B → part (graphSize B) →
    B ∈ Q ∨ TwinReject B ∨ ScoreReject B ∨ Represents Q B
def Tower : (k : ℕ) → Reps k → Prop
  | 0, _ => False
  | 1, Q => Q = [⊥]
  | k+2, Q => ∃ P, Tower (k+1) P ∧ ClosedLevel P Q (fun _ => True)
def edgePos (e : Sym2 (Fin j)) : ℕ :=
  Sym2.lift ⟨fun x y : Fin j =>
    max x.val y.val * (max x.val y.val - 1) / 2 + min x.val y.val,
    by intro x y; dsimp only; rw [max_comm, min_comm]⟩ e
def mask (E : List (Sym2 (Fin j))) :=
  E.foldl (fun a e => a ||| (1 <<< edgePos e)) (0 : ℕ)
def gmask (H : Graph j) := mask H.edgeFinset.toList
def cycleMask (p : List (Fin j)) := mask (wrap p)
def addMask (s : ℕ × ℕ) (c : ℕ) := (s.1 ||| c, s.2 ||| (s.1 &&& c))
def seen (P : Words (Fin j)) := (P.map cycleMask).foldl addMask (0,0)
def MaskCover (H : Graph j) (P : Words (Fin j)) :=
  (∀ p ∈ P, p.Nodup ∧ 3 ≤ p.length) ∧
  (∀ A p B, P = A ++ p :: B → (seen A).2 &&& cycleMask p = 0) ∧
  seen P = (gmask H, gmask H)
def shared (C : Words V) (e f : Sym2 V) : Finset (Fin C.length) :=
  Finset.univ.filter (fun i => Uses (C.get i) e ∧ Uses (C.get i) f)
def FastPass (H : SimpleGraph V) (C : Words V) (e f : Sym2 V) : Prop :=
  let h := Fintype.card V
  (C.length = h - 1 → (shared C e f).card < 2) ∧
  ∀ z, Fifth H e f z →
    (if C.length = h - 1 then (shared C e f).card = 0 else (shared C e f).card < 2) ∧
    (H.degree z = 4 → Hits C e f z)
def Pending (H : SimpleGraph V) (tables : List (Words V)) (e : Sym2 V) :=
  H.edgeFinset.filter fun f => Apart e f ∧ ∀ C ∈ tables, ¬ FastPass H C e f
def ListedFan (H : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ a ∉ S, S.card ≤ H.degree a) ∧
  ((6 ≤ S.card ∧ ∀ a, S.card - 1 ≤ H.degree a) ∨ (S.card = 5 ∧
    ((∃ a ∈ S, H.degree a = 4 ∧ S = Finset.univ \ H.neighborFinset a ∧
      ∀ x ∈ S.erase a, ∀ y ∈ S.erase a, x ≠ y → H.Adj x y) ∨
     (∃ T : Finset V, T.card = 3 ∧ Independent H T ∧
       ∃ a b, H.Adj a b ∧ S = insert a (insert b T) ∧ ∀ x ∈ T, H.Adj a x ∧ H.Adj b x))))
def LabelsOK (P : Words (Fin j)) (S : Finset (Fin j)) (p : List (Fin j))
    (col : Fin (links p).length → Fin P.length) : Prop :=
  p.Nodup ∧ S ⊆ p.toFinset ∧ (∃ a ∈ S, p.head? = some a) ∧ (∃ b ∈ S, p.getLast? = some b) ∧
  (∀ i, (cycleMask (P.get (col i))).testBit (edgePos ((links p).get i)) = true) ∧
  ∀ i k, i.val < k.val → (col i = col k ↔
    ∀ t : Fin p.length, i.val < t.val → t.val ≤ k.val → p.get t ∉ S)
def GraphCert (H : Graph j) : Prop :=
  ∃ tables : List (Words (Fin j)),
    (∀ P ∈ tables, MaskCover H P ∧ (P.length = j-2 ∨ P.length = j-1)) ∧
    (∀ e ∈ H.edgeSet, Pending H tables e = ∅) ∧
    ∀ S, ListedFan H S → ∃ P ∈ tables, ∃ p col, LabelsOK P S p col
def LevelCert (j : ℕ) (part : ℕ → Prop) : Prop :=
  ∃ P Q, Tower j P ∧ ClosedLevel P Q part ∧
    ∀ B ∈ Q, (∀ x, 4 ≤ B.degree x) → GraphCert B
def ClassLibrary (n : ℕ) (part : ℕ → Prop) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (H : SimpleGraph X),
    Fintype.card X = n → 5 ≤ n → (∀ x, 4 ≤ H.degree x) → part (graphSize H) → Library H
end
section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
section
theorem a_links (x y : V) (t : List V) :
    links (x :: y :: t) = s(x,y) :: links (y :: t) := rfl
theorem a_walk (t : List V) (a b : V)
    (h : ∀ e ∈ links (a :: (t ++ [b])), e ∈ G.edgeSet) :
    ∃ w : G.Walk a b, w.support = a :: (t ++ [b]) := by
  induction t generalizing a with
  | nil => exact ⟨.cons (show G.Adj a b from h _ (.head _)) .nil, rfl⟩
  | cons c t ih =>
    obtain ⟨w,hw⟩ := ih c (fun e he => h e (.tail _ he))
    exact ⟨.cons (show G.Adj a c from h _ (.head _)) w, by simp [hw]⟩
section Site
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {w : List V}
theorem walk_edges_eq_wrap {G : SimpleGraph V} {a : V} {t : List V}
    (h : Valid G (a :: t)) :
    ∃ w : G.Walk a a, w.support = a :: (t ++ [a]) ∧ w.edges = wrap (a :: t) := by
  obtain ⟨w,hw⟩ := a_walk t a a (G := G) h.2.2
  exact ⟨w,hw,by rw [Walk.edges_eq_zipWith_support, hw]; rfl⟩
theorem cycleWord_to_isCycle {G : SimpleGraph V} {p : List V} (h : Valid G p) :
    ∃ (a : V) (w : G.Walk a a), p.head? = some a ∧ w.IsCycle ∧ w.edges = wrap p := by
  cases p with
  | nil => exact False.elim (by simpa using h.1)
  | cons a t =>
    obtain ⟨w,hw,he⟩ := walk_edges_eq_wrap h
    refine ⟨a,w,rfl,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,he⟩
    · have hn : ¬ w.Nil := by
        have hh := w.length_support
        rw [hw] at hh
        rw [← Walk.length_eq_zero_iff]
        simp at hh
        omega
      rw [Walk.isPath_def,w.support_tail_of_not_nil hn,hw,List.tail_cons,
        List.nodup_append_comm]
      exact h.2.1
    · have hl := w.length_support
      rw [hw] at hl
      have h' := h.1
      simp at hl h'
      omega
theorem sum_counts (C : Words V) (e : Sym2 V) :
    (∑ i : Fin C.length, (wrap (C.get i)).count e) = total C e := by
  induction C with
  | nil => simp [total]
  | cons p C ih =>
    change (∑ i : Fin (C.length+1), (wrap ((p :: C).get i)).count e) = _
    rw [Fin.sum_univ_succ]
    simpa [total,List.count_append] using congrArg ((wrap p).count e + ·) ih
theorem cover_to_HasCycleDoubleCoverOf {G : SimpleGraph V} {C : Words V}
    (h : Cover G C) : HasCycleDoubleCoverOf G C.length := by
  have hh (i : Fin C.length) := cycleWord_to_isCycle (h.1 _ (C.get_mem i))
  choose v c hv hc he using hh
  refine ⟨v,c,hc,fun e hE => ?_⟩
  simp_rw [he]
  exact (sum_counts C e).trans (h.2 e hE)
end Site
theorem a_wrap_nd (h : Valid G w) : (wrap w).Nodup := by
  obtain ⟨a,p,_,hp,he⟩ := cycleWord_to_isCycle h
  rw [← he]
  exact hp.isTrail.edges_nodup
theorem not_bridge_iff_detour (h : G.Adj x y) :
    ¬ G.IsBridge s(x,y) ↔ (G.deleteEdges {s(x,y)}).Reachable x y := by
  clear h
  rw [isBridge_iff,not_not]
theorem detour_to_word (h : G.Adj x y) (p : (G.deleteEdges {s(x,y)}).Reachable x y) :
    ∃ w, Valid G w ∧ Uses w s(x,y) := by
  obtain ⟨a,q,hq,he⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨h,p⟩
  have hn := hq.nodup_dropLast_support
  have hl := hq.three_le_length
  have le := q.length_support
  have hw : q.support.dropLast ++ [a] = q.support := by
    simpa only [q.getLast_support] using List.dropLast_append_getLast (l := q.support) (by simp)
  have pos : 3 ≤ q.support.dropLast.length := by rw [List.length_dropLast]; omega
  have ht : q.support.dropLast.take 1 = [a] := by
    generalize hh : q.support.dropLast = l at pos hw ⊢
    cases l with
    | nil => simp at pos
    | cons b l =>
      rw [← q.cons_tail_support,List.cons_append,List.cons.injEq] at hw
      rw [hw.1]; rfl
  have eq : wrap q.support.dropLast = q.edges := by
    unfold wrap
    rw [ht,hw,Walk.edges_eq_zipWith_support]
    rfl
  refine ⟨_,⟨pos,hn,?_⟩,show s(x,y) ∈ wrap q.support.dropLast from eq.symm ▸ he⟩
  rw [eq]
  exact fun _ hm => q.edges_subset_edgeSet hm
theorem word_not_bridge (hw : Valid G w) (he : Uses w s(x,y)) :
    ¬ G.IsBridge s(x,y) := by
  obtain ⟨a,p,_,hp,he'⟩ := cycleWord_to_isCycle hw
  exact fun hb => hb.notMem_edges_of_isCycle hp (he'.symm ▸ he)
end
theorem a_split (a : V) (p : List V) (b : V) (q : List V) :
    links (a :: (p ++ b :: q)) = links (a :: (p ++ [b])) ++ links (b :: q) := by
  induction p generalizing a with
  | nil => rfl
  | cons c p ih =>
    simp only [List.cons_append, a_links, List.cons_append, ih]
theorem a_ring (a : V) (p : List V) (b : V) (q : List V) :
    wrap (a :: p ++ b :: q) =
      links (a :: (p ++ [b])) ++ links (b :: (q ++ [a])) := by
  change links (a :: ((p ++ b :: q) ++ [a])) = _
  rw [List.append_assoc,List.cons_append,a_split]
theorem a_rev (x y : V) (p : List V) :
    links (x :: (p.reverse ++ [y])) = (links (y :: (p ++ [x]))).reverse := by
  induction p generalizing y with
  | nil => exact congrArg (fun e => [e]) (Sym2.eq_swap (a := x) (b := y))
  | cons c p ih =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      a_links, a_split x p.reverse c [y], ih c]
    rw [Sym2.eq_swap (a := c) (b := y)]
    rfl
theorem a_turn (a b : V) (p : List V) :
    (wrap (b :: (p ++ [a]))).Perm (wrap (a :: b :: p)) := by
  have h := a_ring b p a []
  rw [List.cons_append] at h
  rw [h,show wrap (a :: b :: p) = s(a,b) :: links (b :: (p ++ [a])) from rfl]
  rw [show links (a :: ([] ++ [b])) = [s(a,b)] from rfl]
  exact List.perm_append_singleton _ _
def AFront (w : List V) (e : Sym2 V) :=
  ∃ a b t, s(a,b) = e ∧ (a :: b :: t).Perm w ∧ (wrap (a :: b :: t)).Perm (wrap w)
theorem a_next {a b : V} {p : List V} {e : Sym2 V}
    (h : AFront (b :: (p ++ [a])) e) : AFront (a :: b :: p) e := by
  obtain ⟨u,v,t,hu,hp,he⟩ := h
  refine ⟨u,v,t,hu,hp.trans ?_,he.trans (a_turn ..)⟩
  exact List.perm_append_singleton a (b :: p)
theorem a_front_aux {a b : V} (t q : List V) {e : Sym2 V}
    (h : e ∈ links (a :: (t ++ [b]))) : AFront (a :: (t ++ b :: q)) e := by
  induction t generalizing a q with
  | nil =>
    have he : e = s(a,b) := List.mem_singleton.mp h
    exact ⟨a,b,q,he.symm,.refl _,.refl _⟩
  | cons c t ih =>
    rw [List.cons_append,a_links,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a,c,_,rfl,.refl _,.refl _⟩
    rw [List.cons_append]
    apply a_next
    rw [List.append_assoc,List.cons_append]
    exact ih _ h
theorem a_front {e : Sym2 V} (hl : 3 ≤ w.length) (h : Uses w e) : AFront w e := by
  match w with
  | [] => exact False.elim (List.not_mem_nil h)
  | [a] =>
    simp at hl
  | a :: b :: t =>
    change e ∈ s(a,b) :: links (b :: (t ++ [a])) at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a,b,t,rfl,.refl _,.refl _⟩
    exact a_next (a_front_aux t [] h)
theorem a_open (hl : 3 ≤ w.length) (h : Uses w s(x,y)) :
    ∃ p : List V, p ≠ [] ∧ (x :: y :: p).Perm w ∧
      (s(x,y) :: links (x :: (p ++ [y]))).Perm (wrap w) := by
  obtain ⟨a,b,t,he,hp,hu⟩ := a_front hl h
  have ht : t ≠ [] := by
    rw [← hp.length_eq] at hl
    intro he
    simp [he] at hl
  change (s(a,b) :: links (b :: (t ++ [a]))).Perm _ at hu
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨t.reverse,by simpa, (List.reverse_perm t).cons b |>.cons a |>.trans hp,?_⟩
    rw [a_rev]
    exact ((List.reverse_perm _).cons _).trans hu
  · rw [Sym2.eq_swap] at hu
    exact ⟨t, ht,(List.Perm.swap _ _ _).trans hp,hu⟩
def AShape (w : List V) := 3 ≤ w.length ∧ w.Nodup
def AOn (S : Finset V) (w : List V) := AShape w ∧ (wrap w).Nodup ∧ ∀ v ∈ w, v ∈ S
theorem a_join {p q : List V} (hp : AOn L p) (hq : AOn R q)
    (ht : L ∩ R = {x,y}) (he : Uses p s(x,y)) (hf : Uses q s(x,y)) :
    ∃ w, AShape w ∧ ∀ e : Sym2 V,
      (wrap w).count e + (if e = s(x,y) then 2 else 0) =
        (wrap p).count e + (wrap q).count e := by
  obtain ⟨r,hr,hpr,hwr⟩ := a_open hp.1.1 he
  rw [Sym2.eq_swap] at hf
  obtain ⟨t,ht',hqt,hwt⟩ := a_open hq.1.1 hf
  rw [Sym2.eq_swap (a := y) (b := x)] at hwt
  have dr := hpr.nodup_iff.mpr hp.1.2
  have dt := hqt.nodup_iff.mpr hq.1.2
  simp only [List.nodup_cons,List.mem_cons,not_or] at dr dt
  refine ⟨x :: r ++ y :: t,⟨?_,?_⟩,?_⟩
  · have hl := List.length_pos_iff.mpr hr
    simp only [List.length_append,List.length_cons]
    omega
  · rw [List.nodup_append']
    refine ⟨List.nodup_cons.mpr ⟨dr.1.2,dr.2.2⟩,
      List.nodup_cons.mpr ⟨dt.1.2,dt.2.2⟩,?_⟩
    intro v hm1 hm2
    rcases List.mem_cons.mp hm1 with rfl | hv
    · exact (List.mem_cons.mp hm2).elim dr.1.1 dt.2.1
    rcases List.mem_cons.mp hm2 with rfl | hv'
    · exact dr.2.1 hv
    have hm : v ∈ L ∩ R := Finset.mem_inter.mpr
      ⟨hp.2.2 _ (hpr.mem_iff.mp (.tail _ (.tail _ hv))),
       hq.2.2 _ (hqt.mem_iff.mp (.tail _ (.tail _ hv')))⟩
    rw [ht, Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact dr.1.2 hv
    · exact dr.2.1 hv
  · intro e
    rw [a_ring, List.count_append, ← hwr.count_eq e, ← hwt.count_eq e]
    by_cases h : e = s(x,y)
    · subst e
      simp only [List.count_cons_self,if_true]
      omega
    · simp [h,Ne.symm h]
theorem a_total_cons (p : List V) (C : Words V) (e : Sym2 V) :
    total (p :: C) e = (wrap p).count e + total C e := by
  simp only [total,List.flatMap_cons,List.count_append]
theorem a_total_append (C D : Words V) (e : Sym2 V) :
    total (C ++ D) e = total C e + total D e := by
  simp only [total,List.flatMap_append,List.count_append]
theorem a_pick {e : Sym2 V} (hp : ∀ p ∈ C, AOn S p) (h : 0 < total C e) :
    ∃ p T, AOn S p ∧ Uses p e ∧ (∀ q ∈ T, AOn S q) ∧
      C.length = T.length + 1 ∧ ∀ f, total C f = (wrap p).count f + total T f := by
  obtain ⟨p,hm,he⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h)
  have hh := List.perm_cons_erase hm
  refine ⟨p,_,hp _ hm,he,fun q hq => hp _ (List.mem_of_mem_erase hq),hh.length_eq,?_⟩
  intro f
  rw [← a_total_cons]
  exact (hh.flatMap_right wrap).count_eq f
theorem a_repeat (ht : L ∩ R = {x,y}) (hp : ∀ p ∈ C, AOn L p)
    (hq : ∀ q ∈ D, AOn R q)
    (k : ℕ) (hc : k ≤ total C s(x,y)) (hd : k ≤ total D s(x,y)) :
    ∃ T, (∀ w ∈ T, AShape w) ∧ T.length + k = C.length + D.length ∧
      ∀ e, total T e + (if e = s(x,y) then 2*k else 0) = total C e + total D e := by
  induction k generalizing C D with
  | zero =>
    refine ⟨C ++ D, ?_, by simp, fun e => by simp [a_total_append]⟩
    intro w hw
    exact (List.mem_append.mp hw).elim (fun h => (hp _ h).1) (fun h => (hq _ h).1)
  | succ k ih =>
    obtain ⟨p,P,ap,pe,hP,lP,tP⟩ := a_pick (e := s(x,y)) hp (by omega)
    obtain ⟨q,Q,aq,qe,hQ,lQ,tQ⟩ := a_pick (e := s(x,y)) hq (by omega)
    obtain ⟨w,aw,tw⟩ := a_join ap aq ht pe qe
    rw [tP,List.count_eq_one_of_mem ap.2.1 pe] at hc
    rw [tQ,List.count_eq_one_of_mem aq.2.1 qe] at hd
    obtain ⟨T,hT,lT,tT⟩ := ih hP hQ (by omega) (by omega)
    refine ⟨w :: T, ?_,by rw [List.length_cons]; omega,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact aw
      · exact hT _ hr
    · intro e
      rw [a_total_cons,tP,tQ]
      specialize tw e
      specialize tT e
      split_ifs at * <;> omega
theorem a_map_links (f : V → W) (p : List V) :
    links (p.map f) = (links p).map (Sym2.map f) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t => exact congrArg (s(f a,f b) :: ·) ih
theorem a_map_wrap (f : V → W) (p : List V) :
    wrap (p.map f) = (wrap p).map (Sym2.map f) := by
  unfold wrap
  rw [← List.map_take,← List.map_append,a_map_links]
theorem a_map_flat (f : V → W) (C : Words V) :
    (C.map (List.map f)).flatMap wrap = (C.flatMap wrap).map (Sym2.map f) := by
  induction C with
  | nil => rfl
  | cons p C ih => simp only [List.map_cons,List.flatMap_cons,List.map_append,a_map_wrap,ih]
theorem a_total_map (f : V → W) (hf : Function.Injective f) (C : Words V) (e : Sym2 V) :
    total (C.map (List.map f)) (e.map f) = total C e := by
  rw [total,a_map_flat,List.count_map_of_injective _ _ (Sym2.map.injective hf)]
  rfl
theorem a_valid_map {F : SimpleGraph W} (f : V → W) (hf : Function.Injective f)
    (he : ∀ a b, G.Adj a b → F.Adj (f a) (f b)) (h : Valid G w) :
    Valid F (w.map f) := by
  refine ⟨by simpa using h.1,h.2.1.map hf,?_⟩
  rw [a_map_wrap]
  intro e hm
  obtain ⟨e,hm',rfl⟩ := List.mem_map.mp hm
  obtain ⟨a,b⟩ := e
  exact he a b (h.2.2 s(a,b) hm')
theorem cover_equiv {F : SimpleGraph W} (e : G ≃g F) (h : Cover G C) :
    Cover F (C.map (List.map e)) := by
  constructor
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact a_valid_map e e.injective (fun _ _ => e.map_adj_iff.mpr) (h.1 w hw)
  · rintro ⟨a,b⟩ he
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact (a_total_map e e.injective C s(a,b)).trans (h.2 _ (e.map_adj_iff.mp he))
theorem a_full (h : Cover G C) (e : Sym2 V) :
    total C e = if e ∈ G.edgeSet then 2 else 0 := by
  split
  · exact h.2 e ‹_›
  · rename_i hn
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hm
    exact hn ((h.1 p hp).2.2 _ he)
theorem a_complete (hc : ∀ p ∈ C, AShape p)
    (he : ∀ a b, total C s(a,b) = if G.Adj a b then 2 else 0) : Cover G C := by
  constructor
  · intro p hp
    refine ⟨(hc _ hp).1,(hc _ hp).2,?_⟩
    rintro ⟨a,b⟩ hab
    have hpos : 0 < total C s(a,b) := List.count_pos_iff.mpr
      (List.mem_flatMap.mpr ⟨p,hp,hab⟩)
    rw [he] at hpos
    split at hpos
    · assumption
    · contradiction
  · rintro ⟨a,b⟩ hab
    exact (he a b).trans (if_pos hab)
theorem a_on {F : SimpleGraph S} {P : Words S} (hp : Cover F P) :
    ∀ w ∈ P.map (List.map Subtype.val), AOn S w := by
  intro w hw
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hw
  have hv := hp.1 _ hp'
  refine ⟨⟨by simpa using hv.1,hv.2.1.map Subtype.val_injective⟩,?_,?_⟩
  · rw [a_map_wrap]
    exact (a_wrap_nd hv).map (Sym2.map.injective Subtype.val_injective)
  · intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact a.property
theorem a_project {F : SimpleGraph S} {P : Words S} (hp : Cover F P)
    (r : V → V → Prop) (hr : ∀ a b : S, F.Adj a b ↔ r a b) (a b : V) :
    total (P.map (List.map Subtype.val)) s(a,b) =
      if a ∈ S ∧ b ∈ S ∧ r a b then 2 else 0 := by
  by_cases h : a ∈ S ∧ b ∈ S
  · let u : S := ⟨a,h.1⟩
    let v : S := ⟨b,h.2⟩
    refine (a_total_map Subtype.val Subtype.val_injective P s(u,v)).trans ?_
    rw [a_full hp]
    simp only [mem_edgeSet,hr,h.1,h.2,true_and,u,v]
  · rw [if_neg (fun he => h ⟨he.1,he.2.1⟩)]
    unfold total
    rw [a_map_flat]
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨e,_,he⟩ := List.mem_map.mp hm
    obtain ⟨c,d⟩ := e
    rw [Sym2.map_mk,Sym2.eq_iff] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h ⟨c.property,d.property⟩
    · exact h ⟨d.property,c.property⟩
theorem a_cap_adj (hne : x ≠ y) (a b : S) :
    (capped G S x y).Adj a b ↔ G.Adj a.val b.val ∨ s(a.val,b.val) = s(x,y) := by
  rw [capped,force,sup_adj,fromEdgeSet_adj]
  change G.Adj a.val b.val ∨ s(a.val,b.val) = s(x,y) ∧ a ≠ b ↔ _
  refine or_congr_right <| and_iff_left_of_imp ?_
  intro h hab
  subst b
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h2,h1⟩ <;> exact hne (h1.symm.trans h2)
theorem a_all (hs : Separation G L R) (a : V) : a ∈ L ∨ a ∈ R :=
  Finset.mem_union.mp (hs.all.symm ▸ Finset.mem_univ a : a ∈ L ∪ R)
theorem a_symm (hs : Separation G L R) : Separation G R L :=
  ⟨(Finset.union_comm ..).trans hs.all,hs.right,hs.left,
    fun a ha b hb h => hs.cross b hb a ha h.symm⟩
theorem a_side (hs : Separation G L R) {a b : V} (h : G.Adj a b) :
    (a ∈ L ∧ b ∈ L) ∨ (a ∈ R ∧ b ∈ R) := by
  by_cases ha : a ∈ L
  · by_cases hb : b ∈ L
    · exact .inl ⟨ha,hb⟩
    have hr := (a_all hs b).resolve_left hb
    exact .inr ⟨Classical.byContradiction fun hn => hs.cross a (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
      b (Finset.mem_sdiff.mpr ⟨hr,hb⟩) h,hr⟩
  have hr := (a_all hs a).resolve_left ha
  by_cases hb : b ∈ R
  · exact .inr ⟨hr,hb⟩
  exact False.elim (hs.cross b (Finset.mem_sdiff.mpr ⟨(a_all hs b).resolve_right hb,hb⟩)
    a (Finset.mem_sdiff.mpr ⟨hr,ha⟩) h.symm)
theorem a_exclusive (hs : Separation G L R) (a b : V)
    (h : a ∈ L ∩ R → b ∈ L ∩ R → a ≠ b → False) :
    (if a ∈ L ∧ b ∈ L ∧ G.Adj a b then 2 else 0) +
      (if a ∈ R ∧ b ∈ R ∧ G.Adj a b then 2 else 0) =
      if G.Adj a b then 2 else 0 := by
  by_cases hab : G.Adj a b
  · have hd (ha : a ∈ L) (hb : b ∈ L) (ha' : a ∈ R) (hb' : b ∈ R) :=
      h (Finset.mem_inter.mpr ⟨ha,ha'⟩) (Finset.mem_inter.mpr ⟨hb,hb'⟩) hab.ne
    rcases a_side hs hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [if_pos ⟨ha,hb,hab⟩,if_neg (fun he => hd ha hb he.1 he.2.1),if_pos hab]
    · rw [if_neg (fun he => hd he.1 he.2.1 ha hb),if_pos ⟨ha,hb,hab⟩,if_pos hab]
  · simp [hab]
theorem a_one (hk : (L ∩ R).card ≤ 1) {a b : V} (ha : a ∈ L ∩ R) (hb : b ∈ L ∩ R) :
    a = b := Finset.card_le_one.mp hk a ha b hb
theorem cover_union (hs : Separation G L R) (hk : (L ∩ R).card ≤ 1)
    {P : Words L} {Q : Words R} (hp : Cover (side G L) P) (hq : Cover (side G R) Q) :
    Cover G (P.map (List.map Subtype.val) ++ Q.map (List.map Subtype.val)) := by
  apply a_complete
  · intro p h
    exact (List.mem_append.mp h).elim (fun hm => (a_on hp p hm).1)
      (fun hm => (a_on hq p hm).1)
  intro a b
  rw [a_total_append,a_project hp G.Adj (fun _ _ => .rfl),
    a_project hq G.Adj (fun _ _ => .rfl)]
  exact a_exclusive hs a b (fun ha hb hn => hn (a_one hk ha hb))
theorem a_xy (ht : L ∩ R = {x,y}) : (x ∈ L ∧ x ∈ R) ∧ (y ∈ L ∧ y ∈ R) := by
  rw [← Finset.mem_inter, ← Finset.mem_inter,ht]
  simp
theorem a_xy_eq (ht : L ∩ R = {x,y}) {a b : V} (ha : a ∈ L ∩ R)
    (hb : b ∈ L ∩ R) (hn : a ≠ b) : s(a,b) = s(x,y) := by
  rw [ht, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [Sym2.eq_iff]
  grind
theorem twoCut_glue (hs : Separation G L R) (hne : x ≠ y) (ht : L ∩ R = {x,y})
    {P : Words L} {Q : Words R} (hp : Cover (capped G L x y) P)
    (hq : Cover (capped G R x y) Q) :
    ∃ T, Cover G T ∧ T.length + (if G.Adj x y then 1 else 2) = P.length + Q.length := by
  have pl := a_project hp (fun a b => G.Adj a b ∨ s(a,b) = s(x,y)) (a_cap_adj hne)
  have pr := a_project hq (fun a b => G.Adj a b ∨ s(a,b) = s(x,y)) (a_cap_adj hne)
  obtain ⟨⟨xl,xr⟩,yl,yr⟩ := a_xy ht
  let k := if G.Adj x y then 1 else 2
  have hk : k ≤ 2 := by unfold k; split <;> decide
  obtain ⟨T,sh,le,te⟩ := a_repeat ht (a_on hp) (a_on hq) k
    (by rw [pl,if_pos ⟨xl,yl,Or.inr rfl⟩]; exact hk)
    (by rw [pr,if_pos ⟨xr,yr,Or.inr rfl⟩]; exact hk)
  refine ⟨T,a_complete sh ?_,by simpa using le⟩
  intro a b
  by_cases h : s(a,b) = s(x,y)
  · have he := te s(x,y)
    rw [pl,pr,if_pos rfl,if_pos ⟨xl,yl,Or.inr rfl⟩,if_pos ⟨xr,yr,Or.inr rfl⟩] at he
    rw [h,← mem_edgeSet,h,mem_edgeSet]
    unfold k at he
    split_ifs at he ⊢ <;> omega
  · have he := te s(a,b)
    rw [pl,pr,if_neg h,add_zero] at he
    simp only [h,or_false] at he
    exact he.trans (a_exclusive hs a b (fun ha hb hn => h (a_xy_eq ht ha hb hn)))
theorem a_reach_map {F : SimpleGraph W} {a b : W} (h : F.Reachable a b)
    (f : W → V) (hf : ∀ u v, F.Adj u v → H.Reachable (f u) (f v)) :
    H.Reachable (f a) (f b) := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (hf _ _ he)
theorem a_restrict {F : SimpleGraph W} {K : SimpleGraph L} {a b : W}
    (hs : Separation G L R) (f : W → V) (c : L)
    (hg : ∀ u v, F.Adj u v → G.Adj (f u) (f v))
    (hi : ∀ u v, F.Adj u v → ∀ hu : f u ∈ L, ∀ hv : f v ∈ L,
      K.Adj ⟨f u,hu⟩ ⟨f v,hv⟩)
    (ho : ∀ u, ∀ hu : f u ∈ L, f u ∈ R → K.Reachable c ⟨f u,hu⟩)
    (ha : f a ∈ L) (hb : f b ∈ L) (h : F.Reachable a b) :
    K.Reachable ⟨f a,ha⟩ ⟨f b,hb⟩ := by
  let g : W → L := fun u => if hu : f u ∈ L then ⟨f u,hu⟩ else c
  have step (u v) (he : F.Adj u v) : K.Reachable (g u) (g v) := by
    have h' := a_side hs (hg u v he)
    unfold g
    split_ifs with hu hv hv
    · exact (hi _ _ he hu hv).reachable
    · exact (ho u hu (h'.resolve_left (fun h => hv h.2)).1).symm
    · exact ho v hv (h'.resolve_left (fun h => hu h.1)).2
    · rfl
  simpa only [g,dif_pos ha,dif_pos hb] using a_reach_map h g step
theorem a_into_side (h : KConn G 2) (hs : Separation G L R) (hne : x ≠ y)
    (ht : L ∩ R = {x,y}) (z : L) (hz : z.val ∉ R) (hx : x ∈ L) :
    ((side G L).deleteEdges (boundary L x y)).Reachable ⟨x,hx⟩ z := by
  have hy := (a_xy ht).2.2
  let U : Set V := (↑({y} : Finset V) : Set V)ᶜ
  have nu (u : U) : u.val ≠ y := by simpa [U] using u.property
  have hU : (G.induce U).Connected := h.2 {y} (by simp)
  have za : z.val ∈ U := by
    have : z.val ≠ y := fun h => hz (h.symm ▸ hy)
    simpa [U]
  have xa : x ∈ U := by simpa [U]
  refine a_restrict (F := G.induce U) (a := ⟨x,xa⟩) (b := ⟨z.val,za⟩) hs Subtype.val ⟨x,hx⟩ (fun _ _ he => he) ?_ ?_ hx z.property
    (hU ⟨x,xa⟩ ⟨z.val,za⟩)
  · intro a b he ha hb
    rw [deleteEdges_adj]
    refine ⟨he,?_⟩
    change s(a.val,b.val) ≠ s(x,y)
    intro eq
    exact (Sym2.eq_iff.mp eq).elim (fun h => nu b h.2) (fun h => nu a h.1)
  · intro a ha hr
    have hm := Finset.mem_inter.mpr ⟨ha,hr⟩
    rw [ht,Finset.mem_insert,Finset.mem_singleton] at hm
    have he : (⟨a.val,ha⟩ : L) = ⟨x,hx⟩ := Subtype.ext (hm.resolve_right (nu a))
    rw [he]
theorem twoCut_detour (h : KConn G 2) (hs : Separation G L R) (hne : x ≠ y)
    (ht : L ∩ R = {x,y}) :
    ∃ a b : L, a.val = x ∧ b.val = y ∧
      ((side G L).deleteEdges (boundary L x y)).Reachable a b := by
  obtain ⟨z,hz⟩ := hs.left
  obtain ⟨hzl,hzr⟩ := Finset.mem_sdiff.mp hz
  have hx := (a_xy ht).1.1
  have hy := (a_xy ht).2.1
  have h1 := a_into_side h hs hne ht ⟨z,hzl⟩ hzr hx
  have h2 := a_into_side h hs hne.symm (ht.trans (Finset.pair_comm _ _)) ⟨z,hzl⟩ hzr hy
  unfold boundary at h2 ⊢
  rw [Sym2.eq_swap (a := y)] at h2
  exact ⟨_,_,rfl,rfl,h1.trans h2.symm⟩
theorem twoCut_shortcut (hs : Separation G L R) (hne : x ≠ y) (ht : L ∩ R = {x,y})
    {e : Sym2 L} (he : e ∈ (side G L).edgeSet) (other : e.map Subtype.val ≠ s(x,y))
    (hw : Valid G w)
    (hu : Uses w (e.map Subtype.val)) :
    ∃ p, Valid (capped G L x y) p ∧ Uses p e := by
  obtain ⟨a,b⟩ := e
  have hab : G.Adj a.val b.val := he
  have hd := (not_bridge_iff_detour hab).mp (word_not_bridge hw hu)
  have hn : (capped G L x y).Adj a b := (a_cap_adj hne a b).mpr (.inl hab)
  apply detour_to_word hn
  have hx := (a_xy ht).1.1
  refine a_restrict hs id ⟨x,hx⟩ (fun _ _ h => (deleteEdges_adj.mp h).1)
    ?_ ?_ a.property b.property hd
  · intro u v hev hu hv
    obtain ⟨had,hno⟩ := deleteEdges_adj.mp hev
    rw [deleteEdges_adj]
    refine ⟨(a_cap_adj hne _ _).mpr (.inl had),?_⟩
    intro hm
    exact hno (congrArg (Sym2.map Subtype.val) (Set.mem_singleton_iff.mp hm))
  · intro u hu hr
    have hm := Finset.mem_inter.mpr ⟨hu,hr⟩
    rw [ht,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hh | hh
    · have heq : (⟨id u,hu⟩ : L) = ⟨x,hx⟩ := Subtype.ext hh
      rw [heq]
    have heq : s(x,id u) = s(x,y) := by rw [hh]
    apply Adj.reachable
    rw [deleteEdges_adj]
    refine ⟨(a_cap_adj hne _ _).mpr (.inr heq),?_⟩
    intro hm
    exact other ((congrArg (Sym2.map Subtype.val) (Set.mem_singleton_iff.mp hm)).symm.trans heq)
theorem minimum_exists (hn : 1 ≤ Fintype.card V) : ∃ a, Minimum G a := by
  have hn' : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
  exact ⟨a, fun x => ha x (Finset.mem_univ x)⟩
theorem a_min {k : ℕ} (h : KConn G k) (a : V) : k ≤ G.degree a := by
  by_contra! hd
  let T := G.neighborFinset a
  have ht : T.card < k := hd
  have hn := h.1
  have hl : (insert a T).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact (Finset.card_insert_le a T).trans_lt (by omega)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  rw [Finset.mem_insert,not_or] at hb
  let U : Set V := (↑T : Set V)ᶜ
  let u : U := ⟨a,G.notMem_neighborFinset_self a⟩
  let v : U := ⟨b,hb.2⟩
  have huv : u ≠ v := fun e => hb.1 (congrArg Subtype.val e).symm
  have hu := mem_support_of_reachable huv (h.2 T ht u v)
  obtain ⟨w,hw⟩ := (mem_support _).mp hu
  exact w.property ((G.mem_neighborFinset a w.val).mpr hw)
theorem three_min (h : KConn G 3) (a : V) : 3 ≤ G.degree a := by
  exact a_min h a
theorem three_delete (h : KConn G 3) (a : V) : KConn (dropV G a) 2 := by
  constructor
  · have hc : Fintype.card (Away a) = Fintype.card V - 1 := by
      change Fintype.card {x // ¬x = a} = _
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have := h.1
    omega
  intro T ht
  let S := insert a (T.image Subtype.val)
  have hs : S.card < 3 := by
    have hi : (T.image Subtype.val).card ≤ T.card := Finset.card_image_le
    exact (Finset.card_insert_le _ _).trans_lt (by omega)
  let U : Set V := (↑S : Set V)ᶜ
  let W : Set (Away a) := (↑T : Set (Away a))ᶜ
  have hx (x : U) : x.val ≠ a ∧ x.val ∉ T.image Subtype.val :=
    not_or.mp (fun h => x.property (Finset.mem_insert.mpr h))
  let f : (G.induce U) →g ((dropV G a).induce W) :=
    { toFun := fun x => ⟨⟨x.val,(hx x).1⟩,fun hm =>
        (hx x).2 (Finset.mem_image_of_mem Subtype.val hm)⟩
      map_rel' := fun he => he }
  refine (h.2 S hs).map f ?_
  intro b
  have hb : b.val.val ∈ U := by
    show b.val.val ∉ insert a (T.image Subtype.val)
    rw [Finset.mem_insert,not_or]
    refine ⟨b.val.property,?_⟩
    intro hm
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hm
    exact b.property ((Subtype.ext he : c = b.val) ▸ hc)
  exact ⟨⟨b.val.val,hb⟩,rfl⟩
theorem no_cutVertex_bridgeless (h : KConn G 2) : Bridgeless G := by
  rintro ⟨a,b⟩ hab
  change G.Adj a b at hab
  apply (not_bridge_iff_detour hab).mpr
  have hd := a_min h a
  have hl : ({b} : Finset V).card < (G.neighborFinset a).card := by
    rw [Finset.card_singleton,card_neighborFinset_eq_degree]
    exact hd
  obtain ⟨c,hc,hcb⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  rw [mem_neighborFinset] at hc
  rw [Finset.mem_singleton] at hcb
  let U : Set V := (↑({a} : Finset V) : Set V)ᶜ
  have hU : (G.induce U).Connected := h.2 {a} (by simp)
  have ca : c ∈ U := by simpa [U] using hc.ne.symm
  have ba : b ∈ U := by simpa [U] using hab.ne.symm
  have hac : (G.deleteEdges {s(a,b)}).Adj a c := by
    simp [deleteEdges_adj,hc,hcb,hc.ne.symm]
  refine hac.reachable.trans (a_reach_map (hU ⟨c,ca⟩ ⟨b,ba⟩) Subtype.val ?_)
  intro u v huv
  apply Adj.reachable
  have nu : u.val ≠ a := by simpa [U] using u.property
  have nv : v.val ≠ a := by simpa [U] using v.property
  rw [deleteEdges_adj]
  exact ⟨huv,by simp [nu,nv]⟩
theorem connected_force (h : G.Connected) (hb : Bridgeless G) (E : Set (Sym2 V)) :
    Bridgeless (force G E) := by
  rintro ⟨a,b⟩ hab
  have ha : (force G E).Adj a b := hab
  apply (not_bridge_iff_detour ha).mpr
  by_cases he : G.Adj a b
  · have hd := (not_bridge_iff_detour he).mp (hb s(a,b) he)
    exact hd.mono (by
      intro u v h'
      rw [deleteEdges_adj] at h' ⊢
      exact ⟨Or.inl h'.1,h'.2⟩)
  · apply (h a b).mono
    intro u v huv
    rw [deleteEdges_adj]
    refine ⟨Or.inl huv,?_⟩
    intro h'
    exact he ((Set.mem_singleton_iff.mp h') ▸ (show s(u,v) ∈ G.edgeSet from huv) :
      s(a,b) ∈ G.edgeSet)
theorem a_capped (h : KConn G 2) (hs : Separation G L R)
    (hne : x ≠ y) (ht : L ∩ R = {x,y}) : Bridgeless (capped G L x y) := by
  intro e he
  by_cases heq : e.map Subtype.val = s(x,y)
  · obtain ⟨a,b,ha,hb,hd⟩ := twoCut_detour h hs hne ht
    have hxy : s(a,b).map Subtype.val = s(x,y) := by rw [Sym2.map_mk,ha,hb]
    have he' := Sym2.map.injective Subtype.val_injective (heq.trans hxy.symm)
    subst e
    have hbe : boundary L x y = {s(a,b)} := by
      ext e
      change e.map Subtype.val = s(x,y) ↔ e = s(a,b)
      rw [← hxy,(Sym2.map.injective Subtype.val_injective).eq_iff]
    rw [hbe] at hd
    apply (not_bridge_iff_detour (show (capped G L x y).Adj a b from he)).mpr
    exact hd.mono (by
      intro u v h'
      rw [deleteEdges_adj] at h' ⊢
      exact ⟨Or.inl h'.1,h'.2⟩)
  obtain ⟨a,b⟩ := e
  have hab := ((a_cap_adj hne a b).mp he).resolve_right heq
  have hd := (not_bridge_iff_detour hab).mp (no_cutVertex_bridgeless h s(a.val,b.val) hab)
  obtain ⟨p,hp,hu⟩ := detour_to_word hab hd
  obtain ⟨w,hw,hwe⟩ := twoCut_shortcut hs hne ht (e := s(a,b)) hab heq hp hu
  exact word_not_bridge hw hwe
theorem twoCut_forceEdge (h : KConn G 2) (hs : Separation G L R)
    (hne : x ≠ y) (ht : L ∩ R = {x,y}) :
    Bridgeless (capped G L x y) ∧ Bridgeless (capped G R x y) := by
  exact ⟨a_capped h hs hne ht, a_capped h (a_symm hs) hne ((Finset.inter_comm ..).trans ht)⟩
theorem separation_sizes (h : Separation G L R) :
    1 ≤ L.card ∧ L.card < Fintype.card V ∧ 1 ≤ R.card ∧ R.card < Fintype.card V ∧
    L.card + R.card = Fintype.card V + (L ∩ R).card := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  rw [Finset.mem_sdiff] at ha hb
  refine ⟨Finset.card_pos.mpr ⟨a,ha.1⟩,Finset.card_lt_univ_of_notMem hb.2,
    Finset.card_pos.mpr ⟨b,hb.1⟩,Finset.card_lt_univ_of_notMem ha.2,?_⟩
  rw [← Finset.card_union_add_card_inter,h.all,Finset.card_univ]
theorem small_union (hs : Separation G L R) (hk : (L ∩ R).card ≤ 1)
    (hp : Small (side G L)) (hq : Small (side G R)) : Small G := by
  obtain ⟨P,hP,lP⟩ := hp
  obtain ⟨Q,hQ,lQ⟩ := hq
  obtain ⟨pl,ll,pr,lr,hsum⟩ := separation_sizes hs
  rw [Fintype.card_coe] at lP lQ
  refine ⟨_,cover_union hs hk hP hQ,?_⟩
  rw [List.length_append,List.length_map,List.length_map]
  omega
theorem twoCut_small (h : KConn G 2) (hs : Separation G L R)
    (ht : (L ∩ R).card = 2) (ih : AtMost (Fintype.card V - 1)) : Small G := by
  obtain ⟨x,y,hne,hxy⟩ := Finset.card_eq_two.mp ht
  obtain ⟨hl,hr⟩ := twoCut_forceEdge h hs hne hxy
  obtain ⟨pl,ll,pr,lr,hsum⟩ := separation_sizes hs
  obtain ⟨P,hp,lp⟩ := ih _ _ (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega) hl
  obtain ⟨Q,hq,lq⟩ := ih _ _ (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega) hr
  obtain ⟨T,hT,lT⟩ := twoCut_glue hs hne hxy hp hq
  rw [Fintype.card_coe] at lp lq
  exact ⟨_,hT,by split at lT <;> omega⟩
theorem a_cut (T : Finset V) (hn : T.card < Fintype.card V)
    (h : ¬ (G.induce (↑T : Set V)ᶜ).Connected) :
    ∃ L R, Separation G L R ∧ L ∩ R = T := by
  let U : Set V := (↑T : Set V)ᶜ
  let F := G.induce U
  rw [← Finset.card_univ] at hn
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
  let a : U := ⟨x,hx⟩
  have h' : ¬ ∀ b, F.Reachable a b :=
    fun hh => h ((connected_iff_exists_forall_reachable F).mpr ⟨a,hh⟩)
  obtain ⟨b,hb⟩ := not_forall.mp h'
  let L := Finset.univ.filter (fun v : V => ∀ hv : v ∉ T, F.Reachable a ⟨v,hv⟩)
  let R := Finset.univ.filter (fun v : V => ∀ hv : v ∉ T, ¬F.Reachable a ⟨v,hv⟩)
  have hl (v : V) : v ∈ L ↔ ∀ hv : v ∉ T, F.Reachable a ⟨v,hv⟩ := by simp [L]
  have hr (v : V) : v ∈ R ↔ ∀ hv : v ∉ T, ¬F.Reachable a ⟨v,hv⟩ := by simp [R]
  have hT (v : V) : v ∈ L ∩ R ↔ v ∈ T := by
    rw [Finset.mem_inter,hl,hr]
    exact ⟨fun hv => Classical.byContradiction (fun hn => hv.2 hn (hv.1 hn)),
      fun hv => ⟨fun hn => (hn hv).elim,fun hn => (hn hv).elim⟩⟩
  refine ⟨L,R,⟨?_,?_,?_,?_⟩,Finset.ext hT⟩
  · ext v
    rw [Finset.mem_union,hl,hr]
    by_cases hv : v ∈ T
    · simp [hv]
    · simp [hv,em]
  · exact ⟨x,Finset.mem_sdiff.mpr ⟨(hl x).mpr (fun _ => .rfl),
      fun hm => (hr x).mp hm hx .rfl⟩⟩
  · exact ⟨b.val,Finset.mem_sdiff.mpr ⟨(hr b.val).mpr (fun _ => hb),
      fun hm => hb ((hl _).mp hm b.property)⟩⟩
  · intro u hu v hv he
    rw [Finset.mem_sdiff] at hu hv
    have nu : u ∉ T := fun h => hu.2 (Finset.mem_inter.mp ((hT u).mpr h)).2
    have nv : v ∉ T := fun h => hv.2 (Finset.mem_inter.mp ((hT v).mpr h)).1
    have huv : F.Adj ⟨u,nu⟩ ⟨v,nv⟩ := he
    exact (hr _).mp hv.1 nv (((hl _).mp hu.1 nu).trans huv.reachable)
theorem cut_exists {k : ℕ} (hn : k < Fintype.card V) (h : ¬ KConn G k) :
    ∃ L R, Separation G L R ∧ (L ∩ R).card < k := by
  have hh : ¬ ∀ T : Finset V, T.card < k → (G.induce (↑T : Set V)ᶜ).Connected :=
    fun hh => h ⟨hn,hh⟩
  push Not at hh
  obtain ⟨T,ht,hg⟩ := hh
  obtain ⟨L,R,hs,he⟩ := a_cut T (ht.trans hn) hg
  exact ⟨L,R,hs,he.symm ▸ ht⟩
theorem disconnected_cut (hn : 1 ≤ Fintype.card V) (h : ¬ G.Connected) :
    ∃ L R, Separation G L R ∧ (L ∩ R).card = 0 := by
  have hg : ¬ (G.induce (↑(∅ : Finset V) : Set V)ᶜ).Connected := by
    rw [show (↑(∅ : Finset V) : Set V)ᶜ = Set.univ by ext; simp]
    exact fun hh => h (G.induceUnivIso.connected_iff.mp hh)
  obtain ⟨L,R,hs,he⟩ := a_cut ∅ (by rw [Finset.card_empty]; exact hn) hg
  exact ⟨L,R,hs,by rw [he]; rfl⟩
theorem empty_small (h : G.edgeSet = ∅) : Small G := by
  refine ⟨[],⟨by simp,?_⟩,Nat.zero_le _⟩
  simp [h]
theorem tiny_small (hn : Fintype.card V ≤ 3) (hb : Bridgeless G) : Small G := by
  rcases Set.eq_empty_or_nonempty G.edgeSet with he | ⟨e,he⟩
  · exact empty_small he
  obtain ⟨a,b⟩ := e
  have hab : G.Adj a b := he
  obtain ⟨p,hp,_⟩ := detour_to_word hab ((not_bridge_iff_detour hab).mp (hb _ he))
  have hl := hp.1
  have hu := hp.2.1.length_le_card
  have heq : p.toFinset = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp (by rw [List.toFinset_card_of_nodup hp.2.1]; omega)
  refine ⟨[p,p],⟨by simp [hp],?_⟩,by simp only [List.length_cons,List.length_nil]; omega⟩
  rintro ⟨u,v⟩ huv
  have hne : u ≠ v := (show G.Adj u v from huv).ne
  have hh (w : V) : w ∈ p := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ w)
  have hc : s(u,v) ∈ wrap p := by
    have hu' := hh u
    have hv' := hh v
    match p with
    | [x,y,z] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu' hv'
      change s(u,v) ∈ [s(x,y),s(y,z),s(z,x)]
      simp only [List.mem_cons,List.not_mem_nil,or_false,Sym2.eq_iff]
      grind
    | [] | [_] | [_,_] => simp at hl
    | _ :: _ :: _ :: _ :: _ => simp at hu; omega
  simp [List.count_eq_one_of_mem (a_wrap_nd hp) hc,total]
theorem a_side_br (hs : Separation G L R) (hk : (L ∩ R).card ≤ 1)
    (hb : Bridgeless G) : Bridgeless (side G L) := by
  rintro ⟨a,b⟩ he
  have ha : G.Adj a.val b.val := he
  have hd := (not_bridge_iff_detour ha).mp (hb s(a.val,b.val) ha)
  obtain ⟨c,hc⟩ : ∃ c : L, ∀ u : L, u.val ∈ R → u = c := by
    by_cases h : ∃ u : L, u.val ∈ R
    · obtain ⟨c,hc⟩ := h
      exact ⟨c,fun u hu => Subtype.ext (a_one hk (Finset.mem_inter.mpr ⟨u.property,hu⟩)
        (Finset.mem_inter.mpr ⟨c.property,hc⟩))⟩
    exact ⟨a,fun u hu => (h ⟨u,hu⟩).elim⟩
  apply (not_bridge_iff_detour (show (side G L).Adj a b from he)).mpr
  refine a_restrict hs id c (fun _ _ h => (deleteEdges_adj.mp h).1)
    ?_ ?_ a.property b.property hd
  · intro u v hev hu hv
    obtain ⟨had,hno⟩ := deleteEdges_adj.mp hev
    rw [deleteEdges_adj]
    refine ⟨had,?_⟩
    intro hm
    exact hno (congrArg (Sym2.map Subtype.val) (Set.mem_singleton_iff.mp hm))
  · intro u hu hr
    rw [hc ⟨id u,hu⟩ hr]
theorem sides_bridgeless (hs : Separation G L R) (hk : (L ∩ R).card ≤ 1)
    (hb : Bridgeless G) : Bridgeless (side G L) ∧ Bridgeless (side G R) := by
  exact ⟨a_side_br hs hk hb, a_side_br (a_symm hs) (by rwa [Finset.inter_comm]) hb⟩
theorem a_score {A B : Graph j} (e : A ≃g B) (v : Fin j) :
    score B (e v) = score A v := by
  symm
  apply Finset.sum_equiv e.toEquiv
  · intro i
    change i ∈ A.neighborFinset v ↔ e i ∈ B.neighborFinset (e v)
    rw [mem_neighborFinset,mem_neighborFinset,e.map_adj_iff]
  · intro i _
    change 16 ^ A.degree i = 16 ^ B.degree (e i)
    rw [e.degree_eq]
theorem a_deg_sum (G : SimpleGraph V) (v : V) :
    G.degree v = ∑ i, if G.Adj v i then 1 else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,
    ← card_neighborFinset_eq_degree]
  congr 1
  ext i
  simp [mem_neighborFinset]
theorem a_child (B : Graph (j+1)) (i : Fin j) :
    B.degree i.castSucc = (parent B).degree i + if i ∈ newNbr B then 1 else 0 := by
  rw [a_deg_sum,Fin.sum_univ_castSucc,a_deg_sum]
  congr 1
  · simp only [newNbr,Finset.mem_filter,Finset.mem_univ,true_and]
    exact if_congr (adj_comm ..) rfl rfl
theorem a_candidate {P : Reps j} {B : Graph (j+1)} (hp : parent B ∈ P)
    (h : LevelOK B) (hm : Minimum B (Fin.last j)) : Candidate P B := by
  have hi (i : Fin j) := hm i.castSucc
  simp_rw [a_child] at hi
  refine ⟨hp,h _,?_,?_⟩
  · intro i
    specialize hi i
    split at hi <;> omega
  · intro i hl
    by_contra hh
    specialize hi i
    rw [if_neg hh] at hi
    omega
theorem a_parent_ok {B : Graph (j+1)} (h : LevelOK B) : LevelOK (parent B) := by
  intro i
  have hi := h i.castSucc
  rw [a_child] at hi
  split at hi <;> omega
def a_extend (f : Fin j ≃ Fin j) : Fin (j+1) ≃ Fin (j+1) :=
  finSuccEquivLast.trans (f.optionCongr.trans finSuccEquivLast.symm)
theorem a_ext_last (f : Fin j ≃ Fin j) : a_extend f (Fin.last j) = Fin.last j := by
  simp [a_extend,finSuccEquivLast_last]
theorem a_ext_cast (f : Fin j ≃ Fin j) (i : Fin j) :
    a_extend f i.castSucc = (f i).castSucc := by
  simp [a_extend,finSuccEquivLast_castSucc]
theorem a_parent_iso {B : Graph (j+1)} {A : Graph j} (e : A ≃g parent B) :
    parent (B.comap (a_extend e.toEquiv)) = A := by
  ext i k
  simp only [parent,comap_adj,a_ext_cast]
  exact e.map_adj_iff
theorem transport_min_four {F : SimpleGraph W} (iso : G ≃g F) (h : ∀ x, 4 ≤ F.degree x) :
    ∀ x, 4 ≤ G.degree x := by
  intro x
  rw [← iso.degree_eq x]
  exact h _
theorem relabel_level (n : ℕ) (hn : Fintype.card V = n) (hu : n ≤ 9)
    (hm : ∀ x, 4 ≤ G.degree x) :
    ∃ B : Graph n, Nonempty (B ≃g G) ∧ LevelOK B ∧ graphSize B = graphSize G := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  have hi := Iso.comap e G
  exact ⟨_,⟨hi⟩,fun x => Nat.le_trans (by omega : n - 5 ≤ 4)
    (transport_min_four hi hm x),hi.card_edgeFinset_eq⟩
def ABest (A : Graph j) (x : Fin j) :=
  Minimum A x ∧ ∀ i, A.degree i = A.degree x → score A x ≤ score A i
theorem a_best (H : Graph (j+1)) : ∃ x, ABest H x := by
  obtain ⟨x,_,hd⟩ := Finset.exists_min_image Finset.univ (fun i => H.degree i)
    Finset.univ_nonempty
  let s := Finset.univ.filter (fun i => H.degree i = H.degree x)
  have hs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  obtain ⟨v,hv,hv'⟩ := Finset.exists_min_image s (score H) ⟨x,hs⟩
  have he := (Finset.mem_filter.mp hv).2
  refine ⟨v,fun i => he.symm ▸ hd i (Finset.mem_univ i),fun i hi => hv' i ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans he⟩
theorem a_prebest {A B : Graph j} (e : A ≃g B) {x y : Fin j} (h : ABest B y)
    (hd : A.degree x = B.degree y) (hs : score A x = score B y) : ABest A x := by
  constructor
  · intro v
    rw [hd,← e.degree_eq v]
    exact h.1 _
  · intro i hi
    rw [hs,← a_score e i]
    exact h.2 _ ((e.degree_eq i).trans (hi.trans hd))
theorem a_liftbest {A B : Graph j} (e : A ≃g B) {x y : Fin j}
    (h : ABest B y) (he : e x = y) : ABest A x := by
  subst y
  exact a_prebest e h (e.degree_eq x).symm (a_score e x).symm
theorem a_prelevel {A B : Graph j} (e : A ≃g B) (h : LevelOK B) : LevelOK A := by
  intro i
  rw [← e.degree_eq i]
  exact h _
theorem a_seed {P : Reps j} (hp : Exhausts P) {H : Graph (j+1)} (h : LevelOK H) :
    ∃ B : Graph (j+1), Nonempty (B ≃g H) ∧ parent B ∈ P ∧ ABest B (Fin.last j) := by
  obtain ⟨v,hv⟩ := a_best H
  let e := Iso.comap (Equiv.swap (Fin.last j) v) H
  have hb := a_liftbest e hv (x := Fin.last j) (Equiv.swap_apply_left ..)
  obtain ⟨A,ha,⟨g⟩⟩ := hp _ (a_parent_ok (a_prelevel e h))
  let i := Iso.comap (a_extend g.toEquiv) (H.comap (Equiv.swap (Fin.last j) v))
  exact ⟨_,⟨i.trans e⟩,by rw [a_parent_iso g]; exact ha,
    a_liftbest i hb (a_ext_last _)⟩
theorem extension_complete {P : Reps j} (hp : Exhausts P) {H : Graph (j+1)}
    (h : LevelOK H) : ∃ B, Nonempty (H ≃g B) ∧ Candidate P B ∧
    (∀ i, B.degree i = B.degree (Fin.last j) → score B (Fin.last j) ≤ score B i) ∧
    ∀ A : Graph (j+1), parent A = parent B → Nonempty (A ≃g B) →
      score A (Fin.last j) = score B (Fin.last j) →
      A.degree (Fin.last j) = B.degree (Fin.last j) → nmask B ≤ nmask A := by
  let p := fun n => ∃ B : Graph (j+1), Nonempty (B ≃g H) ∧ parent B ∈ P ∧
    ABest B (Fin.last j) ∧ nmask B = n
  have ex : ∃ n, p n := by
    obtain ⟨B,be,bp,hb⟩ := a_seed hp h
    exact ⟨_,B,be,bp,hb,rfl⟩
  obtain ⟨B,⟨e⟩,bp,hb,hN⟩ := Nat.find_spec ex
  refine ⟨B,⟨e.symm⟩,a_candidate bp (a_prelevel e h) hb.1,hb.2,?_⟩
  rintro A ha ⟨g⟩ hs hd
  rw [hN]
  exact Nat.find_min' ex ⟨A,⟨g.trans e⟩,ha.symm ▸ bp,a_prebest g hb hd hs,rfl⟩
theorem a_swap {A : SimpleGraph V} {a i : V}
    (ht : ∀ b, b ≠ a → b ≠ i → (A.Adj a b ↔ A.Adj i b)) (x y : V) :
    A.Adj (Equiv.swap a i x) (Equiv.swap a i y) ↔ A.Adj x y := by
  have ha (v) : A.Adj i (Equiv.swap a i v) ↔ A.Adj a v := by
    by_cases va : v = a
    · subst v
      simp
    by_cases vi : v = i
    · subst v
      rw [Equiv.swap_apply_right,adj_comm]
    rw [Equiv.swap_apply_of_ne_of_ne va vi]
    exact (ht v va vi).symm
  have hi (v) : A.Adj a (Equiv.swap a i v) ↔ A.Adj i v := by
    simpa using (ha (Equiv.swap a i v)).symm
  by_cases xa : x = a
  · rw [xa,Equiv.swap_apply_left,ha]
  by_cases xi : x = i
  · rw [xi,Equiv.swap_apply_right,hi]
  by_cases ya : y = a
  · rw [ya,Equiv.swap_apply_left,A.adj_comm,ha,A.adj_comm]
  by_cases yi : y = i
  · rw [yi,Equiv.swap_apply_right,A.adj_comm,hi,A.adj_comm]
  rw [Equiv.swap_apply_of_ne_of_ne xa xi,Equiv.swap_apply_of_ne_of_ne ya yi]
theorem a_swap_mask (B : Graph (j+1)) {a i : Fin j} (hi : i ∈ newNbr B)
    (hai : a < i) (ha : a ∉ newNbr B) :
    nmask (B.comap (a_extend (Equiv.swap a i))) < nmask B := by
  have h : newNbr (B.comap (a_extend (Equiv.swap a i))) =
      insert a ((newNbr B).erase i) := by
    ext t
    have hh : t ∈ newNbr (B.comap (a_extend (Equiv.swap a i))) ↔
        Equiv.swap a i t ∈ newNbr B := by
      simp only [newNbr,Finset.mem_filter,Finset.mem_univ,comap_adj,a_ext_last,a_ext_cast]
    rw [hh,Finset.mem_insert,Finset.mem_erase]
    by_cases ta : t = a
    · simp [ta,hi]
    by_cases ti : t = i
    · simp [ti,ha,ne_of_gt hai]
    simp [Equiv.swap_apply_of_ne_of_ne ta ti,ta,ti]
  have hna : a ∉ (newNbr B).erase i := fun h => ha (Finset.mem_of_mem_erase h)
  unfold nmask
  rw [h,Finset.sum_insert hna,← Finset.add_sum_erase _ _ hi]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1 < 2) (show a.val < i.val from hai)) _
theorem reject_twin_sound {B : Graph (j+1)} (ht : TwinReject B) :
    ∃ A : Graph (j+1), parent A = parent B ∧ Nonempty (A ≃g B) ∧
      score A (Fin.last j) = score B (Fin.last j) ∧
      A.degree (Fin.last j) = B.degree (Fin.last j) ∧ nmask A < nmask B := by
  obtain ⟨i,hi,a,hai,ha,ht⟩ := ht
  let f := a_extend (Equiv.swap a i)
  let e := Iso.comap f B
  have he : e (Fin.last j) = Fin.last j := a_ext_last _
  refine ⟨B.comap f,?_,⟨e⟩,?_,?_,a_swap_mask B hi hai ha⟩
  · ext x y
    simp only [parent,comap_adj,f,a_ext_cast]
    exact a_swap ht x y
  · exact (a_score e _).symm.trans (congrArg (score B) he)
  · have hd := e.degree_eq (Fin.last j)
    rw [he] at hd
    exact hd.symm
theorem reject_score_sound {B : Graph (j+1)} (ht : ScoreReject B) :
    ¬ (∀ i, B.degree i = B.degree (Fin.last j) → score B (Fin.last j) ≤ score B i) := by
  obtain ⟨i,he,hs⟩ := ht
  exact fun h => hs.not_ge (h _ he)
theorem level_check_sound {P : Reps j} {Q : Reps (j+1)} {part : ℕ → Prop}
    (hp : Exhausts P) (h : ClosedLevel P Q part) :
    ∀ B, LevelOK B → part (graphSize B) → Represents Q B := by
  intro H ho hs
  obtain ⟨B,⟨e⟩,hc,hb,hmin⟩ := extension_complete hp ho
  have he : graphSize H = graphSize B := e.card_edgeFinset_eq
  rcases h B hc (he ▸ hs) with hm | ht | ht | ⟨A,ha,⟨g⟩⟩
  · exact ⟨B,hm,⟨e.symm⟩⟩
  · obtain ⟨A,ha,hg,hsc,hd,hlt⟩ := reject_twin_sound ht
    exact (hlt.not_ge (hmin A ha hg hsc hd)).elim
  · exact (reject_score_sound ht hb).elim
  · exact ⟨A,ha,⟨g.trans e.symm⟩⟩
theorem tower_complete {Q : Reps j} (h : Tower j Q) : Exhausts Q := by
  induction j with
  | zero => simp [Tower] at h
  | succ n ih =>
    cases n with
    | zero =>
      rw [Tower] at h
      subst Q
      intro B _
      have he : B = ⊥ := by
        ext x y
        rw [show x = y by omega]
        simp
      subst B
      exact ⟨⊥,by simp,⟨Iso.refl⟩⟩
    | succ n =>
      rw [Tower] at h
      obtain ⟨P,hp,hc⟩ := h
      exact fun B hb => level_check_sound (ih hp) hc B hb trivial
theorem a_im {f : V → W} (hf : Function.Injective f) (x : V) (S : Finset V) :
    f x ∈ S.image f ↔ x ∈ S := by
  simp [Finset.mem_image,hf.eq_iff]
theorem a_mem_edge {f : V → W} (hf : Function.Injective f) (x : V) (e : Sym2 V) :
    f x ∈ e.map f ↔ x ∈ e := by
  simp [Sym2.mem_map,hf.eq_iff]
theorem a_surj {f : V → W} (hf : Function.Surjective f) :
    Function.Surjective (Sym2.map f) := by
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  exact ⟨s(x,y),rfl⟩
theorem a_inside {f : V → W} (hf : Function.Injective f) (S : Finset V) (e : Sym2 V) :
    Inside (S.image f) (e.map f) ↔ Inside S e := by
  unfold Inside
  rw [Sym2.isDiag_map hf]
  apply and_congr_right
  intro _
  constructor
  · exact fun h x hx => (a_im hf x S).mp (h _ ((a_mem_edge hf x e).mpr hx))
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hy
    exact Finset.mem_image_of_mem f (h x hx)
theorem a_missing {F : SimpleGraph W} (i : G ≃g F) (S : Finset V) (e : Sym2 V) :
    Missing F (S.image i) (e.map i) ↔ Missing G S e := by
  unfold Missing
  rw [a_inside i.injective,i.map_mem_edgeSet_iff]
theorem a_special {F : SimpleGraph W} (i : G ≃g F) (h : Special G S) :
    Special F (S.image i) := by
  rcases h with ⟨a,ha,he⟩ | ⟨T,ht,hc,hm⟩
  · left
    refine ⟨i a,Finset.mem_image_of_mem i ha,?_⟩
    intro e hin
    obtain ⟨e,rfl⟩ := a_surj i.surjective e
    rw [i.map_mem_edgeSet_iff,a_mem_edge i.injective]
    exact he e ((a_inside i.injective S e).mp hin)
  · right
    refine ⟨T.image i,Finset.image_mono i ht,(Finset.card_image_of_injective T i.injective).trans hc,?_⟩
    intro e
    obtain ⟨e,rfl⟩ := a_surj i.surjective e
    rw [a_missing i,a_inside i.injective,hm]
theorem a_eligible {F : SimpleGraph W} (i : G ≃g F) (h : Eligible G S) :
    Eligible F (S.image i) := by
  unfold Eligible
  rw [Finset.card_image_of_injective S i.injective]
  refine ⟨h.1,?_,?_,fun hh => a_special i (h.2.2.2 hh)⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [i.degree_eq]
    exact h.2.1 _ hy
  · intro x hx
    obtain ⟨y,rfl⟩ := i.surjective x
    rw [i.degree_eq]
    exact h.2.2.1 _ (fun hy => hx (Finset.mem_image_of_mem _ hy))
theorem a_uses {f : V → W} (hf : Function.Injective f) (w : List V) (e : Sym2 V) :
    Uses (w.map f) (e.map f) ↔ Uses w e := by
  unfold Uses
  rw [a_map_wrap]
  simp [List.mem_map,(Sym2.map.injective hf).eq_iff]
theorem a_both {f : V → W} (hf : Function.Injective f) (C : Words V) (e g : Sym2 V) :
    both (C.map (List.map f)) (e.map f) (g.map f) = both C e g := by
  unfold both
  induction C with
  | nil => rfl
  | cons w C ih =>
    simp only [List.map_cons,List.filter_cons,a_uses hf]
    split <;> simp only [List.length_cons,ih]
theorem a_hits {f : V → W} (hf : Function.Injective f) {e g : Sym2 V} (h : Hits C e g z) :
    Hits (C.map (List.map f)) (e.map f) (g.map f) (f z) := by
  obtain ⟨w,hw,hz,he⟩ := h
  exact ⟨w.map f,List.mem_map_of_mem hw,List.mem_map_of_mem hz,
    he.imp (a_uses hf w e).mpr (a_uses hf w g).mpr⟩
theorem a_get {V W : Type} {p : List V} {q : List W} {f : V → W} (h : q = p.map f)
    (i : Fin q.length) (k : Fin p.length) (he : i.val = k.val) :
    q.get i = f (p.get k) := by
  subst q
  simp only [List.get_eq_getElem,List.getElem_map,he]
theorem a_fan {f : V → W} (hf : Function.Injective f) (h : Fan C S) :
    Fan (C.map (List.map f)) (S.image f) := by
  obtain ⟨p,col,hn,hs,⟨a,ha,hea⟩,⟨b,hb,heb⟩,hu,hc⟩ := h
  have hl : (links (p.map f)).length = (links p).length := by
    rw [a_map_links,List.length_map]
  have hm : (C.map (List.map f)).length = C.length := List.length_map _
  have hp : (p.map f).length = p.length := List.length_map _
  let col' := fun i => (col (Fin.cast hl i)).cast hm.symm
  refine ⟨p.map f,col',hn.map hf,?_,
    ⟨f a,Finset.mem_image_of_mem _ ha,by simp [hea]⟩,
    ⟨f b,Finset.mem_image_of_mem _ hb,by simp [heb]⟩,?_,?_⟩
  · intro x hx
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp (hs hx')))
  · intro i
    rw [a_get (f := List.map f) (p := C) rfl (col' i) (col (Fin.cast hl i)) rfl,
      a_get (a_map_links f p) i (Fin.cast hl i) rfl]
    exact (a_uses hf _ _).mpr (hu _)
  · intro i k hik
    have eq : col' i = col' k ↔ col (Fin.cast hl i) = col (Fin.cast hl k) := by
      simp only [col',Fin.ext_iff,Fin.val_cast]
    rw [eq,hc _ _ hik]
    constructor
    · intro hh t ht hk
      rw [a_get (f := f) (p := p) rfl t (Fin.cast hp t) rfl,a_im hf]
      exact hh _ ht hk
    · intro hh t ht hk
      have hz := hh (Fin.cast hp.symm t) ht hk
      rw [a_get (f := f) (p := p) rfl _ t rfl,a_im hf] at hz
      exact hz
theorem a_pair {F : SimpleGraph W} (i : G ≃g F) {e g : Sym2 V}
    (h : PairOK F (e.map i) (g.map i)) : PairOK G e g := by
  refine ⟨i.map_mem_edgeSet_iff.mp h.1,i.map_mem_edgeSet_iff.mp h.2.1,?_⟩
  intro x hx hg
  exact h.2.2 (i x) ((a_mem_edge i.injective _ _).mpr hx)
    ((a_mem_edge i.injective _ _).mpr hg)
theorem a_fifth {F : SimpleGraph W} (i : G ≃g F) {e g : Sym2 V}
    (h : Fifth F (e.map i) (g.map i) (i z)) : Fifth G e g z := by
  refine ⟨mt (a_mem_edge i.injective _ _).mpr h.1,
    mt (a_mem_edge i.injective _ _).mpr h.2.1,?_⟩
  intro x hx
  rw [← i.degree_eq x]
  exact h.2.2 _ (fun he => hx (i.injective he))
theorem library_transport {F : SimpleGraph W} (iso : G ≃g F) (h : Library G) :
    Library F := by
  constructor
  · intro e g he
    obtain ⟨e,rfl⟩ := a_surj iso.surjective e
    obtain ⟨g,rfl⟩ := a_surj iso.surjective g
    obtain ⟨C,hc,hl⟩ := h.pair e g (a_pair iso he)
    refine ⟨_,cover_equiv iso hc,?_⟩
    rw [List.length_map,a_both iso.injective,← iso.card_eq]
    exact hl
  · intro e g z he hz
    obtain ⟨e,rfl⟩ := a_surj iso.surjective e
    obtain ⟨g,rfl⟩ := a_surj iso.surjective g
    obtain ⟨z,rfl⟩ := iso.surjective z
    obtain ⟨C,hc,hl,hh⟩ := h.fifth e g z (a_pair iso he) (a_fifth iso hz)
    refine ⟨_,cover_equiv iso hc,?_,a_hits iso.injective hh⟩
    rw [List.length_map,a_both iso.injective,← iso.card_eq]
    exact hl
  · intro S hs
    obtain ⟨C,hc,hl,hf⟩ := h.fan _ (a_eligible iso.symm hs)
    refine ⟨_,cover_equiv iso hc,?_,?_⟩
    · rw [List.length_map,← iso.card_eq]
      exact hl
    · have he : (S.image iso.symm).image iso = S := by
        ext x
        simp [Finset.image_image,Function.comp_def]
      have h' := a_fan iso.injective hf
      rw [he] at h'
      exact h'
end
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
theorem lstep (a b : V) (q : List V) :
    links (a::b::q) = s(a,b) :: links (b::q) := rfl
theorem ljoin (a b : V) (p q : List V) :
    links (a :: p ++ b :: q) = links (a :: p ++ [b]) ++ links (b :: q) := by
  induction p generalizing a with
  | nil => rfl
  | cons c p ih => exact congrArg (List.cons s(a,c)) (ih c)
theorem wjoin (a b : V) (p q : List V) :
    wrap (a :: p ++ b :: q) = links (a :: p ++ [b]) ++ links (b :: q ++ [a]) := by
  simpa only [wrap,List.take_succ_cons,List.take_zero,List.cons_append,List.append_assoc]
    using ljoin a b p (q ++ [a])
theorem wstep (a b : V) (q : List V) :
    wrap (a::b::q) = s(a,b) :: links (b :: q ++ [a]) := rfl
theorem lclose (a b : V) (q : List V) :
    wrap (a :: q ++ [b]) = links (a :: q ++ [b]) ++ [s(b,a)] := wjoin a b q []
theorem rotate_wrap (p : List V) (k : ℕ) : (wrap (p.rotate k)).Perm (wrap p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    cases p with
    | nil => simp
    | cons a p =>
      rw [List.rotate_cons_succ]
      apply (ih _).trans
      cases p with
      | nil => simp
      | cons b p =>
        rw [lclose,wstep]
        exact List.perm_append_comm
theorem lrev (a b : V) (p : List V) :
    links (b :: p.reverse ++ [a]) = (links (a :: p ++ [b])).reverse := by
  induction p generalizing a with
  | nil => simp [links, Sym2.eq_swap]
  | cons c p ih =>
    simp only [List.reverse_cons,List.cons_append,List.append_assoc,lstep,List.reverse_cons]
    rw [show s(a,c) = s(c,a) from Sym2.eq_swap]
    exact (ljoin b c p.reverse [a]).trans (congrArg (· ++ [s(c,a)]) (ih c))
theorem reverse_wrap (p : List V) : (wrap p.reverse).Perm (wrap p) := by
  cases p with
  | nil => exact .refl _
  | cons a p =>
    have hp : wrap ((a :: p).reverse.rotate p.length) = (wrap (a::p)).reverse := by
      rw [List.reverse_cons, ← List.length_reverse (as := p), List.rotate_append_length_eq]
      exact lrev a a p
    exact (CWork.rotate_wrap _ _).symm.trans (hp ▸ List.reverse_perm _)
theorem lm {p : List V} {e : Sym2 V} (h : e ∈ links p) {a : V} (ha : a ∈ e) : a ∈ p := by
  induction p with
  | nil => contradiction
  | cons b p ih =>
    cases p with
    | nil => contradiction
    | cons c p =>
      rw [lstep,List.mem_cons] at h
      rcases h with rfl|h
      · simp only [Sym2.mem_iff] at ha; simp; tauto
      exact List.mem_cons_of_mem _ (ih h)
theorem wm {e : Sym2 V} (h : Uses w e) {a : V} (ha : a ∈ e) : a ∈ w := by
  rcases List.mem_append.mp (lm h ha) with h|h
  · exact h
  exact List.mem_of_mem_take h
theorem firstRot (h : x ∈ w) : ∃ q k, x::q = w.rotate k := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  exact ⟨r++l,l.length,(List.rotate_append_length_eq l (x::r)).symm⟩
def Ring (p w : List V) := ∃ k, p = w.rotate k ∨ p = w.reverse.rotate k
theorem Ring.data {p : List V} (h : Ring p w) :
    p.Perm w ∧ (wrap p).Perm (wrap w) := by
  obtain ⟨k,rfl|rfl⟩ := h
  · exact ⟨List.rotate_perm .., CWork.rotate_wrap ..⟩
  exact ⟨(List.rotate_perm ..).trans (List.reverse_perm _),
    (CWork.rotate_wrap ..).trans (CWork.reverse_wrap _)⟩
theorem edgeRot (hw : 3 ≤ w.length ∧ w.Nodup) (h : Uses w s(x,y)) : ∃ q, Ring (x::y::q) w := by
  obtain ⟨q,k,hq⟩ := firstRot (wm h (Sym2.mem_iff.mpr (.inl rfl)))
  have hh : s(x,y) ∈ wrap (x::q) := by
    rw [hq]; exact (CWork.rotate_wrap ..).mem_iff.mpr h
  have hn : x ∉ q := (List.nodup_cons.mp (show (x::q).Nodup by rw [hq]; simpa using hw.2)).1
  have hl : 3 ≤ (x::q).length := by rw [hq,List.length_rotate]; exact hw.1
  cases q with
  | nil => contradiction
  | cons a q =>
    by_cases hax : a = y
    · subst a; exact ⟨q,k,.inl hq⟩
    have ht : s(x,y) ∈ links (a::q++[x]) := by
      rw [wstep,List.mem_cons] at hh
      exact hh.resolve_left (by simp; grind)
    obtain ⟨b,r,hr⟩ := List.exists_cons_of_ne_nil (show q.reverse ≠ [] by simp at hl ⊢; grind)
    have he : q = r.reverse ++ [b] := by rw [← List.reverse_reverse q,hr,List.reverse_cons]
    rw [he] at hn ht
    rw [← List.cons_append,List.append_assoc] at ht
    change s(x,y) ∈ links (a::r.reverse ++ b::[x]) at ht
    rw [ljoin,List.mem_append] at ht
    have hb : y = b := by
      rcases ht with ht|ht
      · exact False.elim (hn (lm ht (Sym2.mem_iff.mpr (.inl rfl))))
      simp [links] at ht
      grind
    subst b
    refine ⟨r ++ [a],w.length - k % w.length + (y :: r ++ [a]).length,.inr ?_⟩
    have he' := congrArg List.reverse hq
    rw [List.reverse_cons,List.reverse_cons,hr,List.reverse_rotate] at he'
    exact (List.rotate_append_length_eq (y :: r ++ [a]) [x]).symm.trans
      ((congrArg (fun t => t.rotate (y :: r ++ [a]).length) he').trans (List.rotate_rotate ..))
theorem followRing {a b : V} {p q : List V} (ha : (a :: q ++ [b]).Nodup)
    (hb : b ∉ a :: p) (hp : (a :: p).Nodup)
    (he : ∀ e ∈ links (a::p), e ∈ links (a::q++[b])) :
    ∃ t, (a::p) ++ t = a::q := by
  induction p generalizing a q with
  | nil => exact ⟨q,rfl⟩
  | cons c p ih =>
    have hu := he s(a,c) (by rw [lstep]; simp)
    cases q with
    | nil =>
      have : c = b := by simp [links] at hu; grind
      exact False.elim (hb (by simp [this]))
    | cons d q =>
      have hna := (List.nodup_cons.mp ha).1
      rw [List.cons_append,List.cons_append,lstep,List.mem_cons] at hu
      have hd : c = d := by
        rcases hu with hu|hu
        · simp at hu; grind
        exact False.elim (hna (lm hu (Sym2.mem_iff.mpr (.inl rfl))))
      subst d
      obtain ⟨t,ht⟩ := ih (List.nodup_cons.mp ha).2 (fun h => hb (.tail _ h))
        (List.nodup_cons.mp hp).2 (by
          intro e h
          have hu := he e (by rw [lstep]; exact .tail _ h)
          rw [List.cons_append,List.cons_append,lstep,List.mem_cons] at hu
          exact hu.resolve_left (by
            rintro rfl
            exact (List.nodup_cons.mp hp).1 (lm h (Sym2.mem_iff.mpr (.inl rfl)))))
      exact ⟨t,congrArg (a :: ·) ht⟩
theorem path_is_arc {p : List V} (hw : Valid G w) (hp : p.Nodup)
    (hl : 2 ≤ p.length) (he : ∀ e ∈ links p, Uses w e) : Arc p w := by
  match p with
  | [] | [_] => contradiction
  | a::b::p =>
    obtain ⟨q,hq⟩ := edgeRot ⟨hw.1,hw.2.1⟩ (he s(a,b) (by rw [lstep]; simp))
    have hn := hq.data.1.nodup_iff.mpr hw.2.1
    obtain ⟨t,ht⟩ := followRing (a := b) (b := a) (q := q)
      (List.nodup_append_comm.mp hn) (List.nodup_cons.mp hp).1 (List.nodup_cons.mp hp).2
      (by
        intro e h
        have hu := hq.data.2.mem_iff.mpr (he e (by rw [lstep]; exact .tail _ h))
        rw [wstep,List.mem_cons] at hu
        exact hu.resolve_left (by
          rintro rfl
          exact (List.nodup_cons.mp hp).1 (lm h (Sym2.mem_iff.mpr (.inl rfl)))))
    refine ⟨t,?_⟩
    rw [List.cons_append,ht]
    exact hq
theorem lnodup {p : List V} (hn : p.Nodup) : (links p).Nodup := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    cases p with
    | nil => exact .nil
    | cons b p =>
      rw [lstep,List.nodup_cons]
      exact ⟨fun h => (List.nodup_cons.mp hn).1 (lm h (Sym2.mem_iff.mpr (.inl rfl))),
        ih (List.nodup_cons.mp hn).2⟩
theorem noAcross {a b : V} {l : List V} (hl : l ≠ []) (hn : (a::l++[b]).Nodup) :
    s(a,b) ∉ links (a::l++[b]) := by
  cases l with
  | nil => contradiction
  | cons c l =>
    rw [List.cons_append,List.cons_append,lstep,List.mem_cons]
    rintro (h|h)
    · simp at hn h; grind
    exact (List.nodup_cons.mp hn).1 (lm h (Sym2.mem_iff.mpr (.inl rfl)))
theorem wnodup {p : List V} (hl : 3 ≤ p.length) (hn : p.Nodup) : (wrap p).Nodup := by
  match p with
  | [] | [_] => contradiction
  | a::b::p =>
    rw [wstep,List.nodup_cons,Sym2.eq_swap]
    have h : (b::p++[a]).Nodup := List.nodup_append_comm.mp hn
    exact ⟨noAcross (by intro hp; subst p; contradiction) h, lnodup h⟩
def Good (w : List V) := 3 ≤ w.length ∧ w.Nodup
def Clean (C : Words V) := ∀ w ∈ C, Good w
def tick (e f : Sym2 V) := if f = e then 1 else 0
def want (G : SimpleGraph V) (e : Sym2 V) := if e ∈ G.edgeSet then 2 else 0
theorem clean (hc : Cover G C) : Clean C :=
  fun w h => ⟨(hc.1 w h).1,(hc.1 w h).2.1⟩
theorem law (hc : Cover G C) (e : Sym2 V) : total C e = want G e := by
  unfold want
  split
  · exact hc.2 _ ‹_›
  · apply List.count_eq_zero.mpr
    intro h
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp h
    exact ‹e ∉ G.edgeSet› ( (hc.1 w hw).2.2 _ h)
theorem ofLaw (hg : Clean C) (he : ∀ e, total C e = want G e) : Cover G C := by
  refine ⟨fun p h => ⟨(hg p h).1,(hg p h).2,?_⟩,fun e h => by rw [he]; simp [want,h]⟩
  intro e hu
  have ht : 0 < total C e := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨p,h,hu⟩)
  rw [he] at ht
  by_contra hn
  simp [want,hn] at ht
theorem tcons (e : Sym2 V) (w : List V) (C : Words V) :
    total (w :: C) e = (wrap w).count e + total C e := by simp [total]
theorem tapp (e : Sym2 V) (C D : Words V) :
    total (C ++ D) e = total C e + total D e := by simp [total]
theorem cc {C : Words V} {w : List V} : Clean (w::C) ↔ Good w ∧ Clean C := by simp [Clean]
theorem co (e f : Sym2 V) (l : List (Sym2 V)) :
    (f::l).count e = tick e f + l.count e := by simp [tick,List.count_cons,add_comm]
theorem wcount (h : Good w) (e : Sym2 V) :
    (wrap w).count e = if Uses w e then 1 else 0 := by
  split
  · exact List.count_eq_one_of_mem (wnodup h.1 h.2) ‹_›
  exact List.count_eq_zero_of_not_mem ‹_›
theorem forceWant {f : Sym2 V} (h : ¬ f.IsDiag) (hn : f ∉ G.edgeSet) (e : Sym2 V) :
    want (force G {f}) e = want G e + 2 * tick e f := by
  by_cases he : f = e
  · subst e; simp [want,force,edgeSet_fromEdgeSet,Sym2.mem_diagSet,tick,h,hn]
  simp [want,force,edgeSet_fromEdgeSet,tick, he,Ne.symm he]
theorem cperm (hp : C.Perm D) (hc : Cover G C) : Cover G D := by
  refine ⟨fun p h => hc.1 _ (hp.mem_iff.mpr h),fun e h => ?_⟩
  rw [← hc.2 e h]
  exact (hp.flatMap_right wrap).symm.count_eq _
theorem select (h : w ∈ C) : ∃ D, C.Perm (w::D) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  exact ⟨a++b,List.perm_middle⟩
theorem lmap (g : V → W) (p : List V) :
    links (p.map g) = (links p).map (Sym2.map g) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => exact congrArg (List.cons s(g a,g b)) ih
theorem wmap (g : V → W) (p : List V) :
    wrap (p.map g) = (wrap p).map (Sym2.map g) := by
  simp only [wrap, ← List.map_take, ← List.map_append,lmap]
abbrev up (v : V) : Away v → V := Subtype.val
abbrev liftW (p : List (Away v)) := p.map (up v)
abbrev liftC (P : Words (Away v)) := P.map (List.map (up v))
abbrev liftE (f : Sym2 (Away v)) := f.map (up v)
abbrev sp (e : Sym2 V) (a : Away v) := tick e s(v,a.val)
def rays (S : Finset (Away v)) (e : Sym2 V) := ∑ a ∈ S, sp e a
theorem liftGood {p : List (Away v)} (h : Good p) : Good (liftW p) :=
  ⟨by simpa using h.1, (List.nodup_map_iff Subtype.val_injective).mpr h.2⟩
theorem awayFresh (p : List (Away v)) : v ∉ liftW p := by
  intro h
  obtain ⟨a,_,ha⟩ := List.mem_map.mp h
  exact a.property ha
theorem liftTotal (P : Words (Away v)) (f : Sym2 (Away v)) :
    total (liftC P) (liftE f) = total P f := by
  induction P with
  | nil => rfl
  | cons w P ih =>
    rw [show liftC (w::P) = liftW w :: liftC P from rfl,tcons,tcons,ih]
    unfold liftW liftE
    rw [wmap,List.count_map_of_injective _ _ (Sym2.map.injective Subtype.val_injective)]
theorem liftZero (P : Words (Away v)) (x : V) :
    total (liftC P) s(v,x) = 0 := by
  apply List.count_eq_zero.mpr
  intro h
  obtain ⟨w,hw,hu⟩ := List.mem_flatMap.mp h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
  exact awayFresh p (wm hu (Sym2.mem_iff.mpr (.inl rfl)))
theorem rayLift (S : Finset (Away v)) (f : Sym2 (Away v)) : rays S (liftE f) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have h : s(v,a.val) ≠ liftE f := by
    intro h
    have : v ∈ liftE f := h ▸ Sym2.mem_iff.mpr (.inl rfl)
    obtain ⟨b,_,hb⟩ := Sym2.mem_map.mp this
    exact b.property hb
  simp [sp,tick,h]
theorem rayHub (G : SimpleGraph V) (v x : V) :
    want G s(v,x) = 2 * rays (nbr G v) s(v,x) := by
  unfold rays
  by_cases h : G.Adj v x
  · let a : Away v := ⟨x,h.ne.symm⟩
    have ha : a ∈ nbr G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [want,mem_edgeSet,h,sp,tick,a]
    intro b _ hb
    have hbx : b.val ≠ x := fun h => hb (Subtype.ext h)
    simp [sp,tick,hbx,b.property]
  · rw [Finset.sum_eq_zero]
    · simp [want,mem_edgeSet,h]
    intro b hb
    have hbx : b.val ≠ x := fun h' => h (h' ▸ (Finset.mem_filter.mp hb).2)
    simp [sp,tick,hbx,b.property]
theorem hubLaw (G : SimpleGraph V) (v : V) {P : Words (Away v)}
    (hc : Cover (dropV G v) P) (e : Sym2 V) :
    want G e = total (liftC P) e + 2 * rays (nbr G v) e := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hx : x = v
    · subst x; rw [liftZero,zero_add,rayHub]
    by_cases hy : y = v
    · subst y; rw [Sym2.eq_swap,liftZero,zero_add,rayHub]
    let f : Sym2 (Away v) := s(⟨x,hx⟩,⟨y,hy⟩)
    change want G (liftE f) = total (liftC P) (liftE f) + 2 * rays (nbr G v) (liftE f)
    rw [liftTotal,law hc,rayLift,Nat.mul_zero,add_zero]
    simp [want,dropV,f,liftE,mem_edgeSet,up]
theorem awayTick (a b : Away v) (x : V) : tick s(v,x) s(a.val,b.val) = 0 := by
  simp [tick,a.property,b.property]
theorem liftTick (f g : Sym2 (Away v)) : tick (liftE f) (liftE g) = tick f g := by
  simp [tick,liftE,(Sym2.map.injective (show Function.Injective (up v) from Subtype.val_injective)).eq_iff]
theorem hubBonus {H : SimpleGraph (Away v)} {P : Words (Away v)}
    (hc : Cover H P) (b : Sym2 V → ℕ) (hz : ∀ x, b s(v,x) = 0)
    (hb : ∀ f, want H f = want (dropV G v) f + 2 * b (liftE f)) (e : Sym2 V) :
    want G e + 2 * b e = total (liftC P) e + 2 * rays (nbr G v) e := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hx : x = v
    · subst x; rw [liftZero,hz,rayHub]; omega
    by_cases hy : y = v
    · subst y; rw [Sym2.eq_swap,liftZero,hz,rayHub]; omega
    let f : Sym2 (Away v) := s(⟨x,hx⟩,⟨y,hy⟩)
    change want G (liftE f) + 2 * b (liftE f) = total (liftC P) (liftE f) + 2 * rays (nbr G v) (liftE f)
    rw [liftTotal,law hc,rayLift,hb,Nat.mul_zero,add_zero]
    simp [want,dropV,f,liftE,mem_edgeSet,up]
section
theorem llen (p : List V) : (links p).length = p.length - 1 := by
  simp [links,List.length_zipWith]
def Paint (C : Words V) (S : Finset V) (A : Finset (Fin C.length))
    (p : List V) (col : ℕ → Fin C.length) :=
  (∀ i (hi : i < (links p).length), col i ∈ A ∧ Uses (C.get (col i)) (links p)[i]) ∧
  ∀ i j, i < j → j < (links p).length → (col i = col j ↔
    ∀ k (hk : k < p.length), i < k → k ≤ j → p[k] ∉ S)
theorem fanPaint {p : List V} {c : Fin (links p).length → Fin C.length}
    (hf : FanPath C S p c) (hl : 2 ≤ p.length) :
    ∃ col, Paint C S Finset.univ p col := by
  let col := fun i => if h : i < (links p).length then c ⟨i,h⟩
    else c ⟨0, by rw [llen]; omega⟩
  refine ⟨col,fun i hi => ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simp only [col,dif_pos hi]; exact hf.2.2.2.2.1 ⟨i,hi⟩
  intro i j hij hj
  simp only [col,dif_pos (lt_trans hij hj),dif_pos hj]
  rw [hf.2.2.2.2.2 ⟨i,lt_trans hij hj⟩ ⟨j,hj⟩ hij]
  exact ⟨fun h k hk => h ⟨k,hk⟩, fun h k => h k k.isLt⟩
theorem firstMark (p : List V) (h : ∃ x ∈ p, x ∈ S) :
    ∃ m b t, p = m ++ b :: t ∧ b ∈ S ∧ ∀ x ∈ m, x ∉ S := by
  induction p with
  | nil => simp at h
  | cons x p ih =>
    by_cases hx : x ∈ S
    · exact ⟨[],x,p,rfl,hx,by simp⟩
    obtain ⟨m,b,t,rfl,hb,hm⟩ := ih (by simpa [hx] using h)
    exact ⟨x::m,b,t,rfl,hb,by simpa [hx] using hm⟩
variable {A : Finset (Fin C.length)} {col : ℕ → Fin C.length} {a b : V} {m t : List V}
theorem paintCut (h : Paint C S A (a::m ++ b::t) col)
    (hm : ∀ x ∈ m, x ∉ S) (hb : b ∈ S) :
    col 0 ∈ A ∧ (∀ e ∈ links (a::m++[b]), Uses (C.get (col 0)) e) ∧
    Paint C S (A.erase (col 0)) (b::t) (fun i => col (m.length + 1 + i)) := by
  have le : (links (a::m++[b])).length = m.length + 1 := by simp [llen]
  have lp : (links (a::m++b::t)).length = m.length + 1 + (links (b::t)).length := by
    rw [ljoin,List.length_append,le]
  refine ⟨(h.1 0 (by omega)).1,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have hh := (h.1 i (by omega)).2
    have heq : col 0 = col i := by
      by_cases hz : i = 0
      · rw [hz]
      apply (h.2 0 i (by omega) (by omega)).mpr
      rintro (_|k) hk hpos hki
      · omega
      rw [List.getElem_append_left (by simp;omega),List.getElem_cons_succ]
      exact hm _ (List.getElem_mem _)
    rw [heq]
    simpa only [ljoin a b m t,List.getElem_append_left hi] using hh
  · intro i hi
    have hi' : m.length + 1 + i < (links (a::m++b::t)).length := by omega
    have hh := h.1 _ hi'
    refine ⟨Finset.mem_erase.mpr ⟨?_,hh.1⟩,?_⟩
    · intro heq
      have hn := (h.2 0 _ (by omega) hi').mp heq.symm (m.length+1)
        (by simp) (by omega) (by omega)
      simp [List.getElem_append_right,hb] at hn
    have hh' := hh.2
    simpa only [ljoin a b m t,List.getElem_append_right (show (links (a::m++[b])).length ≤ m.length + 1 + i by omega),
      le,Nat.add_sub_cancel_left] using hh'
  intro i j hij hj
  dsimp
  rw [h.2 _ _ (by omega) (by omega)]
  constructor
  · intro hh k hk h1 h2
    have hn := hh (m.length+1+k) (by simp only [List.length_append,List.length_cons] at hk ⊢; omega) (by omega) (by omega)
    rw [List.getElem_append_right (by simp)] at hn
    simpa only [List.length_cons,Nat.add_sub_cancel_left] using hn
  intro hh k hk h1 h2
  rw [List.getElem_append_right (by simp;omega)]
  exact hh _ (by simp at hk ⊢;omega) (by simp;omega) (by simp;omega)
end
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
variable {P : Words (Away v)} {F : SimpleGraph (Away v)} {a b z : Away v}
    {m q : List (Away v)} {A : Finset (Fin P.length)}
theorem bypass {p : List (Away v)} (hw : Valid F p)
    (hn : (a::m++[b]).Nodup) (hu : ∀ e ∈ links (a::m++[b]), Uses p e) :
    ∃ w : List V, Good w ∧ ∀ e, (wrap w).count e + (links (liftW (a::m++[b]))).count e =
      (wrap (liftW p)).count e + sp e a + sp e b := by
  obtain ⟨q,hq⟩ := CWork.path_is_arc hw hn (by simp) hu
  have hr : Ring (a::m ++ b::q) p := by
    rw [List.append_assoc] at hq; exact hq
  have hd := hr.data.1.nodup_iff.mpr hw.2.1
  have hs : (a::b::q).Nodup := by
    rw [List.cons_append,List.nodup_cons] at hd
    exact List.nodup_cons.mpr ⟨fun h => hd.1 (List.mem_append_right _ h),
      (List.nodup_append.mp hd.2).2.1⟩
  have ht : (a.val::b.val::liftW q).Nodup := (List.nodup_map_iff Subtype.val_injective).mpr hs
  refine ⟨a.val::v::b.val::liftW q,⟨by simp,?_⟩,?_⟩
  · have hv := awayFresh (b::q)
    change v ∉ b.val :: liftW q at hv
    simp only [List.nodup_cons,List.mem_cons,not_or] at ht hv ⊢
    exact ⟨⟨a.property,ht.1⟩,hv,ht.2⟩
  intro e
  have he := (hr.data.2.map (Sym2.map (up v))).count_eq e
  rw [← wmap, ← wmap] at he
  unfold liftW
  rw [← he]
  simp only [List.map_append,List.map_cons,List.map_nil,up]
  rw [wjoin,wstep,List.cons_append,List.cons_append,lstep,co,co,List.count_append,
    show s(a.val,v) = s(v,a.val) from Sym2.eq_swap]
  unfold sp
  omega
def stock (P : Words (Away v)) (A : Finset (Fin P.length)) (e : Sym2 V) :=
  ∑ i ∈ A, (wrap (liftW (P.get i))).count e
theorem stockAll (P : Words (Away v)) (e : Sym2 V) :
    stock P Finset.univ e = total (liftC P) e := by
  induction P with
  | nil => simp [stock,total,liftC]
  | cons p P ih =>
    unfold stock at *
    refine (Fin.sum_univ_succ (n := P.length) (fun i => (wrap (liftW ((p :: P).get i))).count e)).trans ?_
    rw [show liftC (p::P) = liftW p :: liftC P from rfl,tcons,← ih]
    rfl
theorem useStock (hc : Cover F P) (A : Finset (Fin P.length)) :
    ∃ T, Clean T ∧ T.length = A.card ∧ ∀ e, total T e = stock P A e := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp [Clean],rfl,by simp [total,stock]⟩
  | @insert i A hi ih =>
    obtain ⟨T,ht,hl,he⟩ := ih
    exact ⟨liftW (P.get i)::T,cc.mpr ⟨liftGood (clean hc _ (List.get_mem ..)),ht⟩,
      by simp [hl,hi],fun e => by rw [tcons,he]; simp [stock,hi]⟩
theorem markSet {S : Finset (Away v)} (ha : a ∈ S) (hm : ∀ x ∈ m, x ∉ S)
    (hn : (a::m ++ b::q).Nodup) (e : Sym2 V) :
    rays ((a::m ++ b::q).toFinset ∩ S) e =
    sp e a + rays ((b::q).toFinset ∩ S) e := by
  have he : (a::m ++ b::q).toFinset ∩ S = insert a ((b::q).toFinset ∩ S) := by
    ext x
    simp only [Finset.mem_inter,List.mem_toFinset,List.mem_append,List.mem_cons,Finset.mem_insert]
    grind
  have h : a ∉ (b::q).toFinset ∩ S := by
    intro h
    apply (List.nodup_cons.mp hn).1
    exact List.mem_append_right _ (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
  rw [he,rays,Finset.sum_insert h]
  rfl
theorem lenInd {motive : List V → Prop} (q : List V)
    (ind : ∀ l, (∀ t : List V, t.length < l.length → motive t) → motive l) : motive q :=
  (measure (List.length (α := V))).wf.induction q ind
theorem paintReplace (hc : Cover F P) {S : Finset (Away v)} {col : ℕ → Fin P.length}
    (hn : (a::q).Nodup) (ha : a ∈ S) (hz : z ∈ S) (hl : (a::q).getLast? = some z)
    (hp : Paint P S A (a::q) col) :
    ∃ T, Clean T ∧ T.length = A.card ∧ ∀ e,
      total T e + (links (liftW (a::q))).count e + sp e a + sp e z =
      stock P A e + 2 * rays ((a::q).toFinset ∩ S) e := by
  induction q using lenInd generalizing a col A with
  | ind q ih =>
    by_cases hq : q = []
    · subst q
      simp at hl
      subst z
      obtain ⟨T,ht,hl,he⟩ := useStock hc A
      refine ⟨T,ht,hl,fun e => ?_⟩
      rw [he, show [a].toFinset ∩ S = {a} by ext; simp; grind]
      simp [rays,liftW,links]; omega
    rw [List.getLast?_cons_of_ne_nil hq] at hl
    have hz' : z ∈ q := by
      obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp hl
      simp
    obtain ⟨m,b,t,rfl,hb,hm⟩ := firstMark q ⟨z,hz',hz⟩
    have hn' : (a::m ++ b::t).Nodup := hn
    have hn1 : (a::m++[b]).Nodup := by
      have he : (a::m++[b]++t).Nodup := by rw [List.append_assoc]; exact hn
      exact (List.nodup_append.mp he).1
    obtain ⟨hi,hu,ht⟩ := paintCut hp hm hb
    obtain ⟨w,hw,he⟩ := bypass (hc.1 _ (List.get_mem ..)) hn1 hu
    have hlast : (b::t).getLast? = some z := by
      rw [List.getLast?_append,List.getLast?_cons] at hl
      rw [List.getLast?_cons]
      exact hl
    obtain ⟨T,hT,hL,hE⟩ := ih t (by simp;omega)
      (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1 hb hlast ht
    refine ⟨w::T,cc.mpr ⟨hw,hT⟩,?_,?_⟩
    · rw [List.length_cons,hL,Finset.card_erase_add_one hi]
    intro e
    have hs : stock P A e = (wrap (liftW (P.get (col 0)))).count e +
        stock P (A.erase (col 0)) e := (Finset.add_sum_erase _ _ hi).symm
    have hj : links (liftW (a::(m++b::t))) =
        links (liftW (a::m++[b])) ++ links (liftW (b::t)) := by
      unfold liftW
      rw [lmap,lmap,lmap]
      exact (congrArg (List.map (Sym2.map (up v))) (ljoin a b m t)).trans List.map_append
    have hmark := markSet ha hm hn' e
    rw [List.cons_append] at hmark
    rw [tcons,hs,hj,List.count_append,hmark]
    specialize he e
    specialize hE e
    omega
theorem closeGood {p : List (Away v)} (hn : p.Nodup) (hl : 2 ≤ p.length) :
    Good (v::liftW p) :=
  ⟨by simp [liftW]; omega, List.nodup_cons.mpr ⟨awayFresh _,(List.nodup_map_iff Subtype.val_injective).mpr hn⟩⟩
theorem closeCount (a z : Away v) (m : List (Away v)) (e : Sym2 V) :
    (wrap (v::liftW (a::m++[z]))).count e =
    (links (liftW (a::m++[z]))).count e + sp e a + sp e z := by
  simp only [liftW,List.map_append,List.map_cons,List.map_nil,up]
  rw [List.cons_append,wstep,co,← List.cons_append,List.append_assoc]
  have h := ljoin a.val z.val (m.map Subtype.val) [v]
  rw [show [z.val] ++ [v] = [z.val,v] from rfl,h,List.count_append]
  change _ + (_ + ([s(z.val,v)] : List (Sym2 V)).count e) = _
  rw [co,show s(z.val,v) = s(v,z.val) from Sym2.eq_swap,List.count_nil]
  unfold sp
  simp only [List.cons_append]
  omega
theorem path_insert {P : Words (Away v)} (hc : Cover (dropV G v) P)
    (hd : 2 ≤ (nbr G v).card) (hf : Fan P (nbr G v)) :
    ∃ T, Cover G T ∧ T.length = P.length + 1 := by
  obtain ⟨p,c,hf⟩ := hf
  have hl : 2 ≤ p.length := hd.trans ((Finset.card_le_card hf.2.1).trans (List.toFinset_card_le _))
  obtain ⟨col,hp⟩ := fanPaint hf hl
  obtain ⟨hn,hs,⟨a,ha,h1⟩,⟨z,hz,h2⟩,_⟩ := hf
  obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp h1
  obtain ⟨T,ht,hlen,he⟩ := paintReplace hc hn ha hz h2 hp
  refine ⟨(v::liftW (a::q))::T,ofLaw (cc.mpr ⟨closeGood hn hl,ht⟩) ?_,by simp [hlen]⟩
  intro e
  specialize he e
  rw [stockAll,Finset.inter_eq_right.mpr hs] at he
  rw [hubLaw G v hc,tcons,← he]
  have hq : q ≠ [] := by intro h; subst q; contradiction
  rw [List.getLast?_cons_of_ne_nil hq] at h2
  obtain ⟨m,rfl⟩ := List.getLast?_eq_some_iff.mp h2
  have h := closeCount a z m e
  rw [List.cons_append] at h
  rw [h]
  omega
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
section
theorem oneUse {e : Sym2 V} (h : 0 < total C e) : ∃ p ∈ C, Uses p e :=
  List.mem_flatMap.mp (List.count_pos_iff.mp h)
theorem countUse (hw : Good w) {e : Sym2 V} (h : Uses w e) : (wrap w).count e = 1 := by
  rw [wcount hw,if_pos h]
theorem freshByCount {e f : Sym2 V} (hc : Clean C)
    (he : total C e < total C f) : ∃ p ∈ C, Uses p f ∧ ¬ Uses p e := by
  by_contra! hn
  suffices total C f ≤ total C e by omega
  clear he
  induction C with
  | nil => exact Nat.le_refl _
  | cons p C ih =>
    have hh := cc.mp hc
    have hi := ih hh.2 (fun q h => hn q (.tail _ h))
    have h := hn p (.head _)
    rw [tcons,tcons,wcount hh.1,wcount hh.1]
    split_ifs <;> first | omega | tauto
theorem divWord (hw : Good w) (hu : Uses w s(x,y)) (hz : z ∉ w) :
    ∃ t, Good t ∧ t.Perm (z::w) ∧ ∀ e,
      (wrap t).count e + tick e s(x,y) = (wrap w).count e + tick e s(z,x) + tick e s(z,y) := by
  obtain ⟨q,hr⟩ := edgeRot hw hu
  have hp := (List.Perm.swap z x (y::q)).trans (List.Perm.cons z hr.data.1)
  refine ⟨x::z::y::q, ⟨by simp,hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz,hw.2⟩)⟩,hp,?_⟩
  intro e
  rw [← hr.data.2.count_eq e,wstep,wstep,List.cons_append,List.cons_append,lstep,
    co,co,co,show s(x,z) = s(z,x) from Sym2.eq_swap]
  omega
theorem chordWord (hw : Good w) (hne : x ≠ y) (hn : ¬ Uses w s(x,y))
    (hx : x ∈ w) (hy : y ∈ w) :
    ∃ l r, Good l ∧ Good r ∧ ∀ e,
      (wrap l).count e + (wrap r).count e = (wrap w).count e + 2 * tick e s(x,y) := by
  obtain ⟨p,k,hp⟩ := firstRot hx
  have hy' : y ∈ p := (List.mem_cons.mp (show y ∈ x::p by rw [hp];simpa using hy)).resolve_left hne.symm
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hy'
  have hr : Ring (x::l++y::r) w := ⟨k,.inl hp⟩
  obtain ⟨hd,he⟩ := hr.data
  have h1 : (x::l++[y]).Nodup := (List.nodup_append.mp
    (show (x::l++[y]++r).Nodup by rw [List.append_assoc]; exact hd.nodup_iff.mpr hw.2)).1
  have h2 : (y::r++[x]).Nodup := (List.nodup_append.mp
    (show (y::r++[x]++l).Nodup by rw [List.append_assoc]; exact List.nodup_append_comm.mp (hd.nodup_iff.mpr hw.2))).1
  have hn' : s(x,y) ∉ wrap (x::l++y::r) := fun h => hn (he.mem_iff.mp h)
  rw [wjoin,List.mem_append] at hn'
  have hl : l ≠ [] := by rintro rfl; exact hn' (.inl (.head _))
  have hrr : r ≠ [] := by rintro rfl; apply hn'; right; rw [Sym2.eq_swap]; exact .head _
  refine ⟨_,_,⟨by simp;grind,h1⟩,⟨by simp;grind,h2⟩,?_⟩
  intro e
  rw [← he.count_eq e,wjoin x y l r,lclose,lclose,show s(y,x) = s(x,y) from Sym2.eq_swap]
  simp only [List.count_append,co,List.count_nil]
  omega
theorem chord_split (hc : Cover G C) (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hw : ∃ p ∈ C, x ∈ p ∧ y ∈ p) :
    ∃ T, Cover (force G {s(x,y)}) T ∧ T.length = C.length + 1 := by
  obtain ⟨p,hp,hx,hy⟩ := hw
  have hh := clean hc _ hp
  have hu : ¬ Uses p s(x,y) := fun h => hn ((hc.1 _ hp).2.2 _ h)
  obtain ⟨l,r,hl,hr,he⟩ := chordWord hh hne hu hx hy
  obtain ⟨D,hD⟩ := select hp
  have h := cperm hD hc
  refine ⟨l::r::D, ofLaw (cc.mpr ⟨hl,cc.mpr ⟨hr,(cc.mp (clean h)).2⟩⟩) ?_,
    by rw [hD.length_eq]; simp⟩
  intro e
  rw [forceWant (Sym2.mk_isDiag_iff.not.mpr hne) (show s(x,y) ∉ G.edgeSet from hn),
    ← law h,tcons,tcons,tcons]
  specialize he e
  omega
variable {a b : Away v} {P : Words (Away v)} {p : List (Away v)}
theorem sdiv (hp : Good p) (hu : Uses p s(a,b)) :
    ∃ t, Good t ∧ t.Perm (v::liftW p) ∧ ∀ e, (wrap t).count e + tick e s(a.val,b.val) =
      (wrap (liftW p)).count e + sp e a + sp e b := by
  have h : Uses (liftW p) s(a.val,b.val) := by
    unfold Uses liftW
    rw [wmap]
    exact List.mem_map.mpr ⟨s(a,b),hu,rfl⟩
  exact divWord (liftGood hp) h (awayFresh _)
theorem hubSingle (ha : a ≠ b) (hn : ¬ (dropV G v).Adj a b)
    (hc : Cover (force (dropV G v) {s(a,b)}) P) (e : Sym2 V) :
    want G e + 2 * tick e s(a.val,b.val) = total (liftC P) e + 2 * rays (nbr G v) e := by
  apply hubBonus hc (fun e => tick e s(a.val,b.val)) (awayTick a b)
  intro f
  rw [forceWant (Sym2.mk_isDiag_iff.not.mpr ha) (show s(a,b) ∉ (dropV G v).edgeSet from hn)]
  rw [← liftTick (v := v)]
  rfl
theorem forceMem (G : SimpleGraph V) (h : x ≠ y) : s(x,y) ∈ (force G {s(x,y)}).edgeSet := by
  simp [mem_edgeSet,force,h]
theorem subMany (a b : Away v) (hc : Clean P) :
    ∃ T, Clean T ∧ T.length = P.length ∧ ∀ e,
      total T e + total P s(a,b) * tick e s(a.val,b.val) =
      total (liftC P) e + total P s(a,b) * (sp e a + sp e b) := by
  induction P with
  | nil => exact ⟨[],by simp [Clean],rfl,by simp [total,liftC]⟩
  | cons p P ih =>
    obtain ⟨hp,hc⟩ := cc.mp hc
    obtain ⟨T,ht,hl,he⟩ := ih hc
    by_cases hu : Uses p s(a,b)
    · obtain ⟨t,hg,_,hm⟩ := sdiv hp hu
      refine ⟨t::T,cc.mpr ⟨hg,ht⟩,by simp [hl],fun e => ?_⟩
      rw [show liftC (p::P) = liftW p::liftC P from rfl,tcons,tcons,tcons,countUse hp hu,
        Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul]
      specialize hm e
      specialize he e
      omega
    refine ⟨liftW p::T,cc.mpr ⟨liftGood hp,ht⟩,by simp [hl],fun e => ?_⟩
    rw [show liftC (p::P) = liftW p::liftC P from rfl,tcons,tcons,tcons,
      List.count_eq_zero_of_not_mem hu,zero_add]
    specialize he e
    omega
theorem subdivide_two {a b : Away v} (hne : a ≠ b) (hn : ¬ G.Adj a.val b.val)
    (ns : nbr G v = {a,b}) {P : Words (Away v)}
    (hc : Cover (force (dropV G v) {s(a,b)}) P) :
    ∃ T, Cover G T ∧ T.length = P.length := by
  obtain ⟨T,ht,hl,he⟩ := subMany a b (clean hc)
  refine ⟨T,ofLaw ht ?_,hl⟩
  intro e
  specialize he e
  rw [hc.2 _ (forceMem _ hne)] at he
  have h := hubSingle hne hn hc e
  rw [ns] at h
  simp [rays,hne] at h
  omega
end
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
variable {a b c d p q t : Away v} {P R : Words (Away v)} {u : List (Away v)}
theorem cleanPerm (h : P.Perm R) (hc : Clean P) : Clean R :=
  fun _ hw => hc _ (h.mem_iff.mpr hw)
theorem liftedPerm (h : P.Perm R) (e : Sym2 V) : total (liftC P) e = total (liftC R) e :=
  ((h.map (List.map (up v))).flatMap_right wrap).count_eq e
theorem ctPerm (h : C.Perm D) (e : Sym2 V) : total C e = total D e :=
  (h.flatMap_right wrap).count_eq e
theorem extraDiv (a b : Away v) (hc : Clean R)
    (ho : ∃ w ∈ R, Uses w s(t,q) ∧ ¬ Uses w s(a,b))
    (h : total R s(a,b) = 1) :
    ∃ T, Clean T ∧ T.length = R.length ∧ ∀ e,
      total T e + tick e s(a.val,b.val) + tick e s(t.val,q.val) =
      total (liftC R) e + sp e a + sp e b + sp e t + sp e q := by
  obtain ⟨w,hw,hu,hn⟩ := ho
  obtain ⟨D,hD⟩ := select hw
  obtain ⟨r,hr,_,he⟩ := sdiv (hc _ hw) hu
  rw [ctPerm hD,tcons,List.count_eq_zero_of_not_mem hn,zero_add] at h
  obtain ⟨T,ht,hl,hf⟩ := subMany a b (cc.mp (cleanPerm hD hc)).2
  refine ⟨r::T,cc.mpr ⟨hr,ht⟩,by rw [hD.length_eq]; simp [hl],fun e => ?_⟩
  specialize hf e
  rw [h,Nat.one_mul,Nat.one_mul] at hf
  rw [tcons,liftedPerm hD,show liftC (w::D) = liftW w :: liftC D from rfl,tcons]
  specialize he e
  omega
theorem cutFinish (h : FourRest G v a b c d)
    (hc : Cover (force (dropV G v) {s(a,b)}) P)
    (hp : P.Perm (u::R)) (hu : Uses u s(a,b))
    (he : (p = c ∧ q = d) ∨ (p = d ∧ q = c))
    (ho : ∃ w ∈ R, Uses w s(t,q) ∧ ¬ Uses w s(a,b))
    {l r : List V} (hl : Good l) (hr : Good r)
    (hn : q.val ∉ l) (ht : Uses l s(v,t.val))
    (hx : ∀ e, (wrap l).count e + (wrap r).count e + tick e s(a.val,b.val) =
        (wrap (liftW u)).count e + sp e a + sp e b + 2 * sp e p) :
    Budget G (P.length + 1) := by
  have hd := h.distinct
  simp at hd
  have hC := cperm hp hc
  obtain ⟨hU,hR⟩ := cc.mp (clean hC)
  have h1 := hC.2 _ (forceMem _ hd.1.1)
  rw [tcons,countUse hU hu] at h1
  obtain ⟨T,hT,hL,hE⟩ := extraDiv a b hR ho (by omega)
  obtain ⟨w,hw,_,hw'⟩ := divWord hl ht hn
  refine ⟨w::r::T,ofLaw (cc.mpr ⟨hw,cc.mpr ⟨hr,hT⟩⟩) ?_,by rw [hp.length_eq];simp [hL]⟩
  intro e
  have hy := hubSingle hd.1.1 h.missing hC e
  rw [h.neighbors,show liftC (u::R) = liftW u :: liftC R from rfl,tcons] at hy
  rw [show rays {a,b,c,d} e = sp e a + (sp e b + (sp e c + sp e d)) by
    simp [rays,hd.1.1,hd.1.2.1,hd.1.2.2,hd.2.1.1,hd.2.1.2,hd.2.2]] at hy
  specialize hw' e
  rw [show s(q.val,v) = s(v,q.val) from Sym2.eq_swap,
    show s(q.val,t.val) = s(t.val,q.val) from Sym2.eq_swap] at hw'
  specialize hx e
  specialize hE e
  rw [tcons,tcons]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold sp at * <;> omega
structure Parts (u : List (Away v)) (a b p : Away v) (l r : List V) : Prop where
  left : Good l
  right : Good r
  va : Uses l s(v,a.val)
  vb : Uses r s(v,b.val)
  vp : Uses l s(v,p.val)
  vp' : Uses r s(v,p.val)
  disj : ∀ q : Away v, q ≠ p → q.val ∈ l → q.val ∉ r
  noL : ∀ q : Away v, q ≠ b → q.val ∉ l → ¬ Uses u s(a,q)
  noR : ∀ q : Away v, q ≠ a → q.val ∉ r → ¬ Uses u s(b,q)
  counts : ∀ e, (wrap l).count e + (wrap r).count e + tick e s(a.val,b.val) =
      (wrap (liftW u)).count e + sp e a + sp e b + 2 * sp e p
theorem halfMem {l : List (Away v)} :
    q.val ∈ (v::liftW l) ↔ q ∈ l := by
  simp [liftW,up,q.property]
theorem halfEnds (a b : Away v) (l : List (Away v)) :
    Uses (v::liftW (a::l++[b])) s(v,a.val) ∧ Uses (v::liftW (a::l++[b])) s(v,b.val) := by
  simp only [Uses,liftW,List.map_append,List.map_cons,List.map_nil,up,List.cons_append]
  constructor
  · exact .head _
  rw [← List.cons_append,← List.cons_append,lclose,Sym2.eq_swap]
  simp
theorem partsAt {m n : List (Away v)} (hw : Good u)
    (hr : Ring (b::a::(m++p::n)) u) :
    Parts u a b p (v::liftW (a::m++[p])) (v::liftW (p::n++[b])) := by
  have hd := hr.data.1.nodup_iff.mpr hw.2
  have hb := (List.nodup_cons.mp hd).1
  have h : ((a::m) ++ p::n ++ [b]).Nodup := List.nodup_append_comm.mp hd
  have he : ((a::m) ++ [p] ++ n ++ [b]).Nodup := by rw [List.append_assoc (a::m) [p] n];exact h
  have hl := (List.nodup_append.mp (List.nodup_append.mp he).1).1
  rw [List.append_assoc] at h
  have hf := (List.nodup_append.mp h).2
  have h1 := (List.nodup_append.mp h).2.1
  obtain ⟨hla,hlp⟩ := halfEnds a p m
  obtain ⟨hrp,hrb⟩ := halfEnds p b n
  have hs : wrap (b::a::(m++p::n)) =
      s(b,a) :: (links (a::m++[p]) ++ links (p::n++[b])) := by
    rw [wstep,List.cons_append,List.append_assoc]
    exact congrArg (List.cons s(b,a)) (ljoin a p m (n++[b]))
  refine ⟨closeGood hl (by simp),closeGood h1 (by simp),hla,hrb,hlp,hrp,?_,?_,?_,?_⟩
  · intro q hq hL hR
    rw [halfMem,List.mem_append] at hL
    rw [halfMem] at hR
    have hm := hL.resolve_right (by simpa using hq)
    exact hf.2 q hm q hR rfl
  · intro q hq hL hu
    have hh := hr.data.2.mem_iff.mpr hu
    rw [hs,List.mem_cons,List.mem_append] at hh
    rcases hh with hh|hh|hh
    · simp at hh;grind
    · exact hL (halfMem.mpr (lm hh (Sym2.mem_iff.mpr (.inr rfl))))
    have hn : a ∈ p::n++[b] := lm hh (Sym2.mem_iff.mpr (.inl rfl))
    exact hf.2 a (.head _) a hn rfl
  · intro q hq hR hu
    have hh := hr.data.2.mem_iff.mpr hu
    rw [hs,List.mem_cons,List.mem_append] at hh
    rcases hh with hh|hh|hh
    · simp at hh;grind
    · have hn : b ∈ a::m++[p] := lm hh (Sym2.mem_iff.mpr (.inl rfl))
      simp at hn hb
      grind
    exact hR (halfMem.mpr (lm hh (Sym2.mem_iff.mpr (.inr rfl))))
  intro e
  have hc := (hr.data.2.map (Sym2.map (up v))).count_eq e
  rw [hs,← wmap,List.map_cons,List.map_append,← lmap,← lmap,co,List.count_append,
    show s(b,a) = s(a,b) from Sym2.eq_swap] at hc
  rw [closeCount,closeCount]
  change tick e s(a.val,b.val) + ((links (liftW (a::m++[p]))).count e +
    (links (liftW (p::n++[b]))).count e) = (wrap (liftW u)).count e at hc
  omega
theorem makeParts (hw : Good u) (hu : Uses u s(a,b)) (hp : p ∈ u) (hpa : p ≠ a) (hpb : p ≠ b) :
    ∃ l r, Parts u a b p l r := by
  rw [show s(a,b) = s(b,a) from Sym2.eq_swap] at hu
  obtain ⟨m,hr⟩ := edgeRot hw hu
  have h := hr.data.1.mem_iff.mpr hp
  simp [hpa,hpb] at h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  exact ⟨_,_,partsAt hw hr⟩
theorem outsideEdge (G : SimpleGraph V) {e f : Sym2 V} (hc : Cover G (w::C))
    (he : Uses w e) (hf : f ∈ G.edgeSet) (hn : ¬ Uses w f) :
    ∃ t ∈ C, Uses t f ∧ ¬ Uses t e := by
  have h1 := hc.2 e ((hc.1 _ (.head _)).2.2 e he)
  have h2 := hc.2 f hf
  obtain ⟨hw,hC⟩ := cc.mp (clean hc)
  rw [tcons,countUse hw he] at h1
  rw [tcons,List.count_eq_zero_of_not_mem hn] at h2
  exact freshByCount hC (by omega)
theorem cutLeft (h : FourRest G v a b c d)
    (hc : Cover (force (dropV G v) {s(a,b)}) P)
    (hp : P.Perm (u::R)) (hu : Uses u s(a,b))
    (he : (p = c ∧ q = d) ∨ (p = d ∧ q = c))
    (had : (dropV G v).Adj a q)
    {l r : List V} (hf : Parts u a b p l r) (hn : q.val ∉ l) :
    Budget G (P.length + 1) := by
  have hd := h.distinct
  simp at hd
  have ho := outsideEdge _ (cperm hp hc) hu
    (show s(a,q) ∈ (force (dropV G v) {s(a,b)}).edgeSet from Or.inl had)
    (hf.noL q (by grind) hn)
  exact cutFinish h hc hp hu he ho hf.left hf.right hn hf.va hf.counts
theorem four_both (h : FourRest G v a b c d)
    (hc : Cover (force (dropV G v) {s(a,b)}) P)
    (ht : ∀ p ∈ P, Uses p s(a,b) → Uses p s(c,d)) :
    Budget G (P.length + 1) := by
  have hd := h.distinct
  simp at hd
  obtain ⟨w,hw,hu⟩ := oneUse (show 0 < total P s(a,b) by rw [hc.2 _ (forceMem _ hd.1.1)]; decide)
  obtain ⟨R,hR⟩ := select hw
  have hg := clean hc _ hw
  have hcd := ht w hw hu
  have hcw := wm hcd (Sym2.mem_iff.mpr (.inl rfl))
  have hdw := wm hcd (Sym2.mem_iff.mpr (.inr rfl))
  rcases h.last with had|hbc
  · obtain ⟨m,hm⟩ := edgeRot hg (show Uses w s(b,a) by rw [Sym2.eq_swap];exact hu)
    have hcm := hm.data.1.mem_iff.mpr hcw
    simp at hcm
    obtain ⟨l,p,r,rfl,hp,hl⟩ := firstMark (S := {c,d}) m ⟨c,by grind,by simp⟩
    have hf := partsAt hg hm
    simp at hp
    rcases hp with rfl|rfl
    · apply cutLeft h hc hR hu (.inl ⟨rfl,rfl⟩) had hf
      rw [halfMem]
      simp at hl ⊢
      grind
    apply cutLeft h hc hR hu (.inr ⟨rfl,rfl⟩) h.ac hf
    rw [halfMem]
    simp at hl ⊢
    grind
  obtain ⟨l,r,hf⟩ := makeParts hg hu hdw (by grind) (by grind)
  by_cases hn : c.val ∉ l
  · exact cutLeft h hc hR hu (.inr ⟨rfl,rfl⟩) h.ac hf hn
  have hn' := hf.disj c (by grind) (not_not.mp hn)
  have ho := outsideEdge _ (cperm hR hc) hu
    (show s(b,c) ∈ (force (dropV G v) {s(a,b)}).edgeSet from Or.inl hbc)
    (hf.noR c (by grind) hn')
  exact cutFinish h hc hR hu (.inr ⟨rfl,rfl⟩) ho hf.right hf.left hn' hf.vb
    (fun e => by rw [add_comm ((wrap r).count e)]; exact hf.counts e)
theorem onOutside (h : FourRest G v a b c d)
    (hc : Cover (force (dropV G v) {s(a,b)}) P)
    (hp : P.Perm (u::R)) (hu : Uses u s(a,b)) (hpu : p ∈ u)
    (he : (p = c ∧ q = d) ∨ (p = d ∧ q = c))
    (ho : ∃ w ∈ R, Uses w s(p,q) ∧ ¬ Uses w s(a,b)) :
    Budget G (P.length + 1) := by
  have hd := h.distinct
  simp at hd
  obtain ⟨l,r,hf⟩ := makeParts (clean (cperm hp hc) _ (.head _)) hu hpu (by grind) (by grind)
  by_cases hn : q.val ∉ l
  · exact cutFinish h hc hp hu he ho hf.left hf.right hn hf.vp hf.counts
  have hr := hf.disj q (by grind) (not_not.mp hn)
  exact cutFinish h hc hp hu he ho hf.right hf.left hr hf.vp'
    (fun e => by rw [add_comm ((wrap r).count e)]; exact hf.counts e)
theorem four_outside (h : FourRest G v a b c d)
    (hc : Cover (force (dropV G v) {s(a,b)}) P)
    (ht : ∃ p ∈ P, Uses p s(a,b) ∧ (c ∈ p ∨ d ∈ p))
    (ho : ∃ p ∈ P, Uses p s(c,d) ∧ ¬ Uses p s(a,b)) :
    Budget G (P.length + 1) := by
  obtain ⟨u,hu,he,ht⟩ := ht
  obtain ⟨R,hR⟩ := select hu
  obtain ⟨w,hw,hf,hn⟩ := ho
  have hw' : w ∈ R := (List.mem_cons.mp (hR.mem_iff.mp hw)).resolve_left (by rintro rfl; contradiction)
  rcases ht with ht|ht
  · exact onOutside h hc hR he ht (.inl ⟨rfl,rfl⟩) ⟨w,hw',hf,hn⟩
  exact onOutside h hc hR he ht (.inr ⟨rfl,rfl⟩) ⟨w,hw',by rw [Sym2.eq_swap];exact hf,hn⟩
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
variable {a b c d : Away v} {P : Words (Away v)} {u : List (Away v)}
theorem detourWord (hw : Good u) (hu : Uses u s(a,b)) (hc : c ∉ u) (hd : d ∉ u) (hne : c ≠ d) :
    ∃ w : List V, Good w ∧ ∀ e, (wrap w).count e + tick e s(a.val,b.val) =
    (wrap (liftW u)).count e + sp e b + sp e d + tick e s(a.val,c.val) + tick e s(c.val,d.val) := by
  obtain ⟨m,hr⟩ := edgeRot hw hu
  have hn := hr.data.1.nodup_iff.mpr hw.2
  have hc' := hr.data.1.mem_iff.not.mpr hc
  have hd' := hr.data.1.mem_iff.not.mpr hd
  have h : (a::c::d::b::m).Nodup := by simp at hn hc' hd' ⊢; grind
  have ht : (a.val::c.val::d.val::b.val::liftW m).Nodup := (List.nodup_map_iff Subtype.val_injective).mpr h
  have hf : v ∉ b.val :: liftW m := awayFresh (b::m)
  refine ⟨a.val::c.val::d.val::v::b.val::liftW m, ⟨by simp,?_⟩,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,not_or] at ht hf ⊢
    have := a.property
    have := c.property
    have := d.property
    grind
  intro e
  have he := (hr.data.2.map (Sym2.map (up v))).count_eq e
  rw [← wmap,← wmap] at he
  change (wrap (a.val::b.val::liftW m)).count e = (wrap (liftW u)).count e at he
  rw [← he,wstep,wstep]
  simp only [List.cons_append,lstep,co,sp,show s(d.val,v) = s(v,d.val) from Sym2.eq_swap]
  omega
theorem four_miss (h : FourRest G v a b c d)
    (hc : Cover (force (dropV G v) {s(a,b)}) P)
    (hm : ∀ p ∈ P, Uses p s(a,b) → c ∉ p ∧ d ∉ p) :
    Budget G (P.length + 1) := by
  have hd := h.distinct
  simp at hd
  obtain ⟨w,hw,hu⟩ := oneUse (show 0 < total P s(a,b) by rw [hc.2 _ (forceMem _ hd.1.1)]; decide)
  obtain ⟨R,hR⟩ := select hw
  obtain ⟨hn,hk⟩ := hm _ hw hu
  have hC := cperm hR hc
  obtain ⟨x,hx,hxu,hxn⟩ := outsideEdge _ hC hu
    (show s(a,c) ∈ (force (dropV G v) {s(a,b)}).edgeSet from Or.inl h.ac)
    (fun h' => hn (wm h' (Sym2.mem_iff.mpr (.inr rfl))))
  obtain ⟨S,hS⟩ := select hx
  have hP := hR.trans (List.Perm.cons w hS)
  have hc' := cperm hP hc
  obtain ⟨hw',h'⟩ := cc.mp (clean hc')
  obtain ⟨hx',hS'⟩ := cc.mp h'
  have hab := hc'.2 _ (forceMem _ hd.1.1)
  rw [tcons,tcons,countUse hw' hu,List.count_eq_zero_of_not_mem hxn] at hab
  have hcd := hc'.2 s(c,d) (Or.inl h.cd)
  have hn' : ¬ Uses w s(c,d) := fun h' => hn (wm h' (Sym2.mem_iff.mpr (.inl rfl)))
  rw [tcons,tcons,List.count_eq_zero_of_not_mem hn',wcount hx'] at hcd
  obtain ⟨y,hy,hyu⟩ := oneUse (show 0 < total S s(c,d) by split at hcd <;> omega)
  have hyn : ¬ Uses y s(a,b) := fun h' => (hm y (hP.mem_iff.mpr (.tail _ (.tail _ hy))) h').1
    (wm hyu (Sym2.mem_iff.mpr (.inl rfl)))
  obtain ⟨T,hT,hL,hE⟩ := extraDiv a b hS' ⟨y,hy,hyu,hyn⟩ (by omega)
  obtain ⟨r,hr,_,he⟩ := sdiv hx' hxu
  obtain ⟨l,hl,hf⟩ := detourWord hw' hu hn hk hd.2.2
  refine ⟨l::r::T,ofLaw (cc.mpr ⟨hl,cc.mpr ⟨hr,hT⟩⟩) ?_,by rw [hP.length_eq];simp [hL]⟩
  intro e
  have hG := hubSingle hd.1.1 h.missing hc' e
  rw [h.neighbors,show liftC (w::x::S) = liftW w::liftW x::liftC S from rfl,tcons,tcons,
    show rays {a,b,c,d} e = sp e a + (sp e b + (sp e c + sp e d)) by
      simp [rays,hd.1.1,hd.1.2.1,hd.1.2.2,hd.2.1.1,hd.2.1.2,hd.2.2]] at hG
  specialize he e
  specialize hf e
  specialize hE e
  rw [tcons,tcons]
  omega
theorem linkAt {m : List V} (hu : s(x,y) ∈ links m) :
    ∃ l r, m = l ++ x :: y :: r ∨ m = l ++ y :: x :: r := by
  induction m with
  | nil => contradiction
  | cons a m ih =>
    cases m with
    | nil => contradiction
    | cons b m =>
      rw [lstep,List.mem_cons] at hu
      rcases hu with h|h
      · refine ⟨[],m,?_⟩
        simp only [Sym2.eq_iff] at h
        grind
      obtain ⟨l,r,h⟩ := ih h
      exact ⟨a::l,r,by simp only [List.cons_append];grind⟩
def Carry (v : V) (u : List (Away v)) (T : Words V) :=
  ∀ x ∈ u, ∃ w ∈ T, v ∈ w ∧ x.val ∈ w
def DoubleCut (u : List (Away v)) (a b c d : Away v) : Prop :=
  ∃ T, Clean T ∧ T.length = 2 ∧ Carry v u T ∧ ∀ e,
    total T e + tick e s(a.val,b.val) + tick e s(c.val,d.val) =
    (wrap (liftW u)).count e + (sp e a + sp e b) + (sp e c + sp e d)
theorem pairAt {m n : List (Away v)} (hw : Good u)
    (hr : Ring (b::a::(m++c::d::n)) u) : DoubleCut u a b c d := by
  have hd := hr.data.1.nodup_iff.mpr hw.2
  have h : ((a::m) ++ c::d::n ++ [b]).Nodup := List.nodup_append_comm.mp hd
  have hh : ((a::m++[c]) ++ (d::n++[b])).Nodup := by
    rw [List.append_assoc] at h
    rw [List.append_assoc];exact h
  obtain ⟨hl,ht,_⟩ := List.nodup_append.mp hh
  let l := v :: liftW (a::m++[c])
  let r := v :: liftW (d::n++[b])
  refine ⟨[l,r],cc.mpr ⟨closeGood hl (by simp),cc.mpr ⟨closeGood ht (by simp),by simp [Clean]⟩⟩,
    rfl,?_,?_⟩
  · intro x hx
    have hx' := hr.data.1.mem_iff.mpr hx
    by_cases h1 : x ∈ (a::m++[c])
    · exact ⟨l,.head _,.head _,halfMem.mpr h1⟩
    exact ⟨r,by simp,.head _,halfMem.mpr (by simp at hx' h1 ⊢; grind)⟩
  intro e
  have hs : wrap (b::a::(m++c::d::n)) =
      s(b,a) :: (links (a::m++[c]) ++ s(c,d)::links (d::n++[b])) := by
    rw [wstep,List.cons_append,List.append_assoc]
    exact congrArg (List.cons s(b,a)) (ljoin a c m (d::(n++[b])))
  have hc := (hr.data.2.map (Sym2.map (up v))).count_eq e
  rw [hs,← wmap,List.map_cons,List.map_append,List.map_cons,← lmap,← lmap,co,
      List.count_append,co,show s(b,a) = s(a,b) from Sym2.eq_swap] at hc
  change tick e s(a.val,b.val) + ((links (liftW (a::m++[c]))).count e +
    (tick e s(c.val,d.val) + (links (liftW (d::n++[b]))).count e)) =
    (wrap (liftW u)).count e at hc
  unfold l r
  rw [tcons,tcons,closeCount,closeCount,show total [] e = 0 from rfl]
  omega
theorem doubleCut (hw : Good u) (hu : Uses u s(a,b)) (hf : Uses u s(c,d))
    (hd : [a,b,c,d].Nodup) : DoubleCut u a b c d := by
  obtain ⟨m,hr⟩ := edgeRot hw (show Uses u s(b,a) by rw [Sym2.eq_swap];exact hu)
  have h := hr.data.2.mem_iff.mpr hf
  rw [wstep,List.mem_cons] at h
  simp at hd
  have hn : s(c,d) ≠ s(b,a) := by simp; grind
  obtain ⟨l,r,he⟩ := linkAt (h.resolve_left hn)
  have h1 : m = l.tail ++ c::d::r.dropLast ∨ m = l.tail ++ d::c::r.dropLast := by
    cases l with
    | nil => simp at he;grind
    | cons x l =>
      cases r using List.reverseRecOn with
      | nil =>
        rcases he with he|he <;> have hh := congrArg List.getLast? he <;> simp at hh <;> grind
      | append_singleton r y =>
        simp only [List.cons_append,List.cons.injEq] at he
        rcases he with he|he
        · left
          have hh : m ++ [b] = (l ++ c::d::r) ++ [y] := by simpa using he.2
          simpa only [List.dropLast_concat,List.tail_cons] using congrArg List.dropLast hh
        right
        have hh : m ++ [b] = (l ++ d::c::r) ++ [y] := by simpa using he.2
        simpa only [List.dropLast_concat,List.tail_cons] using congrArg List.dropLast hh
  rcases h1 with h1|h1
  · rw [h1] at hr; exact pairAt hw hr
  rw [h1] at hr
  obtain ⟨T,hT,hl,hC,he'⟩ := pairAt hw hr
  refine ⟨T,hT,hl,hC,fun e => ?_⟩
  rw [show s(c.val,d.val) = s(d.val,c.val) from Sym2.eq_swap,add_comm (sp e c)]
  exact he' e
theorem pairWord (hw : Good u) (hd : [a,b,c,d].Nodup) :
    ∃ T, Clean T ∧ T.length = 1 + (if Uses u s(a,b) ∧ Uses u s(c,d) then 1 else 0) ∧
      ((Uses u s(a,b) ∨ Uses u s(c,d)) → Carry v u T) ∧ ∀ e,
      total T e + (wrap u).count s(a,b) * tick e s(a.val,b.val) +
        (wrap u).count s(c,d) * tick e s(c.val,d.val) =
      (wrap (liftW u)).count e + (wrap u).count s(a,b) * (sp e a + sp e b) +
        (wrap u).count s(c,d) * (sp e c + sp e d) := by
  have carry {w} (hp : List.Perm w (v :: liftW u)) : Carry v u [w] := by
    intro x hx
    exact ⟨w,.head _,hp.mem_iff.mpr (.head _),
      hp.mem_iff.mpr (.tail _ (List.mem_map.mpr ⟨x,hx,rfl⟩))⟩
  by_cases he : Uses u s(a,b)
  · by_cases hf : Uses u s(c,d)
    · obtain ⟨T,hT,hl,hc,ht⟩ := doubleCut hw he hf hd
      refine ⟨T,hT,by simp [he,hf,hl],fun _ => hc,fun e => ?_⟩
      rw [countUse hw he,countUse hw hf,Nat.one_mul,Nat.one_mul,Nat.one_mul,Nat.one_mul]
      exact ht e
    obtain ⟨w,hg,hp,ht⟩ := sdiv hw he
    refine ⟨[w],cc.mpr ⟨hg,by simp [Clean]⟩,by simp [hf],fun _ => carry hp,fun e => ?_⟩
    simp only [countUse hw he,List.count_eq_zero_of_not_mem hf,tcons,show total [] e = 0 from rfl,
      Nat.zero_mul,Nat.one_mul,add_zero]
    rw [ht,add_assoc]
  by_cases hf : Uses u s(c,d)
  · obtain ⟨w,hg,hp,ht⟩ := sdiv hw hf
    refine ⟨[w],cc.mpr ⟨hg,by simp [Clean]⟩,by simp [he],fun _ => carry hp,fun e => ?_⟩
    simp only [countUse hw hf,List.count_eq_zero_of_not_mem he,tcons,show total [] e = 0 from rfl,
      Nat.zero_mul,Nat.one_mul,add_zero]
    rw [ht,add_assoc]
  exact ⟨[liftW u],cc.mpr ⟨liftGood hw,by simp [Clean]⟩,by simp [he],by tauto,
    fun e => by simp only [List.count_eq_zero_of_not_mem hf,List.count_eq_zero_of_not_mem he,
      tcons,show total [] e = 0 from rfl,Nat.zero_mul,add_zero]⟩
theorem pairAll (hc : Clean P) (hd : [a,b,c,d].Nodup) :
    ∃ T, Clean T ∧ T.length = P.length + both P s(a,b) s(c,d) ∧
      (∀ z, Hits P s(a,b) s(c,d) z → Joint T v z.val) ∧ ∀ e,
      total T e + total P s(a,b) * tick e s(a.val,b.val) +
        total P s(c,d) * tick e s(c.val,d.val) =
      total (liftC P) e + total P s(a,b) * (sp e a + sp e b) +
        total P s(c,d) * (sp e c + sp e d) := by
  induction P with
  | nil => exact ⟨[],by simp [Clean],rfl,by simp [Hits],by simp [total,liftC]⟩
  | cons p P ih =>
    obtain ⟨hp,hc⟩ := cc.mp hc
    obtain ⟨L,hL,hl,hj,he⟩ := pairWord hp hd
    obtain ⟨T,hT,ht,hk,hf⟩ := ih hc
    refine ⟨L++T,fun w h => (List.mem_append.mp h).elim (hL w) (hT w),?_,?_,?_⟩
    · rw [List.length_append,hl,ht]
      simp only [both,List.filter_cons,List.length_cons,decide_eq_true_eq]
      split <;> simp <;> omega
    · rintro z ⟨w,hw,hz,hu⟩
      rcases List.mem_cons.mp hw with rfl|hw
      · obtain ⟨r,hr,ha,hb⟩ := hj hu z hz
        exact ⟨r,List.mem_append_left _ hr,ha,hb⟩
      obtain ⟨r,hr,ha,hb⟩ := hk z ⟨w,hw,hz,hu⟩
      exact ⟨r,List.mem_append_right _ hr,ha,hb⟩
    intro e
    rw [tapp,show liftC (p::P) = liftW p::liftC P from rfl]
    simp only [tcons,Nat.add_mul]
    specialize he e
    specialize hf e
    omega
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
variable {a b c d : Away v} {P : Words (Away v)} {e f : Sym2 (Away v)}
theorem pairRep (e : Sym2 V) : ∃ a b, e = s(a,b) := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a,b,rfl⟩
theorem twoMembers (hm : TwoMissing G v e f) :
    e ∈ (paired G v e f).edgeSet ∧ f ∈ (paired G v e f).edgeSet ∧ e ≠ f := by
  have h1 := hm.1.1.1
  have h2 := hm.2.1.1.1
  refine ⟨by simp [paired,force,edgeSet_fromEdgeSet,Sym2.mem_diagSet,h1],
    by simp [paired,force,edgeSet_fromEdgeSet,Sym2.mem_diagSet,h2],?_⟩
  rintro rfl
  obtain ⟨x,y,rfl⟩ := pairRep e
  exact hm.2.2 x (Sym2.mem_iff.mpr (.inl rfl)) (Sym2.mem_iff.mpr (.inl rfl))
theorem pairWant (hm : TwoMissing G v e f) (g : Sym2 (Away v)) :
    want (paired G v e f) g = want (dropV G v) g + 2 * (tick g e + tick g f) := by
  obtain ⟨he,hf,hn⟩ := twoMembers hm
  by_cases h : g = e
  · subst g; simp [want,tick,he,hn.symm,hm.1.2]
  by_cases k : g = f
  · subst g; simp [want,tick,hf,hn,hm.2.1.2]
  simp [want,tick,h,Ne.symm h,k,Ne.symm k,paired,force,edgeSet_fromEdgeSet]
theorem disEnds (hm : TwoMissing G v s(a,b) s(c,d)) : [a,b,c,d].Nodup := by
  have h1 := hm.1.1.1
  have h2 := hm.2.1.1.1
  have h3 := hm.2.2 a (Sym2.mem_iff.mpr (.inl rfl))
  have h4 := hm.2.2 b (Sym2.mem_iff.mpr (.inr rfl))
  simp [Sym2.mem_iff] at h1 h2 h3 h4 ⊢
  tauto
theorem fourEnds (hm : TwoMissing G v e f) :
    ∃ S : Finset (Away v), S.card = 4 ∧ S ⊆ nbr G v ∧ ∀ x, x ∈ S ↔ Ends e f x := by
  obtain ⟨a,b,rfl⟩ := pairRep e
  obtain ⟨c,d,rfl⟩ := pairRep f
  have hd := disEnds hm
  simp at hd
  have hs (x : Away v) : x ∈ ({a,b,c,d} : Finset (Away v)) ↔ Ends s(a,b) s(c,d) x := by
    simp [Ends,Sym2.mem_iff,or_assoc]
  refine ⟨{a,b,c,d},by simp [hd.1.1,hd.1.2.1,hd.1.2.2,hd.2.1.1,hd.2.1.2,hd.2.2],?_,hs⟩
  exact fun x h => ((hs x).mp h).elim (hm.1.1.2 x) (hm.2.1.1.2 x)
theorem pairLift (hm : TwoMissing G v e f) (hc : Cover (paired G v e f) P)
    {S : Finset (Away v)} (hs : ∀ x, x ∈ S ↔ Ends e f x) :
    ∃ T, Clean T ∧ T.length = P.length + both P e f ∧ (∀ z, Hits P e f z → Joint T v z.val) ∧
      ∀ g, total T g + 2 * rays (nbr G v) g = want G g + 2 * rays S g := by
  obtain ⟨a,b,rfl⟩ := pairRep e
  obtain ⟨c,d,rfl⟩ := pairRep f
  have hd := disEnds hm
  obtain ⟨T,ht,hl,hj,he⟩ := pairAll (clean hc) hd
  obtain ⟨h1,h2,_⟩ := twoMembers hm
  have hS : S = {a,b,c,d} := by ext x; rw [hs]; simp [Ends,Sym2.mem_iff,or_assoc]
  refine ⟨T,ht,hl,hj,fun g => ?_⟩
  have hh := hubBonus (G := G) hc (fun g => tick g (liftE s(a,b)) + tick g (liftE s(c,d)))
    (fun x => by rw [show liftE s(a,b) = s(a.val,b.val) from rfl,show liftE s(c,d) = s(c.val,d.val) from rfl,
      awayTick,awayTick,add_zero]) (fun f => by rw [liftTick,liftTick]; exact pairWant hm f) g
  specialize he g
  rw [hc.2 _ h1,hc.2 _ h2] at he
  rw [show liftE s(a,b) = s(a.val,b.val) from rfl,show liftE s(c,d) = s(c.val,d.val) from rfl] at hh
  simp at hd
  rw [hS,show rays {a,b,c,d} g = sp g a + (sp g b + (sp g c + sp g d)) by
    simp [rays,hd.1.1,hd.1.2.1,hd.1.2.2,hd.2.1.1,hd.2.1.2,hd.2.2]]
  omega
theorem pair_split {e f : Sym2 (Away v)} (hm : TwoMissing G v e f)
    (hs : ∀ a, a ∈ nbr G v ↔ Ends e f a) {P : Words (Away v)}
    (hc : Cover (paired G v e f) P) :
    ∃ T, Cover G T ∧ T.length = P.length + both P e f := by
  obtain ⟨T,hT,hl,_,he⟩ := pairLift hm hc hs
  exact ⟨T,ofLaw hT (fun e => Nat.add_right_cancel (he e)),hl⟩
theorem pair_split_fifth {e f : Sym2 (Away v)} {a : Away v} (hm : TwoMissing G v e f)
    (ha : ¬ Ends e f a) (hs : ∀ b, b ∈ nbr G v ↔ Ends e f b ∨ b = a)
    {P : Words (Away v)} (hc : Cover (paired G v e f) P) (hh : Hits P e f a) :
    ∃ T, Cover G T ∧ T.length = P.length + both P e f + 1 := by
  obtain ⟨S,_,_,hS⟩ := fourEnds hm
  obtain ⟨T,hT,hl,hj,he⟩ := pairLift hm hc hS
  have hn : a ∉ S := (hS a).not.mpr ha
  have hN : nbr G v = insert a S := by ext x;rw [hs,Finset.mem_insert,hS,or_comm]
  have ht (g : Sym2 V) : total T g + 2 * sp g a = want G g := by
    specialize he g
    rw [hN,rays,Finset.sum_insert hn,← rays] at he
    omega
  obtain ⟨w,hw,hv,hz⟩ := hj a hh
  have hu : ¬ Uses w s(v,a.val) := by
    intro hu
    have hp : 0 < total T s(v,a.val) := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨w,hw,hu⟩)
    have h := ht s(v,a.val)
    simp [want,sp,tick] at h
    split at h <;> omega
  obtain ⟨l,r,h1,h2,h3⟩ := chordWord (hT _ hw) a.property.symm hu hv hz
  obtain ⟨R,hR⟩ := select hw
  refine ⟨l::r::R,ofLaw (cc.mpr ⟨h1,cc.mpr ⟨h2,fun p hp => hT p (hR.mem_iff.mpr (.tail _ hp))⟩⟩) ?_,
    by rw [← hl,hR.length_eq];simp⟩
  intro g
  rw [← ht,ctPerm hR,tcons,tcons,tcons]
  specialize h3 g
  unfold sp
  omega
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
section
theorem away_card (v : V) : Fintype.card (Away v) = Fintype.card V - 1 := by
  change Fintype.card {x // ¬ x = v} = _
  rw [Fintype.card_subtype_compl]
  simp
theorem memNbr {a : Away v} : a ∈ nbr G v ↔ G.Adj v a.val := by simp [nbr]
theorem nbr_card (G : SimpleGraph V) (v : V) : (nbr G v).card = G.degree v := by
  have h : (nbr G v).image (up v) = G.neighborFinset v := by
    ext x
    rw [Finset.mem_image,mem_neighborFinset]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact memNbr.mp ha
    intro hx
    exact ⟨⟨x,hx.ne.symm⟩,memNbr.mpr hx,rfl⟩
  rw [← card_neighborFinset_eq_degree,← h,Finset.card_image_of_injective _ Subtype.val_injective]
theorem nfMem {a b : V} : b ∈ G.neighborFinset a ↔ G.Adj a b := by simp
theorem dropDegree (G : SimpleGraph V) (v : V) (a : Away v) :
    (dropV G v).degree a = G.degree a.val - (if a ∈ nbr G v then 1 else 0) := by
  have h : ((dropV G v).neighborFinset a).image (up v) = (G.neighborFinset a.val).erase v := by
    ext x
    rw [Finset.mem_image,Finset.mem_erase,mem_neighborFinset]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,(nfMem (G := dropV G v)).mp hy⟩
    rintro ⟨h,hx⟩
    exact ⟨⟨x,h⟩,nfMem.mpr hx,rfl⟩
  rw [← card_neighborFinset_eq_degree,← Finset.card_image_of_injective _
    (show Function.Injective (up v) from Subtype.val_injective),h]
  by_cases hn : a ∈ nbr G v
  · rw [if_pos hn,Finset.card_erase_of_mem (nfMem.mpr (memNbr.mp hn).symm)]
    rfl
  rw [if_neg hn,Finset.erase_eq_of_notMem (by rw [mem_neighborFinset]; exact fun h => hn (memNbr.mpr h.symm))]
  rfl
theorem min_fan_degrees (hv : Minimum G v) (hd : 5 ≤ G.degree v)
    (hs : G.degree v = 5 → Special (dropV G v) (nbr G v)) :
    5 ≤ Fintype.card (Away v) ∧ (∀ a, 4 ≤ (dropV G v).degree a) ∧
      Eligible (dropV G v) (nbr G v) := by
  have hc := CWork.nbr_card G v
  have hl := Finset.card_le_univ (nbr G v)
  have h (a : Away v) : G.degree v - 1 ≤ (dropV G v).degree a := by
    rw [dropDegree]
    have := hv a.val
    split <;> omega
  refine ⟨by omega,fun a => le_trans (by omega) (h a),by omega,fun x _ => hc.symm ▸ h x,?_,?_⟩
  · intro a ha
    rw [dropDegree,if_neg ha,hc,Nat.sub_zero]
    exact hv a.val
  exact fun he => hs (hc ▸ he)
variable {e f : Sym2 (Away v)}
theorem gained (hm : TwoMissing G v e f) (a : Away v) (ha : Ends e f a) :
    (dropV G v).degree a < (paired G v e f).degree a := by
  obtain ⟨he,hf,_⟩ := twoMembers hm
  have hx : ∃ b, (paired G v e f).Adj a b ∧ ¬ (dropV G v).Adj a b := by
    rcases ha with ha|ha
    · obtain ⟨b,hb⟩ := Sym2.mem_iff_exists.mp ha
      exact ⟨b,(show s(a,b) ∈ (paired G v e f).edgeSet by rw [← hb];exact he),fun h => hm.1.2 (by rw [hb]; exact h)⟩
    obtain ⟨b,hb⟩ := Sym2.mem_iff_exists.mp ha
    exact ⟨b,(show s(a,b) ∈ (paired G v e f).edgeSet by rw [← hb];exact hf),fun h => hm.2.1.2 (by rw [hb]; exact h)⟩
  obtain ⟨b,hb,hb'⟩ := hx
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply Finset.card_lt_card
  refine ⟨fun x h => nfMem.mpr (Or.inl (nfMem.mp h)),?_⟩
  intro h
  exact hb' (nfMem.mp (h (nfMem.mpr hb)))
theorem pair_degrees {e f : Sym2 (Away v)} (hm : TwoMissing G v e f)
    (hv : Minimum G v) (hd : G.degree v = 4 ∨ G.degree v = 5) :
    5 ≤ Fintype.card (Away v) ∧ (∀ a, 4 ≤ (paired G v e f).degree a) ∧
    PairOK (paired G v e f) e f ∧
    ((∀ a, a ∈ nbr G v ↔ Ends e f a) ∨
      ∃ a, Fifth (paired G v e f) e f a ∧ ∀ b, b ∈ nbr G v ↔ Ends e f b ∨ b = a) := by
  obtain ⟨S,hS,hs,hs'⟩ := fourEnds hm
  obtain ⟨he,hf,_⟩ := twoMembers hm
  have hc := CWork.nbr_card G v
  have h (a : Away v) :
      4 ≤ (paired G v e f).degree a ∧ (a ∉ nbr G v ∨ Ends e f a → G.degree v ≤ (paired G v e f).degree a) := by
    have h1 := hv a.val
    have h2 : (dropV G v).degree a ≤ (paired G v e f).degree a := degree_le_of_le le_sup_left
    have h3 := dropDegree G v a
    have h4 := gained hm a
    have h5 : a ∈ nbr G v → G.degree v = 4 → Ends e f a := by
      intro ha hd
      rw [← hs',Finset.eq_of_subset_of_card_le hs (by omega)]
      exact ha
    split at h3 <;> grind
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  refine ⟨lt_of_le_of_lt (h x).1 ((paired G v e f).degree_lt_card_verts x),
    fun a => (h a).1,⟨he,hf,hm.2.2⟩,?_⟩
  rcases hd with hd|hd
  · have h' := Finset.eq_of_subset_of_card_le hs (by omega)
    exact .inl (by rw [← h'];exact hs')
  have h' : (nbr G v \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hs];omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h'
  have hz' (y : Away v) : y ∈ nbr G v ∧ y ∉ S ↔ y = z := by
    rw [← Finset.mem_sdiff,hz,Finset.mem_singleton]
  have hn : ¬ Ends e f z := (hs' z).not.mp ((hz' z).mpr rfl).2
  unfold Ends at hn
  refine .inr ⟨z,⟨fun h => hn (.inl h),fun h => hn (.inr h),?_⟩,?_⟩
  · intro a ha
    rw [← hd]
    exact (h a).2 (by rw [← hs']; have := hz' a;tauto)
  intro a
  rw [← hs',← hz']
  have := @hs a
  tauto
end
theorem twoAt (hw : Good w) (hx : x ∈ w) :
    ∃ a b, a ≠ b ∧ ∀ c, Uses w s(x,c) ↔ c = a ∨ c = b := by
  obtain ⟨r,k,hr⟩ := firstRot hx
  have hl : 3 ≤ (x::r).length := by rw [hr,List.length_rotate]; exact hw.1
  cases r with
  | nil => contradiction
  | cons a r =>
    cases r using List.reverseRecOn with
    | nil => contradiction
    | append_singleton r b =>
      have he : Ring (x::a::(r++[b])) w := ⟨k,.inl hr⟩
      have hd := he.data.1.nodup_iff.mpr hw.2
      have hn : x ∉ (a::r++[b]) := (List.nodup_cons.mp hd).1
      refine ⟨a,b,by simp at hd;tauto,fun c => ?_⟩
      unfold Uses
      rw [← he.data.2.mem_iff,wstep,← List.cons_append,List.append_assoc]
      change s(x,c) ∈ s(x,a) :: links (a::r++b::[x]) ↔ _
      have hu : s(x,c) ∉ links (a::r++[b]) := fun h => hn (lm h (Sym2.mem_iff.mpr (.inl rfl)))
      rw [ljoin,List.mem_cons,List.mem_append]
      rw [show links [b,x] = [s(b,x)] from rfl]
      simp;grind
theorem noThree (hw : Good w) (hab : x ≠ y) (hac : x ≠ z) (hbc : y ≠ z)
    (hx : Uses w s(v,x)) (hy : Uses w s(v,y)) (hz : Uses w s(v,z)) : False := by
  obtain ⟨a,b,_,h⟩ := twoAt hw (wm hx (Sym2.mem_iff.mpr (.inl rfl)))
  rw [h] at hx hy hz
  grind
theorem triangleOnly (hw : Good w) (hn : [x,y,z].Nodup)
    (hxy : Uses w s(x,y)) (hxz : Uses w s(x,z)) (hyz : Uses w s(y,z)) :
    ∀ t ∈ w, t = x ∨ t = y ∨ t = z := by
  have hvalid : Valid (⊤ : SimpleGraph V) w := by
    refine ⟨hw.1,hw.2,fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have h : a ≠ b := by
        obtain ⟨q,hq⟩ := edgeRot hw he
        have := hq.data.1.nodup_iff.mpr hw.2
        simp at this; tauto
      exact h
  obtain ⟨q,hq⟩ := CWork.path_is_arc (p := [x,y,z]) hvalid hn (by simp)
    (by rw [lstep,lstep]; simp only [List.mem_cons]; rintro e (rfl|rfl|h) <;> first | assumption | contradiction)
  have hr : Ring ([x,y,z]++q) w := hq
  have hq' : q = [] := by
    by_contra h
    have hd := hr.data.1.nodup_iff.mpr hw.2
    have hh := hr.data.2.mem_iff.mpr hxz
    change s(x,z) ∈ wrap (x::y::z::q) at hh
    rw [wstep,List.mem_cons,List.cons_append,List.cons_append,lstep,List.mem_cons] at hh
    have hd' : (z::q++[x]).Nodup := by
      simp at hd
      rw [List.nodup_append_comm]
      simp;tauto
    have hu := noAcross h hd'
    rw [show s(z,x) = s(x,z) from Sym2.eq_swap] at hu
    simp at hn
    rw [List.cons_append] at hu
    simp [hu] at hh
    grind
  intro t ht
  have := hr.data.1.mem_iff.mpr ht
  simpa [hq'] using this
theorem sumBool {I : Type} (s : Finset I) (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ s, if p i then 1 else 0 : ℕ) = (s.filter p).card := by
  rw [← Finset.sum_filter,Finset.card_eq_sum_ones]
theorem localDegree (hw : Valid G w) (a : V) :
    (∑ x ∈ G.neighborFinset a, (wrap w).count s(a,x)) = if a ∈ w then 2 else 0 := by
  have h : Good w := ⟨hw.1,hw.2.1⟩
  simp only [wcount h]
  rw [sumBool]
  by_cases ha : a ∈ w
  · obtain ⟨b,c,hbc,hu⟩ := twoAt h ha
    have he : (G.neighborFinset a).filter (fun x => Uses w s(a,x)) = {b,c} := by
      ext x
      rw [Finset.mem_filter,mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun h => (hu x).mp h.2,fun h => ⟨hw.2.2 _ ((hu _).mpr h),(hu x).mpr h⟩⟩
    rw [he,if_pos ha]
    simp [hbc]
  rw [if_neg ha,Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr (fun _ _ h => ha (wm h (Sym2.mem_iff.mpr (.inl rfl))))
theorem vertex_occurrences_eq_degree (hc : Cover G C) (a : V) :
    (C.filter (fun p => decide (a ∈ p))).length = G.degree a := by
  have sum (T : Words V) (h : ∀ w ∈ T, Valid G w) :
      (∑ x ∈ G.neighborFinset a, total T s(a,x)) =
      2 * (T.filter fun p => decide (a ∈ p)).length := by
    induction T with
    | nil => simp [total]
    | cons w T ih =>
      simp only [tcons,Finset.sum_add_distrib,localDegree (h _ (.head _)),
        ih (fun w hw => h _ (.tail _ hw)),List.filter_cons,decide_eq_true_eq]
      split <;> simp <;> omega
  have hs := sum C hc.1
  have he : (∑ x ∈ G.neighborFinset a, total C s(a,x)) = G.degree a * 2 := by
    calc
      _ = ∑ _x ∈ G.neighborFinset a, (2 : ℕ) := Finset.sum_congr rfl fun x hx =>
        hc.2 _ (by rw [mem_neighborFinset] at hx;exact hx)
      _ = _ := by simp
  omega
theorem indicesCount {I : Type} (l : List I) (p : I → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin l.length => p (l.get i))).card =
    (l.filter (fun a => decide (p a))).length := by
  rw [← sumBool]
  induction l with
  | nil => simp
  | cons a l ih =>
    refine (Fin.sum_univ_succ (n := l.length)
      (fun i => if p ((a::l).get i) then 1 else (0 : ℕ))).trans ?_
    change (if p a then 1 else 0) + (∑ i : Fin l.length, if p (l.get i) then 1 else 0) = _
    rw [ih,List.filter_cons]
    split <;> simp_all [add_comm]
def colors (C : Words V) (e : Sym2 V) : Finset (Fin C.length) :=
  Finset.univ.filter (fun i => Uses (C.get i) e)
theorem colorMem {e : Sym2 V} {i : Fin C.length} : i ∈ colors C e ↔ Uses (C.get i) e := by
  simp [colors]
theorem edgeCount (hc : Clean C) (e : Sym2 V) :
    (C.filter (fun w => decide (Uses w e))).length = total C e := by
  induction C with
  | nil => rfl
  | cons p C ih =>
    obtain ⟨hp,hc⟩ := cc.mp hc
    rw [tcons,wcount hp,← ih hc,List.filter_cons]
    simp only [decide_eq_true_eq]
    split <;> simp [add_comm]
theorem twoColors (hc : Cover G C) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (colors C e).card = 2 := by
  unfold colors
  rw [indicesCount C (fun w => Uses w e),edgeCount (clean hc),hc.2 e he]
theorem shareCard (C : Words V) (e f : Sym2 V) : (shared C e f).card = both C e f :=
  indicesCount C (fun w => Uses w e ∧ Uses w f)
theorem fifth_auto (hc : Cover G C) {e f : Sym2 V} (hp : PairOK G e f)
    (hn : Fintype.card V ≤ 9) (hk : C.length + both C e f ≤ Fintype.card V - 1)
    (hz : 5 ≤ G.degree z) : Hits C e f z := by
  by_contra hn'
  have h (T : Words V) (hT : ¬ Hits T e f z) :
      (T.filter (fun w => decide (Uses w e))).length +
      (T.filter (fun w => decide (Uses w f))).length +
      (T.filter (fun w => decide (z ∈ w))).length ≤ T.length + both T e f := by
    induction T with
    | nil => exact Nat.le_refl _
    | cons w T ih =>
      have hw : z ∈ w → ¬ (Uses w e ∨ Uses w f) := fun hh hu => hT ⟨w,.head _,hh,hu⟩
      specialize ih (by rintro ⟨p,hp,hz,he⟩;exact hT ⟨p,.tail _ hp,hz,he⟩)
      unfold both at *
      simp only [List.filter_cons,decide_eq_true_eq,List.length_cons]
      split_ifs <;> (try simp only [List.length_cons]) <;> first | omega | tauto
  have h' := h C hn'
  rw [edgeCount (clean hc),edgeCount (clean hc),hc.2 _ hp.1,hc.2 _ hp.2.1,
    CWork.vertex_occurrences_eq_degree hc] at h'
  omega
theorem pending_filter_spec {tables : List (Words V)} {e f : Sym2 V}
    (hn : Fintype.card V ≤ 9) (hm : ∀ a, 4 ≤ G.degree a)
    (ht : ∀ P ∈ tables, Cover G P ∧
      (P.length = Fintype.card V - 2 ∨ P.length = Fintype.card V - 1))
    (hp : PairOK G e f) (hd : f ∉ Pending G tables e) :
    ∃ P ∈ tables, P.length + both P e f ≤ Fintype.card V ∧
      ∀ z, Fifth G e f z → P.length + both P e f ≤ Fintype.card V - 1 ∧ Hits P e f z := by
  have hh : ∃ C ∈ tables, FastPass G C e f := by
    by_contra! h
    exact hd (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hp.2.1,hp.2.2,h⟩)
  obtain ⟨P,hp',h⟩ := hh
  obtain ⟨hc,hl⟩ := ht _ hp'
  have hb : both P e f ≤ 2 := by
    rw [← shareCard,← twoColors hc hp.1]
    exact Finset.card_le_card (fun i hi => colorMem.mpr (Finset.mem_filter.mp hi).2.1)
  have hn' : 4 < Fintype.card V := by
    obtain ⟨a,b,rfl⟩ := (show ∃ a b, e = s(a,b) by induction e using Sym2.ind;exact ⟨_,_,rfl⟩)
    exact lt_of_le_of_lt (hm a) (G.degree_lt_card_verts a)
  unfold FastPass at h
  simp only [shareCard] at h
  refine ⟨P,hp',by have := h.1;omega,fun z hz => ?_⟩
  obtain ⟨h1,h2⟩ := h.2 z hz
  have h3 : P.length + both P e f ≤ Fintype.card V - 1 := by split at h1 <;> omega
  refine ⟨h3,?_⟩
  by_cases h4 : G.degree z = 4
  · exact h2 h4
  exact CWork.fifth_auto hc hp hn h3 (by have := hm z;omega)
theorem repE (e : Sym2 V) : ∃ a b, e = s(a,b) := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a,b,rfl⟩
theorem insideMk : Inside S s(x,y) ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  simp [Inside,Sym2.mem_iff]
theorem missMk : Missing G S s(x,y) ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S ∧ ¬ G.Adj x y := by
  rw [Missing,insideMk,mem_edgeSet]
  tauto
theorem allMeet {e f : Sym2 V} (hn : ¬ HasPair G S)
    (he : Missing G S e) (hf : Missing G S f) : ∃ x ∈ e, x ∈ f := by
  by_contra! h
  exact hn ⟨e,f,he,hf,h⟩
theorem edgeAvoid (hn : ¬ HasPair G S) (he : Missing G S s(x,y))
    (h : ∃ f, Missing G S f ∧ x ∉ f) : ∃ z, z ≠ x ∧ Missing G S s(y,z) := by
  obtain ⟨f,hf,hx⟩ := h
  obtain ⟨u,hu,hu'⟩ := allMeet hn he hf
  have hy : y ∈ f := by rw [Sym2.mem_iff] at hu;grind
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hy
  exact ⟨z,by simp [Sym2.mem_iff] at hx;grind,hf⟩
theorem triangleMissing (hn : ¬ HasPair G S)
    (ha : Missing G S s(x,y)) (hb : Missing G S s(y,z)) (hc : Missing G S s(x,z)) :
    MinusTriangle G S := by
  have h1 := missMk.mp ha
  have h2 := missMk.mp hb
  have h3 := missMk.mp hc
  refine ⟨{x,y,z},by simp [Finset.insert_subset_iff,h1.2.1,h1.2.2.1,h2.2.2.1],
    by simp [h1.1,h2.1,h3.1],fun e => ?_⟩
  obtain ⟨a,b,rfl⟩ := repE e
  rw [insideMk]
  constructor
  · intro h
    have h4 := (missMk.mp h).1
    have hx := allMeet hn ha h
    have hy := allMeet hn hb h
    have hz := allMeet hn hc h
    simp only [Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] at hx hy hz ⊢
    grind
  simp only [Finset.mem_insert,Finset.mem_singleton]
  intro h
  have he : s(a,b) = s(x,y) ∨ s(a,b) = s(y,z) ∨ s(a,b) = s(x,z) := by
    simp only [Sym2.eq_iff]; grind
  exact he.elim (fun h => h.symm ▸ ha) (fun h => h.elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ hc))
theorem matching_or_star_or_triangle (hs : S.Nonempty) :
    HasPair G S ∨ (∃ a ∈ S, ∀ e, Missing G S e → a ∈ e) ∨ MinusTriangle G S := by
  by_cases hp : HasPair G S
  · exact .inl hp
  right
  by_cases h : ∃ a ∈ S, ∀ e, Missing G S e → a ∈ e
  · exact .inl h
  right
  push Not at h
  obtain ⟨u,hu⟩ := hs
  obtain ⟨e,he,_⟩ := h u hu
  obtain ⟨a,b,rfl⟩ := repE e
  have hh := missMk.mp he
  obtain ⟨c,hc,hbc⟩ := edgeAvoid hp he (h a hh.2.1)
  have he' : Missing G S s(b,a) := by rw [Sym2.eq_swap];exact he
  obtain ⟨d,hd,had⟩ := edgeAvoid hp he' (h b hh.2.2.1)
  obtain ⟨x,hx,hx'⟩ := allMeet hp hbc had
  rw [Sym2.mem_iff] at hx hx'
  have : d = c := by grind
  subst d
  exact triangleMissing hp he hbc had
theorem classify_noMatching (hs : S.Nonempty) (hm : ¬ HasPair G S) :
    Pendant G S ∨ Special G S := by
  rcases CWork.matching_or_star_or_triangle (G := G) hs with h|⟨a,ha,he⟩|h
  · contradiction
  · by_cases h : ∃ b ∈ S, G.Adj a b
    · exact .inl ⟨a,ha,h,he⟩
    refine .inr (.inl ⟨a,ha,fun e hi => ⟨fun hn => he _ ⟨hi,hn⟩,?_⟩⟩)
    intro hm ha'
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hm
    exact h ⟨b,(insideMk.mp hi).2.2,ha'⟩
  exact .inr (.inr h)
theorem isoAdj {a : V} (h : ∀ e, Inside S e → (e ∉ G.edgeSet ↔ a ∈ e))
    (hx : x ∈ S.erase a) (hy : y ∈ S.erase a) (hne : x ≠ y) : G.Adj x y := by
  by_contra hh
  have ht := (h _ (insideMk.mpr ⟨hne,(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hy).2⟩)).mp hh
  simp [Sym2.mem_iff] at ht
  simp at hx hy
  grind
theorem triAdj {T : Finset V} (h : ∀ e, Missing G S e ↔ Inside T e)
    (hx : x ∈ S \ T) (hy : y ∈ S) (hne : x ≠ y) : G.Adj x y := by
  by_contra hh
  exact (Finset.mem_sdiff.mp hx).2 (insideMk.mp ((h _).mp
    (missMk.mpr ⟨hne,(Finset.mem_sdiff.mp hx).1,hy,hh⟩))).2.1
theorem triRest {T : Finset V} (ht : T ⊆ S) (hc : T.card = 3) (hs : S.card = 5) :
    ∃ a b, a ≠ b ∧ a ∈ S \ T ∧ b ∈ S \ T ∧ S = insert a (insert b T) := by
  obtain ⟨a,b,hab,h⟩ := Finset.card_eq_two.mp
    (show (S \ T).card = 2 by rw [Finset.card_sdiff_of_subset ht,hs,hc])
  refine ⟨a,b,hab,by rw [h];simp,by rw [h];simp,?_⟩
  rw [← Finset.sdiff_union_of_subset ht, h]
  simp
theorem fan_sets_complete (hn : Fintype.card V ≤ 9) (hm : ∀ a, 4 ≤ G.degree a)
    (he : Eligible G S) : ListedFan G S := by
  obtain ⟨h5,hin,hout,hsp⟩ := he
  refine ⟨hout,?_⟩
  by_cases hc : S.card = 5
  · right
    refine ⟨hc,?_⟩
    rcases hsp hc with ⟨a,ha,h⟩|⟨T,ht,hc',h⟩
    · left
      have hsub : S ⊆ Finset.univ \ G.neighborFinset a := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        rw [mem_neighborFinset]
        intro he
        exact (h _ (insideMk.mpr ⟨he.ne,ha,hx⟩)).mpr (Sym2.mem_iff.mpr (.inl rfl)) he
      have hd : (Finset.univ \ G.neighborFinset a).card = Fintype.card V - G.degree a := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,card_neighborFinset_eq_degree]
      have := Finset.card_le_card hsub
      have h4 := hm a
      exact ⟨a,ha,by omega,Finset.eq_of_subset_of_card_le hsub (by omega),fun _ hx _ hy => isoAdj h hx hy⟩
    right
    obtain ⟨a,b,hab,ha,hb,hS⟩ := triRest ht hc' hc
    refine ⟨T,hc',?_,a,b,triAdj h ha (Finset.mem_sdiff.mp hb).1 hab,hS,?_⟩
    · intro x hx y hy hh
      exact ((h _).mpr (insideMk.mpr ⟨hh.ne,hx,hy⟩)).2 hh
    intro x hx
    exact ⟨triAdj h ha (ht hx) (by rintro rfl; exact (Finset.mem_sdiff.mp ha).2 hx),
      triAdj h hb (ht hx) (by rintro rfl; exact (Finset.mem_sdiff.mp hb).2 hx)⟩
  left
  refine ⟨by omega,fun a => ?_⟩
  by_cases ha : a ∈ S
  · exact hin a ha
  have := hout a ha
  omega
theorem restFour (hs : Special G S) (hc : S.card = 4) :
    ∃ a b c d, [a,b,c,d].Nodup ∧ S = {a,b,c,d} ∧ ¬ G.Adj a b ∧ G.Adj a c ∧ G.Adj c d ∧
      (G.Adj a d ∨ G.Adj b c) := by
  rcases hs with ⟨b,hb,h⟩|⟨T,ht,h3,h⟩
  · obtain ⟨a,c,d,hac,had,hcd,he⟩ := Finset.card_eq_three.mp
      (show (S.erase b).card = 3 by rw [Finset.card_erase_of_mem hb,hc])
    have ha' : a ∈ S.erase b := by rw [he];simp
    have hc' : c ∈ S.erase b := by rw [he];simp
    have hd' : d ∈ S.erase b := by rw [he];simp
    obtain ⟨hab,ha⟩ := Finset.mem_erase.mp ha'
    refine ⟨a,b,c,d,?_,?_,(h _ (insideMk.mpr ⟨hab,ha,hb⟩)).mpr (Sym2.mem_iff.mpr (.inr rfl)),
      isoAdj h ha' hc' hac,isoAdj h hc' hd' hcd,.inl (isoAdj h ha' hd' had)⟩
    · simp at hc' hd' ⊢;grind
    rw [← Finset.insert_erase hb,he,Finset.insert_comm b a]
  obtain ⟨c,hc'⟩ := Finset.card_eq_one.mp
    (show (S \ T).card = 1 by rw [Finset.card_sdiff_of_subset ht,hc,h3])
  obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := Finset.card_eq_three.mp h3
  have hcc : c ∈ S \ {a,b,d} := by rw [hc'];simp
  have hn := (Finset.mem_sdiff.mp hcc).2
  simp at hn
  have h1 := triAdj h hcc (ht (show a ∈ ({a,b,d} : Finset V) by simp)) (by grind)
  have h2 := triAdj h hcc (ht (show b ∈ ({a,b,d} : Finset V) by simp)) (by grind)
  have h4 := triAdj h hcc (ht (show d ∈ ({a,b,d} : Finset V) by simp)) (by grind)
  refine ⟨a,b,c,d,by simp;grind,?_,((h _).mpr (insideMk.mpr ⟨hab,by simp,by simp⟩)).2,
    h1.symm,h4,.inr h2.symm⟩
  rw [← Finset.sdiff_union_of_subset ht,hc']
  ext x; simp
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
variable {I : Type} [DecidableEq I] {A B E X Y Z : Finset I}
theorem choose2 (h : A.card = 2) (x : I) : ∃ y ∈ A, y ≠ x := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
  by_cases hax : a = x
  · exact ⟨b,by simp,hax ▸ hab.symm⟩
  exact ⟨a,by simp,hax⟩
theorem pickDiff (ha : A.card = 2) (hb : B.card = 2) (hne : A ≠ B) :
    ∃ x ∈ A, x ∉ B := by
  by_contra! h
  exact hne (Finset.eq_of_subset_of_card_le h (by omega))
theorem trio (ha : A.card = 2) (hb : B.card = 2) (he : E.card = 2)
    (hne : ¬ (A = B ∧ B = E)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ E, [a,b,c].Nodup := by
  by_cases h : A = B
  · obtain ⟨c,hc,hcb⟩ := pickDiff he hb (by grind)
    obtain ⟨a,b,hab,hB⟩ := Finset.card_eq_two.mp hb
    exact ⟨a,by simp [h,hB],b,by simp [hB],c,hc,by simp [hB] at hcb; simp; grind⟩
  obtain ⟨a,ha',han⟩ := pickDiff ha hb h
  obtain ⟨c,hc,hca⟩ := choose2 he a
  obtain ⟨b,hb',hbc⟩ := choose2 hb c
  exact ⟨a,ha',b,hb',c,hc,by simp;grind⟩
def Rainbow (A B X Y : Finset I) :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ x ∈ X, ∃ y ∈ Y, [a,b,x,y].Nodup
theorem blocked (ha : A.card = 2) (hb : B.card = 2)
    (hx : X.card = 2) (hy : Y.card = 2)
    (hd : ∀ i ∈ A, i ∉ B) (hn : ¬ Rainbow A B X Y) :
    (X = A ∧ Y = A) ∨ (X = B ∧ Y = B) := by
  have forceSame : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → A = {x,y} ∨ B = {x,y} := by
    intro x h1 y h2 hxy
    by_contra! h
    have hc : ({x,y} : Finset I).card = 2 := by simp [hxy]
    obtain ⟨a,hA,ha'⟩ := pickDiff ha hc h.1
    obtain ⟨b,hB,hb'⟩ := pickDiff hb hc h.2
    exact hn ⟨a,hA,b,hB,x,h1,y,h2,by simp at ha' hb'; simp; grind⟩
  obtain ⟨x,h1⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y,h2,hyx⟩ := choose2 hy x
  have hsub (D F : Finset I) (hD : D = {x,y}) (hF : ∀ i ∈ D, i ∉ F)
      (hor : A = D ∧ B = F ∨ A = F ∧ B = D) : X = D ∧ Y = D := by
    have hfx := hF x (by simp [hD])
    have hfy := hF y (by simp [hD])
    have hc : D.card = 2 := by grind
    constructor
    · apply Finset.eq_of_subset_of_card_le _ (by omega)
      intro u hu
      by_cases h : u = y
      · simp [h,hD]
      have ht := forceSame u hu y h2 h
      grind
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro u hu
    by_cases h : x = u
    · simp [← h,hD]
    have ht := forceSame x h1 u hu h
    grind
  rcases forceSame x h1 y h2 hyx.symm with h|h
  · exact .inl (hsub A B h hd (by simp))
  exact .inr (hsub B A h (fun i hi hi' => hd i hi' hi) (by simp))
theorem freeSpoke (ha : A.card = 2)
    (h : ∀ i ∈ A, (i ∈ B → i ∉ X ∧ i ∉ Y) ∧ (i ∈ X → i ∉ Y)) :
    (∀ i ∈ A, i ∉ B) ∨ (∀ i ∈ A, i ∉ X) ∨ (∀ i ∈ A, i ∉ Y) := by
  by_contra! hn
  obtain ⟨a,b,_,he⟩ := Finset.card_eq_two.mp ha
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩,⟨w,hw,hw'⟩⟩ := hn
  have h1 := h u hu
  have h2 := h v hv
  simp [he] at hu hv hw
  grind
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
variable {I : Type} [DecidableEq I] {A B D E X Y Z : Finset I}
def NoTri (A B X Y : Finset I) := ∀ i ∈ A, i ∈ B → i ∈ X → i ∉ Y
def NoTrip (A B X : Finset I) := ∀ i ∈ A, i ∈ B → i ∉ X
theorem twoPaths (ha : A.card = 2) (hb : B.card = 2)
    (hx : X.card = 2) (hy : Y.card = 2) (hz : Z.card = 2)
    (hd : ∀ i ∈ A, i ∉ B) (ht : NoTri A X Y Z) (hn : NoTrip B X Z) :
    Rainbow A B X Y ∨ Rainbow A B Z Y := by
  by_contra! h
  have h1 := blocked ha hb hx hy hd h.1
  have h2 := blocked ha hb hz hy hd h.2
  obtain ⟨a,ha'⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb'⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  unfold NoTri at ht
  unfold NoTrip at hn
  grind
theorem sixPaths (ha : A.card = 2) (hb : B.card = 2) (hd : D.card = 2) (he : E.card = 2)
    (hx : X.card = 2) (hy : Y.card = 2) (hz : Z.card = 2)
    (habd : NoTrip A B D) (habe : NoTrip A B E) (hade : NoTrip A D E)
    (hb' : NoTrip B X Z) (hd' : NoTrip D X Y) (he' : NoTrip E Y Z)
    (ht : NoTri A X Y Z) :
    (Rainbow A B X Y ∨ Rainbow A B Z Y) ∨
    (Rainbow A D X Z ∨ Rainbow A D Y Z) ∨
    (Rainbow A E Y X ∨ Rainbow A E Z X) := by
  rcases freeSpoke (B := B) (X := D) (Y := E) ha
    (fun i hi => ⟨fun h => ⟨habd i hi h,habe i hi h⟩,hade i hi⟩) with h|h|h
  · exact .inl (twoPaths ha hb hx hy hz h ht hb')
  · exact .inr (.inl (twoPaths ha hd hx hz hy h (fun i a x z y => ht i a x y z) hd'))
  exact .inr (.inr (twoPaths ha he hy hx hz h (fun i a y x => ht i a x y) he'))
end CWork
namespace CWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
theorem directFan {p : List V} {l : List (Fin C.length)} (hp : p.Nodup) (hl : l.Nodup)
    (hn : p ≠ []) (hs : S = p.toFinset)
    (hr : List.Forall₂ (fun i e => i ∈ colors C e) l (links p)) : Fan C S := by
  subst S
  let col := fun i : Fin (links p).length => l.get (i.cast hr.length_eq.symm)
  have hh : ∀ i : Fin p.length, p.get i ∈ p.toFinset := fun i => List.mem_toFinset.mpr (List.get_mem ..)
  refine ⟨p,col,hp,Finset.Subset.refl _,⟨p.head hn,List.mem_toFinset.mpr (List.head_mem hn),
    List.head?_eq_some_head hn⟩,⟨p.getLast hn,List.mem_toFinset.mpr (List.getLast_mem hn),
    List.getLast?_eq_some_getLast hn⟩,?_,?_⟩
  · intro i
    exact colorMem.mp (hr.get (i.cast hr.length_eq.symm).isLt i.isLt)
  intro i j hij
  constructor
  · intro h
    have he := congrArg Fin.val (List.nodup_iff_injective_get.mp hl h)
    exact False.elim ((Nat.ne_of_lt hij) he)
  intro h
  have h1 := j.isLt
  have he := llen p
  exact False.elim (h ⟨j.val,by omega⟩ hij (le_refl _) (hh _))
theorem two_edge_fan (hc : Cover G C) (h : G.Adj x y) (h' : G.Adj y z) (hne : x ≠ z) :
    Fan C {x,y,z} := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (colors C s(x,y)).card by rw [twoColors hc h];decide)
  obtain ⟨j,hj,hij⟩ := choose2 (twoColors hc (show s(y,z) ∈ G.edgeSet from h')) i
  exact directFan (p := [x,y,z]) (l := [i,j]) (by simp [h.ne,h'.ne,hne]) (by simp [hij.symm])
    (by simp) (by simp) (.cons hi (.cons hj .nil))
theorem pendantRest (h : Pendant G S) :
    ∃ x y, x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧
      ∀ a ∈ S, a ≠ x → ∀ b ∈ S, b ≠ x → a ≠ b → G.Adj a b := by
  obtain ⟨x,hx,⟨y,hy,h⟩,he⟩ := h
  refine ⟨x,y,hx,hy,h,?_⟩
  intro a ha hax b hb hbx hab
  by_contra hn
  have := he _ (missMk.mpr ⟨hab,ha,hb,hn⟩)
  rw [Sym2.mem_iff] at this
  grind
theorem triFan {x y z t : V} (hc : Cover G C)
    (hn : [x,y,z,t].Nodup) (hs : S = {x,y,z,t})
    (h : G.Adj x y) (h1 : G.Adj y z) (h2 : G.Adj z t)
    (hne : ¬ (colors C s(x,y) = colors C s(y,z) ∧ colors C s(y,z) = colors C s(z,t))) :
    Fan C S := by
  obtain ⟨a,ha,b,hb,c,hc',hd⟩ := trio
    (twoColors hc (show s(x,y) ∈ G.edgeSet from h))
    (twoColors hc (show s(y,z) ∈ G.edgeSet from h1))
    (twoColors hc (show s(z,t) ∈ G.edgeSet from h2)) hne
  exact directFan hn hd (by simp) (by simp [hs]) (.cons ha (.cons hb (.cons hc' .nil)))
theorem colorTriple (hc : Cover G C) (hn : [x,y,z].Nodup) :
    NoTrip (colors C s(v,x)) (colors C s(v,y)) (colors C s(v,z)) := by
  intro i hi hj hk
  simp at hn
  exact noThree (clean hc _ (List.get_mem ..)) hn.1.1 hn.1.2 hn.2
    (colorMem.mp hi) (colorMem.mp hj) (colorMem.mp hk)
theorem takeTwo (h : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    let R := (S.erase x).erase y
    R.card = S.card - 2 ∧ S = insert x (insert y R) ∧ ∀ z ∈ R, z ∈ S ∧ z ≠ x ∧ z ≠ y := by
  have hy' := Finset.mem_erase.mpr ⟨h.ne.symm,hy⟩
  dsimp only
  rw [Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx,
    Finset.insert_erase hy',Finset.insert_erase hx]
  exact ⟨by omega,rfl,fun a ha => by simp at ha;tauto⟩
theorem twoSmall (hc : Cover G C) (h : G.Adj x y) : (colors C s(x,y)).card = 2 :=
  twoColors hc h
theorem pendantK3_fan (hc : Cover G C) (hs : S.card = 4) (hp : Pendant G S) :
    Fan C S := by
  obtain ⟨x,y,hx,hy,h,hr⟩ := pendantRest hp
  obtain ⟨hl,he,hn⟩ := takeTwo h hx hy
  obtain ⟨z,t,hzt,ht⟩ := Finset.card_eq_two.mp (show ((S.erase x).erase y).card = 2 by omega)
  rw [ht] at he hn
  obtain ⟨hz,hzx,hzy⟩ := hn z (by simp)
  obtain ⟨ht',htx,hty⟩ := hn t (by simp)
  have hx' := h.ne
  have h1 := hr y hy hx'.symm z hz hzx hzy.symm
  have h2 := hr z hz hzx t ht' htx hzt
  have h3 := hr y hy hx'.symm t ht' htx hty.symm
  by_cases heq : colors C s(x,y) = colors C s(y,z) ∧ colors C s(y,z) = colors C s(z,t)
  · apply triFan hc (show [x,y,t,z].Nodup by simp;grind)
      (by rw [he,Finset.pair_comm z t]) h h3 h2.symm
    rintro ⟨h4,_⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (colors C s(x,y)).card by rw [twoSmall hc h]; decide)
    exact colorTriple (v := y) hc (show [x,z,t].Nodup by simp;grind) i
      (by rw [Sym2.eq_swap];exact hi) (heq.1 ▸ hi) (h4 ▸ hi)
  exact triFan hc (by simp;grind) he h h1 h2 heq
theorem rainbowFan {x y a b c : V} (hn : [x,y,a,b,c].Nodup) (hs : S = {x,y,a,b,c})
    (hr : Rainbow (colors C s(x,y)) (colors C s(y,a)) (colors C s(a,b)) (colors C s(b,c))) :
    Fan C S := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,hd⟩ := hr
  exact directFan hn hd (by simp) (by simp [hs]) (.cons hi (.cons hj (.cons hk (.cons hl .nil))))
theorem pendantK4_fan (hc : Cover G C) (hl : C.length ≤ 8) (hs : S.card = 5)
    (hp : Pendant G S) : Fan C S := by
  obtain ⟨x,y,hx,hy,h,hr⟩ := pendantRest hp
  obtain ⟨hl',he,hn⟩ := takeTwo h hx hy
  obtain ⟨a,b,c,hab,hac,hbc,ht⟩ := Finset.card_eq_three.mp
    (show ((S.erase x).erase y).card = 3 by omega)
  rw [ht] at he hn
  obtain ⟨ha,hax,hay⟩ := hn a (by simp)
  obtain ⟨hb,hbx,hby⟩ := hn b (by simp)
  obtain ⟨hc',hcx,hcy⟩ := hn c (by simp)
  have hxy := h.ne
  have htr : NoTri (colors C s(x,y)) (colors C s(a,b)) (colors C s(b,c)) (colors C s(a,c)) := by
    intro i hi hj hk hm
    have hu := triangleOnly (clean hc _ (List.get_mem ..)) (show [a,b,c].Nodup by simp [hab,hac,hbc])
      (colorMem.mp hj) (colorMem.mp hm) (colorMem.mp hk) x
      (wm (colorMem.mp hi) (Sym2.mem_iff.mpr (.inl rfl)))
    grind
  have hs' := sixPaths (twoSmall hc h)
    (twoSmall hc (hr y hy hxy.symm a ha hax hay.symm))
    (twoSmall hc (hr y hy hxy.symm b hb hbx hby.symm))
    (twoSmall hc (hr y hy hxy.symm c hc' hcx hcy.symm))
    (twoSmall hc (hr a ha hax b hb hbx hab))
    (twoSmall hc (hr b hb hbx c hc' hcx hbc))
    (twoSmall hc (hr a ha hax c hc' hcx hac))
    (by rw [show (s(x,y) : Sym2 V) = s(y,x) from Sym2.eq_swap]; exact colorTriple hc (by simp; grind))
    (by rw [show (s(x,y) : Sym2 V) = s(y,x) from Sym2.eq_swap]; exact colorTriple hc (by simp; grind))
    (by rw [show (s(x,y) : Sym2 V) = s(y,x) from Sym2.eq_swap]; exact colorTriple hc (by simp; grind))
    (by rw [show (s(y,a) : Sym2 V) = s(a,y) from Sym2.eq_swap]; exact colorTriple hc (by simp; grind))
    (by rw [show (s(y,b) : Sym2 V) = s(b,y) from Sym2.eq_swap, show (s(a,b) : Sym2 V) = s(b,a) from Sym2.eq_swap]; exact colorTriple hc (by simp; grind))
    (by rw [show (s(y,c) : Sym2 V) = s(c,y) from Sym2.eq_swap, show (s(b,c) : Sym2 V) = s(c,b) from Sym2.eq_swap, show (s(a,c) : Sym2 V) = s(c,a) from Sym2.eq_swap]; exact colorTriple hc (by simp; grind))
    htr
  rcases hs' with (h0|h1)|(h2|h3)|(h4|h5)
  · exact rainbowFan (by simp;grind) (by rw [he]) h0
  · rw [show (s(b,c) : Sym2 V) = s(c,b) from Sym2.eq_swap] at h1
    exact rainbowFan (by simp;grind) (by rw [he];ext;simp;tauto) h1
  · rw [show (s(a,b) : Sym2 V) = s(b,a) from Sym2.eq_swap] at h2
    exact rainbowFan (by simp;grind) (by rw [he];ext;simp;tauto) h2
  · rw [show (s(a,c) : Sym2 V) = s(c,a) from Sym2.eq_swap] at h3
    exact rainbowFan (by simp;grind) (by rw [he];ext;simp;tauto) h3
  · rw [show (s(b,c) : Sym2 V) = s(c,b) from Sym2.eq_swap, show (s(a,b) : Sym2 V) = s(b,a) from Sym2.eq_swap] at h4
    exact rainbowFan (by simp;grind) (by rw [he];ext;simp;tauto) h4
  · rw [show (s(a,c) : Sym2 V) = s(c,a) from Sym2.eq_swap] at h5
    exact rainbowFan (by simp;grind) (by rw [he];ext;simp;tauto) h5
theorem budgetUp {T : Words (Away v)} (hl : T.length ≤ Fintype.card (Away v) - 1)
    (hn : 2 ≤ (nbr G v).card) (ht : Budget G (T.length + 1)) : Small G := by
  obtain ⟨P,hp,h⟩ := ht
  have h' := Finset.card_le_univ (nbr G v)
  have := CWork.away_card v
  exact ⟨P,hp,by omega⟩
theorem smallFan {P : Words (Away v)} (hc : Cover (dropV G v) P)
    (hl : P.length ≤ Fintype.card (Away v) - 1) (hn : 2 ≤ (nbr G v).card)
    (hf : Fan P (nbr G v)) : Small G := by
  obtain ⟨T,hT,h⟩ := CWork.path_insert hc hn hf
  exact budgetUp hl hn ⟨T,hT,h.le⟩
theorem four_rest_exists (hd : G.degree v = 4) (hs : Special (dropV G v) (nbr G v)) :
    ∃ a b c d, FourRest G v a b c d := by
  obtain ⟨a,b,c,d,hn,he,h1,h2,h3,h4⟩ := restFour hs ((CWork.nbr_card G v).trans hd)
  exact ⟨a,b,c,d,hn,he,h1,h2,h3,h4⟩
theorem resolveFour {a b c d : Away v} (h : FourRest G v a b c d)
    {P : Words (Away v)} (hc : Cover (force (dropV G v) {s(a,b)}) P) :
    Budget G (P.length + 1) := by
  by_cases hm : ∀ p ∈ P, Uses p s(a,b) → c ∉ p ∧ d ∉ p
  · exact CWork.four_miss h hc hm
  by_cases ho : ∃ p ∈ P, Uses p s(c,d) ∧ ¬ Uses p s(a,b)
  · apply CWork.four_outside h hc _ ho
    push Not at hm
    obtain ⟨w,hw,hu,he⟩ := hm
    exact ⟨w,hw,hu,by tauto⟩
  apply CWork.four_both h hc
  intro p hp hu
  by_contra hn
  obtain ⟨R,hR⟩ := select hp
  obtain ⟨w,hw,he,hf⟩ := outsideEdge _ (cperm hR hc) hu
    (show s(c,d) ∈ (force (dropV G v) {s(a,b)}).edgeSet from Or.inl h.cd) hn
  exact ho ⟨w,hR.mem_iff.mpr (.tail _ hw),he,hf⟩
theorem kConnected (h : KConn G 2) : G.Connected := by
  have hc := h.2 ∅ (by simp)
  exact hc.map (Embedding.induce _).toHom (fun x => ⟨⟨x,by simp⟩,rfl⟩)
theorem degreeFour_noMatching (h : KConn G 3) (hd : G.degree v = 4)
    (hm : ¬ HasPair (dropV G v) (nbr G v)) (ih : AtMost (Fintype.card V - 1)) :
    Small G := by
  have hc := (CWork.nbr_card G v).trans hd
  have hk := three_delete h v
  have hb := no_cutVertex_bridgeless hk
  have ht := CWork.away_card v
  have hn := hk.1
  rcases CWork.classify_noMatching (Finset.card_pos.mp (show 0 < (nbr G v).card by omega)) hm with hp|hs
  · obtain ⟨P,hP,hL⟩ := ih _ _ (by omega) ht.le hb
    exact smallFan hP hL (by omega) (CWork.pendantK3_fan hP hc hp)
  obtain ⟨a,b,c,d,hr⟩ := CWork.four_rest_exists hd hs
  have hf := connected_force (kConnected hk) hb {s(a,b)}
  obtain ⟨P,hP,hL⟩ := ih _ _ (by omega) ht.le hf
  exact budgetUp hL (by omega) (resolveFour hr hP)
theorem degreeFive_noMatching (h : KConn G 3) (hn : Fintype.card V ≤ 10)
    (hd : G.degree v = 5) (hm : ¬ HasPair (dropV G v) (nbr G v))
    (ih : AtMost (Fintype.card V - 1)) :
    Small G ∨ Special (dropV G v) (nbr G v) := by
  have hc := (CWork.nbr_card G v).trans hd
  rcases CWork.classify_noMatching (Finset.card_pos.mp (show 0 < (nbr G v).card by omega)) hm with hp|hs
  · have hk := three_delete h v
    have ht := CWork.away_card v
    have h' := hk.1
    obtain ⟨P,hP,hL⟩ := ih _ _ (by omega) ht.le (no_cutVertex_bridgeless hk)
    exact .inl (smallFan hP hL (by omega) (CWork.pendantK4_fan hP (by omega) hc hp))
  exact .inr hs
end CWork
namespace BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
def positions (T : Words V) (a : V) := Finset.univ.filter fun i : Fin T.length => a ∈ T.get i
@[simp] theorem mem_pos {a : V} {i : Fin T.length} :
    i ∈ positions T a ↔ a ∈ T.get i := by simp [positions]
theorem occ (hw : ∀ p ∈ T, p.Nodup) (a : V) :
    T.flatten.count a = (positions T a).card := by
  rw [List.count_flatten, positions, Finset.card_filter]
  have e : T.map (List.count a) = List.ofFn fun i => (T.get i).count a := by
    rw [← Function.comp_def (List.count a) T.get, ← List.map_ofFn, List.ofFn_get]
  rw [e, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact Nat.le_antisymm (List.nodup_iff_count_le_one.mp (hw _ (List.get_mem T i)) a)
      (List.count_pos_iff.mpr (by assumption))
  · exact List.count_eq_zero.mpr (by assumption)
theorem adjpos (h : Linear T u z) {a : V} {i j : Fin T.length}
    (hi : a ∈ T.get i) (hj : a ∈ T.get j) (hij : i.val < j.val) :
    i.val + 1 = j.val := (h.2.2.2.2 i j hij).mp ⟨a,hi,hj⟩
theorem many (h : Linear T u z) {a : V} {i j : Fin T.length}
    (hi : a ∈ T.get i) (hj : a ∈ T.get j) (hij : i.val < j.val) :
    2 ≤ T.flatten.count a := by
  rw [occ (fun p hp => (h.2.2.1 p hp).1)]
  by_contra! bad
  have := Finset.card_le_one.mp (show (positions T a).card ≤ 1 by omega)
    i (mem_pos.mpr hi) j (mem_pos.mpr hj)
  omega
theorem consPair (h : Linear T u z) {a : V} {i j : Fin T.length}
    (hi : a ∈ T.get i) (hj : a ∈ T.get j) (hij : i.val + 1 = j.val) :
    positions T a = {i,j} := by
  ext k
  simp only [mem_pos, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    have := adjpos h hk hj
    have := adjpos h hi hk
    omega
  · rintro (rfl|rfl) <;> assumption
def keep (T : Words V) (u z a : V) := decide (a = u ∨ a = z ∨ 2 ≤ T.flatten.count a)
theorem keptLen (h : Linear T u z) (i : Fin T.length) :
    2 ≤ ((T.get i).filter (keep T u z)).length := by
  obtain ⟨hne,hn,hw,ht,hj⟩ := h
  have h : Linear T u z := ⟨hne,hn,hw,ht,hj⟩
  obtain ⟨a,ha,ka,la⟩ : ∃ a ∈ T.get i, keep T u z a = true ∧
      (a = u ∨ ∃ j : Fin T.length, j.val+1=i.val ∧ a ∈ T.get j) := by
    by_cases hz : i.val = 0
    · exact ⟨u,(ht i).1.mpr hz,by simp [keep],.inl rfl⟩
    let j : Fin T.length := ⟨i.val-1,by omega⟩
    have eq : j.val + 1 = i.val := by dsimp [j]; omega
    obtain ⟨a,ha,hb⟩ := (hj j i (by omega)).mpr eq
    exact ⟨a,hb,by simp [keep, many h ha hb (by omega)],.inr ⟨j,eq,ha⟩⟩
  obtain ⟨b,hb,kb,lb⟩ : ∃ b ∈ T.get i, keep T u z b = true ∧
      (b = z ∨ ∃ j : Fin T.length, i.val+1=j.val ∧ b ∈ T.get j) := by
    by_cases hz : i.val+1 = T.length
    · exact ⟨z,(ht i).2.mpr hz,by simp [keep],.inl rfl⟩
    let j : Fin T.length := ⟨i.val+1,by omega⟩
    obtain ⟨b,ha,hb⟩ := (hj i j (by dsimp [j]; omega)).mpr rfl
    exact ⟨b,ha,by simp [keep, many h ha hb (by dsimp [j]; omega)],.inr ⟨j,rfl,hb⟩⟩
  have ne : a ≠ b := by
    rintro rfl
    rcases la with rfl|⟨j,hj',ha'⟩ <;> rcases lb with he|⟨k,hk,hb'⟩
    · contradiction
    · have := (ht k).1.mp hb'; omega
    · subst a; have := (ht j).2.mp ha'; omega
    · have := adjpos h ha' hb' (by omega); omega
  have sub : ({a,b} : Finset V) ⊆ ((T.get i).filter (keep T u z)).toFinset := by
    intro c hc
    rw [List.mem_toFinset, List.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> exact ⟨by assumption,by assumption⟩
  rw [← Finset.card_pair ne]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
theorem countBound (h : Linear T u z) (a : V) : T.flatten.count a ≤ 2 := by
  rw [occ (fun p hp => (h.2.2.1 p hp).1)]
  by_cases hh : (positions T a).card ≤ 1
  · omega
  obtain ⟨i,hi,j,hj,ne⟩ := not_forall.mp (mt Finset.card_le_one.mpr hh) |>.imp
    (by intro i H; push Not at H; exact H)
  rw [mem_pos] at hi hj
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with e|e
  · rw [consPair h hi hj (adjpos h hi hj e)]; exact Finset.card_le_two
  · rw [consPair h hj hi (adjpos h hj hi e)]; exact Finset.card_le_two
theorem linearFilter (h : Linear T u z) : Linear (compress T u z) u z := by
  change Linear (T.map (List.filter (keep T u z))) u z
  obtain ⟨ne,n,d,t,m⟩ := h
  have h : Linear T u z := ⟨ne,n,d,t,m⟩
  refine ⟨ne,by simpa,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨(d _ hq).1.filter _,keptLen h i⟩
  · intro i
    let j : Fin T.length := ⟨i.val,by simpa using i.isLt⟩
    simpa [List.get_eq_getElem,keep,j] using t j
  · intro i j lt
    let a : Fin T.length := ⟨i.val,by simpa using i.isLt⟩
    let b : Fin T.length := ⟨j.val,by simpa using j.isLt⟩
    change (∃ c, c ∈ (T.map _).get i ∧ c ∈ (T.map _).get j) ↔ _
    simp only [List.get_eq_getElem,List.getElem_map,List.mem_filter]
    constructor
    · rintro ⟨c,⟨ha,_⟩,hb,_⟩
      exact adjpos h (i:=a) (j:=b) ha hb lt
    · intro e
      obtain ⟨c,hc,hc'⟩ := (m a b lt).mpr e
      have hk : keep T u z c = true := by simp [keep,many h hc hc' lt]
      exact ⟨c,⟨hc,hk⟩,hc',hk⟩
theorem fixedIff : compress T u z = T ↔ ∀ a ∈ T.flatten, keep T u z a = true := by
  change T.map (List.filter (keep T u z)) = T ↔ _
  have iff (f : List V → List V) : T.map f = T ↔ ∀ p ∈ T, f p = p := by
    rw [show T.map f = T ↔ T.map f = T.map id by simp, List.map_inj_left]
    rfl
  rw [iff]
  simp only [List.filter_eq_self,List.mem_flatten]
  grind
theorem fixedCompress : compress (compress T u z) u z = compress T u z := by
  apply fixedIff.mpr
  intro a ha
  obtain ⟨p,hp,ha⟩ := List.mem_flatten.mp ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  have e : keep T u z a = true := (List.mem_filter.mp ha).2
  have eq : (compress T u z).flatten.count a = T.flatten.count a := by
    change (T.map (List.filter (keep T u z))).flatten.count a = _
    rw [List.count_flatten, List.count_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => List.count_filter e
  simpa [keep,eq] using e
theorem linSum (h : Linear T u z) (hf : compress T u z = T) :
    2 * T.flatten.toFinset.card = T.flatten.length + 2 := by
  obtain ⟨ne,n,d,t,m⟩ := h
  have h : Linear T u z := ⟨ne,n,d,t,m⟩
  let i : Fin T.length := ⟨0,by omega⟩
  let j : Fin T.length := ⟨T.length-1,by omega⟩
  have eu : positions T u = {i} := by
    ext k; rw [mem_pos,(t k).1,Finset.mem_singleton,Fin.ext_iff]
  have ez : positions T z = {j} := by
    ext k; rw [mem_pos,(t k).2,Finset.mem_singleton,Fin.ext_iff]; dsimp [j]; omega
  have cu : T.flatten.count u = 1 := by
    rw [occ (fun p hp => (d p hp).1),eu,Finset.card_singleton]
  have cz : T.flatten.count z = 1 := by
    rw [occ (fun p hp => (d p hp).1),ez,Finset.card_singleton]
  have hu : u ∈ T.flatten.toFinset := List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
  have hz : z ∈ T.flatten.toFinset := List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
  have e : (∑ _a ∈ T.flatten.toFinset, 2 : ℕ) =
      ∑ a ∈ T.flatten.toFinset, (T.flatten.count a + (if a = u then 1 else 0) +
        (if a = z then 1 else 0)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hk := fixedIff.mp hf a (List.mem_toFinset.mp ha)
    have := countBound h a
    simp only [keep,decide_eq_true_eq] at hk
    split_ifs <;> grind
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,List.sum_toFinset_count_eq_length] at e
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos hu,if_pos hz,Finset.sum_const,smul_eq_mul] at e
  omega
theorem chain_compress {T : Words V} (h : Linear T u z) :
    let U := compress T u z
    Linear U u z ∧ U.length = T.length ∧ compress U u z = U ∧
      U.flatten.toFinset.card ≤ Fintype.card V ∧
      2 * U.flatten.toFinset.card = U.flatten.length + 2 :=
  ⟨linearFilter h,by simp [compress],fixedCompress,Finset.card_le_univ _,
    linSum (linearFilter h) fixedCompress⟩
inductive Weave : List V → Words V → List V → Words V → Prop where
  | last {l p r} : p.Nodup → p.Perm (l ++ r) → Weave l [p] r []
  | more {l p m t r g} : p.Nodup → p.Perm (l ++ m) → m ≠ [] →
      Weave m t r g → Weave l (p :: t) r (m :: g)
theorem weaveEnd {l r m : List V} (h : Weave l T m C) (hd : p.Nodup)
    (hp : p.Perm (m ++ r)) (hm : m ≠ []) : Weave l (T ++ [p]) r (C ++ [m]) := by
  induction h with
  | last h h' => exact .more h h' hm (.last hd hp)
  | more h h' hm' _ ih => exact .more h h' hm' (ih hp hm)
theorem weaveRev {l r : List V} (h : Weave l T r C) : Weave r T.reverse l C.reverse := by
  induction h with
  | last h h' => exact .last h (h'.trans List.perm_append_comm)
  | more h h' hm _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact weaveEnd ih h (h'.trans List.perm_append_comm) hm
theorem weaveCount {l r : List V} (h : Weave l T r C) (x : V) :
    T.flatten.count x = l.count x + r.count x + 2 * C.flatten.count x := by
  induction h with
  | last h h' => simp [h'.count_eq]
  | more h h' hm _ ih => simp [h'.count_eq,ih]; omega
theorem weavePos {l r : List V} (h : Weave l T r C) : ∀ k ∈ C.map List.length, 0 < k := by
  induction h with
  | last => simp
  | more _ _ hm _ ih => simpa using And.intro (List.length_pos_iff.mpr hm) ih
theorem weaveLength {l r : List V} (h : Weave l T r C) :
    T.length = C.length + 1 := by induction h <;> simp_all
def leftAt (T : Words V) (u : V) (i : Fin T.length) (x : V) :=
  x ∈ T.get i ∧ (x = u ∨ ∃ j : Fin T.length, j.val+1 = i.val ∧ x ∈ T.get j)
theorem weaveRec (h : Linear T u z) (hc : compress T u z = T)
    (i : Fin T.length) (l : List V) (hd : l.Nodup) (hl : ∀ x, x ∈ l ↔ leftAt T u i x) :
    ∃ g, Weave l (T.drop i.val) [z] g := by
  obtain ⟨ne,n,d,t,m⟩ := h
  have h : Linear T u z := ⟨ne,n,d,t,m⟩
  have hi := (d _ (List.get_mem T i)).1
  have sub : l ⊆ T.get i := fun x hx => ((hl x).mp hx).1
  let r := (T.get i).filter (fun x => decide (x ∉ l))
  have hr (x : V) : x ∈ r ↔ x ∈ T.get i ∧ x ∉ l := by simp only [r,List.mem_filter,decide_eq_true_eq]
  have dr : r.Nodup := hi.filter _
  have pe : (T.get i).Perm (l ++ r) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hi
    · rw [List.nodup_append]
      exact ⟨hd,dr,fun x hx y hy e => (hr y |>.mp hy).2 (e ▸ hx)⟩
    ext x
    rw [List.mem_toFinset,List.mem_toFinset,List.mem_append,hr]
    exact ⟨fun hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩,fun hx => hx.elim (fun h => sub h) And.left⟩
  have right (x : V) (hx : x ∈ r) :
      x = z ∨ ∃ j : Fin T.length, i.val+1 = j.val ∧ x ∈ T.get j := by
    obtain ⟨hx,hno⟩ := (hr x).mp hx
    have ha := mt (hl x).mpr hno
    have hk := fixedIff.mp hc x (List.mem_flatten.mpr ⟨_,List.get_mem T i,hx⟩)
    simp only [keep,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|hk
    · exact (ha ⟨hx,.inl rfl⟩).elim
    · exact .inl rfl
    right
    rw [occ (fun p hp => (d p hp).1)] at hk
    by_contra he
    have bound : positions T x ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      rw [mem_pos] at hj
      rcases lt_trichotomy j.val i.val with hj' | eq | hj'
      · exact (ha ⟨hx,.inr ⟨j,adjpos h hj hx hj',hj⟩⟩).elim
      · exact Fin.ext eq
      · exact (he ⟨j,adjpos h hx hj hj',hj⟩).elim
    have := Finset.card_le_card bound
    rw [Finset.card_singleton] at this; omega
  have forward (j : Fin T.length) (e : i.val+1 = j.val) (x : V)
      (hx : x ∈ T.get i) (hy : x ∈ T.get j) : x ∈ r := by
    apply (hr x).mpr
    refine ⟨hx, fun hh => ?_⟩
    rcases ((hl x).mp hh).2 with rfl|⟨k,ek,hk⟩
    · have := (t j).1.mp hy; omega
    · have := adjpos h hk hy (by omega); omega
  rw [List.drop_eq_getElem_cons i.isLt]
  by_cases e : i.val+1 = T.length
  · rw [e,List.drop_length]
    have hz : z ∈ r := by
      refine (hr z).mpr ⟨(t i).2.mpr e,fun hh => ?_⟩
      rcases ((hl z).mp hh).2 with eq|⟨k,ek,hk⟩
      · exact ne eq.symm
      · have := (t k).2.mp hk; omega
    have r1 : r.Perm [z] := by
      apply List.perm_of_nodup_nodup_toFinset_eq dr (by simp)
      ext x
      simp only [List.mem_toFinset,List.mem_singleton]
      constructor
      · intro hx
        rcases right x hx with h|⟨j,hj,_⟩
        · exact h
        · omega
      · rintro rfl; exact hz
    exact ⟨[],.last hi (pe.trans (r1.append_left l))⟩
  let j : Fin T.length := ⟨i.val+1,by omega⟩
  have ej : i.val + 1 = j.val := rfl
  have lr (x : V) : x ∈ r ↔ leftAt T u j x := by
    constructor
    · intro hx
      rcases right x hx with rfl|⟨k,hk,hx'⟩
      · exact (e ((t i).2.mp ((hr x).mp hx).1)).elim
      · have : k = j := Fin.ext (hk.symm.trans ej)
        subst k
        exact ⟨hx',.inr ⟨i,ej,((hr x).mp hx).1⟩⟩
    · rintro ⟨hx,rfl|⟨k,hk,hx'⟩⟩
      · have := (t j).1.mp hx; omega
      · have : k = i := by omega
        subst k; exact forward j ej x hx' hx
  obtain ⟨x,hx,hy⟩ := (m i j (by omega)).mpr ej
  have hn : r ≠ [] := List.ne_nil_of_mem (forward j ej x hx hy)
  obtain ⟨g,hg⟩ := weaveRec h hc j r dr lr
  exact ⟨_,.more hi pe hn hg⟩
termination_by T.length - i.val
decreasing_by omega
theorem weave (h : Linear T u z) (hc : compress T u z = T) :
    ∃ g, Weave [u] T [z] g := by
  have hn := h.2.1
  let i : Fin T.length := ⟨0,by omega⟩
  apply weaveRec h hc i [u] (by simp)
  intro x
  rw [List.mem_singleton,leftAt]
  constructor
  · rintro rfl; exact ⟨(h.2.2.2.1 i).1.mpr rfl,.inl rfl⟩
  · rintro ⟨_,he|⟨j,hj,_⟩⟩
    · exact he
    · simp [i] at hj
theorem weaveDistinct (h : Linear T u z) (hw : Weave [u] T [z] C) :
    (u :: z :: C.flatten).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro a
  have e := weaveCount hw a
  have b := countBound h a
  have ne := h.1
  simp only [List.count_cons,List.count_nil,beq_iff_eq] at e ⊢
  split_ifs at * <;> first | omega | grind
theorem idxRange (h : p.Nodup) : p.map p.idxOf = List.range p.length := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,h.idxOf_getElem]
theorem naming (hn : Fintype.card V ≤ 10) (hd : (u :: z :: p).Nodup) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ a, f a < 10) ∧
      f u = 8 ∧ f z = 9 ∧ p.map f = List.range p.length := by
  let S := Finset.univ \ (u :: z :: p).toFinset
  let l := p ++ S.toList
  have hm (a : V) : a ∈ S ↔ a ≠ u ∧ a ≠ z ∧ a ∉ p := by simp [S]
  have hl : (u :: z :: l).Nodup := by
    change (u :: z :: p ++ S.toList).Nodup
    rw [List.nodup_append]
    refine ⟨hd,Finset.nodup_toList _,?_⟩
    intro a ha b hb e
    subst b
    simp [S] at hb; simp at ha; tauto
  have hh : l.length ≤ 8 := by
    have := hl.length_le_card
    simp only [List.length_cons] at this; omega
  have mem (a : V) (hu : a ≠ u) (hz : a ≠ z) : a ∈ l := by simp [l,hm,hu,hz]; exact em _
  let f (a : V) := if a = u then 8 else if a = z then 9 else l.idxOf a
  have spec (a : V) (hu : a ≠ u) (hz : a ≠ z) :
      f a < 8 ∧ l[f a]? = some a := by
    have lt := List.idxOf_lt_length_iff.mpr (mem a hu hz)
    simp only [f,if_neg hu,if_neg hz,List.getElem?_eq_getElem lt,List.getElem_idxOf]
    exact ⟨by omega,trivial⟩
  have ne := (List.nodup_cons.mp hd).1
  have ne' : z ≠ u := by rintro rfl; simp at ne
  refine ⟨f,?_,?_,by simp [f],by simp [f,ne'],?_⟩
  · intro a b eq
    have fa : a = u ∧ f a = 8 ∨ a = z ∧ f a = 9 ∨ f a < 8 ∧ l[f a]? = some a := by
      by_cases e : a = u
      · simp [e,f]
      by_cases g : a = z
      · simp [g,f,ne']
      exact .inr (.inr (spec a e g))
    have fb : b = u ∧ f b = 8 ∨ b = z ∧ f b = 9 ∨ f b < 8 ∧ l[f b]? = some b := by
      by_cases e : b = u
      · simp [e,f]
      by_cases g : b = z
      · simp [g,f,ne']
      exact .inr (.inr (spec b e g))
    grind
  · intro a
    have : l.idxOf a ≤ l.length := List.idxOf_le_length
    unfold f; split_ifs <;> omega
  · rw [← idxRange (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2]
    apply List.map_congr_left
    intro a ha
    have hu : a ≠ u := by rintro rfl; simp [ha] at ne
    have hz : a ≠ z := by
      rintro rfl; exact (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 ha
    simp [f,l,hu,hz,List.idxOf_append_of_mem ha]
end BWork
namespace BWork
variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
def Turn (p q : List V) := p.IsRotated q ∨ p.reverse.IsRotated q
theorem Turn.refl (p : List V) : Turn p p := .inl (.refl _)
theorem Turn.perm (h : Turn p q) : p.Perm q := by
  rcases h with h|h
  · exact h.perm
  · exact (List.reverse_perm p).symm.trans h.perm
theorem Turn.symm (h : Turn p q) : Turn q p := by
  rcases h with h|h
  · exact .inl h.symm
  · exact .inr (List.isRotated_reverse_comm_iff.mpr h.symm)
theorem Turn.trans (h : Turn p q) (h' : Turn q w) : Turn p w := by
  rcases h with h|h <;> rcases h' with k|k
  · exact .inl (h.trans k)
  · exact .inr (h.reverse.trans k)
  · exact .inr (h.trans k)
  · exact .inl ((List.isRotated_reverse_comm_iff.mp h).trans k)
theorem Turn.map (h : Turn p q) (f : V → W) : Turn (p.map f) (q.map f) := by
  rcases h with h|h
  · exact .inl (h.map f)
  · exact .inr (by simpa using h.map f)
theorem Turn.revTail (x : V) (l : List V) : Turn (x::l) (x::l.reverse) :=
  .inr (by rw [List.reverse_cons]; exact List.isRotated_concat ..)
theorem turn_at (h : x ∈ p) : ∃ l, Turn p (x::l) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  exact ⟨r++l,.inl List.isRotated_append⟩
theorem turn_head (h : x ∉ p) (t : (x :: p).IsRotated (x :: q)) : p = q := by
  obtain ⟨n,h⟩ := t
  have lt : n % (x::p).length < (x::p).length := Nat.mod_lt _ (by simp)
  rw [← List.rotate_mod] at h
  have eq := List.head?_rotate lt
  rw [h,List.head?_cons,List.getElem?_eq_getElem lt] at eq
  cases e : n % (x :: p).length with
  | zero => rw [e,List.rotate_zero] at h; exact (List.cons.inj h).2
  | succ k =>
    rw [e] at lt
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at lt
    simp only [e,List.getElem_cons_succ,Option.some.injEq] at eq
    exact (‹x ∉ p› (eq.symm ▸ List.getElem_mem (l:=p) lt)).elim
theorem Turn.tails (h : Turn (x::p) (x::q)) (hn : x ∉ p) : q = p ∨ q = p.reverse := by
  rcases h with h|h
  · exact .inl (turn_head hn h).symm
  · rw [List.reverse_cons] at h
    exact .inr (turn_head (by simpa using hn : x ∉ p.reverse)
      (List.IsRotated.cons_append_singleton.trans h)).symm
theorem turn_same {l r : List ℕ} : Turn l r ↔ SameRing l r := by
  unfold Turn List.IsRotated SameRing
  simp only [eq_comm (a := r),exists_or]
theorem Turn.wrap [Fintype V] (h : Turn p q) : (Bondy.wrap p).Perm (Bondy.wrap q) := by
  rcases h with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact (CWork.rotate_wrap _ _).symm
  · exact ((CWork.rotate_wrap _ _).trans (CWork.reverse_wrap _)).symm
theorem pivot (a : V) (l : List V) (g : V → ℕ) :
    ∃ r, Turn (a::l) (a::r) ∧
      (r.map g).head?.getD 10 ≤ (r.map g).getLast?.getD 10 := by
  rcases le_total ((l.map g).head?.getD 10) ((l.map g).getLast?.getD 10) with h|h
  · exact ⟨l,.refl _,h⟩
  · exact ⟨l.reverse,.revTail _ _, by simpa using h⟩
theorem getLabel {a : ℕ} {f : V → ℕ} (he : p.map f = List.range' a p.length)
    (hx : x ∈ p) : f x = a + p.idxOf x := by
  have h := List.idxOf_lt_length_iff.mpr hx
  have eq := congrArg (fun l => l[p.idxOf x]?) he
  simpa [List.getElem?_eq_getElem, h] using eq
theorem splitLabel {a : ℕ} {f : V → ℕ} (he : (p ++ q).map f = List.range' a (p ++ q).length) :
    p.map f = List.range' a p.length ∧ q.map f = List.range' (a+p.length) q.length := by
  rw [List.map_append,List.length_append,← List.range'_append_1] at he
  exact List.append_inj he (by simp)
theorem terminalForm (hp : p.Perm (w ++ [z])) (a : ℕ) :
    ∃ t, t.Perm w ∧ Turn p (z::t) ∧ ∀ f : V → ℕ, w.map f = List.range' a w.length →
      (t.map f).head?.getD 10 ≤ (t.map f).getLast?.getD 10 := by
  obtain ⟨l,h⟩ := turn_at (x:=z) (hp.mem_iff.mpr (by simp))
  obtain ⟨r,t,he⟩ := pivot z l (fun x => a + w.idxOf x)
  have h' := h.trans t
  have eq : r.Perm w := (h'.perm.symm.trans (hp.trans List.perm_append_comm)).cons_inv
  refine ⟨r,eq,h',fun f hf => ?_⟩
  rw [List.map_congr_left (show ∀ x ∈ r, f x = a + w.idxOf x from
    fun x hx => getLabel hf (eq.mem_iff.mp hx))]
  exact he
end BWork
namespace BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
theorem clampEnds (l : List ℕ) (b : ℕ)
    (h : (l.map (min · b)).head?.getD 10 ≤ (l.map (min · b)).getLast?.getD 10) :
    min (l.head?.getD 10) b ≤ min (l.getLast?.getD 10) b := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x _ =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [List.map_append,List.getLast?_append] at h
      rw [List.getLast?_append]
      simpa using h
theorem midForm {l r : List V} (hl : l ≠ []) (hr : r ≠ []) (hd : p.Nodup) (hp : p.Perm (l ++ r)) (a : ℕ) :
    ∃ w s : List V, Turn p w ∧ s.Perm r ∧
      ∀ f : V → ℕ, l.map f = List.range' a l.length →
        s.map f = List.range' (a+l.length) r.length →
        middleOK a l.length r.length (w.map f) := by
  obtain ⟨x,m,rfl⟩ := List.exists_cons_of_ne_nil hl
  let l := x :: m
  let b := a + l.length
  let g := fun i : V => if i ∈ r then b else a + l.idxOf i
  have dis := (List.nodup_append.mp (hp.nodup_iff.mp hd)).2.2
  have hdis (i) (hi : i ∈ l) : i ∉ r := fun hr => dis i hi i hr rfl
  obtain ⟨t,h⟩ := turn_at (x:=x) (hp.mem_iff.mpr (by simp))
  obtain ⟨v,hv,hend⟩ := pivot x t g
  let w := x :: v
  have hw : w.Perm (l ++ r) := (h.trans hv).perm.symm.trans hp
  let s := w.filter (fun i => decide (i ∈ r))
  have hs : s.Perm r := by
    have e := hw.filter (fun i => decide (i ∈ r))
    rw [List.filter_append,(List.filter_eq_nil_iff (l:=l)).mpr (fun i hi => by simp [hdis i hi]),
      (List.filter_eq_self (l:=r)).mpr (fun i hi => by simpa)] at e
    exact e
  refine ⟨w,s,h.trans hv,hs,?_⟩
  intro f he he'
  have hL (i) (hi : i ∈ l) : f i < b := by
    have := List.mem_map_of_mem (f:=f) hi
    rw [he] at this
    exact (List.mem_range'_1.mp this).2
  have hR (i) (hi : i ∈ r) : b ≤ f i := by
    have := List.mem_map_of_mem (f:=f) (hs.mem_iff.mpr hi)
    rw [he'] at this
    exact (List.mem_range'_1.mp this).1
  have cmp : v.map g = (v.map f).map (min · b) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    change g i = min (f i) b
    rcases List.mem_append.mp (hw.mem_iff.mp (List.mem_cons_of_mem _ hi)) with hh | hh
    · rw [min_eq_left (hL i hh).le,getLabel he hh]
      exact if_neg (hdis i hh)
    · rw [min_eq_right (hR i hh)]
      exact if_pos hh
  rw [cmp] at hend
  refine ⟨?_,?_,?_,?_⟩
  · have per := hw.trans (hs.symm.append_left l)
    have e := per.map f
    rw [List.map_append,he,he',List.range'_append_1] at e
    exact e
  · have e := getLabel he (List.mem_cons_self : x ∈ x::m)
    simp [w,e]
  · rw [List.filter_map,← he']
    apply congrArg (List.map f)
    apply List.filter_congr
    intro i hi
    rcases List.mem_append.mp (hw.mem_iff.mp hi) with hh|hh
    · have lt : ¬ a + (x::m).length ≤ f i := not_le.mpr (hL i hh)
      simp [hdis i hh]; exact hL i hh
    · have le : a + (x::m).length ≤ f i := hR i hh
      simp [hh]; exact le
  · have hv : v ≠ [] := by
      intro e
      have := hw.length_eq
      simp [w,e,l] at this
      grind
    have heq := clampEnds _ _ hend
    cases v with
    | nil => contradiction
    | cons i t => simpa [w,b,l] using heq
theorem tailForm {l r : List V} (h : Weave l T r C) (hz : r = [z]) (a : ℕ) (l' : List V) (hl : l'.Perm l) (hn : l' ≠ []) :
    ∃ w : List V, w.Perm C.flatten ∧ ∀ f : V → ℕ, f z = 9 →
      l'.map f = List.range' a l.length →
      w.map f = List.range' (a+l.length) w.length →
      ∃ U, tailOK a l.length (C.map List.length) U ∧
        List.Forall₂ (fun p q => SameRing (p.map f) q) T U := by
  induction h generalizing a l' with
  | @last l p r hd hp =>
    subst r
    have hh := hp.trans (hl.symm.append_right [z])
    obtain ⟨t,ht,he,hc⟩ := terminalForm hh a
    refine ⟨[],.refl _, fun f hf hL _ => ⟨[9::t.map f],?_,.cons ?_ .nil⟩⟩
    · rw [List.map_nil,tailOK]
      exact ⟨_,rfl,by simpa [hL] using ht.map f,hc f (by rw [hl.length_eq]; exact hL)⟩
    · exact turn_same.mp (by simpa [hf] using he.map f)
  | @more l p m t r g hd hp hm _ ih =>
    obtain ⟨w,s,hw,hs,hf⟩ := midForm hn hm hd (hp.trans (hl.symm.append_right m)) a
    rw [hl.length_eq] at hf
    obtain ⟨v,hv,ih⟩ := ih hz (a+l.length) s hs (by
      intro e; subst s; simp at hs; contradiction)
    refine ⟨s ++ v,hs.append hv,?_⟩
    intro f h9 hL hR
    obtain ⟨he,he'⟩ := splitLabel hR
    rw [hs.length_eq] at he he'
    obtain ⟨U,hu,hu'⟩ := ih f h9 he he'
    refine ⟨w.map f :: U,?_,.cons (turn_same.mp (hw.map f)) hu'⟩
    rw [List.map_cons,tailOK]
    exact ⟨_,_,rfl,hf f hL he,hu⟩
theorem normalLong {b : ℕ} (hb : b ≤ 8) (hn : Fintype.card V ≤ b+2)
    (h : Weave [u] T [z] C) (hd : (u :: z :: C.flatten).Nodup)
    (hs : 2 ≤ C.length) (ho : C.map List.length ≤ (C.map List.length).reverse) :
    ∃ U, Normal b U ∧ Named T u z U := by
  have pos := weavePos h
  have size : C.flatten.length ≤ b := by
    have hh := hd.length_le_card; simp only [List.length_cons] at hh; omega
  cases h with
  | last => simp at hs
  | @more _ p m t _ g hp hpm hm ht =>
    obtain ⟨l,hl⟩ := turn_at (x:=u) (hpm.mem_iff.mpr (by simp))
    have hL : l.Perm m := (hl.perm.symm.trans hpm).cons_inv
    have le := hL.length_eq
    have nl : l ≠ [] := by intro e; subst l; simp at hL; contradiction
    obtain ⟨w,hw,hf⟩ := tailForm ht rfl 0 l hL nl
    have hD : (u :: z :: (l ++ w)).Nodup :=
      ((hL.append hw).cons z |>.cons u).nodup_iff.mpr hd
    obtain ⟨f,hi,hb',hu,hz,eq⟩ := naming (by omega) hD
    rw [List.range_eq_range'] at eq
    obtain ⟨e1,e2⟩ := splitLabel eq
    rw [le] at e1 e2
    obtain ⟨U,hU,hU'⟩ := hf f hz e1 e2
    let A := 8 :: List.range m.length
    refine ⟨A :: U,⟨m.length,g.map List.length,U,rfl,pos,?_,ho,hU,?_⟩,
      f,hi,hb',.inl ⟨hu,hz,.cons ?_ hU'⟩⟩
    · simpa [List.length_flatten] using size
    · intro e
      simp at e; subst g; simp at hs
    · apply turn_same.mp
      simpa [A,hu,List.range_eq_range',e1] using hl.map f
theorem namedRev {U : Words ℕ} (h : Named T.reverse z u U) : Named T u z U := by
  obtain ⟨f,i,b,h⟩ := h
  refine ⟨f,i,b,?_⟩
  rw [List.reverse_reverse] at h
  tauto
theorem normalMany {b : ℕ} (hb : b ≤ 8) (hn : Fintype.card V ≤ b+2)
    (h : Weave [u] T [z] C) (hd : (u :: z :: C.flatten).Nodup)
    (hs : 2 ≤ C.length) : ∃ U, Normal b U ∧ Named T u z U := by
  rcases le_total (C.map List.length) (C.map List.length).reverse with le|le
  · exact normalLong hb hn h hd hs le
  have eq : C.reverse.flatten.Perm C.flatten := (List.reverse_perm C).flatten
  have hD : (z :: u :: C.reverse.flatten).Nodup :=
    ((eq.cons u).cons z).nodup_iff.mpr ((List.Perm.swap u z _).nodup_iff.mpr hd)
  obtain ⟨U,hu,hU⟩ := normalLong hb hn (weaveRev h) hD (by simpa) (by simpa)
  exact ⟨U,hu,namedRev hU⟩
def rel (l r : List V) := r.map l.idxOf
theorem relPerm (hd : p.Nodup) (h : q.Perm p) :
    (rel p q).Perm (List.range p.length) := by
  rw [← idxRange hd]
  exact h.map _
theorem relEval {f : V → ℕ} (h : q.Perm p) (hf : p.map f = List.range p.length) :
    q.map f = rel p q := by
  exact List.map_congr_left fun x hx => by
    rw [List.range_eq_range'] at hf
    simpa using getLabel hf (h.mem_iff.mp hx)
theorem relInv (hd : p.Nodup) (h : q.Perm p) :
    (List.range (rel p q).length).map (rel p q).idxOf = rel q p := by
  have hq := h.nodup_iff.mpr hd
  have hR := (relPerm hd h).nodup_iff.mpr List.nodup_range
  have e : (rel p q).length = p.length := by simp [rel,h.length_eq]
  rw [e,← idxRange hd,List.map_map]
  apply List.map_congr_left
  intro x hx
  have lt := List.idxOf_lt_length_iff.mpr (h.mem_iff.mpr hx)
  have hh : q.idxOf x < (rel p q).length := by simpa [rel]
  have key := hR.idxOf_getElem _ hh
  simpa [rel,List.getElem_idxOf] using key
theorem relFlip (hd : p.Nodup) (h : q.Perm p) :
    (rel p q).map ((rel p q).length - 1 - ·) = rel p.reverse q := by
  have e : (rel p q).length = p.length := by simp [rel,h.length_eq]
  rw [e,rel,List.map_map]
  apply relEval (h.trans (List.reverse_perm _).symm)
  rw [List.map_reverse,← List.map_map,idxRange hd,List.length_reverse]
  have hr := List.reverse_range' (s:=0) (n:=p.length)
  rw [Nat.zero_add,← List.range_eq_range'] at hr
  rw [← hr,List.reverse_reverse]
theorem orbit_rel (hd : p.Nodup) (h : q.Perm p) :
    orbit (rel p q) = [rel p q, rel p q.reverse,rel p.reverse q,rel p.reverse q.reverse,
      rel q p, rel q p.reverse,rel q.reverse p,rel q.reverse p.reverse] := by
  have e : (rel p q).length = (rel q p).length := by simp [rel,h.length_eq]
  have he : (rel q p).map ((rel p q).length - 1 - ·) = rel q.reverse p := by
    rw [e,relFlip (h.nodup_iff.mpr hd) h.symm]
  unfold orbit
  rw [relInv hd h]
  simp only [List.flatMap_cons,List.flatMap_nil,he,relFlip hd h]
  simp [rel]
def Align (p q g : List V) (u z : V) (s : List ℕ) :=
  ∃ l r : List V, l.Perm g ∧ r.Perm g ∧ Turn p (u :: l) ∧ Turn q (z :: r) ∧ s = rel l r
def Fits (p q g : List V) (u z : V) (s : List ℕ) :=
  Align p q g u z s ∨ Align q p g z u s
theorem alignedOrbit {g : List V} {s t : List ℕ} (hd : g.Nodup)
    (h : Align p q g u z s) (ht : t ∈ orbit s) : Fits p q g u z t := by
  obtain ⟨l,r,hl,hr,a,b,rfl⟩ := h
  rw [orbit_rel (hl.nodup_iff.mpr hd) (hr.trans hl.symm)] at ht
  have hL := (List.reverse_perm _).trans hl
  have hR := (List.reverse_perm _).trans hr
  have A := a.trans (.revTail _ _)
  have B := b.trans (.revTail _ _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨_,_,hl,hr,a,b,rfl⟩
  · exact .inl ⟨_,_,hl,hR,a,B,rfl⟩
  · exact .inl ⟨_,_,hL,hr,A,b,rfl⟩
  · exact .inl ⟨_,_,hL,hR,A,B,rfl⟩
  · exact .inr ⟨_,_,hr,hl,b,a,rfl⟩
  · exact .inr ⟨_,_,hr,hL,b,A,rfl⟩
  · exact .inr ⟨_,_,hR,hl,B,a,rfl⟩
  · exact .inr ⟨_,_,hR,hL,B,A,rfl⟩
theorem alignNamed {g : List V} {s : List ℕ} (hd : (u :: z :: g).Nodup)
    (hn : Fintype.card V ≤ 10) (h : Align p q g u z s) :
    s.Perm (List.range g.length) ∧ Named [p,q] u z (duoForm s) := by
  obtain ⟨l,r,hl,hr,a,b,rfl⟩ := h
  have hl' := ((hl.cons z).cons u).nodup_iff.mpr hd
  obtain ⟨f,hi,hb,hu,hz,hf⟩ := naming hn hl'
  have he := relEval (hr.trans hl.symm) hf
  have hlen : (rel l r).length = l.length := by simp [rel,hr.length_eq,hl.length_eq]
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp hl').2).2
  refine ⟨by rw [← hl.length_eq]; exact relPerm nd (hr.trans hl.symm),f,hi,hb,.inl ⟨hu,hz,.cons (turn_same.mp ?_) (.cons (turn_same.mp ?_) .nil)⟩⟩
  · simpa [hlen,hf,hu] using a.map f
  · simpa [he,hz] using b.map f
theorem fitsNamed {g : List V} {s : List ℕ} (hd : (u :: z :: g).Nodup)
    (hn : Fintype.card V ≤ 10) (h : Fits p q g u z s) :
    s.Perm (List.range g.length) ∧ Named [p,q] u z (duoForm s) := by
  rcases h with h|h
  · exact alignNamed hd hn h
  obtain ⟨he,hf⟩ := alignNamed ((List.Perm.swap u z _).nodup_iff.mpr hd) hn h
  exact ⟨he,namedRev (by simpa)⟩
theorem endLe {s : List ℕ} (h : s ≤ s.reverse) :
    s.head?.getD 10 ≤ s.getLast?.getD 10 := by
  cases s with
  | nil => simp
  | cons a t =>
    rw [← List.head?_reverse]
    generalize (a :: t).reverse = r at *
    cases r with
    | nil => exact (not_lt_of_ge h List.Lex.nil).elim
    | cons b t => exact le_of_not_gt fun e => not_lt_of_ge h (List.Lex.rel e)
theorem normalTwo {b : ℕ} (hb : b ≤ 8) (hn : Fintype.card V ≤ b+2) {g : List V}
    (h : Weave [u] [p,q] [z] [g]) (hd : (u :: z :: g).Nodup) :
    ∃ U, Normal b U ∧ Named [p,q] u z U := by
  have n : Fintype.card V ≤ 10 := by omega
  have dn := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
  have lt := hd.length_le_card
  simp only [List.length_cons] at lt
  cases h with
  | more hp hp' hg t =>
    cases t with
    | last hq hq' =>
      obtain ⟨l,a⟩ := turn_at (x:=u) (hp'.mem_iff.mpr (by simp))
      obtain ⟨r,c⟩ := turn_at (x:=z) (hq'.mem_iff.mpr (by simp))
      have hl : l.Perm g := (a.perm.symm.trans hp').cons_inv
      have hr : r.Perm g := (c.perm.symm.trans (hq'.trans List.perm_append_comm)).cons_inv
      let F := (List.range g.length).permutations.toFinset.filter (Fits p q g u z)
      have iff (s : List ℕ) : s ∈ F ↔ Fits p q g u z s := by
        simp only [F,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
        exact ⟨And.right,fun h => ⟨(fitsNamed hd n h).1,h⟩⟩
      have ne : F.Nonempty := ⟨_,(iff _).mpr (.inl ⟨_,_,hl,hr,a,c,rfl⟩)⟩
      let s := F.min' ne
      have hs := (iff s).mp (F.min'_mem ne)
      obtain ⟨hper,hname⟩ := fitsNamed hd n hs
      have hc (t : List ℕ) (ht : t ∈ orbit s) : s ≤ t := by
        apply F.min'_le
        apply (iff _).mpr
        rcases hs with h | h
        · exact alignedOrbit dn h ht
        · exact Or.symm (alignedOrbit dn h ht)
      have le := hper.length_eq
      rw [List.length_range] at le
      refine ⟨duoForm s,?_,hname⟩
      refine ⟨s.length,[],[9::s],rfl,by simp [le,List.length_pos_iff,hg],by simp;omega,
        by simp,?_,fun _ => ⟨_,rfl,hc⟩⟩
      rw [tailOK]
      refine ⟨s,rfl,?_,endLe (hc _ (by simp [orbit]))⟩
      rw [le,← List.range_eq_range']; exact hper
theorem chain_normal_forms {T : Words V} {b : ℕ} (hb : b ≤ 8)
    (hn : Fintype.card V ≤ b+2) (h : Linear T u z) (hc : compress T u z = T) :
    ∃ U, Normal b U ∧ Named T u z U := by
  obtain ⟨C,hw⟩ := weave h hc
  have hd := weaveDistinct h hw
  have he := weaveLength hw
  have n := h.2.1
  by_cases m : 2 ≤ C.length
  · exact normalMany hb hn hw hd m
  obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp (show C.length = 1 by omega)
  have eq : T.length = 2 := by simpa using he
  obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp eq
  exact normalTwo hb hn hw (by simpa using hd)
end BWork
namespace BWork
variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
theorem ls (a b : V) (t : List V) :
    links (a :: b :: t) = s(a,b) :: links (b :: t) := rfl
theorem linkcat (l : List V) (a : V) (r : List V) :
    links (l ++ a :: r) = links (l ++ [a]) ++ links (a :: r) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => rfl
    | cons c l => simp only [List.cons_append, ls] at *; rw [ih]
theorem wrapL (a b : V) (l : List V) :
    wrap (a :: l ++ [b]) = links (a :: l ++ [b]) ++ [s(b,a)] := by
  change links ((a :: l ++ [b]) ++ [a]) = _
  rw [List.append_assoc, List.singleton_append, linkcat]
  rfl
theorem wrapSwap [Fintype V] (p q : List V) : (wrap (p ++ q)).Perm (wrap (q ++ p)) := by
  simpa using CWork.rotate_wrap (q ++ p) q.length
theorem lm {p : List V} {a : V} {e : Sym2 V} (he : e ∈ links p) (ha : a ∈ e) : a ∈ p := by
  match p with
  | [] => simp [links] at he
  | [x] => simp [links] at he
  | x :: y :: t =>
    rw [ls, List.mem_cons] at he
    rcases he with rfl | he
    · simp at ha
      simp
      grind
    · exact List.mem_cons_of_mem _ (lm he ha)
theorem wm {a : V} {e : Sym2 V} (he : e ∈ wrap p) (ha : a ∈ e) : a ∈ p := by
  exact (List.mem_append.mp (lm he ha)).elim id List.mem_of_mem_take
theorem pointEdge {p : List V} {a : V} (ha : a ∈ p) (hl : 2 ≤ p.length) :
    ∃ e ∈ links p, a ∈ e := by
  match p with
  | [] | [_] => simp at hl
  | x :: y :: t =>
    by_cases h : a = x ∨ a = y
    · exact ⟨s(x,y), by rw [ls]; simp, by simpa using h⟩
    have hn : 2 ≤ (y :: t).length := by cases t <;> simp_all
    obtain ⟨e, he, he'⟩ := pointEdge (a := a) (p := y :: t) (by simp_all [List.mem_cons]) hn
    exact ⟨e, by rw [ls]; simp [he], he'⟩
theorem linksWrap : links p ⊆ wrap p := by
  cases p with
  | nil => simp [links]
  | cons a t =>
    induction t using List.reverseRecOn with
    | nil => simp [links]
    | append_singleton l b _ => rw [← List.cons_append, wrapL]; simp
def Ring (p q : List V) := p.Perm q ∧ (wrap p).Perm (wrap q)
theorem ringAt [Fintype V] (h : x ∈ p) : ∃ l, Ring (x :: l) p := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  exact ⟨r ++ l, List.perm_append_comm (l₁ := x :: r), wrapSwap (x :: r) l⟩
theorem ringRev [Fintype V] (x : V) (l : List V) : Ring (x :: l.reverse) (x :: l) := by
  exact ⟨List.Perm.cons _ (List.reverse_perm _),
    (wrapSwap [x] l.reverse).trans (by simpa using CWork.reverse_wrap (x :: l))⟩
theorem ringDecomp [Fintype V] (h : x ∈ p) (hl : 2 ≤ p.length) :
    ∃ a l b, Ring (x :: (a :: l ++ [b])) p ∨ (l = [] ∧ a = b ∧ Ring [x,a] p) := by
  obtain ⟨s,h⟩ := ringAt h
  rw [← h.1.length_eq] at hl
  match s with
  | [] => simp at hl
  | a :: t =>
    induction t using List.reverseRecOn with
    | nil => exact ⟨a,[],a,.inr ⟨rfl,rfl,h⟩⟩
    | append_singleton l b _ => exact ⟨a,l,b,.inl h⟩
theorem wrapEnds (x a b : V) (l : List V) :
    wrap (x :: (a :: l ++ [b])) = s(x,a) :: (links (a :: l ++ [b]) ++ [s(b,x)]) := by
  rw [← List.cons_append, wrapL]; rfl
theorem neighbors (hn : (x :: (u :: p ++ [z])).Nodup) (y : V) :
    s(x,y) ∈ wrap (x :: (u :: p ++ [z])) ↔ y = u ∨ y = z := by
  have h : s(x,y) ∉ links (u :: p ++ [z]) :=
    fun he => (List.nodup_cons.mp hn).1 (lm he (by simp))
  rw [wrapEnds, List.mem_cons, List.mem_append, List.mem_singleton]
  simp only [h, Sym2.eq_iff]
  grind
theorem ringEdge [Fintype V] (hn : p.Nodup) (hl : 3 ≤ p.length) (he : s(x,y) ∈ wrap p) :
    ∃ l, Ring (x :: y :: l) p := by
  obtain ⟨a,l,b,H|⟨_,_,H⟩⟩ := ringDecomp (wm he (by simp : x ∈ s(x,y))) (by omega)
  · have h := (neighbors (H.1.nodup_iff.mpr hn) y).mp (H.2.mem_iff.mpr he)
    rcases h with rfl|rfl
    · exact ⟨_,H⟩
    · have r := ringRev x (a :: l ++ [y])
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at r
      exact ⟨_,r.1.trans H.1,r.2.trans H.2⟩
  · rw [← H.1.length_eq] at hl; simp at hl
theorem linkEdge {p : List V} {e : Sym2 V} (he : e ∈ links p) :
    ∃ l a b r, p = l ++ a :: b :: r ∧ e = s(a,b) := by
  match p with
  | [] | [_] => simp [links] at he
  | a :: b :: t =>
    rw [ls,List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨[],a,b,t,rfl,rfl⟩
    obtain ⟨l,c,d,r,h,rfl⟩ := linkEdge he
    exact ⟨a::l,c,d,r,by rw [List.cons_append, ← h],rfl⟩
theorem wrapSelf (a b x : V) (t : List V) :
    wrap (a :: x :: b :: t) = s(a,x) :: s(x,b) :: (wrap (a :: b :: t)).tail := rfl
theorem wrapTail (a b : V) (t : List V) :
    wrap (a :: b :: t) = s(a,b) :: links (b :: (t ++ [a])) := rfl
end BWork
namespace BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
theorem checkCounts {α : Type} [DecidableEq α] {l r : List α} :
    (l ++ r).all (fun e => l.count e == r.count e) = true ↔ l.Perm r := by
  rw [List.all_eq_true,List.perm_iff_count]
  simp only [beq_iff_eq,List.mem_append]
  constructor
  · intro h a
    by_cases e : a ∈ l ∨ a ∈ r
    · exact h a e
    simp only [not_or] at e
    rw [List.count_eq_zero.mpr e.1,List.count_eq_zero.mpr e.2]
  · exact fun h a _ => h a
theorem checkIff {U R : Words ℕ} {p q : List ℕ} :
    linkCheck U p q R = true ↔
      (∀ w ∈ p :: q :: R, 3 ≤ w.length ∧ w.Nodup ∧ ∀ a ∈ w, a < 10) ∧
      (p.head? = some 8 ∧ p.getLast? = some 9) ∧
      (q.head? = some 8 ∧ q.getLast? = some 9) ∧ R.length+1 ≤ U.length ∧
      (U.flatMap wrap).Perm (links p ++ links q ++ R.flatMap wrap) := by
  unfold linkCheck
  simp only [Bool.and_eq_true,decide_eq_true_eq,checkCounts]
  simp [List.all_eq_true,and_assoc]
theorem chain_check_sound {U R : Words ℕ} {p q : List ℕ} (h : linkCheck U p q R = true) :
    PartitionOK U 8 9 p q R := by
  obtain ⟨ok,⟨a,b⟩,⟨c,d⟩,n,e⟩ := checkIff.mp h
  have hp := ok p (by simp)
  have hq := ok q (by simp)
  exact ⟨⟨a,b,hp.1,hp.2.1⟩,⟨c,d,hq.1,hq.2.1⟩,fun w hw =>
    let r := ok w (by simp [hw]); ⟨r.1,r.2.1⟩,n,e⟩
def powerSum : List ℕ → ℕ
  | [] => 0
  | i :: l => 64^i + powerSum l
def lower : List ℕ → List ℕ
  | [] => []
  | 0 :: t => lower t
  | (a+1) :: t => a :: lower t
theorem power_spec (l : List ℕ) :
    powerSum l = l.count 0 + 64 * powerSum (lower l) ∧ (lower l).length ≤ l.length ∧
    ∀ a, (lower l).count a = l.count (a+1) := by
  induction l with
  | nil => simp [powerSum,lower]
  | cons a l ih =>
    cases a <;> simp [powerSum,lower,ih.1,ih.2.2, List.count_cons,pow_succ, Nat.mul_add,
      Nat.mul_comm _ 64] <;> have := ih.2.1 <;> omega
theorem power_perm (l r : List ℕ) (hl : l.length < 64) (hr : r.length < 64)
    (eq : powerSum l = powerSum r) : l.Perm r := by
  rw [List.perm_iff_count]
  intro a
  induction a generalizing l r with
  | _ =>
    obtain ⟨e,h,k⟩ := power_spec l
    obtain ⟨f,i,j⟩ := power_spec r
    have hh := List.count_le_length (a:=0) (l:=l)
    have hh' := List.count_le_length (a:=0) (l:=r)
    first | omega | (
      rename_i a ih
      rw [← k,← j]
      exact ih _ _ (by omega) (by omega) (by omega))
def key (a b : ℕ) := (max a b)^2 + min a b
def edgeKey : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨key, by intro a b; simp [key,max_comm,min_comm]⟩
theorem key_inj : Function.Injective edgeKey := by
  intro l r
  induction l using Sym2.inductionOn with
  | _ a b =>
    induction r using Sym2.inductionOn with
    | _ c d =>
      change key a b = key c d → _
      intro h
      have lt (x y z t : ℕ) (e : max x y < max z t) : key x y < key z t := by
        have hh : (max x y + 1)^2 ≤ (max z t)^2 := Nat.pow_le_pow_left e _
        rw [Nat.pow_two, Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hh
        have : min x y ≤ max x y := le_trans (min_le_left _ _) (le_max_left _ _)
        unfold key; rw [Nat.pow_two]; omega
      have e : max a b = max c d :=
        le_antisymm (le_of_not_gt fun u => (lt _ _ _ _ u).ne h.symm)
          (le_of_not_gt fun u => (lt _ _ _ _ u).ne h)
      unfold key at h
      rw [e] at h
      rw [Sym2.eq_iff]
      omega
def value (a b : ℕ) := 64 ^ key a b
def weight : List ℕ → ℕ
  | x :: y :: t => value x y + weight (y :: t)
  | _ => 0
def ringVal : List ℕ → ℕ
  | [] => 0
  | a :: t => weight (a :: (t ++ [a]))
def allVal : Words ℕ → ℕ
  | [] => 0
  | p :: t => ringVal p + allVal t
def sumKey (l : List (Sym2 ℕ)) := powerSum (l.map edgeKey)
theorem sumKey_app (l r : List (Sym2 ℕ)) : sumKey (l ++ r) = sumKey l + sumKey r := by
  induction l with
  | nil => simp [sumKey,powerSum]
  | cons a l ih =>
    change 64^edgeKey a + sumKey (l ++ r) = 64^edgeKey a + sumKey l + sumKey r
    rw [ih,Nat.add_assoc]
theorem weight_eq (l : List ℕ) : weight l = sumKey (links l) := by
  match l with
  | [] | [_] => rfl
  | x :: y :: t =>
    rw [weight,weight_eq (y::t)]
    rfl
theorem allVal_eq (T : Words ℕ) : allVal T = sumKey (T.flatMap wrap) := by
  induction T with
  | nil => rfl
  | cons p l ih =>
    rw [allVal,ih,List.flatMap_cons,sumKey_app]
    congr 1
    cases p with
    | nil => rfl
    | cons a t => exact weight_eq _
theorem sumKey_inj {l r : List (Sym2 ℕ)} (hl : l.length < 64) (hr : r.length < 64)
    (e : sumKey l = sumKey r) : l.Perm r := by
  have h := power_perm (l.map edgeKey) (r.map edgeKey) (by simpa) (by simpa) e
  have inv := Function.leftInverse_invFun key_inj
  simpa [List.map_map,inv.comp_eq_id] using h.map (Function.invFun edgeKey)
def sizeW : Words ℕ → ℕ
  | [] => 0
  | p :: ps => p.length + sizeW ps
theorem sizeLinks (p : List ℕ) : (links p).length ≤ p.length := by
  simp [links]
theorem size_eq (U : Words ℕ) : (U.flatMap wrap).length = sizeW U := by
  induction U with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons,List.length_append,ih,sizeW]
    cases p <;> simp [wrap,links]
def distinct : List ℕ → Bool
  | [] => true
  | a :: t => a < 10 && !t.contains a && distinct t
theorem dist_spec (l : List ℕ) :
    distinct l = true ↔ l.Nodup ∧ ∀ i ∈ l, i < 10 := by
  induction l with
  | nil => simp [distinct]
  | cons a t ih =>
    simp [distinct,ih]
    grind
def pass (U : Words ℕ) := ZeroForm U ∨ ∃ p q R, linkCheck U p q R = true
def test (U : Words ℕ) (p q : List ℕ) (R : Words ℕ) :=
  sizeW U < 64 && p.length + q.length + sizeW R < 64 &&
  R.length + 1 ≤ U.length &&
  (p :: q :: R).all (fun w => 3 ≤ w.length && distinct w) &&
  allVal U == weight p + weight q + allVal R
theorem test_ok {U R : Words ℕ} {p q : List ℕ}
    (h : test U (8 :: p ++ [9]) (8 :: q ++ [9]) R = true) : pass U := by
  refine .inr ⟨8 :: p ++ [9],8 :: q ++ [9],R,checkIff.mpr ?_⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,dist_spec,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn,hm⟩,hr⟩,hg⟩,he⟩ := h
  refine ⟨hg,⟨rfl,List.getLast?_concat⟩,⟨rfl,List.getLast?_concat⟩,hr,?_⟩
  apply sumKey_inj (by rw [size_eq]; exact hn)
  · rw [List.length_append,List.length_append,size_eq]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (sizeLinks _) (sizeLinks _)) (Nat.le_refl _)) hm
  rw [sumKey_app,sumKey_app,← weight_eq,← weight_eq,← allVal_eq,← allVal_eq]
  exact he
def digits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,n => (n &&& 15) :: digits k (n >>> 4)
def unpack : ℕ → ℕ → Words ℕ × ℕ
  | 0,n => ([],n)
  | k+1,n =>
    let m := n &&& 15
    let t := unpack k (n >>> (4*m+4))
    (digits m (n >>> 4) :: t.1,t.2)
def zeroB : Words ℕ → Bool
  | [p,q] => zeros.any fun l => [p,q] == duoForm l
  | U => U == triple
theorem zero_ok {U : Words ℕ} (h : zeroB U = true) : ZeroForm U := by
  unfold zeroB at h
  split at h
  · exact .inr (by simpa using h)
  · exact .inl (eq_of_beq h)
def verify (U : Words ℕ) (n : ℕ) : ℕ :=
  let r := n &&& 15
  if r == 15 then if zeroB U then n >>> 4 else 0
  else
    let k := (n >>> 4) &&& 15
    let p := digits k (n >>> 8)
    let s := n >>> (4*k+8)
    let j := s &&& 15
    let q := digits j (s >>> 4)
    let t := unpack r (s >>> (4*j+4))
    if test U (8 :: p ++ [9]) (8 :: q ++ [9]) t.1 then t.2 else 0
theorem verify_ok {U : Words ℕ} {n : ℕ} (h : verify U n ≠ 0) : pass U := by
  unfold verify at h
  dsimp only at h
  split at h
  · split at h
    · exact .inl (zero_ok (by assumption))
    · contradiction
  split at h
  · exact test_ok (by assumption)
  · contradiction
end BWork
namespace BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
variable {A B : Type}
theorem links_map (f : A → B) (l : List A) :
    links (l.map f) = (links l).map (Sym2.map f) := by
  match l with
  | [] | [_] => rfl
  | a :: b :: t =>
    rw [List.map_cons,List.map_cons,ls,ls,List.map_cons,← List.map_cons,links_map]
    rfl
theorem wrap_map (f : A → B) (l : List A) :
    wrap (l.map f) = (wrap l).map (Sym2.map f) := by
  rw [wrap,← List.map_take,← List.map_append,links_map]; rfl
theorem wraps_map (f : A → B) (T : Words A) :
    (T.map (List.map f)).flatMap wrap = (T.flatMap wrap).map (Sym2.map f) := by
  induction T with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons,List.map_cons,List.map_append,ih,wrap_map]
omit [Fintype V] in
theorem links_rev (p : List V) : links p.reverse = (links p).reverse := by
  match p with
  | [] | [_] => rfl
  | a :: b :: t =>
    rw [ls,List.reverse_cons,List.reverse_cons, List.append_assoc,List.singleton_append,
      linkcat,← List.reverse_cons, links_rev (b::t),List.reverse_cons]
    rw [show links [b,a] = [s(a,b)] by rw [ls,Sym2.eq_swap]; rfl]
theorem splitReverse (h : Splits T.reverse z u) : Splits T u z := by
  obtain ⟨p,q,R,⟨a,b,c,d⟩,⟨e,f,g,i⟩,hr,n,he⟩ := h
  refine ⟨p.reverse,q.reverse,R,by simp [PathEnds,a,b,c,d],by simp [PathEnds,e,f,g,i],
    hr,by simpa using n,?_⟩
  rw [links_rev,links_rev]
  exact ((List.reverse_perm T).symm.flatMap_right _).trans (he.trans
    (((List.reverse_perm _).symm.append (List.reverse_perm _).symm).append_right _))
def Respects (f : V → ℕ) (T : Words V) (U : Words ℕ) :=
  List.Forall₂ (fun p q => SameRing (p.map f) q) T U
theorem relabel {U : Words ℕ} {f : V → ℕ} {g : ℕ → V} (hg : Function.LeftInverse g f)
    (h : Respects f T U) :
    (∀ i ∈ U.flatten, f (g i) = i) ∧
    (T.flatMap wrap).Perm ((U.flatMap wrap).map (Sym2.map g)) := by
  unfold Respects at h
  induction h with
  | nil => simp
  | @cons p q t s h _ ih =>
    have ht := turn_same.mpr h
    have hw := ht.map g
    rw [List.map_map,hg.comp_eq_id,List.map_id] at hw
    refine ⟨?_,?_⟩
    · intro i hi
      rw [List.flatten_cons,List.mem_append] at hi
      rcases hi with e|e
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp (ht.perm.mem_iff.mpr e)
        rw [hg x]
      · exact ih.1 i e
    · rw [List.flatMap_cons,List.flatMap_cons,List.map_append,← wrap_map]
      exact hw.wrap.append ih.2
theorem pull {U : Words ℕ} {f : V → ℕ} (hi : Function.Injective f)
    (ha : f u = 8) (hb : f z = 9) (h : Respects f T U) (hs : Splits U 8 9) :
    Splits T u z := by
  let _ : Nonempty V := ⟨u⟩
  let g := Function.invFun f
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun hi
  obtain ⟨hu,hper⟩ := relabel hg h
  obtain ⟨p,q,R,hp,hq,hr,n,he⟩ := hs
  have simple (l : List ℕ) (hn : 3 ≤ l.length) (hd : l.Nodup)
      (sub : links l ⊆ links p ++ links q ++ R.flatMap wrap) : (l.map g).Nodup := by
    have eq : (l.map g).map f = l := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id l]
      apply List.map_congr_left
      intro x hx
      obtain ⟨e,he',hh⟩ := pointEdge hx (by omega)
      obtain ⟨w,hw,hew⟩ := List.mem_flatMap.mp (he.mem_iff.mpr (sub he'))
      exact hu x (List.mem_flatten.mpr ⟨w,hw,wm hew hh⟩)
    exact List.Nodup.of_map f (by rwa [eq])
  have hu' : g 8 = u := by rw [← ha,hg u]
  have hz' : g 9 = z := by rw [← hb,hg z]
  have path (l : List ℕ) (hl : PathEnds l 8 9)
      (sub : links l ⊆ links p ++ links q ++ R.flatMap wrap) : PathEnds (l.map g) u z := by
    obtain ⟨a,b,c,d⟩ := hl
    exact ⟨by simp [a,hu'],by simp [b,hz'],by simpa,simple l c d sub⟩
  refine ⟨p.map g,q.map g,R.map (List.map g), path p hp ?_,path q hq ?_,?_,?_,?_⟩
  · intro e he; simp [he]
  · intro e he; simp [he]
  · intro w hw
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hn,hd⟩ := hr _ hl
    exact ⟨by simpa,simple _ hn hd fun e he =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hl,linksWrap he⟩)⟩
  · rw [List.length_map,show T.length = U.length from List.Forall₂.length_eq h]
    exact n
  · rw [links_map,links_map,wraps_map,← List.map_append,← List.map_append]
    exact hper.trans (he.map _)
theorem chain_law_of_checked {b : ℕ} {two : Bool} (hb : b ≤ 8) (h : CheckedChains b two) :
    ChainLaw b two := by
  intro X _ _ T a c hn hl hc ht
  obtain ⟨U,hu,he⟩ := chain_normal_forms hb hn hl hc
  have eq : U.length = T.length := by
    obtain ⟨f,_,_,⟨_,_,h⟩|⟨_,_,h⟩⟩ := he
    · exact h.length_eq.symm
    · simpa using h.length_eq.symm
  rcases h U hu (by rwa [eq]) with zero|⟨p,q,R,hp⟩
  · exact .inr ⟨U,zero,he⟩
  have hs : Splits U 8 9 := ⟨_,_,_,chain_check_sound hp⟩
  left
  obtain ⟨f,hi,_,⟨e,g,h⟩|⟨e,g,h⟩⟩ := he
  · exact pull hi e g h hs
  · exact splitReverse (pull hi g e h hs)
end BWork
namespace BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
theorem rot_filter {A : Type} {p q : List A} (h : p.IsRotated q) (f : A → Bool) :
    (p.filter f).IsRotated (q.filter f) := by
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn]
  rw [List.filter_append]
  conv => lhs; rw [← List.take_append_drop n p,List.filter_append]
  exact List.isRotated_append
theorem Turn.filter {A : Type} {p q : List A} (h : Turn p q) (f : A → Bool) :
    Turn (p.filter f) (q.filter f) := by
  rcases h with h|h
  · exact .inl (rot_filter h f)
  · exact .inr (by simpa using rot_filter h f)
theorem zero_info : ∀ s ∈ zeros, 6 ≤ s.length ∧ s.length ≤ 8 ∧ s.Perm (List.range s.length) := by
  have ht : zeros.all (fun s => 6 ≤ s.length && s.length ≤ 8 &&
      decide (s.Perm (List.range s.length))) = true := by decide +kernel
  simpa [List.all_eq_true,and_assoc] using ht
theorem orbitFrom {s : List ℕ} (hs : s ∈ zeros) {f : V → ℕ} (hi : Function.Injective f)
    (hp : p.Nodup) (hq : q.Perm p)
    (hl : p.map f = List.range s.length ∨ p.reverse.map f = List.range s.length)
    (hr : q.map f = s ∨ q.reverse.map f = s) :
    p.length = s.length ∧ rel p q ∈ orbit s ∧ rel q p ∈ orbit s := by
  obtain ⟨l,el,fl⟩ : ∃ l : List V, (p = l ∨ p = l.reverse) ∧ l.map f = List.range s.length := by
    rcases hl with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (List.reverse_reverse _).symm,h⟩
  obtain ⟨r,er,fr⟩ : ∃ r : List V, (q = r ∨ q = r.reverse) ∧ r.map f = s := by
    rcases hr with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (List.reverse_reverse _).symm,h⟩
  have h1 : p.Perm l := el.elim (by rintro rfl;exact .refl _) (by rintro rfl;exact List.reverse_perm _)
  have h2 : q.Perm r := er.elim (by rintro rfl;exact .refl _) (by rintro rfl;exact List.reverse_perm _)
  have h3 := h2.symm.trans (hq.trans h1)
  have len : l.length = s.length := by simpa using congrArg List.length fl
  have e := relEval (f:=f) h3 (by rwa [len])
  rw [fr] at e
  refine ⟨h1.length_eq.trans len,?_⟩
  rw [e,orbit_rel (h1.nodup_iff.mp hp) h3]
  rcases el with rfl|rfl <;> rcases er with rfl|rfl <;> simp
def common (p q : List V) := p.filter (fun x => decide (x ∈ q))
theorem commonPerm (hp : p.Nodup) (hq : q.Nodup) : (common q p).Perm (common p q) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (hq.filter _) (hp.filter _)
  ext; simp [common,and_comm]
theorem compress_pair (hp : p.Nodup) (hq : q.Nodup) (hu : u ∉ q) (hz : z ∉ p)
    {l r : List V} (a : Turn p (u::l)) (b : Turn q (z::r)) :
    let X := compress [p,q] u z
    ∃ P Q, X = [P,Q] ∧ Turn P (u::common l r) ∧ Turn Q (z::common r l) := by
  let k := keep [p,q] u z
  have lu := (List.nodup_cons.mp (a.perm.nodup_iff.mp hp)).1
  have rz := (List.nodup_cons.mp (b.perm.nodup_iff.mp hq)).1
  have e (x) : k x = true ↔ x = u ∨ x = z ∨ x ∈ p ∧ x ∈ q := by
    simp only [k,keep,decide_eq_true_eq,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.count_append,← List.count_pos_iff]
    have := List.nodup_iff_count_le_one.mp hp x
    have := List.nodup_iff_count_le_one.mp hq x
    rw [show 2 ≤ p.count x + q.count x ↔ 0 < p.count x ∧ 0 < q.count x by omega]
  have eu : k u = true := (e u).mpr (.inl rfl)
  have ez : k z = true := (e z).mpr (.inr (.inl rfl))
  have eq1 : l.filter k = common l r := by
    apply List.filter_congr
    intro x hx
    have hx' := a.perm.mem_iff.mpr (List.mem_cons_of_mem u hx)
    have nu : x ≠ u := by rintro rfl; contradiction
    have nz : x ≠ z := by rintro rfl; contradiction
    rw [Bool.eq_iff_iff,e,decide_eq_true_eq]
    simp [nu,nz,hx',b.perm.mem_iff]
  have eq2 : r.filter k = common r l := by
    apply List.filter_congr
    intro x hx
    have hx' := b.perm.mem_iff.mpr (List.mem_cons_of_mem z hx)
    have nu : x ≠ u := by rintro rfl; contradiction
    have nz : x ≠ z := by rintro rfl; contradiction
    rw [Bool.eq_iff_iff,e,decide_eq_true_eq]
    simp [nu,nz,hx',a.perm.mem_iff]
  exact ⟨p.filter k,q.filter k,rfl,by simpa [eu,eq1] using a.filter k,
    by simpa [ez,eq2] using b.filter k⟩
theorem tailsMap {f : V → ℕ} {t : ℕ} {s : List ℕ} (hi : Function.Injective f)
    (h : Turn p (u::w)) (hm : SameRing (p.map f) (t::s)) (he : f u = t)
    (hn : u ∉ w) : w.map f = s ∨ w.reverse.map f = s := by
  have e := (h.symm.map f).trans (turn_same.mpr hm)
  rw [List.map_cons,he] at e
  have ne : t ∉ w.map f := by simpa [← he,hi.eq_iff]
  simpa [eq_comm] using e.tails ne
theorem badInfo {l r : List V} (h : BadPair p q u z) (hp : p.Nodup) (hq : q.Nodup)
    (hu : u ∉ q) (hz : z ∉ p) (a : Turn p (u::l)) (b : Turn q (z::r)) :
    6 ≤ (common l r).length ∧ ∃ s ∈ zeros,
      rel (common l r) (common r l) ∈ orbit s ∧ rel (common r l) (common l r) ∈ orbit s := by
  obtain ⟨P,Q,eq,hP,hQ⟩ := compress_pair hp hq hu hz a b
  obtain ⟨U,zero,f,hi,hb,hf⟩ := h
  rw [eq] at hf
  have dl := List.nodup_cons.mp (a.perm.nodup_iff.mp hp)
  have dr := List.nodup_cons.mp (b.perm.nodup_iff.mp hq)
  have dl' : u ∉ common l r := fun h => dl.1 (List.mem_filter.mp h).1
  have dr' : z ∉ common r l := fun h => dr.1 (List.mem_filter.mp h).1
  have per := commonPerm dl.2 dr.2
  rcases zero with rfl|⟨s,hs,rfl⟩
  · rcases hf with ⟨_,_,h⟩|⟨_,_,h⟩ <;> have := h.length_eq <;> simp [triple] at this
  have size := (zero_info s hs).1
  rcases hf with ⟨ha,hb,hf⟩|⟨ha,hb,hf⟩
  · change List.Forall₂ _ [P,Q] [8::List.range s.length,9::s] at hf
    rw [List.forall₂_cons,List.forall₂_cons] at hf
    have x := tailsMap hi hP hf.1 ha dl'
    have y := tailsMap hi hQ hf.2.1 hb dr'
    obtain ⟨le,a,b⟩ := orbitFrom hs hi (dl.2.filter _) per x y
    exact ⟨le.symm ▸ size,s,hs,a,b⟩
  · change List.Forall₂ _ [Q,P] [8::List.range s.length,9::s] at hf
    rw [List.forall₂_cons,List.forall₂_cons] at hf
    have x := tailsMap hi hQ hf.1 hb dr'
    have y := tailsMap hi hP hf.2.1 ha dl'
    obtain ⟨le,a,b⟩ := orbitFrom hs hi (dr.2.filter _) per.symm x y
    exact ⟨by rw [← per.length_eq];exact le.symm ▸ size,s,hs,b,a⟩
theorem partnerOfRel {l r : List V} (hp : (u::l).Nodup) (hq : (z::r).Nodup)
    (hu : u ∉ z::r) (hz : z ∉ u::l)
    {s : List ℕ} (hs : s ∈ zeros) (he : rel (common l r) (common r l) ∈ orbit s)
    (f : V → ℕ) (hi : Function.Injective f) (hb : ∀ x, f x < 10) :
    Partner ((u::l).map f) (f z) ((z::r).map f) := by
  refine ⟨hq.map hi,rfl,?_,?_,by simp,?_,s,hs,_,he,(common l r).map f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact hb _
  · simpa [hi.eq_iff] using hz
  · simp [hi.eq_iff]; grind
  · exact (List.filter_sublist (p:=fun x => decide (x ∈ r)) (l:=l)).map f
  · have := commonPerm (List.nodup_cons.mp hp).2 (List.nodup_cons.mp hq).2
    simpa [rel] using this.length_eq.symm
  · change (r.map f).filter (fun i => (List.map f (u::l)).contains i) = _
    rw [List.filter_map]
    have eq : r.filter ((fun i => (List.map f (u::l)).contains i) ∘ f) = common r l := by
      apply List.filter_congr
      intro x hx
      have ne : x ≠ u := fun e => hu (e ▸ List.mem_cons_of_mem z hx)
      rw [Bool.eq_iff_iff]
      simp [hi.eq_iff,ne]
    rw [eq,rel,List.map_map]
    apply List.map_congr_left
    intro x hx
    have hm := (commonPerm (List.nodup_cons.mp hp).2 (List.nodup_cons.mp hq).2).mem_iff.mp hx
    simp [List.getElem?_idxOf hm]
theorem selectND (hd : T.Nodup) (hs : T ⊆ C) : Selected T C := by
  obtain ⟨l,h1,h2⟩ := List.subperm_iff.mp (hd.subperm hs)
  obtain ⟨r,hr⟩ := h2.exists_perm_append
  exact ⟨r,h1.symm.trans hr⟩
def Route (C T : Words V) (u z : V) := T ⊆ C ∧ ([u] :: T ++ [[z]]).IsChain Meets
theorem routeWalk (hc : Cover G C) (h : G.Walk u z) (p : List V) (hp : u ∈ p) :
    ∃ T : Words V, T ⊆ C ∧ (p :: T ++ [[z]]).IsChain Meets := by
  induction h generalizing p with
  | nil =>
    exact ⟨[],by simp, List.isChain_pair.mpr ⟨_,hp,List.mem_singleton_self _⟩⟩
  | @cons a b c hadj h ih =>
    have hh : s(a,b) ∈ C.flatMap wrap := List.count_pos_iff.mp (by
      change 0 < total C _
      rw [hc.2 _ hadj];decide)
    obtain ⟨q,hq,hq'⟩ := List.mem_flatMap.mp hh
    obtain ⟨T,hT,ht⟩ := ih q (wm hq' (by simp))
    refine ⟨q::T,List.cons_subset.mpr ⟨hq,hT⟩,?_⟩
    exact List.IsChain.cons_cons ⟨a,hp,wm hq' (by simp)⟩ ht
theorem route_min {P : Words V → Prop} (h : ∃ T, P T) :
    ∃ T, P T ∧ ∀ S, P S → T.length ≤ S.length := by
  have he : ∃ n : ℕ, ∃ T, P T ∧ T.length = n := by
    obtain ⟨T,ht⟩ := h; exact ⟨_,T,ht,rfl⟩
  obtain ⟨T,ht,e⟩ := Nat.find_spec he
  exact ⟨T,ht,fun S hs => e ▸ Nat.find_min' he ⟨S,hs,rfl⟩⟩
theorem splice (h : Route C T u z) (mi : ∀ S, Route C S u z → T.length ≤ S.length)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ T.length)
    (hp : ([u] :: T.take i).getLast? = some p)
    (hq : (T.drop j ++ [[z]]).head? = some q) :
    Meets p q ↔ i = j := by
  have cut (k : ℕ) : (([u] :: T.take k) ++ (T.drop k ++ [[z]])).IsChain Meets := by
    simpa [← List.append_assoc] using h.2
  constructor
  · intro meet
    have hs : Route C (T.take i ++ T.drop j) u z := by
      refine ⟨?_,?_⟩
      · intro w hw
        exact h.1 ((List.mem_append.mp hw).elim List.mem_of_mem_take List.mem_of_mem_drop)
      · have hc := (cut i).left_of_append.append (cut j).right_of_append (by
          simpa [hp,hq] using meet)
        simpa [List.append_assoc] using hc
    have := mi _ hs
    simp only [List.length_append,List.length_take,List.length_drop] at this
    omega
  · rintro rfl
    have := (List.isChain_append.mp (cut i)).2.2
    simpa [hp,hq] using this
theorem linearND (h : Linear T u z) : T.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  have aux (i j : Fin T.length) (e : T.get i = T.get j) (lt : i.val < j.val) : False := by
    by_cases hi : i.val = 0
    · have := (h.2.2.2.1 j).1.mp (e ▸ (h.2.2.2.1 i).1.mpr hi); omega
    let k : Fin T.length := ⟨i.val-1,by omega⟩
    have hk : k.val + 1 = i.val := by dsimp [k];omega
    have hm := (h.2.2.2.2 k i (by omega)).mpr hk
    rw [e] at hm
    have := (h.2.2.2.2 k j (by omega)).mp hm
    omega
  intro i j e
  exact Fin.ext (le_antisymm (le_of_not_gt (aux j i e.symm)) (le_of_not_gt (aux i j e)))
theorem routeLinear (hc : Cover G C) (hne : u ≠ z) (hn : ¬ Joint C u z)
    (h : Route C T u z) (mi : ∀ S, Route C S u z → T.length ≤ S.length) :
    Linear T u z := by
  have first (i : Fin T.length) : ([u] :: T.take (i.val+1)).getLast? = some (T.get i) := by
    rw [List.take_succ_eq_append_getElem i.isLt,← List.cons_append,List.getLast?_concat]
    rfl
  have last (i : Fin T.length) : (T.drop i.val ++ [[z]]).head? = some (T.get i) := by
    rw [List.drop_eq_getElem_cons i.isLt,List.cons_append,List.head?_cons];rfl
  have ends (i : Fin T.length) :=
    And.intro (splice h mi 0 i.val (Nat.zero_le _) i.isLt.le (p:=[u]) rfl (last i))
      (splice h mi (i.val+1) T.length i.isLt le_rfl (first i)
        (q:=[z]) (by simp))
  have et (i : Fin T.length) :
      (u ∈ T.get i ↔ i.val = 0) ∧ (z ∈ T.get i ↔ i.val+1 = T.length) := by
    simpa [Meets,eq_comm (a:=0)] using ends i
  refine ⟨hne,?_,?_,et,fun i j lt => splice h mi _ _ lt j.isLt.le (first i) (last j)⟩
  · by_contra! e
    by_cases h0 : T.length = 0
    · have := h.2
      simp [List.length_eq_zero_iff.mp h0,Meets,hne] at this
    let i : Fin T.length := ⟨0,by omega⟩
    exact hn ⟨_,h.1 (List.get_mem T i),(et i).1.mpr rfl,
      (et i).2.mpr (by dsimp [i];omega)⟩
  · intro p hp
    have hi := hc.1 _ (h.1 hp)
    exact ⟨hi.2.1,le_trans (by decide) hi.1⟩
theorem shortest_cover_chain (hc : Cover G C) (h : G.Connected) (hne : u ≠ z)
    (hn : ¬ Joint C u z) : ∃ T, Shortest C T u z := by
  obtain ⟨walk⟩ := h u z
  have hr : ∃ T, Route C T u z := routeWalk hc walk [u] (by simp)
  obtain ⟨T,hT,hmin⟩ := route_min hr
  have hlin := routeLinear hc hne hn hT hmin
  obtain ⟨S,⟨hs,hl⟩,hmi⟩ := route_min (P:=fun S => Selected S C ∧ Linear S u z)
    ⟨T,selectND (linearND hlin) hT.1,hlin⟩
  exact ⟨S,hs,hl,fun Q hq lq => hmi Q ⟨hq,lq⟩⟩
def Delta (a b x : V) (l r : List (Sym2 V)) :=
  ∀ e, r.count e + [s(a,b)].count e = l.count e + [s(a,x),s(x,b)].count e
theorem pathSub {a b : V} (hp : PathEnds p u z) (he : s(a,b) ∈ links p) (hx : x ∉ p) :
    ∃ q, PathEnds q u z ∧ Delta a b x (links p) (links q) := by
  obtain ⟨l,c,d,r,rfl,h⟩ := linkEdge he
  refine ⟨l ++ c :: x :: d :: r,?_,?_⟩
  · obtain ⟨h1,h2,h3,h4⟩ := hp
    refine ⟨?_,?_,?_,?_⟩
    · cases l <;> exact h1
    · simp [List.getLast?_append] at h2 ⊢; exact h2
    · simp at h3 ⊢; omega
    · have h' := (List.nodup_cons.mpr ⟨hx,h4⟩)
      have eq := (List.perm_middle (l₁ := l ++ [c]) (l₂ := d :: r) (a := x)).nodup_iff
      simp only [List.append_assoc, List.singleton_append] at eq
      exact eq.mpr h'
  · intro e
    rw [linkcat,linkcat l c (d::r),ls c x,ls x d,ls c d]
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [List.count_append,List.count_cons,List.count_nil]; omega
    · rw [Sym2.eq_swap (a:=a) (b:=b),Sym2.eq_swap (a:=a) (b:=x),Sym2.eq_swap (a:=x) (b:=b)]
      simp only [List.count_append,List.count_cons,List.count_nil]; omega
theorem ringSub {a b : V} (hp : 3 ≤ p.length ∧ p.Nodup)
    (he : s(a,b) ∈ wrap p) (hx : x ∉ p) :
    ∃ q, (3 ≤ q.length ∧ q.Nodup) ∧ Delta a b x (wrap p) (wrap q) := by
  obtain ⟨l,h,r⟩ := ringEdge hp.2 hp.1 he
  have hn := h.nodup_iff.mpr hp.2
  have hm : x ∉ a :: b :: l := fun hh => hx (h.mem_iff.mp hh)
  refine ⟨a :: x :: b :: l,⟨by simp,by simpa [ne_comm] using
    (List.Perm.swap a x (b::l)).nodup_iff.mp (List.nodup_cons.mpr ⟨hm,hn⟩)⟩,?_⟩
  intro e
  rw [← r.count_eq, wrapSelf, wrapTail]
  simp only [List.tail_cons,List.count_cons,List.count_nil]
  omega
theorem famSub {a b : V} (h : ∀ p ∈ T, 3 ≤ p.length ∧ p.Nodup)
    (he : s(a,b) ∈ T.flatMap wrap) (hx : ∀ p ∈ T, x ∉ p) :
    ∃ R : Words V, (∀ p ∈ R, 3 ≤ p.length ∧ p.Nodup) ∧ R.length = T.length ∧
      Delta a b x (T.flatMap wrap) (R.flatMap wrap) := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,d⟩ := ringSub (h p hp) he (hx p hp)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
  refine ⟨l ++ q :: r,?_,by simp,?_⟩
  · simp only [List.mem_append,List.mem_cons] at h ⊢; grind
  · intro e
    simp only [List.flatMap_append,List.flatMap_cons,List.count_append]
    have := d e; omega
theorem outSub {a b : V} (hs : Splits T u z) (hx : x ∉ T.flatten)
    (he : s(a,b) ∈ T.flatMap wrap) (hl : T.length = C.length)
    (d : Delta a b x (T.flatMap wrap) (C.flatMap wrap)) :
    Splits C u z := by
  obtain ⟨p,q,R,hp,hq,hr,n,eq⟩ := hs
  have no (e) (he : e ∈ links p ++ links q ++ R.flatMap wrap) (hh : x ∈ e) : False := by
    obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp (eq.mem_iff.mpr he)
    exact hx (List.mem_flatten.mpr ⟨l,hl,wm hm hh⟩)
  have el (e) := eq.count_eq e
  simp only [List.count_append] at el
  have hh := eq.mem_iff.mp he
  simp only [List.mem_append] at hh
  rcases hh with (ha|ha)|ha
  · obtain ⟨p',hp',d'⟩ := pathSub (x:=x) hp ha (by
      intro hm
      obtain ⟨e,he,hh⟩ := pointEdge hm (le_trans (by decide : 2 ≤ 3) hp.2.2.1)
      exact no e (by simp [he]) hh)
    refine ⟨p',q,R,hp',hq,hr,n.trans_eq hl,List.perm_iff_count.mpr fun e => ?_⟩
    simp only [List.count_append]
    have := el e; have := d e; have := d' e; omega
  · obtain ⟨q',hq',d'⟩ := pathSub (x:=x) hq ha (by
      intro hm
      obtain ⟨e,he,hh⟩ := pointEdge hm (le_trans (by decide : 2 ≤ 3) hq.2.2.1)
      exact no e (by simp [he]) hh)
    refine ⟨p,q',R,hp,hq',hr,n.trans_eq hl,List.perm_iff_count.mpr fun e => ?_⟩
    simp only [List.count_append]
    have := el e; have := d e; have := d' e; omega
  · obtain ⟨R',hr',n',d'⟩ := famSub (x:=x) hr ha (by
      intro p hp hm
      obtain ⟨e,he,hh⟩ := pointEdge hm (le_trans (by decide : 2 ≤ 3) (hr _ hp).1)
      exact no e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hp,linksWrap he⟩)) hh)
    refine ⟨p,q,R',hp,hq,hr',by omega,List.perm_iff_count.mpr fun e => ?_⟩
    simp only [List.count_append]
    have := el e; have := d e; have := d' e; omega
def skipV (x : V) (a : V) := decide (a ≠ x)
theorem delRing (hx : x ∈ p) (hn : p.Nodup) (hl : 2 ≤ (p.filter (skipV x)).length) :
    ∃ a b, s(a,b) ∈ wrap (p.filter (skipV x)) ∧
      Delta a b x (wrap (p.filter (skipV x))) (wrap p) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have hm := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hn)
  have h1 : l.filter (skipV x) = l := List.filter_eq_self.mpr fun a ha =>
    decide_eq_true fun h => hm.1 (List.mem_append_left _ (h ▸ ha))
  have h2 : r.filter (skipV x) = r := List.filter_eq_self.mpr fun a ha =>
    decide_eq_true fun h => hm.1 (List.mem_append_right _ (h ▸ ha))
  have e : (l ++ x :: r).filter (skipV x) = l ++ r := by
    rw [List.filter_append,h1,List.filter_cons_of_neg (by simp [skipV]),h2]
  rw [e] at hl ⊢
  have eq := wrapSwap (x::r) l
  rw [List.cons_append] at eq
  have eq' := wrapSwap r l
  have lg : 2 ≤ (r ++ l).length := by simp at hl ⊢; omega
  generalize r ++ l = t at eq eq' lg
  match t with
  | [] => simp at lg
  | a :: t =>
    induction t using List.reverseRecOn with
    | nil => simp at lg
    | append_singleton t b _ =>
      rw [← List.cons_append] at eq eq'
      refine ⟨b,a,eq'.mem_iff.mp (by rw [wrapL];simp),?_⟩
      intro e
      rw [← eq.count_eq,← eq'.count_eq,wrapEnds,wrapL]
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
theorem clean (hx : x ∉ T.flatten) : T.map (List.filter (skipV x)) = T := by
  conv => rhs; rw [← List.map_id T]
  apply List.map_congr_left
  intro p hp
  exact List.filter_eq_self.mpr fun a ha => decide_eq_true fun e =>
    hx (List.mem_flatten.mpr ⟨p,hp,e ▸ ha⟩)
theorem liftOne (hn : ∀ p ∈ T, p.Nodup) (hx : T.flatten.count x ≤ 1)
    (hl : ∀ p ∈ T, 2 ≤ (p.filter (skipV x)).length)
    (hs : Splits (T.map (List.filter (skipV x))) u z) : Splits T u z := by
  by_cases h : x ∈ T.flatten
  · obtain ⟨p,hp,hpX⟩ := List.mem_flatten.mp h
    obtain ⟨a,b,he,hd⟩ := delRing hpX (hn _ hp) (hl _ hp)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
    rw [List.flatten_append,List.flatten_cons,List.count_append,List.count_append] at hx
    have h1 := List.count_pos_iff.mpr hpX
    have cl := clean (T:=l) (x:=x) (List.count_eq_zero.mp (by omega))
    have cr := clean (T:=r) (x:=x) (List.count_eq_zero.mp (by omega))
    refine outSub (x:=x) (a:=a) (b:=b) hs ?_ ?_ (by simp) ?_
    · intro hh
      obtain ⟨q,hq,hq'⟩ := List.mem_flatten.mp hh
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
      simp [skipV] at hq'
    · rw [List.map_append,List.map_cons,List.flatMap_append,List.flatMap_cons]
      simp [he]
    · intro e
      simp only [List.map_append,List.map_cons,cl,cr,List.flatMap_append,List.flatMap_cons,
        List.count_append]
      have := hd e; omega
  · rwa [clean h] at hs
def removeSet (s : Finset V) (p : List V) := p.filter fun a => decide (a ∉ s)
theorem liftSet (h : Linear T u z) (s : Finset V)
    (hc : ∀ a ∈ s, keep T u z a ≠ true)
    (hs : Splits (T.map (removeSet s)) u z) : Splits T u z := by
  induction s using Finset.induction_on with
  | empty => simpa [show removeSet (∅ : Finset V) = id by funext p; simp [removeSet]] using hs
  | @insert a s ha ih =>
    have hk := hc a (by simp)
    have low : ¬ 2 ≤ T.flatten.count a := fun hh => hk (decide_eq_true (.inr (.inr hh)))
    have eq : (T.map (removeSet s)).map (List.filter (skipV a)) =
        T.map (removeSet (insert a s)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      simp [removeSet, List.filter_filter,skipV, and_comm]
    apply ih (fun b hb => hc b (by simp [hb]))
    apply liftOne (x:=a)
    · intro p hp
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
      exact (h.2.2.1 w hw).1.filter _
    · have e : (T.map (removeSet s)).flatten.count a = T.flatten.count a := by
        rw [List.count_flatten,List.count_flatten,List.map_map]
        congr 1
        exact List.map_congr_left fun p _ => List.count_filter (decide_eq_true ha)
      rw [e]; omega
    · intro p hp
      have mem := List.mem_map_of_mem (f:=List.filter (skipV a)) hp
      rw [eq] at mem
      obtain ⟨q,hq,hq'⟩ := List.mem_map.mp mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
      rw [← hq']
      apply (keptLen h i).trans
      have eq' : (removeSet (insert a s) (T.get i)).filter (keep T u z) =
          (T.get i).filter (keep T u z) := by
        rw [removeSet,List.filter_filter]
        apply List.filter_congr
        intro b _
        cases ht : keep T u z b with
        | false => simp
        | true => simp [show b ∉ insert a s from fun hb => hc b hb ht]
      rw [← eq']
      exact List.length_filter_le _ _
    · rwa [eq]
theorem link_partition_expand {T : Words V} (h : Linear T u z)
    (hs : Splits (compress T u z) u z) : Splits T u z := by
  let s := Finset.univ.filter fun a => keep T u z a ≠ true
  have eq : removeSet s = List.filter (keep T u z) := by
    funext p
    simp [removeSet,s]
  apply liftSet h s (by simp [s])
  rw [eq]; exact hs
theorem addedCover (hc : Cover G C) (hn : ¬ G.Adj u z) (hu : u ≠ z)
    (hd : ∀ w ∈ D, 3 ≤ w.length ∧ w.Nodup)
    (eq : ∀ e, total D e = total C e + 2 * [s(u,z)].count e) :
    Cover (force G {s(u,z)}) D := by
  have hf (e : Sym2 V) : e ∈ (force G {s(u,z)}).edgeSet ↔ e ∈ G.edgeSet ∨ e = s(u,z) := by
    by_cases hh : e = s(u,z) <;> simp [force,edgeSet_fromEdgeSet,Sym2.mem_diagSet,hh,hu]
  have no (e) (h : e ∉ G.edgeSet) : total C e = 0 := by
    apply List.count_eq_zero.mpr
    intro hh
    obtain ⟨w,hw,he⟩ := List.mem_flatMap.mp hh
    exact h ((hc.1 _ hw).2.2 _ he)
  refine ⟨fun w hw => ⟨(hd _ hw).1,(hd _ hw).2,?_⟩,?_⟩
  · intro e he
    have h : 0 < total D e := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨w,hw,he⟩)
    rw [eq] at h
    rw [hf]
    by_contra! h'
    rw [no e h'.1,List.count_eq_zero.mpr (by simpa using h'.2)] at h
    simp at h
  · intro e he
    rw [eq]
    rcases (hf e).mp he with h|rfl
    · have ne : e ≠ s(u,z) := by rintro rfl;exact hn h
      rw [hc.2 _ h,List.count_eq_zero.mpr (by simpa using ne)]
    · rw [no _ hn];simp
theorem pathWrap (h : PathEnds p u z) : wrap p = links p ++ [s(u,z)] := by
  obtain ⟨a,b,c,_⟩ := h
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp b
  cases l with
  | nil => simp at c
  | cons x l =>
    simp at a
    subst x
    rw [wrapL,Sym2.eq_swap]
theorem chain_close {T : Words V} (hc : Cover G C) (hn : ¬ G.Adj u z) (hne : u ≠ z)
    (ht : Selected T C) (hs : Splits T u z) :
    Budget (force G {s(u,z)}) (C.length + 1) := by
  obtain ⟨D,eq⟩ := ht
  obtain ⟨p,q,R,hp,hq,hr,n,he⟩ := hs
  refine ⟨p::q::(R++D),addedCover hc hn hne ?_ ?_,?_⟩
  · intro w hw
    simp only [List.mem_cons,List.mem_append] at hw
    rcases hw with rfl|rfl|h|h
    · exact hp.2.2
    · exact hq.2.2
    · exact hr _ h
    · have h' := hc.1 w (eq.mem_iff.mpr (List.mem_append_right _ h))
      exact ⟨h'.1,h'.2.1⟩
  · intro e
    unfold total
    rw [(eq.flatMap_right wrap).count_eq,List.flatMap_append,List.count_append,he.count_eq]
    simp only [List.flatMap_cons,List.flatMap_append,pathWrap hp,pathWrap hq,List.count_append]
    omega
  · rw [eq.length_eq]
    simp only [List.length_cons,List.length_append];omega
theorem coverHit (hc : Cover G C) (h : G.Adj x y) :
    ∃ p ∈ C, s(x,y) ∈ wrap p := by
  apply List.mem_flatMap.mp
  apply List.count_pos_iff.mp
  change 0 < total C _
  rw [hc.2 _ h];decide
theorem triangle_switch (hc : Cover G C) (h : G.neighborFinset u = {x,y})
    (hx : G.Adj x z) (hne : x ≠ y) (hn : ¬ G.Adj u z) (hu : u ≠ z)
    (hj : ¬ Joint C u z) :
    ∃ Q, Cover (force G {s(u,z)}) Q ∧ Q.length = C.length := by
  have ux : G.Adj u x := by rw [← mem_neighborFinset,h];simp
  obtain ⟨p,hp,he⟩ := coverHit hc ux.symm
  obtain ⟨q,hq,hf⟩ := coverHit hc hx
  have up := wm he (by simp : u ∈ s(x,u))
  have zq := wm hf (by simp : z ∈ s(x,z))
  have zp : z ∉ p := fun m => hj ⟨_,hp,up,m⟩
  have uq : u ∉ q := fun m => hj ⟨_,hq,m,zq⟩
  have ne : p ≠ q := fun e => uq (e ▸ up)
  obtain ⟨R,eq⟩ := selectND (T:=[p,q]) (C:=C) (by simp [ne]) (by simp [hp,hq])
  change C.Perm (p :: q :: R) at eq
  have vp := hc.1 _ hp
  have vq := hc.1 _ hq
  obtain ⟨P,hP,dP⟩ := ringSub ⟨vp.1,vp.2.1⟩ he zp
  obtain ⟨Q,hQ,dQ⟩ := ringSub ⟨vq.1,vq.2.1⟩ hf uq
  refine ⟨P::Q::R,addedCover hc hn hu ?_ ?_,by rw [eq.length_eq];rfl⟩
  · intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl|rfl|h
    · exact hP
    · exact hQ
    have h' := hc.1 w (eq.mem_iff.mpr (by simp [h]))
    exact ⟨h'.1,h'.2.1⟩
  · intro e
    have d := dP e
    have d' := dQ e
    rw [Sym2.eq_swap (a:=z) (b:=u)] at d
    unfold total
    rw [(eq.flatMap_right wrap).count_eq]
    simp only [List.flatMap_cons,List.count_append,List.count_cons,List.count_nil] at d d' ⊢
    omega
theorem deleteConn (h : KConn G 3) (u : V) : (dropV G u).Connected := by
  let S : Set V := (↑({u} : Finset V) : Set V)ᶜ
  have eq (x : V) : x ∈ S ↔ x ≠ u := by simp [S]
  let f : G.induce S →g dropV G u :=
    { toFun := fun x => ⟨x.val,(eq _).mp x.property⟩
      map_rel' := fun h => h }
  exact (h.2 {u} (by simp)).map f fun x => ⟨⟨x.val,(eq _).mpr x.property⟩,rfl⟩
theorem trim {a b c : Away u} (h : KConn G 3)
    (ns : nbr G u = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (miss : ¬ G.Adj a.val b.val) (ih : AtMost (Fintype.card V - 1)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.Connected ∧ F.neighborFinset u = {a.val,b.val} ∧
      ¬ F.Adj u c.val ∧ force F {s(u,c.val)} = G ∧
      dropV F u = dropV G u ∧ Budget F (Fintype.card V - 2) := by
  let F := G.deleteEdges {s(u,c.val)}
  have le : F ≤ G := fun _ _ h => h.1
  have n (t : Away u) : G.Adj u t.val ↔ t = a ∨ t = b ∨ t = c := by
    have e : G.Adj u t.val ↔ t ∈ nbr G u := by simp [nbr]
    rw [e,ns];simp
  have nn (t : Away u) : F.Adj u t.val ↔ t = a ∨ t = b := by
    rw [deleteEdges_adj,n]
    simp only [Set.mem_singleton_iff,Sym2.eq_iff,Subtype.val_inj]
    have := c.property; have := t.property; grind
  have nf : nbr F u = {a,b} := by ext t; simp [nbr,nn]
  have nd : F.neighborFinset u = {a.val,b.val} := by
    ext x
    rw [mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
    by_cases e : x = u
    · subst x; simp [a.property.symm,b.property.symm]
    exact (nn ⟨x,e⟩).trans (by simp [Subtype.ext_iff])
  have d : dropV F u = dropV G u := by
    ext x y
    change F.Adj x.val y.val ↔ G.Adj x.val y.val
    simp [F,deleteEdges_adj,x.property,y.property]
  have eq : force F {s(u,c.val)} = G := by
    apply edgeSet_inj.mp
    ext e
    have hz : s(u,c.val) ∈ G.edgeSet := (n c).mpr (by simp)
    by_cases e' : e = s(u,c.val)
    · subst e; simp [F,force,edgeSet_fromEdgeSet,Sym2.mem_diagSet,c.property.symm,hz]
    simp [F,force,edgeSet_fromEdgeSet,edgeSet_deleteEdges,e']
  have con := deleteConn h u
  have con' : F.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨a.val,fun x => ?_⟩
    by_cases e : x = u
    · subst x;exact ((nn a).mpr (.inl rfl)).symm.reachable
    have h' : (dropV F u).Connected := by rwa [d]
    exact (h' a ⟨x,e⟩).map (show dropV F u →g F from
      { toFun := Subtype.val, map_rel' := fun h => h })
  refine ⟨F,le,con',?_,by rw [nn];tauto,eq,d,?_⟩
  · ext x
    rw [← nd,mem_neighborFinset,mem_neighborFinset]
  have br := no_cutVertex_bridgeless (three_delete h u)
  have forceBr := connected_force con br {s(a,b)}
  have hc := CWork.away_card u
  have hn := h.1
  obtain ⟨P,hP,hb⟩ := ih _ _ (by omega) hc.le forceBr
  rw [← d] at hP
  obtain ⟨T,ht,nt⟩ := CWork.subdivide_two ab (fun he => miss (le he)) nf hP
  exact ⟨T,ht,by omega⟩
theorem independent_spoke (h : KConn G 3) (hd : G.degree u = 3)
    (hi : Independent (dropV G u) (nbr G u)) (ih : AtMost (Fintype.card V - 1)) :
    ∃ z F, OpenSpoke F u z ∧ F.Connected ∧ force F {s(u,z)} = G ∧
      Budget F (Fintype.card V - 2) := by
  obtain ⟨a,b,c,ab,ac,bc,ns⟩ := Finset.card_eq_three.mp ((CWork.nbr_card G u).trans hd)
  have no (a) (ha : a ∈ nbr G u) (b) (hb : b ∈ nbr G u) : ¬ G.Adj a.val b.val :=
    hi a ha b hb
  obtain ⟨F,le,con,eq,miss,e,_,hb⟩ :=
    trim h ns ab ac bc (no a (by simp [ns]) b (by simp [ns])) ih
  refine ⟨c.val,F,⟨c.property.symm,(con c.val u).degree_pos_left c.property,miss,
    a.val,b.val,fun e => ab (Subtype.ext e),eq,?_,?_,?_⟩,con,e,hb⟩
  · exact fun he => no a (by simp [ns]) b (by simp [ns]) (le he)
  · exact fun he => no c (by simp [ns]) a (by simp [ns]) (le he)
  · exact fun he => no c (by simp [ns]) b (by simp [ns]) (le he)
theorem degreeThree_triangle (h : KConn G 3) (hd : G.degree v = 3)
    (ht : ¬ Independent (dropV G v) (nbr G v)) (ih : AtMost (Fintype.card V - 1)) :
    Small G := by
  have card := (CWork.nbr_card G v).trans hd
  have hn := h.1
  unfold Independent at ht
  push Not at ht
  obtain ⟨a,ha,c,hc,hac⟩ := ht
  have ac := hac.ne
  obtain ⟨b,hb,hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,c} : Finset (Away v)).card < (nbr G v).card by rw [Finset.card_pair ac,card];decide)
  rw [Finset.mem_insert,Finset.mem_singleton,not_or] at hb'
  have ab : a ≠ b := Ne.symm hb'.1
  have bc : b ≠ c := hb'.2
  have ns : nbr G v = {a,b,c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    rw [card,Finset.card_insert_of_notMem (by simp [ab,ac]), Finset.card_pair bc]
  by_cases hadj : G.Adj a.val b.val
  · have br := no_cutVertex_bridgeless (three_delete h v)
    have he := CWork.away_card v
    obtain ⟨P,hp,hP⟩ := ih _ _ (by omega) he.le br
    have fan : Fan P (nbr G v) := by
      rw [ns,show ({a,b,c} : Finset (Away v)) = {c,a,b} by ext; simp;tauto]
      exact CWork.two_edge_fan hp hac.symm hadj bc.symm
    obtain ⟨T,hT,n⟩ := CWork.path_insert hp (by omega) fan
    exact ⟨T,hT,by omega⟩
  obtain ⟨F,_,_,eq,miss,e,d,P,hp,hP⟩ := trim h ns ab ac bc hadj ih
  have ha' : F.Adj a.val c.val := by
    change (dropV F v).Adj a c
    rwa [d]
  have ne : a.val ≠ b.val := fun hh => ab (Subtype.ext hh)
  by_cases hj : Joint P v c.val
  · obtain ⟨T,hT,n⟩ := CWork.chord_split hp c.property.symm miss hj
    rw [e] at hT
    exact ⟨T,hT,by omega⟩
  obtain ⟨T,hT,n⟩ := triangle_switch hp eq ha' ne miss c.property.symm hj
  rw [e] at hT
  exact ⟨T,hT,by omega⟩
end BWork
namespace BWork
variable {p q d t s r l : List ℕ} {x y a i : ℕ}
def flips (w : List ℕ) := w.map (fun i => w.length - 1 - i)
def excepts := (zeros.flatMap orbit).eraseDups
theorem allEx {z : List ℕ} (h : z ∈ zeros) (hr : r ∈ orbit z) :
    (∀ i ∈ r, i < r.length) ∧ r ∈ excepts ∧ r.reverse ∈ excepts ∧
    flips r ∈ excepts ∧ (flips r).reverse ∈ excepts := by
  have check : zeros.all (fun z => (orbit z).all (fun r =>
      r.all (· < r.length) &&
      [r,r.reverse,flips r,(flips r).reverse].all (excepts.contains ·))) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp (List.all_eq_true.mp check z h) r hr
  simpa [List.all_eq_true] using hh
def place (a : ℕ) : List ℕ → Words ℕ
  | [] => [[a]]
  | x :: l => (a::x::l) :: (place a l).map (x :: ·)
theorem place_ok (x : ℕ) (l s : List ℕ) : l ++ x :: s ∈ place x (l ++ s) := by
  induction l with
  | nil => cases s <;> simp [place]
  | cons b l ih =>
    rw [List.cons_append,List.cons_append, place]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)
def injectAll : List ℕ → List ℕ → Words ℕ
  | [],w => [w]
  | i :: l,w => (injectAll l w).flatMap fun t => t :: place i t
theorem inject_ok {k : ℕ → Bool} (hd : p.Nodup) (he : ∀ i ∈ p, k i ≠ true → i ∈ l) :
    p ∈ injectAll l (p.filter k) := by
  induction l generalizing p with
  | nil =>
    rw [injectAll,List.mem_singleton,List.filter_eq_self.mpr (by
      intro i hi;by_contra hn;exact List.not_mem_nil (he i hi hn))]
  | cons a l ih =>
    rw [injectAll,List.mem_flatMap]
    by_cases h : a ∈ p ∧ k a ≠ true
    · have m : p.erase a ∈ injectAll l ((p.erase a).filter k) := by
        refine ih (hd.erase _) ?_
        intro i hi hk
        obtain ⟨hne,hi⟩ := (hd.mem_erase_iff).mp hi
        exact (List.mem_cons.mp (he i hi hk)).resolve_left hne
      rw [← List.erase_filter, List.erase_of_not_mem (by simp [h.2])] at m
      refine ⟨_,m,List.mem_cons_of_mem _ ?_⟩
      obtain ⟨u,v,_,eq,eq'⟩ := List.exists_erase_eq h.1
      rw [eq',eq]
      exact place_ok _ _ _
    · exact ⟨p,ih hd (by
        intro i hi hk
        rcases List.mem_cons.mp (he i hi hk) with rfl | h'
        · exact (h ⟨hi,hk⟩).elim
        · exact h'),List.mem_cons_self⟩
def letters (s r : List ℕ) := r.map (fun i => s[i]?.getD 10)
end BWork
namespace EWork
open BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {v u x y z : V} {C D : Words V} {w p q : List V}
variable {r t l d : List V} {T R : Words V} {f : V → ℕ}
variable {i j : ℕ}
def pairs7 (d : List ℕ) (i : ℕ) :=
  let free := (List.range 10).filter fun x => !d.contains x && x != 9 && x != i
  excepts.flatMap fun r => (List.sublistsLen r.length d.tail).flatMap fun s =>
    (injectAll free (letters s r)).map (9 :: ·)
theorem pairs7_ok {d p : List ℕ} (hp : Partner d 9 p) (hn : i ∉ p) :
    p ∈ pairs7 d i := by
  obtain ⟨hd,h0,hb,_,_,_,z,hz,r,hr,s,hs,hl,he⟩ := hp
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp h0
  obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
  refine List.mem_flatMap.mpr ⟨r,(allEx hz hr).2.1,List.mem_flatMap.mpr ⟨s,
    List.mem_sublistsLen.mpr ⟨hs,hl⟩,List.mem_map.mpr ⟨w,?_,rfl⟩⟩⟩
  change w.filter d.contains = letters s r at he
  rw [← he]
  apply inject_ok hd
  intro a hu ht
  have ha9 : a ≠ 9 := by rintro rfl;contradiction
  have hai : a ≠ i := by rintro rfl;exact hn (.tail _ hu)
  simp [ha9,hai,hb a (.tail _ hu)]
  simpa using ht
def collision7 (j i : ℕ) :=
  let d := 8 :: List.range j
  let l := pairs7 d i
  l.all fun p => l.all fun q =>
    decide (terminalNbr p = terminalNbr q → ∃ e ∈ wrap d, e ∈ wrap p ∧ e ∈ wrap q)
theorem collision7_ok (hl : 6 ≤ j) (hi : j ≤ i) (hb : i ≤ 7) : collision7 j i = true := by
  rcases show j = 6 ∧ i = 6 ∨ j = 6 ∧ i = 7 ∨ j = 7 ∧ i = 7 by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
theorem noRetained9 {d p q : List ℕ} (h : Retained d p q) (h9 : Fintype.card V ≤ 9)
    (hf : ∀ x ∈ d++p++q, ∃ a, f a = x) : False := by
  obtain ⟨⟨j,hl,_,rfl⟩,hp,hq,he,hc⟩ := h
  obtain ⟨i,hi,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.image f).card < (Finset.range 10).card by
      have h := Finset.card_image_le (s := Finset.univ) (f := f)
      rw [Finset.card_univ] at h;rw [Finset.card_range];omega)
  have hn : i ∉ (8::List.range j)++p++q := by
    intro h
    obtain ⟨a,ha⟩ := hf _ h
    exact hne (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩)
  have h9 : 9 ∈ p := by obtain ⟨w,hw⟩ := List.head?_eq_some_iff.mp hp.2.1; simp [hw]
  have hi9 : i ≠ 9 := by rintro rfl; simp [h9] at hn
  simp only [List.mem_append,List.mem_cons,List.mem_range,not_or] at hn
  rw [Finset.mem_range] at hi
  have ht := collision7_ok (j := j) (i := i) hl (by omega) (by omega)
  obtain ⟨e,ha,hb,hg⟩ := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp ht _ (pairs7_ok hp hn.1.2)) _ (pairs7_ok hq hn.2)) he
  have := List.count_pos_iff.mpr ha
  have := List.count_pos_iff.mpr hb
  have := List.count_pos_iff.mpr hg
  specialize hc e
  simp only [total,List.flatMap_cons,List.count_append] at hc
  omega
end EWork
namespace EWork
open BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {v u x y z : V} {C D : Words V} {w p q : List V}
variable {r t l d : List V} {T R : Words V} {f : V → ℕ}
theorem selectTwo (hp : p ∈ C) (hq : q ∈ C) (hne : p ≠ q) : Selected [p,q] C := by
  obtain ⟨D,hD⟩ := CWork.select hp
  obtain ⟨R,hR⟩ := CWork.select ((List.mem_cons.mp (hD.mem_iff.mp hq)).resolve_left hne.symm)
  exact ⟨R,hD.trans (.cons _ hR)⟩
theorem linTwo (hp : Valid G p) (hq : Valid G q) (hu : u ∈ p) (hz : z ∈ q)
    (hn : u ∉ q) (hm : z ∉ p) (hmeet : Meets p q) : Linear [p,q] u z := by
  refine ⟨by rintro rfl; contradiction, le_rfl, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨⟨hp.2.1,le_trans (by decide) hp.1⟩,⟨hq.2.1,le_trans (by decide) hq.1⟩,by simp⟩
  · rintro ⟨i,hi⟩
    change i < 2 at hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [hu,hz,hn,hm]
  rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
  change j < 2 at hj
  change i < j at hij
  obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact iff_of_true hmeet rfl
theorem longMeet (hn : Fintype.card V ≤ 10) (hp : p.Nodup) (hq : q.Nodup)
    (hl : 4 ≤ p.length) (hk : 7 ≤ q.length) : Meets p q := by
  by_contra h
  have nd : (p ++ q).Nodup := List.nodup_append.mpr
    ⟨hp,hq,by rintro x hx _ hy rfl; exact h ⟨x,hx,hy⟩⟩
  have hl' := Finset.card_le_univ (p++q).toFinset
  rw [List.toFinset_card_of_nodup nd,List.length_append] at hl'
  omega
theorem tipForm (hw : Valid G w) (h : Turn w (u::l)) :
    ∃ a b p, l = a::p ++ [b] ∧ a ≠ b ∧ (∀ x, Uses w s(u,x) ↔ x = a ∨ x = b) := by
  have hd := h.perm.nodup_iff.mp hw.2.1
  have hl := hw.1
  rw [h.perm.length_eq] at hl
  cases l with
  | nil => contradiction
  | cons a t =>
    cases t using List.reverseRecOn with
    | nil => contradiction
    | append_singleton p b =>
      exact ⟨a,b,p,rfl,by simp at hd;tauto,fun x =>
        h.wrap.mem_iff.trans (neighbors (p := p) hd x)⟩
theorem tips (hw : Valid G w) (h : Turn w (u::l)) (f : V → ℕ) (i : ℕ) :
    i ∈ terminalNbr ((u::l).map f) ↔ ∃ x, Uses w s(u,x) ∧ f x = i := by
  obtain ⟨a,b,p,rfl,_,he⟩ := tipForm hw h
  simp [terminalNbr,he]
  grind
theorem openTips (hf : OpenSpoke G u z) (hw : Valid G w) (hu : u ∈ w) :
    4 ≤ w.length ∧ (∀ x, Uses w s(u,x) ↔ G.Adj u x) ∧
      ∀ x, G.Adj u x → ¬ G.Adj z x := by
  obtain ⟨a,b,hab,he,hn,hza,hzb⟩ := hf.ends
  obtain ⟨l,h⟩ := turn_at hu
  obtain ⟨c,d,p,rfl,hcd,hh⟩ := tipForm hw h
  have adj (x : V) : G.Adj u x ↔ x = a ∨ x = b := by rw [← mem_neighborFinset, he];simp
  have hc := (adj c).mp (hw.2.2 _ ((hh c).mpr (.inl rfl)))
  have hd := (adj d).mp (hw.2.2 _ ((hh d).mpr (.inr rfl)))
  refine ⟨?_,fun x => by rw [hh,adj];grind,fun x hx => by rw [adj] at hx;grind⟩
  rw [h.perm.length_eq]
  cases p with
  | cons e l => simp
  | nil =>
    have had : G.Adj c d := hw.2.2 _ (h.wrap.mem_iff.mpr (show Uses [u,c,d] s(c,d) by
      rw [Uses,wrapTail]; exact .tail _ (.head _)))
    have hba := mt Adj.symm hn
    grind
theorem otherUse (hc : Cover G (w::C)) {e : Sym2 V} (he : Uses w e) :
    ∃ p ∈ C, Uses p e := by
  have hm := hc.2 e ((hc.1 _ (.head _)).2.2 _ he)
  rw [CWork.tcons,CWork.countUse (CWork.clean hc _ (.head _)) he] at hm
  exact CWork.oneUse (by omega)
def AllBad (C : Words V) (u z : V) :=
  ∀ p ∈ C, u ∈ p → ∀ d ∈ C, z ∈ d → Meets p d → BadPair p d u z
theorem orientBad (hc : Cover G C) (hj : ¬ Joint C u z) (h : AllBad C u z)
    (hp : p ∈ C) (hu : u ∈ p) (hd : d ∈ C) (hz : z ∈ d) (hm : Meets p d)
    (a : Turn p (u::r)) (b : Turn d (z::l)) :
    7 ≤ d.length ∧ ∀ f : V → ℕ, Function.Injective f → (∀ x, f x < 10) →
      Partner ((z::l).map f) (f u) ((u::r).map f) ∧
      Partner ((u::r).map f) (f z) ((z::l).map f) := by
  have hp' := (hc.1 _ hp).2.1
  have hd' := (hc.1 _ hd).2.1
  have hn : u ∉ d := fun h => hj ⟨_,hd,h,hz⟩
  have hn' : z ∉ p := fun h => hj ⟨_,hp,hu,h⟩
  obtain ⟨hl,s,hs,ht,ht'⟩ := badInfo (h p hp hu d hd hz hm) hp' hd' hn hn' a b
  have nr := a.perm.nodup_iff.mp hp'
  have nl := b.perm.nodup_iff.mp hd'
  refine ⟨?_,fun f hi hb => ?_⟩
  · rw [b.perm.length_eq,List.length_cons]
    rw [← (commonPerm (List.nodup_cons.mp nr).2 (List.nodup_cons.mp nl).2).length_eq] at hl
    exact Nat.succ_le_succ (hl.trans (List.length_filter_le ..))
  have h1 := b.perm.mem_iff.not.mp hn
  have h2 := a.perm.mem_iff.not.mp hn'
  exact ⟨partnerOfRel nl nr h2 h1 hs ht' f hi hb,partnerOfRel nr nl h1 h2 hs ht f hi hb⟩
theorem capMap (hc : Cover G (T ++ R)) (e : (T.flatMap wrap).Perm (D.flatMap wrap))
    (hi : Function.Injective f) : AtMostTwice (D.map (List.map f)) := by
  intro x
  unfold total
  rw [wraps_map]
  by_cases h : x ∈ (D.flatMap wrap).map (Sym2.map f)
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [List.count_map_of_injective _ _ (Sym2.map.injective hi), ← e.count_eq]
    have h := CWork.law hc y
    rw [CWork.tapp,CWork.want] at h
    change total T y ≤ 2
    split at h <;> omega
  rw [List.count_eq_zero.mpr h]
  decide
theorem bothU (hf : OpenSpoke G u z) (hc : Cover G C) (hj : ¬ Joint C u z)
    (hp : p ∈ C) (hu : u ∈ p) (hd : d ∈ C) (hz : z ∈ d) :
    ∃ q R, u ∈ q ∧ C.Perm (d::p::q::R) := by
  have hn : u ∉ d := fun h => hj ⟨_,hd,h,hz⟩
  obtain ⟨R,hR⟩ := selectTwo hp hd (by rintro rfl;contradiction)
  obtain ⟨x,y,_,he,_⟩ := hf.ends
  have hx := (openTips hf (hc.1 _ hp) hu).2.1 x
  obtain ⟨q,hq,hq'⟩ := otherUse (CWork.cperm hR hc)
    (hx.mpr ((G.mem_neighborFinset ..).mp (by rw [he];simp)))
  have hqu : u ∈ q := wm hq' (by simp)
  change q ∈ d::R at hq
  obtain ⟨S,hS⟩ := CWork.select ((List.mem_cons.mp hq).resolve_left (by rintro rfl;contradiction))
  exact ⟨q,S,hqu,hR.trans ((List.Perm.swap d p R).trans (.cons _ (.cons _ hS)))⟩
theorem noPair9 (hn9 : Fintype.card V ≤ 9) (hf : OpenSpoke G u z)
    (hc : Cover G C) (hj : ¬ Joint C u z)
    (hm : ∃ p ∈ C, ∃ q ∈ C, u ∈ p ∧ z ∈ q ∧ Meets p q) :
    ∃ p q, Selected [p,q] C ∧ Linear [p,q] u z ∧ ¬ BadPair p q u z := by
  have hn : Fintype.card V ≤ 10 := by omega
  by_contra h
  have bad : AllBad C u z := by
    intro p hp hu q hq hz hm
    have h1 : u ∉ q := fun h => hj ⟨q,hq,h,hz⟩
    have h2 : z ∉ p := fun h => hj ⟨p,hp,hu,h⟩
    by_contra he
    exact h ⟨p,q,selectTwo hp hq (by rintro rfl;contradiction),
      linTwo (hc.1 p hp) (hc.1 q hq) hu hz h1 h2 hm,he⟩
  obtain ⟨p,hp,d,hd,hu,hz,hm⟩ := hm
  obtain ⟨q,R,hv,per⟩ := bothU hf hc hj hp hu hd hz
  have hq := per.mem_iff.mpr (show q ∈ d::p::q::R by simp)
  have hvp := hc.1 _ hp
  have hvq := hc.1 _ hq
  have hvd := hc.1 _ hd
  obtain ⟨r,a⟩ := turn_at hu
  obtain ⟨s,b⟩ := turn_at hv
  obtain ⟨l,c⟩ := turn_at hz
  obtain ⟨h7,ha⟩ := orientBad hc hj bad hp hu hd hz hm a c
  obtain ⟨lp,ep,hz'⟩ := openTips hf hvp hu
  obtain ⟨lq,eq,_⟩ := openTips hf hvq hv
  have hb := (orientBad hc hj bad hq hv hd hz (longMeet hn hvq.2.1 hvd.2.1 lq h7) b c).2
  have nd : (z::u::l).Nodup := by
    have h₀ := c.perm.nodup_iff.mp hvd.2.1
    have h₁ : u ∉ z::l := fun h => hj ⟨d,hd,c.perm.mem_iff.mpr h,hz⟩
    simp at h₀ h₁ ⊢;grind
  obtain ⟨f,hi,hf',fz,fu,fl⟩ := naming hn nd
  let D := (z::l).map f
  let P := (u::r).map f
  let Q := (u::s).map f
  have per3 : ([d,p,q].flatMap wrap).Perm ([z::l,u::r,u::s].flatMap wrap) :=
    c.wrap.append (a.wrap.append (b.wrap.append (.refl _)))
  have hc' := CWork.cperm per hc
  have ret : Retained D P Q := by
    have ll := Finset.card_le_univ (z::u::l).toFinset
    rw [List.toFinset_card_of_nodup nd,List.length_cons,List.length_cons] at ll
    rw [c.perm.length_eq,List.length_cons] at h7
    refine ⟨⟨l.length,by omega,by omega,by simp [D,fz,fl]⟩,fu ▸ (ha f hi hf').1,
      fu ▸ (hb f hi hf').1,?_,capMap (R := R) hc' per3 hi⟩
    ext i
    rw [tips hvp a,tips hvq b]
    simp only [ep,eq]
  apply noRetained9 (f := f) ret hn9
  intro x hx
  simp only [D,P,Q,List.mem_append,List.mem_map] at hx
  grind
theorem badLen9 (hn : Fintype.card V ≤ 9) (h : Exceptional (compress T u z) u z) :
    T.length = 2 := by
  obtain ⟨U,hU,f,hi,_,h⟩ := h
  have aux (S : Words V) (hs : Respects f S U) :
      S.length = U.length ∧ ∀ i ∈ U.flatten, ∃ x, f x = i := by
    let _ : Nonempty V := ⟨u⟩
    exact ⟨List.Forall₂.length_eq hs,fun i hx =>
      ⟨_,(relabel (Function.leftInverse_invFun hi) hs).1 i hx⟩⟩
  have res : T.length = U.length ∧ ∀ i ∈ U.flatten, ∃ x, f x = i := by
    rcases h with ⟨_,_,h⟩|⟨_,_,h⟩ <;> simpa [compress] using aux _ h
  rcases hU with rfl|⟨s,_,rfl⟩
  · have hsub : Finset.range 10 ⊆ Finset.univ.image f := by
      intro i hi
      obtain ⟨x,hx⟩ := res.2 i ((show Finset.range 10 ⊆ triple.flatten.toFinset by decide) hi
        |> List.mem_toFinset.mp)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at this
    omega
  exact res.1
theorem chain9 {b : ℕ} (hb : b ≤ 7) (hn : Fintype.card V ≤ b+2)
    (laws : Chains b) (hf : OpenSpoke G u z) (hg : G.Connected) (hc : Cover G C) :
    Budget (force G {s(u,z)}) (C.length + 1) := by
  by_cases hj : Joint C u z
  · obtain ⟨Q,hQ,hl⟩ := CWork.chord_split hc hf.ne hf.missing hj
    exact ⟨Q,hQ,hl.le⟩
  obtain ⟨T,hT⟩ := shortest_cover_chain hc hg hf.ne hj
  have ready : ∃ R, Selected R C ∧ Linear R u z ∧ ¬ Exceptional (compress R u z) u z := by
    by_cases he : Exceptional (compress T u z) u z
    · have ht := badLen9 (by omega) he
      obtain ⟨p,q,rfl⟩ : ∃ p q, T = [p,q] := by
        match T with
        | [p,q] => exact ⟨p,q,rfl⟩
        | [] | [_] | _::_::_::_ => simp at ht
      obtain ⟨⟨D,per⟩,hl,_⟩ := hT
      obtain ⟨r,s,hr,hs,h⟩ := noPair9 (by omega) hf hc hj
        ⟨p,per.mem_iff.mpr (by simp),q,per.mem_iff.mpr (by simp),
          (hl.2.2.2.1 ⟨0,by simp⟩).1.mpr rfl,(hl.2.2.2.1 ⟨1,by simp⟩).2.mpr rfl,
          (hl.2.2.2.2 ⟨0,by simp⟩ ⟨1,by simp⟩ (by simp)).mpr rfl⟩
      exact ⟨[r,s],hr,hs,h⟩
    exact ⟨T,hT.1,hT.2.1,he⟩
  obtain ⟨R,hr,hl,he⟩ := ready
  apply chain_close hc hf.missing hf.ne hr
  apply BWork.link_partition_expand hl
  obtain ⟨hu,_,hf,_,_⟩ := BWork.chain_compress hl
  apply Or.resolve_right _ he
  cases h2 : decide ((compress R u z).length = 2) with
  | true => exact laws.1 _ _ _ _ hn hu hf h2
  | false => exact laws.2 _ _ _ _ hn hu hf h2
end EWork
namespace BWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D T : Words V} {w p q : List V}
def canon (p : List ℕ) : Bool := (orbit p).all fun q => !(q.lex p (· < ·))
theorem canonical {p : List ℕ} (h : ∀ q ∈ orbit p, p ≤ q) : canon p = true := by
  simpa [canon,List.all_eq_true] using h
inductive Job where
  | leaf (U : Words ℕ)
  | node (pre : Words ℕ) (b : ℕ) (js rev pool fresh : List ℕ)
def start (pre : Words ℕ) (a k : ℕ) : List ℕ → Job
  | [] => .node pre (a+k) [] [] (List.range' a k) []
  | j :: js => .node pre (a+k) (j :: js) [a] (List.range' (a+1) (k+j-1))
      (List.range' (a+k) j)
def finish (pre : Words ℕ) (b : ℕ) (p : List ℕ) : List ℕ → List Job
  | [] =>
    if p.head?.getD 10 ≤ p.getLast?.getD 10 then
      if pre.length == 1 && !canon p then [] else [.leaf ((9 :: p) :: pre).reverse]
    else []
  | j :: js =>
    if min (p[1]?.getD 10) b ≤ min (p.getLast?.getD 10) b then
      [start (p :: pre) b j js] else []
def grow : Job → List Job
  | .leaf U => [.leaf U]
  | .node pre b js rev [] _ => finish pre b rev.reverse js
  | .node pre b js rev (a::l) fresh =>
    let s := a :: l
    (s.filter (fun x => x < b || fresh.head? == some x)).map fun x =>
      .node pre b js (x :: rev) (s.erase x) (if x < b then fresh else fresh.tail)
inductive Gives (U : Words ℕ) : Job → Prop
  | leaf : Gives U (.leaf U)
  | more {x y : Job} : y ∈ grow x → Gives U y → Gives U x
theorem grow_complete (pre : Words ℕ) (b : ℕ) (js rev pool p fresh : List ℕ)
    (hp : p.Perm pool) (hf : p.filter (fun i => decide (b ≤ i)) = fresh)
    {U : Words ℕ}
    (h : ∃ y ∈ finish pre b (rev.reverse ++ p) js, Gives U y) :
    Gives U (.node pre b js rev pool fresh) := by
  induction p generalizing rev pool fresh with
  | nil =>
    have e := hp.length_eq
    have := List.length_eq_zero_iff.mp e.symm
    subst pool
    obtain ⟨y,hy,hh⟩ := h
    exact .more (by simpa [grow] using hy) hh
  | cons x l ih =>
    have hm := hp.mem_iff.mp List.mem_cons_self
    have h1 : l.Perm (pool.erase x) := by simpa using hp.erase x
    have h2 : l.filter (fun i => decide (b ≤ i)) =
        if x < b then fresh else fresh.tail := by
      subst fresh
      split
      · simp [not_le.mpr (by assumption : x < b)]
      · simp [le_of_not_gt (by assumption : ¬ x < b)]
    have h3 : x < b ∨ fresh.head? = some x := by
      by_cases e : x < b
      · exact .inl e
      · subst fresh; simp [le_of_not_gt e]
    apply Gives.more _ (ih (x::rev) _ _ h1 h2 (by simpa))
    cases pool with
    | nil => simp at hm
    | cons a l =>
      rw [grow]
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hm,by simpa⟩,rfl⟩
theorem tail_complete (pre : Words ℕ) (a k : ℕ) (js : List ℕ) (rest : Words ℕ)
    (pos : ∀ i ∈ k::js, 0 < i) (h : tailOK a k js rest) (hpre : 0 < pre.length)
    (hc : pre.length = 1 → js = [] → ∃ p, rest = [9::p] ∧ ∀ q ∈ orbit p, p ≤ q) :
    Gives (pre.reverse ++ rest) (start pre a k js) := by
  induction js generalizing a k pre rest with
  | nil =>
    rw [tailOK] at h
    obtain ⟨p,rfl,hp,hend⟩ := h
    rw [start]
    apply grow_complete pre _ _ _ _ p _ hp
    · apply List.filter_eq_nil_iff.mpr
      intro i hi
      have := List.mem_range'.mp (hp.mem_iff.mp hi)
      simp; omega
    · have hh : (pre.length == 1 && !canon p) = false := by
        by_cases e : pre.length = 1
        · obtain ⟨q,eq,hq⟩ := hc e rfl
          simp at eq
          subst q
          simp [canonical hq]
        · simp [e]
      simp only [List.reverse_nil,List.nil_append,finish,if_pos hend,hh,Bool.false_eq_true,
        if_false,List.reverse_cons]
      exact ⟨_,by simp,.leaf⟩
  | cons j js ih =>
    rw [tailOK] at h
    obtain ⟨p,r,rfl,⟨hp,h0,hf,hm⟩,ht⟩ := h
    cases p with
    | nil => simp at h0
    | cons x t =>
      simp at h0
      subst x
      have hpos : 0 < k+j := by have := hp.length_eq; simp at this; omega
      have hh : t.Perm (List.range' (a+1) (k+j-1)) := by
        have e : List.range' a (k+j) = a :: List.range' (a+1) (k+j-1) := by
          rw [show k+j = (k+j-1)+1 by omega] <;> simp [List.range'_succ]
        rw [e] at hp
        exact hp.cons_inv
      have hk := pos k (by simp)
      rw [start]
      apply grow_complete pre _ _ _ _ t _ hh
      · simpa [show ¬ a+k ≤ a by omega] using hf
      · have ih' := ih ((a::t)::pre) (a+k) j r (fun i hi => pos i (by simp [hi])) ht (by simp) (by intro he; rw [List.length_cons] at he; omega)
        simp only [List.reverse_singleton,List.singleton_append,finish,if_pos hm]
        refine ⟨_,List.mem_singleton_self _,?_⟩
        simpa using ih'
def runJobs : ℕ → List Job → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,js,n => js.foldl (fun s j =>
      match j with
      | .leaf U => verify U s
      | .node .. => runJobs k (grow j) s) n
def shapes : ℕ → Words ℕ
  | 0 => [[]]
  | n+1 => (shapes n).flatMap fun l =>
      (1 :: l) :: match l with
      | [] => []
      | k :: t => [(k+1) :: t]
theorem inShapes (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) : l ∈ shapes l.sum := by
  generalize e : l.sum = n
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [shapes]
    | cons a t => have := hl a (by simp); simp at e;omega
  | succ n ih =>
    rw [shapes,List.mem_flatMap]
    cases l with
    | nil => simp at e
    | cons k t =>
      rw [List.sum_cons] at e
      match k with
      | 0 => have := hl 0 (by simp); omega
      | 1 => exact ⟨t,ih _ (fun i hi => hl _ (by simp [hi])) (by omega),List.mem_cons_self⟩
      | k+2 =>
        refine ⟨(k+1)::t,ih _ ?_ (by simp; omega),by simp⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact hl _ (by simp [hi])
def entry (two : Bool) : List ℕ → List Job
  | [] => []
  | k::ks =>
    if ks.isEmpty == two && !((k::ks).reverse.lex (k::ks) (· < ·)) then
      [start [8::List.range k] 0 k ks] else []
def roots (n : ℕ) (two : Bool) := (shapes n).flatMap (entry two)
def Safe (js : List Job) := ∀ j ∈ js, ∀ U, Gives U j → pass U
theorem tailsize {a k : ℕ} {ks : List ℕ} {rest : Words ℕ} (h : tailOK a k ks rest) :
    rest.length = ks.length + 1 := by
  induction ks generalizing a k rest with
  | nil => rw [tailOK] at h; obtain ⟨p,rfl,_⟩ := h; rfl
  | cons j js ih =>
    rw [tailOK] at h
    obtain ⟨p,t,rfl,_,h⟩ := h
    simp [ih h]
theorem roots_ok {b : ℕ} {two : Bool} (h : ∀ n, 1 ≤ n → n ≤ b → Safe (roots n two)) :
    CheckedChains b two := by
  rintro U ⟨k,ks,t,rfl,pos,le,ord,ht,hc⟩ eq
  have hp := pos k (by simp)
  have hs := h (k+ks.sum) (by omega) le
  have e : ks.isEmpty = two := by
    rw [← eq]
    simp [tailsize ht]; cases ks <;> simp
  apply hs (start [8::List.range k] 0 k ks)
  · refine List.mem_flatMap.mpr ⟨k::ks, inShapes _ pos,?_⟩
    simpa [entry,e] using ord
  apply tail_complete [8::List.range k] _ _ _ _ pos ht (by simp)
  intro _ he
  obtain ⟨p,hp,hq⟩ := hc he
  exact ⟨p,(List.cons.inj hp).2,hq⟩
theorem leaf_eq {U V : Words ℕ} (h : Gives U (.leaf V)) : U = V := by
  generalize e : Job.leaf V = j at h
  induction h with
  | leaf => cases e; rfl
  | more hy _ ih =>
    subst_vars
    simp [grow] at hy
    exact ih hy.symm
theorem node_next {U pre : Words ℕ} {b : ℕ} {js r l f : List ℕ}
    (h : Gives U (.node pre b js r l f)) :
    ∃ y ∈ grow (.node pre b js r l f), Gives U y := by
  cases h with
  | more h g => exact ⟨_,h,g⟩
theorem run_ok {js : List Job} {k n : ℕ} (h : runJobs k js n ≠ 0) :
    n ≠ 0 ∧ Safe js := by
  induction k generalizing js n with
  | zero => simp [runJobs] at h
  | succ k ih =>
    induction js generalizing n with
    | nil => exact ⟨by simpa [runJobs] using h, by simp [Safe]⟩
    | cons j l it =>
      rw [runJobs,List.foldl_cons] at h
      rw [← runJobs.eq_2] at h
      obtain ⟨h,hs⟩ := it h
      suffices n ≠ 0 ∧ ∀ U, Gives U j → pass U by
        exact ⟨this.1,fun i hi => (List.mem_cons.mp hi).elim
          (fun e => e.symm ▸ this.2) (hs i)⟩
      cases j with
      | leaf U =>
        change verify U n ≠ 0 at h
        refine ⟨?_, fun W hw => leaf_eq hw ▸ verify_ok h⟩
        intro e
        subst n
        apply h
        simp [verify,test,unpack]
      | node =>
        obtain ⟨a,b⟩ := ih h
        refine ⟨a,fun U hu => ?_⟩
        obtain ⟨y,hy,gy⟩ := node_next hu
        exact b y hy U gy
theorem batch {js : List Job} (n : ℕ) (h : runJobs 26 js n ≠ 0) : Safe js :=
  (run_ok h).2
theorem fork {js : List Job} (i : ℕ) (l : Safe (js.take i)) (r : Safe (js.drop i)) :
    Safe js := by
  intro j hj
  rw [← List.take_append_drop i js,List.mem_append] at hj
  exact hj.elim (l j) (r j)
theorem down {js : List Job} (h : Safe (js.flatMap grow)) : Safe js := by
  intro j hj U hu
  cases j with
  | leaf W =>
    exact h _ (List.mem_flatMap.mpr ⟨_,hj,List.mem_cons_self⟩) _ hu
  | node =>
    obtain ⟨y,hy,gy⟩ := node_next hu
    exact h _ (List.mem_flatMap.mpr ⟨_,hj,hy⟩) _ gy
end BWork
namespace BWork
theorem b1True : Safe (roots 1 true) :=
  batch 0x101010 (by decide +kernel)
theorem b2True : Safe (roots 2 true) :=
  batch 0x10121020 (by decide +kernel)
theorem b3True : Safe (roots 3 true) :=
  batch 0x1012312030012321030 (by decide +kernel)
theorem b4True : Safe (roots 4 true) :=
  batch 0x132031322103132104232102101234123040321302331021021343210400123423104001234321040 (by decide +kernel)
theorem b5True : Safe (roots 5 true) :=
  batch 0x134204142321041432041343210314323130442103143031243321041432105234310214323103442103110234534210500123451234050012345132405001234512430504321403432103143230321451021032145432105043230213451021431302433210414321402344102102314543210500123453412050012345234105043230134421031013245432105001234534210500123454321050 (by decide +kernel)
theorem b6True : Safe (roots 6 true) :=
  down (
  fork 2 (
  batch 0x1452305152432105112034562354106034520514533210415412306234541021543205145332104154331432056210315432414305521031542314305532104154031235423410515432414054321041543314032562103154331402553210415433132045621031452041353432105154331324056210315420413534321051543205134542103154324134055210315403132544321051543041324552103154231305443210511230456345210604530412534321051123405634521060543041253432105154304124543210415433124055321041540312354432105154321063453120315433120544321051543312045532104154321062345410215432106243541021453210623454102154324104543210415433104325621031543310324562103154231035443210515432410345521031f102345634521060543310245532104110234564532106001234561234506001234561243506043230145412350514323013455125041012345614325060012345612354060012345621354060012345613254060543301254123405154330432156210315432404321561021043215654321060453240431256102154230431553210414532404321561021042315654321060543301245512304154330321456210314532403412561021452140353432105154330324156210310123456125430605432150345421031543240342156102103421565432106054324034155210310341256543210605432403214561021541303254432105154321503245510210123456451230605432402134561021023145634521060543240214356102145314025343210510234156345210605431402534321051453240213456102154314024543210415432150243551021024315654321060543302415532104102413565432106045321502345510215413023544321051543215023455102102341565432106032130234554510410123456345120605433021455321041021435654321060021345645321060012345623451060012345624351060012345623541060543240145432104154330143256210310143256543210605433013245621031542301354432105154324013455210310134256543210600123456452310600132456543210600123456345210605433012455321041012435654321060012345645321060012345654321060 (by decide +kernel)) (
  batch 0x1543142405432104154321534054210315432106345321031 (by decide +kernel)))
theorem b7True : Safe (roots 7 true) :=
  down (
  fork 3 (
  fork 1 (
  down (
  fork 3 (
  fork 2 (
  fork 1 (
  batch 0x101234567234561070012345672354610705433012565234610615433012456623610510123456725436107001234567234651070012345673246510700123456724365107065430123652345106165430154326732104165434015432672103101543267654321070564340154236721031653301542664321051564340154326721031015342676543210706543012356623410516543014325673210415643401452367210315632401464543210616543014352673210410123456723654107065432501456532104165434014532672103101453267654321070654340145266321041014523676543210706543401432567210316523014365543210616543250143566210310143526765432107001234567562341070014325676543210706543401324567210310134256745632107065434013254672103156424013645432106101345267456321070654240136454321061564340132456721031654240135654321051654325013546621031013542676543210706543013526643210510135246765432107056432501345662103165230134655432106165432501345662103101345267654321070432301345665621051013425676543210700123456745623107065430132566432105101325467654321070013245675643210700123456734562107001234567354621070012345673465210706543401256543210516543012543673210410125436765432107065430124356732104165330124655432106165434012456632104101245367654321070012345675634210700124356765432107001234567456321070654301235664321051012354676543210700123456756432107001234567654321070 (by decide +kernel)) (
  batch 0x16543250213456710210231456734562107065432502143567102102314567435621070023415673456210706543250215654310416543250213546710210231546734562107065432502153467102156431502635432106154130235653462106146531502635432106165432502145367102156341502634532106165432502154367102156341502635432106154314026345632107145631502635432106102345167345621070023451674356210700235416734562107065341502635432106165431502634532106165431502635432106156432502134567102102314567346521070436521602345661021456315025644321051654321602564341041654315025644321051546325021345671021654302543167321041654321602543661021025431676543210706543402541663210410254136765432107046532160254366102165330254166432105165432160253466102102534167654321070654302531664321051025314676543210706513023465345210616543402516543210516543025143673210410251436765432107065430251366432105146532502134567102165430243156732104146532502154367102156314024645432106165430243516732104165314024645432106145632502134567102165431502456532104165432160245366102102453167654321070654340245166321041024513676543210705634216023456610216513024365543210616543216024356610210243516765432107043230213456756104165414024356632104165330241655432106165434024156632104102415367654321070431302456556321061456321602345661021023415674563210705463216023456610215641402364543210610234516745632107065414023645432106146532160234566102165414023565432105165432160235466102102354167654321070654302351664321051023514676543210705643216023456610216513023465543210616543216023456610210234516765432107043214023456656104132130234566456105165430231655432106165430231566432105102314567564321070012345673456120700123456735461207001234567346512070654340215654321051654302154367321041021543676543210706543021435673210416533021465543210616543402145663210410214536765432107001234567563412070021345674563210706543021356643210510213546765432107002134567564321070 (by decide +kernel))) (
  batch 0x16543401245661230416543403214567210314563250341256710210341256745632107065434032415672103103421567456321070654301254367123041654340321546721031563425032154671021564215036354321061654340325146721031465215036354321061456321603452661021034152674563210704563250345126710215624150363543210610345126745632107045621503635432106165434032451672103165434032541672103165430124356712304156434032145672103165342503214567102145621503564432105165341503245662103165421503564432105101235467126543070654321603546521031654325035421671021035421676543210706543250354166210310354126765432107056432503541267102165230354166432105156432503542167102103524167654321070654303521664321051564340324516721031654240351654321051654325035146621031035142676543210700123456712564307056432160345652103156432503451267102156214034645432106156432503451662103165214034645432106101234567126543070654321603456521031654325034521671021034521676543210706543250345166210310345126765432107065432503421567102165130342655432106165432160342566102101234567561243070652341603456521031652303416554321061654325034156621031432140345655621051654325032145671021654325032156641031654325032154671021564140326454321061654325032165451041654140326454321061564325032145671021654140325654321051654321603254661021032541676543210706543032516643210515643216032456610216513032465543210616543216032456610214323032145675610410123456745612307065430321566432105103214567564321070 (by decide +kernel))) (
  fork 1 (
  batch 0x1654301235661234051654301235662134051654301325661234051654304312567321041654304321567231041654301253661234051564340451236721031564325045123671021563215046354321061564325045136621031564325045312671021654304315267321041564321604532661021562315046354321061012345671236540700123456721365407001234567132654070345621604564321041654321604564231041654321604564321041654340126412354061654340453216721031654325045321671021045321676543210706543250453166210310453126765432107065432504521367102165431504526532104165432160452366102104523167654321070654340125651234051654340432156721031634525043215671021562140436454321061654340432516721031652140436454321061012345671265340706543216043565210316543250435216710216543250435166210316543250432156710216513043265543210616543216043256610210123456756123407065432504213567102165424043156632104145632504351267102156314042645432106165424043516632104145632504312567102165431504256532104156342504532167102165434042516632104145632504321567102165130423655432106165432160423566102101234567561324070 (by decide +kernel)) (
  batch 0x10123456712345607001234567124356070012345671235460700123456713254607054330125651234606154324015641234606154330124566123605154330142566123605101234567125436070543240156412436061543240145651236051012345671542360705432401345661260415433013245671260410124356715432607001234567145326070012345671543260700123456712346507001234567213465070012345671324650700123456712436507001234567214365070432301456512365061432301345661265051012345671432650706543012365123450616543012365213450616543013265123450616543054312673210416543401264123450616543405432167210316543250543216710210543216765432107045632505431267102145632505432167102165430124366123505156434054123672103145632505341267102165330541266432105101234567126435070564340543216721031653425054321671021053421676543210704653216054326610216532405416543210514653250543216710215643250543126710214623150563345210614365216054326610215643250542136710216543052431673210415634250543216710210524316765432107056432505412367102156324054165432105156432505432167102105234167654321070 (by decide +kernel))))) (
  fork 1 (
  down (
  fork 3 (
  fork 1 (
  batch 0x1654321072345651021654321072354651021654321072534651021654321072453651021654321072543651021564321072345651021564321073245651021563421072345651021546321072345651021654310543267321041654341054326721031564341054236721031653310542664321051564341054326721031465321072345651021654310432567321041564341045236721031563241046454321061654310435267321041456321072345651021654325104565321041654341045326721031654341045266321041654341043256721031652310436554321061654325104356621031f6543410324567210311034256745632107065434103254672103156424103645432106110345267456321070654241036454321061564341032456721031654241035654321051654325103546621031654310352664321051564325103456621031652310346554321061654325103456621031432310345665621051f654310325664321051102345673456210701023456735462107010234567346521070654341025654321051654310254367321041654310243567321041653310246554321061654341024566321041102345675634210701023456745632107065431023566432105110234567564321070 (by decide +kernel)) (
  batch 0x16543413204567210311340256745632107065434132405672103113420567456321070654341320546721031564205136354321061654341325046721031465205136354321061134052674563210705624051363543210611345026745632107065434132450672103113425067456321070654341325406721031652405136354321061134520674563210705643413204567210314562051356443210516534051324566210316542051356443210516543206135465210316543251354066210316523135406643210516543135206643210515643413245067210316542413506543210516543251350466210316543135026643210515643206134565210315620413464543210615643251345066210316520413464543210616543206134565210316543251345066210316503134265543210616523406134565210316523134065543210611234056745623107056404132645432106112345067456231070654041325654321051650313246554321061654321074563132041654305132456621031654305132565421041654305132546621031564241306454321061654325130644521051564305132456621031654241305654321051654325130546621031654313052664321051564325130456621031652313046554321061320313456545621061123045673456210701230456743562107012340567345621070432105671265430701230546734562107056430512635432106154031235653462106146530512635432106156340512634532106156340512635432106154304126345632107145630512635432106112345067345621070123450674356210701235406734562107065340512635432106165430512634532106112304567346521070456305125644321051652105345641234051654305125644321051654312543067321041654341254066321041653312540664321051654312530664321051650312346534521061654341250654321051654312504367321041654312503664321051654312430567321041563041246454321061654312435067321041653041246454321061654305124565321041654341245066321041650312436554321061654041243566321041653312406554321061654341240566321041123405674563210705640412364543210611234506745632107065404123645432106165404123565432105165431235066432105165031234655432106165432107456312304165432107345641203165432107435641203165432107354641203156434120645432106165434120644532106165434120645432106156432107345641203165434120565432105165431205436732104165431205366432105165431204356732104165331204655432106165434120456632104112034567456321070654312036554321061654312035664321051 (by decide +kernel))) (
  fork 1 (
  batch 0x1654312035662341051654314302567321041654312305662341051654314320567321041564341450236721031563205146354321061564325145036621031365205146354321061654314305267321041562305146354321061654314350267321041654312350662341051654314325067321041564341452306721031654314352067321041120345672365410703456206145643210416541230723456510216543206145643210416543414532067210316543251453066210316543051452653210411234506723654107065432514506532104165434145032672103165434145026632104165434143205672103156204143645432106165434143250672103165204143645432106165432061435652103165031432655432106165430514325662103165424143056632104156304142645432106165424143506632104165430514256532104165031423655432106165420514356532104165404123565234105165404143256632104165340514523662103156324140645432106165404143526632104112340567236541070654325140565321041654341403256721031652314036554321061456205143565321041 (by decide +kernel)) (
  batch 0x1562430616254321061562340616254321061120345672346510701203456732465107012304567234651070564321632045661021436512072345651021456320615634321051430312456523651061365420615634321051456230615633421051456230615634321051432041563345621071345620615634321051651234072345651021651234073245651021651243072345651021654230615634321051654320615633421051654320615634321051654312036523451061654315430267321041654312306523451061654315432067321041654341543206721031654325154306621031654241543066321041654041236423451061654325154065321041654341540326721031654341540266321041564341540236721031653315402664321051654341532406721031653315420664321051564341543206721031654325153406621031653241540654321051564341542306721031654241530654321051462305156334521061456305152644321051623405156334521061652315430664321051654315243067321041654341524066321041563241540654321051643205156334521061654341520654321051654315204367321041650312346523451061650312346532451061650312436523451061456325150644321051654325150643421051654325150644321051564041236423451061654315043267321041654341504326721031654341504266321041564305154236621031563041542654321051564305154326621031654315032664321051543205156334621061654341502654321051654315024367321041654315023664321051 (by decide +kernel))))) (
  down (
  fork 3 (
  batch 0x1234150674563210706541423506543210516512306456323410516541423056543210516543216340565210316543216430565210316543216350465210315430421634563210716543216345065210316543216435065210316543216354065210316512340734564210316543052156443210515643216345065210316543421506543210516543214350673210416540421435663210412134506745632107065432107345642103165432107354642103156432107345642103165434210565432105165432104356732104121034567456321070 (by decide +kernel)) (
  batch 0x1654315254065321041651042346434521061650323146534521061654325043167321041563042541654321051654324351067321041654315245065321041654142435066321041654042431566321041654042435166321041 (by decide +kernel)))))) (
  fork 2 (
  fork 1 (
  down (
  fork 3 (
  batch 0x1 (by decide +kernel)) (
  batch 0x1 (by decide +kernel)))) (
  down (
  fork 3 (
  batch 0x1 (by decide +kernel)) (
  batch 0x1 (by decide +kernel))))) (
  fork 1 (
  down (
  fork 3 (
  batch 0x1 (by decide +kernel)) (
  batch 0x1 (by decide +kernel)))) (
  down (
  fork 3 (
  batch 0x1 (by decide +kernel)) (
  batch 0x1 (by decide +kernel)))))))
theorem duo_checked_small : CheckedChains 7 true := by
  apply roots_ok
  intro n lo hi
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b1True
  · exact b2True
  · exact b3True
  · exact b4True
  · exact b5True
  · exact b6True
  · exact b7True
theorem b1False : Safe (roots 1 false) :=
  batch 0x1 (by decide +kernel)
theorem b2False : Safe (roots 2 false) :=
  batch 0x11021020 (by decide +kernel)
theorem b3False : Safe (roots 3 false) :=
  batch 0x1120321030210321030 (by decide +kernel)
theorem b4False : Safe (roots 4 false) :=
  batch 0x12130432104012304231040123043210402031432104023014321040231043210403120432104032104321040 (by decide +kernel)
theorem b5False : Safe (roots 5 false) :=
  batch 0x13214054321050312405432105043132403321041231405432105043214340321031213405432105012340523410504323140332104143231340421031132405432105012340534210501234054321050320415423105042033413231041432044122310414203312432105120431534210502043154321050324015432105023401534210502340154321050324105432105023410534210502341054321050314205432105034120543210503420154321050342105432105041230542310504213054321050412305432105042310543210504321054321050 (by decide +kernel)
theorem b6False : Safe (roots 6 false) :=
  fork 16 (
  batch 0x1430512653421060530345124342105154304512334210515034126435210603054126435210605034126345210605303514244321051305142645321060305142654321060530341235432106130541264532106030541265432106041305265342106041305263542106054130552234210514503126534210604503126354210605430431235421051534145023432105154133502443210513415026543210604135026543210603145026453210603145026543210604350126543120603450126453120603450126543120605431026435210604531026345210605431026345210604310526534210605310445233421051543105522342105153104422543210613105426453210603105426543210604350126543210603450126453210603450126543210604315206534210605313452043421051543145203342105153134203543210613154206453210603154206543210604351206543210603451206453210603451206543210604352016543210603452016453210603452016543210604352106543210603452106453210603452106543210604152306543210605142306453210604251306543210604512306542310605421306453210604215306543210604512306543210604520316534210604520316543210604253016543210604523016543210604253106543210604523106543210604531206543210604532016543210604532106543210605123406523410604323514045321051431352404532105143235134055210415231406543210605132406543210605213406543210604321453404521041531240654321060512340653421060532140654321060512340654321060523410653421060532410654321060523410654321060531420654321060534120654321060534210654321060542310654321060543210654321060 (by decide +kernel)) (
  batch 0x143215065432106043125065432106042315065432106042135065432106041325065432106041235065432106045214350343210515421435034321051342150654321060341250654321060541332504432105132415065432106054321545033210413214506543210605423315044321051314250654321060345215450332104131245065432106023145063452106045314250343210512341506345210605431425034321051543142450432104124315065432106054332415053210412413506543210605413235044321051234150654321060543215450323104123145065432106054321534504210315433215044321051543321450532104121435065432106021345064532106021345065432106012345062345106012345063245106054334323150321032453241503432105154324150334210515432415034321051123450623541060543241450432104154331432506210311432506543210605433142505321041142350654321060543313245062103154231350443210515432413450521031134250654321060123450645231060132450654321060123450634521060543312504432105154331245053210411243506543210601234506453210601234506543210604320516523410604320516532410605203435143241051342051652341060432051632541060543205512324105152033451423410515203435142341051543320514324105153420551223410515320445132341051543205512234105150234164523106053204412542310615203354144231051520334135423106132054164523106032054165423106032054162543106020534164523106054204354142310412053416542310604502316235410605432055413231041520343135432106142053165432106052034531434210515203543143421051450231634521060542043125432106120543163452106020543164352106020543163542106020543165342106020543164532106020543165432106043250165432106042350165432106054233501443210513425016543210605432445014321041324501654321060234501634521060543325014432105154332450153210412435016543210602345016453210602345016543210604325106543210604235106543210605423351044321051342510654321060543244510432104132451065432106023451063452106054332510443210515433245105321041243510654321060234510645321060234510654321060 (by decide +kernel))
theorem b7False : Safe (roots 7 false) :=
  fork 32 (
  fork 28 (
  fork 19 (
  fork 9 (
  batch 0x16234510763452107054336251056432106154236351056432106154336245106632105163425107654321070624351076543210706324510765432107054324645105632105164235107654321070623451076453210706432510765432107062345107654321070531364520563421061643152076534210705431465204634210616315420764532107053136420465432107163154207654321070634512076453210706435120765432107063451207654321070634521076453210706435210765432107063452107654321070642531076543210706452310765432107064531207654321070645321076543210706523410765342107065324107654321070652341076543210706534210765432107065432107654321070 (by decide +kernel)) (
  batch 0x1526341076543210706253410756432107053624107654321070562341076534210706532410756432107053264107654321070562341076543210705631420764532107056314207654321070536412076543210705634120765432107053642017654321070563420176543210705364210765432107056342107654321070564123076542310705642130765432107056412307654321070564231076543210705643120765432107056432017654321070564321076543210706123450762345107061234507632451070543343236150462104245324615046432106154324615046342106154324615046432106154136325056432106154136235056432106161234507623541070543246145056321051623415076345210705433614325076210416234150765432107061432507654321070543362415066321051543361425066321051632415076543210706142350765432107063142507654321070542363150564321061623145076345210705431462450563210516241350765432107054336132450762104145314625046432106154236135056432106154314625046432106154324613450662104162431507654321070613425076543210706231450765432107054321564504623105164132507654321070612345076452310706423150765432107061324507654321070621345076543210706214350765432107062134507645321070543362150564321061543362145066321051543215634505621041643125076543210706341250765432107034521564504632105161234507634521070452146350464321061543361250564321061642135076543210705421463504643210616312450765432107054336124506632105163421507654321070612435076543210706321450765432107054321564504632105164123507654321070612345076453210706432150765432107061234507654321070 (by decide +kernel))) (
  fork 5 (
  batch 0x1546312076543210704563120756432107045631207654321070546320176543210704563201756432107045632017654321070546321076543210704563210756432107045632107654321070516234076543210705163240765432107051623407653421070615324075643210706152340756342107061523407564321070532614076543210705236140765432107062341553404652105156123407652341070634145240465321061432356140565321061431356240565321061531624076543210706253140756432107061352407564321070526134076543210704323561340665210516523140756432107052316407654321070561324076543210706521340756432107043214563405652105152136407654321070521634076543210706352140756432107061253407564321070563124076543210705361240765432107056123407653421070653214075643210705321640765432107056123407654321070436205541365231061462045341465231061536204176542310704203653415562310616532041756423107065320417546231070432046541456231061562043176345210705620431764352107054026317653421070562043176534210704203653145643210714620453136543210715620431765432107052634017654321070625340175643210705362401765432107056234017653421070653240175643210705326401765432107056234017654321070 (by decide +kernel)) (
  batch 0x15416230764532107064135623054532106165414623044532106161452307546321070416523075463210706145230745632107064136253055432106141625307564321070416253076543210706413523046543210714165230756432107041652307654321070524163076453210705241630746532107065241563034532106156142307645321070561423074653210706541442304653210616452461304543210616523461305543210614526130765432107052461307654321070425613075643210704256130765432107054612307654231070456123075642310704561230765423107065421307546321070564213074563210706542130745632107054216307645321070642145630445321061654215630345321061642145303654321071421653075643210704216530765432107054612307654321070456123075643210704561230765432107054620317635421070653346203165421051456203176354210705462031765342107035620543135642106145620317653421070546203176543210704562031756432107045620317654321070542630176453210706423563015453210616542463014453210616423530146543210714265301756432107042653017654321070546230176543210704562301756432107045623017654321070542631076453210706423563105453210616542463104453210616423531046543210714265310756432107042653107654321070546231076543210704562310756432107045623107654321070546301276543120704563012756431207045630127654312070546310276543210704563102756432107045631027654321070546301276543210704563012756432107045630127654321070 (by decide +kernel)))) (
  fork 3 (
  batch 0x154316207634521070543162076435210706313546205435210614531620763452107054316207436521070654315620343521061631345620534521061631354620534521061654331620543521061645315620334521061643145620434521061654315620334521061613452075634210706431452036534210716313465205534210616313452046534210714316520756342107043165207653421070431652073654210703164520756342107065314465205342105131645207653421070561342073465210706543156520434210516313542046543210715316420765432107063135642054532106163136542054532106156134207456321070653144203654321071316542074563210703165420754632107031654207465321070316542076453210703165420756432107031654207654321070543612076543210705346120765432107065334612055432106145361207654321070654345612054321051435612076543210703456120745632107065433612055432106165433561206432105135461207654321070345612075643210703456120765432107054362017654321070534620176543210706533462015543210614536201765432107065434562015432105143562017654321070345620174563210706543362015543210616543356201643210513546201765432107034562017564321070345620176543210705436210765432107053462107654321070653346210554321061453621076543210706543456210543210514356210765432107034562107456321070654336210554321061654335621064321051354621076543210703456210756432107034562107654321070 (by decide +kernel)) (
  down (
  fork 2 (
  batch 0x163451560235432106164351560235432106163514460245432106163451560234532106165134360255432106143516027654321070345160274563210706451436024543210616543351602643210513451602764532107065133460255432106134516027654321070514360276543210705341460235643210714153602756432107041536027654321070563415560244321051651205432365341061341560274563210705641436024543210615641435602543210513514602765432107034156027564321070341560276543210705413602765432107053146027654321070463145602445321061456315602345321061456315560244321051413560276543210703145602745632107031456027546321070314560274653210703145602764532107031456027564321070314560276543210705436012765431207053460127654312070653346012554312061453601276543120706543456012543120514356012765431207034560127456312070654336012554312061654335601264312051354601276543120703456012756431207034560127654312070654310275436210706543102753462107046531027543621070654310274536210706543443102556210516543102743562107045631027345621070654331024543621071654331024435621071654310273546210705643102734562107065431027345621070543106276345210705431062764352107063104546244352106145310627634521070543106274365210706543106622435210616310445624345210616310454624345210616543310625435210616453106622345210616431055623345210616543106622345210616013452756342107064310552265342107163104465245342106163104452365342107143106527563421070431065276534210704310652736542107031064527563421070653105465243421051310645276534210705601342734652107065431066523342105163104542365432107153106427654321070631045642445321061631046542445321061560134274563210706531054226543210713106542745632107031065427546321070310654274653210703106542764532107031065427564321070310654276543210705436012765432107053460127654321070653346012554321061453601276543210706543456012543210514356012765432107034560127456321070654336012554321061654335601264321051354601276543210703456012756432107034560127654321070 (by decide +kernel)) (
  down (
  fork 2 (
  batch 0x163036154255432106161530564235432106163035164254532106163036154254532106165136303422543210626153054226543210713061542745632107030615427546321070651330642545321061306154276453210706513306425543210613061542765432107063035142465432107160351427564321070630351424465321071630365142545321061651430642256321061653046514254321051306514274563210703065142754632107030651427465321070306514276453210703065142756432107030651427654321070630354124654321071530641276543210706303564125453210616303654125453210615603412745632107065304412365432107130654127456321070306541275463210703065412746532107030654127645321070306541275643210703065412765432107054130627634521070541306276435210705413062746352107045314630362245210524313630356234521052654130662243521061456315306244521051541306273645210706543413062635210514531430624645210616413055623345210616541306622345210616031452756342107064130552265342107141306527536421070413065276354210704130652756342107041306527653421070413065273654210706413055223654210714130652735642107064130565233542106143133065255642106165413066523342105163035431256542106154603127653421070653346031265421051456031276354210704560312756342107045603127653421070456031273654210705460312736542107045603127356421070654360312535421061654356031263421051654305312365421061 (by decide +kernel)) (
  batch 0x15430612763452107054306127643521070630354612543521061453061276345210705430612743652107065430561234352106163034561253452106163035461253452106165433061254352106164530561233452106164304561243452106165430561233452106160345127543621070603451275346210704603512754362107060345127453621070430651275436210706034512743562107065430545124362105130645127543621070653044512434621061603451273546210706543055123346210616034512734562107061543065226342106164304615245342106163034615255342106161530545236342106143061527563421070430615276534210706513630345233421052645146303522342105265304461525342105164530561524342105165136430452234210526543056152434210516034512756342107064304512365342107163034651255342106163034512465342107143065127563421070430651276534210704306512736542107030645127563421070653044651253421051306451276534210705643012734215607065430565124342105151430627634521070514306276435210706303514625435210615413630362243521062514306274365210706514306622435210616303415625345210616303514625345210615641430624435210615413306246435210715143062734652107065143066223452106156034127634521070560341276435210706303564125435210616303654125435210615603412743652107043560127652143070306541274365210706303564125345210616530441233465210713065412764352107056034127346521070654305341246521051 (by decide +kernel)))))))) (
  fork 2 (
  fork 1 (
  batch 0x15432610765432107054236107654321070534261076543210705324610765432107052436107654321070523461076543210705632446104543210616532446104543210614532610765432107045236107654321070652343610554321061435261076543210706543255610443210514325610765432107065334261055432106142536107654321070456325561044321051423561076543210703425610745632107056424361045432106134526107456321070654243610454321061654243561054321051354261076543210706543352610643210513524610765432107065233461055432106134526107654321070654325561043421051342561076543210706543254561053210416543326105543210616543325610643210513254610765432107032456107564321070324561076543210702345610734562107023456107435621070654354332610432104256434261045432106165434261044532106165434261045432106123456107346521070654342561054321051654325436107321041254361076543210706543253610643210512534610765432107065432435610732104165332461055432106165434245610632104124536107654321070234561075634210702435610765432107023456107456321070654323610554321061654323561064321051235461076543210702345610756432107023456107654321070 (by decide +kernel)) (
  down (
  fork 1 (
  batch 0x15432601765432107054236017654321070534260176543210705324601765432107052436017654321070523460176543210705632446014543210616532446014543210614532601765432107045236017654321070652343601554321061435260176543210706543255601443210514325601765432107065334260155432106142536017654321070456325560144321051423560176543210703425601745632107056424360145432106134526017456321070654243601454321061654243560154321051354260176543210706543352601643210513524601765432107065233460155432106134526017654321070654325560143421051342560176543210706543254560153210416543326015543210616543325601643210513254601765432107032456017564321070324560176543210702345601734562107023456017435621070654354332601432104256434260145432106165434260144532106165434260145432106123456017346521070654342560154321051654325436017321041254360176543210706543253601643210512534601765432107065432435601732104165332460155432106165434245601632104124536017654321070234560175634210702435601765432107023456017456321070654323601554321061654323560164321051235460176543210702345601756432107023456017654321070 (by decide +kernel)) (
  down (
  fork 1 (
  batch 0x16203543146543210715420631765432107062035431465342107164204531365432107160254317563421070520643176543210706520446314543210616203465315543210616203453146543210714520631765432107062035431443652107162036543154352106165432064313562105165204431365432107162034563155342106145206317653421070654205563144321051420653176543210706520445631534210516452053125634210716203456315345210616203543143654210716542053124356210716203654315354210616543620331243521062645205312653421071620356431534521061620365431534521061560243173456210706520465431534210514560231734562107065436203312543210626543652043124321052645205312654321071654205312564321071654205312654321071206543173456210702065431743562107020654317354621070206543175346210702065431745362107020654317543621070206543173465210702065431743652107065432063153452106120654317634521070654320631543521061206543176435210706543206531634210516543206315534210612065431736542107020654317635421070206543175634210702065431765342107020654317456321070654320631554321061654320653164321051206453176543210702065431756432107020654317654321070 (by decide +kernel)) (
  down (
  fork 1 (
  batch 0x1654320654136231051632045413654231071620353414654231071532064176542310705206341765423107056023417645231070632045641445231061653205412546231071602354174562310706320465414452310616203563415452310616203653415452310615602341745623107065432064126523106165336203412542310626352054126542310714560231756324107065320541265423107165204365415423105165204364145423106162033654154523106162033654155423106135602417456231070620335414654231071620335641545231061352064176542310706543620334135231052320654176254310706542053413562310616520434136542310713206541745623107032065417546231070320654174652310703206541764523107032065417564231070320654176542310703206541726543107020653417456231070654362033541423104220653417546231070206354174562310706543462035413231042654365204341323104265434652044122310426543360254172310416543460254162310416533206415452310612065341764523107065433560241723104165332064155423106165420536541523104120635417654231070654345602416231041206534176542310704560231723654107065436320454132310426543653205412231042654360235417231041654356023417231041654320665414231041 (by decide +kernel)) (
  batch 0x154320617623451070543206176324510705432061762435107054320617642351070543206176342510705432061764325107063204546144325106154320617462351070453206176234510705432463204612451042620354361543251061543362036124325106254320617432651070654320661243251061620354361542351061635420661243251061432363204561345104265432066124235106165420536134325106164335420616325105163234520616345105162035436153245106162033456154235106154336203612324510626203354615432510613542061764325107054320617346251070345206176234510704323620356133451052654320661234251061654325320615451041543206173264510706543320615432510615432432061564510516432055613324510616543206612324510616203345615234510616543252061443510516203354615234510615432061726435107062034536152345106162035436152345106165432063461425104165434206144325106164520536132345106163452066122345106164534206144325106154332061464325107165433420616235105164335420616235105165434206143245106154332061463245107163420556132345106165432066122435106163204456142345106163204546142345106165434320616235105164532066122345106164320556132345106165432066122345106160234517562341070602345175632410706024351756234107064320551265324107163420551265234107164320551265234107163204465145234106146023517562341070653205451362341061632044513652341071620343651552341061620343514652341071432065175623410704320651765234107062034365155324106143602517653241070432065175632410704320651765324107065204436515324105134602517563241070652363204451334104262033451456324107143206517356241070620334514653241071653244602516341041346025176532410706203346515523410616203345146523410713420651756234107034206517652341070432065173265410703206451756234107043206517325641070320645176523410704323320651656410516543206651332410516543252065153410414320651726534107065436203351323410522064351756234107065336203451323410522063451756234107065204346515234105165204436515234105165433602516234105120634517652341070653346025162341051206435176523410705643420651532410516433206515532410616543420651532410512063451765324107043232065155634106165342066513234105143206517236541070654363204512234105265320546514234105165436023516234105156023417234651070654320665132341051 (by decide +kernel))))))))) (
  down (
  down (
  down (
  down (
  down (
  down (
  down (
  down (
  fork 2 (
  fork 1 (
  batch 0x1123456072345610701234560732456107012345607243561070123456074235610701234560734256107012345607432561070123456072354610706543543241603321042564345432416032103256432516035432106165435342416033210424653251603543210616543445324160321032653354231603432105265434543241603210325634251603543210615432416034563210714563251603543210616543251603345210615433652316034321052543365424160332104265342516035432106165432516034532106165432516035432106112345607234651070654343231560432104265434432315604210324563251560443210516543251560434210516543251560443210516543123605234510616543154326073210416543415432607210311543260765432107065434154260632104115423607654321070564341542360721031653315426064321051564341543260721031153426076543210706543153260643210511532460765432107064324156043452106165434152605432105165431524360732104115243607654321070654315236064321051152346076543210706543123560623410516543143256073210415643414523607210315632414604543210616543143526073210416532414604543210611234560723654107065432514560532104165434145326072103114532607654321070654341452606321041145236076543210706543414325607210316523143605543210616543251435606210311435260765432107012345607562341070143256076543210706542414356063210416533142605543210616543414256063210411425360765432107043231456055632106114235607654321070654341324560721031134256074563210706543543241360421032564241360454321061134526074563210706542413604543210616543432313560521032654241356054321051654354331326052103213542607654321070654313526064321051135246076543210705643251345606210316523134605543210616543251345606210311345260765432107043231345606562105113425607654321070123456074562310706543132605543210616543132560643210511325460765432107013245607564321070132456076543210701234560734562107012345607435621070654354331260432104256434126045432106165434126044532106165434126045432106112345607346521070654341256054321051654312543607321041125436076543210706543125360643210511253460765432107065431243560732104165331246055432106165434124560632104112453607654321070123456075634210701243560765432107012345607456321070654312360554321061654312356064321051123546076543210701234560756432107012345607654321070 (by decide +kernel)) (
  batch 0x1231456073456210702314560743562107023415607345621070654325431560621031654354314260332104256431526035432106165435341426033210424653152603543210616533541326034321052563415260354321061543142603456321071456315260354321061234516073456210705433651326034321052543365414260332104265341526035432106165431526034532106165431526035432106165434313256043210424563152560443210516523416345605210316543152560443210516543254316073210412543160765432107065434254160632104125413607654321070653325416064321051253416076543210706543253160643210512531460765432107065132346053452106165434251605432105165432514360732104125143607654321070654325136064321051251346076543210706543243156073210415631424604543210616543243516073210416531424604543210616543152456053210412453160765432107065434245160632104124513607654321070651324360554321061243516076543210704323654315560321032243156076543210706541424356063210416533241605543210616543424156063210412415360765432107043132456055632106124135607654321070234156074563210705641423604543210612345160745632107065414236045432106165414235605432105123541607654321070654323516064321051235146076543210706513234605543210612345160765432107065432165603234105123415607654321070654321645604231041654323160554321061654323156064321051231546076543210702314560756432107023145607654321070654321634560521031654321643560521031654354332160432104256434216045432106165434216044532106165434216045432106156432163456052103165434215605432105165432154360732104121543607654321070654321536064321051215346076543210706543214356073210416533214605543210616543421456063210412145360765432107065434432145603210322143560765432107021345607456321070654321360554321061654321356064321051213546076543210702134560756432107021345607654321070 (by decide +kernel))) (
  fork 2 (
  batch 0x15632154603543210613652154603543210615623154603543210613562154603543210616523154603543210616532154603543210614532160765432107045312607654321070452316076543210704521360765432107045132607654321070451236076543210705621443604543210616521443604543210614352160765432107043512607654321070651343260554321061432516076543210706543216560343210514321560765432107065234316055432106143152607654321070345621656034321051431256076543210705631442604543210616531442604543210614253160765432107042513607654321070651342360554321061423516076543210706542316560343210514231560765432107065334216055432106142153607654321070365421656034321051421356076543210705632441604543210616532441604543210614153260765432107041523607654321070652341360554321061413526076543210704562316560343210514132560765432107065334126055432106141253607654321070456321656034321051412356076543210703412560745632107034215607456321070564215360354321061465215360354321061652354133603432105256241536035432106134512607456321070456215360354321061542365133603432105265241536035432106134521607456321070654215360354321061456215356044321051654215356044321051354216076543210703541260765432107065233541606432105135241607654321070654335216064321051352146076543210706542435160543210513514260765432107065433512606432105135124607654321070562143460454321061652143460454321061345216076543210703451260765432107065133426055432106134251607654321070654321656033421051342156076543210706523341605543210613415260765432107043214560334562107134125607654321070654325415605321041564143260454321061654325451605321041654143260454321061654143256054321051325416076543210706543325160643210513251460765432107065133246055432106132451607654321070432365414560332104232415607654321070654321645604321041654332160554321061654332156064321051321546076543210703214560756432107032145607654321070654315425605321041564243160454321061654315452605321041654243160454321061654243156054321051315426076543210706543315260643210513152460765432107065233146055432106131452607654321070654244313560332104231425607654321070345621645604321041654331260554321061654331256064321051312546076543210703124560756432107031245607654321070 (by decide +kernel)) (
  batch 0x1543216076543210705431260765432107054231607654321070542136076543210705413260765432107054123607654321070534216076543210705341260765432107053241607654321070532146076543210705314260765432107053124607654321070524316076543210705241360765432107052341607654321070523146076543210705214360765432107052134607654321070514326076543210705142360765432107051342607654321070513246076543210705124360765432107051234607654321070 (by decide +kernel)))))))))))))
theorem chain_checked_small : CheckedChains 7 false := by
  apply roots_ok
  intro n lo hi
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b1False
  · exact b2False
  · exact b3False
  · exact b4False
  · exact b5False
  · exact b6False
  · exact b7False
end BWork
namespace DWork
variable {j : ℕ} {V : Type}
def tri (n : ℕ) := n * (n-1) / 2
theorem tri_succ (n : ℕ) : tri (n+1) = tri n + n := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold tri
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    omega
theorem tri_mono : Monotone tri := monotone_nat_of_le_succ fun i => by rw [tri_succ]; omega
theorem pos_ord {a b : Fin j} (h : a < b) : edgePos s(a,b) = tri b.val + a.val := by
  change max a.val b.val * (max a.val b.val - 1) / 2 + min a.val b.val = _
  change a.val < b.val at h
  rw [max_eq_right h.le, min_eq_left h.le]
  rfl
theorem ordered {e : Sym2 (Fin j)} (h : ¬e.IsDiag) :
    ∃ a b : Fin j, a < b ∧ e = s(a,b) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases lt_or_gt_of_ne (show a ≠ b from h) with l | l
    · exact ⟨a,b,l,rfl⟩
    · exact ⟨b,a,l,Sym2.eq_swap⟩
theorem pos_inj {e f : Sym2 (Fin j)} (h : ¬e.IsDiag) (k : ¬f.IsDiag)
    (eq : edgePos e = edgePos f) : e = f := by
  obtain ⟨a,b,l,rfl⟩ := ordered h
  obtain ⟨c,d,m,rfl⟩ := ordered k
  rw [pos_ord l, pos_ord m] at eq
  have hb : b = d := by
    rcases lt_trichotomy b d with lt | eq' | gt
    · have := tri_mono (show b.val+1 ≤ d.val from lt)
      rw [tri_succ] at this
      omega
    · exact eq'
    · have := tri_mono (show d.val+1 ≤ b.val from gt)
      rw [tri_succ] at this
      omega
  subst d
  rw [show a = c by omega]
theorem bit_single (a b : ℕ) :
    (1 <<< a : ℕ).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
theorem mask_aux (E : List (Sym2 (Fin j))) (a i : ℕ) :
    (E.foldl (fun m e => m ||| (1 <<< edgePos e)) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ e ∈ E, edgePos e = i := by
  induction E generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, bit_single, or_assoc, -Nat.testBit_shiftLeft]
theorem edgeMask_spec (E : List (Sym2 (Fin j))) (h : ∀ e ∈ E, ¬ e.IsDiag)
    (e : Sym2 (Fin j)) (he : ¬ e.IsDiag) :
    (mask E).testBit (edgePos e) = true ↔ e ∈ E := by
  simp only [mask, mask_aux, Nat.zero_testBit, Bool.false_eq_true, false_or]
  exact ⟨fun ⟨f,hf,eq⟩ => pos_inj (h f hf) he eq ▸ hf, fun h => ⟨e,h,rfl⟩⟩
theorem links_ends {p : List V} {e : Sym2 V} (h : e ∈ links p) : ∀ a ∈ e, a ∈ p := by
  induction p with
  | nil => simp [links] at h
  | cons a p ih =>
    cases p with
    | nil => simp [links] at h
    | cons b t =>
      change e ∈ s(a,b) :: links (b :: t) at h
      rcases List.mem_cons.mp h with rfl | ht
      · simp [Sym2.mem_iff]
      · exact fun x hx => List.mem_cons_of_mem _ (ih ht x hx)
theorem links_good {p : List V} (hn : p.Nodup) :
    (links p).Nodup ∧ ∀ e ∈ links p, ¬e.IsDiag := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    cases p with
    | nil => simp [links]
    | cons b t =>
      obtain ⟨na,nd⟩ := List.nodup_cons.mp hn
      obtain ⟨nn,ne⟩ := ih nd
      change (s(a,b) :: links (b :: t)).Nodup ∧ ∀ e ∈ s(a,b) :: links (b :: t), _
      refine ⟨List.nodup_cons.mpr ⟨fun h => na (links_ends h a (by simp)),nn⟩, ?_⟩
      exact List.forall_mem_cons.mpr ⟨show a ≠ b from fun he => na (by simp [he]),ne⟩
theorem links_close (a : V) (t : List V) (b : V) :
    links (a :: t ++ [b]) = links (a :: t) ++ [s(t.getLast?.getD a,b)] := by
  induction t generalizing a with
  | nil => rfl
  | cons x t ih =>
    change s(a,x) :: links (x :: t ++ [b]) = s(a,x) :: (links (x :: t) ++ _)
    rw [ih]
    cases t <;> simp [List.getLast?_eq_some_getLast]
theorem wrap_good {p : List V} (hn : p.Nodup) (hl : 3 ≤ p.length) :
    (wrap p).Nodup ∧ ∀ e ∈ wrap p, ¬e.IsDiag := by
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,t⟩⟩⟩ := p <;> try simp at hl
  let z := (b :: c :: t).getLast?.getD a
  have hz : z ∈ c :: t := by
    simp [z, List.getLast?_eq_some_getLast, List.getLast_mem]
  obtain ⟨na,nd⟩ := List.nodup_cons.mp hn
  have nb := (List.nodup_cons.mp nd).1
  have za : z ≠ a := fun eq => na (List.mem_cons_of_mem _ (eq ▸ hz))
  have zb : z ≠ b := fun eq => nb (eq ▸ hz)
  obtain ⟨nn,ne⟩ := links_good hn
  change (links (a :: b :: c :: t ++ [a])).Nodup ∧ ∀ e ∈ links (a :: b :: c :: t ++ [a]), _
  rw [links_close]
  have nm : s(z,a) ∉ links (a :: b :: c :: t) := by
    intro h
    change s(z,a) ∈ s(a,b) :: links (b :: c :: t) at h
    rcases List.mem_cons.mp h with he | ht
    · exact (show z ∉ s(a,b) by simp [za,zb]) (he ▸ Sym2.mem_mk_left z a)
    · exact na (links_ends ht a (by simp))
  exact ⟨by rw [List.nodup_append]; exact ⟨nn,by simp,by intro x hx y hy; obtain rfl := List.mem_singleton.mp hy; exact fun e => nm (e ▸ hx)⟩,
    List.forall_mem_append.mpr ⟨ne, by simpa [z] using za⟩⟩
theorem cycleMask_spec (p : List (Fin j)) (hn : p.Nodup) (hl : 3 ≤ p.length)
    (e : Sym2 (Fin j)) (he : ¬ e.IsDiag) :
    (wrap p).count e = if (cycleMask p).testBit (edgePos e) then 1 else 0 := by
  obtain ⟨nd,ng⟩ := wrap_good hn hl
  unfold cycleMask
  simp only [edgeMask_spec _ ng _ he, nd.count]
theorem gmask_spec (H : Graph j) (e : Sym2 (Fin j)) (he : ¬e.IsDiag) :
    (gmask H).testBit (edgePos e) = true ↔ e ∈ H.edgeSet := by
  have aux (f) (hf : f ∈ H.edgeFinset.toList) : ¬f.IsDiag :=
    H.not_isDiag_of_mem_edgeSet (by simpa using hf)
  simpa [gmask] using edgeMask_spec _ aux e he
def Clean (P : Words (Fin j)) :=
  (∀ p ∈ P, p.Nodup ∧ 3 ≤ p.length) ∧
  (∀ A p B, P = A ++ p :: B → (seen A).2 &&& cycleMask p = 0)
theorem clean_add (P : Words (Fin j)) (p : List (Fin j)) :
    Clean (P ++ [p]) ↔ Clean P ∧ (p.Nodup ∧ 3 ≤ p.length) ∧ (seen P).2 &&& cycleMask p = 0 := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨⟨fun q h => ha q (by simp [h]),?_⟩,ha p (by simp),hb P p [] rfl⟩
    intro A q B eq
    exact hb A q (B ++ [p]) (by simp [eq])
  · rintro ⟨⟨ha,hb⟩,hp,hq⟩
    refine ⟨List.forall_mem_append.mpr ⟨ha,by simpa using hp⟩,?_⟩
    intro A q B eq
    induction B using List.reverseRecOn with
    | nil =>
      have hPA := List.append_inj_left' eq (by simp)
      subst A
      have hh : p = q := List.cons.inj (List.append_cancel_left eq) |>.1
      subst q
      exact hq
    | append_singleton B a _ =>
      have e : P ++ [p] = (A ++ q :: B) ++ [a] := by simpa using eq
      exact hb A q B (List.append_inj_left' e (by simp))
theorem seen_add (P : Words (Fin j)) (p : List (Fin j)) :
    seen (P ++ [p]) = addMask (seen P) (cycleMask p) := by
  simp [seen]
theorem clean_total {P : Words (Fin j)} (h : Clean P) (e : Sym2 (Fin j)) (he : ¬e.IsDiag) :
    total P e ≤ 2 ∧ ((seen P).1.testBit (edgePos e) = true ↔ 1 ≤ total P e) ∧
      ((seen P).2.testBit (edgePos e) = true ↔ 2 ≤ total P e) := by
  induction P using List.reverseRecOn with
  | nil => simp [total,seen]
  | append_singleton P p ih =>
    obtain ⟨hP,⟨nd,hl⟩,h0⟩ := (clean_add P p).mp h
    obtain ⟨ub,o,t⟩ := ih hP
    have h1 := congrArg (fun n : ℕ => n.testBit (edgePos e)) h0
    have hs : total (P ++ [p]) e = total P e + (wrap p).count e := by simp [total]
    simp only [hs,cycleMask_spec p nd hl e he,seen_add,addMask,Nat.testBit_and,
      Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_true,Bool.and_eq_true,o,t] at h1 ⊢
    cases eq : (cycleMask p).testBit (edgePos e)
    · simp [ub]
    · have nt : ¬ 2 ≤ total P e := fun hh => by simp [eq, t.mpr hh] at h1
      simp only [if_true,or_true,and_true]
      exact ⟨by omega, by simp, by omega⟩
theorem cover_check_sound {H : Graph j} {P : Words (Fin j)} (h : MaskCover H P) :
    Cover H P := by
  have aux (e : Sym2 (Fin j)) (he : ¬e.IsDiag) :=
    clean_total (P := P) ⟨h.1,h.2.1⟩ e he
  constructor
  · intro p hp
    obtain ⟨nd,hl⟩ := h.1 p hp
    refine ⟨hl,nd,?_⟩
    intro e he
    have ng := (wrap_good nd hl).2 e he
    have h1 := (aux e ng).2.1.mpr (List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨p,hp,he⟩))
    rw [h.2.2] at h1
    exact (gmask_spec H e ng).mp h1
  · intro e he
    have ng := H.not_isDiag_of_mem_edgeSet he
    obtain ⟨hle,_,ht⟩ := aux e ng
    rw [h.2.2] at ht
    exact le_antisymm hle (ht.mp ((gmask_spec H e ng).mpr he))
theorem fan_check_sound {H : Graph j} {P : Words (Fin j)} {S : Finset (Fin j)}
    {p : List (Fin j)} {col : Fin (links p).length → Fin P.length}
    (hc : Cover H P) (h : LabelsOK P S p col) : FanPath P S p col := by
  obtain ⟨nd,sub,ha,hb,hc',last⟩ := h
  refine ⟨nd,sub,ha,hb,?_,last⟩
  intro i
  obtain ⟨hl,hn,_⟩ := hc.1 _ (List.get_mem P (col i))
  exact (edgeMask_spec _ (wrap_good hn hl).2 _
    ((links_good nd).2 _ (List.get_mem _ i))).mp (hc' i)
end DWork
namespace DWork
variable {j : ℕ}
def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allN n f
theorem allN_iff {n : ℕ} {f} : allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    rw [allN, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h,k⟩ i hi => if e : i = n then e ▸ h else k _ (by omega),
      fun h => ⟨h _ (by omega), fun i hi => h _ (by omega)⟩⟩
def unionN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => unionN n f ||| f n
theorem unionN_spec {n i : ℕ} {f} :
    (unionN n f).testBit i = true ↔ ∃ a < n, (f a).testBit i = true := by
  induction n with
  | zero => simp [unionN]
  | succ n ih =>
    rw [unionN, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨a,h,e⟩ | e)
      · exact ⟨a,by omega,e⟩
      · exact ⟨n,by omega,e⟩
    · rintro ⟨a,h,e⟩
      by_cases ha : a = n
      · exact .inr (ha ▸ e)
      · exact .inl ⟨a,by omega,e⟩
def bits (j : ℕ) (p : ℕ → Bool) := unionN j fun i => if p i then 1 <<< i else 0
theorem bits_spec {p : ℕ → Bool} {i : ℕ} :
    (bits j p).testBit i = true ↔ i < j ∧ p i = true := by
  rw [bits, unionN_spec]
  simp only [apply_ite (fun n : ℕ => n.testBit i),bit_single,Nat.zero_testBit]
  constructor
  · rintro ⟨a,h,hb⟩
    split at hb
    · obtain rfl := of_decide_eq_true hb; exact ⟨h,by assumption⟩
    · contradiction
  · rintro ⟨hi,h⟩; exact ⟨i,hi,by simp [h]⟩
theorem bits_lt (p : ℕ → Bool) : bits j p < 2^j := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact Bool.eq_false_iff.mpr fun h => (bits_spec.mp h).1.not_ge hi
def vs (j m : ℕ) := Finset.univ.filter fun a : Fin j => m.testBit a.val
@[simp] theorem mem_vs {m : ℕ} {a : Fin j} : a ∈ vs j m ↔ m.testBit a.val = true := by
  simp [vs]
theorem has_code (S : Finset (Fin j)) : ∃ m < 2^j, vs j m = S := by
  refine ⟨bits j (fun i => if h : i < j then decide (⟨i,h⟩ ∈ S) else false),bits_lt _,?_⟩
  ext i
  simp [bits_spec,i.isLt]
def ones : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => (if x.testBit 0 then 1 else 0) + ones n (x >>> 1)
theorem ones_spec (m : ℕ) : ones j m = (vs j m).card := by
  induction j generalizing m with
  | zero => simp [ones,vs]
  | succ j ih =>
    rw [ones,ih]
    simp [vs,Fin.card_filter_univ_succ',Nat.add_comm]
theorem ones_pad {n m : ℕ} (h : j ≤ n) (hm : m < 2^j) : ones n m = ones j m := by
  induction j generalizing n m with
  | zero =>
    simp at hm
    subst m
    induction n <;> simp_all [ones]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [ones,ones,ih (n:=n) (m:=m >>> 1) (by omega)]
      simp only [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      rwa [pow_succ] at hm
def popTable : ℕ := 0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def pop (x : ℕ) := (popTable >>> (4*x)) &&& 15
theorem pop_valid : allN 512 (fun m => pop m == ones 9 m) = true := by decide +kernel
theorem pop_spec {m : ℕ} (hn : j ≤ 9) (hm : m < 2^j) : pop m = (vs j m).card := by
  have e : m < 512 := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  exact (eq_of_beq (allN_iff.mp pop_valid _ e)).trans ((ones_pad hn hm).trans (ones_spec m))
def pos (a b : ℕ) := tri (max a b) + min a b
def edge (a b : ℕ) := (1 : ℕ) <<< pos a b
def adj (g a b : ℕ) := a != b && g.testBit (pos a b)
def graph (j g : ℕ) : Graph j where
  Adj x y := adj g x.val y.val = true
  symm := by constructor; intro x y; simp [adj,pos,ne_comm,max_comm,min_comm]
  loopless := by constructor; intro x; simp [adj]
theorem pos_eq (a b : Fin j) : pos a.val b.val = edgePos s(a,b) := rfl
theorem adj_eq {g : ℕ} {a b : Fin j} :
    (graph j g).Adj a b ↔ a ≠ b ∧ g.testBit (edgePos s(a,b)) = true := by
  change adj g a.val b.val = true ↔ _
  simp [adj,pos_eq,Fin.val_inj]
def row (j g a : ℕ) := bits j (adj g a)
def deg (j g a : ℕ) := pop (row j g a)
theorem row_spec (g : ℕ) (a b : Fin j) :
    (row j g a.val).testBit b.val = true ↔ (graph j g).Adj a b :=
  bits_spec.trans (and_iff_right b.isLt)
theorem row_eq (g : ℕ) (a : Fin j) :
    vs j (row j g a.val) = (graph j g).neighborFinset a := by
  ext b; simp [row_spec]
theorem deg_eq (hn : j ≤ 9) (g : ℕ) (a : Fin j) : deg j g a.val = (graph j g).degree a := by
  rw [deg,pop_spec (m:=row j g a.val) hn (bits_lt _),row_eq,card_neighborFinset_eq_degree]
theorem pos_lt {e : Sym2 (Fin j)} (he : ¬e.IsDiag) : edgePos e < tri j := by
  obtain ⟨a,b,l,rfl⟩ := ordered he
  have h := tri_mono (show b.val+1 ≤ j from b.isLt)
  rw [tri_succ] at h
  rw [pos_ord l]; omega
theorem pos_exists {i : ℕ} (h : i < tri j) : ∃ a b : Fin j, a < b ∧ pos a.val b.val = i := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ j ih =>
    rw [tri_succ] at h
    by_cases ht : i < tri j
    · obtain ⟨a,b,l,e⟩ := ih ht
      exact ⟨a.castSucc,b.castSucc,l,e⟩
    · refine ⟨⟨i-tri j,by omega⟩,Fin.last j,?_,?_⟩
      · change i-tri j < j; omega
      · simp [pos,max_eq_right (by omega : i-tri j ≤ j),min_eq_left (by omega : i-tri j ≤ j)]
        omega
theorem gmask_eq {g : ℕ} (hg : g < 2^(tri j)) : gmask (graph j g) = g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < tri j
  · obtain ⟨a,b,l,e⟩ := pos_exists h
    rw [pos_eq] at e
    subst i
    apply Bool.eq_iff_iff.mpr
    rw [gmask_spec _ s(a,b) (show a ≠ b from l.ne),mem_edgeSet,adj_eq,and_iff_right l.ne]
  · rw [Nat.testBit_lt_two_pow (x:=g) (i:=i) (lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by omega)))]
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain _ | ⟨e,he,rfl⟩ := (mask_aux (graph j g).edgeFinset.toList 0 i).mp hb
    · simp_all
    · have := pos_lt ((graph j g).not_isDiag_of_mem_edgeSet (by simpa using he : e ∈ (graph j g).edgeSet))
      contradiction
def spread : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => 2^36 * spread n (x >>> 1) + (x.testBit 0).toNat
def spread6 (x : ℕ) := ((x % 64) * 0x80000000100000000200000000400000000800000001) &&& 0x1000000001000000001000000001000000001000000001
theorem spread6_ok (x : ℕ) : spread6 x = spread 6 x := by
  have hv : allN 64 (fun i => spread6 i == spread 6 i) = true := by decide +kernel
  have aux (n x : ℕ) : spread n (x % 2^n) = spread n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [spread,spread]
      have he : (x % 2^(n+1)) >>> 1 = (x >>> 1) % 2^n := by
        apply Nat.eq_of_testBit_eq
        intro i; simp [add_comm]
      rw [he,ih,Nat.testBit_mod_two_pow]
      simp
  rw [← aux 6 x]
  change spread6 x = spread 6 (x % 64)
  rw [← eq_of_beq (allN_iff.mp hv _ (Nat.mod_lt x (by decide)))]
  simp [spread6]
def wide : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => 2^216 * wide n (x >>> 6) + spread6 x
theorem spread_add (m n x : ℕ) :
    spread (n+m) x = 2^(36*m) * spread n (x >>> m) + spread m x := by
  induction m generalizing x with
  | zero => simp [spread]
  | succ m ih =>
    have eq : x >>> 1 >>> m = x >>> (m+1) := by
      apply Nat.eq_of_testBit_eq; intro i; simp [add_assoc,add_comm,add_left_comm]
    rw [← Nat.add_assoc,spread,ih,spread,eq,Nat.mul_succ,Nat.pow_add,Nat.mul_add,
      ← Nat.add_assoc,←Nat.mul_assoc,Nat.mul_comm (2^36) (2^(36*m))]
theorem wide_ok (n x : ℕ) : wide n x = spread (6*n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [wide, ih, spread6_ok, Nat.mul_succ, spread_add 6 (6*n)]
theorem spread_mul {i k n x y : ℕ} (hi : i < n) (hk : k < 36) (hy : y < 2^36) :
    (spread n x * y).testBit (36*i+k) = (x.testBit i && y.testBit k) := by
  induction i generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [spread,Nat.add_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add]
      · cases x.testBit 0 <;> simp [hk]
      · cases x.testBit 0 <;> simp; exact hy
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [spread,Nat.add_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add]
      · rw [if_neg (by omega), show 36*(i+1)+k-36=36*i+k by omega,ih (by omega),
          Nat.testBit_shiftRight,add_comm 1 i]
      · cases x.testBit 0 <;> simp; exact hy
def square (x : ℕ) := wide 6 x * (x % (2^36))
theorem sq_spec {i k : ℕ} (x : ℕ) (hi : i < 36) (hk : k < 36) :
    (square x).testBit (36*i+k) = (x.testBit i && x.testBit k) := by
  rw [square,wide_ok,spread_mul hi hk (Nat.mod_lt _ (by decide)),Nat.testBit_mod_two_pow]
  simp [hk]
def apartTable : ℕ := 0x1fffff007e07fff00bef83ff00df7bc3f00efbddc700f7deed900fbef76a00fdf7bb43f0007fff5f00f83ff6f017bc3f7701bddc77b01deed97d01ef76a7e01f7bb49f3e003ffaf5e03c3fb76e05dc7bb7606ed9bd7a0776abe7c07bb4cf9e7803fd7aeb81c7dbb6d82d9ddbae836adebcf03b4e7cf39c07ebd75ac19eddb6b42aeedd73834f3e79ccc1f5ebad542f6edb5984f9f3ce648faf5d6a90fcf9e7320
def star (i : ℕ) := (0xff000000080fe000004081f8000204107c001020843c008104223804082112602041089501020844b >>> (36*i)) &&& (2^36-1 : ℕ)
theorem star_ok : allN 9 (fun i => allN 9 (fun a => allN a (fun b =>
    (star i).testBit (pos a b) == (i == a || i == b)))) = true := by decide +kernel
theorem apart_ok : allN 9 (fun a => allN a (fun b => allN 9 (fun c => allN c (fun d =>
    a == c || a == d || b == c || b == d ||
    apartTable.testBit (36*pos a b + pos c d))))) = true := by decide +kernel
theorem star_spec (hn : j ≤ 9) (z : Fin j) {e : Sym2 (Fin j)} (he : ¬e.IsDiag) :
    (star z.val).testBit (edgePos e) = true ↔ z ∈ e := by
  obtain ⟨a,b,lt,rfl⟩ := ordered he
  have h := allN_iff.mp (allN_iff.mp (allN_iff.mp star_ok z.val (by omega)) b.val (by omega)) a.val lt
  rw [← pos_eq,pos, max_comm, min_comm, ← pos,eq_of_beq h]
  simp [Sym2.mem_iff,or_comm,Fin.val_inj]
theorem apart_spec (hn : j ≤ 9) {H : Graph j} {e f} (hp : PairOK H e f) :
    apartTable.testBit (36*edgePos e + edgePos f) = true := by
  obtain ⟨a,b,l,rfl⟩ := ordered (H.not_isDiag_of_mem_edgeSet hp.1)
  obtain ⟨c,d,m,rfl⟩ := ordered (H.not_isDiag_of_mem_edgeSet hp.2.1)
  have h := allN_iff.mp (allN_iff.mp (allN_iff.mp (allN_iff.mp apart_ok b.val
    (by omega)) a.val l) d.val (by omega)) c.val m
  have ha := hp.2.2 a (by simp)
  have hb := hp.2.2 b (by simp)
  simp only [Sym2.mem_iff,not_or] at ha hb
  simp only [Bool.or_eq_true, beq_iff_eq, Fin.val_inj,hb.2,hb.1,ha.2,ha.1,false_or] at h
  rwa [pos_eq,pos_eq,Sym2.eq_swap (a:=b),Sym2.eq_swap (a:=d)] at h
theorem pos36 (hn : j ≤ 9) {e : Sym2 (Fin j)} (he : ¬e.IsDiag) :
    edgePos e < 36 := (pos_lt he).trans_le (tri_mono hn)
end DWork
namespace DWork
variable {j g : ℕ}
abbrev Entry := ℕ × ℕ
abbrev Table := List Entry
def vertices (p : List (Fin j)) := bits j fun i => if h : i < j then decide (⟨i,h⟩ ∈ p) else false
def entry (p : List (Fin j)) : Entry := (cycleMask p, vertices p)
theorem vertices_spec (p : List (Fin j)) (a : Fin j) :
    (vertices p).testBit a.val = true ↔ a ∈ p := by simp [vertices,bits_spec,a.isLt]
structure Counts where
  ok : Bool
  edges : ℕ × ℕ
  pairs : ℕ × ℕ
  thru : ℕ
def update (lo : ℕ) (s : Counts) (c : Entry) : Counts :=
  ⟨s.ok && (s.edges.2 &&& c.1 == 0),addMask s.edges c.1,addMask s.pairs (square c.1),
    if c.2 &&& lo == 0 then s.thru else s.thru ||| c.1⟩
def countTable (lo : ℕ) (T : Table) := T.foldl (update lo) ⟨true,(0,0),(0,0),0⟩
def stats (lo : ℕ) (P : Words (Fin j)) := countTable lo (P.map entry)
theorem stats_add (lo : ℕ) (P : Words (Fin j)) (p : List (Fin j)) :
    stats lo (P ++ [p]) = update lo (stats lo P) (entry p) := by simp [stats,countTable]
theorem stats_edges (lo : ℕ) (P : Words (Fin j)) : (stats lo P).edges = seen P := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P p ih => rw [stats_add,seen_add,update]; simp only [ih]; rfl
def Good (j : ℕ) (P : Words (Fin j)) := ∀ p ∈ P, p.Nodup ∧ 3 ≤ p.length
theorem stats_clean {lo : ℕ} {P : Words (Fin j)} (hp : Good j P)
    (h : (stats lo P).ok = true) : Clean P := by
  induction P using List.reverseRecOn with
  | nil => exact ⟨hp,by simp⟩
  | append_singleton P p ih =>
    simp only [stats_add,update,stats_edges,Bool.and_eq_true,beq_iff_eq] at h
    exact (clean_add _ _).mpr ⟨ih (fun q hq => hp q (by simp [hq])) h.1,hp p (by simp),h.2⟩
theorem shared_eq {V : Type} (P : Words V) (e f : Sym2 V) [DecidableEq V] :
    (shared P e f).card = both P e f := by
  induction P with
  | nil => simp [shared,both]
  | cons p P ih =>
    unfold shared both at *
    erw [Fin.card_filter_univ_succ', List.filter_cons]
    erw [ih]
    simp only [decide_eq_true_eq]
    by_cases hh : Uses p e ∧ Uses p f
    · erw [if_pos hh, if_pos hh]; simp [Nat.add_comm]
    · erw [if_neg hh, if_neg hh]; simp
theorem stats_pairs (hn : j ≤ 9) {lo : ℕ} {P : Words (Fin j)} (hp : Good j P)
    {e f : Sym2 (Fin j)} (he : ¬e.IsDiag) (hf : ¬f.IsDiag) :
    let ep := (stats lo P).pairs
    let i := 36*edgePos e + edgePos f
    (ep.1.testBit i = true ↔ 1 ≤ (shared P e f).card) ∧
    (ep.2.testBit i = true ↔ 2 ≤ (shared P e f).card) := by
  simp only [shared_eq]
  induction P using List.reverseRecOn with
  | nil => simp [stats,countTable,both]
  | append_singleton P p ih =>
    obtain ⟨h1,h2⟩ := ih (fun q hq => hp q (by simp [hq]))
    obtain ⟨nd,hl⟩ := hp p (by simp)
    have hq : (square (cycleMask p)).testBit (36*edgePos e + edgePos f) = true ↔
        Uses p e ∧ Uses p f := by
      rw [sq_spec _ (pos36 hn he) (pos36 hn hf), Bool.and_eq_true]
      exact and_congr (edgeMask_spec _ (wrap_good nd hl).2 _ he)
        (edgeMask_spec _ (wrap_good nd hl).2 _ hf)
    have hb : both (P ++ [p]) e f = both P e f + (if Uses p e ∧ Uses p f then 1 else 0) := by
      by_cases h : Uses p e ∧ Uses p f <;> simp [both,h]
    simp only [stats_add,update,entry,addMask,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true,h1,h2,hq,hb]
    by_cases hh : Uses p e ∧ Uses p f <;> simp only [hh,if_true,if_false,and_true,or_true,true_iff,and_false,or_false] <;> try omega
def low (j g : ℕ) := bits j (fun i => deg j g i == 4)
def weak (j g : ℕ) :=
  let l := low j g
  if pop l > 1 then 2^36-1 else unionN j (fun i => if l.testBit i then star i else 0)
def strong (j g : ℕ) := g ^^^ (g &&& weak j g)
theorem low_spec (hn : j ≤ 9) (a : Fin j) :
    (low j g).testBit a.val = true ↔ (graph j g).degree a = 4 := by
  simp [low,bits_spec,deg_eq hn g a,a.isLt]
theorem low_only (hn : j ≤ 9) {e f : Sym2 (Fin j)} {z : Fin j}
    (hz : Fifth (graph j g) e f z) {i : ℕ} (h : (low j g).testBit i = true) :
    i = z.val := by
  have b : i < j := (bits_spec.mp h).1
  have hd := (low_spec (g:=g) hn ⟨i,b⟩).mp h
  by_contra ne
  have := hz.2.2 ⟨i,b⟩ (by intro h; exact ne (congrArg Fin.val h))
  omega
theorem strong_spec (hn : j ≤ 9) {e f : Sym2 (Fin j)} {z : Fin j}
    (hz : Fifth (graph j g) e f z) {d} (hd : d ∈ (graph j g).edgeSet) (nz : z ∉ d) :
    (strong j g).testBit (edgePos d) = true := by
  have h1 : pop (low j g) ≤ 1 := by
    rw [pop_spec (m:=low j g) hn (bits_lt _)]
    have sub : vs j (low j g) ⊆ {z} := fun a ha =>
      Finset.mem_singleton.mpr (Fin.ext (low_only hn hz (mem_vs.mp ha)))
    simpa using Finset.card_le_card sub
  have h2 : (weak j g).testBit (edgePos d) = false := by
    apply Bool.eq_false_iff.mpr
    unfold weak; dsimp only
    rw [if_neg (not_lt_of_ge h1), ne_eq,unionN_spec]
    rintro ⟨i,hi,hb⟩
    split_ifs at hb
    · rename_i h
      rw [low_only hn hz h] at hb
      exact nz ((star_spec hn z ((graph j g).not_isDiag_of_mem_edgeSet hd)).mp hb)
    · simp at hb
  have h3 : g.testBit (edgePos d) = true := by
    induction d using Sym2.inductionOn with
    | _ x y => exact (adj_eq.mp hd).2
  simp [strong,h2,h3]
theorem stats_thru (hn : j ≤ 9) {P : Words (Fin j)} (hp : Good j P)
    {e f : Sym2 (Fin j)} {z : Fin j} (hz : Fifth (graph j g) e f z)
    {d : Sym2 (Fin j)} (hd : ¬d.IsDiag)
    (ht : (stats (low j g) P).thru.testBit (edgePos d) = true) :
    ∃ p ∈ P, z ∈ p ∧ Uses p d := by
  induction P using List.reverseRecOn with
  | nil => simp [stats,countTable] at ht
  | append_singleton P p ih =>
    have prev (h : (stats (low j g) P).thru.testBit (edgePos d) = true) :
        ∃ q ∈ P ++ [p], z ∈ q ∧ Uses q d := by
      obtain ⟨q,hq,u⟩ := ih (fun w hw => hp w (by simp [hw])) h
      exact ⟨q,by simp [hq],u⟩
    simp only [stats_add,update] at ht
    split_ifs at ht
    · exact prev ht
    · rename_i h
      rw [Nat.testBit_or,Bool.or_eq_true] at ht
      rcases ht with h' | h'
      · exact prev h'
      have ne : vertices p &&& low j g ≠ 0 := fun e => h (beq_iff_eq.mpr e)
      obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero ne
      rw [Nat.testBit_and,Bool.and_eq_true] at hi
      rw [low_only hn hz hi.2] at hi
      obtain ⟨nd,hl⟩ := hp p (by simp)
      exact ⟨p,by simp,(vertices_spec p z).mp hi.1,(edgeMask_spec _ (wrap_good nd hl).2 _ hd).mp h'⟩
def failMask (j g r : ℕ) (s : Counts) :=
  let long := r == j-1
  let weakFail := if long then s.pairs.2 else 0
  let strongFail := if long then s.pairs.1 else s.pairs.2
  let miss := if low j g == 0 then 0 else square (g ^^^ s.thru)
  weakFail ||| (square (strong j g) &&& (strongFail ||| miss))
theorem bit_g {e : Sym2 (Fin j)} (he : e ∈ (graph j g).edgeSet) :
    g.testBit (edgePos e) = true := by
  induction e using Sym2.inductionOn with
  | _ a b => exact (adj_eq.mp he).2
theorem fail_sound (hn : j ≤ 9) {P : Words (Fin j)} (hp : Good j P)
    {e f} (he : PairOK (graph j g) e f)
    (h : (failMask j g P.length (stats (low j g) P)).testBit (36*edgePos e + edgePos f) = false) :
    FastPass (graph j g) P e f := by
  have ne := (graph j g).not_isDiag_of_mem_edgeSet he.1
  have nf := (graph j g).not_isDiag_of_mem_edgeSet he.2.1
  have sq := fun x => sq_spec x (pos36 hn ne) (pos36 hn nf)
  obtain ⟨o,t⟩ := stats_pairs (lo:=low j g) hn hp ne nf
  unfold failMask at h
  simp only [Nat.testBit_or,Bool.or_eq_false_iff] at h
  unfold FastPass
  rw [Fintype.card_fin]
  constructor
  · intro hl
    have h' := h.1
    rw [if_pos (beq_iff_eq.mpr hl)] at h'
    exact lt_of_not_ge fun h2 => by rw [t.mpr h2] at h'; contradiction
  intro z hz
  have h' := h.2
  rw [Nat.testBit_and,sq,strong_spec hn hz he.1 hz.1,strong_spec hn hz he.2.1 hz.2.1,
    Bool.true_and,Bool.true_and,Nat.testBit_or,Bool.or_eq_false_iff] at h'
  constructor
  · by_cases hl : P.length = j - 1
    · rw [if_pos hl]
      have hf := h'.1
      rw [if_pos (beq_iff_eq.mpr hl)] at hf
      exact Nat.eq_zero_of_not_pos fun h1 => by rw [o.mpr h1] at hf; contradiction
    · rw [if_neg hl]
      have hf := h'.1
      rw [if_neg (by simpa using hl : ¬(P.length == j-1) = true)] at hf
      exact lt_of_not_ge fun h2 => by rw [t.mpr h2] at hf; contradiction
  intro hz4
  have lne : low j g ≠ 0 := by
    have b := (low_spec hn z).mpr hz4
    intro hzero; simp [hzero] at b
  have hm := h'.2
  rw [if_neg (by simpa using lne : ¬(low j g == 0) = true),sq,
    Nat.testBit_xor,Nat.testBit_xor,bit_g he.1,bit_g he.2.1] at hm
  by_cases ha : (stats (low j g) P).thru.testBit (edgePos e) = true
  · obtain ⟨p,hp',hz',hu⟩ := stats_thru hn hp hz ne ha
    exact ⟨p,hp',hz',.inl hu⟩
  have hb : (stats (low j g) P).thru.testBit (edgePos f) = true := by
    simpa [Bool.eq_false_iff.mpr ha] using hm
  obtain ⟨p,hp',hz',hu⟩ := stats_thru hn hp hz nf hb
  exact ⟨p,hp',hz',.inr hu⟩
def word (j start : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option Entry
  | 0,_,a,v,e => some (e ||| edge a start,v)
  | n+1,c,a,v,e =>
    let b := c &&& 15
    if b < j ∧ v.testBit b = false then
      word j start n (c >>> 4) b (v ||| (1 <<< b)) (e ||| edge a b)
    else none
def foldEdges (a : ℕ) (l : List (Sym2 (Fin j))) :=
  l.foldl (fun s t => s ||| (1 <<< edgePos t)) a
theorem word_spec {start a : Fin j} {n c v e : ℕ} {r : Entry}
    (h : word j start.val n c a.val v e = some r) :
    ∃ p : List (Fin j), p.length = n ∧ p.Nodup ∧ (∀ x ∈ p, v.testBit x.val = false) ∧
      r.1 = foldEdges e (links (a :: p ++ [start])) ∧
      (∀ x : Fin j, r.2.testBit x.val = true ↔ v.testBit x.val = true ∨ x ∈ p) ∧
      (v < 2^j → r.2 < 2^j) := by
  induction n generalizing a c v e with
  | zero =>
    rw [word,Option.some.injEq] at h
    subst r
    exact ⟨[],rfl,by simp,by simp,rfl,by simp,id⟩
  | succ n ih =>
    rw [word] at h
    split at h
    · rename_i hb
      let b : Fin j := ⟨c &&& 15,hb.1⟩
      obtain ⟨p,len,nd,fresh,eq,mem,lt⟩ := ih (a:=b) h
      have fr (x) (hx : x ∈ p) : v.testBit x.val = false ∧ b ≠ x := by
        have hh := fresh x hx
        rw [Nat.testBit_or,bit_single,Bool.or_eq_false_iff,decide_eq_false_iff_not] at hh
        exact ⟨hh.1,fun e => hh.2 (congrArg Fin.val e)⟩
      refine ⟨b :: p,by simp [len],List.nodup_cons.mpr ⟨fun h' => (fr b h').2 rfl,nd⟩,
        List.forall_mem_cons.mpr ⟨hb.2,fun x hx => (fr x hx).1⟩,eq,?_,?_⟩
      · intro x
        rw [mem,Nat.testBit_or,bit_single]
        change (_ || decide (b.val = x.val)) = true ∨ x ∈ p ↔ _
        rw [Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,or_assoc,eq_comm (a:=b),List.mem_cons]
      · intro hv
        exact lt (Nat.or_lt_two_pow hv (by rw [Nat.shiftLeft_eq,one_mul]; exact Nat.pow_lt_pow_right (by decide) hb.1))
    · contradiction
def readWord (j c : ℕ) :=
  let n := c &&& 15
  let a := (c >>> 4) &&& 15
  if 3 ≤ n ∧ n ≤ j ∧ a < j then
    word j a (n-1) (c >>> 8) a (1 <<< a) 0
  else none
theorem readWord_spec {c : ℕ} {r : Entry} (h : readWord j c = some r) :
    ∃ p : List (Fin j), p.Nodup ∧ 3 ≤ p.length ∧ r = entry p := by
  unfold readWord at h
  dsimp only at h
  split at h
  · rename_i hn
    let a : Fin j := ⟨(c >>> 4) &&& 15,hn.2.2⟩
    obtain ⟨p,len,nd,fr,he,hv,lt⟩ := word_spec (a:=a) (start:=a) h
    refine ⟨a :: p,List.nodup_cons.mpr ⟨?_,nd⟩,by simp; omega,Prod.ext he ?_⟩
    · intro ha
      have := fr a ha
      rw [bit_single] at this
      exact absurd (decide_eq_true rfl) (by rw [this]; simp)
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < j
      · let x : Fin j := ⟨i,hi⟩
        change r.2.testBit x.val = (vertices (a :: p)).testBit x.val
        rw [Bool.eq_iff_iff,hv,vertices_spec,bit_single]
        change decide (a.val = x.val) = true ∨ x ∈ p ↔ _
        simp [Fin.val_inj,eq_comm]
      · have hlt := lt (by rw [Nat.shiftLeft_eq,one_mul]; exact Nat.pow_lt_pow_right (by decide) a.isLt)
        have le := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
        exact (Nat.testBit_lt_two_pow (hlt.trans_le le)).trans
          (Nat.testBit_lt_two_pow ((show (entry (a::p)).2 < 2^j from bits_lt _).trans_le le)).symm
  · contradiction
def readTable (j : ℕ) : ℕ → ℕ → Option (ℕ × Table)
  | 0,c => some (c,[])
  | n+1,c => match readWord j c with
    | none => none
    | some r => match readTable j n (c >>> (4*((c &&& 15)+1))) with
      | none => none
      | some (d,t) => some (d,r :: t)
theorem readTable_spec {n c d : ℕ} {t : Table} (h : readTable j n c = some (d,t)) :
    ∃ P : Words (Fin j), Good j P ∧ P.length = n ∧ t = P.map entry := by
  induction n generalizing c t with
  | zero =>
    simp [readTable] at h
    exact ⟨[],by simp [Good],rfl,h.2⟩
  | succ n ih =>
    rw [readTable] at h
    split at h
    · contradiction
    · rename_i r hr
      split at h
      · contradiction
      · rename_i d' t' ht
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨p,nd,hl,rfl⟩ := readWord_spec hr
        obtain ⟨P,hP,hL,rfl⟩ := ih ht
        exact ⟨p :: P,List.forall_mem_cons.mpr ⟨⟨nd,hl⟩,hP⟩,by simp [hL],rfl⟩
def checkTable (j g : ℕ) (t : Table) : Option ℕ :=
  let s := countTable (low j g) t
  if s.ok && s.edges.1 == g && s.edges.2 == g && (t.length == j-1 || t.length == j-2) then
    some (failMask j g t.length s)
  else none
def TablesOK (g : ℕ) (L : List (Words (Fin j))) :=
  ∀ P ∈ L, MaskCover (graph j g) P ∧ (P.length = j-2 ∨ P.length = j-1)
theorem checkTable_spec (hg : g < 2^tri j) (hn : j ≤ 9) {P : Words (Fin j)}
    (hp : Good j P) {b : ℕ} (hb : checkTable j g (P.map entry) = some b) :
    (MaskCover (graph j g) P ∧ (P.length = j-2 ∨ P.length = j-1)) ∧
    ∀ e f, PairOK (graph j g) e f → ¬FastPass (graph j g) P e f →
      b.testBit (36*edgePos e + edgePos f) = true := by
  unfold checkTable at hb
  dsimp only at hb
  split at hb
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,List.length_map,Bool.or_eq_true] at h
    have hc := stats_clean hp h.1.1.1
    refine ⟨⟨⟨hc.1,hc.2,?_⟩,h.2.symm⟩,?_⟩
    · rw [← stats_edges (low j g),gmask_eq hg]
      exact Prod.ext h.1.1.2 h.1.2
    · intro e f he hf
      simp only [Option.some.injEq,List.length_map] at hb
      subst b
      exact Bool.eq_true_of_not_eq_false fun h' => hf (fail_sound hn hp he h')
  · contradiction
def covers (j g : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × List Table)
  | 0,c,b => if b == 0 then some (c,[]) else none
  | n+1,c,b => match readTable j (c &&& 15) (c >>> 4) with
    | none => none
    | some (d,t) => match checkTable j g t with
      | none => none
      | some u => match covers j g n d (b &&& u) with
        | none => none
        | some (a,ts) => some (a,t :: ts)
theorem covers_spec (hg : g < 2^tri j) (hn : j ≤ 9) {n c b a : ℕ} {ts}
    (h : covers j g n c b = some (a,ts)) :
    ∃ L : List (Words (Fin j)), TablesOK g L ∧ ts = L.map (List.map entry) ∧
    ∀ e f, PairOK (graph j g) e f → b.testBit (36*edgePos e + edgePos f) = true →
      ∃ P ∈ L, FastPass (graph j g) P e f := by
  induction n generalizing c b ts with
  | zero =>
    simp [covers] at h
    exact ⟨[],by simp [TablesOK],by simp [h],by simp [h]⟩
  | succ n ih =>
    rw [covers] at h
    split at h
    · contradiction
    · rename_i d t ht
      split at h
      · contradiction
      · rename_i u hu
        split at h
        · contradiction
        · rename_i a' t' he
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨P,hP,_,rfl⟩ := readTable_spec ht
          obtain ⟨hp,hs⟩ := checkTable_spec hg hn hP hu
          obtain ⟨L,hL,rfl,ih'⟩ := ih he
          refine ⟨P :: L,List.forall_mem_cons.mpr ⟨hp,hL⟩,rfl,?_⟩
          intro e f he' hb
          by_cases pass : FastPass (graph j g) P e f
          · exact ⟨P,by simp,pass⟩
          obtain ⟨Q,hQ,hq⟩ := ih' e f he' (by simp [hb,hs e f he' pass])
          exact ⟨Q,by simp [hQ],hq⟩
def tables (j g c : ℕ) := covers j g (c &&& 15) (c >>> 4) (square g &&& apartTable)
theorem tables_spec (hg : g < 2^tri j) (hn : j ≤ 9) {c a : ℕ} {ts}
    (h : tables j g c = some (a,ts)) :
    ∃ L : List (Words (Fin j)), TablesOK g L ∧ ts = L.map (List.map entry) ∧
    ∀ e ∈ (graph j g).edgeSet, Pending (graph j g) L e = ∅ := by
  obtain ⟨L,hL,rfl,hs⟩ := covers_spec hg hn h
  refine ⟨L,hL,rfl,?_⟩
  intro e he
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨hf,ha,none⟩ := Finset.mem_filter.mp hf
  have fp := mem_edgeFinset.mp hf
  have hp : PairOK (graph j g) e f := ⟨he,fp,ha⟩
  have eq := sq_spec g (pos36 hn ((graph j g).not_isDiag_of_mem_edgeSet he))
    (pos36 hn ((graph j g).not_isDiag_of_mem_edgeSet fp))
  obtain ⟨P,m,hP⟩ := hs e f hp (by simp [eq,apart_spec hn hp,bit_g he,bit_g fp])
  exact none P m hP
def digit (i : ℕ) :=
  let w := 1 <<< (1 <<< i)
  (2^512 - 1) / (w + 1) * w
def sizes (d : ℕ) := (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000688080008000000080000000000000008000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000001668688068808000688080008000000068808000800000008000000000000000688080008000000080000000000000008000000000000000000000000000000001161668166868801668688068808000166868806880800068808000800000001668688068808000688080008000000068808000800000008000000000000000000101160116166801161668166868800116166816686880166868806880800001161668166868801668688068808000166868806880800068808000800000000000000100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000000000000000010000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880000000000000000000000000000000010000000000000001000000010001011600000000000000010000000100010116000000010001011600010116011616680000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000010001011600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 >>> (512*d)) &&& (2^512 - 1 : ℕ)
theorem digit_ok : allN 9 (fun i => allN 512 (fun s =>
    (digit i).testBit s == s.testBit i)) = true := by decide +kernel
theorem sizes_ok : allN 512 (fun s => (sizes (pop s)).testBit s) = true := by decide +kernel
theorem digit_eq {i s : ℕ} (hi : i < 9) (hs : s < 512) :
    (digit i).testBit s = s.testBit i := eq_of_beq (allN_iff.mp (allN_iff.mp digit_ok _ hi) _ hs)
def possible (j g d : ℕ) : ℕ → ℕ
  | 0 => sizes d &&& ((1 <<< (1 <<< j))-1)
  | i+1 =>
    let k := deg j g i
    if d ≤ k then possible j g d i else
    if d == k+1 then possible j g d i &&& digit i else 0
theorem lt512 {s : ℕ} (hn : j ≤ 9) (hs : s < 2^j) : s < 512 :=
  hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
theorem possible_spec {s d : ℕ} (hn : j ≤ 9) (hs : s < 2^j) (hc : (vs j s).card = d)
    (hm : ∀ i, d ≤ (graph j g).degree i + 1) (hf : ∀ i, (graph j g).degree i < d → i ∈ vs j s) :
    (possible j g d j).testBit s = true := by
  suffices ∀ a ≤ j, (possible j g d a).testBit s = true from this j le_rfl
  intro a ha
  induction a with
  | zero =>
    rw [possible,Nat.shiftLeft_eq,one_mul,Nat.shiftLeft_eq,one_mul,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,decide_eq_true hs,Bool.and_true]
    rw [← hc,← pop_spec hn hs]
    exact allN_iff.mp sizes_ok _ (lt512 hn hs)
  | succ i ih =>
    let x : Fin j := ⟨i,ha⟩
    have hd : deg j g i = (graph j g).degree x := deg_eq hn g x
    have h := hm x
    rw [possible]
    split
    · exact ih (by omega)
    · rename_i nl
      rw [if_pos (beq_iff_eq.mpr (by omega : d = deg j g i + 1)),Nat.testBit_and,
        ih (by omega),Bool.true_and,digit_eq (by omega) (lt512 hn hs)]
      exact mem_vs.mp (hf x (by omega))
def doubles (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => addMask (doubles f n) (f n)
theorem doubles_one {f : ℕ → ℕ} {n i s : ℕ} (hi : i < n) (h : (f i).testBit s = true) :
    (doubles f n).1.testBit s = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [doubles,addMask,Nat.testBit_or,Bool.or_eq_true]
    exact if e : i = n then .inr (e ▸ h) else .inl (ih (by omega))
theorem doubles_two {f : ℕ → ℕ} {n i k s : ℕ} (hi : i < n) (hk : k < n) (ne : i ≠ k)
    (h : (f i).testBit s = true) (l : (f k).testBit s = true) :
    (doubles f n).2.testBit s = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [doubles,addMask,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    by_cases e : i = n
    · exact .inr ⟨doubles_one (by omega) l,e ▸ h⟩
    by_cases a : k = n
    · exact .inr ⟨doubles_one (by omega) h,a ▸ l⟩
    exact .inl (ih (by omega) (by omega))
def universal (j g i : ℕ) :=
  let bad := unionN j fun k => if i == k || adj g i k then 0 else digit k
  digit i ^^^ (digit i &&& bad)
theorem universal_spec (hn : j ≤ 9) {s : ℕ} (hs : s < 2^j) (a : Fin j)
    (ha : a ∈ vs j s) (h : ∀ b ∈ vs j s, a ≠ b → (graph j g).Adj a b) :
    (universal j g a.val).testBit s = true := by
  have neg : (unionN j fun k => if a.val == k || adj g a.val k then 0 else digit k).testBit s = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,unionN_spec]
    rintro ⟨k,hk,hb⟩
    split at hb
    · simp at hb
    · rename_i no
      rw [digit_eq (by omega) (lt512 hn hs)] at hb
      let b : Fin j := ⟨k,hk⟩
      apply no
      rw [Bool.or_eq_true]
      by_cases he : a = b
      · exact .inl (beq_iff_eq.mpr (congrArg Fin.val he))
      · exact .inr (h b (mem_vs.mpr hb) he)
  simp only [universal,Nat.testBit_xor,Nat.testBit_and,neg,digit_eq (by omega : a.val < 9)
    (lt512 hn hs),mem_vs.mp ha]; rfl
def triples (j g : ℕ) := unionN j fun a =>
  digit a &&& (unionN a fun b => if adj g a b then 0 else
    digit b &&& (unionN b fun c => if adj g a c || adj g b c then 0 else digit c))
theorem sorted3 {T : Finset (Fin j)} (h : T.card = 3) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, c < b ∧ b < a := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp h
  have hx : x ∈ T := by simp [eq]
  have hy : y ∈ T := by simp [eq]
  have hz : z ∈ T := by simp [eq]
  rcases lt_or_gt_of_ne xy with h1|h1 <;> rcases lt_or_gt_of_ne xz with h2|h2 <;>
    rcases lt_or_gt_of_ne yz with h3|h3
  all_goals first
    | omega
    | exact ⟨x,hx,y,hy,z,hz,by omega,by omega⟩
    | exact ⟨x,hx,z,hz,y,hy,by omega,by omega⟩
    | exact ⟨y,hy,x,hx,z,hz,by omega,by omega⟩
    | exact ⟨y,hy,z,hz,x,hx,by omega,by omega⟩
    | exact ⟨z,hz,x,hx,y,hy,by omega,by omega⟩
    | exact ⟨z,hz,y,hy,x,hx,by omega,by omega⟩
theorem triples_spec (hn : j ≤ 9) {s : ℕ} (hs : s < 2^j) {T : Finset (Fin j)}
    (h : T.card = 3) (ht : T ⊆ vs j s) (hi : Independent (graph j g) T) :
    (triples j g).testBit s = true := by
  have m (a) (ha : a ∈ T) : (digit a.val).testBit s = true := by
    rw [digit_eq (by omega) (lt512 hn hs)]; exact mem_vs.mp (ht ha)
  obtain ⟨a,ha,b,hb,c,hc,cb,ba⟩ := sorted3 h
  rw [triples,unionN_spec]
  refine ⟨a.val,a.isLt,?_⟩
  rw [Nat.testBit_and,Bool.and_eq_true,unionN_spec]
  refine ⟨m a ha,b.val,ba,?_⟩
  rw [if_neg (show ¬adj g a.val b.val = true from hi a ha b hb),Nat.testBit_and,Bool.and_eq_true,
    unionN_spec]
  refine ⟨m b hb,c.val,cb,?_⟩
  rw [if_neg (by rw [Bool.or_eq_true]; exact not_or.mpr ⟨hi a ha c hc,hi b hb c hc⟩)]
  exact m c hc
def isoSet (j g i : ℕ) := bits j (fun k => !adj g i k)
theorem isoSet_eq {a : Fin j} :
    vs j (isoSet j g a.val) = Finset.univ \ (graph j g).neighborFinset a := by
  ext x
  simp only [mem_vs,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_neighborFinset]
  change (bits j _).testBit x.val = true ↔ ¬adj g a.val x.val = true
  simp [bits_spec,x.isLt]
def allClique (j g i s : ℕ) := allN j fun x =>
  if x == i || !s.testBit x then true else
  allN j fun y => y == i || !s.testBit y || x == y || adj g x y
def isolates (j g : ℕ) := unionN j fun i =>
  if deg j g i == 4 then
    let s := isoSet j g i
    if allClique j g i s then 1 <<< s else 0
  else 0
theorem vs_inj {s t : ℕ} (hs : s < 2^j) (ht : t < 2^j) (eq : vs j s = vs j t) : s = t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < j
  · rw [Bool.eq_iff_iff]
    exact (mem_vs (a:=⟨i,hi⟩)).symm.trans (by rw [eq,mem_vs])
  · have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hs.trans_le hl),Nat.testBit_lt_two_pow (ht.trans_le hl)]
theorem isolates_spec (hn : j ≤ 9) {s : ℕ} (hs : s < 2^j) {a : Fin j}
    (hd : (graph j g).degree a = 4)
    (he : vs j s = Finset.univ \ (graph j g).neighborFinset a)
    (hc : ∀ x ∈ (vs j s).erase a, ∀ y ∈ (vs j s).erase a, x ≠ y → (graph j g).Adj x y) :
    (isolates j g).testBit s = true := by
  have eq : isoSet j g a.val = s := vs_inj (bits_lt _) hs (isoSet_eq.trans he.symm)
  have ha : allClique j g a.val s = true := by
    rw [allClique,allN_iff]
    intro i hi
    split
    · rfl
    · rename_i h
      have ax : (⟨i,hi⟩ : Fin j) ∈ (vs j s).erase a := by
        simp [Finset.mem_erase,← Fin.val_inj] at *
        exact h
      rw [allN_iff]
      intro k hk
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true']
      by_cases ha : k = a.val
      · exact .inl (.inl (.inl ha))
      by_cases hv : s.testBit k = false
      · exact .inl (.inl (.inr hv))
      by_cases e : i = k
      · exact .inl (.inr e)
      exact .inr (hc _ ax ⟨k,hk⟩ (Finset.mem_erase.mpr
        ⟨fun l => ha (congrArg Fin.val l),mem_vs.mpr (Bool.eq_true_of_not_eq_false hv)⟩)
        (fun l => e (congrArg Fin.val l)))
  rw [isolates,unionN_spec]
  refine ⟨a.val,a.isLt,?_⟩
  simp only [deg_eq hn g a,hd,beq_self_eq_true,if_true,eq,ha,bit_single,decide_true]
def special5 (j g : ℕ) :=
  isolates j g ||| ((doubles (universal j g) j).2 &&& triples j g)
def required (j g : ℕ) := unionN (j+1) fun d =>
  if d < 5 then 0 else
  let pool := possible j g d j
  if d == 5 then if pool == 0 then 0 else pool &&& special5 j g else pool
theorem required_spec (hn : j ≤ 9) (hm : ∀ x, 4 ≤ (graph j g).degree x)
    {s : ℕ} (hs : s < 2^j) (hf : ListedFan (graph j g) (vs j s)) :
    (required j g).testBit s = true := by
  have hc : (vs j s).card < j+1 := by
    simpa using Nat.lt_succ_of_le (Finset.card_le_univ (vs j s))
  rw [required,unionN_spec]
  refine ⟨_,hc,?_⟩
  obtain ⟨out,case⟩ := hf
  have force (i) (hi : (graph j g).degree i < (vs j s).card) : i ∈ vs j s :=
    Classical.byContradiction fun h => (out i h).not_gt hi
  rcases case with ⟨h6,hd⟩ | ⟨h5,hsp⟩
  · rw [if_neg (by omega)]
    dsimp only
    rw [if_neg (by simp;omega)]
    exact possible_spec hn hs rfl (by intro i; have := hd i; omega) force
  · have hp := possible_spec hn hs rfl (g:=g) (by intro i; have := hm i; omega) force
    rw [if_neg (by omega)]
    dsimp only
    rw [if_pos (beq_iff_eq.mpr h5),if_neg (by intro h; rw [eq_of_beq h] at hp; simp at hp),
      Nat.testBit_and,hp,Bool.true_and,special5,Nat.testBit_or,Bool.or_eq_true]
    rcases hsp with ⟨a,_,hd,he,hc'⟩ | ⟨T,ht,ind,a,b,hab,he,adj'⟩
    · exact .inl (isolates_spec hn hs hd he hc')
    · right
      rw [Nat.testBit_and,Bool.and_eq_true]
      have sub : T ⊆ vs j s := by intro x hx; simp [he,hx]
      refine ⟨doubles_two a.isLt b.isLt (fun h => hab.ne (Fin.ext h)) ?_ ?_,
        triples_spec hn hs ht sub ind⟩
      · apply universal_spec hn hs a (by simp [he])
        intro x hx h
        simp only [he,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|hx
        · contradiction
        · exact hab
        · exact (adj' x hx).1
      · apply universal_spec hn hs b (by simp [he])
        intro x hx h
        simp only [he,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|hx
        · exact hab.symm
        · contradiction
        · exact (adj' x hx).2
end DWork
namespace DWork
variable {j : ℕ} {P : Words (Fin j)} {S : Finset (Fin j)}
def gap (S : Finset (Fin j)) (p : List (Fin j)) (i k : ℕ) :=
  ∀ t : Fin p.length, i < t.val → t.val ≤ k → p.get t ∉ S
theorem gap_succ (a : Fin j) (p : List (Fin j)) (i k : ℕ) :
    gap S (a :: p) (i+1) (k+1) ↔ gap S p i k := by
  constructor
  · intro h t ht hu
    exact h t.succ (by simp [ht]) (by simp [hu])
  · intro h t
    cases t using Fin.cases with
    | zero => simp
    | succ t => simpa using h t
theorem gap_zero (a b : Fin j) (p : List (Fin j)) (k : ℕ) :
    gap S (a :: b :: p) 0 (k+1) ↔ b ∉ S ∧ gap S (b :: p) 0 k := by
  constructor
  · intro h
    refine ⟨h (⟨1,by simp⟩) (by simp) (by simp),?_⟩
    exact (gap_succ a _ 0 k).mp (fun t ht hu => h t (by omega) hu)
  · rintro ⟨hb,h⟩ t ht hu
    by_cases h' : 1 < t.val
    · exact (gap_succ a _ 0 k).mpr h t h' hu
    have e : t = ⟨1,by simp⟩ := Fin.ext (by simp; omega)
    subst t; exact hb
def Colors (P : Words (Fin j)) (S : Finset (Fin j)) (p : List (Fin j))
    (f : Fin (links p).length → Fin P.length) :=
  (∀ i, (cycleMask (P.get (f i))).testBit (edgePos ((links p).get i)) = true) ∧
    ∀ i k, i.val < k.val → (f i = f k ↔ gap S p i.val k.val)
def firstColor {n : ℕ} (f : Fin n → Fin P.length) (i : ℕ) :=
  ∀ t, t.val = 0 → (f t).val = i
theorem colors_cons {a b : Fin j} {p : List (Fin j)} {c : Fin P.length}
    {f : Fin (links (b :: p)).length → Fin P.length}
    (h : Colors P S (b :: p) f) (use : (cycleMask (P.get c)).testBit (pos a.val b.val) = true)
    (new : b ∈ S → ∀ k, c ≠ f k) (same : b ∉ S → firstColor f c.val) :
    Colors P S (a :: b :: p) (Fin.cons c f) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact use
    | succ i => exact h.1 i
  intro i k lt
  cases k using Fin.cases with
  | zero => simp at lt
  | succ k =>
    cases i using Fin.cases with
    | succ i =>
      change f i = f k ↔ gap S (a :: b :: p) (i.val+1) (k.val+1)
      rw [gap_succ]; exact h.2 i k (by simpa using lt)
    | zero =>
      change c = f k ↔ gap S (a :: b :: p) 0 (k.val+1)
      rw [gap_zero]
      by_cases hb : b ∈ S
      · simp [hb]; exact new hb k
      rw [and_iff_right hb]
      let z : Fin (links (b :: p)).length := ⟨0,Nat.zero_lt_of_lt k.isLt⟩
      have e : c = f z := Fin.ext (same hb z rfl).symm
      rw [e]
      rcases Nat.eq_zero_or_pos k.val with h0 | hp
      · have he : k = z := Fin.ext h0
        exact iff_of_true (congrArg f he.symm) (fun t ht hk => by omega)
      · exact h.2 z k hp
def segment (T : Table) (j s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,a,v,_,_ => s.testBit a && (v &&& s == s)
  | n+1,c,a,v,u,prev =>
    let k := c &&& 15
    let b := (c >>> 4) &&& 15
    let mark := s.testBit b
    (prev == 16 || prev == k) && !u.testBit k && decide (b < j) && !v.testBit b &&
      ((T[k]?.getD (0,0)).1.testBit (pos a b)) &&
      segment T j s n (c >>> 8) b (v ||| (1 <<< b))
        (if mark then u ||| (1 <<< k) else u) (if mark then 16 else k)
theorem label_mem {k i : ℕ} (h : ((P.map entry)[k]?.getD (0,0)).1.testBit i = true) :
    ∃ r : Fin P.length, r.val = k ∧ (cycleMask (P.get r)).testBit i = true := by
  by_cases hk : k < P.length
  · refine ⟨⟨k,hk⟩,rfl,?_⟩
    simpa [List.getElem?_eq_getElem hk,entry] using h
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hk)] at h
def SegOK (P : Words (Fin j)) (s : ℕ) (a : Fin j) (v u prev : ℕ) :=
  ∃ p : List (Fin j), ∃ f : Fin (links (a::p)).length → Fin P.length,
    p.Nodup ∧ (∀ x ∈ p, v.testBit x.val = false) ∧
    (∀ x ∈ vs j s, v.testBit x.val = true ∨ x ∈ p) ∧
    (∃ b ∈ vs j s, (a::p).getLast? = some b) ∧
    Colors P (vs j s) (a::p) f ∧ (∀ i, u.testBit (f i).val = false) ∧
    (prev ≠ 16 → firstColor f prev)
theorem segment_spec {n c s v u prev : ℕ} {a : Fin j}
    (h : segment (P.map entry) j s n c a.val v u prev = true) :
    SegOK P s a v u prev := by
  induction n generalizing c a v u prev with
  | zero =>
    simp only [segment,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨[],Fin.elim0,by simp,by simp,?_,⟨a,mem_vs.mpr h.1,rfl⟩,
      ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
    intro x hx
    have he := congrArg (fun t : ℕ => t.testBit x.val) h.2
    simp [mem_vs.mp hx] at he
    exact .inl he
  | succ n ih =>
    simp only [segment,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hprev,hk⟩,lt⟩,fresh⟩,use⟩,hr⟩ := h
    let b : Fin j := ⟨(c >>> 4) &&& 15,lt⟩
    obtain ⟨r,er,hu⟩ := label_mem use
    obtain ⟨p,f,nd,fr,cov,last,good,unused,first⟩ := ih (a:=b) hr
    have clean (x) (hx : x ∈ p) : v.testBit x.val = false ∧ b ≠ x := by
      have hh := fr x hx
      rw [Nat.testBit_or,bit_single,Bool.or_eq_false_iff,decide_eq_false_iff_not] at hh
      exact ⟨hh.1,fun e => hh.2 (congrArg Fin.val e)⟩
    have new (hb : b ∈ vs j s) (i) : r ≠ f i := by
      have hi := unused i
      rw [if_pos (mem_vs.mp hb),Nat.testBit_or,bit_single,Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hi
      exact fun he => hi.2 (er.symm.trans (congrArg Fin.val he))
    have same (hb : b ∉ vs j s) : firstColor f r.val := by
      rw [if_neg (mt mem_vs.mpr hb)] at first
      rw [er]
      exact first (by have := Nat.and_lt_two_pow c (show 15 < 2^4 by decide); omega)
    refine ⟨b :: p,Fin.cons r f,List.nodup_cons.mpr ⟨fun h' => (clean b h').2 rfl,nd⟩,
      List.forall_mem_cons.mpr ⟨fresh,fun x hx => (clean x hx).1⟩,?_,?_,
      colors_cons good hu new same,?_,?_⟩
    · intro x hx
      rcases cov x hx with h | h
      · rw [Nat.testBit_or,bit_single,Bool.or_eq_true,decide_eq_true_eq] at h
        exact h.imp_right fun e => List.mem_cons.mpr (.inl (Fin.ext e.symm))
      · exact .inr (List.mem_cons_of_mem _ h)
    · simpa using last
    · intro i
      cases i using Fin.cases with
      | zero => change u.testBit r.val = false; simpa [er] using hk
      | succ i =>
        have hi := unused i
        change u.testBit (f i).val = false
        split_ifs at hi
        · exact (Bool.or_eq_false_iff.mp ((Nat.testBit_or _ _ _).symm.trans hi)).1
        · exact hi
    · intro ne t ht
      cases t using Fin.cases with
      | zero => change r.val = prev; simp [er,hprev.resolve_left ne]
      | succ t => simp at ht
end DWork
namespace DWork
variable {j g : ℕ}
def checkPath (j s a n c : ℕ) (t : Table) :=
  decide (a < j) && s.testBit a && segment t j s n c a (1 <<< a) 0 16
theorem checkPath_spec {P : Words (Fin j)} {s a n c : ℕ}
    (h : checkPath j s a n c (P.map entry) = true) :
    ∃ p col, LabelsOK P (vs j s) p col := by
  simp only [checkPath,Bool.and_eq_true,decide_eq_true_eq] at h
  let x : Fin j := ⟨a,h.1.1⟩
  obtain ⟨p,f,nd,fresh,cov,last,⟨use,diff⟩,_⟩ := segment_spec (a:=x) h.2
  refine ⟨x :: p,f,List.nodup_cons.mpr ⟨?_,nd⟩,?_,⟨x,mem_vs.mpr h.1.2,rfl⟩,last,use,diff⟩
  · intro hx
    have := fresh x hx
    rw [bit_single] at this
    simp [x] at this
  · intro y hy
    rw [List.mem_toFinset,List.mem_cons]
    rcases cov y hy with he|he
    · rw [bit_single,decide_eq_true_eq] at he
      exact .inl (Fin.ext he.symm)
    · exact .inr he
def paths (j : ℕ) (ts : List Table) : ℕ → ℕ → ℕ → Option ℕ
  | 0,c,req => if req == 0 then some c else none
  | n+1,c,req =>
    let s := c &&& 511
    let t := (c >>> 9) &&& 15
    let k := (c >>> 13) &&& 15
    let a := (c >>> 17) &&& 15
    match ts[t]? with
    | none => none
    | some r =>
      if checkPath j s a k (c >>> 21) r then
        paths j ts n (c >>> (21+8*k)) (req ^^^ (1 <<< s))
      else none
theorem paths_spec {L : List (Words (Fin j))} {n c d req s : ℕ}
    (h : paths j (L.map (List.map entry)) n c req = some d) (hs : req.testBit s = true) :
    ∃ P ∈ L, ∃ p col, LabelsOK P (vs j s) p col := by
  induction n generalizing c req with
  | zero => simp [paths] at h; simp [h.1] at hs
  | succ n ih =>
    rw [paths] at h
    split at h
    · contradiction
    · rename_i r hr
      split at h
      · rename_i hp
        by_cases he : (c &&& 511) = s
        · subst s
          obtain ⟨P,hm,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hr)
          exact ⟨P,hm,checkPath_spec hp⟩
        · apply ih h
          rw [Nat.testBit_xor,bit_single,decide_eq_false he,hs]; rfl
      · contradiction
def verify (j g c : ℕ) :=
  if allN j (fun i => decide (4 ≤ deg j g i)) then
    match tables j g c with
    | none => none
    | some (d,ts) => paths j ts (d &&& 255) (d >>> 8) (required j g)
  else some c
theorem verify_spec (hg : g < 2^tri j) (hn : j ≤ 9) {c d : ℕ}
    (h : verify j g c = some d) (hm : ∀ a, 4 ≤ (graph j g).degree a) :
    GraphCert (graph j g) := by
  have ht : allN j (fun i => decide (4 ≤ deg j g i)) = true := by
    apply allN_iff.mpr
    exact fun i hi => decide_eq_true ((deg_eq hn g ⟨i,hi⟩).symm ▸ hm ⟨i,hi⟩)
  rw [verify,if_pos ht] at h
  split at h
  · contradiction
  · rename_i d' ts he
    obtain ⟨L,hL,rfl,done⟩ := tables_spec hg hn he
    refine ⟨L,hL,done,?_⟩
    intro S hS
    obtain ⟨s,hs,rfl⟩ := has_code S
    exact paths_spec h (required_spec hn hm hs hS)
def slot (j q i : ℕ) := (q >>> (i * tri j)) % (2^tri j)
def reps (j q n : ℕ) : Reps j := (List.range n).map fun i => graph j (slot j q i)
theorem slot_lt {q i : ℕ} : slot j q i < 2^tri j :=
  Nat.mod_lt _ (Nat.two_pow_pos _)
def Span (p : ℕ → Prop) (a b : ℕ) := ∀ i, a ≤ i → i < b → p i
theorem join {p : ℕ → Prop} {a b c : ℕ} (l : Span p a b) (r : Span p b c) :
    Span p a c := fun i hi hk => if h : i < b then l i hi h else r i (le_of_not_gt h) hk
def Certified (j q i : ℕ) :=
  let H := graph j (slot j q i)
  (∀ a, 4 ≤ H.degree a) → GraphCert H
def batch (j q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,c => c == 1
  | n+1,i,c => match verify j (slot j q i) c with
    | none => false
    | some d => batch j q n (i+1) d
theorem batch_ok {q n i c : ℕ} (hn : j ≤ 9) (h : batch j q n i c = true) :
    Span (Certified j q) i (i+n) := by
  induction n generalizing i c with
  | zero => intro k hk hl; omega
  | succ n ih =>
    rw [batch] at h
    split at h
    · contradiction
    · rename_i d he
      intro k hk hl
      by_cases eq : k = i
      · subst k; exact verify_spec slot_lt hn he
      · exact ih h k (by omega) (by omega)
theorem all_cert {q n : ℕ} (h : Span (Certified j q) 0 n) :
    ∀ H ∈ reps j q n, (∀ a, 4 ≤ H.degree a) → GraphCert H := by
  intro H hH
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hH
  exact h i (Nat.zero_le _) (List.mem_range.mp hi)
end DWork
namespace DWork
variable {j g s : ℕ}
def child (j g s : ℕ) := g ||| (s <<< tri j)
theorem child_lo {i : ℕ} (hi : i < tri j) :
    (child j g s).testBit i = g.testBit i := by
  simp [child,Nat.not_le.mpr hi]
theorem child_hi (hg : g < 2^tri j) (i : ℕ) :
    (child j g s).testBit (tri j+i) = s.testBit i := by
  have hb := Nat.testBit_lt_two_pow (i:=tri j+i)
    (hg.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [child,hb]
theorem child_last (hg : g < 2^tri j) (i : Fin j) :
    (graph (j+1) (child j g s)).Adj (Fin.last j) i.castSucc ↔ i ∈ vs j s := by
  have hi : i.castSucc < Fin.last j := Fin.castSucc_lt_last i
  rw [adj_eq,and_iff_right hi.ne',Sym2.eq_swap,pos_ord hi,mem_vs]
  exact iff_of_eq (congrArg (· = true) (child_hi hg _))
theorem child_parent : parent (graph (j+1) (child j g s)) = graph j g := by
  ext a b
  change (graph _ _).Adj a.castSucc b.castSucc ↔ _
  rw [adj_eq,adj_eq]
  by_cases he : a = b
  · simp [he]
  have lt := pos_lt (e:=s(a,b)) (show a ≠ b from he)
  change (a.castSucc ≠ b.castSucc ∧ (child j g s).testBit (edgePos s(a,b)) = true) ↔ _
  rw [child_lo lt]
  simp
theorem child_nbr (hg : g < 2^tri j) :
    newNbr (graph (j+1) (child j g s)) = vs j s := by
  ext a
  simp only [newNbr,Finset.mem_filter,Finset.mem_univ,true_and,child_last hg]
theorem last_card (B : Graph (j+1)) : (newNbr B).card = B.degree (Fin.last j) := by
  have he : (newNbr B).map Fin.castSuccEmb = B.neighborFinset (Fin.last j) := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [Finset.mem_map,Fin.castSucc_ne_last]
    | cast i => simp [Finset.mem_map,newNbr]
  rw [← card_neighborFinset_eq_degree,← he,Finset.card_map]
theorem ext_child {B : Graph (j+1)} (hg : g < 2^tri j) (hp : parent B = graph j g)
    (hs : vs j s = newNbr B) : B = graph (j+1) (child j g s) := by
  have adj (i : Fin j) : B.Adj (Fin.last j) i.castSucc ↔
      (graph (j+1) (child j g s)).Adj (Fin.last j) i.castSucc := by
    rw [child_last hg,hs]
    simp [newNbr]
  ext a b
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => simp
    | cast i => exact adj i
  | cast a =>
    cases b using Fin.lastCases with
    | last => rw [adj_comm,adj,adj_comm]
    | cast b =>
      change (parent B).Adj a b ↔ (parent (graph (j+1) (child j g s))).Adj a b
      rw [hp,child_parent]
theorem ones_split (n m x : ℕ) : ones (n+m) x = ones n x + ones m (x >>> n) := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    have e : x >>> 1 >>> n = x >>> (n+1) := by
      apply Nat.eq_of_testBit_eq; intro i; simp [add_assoc,add_left_comm,add_comm]
    rw [Nat.succ_add,ones,ones,ih,e,add_assoc]
theorem size_mask (j g : ℕ) : graphSize (graph j g) = ones (tri j) g := by
  rw [graphSize,ones_spec]
  have valid (e) (he : e ∈ (graph j g).edgeFinset) := (graph j g).not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp he)
  refine Finset.card_bij (fun e he => (⟨edgePos e,pos_lt (valid e he)⟩ : Fin (tri j))) ?_ ?_ ?_
  · intro e he; exact mem_vs.mpr (bit_g (mem_edgeFinset.mp he))
  · intro a ha b hb eq; exact pos_inj (valid a ha) (valid b hb) (congrArg Fin.val eq)
  · intro i hi
    obtain ⟨a,b,lt,e⟩ := pos_exists i.isLt
    rw [pos_eq] at e
    have h : s(a,b) ∈ (graph j g).edgeFinset :=
      mem_edgeFinset.mpr (adj_eq.mpr ⟨lt.ne,by rw [e]; exact mem_vs.mp hi⟩)
    exact ⟨_,h,Fin.ext e⟩
theorem size_child (hg : g < 2^tri j) :
    graphSize (graph (j+1) (child j g s)) = ones (tri j) g + (vs j s).card := by
  rw [size_mask,tri_succ,ones_split,ones_spec,ones_spec,ones_spec]
  congr 2
  · ext i; rw [mem_vs,mem_vs,child_lo i.isLt]
  · ext i; rw [mem_vs,mem_vs,Nat.testBit_shiftRight,child_hi hg]
def pool (j g : ℕ) (part : ℕ → Bool) :=
  unionN (j+1) fun d => if decide (j+1-5 ≤ d) && part (ones (tri j) g + d)
    then possible j g d j else 0
theorem pool_spec {B : Graph (j+1)} {P : Reps j} {part : ℕ → Bool}
    (hn : j ≤ 9) (hg : g < 2^tri j) (hp : parent B = graph j g)
    (hc : Candidate P B) (ha : part (graphSize B) = true) :
    ∃ s < 2^j, B = graph (j+1) (child j g s) ∧ (pool j g part).testBit s = true := by
  obtain ⟨s,hs,eq⟩ := has_code (newNbr B)
  have eb := ext_child hg hp eq
  have hd : (vs j s).card = B.degree (Fin.last j) := by rw [eq,last_card]
  have dle : B.degree (Fin.last j) < j+1 := by
    rw [← hd]; simpa using Nat.lt_succ_of_le (Finset.card_le_univ (vs j s))
  refine ⟨s,hs,eb,?_⟩
  rw [pool,unionN_spec]
  refine ⟨_,dle,?_⟩
  obtain ⟨_,lo,lb,must⟩ := hc
  rw [hp] at lb must
  have part' : part (ones (tri j) g + B.degree (Fin.last j)) = true := by
    rw [← hd,← size_child hg,← eb]; exact ha
  rw [if_pos (by simp [part'];omega)]
  exact possible_spec hn hs hd lb (by rw [eq];exact must)
def twins (j g s a i : ℕ) :=
  decide (a < i) && decide (i < j) && s.testBit i && !s.testBit a &&
    allN j (fun b => b == a || b == i || (adj g a b == adj g i b))
theorem twins_spec (hg : g < 2^tri j) {i a : ℕ} (h : twins j g s a i = true) :
    TwinReject (graph (j+1) (child j g s)) := by
  simp only [twins,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨ha,hi⟩,yes⟩,no⟩,all⟩ := h
  rw [TwinReject,child_parent,child_nbr hg]
  refine ⟨⟨i,hi⟩,mem_vs.mpr yes,⟨a,ha.trans hi⟩,ha,?_,?_⟩
  · exact fun h => Bool.noConfusion (no.symm.trans (mem_vs.mp h))
  · intro b h1 h2
    have ok := allN_iff.mp all b.val b.isLt
    simp only [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with (e|e)|e
    · exact (h1 (Fin.ext e)).elim
    · exact (h2 (Fin.ext e)).elim
    · exact iff_of_eq (congrArg (· = true) e)
def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f n + sumN n f
theorem sumN_spec (f : ℕ → ℕ) : sumN j f = ∑ a : Fin j, f a.val := by
  induction j with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN,ih,Fin.univ_castSuccEmb,Finset.sum_cons,Finset.sum_map]
    rfl
def extDeg (j g s i : ℕ) :=
  if i == j then pop s else deg j g i + (s.testBit i).toNat
theorem deg_cast (B : Graph (j+1)) (i : Fin j) :
    B.degree i.castSucc = (parent B).degree i + if i ∈ newNbr B then 1 else 0 := by
  have he : B.neighborFinset i.castSucc =
      (Finset.univ.filter fun k : Fin (j+1) => B.Adj i.castSucc k) := by ext; simp
  rw [← card_neighborFinset_eq_degree,he,Fin.univ_castSuccEmb,Finset.filter_cons]
  have ef : (Finset.map Fin.castSuccEmb (Finset.univ : Finset (Fin j))).filter
      (fun k => B.Adj i.castSucc k) = ((parent B).neighborFinset i).map Fin.castSuccEmb := by
    rw [Finset.filter_map]
    congr 1
    ext k
    erw [Finset.mem_filter,mem_neighborFinset,and_iff_right (Finset.mem_univ _)]
    rfl
  rw [apply_ite Finset.card,Finset.card_cons,ef,Finset.card_map,card_neighborFinset_eq_degree]
  by_cases h : B.Adj i.castSucc (Fin.last j)
  · simp [h,newNbr,h.symm]
  · simp [h,newNbr,show ¬B.Adj (Fin.last j) i.castSucc from mt Adj.symm h]
theorem extDeg_spec (hn : j ≤ 9) (hg : g < 2^tri j) (hs : s < 2^j) (i : Fin (j+1)) :
    extDeg j g s i.val = (graph (j+1) (child j g s)).degree i := by
  cases i using Fin.lastCases with
  | last =>
    rw [← last_card,child_nbr hg]
    simp [extDeg,pop_spec hn hs]
  | cast i =>
    rw [deg_cast,child_parent,child_nbr hg]
    simp [extDeg,i.isLt.ne,deg_eq hn g i]
    cases (s.testBit i.val) <;> rfl
def extScore (j g s a : ℕ) := sumN (j+1) fun b =>
  if adj (child j g s) a b then 16^(extDeg j g s b) else 0
theorem extScore_spec (hn : j ≤ 9) (hg : g < 2^tri j) (hs : s < 2^j) (a : Fin (j+1)) :
    extScore j g s a.val = score (graph (j+1) (child j g s)) a := by
  let B := graph (j+1) (child j g s)
  have he : B.neighborFinset a = Finset.univ.filter (fun i => B.Adj a i) := by ext; simp
  change extScore _ _ _ _ = score B a
  rw [extScore,sumN_spec,score,he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [extDeg_spec hn hg hs i]
  by_cases h : B.Adj a i
  · rw [if_pos h, if_pos (show adj (child j g s) a.val i.val = true from h)]
  · rw [if_neg h, if_neg (show ¬adj (child j g s) a.val i.val = true from h)]
def scores (j g s i : ℕ) := decide (i < j) && extDeg j g s i == pop s &&
  decide (extScore j g s i < extScore j g s j)
theorem scores_spec (hn : j ≤ 9) (hg : g < 2^tri j) (hs : s < 2^j)
    {i : ℕ} (h : scores j g s i = true) :
    ScoreReject (graph (j+1) (child j g s)) := by
  simp only [scores,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let x : Fin j := ⟨i,h.1.1⟩
  refine ⟨x,?_,?_⟩
  · rw [← extDeg_spec hn hg hs,← last_card,child_nbr hg,← pop_spec hn hs]
    exact h.1.2
  · rw [← extScore_spec hn hg hs,← extScore_spec hn hg hs]
    exact h.2
def imageAt (p i : ℕ) := (p >>> (4*i)) &&& 15
def isoCheck (j x y p : ℕ) := allN j fun i =>
  let a := imageAt p i
  decide (a < j) && allN i (fun k =>
    let b := imageAt p k
    a != b && x.testBit (tri i+k) == y.testBit (pos a b))
theorem iso_spec {x y p : ℕ} (h : isoCheck j x y p = true) :
    Nonempty (graph j x ≃g graph j y) := by
  have bounds (i : Fin j) : imageAt p i.val < j := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (allN_iff.mp h i.val i.isLt)).1
  let f : Fin j → Fin j := fun i => ⟨imageAt p i.val,bounds i⟩
  have orderedPair (i k : Fin j) (lt : k < i) :
      f i ≠ f k ∧ ((graph j x).Adj i k ↔ (graph j y).Adj (f i) (f k)) := by
    have hi := allN_iff.mp h i.val i.isLt
    have hk := allN_iff.mp (Bool.and_eq_true_iff.mp hi).2 k.val lt
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hk
    have ne : f i ≠ f k := fun he => hk.1 (congrArg Fin.val he)
    refine ⟨ne,?_⟩
    rw [adj_eq,adj_eq,and_iff_right lt.ne',and_iff_right ne,Sym2.eq_swap (a:=i),pos_ord lt]
    exact iff_of_eq (congrArg (· = true) hk.2)
  have inj : Function.Injective f := by
    intro i k he
    rcases lt_trichotomy i k with l|l|l
    · exact ((orderedPair _ _ l).1 he.symm).elim
    · exact l
    · exact ((orderedPair _ _ l).1 he).elim
  refine ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩⟩
  intro i k
  change (graph j y).Adj (f i) (f k) ↔ (graph j x).Adj i k
  rcases lt_trichotomy i k with l|rfl|l
  · rw [adj_comm,adj_comm (graph j x) i k]
    exact (orderedPair _ _ l).2.symm
  · simp
  · exact (orderedPair _ _ l).2.symm
end DWork
namespace DWork
variable {j g q n s : ℕ}
def Covered (Q : Reps (j+1)) (B : Graph (j+1)) :=
  B ∈ Q ∨ TwinReject B ∨ ScoreReject B ∨ Represents Q B
abbrev Stream := ℕ × ℕ
def tag (j g q n s : ℕ) (r : Stream) : Option Stream :=
  let c := r.1
  let t := c &&& 3
  let i := (c >>> 2) &&& 7
  if t == 0 then
    if decide (r.2 < n) && slot (j+1) q r.2 == child j g s then some (c >>> 2,r.2+1) else none
  else if t == 1 then
    if scores j g s i then some (c >>> 5,r.2) else none
  else if t == 2 then
    if twins j g s ((c >>> 5) &&& 7) i then some (c >>> 8,r.2) else none
  else
    let k := (c >>> 2) &&& 4095
    if decide (k < r.2) && decide (k < n) &&
        isoCheck (j+1) (slot (j+1) q k) (child j g s) (c >>> 14) then
      some (c >>> (14+4*(j+1)),r.2)
    else none
theorem slot_mem {i : ℕ} (hi : i < n) : graph j (slot j q i) ∈ reps j q n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
theorem tag_ok (hn : j ≤ 9) (hg : g < 2^tri j) (hs : s < 2^j) {r r' : Stream}
    (ht : tag j g q n s r = some r') :
    Covered (reps (j+1) q n) (graph (j+1) (child j g s)) := by
  unfold tag at ht
  dsimp only at ht
  split_ifs at ht <;> try contradiction
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    left; rw [← h.2]; exact slot_mem h.1
  · exact .inr (.inr (.inl (scores_spec hn hg hs (by assumption))))
  · exact .inr (.inl (twins_spec hg (by assumption)))
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact .inr (.inr (.inr ⟨_,slot_mem h.1.2,iso_spec h.2⟩))
def firstSlot (m : ℕ) :=
  let b := m ^^^ (m &&& (m-1))
  (if b &&& digit 0 == 0 then 0 else 1) + (if b &&& digit 1 == 0 then 0 else 2) +
  (if b &&& digit 2 == 0 then 0 else 4) + (if b &&& digit 3 == 0 then 0 else 8) +
  (if b &&& digit 4 == 0 then 0 else 16) + (if b &&& digit 5 == 0 then 0 else 32) +
  (if b &&& digit 6 == 0 then 0 else 64) + (if b &&& digit 7 == 0 then 0 else 128)
def scan (j g q n : ℕ) : ℕ → ℕ → Stream → Option Stream
  | 0,m,r => if m == 0 then some r else none
  | fuel+1,m,r =>
    if m == 0 then some r else
    let s := firstSlot m % (2^j)
    match tag j g q n s r with
    | none => none
    | some r' => scan j g q n fuel (m ^^^ (1 <<< s)) r'
theorem scan_spec (hn : j ≤ 9) (hg : g < 2^tri j) {r r' : Stream} {fuel m : ℕ}
    (ht : scan j g q n fuel m r = some r') (h : m.testBit s = true) :
    Covered (reps (j+1) q n) (graph (j+1) (child j g s)) := by
  induction fuel generalizing r m with
  | zero => simp [scan,show m ≠ 0 from fun e => by simp [e] at h] at ht
  | succ fuel ih =>
    rw [scan,if_neg (by simpa using (show m ≠ 0 from fun e => by simp [e] at h))] at ht
    dsimp only at ht
    split at ht
    · contradiction
    · rename_i r'' he
      by_cases eq : firstSlot m % 2^j = s
      · subst s
        exact tag_ok hn hg (Nat.mod_lt _ (Nat.two_pow_pos _)) he
      · apply ih ht
        rw [Nat.testBit_xor,bit_single,decide_eq_false eq,h]; rfl
def degrees (j g q n : ℕ) (part : ℕ → Bool) : ℕ → Stream → Option Stream
  | 0,r => some r
  | d+1,r =>
    match degrees j g q n part d r with
    | none => none
    | some r' =>
      if decide (j+1-5 ≤ d) && part (ones (tri j) g + d) then
        scan j g q n 128 (possible j g d j) r'
      else some r'
theorem degrees_spec (hn : j ≤ 9) (hg : g < 2^tri j) {r r' : Stream} {part : ℕ → Bool}
    (ht : degrees j g q n part (j+1) r = some r') (h : (pool j g part).testBit s = true) :
    Covered (reps (j+1) q n) (graph (j+1) (child j g s)) := by
  rw [pool,unionN_spec] at h
  obtain ⟨d,hd,hs⟩ := h
  split at hs
  · rename_i hp
    suffices ∀ k t, d < k → degrees j g q n part k r = some t →
      Covered (reps (j+1) q n) (graph (j+1) (child j g s)) from this _ _ hd ht
    clear ht hd r'
    intro k r' hd ht
    induction k generalizing r' with
    | zero => omega
    | succ k ih =>
      rw [degrees] at ht
      split at ht
      · contradiction
      · rename_i t he
        by_cases eq : d = k
        · subst k
          rw [if_pos hp] at ht
          exact scan_spec hn hg ht hs
        · exact ih t (by omega) he
  · simp at hs
def ParentOK (j p q n : ℕ) (part : ℕ → Bool) (i : ℕ) := ∀ s,
    (pool j (slot j p i) part).testBit s = true →
    Covered (reps (j+1) q n) (graph (j+1) (child j (slot j p i) s))
def generate (j p q n : ℕ) (part : ℕ → Bool) (last : ℕ) : ℕ → ℕ → Stream → Bool
  | 0,_,r => r.1 == 1 && r.2 == last
  | k+1,i,r =>
    match degrees j (slot j p i) q n part (j+1) r with
    | none => false
    | some t => generate j p q n part last k (i+1) t
theorem generate_ok {p i k last : ℕ} {part : ℕ → Bool} {r : Stream} (hn : j ≤ 9)
    (h : generate j p q n part last k i r = true) :
    Span (ParentOK j p q n part) i (i+k) := by
  induction k generalizing i r with
  | zero => intro a ha he; omega
  | succ k ih =>
    rw [generate] at h
    split at h
    · contradiction
    · rename_i t ht
      intro a ha he
      by_cases eq : a = i
      · subst a; exact fun _ hs => degrees_spec hn slot_lt ht hs
      · exact ih h a (by omega) (by omega)
theorem closes {p m : ℕ} {part : ℕ → Bool} (hn : j ≤ 9)
    (h : Span (ParentOK j p q n part) 0 m) :
    ClosedLevel (reps j p m) (reps (j+1) q n) (fun x => part x = true) := by
  intro B hc ha
  obtain ⟨i,hi,hp⟩ := List.mem_map.mp hc.1
  obtain ⟨s,_,rfl,hb⟩ := pool_spec (part:=part) hn slot_lt hp.symm hc ha
  exact h i (by omega) (List.mem_range.mp hi) s hb
end DWork
namespace DWork
def allPart (_ : ℕ) := true
theorem closed_all {j p q m n : ℕ} (hn : j ≤ 9)
    (h : Span (ParentOK j p q n allPart) 0 m) :
    ClosedLevel (reps j p m) (reps (j+1) q n) (fun _ => True) :=
  fun B hc _ => closes hn h B hc rfl
theorem next_tower {j : ℕ} {P : Reps (j+1)} {Q : Reps (j+2)} (h : Tower (j+1) P)
    (hc : ClosedLevel P Q (fun _ => True)) : Tower (j+2) Q := by
  rw [Tower]
  exact ⟨P,h,hc⟩
theorem tower_one (p : ℕ) : Tower 1 (reps 1 p 1) := by
  rw [Tower]
  have eq : graph 1 (slot 1 p 0) = ⊥ := by
    ext a b
    rw [Subsingleton.elim b a]
    simp
  exact congrArg (fun g => [g]) eq
theorem make_level {j p q m n : ℕ} {part : ℕ → Bool} {cls : ℕ → Prop}
    (hn : j ≤ 9) (h : ∀ x, cls x → part x = true)
    (ht : Tower j (reps j p m)) (hc : Span (ParentOK j p q n part) 0 m)
    (hv : Span (Certified (j+1) q) 0 n) : LevelCert j cls := by
  refine ⟨_,_,ht,?_,all_cert hv⟩
  exact fun B hp hs => closes hn hc B hp (h _ hs)
def q1 : Nat := 0x0
def q2 : Nat := 0x2
def q3 : Nat := 0xec8
def q4 : Nat := 0x3f7cf1f34cb0e1040
def q5 : Nat := 0xffdff3fc7f0ff5fc7d5f37d1f17c1fa3e4f83c8f13c0f81c076cc730cf1344c1322c4b02e0300c2100400
def q6 : Nat := 0x3fffbfff3ffe3ffc3ffedffcbfeb7fceffe1ff4bfe37fd0ff85ffe1ff53fe67fd0ff89fec3fca7f8cff81fe43fc27fc87f88ff01fc43f847f807fed7ddafb75f66be6d7c7af8b5f0ebfcc7e98fc71f663f0c7c98f871fd2bf957f0afb15f52be957ccafa15f12be157f86fb0df29be337c86f84dfc23f047d08f911fa0bf217e22fc05f20be217c22fc01fe51f8a3d947a28f251e1a3d5279a4f149e193f107c20f441f823d047908fc09e813c427844f801f881d103e5b34b6666cc6d989b30b6781ce439c07340e621cc239c0330e27844d089c0138116422c445884b0897002d101c021
def q7 : Nat := 0x3ffffefffff3ffff8ffffc3ffffbbfffcdfffaefffcf7fff8bfff4dfff8effff07ffe8bfff0dffff27ffeb3fff39fffe0fffd27ffe33ffec9fff2cfff8e7ffe83fff09fff60fff927ffc33fff60fff947ffc63ffe41fff08fff307ff8a3ffc31fff107ff843fffbb7ffcdbfeeedff6f6ffb9b7fd9dbfe6edff1f6ffb1b7fccdbfe2edff0f6fff597ff9cbffc65ffab2ffd397fe6cbff1e5ff6b2ffb397fe8cbff165ff872ffb197fcacbfe4e5ff1b2ff8797ffc5bffaadffcd6ffe8b7ff15bfee2dff656ffaab7fd35bfe6adffc16ffb0b7fd45bfe8adff316ff8ab7fc35bffc9dffe0effb277fcb3bfe39dff60eff9277fc33bffc61ffa30ffc387fd8c3ffc25ffc92ffe297fea4bff825ffa12ffc497fe14bfec25ff492ffa297fca4bfe4a5ffe06ffd837fe91bff28dff8c6ffd037fe41bff08dff606ff9837fc91bfe28dff0c6ffe087fe843ff405ff882ffc217ff1e1fee70ffc387fa9c3fd1e1fe2f0ff0f87ff553ff9a9ffc54ffcaa7fe353fdca9fed54ff66a7fad53ff0a9fec54ff52a7fa553fd1a9fe554ff26a7f8d53fc3a9ffe4cff7267fab33fcd99fea4cff3267f8b33fc399ffc50ffd287fe143fe8a1ff250ff8687fb143fd4a1ffa44ffca27fe313fec89ff844ff9227fc513fe189fea44ff4a27fa313fcc89ff830ff5187ff053ff229ff894ffc0a7fb053fd429fe914ff44a7f9453fc929fe314ffd067fe233ff019fea0cff4467f9833fc519fe18cffc207fe043fe821ff804ff9027fc413fe109ffa487fc243fa921fd290ff9447fc623fe111fd288fe8c47f1a23fe101ff010ff8047fc201fbded7cdf6be3fb5f33daf87ed7fc76bfa3b5fc5dafb8ed7d676bf83b5f51dafa4ed7d176be63b5f15daf86ed7f66ebf9b75fc9bafacdd7d36ebe7375f35baf8edd7d26ebe6375f19baf8add7c36ebf9335fb19afc8cd7e266bf0b35f499af98cd7f836bf61b5fa0dafc46d7e136bec1b5f30daf946d7c636bfa0f5fc87afe23d7ec1ebf30f5f947afe03d7e41ebf10f5f847afa83d7d21ebe88f5f307af8c3d7c51ebe18f5fc05afc82d7e216bf1075f843afa3cc7cce63e2f31f0f98fe14c7e8a63f2531f8698fb14c7d4a63fa471fca38fe11c7e48e3f1471f8638fa91c7d28e3e8c71fd198fe2cc7f0663ea331f4598f98cc7f0863f8131fa098fc84c7f00e3f2071ff34afe9a57f1d2bee695fc34afb1a57d4d2be9695f474af99a57c6d2be2e95f0f4afb5957cecabe6655f1b2af87957f8c2bf4615f8b0afc3857d8c2bfc315fc98afe0c57e862bf2315f898afc2c57d862be9315f318afe8a57f052bec295f514afa4a57cc52bfa255fc92afe2957f04abec255f512afa4957d14abe6255f192aff0657d832be6195fc10afd0857f012bf4095f904afd0157e20abf0855ff386fd9c37e5e1bf1f0df7386fc9c37e1e1be670df1786f87c37f461bf830df9186fc2c37d461be630dfe0a6fd0537e429bf114df84a6fb0537cc29be514df24a6f8c537c529be60cdf1466f86337e821bf210df9026fc4137e109bf8611f6308fe1047f0423f8111fe282fe1417e8a0bf1505f6282fe1217d490be9485f3242fe1117d488be9445f4622f99117c688bf8405fc082fe0217f008bf8401f2b94793ca3c3e51f2628fc1947b0ca3d4651f8228fa0947e01a3e80d1f2068f88347e8a93e4549f12a4f5152798a93f8349f41a4f60d2794693e8149f20a4f88527c4193e10c9f8420fc1107d1823e4c11f8208fa3027c5813d8c09f8204f672d98d96cc3cb67825b3452d99266cc63366199b3e06d9d036ce41b6710db3846d9b036ccc1b6650db3246d98a36ce41367109b3844d9d016cf0c0e6c607362439a921cf040e780873c0239e100ce80e2782113
def q8 : Nat := 0xfffffff7ffffff3ffffff1ffffff0ffffffdefffffcefffff5efffff3efffffc6fffff4efffff1efffffc2fffff46fffff0efffffe67ffffae7ffff9e7ffffe27ffffa67ffff8e7ffff667ffff2e7ffff1e7ffffe07ffffa27ffff867ffff627ffff267ffff0e7fffff03ffffb23ffff963ffff8e3ffffb03ffff923ffff863ffff703ffff323ffff163ffff0e3ffff981ffff8a1ffff861fffff7bbffff3bbfff77bbfff6fbbffff1bbfff73bbfff67bbfff37bbfff1fbbfff71bbfff63bbfff33bbfff17bbfff0fbbffff99bfffeb9bfffe79bfffe99bfffe39bfffb99bfffab9bfffa79bfff9b9bfff8f9bfff799bfff6b9bfff679bfffe19bfffa99bfffa39bfff999bfff8b9bfff879bfff699bfff639bfff399bfff2b9bfff279bfff1b9bfff0f9bffff2bbfffd6bbfffcebbffff0bbfffd2bbfffc6bbfff72bbfff66bbfff56bbfff4ebbfff36bbfffd0bbfffc2bbfff70bbfff62bbfff52bbfff46bbfff32bbfff16bbfff0ebbfffe67bfffe27bfff667bfff2e7bfff1e7bfffe07bfff627bfff267bfff0e7bfffe58bfffe38bfffe18bfffa58bfffa38bfff8d8bfff878bfff658bfff638bfffe89bfffe29bfffd89bfffca9bfffc69bfffb89bfffaa9bfffe09bfffc89bfffc29bfffa89bfffa29bfff989bfff8a9bfff869bfff689bfff629bfff589bfff4a9bfff469bfff389bfff2a9bfff269bffff03bfffe23bfffb23bfffa63bfff963bfff8e3bfffe03bfffb03bfffa23bfff923bfff863bfff703bfff623bfff323bfff263bfff163bfff0e3bfffe183fffe08bfffc48bfffc28bfffa48bfffa28bfffe01bfffa81bfffa21bfff981bfff8a1bfff861bfffd5c9fffcdc9fffc7c9fff75c9fff73c9fffc5c9fffc3c9fff71c9fff55c9fff53c9fff4dc9fff47c9fff1dc9fff17c9fff0fc9ffff959fffeb59fffe759fffe959fffe359fffd959fffcb59fffc759fff7959fff7359fff6b59fff6759fff5b59fffe159fffc959fffc359fff7159fff6959fff6359fff5959fff5359fff4b59fff4759fff3959fff2b59fff2759fff1b59fff0f59ffff339ffff139fff7339fff5739fff3739fff7139fff5339fff3339fff1739fff0f39ffff1c1fffd1c1fffc3c1fffb1c1fff93c1fff87c1fff71c1ffff149fffe549fffe349fffd549fffd349fffe149fffd149fffc549fffc349fffb149fffa549fffa349fff9549fff9349fff8d49fff8749fff7149fff6549fff6349fff5549fff5349ffff119fffd919fffd319fffcb19fffc719fffb919fffb319fffd119fffc919fffc319fffb119fff9919fff9319fff8b19fff8719fff7119fff5919fff5319fff4b19fff4719fff3919fff3319fffd4c9fffc4c9fffc2c9fff70c9fff54c9fff52c9fffe859fffe259fffd859fffca59fffc659fffe059fffc859fffc259fff7059fff6859fff6259fff5859fff5259fff4a59fff4659fff3859fff2a59fff2659fff1a59ffff039fffd239fffc639fffd039fffc239fff7039fff5239fff4639fff3239fff1639fff0e39fffe141fffd141fffd109fffc509fffc309fffb109fffd0c1fffe049fffd049fffc449fffc249fffb049fffa449fffa249fff9449fffd019fffc819fffc219fffb019fff9819fff9219fff8a19fff8619fffe160fffc360fff6960fff5960ffff128fffd528fffd328fffcd28fffd128fffc528fffc328fff7128fff5928fff5528fff5328fff4d28fff4b28fffd918fffcb18fffc718fffc918fffc318fff5918fff4b18fff4718fff3918fff1b18fffd120fffc920fffc908fffc508fffc308fff9908fffe060fffd028fffc428fffc228fffc818fffc218fffc9107ffc5087ffc3087fffdeedff7deedff7beedff79eedff3deedff37eedff1feedff35eedff33eedff1deedff0feedfff9e6dffb9e6dffb3e6dff9be6dff8fe6dff79e6dffb1e6dff99e6dff8be6dff87e6dff39e6dff33e6dff1be6dff0fe6dfff4eedfff2eedffdceedfff0eedffd4eedffd2eedffcceedffc6eedff78eedff74eedff72eedff5ceedff5aeedff3ceedffd0eedffc4eedffc2eedff70eedff58eedff54eedff52eedff4ceedff4aeedff46eedff34eedff32eedff1ceedff16eedff0eeedfff8dedffdadedffcededffd8dedffcadedff78dedff5adedff4ededff3adedff36dedff1ededffc8dedff58dedff4adedff38dedff32dedff1adedff16dedff0ededfff0e6dffd8e6dffd0e6dffc8e6dffc2e6dffb0e6dff98e6dff92e6dff8ae6dff86e6dff70e6dff58e6dff38e6dffd8cedffcccedffcacedffb8cedffb4cedffb2cedffc8cedffb0cedff98cedff94cedff92cedff8ccedff8acedff86cedff58cedff4ccedff4acedff38cedff34cedff32cedffe86edffe46edffe26edffb86edffb46edffb26edffac6edff9c6edffe06edffb06edffa86edffa46edffa26edff986edff8c6edff8a6edff866edff686edff646edff626edff386edff346edff326edff2c6edff2a6edff1c6edff1a6edfff03edffd83edffd23edffca3edffc63edffb83edffb23edff9a3edff963edffd03edffc83edffc23edffb03edff983edff923edff8a3edff863edff703edff583edff523edff4a3edff463edff383edff323edff1a3edff163edff0e3edffc8c6dffb0c6dffe066dffb066dffa866dff9866dffd02edffc82edffc42edffc22edffb02edff982edff942edff922edff8c2edff8a2edffb01edff981edff8a1edff861edfff9d65fff1d65ffd9d65ffd3d65ffcbd65ff79d65ffd1d65ffc9d65ffc3d65ff71d65ff59d65ff55d65ff53d65ff4dd65ff4bd65ff47d65ff39d65ff33d65ff1bd65ff17d65ff0fd65ffddce5ffcdce5ff75ce5ff5dce5ff3dce5ff55ce5ff4dce5ff47ce5ff35ce5ff33ce5ff1dce5ff17ce5ff0fce5fff1c65ffd1c65ffc5c65ffc3c65ffb1c65ff95c65ff93c65ff8dc65ff87c65ff71c65fff1565ffe9565ffe5565ffe1565ffd1565ffc9565ffc5565ffc3565ffb1565ffa9565ffa5565ffa3565ff99565ff95565ff93565ff8d565ff8b565ff87565ff71565ff69565ff65565ff59565ff55565fff14e5ffe54e5ffd54e5ffcd4e5ffb54e5ffad4e5ff9d4e5ffe14e5ffd14e5ffc54e5ffc34e5ffb14e5ffa54e5ffa34e5ff954e5ff934e5ff8d4e5ff874e5ff714e5ff654e5ff634e5ff554e5ff534e5ff4d4e5ff354e5ff2d4e5ff1d4e5fff1365ffd5365ffcd365ffd1365ffc5365ffc3365ffb1365ff95365ff93365ff8d365ff87365ff71365ff55365ff4d365fff11e5ffd91e5ffd51e5ffd31e5ffcd1e5ffcb1e5ffb91e5ffb51e5ffd11e5ffc91e5ffc51e5ffc31e5ffb11e5ff991e5ff951e5ff931e5ff8d1e5ff8b1e5ff871e5ff711e5ff591e5ff551e5ff531e5ff4d1e5ff4b1e5ff471e5ff391e5ff351e5ff1d1e5fff0d65ffd8d65ffd0d65ffc8d65ffc2d65ff70d65ff58d65ff54d65ff4cd65ff38d65fff0ce5ffd4ce5ffd2ce5ffccce5ffc6ce5ffd0ce5ffc4ce5ffc2ce5ff70ce5ff54ce5ff52ce5ff4cce5ff46ce5ff34ce5ff32ce5ff1cce5ffe1465ffd1465ffd1165ffc9165ffc5165ffd10e5ffc50e5ffc30e5ffb10e5ff950e5ff8d0e5ffd0c65ffc4c65ffb0c65ffe0565ffd0565ffc8565ffc4565ffb0565ffa8565ff98565ffe04e5ffd04e5ffc44e5ffc24e5ffb04e5ffa44e5ffa24e5ff944e5ff924e5ff8c4e5ffd0365ffc4365ffb0365ffd01e5ffc81e5ffc41e5ffc21e5ffb01e5ff981e5ff941e5ff921e5ffe9e2dffe3e2dffb3e2dffa7e2dff79e2dffe1e2dffb1e2dffa9e2dffa3e2dff99e2dff8be2dff87e2dff69e2dff63e2dff39e2dff33e2dff2be2dff27e2dff1be2dff0fe2dfff5aadfff3aadfff1aadffd9aadffd5aadffd3aadffcdaadffc7aadff79aadff75aadff73aadff6daadffd1aadffc5aadffc3aadff71aadff69aadff65aadff63aadff59aadff55aadff53aadff4daadff4baadff47aadff35aadff33aadff1daadff1baadff17aadff0faadfff99adff799adff6b9adff3b9adff699adff399adff339adff1b9adff0f9adfff1a2dffe9a2dffe1a2dffd1a2dffc9a2dffc3a2dffb1a2dffa9a2dffa3a2dff99a2dff93a2dff8ba2dff87a2dff71a2dff69a2dffe98adffe58adffe38adffb98adffe18adffb18adffa98adffa58adffa38adff998adff8d8adff8b8adff878adff698adff658adff638adff398adfff0e2dffe0e2dffd0e2dffc8e2dffc2e2dffb0e2dffa2e2dff92e2dff86e2dff70e2dff68e2dff58e2dfff0cadffe8cadffe4cadffe2cadffd8cadffcccadffcacadffe0cadffd0cadffc8cadffc4cadffc2cadffb0cadffa8cadffa4cadffa2cadff98cadff94cadff92cadff8ccadff8acadff86cadff70cadff68cadff64cadff62cadff58cadff4ccadff4acadff38cadff34cadff32cadfff0aadffd8aadffd4aadffd2aadffccaadffd0aadffc4aadffc2aadff70aadff68aadff64aadff62aadff58aadff54aadff52aadff4caadff4aaadff34aadff32aadfff09adffd89adffd29adffca9adffc69adffd09adffc89adffc29adff709adff689adff629adff589adff529adff4a9adff469adff389adff329adff1a9adffe46adffe26adffe06adff686adff646adff626adff346adff326adff2c6adff1c6adffe182dffe0c2dffc8c2dffb0c2dffe0a2dffd0a2dffc8a2dffb0a2dffe08adffd08adffc88adffc48adffc28adffb08adffa88adffa48adffa28adff988adffe062dffb062dffe02adffd02adffc82adffc42adffc22adffb02adffa82adffa42adffa22adff982adff942adff922adff8c2adffe01adffb01adffa81adffa21adff981adff8a1adff861adfff5c9dfff3c9dfff1c9dffb5c9dffb3c9dff9dc9dff97c9dff8fc9dff75c9dff73c9dffb1c9dff95c9dff93c9dff8dc9dff87c9dff71c9dff35c9dff33c9dff1dc9dff17c9dff0fc9dfff1c1dffb1c1dff93c1dff87c1dff71c1dfff0c9dffd4c9dffd2c9dffd0c9dffc4c9dffc2c9dffb0c9dff94c9dff92c9dff8cc9dff86c9dff70c9dff54c9dff52c9dff34c9dff32c9dfff059dffe859dffe259dffe059dffb059dffa859dffa259dff9859dff9259dff8a59dff8659dff7059dff6859dff6259dff3859dff3259dff2a59dff2659dff1a59dff1659dfff039dff7039dff3239dff1639dff0e39dffd0c1dffb0c1dffe049dffb049dffa449dffa249dff9449dff9249dffb019dff9819dff9219dff8a19dff8619dfff1c61ffd1c61ffc3c61ff71c61ffe1461ffd1461ffd10e1ffc50e1ffc30e1ffd0c61ffc2c61fff1c25ffe1c25ffd1c25ffc5c25ffc3c25ffb1c25ffa5c25ffa3c25ff95c25ff93c25ff71c25fff1925ffd1925ffc9925ffc3925ff71925ff69925ff65925fff18a5ffd58a5ffcd8a5ffd18a5ffc58a5ffc38a5ff718a5ff658a5ff638a5ff558a5ff4d8a5ff358a5ff1d8a5ffe9525ffe1525ffc9525ffc3525ff71525ff69525ff65525ffe1825ffe1425ffe1125ffd1125ffc9125ffc5125ffe10a5ffd10a5ffc50a5ffc30a5ffb10a5ffa50a5ff950a5ff8d0a5ffe0c25ffd0c25ffc4c25ffd0925ffc8925ffd08a5ffc48a5ffc28a5ffe0525ffc8525ffe04a5ffd04a5ffc44a5ffc24a5fff1c0dffd1c0dffc9c0dffc3c0dffb1c0dff99c0dff93c0dff8bc0dff87c0dff71c0dfff160dffe160dffd160dffc960dffc360dffb160dffa360dff9360dff8760dff7160dff6960dff5960dfff148dffe948dffe548dffe348dffe148dffd148dffc948dffc548dffc348dffb148dffa948dffa548dffa348dff9948dff9548dff8d48dff8b48dff7148dff6948dff6548dff6348dff5948dff5548dff3948dfff128dffd128dffc528dffc328dff7128dff5928dff5528dff5328dff4d28dff4b28dff3528dff3328dfff118dffd118dffc918dffc318dff7118dff5918dff5318dff4b18dff4718dff3918dff3318dff1b18dffe140dffd140dffd120dffc920dffb120dffd108dffc908dffc508dffc308dffb108dff9908dffd0c0dffe060dffd060dffe048dffd048dffc848dffc448dffc248dffd028dffc428dffc228dffd018dffc818dffc218dffe1421ffe1405ffd1405ffd1105ffc9105ffd1085ffc5085ffc3085ffe98f0ffe18f0ffc98f0ffc58f0ffc38f0ffa98f0ffa58f0ffa38f0ff998f0ff8d8f0ff8b8f0ff878f0ff698f0ff658f0ff638f0ffe8e70ffe2e70ffc6e70ffe0e70ffc8e70ffc2e70ff68e70ff62e70ff46e70ff38e70ffe1870ffe0a70ffc2a70ffb0a70ffa8a70ffe08f0ffc88f0ffc48f0ffc28f0ffa88f0ffe02f0ffb02f0ffa82f0ffa42f0ff942f0ffe01f0ffc81f0ffc21f0ffa81f0ff981f0fff9d54ffe9d54ffd9d54ff79d54ffe1d54ffc9d54ffc3d54ff71d54ff69d54ff65d54ff63d54ff59d54ff55d54ff53d54ff4dd54ff4bd54ff47d54ff39d54ff2dd54ff2bd54ff27d54ff1bd54ff0fd54ff75cd4ff6dcd4ff3dcd4ff39cd4ff2dcd4ff2bcd4ff27cd4ff1dcd4ff0fcd4fff1c54ffe1c54ffb1c54ffa9c54ffa5c54ffa3c54ff95c54ff93c54ff8dc54ff87c54ff71c54fff1954ffe1954ffd1954ffc9954ffb1954ffa9954ffa5954ff99954ff95954ff93954ff8d954ff8b954ff71954ffb98d4ffb58d4ff9d8d4ff958d4ff938d4ff718d4ff398d4ff358d4ff2d8d4ff1d8d4fff0e54ffe4e54ffd4e54ffe0e54ffd0e54ffc8e54ffc4e54ffc2e54ffb0e54ffa8e54ffa4e54ffa2e54ff94e54ff8ce54ff8ae54ff86e54ff70e54ff68e54ff64e54ff54e54ff38e54ffe8d54ffd8d54ffe0d54ffc8d54ffc2d54ff70d54ff68d54ff64d54ff58d54ff54d54ff38d54ffe8cd4ffe4cd4ffd8cd4ffcccd4ffe0cd4ffc8cd4ffc4cd4ffc2cd4ff70cd4ff68cd4ff64cd4ff62cd4ff58cd4ff54cd4ff52cd4ff4ccd4ff38cd4ff2ccd4ff1ccd4fff0b54ffe0b54ffd0b54ffc8b54ffc2b54ff70b54ff68b54ff64b54ff58b54ff54b54ff4cb54ff38b54ffe0c54ffd0c54ffb0c54ffe0a54ffd0a54ffc4a54ffb0a54ffa8a54ffe0954ffd0954ffc8954ffc4954ffb0954ffa8954ffe08d4ffd08d4ffc88d4ffc48d4ffc28d4ffb08d4ffa88d4ffa48d4ff988d4ff948d4ff8c8d4ffe0554ffd0554ffc8554ffc4554ffb0554ffa8554ff98554ffe04d4ffb04d4ffa84d4ffa44d4ffa24d4ff944d4ff8c4d4ffe0354ffb0354ffa8354ffe01d4ffd01d4ffc81d4ffc41d4ffc21d4ffb01d4ffa81d4ffa41d4ffa21d4ff981d4ff941d4ff921d4ff8c1d4ff8a1d4fff9e4cffb9e4cffabe4cff79e4cffa9e4cff99e4cff8be4cff87e4cff39e4cff2be4cff1be4cff0fe4cffe8e4cffd8e4cffe0e4cffc8e4cffc2e4cffa8e4cffa2e4cff98e4cff8ae4cff86e4cff68e4cff58e4cff38e4cffd8accffd4accffd2accffd0accffb0accffa8accff98accff94accff92accff8caccff8aaccff58accff54accff52accff38accff34accff32accff2caccffe86ccffe46ccffe26ccffe06ccffa86ccffa46ccffa26ccff986ccff8c6ccff686ccff646ccff626ccff386ccff2c6ccff2a6ccff1c6ccffd0a4cffb0a4cffa8a4cffe064cffa864cff9864cffe02ccffb02ccffa82ccffa42ccffa22ccff982ccff942ccff922ccff8c2ccff8a2ccffa81ccff981ccff8a1ccff861ccffe1c50ffc9c50ffc3c50ff71c50fff1a50ffe1a50ffd1a50ffc9a50ffc3a50ff71a50ffe1450ffe1250ffd1250ffb1250ffe10d0ffd10d0ffc90d0ffc50d0ffc30d0ffb10d0ffe0c50ffe0a50ffd0a50ffc8a50ffc2a50fff1a44ffe1a44ffd1a44ffc9a44ffc5a44ffb1a44ff71a44ffd9944ffe1944ffc9944ffc3944ff69944ff59944ff39944ffd98c4ff598c4ff4d8c4ff398c4ff2d8c4ff1d8c4ffe9644ffe1644ffc9644ffc5644ffc3644ffa9644ffa5644ffa3644ff69644ffe1844ffe1244ffd1244ffc9244ffe1144ffc9144ffc5144ffa9144ff99144ffe10c4ffc90c4ffc50c4ffc30c4ffa90c4ffa50c4ff990c4ff8d0c4ffe0a44ffd0a44ffc8a44ffe0944ffc8944ffe08c4ffc88c4ffc48c4ffc28c4ffe0644ffc8644ffe1830ffe0a30ffc2a30fff1c14ffe1c14ffb1c14ffa9c14ffa5c14ffa3c14ff8dc14ff71c14fff1914ffe1914ffd1914ffc9914ffc5914ffc3914ffb1914ffa9914ffa3914ff99914ff93914ff71914ff69914ff65914fff1894ffe1894ffb1894ffa9894ffa5894ffa3894ff95894ff93894ff8d894ff71894ff65894ff39894ff35894ff2d894ff1d894ffe1814ffe0c14ffd0c14ffe0a14ffd0a14ffc4a14ffe0914ffd0914ffc8914ffe0894ffd0894ffc8894ffc4894ffc2894ffe0514ffe0494ffe0314fff1a0cffe1a0cffb1a0cffa9a0cffa3a0cff99a0cff93a0cff8ba0cff71a0cff69a0cffe188cffa988cffa588cffa388cff9988cff8d88cff8b88cff6988cff6588cff6388cff3988cffe180cffe0a0cffd0a0cffc8a0cffe088cffc888cffc488cffc288cffe060cffe028cffe018cffe1810ffe1410ffe1804ffe1204ffe1104ffe1084fff1a487fe1a487f71a487fe18487fe0a487fd0a487fe09487fc89487fc29487fe19447fa99447fa59447f999447f699447f659447f2d8c47f1d8c47fe18447fe09447fc89447fc49447fe08c47fc48c47fe03447fe18407fe18087fe18047fe18403fdaf7b5fc6f7b5f5af7b5f4ef7b5f3cf7b5f1ef7b5fc2f7b5f46f7b5f1cf7b5f1af7b5f0ef7b5fe46fb5fd86fb5fca6fb5fac6fb5f9c6fb5fc86fb5fc46fb5fc26fb5fa46fb5f986fb5f8c6fb5f8a6fb5f866fb5f646fb5f586fb5f4a6fb5f2c6fb5f266fb5f1c6fb5f1a6fb5ff03fb5fb43fb5fb03fb5f983fb5f923fb5f863fb5f703fb5f343fb5f323fb5f1a3fb5f163fb5f0e3fb5fa467b5f9867b5fe01fb5fa81fb5fa41fb5fa21fb5f981fb5f8a1fb5f861fb5f6be3b5f63e3b5f2de3b5f27e3b5f1be3b5f0fe3b5ff1a3b5fe1a3b5fb1a3b5fa9a3b5fa5a3b5fa3a3b5f99a3b5f93a3b5f8ba3b5f87a3b5f71a3b5f69a3b5fe98bb5fe58bb5fe18bb5fc98bb5fc58bb5fc38bb5fa98bb5fa58bb5fa38bb5f998bb5f8d8bb5f8b8bb5f878bb5f698bb5f658bb5f638bb5fe4e3b5fd8e3b5fcce3b5fc8e3b5fc4e3b5fc2e3b5f68e3b5f64e3b5f62e3b5f58e3b5f4ce3b5ff0b3b5fd8b3b5fd2b3b5fd0b3b5fc4b3b5fc2b3b5f70b3b5f68b3b5f64b3b5f62b3b5f58b3b5f54b3b5f52b3b5f4cb3b5f4ab3b5f34b3b5f32b3b5fe183b5fe0a3b5fd0a3b5fc8a3b5fb0a3b5fe093b5fc893b5fc293b5fa893b5fe08bb5fc88bb5fc48bb5fc28bb5fe063b5fa863b5fa463b5fa263b5f9863b5fe02bb5fd02bb5fc82bb5fc42bb5fc22bb5fb02bb5fa82bb5fa42bb5f982bb5f942bb5f8c2bb5fe01bb5fa81bb5fa41bb5f981bb5ff5b375fb5b375f9bb375f97b375f75b375f95b375f93b375f65b375f35b375f27b375f1db375f1bb375f17b375f0fb375f6d9b75f679b75f3d9b75f659b75f1d9b75f1b9b75f0f9b75fe59375fa59375f999375f8d9375f8b9375f879375f659375fe4b375fd4b375fd0b375fc8b375fc4b375fc2b375fa4b375f98b375f94b375f92b375f8cb375f8ab375f86b375f64b375f54b375f4cb375f34b375fd89b75fcc9b75fc49b75fc29b75f649b75f589b75f4c9b75f469b75f1c9b75fe87375fe47375fe07375fa87375fa47375fa27375f987375f8c7375f8a7375f867375f687375f647375f387375f2c7375f1c7375fe46b75f646b75f2c6b75f266b75f1c6b75f1a6b75f0e6b75ff03b75fe83b75fe43b75fe23b75fe03b75fb03b75fa83b75fa43b75fa23b75f983b75f943b75f923b75f8c3b75f8a3b75f863b75f703b75f683b75f643b75f623b75f383b75f343b75f323b75f2c3b75f2a3b75f263b75f1c3b75f163b75fc49375fa46375f986375f8c6375fe03375fb03375fa83375fa43375f943375f8c3375fa42b75f982b75f942b75f922b75f8c2b75f8a2b75f862b75fe01b75fa81b75fa41b75fa21b75f981b75f8c1b75fc59335fc39335f659335fe56335fc96335fc56335fc36335f656335f596335f4d6335f476335f2d6335f276335fd12335fc92335fc52335fa52335fe11335fc90b35fc50b35fc30b35fa50b35fc86335fc46335fc26335fc5c1b5fc3c1b5f71c1b5ff161b5fe561b5fe161b5fd161b5fc961b5fc561b5fc361b5fb161b5fa961b5fa561b5f7161b5f6561b5fe141b5fd141b5fe111b5fd111b5fc911b5fb111b5fd109b5fb109b5fe061b5fd061b5fc861b5fc461b5fc261b5fe051b5fc851b5fc251b5fd031b5fc231b5fe1a0f5fd1a0f5fc5a0f5fa5a0f5f99a0f5f95a0f5f93a0f5f71a0f5fd990f5fe190f5fc990f5fc590f5fc390f5fa990f5fa590f5fa390f5f9990f5f8d90f5f8b90f5f8790f5f6990f5f6590f5f5990f5f3990f5fd988f5fc988f5fc588f5fc388f5f6988f5f6588f5f6388f5f5988f5f4d88f5f2d88f5f1d88f5fe160f5fc960f5fa960f5fa560f5fa360f5f6960f5f5960f5ff130f5fb130f5fa930f5fa330f5f7130f5f6930f5f6530f5f5930f5f3930f5ff128f5f7128f5f6528f5f6328f5f5928f5f5528f5f5328f5f3528f5f1d28f5fe180f5fe120f5fd120f5fe110f5fc910f5fa910f5f9910f5fe108f5fc908f5fc508f5fa908f5fa508f5f9908f5f8d08f5fe0a0f5fd0a0f5fc8a0f5fe090f5fc890f5fc490f5fc888f5fc488f5fc288f5fe060f5fc860f5fe030f5fd030f5fc830f5fd028f5fc428f5fc228f5fe018f5fc818f5fc418f5fc218f5fd120b5fe110b5fc910b5fe11075fc91075fc50875fc30875fc48f31fa48f31fa26731f986731f8a6731f866731fe02f31fb02f31fa82f31fa42f31fa22f31f942f31f8c2f31f862f31fe01f31fd14531fd12531fb12531f932531f872531fd10d31fc2c531fe0a531fd0a531fc2a531fe19471fc99471f659471fe12471fd12471fe11471fe10c71fc90c71fa90c71fa50c71f990c71fd0a471fc4a471fe09471fc89471fe08c71fc88c71fc48c71fc28c71fe1a331fb1a331fa3a331f93a331f87a331f71a331f63a331f27a331fe58b31fe18b31fa98b31fa58b31f658b31fe18331fe0a331fd0a331fc8a331fc2a331fe08b31fc48b31fe06331fe18131fe14131fe12131fe12071f35e695f33e695f1be695f0fe695fd1a695f95a695f93a695f71a695fd98e95f9d8e95fd18e95f998e95f958e95f938e95f718e95f658e95f598e95f558e95f398e95f2d8e95f1d8e95f1b8e95fd0e695fc4e695fc2e695f70e695f68e695f58e695fe0c695fc8c695fd0a695fb0a695fe09695fd09695fc89695fc29695fb09695fa89695f989695fe08e95fd08e95fc88e95fc48e95fc28e95fb08e95fa88e95fa48e95f988e95fe06695fb06695fe03695fd03695fc83695fc23695fb03695fa43695f983695f923695fe02e95fd02e95fc82e95fc42e95fc22e95fb02e95f942e95fe01e95fb01e95fa81e95fa41e95f981e95fccd655fc8d655fa8d655fa4d655fa2d655f98d655f94d655f8cd655f4cd655f38d655fe87655fe47655fe07655fb07655fa87655fa47655fa27655f687655f647655f387655f347655fb06655fa46655f986655fd03655fc43655fb03655f983655f943655fe01e55fb01e55fa81e55fa41e55fa21e55f981e55f8c1e55fe14615fe11615fd11615fc91615fd10e15fc50e15fb10e15fc4c615fe1c315fc5c315fc3c315fb1c315fa5c315f71c315ff19315fd19315fc39315f719315f659315fe18315fe14315fe12315fb12315fa52315fe11315fe10b15fb10b15fa50b15fe0c315fc4c315fd09315fe06315ff1a295fd1a295fc3a295f71a295fe18295fe0c295fc8c295fd0a295fe09295fd09295fc89295fc29295fe06295fe1a255fd1a255fc5a255fb1a255fa5a255f99a255f95a255f71a255fe19255fb19255fa99255f999255f699255f659255f658a55f358a55f1d8a55fe18255fe0c255fc8c255fe0a255fd0a255fc8a255fe09255fd09255fc89255fc49255fd08a55fc48a55fc28a55fe06255fe03255fb1c195f99c195f71c195fd0c195fe06195fe14215fe14095fe14055fc7e70df4be70df47e70df39e70df1be70df0fe70dfe1670dfc3670dfa9670dfa3670df87670df69670dff12f0dfb92f0dfd12f0dfc92f0dfc52f0dfc32f0dfb12f0df992f0df952f0df932f0df8d2f0df872f0df712f0df592f0df552f0df532f0df4d2f0df392f0df352f0df332f0df1d2f0dfb91f0df591f0df4b1f0df471f0df391f0df1b1f0df0f1f0dfc8e70dfc2e70df58e70df38e70dfd1270dfc90f0dfc50f0dfc30f0df990f0dfe0670dfa8670dfd02f0dfc82f0dfc42f0dfc22f0dfb02f0df982f0dfc81f0dfc21f0df981f0dff1a30dfd1a30dfc3a30df71a30dfe1830dfe1230dfe10b0dfa90b0dfd0a30dfe0630dfd1c14dfc9c14dfc5c14dfc3c14dfb1c14df99c14df8dc14df8bc14df71c14dfe1414dfb1214dfb1114dfb1094dfd0c14dfe0614dfe0514dfe0494dfe060cdfe1410dfe0c611fc8c611fe18211fc5c505fe14505fb11505fe0c505fd0a485fe06485fd0a445fe06445fa85728f985728fa84f28fa44f28fd01f28fc81f28fb01f28f981f28fd0a328fe122a4fa912a4fe062a4fe141a4fe051a4fa94608fccce5b34cce5b332ce5b316ce5b30ece5b3c4365b392365b3b01e5b3981e5b3c48a5b3e0499b38bc0db3b120db3b110db3b108db3d0c0db3e060db3e050db3e048db38d86073c8c4873d0a4873
theorem gq2_0 : Span (ParentOK 1 q1 q2 2 allPart) 0 1 := generate_ok (last:=2) (k:=1) (r:=(0x10,0)) (by decide) (by decide +kernel)
theorem okGq2_0 : Span (ParentOK 1 q1 q2 2 allPart) 0 1 := gq2_0
theorem gq3_0 : Span (ParentOK 2 q2 q3 4 allPart) 0 2 := generate_ok (last:=4) (k:=2) (r:=(0x10180,0)) (by decide) (by decide +kernel)
theorem okGq3_0 : Span (ParentOK 2 q2 q3 4 allPart) 0 2 := gq3_0
theorem gq4_0 : Span (ParentOK 3 q3 q4 11 allPart) 0 4 := generate_ok (last:=11) (k:=4) (r:=(0x4062a0281802a000,0)) (by decide) (by decide +kernel)
theorem okGq4_0 : Span (ParentOK 3 q3 q4 11 allPart) 0 4 := gq4_0
theorem gq5_0 : Span (ParentOK 4 q4 q5 34 allPart) 0 11 := generate_ok (last:=34) (k:=11) (r:=(0x80c549c050317031501c140c00c00c9c0c09c03015005400150721180806e152438a908c040330108c0402712d0b8a8004e083240,0)) (by decide) (by decide +kernel)
theorem okGq5_0 : Span (ParentOK 4 q4 q5 34 allPart) 0 11 := gq5_0
theorem gq6_0 : Span (ParentOK 5 q5 q6 122 allPart) 0 34 := generate_ok (last:=122) (k:=34) (r:=(0x2031527390140c5c0c54a40c549c0705031905031703150241c140c03150140c031539031500140ce4140c03150e40503003270302700c00c9c0c02700c1715005c5400649c9ca682400b39929a09002c609cd4e32534120057cc84e4e14d04801570c9394d048015300193819b14e018019381a311380614d048012f014d048011f534120048d4d048011b006c54d048011314d048010f0139c81948064e060524e0181a0d1001a29c009c000a6840205bb494d0040570950c400578b5ad53420102cc14d08040ab14850c00a32a72722a0a1535c94850c009f2a00aa3102a8c4534201021c1b11c82a007202819a0715093915070150241c540150d02a0021094214b4a951032400bd48104c02f53140200bd508c0402f0534120009c6c5a09c11322e2a01c82a6b4,0)) (by decide) (by decide +kernel)
theorem okGq6_0 : Span (ParentOK 5 q5 q6 122 allPart) 0 34 := gq6_0
theorem gq7_0 : Span (ParentOK 6 q6 q7 510 allPart) 0 40 := generate_ok (last:=46) (k:=40) (r:=(0x5c80ab93290a1801565405962a96962952a31908013652a49625512a55188ca6840204d83624208ca6013b5ad8c62d6b4720a82854e4e45552d4a9a394b05033b042819c82818a0c54d2106543002c38a849c8a838d99148c0407f2a562a0e048a9c838a92d120e2a56360e2a12722a0e645230101ec2a038a92d038a99148c0406f88715542a0e8d4aa2241c542cec1c5424e4541c0540e4003939390151a241c03905556912a4205631007d914084c0230a9590c84001fa9546312a8a59148c0401b6325410007d2904a6298c5a96d4aaad006534120001c6c5a108425084250852d2a4,0)) (by decide) (by decide +kernel)
theorem gq7_40 : Span (ParentOK 6 q6 q7 510 allPart) 40 75 := generate_ok (last:=175) (k:=35) (r:=(0x2c4286a015bb18a920056ec62a48015d9590944c02bb64251300adcac8a462015d952ca6824015d8565341200adcad2296b0992a0055ec482a60157b18a9200566c84a260159b10a1a80556c4286a0159b1a8a10055eca68240159b18a92005563229188055ec84a2601558ca68240155836a5ac5356c594d04802a3194d048029f02b5ad6b5ad6a34a8002b1a09004b6545643210095eb5ad59148c0426b23519148c0425f6452301098e2c8a460212d8152318d62c8a4620129803229188047ec8a4620121b2291880476c8a462011b800c8a4620117c4ac46354102089d914c8042276c590d40842231aca68240111d48d5ad8856b502356534120082c6534120081c04e72065201938180064e067252068a735493806139c81948064e0604e01aa2700c2700d5019381ab51c800727272002aa49cec0cac9ce40ca403270303900355493804b41a2459148c4016f0689506ac41a20d18956834400436510202ec3164502014c3165420013eb58c6316c44e6453201051e2c8a64020a1a70544e4e8c62274b4b4b2700272711889d5ad4002109421284ad084a16a6254b58084d501076120453041d90d440810b6345012043d90d440810f6210543041d8d5008410f6534201042d94d080410f6453120043c18d500841076453120041c095b14a4260153403ec984150c0fb4ab1a10081f694ab2190801f694d6b52b5b11914c4800fb8b22989001ef10ad6358c63112ac86420077d62ca684020778d6c40223290a1801aeca4286006982131a808086ac4286005d8ca42860065d4426531000ed2ac8642005dd6239054d6854e4e45455a54d,46)) (by decide) (by decide +kernel)
theorem gq7_75 : Span (ParentOK 6 q6 q7 510 allPart) 75 106 := generate_ok (last:=357) (k:=31) (r:=(0x44e6325410163c198c9504058796064e069696019381848309d1632541015fd3a581a593806632541015ec064e060006ac41aa0d1a800c00356a0d506ad53801393ab5a89c02700272756b54e883544e88332288190a3e9c035620c9c0d1a8c8a624028b80c8a6240285b2298900a06c8a6240283b22989009fe00c8a624027d811aa700c09d2c0d2c9c030032703009d506a8441aa27009c46a273229900895716453201129d382b14e4e8c625c54017154b4b1715015271705510b8aab500c9393858c98d5040847b16645320111ed39a19273629c642c642c9c9c2cc68a02423bb21a81088ee649c9cc6a820423b99329a09008eec8a640223b89c19270b0b321a81088de9c64ca682402379909c9cc86a042235b29a09008d609c9cd6c5386453201117c6453201116d393a2c8a640222bc44e4e2b58d53a2273229900889ec8a6402223b22990088969c009c9cc8a640221f827027190646c9c9d2c6d2c649c9c19009c19271b4b1b27190642727009c641909c9cac864201f1d6a649c0271906427272b21908079f5a8d65341200f8ea46ad6c594d04803df194d04803db0194d04803cb65341200f3ea152b54e004e4e0889c0270027270027054c93994d04803730546321007fd3820c20c64a80fdcb0327034b4b041938194d058082e7546321007ec1a29d161032540d7d3a581a5939840c950363060064e06010326540a9c20cac864201a1d41aa0cd8800c0032b219080657506a8356a9c05aa72745b113804e02a9c9d5ad5380604e9606964e0180193819518c84026f5463210070c4ea835400656432100bcc4e23119148c042eb19148c042e719148c042e34a626ac82400fba4246503107dead6b6314b464523010b5d9148c042db64523010b3d9148c042d30019148c042c364523010b1c0,175)) (by decide) (by decide +kernel)
theorem gq7_106 : Span (ParentOK 6 q6 q7 510 allPart) 106 122 := generate_ok (last:=510) (k:=16) (r:=(0x1018a939ca580a062e062a52062a4e76062a4e720382818c82818b818a9582818b818a94818a938120e0a06360e0a06320a062e062a018a9380a062e062a018a93a5818a93803828180a062e062a960a062e062a018a938038281a583828180a062e062a02818062a72062a002819c82818062a02818062a72062a0720281802819c82818062a139c81948064e060524e0184e72065201938180c8b8a80180195819c9c8199148c407535664523101d3c181ca2ace40ce4c8a46203a5832b0332291880e8eac0300ce4e40c32291880e7e392b32291880e760cac39033900cc8a462039983015039153954aa350a9c9c8a802a0a81c8a9caa555ab9054015393915005400cc8a462037183032291880db6030c8a46203698332291880d960cc8a4620367b2291880d8e0300c00c46a32291880d6ec8a462035d8332291880d6600c00cc8a46203558300503005033905034b03153b050300c54e40c540e52c140cec050339050300c540140ce4140d5062aab90140c0140ce4140d5062aa85405446a55502a00a80a82a5551c819c8060181c80181c819c80601800281aae41504419381a354e645103217dc1888327034591440c85f3019381ab5068a7444e6451032179c1991440c85eb4e0186451032177c1938181914c4805db01914c4805cf06453120170d914c4805c7645312016fd914c4805bb89b228900836006ca842020dd6318c4645312016cd914c4805ab645312016bd914c4805a7006453120168c06453120165c,357)) (by decide) (by decide +kernel)
theorem okGq7_0 : Span (ParentOK 6 q6 q7 510 allPart) 0 122 := (join (join gq7_0 gq7_40) (join gq7_75 gq7_106))
theorem gq8_0 : Span (ParentOK 7 q7 q8 2590 allPart) 0 40 := generate_ok (last:=23) (k:=40) (r:=(0x462104753002c120e2a56360e2a12722a0e3aba2a5a0e2a12722a0e360a958a838122a720e2a0120e2a19d084c1403b0e2a12722a0e2a55572567645230100ed5958727272131ab5210e2a49438a82d2a0e8d4a92d8950d1c82e4086c2a0158521727272085211217272728852d6a421ab9393906296a59d50c84001bca72039194e4047653210002c0,0)) (by decide) (by decide +kernel)
theorem gq8_40 : Span (ParentOK 7 q7 q8 2590 allPart) 40 80 := generate_ok (last:=40) (k:=40) (r:=(0x467543210025c19c084d500774b3a1a8810116ec402a68047b3a1a8810126912a4ec862001b894d59d14c480077ab38109aa00fe576453120021dd914c48008b2941254959cd5008407f8c5d94d080408306c47653420101ddb52b16b5a108425084292a4ad6b421084a108525495ad6a4ac86ea204037b3a2989000e68c2e6a0400dbab1a10080e635b146537102016d1d8d440805b295ad294ad295189d4c4002b2b4ad29a8bb210005692c5256b525495a54c4a9699ae6a5735cd47229534a52a72722a495a54929539391544ad2a69524ae454e512a4b4a9566ae552acd4,23)) (by decide) (by decide +kernel)
theorem gq8_80 : Span (ParentOK 7 q7 q8 2590 allPart) 80 120 := generate_ok (last:=86) (k:=40) (r:=(0x5c8007272722b5ab6aa49c0309ce40ca403270356a3ab1a108025e341875634210049da0cd8835419ad1a0d98834419b1a835419ad068c5a27641b29d506ae419381ab519d508c40113683544e2b575634210044c6835472001c9c9c8aa4123939396731cb5b9aa5c9c9cab14b467543210035f39c80e46739000210831421062c41920cd88901a2cae8642005b85294294a92c525895252b4b1895a56d525695318a5acea86420057b3aa1908014f9ad4ae6b50ae6b567543210027c,40)) (by decide) (by decide +kernel)
theorem gq8_120 : Span (ParentOK 7 q7 q8 2590 allPart) 120 160 := generate_ok (last:=198) (k:=40) (r:=(0x233aa19080606d8d4195cd04802cb2a47255d58d04802ff1b1a83ab1a09005e63623ab1a09005d6d6b6b1ab5ad1b9cc6316b635ad5ad6c631691cc639ad6b98c635889235756341200b6c6c6a04401a1468504627513003fda568d675432100a4cb9cc7258d735695b58c5a3b2291880536ec8a462014fc52156914d5a9764523100a4c3398a6314e6b5ab5b18a5ae264a8c0141b920b1a80506e264a8c0143b920b1a8050e5712345600a1dcd458900283735162400a1caeac68240145ba130a98050e5753614200a1ca9721436500a1dcc5499002870ae8c4a260143ba31289805065764523100a1ca9756341200a1c2bab1a090050656914b4ce725ce725ce5396c46745231009ac67452310097f2033a2918804c7900cbab1a09004ae3ab1a09004a600420a86ec099bb1aa0810486ec8a6402121b62ec86a04211f8d7653412008fea46ad6c46b5b18c5ad6d6b56b5b18c5aeca6824011b8d8d4ae6b5a8cea8642011582739032904193818a5d0327033929035d275d04193819c94818a9cd06aa739454939c410c99420f0671043265086d39c8194ae819381aeae939c81949c410c994213064e0600193819c948184e13820c5883270336a2744184e0188832703444e01b31064e068e59d50c84017b064e06ce41a29d10ad5c800727272006839393900372039393911cb4524e7a065a4e7206529a064e067a5a4e72065201938180064e067252061384e720652883270336aa49c0309ce40ca5740c9c0d75749ce40ca4032703672032703392903553aae4341b2cea486200afb90339441b20cdca927009ce4a4a4272733aa1900829ecea864200a5e44e883653806ac419381a35,86)) (by decide) (by decide +kernel)
theorem gq8_160 : Span (ParentOK 7 q7 q8 2590 allPart) 160 184 := generate_ok (last:=300) (k:=24) (r:=(0x5296745230112bd296754321012bdad6b3aa190808bf9ce73912672967543210128f3567543210116d29cd6ad1b9c8d6b6b9ab5b5019d148c0447301acea864202338ce8a4602213b3a291808896cea86420221a9b3a09002875000068ce8a4602215d54d9d040843fad48bb22918088b71c95cd6318c6b10220a6ec82041cd8a6ec820421f911b58800554dd90480143ad4ad5b11d9148c0441376452301105e2ec8a46022078152318d62ce62a4801edb3a12898080e65d89054c03ff762415300fac762415300fcc859d0d401cf762415300fec0048a6ce82400e7d59c850d403bb673152400efdd89054c03e3cb3a1289807cece482a601dba4ce45247603106cd2cea682401dde6acea864201dbe535764523100f7c323b229188079eec8a46201e9bb2291880796ec8a46201e38046318c62ec8a46201e1865d9148c403bb8c5d9148c403b7cc4335ad6318c59c4c950039f672415300e8dd9148c403b3764523100ebf2339a8a10074664674523100e6e2cea864201cdd72eca682401d38eca682401d1991d94d0480397765341200e6f219ab623b2291880716ec8a46201c7bb229188070eec8a46201c1800ec8a46201bdc4ac4841d0d94133294481cd19412f2107436504bcb7575757575757575757452b2b9a09006965657432100d2d2565743210090f392a4b52d6b54d44b3a9a09006e6cea864201b7a539cd6294d6b10239cd6b5ac631ac5d94d04803671d94d04803630a56a5ad5356c4a9765341200d6cab3aa1908067e44410c99d434b0158dc50082ef2b18c559d0c84023fad4cb3aa1908066798c6318c6b5ad6b58c6311d58d048033b1b11d58d04803336b5aeac68240197c6ad6b46998c62d6c6b5ab5ad8c62d32dce72dab739ab5b5239675432100bfea0d195cd048025b,198)) (by decide) (by decide +kernel)
theorem gq8_184 : Span (ParentOK 7 q7 q8 2590 allPart) 184 207 := generate_ok (last:=369) (k:=23) (r:=(0x12a733aa19080b86cea864202dd9538b92e5393b39c8350d9d48400776e5b9cd6b16b622721bb290800ef18a766b9aa7274631138895380a272745b128d322715c89c012d2c0d2c041808300c260a8ec407f80418960696069696083641aa03473104e9696964e0a8bab1a0100969c9ca8c6e042197c629d905d950c80047964e4e969696aa72756b58c53a2274b034b27641b39064e06ce400604ec91029ccae8642029783099023b2817e65a0d901320457602fd3b31881084a10942548425095a12a5a109425486296d4a96c5c40c951851372041635144dc40c951851772041635145dc901854c51f70123456145dcc54189051373516042147dcc54189051771032546146dc901854c51774260513146dd4d8500851b73516042145dd4d8500851f70214365145dc4c1499051772041635146dcc54189051b74625031147dd098144c51374260513145dd9148c0451b76452301147dd18940c451775634120147c1d4d8500851775361402144dd58d048051776452301145c76452301144c084292b4ad6c5a35cd4581085033715062412edcd45810850b6b5ae6a2c084283835a6ea2c08425b8d6b59d148c044bbce5adcb3aa1908096f9cb5adce72d1cd4589004fb2ae6a2c48026d8e6a2c48026fb9a8b12009ce97351624013bdcd4589004cf3217506406fda039a8b12009aee6a2c4802659ab8b12007ee18ba930207f62412c8ea46021fdb1aba090036e91891d40c41bf657432100fdc6b4339295a58a52d6c5d58d04804c71d58d04804c307563412012eeaeac68240259d6aeac6824025bd6b5a86726739ce6b9ad6b5ad6b5,300)) (by decide) (by decide +kernel)
theorem gq8_207 : Span (ParentOK 7 q7 q8 2590 allPart) 207 238 := generate_ok (last:=464) (k:=31) (r:=(0x29c6cae280427de722708ec64a020d5a3b19288034e9c05539391d94c8041a3ac538ce44e4ece6354e4ead6b5aa744743652011c7dd0d94804713743652011c0e310743652011c5c743652011c3e2e86ca402385b5ad032472d6b4ce6b5ac6b168e68ac24037dba1b29080df6e68ac240371ba1b29080dc6d756341201bedd58d04806eb756341201bbdd58d04806e7756341201bddd0d948406f7743652101bcdcd1584806df6b4734561201bdc00743652101b7dad756341201b8cabab1a0900dbeda958b44e675432101b5f394ece6b94e4ece72068eca4202ffe739ce739ce72d889c4629c67227274731138229c1913938cc40ce44e0cbab099200d0e9c009c6720472eac682403358eac68240333809c0553995cd048064fcd5d58d048064f1b1a89c450c81c5945db13843205176176f2649ceca6824031d8153b23b08192a0c5e9c50b94e4ecd6aec2064a830fa74b034b273b08192a0c460c00c9c0c04b4b4b4b0064547632100eac88274b034b27641ab9064e068c422064e8ca19584184c1c991436f08418b906c833722064c8ea195990667543210178eb906cd41aa0d5ab4083340831883b2290b67506019a098313a286de350d5d884007f6e5b9ad6b16b621ae41806830ca8e460219f944c1c951833b2988392a306a65294c41d499012b2d5591c8c04353564723100d3da55647321004aca5310725640d3cacae864202adb2a391808677969725a95a5ad6b56b2ba19080ac627064082aec1a1990a033a86869c602a4ce81a7d5d590c8045c756743201155d393aaac8e642019bd538c41895d034f32cae864202aba72732a39900866f9cd5393ab5ad6a9d5,369)) (by decide) (by decide +kernel)
theorem gq8_238 : Span (ParentOK 7 q7 q8 2590 allPart) 238 266 := generate_ok (last:=638) (k:=28) (r:=(0x14e327563412027dcc84e4e1b1324e7563412027bc138c9d58d04809e33275634120279d3939d58d04809df75634120276ea9c641909c9c64324e4e75634120275ccaa653aa9c1913a5a5a593801393804e0ccb27274b4b4b09c9c672653b219271b4b1b27195d191d27274d1d4d27190646c9c9d2c6d2c649c9c19009c0012d2d2d2c00000012d2d2d2d2d2c000648992764ca71954cb29c9d9cd4c938da58d938c83213938ce496969696033932672646c6d2c6c64641900009d2d2d2c9c009c9c6629c65532ca72735b1324e7563412022cc138caa64eac68240455a72756b54e320cb29c9d9ce4c9393aa655ad53aa1927009c657465749c9d7575749c641909c9c32b9a0900f2619272706456a9d532019d50c84086b32320cb39ce6b913b31ca766b5ca72746b1324e0138c832ca72766b5324ecd6a649c014b52d5296b62eac24680427bab10a18109eeca68240427856b5ad6b575621430211eb5339ce739ce735ad6b5ad6b5a8d0d9d504084fb0000567132401cdea8ec6a042269d63545673201068c637541020f1c657132401eed00dd85481df647532010eed95c904c07bf8e735ad6b5ac6b5886639ae735ac6b1ac408a1b8312888d66739cc72dcc5d94d04807fb0d181c54846b4360725111ad0dd94084603339ae735cb635ae735000756423101f6c88eca682403e98d88a2ec64081ed9bab0a0109f79c81bab0a01099e1bb2a0900996a2ec64081e5d4a80a6ec28041dbb4d19d48401c70c55d81081cbce59d50c84072bce72dcd6b5ab6b5ad5a09c027002727009c19139399d50c84070bce44e4ead6b9ca754756132401d8d3804e756132401d2dd584c900757abab099200e9e9c9ceac264803ada98b3a100de6eac264803a9a70027270cea86420379e5d584c9007434e4e2b52a9d5,464)) (by decide) (by decide +kernel)
theorem gq8_266 : Span (ParentOK 7 q7 q8 2590 allPart) 266 280 := generate_ok (last:=760) (k:=14) (r:=(0x5380b94e4e8b6354e4ea96b9aa7344e013801393804e0329c9d9ce729c9d9ce7394eca73ab09920172e28b9b012147627270ce8a64025b7b239a8109476eac264805c7a7009ceac264805bbbab099201706a2e6c048511bab0992016f69c9ceac264805c3ab8b19021696eac264805bfa70027270ce8a64025a5b239a810944754e4e657341202cdeacae682404fde6a9d91aeac682405b7bab1a09016d6446b62eac682405b38eac682405b183ab1a09016b6eac682405a3bab1a0901696eac682405a1bab1a09016a6eac682405abbab1a090169eeac6824059fa9ba30091416eac6824059d80000c8e6a042505bab1a090166e15ad739cd44ece729d9ce729c9d9ce40674532012c1d9d14c804b172acea86420587d739ce6b9138674532012bfc4e2b5ca727673513804ead6b94e4ecd6a273b22990095eeec8a6402577bb22990095e69c009c9cce8a6402563b3aa1908158ecea864205578000542a56a273b229900956f1764532012acd382a272746b10c8c9cd518048a9b32369636963696320c9a64d735460122a7c1a641934cb32c6d2d2d532ab62646c6d2c6c6464e6a8c0245459939aa300915260e6a8c02453db9aa300914fee6a8c02454199190646d2c6d2c6d2c641939aa3009150e640027192d191b27274b1b4b1927273d192d3ab1a09014e6eac68240537a73d1927270644b1b274b0649cd899271b4b1b27192d193ab1a09014ce9c9cf4f4b49c64191b27274b1b4b1927273ab1a09014c664eac6824052f82709c64191b27274b1b4b19272754cab9ca734c938da58d938c8321393804e320c8d9393a58da58c9393b2659ce53b264641964cb5b9320032320c8000c8c832c99339320caa655ce735,638)) (by decide) (by decide +kernel)
theorem gq8_280 : Span (ParentOK 7 q7 q8 2590 allPart) 280 286 := generate_ok (last:=819) (k:=6) (r:=(0x14e320c84e4e6743052131dc6743502132fcc9393832a954ea9927009c641909c9c02719064272733a1829098be33a1a8109916649c9c19009ccea8642062b8d7634501231ddd8d50408c777643502131de2ec8a640263bb5b17653412031dcab5b58d62d7635410231cdd914c804c737634501231add90d4084c6b7643502131bc7635410231add94d0480c6f7653412031ac7645320131ac76435021319dd94d0480c67076354102316dd8d14048c5f76354102317dd90d4084c5f76453201316dd914c804c5f76435021314dd8d14048c5776435021315dd94d0480c5f076354102315dd94d0480c5376534120315dd914c804c5700c9385859d914c804c4b4e320c84e4e6743502130ed9d4d0480c3b6754321030cc4e7645320130fdd914c804c377645320130ed38013939d914c804c2f0657341202aad38208e62c4a5538ab98312154e14e4e0ba03190a984e8ce60a42553853939d458c810c272ab398a10154e12a73ab09920184e14e4e76453201309c657341202a9c314e8d4a9d58b882992318369ce08264ca609ba03190a9836e80c642a611a738a819321826ea2c6408611ba8b19021836e20a648c60ba7273a03190a983eea2c640860fbab0992018469ce20a648c60fbb22990098463a03190a982e9c9ce8c064a2609bb229900983eec8a640260dba8b1902182e9c9c3ab0992018263b229900982e270059d14c804bdf675432102f7c31c85b12e6ad2d635cb476453201301dd914c804c03764532012fedd914c804bff001d914c804bf31d914c804bef00674532012ead9d50c840babce739ce739ce739ce739,760)) (by decide) (by decide +kernel)
theorem gq8_286 : Span (ParentOK 7 q7 q8 2590 allPart) 286 326 := generate_ok (last:=942) (k:=40) (r:=(0x2000150a9546753120378ea06739cc631cd6b5ad6318c41d914c480e777645312039bdd914c480e737645312039ac01d914c480e6702351d914c480e570c855d90075f76453120393dd914c480e538bb2298901c9718854ad48c626739ce739ce739cc6a19ce422640ae4000025a581a58018018060dd950840187006ccb034b034b4b641b20d5a83463113a5a5a5938013938129c04b27274b4b4b09c9d9ca7394e889d2c0d2c9d906ce419381b39001b227000253995d0c840d7f06a998835413b39c800e8ca60426afc626420e8ca2e7bab218901abf532017564173eb18c631886204eca82e7e7318c6318d6b5ad6b18c622766394ece6b14e4e8c62118d44e2209d2d2d2c9c091393a314a702659393a5a5a5b29c9d5aa6314e8b990b2a01a4e5c552d2c5c557574549c5d3455345c54e642ca8069594a938ba58aa58a938b82a48549d10b8aa5a58b8ab252a4e2ec95444e0c85c54190bb2a00c6e05c555a809c64eca6824067b89cd4e321632164e4e167653412033cc324e4e1a32ba1aba4eba324e4e16327653412033bc584e0324e76534120338c324e1616138c868c86939386aeae938c858c859393859d94d0480cdb0c93939d94d0480cd73276534120334c138,819)) (by decide) (by decide +kernel)
theorem gq8_326 : Span (ParentOK 7 q7 q8 2590 allPart) 326 355 := generate_ok (last:=1089) (k:=29) (r:=(0x2ec64a82088180ec64a8208758ec64a820879bb192a0821ceec64a82087183b192a0821beec64a82086d800a6e8c24048fbb192a0821aeec64a820865b3992a00a10ece64a82084180ec64a820863bb192a08218790053764210244dacea86402843b3aa190821079aa700274b4b4b27002727118a7012c9c9d2d2d2c27270648a7459cc9504106b1d8c9504107706c803659d50c84106b06c83672274b034b2700d9019381b3925a5a5a580000cbb192a08206e9d2c0d2c9c033b192a082066032703025a0c9883441a351d5908c41027018abab21188203e0d5a83541ab5320d9c83641b39a83541ab506ad6a441995d08c40ed70018baba06baba06ba06baba1a0c6c4a2e0826db22b88191ece0ccae8462076783673506a8336a0d5ad5acea86420801e41b396833720d506ad48c41b35c835620d1068d4220ccea864207f59906cc41aa0d1a80066b5ad6b58d4ae41aa003033aa19081eef9c80190bb02290661b930a8209b664ec2a081f7b5519c40c8f6f567423013b1d59d08c40ec3ad6a1893b02a03cf96b3aa19081eaf9ce739ad6b56b6b5ad4138756432013e7c4e756432013e6d29756432013e5d393aaace8642074ba5384a44e4e657432013a5f291393ab54d6a9d51cc859500f7b4e732165403e2dcc859500f834a75d5d5d5d27275d5d5d273990b2a01f0ee642ca807bfa44e4e195d0c840e6b489c9c352553aa9c67227009c045393a318a719cc5393b31cd5393ab5ac629d11399d50c840f4fce53b394e5393b39a819ce739cd6b5ac6a2706538ae44e4ead6a27009c1913938ad40ce44e2b91380138ce44e883653b20d5883270346a4620c19ce4764531203b3dd914c480ec7764531203b2dd914c480ec3008d6246a67398c6318c6b5ad6b58c631,942)) (by decide) (by decide +kernel)
theorem gq8_355 : Span (ParentOK 7 q7 q8 2590 allPart) 355 371 := generate_ok (last:=1243) (k:=16) (r:=(0x1732165404d8dd914c481367764531204daca09235732165404d1dcc49914135f731264504d3dcc8595013536b990b2a026bee624c8a09a9b990b2a0269ed764531204d7c1cc859501357371264504a5cdc8595012971cc49914134b732165404d2daec8a62409a7bb22989026a6ce8a624094bbb2298902696d6833aa1908252e35a67390d85d0814b973312318e4000054761032445c547610234c3c0032ce8a624096599ce7233aa1908258f9ce735ad6aeac8460297795c95ad7351d5908c052e31d5908c052df1d5908c052d7756423014b6eaeac84602969bab21180a59f5ad5d5908c052cba8190ce7392b5ae6b5ad6aeac84620961824756423104ade246a3ab21188255e03ab21188253eeac84620951bab211882536eac8462094bbab211882526eac84620943d5d5908c4128f756423104a2ea00019c8eac8462093fd4cd4ad6a46b901d590c8052671d590c80526375643201497eaeac8640292dbab21900a4af575643201494eaeac86402927d40c864ce4ae6b9ad735ab59d14c481247ce5acea86420923e72dce739ce4339c99ce735ae735067453120486cc833aa19082427967453120475d9d50c8411cfce73900c8572ce8a62408edd735cd40001a0cea864208db99a80642b92b5ae6a3b2298902386ec8a62408ddbb229890237eec8a62408db803b2298902366448d476453120469e2ec8a62408d1e42b98d7318d40000002a273b192a0822c60c996064e0696960193818483453a20327033520d2c9d2c0d54e6c5d8c950411534e9606964e019d8c9504114f0193818139d8c95041147067632541044fe5819381a5a58064e061d8c9504113b061384e01b20327036722700c2700c00c9c0c09c0364064e06ce4064e06ce41aa9d5,1089)) (by decide) (by decide +kernel)
theorem gq8_371 : Span (ParentOK 7 q7 q8 2590 allPart) 371 380 := generate_ok (last:=1319) (k:=9) (r:=(0x89d906ca7641b39064e06ce46745102351fd9d1440c947b0600199d50c841477c83641ab513804e2b5ca72756b51d91440c94678bb22881928deec8a2064a358158918c6a2700c2700d5019381ab51d5908c05447129115d880c515f27536041309cdd894500c2746753120457d2eac84602a1fa535367524102a7d318a6212bb1a00953f96b5318c5b5aa5b11d5908c054371d5908c054331d5908c0542b7564230150bdd5908c0542375642301509dd5908c0541f75642301503dd5908c0541375642301505dd5908c0541b75642301502c00000756423014ffdd5908c0540301d5908c053f71d5908c053f31c84d51813e7731264504f9dcc8595013e72ba32899027d6e8ac24609f795d1944c813ef2a5d51884c13ef756423104facaeac846209f7952ea8c42609f39531764531204fbc2854bb22989027ce58b4aa5b1732165404f4dc48d15813df713246504f7dcc8595013e3713246504f3dc84d51813df731264504f8dc8c559013df723156404f3dd15848c13df754621304f7dd51884c13d7754621304f8dd15848c13db754621304f6dc84d51813e3731264504f7dcc8595013df732165404f3dd1944c813df764531204f8dd1944c813db764531204f7dd914c4813d7764531204f6c756423104f7dd5908c413db00746513204f3dd5908c413cf06b4b1c97256e6a9cb5318c623b2298902786ec8a62409ddbb229890277eec8a62409db803b229890276603b229890274e19ce739ce739ce739ce739ce4674531204bbcdc994410b97cb3aa1908267f5cd73500dc994410b77372615042d1c032756014284c00372651042cfc376215402ccdad674531204b5d9d14c4812ffce72d675432104bed9d50c8412d3ce72dce739,1243)) (by decide) (by decide +kernel)
theorem gq8_380 : Span (ParentOK 7 q7 q8 2590 allPart) 380 416 := generate_ok (last:=1520) (k:=36) (r:=(0x4028199d50c8417b7c850364281aa0c555720a83254e4e4555ad4aaae4050301533aa19082eef92a8c7255902a00a80a8159d0c0856872a567432105a0c2a675432105d9f2559ce4ab2555ad4aab52aad4ad6b9ae6b5abab1a100aee60eac68402bb58eac68402bb3d6b5756342015d8eaeac68402bafd6b50339ce739cd6b5ad6b5ad6a153ab1a1082eaed2a221555d58d084174f0a81d58d08417432a756342105cdea54eac68420b9fbab1a1082e76eac68420b9995542a02a321564a8abab1a1082e565550aab5895c911d590c80571b1d590c805717756432015c4eaeac86402b87c631aab3a18902caf503318c595d0c085657ce6b5ad6b58c63532559ce4aab52ace6a5552254cea86420b7fe72559c9546392ac806739ae735cd6b502a00a8c95110aaa05465d58d08056c70ae5d58d08416bf0a80895c81500e40ce5906c83672e400c0e40ce40300c0390339641b20d9cd41aa0ce4e40d5ad4a83640060a83150601aa0036406c83673506a8356a0d5ad4000000054762130420c109d584c094700042765310250f39c99ae6b5cd6351c875643120576c1d590c4815d372727275643120572dd590c4815cf75643120571dd590c4815c3abab218902b7e39393900197564312056ec1c9c9cab5ad4720062e9c819cae81ae81aeae8720672018060018067272062b50c83673906ce41b20d9cb900364720672a83641ab972001c9c9c8ce739cb91906c8541b200390eac86240a9983900315c8503548850332ba19082a2e0559cb90572e41502706420aec89e59629c9d92e729c9d56a6314e889c027002727009c065393b39ce5393b39ce729d94e0188832703441380613ae81aeae819381aeae93806191d440c9113064e06647510324c1c019381995d0c8412f365743210441c1aa9d5,1319)) (by decide) (by decide +kernel)
theorem gq8_416 : Span (ParentOK 7 q7 q8 2590 allPart) 416 434 := generate_ok (last:=1672) (k:=18) (r:=(0x8eac68420d0d833ab1a108342e0300c0eac68420d058030eac68420cffbab1a10833e60ceac68420cf7bab1a10833f60ceac68420cfb833ab1a10833d6eac68420cf380300300c00300ceac68420cedd418cd5d19484c19d775643120675c074652130671dd15848c19cb74652130672dd19484c19c375461320672dd590c4819c775643120672dd590c4819c37546132066ddd15848c19bf8baa30990337f57546132066edd9148c419cb01d19484c19bf7645231066de2ec8a4620cdfbb229188337797564312066fc0ae48c6a6720d9ce41b3906c8367233a29188332e036467543210664c1b3906c8367200364a8366a0d906ae40000339ce7245d9148c4196306c9506cc41a20d5c80000015c8ec8a4620c91bb229188324e0cec8a4620c8f8030033b229188322e0c0540153939154b4b3b153b1503915390540540e454e52c552ced92aab945ca58a9d9d82a72722a00a80a9c9c8aa5a59d8a9d8a81c8a9c82a002819c8281a5818a9d8281b20c54e40c559cb94b05033b0140ce4140c0315005033905034b03153b05036418a9c818ab390a9c9c8a832559720a802a72722a00a80a9c9c8a8325592a0722a72c9567200c12d2c0d2c00c00c03000312c0d2c0d2d2c0300c00c191ca582819dae82819c8281a6818a9e80a06720a0696062a760a06018a9c818a81c80a06c8140ce4140d9062ac92c552d2c15015064ab2e52cec0cec39033900c0300140ce4140ccae86420bd1831532ba19082d36e40503174140ce4140d740c5574050339050332ba19082f1e0c54cae86420b4585035418a9c818aab5,1520)) (by decide) (by decide +kernel)
theorem gq8_434 : Span (ParentOK 7 q7 q8 2590 allPart) 434 440 := generate_ok (last:=1776) (k:=6) (r:=(0x23921b2883776e6a4c820ddd833992a3083766e8c4a620ddd833a131a8837660ce84c6a20ddba5d58d0841bbb06753624106edc19d4d89041bb34833ab1a108376e9680cec8a4620ddb830906764523106ecd31062ad8b992a3083756e84c6a20dd5ba131a88375e0ce486ca20dd1ba9b1208375eea6c4820dd58339a932083746eac68420dd7833a131a88374e0cea6c4820dd3b992a308373eec8a4620dd780ce64a8c20dd3bb22918837560ce8c4a620dd1833b229188374ee84c6a20dcf80c033ab1a1083746ea6c4820dcf830ec8a4620dcf800d9c83641b39a83641ab506ae6a003000c00c0300036720d906ce720d906ce41b39cbb22918836be03b22918836a798e729339cd5b9cc6a3b229188368eec8a4620da5bb2291883686ec8a4620d9f800ec8a4620d9bbb229188366603b229188365603b229188363f9ce739339ce739ce72541b310688357200305418a8300d5001b203641b39a83641ab906ae6a0033a29180b4b710c800000000033a29180b45ece8a4620d15864067543201689d9d50c841a23ce739c8eac68240d31bab1a09034ceeac68240d2f80572eac68240d2b8eac68240d2983ab1a0903496eac68240d1bbab1a0903476eac68240d19bab1a0903486eac68240d23bab1a090347eeac68240d17d5d58d0481a2b000032eac68240d13856b5cd735,1672)) (by decide) (by decide +kernel)
theorem gq8_440 : Span (ParentOK 7 q7 q8 2590 allPart) 440 456 := generate_ok (last:=1988) (k:=16) (r:=(0x2066318b3aa19083c879ce6b9ae6b18c6a00000000190cb3aa19083c2f9ce739ce739ce721504286eca0dab95050a99d50c841e032a3215642a8d40a802a02a00a80a80a802a6754321076dca8c85590ab390a9c9c8a8c85592aae5c8a9caa555ab90540153939150054054e4e454642ac95672e454e592ace4727272001219727272ad63572001c9c9c80007272720000cb9393919ce47272722b9ae6ae40eac86402ec58eac86402ec3b939393ab21900bb0757564320175feaeac86402ebdd47272720c99c95cb939395735a854e4e4540150e41505d153939155d5d5d155d054e4e4540150540e454e41532ba190834decae86420c3581533aa19083a579c95672559ce4ab2e40672e4e4e59ce739cb9054015393915190ab2e415190a9c9c8a99d50c841cebcb3aa1908395e55900c85725735cd40a802a02a00a99d50c841c8f720a8c854e4e4555cd4aaae400393939015ad620d106ae5d9148c41c8b0188834419d9148c41c837645231071fea0c0354068c6a03641b39068c620d5ad623b22918838deec8a4620e39833b22918838d600c00cec8a4620e318303b22918838b6030ec8a4620e29833b22918838960cec8a4620e27bb229188388e0300c00c3b229188387e3ab1a090387603ab1a0903856eac68240e17bab1a090384e00eac68240e0f8eac68240e0bbab1a0903836eac68240e09d5ad75634120703ea8cea4620c7bb400d5d850818f7ce6318d6b56c5d58d0481c0b1d58d0481c070756341206ffdd58d0481beb756341206fbdd58d0481be7756341206fddd58d0481bfb756341206fcdd58d0481be3756341206f6dd58d0481bdf00000756341206f5c1d58d0481bcf756341206f1dd58d0481bcb00,1776)) (by decide) (by decide +kernel)
theorem gq8_456 : Span (ParentOK 7 q7 q8 2590 allPart) 456 467 := generate_ok (last:=2139) (k:=11) (r:=(0x239033900d906ce6a0d906727206ae6ae400c0e40ce40300c039033900d906ce406c8339390367395672727215958158072727267543201835d9d50c8420d3ce5c95856561c9c9c800159c9c9c8565605601c9c9c99d50c80609367543210823f3976452310839c076452310836dd9148c420cf8bb22918841aeec8a4621069e402b9231a8ec8a462105fbb2291884186ec8a462105dbb229188416e003b229188415eec8a462105580ec8a462105180ec8a462104bbb2291884116ec8a4621043bb2291884126ec8a4621047e400c867239033900c03000c03393903055c80181c819c80601807206720180600180672720601c95806561c819c99d50c84200306c836723b2291883ffeec8a4621001836401b203641b3972001c9c9c800cb92b3b2291883f9e0cac39033900cec8a4620fe38300e4e518d47272721d590c805fb31d590c805faf09d19440cceb756432017eaea4eac8602671b939395559d0c481c83ad427654310338f2e4e4e4cae86042e41e739ad6ae55720756432017e7c756432017e6dc9c9c9d590c805f97756432017e3dd590c805f93756432017e1dd590c805f8b756432017e0c7272720001d590c805f7b1c9c9c9d590c805f7701c865743210642dc850d941f5b2a72722a721436507d7ca1510ba1b2831fe557574e454e5745575745415c8a9c82a64527130707d95d0c8418ff0aaae5572721436507d0ca9c850d941f53721436507ceee8a9c9c8aaeaeae8aae9c850d941f4b2a72722a1c850d941f3f0a82a0722a720a802a72722a675432107c3f2cea86420f239564ab39722a72c95672e4150054e4e45401501539391533aa19083d8f967543210786cab2559cb9153964ab39,1988)) (by decide) (by decide +kernel)
theorem gq8_467 : Span (ParentOK 7 q7 q8 2590 allPart) 467 480 := generate_ok (last:=2250) (k:=13) (r:=(0x11c9c9c9d590c48232302b9721d590c4823130756431208c2dc9c9c9d590c482303756431208c1dd590c4822ff756431208beeaeac8624117b8e4e4e40066b9ab9393956b5aa739032900c9c0c0a49c0309ce40ca5740c9c0d75749ce40ca4032703000c9c0ce4a40c2755c801b39720672a83641ab9524e0139c949484e4ece7227541b2e43ab2189045560a49c030a49c572645c5401d2b2b3939393a329098451674ace8ca4261143bab21890451674eac86241143b944159ca35567272723a5656746521308a0ce958e9d590c4822833a7272727546132089fce9d15848c227b7546132089ec56567272727645231089fdd19484c227b567645231089ec7564312089ec721c958e95958e9c9c9c8e9d15848c22733a7546132089cce9d5184c8226f567272727465213089cd5959d9148c422737645231089bd59d590c48227307272721d5184c8226776452310899c0195819c9c81a2ad906ae5ca2ace40ce4ec8a462112f832b033b22918844b6ac0300ce4e40c3b22918844a600cac0ce4e40d956c83672e59725676452310892c1958720672019d9148c42243060567206727645231088ec195819d9148c4223756018067272061d9148c4222f1d590c48222b0727272231a8e4e4e4eac8624110d80eac862411078eac86241103bab218904416eac86241101b939393ab2189043ff57564312087eea03939390672572e55721d590c4821ef075643120879dc9c9c9d590c4821df75643120878dd590c4821db75643120875dd590c4821cf75643120874c72727200075643120872c1c9c9c87564312086fc0067206056720672019581856ba065a06727206ba5aba0195819c9c818560181c872560195969c819cae819681ae96959c819c806560615806019c9c8180,2139)) (by decide) (by decide +kernel)
theorem gq8_480 : Span (ParentOK 7 q7 q8 2590 allPart) 480 494 := generate_ok (last:=2401) (k:=14) (r:=(0x2033ab211884afe0c0eac846212bb80c00ceac846212b58303ab211884ac60ceac846212ad833ab211884abeeac846212ab833ab211884aa7547562310863c0601801847653210863f20d5ad6a3ab211884a96030eac8462129fbab211884a860ceac8462129dbab211884a6e0ceac84621297833ab211884a66eac8462129580300300c0033ab211884a460c00c3ab211884a2e0503005033905033a1b29084a160c54e86ca42128185035d03153903155d5d050300c54e40c543418a872ab93a1b290849fe140ce86ca42127bdd05033905035d03155d0140ce4140c03153a1b290849e6140c031539031500140ce4140d9062ac85035418a9c818aab9720281802819c82818062a00a06720a06c831564281b20c54e40c559c854054192ac9566b92ace4aab902a00a80a802a02a02a0c9564ab39c95672559c8e40ce40300c00300ce4e40d9ce5c80181c819c806018072067201806001806727206ce7352a72722a2b92acb93ab10a18483e54152a72722a75621430904eaeac4286120b953ab10a18481e15393915064ab2555ab9153964aab975642310902c06006756423108ffc180756423108fcc061d5908c423e7756423108fac19d5908c423e3756423108f7c19d5908c423d706756423108f6dd5908c423d3006006018006756423108f2c18018ae40a06720a06018a87202818ba0a06720a06ba062aba02819c82818062a02818062a72062a000a06ce4281b2140d9062acb905401539391567392acb90140d9a85033905035418ab205401501515c9565c80181c819c80601813aa0d9a832703572273ab2081946660c275419d59040ca32fa83270355d59040ca32b4e01b20327036735064e06ad41aa9d5,2250)) (by decide) (by decide +kernel)
theorem gq8_494 : Span (ParentOK 7 q7 q8 2590 allPart) 494 505 := generate_ok (last:=2546) (k:=11) (r:=(0x418a80a06018a9e818aa5a5818a9d58d08427bf7a756342109eec18a825aa05033d05034b03154b05033ab1a1084f660c54f40c54eac684213d7bd050300c5403154b4b03150eac684213d38f52c140d2ceac684213d185033d05033ab1a1084f3e0c54f405030140d2c0c552c140c03153ab1a1084f2e0c5400327030034b274b03653ab94e01896064e06969601938180184e0064e06006964e9606ca7672274b034b2700c00c9c0c09c0312c0c9c0d2d2c03270300309c050300c54eac68421391831500140ceac6842138b850300c5405033ab1a1084e1e0c54eac6842138383153ab1a1084e16eac68421381850300c5403150031515cbab1a1084df605030eac6842137985033ab1a1084dd6140ceac6842137783153ab1a1084dce05030140c03150140c03153ab1a1084dbe0c540140c5c0c540705030140c5c0c552c140c5c0c55740c549d34140c5c0c540315274b031527001c140d2c1c140d74140c5c0c55341c140c05031703154b050317031500c549c171501527174b154b15271764ab392a4ec85c552d2c5c540549c5c1505c540549c5d2c552c549c5d92ace4a93b29c030032703000c9c0c541b29d913806138060064e0604e01801938180064e06006ca7640a060281a5818aa582818062a018a80960a0696028180a06018a8028180a0696062a960a06018a8062a0038281a5838281b2140c5c0c5590b8a80b8a80a938bb255913a581a5938060064e0602aad5c8a9cb2555cbab10a184b7654e4e4543ab10a184b6e150555ab915393ab10a184b665557562143096bca81c8a9cb2559cd4aaae55727562143096aca81d58850c25972a72722a75621430967dd58850c259375621430968ca9d58850c259b0a9c9c8a802a0a9d58850c258f75621430961dc8a9c82a0,2401)) (by decide) (by decide +kernel)
theorem gq8_505 : Span (ParentOK 7 q7 q8 2590 allPart) 505 510 := generate_ok (last:=2590) (k:=5) (r:=(0x1018a939ca5ae80a062e062a52062a4e76062a4e729a062a4e72960382818c82818b818a9582818b818a94818a939e82818b818a94818a939d818a939c8120e0a06360e0a06320a062e062a5a0e0a06320a062e062a560a062e062a52062a4e018a939c80a062e062a52062a4e018a939cae818a939c80382818c82818b818a80a062e062a52062a4eba0a062e062a52062a4e018a939c8120e0a060382818c82818b818aae8382818c82818b818a80a062e062a52062a4e02818b818a8062a4e96062a4e00e0a0602818b818aa582818b818a8062a4e02818b818a8062a4e96062a4e0038281a583828180a062e062a03828180a062e062a960a062e062a018a93802819c8281a5818a9d82818062a72062a072960a067602819c82818062a00a06720a0696062a760a06018a9c818a814939d8195939c81948064e060,2546)) (by decide) (by decide +kernel)
theorem okGq8_0 : Span (ParentOK 7 q7 q8 2590 allPart) 0 510 := (join (join (join (join gq8_0 gq8_40) (join gq8_80 (join gq8_120 gq8_160))) (join (join gq8_184 (join gq8_207 gq8_238)) (join gq8_266 (join gq8_280 gq8_286)))) (join (join (join gq8_326 (join gq8_355 gq8_371)) (join gq8_380 (join gq8_416 gq8_434))) (join (join gq8_440 (join gq8_456 gq8_467)) (join gq8_480 (join gq8_494 gq8_505)))))
theorem t1 : Tower 1 (reps 1 q1 1) := tower_one _
theorem t2 : Tower 2 (reps 2 q2 2) := next_tower t1 (closed_all (by decide) okGq2_0)
theorem t3 : Tower 3 (reps 3 q3 4) := next_tower t2 (closed_all (by decide) okGq3_0)
theorem t4 : Tower 4 (reps 4 q4 11) := next_tower t3 (closed_all (by decide) okGq4_0)
theorem t5 : Tower 5 (reps 5 q5 34) := next_tower t4 (closed_all (by decide) okGq5_0)
theorem t6 : Tower 6 (reps 6 q6 122) := next_tower t5 (closed_all (by decide) okGq6_0)
theorem t7 : Tower 7 (reps 7 q7 510) := next_tower t6 (closed_all (by decide) okGq7_0)
theorem pq5_0 : Span (Certified 5 q5) 0 34 := batch_ok (n:=34) (c:=0x1004123052431054231053412054413205342105243105412305443120523410532410542130543) (by decide) (by decide +kernel)
theorem okq5_0 : Span (Certified 5 q5) 0 34 := pq5_0
theorem pq6_0 : Span (Certified 6 q6) 0 70 := batch_ok (n:=70) (c:=0x1) (by decide) (by decide +kernel)
theorem pq6_70 : Span (Certified 6 q6) 70 122 := batch_ok (n:=52) (c:=0x266a82482400a03f01253410635412064325106513240654213065451320634251065341206541230642531065542310634152064351206524130645321065421530625431065143206542310641253065534210641523062453106415230654312065425130623541065432106521340635142065342510653214065413206342510645312065700320514635012462301551352046213045523104532105530251462503146351204652001503254013250531426410355154025540132515302541053261540250314555200213540631542063425106435210641) (by decide) (by decide +kernel)
theorem okq6_0 : Span (Certified 6 q6) 0 122 := (join pq6_0 pq6_70)
theorem pq7_0 : Span (Certified 7 q7) 0 70 := batch_ok (n:=70) (c:=0x1) (by decide) (by decide +kernel)
theorem pq7_70 : Span (Certified 7 q7) 70 140 := batch_ok (n:=70) (c:=0x10045312063625425641064621306365410651) (by decide) (by decide +kernel)
theorem pq7_140 : Span (Certified 7 q7) 140 210 := batch_ok (n:=70) (c:=0x10036451064265310742654312044635120751) (by decide) (by decide +kernel)
theorem pq7_210 : Span (Certified 7 q7) 210 280 := batch_ok (n:=70) (c:=0x10024301665024655210436250316653120467510005244056431602531560342166035464021561) (by decide) (by decide +kernel)
theorem pq7_280 : Span (Certified 7 q7) 280 350 := batch_ok (n:=70) (c:=0x154413260100503caa2110b0080281d58d0cc54840140d6c644a2200806704312540626431063615240734621562453610751003651240736204213465624351061352640751) (by decide) (by decide +kernel)
theorem pq7_350 : Span (Certified 7 q7) 350 420 := batch_ok (n:=70) (c:=0x100102546632140567013255302146613045665100460231640254036540563154032150645216640632164025403654056415254603170231462005123046731205661054445103267314026651) (by decide) (by decide +kernel)
theorem pq7_420 : Span (Certified 7 q7) 420 490 := batch_ok (n:=70) (c:=0x913219a8a0000b01f8054c108580c9905914188c5cd950085c14d900919459918814581098c594d808591580c5908c1598114c85980d5054188c54d881145d08159558c1085d1814c85d80994c59140c858108d95518085918c145810994c5d819145508c1945c114d885d008c54d40994c159085d9019455080d940d50858d88145914188c5c1194c85d9800d504099d08c4159c5500c99080c559cd410499d514480d9d4c50099d14048d9d0054c9940c5099d4801080d5404c9950540d988104d9814491990048d5990048d9809150144c9980904d98840d519c500d55894405910880540ec4482c626a0600c0756431530320150371218a989b00281b55449088ccd80180ce0a820a64c260c8ac0c2a64c028a82c6084c26c804cc2608aa208c64c0a2c64c028480c826ac2c06a84ec40004628ac2806ca84206ace246a08ce62048acea20008a642c80c62a6048cac6c8a042e0ca606482ac8ac0642e08a62a806c86ca042c048280c846acc40008426ac60284cc62a04cc82046ace80642acea2000a264cc406aca08246a0a28ca0248884026acec2406aa4026842a08cc0846acc820aca06284ccc4002804860a284c620c84c602caa0c26aa2ac804cc6208cac2c804a2c0a82a064a06284a6ac0284ec462c68848a0200c079010246424051360152366503146602144521036660231566052413605214660124440236551036562) (by decide) (by decide +kernel)
theorem pq7_490 : Span (Certified 7 q7) 490 508 := batch_ok (n:=18) (c:=0x2000426a8c648a02ce4a062cc46028a42a680ce682a40cec6204a8c462a0cc68402cc246a08c608a42ce482a60cec60248a6408a2ce6a0428c4a062cc64a280ce48a620cec0246a8c4620ca60a842ce406a28c682a40ce4a0862cec0642a8c6240ca4a0682ce64a028c26a840ce6a2084cecaa86a44c2802a07e3452634111200603eb12a1988a0100301ec0d584090dc549810dc85900d89404d49054198085194dd85480d4905814dd404919898050d8558810dc118494dd81485198589410dc81850d8049194dc55880d890054d9818494d8990054dc50980d854090d85009598841590dd809054d88184d49405198581490dd588410dc855900dd8490159891804d8054990dc50094d885814d8099450dd894410d9458090dc49900d899404d81485198090594dd9c0008519440d594c5409180494d180c90559c4c94119d84814d184c11941449198408d544c10959c050c959d850d41994c40919c0c94519c049104c095981448d1985015954c40919c5408d180c49198548d019cc04955804c95440d0959c54c114090559848d4119c084d19994004090d48145948500d5850c9419c8c411980d44919d8804d544901948d04158480d1988c54119c9054c19d898c4d48c50000980f8ca64a606802a07a4135631350200603cb0922181a8180b01d94c4d849100140eac44464a622800c07306301255320614626310463051246152360473162056631206530152462361504732610563062146135204662000125653241056704324240315641203660513466640512367302565032415051346604125660243156200012345051423671430653102566130425612056561306432140567012436610254140325613420567620021503526104361024351256036142605620416566210435260155162403612065520561437142503662) (by decide) (by decide +kernel)
theorem pq7_508 : Span (Certified 7 q7) 508 510 := batch_ok (n:=2) (c:=0x2aa28c66482400c07f5404633241201603f291a0a31a0900301f58d1148c44080180f6c826a46482400c0773413526120050378a3199209002817d4c50c904801407e106ac2840ec2468a0e8c4a620ec62a480e64c8a20eac68240ecca64280e84ac620ea2c4860e62c8a40ea6c8240ec468a20eca264c80e4a6c820ec684a20ea82c460e68ac240eca62480ec4ca8620ea246c80eac28460ec284a60ec624a80e4c86a20ecc24a680eac48260ea26c840e68c2a40ec46a820e8ac6420ecc864a20ec2648a0e6c82a40e86ac420ea62c480e6ca8240eccaa86c46240002c07e6235532140100603eb1a11aa8880281ed88c9108d4440180eec46846a2200a06f05324105406312572341605736402157134620574261035763421056234061573641025731420664032615746213057624301661324056360412574361025732064157462130576231406646210357306421574361025716342057231405662304156431206641026357162430574632105731604257631240564320615741230663624105720346157401362576412035613240662643105712634057423061573641025767) (by decide) (by decide +kernel)
theorem okq7_0 : Span (Certified 7 q7) 0 510 := (join (join (join pq7_0 pq7_70) (join pq7_140 pq7_210)) (join (join pq7_280 pq7_350) (join pq7_420 (join pq7_490 pq7_508))))
theorem pq8_0 : Span (Certified 8 q8) 0 128 := batch_ok (n:=128) (c:=0x1004065376620137656210477254145306754520316610020413562103756037456206741358267362104566100410275612740358602546137441035540673125861002657314082530474654476210635210537641561005763106541723664231066417206675345420461) (by decide) (by decide +kernel)
theorem pq8_128 : Span (Certified 8 q8) 128 256 := batch_ok (n:=128) (c:=0x100216305772405316745302677201367624014457361006201357761205477163047631245510574036245610025673017247531664203162047556735464014610024765107357620646510531247531264063573610064103527170456375710256753414567027130462661) (by decide) (by decide +kernel)
theorem pq8_256 : Span (Certified 8 q8) 256 384 := batch_ok (n:=128) (c:=0x1005306426435671274710655743102703124576361003510427756031553124677654027654603760123610071035467021765037215670135450243513724676100013544031276712054661753653042766102457661) (by decide) (by decide +kernel)
theorem pq8_384 : Span (Certified 8 q8) 384 512 := batch_ok (n:=128) (c:=0x100342105678150465130246656733012752043157761002051346783065753104676401242057403421567610030156765134751042655031247720564340216776100603475304215773104755026752650134702156561) (by decide) (by decide +kernel)
theorem pq8_512 : Span (Certified 8 q8) 512 640 := batch_ok (n:=128) (c:=0x1005243067731205764201653501276043165253046776100105346771203466042542401752061357760312577610052043677421367626103577205321350477243016661001240366531024774352676104365130526771205756100360215501247605263466243017753047560253177610030426765024754302167705316534012577013526661002013476506213478250442604425301677612035776100612047610625761305247760213577261034605344610006134120535620475603425770125347701624505737052135610475043575062435613502478025740621472003401256203655403175624357612657542013677610034026766257421036564315751240365731024766100342017670317455210366257642431566021574661) (by decide) (by decide +kernel)
theorem pq8_640 : Span (Certified 8 q8) 640 768 := batch_ok (n:=128) (c:=0x4001094d51d44819d19c804dc055911d484d8109d94dd840144119d80d09599084d59dc084d1984095d454c11d98400494d19dc900c559098d5d918c085dd0c41144099d98400d19d481c98dd441cd9c9018c49504dc9018d188559840094410d9c9c40d19d4c4811a0d4919485d9080c55d9840184d095dc4900d58c08591dcc411d5895d040990d5d840084d19d880d4598d095d484119d8c109855e094c4158400804dd98494c119c90c41d9c10855d8d5cc5480d19d850dc9458080541e4e4a66280c0402c0ba64413152201503b19a939203010088380ed0dcccd4880441806e0aa62ce80e2eac840ea6ec480e42608a42e68ce2c4ae8610c4ace260eaec8420ea6e840c8ea4c261086ac20c86e24ccc40068024acf02c486ec8ca402ee08c426ae84062cee06a6c2006048c2c0a4ce68e4ec80a6300e4ac2c6e04cac48602ac2e2224286c6a4600e0b901026135601267347302564601735247217056470316756100403175350124774052166520346631026577534261776100205643178521304770216442530177506435240165776100465012603471265061350756440716553042501347527701657437530425071244706126501345046406431752872002504317735021647831047525601763024656034216661005310466524765405317650217510342576843021666100130575431026774035217724016564257502164357610031026761240537725013467164257603435302167761) (by decide) (by decide +kernel)
theorem pq8_768 : Span (Certified 8 q8) 768 896 := batch_ok (n:=128) (c:=0x1003105676502146773265147703232130466510475610046573207123042675130747621564731054653616542327451211007079aa3918a0b0080303a5c8c909448d80401c1cacae4628040002c0da654232715120001706b2a3918a010000b02e9d595094480005816c648acae2a242200e09b45657221100504baa9920b0080281e55489c8c90580401c0eac66484a242200c06b524232722361100703386ba921b084231a90839bb10aa041321b8318ab90318b3922bb2339298841318ab839b1202a1b90ab1a3092b841229bb084313ab11108a81803038dd554cd88805419c6aa4e606402a0ae731151226230060478230a903b3180922bc0981322bc1a9082318b1228a9b203bb32009abbb09812a38b1a103b8931a2bb928822b10a983bb1001a00933229810b3980a93b122b98b3929a03b18ab81234308029a1083b9810baa340a901a339298b29200ba9382289b430801a30a903909a2a9b923083a131b8839893a2b131a8ba0430b9011ab0a0a80b03a9908dc4c540541cc046248ca2e0684ce26e408ae60e24ac6e402c8b02086c4aec2006a842ece86042ec02aeca608a4cc48ea620d06804a2cc2004a620cc680c4eca2486cee4a602a6048aec408a26cf0c20004ea6cc0684a2c426a80ce48a260ed0024aea6804eccc2002086a4cf0048a6cc4208ea4c62a8ee042682a4860cf0c2006024ca60842ac4ec62ac68402ec40ce68ae62e4c08b0c200840cea602a8ec42a680cea4862cee4a602cc62408aeec2008a24cec62084cee2c068ec20486ac26a40cc24a806eec2eaa4c282402a0e60125703162701534685274036724756542013662043516610040356764351266564213775201376402675524301661) (by decide) (by decide +kernel)
theorem pq8_896 : Span (Certified 8 q8) 896 1024 := batch_ok (n:=128) (c:=0x100501476654023764132655740312680123450376661003021467723105765416753165402781032440564610030567523014577210457602314663120567704636100412630578023145620456762367403134012657761004052376730574312046632014756803135214766610050167541256761320466304740132553021465786100460257631405677410565012343120476523067661) (by decide) (by decide +kernel)
theorem pq8_1024 : Span (Certified 8 q8) 1024 1152 := batch_ok (n:=128) (c:=0x100546721073657206326410631475665123740745137620863647210756721407265731073267514085463206315475620030126531465027830467521054764513267714023657610041026560236476036412772105676130455405132678617342615000150792a3120b81018080383c59488c5c140005819cea44c260200a0cd0440157267302145673021547741326537405665013276610040126545130277320415768450365214765231057661002031466204157623104577305126637634501237686100541206773041576230675231046620513762105466610031205765104676126037604513264103266145067661000541253012676031465015745132046780623750543731067545026505412504137503215765106754032657200063215620314762045756214057701326563015477610030126551406760132651320547750214761540367761002045766051325014740123653076404751267130545703124074512670236423057660147401544314057677200645237641302657840123762046556214576103361) (by decide) (by decide +kernel)
theorem pq8_1152 : Span (Certified 8 q8) 1152 1280 := batch_ok (n:=128) (c:=0x1004603257710365761450237745021377401256604136561005041750132566402317645601277412503672036457761003641027703145512304764012566136052773206547761005410376573204675013253047654521366502147676100412565501467640137545023760256136540321678610040237525413067830467501256541205664501327761004102567713046760563401237614502361254603786100021455314067623017502564125640378231054678610030254763620576231046645012367852146763041461002547654710236704125523104661305753021457686100214037573201754684031766237642105420541367610023046762540167745013664125751203654132057761003025416752136763046127723105760145432046766100541206772304754102366540675250136478052135610040136764125067712045760523146703231036457761002306753641027703125550412367802544310645776100521406771302753054652310676321054671402576610054167540326764125037731640257821054661023461) (by decide) (by decide +kernel)
theorem pq8_1280 : Span (Certified 8 q8) 1280 1408 := batch_ok (n:=128) (c:=0x20060482acf0804caec0a264cc84260aee02866420cecc20084062aee6420cec620acec280a880642caf02840cac200806acec4a8260cf046ac82c046288c04aec4208aecc200c46aea8a426cee60428cc4a6208ee4028ca4608aecc20062804ac024a8cee8264cec06c8aec8024c6af00646c200e04628ae62e04cc4206c8ae64ceaae208ca60824acc2002c8ae40e64eca0c624ae80e8246ecc826ca40ea8e6c20ec8ac26e4106ea420c8c6420ca8ec8628ce4a10ae82c6410c4008240acee8c60aec4206cec208a46c2c8a46cac2804eec200624acaa8206cee6408aec4a02cec2640ac8e608c24eec284e6a2c060200c0f1012163045784132566321405773025476105642013647761) (by decide) (by decide +kernel)
theorem pq8_1408 : Span (Certified 8 q8) 1408 1536 := batch_ok (n:=128) (c:=0x10046531535412064657310742375536742064763210761005310476742035664123057731024663214057737636100401375502467641203765324167713056540123567610004235664012376413506773024657750214677031361001035676530675140237601246531240577413205676100204135130675214057620567542103567106423578610050136762140356784201635781233205614770324461003104756732415764120376742056513054321047676100312056774031576412367620364324105772401566610051036763021476310565023145421506773240657761004206576310565241067640321577032155204136776100014236614230577512067612034136504774015676610003156506574024136774057401244415023678012347013657642106763041566024740231550412355067472) (by decide) (by decide +kernel)
theorem pq8_1536 : Span (Certified 8 q8) 1536 1664 := batch_ok (n:=128) (c:=0x2002406aaa280cec82046cee06248a264c0aee20a6c48f0c2eac666a42480400e0f101421057640326763021405367504157501326502415367715174436530002607e29b238a010001b03e1d10889458404c05c174a6c8622280400c0794223516101301601f1888a1b1a9100300f4c4514d8d0080180760e24ac06eea208ceca40c826f02a0846c82406cee20ac648f0c240c6ec80a246cf0208ca46f020a48aac0628eea26048cf0c4eac6a22280006c0f87441115363300605ca888a131980281e48d5190c001045807c4a8222a6c6600c03d42115363300501d8301b3a8b01ba32a920398ba383290ba811b2a33a810b82118ab8212b2a38318b28233990c2b8118b01bab20b8290a18123b3381b28a83a10a8291bb32901b20ba3b0118bab82329ba8210bb82b992338123398b8192b2a0290aab183a0b83a8a1b3a010bba83398b03b2118ba8239b301b290b23010aab8120b291823b3abaa9322000081b03e00558c0851e09004d4c0559d9418c91dcc548119e014851999408518de144191d8c4819d908c159dc10548d949004d9d880049019d804c9195d0540dd8418c958519480de10084d9dd8401018dd44819540c90559e00c51d4118c95804950c40919ddc0c495408d9d419055509580ddd004d9d80508dd84811959c9cc91498809005816c022048c6ee0264ac8e462a0cee0ca428c2406cec482a06eec28444a6c2e0200c0f142225363711006059811009b2b0811bb2b90b8323098322828a203992a81b38923b810a2009b2a8a91832383b2892392839b2389833a8811bab9001380a2900ab1b10a8323020b91b09283b1b823389b1032a39380a31b893832b09031a823389b102b38a38291a00a922b90020289b329081b23c280923b0ab011bb8a101a8a03291bc30a9b921309888900383954dc90984c440801c1c6e488c26222400c0d572446131102006069b92132988890030335c90994c44080181960c02846a02ae6cca408ca08462aeea06e8cc0a426cc0428eae28ac8e4a020406c0f80157324665204137681425036475103672103321504768610005246542031577510236773214067741036540521377610013205510325761403676051246636041257831024677610030467520134063257605136760214405124663014257773104257702144513067603674320146605246505123767200401523678312057651420677140365301247613250666100201675103245506124772513604785204136781230556100012365042516650167503214764205136780257403144705147542036760132550421650314451023677061257672004026137721605551023766012476251403662413057861) (by decide) (by decide +kernel)
theorem pq8_1664 : Span (Certified 8 q8) 1664 1792 := batch_ok (n:=128) (c:=0x5c9118d44c000981f802c80a24eeca0264ee06284a842c06af0640c82af06ac208eec62c04ecc8260aeeac2084ee846a20cf0280a64c6042ac8f0c4008026aec62c048ee0482acc60a24ec46028caf0246a08cec2e686c4a2600a0e901401357606123577410565042740241354615032780215657201575406127614053503156477420565012357603241667200406137610354021537613240567014275032146620564767420375014653770532166102340415650516427721304767200240315673564753205146784132057701244530126776100203575412056623157467531042768124055230147676100203146578421506772041567701324662105354035756100041535423106775120676501423612046577130564776100014740135654215076704234402357675031476021565714023542107660132475680533051245140766035746672003240567703514663560124780231552104676203147661003021576504132678351024673126476405367610324561004203576324106770415366310467646312057803215561000514236721364057840674102342035147753012467861001306476401536770413251246305780215453241067861000213576460575304240153650324156021467640136767013244203576036744150676321046604215506413577720001324521305763605142785302146783204676015365610024031577012465150632770213555301467714023677610001276503215760531466102443240766350465203157673107650214402464230575015327670413576305124677200501426773024676103544062135782041354605123786100201467632601577064213571402356240375621305776100120467613024553106762305146712405377326015776100013575321406770142652046403512467802315530574704267520314660124650537402315553210677304157672001206751240356142306772310576205314672640157761005041676461203775310676104235642150377023146661005312067721037523514067831642057814054103246661000532166041375510675150246602357530146760312457061357601244150324670415376502314678306740123720002146521067504235510354031675231405770246157770461357710234024675215067621405761035403241667200410765135760271605435104261302414074305716428717024306714273016426164055013541407551357602772) (by decide) (by decide +kernel)
theorem pq8_1792 : Span (Certified 8 q8) 1792 1919 := batch_ok (n:=127) (c:=0x10020165760123414053520674045675053241670312457770123567720457510564241603578204135067305421367200240537623016764531067740561237802145660241356100413206771024537714032516054763016553124056786100301457641023663124056402316773542167746305766154756141013026076009a810b3b99202bb1881233180a2a9098233b91b0a2bbb0802281baa0109ab1b2082bbb0211abb8190a3321009b3bb0801882ba890231abc1810a33192033b009922b0a29833bb0800229ba8091aab182bab1900a2bc18210a8123203209bb398322bb0092328109aa9900a2b0211b3b0209bab182bab9000190a3301209b331822bb120298bb8811abb1082a33bb08021009ab020ba0829b3b018923331902bb0322ba8a0192b89822bb009aa00a33a8209202a11b3b811b2092301abc390020289933c10a32bb1900a32b931882bba101b3b09201ab31328a3b0a3101aba0091b3b811b2ab210982bc12009abbb10023182bb20190ab3c1882133010a32bb8298a133c0811aab19202b3208132bb80a99323c2818a33b810a9b3b818922b12a1938b020001303b14c4d0dc8c4801815a0480246cee60284cae60a28ec04c6ea0a2648cf062408caec2aaca8a4622e00c0a70110324657415036770213551362047712640760142356786174513260402000170753a223118a8080303a59115c48000541ac8ae248c060a0200e0d5623371200015067322238911828080383341884dd015a08c15d19cc0509d8c855948104d5dcd440919d8548d1d5058000981f802642a0cee8c4260af0280caec40826ace20648ec6a2048cf0c82064cee624c0aee80642ace6a208ec26a048cf02840caeec40004c8e62eace0482e4c062a0a6eca08ea2aae0648ce80a642ce0e6482c0eca62c4cea062e046e8ccae8042ca08c8a60c482ee0eca2a840ae62ea064c82e8e604cc0ca642c08ec8480ea62ee0ace62ca0642a048ea2c80e64cc8c0ea62e048eca806ac42ee40ce62caec082ca0e64cca608ea0e8c42c0a6482cac84062eea0080ac46ee06a28cc84026acf0a0248cee08264cc6042aecc6a04cec64820caf082604cee802aca80642aee0a6248cec4004206aec40ca26ee4c0a28c6480acee0624c8cc82046af0c2006028caee02a64cca2804cee0426aa26480cee248ca06f0c200a0ce80428cec4620c8c02a648ca2604cc0a6e860824caf0e0a6248c08c46eca028cec640caec2a6048c062aca024ceae46446e2c2802a09e0112406537265301772064176205135510324678504126776145253211700504d8083298bb010a33b02899230a302bb298133b0091a00ab1233a81933b00a99230093228320ba83289a8a102bb0109ab3bb93a9120b028000b03580481944ddc4108d591880d5dcc49015dc0c85198994051dd8400c1055d8d404991e0410995dc08c5198084d545580c91e1844d0d8549c0141c6e4a4226242c6800e0d302310657635047505142660213576423015672046403214767142035635064763210476021465031575231056604265767200051423621065761206476231504771462035782401356761) (by decide) (by decide +kernel)
theorem pq8_1919 : Span (Certified 8 q8) 1919 2047 := batch_ok (n:=128) (c:=0x555c9844c80141ce028ac2640e6e8c20c6284eace8cea640e6ce428a10a6e8420ecae48c62106428ecc8a6240c8ce6a0c64e8ac2106eac28410c4008c6024c8a62cec8a6204ca08246cf064082caf08ca06ecc2002406a8c48c260af06a82cec4026cec0ac648c64208caf0c6a8c24ee20ac648e42806caf04026a8c6408ceca062cecc4006a02c84e0628caee08a6cec62804a206eca8500ae6c24ec2c2e6064684a06c0f871213352400505c9a1138b0a00282740c4900d994c80519e0084d59dc1504c9dc918c15dc4115959140d9448c15980904d5dc805159dc8c4119dc10858d5e1898d51c90040141e2a8e462c080200c0e9023146502784235751304566450123773042166201463578614425735061011607b009b228093c118832bb99020bb03298923b182a0bbb2101abbb100a29b3c281b210bc18a02bb1ab010b192300bb91822b3bb12130a9b8101a83e1d084c98900005813c048a0462c40c6aec0ac842cc06a842f046208ceeac6082eecc048a62f04280caeec8260aee06c842c046caa46a802eec400028a6cc8ca062ee62048aee8046ea08246acea06c842f0c2006c8420af04260caee046a8a0826ca406a82ee648ca02f0c20006248cc820a64ee8a6402ee628ca04f0806caa6c0842eec20082406cca628ecc608aecc6480aec6a8402c8e6420ad0c200a608ea6428acc6a02cec06284aac62408f0648a02cf0c20082046ac80a62cee8426caee42c60aee408acec02846ac20026048aee80a62cee82064a246caec8240a6cf0208acac2006420a8ee6a0482cac608ec620ceaa82406cf06ac084cc2006a084aa82046cf026a0cec820caec26084a2406ca8f0c2000a6428c26c048af06028acee640cea24806aee620acac2002046a8c280caec0a8426ce460aea4026cec24806acf0c20060428ec8026acee0648aa0826ca648ac02f0240a6ceec20048a0cec64280ace2806acee420c6a8f04026826048ecc2004260acee46a028c46c02ec6082ea40c6a8c62408acf0c2e2c8a48040006c0f801304575231405674216754102356350126774203165786100213045675021766104237610532663145751420357686100231045772053166530217672145036241765104275676100305416770213566314205771045654012357742306766100210457635067520316577320145678031245053241676100031245671023576140675310245773504167712305666100503765061235471302450653146570245105765012375701357661603246570245503765502165073145012354672002453106782140536130275123065771405655420167761) (by decide) (by decide +kernel)
theorem pq8_2047 : Span (Certified 8 q8) 2047 2150 := batch_ok (n:=103) (c:=0x164437222125006078a918b9a1b0080303a40905808ddcd4409d9004d940c5509dc0c8515814d91d8108595d0184d58090555080d951804dd80d449d81048dd914058c9e1c8000514c981c4d9454c10984c1d198501511805cc9c58dd140a1c5014c984c115440dd1981905cc9c41d0941c58d5818c5509dc94001c8d584541d4ca64e626a00a0e97535611350050718189182a8a013a9b00a2b0b1b8122c0982328091ba8321389ac399030a2b9b88233018922b0b81aa98813a8920328a319382c3900228981320931bb2009abb28211b3b99028a33c22980933b0802011abb3988122b18ab93312081bb3990a8233982a093bb0b92a18b000081303b00484c119dcd4409d84c1514c91815dd45008d9e004914d9d84004c115d90804d9945008d8491815dc8540d9dc8d50419e18559c589088040181cae2c488a86040200e0d90241502767021365103542604574405325415703670132766751402764205366401355150325072465031457673210766720021530467802413664015376023145646012377245036776100153042613604763502146781320547732410677451036661004501250314750745366042365402137673015441502376870541376421036632076501537467053142604764304512672000321450531266420536772015476263104578514230678610041053260451266130245771053676412036774062315786100450675402157601354301426603267504531260632415787023675415067601326513045504263577105425412035777200321506772130476204136635024763260145724510367861003140267730512477015326630214561042367713605477610002351477051265310475054213673014267704536760323701364302475041536770542653210547703126763204156720040213677140267612305510635427814230562601354786100321067613027530124561362405735140267814506327861005312067742610377054126632401577140355450231678610021605761235046513026771302453245106782610453786100201354630415760321676054267601532660416431205767021675062453770513266304157605314501235423016787200102453604132677051275032165201457650674153042677150265542106770312750351427705430132655320416787200542106775410236130575051265162075041535042316777501267603126515407550231677102441453066153240777200451023770312456230614770426135735102677214067661000614750351247703245531026763106750412356154026670416402145501624537842306760312676102355405137672002106752031676130455062453770142356026145051237670541276026137613045532410677023540126424035167872000123751670356012441320553160456026714571426037773102676176230571423705731045530614561240751206472) (by decide) (by decide +kernel)
theorem okq8_0 : Span (Certified 8 q8) 0 2150 := (join (join (join (join pq8_0 pq8_128) (join pq8_256 pq8_384)) (join (join pq8_512 pq8_640) (join pq8_768 pq8_896))) (join (join (join pq8_1024 pq8_1152) (join pq8_1280 pq8_1408)) (join (join pq8_1536 pq8_1664) (join pq8_1792 (join pq8_1919 pq8_2047)))))
theorem pq8_2150 : Span (Certified 8 q8) 2150 2176 := batch_ok (n:=26) (c:=0x400c8055d814c4919c5098c15e00c855184114d89e081904ddd85951415c8c0845819c6ac4842242e0a00e0cb16366221705006063818139b299028a3380922bb009922b018a201ab93310a9b82343812289b39ab823300a29933810aa13980a3381893a99202bb390012018bb0091aa33a0a811bb88131aa3c02109b31320a81bc30b9222998b0081303f10991cd440480581ecc46424a6ea42800e0f57462335101201607712b9b118a8200303b44c89d184c541001c1ce84e6a262c0204c0f45374316010250762131b9a880900b01d889c91144c580180eac466a202402a06e2531637350400603691892898b002819c354c11849e10804dd8d419049e015058c9d144c19dd8c90055e19040c9d8c55019dd90840d5e118c5409e014d8509cc858115e1890985d0cd4040009c1f8c48aa666e240002e0f6664221733350100707ab8b219a808001303b1890885cccd40401c1caa684c2e240002c0766171224350100603aa99a30b890000b01b885c590cd4040180daa8e868c48442200e0670a310542770235750631456304127706123577615024630154677706153760231457705124531206761036456104532785036427773102467715024554063277061357612305463016750463512787012375051364653064277041367630512766102457716023547764032760631245783614057701453766130246605127601532575355142637010002707e313b28a090000b0399c99455450480181cae6c482a26040002e0da624151332370100706ca1313b289810000b82e8d5450989c04018172e4c482a26640002e09e3321426270100604eb99198a8a10803026d45098dcc8000580ec4884c262a0e0200e075553163732000160373121092899900301b499d944c58908401c0ce1e20ea8c6502a0ce4c082e4a8c2064c2ce06ac0826aa0c62ea850e8a20c64e2c0e4a062eaa08ce26ae06c284c02a8ce4e280ea64ee2a08c64e260ec84e0c2e4ae02a84ce2806acec026ac0a82c64ee2a084ae208c64eec0628ae02a64a0ce284c2c6a0e4ee062c8aee280ae4c2c06aa26084aec0264c28ce0ac0e2c6a85002ea8c650ea64e2c626a080004e0ec01635014278612304578513602471053253064157731640277660132465036127702351647305142773541067763120457862567521316005072ba92a18998b0030365d5450c4cc18018172864aecac60c00c09d0403142510635427061575046327661035766405132780541257510275063142664123057804536760351276104644506132776102357763051277041365045740541276460132603516427701642540632506351277641057603145766150327704531267640235775301427716045503142505167510546327063127675003104576351402770321466102453674605132784216305786100503275045316653102460241637730512763210466064157670142366301275154036602357515046531450277064213578720001546550314277450123671403651532076124075135720677021365054127610532467130427610457502351467157036672) (by decide) (by decide +kernel)
theorem pq8_2176 : Span (Certified 8 q8) 2176 2197 := batch_ok (n:=21) (c:=0x4c544450d89c0981b8e6c68842602a09e436372122130500704eb908a191982803026c1080c5519c80559d849014d9e05188c1dc1084d5805158c9e1885500d9c04d9509e040c919dc48159d85008d5814c5189e189d1550980c000581e4c6aa84e040200c0f17242635130001607531a8993810080303a5d1048980c000581ace8a8c48240200c0d574546221300016067322a391890080303342114c4818c91d5994500dc9a11cc5409a14c9041915c840da185d14cc98500941f882e8c44606a0602e0f6221253337461400707aaaba3110980a83b955d188c48100181da24aae8c26240800e0e7061540237715024637803142665410367740531267846012357863106457751423067841205377304512671023647713504267862622644517000301707b29baa2829130980b83b94dd5888440c0181ce06046cea2e4c80e6a300a6482c8c4062c0a8eca806e86c0ea8430e6a8ce043006e82a4c80a2c048ea6ce0ae6482e6c08a2c460ecae0648ca08aec62e48e0a2c08e642c8a0ce62e8c406a2e6ae04cce80aeca06a82a046e8cc60aec42e084c6a2e840e62c46c0e8a30e48c60a2e408eca0e6a82c046aecc80c462c0ae6c843060e8a2ceae8c684a2604a0fc6473233152401607d32399198a9200303e585cc9010d149005c1ec4a2a6ac2e4a6800e0f56173145240050798328918323902a09bb9081b3b0a31029bc28992033c082131abc3109b023101a8a33c11b2280bc098122bb9a80933b993020abc31001b202bb02289933a1081b3ba100a9bba09a8133aa091833c3009aa3320981331b1202bba0091abba28901b3c1920a833c3100109a823388131bb289201b3c009aa330a2811bba8a11833c301209b309822bb190aa033c101a8a338829933b9b21082bc31001300aa3009231bb9820abb01aa33b0109aaa811b3b03118a3391a80a302289b3b881322a98133b0189229b02ba8322891bc3a8189323831a8a3188133b02a11bb0903228211abb2881b3b391832281318a318a102bb828933b2881b230091abb1aa033b3a20b119a9b80813037114154dc988c0805c17466a6e2c284402c09e0310642357814026762031546780412356054213672630157762150466053142671023576245103678203146771236045786232647353400506cbb3321a818908b02e9cd444484c989001c172e8224264c4800c09b04103675023155012453670354176204645041267706423157870326755041367742013664120356015326612405760645176715046760231456103575042367601263577021465031542677146035775014267723104660542176120355045136770236471204676051326614530677014575420136603215504263577757325416000301606b399130980a0338080c91950084d588d4051dcd885015e0805518de10980c55e18401080c55dc55018ddc0514c98104c999188414de04918c15e18594d5d9590440181a6ec6ac444200a0cb0201324577021475453026604123664605137730157535042667306457640263760514254501326062135773041550123647772) (by decide) (by decide +kernel)
theorem pq8_2197 : Span (Certified 8 q8) 2197 2210 := batch_ok (n:=13) (c:=0x2eaa6c28444602c0fa4221755360301607b31aa8b20b8100303cd8d55c488c0541dc2c64a6c282e0400e0eb7535635646112007073b8a1a9b211180b037858d58d4d05c0801c1b6c8a868e48a22400e0d76141755516322007067aab920b0180a83c98d55c90888c0581d42aa6c282e0400c0e37122435360301606b0aa0b22a1a381003834dc5059088c05419c2c68a8c282e0400e0cb6141755514200606389193023a8c21039ab381b20aab010aa283918ba98213b02a39b10c3a118328ba3281398c2011b29822b90b829ba03a29b10c03123a8bba2b81b302a3190b8139a8b2103298ba8239332ba0190ba130398bb9aa01331b8210b2b0190b190323a8c23982b302b920b03931aa0c3a2818aa0131ba8c039ab10b81922b3029923b032390b1b2013a8c3aa0b9a930100a83c9cd44c98080541d4c80868a8e284402e0d6745432612015067021b02a13b9ab2010ba283118ba0901b2bc1a882313c21180abbb190228b2983213ba80a3193c1b28210ba081329bc2289301bc31000118aa33893182a3c120a81bb9318823b8920329bc20811ab3b009922b228901b3920ab01bc1320829bc09b1023b891ab023c3139a128b090000b02d9cd094584801416ae866a2c240002c0ae743351612005056ba2228b0910803029c154c41099c49180ddd0540d9809951d815048ddc4d811d8054c95d01448d9c0994c5dd00d4499c1504dd90818dd9040c9441951d9cc0499410855984d4191dc55008ddc098c51dd040d5415908dddd00c994104d9514418ddc14c491dc15085d855880ddd0408d59dd0000508d580c99505e00551940854d98c1589d81084dd88118c5ddcc11885dc4c81158c41589dc0905d418d4509e00d5194c841599c04c9d48415198c1055990480d59cd809d418914c5e0c90145ddc18d449dc8c50159cc049159c1188c5dcc1505d8d4409d809191c04919414c49d8c51409dd08c0559cd8105d80c9945dcd500999d5d18c8d094440181e6e6a8c44462200c0eb74236242511006073a191b239188803036dd08d89054440181aee8c64462200a0cf0657423107412653074576213085146372084273566236745108653641207413276508426375108457326631547207356742108620042103564051263782364753142056782304156784620135764023656462135624103677420513774105326782156403786273643451402507a31a8a0b918081303b1c8c849148585401c16a4664e282a00a0ad0405462377530412674201356780451376421036641502367864150326401536640235677026413774562103780542136786200310562773204676314502673012456032415678046351278604632763150246783012456305126604135627832014567862) (by decide) (by decide +kernel)
theorem pq8_2210 : Span (Certified 8 q8) 2210 2329 := batch_ok (n:=119) (c:=0x1000432553021567704216542013760614750341567701325574165037742106761043256023156604137503421677025372005231067736401577021436613042530524177150234678610042036157814052367210675021345243015774132506786172512143336006078808190a2a101b3b289a033b809a12b030aba8290a3b0811b2ba81a0b3b8a811b300992031a3a82092bb08212aa109833bb90029009b3ba891833b9809229a0b013b8a0291b398a8213bb08002891b3101a2009b3a8120b282092bb1180abb128218b3c3821892b028b193ba8833a881922818a13b09021b329033ab90000992bb0a821b309033a898122830aba88211b3b81a092b38811b3b01892a8a83a02091b3020aba89a1033292180b3c390030902bb218812bba0091bb0a118331301a0ab98a82133c30800218933b99028b3b9a0312bb9018a283092a80aba1180a2b980aba8312ba98210b3b8118a28310aa811a0b3b809a12b3900302092bb89902bb028933b00a1a0821328b0192b09a103b380921a828b3a89812bb300992bb8209328a102a8b11a03bb90011a02b3211882bb98a1033ba00aba81a09331810ab3bb0800289a13399200abb8902b3b09833a9820932bc0811a2b0800133a18832bb0210abb009a201a093301920ab1902b3b3810a1bb19082b3b9020ab3289833b0192202b9809a133390010832bb1018ba918a02b3891a02b081a133ba8a1033bb0801a09033b818b2a9a1028b3c118832bb9200abb091822b08002093a81218b300aba102b3a80a11ab018abb02190b2bb900a1a9082ba828b3a8992032b818b3a810a2121832bbb90000b3aa8a03a00a1928a81a130bab01b0b021283b28993b8b382a80b3aa8a01928bab01b009a12838a128ab02193b939a2b12880981303f150c9cd058000581f4ea66c4a280200c0f95274234160001607b3a9a923128a0080383d5158d49c48440181e66a48e4a282c0002e0ee6354327120401007076aaa2b1993890880383ad90d149cd0c84401c1ce64e84682c0002c0de3574226140100606ea2b19938908803036dcd15888440141aeea66c442200a0cf345543217060001705f1aba113128a0080382f5154d8cc9c484401c176e68aa4c442200c0b775345262211006057993a21908802827d49c8d48d0580005c0fc4a66c4a280200c07d455433617121100703da2a9b110880281dd50cd888440140de64e4a4ca8642200e05f3272554321100601f8e1aa0b930411ba328842091b3a842a13b188423a9893041b8ab2104311b8aa30423931a8842b18ba10420932b9841893b228433a992084313a21b1288088981383f10d94c80889c5405c1f4e66828a4c242800e0f943652271501507b329aa9b910a00303d449cd54d58485001c1e6ca6644e2a02a0ee7334145261204007076aa9a0938a090b00383ac49cd54d58481001c1ce88e6640442c0a02e0de65337221400506e89399ab090a003036d948c49c500141ae24e66ac240800c0cf0f02315467321046578136504278145306278421035774150263786354012674513027732146057814653027842631057815604237862) (by decide) (by decide +kernel)
theorem pq8_2329 : Span (Certified 8 q8) 2329 2394 := batch_ok (n:=65) (c:=0x4005408d180595d4c049140d855d8500959dc18c49184c9419ddc048d95dc10c59d850815d94580c984819d4144d1440d9491dc8004c09598c8411d8905418de04d009590c85815e09040d95e185c95085044580181cae664428222c00c0cd024360576301256605147502413763201657704321661304256713025664301576043255042137601236577024165360514777200231057612056521406577063475204315601423503615247872401350241576032165036575251063478041255205613478727655610120150733909211328b018038395d958845580c01818e062c640ec0a2486ce802caec0682aec204680824aa260ca48f0e20c64aee2680acc0a28ea20486a28460ec042aca806c24af0e48222a2c466e0400e0d90125106377314205771230566043640231576210345041652777051275032575250134634016577041236630241567206137672453273516010002707e229b3930a810000b83e914c9cd458040181f206840aea860c2aee0284aa0642cecc4026ec24ac086e082ac46f0e0426ea4ca086c8260cecc024aeca2c4806f00482aa02ca468f0e04ca286ec24a086f0840cea024caaa206ea08264aee0c2648eee4a0c26c082acec84ca06ee02486ec04286ac0462aee802c4aeee820a46ee864c0aee08426a0c482aeec2406ec0862acee402caaea00ca0426ee02c486c80c42aee40ac286e84a206eec08264af0c802ca46f0ca04826f0c240aec02486a80c462af00c4a286ec4000842aec80c26ec6402caee06284ac40682ace0a4c802468ece84026ec0ca428ee0682aec624c0aee2064acc480a2cc40868e4c6a6e46482200c0d30101265760213451520376103265771504406142377134250677152035120565126075140326578510437606142377250134672001320651062550143751240376150247605621347823041657702165503152477041237601426516250377104341560234787200403125673421057731405767420375415236651023476861000134256751240367832140567302514773106754320576610012304761503676014325651342067804125664201365786100506743012566120435032514770423156014367642065767025744015676024136603412567042315650123677034747200301257601342567514036771320551240637714320567861003015653102453705650521450321576024137670432576773057401432567051324602137663407650215753014256772001304256732160577405123775143067710244431025678610020156763021676041325670512346306142578243105776100032514606574501675032145021375024315673425016787021565310657650431677032440152376125034602416767200051275210435061325772041567702434130565524106777210657610243525140677052340416576023167605124367200021565124076614057661052436201435152307603175667105641420350715651234076034125768102576615042367200213067623401567814205664102376152430674052137761) (by decide) (by decide +kernel)
theorem pq8_2394 : Span (Certified 8 q8) 2394 2441 := batch_ok (n:=47) (c:=0x800901ba8109aa818a133028a1933c08319a9200b3c0a91a03bb810a1bb099283308192281a8b3b00a922893029bb89a0133bb9001009a288293b310b8328a9183311820bb3810a9a31209a83bb9009a288291a30938328210bb3129820b3918a83b3901a8bb390018289233988212b38a1902bb98320bb1900ab3ba909a033c328a1833b98902b3b9a0092b39900a330983212bc192028bbb1001a010ab38992833b8290a330a101b2bc1188233b92180abbb10a833b011a0ab389201b2bc12009aa9009a33c1281b20bc31000811b3b21082b30a182bb03398a0192b0109a32bc021289b3b8290a1b3818aa0992032bc01233a8812ba9820ab30091a33bb80a1b289182b3b819232bb88212a8109a330a012bb0289b3b398a02b30091b2819233b010aba8289a330a012b3b881a12bbb81920ab3821892bba101b28328ba821892b0811b3b280a33b3ab21920b828001303700501484ddd09440d9c0d055984810dd908c4195e0518c815e1859515c94480141ca2aa6c464e00a0e36544143270002606e32a019b929010b0369c8c9950480141aa288ae464c0a0400e0d33275456353132007066b99a092130281003832c20d008541085540508d981cd0559d1d40d980c95d51cc4095a1c0d08540c55d19d008c541cc8559d0415cd9c10950d1c0959dc95414c98dc500981f8a6c46848e280002e0fa423375255160100707cb1aa9238a0000b03d95491c508c980401c1eaa6c8e28444200c0f30614320563102567750342167821563047823160477360142578625031477234106773021567705124367402316578361042578627562531341302607e23181039b128808b83e9d5894c4d04c0181f20642c068ee0264acee0284aa0862aec4806cec8240caee2a046ccea40cea48620aee28046cc8642a0cf026084ace06ca28ee024e8e0682aec46c028ee8604acee6240acc0842cec480c2aee0264aae084aea40ac28ee04286a8462a0cf002c64ec0624acca2086ceee0a4286ce80462cee062aea0482acee420caec20a486ce4608eaea68ca2a82e4a0004e0fc01106752614076527014325051365174036607513427305617428710657427071432606713261503476716305265631042704157570314752706174265104366104325150765175063275670314287570413275106326174360270167426513076616503427140575751034260416326057136656170327043157671074251476502775004360215781403256751420367821067513240567250134776512036770142566231504774321067724163057813402567620051240677034165103255312056601347552041677056324777504167643201577013640425650321476302156605243167874305167740325760413256701657502136510244051243678751240677105236641305677061524770234403124014365777400513206771203451230566524310678361405278365104278610016023460521634703125760513676201567603244241065777013257621430677205167616302460563450421576013256672) (by decide) (by decide +kernel)
theorem pq8_2441 : Span (Certified 8 q8) 2441 2495 := batch_ok (n:=54) (c:=0xb339299800209303f119c94c0d84c0581f4a4ecca4a8222600e0f9667254214000301707b30bb22912808180383d549d994950440c01c1e6a4e2ca4a8000602e0f246716222501030070789b3181a838209301f119d988894cc0580f4a444ccec8222600e079542266764000301703b333b20912808180381d5488999d90440c01c0e61c2c0a468e2a480ec206aea062c48cc6240aee024c68eec046a28f0e06284aee20c468c0842a6cf0062c4ac2c6a08ee240ceaa20468eeec26a08eea240c68f02064aec240a68c2c480ec062a4cee20c648ce602a48ca42c08ee2c640ec20a6cecc46280af02a6048c0c4268eeec60428ee6a02c48e2a4680ee0c246ac20c4aec04826ceea2608eceaec8868c24222a00e0f101521630478310624632015562504760531676063241578302145704136765160324780526134736250147601247630215502357576204753160256632104773250146031575350612470362415787063125770432157763024766053147730251460162450162356752160477023145014367630162563150246035126775063247775001053476015326613402660215750361247705241367140325777014235775021347715230477035126631052661420651634076725522610170150732a1a3110b82003039590d1445899c1001c1c60608426cc20c46ac26840ec4082c6ae46028ec2c4a0ec42a068eee42608ec4820aa2a6c40ee0246ca40682cc486a2c0f0264a08eee4004260ea46a0c28e6e2a408e4620ca6a0248c2c6e408e4c60e2aee4260ca40a628c6c024ac46e02ac640e28c4e2c608e6e4c2a090e4002086a4c28406aeea26408ce820aceca24860cf0264a0c8f0c200084a62ca028ecca0e8ca0642aec0864aece84062a042a68cee086a4a8402aece06428ec0a628cc024acaa068ecc08462aeee40046820aee4068c2af026084ac0248ca804a62cf08246a0cf0c20006a248ce06482cee80ae804286ac204a88620cec08c264af0e82c04aee2406aa0862cec0a648cee028c802684ac80642aeee4004260aeca28460cf062084ec64a208cf0240a68ce286a40cec200a0462cee420a68c064aea0482ca0824ea02a68cc4a2608cf0e0846a2ce0a4268c0a28cec48602cee406aea0428ca0264aece400620a48c2864a0ce2a60ea248c0eca208ceca64082cf026048e620a48c2c840ec280cea2a608cc2460aaa68240cf00264aece40046820ac4806a2cf040862cee6420c8ee48260ac6a240c8f0c20024068cc4802aa0628ea46a082cf042a0cec0468ea026a48cee86402cee0284ea08642ac0624aa82a60cee08c26a4f0048c8e400a6240cee68024aee82064cee406a28c4680a2ce62c0a48f0c2c2e48a4aa060200e0f1010153266061475534012678031255520416772034405132477752104760524166204316615023460324750351267753106767200230155340167602314506214760352676315024770534216770312450135266052347605123763410676420351678204165720001435267123407613024760312551532406741502677016747431206771402650315247701435515240677012355162307672) (by decide) (by decide +kernel)
theorem pq8_2495 : Span (Certified 8 q8) 2495 2505 := batch_ok (n:=10) (c:=0x1344261015370102707e3a19a880b120100b83e90991cd4484c0181f2c48868e6a2402c0f62156736240300607ab9aa08b120180303cc18084d14588d41dc5810dd9480519dc40c954c145099e019084d5e1c50c9815e040c954d00859dc4d41d4118855dcc09059dc04d4919dc190854de04d01d4c0495d850c0998414c919c4c9419dd450099ddc048d1984c1095dc5880d5dcd41059dc14499d8408d14190944de1cc4099d80549145908c1dc0d451984d481d9410c859e0d049815e1cc0855d850981d8d01459dd4c80519e094c4119c4c94198490c1d9d955cd8508c000981f86488c6e202a02c0fa6142335570200607c818903a9b00a129b10b021b1028bb313882330b382921c13a8a301c39083b21b89283a8a1301b102bb09b8a9023302138a9ba08313a9c3a1083b323100a9b8ba901b10b821b13a820b393b0289b830a129bb90b03a9b8a33901b8a0129b1280bb309202a83a8b121c1388321bb93b081b0120abb0928321b9200b3a9c093021b12838a338138a9b3a801a00a933c1a900a33c109a0330a819233a10b01abc209902bbb10a1a833a30901bba82118b3c201289bb80a91a33a980a133c31000129a3300a12bb01a8b3b18a8133b82099331081a2990b202bc382092a8811a33032118abc028921bb81a9329820b3b2988133bb81892bb028a19339a81233b82190b3009a9233c1820abb100b238128a1bb91a823302118b3180933b009a12bba810b3b01a8a3338109a3300a312bb818b3a91820ab1a8133b029a10b399200abbba8000a192bb8a812330109abb1082328a1833b0a91833b89a82133b8819233b8289a1338a31283b90821a8309abb0a012aa9810b3bb89a013300a9233b8190a33b8a98328a1902bb82109ab08312bb3820a9933c00a1328b202bb0109a33b9009aa89182a8b01a12bc3a00029923b12180b310a8233010a1bb18812bb20309abb81928a33b821a893398a02bb02923aa18092bb9180a330118b281230a9bc393aaa99a0b0100b0369d554cd0580141b2c2266aaae0800c0cb031430256135046610326477012435771206415062477041325777031425774610235781402356013426612507515034661260476720030412577132406610235501625763051246134607614620537871325046103575062137635102460214650461523781624305787264442172520230170671a90b9093020030334c54485cc4981001c196062406aa402aea24a08a268c4a0f026480cc4860c2ee028c46af0e2640ca2a4608c0248ca40a2ea2c4860af04a6820ee08c426af0e4e628c28242a00c0e301031624770214356015247610374041326602153467164052378702147501532467104352671304750621437716425037813205572) (by decide) (by decide +kernel)
theorem pq8_2505 : Span (Certified 8 q8) 2505 2527 := batch_ok (n:=22) (c:=0x8002990a33a18812b3c19200ab3c1289823b9830a13b89029a33b099202b209182b39a03093b9a881233c129830a3c218812b3c3100218812b381a90a3b830a3a920298b3c1200ab3b811a328190aaba082b3b0a98123389a012b12b01a3b809233b020993b02990b33809a12b10a01ab3c0811a33018b23b03293a8a011ab210a833bb8a823280a12b320118b3b832193b10829a3b8901aa818a12b3c3a109833b92820b3ba1900ab381a93a8821ab3010a328289923bba800981232b8a1903b20a833b023092b081ab3b091a033009a923bb883211aba0128b3b80921ab018a3a8118b2b0a033a892b2183c39180a32b89ab03b0210b3b09021ab0a8123b081a32a0992833c3900a32b09a033b0b2101ab8190b3b092823b03289a3b80a11ab38a182b3ba0a833b1a10832b88192a899023309a9203b810b23b3abb312191a8080303c548cd04458405c09c178e2428664a0200c0b9412636736350100705a82032993b08129a3382091bb1820ab3b9280b3b18a8123018923338a918233810a1ab3c1a80a13b828993b0189233012b21a00b3b3811a8b31829229883293b9180a33b810a9a3020b3a82b2109bc39810b3b021289bb82b2193b82128b31009ab3b8829a28190a333990a033b89812a8091aa81a12b3b89a8233030a13b1a328813c3aba31209098a80b03c9558910d051c0801c1e2e8c808864262a02e0b64326706051110605ab830299991a1088382cc1440c91450d41d810c4959c8d4059dc085594944c119e059081d9c54c19548051984109d4194c49dc10c859dc5408d184c14919e1c40c914495901dc490d419c54c19d84c811405949d88144d19e1c054d198590c81dc4941140594c9dc4c091484c159dc549019ddc0d1849dc59481d84d019d8414c9181485198054c91880c559ddd4008540d1dcd04149dd4c58091e1440c919c1048d59cc590095e185c548d4558100181d2e4a46a2ac2800c0d9025312046701425761504350324156705327552160347820164767032147613405665024352560147721035760642315781520466726452754505302017075392a308898200303a5c951850480541ccc28248a4e00a0e53222527341601606d308899112939a0038365850dc94880541accc8244a4e00a0d56115725222304007065b08ab92910182003831c2854811d8054d19848c15984d081d84c90159c1d48519d4c051d9c0854d19c4c11d405095981451d440c95d84d40919c48d01d5a1c9d98d08094444c09c1f8a8e26486c0002c0fa6674533240100607ca993223930000b03d9948d51c8c900401c1eac4e88666a2200c0f35324317260001607732912998b820080383b551c98d0cc440181d6a64ac4e262200c0e70a4150237706425377120465431052678034216651032677041357673524106784031526780341266053164771023466320575042157670164237703412564015326784350267731602577041575031246674160237724053167053475521046773021576013426603251467870421676203146642301577025346634052167805137541062357875) (by decide) (by decide +kernel)
theorem pq8_2527 : Span (Certified 8 q8) 2527 2539 := batch_ok (n:=12) (c:=0x20048260ace2640ca28ca0ec02a486ee24068ec46a208ce80c24a6f0e84a206ee28064cc286ac0ee2640acc24c80ec840a26ee024a68cee2a460cc208ca6ee24860ec8240acc26840ac802c4a6f00c4628eee0268ea2084ca24a06ec046a28ce084ac26f082406ace2a0c468f0e4a028cc2640ac8f00826ea4602acc2a6840ce0c2486ee24a608eeeae46606a222804c0bc4534520222701605d2888a21239180302e550d1040489c05816c8222a644e0600c0b55262114424703007059831098328a011bb129a00b38a92183b902b09bb91a8a303c2809233389a9033121883b101a0bb1280a3309201ab38a8311bb8232891bc3a9881233a8811a3390b03a89281a311820bb031289bb8b12029bc38a190330902b21bc12882331081ab312018bb030a91bb9209a83bb8091ab3091a303b921a883b92818a33902b09bb8a90228b1201bbbab2219938a8001303f1cd9148c500541f4e6c8a46280400c0f95463722131401607b3a2989b12098900383d44d9148c9c500801c1e6e6c8a46240802c0ee7364523120050769938aa318820100383adcd91484480141ce4aaac6e462802c0de64437231200506e89b22a3918a01003836d910dc8c94844801c1ae64e8a8c622400c0cf0f325140678243105772356014785302164783042516785021346760413256721304657843025167835106427850123477350241678626453750531402607e2a39b12098000b03e98905d898cd40401c1f2a8e6c4844260002e0ee7162422633501007076b9b22b1890880303adcd910884c000581bc6284c6ea40a0200e0dd624673533121100706d9319a9b8b10803033c281055d484c159dc148d059d4c4091dc0c9591dc90d4419e0481195c91815d85408d19c0904d5dd00559d80494d5048c19dc10c5949e1c508159804d19d9490059dc14d049dc0c8559894c11d944c8191e1c14d09d88c5019dd4408d19c14859d948411d94c1851dd44c0919dd4c84119d40491d880d059dc54c11981944d09e0148c51dd4819d5c8d411d80c5949dc085195dd4c5019dc4091950c85419e005490d9d951c50d8848c0981f86c4a8ac4e202a02e0ee726616335120400707692a0b9318198280b83798848d89151c5001c1bac4ea26a66c40800e0cf06165302641057665704132701643265067134281560742715304767150643270415250134756707614265713042716705327530174677510425470132617430567514076617506432806135261467530287014675328164052651703427134750670413255301766156074277056132601756427103475270351466134076614705264067153287500214053651602477521603478502314672510346782401356786230514678104235670431256752061477503124772015346786200140525531064770613247705674510432651203467530241678756034760214676501325405167603514260642135781043256770524651053250652314780415355103467702431677561204777015324775046751302566024156643052167804135760123466703512477032565132046641056765014255340216780643157775) (by decide) (by decide +kernel)
theorem pq8_2539 : Span (Certified 8 q8) 2539 2544 := batch_ok (n:=5) (c:=0x9a0a39ab30a0001383f1914dc4c90000805c1f4ca8462e6a020400e0f94564537131201607b2339aa3088900303d519cd51844080181e6c808e6ac62402c0ee6653741431200607698b9aa3108100303adcd51884480141cee808ca8462402c0de6546741431200606eb899a2b1081003036dd915884480141aee624ccac62400c0cf0f523014771604253780561243781532046031265015647613462057870652413781203466105347605132661640257704215377562301478710643761250376513204671420566042613578015234775306214787342015771324076214056603156477125034671062357735206147870265314780152466132560771430576103426632164057835120477753253750561402607e1929ba82b0a00b03e9d51188494484c01c1f2ca0ae6a46240802e0ee53744462213006076b22239a908980303acc499d4159100581bce62688c442600c0dd75446211300506d933a2231089803033cc9459415c041009c1d864a6ea0ac040802e0ea74446212512130070749929093282ba20138370c485459415d1005c1b4e62688c2a242600e0d932022151644470170673a22311098028335d1118844c014196264e02a6c2e0486c4ac2806e48ea20ce2ea04c8700a428cc08e42ca70e4a02e8ce248e06c04a28ccae4c2087040a286c2e480ca7042cae06ee4280aec40c8e26e2a4806ca4c02e870a20e48ceae04c287042ca06ce4a0286c48e02cc2ea480ce240ea6c2ac4086e0c8e42a704e28ca070e4802a6c4a28e0ce4c20a6c248eac0702e4086ca40e28ce0ae42c870e24e086c42ac0e87020a4e8ce2840aec04c2a6c4ac8026e0c482ea70ec00a024c86e2ca4806e80462acf0c0284a6f0a064c28f0a240c86f0cc480a26f04ac2086e8ca0426f004c82a6ea46820cf0a60c248f0c4000842acca04c268f004a62c8f04206acc0286ea6480aec064a28cee02a486eea620c8ee46a08cc60824aee04862cc04ca28ee2460acce46028cc0a284cc08c26aee42a068c04a68ec6420caee62ca408f0ea24068ee264a08ce6ac028ee0c846ec24a068c402aca084c26af0e08624cc60a2c8ee2046aa62804aee20a48cc0684caee0ca6428f0eac404ea8a62a02c0ea31527515604006074a219293880b00b0368c949d4558d00181b2ea2462a2c0800c0cb055316024780126476016425372150436143256078204156613057571405266120643656130247826015361465076153240775210347771502436012653478061523616405760412357714620361065247770261347724610537140657652031477042156621053515264307870412351650347710524365102647706241357812356077152046675) (by decide) (by decide +kernel)
theorem pq8_2544 : Span (Certified 8 q8) 2544 2567 := batch_ok (n:=23) (c:=0xb099093a0228201383b14889ccc580541d4a444e662c00a0e9740452213160160732a91380830828395c889504d80141c6e4246ac202804c0dc73324101601506d2212390918b0030365c891040580541ace424648846c00c0d57424411360050698608192a318903292180b3091a83b0a939a03418aa103b9a820b93438901aa3180a9331218a83b91b80b3128218bb990a0330b9aa103439001a092833c299200b3c1a28903229188328983123c20b1029bc308021900ab0130a9bba0982933c210833b0209aaa0192a830921bbba0118ab01a893320811bb018a13302923a9a280b3b821a90b3c390008192a30109ba820a99338921a833c01228b3b809a20b1281bbb810b3a8981229a882133c09a83a8a1928338190aa308312a1bc3900102a18b392081a8a9a103b81a90bb38093b292820b3118aa03bb810a29b100aa1b11883a82893b309a9203392820bb3921838b3b9399aa93220900b03f9945551ccc885001c1fac88ce662a0204c0fc463552027160201707d19bb312890a00303e5d9894c0d0480581eca8cce4246442800e0f573156251214006079b12a99b8a0900b03b9d9888d44c100181dae62ac4a260800c0eb155322617030400707399b901293220900b83799151ccc88500181bacce62462a242800e0db645473123221400706bb98ab110a8982003833ccdc809519104805c17ca8e66442800a0bd3612745121400605daa39891910a00302ddcc50898944c1001c15ee62aaa6442800c09f35526441201503f322a9910a00281f4cdcc55894485001c0f6c8aa246442800c07724156251304006037b289b99910a003017d544dccc885001807e3c0ac8e26500ce6a28502860ea4e20ce864e80a2c4c26ac80eeae602c4ee0ec82a4eac2064c2a680ec2e860c4e0ac28e6508026aec5026ea0c850e0c2ae64e802ca64e28e0c4c0682aec50a6e2084e268ce0a50260ac8eee0ea264c280ce6a500a68e2c502068caeec82064c2ca0e84ea26ec0850ecea2064e2ce680a5020c86aee0e6284c0ca62e8502c80a4cca28e0650e8620cec06a2c84e28cae04ea082e64eca0e264ea602ce8502ae680c50ecace6c482604a0fc56736241301507d2331b9189088a80383e55195c4050c80c05c1eceac4864222a00c0f5457362115005079b92132aa10980b03b8cdc909988445401c1da66eac422a00a0eb72426623115006073bab12190980a8379d5890c84c041401c1ba8cc6e4624220a00e0db7562432110500606b99b9213310882803833d5595c90c84c05817c64ea864222a00c0bd3375426211500605db9221188a80282ddc8d919988c45401c15e64ea864220a00c09f155620347740625137805613504152377012467621460537534201678762503765342016780431265780653147715204660142354605123787530416776023754025137701324657805621437051624775210643775034676061253770152476530621478204651372056143762401377764120537850134760425676032615775601243720461364152603787026435774102567706524137612403774610537704321577260513676) (by decide) (by decide +kernel)
theorem pq8_2567 : Span (Certified 8 q8) 2567 2574 := batch_ok (n:=7) (c:=0xb20a39a0a901181383f0d90dc9840485405c1f4ec82a424c6600c0f9633344047221501707b310928a33990180383d5450dd0498080c01c1e6c66c8ce442a02c0ee6273265141113007076ab130a3930980303ad45045189cc80c01c1ce144a02ca48260cee42860cee2c6a048f0246a80ee02a4c68f026408ace20648ac42086cee2804a6cf04c26a0ee42860ac0c462a8f02c048ece2480a6cf08a2604cf040286a2c64a0ee4a2c08ee428a60ee48620cce04286cee4280aa26840ac4c2608ee02a846cf020c46a8f04a60c2eee024a68ee04826ac2c480ec420c68ee460a2cee04a826ce2a8064cf0ea8aa202c6e4604c0fc455334612170001707d389a311121a8080383e54d10d18885c0005c1ecc448e26286a0200e0f5736222455110060798309813b319082a3081a93b3893039aa40b990231b038a9241318a823b99030aa39b0b81239a8093b09381aa392898330bb19282413398823b91828bb393b0298a40091aa31b8903318b10231b80a9238b18392a438b1902a380939aa390983b301928bb3931b80a398a81231a938b024392980a308139aa3983389239893382399028b311b828b38318b92a4398902a80992a31b0138a390b381aa4130b98239b93028a4192883b3bb0020091b3b981228b3821a8b301a092bba8133a82a09933809a923bb81218b3b9a80a133a8831a3b92820b30190aa30109abb2291833bb9a029330091a2bba98130a3c02918a3210833b01a8b3b012289b3b81209b3b8291b2818aa3b0091aa3021a8933a8120b3ba93081a3c3a9920833c0289229180b2830a1abba02909b3c1812a281318aa3c3a80082291b38b01923b893183b010a1ab228833b0218a933c01209ab3810aa1b3c020a9933c180a12b0b023a980922899283309b102a3c3892a183b883123b02990b3b8a019330120a9b3809a2aa01289b3c39a8093300a29933c01a0b3b0a9023b09a012b0b01923b82a109b3b8982133b8811aa8209b281a092b0130aa3b883192a3c029a10b3c3a8009902a3010a29b3809933b0a9203b12180b3b929a030bc10a81b339298833010b3a921828bb8209933b8812a1b389182a312031a8bc389029a311b083b02109b3b91828b30a29033b9301a28bc129882338190b3b12809a30aa0133b9009b291aa0b03c10a982312831a0bc398092a31020b28a19303b9081aa3118a833b9029b0bb821289b3c3a800901aa3b80a11b329009a3b8a029330a983a82a109b3821930abc381892a3b809a923b9a8a01338920328b1182bb8a1902bb80aa1b33933031b10a921380b83994909d0518084c41c1cac820e484a242620e0e3032401550321547726340177205316605231477124306620635417871230650421356245061772014356026315478032514772634017772) (by decide) (by decide +kernel)
theorem pq8_2574 : Span (Certified 8 q8) 2574 2582 := batch_ok (n:=8) (c:=0x2e828ca62a4804c0fc6345742451301607d21b20a3918a80303e55915c8840580c05c1ece828c68442a00c0f56416722241315007079b2a2b91228980b03b8d59051c88540181dac64628e462a00c0eb14654572215006073baa1b08090a8081b83e1484808c9d50d809c1e8ea84a24202c0602e0f26414722241315007078a89ab20a38201303b19515d09144c0581d4c828e462a00a0e951227545603016073320a3910a8028395d515844940141c62860824cc84e026ae48c062ae468e02ce6e8240ae2e46c80b086e2c04b0e8e4620ce6842e0ae48260cc80e642ae4e2c860b08e6c402b06c2804aee8c4260ae26480ac604e82ae846e20ce68e02c4b06e4082ce86c0e24b0e68240cc8c0e624b084602ec2c864e0b06c4802ae4c28e60b0804e26aee68420ac46280cc8e0624ae4e6c082b08e046c2b08406e2ce68c4e20b0e82e640ae8e0246ce680c2e4b080624cc84e602ae682c04ae26c48e0b0ec0060c284ae24c860ae2640aec0c628aee2a804cee20846cc024a68cf0e062a48cf0082c6acc64208af0204c8ac26a4c0ee24860cc28640aeee0428ca246c0ac8062c4ae062c8aeec68402af02846a0ee2086a4cf0e246a0cee082c6ac04a862cf0206c84ae08c42aee02864cc26048aeee2c4860ae0428aecc80264af028406cee02c86ac246c08ae26a4c0eeea0042680aee8204a6ce02c4aec24860ac04628cc2c48a60f046c08a2f0e26a048ce460c82af0024c68af04a082ec4620ca24a806ce2a6840eee0642c8af04a02ca26048aee46280ec024a68ce4082a6ce486c0a2f0e0248a6ce240c68af0460a2cc28c40ec48026ac4a2860ee462c80af0e4208a6ce28460ac28640ec4a6802ce40c2aec426c8a0f0260c84af0eac268e404a04a0ec72025646266130170753a18a91109300303a5848dc8094100c05c1cce868a442c00a0e573122251316006071830811a2b18b012b10a183b1b1200bb9209b02b8a993203c182a3093c383109a2b921883b1b010a2b980b12b0a91b203c19020bb1828b213c39890229180b22b8a312983c18a813b1b00a13b8b11a283c1b0210abb9b228093c0a9183b1892033132180ab9a0130bb91aa0b03c18a102b38983122b9900a331a8210bb91820bb1a309283c1b100ab12a18b03c3aa9011a32b888a01383f115d18484c809405c1f4ea84a66242c00c0f9457461223202501707b3a292190b00283d5d1544904c485801c1e6e8c44266a02a0ee745332216005076bb29210a1890b00383add149084c8580181ce8ceac86240a02c0de7543533221600606ebaa10a1890b003036dd5084c8580141aeecac682642c00c0cf0f01362577521034771403267715342067154067605312477145023677130426650123477150362478145206602153677135407652341067871325407743510267803615765314206781405251603247734501267751034260613547730514267120634578021675523104771405326787531204774051676520136771035426145032671432607715243607875) (by decide) (by decide +kernel)
theorem pq8_2582 : Span (Certified 8 q8) 2582 2586 := batch_ok (n:=4) (c:=0x1637635225140001707f129b39b120a8080383f5d189154cc440181f646ac6ce8c482200e0f7554616736101302707e1b39b11128a0000b83e9cd94c9054040181f2e6ca6a44a280002e0f67362244150100607aab1b39b120880303cdd8cd48858100005c1dc688844c6e2a0200e0ed74622253311006075b9b29a9128a08803839cd4898dc54500005c1bc886ac442e0a0200e0dd73624431100506db9b112208802835dd1888d4cc4401819eec6a44a280002c0be763522624150100705ebb19a9113120880382edd8d94c898904401c16eec6a44a282200c0af763353226241100704f9ab111a8a0000b01f8d58891054040180fac48aa662200a07b5325356241100603ba9913298880281bd89108d4cc440180bea6488462200a03f203027146016325473701526482136057712067354826135704823051764873201546315260772506371483572016482130764712763504803261754871305276480217354736017524826130754810236463276150483512607776130275483612076173625048350176248603215471325704735106724876713205483051276306214623610754835162704817635204825731064872053714706321547307612470253167737105264813062754801572364876345176621240002707e323981a91120980b83e9c550cd084980801c1f2e606ac8442c0602e0f65645647111200607ab8ab218930100303cd91cc89440504c05c1dc64ac8cc8e222400e0ed7154334312602007075ba332329889003039d91cc8904c0541bc668ac8e222400c0dd3342117460200606dba32a1089002835dd984d04908801819ee606a84482602c0be523346667111200705eb889a3291830100382edc550d04d08801816eeccc8ca46822400e0af7666433411200604f8a813209ab9301a28bc31a1082bc00a9233b8b1a903b90a01a918b022bc391a082b10309ab0b1201abc0091a33b8aa1303b90a281b3c102318abc393018ab100a2bb10b21a83c0a01933b82989233c0831a12bc0b19022bbb0120abba09031ab918822bb9281b0bb82989233c0a932183c11a00b33908231ab8b19283b818a133b93018a2bc0a81233b8b011a2b90821abbb810aa33b88192331298833b91a0a83b920b01ab8931a02bc09b1022bc3b392a21b08880981383f1990d49c4c0541f4c668a2e424800c0f97254436120301607b13321a28b909200383d590d145cc8c49001c1e64cc686a4e2602c0ee63367251204006076a93a88b19810200383ac55c950d18481001c1cec6884404a4e2602e0de2663317212400606ebb19b0892002836dcc99844900141aec66c24e2a240800e0cf0f0231466251034672106357731524077354026178123450772416305787320146606431257810325463516240782054361783062157724053177720136457821034577150234673041266153260773524061783142507771302576315042673541206723461507834062177301425772354610787203146601325762153046345160278043612578350624178236450178731504627814352077354210672154630781432057730162577132406676) (by decide) (by decide +kernel)
theorem pq8_2586 : Span (Certified 8 q8) 2586 2589 := batch_ok (n:=3) (c:=0xbb19b2292090000b83f9948dd10944c0401c1fa6ce646c8a482200e0fb7325645241100607bbb19b22910a0880383bdd8cd94894904401c1bec488eca26020004e0fc744263315020001707d3191ba212898080383e5d94ccd890480005c1ec88e644a2c060200e0f573236452411006079b229993890000b03b9cc95890944c0401c1dac8a664e24282200e0eb76546321411006073bb19b12090000b03788dd1098544c0401c1ba6ce646c482200c0db73256241100506bb919b290a08803033dd8cd490480005817c88e644a260200c0bd76335241100505d91bb2920880282ddd8cd488504401815eec66c644a482200e09f3364524120001603f3193212898080301f59494cd490440180f64ac666a482200c07733645221411006037b19a1129208803017c90cd4904401407e444682a0ce8a4206eea860e24d080e4a62d0ae48026d08e640a2d06ae2840d0eae62804d08a0246ee6a8e042d0684a20cea4e2860d080ae264d084e06a2d0e82a064ee8024a6ce6842ea0d0a8064e2d04a628e0d040e68a2d0ae62048d0ea68420c82a40e6d04ea8602d0a40e826d02ea6480d046e2a80d0a0624e8d0e68a420cea4082e6d082a604ee846e0a2d08460ae2d04e8a620d0ae08624d0e6ea0842d0a68024eea4682e0d08a2604ce4a826e0d08e402a6d0a0648e2d0ea84026ee4680a2cea2468e0d06a082e4d08a42e60d0a60e482d08ea4026d0eee668acc280004c0fc733456614000201707d332a1920b808100383e5c90d994404c4805c1ecacc684e2400a0f572436651102006079ab3181b92118900b83b9994c4cc909c4801c1dae664cca220400c0eb665312712005073b981b32b2118900b8379995909ccc480181bae6648cacc220400e0db63441271200506bb30939989002833dd4155908c4805817ce48ca62662400c0bd4273345110200605da21a298938900302dd599849ccc4801815ee4882662400a09f15231406574201563781623450783064217740351277431620572536410787420317620346157236541078412605378104236571346250783540612787263410573024517703214657406132772153460783540261784256310787463201572143076403526178134026573246501782541360784216053787301246573261450784026315743605217834061527814230764653102787403216572413507734106257315246078436201774615032783654021787600016325471203546265031472315607734260177346125078204635178730126547236051470213564725461307823501763420617736251407872135046362017610236547032516472134560781526430783506142787203514631256077326105472350461782156304726431077360254178724031763650124715326077120536473254160780316254734651027875) (by decide) (by decide +kernel)
theorem pq8_2589 : Span (Certified 8 q8) 2589 2590 := batch_ok (n:=1) (c:=0x2ac6ae84624c2800e0ff764463520221301707f12ab19b90930a00383f5d4d94c8c4985001c1f6aae84624c2800c0f713247662315040070779aba118930a003037d58d5c84c8585001c17e6caa4624c2800c07f4463037251302607e22293981b090980b83e958cdc8498500181f288a4e606c240602e0f65324721261400607abaa9918930a00303cdd18d480884c0581dce84cc462a0800c0ed6626127331504007075ba31099098a82003839d9119c9480884c05c1bc48e664c2800a0dd73341261400506dba118930a002835cd5c84c858141001c19eec88a40442602c0be3572532161400605eaa09399890b0a00382ed55c84c8585001816ee84624c462a0800e0af3572132161400604fa231a90110980b01f88d5050c98500180fa6aeaa64624c2800e07b55231261400503b89923a3118a8200381bcd5d5548c4985001c0be6ca4e42642c2800e03f2531475620874326150867213540856423710876435210863715240836145720877465123086243175086725314084367251087354612085417362083247561087521467308475623108754163208615427308471356208721534608524367108761427530852671430857164320873651240847236510873125460826745310873571462085421673086725134087452316084375621085364271087415632087715423608372654108527316408534761208325764108635712408743156208747621530863752410831546720873412560857163420853264710872316540877) (by decide) (by decide +kernel)
theorem okq8_2150 : Span (Certified 8 q8) 2150 2590 := (join (join (join (join pq8_2150 pq8_2176) (join pq8_2197 pq8_2210)) (join (join pq8_2329 pq8_2394) (join pq8_2441 pq8_2495))) (join (join (join pq8_2505 pq8_2527) (join pq8_2539 pq8_2544)) (join (join pq8_2567 pq8_2574) (join pq8_2582 (join pq8_2586 pq8_2589)))))
theorem small_levels_checked (j : ℕ) (h : 4 ≤ j) (k : j ≤ 7) :
    LevelCert j (fun _ => True) := by
  have : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact make_level (part:=allPart) (by decide) (fun _ _ => rfl) t4 okGq5_0 okq5_0
  · exact make_level (part:=allPart) (by decide) (fun _ _ => rfl) t5 okGq6_0 okq6_0
  · exact make_level (part:=allPart) (by decide) (fun _ _ => rfl) t6 okGq7_0 okq7_0
  · exact make_level (part:=allPart) (by decide) (fun _ _ => rfl) t7 okGq8_0 (join okq8_0 okq8_2150)
end DWork
open CWork BWork DWork EWork
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G H : SimpleGraph V} {v u x y z : V} {C D : Words V} {w : List V}
variable {L R S : Finset V} {j : ℕ}
theorem small_to_site {G : SimpleGraph V} (h : Small G) :
    ∃ m, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨_, hb, cover_to_HasCycleDoubleCoverOf hC⟩
theorem oneCut_small (hs : Separation G L R) (hk : (L ∩ R).card ≤ 1)
    (hb : Bridgeless G) (ih : AtMost (Fintype.card V - 1)) : Small G := by
  obtain ⟨pl, ll, pr, lr, _⟩ := separation_sizes hs
  obtain ⟨bl, br⟩ := sides_bridgeless hs hk hb
  apply small_union hs hk
  · exact ih L (side G L) (by simpa using pl) (by rw [Fintype.card_coe]; omega) bl
  · exact ih R (side G R) (by simpa using pr) (by rw [Fintype.card_coe]; omega) br
theorem separation_core (hn : 4 ≤ Fintype.card V) (hb : Bridgeless G)
    (ih : AtMost (Fintype.card V - 1)) (bad : ¬ Small G) : KConn G 3 := by
  have h2 : KConn G 2 := by
    by_contra h
    obtain ⟨A,B,s,k⟩ := cut_exists (by omega) h
    exact bad (oneCut_small s (by omega) hb ih)
  by_contra h
  obtain ⟨A,B,s,k⟩ := cut_exists (by omega) h
  by_cases h1 : (A ∩ B).card ≤ 1
  · exact bad (oneCut_small s h1 hb ih)
  exact bad (twoCut_small h2 s (by omega) ih)
theorem small_chain_lemma : Chains 7 :=
  ⟨chain_law_of_checked (by decide) duo_checked_small,
   chain_law_of_checked (by decide) chain_checked_small⟩
theorem degreeThree_independent {b : ℕ} (hb : b ≤ 7) (hn : Fintype.card V ≤ b+2)
    (laws : Chains b) (h : KConn G 3) (hd : G.degree u = 3)
    (hi : Independent (dropV G u) (nbr G u)) (ih : AtMost (Fintype.card V - 1)) :
    Small G := by
  obtain ⟨z,F,hf,hg,he,P,hp,hl⟩ := independent_spoke h hd hi ih
  obtain ⟨Q,hq,hk⟩ := chain9 hb hn laws hf hg hp
  rw [he] at hq
  have hn' := h.1
  exact ⟨Q,hq,by omega⟩
theorem use_pair (hv : Minimum G v) (hd : G.degree v = 4 ∨ G.degree v = 5)
    (hm : HasPair (dropV G v) (nbr G v)) (lib : LibraryAt (Fintype.card V - 1)) :
    Small G := by
  obtain ⟨e,f,he,hf,ha⟩ := hm
  have ht : TwoMissing G v e f := ⟨he,hf,ha⟩
  obtain ⟨hn,hmin,hpair,hcases⟩ := pair_degrees ht hv hd
  have hc := away_card v
  have L := lib _ (paired G v e f) hc (by omega) hmin
  rcases hcases with hs | ⟨a,h5,hs⟩
  · obtain ⟨P,hP,hb⟩ := L.pair e f hpair
    obtain ⟨T,hT,hl⟩ := pair_split ht hs hP
    exact ⟨T,hT,by omega⟩
  · obtain ⟨P,hP,hb,hh⟩ := L.fifth e f a hpair h5
    have hn' : ¬ Ends e f a := fun h => h.elim h5.1 h5.2.1
    obtain ⟨T,hT,hl⟩ := pair_split_fifth ht hn' hs hP hh
    exact ⟨T,hT,by omega⟩
theorem use_fan (hv : Minimum G v) (hd : 5 ≤ G.degree v)
    (hs : G.degree v = 5 → Special (dropV G v) (nbr G v))
    (lib : LibraryAt (Fintype.card V - 1)) : Small G := by
  obtain ⟨hn,hmin,hel⟩ := min_fan_degrees hv hd hs
  have hc := away_card v
  have L := lib _ (dropV G v) hc (by omega) hmin
  obtain ⟨P,hP,hb,hf⟩ := L.fan _ hel
  obtain ⟨T,hT,hl⟩ := path_insert hP (by rw [nbr_card]; omega) hf
  exact ⟨T,hT,by omega⟩
theorem graph_check_sound {H : Graph j} (hj : 5 ≤ j) (hn : j ≤ 9)
    (hm : ∀ x, 4 ≤ H.degree x) (hc : GraphCert H) : Library H := by
  obtain ⟨tables,valid,done,paths⟩ := hc
  have bound : Fintype.card (Fin j) ≤ 9 := by simpa
  have ok : ∀ P ∈ tables, Cover H P ∧ (P.length = Fintype.card (Fin j) - 2 ∨
      P.length = Fintype.card (Fin j) - 1) := by
    intro P hP
    exact ⟨cover_check_sound (valid P hP).1, by simpa using (valid P hP).2⟩
  have discharged (e f) (hp : PairOK H e f) : f ∉ Pending H tables e := by
    rw [done e hp.1]
    simp
  constructor
  · intro e f hp
    obtain ⟨P,hP,hb,_⟩ := pending_filter_spec bound hm ok hp (discharged e f hp)
    exact ⟨P,(ok P hP).1,hb⟩
  · intro e f a hp ha
    obtain ⟨P,hP,_,h5⟩ := pending_filter_spec bound hm ok hp (discharged e f hp)
    exact ⟨P,(ok P hP).1,h5 a ha⟩
  · intro S he
    obtain ⟨P,hP,p,c,hf⟩ := paths S (fan_sets_complete bound hm he)
    obtain ⟨hcover,hl⟩ := ok P hP
    exact ⟨P,hcover,by omega,p,c,fan_check_sound hcover hf⟩
theorem library_lemma {part : ℕ → Prop} (hj : 1 ≤ j) (hn : j+1 ≤ 9)
    (hc : LevelCert j part) : ClassLibrary (j+1) part := by
  intro X _ _ F eq lo hm hp
  obtain ⟨P,Q,ht,hclosed,hcert⟩ := hc
  obtain ⟨B,⟨iso⟩,hok,hsize⟩ := relabel_level _ eq hn hm
  obtain ⟨A,ha,⟨ab⟩⟩ := level_check_sound (tower_complete ht) hclosed B hok (hsize.symm ▸ hp)
  have hmin := transport_min_four ab (transport_min_four iso hm)
  exact library_transport iso (library_transport ab (graph_check_sound lo hn hmin (hcert A ha hmin)))
theorem smaller_library (n : ℕ) (hn : n ≤ 8) : LibraryAt n := by
  intro X _ _ H hx h5 hm
  cases n with
  | zero => omega
  | succ j =>
    exact library_lemma (by omega) (by omega) (small_levels_checked j (by omega) (by omega))
      X H hx h5 hm trivial
theorem all_degrees {b : ℕ} (hb : b ≤ 7) (hn : Fintype.card V ≤ b+2)
    (laws : Chains b) (lib : LibraryAt (Fintype.card V - 1))
    (ih : AtMost (Fintype.card V - 1)) (h : KConn G 3) : Small G := by
  have hn' := h.1
  obtain ⟨a,ha⟩ := minimum_exists (G := G) (by omega)
  have hd := three_min h a
  by_cases d3 : G.degree a = 3
  · by_cases hi : Independent (dropV G a) (nbr G a)
    · exact degreeThree_independent hb hn laws h d3 hi ih
    · exact degreeThree_triangle h d3 hi ih
  by_cases d4 : G.degree a = 4
  · by_cases hm : HasPair (dropV G a) (nbr G a)
    · exact use_pair ha (.inl d4) hm lib
    · exact degreeFour_noMatching h d4 hm ih
  by_cases d5 : G.degree a = 5
  · by_cases hm : HasPair (dropV G a) (nbr G a)
    · exact use_pair ha (.inr d5) hm lib
    · rcases degreeFive_noMatching h (by omega) d5 hm ih with done | hs
      · exact done
      · exact use_fan ha (by omega) (fun _ => hs) lib
  exact use_fan ha (by omega) (by intro he; contradiction) lib
theorem step {b : ℕ} (hb : b ≤ 7) (hn : Fintype.card V ≤ b+2)
    (laws : Chains b) (lib : LibraryAt (Fintype.card V - 1))
    (ih : AtMost (Fintype.card V - 1)) (br : Bridgeless G) : Small G := by
  by_cases h : Fintype.card V ≤ 3
  · exact tiny_small h br
  by_contra bad
  exact bad (all_degrees hb hn laws lib ih (separation_core (by omega) br ih bad))
theorem atMost_mono {m n : ℕ} (h : AtMost n) (hm : m ≤ n) : AtMost m := by
  intro X _ _ H hp hx br
  exact h X H hp (hx.trans hm) br
theorem below_ten (laws : Chains 7) (lib : ∀ n, n ≤ 8 → LibraryAt n)
    (n : ℕ) (hn : n ≤ 9) : AtMost n := by
  induction n with
  | zero => intro X _ _ H hp hx br; omega
  | succ n ih =>
    intro X _ _ H hp hx br
    exact step (b := 7) (by decide) (by omega) laws (lib _ (by omega))
      (atMost_mono (ih (by omega)) (by omega)) br
theorem small_cover_le_nine : AtMost 9 :=
  below_ten small_chain_lemma smaller_library 9 (by decide)
theorem disconnected_of_nine (h9 : AtMost 9) : OMA.R_bondy_small_cycle_double_cover_R2_H2_R1.H1 := by
  intro X _ _ H hn h4 hnc _ _ br
  obtain ⟨A,B,hs,hk⟩ := disconnected_cut (by omega) hnc
  exact small_to_site (oneCut_small hs (by omega) br (atMost_mono h9 (by omega)))
end
end Bondy
theorem OMA.solution : OMA.R_bondy_small_cycle_double_cover_R2_H2_R1.H1 := Bondy.disconnected_of_nine Bondy.small_cover_le_nine
